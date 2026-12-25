// RanHandler.cpp
// 7-Zip Archive Handler for Runner SubOS Universal Binary Containers (.ran / .ldl / .rpk)

#include "StdAfx.h"

#include "../../../C/CpuArch.h"

#include "../../Common/ComTry.h"
#include "../../Common/IntToString.h"
#include "../../Common/MyBuffer.h"
#include "../../Common/MyString.h"
#include "../../Common/UTFConvert.h"

#include "../../Windows/PropVariantUtils.h"

#include "../Common/LimitedStreams.h"
#include "../Common/ProgressUtils.h"
#include "../Common/RegisterArc.h"
#include "../Common/StreamObjects.h"
#include "../Common/StreamUtils.h"

#include "../Compress/CopyCoder.h"

using namespace NWindows;

namespace NArchive {
namespace NRan {

static const UInt32 kMagicRan = 0x004E4152u; // "RAN\0"
static const UInt32 kMagicLdl = 0x004C444Cu; // "LDL\0"
static const UInt32 kMagicRpk = 0x004B5052u; // "RPK\0"

static const UInt32 kHeaderSize     = 64u;
static const UInt32 kTypeDescSize   = 16u;
static const UInt32 kFieldDescSize  = 12u;
static const UInt32 kImportDescSize = 16u;
static const UInt32 kFuncDescSize   = 16u;
static const UInt32 kConstDescSize  = 16u;
static const UInt32 kInstrSize      = 4u;
static const UInt32 kNoEntryIndex   = 0xFFFFFFFFu;

static const UInt32 kFlagKindMask       = 0x000000FFu;
static const UInt32 kFlagHasCertificate = 1u << 8;
static const UInt32 kFlagHasResources   = 1u << 9;

static const UInt32 kRsrcMagic          = 0x43525352u; // "RSRC"
static const UInt32 kRsrcHdrSize        = 16u;
static const UInt32 kRsrcEntrySize      = 24u;

static const UInt32 kCertSectionMagic = 0x54524543u; // "CERT"
static const UInt32 kCertEntryMagic   = 0x54524352u; // "RCRT"
static const UInt32 kCertSecHdrSize   = 80u;
static const UInt32 kCertEntrySize    = 256u;

static const Byte kAlgEd25519Sha512 = 1u;
static const Byte kAlgX509RsaSha256 = 2u;
static const Byte kAlgX509RsaSha512 = 3u;
static const Byte kAlgX509Ed25519   = 4u;

static const CUInt32PCharPair g_PermFlags[] =
{
  { 0, "VfsDataRW" },
  { 1, "VfsCacheRW" },
  { 2, "Audio" },
  { 3, "GpuUi" },
  { 4, "Network" },
  { 5, "SpawnChild" },
  { 6, "LaunchApp" },
  { 7, "SystemAdmin" },
  { 8, "PackageInstall" },
  { 9, "HostFileSystem" }
};

static const char *GetTypeKindName(Byte k)
{
  switch (k)
  {
    case 0:  return "void";
    case 1:  return "bool";
    case 2:  return "int8";
    case 3:  return "uint8";
    case 4:  return "int16";
    case 5:  return "uint16";
    case 6:  return "int32";
    case 7:  return "uint32";
    case 8:  return "int64";
    case 9:  return "uint64";
    case 10: return "float32";
    case 11: return "float64";
    case 12: return "usize";
    case 13: return "isize";
    case 14: return "ptr";
    case 15: return "String";
    case 16: return "struct";
    case 17: return "array";
    default: return "unknown";
  }
}

static const char *GetCertAlgName(Byte alg)
{
  switch (alg)
  {
    case kAlgEd25519Sha512: return "RCRT Ed25519-SHA512";
    case kAlgX509RsaSha256: return "X.509 RSA-PKCS1v15-SHA256";
    case kAlgX509RsaSha512: return "X.509 RSA-PKCS1v15-SHA512";
    case kAlgX509Ed25519:   return "X.509 Ed25519";
    default:                return "Unknown";
  }
}

static const char *GetBinaryKindName(UInt32 magic)
{
  if (magic == kMagicRan) return "Application (.ran)";
  if (magic == kMagicLdl) return "Dynamic Library (.ldl)";
  if (magic == kMagicRpk) return "Package Installer (.rpk)";
  return "Unknown";
}

struct CHeader
{
  UInt64 ContentHash;
  UInt32 Magic;
  UInt32 Flags;
  UInt32 RequiredPermissions;
  UInt32 EntryFunctionIndex;
  UInt32 TypeCount;
  UInt32 FieldCount;
  UInt32 ImportCount;
  UInt32 FunctionCount;
  UInt32 ConstantCount;
  UInt32 InstructionCount;
  UInt32 StringTableSize;
  UInt32 CertOffset;
  UInt32 CertSize;
  UInt16 VersionMajor;
  UInt16 VersionMinor;

  bool Parse(const Byte *p)
  {
    Magic = GetUi32(p);
    if (Magic != kMagicRan && Magic != kMagicLdl && Magic != kMagicRpk)
      return false;
    VersionMajor = GetUi16(p + 4);
    VersionMinor = GetUi16(p + 6);
    if (VersionMajor != 1u)
      return false;
    Flags               = GetUi32(p + 8);
    RequiredPermissions = GetUi32(p + 12);
    EntryFunctionIndex  = GetUi32(p + 16);
    TypeCount           = GetUi32(p + 20);
    FieldCount          = GetUi32(p + 24);
    ImportCount         = GetUi32(p + 28);
    FunctionCount       = GetUi32(p + 32);
    ConstantCount       = GetUi32(p + 36);
    InstructionCount    = GetUi32(p + 40);
    StringTableSize     = GetUi32(p + 44);
    CertOffset          = GetUi32(p + 48);
    CertSize            = GetUi32(p + 52);
    ContentHash         = GetUi64(p + 56);

    const UInt32 kind = Flags & kFlagKindMask;
    if (Magic == kMagicRan && kind != 1u) return false;
    if (Magic == kMagicLdl && kind != 2u) return false;
    if (Magic == kMagicRpk && kind != 3u) return false;

    if (TypeCount > (1u << 20) || FieldCount > (1u << 22) ||
        ImportCount > (1u << 20) || FunctionCount > (1u << 20) ||
        ConstantCount > (1u << 22) || InstructionCount > (1u << 26) ||
        StringTableSize > (1u << 28))
      return false;

    if (EntryFunctionIndex != kNoEntryIndex && EntryFunctionIndex >= FunctionCount)
      return false;

    return true;
  }

  UInt64 CalcPayloadEnd() const
  {
    UInt64 pos = kHeaderSize;
    pos += (UInt64)TypeCount * kTypeDescSize;
    pos += (UInt64)FieldCount * kFieldDescSize;
    pos += (UInt64)ImportCount * kImportDescSize;
    pos += (UInt64)FunctionCount * kFuncDescSize;
    pos += (UInt64)ConstantCount * kConstDescSize;
    pos += (UInt64)InstructionCount * kInstrSize;
    pos += (UInt64)StringTableSize;
    return pos;
  }
};

struct CItem
{
  UInt64 Offset;
  UInt64 Size;
  AString Path;
  AString Type;
  AString Characts;
  AString Comment;
  Int32 VirtualBufIndex; // -1 = slice in _inStream; >= 0 = index in _virtualBufs
  bool IsVirtual;

  CItem(): Offset(0), Size(0), VirtualBufIndex(-1), IsVirtual(false) {}
};

static void AppendHex64(AString &s, UInt64 v)
{
  char buf[24];
  buf[0] = '0';
  buf[1] = 'x';
  for (unsigned i = 0; i < 16; i++)
  {
    const unsigned nibble = (unsigned)((v >> (60u - i * 4u)) & 0xFu);
    buf[2 + i] = (char)(nibble < 10u ? ('0' + nibble) : ('A' + (nibble - 10u)));
  }
  buf[18] = 0;
  s += buf;
}

static void AppendHex32(AString &s, UInt32 v)
{
  char buf[16];
  buf[0] = '0';
  buf[1] = 'x';
  for (unsigned i = 0; i < 8; i++)
  {
    const unsigned nibble = (unsigned)((v >> (28u - i * 4u)) & 0xFu);
    buf[2 + i] = (char)(nibble < 10u ? ('0' + nibble) : ('A' + (nibble - 10u)));
  }
  buf[10] = 0;
  s += buf;
}

static void AppendPerms(AString &s, UInt32 perms)
{
  if (perms == 0)
  {
    s += "None";
    return;
  }
  bool first = true;
  for (unsigned i = 0; i < Z7_ARRAY_SIZE(g_PermFlags); i++)
  {
    if ((perms & (1u << g_PermFlags[i].Value)) != 0)
    {
      if (!first) s += " | ";
      s += g_PermFlags[i].Name;
      first = false;
    }
  }
  const UInt32 knownMask = 0x3FFu;
  if ((perms & ~knownMask) != 0)
  {
    if (!first) s += " | ";
    AppendHex32(s, perms & ~knownMask);
  }
}

static AString ReadStrTab(const CByteBuffer &strTab, UInt32 off)
{
  AString res;
  const size_t sz = strTab.Size();
  if ((size_t)off >= sz)
    return res;
  const Byte *p = (const Byte *)strTab;
  size_t len = 0;
  while ((size_t)off + len < sz && p[(size_t)off + len] != 0 && len < 512)
    len++;
  res.SetFrom((const char *)(p + off), (unsigned)len);
  return res;
}

static AString SanitizeFileName(const AString &name)
{
  AString out;
  const unsigned len = name.Len();
  for (unsigned i = 0; i < len; i++)
  {
    char c = name[i];
    if (c == '/' || c == '\\' || c == ':' || c == '*' ||
        c == '?' || c == '"' || c == '<' || c == '>' || c == '|' ||
        (Byte)c < 32u)
      c = '_';
    out += c;
  }
  if (out.IsEmpty())
    out = "unnamed";
  return out;
}

static bool ReadDerTlvLen(const Byte *p, size_t maxLen, size_t &totalLen)
{
  if (maxLen < 2 || p[0] != 0x30u)
    return false;
  size_t pos = 1;
  const Byte lb = p[pos++];
  size_t vLen = 0;
  if ((lb & 0x80u) == 0)
  {
    vLen = lb;
  }
  else
  {
    const size_t n = lb & 0x7Fu;
    if (n == 0 || n > 4 || pos + n > maxLen)
      return false;
    for (size_t i = 0; i < n; i++)
      vLen = (vLen << 8) | p[pos++];
  }
  if (pos + vLen > maxLen)
    return false;
  totalLen = pos + vLen;
  return true;
}

Z7_CLASS_IMP_CHandler_IInArchive_2(
  IInArchiveGetStream,
  IArchiveAllowTail
)
  CObjectVector<CItem> _items;
  CObjectVector<CByteBuffer> _virtualBufs;
  CMyComPtr<IInStream> _inStream;
  UInt64 _totalSize;
  CHeader _header;
  AString _entryFuncName;
  AString _certSummary;
  bool _hasCert;
  bool _allowTail;

  HRESULT Open2(IInStream *stream);
public:
  CHandler(): _totalSize(0), _hasCert(false), _allowTail(false) {}
};

static const Byte kArcProps[] =
{
  kpidCpu,
  kpidHostOS,
  kpidCharacts,
  kpidComment,
  kpidHeadersSize
};

static const Byte kProps[] =
{
  kpidPath,
  kpidSize,
  kpidPackSize,
  kpidOffset,
  kpidType,
  kpidCharacts,
  kpidComment
};

IMP_IInArchive_Props
IMP_IInArchive_ArcProps

Z7_COM7F_IMF(CHandler::GetArchiveProperty(PROPID propID, PROPVARIANT *value))
{
  COM_TRY_BEGIN
  NCOM::CPropVariant prop;
  switch (propID)
  {
    case kpidPhySize: prop = _totalSize; break;
    case kpidHeadersSize: prop = (UInt64)kHeaderSize; break;
    case kpidCpu: prop = "RBC v1.0 (Universal Multi-Arch)"; break;
    case kpidHostOS: prop = "Runner SubOS"; break;
    case kpidExtension:
    {
      if (_header.Magic == kMagicRan) prop = "ran";
      else if (_header.Magic == kMagicLdl) prop = "ldl";
      else if (_header.Magic == kMagicRpk) prop = "rpk";
      break;
    }
    case kpidCharacts:
    {
      AString s(GetBinaryKindName(_header.Magic));
      if (_hasCert)
        s += " [SIGNED]";
      else
        s += " [UNSIGNED]";
      prop = s;
      break;
    }
    case kpidComment:
    {
      AString s;
      s += "Format: ";
      s += GetBinaryKindName(_header.Magic);
      s += " v";
      s.Add_UInt32(_header.VersionMajor);
      s += ".";
      s.Add_UInt32(_header.VersionMinor);
      s.Add_LF();

      if (_header.EntryFunctionIndex != kNoEntryIndex)
      {
        s += "Entry: ";
        if (!_entryFuncName.IsEmpty())
        {
          s += _entryFuncName;
          s += " (fn #";
          s.Add_UInt32(_header.EntryFunctionIndex);
          s += ")";
        }
        else
        {
          s += "fn #";
          s.Add_UInt32(_header.EntryFunctionIndex);
        }
        s.Add_LF();
      }

      s += "Permissions: ";
      AppendPerms(s, _header.RequiredPermissions);
      s += " (";
      AppendHex32(s, _header.RequiredPermissions);
      s += ")";
      s.Add_LF();

      s += "Tables: types=";
      s.Add_UInt32(_header.TypeCount);
      s += " fields=";
      s.Add_UInt32(_header.FieldCount);
      s += " imports=";
      s.Add_UInt32(_header.ImportCount);
      s += " funcs=";
      s.Add_UInt32(_header.FunctionCount);
      s += " consts=";
      s.Add_UInt32(_header.ConstantCount);
      s += " instrs=";
      s.Add_UInt32(_header.InstructionCount);
      s.Add_LF();

      s += "ContentHash (wyhash64): ";
      AppendHex64(s, _header.ContentHash);
      s.Add_LF();

      if (_hasCert)
      {
        s += "Certificate: ";
        s += _certSummary;
      }
      else
      {
        s += "Certificate: Unsigned";
      }
      prop = s;
      break;
    }
  }
  prop.Detach(value);
  return S_OK;
  COM_TRY_END
}

Z7_COM7F_IMF(CHandler::GetProperty(UInt32 index, PROPID propID, PROPVARIANT *value))
{
  COM_TRY_BEGIN
  NCOM::CPropVariant prop;
  const CItem &item = _items[index];
  switch (propID)
  {
    case kpidPath:
    {
      UString u;
      ConvertUTF8ToUnicode(item.Path, u);
      prop = u;
      break;
    }
    case kpidSize:
    case kpidPackSize:
      prop = item.Size;
      break;
    case kpidOffset:
      if (!item.IsVirtual)
        prop = item.Offset;
      break;
    case kpidType:
      if (!item.Type.IsEmpty())
        prop = item.Type;
      break;
    case kpidCharacts:
      if (!item.Characts.IsEmpty())
        prop = item.Characts;
      break;
    case kpidComment:
      if (!item.Comment.IsEmpty())
        prop = item.Comment;
      break;
  }
  prop.Detach(value);
  return S_OK;
  COM_TRY_END
}

API_FUNC_static_IsArc IsArc_Ran(const Byte *p, size_t size)
{
  if (size < 4)
    return k_IsArc_Res_NEED_MORE;
  const UInt32 magic = GetUi32(p);
  if (magic != kMagicRan && magic != kMagicLdl && magic != kMagicRpk)
    return k_IsArc_Res_NO;
  if (size < kHeaderSize)
    return k_IsArc_Res_NEED_MORE;
  CHeader hdr;
  if (!hdr.Parse(p))
    return k_IsArc_Res_NO;
  return k_IsArc_Res_YES;
}
}

HRESULT CHandler::Open2(IInStream *stream)
{
  Byte hBuf[kHeaderSize];
  RINOK(ReadStream_FALSE(stream, hBuf, kHeaderSize))
  if (!_header.Parse(hBuf))
    return S_FALSE;

  UInt64 fileSize = 0;
  RINOK(InStream_GetSize_SeekToEnd(stream, fileSize))

  const UInt64 typesOff   = kHeaderSize;
  const UInt64 typesSize  = (UInt64)_header.TypeCount * kTypeDescSize;
  const UInt64 fieldsOff  = typesOff + typesSize;
  const UInt64 fieldsSize = (UInt64)_header.FieldCount * kFieldDescSize;
  const UInt64 importsOff = fieldsOff + fieldsSize;
  const UInt64 importsSize = (UInt64)_header.ImportCount * kImportDescSize;
  const UInt64 funcsOff   = importsOff + importsSize;
  const UInt64 funcsSize  = (UInt64)_header.FunctionCount * kFuncDescSize;
  const UInt64 constsOff  = funcsOff + funcsSize;
  const UInt64 constsSize = (UInt64)_header.ConstantCount * kConstDescSize;
  const UInt64 rbcOff     = constsOff + constsSize;
  const UInt64 rbcSize    = (UInt64)_header.InstructionCount * kInstrSize;
  const UInt64 strOff     = rbcOff + rbcSize;
  const UInt64 strSize    = (UInt64)_header.StringTableSize;
  const UInt64 tablesEnd  = strOff + strSize;
  UInt64 payloadEnd       = tablesEnd;

  if (tablesEnd > fileSize)
    return S_FALSE;

  const bool hasRsrc = (_header.Flags & kFlagHasResources) != 0;
  UInt64 rsrcOff = 0;
  UInt32 rsrcEntryCount = 0;
  UInt32 rsrcTotalSize = 0;
  if (hasRsrc)
  {
    if (tablesEnd + kRsrcHdrSize > fileSize)
      return S_FALSE;
    Byte rHdr[kRsrcHdrSize];
    RINOK(InStream_SeekSet(stream, tablesEnd))
    RINOK(ReadStream_FALSE(stream, rHdr, kRsrcHdrSize))
    const UInt32 rMagic = GetUi32(rHdr + 0);
    const UInt16 rVer   = GetUi16(rHdr + 4);
    rsrcEntryCount      = GetUi32(rHdr + 8);
    rsrcTotalSize       = GetUi32(rHdr + 12);
    if (rMagic != kRsrcMagic || rVer != 1u ||
        rsrcTotalSize < kRsrcHdrSize || rsrcEntryCount > 4096u ||
        tablesEnd + (UInt64)rsrcTotalSize > fileSize)
      return S_FALSE;
    rsrcOff = tablesEnd;
    payloadEnd = tablesEnd + (UInt64)rsrcTotalSize;
  }

  _totalSize = payloadEnd;
  _hasCert = ((_header.Flags & kFlagHasCertificate) != 0) && _header.CertSize > 0;
  if (_hasCert)
  {
    const UInt64 certEnd = (UInt64)_header.CertOffset + (UInt64)_header.CertSize;
    if (_header.CertOffset < payloadEnd || certEnd > fileSize)
      return S_FALSE;
    if (certEnd > _totalSize)
      _totalSize = certEnd;
  }

  if (!_allowTail && fileSize > _totalSize)
    return S_FALSE;

  // Read metadata tables (types, fields, imports, functions, constants, strtab)
  CByteBuffer typesBuf, fieldsBuf, importsBuf, funcsBuf, constsBuf, strBuf;

  if (typesSize > 0)
  {
    typesBuf.Alloc((size_t)typesSize);
    RINOK(InStream_SeekSet(stream, typesOff))
    RINOK(ReadStream_FALSE(stream, typesBuf, (size_t)typesSize))
  }
  if (fieldsSize > 0)
  {
    fieldsBuf.Alloc((size_t)fieldsSize);
    RINOK(InStream_SeekSet(stream, fieldsOff))
    RINOK(ReadStream_FALSE(stream, fieldsBuf, (size_t)fieldsSize))
  }
  if (importsSize > 0)
  {
    importsBuf.Alloc((size_t)importsSize);
    RINOK(InStream_SeekSet(stream, importsOff))
    RINOK(ReadStream_FALSE(stream, importsBuf, (size_t)importsSize))
  }
  if (funcsSize > 0)
  {
    funcsBuf.Alloc((size_t)funcsSize);
    RINOK(InStream_SeekSet(stream, funcsOff))
    RINOK(ReadStream_FALSE(stream, funcsBuf, (size_t)funcsSize))
  }
  if (constsSize > 0)
  {
    constsBuf.Alloc((size_t)constsSize);
    RINOK(InStream_SeekSet(stream, constsOff))
    RINOK(ReadStream_FALSE(stream, constsBuf, (size_t)constsSize))
  }
  if (strSize > 0)
  {
    strBuf.Alloc((size_t)strSize);
    RINOK(InStream_SeekSet(stream, strOff))
    RINOK(ReadStream_FALSE(stream, strBuf, (size_t)strSize))
  }

  // 1. Add Raw Binary Sections (matching PE/ELF style)
  {
    CItem &it = _items.AddNew();
    it.Path = ".header";
    it.Offset = 0;
    it.Size = kHeaderSize;
    it.Type = "HEADER";
    it.Characts = GetBinaryKindName(_header.Magic);
    it.Comment = "64-byte RbcBinaryHeader";
  }
  if (typesSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".types";
    it.Offset = typesOff;
    it.Size = typesSize;
    it.Type = "METADATA";
    it.Characts = "READ";
    it.Comment.Add_UInt32(_header.TypeCount);
    it.Comment += " types";
  }
  if (fieldsSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".fields";
    it.Offset = fieldsOff;
    it.Size = fieldsSize;
    it.Type = "METADATA";
    it.Characts = "READ";
    it.Comment.Add_UInt32(_header.FieldCount);
    it.Comment += " fields";
  }
  if (importsSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".imports";
    it.Offset = importsOff;
    it.Size = importsSize;
    it.Type = "IMPORTS";
    it.Characts = "READ";
    it.Comment.Add_UInt32(_header.ImportCount);
    it.Comment += " imported symbols";
  }
  if (funcsSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".ldlsym";
    it.Offset = funcsOff;
    it.Size = funcsSize;
    it.Type = "SYMBOLS";
    it.Characts = "READ";
    it.Comment.Add_UInt32(_header.FunctionCount);
    it.Comment += " function descriptors";
  }
  if (constsSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".rodata";
    it.Offset = constsOff;
    it.Size = constsSize;
    it.Type = "CONSTANTS";
    it.Characts = "READ";
    it.Comment.Add_UInt32(_header.ConstantCount);
    it.Comment += " constants";
  }
  if (rbcSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".rbc";
    it.Offset = rbcOff;
    it.Size = rbcSize;
    it.Type = "BYTECODE";
    it.Characts = "CODE EXECUTE READ";
    it.Comment.Add_UInt32(_header.InstructionCount);
    it.Comment += " RBC instructions (4B each)";
  }
  if (strSize > 0)
  {
    CItem &it = _items.AddNew();
    it.Path = ".strtab";
    it.Offset = strOff;
    it.Size = strSize;
    it.Type = "STRINGS";
    it.Characts = "READ UTF-8";
    it.Comment = "UTF-8 string table";
  }

  // 2. Add Individual Functions under functions/ (pointing to exact bytecode slices)
  const Byte *fnPtr = (const Byte *)funcsBuf;
  for (UInt32 i = 0; i < _header.FunctionCount; i++)
  {
    const Byte *fd = fnPtr + (size_t)i * kFuncDescSize;
    const UInt32 nameOff   = GetUi32(fd + 0);
    const UInt32 firstInsn = GetUi32(fd + 4);
    const UInt32 insnCount = GetUi32(fd + 8);
    const Byte   paramCnt  = fd[12];
    const Byte   regCnt    = fd[13];
    const Byte   isPublic  = fd[14];

    AString fnName = ReadStrTab(strBuf, nameOff);
    if (fnName.IsEmpty())
    {
      fnName = "fn_";
      fnName.Add_UInt32(i);
    }
    if (i == _header.EntryFunctionIndex)
      _entryFuncName = fnName;

    if ((UInt64)firstInsn + (UInt64)insnCount <= (UInt64)_header.InstructionCount)
    {
      CItem &it = _items.AddNew();
      it.Path = "functions/";
      if (isPublic != 0)
        it.Path += "export/";
      else if (i == _header.EntryFunctionIndex)
        it.Path += "entry/";
      it.Path += SanitizeFileName(fnName);
      it.Path += ".rbc";

      it.Offset = rbcOff + (UInt64)firstInsn * kInstrSize;
      it.Size   = (UInt64)insnCount * kInstrSize;

      if (i == _header.EntryFunctionIndex)
        it.Type = "ENTRY POINT";
      else if (isPublic != 0)
        it.Type = "PUBLIC EXPORT";
      else
        it.Type = "INTERNAL FN";

      it.Characts = "CODE RBC";
      it.Comment = "params=";
      it.Comment.Add_UInt32(paramCnt);
      it.Comment += " regs=";
      it.Comment.Add_UInt32(regCnt);
      it.Comment += " instrs=";
      it.Comment.Add_UInt32(insnCount);
    }
  }

  // 2b. Parse optional .rsrc section and expose each embedded resource under .rsrc/
  AString rsrcManifestBlock;
  if (hasRsrc && rsrcTotalSize >= kRsrcHdrSize && rsrcTotalSize <= (1u << 26))
  {
    CByteBuffer rsrcBuf;
    rsrcBuf.Alloc(rsrcTotalSize);
    RINOK(InStream_SeekSet(stream, rsrcOff))
    RINOK(ReadStream_FALSE(stream, rsrcBuf, rsrcTotalSize))
    const Byte *rp = (const Byte *)rsrcBuf;

    for (UInt32 r = 0; r < rsrcEntryCount; r++)
    {
      const size_t entOff = kRsrcHdrSize + (size_t)r * kRsrcEntrySize;
      if (entOff + kRsrcEntrySize > rsrcTotalSize)
        break;
      const UInt32 nOff  = GetUi32(rp + entOff + 0);
      const UInt32 nLen  = GetUi32(rp + entOff + 4);
      const UInt32 dOff  = GetUi32(rp + entOff + 8);
      const UInt32 dLen  = GetUi32(rp + entOff + 12);
      const UInt32 rFlgs = GetUi32(rp + entOff + 16);
      if (nLen == 0 ||
          (UInt64)nOff + (UInt64)nLen > (UInt64)rsrcTotalSize ||
          (UInt64)dOff + (UInt64)dLen > (UInt64)rsrcTotalSize)
        continue;

      AString rName;
      rName.SetFrom((const char *)(rp + nOff), nLen);

      // Normalize slashes and avoid leading slashes
      AString cleanPath;
      for (unsigned ci = 0; ci < rName.Len(); ci++)
      {
        char ch = rName[ci];
        if (ch == '\\') ch = '/';
        if (ch == '/' && cleanPath.IsEmpty()) continue;
        cleanPath += ch;
      }
      if (cleanPath.IsEmpty())
      {
        cleanPath = "res_";
        cleanPath.Add_UInt32(r);
      }

      CItem &it = _items.AddNew();
      it.Path = ".rsrc/";
      it.Path += cleanPath;
      it.Offset = rsrcOff + (UInt64)dOff;
      it.Size   = (UInt64)dLen;
      if ((rFlgs & 1u) != 0)
      {
        it.Type = "RESOURCE (TEXT)";
        it.Characts = "UTF-8";
      }
      else
      {
        it.Type = "RESOURCE (BINARY)";
        it.Characts = "BINARY";
      }
      it.Comment = "Embedded .rsrc entry";

      rsrcManifestBlock += "  [";
      rsrcManifestBlock.Add_UInt32(r);
      rsrcManifestBlock += "] .rsrc/";
      rsrcManifestBlock += cleanPath;
      rsrcManifestBlock += " (";
      rsrcManifestBlock.Add_UInt32(dLen);
      rsrcManifestBlock += ((rFlgs & 1u) != 0) ? " bytes, UTF-8)\r\n" : " bytes, BINARY)\r\n";
    }
  }

  // 3. Parse CERTIFICATE section & expose raw CERTIFICATE + certs/*.cer / *.rcrt
  AString certManifestBlock;
  if (_hasCert)
  {
    {
      CItem &it = _items.AddNew();
      it.Path = "CERTIFICATE";
      it.Offset = _header.CertOffset;
      it.Size = _header.CertSize;
      it.Type = "CERTIFICATE";
      it.Characts = "SIGNATURE PKI";
      it.Comment = "Signed PKI certificate section";
    }

    if (_header.CertSize >= kCertSecHdrSize && _header.CertSize <= (1u << 24))
    {
      CByteBuffer certBuf;
      certBuf.Alloc(_header.CertSize);
      RINOK(InStream_SeekSet(stream, _header.CertOffset))
      RINOK(ReadStream_FALSE(stream, certBuf, _header.CertSize))

      const Byte *cp = (const Byte *)certBuf;
      const UInt32 certMagic = GetUi32(cp + 0);
      const UInt16 certVer   = GetUi16(cp + 4);
      const Byte   algId     = cp[6];
      const Byte   chainCnt  = cp[7];
      const UInt64 signedTs  = GetUi64(cp + 8);

      if (certMagic == kCertSectionMagic)
      {
        _certSummary = GetCertAlgName(algId);
        _certSummary += " (chain=";
        _certSummary.Add_UInt32(chainCnt);
        _certSummary += ")";

        certManifestBlock += "  Magic      : CERT v";
        certManifestBlock.Add_UInt32(certVer);
        certManifestBlock += "\r\n  Algorithm  : ";
        certManifestBlock += GetCertAlgName(algId);
        certManifestBlock += "\r\n  ChainCount : ";
        certManifestBlock.Add_UInt32(chainCnt);
        certManifestBlock += "\r\n  Timestamp  : ";
        certManifestBlock.Add_UInt64(signedTs);
        certManifestBlock += " (Unix)\r\n";

        if (algId == kAlgEd25519Sha512)
        {
          // 64-byte Ed25519 signature at offset 16..80 inside CertificateSectionHeader
          {
            CItem &sigIt = _items.AddNew();
            sigIt.Path = "certs/binary_signature.ed25519";
            sigIt.Offset = (UInt64)_header.CertOffset + 16u;
            sigIt.Size = 64u;
            sigIt.Type = "SIGNATURE";
            sigIt.Characts = "Ed25519";
            sigIt.Comment = "64-byte Ed25519 signature over canonical SHA-512 digest";
          }
          size_t pos = kCertSecHdrSize;
          for (unsigned c = 0; c < chainCnt && pos + kCertEntrySize <= _header.CertSize; c++, pos += kCertEntrySize)
          {
            const Byte *ce = cp + pos;
            if (GetUi32(ce) != kCertEntryMagic)
              break;
            char subj[61];
            char iss[61];
            memcpy(subj, ce + 100, 60); subj[60] = 0;
            memcpy(iss,  ce + 40,  60); iss[60]  = 0;

            AString subjStr(subj);
            AString issStr(iss);
            CItem &ci = _items.AddNew();
            ci.Path = "certs/";
            ci.Path.Add_UInt32(c);
            ci.Path += "_";
            ci.Path += SanitizeFileName(subjStr);
            ci.Path += ".rcrt";
            ci.Offset = (UInt64)_header.CertOffset + (UInt64)pos;
            ci.Size = kCertEntrySize;
            ci.Type = (c == 0) ? "LEAF CERT" : (c + 1u == chainCnt ? "ROOT CA" : "INTERMEDIATE CA");
            ci.Characts = "RCRT Ed25519";
            ci.Comment = "Issuer: ";
            ci.Comment += issStr;

            certManifestBlock += "  [";
            certManifestBlock.Add_UInt32(c);
            certManifestBlock += "] Subject='";
            certManifestBlock += subjStr;
            certManifestBlock += "' | Issuer='";
            certManifestBlock += issStr;
            certManifestBlock += "'\r\n";
          }
        }
        else if (algId == kAlgX509RsaSha256 || algId == kAlgX509RsaSha512 || algId == kAlgX509Ed25519)
        {
          if (kCertSecHdrSize + 4u <= _header.CertSize)
          {
            const UInt32 sigLen = GetUi32(cp + kCertSecHdrSize);
            size_t pos = kCertSecHdrSize + 4u;
            if (pos + sigLen <= _header.CertSize)
            {
              CItem &sigIt = _items.AddNew();
              sigIt.Path = "certs/binary_signature.sig";
              sigIt.Offset = (UInt64)_header.CertOffset + (UInt64)pos;
              sigIt.Size = sigLen;
              sigIt.Type = "SIGNATURE";
              sigIt.Characts = GetCertAlgName(algId);
              sigIt.Comment.Add_UInt32(sigLen);
              sigIt.Comment += "-byte digital signature";
              pos += sigLen;

              for (unsigned c = 0; c < chainCnt && pos < _header.CertSize; c++)
              {
                size_t derLen = 0;
                if (!ReadDerTlvLen(cp + pos, _header.CertSize - pos, derLen))
                  break;
                CItem &ci = _items.AddNew();
                ci.Path = "certs/";
                ci.Path.Add_UInt32(c);
                if (c == 0) ci.Path += "_leaf.cer";
                else if (c + 1u == chainCnt) ci.Path += "_root_ca.cer";
                else ci.Path += "_intermediate_ca.cer";

                ci.Offset = (UInt64)_header.CertOffset + (UInt64)pos;
                ci.Size = derLen;
                ci.Type = (c == 0) ? "X.509 LEAF" : (c + 1u == chainCnt ? "X.509 ROOT CA" : "X.509 CA");
                ci.Characts = "ASN.1 DER";
                ci.Comment = "Open in OS Certificate Viewer";

                certManifestBlock += "  [";
                certManifestBlock.Add_UInt32(c);
                certManifestBlock += "] ";
                certManifestBlock += ci.Path;
                certManifestBlock += " (";
                certManifestBlock.Add_UInt64(derLen);
                certManifestBlock += " bytes X.509 DER)\r\n";

                pos += derLen;
              }
            }
          }
        }
      }
    }
  }

  // 4. Generate Human-Readable MANIFEST.txt Virtual File
  {
    AString txt;
    txt += "====================================================================\r\n";
    txt += " RUNNER SUBOS BINARY MANIFEST (.ran / .ldl / .rpk)\r\n";
    txt += "====================================================================\r\n";
    txt += "Format      : "; txt += GetBinaryKindName(_header.Magic);
    txt += " (RBC v"; txt.Add_UInt32(_header.VersionMajor); txt += "."; txt.Add_UInt32(_header.VersionMinor); txt += ")\r\n";
    txt += "Total Size  : "; txt.Add_UInt64(_totalSize); txt += " bytes\r\n";
    txt += "Permissions : "; AppendPerms(txt, _header.RequiredPermissions);
    txt += " ("; AppendHex32(txt, _header.RequiredPermissions); txt += ")\r\n";
    txt += "ContentHash : "; AppendHex64(txt, _header.ContentHash); txt += " (wyhash64)\r\n";
    if (_header.EntryFunctionIndex != kNoEntryIndex)
    {
      txt += "Entry Point : "; txt += _entryFuncName;
      txt += " (index "; txt.Add_UInt32(_header.EntryFunctionIndex); txt += ")\r\n";
    }
    else
    {
      txt += "Entry Point : <none / library>\r\n";
    }

    if (_hasCert)
    {
      txt += "\r\n[CERTIFICATE]\r\n";
      txt += certManifestBlock;
    }

    if (hasRsrc && !rsrcManifestBlock.IsEmpty())
    {
      txt += "\r\n[RESOURCES / .rsrc] ("; txt.Add_UInt32(rsrcEntryCount); txt += ")\r\n";
      txt += rsrcManifestBlock;
    }

    // Export signatures map from .rodata (RbcConstKind::ExportSig == 4)
    const Byte *cPtr = (const Byte *)constsBuf;
    const Byte *tPtr = (const Byte *)typesBuf;
    const Byte *fPtr = (const Byte *)fieldsBuf;

    if (_header.ImportCount > 0)
    {
      txt += "\r\n[IMPORTS] ("; txt.Add_UInt32(_header.ImportCount); txt += ")\r\n";
      const Byte *imPtr = (const Byte *)importsBuf;
      for (UInt32 i = 0; i < _header.ImportCount; i++)
      {
        const Byte *im = imPtr + (size_t)i * kImportDescSize;
        const UInt32 modOff = GetUi32(im + 0);
        const UInt32 symOff = GetUi32(im + 4);
        const UInt32 reqP   = GetUi32(im + 8);
        const UInt16 pCnt   = GetUi16(im + 12);
        txt += "  ["; txt.Add_UInt32(i); txt += "] ";
        txt += ReadStrTab(strBuf, modOff);
        txt += ".";
        txt += ReadStrTab(strBuf, symOff);
        txt += " (params="; txt.Add_UInt32(pCnt);
        if (reqP != 0)
        {
          txt += ", perm=";
          AppendPerms(txt, reqP);
        }
        txt += ")\r\n";
      }
    }

    if (_header.FunctionCount > 0)
    {
      txt += "\r\n[FUNCTIONS / .ldlsym] ("; txt.Add_UInt32(_header.FunctionCount); txt += ")\r\n";
      for (UInt32 i = 0; i < _header.FunctionCount; i++)
      {
        const Byte *fd = fnPtr + (size_t)i * kFuncDescSize;
        const UInt32 nameOff   = GetUi32(fd + 0);
        const UInt32 firstInsn = GetUi32(fd + 4);
        const UInt32 insnCount = GetUi32(fd + 8);
        const Byte   paramCnt  = fd[12];
        const Byte   regCnt    = fd[13];
        const Byte   isPublic  = fd[14];

        txt += "  ["; txt.Add_UInt32(i); txt += "] ";
        if (i == _header.EntryFunctionIndex) txt += "ENTRY  ";
        else if (isPublic != 0) txt += "EXPORT ";
        else txt += "LOCAL  ";
        txt += ReadStrTab(strBuf, nameOff);

        // Find ExportSig constant if present
        for (UInt32 k = 0; k < _header.ConstantCount; k++)
        {
          const Byte *cd = cPtr + (size_t)k * kConstDescSize;
          if (cd[0] == 4u)
          {
            const UInt64 raw = GetUi64(cd + 8);
            if ((UInt32)(raw >> 32) == i)
            {
              txt += " : ";
              txt += ReadStrTab(strBuf, (UInt32)(raw & 0xFFFFFFFFu));
              break;
            }
          }
        }
        txt += "  (params="; txt.Add_UInt32(paramCnt);
        txt += ", regs="; txt.Add_UInt32(regCnt);
        txt += ", insns="; txt.Add_UInt32(insnCount);
        txt += " @"; txt.Add_UInt32(firstInsn);
        txt += ")\r\n";
      }
    }

    if (_header.TypeCount > 0)
    {
      txt += "\r\n[TYPES] ("; txt.Add_UInt32(_header.TypeCount); txt += ")\r\n";
      for (UInt32 i = 0; i < _header.TypeCount; i++)
      {
        const Byte *td = tPtr + (size_t)i * kTypeDescSize;
        const UInt32 nameOff   = GetUi32(td + 0);
        const Byte   kind      = td[4];
        const UInt32 firstFld  = GetUi32(td + 8);
        const UInt32 fldCount  = GetUi32(td + 12);

        txt += "  ["; txt.Add_UInt32(i); txt += "] ";
        txt += GetTypeKindName(kind);
        txt += " ";
        txt += ReadStrTab(strBuf, nameOff);
        if (kind == 16u && fldCount > 0)
        {
          txt += " { ";
          for (UInt32 f = 0; f < fldCount && firstFld + f < _header.FieldCount; f++)
          {
            if (f > 0) txt += ", ";
            const Byte *fl = fPtr + (size_t)(firstFld + f) * kFieldDescSize;
            const UInt32 fNameOff = GetUi32(fl + 0);
            const UInt32 fTypeIdx = GetUi32(fl + 8);
            txt += ReadStrTab(strBuf, fNameOff);
            txt += ": ";
            if (fTypeIdx < _header.TypeCount)
              txt += ReadStrTab(strBuf, GetUi32(tPtr + (size_t)fTypeIdx * kTypeDescSize));
            else
            {
              txt += "type#";
              txt.Add_UInt32(fTypeIdx);
            }
          }
          txt += " }";
        }
        txt += "\r\n";
      }
    }

    CByteBuffer &vb = _virtualBufs.AddNew();
    vb.CopyFrom((const Byte *)(const char *)txt, txt.Len());

    CItem &it = _items.AddNew();
    it.Path = "MANIFEST.txt";
    it.Offset = 0;
    it.Size = vb.Size();
    it.Type = "MANIFEST";
    it.Characts = "VIRTUAL UTF-8";
    it.Comment = "Decoded Runner RBC binary manifest";
    it.VirtualBufIndex = (Int32)_virtualBufs.Size() - 1;
    it.IsVirtual = true;
  }

  return S_OK;
}

Z7_COM7F_IMF(CHandler::Open(IInStream *inStream,
    const UInt64 * /* maxCheckStartPosition */,
    IArchiveOpenCallback * /* openArchiveCallback */))
{
  COM_TRY_BEGIN
  Close();
  RINOK(Open2(inStream))
  _inStream = inStream;
  return S_OK;
  COM_TRY_END
}

Z7_COM7F_IMF(CHandler::Close())
{
  _totalSize = 0;
  _hasCert = false;
  _entryFuncName.Empty();
  _certSummary.Empty();
  _inStream.Release();
  _items.Clear();
  _virtualBufs.Clear();
  return S_OK;
}

Z7_COM7F_IMF(CHandler::GetNumberOfItems(UInt32 *numItems))
{
  *numItems = _items.Size();
  return S_OK;
}

Z7_COM7F_IMF(CHandler::Extract(const UInt32 *indices, UInt32 numItems,
    Int32 testMode, IArchiveExtractCallback *extractCallback))
{
  COM_TRY_BEGIN
  const bool allFilesMode = (numItems == (UInt32)(Int32)-1);
  if (allFilesMode)
    numItems = _items.Size();
  if (numItems == 0)
    return S_OK;

  UInt64 totalSize = 0;
  UInt32 i;
  for (i = 0; i < numItems; i++)
    totalSize += _items[allFilesMode ? i : indices[i]].Size;
  RINOK(extractCallback->SetTotal(totalSize))

  NCompress::CCopyCoderBase copyCoder;
  CMyComPtr2_Create<ICompressProgressInfo, CLocalProgress> lps;
  lps->Init(extractCallback, false);

  UInt64 currentItemSize = 0;
  for (i = 0;; i++, lps->InSize += currentItemSize)
  {
    CLocalProgress *lps2 = lps.ClsPtr();
    lps2->OutSize = lps2->InSize;
    RINOK(lps2->SetCur())
    if (i >= numItems)
      break;

    const Int32 askMode = testMode ?
        NExtract::NAskMode::kTest :
        NExtract::NAskMode::kExtract;
    const UInt32 index = allFilesMode ? i : indices[i];
    const CItem &item = _items[index];
    currentItemSize = item.Size;

    bool isOk = true;
    {
      CMyComPtr<ISequentialOutStream> outStream;
      RINOK(extractCallback->GetStream(index, &outStream, askMode))
      if (!testMode && !outStream)
        continue;
      RINOK(extractCallback->PrepareOperation(askMode))

      if (item.IsVirtual)
      {
        const CByteBuffer &vb = _virtualBufs[(unsigned)item.VirtualBufIndex];
        if (outStream && vb.Size() > 0)
          RINOK(WriteStream(outStream, (const Byte *)vb, vb.Size()))
      }
      else
      {
        RINOK(InStream_SeekSet(_inStream, item.Offset))
        RINOK(copyCoder.Code(_inStream, outStream, &currentItemSize, lps))
        isOk = (copyCoder.TotalSize == currentItemSize);
      }
    }
    RINOK(extractCallback->SetOperationResult(isOk ?
        NExtract::NOperationResult::kOK :
        NExtract::NOperationResult::kDataError))
  }
  return S_OK;
  COM_TRY_END
}

Z7_COM7F_IMF(CHandler::GetStream(UInt32 index, ISequentialInStream **stream))
{
  COM_TRY_BEGIN
  const CItem &item = _items[index];
  if (item.IsVirtual)
  {
    const CByteBuffer &vb = _virtualBufs[(unsigned)item.VirtualBufIndex];
    Create_BufInStream_WithNewBuffer(vb, stream);
    return S_OK;
  }
  return CreateLimitedInStream(_inStream, item.Offset, item.Size, stream);
  COM_TRY_END
}

Z7_COM7F_IMF(CHandler::AllowTail(Int32 allowTail))
{
  _allowTail = IntToBool(allowTail);
  return S_OK;
}

static const Byte k_Signature[] = {
  4, 'R', 'A', 'N', 0,
  4, 'L', 'D', 'L', 0,
  4, 'R', 'P', 'K', 0
};

REGISTER_ARC_I(
  "RAN", "ran ldl rpk", NULL, 0xB2,
  k_Signature,
  0,
  NArcInfoFlags::kMultiSignature |
  NArcInfoFlags::kPreArc,
  IsArc_Ran)

}}
