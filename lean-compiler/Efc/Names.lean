/-! The names of the compiled program: sanitized names (`sanitize_name`) and prefixes. -/

namespace Efc
namespace EF

def isPrefix (s p : String) : Bool := p.toList.isPrefixOf s.toList
def dropPrefix (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def isAlnum (c : Char) : Bool := c.isAlphanum

/-- `sanitize_name`, byte by byte. -/
def san (s : String) : String :=
  String.join (s.toList.map fun c =>
    if (c.toNat < 128 && isAlnum c) || c == '_' then c.toString
    else String.ofList (List.replicate (String.utf8ByteSize c.toString) '_'))

/-- A sanitized name of an obligation event (`Cau_…`, `Sup_…`): the compiler's own. -/
def reservedName (n : String) : Bool := isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_"

end EF
end Efc
