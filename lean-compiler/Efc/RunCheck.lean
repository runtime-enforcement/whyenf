import Efc.Check

/-! Checks of the loaded program for the facts of its runs (a leaf module, run by
    `efc in-fragment`). -/

namespace Efc.RunCheck

/-- Every relation has a name. -/
def namesOk (l : Core.Loaded) : Bool := l.names.length == l.rels.length

end Efc.RunCheck
