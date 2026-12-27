#!/usr/bin/env python3
"""values_subst.py DIR: in the Lean that Aeneas made (DIR/Types.lean, DIR/Funs.lean), put the approved `Value` and `Funs`
(trusted/Spec/Values.lean) in the place of the translated ones. Refuses, and changes nothing, unless the translated
definitions are exactly the expected ones.
This script compares the translated `Value` and `Funs` with the expected texts below, not with trusted/Spec/Values.lean.
Lean compares those with Values.lean: Funs.lean only type-checks against Values.lean's `Value` and `Funs`.
So a changed Values.lean fails in `make proofs` (compiling Funs.lean), and not in extract.sh.
The translated `Str` holds an `alloc.rc.Rc (alloc.vec.Vec Std.U8)`; `alloc.rc.Rc T` is `T` (trusted/CollectionTypes.lean), so
this is the type of Values.lean's `Str (bytes : alloc.vec.Vec U8)`."""
import re, sys
d = sys.argv[1]
VALUE = '''@[discriminant isize]
inductive value.Value where
| Int : Std.I64 → value.Value
| Bool : _root_.Bool → value.Value
| Float : Std.U64 → value.Value
| Str : alloc.rc.Rc (alloc.vec.Vec Std.U8) → value.Value
'''
FUNS = '''structure tool.Funs (Self : Type) where
  call : Self → alloc.vec.Vec Std.U8 → alloc.vec.Vec value.Value → Result
    value.Value
  aggregate : Self → alloc.vec.Vec Std.U8 → Std.Usize → alloc.vec.Vec
    (alloc.vec.Vec value.Value) → Result (alloc.vec.Vec (alloc.vec.Vec
    value.Value))
'''
IMPORT = 'import EnfflashCore.Extracted.TypesExternal\n'
t = open(f'{d}/Types.lean').read()
f = open(f'{d}/Funs.lean').read()
for name, block in (('Value', VALUE), ('Funs', FUNS), ('the import', IMPORT)):
    if t.count(block) != 1:
        sys.exit(f'values_subst: the translated {name} is not the expected text; nothing changed')
t = t.replace(IMPORT, IMPORT + 'import trusted.Spec.Values\n')
t = t.replace(VALUE, 'abbrev value.Value := EnfflashVerified.Value\n')
t = t.replace(FUNS, 'abbrev tool.Funs := EnfflashVerified.Funs\n')
# a pattern cannot name a constructor through an abbreviation
f = re.sub(r'\bvalue\.Value\.(Int|Bool|Float|Str)\b', r'EnfflashVerified.Value.\1', f)
if re.search(r'\bvalue\.Value\.(Int|Bool|Float|Str)\b', t):
    sys.exit('values_subst: Types.lean names a constructor of Value; nothing changed')
open(f'{d}/Types.lean', 'w').write(t); open(f'{d}/Funs.lean', 'w').write(f)
