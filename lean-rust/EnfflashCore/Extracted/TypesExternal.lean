/- TRUSTED: the collections of `enfflash/core/src/coll.rs`. -/
import Aeneas
import EnfflashCore.Model
open EnfflashCore

abbrev coll.Set (R : Type) : Type := _root_.Set R
abbrev coll.Counts (R : Type) : Type := Model.Counts R
abbrev coll.Schedule (R : Type) : Type := Model.Schedule R
abbrev coll.Purged : Type := Model.Purged
abbrev coll.Changes (R : Type) : Type := Model.Changes R
abbrev coll.Rows (R : Type) : Type := Finset R
abbrev coll.Buckets (V : Type) (R : Type) : Type := Model.Buckets V R
abbrev coll.Stack (T : Type) : Type := Model.Stack T
abbrev coll.Groups (R : Type) (T : Type) : Type := Model.Groups R T
abbrev coll.Agenda (T : Type) : Type := Model.Agenda T
abbrev coll.Map (K : Type) (T : Type) : Type := Model.Map K T
