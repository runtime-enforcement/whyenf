/- TRUSTED: the collections of `enfflash/core/src/coll.rs`. -/
import Aeneas
import EnfflashCore.Model
open EnfflashCore

abbrev coll.Set (R : Type) : Type := _root_.Set R
abbrev coll.Counts (R : Type) : Type := Model.Counts R
abbrev coll.Schedule (R : Type) : Type := Model.Schedule R
abbrev coll.Purged : Type := Model.Purged
abbrev coll.Changes (R : Type) : Type := Model.Changes R
