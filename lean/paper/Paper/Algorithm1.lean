/-
  Traces, enforcers and Algorithm 1 (§2.1, §2.3 of the paper) are OneEF's: `../../trusted/Spec/Enforcement.lean` (events,
  databases, enforcers, traces, Algorithm 1). Every file of the paper opens them with
  the same two lines:
    open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
    open EnfflashVerified.EfNew (Seq Trace runA)
-/
import trusted.Ef.Enforcer

namespace Paper

/-- The paper writes `Formula Voc`, `Term Voc` for a vocabulary `Voc`: OneEF's are over its names. -/
instance : CoeOut Draft.Vocabulary Draft.Names := ⟨Draft.Vocabulary.toNames⟩

end Paper
