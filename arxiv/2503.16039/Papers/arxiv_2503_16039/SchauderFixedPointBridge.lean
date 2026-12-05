module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Private-Import Bridge to `TauCeti.schauderFixedPoint_compactConvex`

Encapsulates `TauCeti.Analysis.Convex.SchauderFixedPoint` behind a private `import` so
downstream equilibrium modules do not load singular-homology and partition-of-unity `.olean`s
into memory.
-/

public section

namespace Papers.arxiv_2503_16039

/-- Bridge wrapper around `TauCeti.schauderFixedPoint_compactConvex` keeping
`TauCeti.Analysis.Convex.SchauderFixedPoint` private. -/
theorem schauderFixedPoint_compactConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C) (hne : C.Nonempty) (f : C(C, C)) :
    ∃ x, Function.IsFixedPt f x :=
  TauCeti.schauderFixedPoint_compactConvex hC hconv hne f

end Papers.arxiv_2503_16039

end
