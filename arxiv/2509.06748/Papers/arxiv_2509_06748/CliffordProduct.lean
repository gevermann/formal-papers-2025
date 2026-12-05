module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Jonsson,
   "Differential Geometry on Pointwise Affine Spaces", arXiv:2509.06748,
   https://arxiv.org/abs/2509.06748. Original paper copyright (c) 2025 Dan Jonsson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2509_06748.ProductRules
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

/-!
# Clifford Product Rule on Pointwise Affine Spaces

Formalization of the Clifford-algebra multiplication case of Proposition `\label{prop:p30-1}`
(Section 8.2, lines 1450–1460) of Dan Jonsson, *Differential Geometry on Pointwise Affine Spaces*
(`arXiv:2509.06748`). Isolated in a sibling module to avoid `TopologicalSpace` instance clashes
with `⋀[ℝ]^2 V` on `ExteriorAlgebra ℝ V`.

## Main declarations

* `Papers.arxiv_2509_06748.Affine.Pointwise.plainDeriv_cliffordMul`: plain derivative product
  rule for multiplication in `CliffordAlgebra (TauCeti.realCliffordForm r s)`.

## Source correspondence (`arXiv:2509.06748`)

* Section 8.2 (lines 1450–1460): `plainDeriv_cliffordMul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

/-- Plain derivative product rule for multiplication in a real Clifford algebra
`CliffordAlgebra (realCliffordForm r s)`. -/
theorem plainDeriv_cliffordMul {U VecU A : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup VecU] [Module ℝ VecU] [AddTorsor VecU A]
    (SA : PointwiseAffineSpace ℝ U VecU A) (r s : ℕ) {u : U}
    {vField wField : A → CliffordAlgebra (TauCeti.realCliffordForm r s)} {p : A}
    (hv : ∃ dv, HasPlainDerivAt SA u vField p dv)
    (hw : ∃ dw, HasPlainDerivAt SA u wField p dw) :
    plainDeriv SA u (fun q ↦ vField q * wField q) p =
      vField p * plainDeriv SA u wField p + plainDeriv SA u vField p * wField p := by
  simpa using plainDeriv_bilin SA
    (ContinuousLinearMap.mul ℝ (CliffordAlgebra (TauCeti.realCliffordForm r s))) hv hw

end Papers.arxiv_2509_06748.Affine.Pointwise
