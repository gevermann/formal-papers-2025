module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2510_07891.SignatureAction
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_07891.BranchwiseAuxiliary
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Principal-Symbol PDE Classification and Five-Branch 4D Signature Trichotomy

Formalizes the principal-symbol PDE classification of all five 4D signature branches in Section 3
of Miguel Bermudez, *Metric Signature as an Auxiliary Order Parameter: A Causal Viability
Criterion* (`arXiv:2510.07891v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_07891.metricBilin`, `Papers.arxiv_2510_07891.principalSymbol`:
  bilinear pairing $u \cdot H v$ and principal symbol $\xi \cdot H \xi$.
* `Papers.arxiv_2510_07891.IsEllipticSymbol`,
  `Papers.arxiv_2510_07891.IsHyperbolicAlong`,
  `Papers.arxiv_2510_07891.IsHyperbolicSymbol`,
  `Papers.arxiv_2510_07891.IsUltrahyperbolicSymbol`: principal-symbol PDE regimes, discriminant
  equivalence `isHyperbolicAlong_iff_discriminant_pos`, congruence invariance, and Sylvester
  reduction (`isEllipticSymbol_of_isHermitian_iff`, `isHyperbolicSymbol_of_isHermitian_iff`,
  `isUltrahyperbolicSymbol_of_isHermitian_iff`).
* `Papers.arxiv_2510_07891.metricMatrixAt`,
  `Papers.arxiv_2510_07891.sigNeg_signatureRep_eq`,
  `Papers.arxiv_2510_07891.signature_metricMatrixAt`,
  `Papers.arxiv_2510_07891.negInertia_metricMatrixAt_eq_signature_snd`,
  `Papers.arxiv_2510_07891.isEllipticSymbol_metricMatrixAt_iff`,
  `Papers.arxiv_2510_07891.isHyperbolicSymbol_metricMatrixAt_iff`,
  `Papers.arxiv_2510_07891.isUltrahyperbolicSymbol_metricMatrixAt_iff`: bridge connecting a
  smooth nondegenerate metric `ContMDiffNondegenerateMetric` in any tangent basis to its
  `g.signature x` inertia pair and canonical representative `signatureRep d (g.signature x).2`.
* `Papers.arxiv_2510_07891.isEllipticSymbol_signatureRep_four_zero`,
  `Papers.arxiv_2510_07891.isEllipticSymbol_signatureRep_four_four`,
  `Papers.arxiv_2510_07891.isHyperbolicSymbol_signatureRep_four_one`,
  `Papers.arxiv_2510_07891.isHyperbolicSymbol_signatureRep_four_three`,
  `Papers.arxiv_2510_07891.ultrahyperbolic_no_definite_hyperplane_four_two`,
  `Papers.arxiv_2510_07891.isUltrahyperbolicSymbol_signatureRep_four_two`,
  `Papers.arxiv_2510_07891.five_branch_pde_classification_at`: exact five-branch classification
  in 4D (elliptic on `(4, 0)` and `(0, 4)`, hyperbolic on `(3, 1)` and `(1, 3)`, and
  ultrahyperbolic on `(2, 2)` with indefinite 3D hyperplanes for every non-characteristic normal).

## Source correspondence

* Section 3 (`signature_order_parameter_note.tex`, lines 311–326).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open scoped ContDiff Finset Matrix

/-! ### 1. Principal Symbol, PDE Regimes, and Congruence Invariance -/

section PrincipalSymbol

variable {d : ℕ}

/-- Symmetric-matrix bilinear pairing `u ⬝ᵥ (H *ᵥ v)` on `Fin d → ℝ`. -/
def metricBilin (H : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ (H *ᵥ v)

/-- Unfolding formula for `metricBilin`. -/
theorem metricBilin_def (H : Matrix (Fin d) (Fin d) ℝ) :
    metricBilin H = fun u v ↦ u ⬝ᵥ (H *ᵥ v) := by rfl

@[simp]
theorem metricBilin_apply (H : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    metricBilin H u v = u ⬝ᵥ (H *ᵥ v) := by rfl

/-- Double-sum expansion of `metricBilin`. -/
theorem metricBilin_eq_sum (H : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    metricBilin H u v = ∑ i : Fin d, ∑ j : Fin d, H i j * u i * v j := by
  rw [metricBilin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of `metricBilin` for symmetric matrices `H.IsSymm`. -/
theorem metricBilin_comm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (u v : Fin d → ℝ) :
    metricBilin H u v = metricBilin H v u := by
  simp only [metricBilin_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

/-- Principal symbol `ξ ⬝ᵥ (H *ᵥ ξ)` of the second-order operator associated with `H`. -/
def principalSymbol (H : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ξ ⬝ᵥ (H *ᵥ ξ)

/-- Unfolding formula for `principalSymbol`. -/
theorem principalSymbol_def (H : Matrix (Fin d) (Fin d) ℝ) :
    principalSymbol H = fun ξ ↦ ξ ⬝ᵥ (H *ᵥ ξ) := by rfl

@[simp]
theorem principalSymbol_apply (H : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    principalSymbol H ξ = ξ ⬝ᵥ (H *ᵥ ξ) := by rfl

/-- Relation between `principalSymbol` and `metricBilin`. -/
theorem principalSymbol_eq_metricBilin (H : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    principalSymbol H ξ = metricBilin H ξ ξ := by rfl

/-- The principal symbol vanishes at the zero covector. -/
theorem principalSymbol_zero (H : Matrix (Fin d) (Fin d) ℝ) :
    principalSymbol H 0 = 0 := by
  simp [principalSymbol_apply]

/-- Quadratic homogeneity of `principalSymbol` under scalar multiplication. -/
theorem principalSymbol_smul (H : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (ξ : Fin d → ℝ) :
    principalSymbol H (c • ξ) = c ^ 2 * principalSymbol H ξ := by
  simp only [principalSymbol_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- Quadratic expansion of `principalSymbol` on sums for symmetric `H`. -/
theorem principalSymbol_add {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : Fin d → ℝ) :
    principalSymbol H (u + v) =
      principalSymbol H u + 2 * (u ⬝ᵥ (H *ᵥ v)) + principalSymbol H v := by
  have hcomm : v ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (H *ᵥ v) := (metricBilin_comm hH u v).symm
  simp only [principalSymbol_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  linarith

/-- Diagonal evaluation of `principalSymbol` on `signatureRep d p`. -/
theorem principalSymbol_signatureRep (d p : ℕ) (ξ : Fin d → ℝ) :
    principalSymbol (signatureRep d p) ξ =
      ∑ i : Fin d, (if i.val < p then -(ξ i ^ 2) else ξ i ^ 2) := by
  rw [principalSymbol_apply, signatureRep_def, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mulVec_diagonal, signatureDiag_apply]; split_ifs <;> ring

/-- Bilinear evaluation of `metricBilin` on `signatureRep d p`. -/
theorem metricBilin_signatureRep (d p : ℕ) (u v : Fin d → ℝ) :
    metricBilin (signatureRep d p) u v =
      ∑ i : Fin d, (if i.val < p then -(u i * v i) else u i * v i) := by
  rw [metricBilin_apply, signatureRep_def, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mulVec_diagonal, signatureDiag_apply]; split_ifs <;> ring

/-- Ellipticity of a real quadratic symbol: definite (either everywhere strictly positive or
everywhere strictly negative on nonzero covectors). -/
def IsEllipticSymbol (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ ξ ≠ 0, 0 < principalSymbol H ξ) ∨ (∀ ξ ≠ 0, principalSymbol H ξ < 0)

/-- Characterization of `IsEllipticSymbol`. -/
theorem isEllipticSymbol_iff (H : Matrix (Fin d) (Fin d) ℝ) :
    IsEllipticSymbol H ↔
      (∀ ξ ≠ 0, 0 < principalSymbol H ξ) ∨ (∀ ξ ≠ 0, principalSymbol H ξ < 0) := by rfl

/-- Hyperbolicity of `H` along covector normal `n`: `n` is non-characteristic and the
`H`-orthogonal hyperplane `n ⬝ᵥ (H *ᵥ ξ) = 0` is nontrivial and definite with opposite sign
to `principalSymbol H n`. -/
def IsHyperbolicAlong (H : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℝ) : Prop :=
  principalSymbol H n ≠ 0 ∧
    (∃ ξ₀, n ⬝ᵥ (H *ᵥ ξ₀) = 0 ∧ ξ₀ ≠ 0) ∧
    ∀ ξ, n ⬝ᵥ (H *ᵥ ξ) = 0 → ξ ≠ 0 → principalSymbol H n * principalSymbol H ξ < 0

/-- Characterization of `IsHyperbolicAlong`. -/
theorem isHyperbolicAlong_iff (H : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℝ) :
    IsHyperbolicAlong H n ↔
      principalSymbol H n ≠ 0 ∧
        (∃ ξ₀, n ⬝ᵥ (H *ᵥ ξ₀) = 0 ∧ ξ₀ ≠ 0) ∧
        ∀ ξ, n ⬝ᵥ (H *ᵥ ξ) = 0 → ξ ≠ 0 → principalSymbol H n * principalSymbol H ξ < 0 := by rfl

/-- Hyperbolicity of `H`: existence of a hyperbolic normal `n`. -/
def IsHyperbolicSymbol (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ n, IsHyperbolicAlong H n

/-- Characterization of `IsHyperbolicSymbol`. -/
theorem isHyperbolicSymbol_iff (H : Matrix (Fin d) (Fin d) ℝ) :
    IsHyperbolicSymbol H ↔ ∃ n, IsHyperbolicAlong H n := by rfl

/-- Ultrahyperbolicity of `H`: nondegenerate and neither elliptic nor hyperbolic. -/
def IsUltrahyperbolicSymbol (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsUnit H.det ∧ ¬ IsEllipticSymbol H ∧ ¬ IsHyperbolicSymbol H

/-- Characterization of `IsUltrahyperbolicSymbol`. -/
theorem isUltrahyperbolicSymbol_iff (H : Matrix (Fin d) (Fin d) ℝ) :
    IsUltrahyperbolicSymbol H ↔
      IsUnit H.det ∧ ¬ IsEllipticSymbol H ∧ ¬ IsHyperbolicSymbol H := by rfl

/-- An elliptic symbol cannot be hyperbolic. -/
theorem not_isHyperbolicSymbol_of_isEllipticSymbol {H : Matrix (Fin d) (Fin d) ℝ}
    (hE : IsEllipticSymbol H) : ¬ IsHyperbolicSymbol H := by
  rintro ⟨n, hn_ne, ⟨ξ₀, hortho, hξ₀_ne⟩, hall⟩
  have hn0 : n ≠ 0 := fun h ↦ hn_ne (by rw [h, principalSymbol_zero])
  have hprod := hall ξ₀ hortho hξ₀_ne
  rcases hE with h | h <;> nlinarith [h n hn0, h ξ₀ hξ₀_ne]

/-- Characteristic quadratic expansion `principalSymbol H (ξ + t • n)` in `t`. -/
theorem principalSymbol_charQuad {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (ξ n : Fin d → ℝ) (t : ℝ) :
    principalSymbol H (ξ + t • n) =
      principalSymbol H n * t ^ 2 + (2 * (n ⬝ᵥ (H *ᵥ ξ))) * t + principalSymbol H ξ := by
  have hcomm : ξ ⬝ᵥ (H *ᵥ n) = n ⬝ᵥ (H *ᵥ ξ) := metricBilin_comm hH ξ n
  rw [principalSymbol_add hH ξ (t • n), principalSymbol_smul]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hcomm]; ring

/-- Quarter-discriminant identity for the characteristic quadratic
`t ↦ principalSymbol H (ξ + t • n)`. -/
theorem discriminant_charQuad_eq (H : Matrix (Fin d) (Fin d) ℝ) (n ξ : Fin d → ℝ) :
    (2 * (n ⬝ᵥ (H *ᵥ ξ))) ^ 2 - 4 * principalSymbol H n * principalSymbol H ξ =
      4 * ((n ⬝ᵥ (H *ᵥ ξ)) ^ 2 - principalSymbol H n * principalSymbol H ξ) := by
  ring

private lemma exists_not_smul_of_two_le (hd : 2 ≤ d) (n : Fin d → ℝ) :
    ∃ η : Fin d → ℝ, ∀ c : ℝ, η ≠ c • n := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  by_cases h0 : n i₀ = 0
  · exact ⟨Pi.single i₀ 1, fun c hc ↦ by have := congrFun hc i₀; simp [h0] at this⟩
  · refine ⟨Pi.single i₁ 1, fun c hc ↦ ?_⟩
    have hc0 := congrFun hc i₀
    rw [Pi.single_eq_of_ne hne, Pi.smul_apply, smul_eq_mul] at hc0
    have hc1 := congrFun hc i₁
    simp [(mul_eq_zero.mp hc0.symm).resolve_right h0] at hc1

/-- **Characteristic discriminant equivalence.** For symmetric `H`, dimension `2 ≤ d`, and
non-characteristic `n`, `IsHyperbolicAlong H n` holds if and only if for every covector `ξ` not
collinear with `n`, the characteristic quadratic `t ↦ principalSymbol H (ξ + t • n)` has
strictly positive discriminant (two distinct real roots). -/
theorem isHyperbolicAlong_iff_discriminant_pos (hd : 2 ≤ d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    {n : Fin d → ℝ} (hn : principalSymbol H n ≠ 0) :
    IsHyperbolicAlong H n ↔
      ∀ ξ : Fin d → ℝ, (∀ c : ℝ, ξ ≠ c • n) →
        0 < (n ⬝ᵥ (H *ᵥ ξ)) ^ 2 - principalSymbol H n * principalSymbol H ξ := by
  have hcomb (v : Fin d → ℝ) (t : ℝ) :
      n ⬝ᵥ (H *ᵥ (v + t • n)) = n ⬝ᵥ (H *ᵥ v) + t * principalSymbol H n := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      principalSymbol_apply]
  constructor
  · rintro ⟨_, _, hhyp⟩ ξ hξ
    set t₀ : ℝ := -(n ⬝ᵥ (H *ᵥ ξ)) / principalSymbol H n
    have hξ'_ne : ξ + t₀ • n ≠ 0 := fun h0 ↦ hξ (-t₀) <| by
      have := congrArg (fun v ↦ v - t₀ • n) h0
      simpa [neg_smul, sub_eq_add_neg] using this
    have hξ'_ortho : n ⬝ᵥ (H *ᵥ (ξ + t₀ • n)) = 0 := by
      rw [hcomb]; dsimp only [t₀]; field_simp [hn]; ring
    have hlt := hhyp (ξ + t₀ • n) hξ'_ortho hξ'_ne
    have hexp := principalSymbol_charQuad hH ξ n t₀
    have hid : principalSymbol H n * principalSymbol H (ξ + t₀ • n) =
        principalSymbol H n * principalSymbol H ξ - (n ⬝ᵥ (H *ᵥ ξ)) ^ 2 := by
      rw [hexp]; dsimp only [t₀]; field_simp [hn]; ring
    linarith
  · intro hdisc
    refine ⟨hn, ?_, fun ξ hortho hne ↦ ?_⟩
    · obtain ⟨η, hη⟩ := exists_not_smul_of_two_le hd n
      set c₀ : ℝ := (n ⬝ᵥ (H *ᵥ η)) / principalSymbol H n
      refine ⟨η + (-c₀) • n, ?_, fun h0 ↦
        hη c₀ (sub_eq_zero.mp (by simpa [neg_smul, sub_eq_add_neg] using h0))⟩
      rw [hcomb]; dsimp only [c₀]; field_simp [hn]; ring
    · have hnot : ∀ c : ℝ, ξ ≠ c • n := fun c hc ↦ by
        have hdot : n ⬝ᵥ (H *ᵥ ξ) = c * principalSymbol H n := by
          rw [hc, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, principalSymbol_apply]
        rw [hortho] at hdot
        exact hne (by rw [hc, (mul_eq_zero.mp hdot.symm).resolve_right hn, zero_smul])
      have hpos := hdisc ξ hnot
      rw [hortho] at hpos
      linarith

/-- Congruence invariance of `metricBilin`: replacing `H` by `S * H * Sᵀ` acts on inputs by
`Sᵀ *ᵥ ·`. -/
theorem metricBilin_congr (S H : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    metricBilin (S * H * Sᵀ) u v = metricBilin H (Sᵀ *ᵥ u) (Sᵀ *ᵥ v) := by
  simp only [metricBilin_apply]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Congruence invariance of `principalSymbol`. -/
theorem principalSymbol_congr (S H : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    principalSymbol (S * H * Sᵀ) ξ = principalSymbol H (Sᵀ *ᵥ ξ) :=
  metricBilin_congr S H ξ ξ

private lemma transpose_mulVec_eq_zero_iff {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) (ξ : Fin d → ℝ) :
    Sᵀ *ᵥ ξ = 0 ↔ ξ = 0 := by
  have hST : Sᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hS.ne_zero
  exact ⟨fun h ↦ by_contra fun hne ↦ hST (Matrix.exists_mulVec_eq_zero_iff.mp ⟨ξ, hne, h⟩),
    by rintro rfl; simp⟩

private lemma transpose_mulVec_surjective {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) :
    Function.Surjective (Sᵀ.mulVec) := by
  have hST : IsUnit Sᵀ.det := by simpa only [Matrix.det_transpose] using hS
  exact fun η ↦ ⟨Sᵀ⁻¹ *ᵥ η, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Sᵀ hST,
    Matrix.one_mulVec]⟩

/-- Congruence invariance of `IsEllipticSymbol`. -/
theorem isEllipticSymbol_congruence_iff {S H : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    IsEllipticSymbol (S * H * Sᵀ) ↔ IsEllipticSymbol H := by
  have hsurj := transpose_mulVec_surjective hS
  have hinj := transpose_mulVec_eq_zero_iff hS
  have step (P : (Fin d → ℝ) → Prop) : (∀ ξ ≠ 0, P (Sᵀ *ᵥ ξ)) ↔ ∀ η ≠ 0, P η :=
    ⟨fun h η hη ↦ by
      obtain ⟨ξ, rfl⟩ := hsurj η
      exact h ξ (fun e ↦ hη (by rw [e, Matrix.mulVec_zero])),
     fun h ξ hξ ↦ h _ (fun e ↦ hξ ((hinj ξ).mp e))⟩
  simp only [isEllipticSymbol_iff, principalSymbol_congr]
  exact or_congr (step (fun v ↦ 0 < principalSymbol H v))
    (step (fun v ↦ principalSymbol H v < 0))

/-- Congruence invariance of `IsHyperbolicAlong`. -/
theorem isHyperbolicAlong_congruence_iff {S H : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det)
    (n : Fin d → ℝ) :
    IsHyperbolicAlong (S * H * Sᵀ) n ↔ IsHyperbolicAlong H (Sᵀ *ᵥ n) := by
  have hsurj := transpose_mulVec_surjective hS
  have hinj := transpose_mulVec_eq_zero_iff hS
  simp only [isHyperbolicAlong_iff, principalSymbol_congr]
  have hdot (ξ : Fin d → ℝ) :
      n ⬝ᵥ ((S * H * Sᵀ) *ᵥ ξ) = (Sᵀ *ᵥ n) ⬝ᵥ (H *ᵥ (Sᵀ *ᵥ ξ)) :=
    metricBilin_congr S H n ξ
  simp_rw [hdot]
  refine ⟨fun ⟨hn, ⟨ξ₀, h₀, hne⟩, hall⟩ ↦ ⟨hn, ⟨Sᵀ *ᵥ ξ₀, h₀, fun e ↦ hne ((hinj _).mp e)⟩,
    fun η hη hηe ↦ by
      obtain ⟨ξ, rfl⟩ := hsurj η
      exact hall ξ hη (fun e ↦ hηe (by rw [e]; simp))⟩,
    fun ⟨hn, ⟨η₀, h₀, hne⟩, hall⟩ ↦ by
      obtain ⟨ξ₀, rfl⟩ := hsurj η₀
      exact ⟨hn, ⟨ξ₀, h₀, fun e ↦ hne (by rw [e]; simp)⟩,
        fun ξ hξ hξe ↦ hall _ hξ (fun e ↦ hξe ((hinj _).mp e))⟩⟩

/-- Congruence invariance of `IsHyperbolicSymbol`. -/
theorem isHyperbolicSymbol_congruence_iff {S H : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    IsHyperbolicSymbol (S * H * Sᵀ) ↔ IsHyperbolicSymbol H := by
  have hsurj := transpose_mulVec_surjective hS
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨Sᵀ *ᵥ n, (isHyperbolicAlong_congruence_iff hS n).mp hn⟩,
    fun ⟨n, hn⟩ ↦ by
      obtain ⟨m, rfl⟩ := hsurj n
      exact ⟨m, (isHyperbolicAlong_congruence_iff hS m).mpr hn⟩⟩

/-- Congruence invariance of `IsUltrahyperbolicSymbol`. -/
theorem isUltrahyperbolicSymbol_congruence_iff {S H : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) :
    IsUltrahyperbolicSymbol (S * H * Sᵀ) ↔ IsUltrahyperbolicSymbol H := by
  have hdet : IsUnit (S * H * Sᵀ).det ↔ IsUnit H.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    simp [hS.ne_zero]
  simp only [isUltrahyperbolicSymbol_iff, hdet, isEllipticSymbol_congruence_iff hS,
    isHyperbolicSymbol_congruence_iff hS]

/-- Via `exists_sylvester_factorization`, every invertible symmetric matrix has the same ellipticity
status as its Sylvester canonical representative `signatureRep d hH.negInertia`. -/
theorem isEllipticSymbol_of_isHermitian_iff {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : Matrix.IsHermitian H) (hdet : IsUnit H.det) :
    IsEllipticSymbol H ↔ IsEllipticSymbol (signatureRep d (Matrix.IsHermitian.negInertia hH)) := by
  obtain ⟨S, hS, hEq⟩ := exists_sylvester_factorization hH hdet
  (conv_lhs => rw [← hEq]); exact isEllipticSymbol_congruence_iff hS

/-- Via `exists_sylvester_factorization`, every invertible symmetric matrix has the same
hyperbolicity status as `signatureRep d hH.negInertia`. -/
theorem isHyperbolicSymbol_of_isHermitian_iff {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : Matrix.IsHermitian H) (hdet : IsUnit H.det) :
    IsHyperbolicSymbol H ↔
      IsHyperbolicSymbol (signatureRep d (Matrix.IsHermitian.negInertia hH)) := by
  obtain ⟨S, hS, hEq⟩ := exists_sylvester_factorization hH hdet
  (conv_lhs => rw [← hEq]); exact isHyperbolicSymbol_congruence_iff hS

/-- Via `exists_sylvester_factorization`, every invertible symmetric matrix has the same
ultrahyperbolicity status as `signatureRep d hH.negInertia`. -/
theorem isUltrahyperbolicSymbol_of_isHermitian_iff {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : Matrix.IsHermitian H) (hdet : IsUnit H.det) :
    IsUltrahyperbolicSymbol H ↔
      IsUltrahyperbolicSymbol (signatureRep d (Matrix.IsHermitian.negInertia hH)) := by
  obtain ⟨S, hS, hEq⟩ := exists_sylvester_factorization hH hdet
  (conv_lhs => rw [← hEq]); exact isUltrahyperbolicSymbol_congruence_iff hS

end PrincipalSymbol

/-! ### 2. `ContMDiffNondegenerateMetric` Pseudo-Orthonormal Bridge -/

/-- Positive and negative inertia indices of `signatureRep d p` when `p ≤ d`. -/
theorem sigNeg_signatureRep_eq {d p : ℕ} (hp : p ≤ d) :
    sigNeg (signatureRep d p).toQuadraticForm' = p ∧
      sigPos (signatureRep d p).toQuadraticForm' = d - p := by
  let Q : QuadraticForm ℝ (Fin d → ℝ) := (signatureRep d p).toQuadraticForm'
  have hQ_apply (v : Fin d → ℝ) :
      Q v = ∑ i : Fin d, (if i.val < p then -(v i ^ 2) else v i ^ 2) := by
    rw [← principalSymbol_signatureRep d p v, principalSymbol_apply, Matrix.toQuadraticForm'_apply]
  have hQ_polar (u v : Fin d → ℝ) :
      QuadraticMap.polar Q u v = 2 * metricBilin (signatureRep d p) u v := by
    simp only [QuadraticMap.polar, hQ_apply, metricBilin_signatureRep, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hQ_nd : Q.Nondegenerate :=
    QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot <|
      (Submodule.eq_bot_iff _).mpr fun v hv ↦ funext fun i ↦ by
        have h0 : QuadraticMap.polar Q v (Pi.single i 1) = 0 := by
          simpa only [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply]
            using LinearMap.congr_fun hv (Pi.single i 1)
        rw [hQ_polar, metricBilin_signatureRep, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero, neg_zero, ite_self])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
        simp only [Pi.single_eq_same, mul_one, mul_eq_zero] at h0
        have h1 := h0.resolve_left (by norm_num)
        dsimp only [Pi.zero_apply]; split_ifs at h1 <;> linarith
  let A : Subspace ℝ (Fin d → ℝ) :=
    { carrier := {v | ∀ i : Fin d, p ≤ i.val → v i = 0}, zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun _ _ ha i hi ↦ by simp [ha i hi] }
  let B : Subspace ℝ (Fin d → ℝ) :=
    { carrier := {v | ∀ i : Fin d, i.val < p → v i = 0}, zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun _ _ ha i hi ↦ by simp [ha i hi] }
  have hAB : IsCompl A B := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨(Submodule.eq_bot_iff _).mpr fun v ⟨hvA, hvB⟩ ↦ funext fun i ↦ ?_,
      Submodule.eq_top_iff'.mpr fun v ↦ Submodule.mem_sup.mpr
        ⟨fun i ↦ if i.val < p then v i else 0,
         fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi),
         fun i ↦ if i.val < p then 0 else v i,
         fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h,
         funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> ring⟩⟩
    by_cases hi : i.val < p <;> [exact hvB i hi; exact hvA i (not_lt.mp hi)]
  have hA_negDef : ((-Q).restrict A).PosDef := fun ⟨v, hv⟩ hv0 ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hv0 (Subtype.ext h))
    have hip : i.val < p := by by_contra hge; exact hi (hv i (not_lt.mp hge))
    rw [QuadraticMap.restrict_apply, neg_apply, hQ_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j.val < p <;> [simp [hj, sq_nonneg]; simp [hv j (not_lt.mp hj)]]
    · simp only [ite_eq_left_iff.mpr (fun hn ↦ absurd hip hn), neg_neg]; exact sq_pos_of_ne_zero hi
  have hB_nonneg : ∀ x ∈ B, 0 ≤ Q x := fun x hx ↦ by
    rw [hQ_apply]; refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hj : j.val < p <;> [simp [hx j hj]; simp [hj, sq_nonneg]]
  let eA : A ≃ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun v j ↦ v.1 ⟨j.val, lt_of_lt_of_le j.isLt hp⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨fun i ↦ if h : i.val < p then w ⟨i.val, h⟩ else 0,
        fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i.val < p <;> simp only [h, ↓reduceDIte]
        exact (hv i (not_lt.mp h)).symm
      right_inv := fun w ↦ by ext j; simp only [j.isLt, ↓reduceDIte] }
  have hsigNeg : sigNeg Q = p := by
    rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB hA_negDef hB_nonneg,
      LinearEquiv.finrank_eq eA, Module.finrank_pi, Fintype.card_fin]
  have hsum : sigPos Q + sigNeg Q = d := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ_nd
  change sigNeg Q = p ∧ sigPos Q = d - p
  exact ⟨hsigNeg, by omega⟩

section MetricBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_m : Type*} [TopologicalSpace H_m] {I : ModelWithCorners ℝ E H_m}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_m M] [IsManifold I ∞ M]
  (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Coordinate matrix of a `ContMDiffNondegenerateMetric` at `x : M` in a tangent basis
`b : Module.Basis (Fin d) ℝ (TangentSpace I x)`. -/
def metricMatrixAt (x : M) {d : ℕ} (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ g x (b i) (b j)

/-- Unfolding formula for `metricMatrixAt`. -/
theorem metricMatrixAt_def (x : M) {d : ℕ} (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    metricMatrixAt g x b = Matrix.of fun i j ↦ g x (b i) (b j) := by rfl

/-- Entrywise evaluation of `metricMatrixAt`. -/
@[simp]
theorem metricMatrixAt_apply (x : M) {d : ℕ} (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    (i j : Fin d) :
    metricMatrixAt g x b i j = g x (b i) (b j) := by rfl

private lemma metricMatrixAt_eq_toMatrix (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    metricMatrixAt g x b = LinearMap.BilinForm.toMatrix b (g x).toBilinForm := by
  ext i j; rw [metricMatrixAt_apply, LinearMap.BilinForm.toMatrix_apply]; rfl

/-- The coordinate matrix of a smooth nondegenerate metric is symmetric. -/
theorem metricMatrixAt_isSymm (x : M) {d : ℕ} (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    (metricMatrixAt g x b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, metricMatrixAt_apply]
  exact g.apply_comm x (b j) (b i)

/-- The coordinate matrix of a smooth nondegenerate metric is Hermitian. -/
theorem metricMatrixAt_isHermitian (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    Matrix.IsHermitian (metricMatrixAt g x b) :=
  metricMatrixAt_isSymm g x b

/-- The coordinate matrix of a smooth nondegenerate metric is invertible. -/
theorem isUnit_det_metricMatrixAt (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    IsUnit (metricMatrixAt g x b).det := by
  rw [isUnit_iff_ne_zero, metricMatrixAt_eq_toMatrix g x b]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (g.nondegenerate x)

/-- Evaluation of `g x` in basis `b` via `metricBilin (metricMatrixAt g x b)`. -/
theorem metricMatrixAt_eval (x : M) {d : ℕ} (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    g x u v = metricBilin (metricMatrixAt g x b) (b.repr u) (b.repr v) := by
  rw [metricBilin_apply, metricMatrixAt_eq_toMatrix g x b]
  exact (g x).toBilinForm.apply_eq_dotProduct_toMatrix_mulVec b u v

/-- The quadratic-form inertia indices of `metricMatrixAt g x b` agree with `(g.signature x).2`
and `(g.signature x).1` for any basis `b`. -/
theorem signature_metricMatrixAt (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    sigNeg (metricMatrixAt g x b).toQuadraticForm' = (g.signature x).2 ∧
      sigPos (metricMatrixAt g x b).toQuadraticForm' = (g.signature x).1 := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) := (g x).toBilinForm
  have hequiv : (metricMatrixAt g x b).toQuadraticForm'.Equivalent B.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := b.equivFun.symm, map_app' := fun v ↦ ?_ }⟩
    rw [Matrix.toQuadraticForm'_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      metricMatrixAt_eq_toMatrix g x b]
    exact (B.dotProduct_toMatrix_mulVec b v v).symm
  exact ⟨hequiv.sigNeg_eq.trans (g.signature_snd x).symm,
    hequiv.sigPos_eq.trans (g.signature_fst x).symm⟩

/-- The Hermitian negative inertia of `metricMatrixAt g x b` equals `(g.signature x).2`. -/
theorem negInertia_metricMatrixAt_eq_signature_snd (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    Matrix.IsHermitian.negInertia (metricMatrixAt_isHermitian g x b) = (g.signature x).2 := by
  set hH := metricMatrixAt_isHermitian g x b
  set p := Matrix.IsHermitian.negInertia hH
  have hp_le : p ≤ d := by
    have hsum := Matrix.IsHermitian.posInertia_add_negInertia_add_nullity hH
    rw [Fintype.card_fin] at hsum; omega
  obtain ⟨S, hS, hEq⟩ := exists_sylvester_factorization hH (isUnit_det_metricMatrixAt g x b)
  have hequiv : (metricMatrixAt g x b).toQuadraticForm'.Equivalent
      (signatureRep d p).toQuadraticForm' := by
    rw [← hEq]; exact ⟨Matrix.isometryEquivCongr hS (signatureRep d p)⟩
  calc p = sigNeg (signatureRep d p).toQuadraticForm' := (sigNeg_signatureRep_eq hp_le).1.symm
    _ = sigNeg (metricMatrixAt g x b).toQuadraticForm' := hequiv.sigNeg_eq.symm
    _ = (g.signature x).2 := (signature_metricMatrixAt g x b).1

/-- Ellipticity of `metricMatrixAt g x b` reduces to `signatureRep d (g.signature x).2`. -/
theorem isEllipticSymbol_metricMatrixAt_iff (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    IsEllipticSymbol (metricMatrixAt g x b) ↔
      IsEllipticSymbol (signatureRep d (g.signature x).2) := by
  rw [← negInertia_metricMatrixAt_eq_signature_snd g x b]
  exact isEllipticSymbol_of_isHermitian_iff (metricMatrixAt_isHermitian g x b)
    (isUnit_det_metricMatrixAt g x b)

/-- Hyperbolicity of `metricMatrixAt g x b` reduces to `signatureRep d (g.signature x).2`. -/
theorem isHyperbolicSymbol_metricMatrixAt_iff (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    IsHyperbolicSymbol (metricMatrixAt g x b) ↔
      IsHyperbolicSymbol (signatureRep d (g.signature x).2) := by
  rw [← negInertia_metricMatrixAt_eq_signature_snd g x b]
  exact isHyperbolicSymbol_of_isHermitian_iff (metricMatrixAt_isHermitian g x b)
    (isUnit_det_metricMatrixAt g x b)

/-- Ultrahyperbolicity of `metricMatrixAt g x b` reduces to `signatureRep d (g.signature x).2`. -/
theorem isUltrahyperbolicSymbol_metricMatrixAt_iff (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x)) :
    IsUltrahyperbolicSymbol (metricMatrixAt g x b) ↔
      IsUltrahyperbolicSymbol (signatureRep d (g.signature x).2) := by
  rw [← negInertia_metricMatrixAt_eq_signature_snd g x b]
  exact isUltrahyperbolicSymbol_of_isHermitian_iff (metricMatrixAt_isHermitian g x b)
    (isUnit_det_metricMatrixAt g x b)

end MetricBridge

/-! ### 3. Exact Five-Branch 4D Classification -/

section FiveBranchClassification

private lemma principalSymbol_signatureRep_four (p : ℕ) (ξ : Fin 4 → ℝ) :
    principalSymbol (signatureRep 4 p) ξ =
      (if 0 < p then -(ξ 0 ^ 2) else ξ 0 ^ 2) + (if 1 < p then -(ξ 1 ^ 2) else ξ 1 ^ 2) +
      (if 2 < p then -(ξ 2 ^ 2) else ξ 2 ^ 2) + (if 3 < p then -(ξ 3 ^ 2) else ξ 3 ^ 2) := by
  rw [principalSymbol_signatureRep, Fin.sum_univ_four]; rfl

private lemma metricBilin_signatureRep_four (p : ℕ) (u v : Fin 4 → ℝ) :
    metricBilin (signatureRep 4 p) u v =
      (if 0 < p then -(u 0 * v 0) else u 0 * v 0) +
      (if 1 < p then -(u 1 * v 1) else u 1 * v 1) +
      (if 2 < p then -(u 2 * v 2) else u 2 * v 2) +
      (if 3 < p then -(u 3 * v 3) else u 3 * v 3) := by
  rw [metricBilin_signatureRep, Fin.sum_univ_four]; rfl

private lemma fin4_ne_zero_iff (ξ : Fin 4 → ℝ) :
    ξ ≠ 0 ↔ ξ 0 ≠ 0 ∨ ξ 1 ≠ 0 ∨ ξ 2 ≠ 0 ∨ ξ 3 ≠ 0 :=
  ⟨fun hne ↦ by_contra fun h ↦ by
     push Not at h; exact hne (funext fun i ↦ by fin_cases i <;> simp [h]),
   by rintro (h | h | h | h) rfl <;> simp at h⟩

private lemma sum_four_sq_pos {a b c d : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rcases h with h | h | h | h <;>
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The `(0, 4)` Euclidean branch (`signatureRep 4 0`, positive definite) is elliptic. -/
theorem isEllipticSymbol_signatureRep_four_zero : IsEllipticSymbol (signatureRep 4 0) :=
  Or.inl fun ξ hξ ↦ by
    rw [principalSymbol_signatureRep_four]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact sum_four_sq_pos ((fin4_ne_zero_iff ξ).mp hξ)

/-- The `(4, 0)` Euclidean branch (`signatureRep 4 4`, negative definite) is elliptic. -/
theorem isEllipticSymbol_signatureRep_four_four : IsEllipticSymbol (signatureRep 4 4) :=
  Or.inr fun ξ hξ ↦ by
    rw [principalSymbol_signatureRep_four]
    have hpos := sum_four_sq_pos ((fin4_ne_zero_iff ξ).mp hξ)
    norm_num; linarith

/-- The `(1, 3)` Lorentzian representative `signatureRep 4 1` is hyperbolic along `e₀`. -/
theorem isHyperbolicAlong_signatureRep_four_one :
    IsHyperbolicAlong (signatureRep 4 1) (Pi.single 0 1) := by
  refine ⟨?_, ⟨Pi.single 1 1, ?_, by simp⟩, fun ξ hortho hξ ↦ ?_⟩
  · rw [principalSymbol_signatureRep_four]; norm_num [Pi.single_apply]
  · change metricBilin (signatureRep 4 1) (Pi.single 0 1) (Pi.single 1 1) = 0
    rw [metricBilin_signatureRep_four]; norm_num [Pi.single_apply]
  · have hdot : metricBilin (signatureRep 4 1) (Pi.single 0 1) ξ = 0 := hortho
    rw [metricBilin_signatureRep_four] at hdot; norm_num [Pi.single_apply] at hdot
    have hpos : 0 < 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 :=
      sum_four_sq_pos (Or.inr ((fin4_ne_zero_iff ξ).mp hξ |>.resolve_left (by simp [hdot])))
    have hn : principalSymbol (signatureRep 4 1) (Pi.single 0 1) = -1 := by
      rw [principalSymbol_signatureRep_four]; norm_num [Pi.single_apply]
    have hsym : principalSymbol (signatureRep 4 1) ξ = ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 := by
      rw [principalSymbol_signatureRep_four]; norm_num [hdot]
    rw [hn, hsym]; linarith

/-- The `(1, 3)` Lorentzian branch (`signatureRep 4 1`) is hyperbolic. -/
theorem isHyperbolicSymbol_signatureRep_four_one : IsHyperbolicSymbol (signatureRep 4 1) :=
  ⟨Pi.single 0 1, isHyperbolicAlong_signatureRep_four_one⟩

/-- The `(3, 1)` Lorentzian representative `signatureRep 4 3` is hyperbolic along `e₃`. -/
theorem isHyperbolicAlong_signatureRep_four_three :
    IsHyperbolicAlong (signatureRep 4 3) (Pi.single 3 1) := by
  refine ⟨?_, ⟨Pi.single 0 1, ?_, by simp⟩, fun ξ hortho hξ ↦ ?_⟩
  · rw [principalSymbol_signatureRep_four]; norm_num [Pi.single_apply]
  · change metricBilin (signatureRep 4 3) (Pi.single 3 1) (Pi.single 0 1) = 0
    rw [metricBilin_signatureRep_four]; norm_num [Pi.single_apply]
  · have hdot : metricBilin (signatureRep 4 3) (Pi.single 3 1) ξ = 0 := hortho
    rw [metricBilin_signatureRep_four] at hdot; norm_num [Pi.single_apply] at hdot
    have hne : ξ 0 ≠ 0 ∨ ξ 1 ≠ 0 ∨ ξ 2 ≠ 0 ∨ (0 : ℝ) ≠ 0 := by
      rcases (fin4_ne_zero_iff ξ).mp hξ with h | h | h | h <;> first
        | exact Or.inl h | exact Or.inr (Or.inl h)
        | exact Or.inr (Or.inr (Or.inl h)) | exact absurd hdot h
    have hpos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + 0 ^ 2 := sum_four_sq_pos hne
    have hn : principalSymbol (signatureRep 4 3) (Pi.single 3 1) = 1 := by
      rw [principalSymbol_signatureRep_four]; norm_num [Pi.single_apply]
    have hsym : principalSymbol (signatureRep 4 3) ξ = -(ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) := by
      rw [principalSymbol_signatureRep_four]; norm_num [hdot]; ring
    rw [hn, hsym]; linarith

/-- The `(3, 1)` Lorentzian branch (`signatureRep 4 3`) is hyperbolic. -/
theorem isHyperbolicSymbol_signatureRep_four_three : IsHyperbolicSymbol (signatureRep 4 3) :=
  ⟨Pi.single 3 1, isHyperbolicAlong_signatureRep_four_three⟩

private lemma two_sq_ortho_witness (a b : ℝ) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0 ∧ 0 < u ^ 2 + v ^ 2 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h], by norm_num⟩
  · have hne : -b ≠ 0 ∨ a ≠ 0 := by
      rw [or_iff_not_imp_left, not_not, neg_eq_zero]; exact fun hb ha ↦ h ⟨ha, hb⟩
    refine ⟨-b, a, hne, by ring, ?_⟩
    rcases hne with hb | ha <;> nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg a, sq_nonneg (-b)]

/-- For the `(2, 2)` split representative `signatureRep 4 2` and every `n : Fin 4 → ℝ`,
the orthogonal hyperplane `n ⬝ᵥ (H_{2,2} *ᵥ ξ) = 0` is indefinite: it explicitly contains
both a nonzero positive-symbol covector `ξ_pos` and a nonzero negative-symbol covector `ξ_neg`. -/
theorem ultrahyperbolic_no_definite_hyperplane_four_two (n : Fin 4 → ℝ) :
    ∃ ξ_pos ξ_neg : Fin 4 → ℝ,
      ξ_pos ≠ 0 ∧ n ⬝ᵥ (signatureRep 4 2 *ᵥ ξ_pos) = 0 ∧
        0 < principalSymbol (signatureRep 4 2) ξ_pos ∧
      ξ_neg ≠ 0 ∧ n ⬝ᵥ (signatureRep 4 2 *ᵥ ξ_neg) = 0 ∧
        principalSymbol (signatureRep 4 2) ξ_neg < 0 := by
  obtain ⟨c, d, hcd_ne, hcd_orth, hcd_pos⟩ := two_sq_ortho_witness (n 2) (n 3)
  obtain ⟨a, b, hab_ne, hab_orth, hab_pos⟩ := two_sq_ortho_witness (n 0) (n 1)
  refine ⟨![0, 0, c, d], ![a, b, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rcases hcd_ne with hc | hd <;>
      [exact hc (by simpa using congrFun h0 2); exact hd (by simpa using congrFun h0 3)]
  · change metricBilin (signatureRep 4 2) n ![0, 0, c, d] = 0
    rw [metricBilin_signatureRep_four]; simp; linarith
  · rw [principalSymbol_signatureRep_four]; simp; linarith
  · intro h0; rcases hab_ne with ha | hb <;>
      [exact ha (by simpa using congrFun h0 0); exact hb (by simpa using congrFun h0 1)]
  · change metricBilin (signatureRep 4 2) n ![a, b, 0, 0] = 0
    rw [metricBilin_signatureRep_four]; simp; linarith
  · rw [principalSymbol_signatureRep_four]; simp; linarith

/-- The `(2, 2)` split branch (`signatureRep 4 2`) is ultrahyperbolic. -/
theorem isUltrahyperbolicSymbol_signatureRep_four_two :
    IsUltrahyperbolicSymbol (signatureRep 4 2) := by
  refine ⟨isUnit_det_signatureRep 4 2, ?_, fun ⟨n, _, _, hall⟩ ↦ ?_⟩
  · rintro (hpos | hneg)
    · have h := hpos (Pi.single 0 1) (by simp)
      rw [principalSymbol_signatureRep_four] at h; norm_num [Pi.single_apply] at h
    · have h := hneg (Pi.single 2 1) (by simp)
      rw [principalSymbol_signatureRep_four] at h; norm_num [Pi.single_apply] at h
  · obtain ⟨ξp, ξn, hp_ne, hp_orth, _, hn_ne', hn_orth, _⟩ :=
      ultrahyperbolic_no_definite_hyperplane_four_two n
    nlinarith [hall ξp hp_orth hp_ne, hall ξn hn_orth hn_ne']

/-- **Five-branch 4D PDE classification at a point.** For any 4D `ContMDiffNondegenerateMetric`,
`g.signature x = (sigPos, sigNeg)` takes one of the five values `(4, 0), (0, 4), (3, 1), (1, 3),
(2, 2)` (corresponding to paper inertia branches `(0, 4), (4, 0), (1, 3), (3, 1), (2, 2)`), and
the principal symbol of `metricMatrixAt g x b` is elliptic iff `g.signature x ∈ {(4, 0), (0, 4)}`,
hyperbolic iff `g.signature x ∈ {(3, 1), (1, 3)}`, and ultrahyperbolic iff
`g.signature x = (2, 2)`. -/
theorem five_branch_pde_classification_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : Module.finrank ℝ E = 4)
    {H_m : Type*} [TopologicalSpace H_m] {I : ModelWithCorners ℝ E H_m}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_m M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) :
    (g.signature x = (4, 0) ∨ g.signature x = (0, 4) ∨ g.signature x = (3, 1) ∨
      g.signature x = (1, 3) ∨ g.signature x = (2, 2)) ∧
    ((g.signature x = (4, 0) ∨ g.signature x = (0, 4)) ↔
      IsEllipticSymbol (metricMatrixAt g x b)) ∧
    ((g.signature x = (3, 1) ∨ g.signature x = (1, 3)) ↔
      IsHyperbolicSymbol (metricMatrixAt g x b)) ∧
    (g.signature x = (2, 2) ↔ IsUltrahyperbolicSymbol (metricMatrixAt g x b)) := by
  have hQ_nd : ((g x).toBilinForm.toQuadraticMap).Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum : (g.signature x).1 + (g.signature x).2 = 4 := by
    rw [g.signature_fst, g.signature_snd]
    exact (QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
      (g x).toBilinForm.toQuadraticMap hQ_nd).trans hd
  have h5 : g.signature x = (4, 0) ∨ g.signature x = (0, 4) ∨ g.signature x = (3, 1) ∨
      g.signature x = (1, 3) ∨ g.signature x = (2, 2) := by
    rcases hsig : g.signature x with ⟨q, p⟩
    rw [hsig] at hsum; dsimp only at hsum; simp only [Prod.mk.injEq]; omega
  have hEll_40 (h : g.signature x = (4, 0)) : IsEllipticSymbol (metricMatrixAt g x b) := by
    rw [isEllipticSymbol_metricMatrixAt_iff g x b, h]; exact isEllipticSymbol_signatureRep_four_zero
  have hEll_04 (h : g.signature x = (0, 4)) : IsEllipticSymbol (metricMatrixAt g x b) := by
    rw [isEllipticSymbol_metricMatrixAt_iff g x b, h]; exact isEllipticSymbol_signatureRep_four_four
  have hHyp_31 (h : g.signature x = (3, 1)) : IsHyperbolicSymbol (metricMatrixAt g x b) := by
    rw [isHyperbolicSymbol_metricMatrixAt_iff g x b, h]
    exact isHyperbolicSymbol_signatureRep_four_one
  have hHyp_13 (h : g.signature x = (1, 3)) : IsHyperbolicSymbol (metricMatrixAt g x b) := by
    rw [isHyperbolicSymbol_metricMatrixAt_iff g x b, h]
    exact isHyperbolicSymbol_signatureRep_four_three
  have hUlt_22 (h : g.signature x = (2, 2)) : IsUltrahyperbolicSymbol (metricMatrixAt g x b) := by
    rw [isUltrahyperbolicSymbol_metricMatrixAt_iff g x b, h]
    exact isUltrahyperbolicSymbol_signatureRep_four_two
  refine ⟨h5, ⟨fun h ↦ h.elim hEll_40 hEll_04, fun hEll ↦ ?_⟩,
    ⟨fun h ↦ h.elim hHyp_31 hHyp_13, fun hHyp ↦ ?_⟩, ⟨hUlt_22, fun hUlt ↦ ?_⟩⟩
  · rcases h5 with h | h | h | h | h <;> first
      | exact Or.inl h | exact Or.inr h | exact absurd hEll (hUlt_22 h).2.1
      | exact absurd (hHyp_31 h) (not_isHyperbolicSymbol_of_isEllipticSymbol hEll)
      | exact absurd (hHyp_13 h) (not_isHyperbolicSymbol_of_isEllipticSymbol hEll)
  · rcases h5 with h | h | h | h | h <;> first
      | exact Or.inl h | exact Or.inr h | exact absurd hHyp (hUlt_22 h).2.2
      | exact absurd hHyp (not_isHyperbolicSymbol_of_isEllipticSymbol (hEll_40 h))
      | exact absurd hHyp (not_isHyperbolicSymbol_of_isEllipticSymbol (hEll_04 h))
  · rcases h5 with h | h | h | h | h <;> first
      | exact absurd (hEll_40 h) hUlt.2.1 | exact absurd (hEll_04 h) hUlt.2.1
      | exact absurd (hHyp_31 h) hUlt.2.2 | exact absurd (hHyp_13 h) hUlt.2.2 | exact h

end FiveBranchClassification

end Papers.arxiv_2510_07891

end
