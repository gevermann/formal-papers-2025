module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mou Cai, Josef Dick, Takashi Goda, "A
   lattice algorithm with multiple shifts for function approximation in Korobov spaces",
   arXiv:2511.09071, https://arxiv.org/abs/2511.09071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_09071.Defs

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.Probability.Concentration.HilbertHoeffding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Existence and Conditioning of Multiple Lattice Shifts

This module formalizes Section 3.7 of the paper (existence of good shifts), establishing under
standard Lean axioms:

1. **Gram matrix spectral bounds** (`bound_eig`): `fiberGram Γ hR y` is Hermitian with diagonal
   entries `Γ.card * S`; Gershgorin's circle theorem yields the eigenvalue lower bound
   `Γ.card * S - (Γ.card - 1) * B`, and when all off-diagonal entries have modulus at most `S`
   with `1 ≤ S`, `fiberGram Γ hR y` is positive definite with `S ≤ minEigenvalue` and
   `‖(fiberGram Γ hR y)⁻¹‖ ≤ 1 / S ≤ 1`.
2. **Pinelis–Hoeffding tail bound and Lemma `lem_eig`**: applying Hilbert-space Hoeffding in `ℂ`
   to sums of independent mean-zero torus characters `mFourier (-(l₁ - l₂))` and taking a union
   bound over all residue fibers shows that for `S = ⌈2 K R log N⌉₊` with `K > 1` and
   `|A_{α, γ, M}| < N`, the off-diagonal bound `|g(ℓᵢ, ℓ_{i'})| ≤ S` holds simultaneously across
   all fibers with probability at least `1 - 2 N^(1 - K) R^2`.
3. **Lemma `bound_inv_mat`**: combining the off-diagonal event with the Gram matrix inverse
   bound shows that `GoodShifts` holds with probability at least `1 - 2 N^(1 - K) R^2`, and in
   particular there exists a shift family with `‖(B_j^H B_j)⁻¹‖ ≤ 1 / S ≤ 1` whenever
   `2 N^(1 - K) R^2 < 1` and `hypCross` is nonempty.
4. **Point count bounds (`no_points` and `bound_Np`)**: for `p = N R S` with `d > 0`, `N > 2`,
   and `R ≤ 1 + (3^d - 1)(m + d)^(d - 1)` where `m < 1 + log₂ N`, an explicit constant
   `pointCountConst d > 0` depending only on `d` gives `N < p ≤ C_d K N (log N)^(2d - 1)` and
   `p / (C_d K (log p)^(2d - 1)) ≤ N < p`.

## Source correspondence

* `Lat_Approx2.tex`, Section 3.7:
  * `\label{bound_eig}`: `hasEigenvalue_fiberGram_real_and_ge`, `le_eigenvalues_fiberGram`,
    `le_minEigenvalue_fiberGram`.
  * `\label{lem_eig}`: `measureReal_unifShifts_norm_fiberGramEntry_gt_le`,
    `measureReal_unifShifts_goodOffDiag_ge`, `exists_shifts_offDiag_le`.
  * `\label{bound_inv_mat}`: `measureReal_goodShifts_ge`, `exists_goodShifts`.
  * `\label{no_points}`, `\label{bound_Np}`: `pointCountConst`, `lt_pointCount`,
    `pointCount_le`, `div_pointCountConst_log_pow_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator
open scoped ProbabilityTheory
open Finset MeasureTheory UnitAddTorus

namespace Papers.arxiv_2511_09071

/-! ### 1. Gram Matrix Properties and Gershgorin Lower Bound -/

section GramMatrix

/-- The fiber Gram matrix `G = B^H B` is Hermitian. -/
theorem isHermitian_fiberGram {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) :
    (fiberGram Γ hR y).IsHermitian := by
  rw [fiberGram_def]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- Every diagonal entry of `fiberGram Γ hR y` equals `Γ.card * S`. -/
theorem fiberGram_diag {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (i : Fin Γ.card) :
    fiberGram Γ hR y i i = (Γ.card : ℂ) * (S : ℂ) := by
  rw [fiberGram_apply, fiberGramEntry_def, sub_self, neg_zero]
  simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Gershgorin lower bound (`bound_eig`) for complex eigenvalues of `fiberGram Γ hR y`: every
eigenvalue is real and at least `Γ.card * S - (Γ.card - 1) * B` when off-diagonal entries have
modulus at most `B`. -/
theorem hasEigenvalue_fiberGram_real_and_ge {d R S : ℕ} (Γ : Finset (Fin d → ℤ))
    (hR : Γ.card ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) {B : ℝ}
    (hB : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ B)
    {lam : ℂ} (hlam : Module.End.HasEigenvalue (Matrix.toLin' (fiberGram Γ hR y)) lam) :
    lam.im = 0 ∧ (Γ.card : ℝ) * (S : ℝ) - ((Γ.card : ℝ) - 1) * B ≤ lam.re := by
  have hG : (fiberGram Γ hR y).IsHermitian := isHermitian_fiberGram Γ hR y
  obtain ⟨v, hev, hv0⟩ := hlam.exists_hasEigenvector
  have hmul : fiberGram Γ hR y *ᵥ v = lam • v := by
    simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hev
  have hdot_eq : star v ⬝ᵥ (fiberGram Γ hR y *ᵥ v) = lam * (star v ⬝ᵥ v) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
  have hdot_im : (star v ⬝ᵥ (fiberGram Γ hR y *ᵥ v)).im = 0 := by
    have hconj := hG.star_dotProduct_mulVec_comm v v
    exact Complex.conj_eq_iff_im.mp hconj
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin Γ.card, ‖v i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      simp [Complex.sq_norm, Complex.normSq_apply]
    have hne : ∃ i : Fin Γ.card, v i ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hv0 (funext hzero)
    obtain ⟨i₀, hi₀⟩ := hne
    rw [hsum]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hdot_re_im : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  have him : lam.im = 0 := by
    have hprod_im : (lam * (star v ⬝ᵥ v)).im = lam.im * (star v ⬝ᵥ v).re := by
      rw [Complex.mul_im, hdot_re_im, mul_zero, zero_add]
    rw [← hdot_eq, hdot_im] at hprod_im
    exact (mul_eq_zero.mp hprod_im.symm).resolve_right hnorm_pos.ne'
  refine ⟨him, ?_⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hlam
  rw [Metric.mem_closedBall, dist_eq_norm, fiberGram_diag] at hk
  have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl him
  have hcard1 : 1 ≤ Γ.card := by have := k.isLt; omega
  have hnorm_diff : ‖lam - (Γ.card : ℂ) * (S : ℂ)‖ = |(Γ.card : ℝ) * (S : ℝ) - lam.re| := by
    conv_lhs => rw [hlam_eq]
    have hcast : ((lam.re : ℂ) - (Γ.card : ℂ) * (S : ℂ)) =
        ((lam.re - (Γ.card : ℝ) * (S : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hoff_le : ∑ j ∈ Finset.univ.erase k, ‖fiberGram Γ hR y k j‖ ≤
      ((Γ.card : ℝ) - 1) * B := by
    calc
      ∑ j ∈ Finset.univ.erase k, ‖fiberGram Γ hR y k j‖
        ≤ ∑ _j ∈ Finset.univ.erase k, B :=
          Finset.sum_le_sum fun j hj ↦ hB k j (Finset.ne_of_mem_erase hj).symm
      _ = ((Finset.univ.erase k).card : ℝ) * B := by simp
      _ = ((Γ.card : ℝ) - 1) * B := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub hcard1, Nat.cast_one]
  rw [hnorm_diff] at hk
  linarith [le_abs_self ((Γ.card : ℝ) * (S : ℝ) - lam.re), hk.trans hoff_le]

/-- Gershgorin lower bound (`bound_eig`) for Hermitian eigenvalues of `fiberGram Γ hR y`. -/
theorem le_eigenvalues_fiberGram {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) {B : ℝ}
    (hB : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ B)
    (i : Fin Γ.card) :
    (Γ.card : ℝ) * (S : ℝ) - ((Γ.card : ℝ) - 1) * B ≤
      (isHermitian_fiberGram Γ hR y).eigenvalues i := by
  have hG := isHermitian_fiberGram Γ hR y
  have hv := hG.mulVec_eigenvectorBasis i
  have hne : ⇑(hG.eigenvectorBasis i) ≠ 0 := by
    intro h0
    have hnorm := hG.eigenvectorBasis.norm_eq_one i
    have h0' : hG.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
    rw [h0', norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hlam : Module.End.HasEigenvalue (Matrix.toLin' (fiberGram Γ hR y))
      ((hG.eigenvalues i : ℝ) : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    simpa [RCLike.real_smul_eq_coe_smul] using hv
  simpa using (hasEigenvalue_fiberGram_real_and_ge Γ hR y hB hlam).2

/-- Gershgorin lower bound (`bound_eig`) for `minEigenvalue` of `fiberGram Γ hR y`. -/
theorem le_minEigenvalue_fiberGram {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) [Nonempty (Fin Γ.card)] {B : ℝ}
    (hB : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ B) :
    (Γ.card : ℝ) * (S : ℝ) - ((Γ.card : ℝ) - 1) * B ≤
      (isHermitian_fiberGram Γ hR y).minEigenvalue := by
  have hG := isHermitian_fiberGram Γ hR y
  obtain ⟨i, hi⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
  rw [← hi]
  exact le_eigenvalues_fiberGram Γ hR y hB i

/-- When `1 ≤ S` and off-diagonal entries of `fiberGram Γ hR y` have norm at most `S`, the
Gram matrix is positive definite. -/
theorem posDef_fiberGram {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (hS : 1 ≤ S)
    (hoff : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ (S : ℝ)) :
    (fiberGram Γ hR y).PosDef := by
  have hG := isHermitian_fiberGram Γ hR y
  refine hG.posDef_of_isStrictlyRowDiagDominant ?_ ?_
  · intro i
    rw [fiberGram_diag]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero]
    positivity
  · rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    have hcard1 : 1 ≤ Γ.card := by have := i.isLt; omega
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hoff_sum : (fiberGram Γ hR y).offDiagRowSum i ≤ ((Γ.card : ℝ) - 1) * (S : ℝ) := by
      rw [Matrix.offDiagRowSum_def]
      calc
        ∑ j ∈ Finset.univ.erase i, ‖fiberGram Γ hR y i j‖
          ≤ ∑ _j ∈ Finset.univ.erase i, (S : ℝ) :=
            Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
        _ = ((Γ.card : ℝ) - 1) * (S : ℝ) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hcard1]
    have hdiag_norm : ‖fiberGram Γ hR y i i‖ = (Γ.card : ℝ) * (S : ℝ) := by
      rw [fiberGram_diag, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hdiag_norm]
    linarith

/-- Under `1 ≤ S` and off-diagonal norm bound `≤ S`, `fiberGram Γ hR y` is invertible. -/
theorem isUnit_fiberGram {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (hS : 1 ≤ S)
    (hoff : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ (S : ℝ)) :
    IsUnit (fiberGram Γ hR y) :=
  (posDef_fiberGram Γ hR y hS hoff).isUnit

/-- When `Γ` is nonempty (`[Nonempty (Fin Γ.card)]`), `1 ≤ S`, and off-diagonal entries of
`fiberGram Γ hR y` have norm at most `S`, the smallest eigenvalue is at least `S`. -/
theorem natCast_le_minEigenvalue_fiberGram {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) [Nonempty (Fin Γ.card)]
    (hoff : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ (S : ℝ)) :
    (S : ℝ) ≤ (isHermitian_fiberGram Γ hR y).minEigenvalue := by
  have h := le_minEigenvalue_fiberGram Γ hR y hoff
  linarith

/-- Under `1 ≤ S` and off-diagonal norm bound `≤ S`, the spectral norm of `(fiberGram Γ hR y)⁻¹`
is at most `(S : ℝ)⁻¹ ≤ 1`. -/
theorem norm_fiberGram_inv_le {d R S : ℕ} (Γ : Finset (Fin d → ℤ)) (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (hS : 1 ≤ S)
    (hoff : ∀ i i' : Fin Γ.card, i ≠ i' → ‖fiberGram Γ hR y i i'‖ ≤ (S : ℝ)) :
    ‖(fiberGram Γ hR y)⁻¹‖ ≤ (S : ℝ)⁻¹ ∧ (S : ℝ)⁻¹ ≤ 1 := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hinv1 : (S : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  refine ⟨?_, hinv1⟩
  rcases isEmpty_or_nonempty (Fin Γ.card) with hEmpty | hNonempty
  · rw [Subsingleton.elim (fiberGram Γ hR y)⁻¹ 0, norm_zero]
    positivity
  · rw [(posDef_fiberGram Γ hR y hS hoff).l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ (by positivity) (natCast_le_minEigenvalue_fiberGram Γ hR y hoff)

/-- If `1 ≤ S` and all off-diagonal entries `fiberGramEntry` across every fiber have modulus at
most `S`, then `GoodShifts` holds. -/
theorem goodShifts_of_offDiag_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ}
    {M : ℝ} {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (hS : 1 ≤ S)
    (hoff : ∀ r ∈ fiberResidues d α γ N g M,
      let Γ := residueFiber d α γ N g M r
      let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
      ∀ i i' : Fin Γ.card, i ≠ i' →
        ‖fiberGramEntry Γ.card hΓ y (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)) :
    GoodShifts d α γ N g M hR y := by
  rw [goodShifts_def]
  intro r hr
  have hoff_r : ∀ i i' : Fin (residueFiber d α γ N g M r).card, i ≠ i' →
      ‖fiberGram (residueFiber d α γ N g M r)
        ((card_residueFiber_le_maxFiberLength r).trans hR) y i i'‖ ≤ (S : ℝ) := by
    intro i i' hii'
    rw [fiberGram_apply]
    exact hoff r hr i i' hii'
  exact ⟨isUnit_fiberGram _ _ y hS hoff_r, (norm_fiberGram_inv_le _ _ y hS hoff_r).1⟩

end GramMatrix

/-! ### 2. Pinelis–Hoeffding Concentration and Lemma `lem_eig` -/

section HoeffdingLemma

private theorem isProbabilityMeasure_volume_unitAddTorus (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

/-- Single-pair Pinelis–Hoeffding exponential tail bound for `fiberGramEntry`: for `l₁ ≠ l₂`,
`0 < v ≤ R`, `0 < S`, and `0 ≤ t`,
`P(|g(l₁, l₂)| > t) ≤ 2 * exp (-t ^ 2 / (2 * v * S))`. -/
theorem measureReal_unifShifts_norm_fiberGramEntry_gt_le {d R S v : ℕ} (hv : v ≤ R)
    (hv0 : 0 < v) (hS0 : 0 < S) {l₁ l₂ : Fin d → ℤ} (hl : l₁ ≠ l₂) {t : ℝ} (ht : 0 ≤ t) :
    (unifShiftsMeasure d R S).real
      {y | t < ‖fiberGramEntry v hv (Function.curry y) l₁ l₂‖} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((v : ℝ) * (S : ℝ)))) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume_unitAddTorus d
  let h : Fin d → ℤ := -(l₁ - l₂)
  have hh0 : h ≠ 0 := by
    intro hh
    apply hl
    exact sub_eq_zero.mp (neg_eq_zero.mp hh)
  let Y : (Fin R × Fin S) → (Fin R × Fin S → UnitAddTorus (Fin d)) → ℂ :=
    fun p y ↦ UnitAddTorus.mFourier h (y p)
  let emb : Fin v × Fin S ↪ Fin R × Fin S :=
    Function.Embedding.prodMap (Fin.castLEEmb hv) (Function.Embedding.refl (Fin S))
  let s : Finset (Fin R × Fin S) := Finset.univ.map emb
  have h_indep : ProbabilityTheory.iIndepFun Y (unifShiftsMeasure d R S) := by
    rw [unifShiftsMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ UnitAddTorus.mFourier h) fun _ ↦
      (UnitAddTorus.mFourier h).continuous.measurable.aemeasurable
  have h_meas : ∀ p ∈ s, AEStronglyMeasurable (Y p) (unifShiftsMeasure d R S) := fun p _ ↦
    ((UnitAddTorus.mFourier h).continuous.comp (continuous_apply p)).aestronglyMeasurable
  have h_mean : ∀ p ∈ s, ∫ y, Y p y ∂(unifShiftsMeasure d R S) = 0 := by
    intro p _
    rw [unifShiftsMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin R × Fin S ↦
      (volume : Measure (UnitAddTorus (Fin d)))) p
    have hmap : Measure.map (fun ω : Fin R × Fin S → UnitAddTorus (Fin d) ↦ ω p)
        (Measure.pi fun _ : Fin R × Fin S ↦ (volume : Measure (UnitAddTorus (Fin d)))) =
        volume := hmp.map_eq
    have hmeas_eval : AEStronglyMeasurable
        (fun x : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier h x)
        (Measure.map (fun ω : Fin R × Fin S → UnitAddTorus (Fin d) ↦ ω p)
          (Measure.pi fun _ : Fin R × Fin S ↦ (volume : Measure (UnitAddTorus (Fin d))))) := by
      rw [hmap]
      exact (UnitAddTorus.mFourier h).continuous.aestronglyMeasurable
    have hae : AEMeasurable (fun ω : Fin R × Fin S → UnitAddTorus (Fin d) ↦ ω p)
        (Measure.pi fun _ : Fin R × Fin S ↦ (volume : Measure (UnitAddTorus (Fin d)))) :=
      (measurable_pi_apply p : Measurable (fun ω : Fin R × Fin S → UnitAddTorus (Fin d) ↦
        ω p)).aemeasurable
    have hint_eq := integral_map (G := ℂ) hae hmeas_eval
    dsimp [Y]
    rw [← hint_eq, hmap, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh0]
  have hd_nonneg : ∀ _p ∈ s, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have h_bound : ∀ p ∈ s, ∀ᵐ y ∂(unifShiftsMeasure d R S), ‖Y p y‖ ≤ (1 : ℝ) :=
    fun p _ ↦ Filter.Eventually.of_forall fun y ↦ (UnitAddTorus.norm_mFourier_apply h (y p)).le
  have hs_card : s.card = v * S := by
    simp [s]
  have h_var : ∑ _p ∈ s, (1 : ℝ) ^ 2 = (v : ℝ) * (S : ℝ) := by
    simp [hs_card]
  have hd_pos : 0 < ∑ _p ∈ s, (1 : ℝ) ^ 2 := by
    rw [h_var]
    positivity
  have h_sum_eq : ∀ y : Fin R × Fin S → UnitAddTorus (Fin d),
      ∑ p ∈ s, Y p y = fiberGramEntry v hv (Function.curry y) l₁ l₂ := by
    intro y
    rw [fiberGramEntry_def, Finset.sum_map, Fintype.sum_prod_type]
    rfl
  have h_tail := h_indep.measureReal_norm_sum_gt_le_of_norm_le h_meas h_mean hd_nonneg
    h_bound hd_pos ht
  rw [h_var] at h_tail
  simpa only [h_sum_eq] using h_tail

/-- The cardinalities of the residue fibers sum to the cardinality of `hypCross`. -/
theorem sum_card_residueFiber_eq_card_hypCross (d : ℕ) (α : ℝ) (γ : Fin d → ℝ)
    (N : ℕ) (g : Fin d → ℤ) (M : ℝ) :
    ∑ r ∈ fiberResidues d α γ N g M, (residueFiber d α γ N g M r).card =
      (hypCross d α γ M).card := by
  have hpart : (fiberResidues d α γ N g M).biUnion (residueFiber d α γ N g M) =
      hypCross d α γ M := by
    ext k
    simp only [Finset.mem_biUnion, mem_residueFiber, fiberResidues_def, Finset.mem_image]
    constructor
    · rintro ⟨r, -, hk, -⟩
      exact hk
    · intro hk
      exact ⟨(QMC.intDot k g : ZMod N), ⟨k, hk, rfl⟩, hk, rfl⟩
  have hdisj : Set.Pairwise (fiberResidues d α γ N g M : Set (ZMod N))
      fun r₁ r₂ ↦ Disjoint (residueFiber d α γ N g M r₁) (residueFiber d α γ N g M r₂) := by
    intro r₁ _ r₂ _ hr
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_residueFiber] at hk₁ hk₂
    exact hr (hk₁.2.symm.trans hk₂.2)
  rw [← hpart, Finset.card_biUnion hdisj]

/-- Generalized probability lower bound (`lem_eig`) for uniform random shifts with `R ≤ R'` and
`2 K R log N ≤ S`. -/
theorem measureReal_unifShifts_goodOffDiag_ge_of_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hK : 1 < K)
    {R' S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R')
    (hS : 2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ) ≤ (S : ℝ)) :
    1 - 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 ≤
      (unifShiftsMeasure d R' S).real
        {y | ∀ r ∈ fiberResidues d α γ N g M,
          let Γ := residueFiber d α γ N g M r
          let hΓ : Γ.card ≤ R' := (card_residueFiber_le_maxFiberLength r).trans hR
          ∀ i i' : Fin Γ.card, i ≠ i' →
            ‖fiberGramEntry Γ.card hΓ (Function.curry y)
              (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)} := by
  have : IsProbabilityMeasure (unifShiftsMeasure d R' S) :=
    instIsProbabilityMeasureUnifShifts d R' S
  let R := maxFiberLength d α γ N g M
  let badPair (r : ZMod N)
      (p : Fin (residueFiber d α γ N g M r).card × Fin (residueFiber d α γ N g M r).card) :
      Set (Fin R' × Fin S → UnitAddTorus (Fin d)) :=
    {y | (S : ℝ) < ‖fiberGramEntry (residueFiber d α γ N g M r).card
      ((card_residueFiber_le_maxFiberLength r).trans hR) (Function.curry y)
      (fiberEnum (residueFiber d α γ N g M r) p.1).1
      (fiberEnum (residueFiber d α γ N g M r) p.2).1‖}
  let offPairs (r : ZMod N) :
      Finset (Fin (residueFiber d α γ N g M r).card × Fin (residueFiber d α γ N g M r).card) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let badFiber (r : ZMod N) : Set (Fin R' × Fin S → UnitAddTorus (Fin d)) :=
    ⋃ p ∈ offPairs r, badPair r p
  let badAll : Set (Fin R' × Fin S → UnitAddTorus (Fin d)) :=
    ⋃ r ∈ fiberResidues d α γ N g M, badFiber r
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hcard
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have h_sub : Set.univ \ badAll ⊆
      {y | ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R' := (card_residueFiber_le_maxFiberLength r).trans hR
        ∀ i i' : Fin Γ.card, i ≠ i' →
          ‖fiberGramEntry Γ.card hΓ (Function.curry y)
            (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)} := by
    intro y hy r hr Γ hΓ i i' hii'
    by_contra! hlt
    exact hy.2 (Set.mem_biUnion hr
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, i'), hii'⟩) hlt))
  have h_pair_bound : ∀ r ∈ fiberResidues d α γ N g M, ∀ p ∈ offPairs r,
      (unifShiftsMeasure d R' S).real (badPair r p) ≤ 2 * (N : ℝ) ^ (-K) := by
    intro r hr p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let Γ := residueFiber d α γ N g M r
    let v := Γ.card
    have hv_ge2 : 2 ≤ v := by
      by_contra hlt
      have hsub : Subsingleton (Fin v) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact hpne (Subsingleton.elim p.1 p.2)
    have hv0 : 0 < v := by omega
    have hv_le_R : v ≤ R := card_residueFiber_le_maxFiberLength r
    have hΓ_sub : Γ ⊆ hypCross d α γ M := fun k hk ↦ (mem_residueFiber.mp hk).1
    have hN3 : 3 ≤ N := by
      have h1 : v ≤ (hypCross d α γ M).card := Finset.card_le_card hΓ_sub
      omega
    have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
      have hexp3 : Real.exp 1 < (N : ℝ) := by
        have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        exact Real.exp_one_lt_d9.trans_le (by linarith)
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp3
    have hR0 : (0 : ℝ) < (R : ℝ) := by
      have : 0 < R := lt_of_lt_of_le hv0 hv_le_R
      exact Nat.cast_pos.mpr this
    have hS0 : 0 < S := by
      have hSreal : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (by positivity) hS
      exact Nat.cast_pos.mp hSreal
    have hl : (fiberEnum Γ p.1).1 ≠ (fiberEnum Γ p.2).1 := by
      intro heq
      exact hpne ((fiberEnum Γ).injective (Subtype.ext heq))
    have htail := measureReal_unifShifts_norm_fiberGramEntry_gt_le
      ((card_residueFiber_le_maxFiberLength r).trans hR) hv0 hS0 hl (Nat.cast_nonneg S)
    refine htail.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.rpow_def_of_pos hNreal_pos]
    refine Real.exp_le_exp.mpr ?_
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS0
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv0
    have hv_le_R_real : (v : ℝ) ≤ (R : ℝ) := by exact_mod_cast hv_le_R
    have h1 : -(S : ℝ) ^ 2 / (2 * ((v : ℝ) * (S : ℝ))) = -(S : ℝ) / (2 * (v : ℝ)) := by
      field_simp [hSpos.ne', hv_pos.ne']
    have h2 : -(S : ℝ) / (2 * (v : ℝ)) ≤ -(S : ℝ) / (2 * (R : ℝ)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hSpos.le (by positivity) (by linarith)
    have h3 : -(S : ℝ) / (2 * (R : ℝ)) ≤ Real.log (N : ℝ) * (-K) := by
      rw [neg_div, neg_le]
      have hdiv : K * Real.log (N : ℝ) ≤ (S : ℝ) / (2 * (R : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hS]
      linarith
    exact h1.symm ▸ (h2.trans h3)
  have h_fiber_bound : ∀ r ∈ fiberResidues d α γ N g M,
      (unifShiftsMeasure d R' S).real (badFiber r) ≤
        ((residueFiber d α γ N g M r).card : ℝ) * (R : ℝ) * (2 * (N : ℝ) ^ (-K)) := by
    intro r hr
    refine (measureReal_biUnion_finset_le (offPairs r) (badPair r)).trans ?_
    have hsum : ∑ p ∈ offPairs r, (unifShiftsMeasure d R' S).real (badPair r p) ≤
        ∑ _p ∈ offPairs r, 2 * (N : ℝ) ^ (-K) :=
      Finset.sum_le_sum fun p hp ↦ h_pair_bound r hr p hp
    refine hsum.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard_off : ((offPairs r).card : ℝ) ≤
        ((residueFiber d α γ N g M r).card : ℝ) * (R : ℝ) := by
      have h1 : (offPairs r).card ≤ (residueFiber d α γ N g M r).card *
          (residueFiber d α γ N g M r).card := by
        calc
          (offPairs r).card ≤ (Finset.univ : Finset (Fin (residueFiber d α γ N g M r).card ×
              Fin (residueFiber d α γ N g M r).card)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = (residueFiber d α γ N g M r).card * (residueFiber d α γ N g M r).card := by
            simp
      have h2 : (residueFiber d α γ N g M r).card * (residueFiber d α γ N g M r).card ≤
          (residueFiber d α γ N g M r).card * R :=
        Nat.mul_le_mul_left _ (card_residueFiber_le_maxFiberLength r)
      exact_mod_cast h1.trans h2
    calc
      ((offPairs r).card : ℝ) * (2 * (N : ℝ) ^ (-K))
        ≤ (((residueFiber d α γ N g M r).card : ℝ) * (R : ℝ)) * (2 * (N : ℝ) ^ (-K)) :=
          mul_le_mul_of_nonneg_right hcard_off (by positivity)
      _ = ((residueFiber d α γ N g M r).card : ℝ) * (R : ℝ) * (2 * (N : ℝ) ^ (-K)) := by ring
  have h_bad_bound :
      (unifShiftsMeasure d R' S).real badAll ≤ 2 * (N : ℝ) ^ (1 - K) * (R : ℝ) ^ 2 := by
    refine (measureReal_biUnion_finset_le (fiberResidues d α γ N g M) badFiber).trans ?_
    calc
      ∑ r ∈ fiberResidues d α γ N g M, (unifShiftsMeasure d R' S).real (badFiber r)
        ≤ ∑ r ∈ fiberResidues d α γ N g M,
            ((residueFiber d α γ N g M r).card : ℝ) * (R : ℝ) * (2 * (N : ℝ) ^ (-K)) :=
          Finset.sum_le_sum h_fiber_bound
      _ = (∑ r ∈ fiberResidues d α γ N g M, ((residueFiber d α γ N g M r).card : ℝ)) *
            ((R : ℝ) * (2 * (N : ℝ) ^ (-K))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ((hypCross d α γ M).card : ℝ) * ((R : ℝ) * (2 * (N : ℝ) ^ (-K))) := by
          norm_cast
          rw [sum_card_residueFiber_eq_card_hypCross]
      _ ≤ (N : ℝ) * ((R : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-K))) := by
          have hcardR : ((hypCross d α γ M).card : ℝ) * (R : ℝ) ≤ (N : ℝ) * (R : ℝ) ^ 2 := by
            by_cases hR0 : R = 0
            · simp [hR0]
            · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
              have hRR : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
              have hcard_real : ((hypCross d α γ M).card : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast hcard.le
              exact mul_le_mul hcard_real hRR (Nat.cast_nonneg R) (Nat.cast_nonneg N)
          calc
            ((hypCross d α γ M).card : ℝ) * ((R : ℝ) * (2 * (N : ℝ) ^ (-K)))
              = (((hypCross d α γ M).card : ℝ) * (R : ℝ)) * (2 * (N : ℝ) ^ (-K)) := by ring
            _ ≤ ((N : ℝ) * (R : ℝ) ^ 2) * (2 * (N : ℝ) ^ (-K)) :=
              mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = (N : ℝ) * ((R : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-K))) := by ring
      _ = 2 * (N : ℝ) ^ (1 - K) * (R : ℝ) ^ 2 := by
          have hpow : (N : ℝ) * (N : ℝ) ^ (-K) = (N : ℝ) ^ (1 - K) := by
            nth_rw 1 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hNreal_pos, sub_eq_add_neg]
          rw [← hpow]
          ring
  have huniv : (unifShiftsMeasure d R' S).real Set.univ = 1 := by simp
  have hdiff : (unifShiftsMeasure d R' S).real Set.univ -
      (unifShiftsMeasure d R' S).real badAll ≤
      (unifShiftsMeasure d R' S).real (Set.univ \ badAll) :=
    le_measureReal_sdiff (measure_ne_top (unifShiftsMeasure d R' S) badAll)
  have h1 : 1 - 2 * (N : ℝ) ^ (1 - K) * (R : ℝ) ^ 2 ≤
      (unifShiftsMeasure d R' S).real (Set.univ \ badAll) := by linarith
  exact h1.trans (measureReal_mono h_sub)

/-- Lemma `lem_eig` (probability statement): for `S = ⌈2 K R log N⌉₊` with `K > 1` and
`|A_{α, γ, M}| < N`, independent uniform shifts satisfy `|g(ℓᵢ, ℓ_{i'})| ≤ S` simultaneously
across all fibers with probability at least `1 - 2 N^(1 - K) R^2`. -/
theorem measureReal_unifShifts_goodOffDiag_ge {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hK : 1 < K) :
    let R := maxFiberLength d α γ N g M
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    1 - 2 * (N : ℝ) ^ (1 - K) * (R : ℝ) ^ 2 ≤
      (unifShiftsMeasure d R S).real
        {y | ∀ r ∈ fiberResidues d α γ N g M,
          let Γ := residueFiber d α γ N g M r
          let hΓ : Γ.card ≤ R := card_residueFiber_le_maxFiberLength r
          ∀ i i' : Fin Γ.card, i ≠ i' →
            ‖fiberGramEntry Γ.card hΓ (Function.curry y)
              (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)} := by
  intro R S
  exact measureReal_unifShifts_goodOffDiag_ge_of_le hcard hK le_rfl (Nat.le_ceil _)

/-- Existence of shifts satisfying `|g(ℓᵢ, ℓ_{i'})| ≤ S` across all fibers for `R ≤ R'` and
`2 K R log N ≤ S` when `2 N^(1 - K) R^2 < 1`. -/
theorem exists_shifts_offDiag_le_of_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hK : 1 < K)
    {R' S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R')
    (hS : 2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ) ≤ (S : ℝ))
    (hlt : 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 < 1) :
    ∃ y : Fin R' → Fin S → UnitAddTorus (Fin d),
      ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R' := (card_residueFiber_le_maxFiberLength r).trans hR
        ∀ i i' : Fin Γ.card, i ≠ i' →
          ‖fiberGramEntry Γ.card hΓ y (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ) := by
  have hprob := measureReal_unifShifts_goodOffDiag_ge_of_le hcard hK hR hS
  have hpos : 0 < (unifShiftsMeasure d R' S).real
      {y | ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R' := (card_residueFiber_le_maxFiberLength r).trans hR
        ∀ i i' : Fin Γ.card, i ≠ i' →
          ‖fiberGramEntry Γ.card hΓ (Function.curry y)
            (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)} := by
    linarith
  have hne : ({y : Fin R' × Fin S → UnitAddTorus (Fin d) |
      ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R' := (card_residueFiber_le_maxFiberLength r).trans hR
        ∀ i i' : Fin Γ.card, i ≠ i' →
          ‖fiberGramEntry Γ.card hΓ (Function.curry y)
            (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨y', hy'⟩ := hne
  exact ⟨Function.curry y', hy'⟩

/-- Lemma `lem_eig` (existence statement): if `|A_{α, γ, M}| < N`, `K > 1`, `S = ⌈2 K R log N⌉₊`,
and `2 N^(1 - K) R^2 < 1`, there exist shifts `y` with `|g(ℓᵢ, ℓ_{i'})| ≤ S` for all fibers and
all `i ≠ i'`. -/
theorem exists_shifts_offDiag_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hK : 1 < K)
    (hlt : 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 < 1) :
    let R := maxFiberLength d α γ N g M
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    ∃ y : Fin R → Fin S → UnitAddTorus (Fin d),
      ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R := card_residueFiber_le_maxFiberLength r
        ∀ i i' : Fin Γ.card, i ≠ i' →
          ‖fiberGramEntry Γ.card hΓ y (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ) := by
  intro R S
  exact exists_shifts_offDiag_le_of_le hcard hK le_rfl (Nat.le_ceil _) hlt

end HoeffdingLemma

/-! ### 3. Lemma `bound_inv_mat`: Conditioning of Gram Matrices -/

section GoodShiftConditioning

/-- When `hypCross` is nonempty and `|hypCross| < N`, `2 ≤ N`, `1 ≤ R`, and `2 ≤ S` for
`S = ⌈2 K R log N⌉₊` with `K > 1`, so `S⁻¹ ≤ 1` without division-by-zero totalization. -/
theorem one_le_shiftCount_of_nonempty {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hne : (hypCross d α γ M).Nonempty) (hK : 1 < K) :
    let R := maxFiberLength d α γ N g M
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    2 ≤ N ∧ 1 ≤ R ∧ 2 ≤ S ∧ (S : ℝ)⁻¹ ≤ 1 := by
  intro R S
  have hcard1 : 1 ≤ (hypCross d α γ M).card := Finset.card_pos.mpr hne
  have hN2 : 2 ≤ N := by omega
  have hR1 : 1 ≤ R := maxFiberLength_pos_of_nonempty hne
  have hlogN : 0.6931471803 < Real.log (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    exact Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) h2N)
  have hprod : 1 < 2 * K * (R : ℝ) * Real.log (N : ℝ) := by
    have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have hKR : (1 : ℝ) ≤ K * (R : ℝ) := one_le_mul_of_one_le_of_one_le hK.le hRreal
    have hKRlog : (1 : ℝ) < 2 * (K * (R : ℝ)) * Real.log (N : ℝ) := by nlinarith
    simpa only [mul_assoc] using hKRlog
  have hSreal : 1 < (S : ℝ) := hprod.trans_le (Nat.le_ceil _)
  have hS2 : 2 ≤ S := by
    have hS1 : 1 < S := by exact_mod_cast hSreal
    omega
  have hS_inv : (S : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ S))
  exact ⟨hN2, hR1, hS2, hS_inv⟩

/-- Corollary of `one_le_shiftCount_of_nonempty`: `(S : ℝ)⁻¹ ≤ 1` for
`S = ⌈2 K R log N⌉₊` when `hypCross` is nonempty, `|hypCross| < N`, and `K > 1`. -/
theorem inv_nat_ceil_le_one {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hne : (hypCross d α γ M).Nonempty) (hK : 1 < K) :
    (Nat.ceil (2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ)) : ℝ)⁻¹ ≤ 1 :=
  (one_le_shiftCount_of_nonempty hcard hne hK).2.2.2

/-- Generalized Lemma `bound_inv_mat` (probability statement) for `R ≤ R'` and
`2 K R log N ≤ S`. -/
theorem measureReal_goodShifts_ge_of_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hne : (hypCross d α γ M).Nonempty) (hK : 1 < K)
    {R' S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R')
    (hS : 2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ) ≤ (S : ℝ)) :
    1 - 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 ≤
      (unifShiftsMeasure d R' S).real
        {y | GoodShifts d α γ N g M hR (Function.curry y)} := by
  have : IsProbabilityMeasure (unifShiftsMeasure d R' S) :=
    instIsProbabilityMeasureUnifShifts d R' S
  have hS1 : 1 ≤ S := by
    have ⟨_, _, hS2, _⟩ := one_le_shiftCount_of_nonempty hcard hne hK (g := g)
    have hceil_le : (Nat.ceil (2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ))) ≤ S :=
      Nat.ceil_le.mpr hS
    omega
  have hsub : {y : Fin R' × Fin S → UnitAddTorus (Fin d) |
      ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R' := (card_residueFiber_le_maxFiberLength r).trans hR
        ∀ i i' : Fin Γ.card, i ≠ i' →
          ‖fiberGramEntry Γ.card hΓ (Function.curry y)
            (fiberEnum Γ i).1 (fiberEnum Γ i').1‖ ≤ (S : ℝ)} ⊆
      {y | GoodShifts d α γ N g M hR (Function.curry y)} :=
    fun y hy ↦ goodShifts_of_offDiag_le hR (Function.curry y) hS1 hy
  exact (measureReal_unifShifts_goodOffDiag_ge_of_le hcard hK hR hS).trans
    (measureReal_mono hsub)

/-- Lemma `bound_inv_mat` (probability statement): for `S = ⌈2 K R log N⌉₊` with `K > 1`,
nonempty `hypCross`, and `|hypCross| < N`, `GoodShifts` holds with probability at least
`1 - 2 N^(1 - K) R^2`. -/
theorem measureReal_goodShifts_ge {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hne : (hypCross d α γ M).Nonempty) (hK : 1 < K) :
    let R := maxFiberLength d α γ N g M
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    1 - 2 * (N : ℝ) ^ (1 - K) * (R : ℝ) ^ 2 ≤
      (unifShiftsMeasure d R S).real
        {y | GoodShifts d α γ N g M le_rfl (Function.curry y)} := by
  intro R S
  exact measureReal_goodShifts_ge_of_le hcard hne hK le_rfl (Nat.le_ceil _)

/-- Generalized Lemma `bound_inv_mat` (existence statement) for `R ≤ R'` and
`2 K R log N ≤ S`. -/
theorem exists_goodShifts_of_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hne : (hypCross d α γ M).Nonempty) (hK : 1 < K)
    {R' S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R')
    (hS : 2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ) ≤ (S : ℝ))
    (hlt : 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 < 1) :
    ∃ y : Fin R' → Fin S → UnitAddTorus (Fin d),
      GoodShifts d α γ N g M hR y ∧ (S : ℝ)⁻¹ ≤ 1 := by
  have hS1 : 1 ≤ S := by
    have ⟨_, _, hS2, _⟩ := one_le_shiftCount_of_nonempty hcard hne hK (g := g)
    have hceil_le : (Nat.ceil (2 * K * (maxFiberLength d α γ N g M : ℝ) * Real.log (N : ℝ))) ≤ S :=
      Nat.ceil_le.mpr hS
    omega
  have hS_inv : (S : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hS1)
  obtain ⟨y, hy⟩ := exists_shifts_offDiag_le_of_le hcard hK hR hS hlt
  exact ⟨y, goodShifts_of_offDiag_le hR y hS1 hy, hS_inv⟩

/-- Lemma `bound_inv_mat` (existence statement): if `|A_{α, γ, M}| < N`, `A_{α, γ, M}` is
nonempty, `K > 1`, `S = ⌈2 K R log N⌉₊`, and `2 N^(1 - K) R^2 < 1`, then there exist shifts
satisfying `GoodShifts` together with `(S : ℝ)⁻¹ ≤ 1`. -/
theorem exists_goodShifts {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {N : ℕ} {g : Fin d → ℤ} {M K : ℝ}
    (hcard : (hypCross d α γ M).card < N) (hne : (hypCross d α γ M).Nonempty) (hK : 1 < K)
    (hlt : 2 * (N : ℝ) ^ (1 - K) * (maxFiberLength d α γ N g M : ℝ) ^ 2 < 1) :
    let R := maxFiberLength d α γ N g M
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    ∃ y : Fin R → Fin S → UnitAddTorus (Fin d),
      GoodShifts d α γ N g M le_rfl y ∧ (S : ℝ)⁻¹ ≤ 1 := by
  intro R S
  exact exists_goodShifts_of_le hcard hne hK le_rfl (Nat.le_ceil _) hlt

end GoodShiftConditioning

/-! ### 4. Total Evaluation Point Count Bounds (`no_points` and `bound_Np`) -/

section PointCountBounds

/-- Explicit positive constant `C_d` depending only on dimension `d` for `no_points` and
`bound_Np`. -/
def pointCountConst (d : ℕ) : ℝ :=
  3 * (1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)) ^ 2

/-- Definitional unfolding of `pointCountConst`. -/
theorem pointCountConst_def (d : ℕ) :
    pointCountConst d =
      3 * (1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)) ^ 2 := by
  rfl

/-- `pointCountConst d` is strictly positive for all `d`. -/
theorem pointCountConst_pos (d : ℕ) : 0 < pointCountConst d := by
  rw [pointCountConst_def]
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ d - 1 := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : 0 ≤ 1 + (d : ℝ) + (Real.log 2)⁻¹ := by positivity
  have hinner : 1 ≤ 1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) := by
    nlinarith [pow_nonneg hbase (d - 1)]
  positivity

/-- From `(2 : ℝ) ^ (m - 1) < (N : ℝ)` and `0 < N`, deduce `m < 1 + Real.logb 2 N`. -/
theorem nat_lt_one_add_logb_two_of_two_pow_sub_one_lt {m N : ℕ} (hN : 0 < N)
    (hm : (2 : ℝ) ^ (m - 1) < (N : ℝ)) :
    (m : ℝ) < 1 + Real.logb 2 (N : ℝ) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hm0 : m = 0
  · subst hm0
    have hlog_nonneg : 0 ≤ Real.logb 2 (N : ℝ) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (Real.log_pos (by norm_num)).le
    simp only [Nat.cast_zero]
    linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hlog : Real.logb 2 ((2 : ℝ) ^ (m - 1)) < Real.logb 2 (N : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hm
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hm1,
      Nat.cast_one] at hlog
    linarith

/-- Lower bound `N < N * R * S` and `2 ≤ S` (`no_points`) for `N > 2`, `1 ≤ R`, `K > 1`, and
`S = ⌈2 K R log N⌉₊`. -/
theorem lt_pointCount {N R : ℕ} {K : ℝ} (hN : 2 < N) (hR : 1 ≤ R) (hK : 1 < K) :
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    2 ≤ S ∧ N < N * R * S := by
  intro S
  have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h2S : 2 < (S : ℝ) := by
    have hKR : (1 : ℝ) ≤ K * (R : ℝ) := one_le_mul_of_one_le_of_one_le hK.le hRreal
    have h1 : 2 < 2 * (K * (R : ℝ)) * Real.log (N : ℝ) := by nlinarith
    have h1' : 2 < 2 * K * (R : ℝ) * Real.log (N : ℝ) := by
      simpa only [mul_assoc] using h1
    exact h1'.trans_le (Nat.le_ceil _)
  have hS2 : 2 ≤ S := by
    have : 2 < S := by exact_mod_cast h2S
    omega
  have hRS : 1 < R * S := by nlinarith
  have hN0 : 0 < N := by omega
  have hlt : N < N * R * S := by
    calc
      N = N * 1 := (mul_one N).symm
      _ < N * (R * S) := Nat.mul_lt_mul_of_pos_left hRS hN0
      _ = N * R * S := (mul_assoc N R S).symm
  exact ⟨hS2, hlt⟩

/-- Upper bound `N * R * S ≤ pointCountConst d * K * N * (log N)^(2d - 1)` (`no_points`). -/
theorem pointCount_le {d N R m : ℕ} {K : ℝ} (hd : 0 < d) (hN : 2 < N) (hR1 : 1 ≤ R)
    (hR2 : (R : ℝ) ≤ 1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1))
    (hm : (m : ℝ) < 1 + Real.logb 2 (N : ℝ)) (hK : 1 < K) :
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    ((N * R * S : ℕ) : ℝ) ≤ pointCountConst d * K * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * d - 1) := by
  intro S
  have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_add_le : (m : ℝ) + d ≤ (1 + (d : ℝ) + (Real.log 2)⁻¹) * Real.log (N : ℝ) := by
    have hlogb : Real.logb 2 (N : ℝ) = (Real.log 2)⁻¹ * Real.log (N : ℝ) := by
      rw [Real.logb, div_eq_inv_mul]
    have h1d : 1 + (d : ℝ) ≤ (1 + (d : ℝ)) * Real.log (N : ℝ) := by
      nlinarith
    linarith [hm, hlogb, h1d]
  have hpow_le : ((m : ℝ) + d) ^ (d - 1) ≤
      (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) * (Real.log (N : ℝ)) ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm_add_le (d - 1)
  have hlog_pow1 : 1 ≤ (Real.log (N : ℝ)) ^ (d - 1) := one_le_pow₀ hlogN_gt1.le
  have h3d : 0 ≤ (3 : ℝ) ^ d - 1 := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  let B : ℝ := 1 + ((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)
  have hR_bound : (R : ℝ) ≤ B * (Real.log (N : ℝ)) ^ (d - 1) := by
    calc
      (R : ℝ) ≤ 1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1) := hR2
      _ ≤ 1 + ((3 : ℝ) ^ d - 1) *
            ((1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1) * (Real.log (N : ℝ)) ^ (d - 1)) := by
          gcongr
      _ = 1 + (((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)) *
            (Real.log (N : ℝ)) ^ (d - 1) := by ring
      _ ≤ 1 * (Real.log (N : ℝ)) ^ (d - 1) +
            (((3 : ℝ) ^ d - 1) * (1 + (d : ℝ) + (Real.log 2)⁻¹) ^ (d - 1)) *
              (Real.log (N : ℝ)) ^ (d - 1) := by nlinarith
      _ = B * (Real.log (N : ℝ)) ^ (d - 1) := by ring
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hS_le : (S : ℝ) ≤ 3 * K * (R : ℝ) * Real.log (N : ℝ) := by
    have hceil : (S : ℝ) < 2 * K * (R : ℝ) * Real.log (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hKR : (1 : ℝ) ≤ K * (R : ℝ) := one_le_mul_of_one_le_of_one_le hK.le hRreal
    have h1_le : 1 ≤ K * (R : ℝ) * Real.log (N : ℝ) := by nlinarith
    linarith
  have hexp : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
  calc
    ((N * R * S : ℕ) : ℝ) = (N : ℝ) * (R : ℝ) * (S : ℝ) := by push_cast; ring
    _ ≤ (N : ℝ) * (R : ℝ) * (3 * K * (R : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = 3 * K * (N : ℝ) * (R : ℝ) ^ 2 * Real.log (N : ℝ) := by ring
    _ ≤ 3 * K * (N : ℝ) * (B * (Real.log (N : ℝ)) ^ (d - 1)) ^ 2 * Real.log (N : ℝ) := by
        gcongr
    _ = (3 * B ^ 2) * K * (N : ℝ) *
          ((Real.log (N : ℝ)) ^ (2 * (d - 1)) * Real.log (N : ℝ)) := by
        rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2]
        ring
    _ = pointCountConst d * K * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * d - 1) := by
        rw [← pow_succ, hexp, pointCountConst_def]

/-- Reciprocal sampling-overhead bound (`bound_Np`): under the hypotheses of `pointCount_le`,
setting `p = N * R * S` gives `p / (pointCountConst d * K * (log p)^(2d - 1)) ≤ N < p`. -/
theorem div_pointCountConst_log_pow_le {d N R m : ℕ} {K : ℝ} (hd : 0 < d) (hN : 2 < N)
    (hR1 : 1 ≤ R) (hR2 : (R : ℝ) ≤ 1 + ((3 : ℝ) ^ d - 1) * ((m : ℝ) + d) ^ (d - 1))
    (hm : (m : ℝ) < 1 + Real.logb 2 (N : ℝ)) (hK : 1 < K) :
    let S := Nat.ceil (2 * K * (R : ℝ) * Real.log (N : ℝ))
    let p := N * R * S
    (p : ℝ) / (pointCountConst d * K * (Real.log (p : ℝ)) ^ (2 * d - 1)) ≤ (N : ℝ) ∧ N < p := by
  intro S p
  have hlt : N < p := (lt_pointCount hN hR1 hK).2
  refine ⟨?_, hlt⟩
  have hle := pointCount_le hd hN hR1 hR2 hm hK
  have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexpN : Real.exp 1 < (N : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexpN
  have hNp : (N : ℝ) < (p : ℝ) := by exact_mod_cast hlt
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by linarith) hNp.le
  have hlogp_pos : 0 < Real.log (p : ℝ) := (zero_lt_one.trans hlogN_gt1).trans_le hlog_le
  have hpow_le : (Real.log (N : ℝ)) ^ (2 * d - 1) ≤ (Real.log (p : ℝ)) ^ (2 * d - 1) :=
    pow_le_pow_left₀ (zero_lt_one.trans hlogN_gt1).le hlog_le (2 * d - 1)
  have hCpos : 0 < pointCountConst d := pointCountConst_pos d
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hden_pos : 0 < pointCountConst d * K * (Real.log (p : ℝ)) ^ (2 * d - 1) := by positivity
  rw [div_le_iff₀ hden_pos]
  calc
    (p : ℝ) ≤ pointCountConst d * K * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * d - 1) := hle
    _ ≤ pointCountConst d * K * (N : ℝ) * (Real.log (p : ℝ)) ^ (2 * d - 1) := by gcongr
    _ = (N : ℝ) * (pointCountConst d * K * (Real.log (p : ℝ)) ^ (2 * d - 1)) := by ring

end PointCountBounds

end Papers.arxiv_2511_09071
