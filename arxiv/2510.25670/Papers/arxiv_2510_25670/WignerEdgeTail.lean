module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.RandomMatrix.Wigner

import PaperLib.Probability.RandomMatrixUniversality.BeyEdgeBound
import PaperLib.Probability.RandomMatrixUniversality.BeyLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.LocalLawVertical
import PaperLib.Probability.RandomMatrixUniversality.SchurResolvent
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Unconditional Spectral-Edge Tail Bounds for Wigner Random Matrices

This module proves high-probability upper-tail bounds for the Euclidean operator norm of
normalized complex Hermitian and real symmetric Wigner random matrices `TauCeti.wignerMatrix ξ η n`
purely under standard Lean axioms, combining the exterior uniform local semicircle law
(`ProbabilityTheory.exterior_uniform_local_law`) and coarse spectral-radius tail
(`ProbabilityTheory.prob_exists_eigenvalue_gt_rpow_le`) from
`PaperLib.Probability.RandomMatrixUniversality`.

## Main declarations

- `Papers.arxiv_2510_25670.prob_exists_eigenvalue_gt_two_add_le`: for any asymptotic Wigner
  ensemble with uniform polynomial moments and any `κ > 0`, `D > 0`, the probability that an
  eigenvalue exceeds `2 + κ` in absolute value is at most `N ^ (-D)` for all sufficiently large `N`.
- `Papers.arxiv_2510_25670.tendsto_measureReal_l2_opNorm_wignerMatrix_le`: for any i.i.d.
  centered unit-variance complex Hermitian Wigner ensemble with finite moments of all orders and
  every `ε > 0`, `P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε} → 1` as `n → ∞`.
- `Papers.arxiv_2510_25670.tendsto_measureReal_l2_opNorm_realWigner_le`: specialization to real
  symmetric Wigner matrices with finite moments of all orders.
- `Papers.arxiv_2510_25670.tendsto_measureReal_l2_opNorm_wignerMatrix_le_of_hasSubgaussianMGF`:
  specialization to complex Hermitian Wigner matrices whose off-diagonal real/imaginary parts and
  diagonal entries have sub-Gaussian moment-generating functions.
- `Papers.arxiv_2510_25670.tendsto_measureReal_l2_opNorm_realWigner_le_of_hasSubgaussianMGF`:
  specialization to real symmetric Wigner matrices with sub-Gaussian entries.
-/

public section

namespace Papers.arxiv_2510_25670

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal Matrix.Norms.L2Operator

private lemma exists_nat_rpow_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

/-- **Uniform spectral-edge outlier elimination beyond `±(2 + κ)`:** for any asymptotic generalized
Wigner parameters `(c₁, c₂, c₃)`, uniform polynomial moment sequence `μ_mom`, edge margin `κ > 0`,
and decay exponent `D > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀` and every asymptotic
Wigner matrix with uniform moments `μ_mom`, every eigenvalue satisfies `|λ_j| ≤ 2 + κ` outside an
event of probability at most `N ^ (-D)`. -/
theorem prob_exists_eigenvalue_gt_two_add_le.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ_mom : ℕ → ℝ) {κ D : ℝ} (hκ : 0 < κ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
          2 + κ < |(hW.isHermitian ω).eigenvalues₀ j|} ≤ (N : ℝ) ^ (-D) := by
  let C_κ : ℝ := 1 / κ ^ 2
  have hCκ_pos : 0 < C_κ := by positivity
  obtain ⟨N1, _, hN1⟩ := prob_exists_eigenvalue_gt_rpow_le.{u}
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) μ_mom (α := 1 / 10) (D := D + 1) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := exterior_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom
    (κ := κ) (α := 1 / 10) (γ := 1 / 3) (Y₀ := 2) (ε := 1 / 20) (D := D + 1)
    hκ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
  obtain ⟨N3, hN3⟩ := exists_nat_rpow_le (C := 3 + 2 * C_κ) (δ := 17 / 60)
    (by positivity) (by norm_num)
  refine ⟨max 2 (max N1 (max N2 N3)), (by norm_num : 1 ≤ 2).trans (le_max_left _ _),
    fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hN2_real : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
  have hge1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hge2 : N2 ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hN
  have hge3 : N3 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hN
  let E_rad : Set Ω := {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
    (N : ℝ) ^ ((1 : ℝ) / 10) < |(hW.isHermitian ω).eigenvalues₀ j|}
  let E_ext : Set Ω := {ω : Ω | ¬ ∀ z : ℂ, 2 + κ ≤ |z.re| →
    |z.re| ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
    (N : ℝ) ^ (-(1 - (1 / 3 : ℝ))) ≤ z.im → z.im ≤ 2 →
    (∀ i : Fin N,
      ‖(H ω - z • 1)⁻¹ i i - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 20) * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(H ω - z • 1)⁻¹ i j‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 20) * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ ((1 : ℝ) / 20) * localLawAveragedScale N z}
  have hsub : {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
      2 + κ < |(hW.isHermitian ω).eigenvalues₀ j|} ⊆ E_rad ∪ E_ext := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_rad, hnot_ext⟩
    simp only [E_rad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot_rad
    simp only [E_ext, Set.mem_ofPred_eq, not_not] at hnot_ext
    rcases hω with ⟨j, hj⟩
    set lam : ℝ := (hW.isHermitian ω).eigenvalues₀ j
    set η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
    have hη_le2 : η ≤ 2 :=
      (Real.rpow_le_one_of_one_le_of_nonpos hN1_real (by norm_num)).trans (by norm_num)
    set z : ℂ := ⟨lam, η⟩
    have hz_re : z.re = lam := rfl
    have hz_im : z.im = η := rfl
    have hgood := (hnot_ext z (by rw [hz_re]; linarith) (by rw [hz_re]; exact hnot_rad j)
      (by rw [hz_im]; dsimp only [η]; exact le_of_eq (by congr 1; norm_num))
      (by rw [hz_im]; exact hη_le2)).2.2
    have hNη_inv : ((N : ℝ) * η)⁻¹ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      calc ((N : ℝ) * η)⁻¹
          = ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ := by
              dsimp only [η]; rw [Real.rpow_one]
        _ = ((N : ℝ) ^ ((1 : ℝ) + -(2 : ℝ) / 3))⁻¹ := by rw [← Real.rpow_add hN_pos]
        _ = (N : ℝ) ^ (-((1 : ℝ) + -(2 : ℝ) / 3)) := (Real.rpow_neg hN_pos.le _).symm
        _ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by congr 1; norm_num
    have hlo : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im := by
      have h1 := inv_mul_im_le_im_stieltjes_at_eigenvalue hN_ge1 (hW.isHermitian ω) j hη_pos
      rwa [hNη_inv] at h1
    have hmsc_le : (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤
        C_κ * η := by
      have h := im_resolventTransform_semicircleReal_zero_one_le_div_sq
        (hz_im ▸ hη_pos) hκ (by rw [hz_re]; linarith)
      rw [hz_im] at h
      calc (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im
          ≤ η / κ ^ 2 := h
        _ = C_κ * η := by dsimp only [C_κ]; ring
    have hscale_le : localLawAveragedScale N z ≤ (2 + C_κ) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [localLawAveragedScale_def, hz_im]
      have h1 : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      have h2 : (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im /
          ((N : ℝ) * η) ≤ C_κ * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        calc (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im / ((N : ℝ) * η)
            ≤ (C_κ * η) / ((N : ℝ) * η) := div_le_div_of_nonneg_right hmsc_le (by positivity)
          _ = C_κ * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne', hη_pos.ne']
          _ ≤ C_κ * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left h1 hCκ_pos.le
      have h3 : ((N : ℝ) * η)⁻¹ ^ 2 = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [hNη_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
        congr 1; norm_num
      linarith
    have him_diff :
        (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im -
          (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤
        (2 + C_κ) * (N : ℝ) ^ (-(37 : ℝ) / 60) := by
      have h1 : (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im -
          (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ := by
        have hsub_im : (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im =
          (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im -
            (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im := rfl
        rw [← hsub_im]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * localLawAveragedScale N z := h1.trans hgood
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * ((2 + C_κ) * (N : ℝ) ^ (-(2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hscale_le (by positivity)
        _ = (2 + C_κ) * ((N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
        _ = (2 + C_κ) * (N : ℝ) ^ (-(37 : ℝ) / 60) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have hη_le_37 : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ (N : ℝ) ^ (-(37 : ℝ) / 60) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    have hmsc_37 : (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im ≤
        C_κ * (N : ℝ) ^ (-(37 : ℝ) / 60) :=
      hmsc_le.trans (mul_le_mul_of_nonneg_left hη_le_37 hCκ_pos.le)
    have hcomb : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (2 + 2 * C_κ) * (N : ℝ) ^ (-(37 : ℝ) / 60) := by
      linarith
    have hcontra : (N : ℝ) ^ ((17 : ℝ) / 60) ≤ 2 + 2 * C_κ := by
      have hmul := mul_le_mul_of_nonneg_right hcomb
        (Real.rpow_pos_of_pos hN_pos ((37 : ℝ) / 60)).le
      have hL : (N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ ((37 : ℝ) / 60) =
          (N : ℝ) ^ ((17 : ℝ) / 60) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hR : (2 + 2 * C_κ) * (N : ℝ) ^ (-(37 : ℝ) / 60) * (N : ℝ) ^ ((37 : ℝ) / 60) =
          2 + 2 * C_κ := by
        rw [mul_assoc, ← Real.rpow_add hN_pos, show -(37 : ℝ) / 60 + 37 / 60 = 0 by ring,
          Real.rpow_zero, mul_one]
      linarith
    have h3 : 3 + 2 * C_κ ≤ (N : ℝ) ^ ((17 : ℝ) / 60) := hN3 N hge3
    linarith
  calc P.real {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
          2 + κ < |(hW.isHermitian ω).eigenvalues₀ j|}
      ≤ P.real (E_rad ∪ E_ext) := measureReal_mono hsub
    _ ≤ P.real E_rad + P.real E_ext := measureReal_union_le _ _
    _ ≤ (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) :=
        add_le_add (hN1 N hge1 P H hW hMom) (hN2 N hge2 P H hW hMom)
    _ = 2 * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-D)) := by
        have hsplit : (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-D) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        rw [hsplit]; ring
    _ = (2 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-D) := by
        rw [Real.rpow_neg_one]; ring
    _ ≤ 1 * (N : ℝ) ^ (-D) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← div_eq_mul_inv, div_le_one hN_pos]; exact hN2_real
    _ = (N : ℝ) ^ (-D) := one_mul _

private lemma exists_abs_eigenvalues₀_gt_of_l2_opNorm_gt {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hgt : M < ‖A‖) :
    ∃ j : Fin (Fintype.card (Fin N)), M < |hA.eigenvalues₀ j| := by
  by_contra hall
  push Not at hall
  have hle : ‖hA.eigenvalues‖ ≤ M := by
    rw [pi_norm_le_iff_of_nonneg hM]
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    have hi : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      have h := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
      rwa [Equiv.apply_symm_apply] at h
    rw [Real.norm_eq_abs, hi]
    exact hall (e.symm i)
  rw [← hA.l2_opNorm_eq_norm_eigenvalues] at hle
  linarith

private lemma upperTri_embed_injective (N : ℕ) :
    Function.Injective (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      if h : p.1.1.val < p.1.2.val then
        (Sum.inl ⟨(p.1.1.val, p.1.2.val), h⟩ : TauCeti.StrictUpper ⊕ ℕ)
      else Sum.inr p.1.1.val) := by
  intro p q hpq
  dsimp only at hpq
  by_cases hp : p.1.1.val < p.1.2.val <;> by_cases hq : q.1.1.val < q.1.2.val
  · simp only [dite_eq_left hp, dite_eq_left hq] at hpq
    have hpair := Subtype.ext_iff.mp (Sum.inl.inj hpq)
    have h1 : p.1.1 = q.1.1 := Fin.ext (congr_arg Prod.fst hpair)
    have h2 : p.1.2 = q.1.2 := Fin.ext (congr_arg Prod.snd hpair)
    exact Subtype.ext (Prod.ext h1 h2)
  · simp only [dite_eq_left hp, dite_eq_right hq] at hpq
    exact (Sum.inl_ne_inr hpq).elim
  · simp only [dite_eq_right hp, dite_eq_left hq] at hpq
    exact (Sum.inr_ne_inl hpq).elim
  · simp only [dite_eq_right hp, dite_eq_right hq] at hpq
    have hp_eq : p.1.1.val = p.1.2.val := le_antisymm p.2 (not_lt.mp hp)
    have hq_eq : q.1.1.val = q.1.2.val := le_antisymm q.2 (not_lt.mp hq)
    have h1val : p.1.1.val = q.1.1.val := Sum.inr.inj hpq
    exact Subtype.ext (Prod.ext (Fin.ext h1val) (Fin.ext (hp_eq.symm.trans (h1val.trans hq_eq))))

private lemma isAsymptoticWignerMatrix_wignerMatrix
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hξ_meas : ∀ ij, Measurable (ξ ij)) (hη_meas : ∀ i, Measurable (η i))
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (ξ ij) (ξ ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, IdentDistrib (η i) (η 0) P P)
    (hξ_mean : ∫ ω, ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω ∂P = 0)
    (hη_mean : ∫ ω, η 0 ω ∂P = 0)
    (hξ_var : ∫ ω, ‖ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω‖ ^ 2 ∂P = 1)
    (hξ_mem2 : MemLp (ξ ⟨(0, 1), Nat.zero_lt_one⟩) 2 P)
    (hη_mem2 : MemLp (η 0) 2 P) {N : ℕ} (hN : 1 ≤ N) :
    let σ_sq : ℝ := ∫ ω, η 0 ω ^ 2 ∂P
    IsAsymptoticWignerMatrix (TauCeti.wignerMatrix ξ η N) P 1 (max 1 σ_sq) |σ_sq - 1| := by
  intro σ_sq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_sqrt : (Real.sqrt N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hσ_nonneg : 0 ≤ σ_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hξ_mem2_all : ∀ ij : TauCeti.StrictUpper, MemLp (ξ ij) 2 P :=
    fun ij ↦ ((hξ_ident ij).memLp_iff (p := 2)).mpr hξ_mem2
  have hη_mem2_all : ∀ i : ℕ, MemLp (η i) 2 P :=
    fun i ↦ ((hη_ident i).memLp_iff (p := 2)).mpr hη_mem2
  have hξ_mean_all : ∀ ij : TauCeti.StrictUpper, ∫ ω, ξ ij ω ∂P = 0 :=
    fun ij ↦ (hξ_ident ij).integral_eq.trans hξ_mean
  have hη_mean_all : ∀ i : ℕ, ∫ ω, η i ω ∂P = 0 :=
    fun i ↦ (hη_ident i).integral_eq.trans hη_mean
  have hξ_var_all : ∀ ij : TauCeti.StrictUpper, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = 1 := fun ij ↦ by
    have hcomp := (hξ_ident ij).comp (continuous_norm.pow 2).measurable
    exact hcomp.integral_eq.trans hξ_var
  have hη_var_all : ∀ i : ℕ, ∫ ω, η i ω ^ 2 ∂P = σ_sq := fun i ↦ by
    have hcomp := (hη_ident i).comp (continuous_id.pow 2).measurable
    exact hcomp.integral_eq
  have hentry_var_ne : ∀ i j : Fin N, i ≠ j →
      ∫ ω, ‖TauCeti.wignerMatrix ξ η N ω i j‖ ^ 2 ∂P = (N : ℝ)⁻¹ := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hnorm : ∀ ω, ‖TauCeti.wignerMatrix ξ η N ω i j‖ ^ 2 =
        (N : ℝ)⁻¹ * (if h : i.val < j.val then ‖ξ ⟨(i.val, j.val), h⟩ ω‖ ^ 2
          else ‖ξ ⟨(j.val, i.val), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩ ω‖ ^ 2) := by
      intro ω
      by_cases h : i.val < j.val
      · rw [dite_eq_left h, TauCeti.wignerMatrix_apply_of_lt ξ η ω h, norm_mul, mul_pow,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow, hsq_sqrt]
      · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp h) hne.symm
        rw [dite_eq_right h, TauCeti.wignerMatrix_apply_of_gt ξ η ω hgt, norm_mul, mul_pow,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow, hsq_sqrt,
          Complex.star_def, RCLike.norm_conj]
    simp_rw [hnorm]
    rw [integral_const_mul]
    split_ifs with h
    · rw [hξ_var_all ⟨(i.val, j.val), h⟩, mul_one]
    · rw [hξ_var_all ⟨(j.val, i.val), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩, mul_one]
  have hentry_var_self : ∀ i : Fin N,
      ∫ ω, ‖TauCeti.wignerMatrix ξ η N ω i i‖ ^ 2 ∂P = σ_sq / (N : ℝ) := by
    intro i
    have hnorm : ∀ ω, ‖TauCeti.wignerMatrix ξ η N ω i i‖ ^ 2 =
        (N : ℝ)⁻¹ * η i.val ω ^ 2 := by
      intro ω
      rw [TauCeti.wignerMatrix_apply_self ξ η ω i, norm_mul, mul_pow, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow, hsq_sqrt,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    rw [integral_const_mul, hη_var_all i.val, div_eq_inv_mul]
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨zero_lt_one, le_max_left _ _, abs_nonneg _,
    fun ω ↦ TauCeti.wignerMatrix_isHermitian ξ η ω N,
    fun i j ↦ ?_, ?_,
    fun i j ↦ TauCeti.memLp_wignerMatrix_apply
      (fun ij _ ↦ hξ_mem2_all ij) (fun k _ ↦ hη_mem2_all k) i j,
    fun i j ↦ TauCeti.integral_wignerMatrix_apply_eq_zero
      (fun ij _ ↦ hξ_mean_all ij) (fun k _ ↦ hη_mean_all k) i j,
    fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hmeas : Measurable (TauCeti.wignerMatrix ξ η N) :=
      TauCeti.measurable_wignerMatrix (fun ij _ ↦ hξ_meas ij) (fun k _ ↦ hη_meas k)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hmeas
  · let embed : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → TauCeti.StrictUpper ⊕ ℕ := fun p ↦
      if h : p.1.1.val < p.1.2.val then Sum.inl ⟨(p.1.1.val, p.1.2.val), h⟩
      else Sum.inr p.1.1.val
    have hpre := hindep.precomp (upperTri_embed_injective N)
    have hcomp := hpre.comp (fun _ (z : ℂ) ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ * z)
      (fun _ ↦ measurable_const.mul measurable_id)
    convert hcomp using 1
    funext p ω
    dsimp only [Function.comp_apply, embed]
    split_ifs with h
    · exact TauCeti.wignerMatrix_apply_of_lt ξ η ω h
    · have heq : p.1.1 = p.1.2 := Fin.ext (le_antisymm p.2 (not_lt.mp h))
      rw [← heq]
      exact TauCeti.wignerMatrix_apply_self ξ η ω p.1.1
  · have hsum : ∑ j : Fin N, ∫ ω, ‖TauCeti.wignerMatrix ξ η N ω i j‖ ^ 2 ∂P =
        1 + (σ_sq - 1) / (N : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hentry_var_self i]
      have herase : ∑ j ∈ Finset.univ.erase i,
          ∫ ω, ‖TauCeti.wignerMatrix ξ η N ω i j‖ ^ 2 ∂P = ((N : ℝ) - 1) * (N : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl fun j hj ↦ hentry_var_ne i j (Finset.ne_of_mem_erase hj).symm]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [herase]
      field_simp [hN_pos.ne']
      ring
    rw [hsum, add_sub_cancel_left, abs_div, abs_of_pos hN_pos]
  · rw [hentry_var_ne i j hij, one_div]
  · by_cases hij : i = j
    · subst hij
      rw [hentry_var_self i]
      exact div_le_div_of_nonneg_right (le_max_right 1 σ_sq) hN_pos.le
    · rw [hentry_var_ne i j hij, ← one_div]
      exact div_le_div_of_nonneg_right (le_max_left 1 σ_sq) hN_pos.le

/-- **Super-polynomial upper-tail decay for `TauCeti.wignerMatrix`:** for any i.i.d. centered
unit-variance complex Hermitian Wigner ensemble with finite moments of all orders, every `ε > 0`,
and every `D > 0`, `P.real {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖} ≤ n ^ (-D)` for all
sufficiently large `n`. -/
theorem eventually_measureReal_l2_opNorm_wignerMatrix_gt_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (ξ ij) (ξ ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, IdentDistrib (η i) (η 0) P P)
    (hξ_mean : ∫ ω, ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω ∂P = 0)
    (hη_mean : ∫ ω, η 0 ω ∂P = 0)
    (hξ_var : ∫ ω, ‖ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω‖ ^ 2 ∂P = 1)
    (hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ ⟨(0, 1), Nat.zero_lt_one⟩) p P)
    (hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      P.real {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖} ≤ (n : ℝ) ^ (-D) := by
  let ij₀ : TauCeti.StrictUpper := ⟨(0, 1), Nat.zero_lt_one⟩
  let ξ' : TauCeti.StrictUpper → Ω → ℂ := fun ij ↦ (hξ_ident ij).aemeasurable_fst.mk (ξ ij)
  let η' : ℕ → Ω → ℝ := fun i ↦ (hη_ident i).aemeasurable_fst.mk (η i)
  have hξ'_meas : ∀ ij, Measurable (ξ' ij) := fun ij ↦ (hξ_ident ij).aemeasurable_fst.measurable_mk
  have hη'_meas : ∀ i, Measurable (η' i) := fun i ↦ (hη_ident i).aemeasurable_fst.measurable_mk
  have hξ'_ae : ∀ ij, ξ ij =ᵐ[P] ξ' ij := fun ij ↦ (hξ_ident ij).aemeasurable_fst.ae_eq_mk
  have hη'_ae : ∀ i, η i =ᵐ[P] η' i := fun i ↦ (hη_ident i).aemeasurable_fst.ae_eq_mk
  have hindep' : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ' (fun i ω ↦ (η' i ω : ℂ)) k) P := by
    refine hindep.congr fun k ↦ ?_
    rcases k with ij | i
    · exact hξ'_ae ij
    · filter_upwards [hη'_ae i] with ω hω
      simp [hω]
  have hξ'_ident : ∀ ij, IdentDistrib (ξ' ij) (ξ' ij₀) P P := fun ij ↦
    ((IdentDistrib.of_ae_eq (hξ'_meas ij).aemeasurable (hξ'_ae ij).symm).trans
      (hξ_ident ij)).trans (IdentDistrib.of_ae_eq (hξ_ident ij₀).aemeasurable_fst (hξ'_ae ij₀))
  have hη'_ident : ∀ i, IdentDistrib (η' i) (η' 0) P P := fun i ↦
    ((IdentDistrib.of_ae_eq (hη'_meas i).aemeasurable (hη'_ae i).symm).trans
      (hη_ident i)).trans (IdentDistrib.of_ae_eq (hη_ident 0).aemeasurable_fst (hη'_ae 0))
  have hξ'_mean : ∫ ω, ξ' ij₀ ω ∂P = 0 := (integral_congr_ae (hξ'_ae ij₀).symm).trans hξ_mean
  have hη'_mean : ∫ ω, η' 0 ω ∂P = 0 := (integral_congr_ae (hη'_ae 0).symm).trans hη_mean
  have hξ'_var : ∫ ω, ‖ξ' ij₀ ω‖ ^ 2 ∂P = 1 := by
    refine (integral_congr_ae ?_).trans hξ_var
    filter_upwards [hξ'_ae ij₀] with ω hω; rw [hω]
  have hξ'_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ' ij₀) p P :=
    fun p hp ↦ (hξ_mem p hp).ae_eq (hξ'_ae ij₀)
  have hη'_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η' 0) p P :=
    fun p hp ↦ (hη_mem p hp).ae_eq (hη'_ae 0)
  let σ_sq : ℝ := ∫ ω, η' 0 ω ^ 2 ∂P
  let μ_mom : ℕ → ℝ := fun p ↦ max (∫ ω, ‖ξ' ij₀ ω‖ ^ p ∂P) (∫ ω, |η' 0 ω| ^ p ∂P)
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := prob_exists_eigenvalue_gt_two_add_le
    (c₁ := 1) (c₂ := max 1 σ_sq) (c₃ := |σ_sq - 1|) zero_lt_one (le_max_left _ _) (abs_nonneg _)
    μ_mom hε hD
  refine ⟨N₀, hN₀_ge1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀_ge1.trans hn
  have hsqrt_ne : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)).ne'
  have hW : IsAsymptoticWignerMatrix (TauCeti.wignerMatrix ξ' η' n) P 1 (max 1 σ_sq) |σ_sq - 1| :=
    isAsymptoticWignerMatrix_wignerMatrix P hξ'_meas hη'_meas hindep' hξ'_ident hη'_ident
      hξ'_mean hη'_mean hξ'_var (hξ'_mem 2 (by norm_num)) (hη'_mem 2 (by norm_num)) hn1
  have hMom : ∀ p : ℕ, 1 ≤ p → ∀ i j : Fin n,
      MemLp (fun ω ↦ ((Real.sqrt n : ℝ) : ℂ) * TauCeti.wignerMatrix ξ' η' n ω i j) p P ∧
      ∫ ω, ‖((Real.sqrt n : ℝ) : ℂ) * TauCeti.wignerMatrix ξ' η' n ω i j‖ ^ p ∂P ≤ μ_mom p := by
    intro p hp i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hpt : ∀ ω, ((Real.sqrt n : ℝ) : ℂ) * TauCeti.wignerMatrix ξ' η' n ω i j =
          ξ' ⟨(i.val, j.val), hlt⟩ ω := fun ω ↦ by
        rw [TauCeti.wignerMatrix_apply_of_lt ξ' η' ω hlt, mul_inv_cancel_left₀ hsqrt_ne]
      simp_rw [hpt]
      refine ⟨((hξ'_ident ⟨(i.val, j.val), hlt⟩).memLp_iff (p := p)).mpr (hξ'_mem p hp), ?_⟩
      have heq_int := ((hξ'_ident ⟨(i.val, j.val), hlt⟩).comp
        (continuous_norm.pow p).measurable).integral_eq
      dsimp only [Function.comp_apply, Pi.pow_apply] at heq_int
      exact heq_int.le.trans (le_max_left _ _)
    · obtain rfl := Fin.ext heq
      have hpt : ∀ ω, ((Real.sqrt n : ℝ) : ℂ) * TauCeti.wignerMatrix ξ' η' n ω i i =
          (η' i.val ω : ℂ) := fun ω ↦ by
        rw [TauCeti.wignerMatrix_apply_self ξ' η' ω i, mul_inv_cancel_left₀ hsqrt_ne]
      simp_rw [hpt]
      have hmem_i : MemLp (η' i.val) p P :=
        ((hη'_ident i.val).memLp_iff (p := p)).mpr (hη'_mem p hp)
      refine ⟨hmem_i.norm.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hmem_i.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by simp), ?_⟩
      simp_rw [Complex.norm_real, Real.norm_eq_abs]
      have heq_int := ((hη'_ident i.val).comp (continuous_abs.pow p).measurable).integral_eq
      dsimp only [Function.comp_apply, Pi.pow_apply] at heq_int
      exact heq_int.le.trans (le_max_right _ _)
    · have hpt : ∀ ω, ((Real.sqrt n : ℝ) : ℂ) * TauCeti.wignerMatrix ξ' η' n ω i j =
          star (ξ' ⟨(j.val, i.val), hgt⟩ ω) := fun ω ↦ by
        rw [TauCeti.wignerMatrix_apply_of_gt ξ' η' ω hgt, mul_inv_cancel_left₀ hsqrt_ne]
      simp_rw [hpt]
      have hmem_ji : MemLp (ξ' ⟨(j.val, i.val), hgt⟩) p P :=
        ((hξ'_ident ⟨(j.val, i.val), hgt⟩).memLp_iff (p := p)).mpr (hξ'_mem p hp)
      refine ⟨hmem_ji.norm.mono'
        (continuous_star.comp_aestronglyMeasurable hmem_ji.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by simp), ?_⟩
      simp_rw [norm_star]
      have heq_int := ((hξ'_ident ⟨(j.val, i.val), hgt⟩).comp
        (continuous_norm.pow p).measurable).integral_eq
      dsimp only [Function.comp_apply, Pi.pow_apply] at heq_int
      exact heq_int.le.trans (le_max_left _ _)
  have hmat_ae : ∀ᵐ ω ∂P, TauCeti.wignerMatrix ξ η n ω = TauCeti.wignerMatrix ξ' η' n ω := by
    have hdiag : ∀ᵐ ω ∂P, ∀ i : Fin n, η i.val ω = η' i.val ω :=
      ae_all_iff.mpr fun i ↦ hη'_ae i.val
    have hoff : ∀ᵐ ω ∂P, ∀ p : Fin n × Fin n,
        ∀ h : p.1.val < p.2.val, ξ ⟨(p.1.val, p.2.val), h⟩ ω = ξ' ⟨(p.1.val, p.2.val), h⟩ ω := by
      refine ae_all_iff.mpr fun p ↦ ?_
      by_cases h : p.1.val < p.2.val
      · filter_upwards [hξ'_ae ⟨(p.1.val, p.2.val), h⟩] with ω hω _
        exact hω
      · exact Eventually.of_forall fun _ hlt ↦ (h hlt).elim
    filter_upwards [hdiag, hoff] with ω hωd hωo
    exact TauCeti.wignerMatrix_congr ω
      (fun ij hij ↦ hωo (⟨ij.1.1, lt_trans ij.2 hij⟩, ⟨ij.1.2, hij⟩) ij.2)
      (fun i hi ↦ hωd ⟨i, hi⟩)
  have hcongr : P.real {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖} =
      P.real {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ' η' n ω‖} := by
    refine measureReal_congr ?_
    filter_upwards [hmat_ae] with ω hω
    rw [hω]
  rw [hcongr]
  have hsub : {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ' η' n ω‖} ⊆
      {ω | ∃ j : Fin (Fintype.card (Fin n)),
        2 + ε < |(hW.isHermitian ω).eigenvalues₀ j|} :=
    fun ω hω ↦ exists_abs_eigenvalues₀_gt_of_l2_opNorm_gt (hW.isHermitian ω) (by linarith) hω
  exact (measureReal_mono hsub).trans (hN₀ n hn P (TauCeti.wignerMatrix ξ' η' n) hW hMom)

/-- **High-probability spectral-norm bound for normalized Wigner matrices (all-moments form):**
for any i.i.d. centered unit-variance complex Hermitian Wigner ensemble with finite moments of all
orders and every `ε > 0`, `P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_l2_opNorm_wignerMatrix_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (ξ ij) (ξ ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, IdentDistrib (η i) (η 0) P P)
    (hξ_mean : ∫ ω, ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω ∂P = 0)
    (hη_mean : ∫ ω, η 0 ω ∂P = 0)
    (hξ_var : ∫ ω, ‖ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω‖ ^ 2 ∂P = 1)
    (hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ ⟨(0, 1), Nat.zero_lt_one⟩) p P)
    (hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε})
      Filter.atTop (nhds 1) := by
  obtain ⟨N₀, _, hN₀⟩ := eventually_measureReal_l2_opNorm_wignerMatrix_gt_le P hindep hξ_ident
    hη_ident hξ_mean hη_mean hξ_var hξ_mem hη_mem hε zero_lt_one
  have hgt_zero : Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖})
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Real.rpow_neg_one, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    exact Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ hN₀ n hn⟩
  have hcompl_eq : ∀ n : ℕ, P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε} =
      1 - P.real {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖} := by
    intro n
    have haemeas : AEMeasurable (TauCeti.wignerMatrix ξ η n) P :=
      TauCeti.aemeasurable_wignerMatrix
        (fun ij _ ↦ (hξ_ident ij).aemeasurable_fst)
        (fun k _ ↦ (hη_ident k).aemeasurable_fst)
    have hnm : NullMeasurableSet {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖} P :=
      (continuous_norm.measurable.comp_aemeasurable haemeas).nullMeasurable
        measurableSet_Ioi
    have hset : {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε} =
        {ω | 2 + ε < ‖TauCeti.wignerMatrix ξ η n ω‖}ᶜ := by
      ext ω; simp [not_lt]
    rw [hset, measureReal_compl₀ hnm, probReal_univ]
  simp_rw [hcompl_eq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hgt_zero

/-- **High-probability spectral-norm bound for real symmetric Wigner matrices (all-moments form):**
for any i.i.d. centered unit-variance real symmetric Wigner ensemble with finite moments of all
orders and every `ε > 0`,
`P.real {ω | ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖ ≤ 2 + ε} → 1`. -/
theorem tendsto_measureReal_l2_opNorm_realWigner_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ_real : TauCeti.StrictUpper → Ω → ℝ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim ξ_real η) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (ξ_real ij) (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, IdentDistrib (η i) (η 0) P P)
    (hξ_mean : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ∂P = 0)
    (hη_mean : ∫ ω, η 0 ω ∂P = 0)
    (hξ_var : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ^ 2 ∂P = 1)
    (hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) p P)
    (hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      P.real {ω | ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖ ≤ 2 + ε})
      Filter.atTop (nhds 1) := by
  let ij₀ : TauCeti.StrictUpper := ⟨(0, 1), Nat.zero_lt_one⟩
  have hindepC : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim (fun ij ω ↦ (ξ_real ij ω : ℂ)) (fun i ω ↦ (η i ω : ℂ)) k) P := by
    convert hindep.comp (fun _ (x : ℝ) ↦ (x : ℂ)) (fun _ ↦ Complex.measurable_ofReal) with k ω
    rcases k with ij | i <;> rfl
  have hξ_identC : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (fun ω ↦ (ξ_real ij ω : ℂ)) (fun ω ↦ (ξ_real ij₀ ω : ℂ)) P P :=
    fun ij ↦ (hξ_ident ij).comp Complex.measurable_ofReal
  have hξ_meanC : ∫ ω, (ξ_real ij₀ ω : ℂ) ∂P = 0 := by
    rw [integral_complex_ofReal, hξ_mean, Complex.ofReal_zero]
  have hξ_varC : ∫ ω, ‖(ξ_real ij₀ ω : ℂ)‖ ^ 2 ∂P = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hξ_var
  have hξ_memC : ∀ p : ℕ, 1 ≤ p → MemLp (fun ω ↦ (ξ_real ij₀ ω : ℂ)) p P := by
    intro p hp
    have hp_real : MemLp (ξ_real ij₀) p P := hξ_mem p hp
    exact hp_real.norm.mono'
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hp_real.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simp)
  exact tendsto_measureReal_l2_opNorm_wignerMatrix_le P hindepC hξ_identC hη_ident hξ_meanC
    hη_mean hξ_varC hξ_memC hη_mem hε

/-- **High-probability spectral-norm bound for complex sub-Gaussian Wigner matrices:**
if the real and imaginary parts of the off-diagonal entries and the diagonal entries have
sub-Gaussian moment-generating functions and unit off-diagonal variance, then for every `ε > 0`,
`P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_l2_opNorm_wignerMatrix_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} {c_re c_im c_diag : ℝ≥0}
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (ξ ij) (ξ ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, IdentDistrib (η i) (η 0) P P)
    (hξ_re : HasSubgaussianMGF (fun ω ↦ (ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω).re) c_re P)
    (hξ_im : HasSubgaussianMGF (fun ω ↦ (ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω).im) c_im P)
    (hη_subG : HasSubgaussianMGF (η 0) c_diag P)
    (hξ_var : ∫ ω, ‖ξ ⟨(0, 1), Nat.zero_lt_one⟩ ω‖ ^ 2 ∂P = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | ‖TauCeti.wignerMatrix ξ η n ω‖ ≤ 2 + ε})
      Filter.atTop (nhds 1) := by
  let ij₀ : TauCeti.StrictUpper := ⟨(0, 1), Nat.zero_lt_one⟩
  have hξ_mean : ∫ ω, ξ ij₀ ω ∂P = 0 := by
    have hre_int : Integrable (fun ω ↦ ((ξ ij₀ ω).re : ℂ)) P :=
      (hξ_re.integrable).ofReal
    have him_int : Integrable (fun ω ↦ ((ξ ij₀ ω).im : ℂ) * Complex.I) P :=
      (hξ_im.integrable).ofReal.mul_const Complex.I
    have hdecomp : ξ ij₀ = fun ω ↦ ((ξ ij₀ ω).re : ℂ) + ((ξ ij₀ ω).im : ℂ) * Complex.I := by
      funext ω; exact (Complex.re_add_im (ξ ij₀ ω)).symm
    rw [hdecomp, integral_add hre_int him_int, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, hξ_re.integral_eq_zero, hξ_im.integral_eq_zero]
    simp
  have hη_mean : ∫ ω, η 0 ω ∂P = 0 := hη_subG.integral_eq_zero
  have hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ ij₀) p P := by
    intro p _
    have hre_p : MemLp (fun ω ↦ (ξ ij₀ ω).re) p P := by
      simpa using hξ_re.memLp (p : ℝ≥0)
    have him_p : MemLp (fun ω ↦ (ξ ij₀ ω).im) p P := by
      simpa using hξ_im.memLp (p : ℝ≥0)
    have hre_c : MemLp (fun ω ↦ ((ξ ij₀ ω).re : ℂ)) p P :=
      hre_p.norm.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hre_p.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by simp)
    have him_c : MemLp (fun ω ↦ ((ξ ij₀ ω).im : ℂ) * Complex.I) p P :=
      (him_p.norm.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable him_p.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by simp)).mul_const Complex.I
    have hdecomp : ξ ij₀ = fun ω ↦ ((ξ ij₀ ω).re : ℂ) + ((ξ ij₀ ω).im : ℂ) * Complex.I := by
      funext ω; exact (Complex.re_add_im (ξ ij₀ ω)).symm
    rw [hdecomp]
    exact hre_c.add him_c
  have hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P := fun p _ ↦ by
    simpa using hη_subG.memLp (p : ℝ≥0)
  exact tendsto_measureReal_l2_opNorm_wignerMatrix_le P hindep hξ_ident hη_ident hξ_mean hη_mean
    hξ_var hξ_mem hη_mem hε

/-- **High-probability spectral-norm bound for real symmetric sub-Gaussian Wigner matrices:**
if the real off-diagonal entries `ξ_real` and diagonal entries `η` are independent, identically
distributed, have sub-Gaussian moment-generating functions, and satisfy unit off-diagonal variance,
then for every `ε > 0`,
`P.real {ω | ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖ ≤ 2 + ε} → 1`. -/
theorem tendsto_measureReal_l2_opNorm_realWigner_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ_real : TauCeti.StrictUpper → Ω → ℝ} {η : ℕ → Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (hindep : iIndepFun (Sum.elim ξ_real η) P)
    (hξ_ident : ∀ ij : TauCeti.StrictUpper,
      IdentDistrib (ξ_real ij) (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) P P)
    (hη_ident : ∀ i : ℕ, IdentDistrib (η i) (η 0) P P)
    (hξ_subG : HasSubgaussianMGF (ξ_real ⟨(0, 1), Nat.zero_lt_one⟩) c₁ P)
    (hη_subG : HasSubgaussianMGF (η 0) c₂ P)
    (hξ_var : ∫ ω, ξ_real ⟨(0, 1), Nat.zero_lt_one⟩ ω ^ 2 ∂P = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      P.real {ω | ‖TauCeti.wignerMatrix (fun ij ω ↦ (ξ_real ij ω : ℂ)) η n ω‖ ≤ 2 + ε})
      Filter.atTop (nhds 1) := by
  let ij₀ : TauCeti.StrictUpper := ⟨(0, 1), Nat.zero_lt_one⟩
  have hξ_mem : ∀ p : ℕ, 1 ≤ p → MemLp (ξ_real ij₀) p P := fun p _ ↦ by
    simpa using hξ_subG.memLp (p : ℝ≥0)
  have hη_mem : ∀ p : ℕ, 1 ≤ p → MemLp (η 0) p P := fun p _ ↦ by
    simpa using hη_subG.memLp (p : ℝ≥0)
  exact tendsto_measureReal_l2_opNorm_realWigner_le P hindep hξ_ident hη_ident
    hξ_subG.integral_eq_zero hη_subG.integral_eq_zero hξ_var hξ_mem hη_mem hε

end Papers.arxiv_2510_25670
