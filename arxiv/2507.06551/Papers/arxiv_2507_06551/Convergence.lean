module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall
public import Papers.arxiv_2507_06551.Defs
public import Papers.arxiv_2507_06551.DiscreteOperators
public import Papers.arxiv_2507_06551.StabilityAndConvergence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Discrete Periodic Convergence Estimate (Theorem 4.3)

Formalization of the discrete residual-to-error estimate in Theorem 4.3
(`Manuscript.tex:1051-1129`):

* **`periodic_convergence_of_residuals`**: uniform-in-`h`, uniform-in-`Δt` convergence in the
  discrete $L^2((0,T]; L^2)$ norm for $m^2 < 7/2$, $0 < R_a, R_a^*$, `(H3)`, and `(H4)`.
  Multiplying the error equation by `dt` from the start and combining cumulative error
  summation `W n`, `Ξ n`, discrete summation by parts (`two_sum_gridInner_div_sum`), the
  discrete Fourier comparison (`gridNormSq_nodeDiffOp_mul_le`), and `ImplicitGronwall`
  eliminates the manuscript's unclosed `1/h^2` and `1/Δt` factors.
* **`periodic_convergence_of_residuals_succ`**: literal `0..N` range variant matching
  `Manuscript.tex:1066`.
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators

/-! ### 1. Auxiliary Discrete Estimates -/

section DiscreteConvergence

private lemma inv_one_sub_pow_le_exp' {dt M T : ℝ} {N : ℕ}
    (hdt : 0 ≤ dt) (hM : 0 ≤ M) (hdtM : dt * M ≤ 1 / 2) (hN : (N : ℝ) * dt ≤ T) :
    ((1 - dt * M)⁻¹) ^ N ≤ Real.exp (2 * M * T) := by
  set x := dt * M
  have hx0 : 0 ≤ x := mul_nonneg hdt hM
  have h1mx : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x + 2 * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h1mx]; nlinarith [sq_nonneg x]
  have hexp2 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr h1mx.le) (hinv_le.trans hexp2) N
  rw [← Real.exp_nat_mul] at hpow
  exact hpow.trans (Real.exp_le_exp.mpr (by
    rw [show (N : ℝ) * (2 * x) = 2 * M * ((N : ℝ) * dt) by dsimp only [x]; ring]
    exact mul_le_mul_of_nonneg_left hN (by linarith)))

private lemma gridInner_neg_left' {J : ℕ} [NeZero J] (h : ℝ) (X Y : ZMod J → ℝ) :
    gridInner h (-X) Y = -gridInner h X Y := by
  simp only [gridInner_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

private lemma gridInner_neg_right' {J : ℕ} [NeZero J] (h : ℝ) (X Y : ZMod J → ℝ) :
    gridInner h X (-Y) = -gridInner h X Y := by
  rw [gridInner_symm, gridInner_neg_left', gridInner_symm]

private lemma gridInner_abs_le_young' {J : ℕ} [NeZero J] {h eps : ℝ} (hh : 0 ≤ h)
    (heps : 0 < eps) (X Y : ZMod J → ℝ) :
    |gridInner h X Y| ≤ eps * gridNormSq h X + (1 / (4 * eps)) * gridNormSq h Y := by
  have hsum : |∑ i : ZMod J, X i * Y i| ≤
      eps * ∑ i : ZMod J, (X i) ^ 2 + (1 / (4 * eps)) * ∑ i : ZMod J, (Y i) ^ 2 := by
    have hpt : ∀ i : ZMod J,
        |X i * Y i| ≤ eps * (X i) ^ 2 + (1 / (4 * eps)) * (Y i) ^ 2 := fun i ↦ by
      have hdiff :
          0 ≤ 4 * eps * (eps * (X i) ^ 2 + (1 / (4 * eps)) * (Y i) ^ 2 - |X i| * |Y i|) := by
        calc 0 ≤ (2 * eps * |X i| - |Y i|) ^ 2 := sq_nonneg _
          _ = _ := by simp only [sub_sq, mul_pow, sq_abs]; field_simp [heps.ne']; ring
      rw [abs_mul]; linarith [nonneg_of_mul_nonneg_right hdiff (by linarith : 0 < 4 * eps)]
    calc |∑ i : ZMod J, X i * Y i|
        ≤ ∑ i : ZMod J, |X i * Y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ZMod J, (eps * (X i) ^ 2 + (1 / (4 * eps)) * (Y i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = eps * ∑ i : ZMod J, (X i) ^ 2 + (1 / (4 * eps)) * ∑ i : ZMod J, (Y i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [gridInner_apply, abs_mul, abs_of_nonneg hh, gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
  linarith [mul_le_mul_of_nonneg_left hsum hh]

private lemma gridNormSq_sum_le' {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h)
    (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    gridNormSq h (∑ k ∈ Finset.range n, v k) ≤
      (n : ℝ) * ∑ k ∈ Finset.range n, gridNormSq h (v k) := by
  have hsum : ∑ i : ZMod J, (∑ k ∈ Finset.range n, v k i) ^ 2 ≤
      (n : ℝ) * ∑ k ∈ Finset.range n, ∑ i : ZMod J, (v k i) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ)) (fun k ↦ v k i)
  have hmul := mul_le_mul_of_nonneg_left hsum hh
  simp_rw [gridNormSq_eq_sum_sq, Finset.sum_apply, ← Finset.mul_sum] at hmul ⊢
  linarith

private lemma gridNormSq_add_le' {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h) (X Y : ZMod J → ℝ) :
    gridNormSq h (X + Y) ≤ 2 * gridNormSq h X + 2 * gridNormSq h Y := by
  have hsub := gridNormSq_nonneg hh (X - Y)
  rw [gridNormSq_sub] at hsub; rw [gridNormSq_add]; linarith

private lemma gridNormSq_sub_le' {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h) (X Y : ZMod J → ℝ) :
    gridNormSq h (X - Y) ≤ 2 * gridNormSq h X + 2 * gridNormSq h Y := by
  rw [sub_eq_add_neg]
  refine (gridNormSq_add_le' hh X (-Y)).trans_eq ?_
  simp only [gridNormSq_eq_sum_sq, Pi.neg_apply, neg_sq]

private lemma gridInner_monotone_sub_nonneg' {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h)
    {φ : ℝ → ℝ} (hmono : Monotone φ) (A B : ZMod J → ℝ) :
    0 ≤ gridInner h (fun i ↦ φ (A i) - φ (B i)) (fun i ↦ A i - B i) := by
  rw [gridInner_apply]
  refine mul_nonneg hh (Finset.sum_nonneg fun i _ ↦ ?_)
  rcases le_total (A i) (B i) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hle)) (sub_nonpos.mpr hle)
  · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)

private lemma gridInner_div_ge' {J : ℕ} [NeZero J] {h Dmax : ℝ} (hh : 0 ≤ h)
    {D : ZMod J → ℝ} (hDpos : ∀ i : ZMod J, 0 < D i) (hDle : ∀ i : ZMod J, D i ≤ Dmax)
    (Z : ZMod J → ℝ) :
    (1 / Dmax) * gridNormSq h Z ≤ gridInner h Z (fun i ↦ Z i / D i) := by
  rw [gridNormSq_eq_sum_sq, gridInner_apply, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hh
  rw [show Z i * (Z i / D i) = (Z i) ^ 2 * (1 / D i) by ring, mul_comm (1 / Dmax)]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (hDpos i) (hDle i)) (sq_nonneg _)

private lemma gridNormSq_div_le' {J : ℕ} [NeZero J] {h Dmin : ℝ} (hh : 0 ≤ h) (hDmin : 0 < Dmin)
    {D : ZMod J → ℝ} (hDge : ∀ i : ZMod J, Dmin ≤ D i) (Z : ZMod J → ℝ) :
    gridNormSq h (fun i ↦ Z i / D i) ≤ (1 / Dmin) ^ 2 * gridNormSq h Z := by
  have hsum : ∑ i : ZMod J, (Z i / D i) ^ 2 ≤ (1 / Dmin) ^ 2 * ∑ i : ZMod J, (Z i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_pow, ← mul_one_div ((Z i) ^ 2), mul_comm ((1 / Dmin) ^ 2), one_div_pow]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (sq_pos_of_pos hDmin) (pow_le_pow_left₀ hDmin.le (hDge i) 2))
      (sq_nonneg _)
  rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]; linarith [mul_le_mul_of_nonneg_left hsum hh]

private lemma sum_smul_timeDiff_eq {J : ℕ} (dt : ℝ) (hdt : dt ≠ 0)
    (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), dt • timeDiff dt v k = v (n + 1) - v 0 := by
  have hterm : ∀ k : ℕ, dt • timeDiff dt v k = v (k + 1) - v k := fun k ↦ by
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, timeDiff_apply, smul_eq_mul]
    field_simp [hdt]
  simp_rw [hterm]
  exact Finset.sum_range_sub v (n + 1)

/-! ### 2. Discrete Residual-to-Error Estimate -/

/-- Repaired Theorem 4.3 (discrete residual-to-error estimate, `Manuscript.tex:1051-1129`):
for $m^2 < 7/2$, $0 < R_a, R_a^*$, `(H3)`, and `(H4)`, any periodic discrete solution `(C, Z)` with
`C 0 = c 0` satisfies the uniform-in-`h`, uniform-in-`Δt` $L^2((0, T]; L^2)$ convergence estimate
against the truncation residuals `periodicResidual1` and `periodicResidual2`. -/
theorem periodic_convergence_of_residuals {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    {u D : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) {φ : ℝ → ℝ} (h4 : IsModelH4 φ) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {f C Z c z : ℕ → ZMod J → ℝ},
          C 0 = c 0 →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val)) f C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h (C (n + 1) - c (n + 1)) ≤
            K * (∑ n ∈ Finset.range N, dt * gridNormSq h (periodicResidual1 m a2 mStar h dt
                (avgInvOp J mStar a2Star hmStar) φ (fun _ i ↦ u (gridNode xR J i.val))
                f c z n) +
              ∑ n ∈ Finset.range N, dt * gridNormSq h (periodicResidual2 m a2 h
                (fun i ↦ D (gridCenter xR J i.val)) (c (n + 1)) (z (n + 1)))) := by
  rcases (isModelH3_iff xR Dmin Dmax u D).mp h3 with ⟨hDmin, hDm, hu_per, hu_cd, -, hD_bnd⟩
  obtain ⟨Lu, Lu', -, -, hu_bdd, hu_lip⟩ := periodic_contDiff_bounds hxR hu_per hu_cd
  let Ra := coercivityRadius m a2
  let RaStar := coercivityRadius mStar a2Star
  let Rb := upperRadius m a2
  have hDmax : 0 < Dmax := hDmin.trans_le hDm
  have hRb_pos : 0 < Rb := lt_of_lt_of_le hm (coercivityRadius_le_upperRadius m a2)
  let K₁ := 16 * ((coeffD1 mStar) ^ 2 + 4 * (coeffD2 mStar) ^ 2) * Lu ^ 2 /
    (min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2
  let K₂ := 16 * ((coeffD1 mStar) ^ 2 + 4 * (coeffD2 mStar) ^ 2) * Lu' ^ 2
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let A_G := Dmax + RaStar⁻¹ ^ 2 * (4 * K₁ * (Rb / Dmin) ^ 2 * Dmax + K₂ * T)
  let B₁ := Ra⁻¹ ^ 2 * T ^ 2
  let B₂ := 1 / (2 * Ra ^ 2) + 2 * RaStar⁻¹ ^ 2 * K₁ * T ^ 2
  have hAG_nn : 0 ≤ A_G := by dsimp only [A_G]; positivity
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  let Mg := 2 * A_G + 1
  let Cres := max (2 * B₁) (2 * B₂) + 1
  have hMg_pos : 0 < Mg := by dsimp only [Mg]; linarith
  have hCres_pos : 0 < Cres := by
    have : 0 ≤ max (2 * B₁) (2 * B₂) := (mul_nonneg zero_le_two hB₁_nn).trans (le_max_left _ _)
    dsimp only [Cres]; linarith
  let τ₀ := 1 / (2 * Mg)
  let K := Cres * Real.exp (2 * Mg * T)
  have hτ₀_pos : 0 < τ₀ := by dsimp only [τ₀]; positivity
  have hK_pos : 0 < K := mul_pos hCres_pos (Real.exp_pos _)
  refine ⟨τ₀, K, hτ₀_pos, hK_pos, ?_⟩
  intro J N _ h dt hh hdt_pos hdt_le hNdt f C Z c z hC0 hsol
  have hh_pos : 0 < h := by rw [hh]; exact div_pos hxR (Nat.cast_pos.mpr (NeZero.pos J))
  let uGrid : ZMod J → ℝ := fun i ↦ u (gridNode xR J i.val)
  let DGrid : ZMod J → ℝ := fun i ↦ D (gridCenter xR J i.val)
  have hDGrid : ∀ i : ZMod J, Dmin ≤ DGrid i ∧ DGrid i ≤ Dmax := fun i ↦ hD_bnd _
  let invA := avgInvOp J m a2 hm
  let invAStar := avgInvOp J mStar a2Star hmStar
  let η : ℕ → ZMod J → ℝ := fun k ↦ C k - c k
  let ξ : ℕ → ZMod J → ℝ := fun k ↦ Z k - z k
  let Φt : ℕ → ZMod J → ℝ := fun k i ↦ φ (C k i) - φ (c k i)
  let R1 : ℕ → ZMod J → ℝ :=
    periodicResidual1 m a2 mStar h dt invAStar φ (fun _ ↦ uGrid) f c z
  let R2 : ℕ → ZMod J → ℝ := fun k ↦ periodicResidual2 m a2 h DGrid (c k) (z k)
  have hη0 : η 0 = 0 := by simp [η, hC0]
  have hΦ0 : Φt 0 = 0 := by ext i; simp [Φt, hC0]
  let W : ℕ → ZMod J → ℝ := fun k ↦ ∑ j ∈ Finset.range k, dt • η (j + 1)
  let Ξ : ℕ → ZMod J → ℝ := fun k ↦ ∑ j ∈ Finset.range k, ξ (j + 1)
  let β : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range k, dt * gridNormSq h (η (n + 1))
  let ρ : ℕ → ℝ := fun k ↦ (dt ^ 2 / (2 * Dmax)) * gridNormSq h (Ξ k)
  let S : ℕ → ℝ := fun k ↦ β k + ρ k
  let RN1 := ∑ n ∈ Finset.range N, dt * gridNormSq h (R1 n)
  let RN2 := ∑ n ∈ Finset.range N, dt * gridNormSq h (R2 (n + 1))
  have hRN1_nn : 0 ≤ RN1 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
  have hRN2_nn : 0 ≤ RN2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
  have hβ_nn : ∀ k : ℕ, 0 ≤ β k := fun k ↦
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
  have hρ_nn : ∀ k : ℕ, 0 ≤ ρ k := fun k ↦
    mul_nonneg (div_nonneg (sq_nonneg dt) (by positivity)) (gridNormSq_nonneg hh_pos.le _)
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k ↦ add_nonneg (hβ_nn k) (hρ_nn k)
  have hβ0 : β 0 = 0 := by simp [β]
  have hρ0 : ρ 0 = 0 := by
    simp only [ρ, Ξ, Finset.range_zero, Finset.sum_empty, gridNormSq_eq_sum_sq]
    simp
  rw [isPeriodicSchemeSolution_iff] at hsol
  have heq1_err : ∀ k < N,
      avgOp J m a2 (timeDiff dt η k) + avgOp J m a2 (timeDiff dt Φt k) +
          stagDiffCellToNodeOp J m h (ξ (k + 1)) =
        -(avgOp J m a2 (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * η k i)))) - R1 k := by
    intro k hk
    have h1 := hsol.1 k hk
    rw [periodicSchemeEq1_iff] at h1
    have htdη : timeDiff dt η k = timeDiff dt C k - timeDiff dt c k := by
      ext i; simp [timeDiff_apply, η]; ring
    have htdΦ : timeDiff dt Φt k =
        timeDiff dt (fun j i ↦ φ (C j i)) k - timeDiff dt (fun j i ↦ φ (c j i)) k := by
      ext i; simp [timeDiff_apply, Φt]; ring
    have hmulη : (fun i ↦ uGrid i * η k i) =
        (fun i ↦ uGrid i * C k i) - (fun i ↦ uGrid i * c k i) := by
      ext i; simp [η]; ring
    have hst : stagDiffCellToNodeOp J m h (ξ (k + 1)) =
        stagDiffCellToNodeOp J m h (Z (k + 1)) - stagDiffCellToNodeOp J m h (z (k + 1)) := by
      rw [← map_sub]
    rw [htdη, htdΦ, hmulη, hst, map_sub, map_sub, map_sub, map_sub, map_sub]
    dsimp only [R1, uGrid]
    rw [periodicResidual1_apply]
    linear_combination h1
  have heq2_err : ∀ k ≤ N,
      stagDiffNodeToCellOp J m h (η k) + avgOp J m a2 (fun i ↦ ξ k i / DGrid i) = -R2 k := by
    intro k hk
    have h2 := hsol.2 k hk
    rw [periodicSchemeEq2_iff] at h2
    have hst : stagDiffNodeToCellOp J m h (η k) =
        stagDiffNodeToCellOp J m h (C k) - stagDiffNodeToCellOp J m h (c k) := by
      rw [← map_sub]
    have hdiv : (fun i ↦ ξ k i / DGrid i) =
        (fun i ↦ Z k i / DGrid i) - (fun i ↦ z k i / DGrid i) := by
      ext i; simp [ξ]; ring
    rw [hst, hdiv, map_sub]
    dsimp only [R2]; rw [periodicResidual2_apply]
    linear_combination h2
  have hW_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), dt • η k = W n := fun n ↦ by
    rw [Finset.sum_range_succ', hη0, smul_zero, add_zero]
  have hsum_step : ∀ n < N,
      η (n + 1) + Φt (n + 1) + invA (stagDiffCellToNodeOp J m h (dt • Ξ (n + 1))) =
        -(invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i))) -
          invA (∑ k ∈ Finset.range (n + 1), dt • R1 k) := by
    intro n hn
    have hsum1 : ∑ k ∈ Finset.range (n + 1), dt • (avgOp J m a2 (timeDiff dt η k) +
          avgOp J m a2 (timeDiff dt Φt k) + stagDiffCellToNodeOp J m h (ξ (k + 1))) =
        ∑ k ∈ Finset.range (n + 1),
          dt • (-(avgOp J m a2 (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * η k i)))) -
            R1 k) :=
      Finset.sum_congr rfl fun k hk ↦
        congrArg (dt • ·) (heq1_err k (lt_of_lt_of_le (Finset.mem_range.mp hk) hn))
    have hXi : ∑ k ∈ Finset.range (n + 1), dt • ξ (k + 1) = dt • Ξ (n + 1) := by
      simp [Ξ, Finset.smul_sum]
    have hL : ∑ k ∈ Finset.range (n + 1), dt • (avgOp J m a2 (timeDiff dt η k) +
          avgOp J m a2 (timeDiff dt Φt k) + stagDiffCellToNodeOp J m h (ξ (k + 1))) =
        avgOp J m a2 (η (n + 1)) + avgOp J m a2 (Φt (n + 1)) +
          stagDiffCellToNodeOp J m h (dt • Ξ (n + 1)) := by
      simp only [smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum,
        sum_smul_timeDiff_eq dt hdt_pos.ne', hη0, hΦ0, sub_zero]
      rw [← hXi, map_sum]
    have hR : ∑ k ∈ Finset.range (n + 1),
          dt • (-(avgOp J m a2 (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * η k i)))) -
            R1 k) =
        -(avgOp J m a2 (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))) -
          ∑ k ∈ Finset.range (n + 1), dt • R1 k := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      congr 1
      have hpull : (fun i ↦ uGrid i * W n i) =
          ∑ k ∈ Finset.range (n + 1), dt • (fun i ↦ uGrid i * η k i) := by
        rw [← hW_eq n]
        ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_neg, map_smul]
    rw [hL, hR] at hsum1
    have hap := congrArg invA hsum1
    simpa only [map_add, map_sub, map_neg, invA, avgInvOp_avgOp] using hap
  let U0 := Cres * (RN1 + RN2)
  have hS_gron : ∀ k ∈ Finset.Icc 1 N,
      S k ≤ U0 + dt * ∑ j ∈ Finset.Icc 1 k, Mg * S j := by
    intro idx hidx_mem
    have hidxN : idx ≤ N := (Finset.mem_Icc.mp hidx_mem).2
    have hterm_ineq : ∀ n ∈ Finset.range idx,
        dt * gridNormSq h (η (n + 1)) +
            dt ^ 2 * gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
            dt * gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) ≤
          dt * |gridInner h (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))
              (η (n + 1))| +
            dt * |gridInner h (invA (∑ k ∈ Finset.range (n + 1), dt • R1 k)) (η (n + 1))| := by
      intro n hn
      have hnN : n < N := (Finset.mem_range.mp hn).trans_le hidxN
      have hinner := congrArg (fun v ↦ gridInner h v (η (n + 1))) (hsum_step n hnN)
      simp only [gridInner_add_left, gridInner_sub_left, gridInner_neg_left'] at hinner
      have hΦ_nn : 0 ≤ gridInner h (Φt (n + 1)) (η (n + 1)) :=
        gridInner_monotone_sub_nonneg' hh_pos.le h4.monotone_phi (C (n + 1)) (c (n + 1))
      have hz_inv : invA (stagDiffNodeToCellOp J m h (η (n + 1))) =
          -(fun i ↦ ξ (n + 1) i / DGrid i) - invA (R2 (n + 1)) := by
        have hap := congrArg invA (heq2_err (n + 1) hnN)
        simp only [map_add, map_neg, invA, avgInvOp_avgOp] at hap
        exact eq_sub_iff_add_eq.mpr hap |>.trans (by abel)
      have hz_id : gridInner h (invA (stagDiffCellToNodeOp J m h (dt • Ξ (n + 1)))) (η (n + 1)) =
          gridInner h (dt • Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
            gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) := by
        rw [avgInvOp_symm, gridInner_stagDiffCellToNodeOp, ← avgInvOp_stagDiffNodeToCellOp_comm,
          hz_inv, show -(fun i ↦ ξ (n + 1) i / DGrid i) - invA (R2 (n + 1)) =
            -((fun i ↦ ξ (n + 1) i / DGrid i) + invA (R2 (n + 1))) by abel,
          gridInner_neg_right', neg_neg, gridInner_add_right]
      rw [← gridNormSq_eq_gridInner, hz_id, gridInner_smul_left] at hinner
      have hle : gridNormSq h (η (n + 1)) +
            dt * gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
            gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) ≤
          |gridInner h (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i))) (η (n + 1))| +
            |gridInner h (invA (∑ k ∈ Finset.range (n + 1), dt • R1 k)) (η (n + 1))| := by
        have h1 := neg_le_abs (gridInner h
          (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i))) (η (n + 1)))
        have h2 := neg_le_abs (gridInner h
          (invA (∑ k ∈ Finset.range (n + 1), dt • R1 k)) (η (n + 1)))
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle hdt_pos.le
      linarith [show dt * (gridNormSq h (η (n + 1)) +
          dt * gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
          gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1)))) =
        dt * gridNormSq h (η (n + 1)) +
          dt ^ 2 * gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
          dt * gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) by ring]
    have hsum := Finset.sum_le_sum hterm_ineq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum (a := dt ^ 2)] at hsum
    have hM3_ge : ρ idx ≤ dt ^ 2 * ∑ n ∈ Finset.range idx,
        gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) := by
      have hid := two_sum_gridInner_div_sum J h DGrid (fun k ↦ ξ (k + 1)) idx
      have hid' : 2 * ∑ n ∈ Finset.range idx,
            gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) =
          gridInner h (Ξ idx) (fun i ↦ Ξ idx i / DGrid i) +
            ∑ n ∈ Finset.range idx, gridInner h (ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) := by
        dsimp only [Ξ]
        have heq1 : ∑ n ∈ Finset.range idx, gridInner h (∑ k ∈ Finset.range (n + 1), ξ (k + 1))
              (fun i ↦ ξ (n + 1) i / DGrid i) =
            ∑ n ∈ Finset.range idx, gridInner h (fun i ↦ ξ (n + 1) i / DGrid i)
              (∑ k ∈ Finset.range (n + 1), ξ (k + 1)) :=
          Finset.sum_congr rfl fun n _ ↦ gridInner_symm _ _ _
        rw [heq1]
        simp only [Finset.sum_apply]
        exact hid
      have hterm_nn : 0 ≤ ∑ n ∈ Finset.range idx,
          gridInner h (ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) :=
        Finset.sum_nonneg fun n _ ↦ by
          rw [gridInner_apply]
          refine mul_nonneg hh_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
          rw [show ξ (n + 1) i * (ξ (n + 1) i / DGrid i) = (ξ (n + 1) i) ^ 2 / DGrid i by ring]
          exact div_nonneg (sq_nonneg _) (hDmin.trans_le (hDGrid i).1).le
      have hlow := gridInner_div_ge' hh_pos.le (fun i ↦ hDmin.trans_le (hDGrid i).1)
        (fun i ↦ (hDGrid i).2) (Ξ idx)
      have h2sum : (1 / Dmax) * gridNormSq h (Ξ idx) ≤
          2 * ∑ n ∈ Finset.range idx, gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h2sum (div_nonneg (sq_nonneg dt) zero_le_two)
      dsimp only [ρ]
      exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
    have hIcc_succ : ∀ fseq : ℕ → ℝ,
        ∑ n ∈ Finset.range idx, dt * fseq (n + 1) = ∑ j ∈ Finset.Icc 1 idx, dt * fseq j := by
      intro fseq
      have him : Finset.Icc 1 idx = Finset.image (· + 1) (Finset.range idx) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ ↦ by omega⟩
      rw [him, Finset.sum_image]
      intro a _ b _ hab; exact Nat.succ_injective hab
    have hR2_cross :
        ∑ n ∈ Finset.range idx, dt * |gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1)))| ≤
          Dmax * ∑ j ∈ Finset.Icc 1 idx, dt * ρ j + (1 / (2 * Ra ^ 2)) * RN2 := by
      have hstep : ∀ n ∈ Finset.range idx,
          dt * |gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1)))| ≤
            Dmax * (dt * ρ (n + 1)) +
              (1 / (2 * Ra ^ 2)) * (dt * gridNormSq h (R2 (n + 1))) := by
        intro n _
        have hy := gridInner_abs_le_young' hh_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
          (dt • Ξ (n + 1)) (invA (R2 (n + 1)))
        have hinv := gridNormSq_avgInvOp_le J hm hh_pos.le (R2 (n + 1))
        rw [gridNormSq_smul] at hy
        rw [show (1 / 2 : ℝ) * (dt ^ 2 * gridNormSq h (Ξ (n + 1))) = Dmax * ρ (n + 1) by
          dsimp only [ρ]; field_simp [hDmax.ne']] at hy
        rw [show (1 : ℝ) / (4 * (1 / 2)) = 1 / 2 by norm_num] at hy
        have hdt_mul := mul_le_mul_of_nonneg_left
          (hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv (by norm_num)))) hdt_pos.le
        exact hdt_mul.trans_eq (by dsimp only [Ra]; field_simp [hm.ne'])
      have hsum_c :
          ∑ n ∈ Finset.range idx, dt * |gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1)))| ≤
          Dmax * ∑ j ∈ Finset.Icc 1 idx, dt * ρ j +
            (1 / (2 * Ra ^ 2)) * ∑ n ∈ Finset.range idx, dt * gridNormSq h (R2 (n + 1)) := by
        calc ∑ n ∈ Finset.range idx, dt * |gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1)))|
            ≤ ∑ n ∈ Finset.range idx, (Dmax * (dt * ρ (n + 1)) +
                (1 / (2 * Ra ^ 2)) * (dt * gridNormSq h (R2 (n + 1)))) := Finset.sum_le_sum hstep
          _ = Dmax * ∑ n ∈ Finset.range idx, dt * ρ (n + 1) +
                (1 / (2 * Ra ^ 2)) * ∑ n ∈ Finset.range idx, dt * gridNormSq h (R2 (n + 1)) := by
              rw [Finset.sum_add_distrib]; congr 1 <;> rw [← Finset.mul_sum]
          _ = _ := by rw [hIcc_succ ρ]
      have hRN2_sub : ∑ n ∈ Finset.range idx, dt * gridNormSq h (R2 (n + 1)) ≤ RN2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hidxN)
          fun _ _ _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
      exact hsum_c.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hRN2_sub (by positivity)))
    have hM3_neg : ρ idx - (Dmax * ∑ j ∈ Finset.Icc 1 idx, dt * ρ j + (1 / (2 * Ra ^ 2)) * RN2) ≤
        dt ^ 2 * ∑ n ∈ Finset.range idx, gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
          ∑ n ∈ Finset.range idx, dt * gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) := by
      have habs : -∑ n ∈ Finset.range idx, dt * |gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1)))| ≤
          ∑ n ∈ Finset.range idx, dt * gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun n _ ↦ by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hdt_pos.le
      linarith
    have hM4_le :
        ∑ n ∈ Finset.range idx,
            dt * |gridInner h (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))
              (η (n + 1))| ≤
          (1 / 4) * β idx +
            RaStar⁻¹ ^ 2 * (4 * K₁ * (Rb / Dmin) ^ 2 * Dmax + K₂ * T) *
              ∑ j ∈ Finset.Icc 1 idx, dt * S j +
            (2 * RaStar⁻¹ ^ 2 * K₁ * T ^ 2) * RN2 := by
      have hy_step : ∀ n ∈ Finset.range idx,
          dt * |gridInner h (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))
              (η (n + 1))| ≤
            (1 / 4) * (dt * gridNormSq h (η (n + 1))) +
              RaStar⁻¹ ^ 2 * (dt * gridNormSq h (nodeDiffOp J mStar h
                (fun i ↦ uGrid i * W n i))) := fun n _ ↦ by
        have hy := gridInner_abs_le_young' hh_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
          (η (n + 1)) (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))
        rw [gridInner_symm] at hy
        have hinv := gridNormSq_avgInvOp_le J hmStar hh_pos.le
          (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i))
        rw [show (1 : ℝ) / (4 * (1 / 4)) = 1 by norm_num, one_mul] at hy
        have hdt_mul := mul_le_mul_of_nonneg_left (hy.trans (add_le_add le_rfl hinv)) hdt_pos.le
        dsimp only [RaStar]; linarith
      have hsum_y : ∑ n ∈ Finset.range idx,
            dt * |gridInner h (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))
              (η (n + 1))| ≤
          (1 / 4) * β idx +
            RaStar⁻¹ ^ 2 * ∑ n ∈ Finset.range idx,
              dt * gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)) := by
        calc ∑ n ∈ Finset.range idx,
              dt * |gridInner h (invAStar (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)))
                (η (n + 1))|
            ≤ ∑ n ∈ Finset.range idx, ((1 / 4) * (dt * gridNormSq h (η (n + 1))) +
                RaStar⁻¹ ^ 2 * (dt * gridNormSq h (nodeDiffOp J mStar h
                  (fun i ↦ uGrid i * W n i)))) := Finset.sum_le_sum hy_step
          _ = (1 / 4) * β idx + RaStar⁻¹ ^ 2 * ∑ n ∈ Finset.range idx,
                dt * gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)) := by
              rw [Finset.sum_add_distrib]; congr 1 <;> rw [← Finset.mul_sum]
      have hH_n : ∀ n ∈ Finset.range idx,
          gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)) ≤
            4 * K₁ * (Rb / Dmin) ^ 2 * Dmax * ρ n + 2 * K₁ * T * RN2 + K₂ * T * β n := by
        intro n hn
        have hnN : n < N := (Finset.mem_range.mp hn).trans_le hidxN
        have hf := gridNormSq_nodeDiffOp_mul_le J (m := m) (mStar := mStar) hm_sharp hxR hh
          hu_per hu_bdd hu_lip (W n)
        have hWn : gridNormSq h (W n) ≤ T * β n := by
          have hs := gridNormSq_sum_le' hh_pos.le (fun j ↦ dt • η (j + 1)) n
          have hsq : ∑ j ∈ Finset.range n, gridNormSq h (dt • η (j + 1)) = dt * β n := by
            simp only [gridNormSq_smul, β, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hndt : (n : ℝ) * dt ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN.le) hdt_pos.le).trans hNdt
          rw [hsq, ← mul_assoc] at hs
          exact hs.trans (mul_le_mul_of_nonneg_right hndt (hβ_nn n))
        have hstag_Wn : gridNormSq h (stagDiffNodeToCellOp J m h (W n)) ≤
            4 * (Rb / Dmin) ^ 2 * Dmax * ρ n + 2 * T * RN2 := by
          have heq_W : stagDiffNodeToCellOp J m h (W n) =
              -(avgOp J m a2 (fun i ↦ (dt * Ξ n i) / DGrid i)) -
                ∑ j ∈ Finset.range n, dt • R2 (j + 1) := by
            dsimp only [W]
            rw [map_sum]
            have hstep2 : ∀ j ∈ Finset.range n,
                stagDiffNodeToCellOp J m h (dt • η (j + 1)) =
                  -(avgOp J m a2 (fun i ↦ (dt * ξ (j + 1) i) / DGrid i)) - dt • R2 (j + 1) := by
              intro j hj
              have hjN : j + 1 ≤ N := Nat.le_trans (Finset.mem_range.mp hj) hnN.le
              have h2j := heq2_err (j + 1) hjN
              rw [map_smul, show stagDiffNodeToCellOp J m h (η (j + 1)) =
                -(avgOp J m a2 (fun i ↦ ξ (j + 1) i / DGrid i)) - R2 (j + 1) by
                linear_combination h2j, smul_sub, smul_neg]
              congr 1; congr 1
              rw [← map_smul]; congr 1; ext i
              simp only [Pi.smul_apply, smul_eq_mul]; ring
            rw [Finset.sum_congr rfl hstep2, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              ← map_sum]
            congr 1; congr 1; congr 1; ext i
            simp only [Ξ, Finset.sum_apply, Finset.mul_sum, Finset.sum_div]
          rw [heq_W]
          have hadd := gridNormSq_sub_le' hh_pos.le
            (-(avgOp J m a2 (fun i ↦ (dt * Ξ n i) / DGrid i)))
            (∑ j ∈ Finset.range n, dt • R2 (j + 1))
          have hneg_sq : gridNormSq h (-(avgOp J m a2 (fun i ↦ (dt * Ξ n i) / DGrid i))) =
              gridNormSq h (avgOp J m a2 (fun i ↦ (dt * Ξ n i) / DGrid i)) := by
            simp only [gridNormSq_apply, Pi.neg_apply, neg_mul_neg]
          rw [hneg_sq] at hadd
          have havg_b : gridNormSq h (avgOp J m a2 (fun i ↦ (dt * Ξ n i) / DGrid i)) ≤
              (Rb / Dmin) ^ 2 * (2 * Dmax * ρ n) := by
            have hb1 := gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh_pos.le
              (fun i ↦ (dt * Ξ n i) / DGrid i)
            have hb2 := gridNormSq_div_le' hh_pos.le hDmin (fun i ↦ (hDGrid i).1)
              (fun i ↦ dt * Ξ n i)
            have hdtX : gridNormSq h (fun i ↦ dt * Ξ n i) = 2 * Dmax * ρ n := by
              have heq : (fun i ↦ dt * Ξ n i) = dt • Ξ n := rfl
              rw [heq, gridNormSq_smul]
              dsimp only [ρ]; field_simp [hDmax.ne']
            rw [hdtX] at hb2
            exact (hb1.trans (mul_le_mul_of_nonneg_left hb2 (sq_nonneg _))).trans_eq
              (by dsimp only [Rb]; ring)
          have hR2_b : gridNormSq h (∑ j ∈ Finset.range n, dt • R2 (j + 1)) ≤ T * RN2 := by
            have hs := gridNormSq_sum_le' hh_pos.le (fun j ↦ dt • R2 (j + 1)) n
            have hsq : ∑ j ∈ Finset.range n, gridNormSq h (dt • R2 (j + 1)) ≤ dt * RN2 := by
              simp only [gridNormSq_smul]
              rw [show ∑ j ∈ Finset.range n, dt ^ 2 * gridNormSq h (R2 (j + 1)) =
                  dt * ∑ j ∈ Finset.range n, dt * gridNormSq h (R2 (j + 1)) by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
              refine mul_le_mul_of_nonneg_left ?_ hdt_pos.le
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono ((Finset.mem_range.mp hn).le.trans hidxN))
                fun _ _ _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
            have hndt : (n : ℝ) * dt ≤ T :=
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN.le) hdt_pos.le).trans hNdt
            exact (hs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n))).trans
              (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hndt hRN2_nn)
          linarith
        have hA_mul := mul_le_mul_of_nonneg_left hstag_Wn hK₁_nn
        have hB_mul := mul_le_mul_of_nonneg_left hWn hK₂_nn
        change gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)) ≤
          K₁ * gridNormSq h (stagDiffNodeToCellOp J m h (W n)) + K₂ * gridNormSq h (W n) at hf
        linarith
      have hsum_H : ∑ n ∈ Finset.range idx,
            dt * gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i)) ≤
          (4 * K₁ * (Rb / Dmin) ^ 2 * Dmax + K₂ * T) * ∑ j ∈ Finset.Icc 1 idx, dt * S j +
            2 * K₁ * T ^ 2 * RN2 := by
        have hsub_rng : ∀ gseq : ℕ → ℝ, gseq 0 = 0 → (∀ k, 0 ≤ gseq k) →
            ∑ n ∈ Finset.range idx, dt * gseq n ≤ ∑ j ∈ Finset.Icc 1 idx, dt * gseq j := by
          intro gseq hg0 hg_nn
          have hsub : Finset.range idx ⊆ insert 0 (Finset.Icc 1 idx) := fun n hn ↦ by
            rw [Finset.mem_range] at hn
            rcases Nat.eq_zero_or_pos n with rfl | hpos
            · exact Finset.mem_insert_self 0 _
            · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hpos, hn.le⟩)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg hdt_pos.le (hg_nn _)).trans_eq (by rw [Finset.sum_insert (by simp), hg0,
              mul_zero, zero_add])
        have hρ_sum : ∑ n ∈ Finset.range idx, dt * ρ n ≤ ∑ j ∈ Finset.Icc 1 idx, dt * S j :=
          (hsub_rng ρ hρ0 hρ_nn).trans (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hβ_nn j)) hdt_pos.le)
        have hβ_sum : ∑ n ∈ Finset.range idx, dt * β n ≤ ∑ j ∈ Finset.Icc 1 idx, dt * S j :=
          (hsub_rng β hβ0 hβ_nn).trans (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hρ_nn j)) hdt_pos.le)
        have hidx_dt : (idx : ℝ) * dt ≤ T :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hidxN) hdt_pos.le).trans hNdt
        have hdt_RN2 : ∑ _n ∈ Finset.range idx, dt * (2 * K₁ * T * RN2) ≤
            2 * K₁ * T ^ 2 * RN2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hmul : (idx : ℝ) * (dt * (2 * K₁ * T * RN2)) =
              ((idx : ℝ) * dt) * (2 * K₁ * T * RN2) := by ring
          rw [hmul]
          exact (mul_le_mul_of_nonneg_right hidx_dt (by positivity)).trans_eq (by ring)
        have hstep_sum := Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_left (hH_n n hn) hdt_pos.le
        have hsplit_sum :
            ∑ n ∈ Finset.range idx, dt *
                (4 * K₁ * (Rb / Dmin) ^ 2 * Dmax * ρ n + 2 * K₁ * T * RN2 + K₂ * T * β n) =
              (4 * K₁ * (Rb / Dmin) ^ 2 * Dmax) * (∑ n ∈ Finset.range idx, dt * ρ n) +
                (∑ _n ∈ Finset.range idx, dt * (2 * K₁ * T * RN2)) +
                (K₂ * T) * (∑ n ∈ Finset.range idx, dt * β n) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hsplit_sum] at hstep_sum
        have hA_nn : 0 ≤ 4 * K₁ * (Rb / Dmin) ^ 2 * Dmax := by positivity
        have hB_nn : 0 ≤ K₂ * T := by positivity
        have h1 := mul_le_mul_of_nonneg_left hρ_sum hA_nn
        have h2 := mul_le_mul_of_nonneg_left hβ_sum hB_nn
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_H (by positivity : 0 ≤ RaStar⁻¹ ^ 2)
      linarith
    have hM5_le :
        ∑ n ∈ Finset.range idx,
            dt * |gridInner h (invA (∑ k ∈ Finset.range (n + 1), dt • R1 k)) (η (n + 1))| ≤
          (1 / 4) * β idx + (Ra⁻¹ ^ 2 * T ^ 2) * RN1 := by
      have hy_step : ∀ n ∈ Finset.range idx,
          dt * |gridInner h (invA (∑ k ∈ Finset.range (n + 1), dt • R1 k)) (η (n + 1))| ≤
            (1 / 4) * (dt * gridNormSq h (η (n + 1))) + Ra⁻¹ ^ 2 * (dt * T * RN1) := by
        intro n hn
        have hnN : n + 1 ≤ N := (Finset.mem_range.mp hn).trans_le hidxN
        have hy := gridInner_abs_le_young' hh_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
          (η (n + 1)) (invA (∑ k ∈ Finset.range (n + 1), dt • R1 k))
        rw [gridInner_symm] at hy
        have hinv := gridNormSq_avgInvOp_le J hm hh_pos.le (∑ k ∈ Finset.range (n + 1), dt • R1 k)
        have hR1_s : gridNormSq h (∑ k ∈ Finset.range (n + 1), dt • R1 k) ≤ T * RN1 := by
          have hs := gridNormSq_sum_le' hh_pos.le (fun k ↦ dt • R1 k) (n + 1)
          have hsq : ∑ k ∈ Finset.range (n + 1), gridNormSq h (dt • R1 k) ≤ dt * RN1 := by
            simp only [gridNormSq_smul]
            rw [show ∑ k ∈ Finset.range (n + 1), dt ^ 2 * gridNormSq h (R1 k) =
                dt * ∑ k ∈ Finset.range (n + 1), dt * gridNormSq h (R1 k) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono hnN) fun _ _ _ ↦ mul_nonneg hdt_pos.le
                (gridNormSq_nonneg hh_pos.le _)) hdt_pos.le
          have hn1dt : ((n + 1 : ℕ) : ℝ) * dt ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) hdt_pos.le).trans hNdt
          exact (hs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))).trans
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn1dt hRN1_nn)
        rw [show (1 : ℝ) / (4 * (1 / 4)) = 1 by norm_num, one_mul] at hy
        have hinv2 := hinv.trans (mul_le_mul_of_nonneg_left hR1_s (sq_nonneg _))
        have hdt_mul := mul_le_mul_of_nonneg_left (hy.trans (add_le_add le_rfl hinv2)) hdt_pos.le
        dsimp only [Ra]; linarith
      have hidx_dt : (idx : ℝ) * dt ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hidxN) hdt_pos.le).trans hNdt
      have hsum_y := (Finset.sum_le_sum hy_step).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul])
      have hdt_RN1 : Ra⁻¹ ^ 2 * ((idx : ℝ) * (dt * T * RN1)) ≤ (Ra⁻¹ ^ 2 * T ^ 2) * RN1 := by
        rw [show (idx : ℝ) * (dt * T * RN1) = ((idx : ℝ) * dt) * T * RN1 by ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hidx_dt hT.le) hRN1_nn) (sq_nonneg _)).trans_eq (by ring)
      dsimp only [β] at hsum_y ⊢; linarith
    have hcomb : (1 / 2) * β idx + ρ idx ≤
        A_G * ∑ j ∈ Finset.Icc 1 idx, dt * S j + B₁ * RN1 + B₂ * RN2 := by
      have hρ_S : ∑ j ∈ Finset.Icc 1 idx, dt * ρ j ≤ ∑ j ∈ Finset.Icc 1 idx, dt * S j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (hβ_nn j)) hdt_pos.le
      have hD_ρS := mul_le_mul_of_nonneg_left hρ_S hDmax.le
      have hsum' : β idx + dt ^ 2 * ∑ n ∈ Finset.range idx,
            gridInner h (Ξ (n + 1)) (fun i ↦ ξ (n + 1) i / DGrid i) +
          ∑ n ∈ Finset.range idx, dt * gridInner h (dt • Ξ (n + 1)) (invA (R2 (n + 1))) ≤
          ∑ n ∈ Finset.range idx, dt * |gridInner h (invAStar
            (nodeDiffOp J mStar h (fun i ↦ uGrid i * W n i))) (η (n + 1))| +
          ∑ n ∈ Finset.range idx, dt * |gridInner h (invA
            (∑ k ∈ Finset.range (n + 1), dt • R1 k)) (η (n + 1))| := hsum
      dsimp only [A_G, B₁, B₂]
      rw [add_mul]
      linarith
    have hS_half : (1 / 2) * S idx ≤ (1 / 2) * β idx + ρ idx := by
      dsimp only [S]; linarith [hρ_nn idx]
    have hS_step : S idx ≤
        2 * (B₁ * RN1 + B₂ * RN2) + dt * ∑ j ∈ Finset.Icc 1 idx, (2 * A_G) * S j := by
      have h2AG : 2 * (A_G * ∑ j ∈ Finset.Icc 1 idx, dt * S j) =
          dt * ∑ j ∈ Finset.Icc 1 idx, (2 * A_G) * S j := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hB_le : 2 * (B₁ * RN1 + B₂ * RN2) ≤ U0 := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left (2 * B₁) (2 * B₂) |>.trans
        (le_add_of_nonneg_right zero_le_one)) hRN1_nn
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (2 * B₁) (2 * B₂) |>.trans
        (le_add_of_nonneg_right zero_le_one)) hRN2_nn
      dsimp only [U0, Cres]; linarith
    have hMg_sum : dt * ∑ j ∈ Finset.Icc 1 idx, (2 * A_G) * S j ≤
        dt * ∑ j ∈ Finset.Icc 1 idx, Mg * S j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (by dsimp only [Mg]; linarith) (hS_nn j)) hdt_pos.le
    linarith
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · let uSeq : ℕ → ℝ := fun k ↦ if k = 0 then U0 else S k
    have huSeq : ∀ k ∈ Finset.Icc 1 N,
        uSeq k ≤ uSeq 0 + dt * ∑ j ∈ Finset.Icc 1 k, Mg * uSeq j := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : k ≠ 0 := by omega
      have hIcc_eq : ∑ j ∈ Finset.Icc 1 k, Mg * uSeq j = ∑ j ∈ Finset.Icc 1 k, Mg * S j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [uSeq, show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega]
      simpa only [uSeq, hk_ne, ↓reduceIte, hIcc_eq] using hS_gron k hk
    have hdtMg : dt * Mg ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hdt_le hMg_pos.le).trans_eq
      (by dsimp only [τ₀]; field_simp [hMg_pos.ne'])
    have hgron := le_mul_gronwallUpperProd_of_forall_le (dt := dt) (M := Mg)
      (a := fun _ ↦ Mg) (u := uSeq) (n := N) hdt_pos.le (fun _ _ ↦ hMg_pos.le)
      (fun _ _ ↦ le_rfl) (by linarith) huSeq
    rw [gronwallUpperProd_const, show uSeq N = S N by simp [uSeq, hNpos.ne'],
      show uSeq 0 = U0 by simp [uSeq]] at hgron
    have hU0_nn : 0 ≤ U0 := mul_nonneg hCres_pos.le (add_nonneg hRN1_nn hRN2_nn)
    have hSN : S N ≤ K * (RN1 + RN2) :=
      hgron.trans ((mul_le_mul_of_nonneg_left (inv_one_sub_pow_le_exp' hdt_pos.le hMg_pos.le
        hdtMg hNdt) hU0_nn).trans_eq (by dsimp only [K, U0]; ring))
    have hβN : β N ≤ S N := le_add_of_nonneg_right (hρ_nn N)
    exact hβN.trans hSN

/-- Literal `0..N` range variant of `periodic_convergence_of_residuals` matching
`Manuscript.tex:1066`. -/
theorem periodic_convergence_of_residuals_succ {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    {u D : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) {φ : ℝ → ℝ} (h4 : IsModelH4 φ) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → ((N + 1 : ℕ) : ℝ) * dt ≤ T →
        ∀ {f C Z c z : ℕ → ZMod J → ℝ},
          C 0 = c 0 →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            f C Z (N + 1) →
          ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (C (n + 1) - c (n + 1)) ≤
            K * (∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (periodicResidual1 m a2 mStar h dt
                (avgInvOp J mStar a2Star hmStar) φ (fun _ i ↦ u (gridNode xR J i.val))
                f c z n) +
              ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (periodicResidual2 m a2 h
                (fun i ↦ D (gridCenter xR J i.val)) (c (n + 1)) (z (n + 1)))) := by
  obtain ⟨τ₀, K, hτ₀, hK, hconv⟩ :=
    periodic_convergence_of_residuals hxR hT hm hmStar hm_sharp h3 h4
  exact ⟨τ₀, K, hτ₀, hK, fun J N _ h dt hh hdt_pos hdt_le hNdt f C Z c z hC0 hsol ↦
    hconv J (N + 1) hh hdt_pos hdt_le hNdt hC0 hsol⟩

end DiscreteConvergence

end Papers.arxiv_2507_06551
