module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.DaffodilUniqueness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Papers.arxiv_2505_06028.SingularityContour

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Contour Tail and Local Gaussian Bounds (`arXiv:2505.06028`, Appendix A.4)

Establishes the superpolynomial outer-torus tail bound `tail_integral_isBigO` and the uniform
local Gaussian domination bound `local_gaussian_domination` used in the proof of Theorem
`\label{th:asympt_expansion}` (`arxiv.tex`, Appendix A.4, lines 3180–3304).

## Main declarations

- `shrinking_onClosedPolydisc_exp`, `shrinking_integrand_eq_pref_mul_exp`: shrinking-torus Cauchy
  identities.
- `exp_neg_mul_rpow_sixth_le`: elementary factorial bound for `exp(-c n^(1/6))`.
- `tail_integral_isBigO`: outer-torus $O(n^{-r/2})$ tail bound.
- `local_gaussian_domination`: uniform Gaussian envelope on the local neighborhood $Q_\eta$.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.4 (`\label{th:asympt_expansion}`, lines 3180–3304).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology


/-- Convergence of `(A * B^n).divProdOneSub`, `B`, and `A` on the shrinking polydisc. -/
theorem shrinking_onClosedPolydisc_exp {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
    {τ : Fin d → ℝ} (hB_conv : B.OnClosedPolydisc (Real.expVec τ))
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ)) (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    {y : ℝ} (hy_pos : 0 < y) (n : ℕ) :
    let ζ := Real.expVec τ
    let r : Fin d → ℝ := fun j ↦ if j ∈ MvPowerSeries.criticalSet τ then Real.exp (-y) else ζ j
    ((A * B ^ n).divProdOneSub).OnClosedPolydisc r ∧
      B.OnClosedPolydisc r ∧ A.OnClosedPolydisc r := by
  intro ζ r; obtain ⟨hr_pos, hr_lt, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
  have hB_r : B.OnClosedPolydisc r := hB_conv.mono fun j ↦ by
    rw [abs_of_pos (hr_pos j), abs_of_pos (Real.expVec_pos τ j)]; exact hr_le j
  have hA_r : A.OnClosedPolydisc r := hA_conv.mono fun j ↦ by
    rw [abs_of_pos (hr_pos j), abs_of_pos (Real.expVec_pos τ j)]; exact hr_le j
  exact ⟨(hA_r.mul (hB_r.pow n)).divProdOneSub fun j ↦ by
    rw [abs_of_pos (hr_pos j)]; exact hr_lt j, hB_r, hA_r⟩

/-- Algebraic factorization of the shrinking-torus Cauchy integrand. -/
theorem shrinking_integrand_eq_pref_mul_exp {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
    {r ζ : Fin d → ℝ} (hB_r : B.OnClosedPolydisc r) (hA_r : A.OnClosedPolydisc r)
    (hr_pos : ∀ j, 0 < r j) (hr_lt : ∀ j, r j < 1) (n : ℕ) (k : Fin d →₀ ℕ) (θ : Fin d → ℝ) :
    let pref_c : ℂ := (B.evalReal ζ : ℂ) ^ n / ∏ j : Fin d, (ζ j : ℂ) ^ (k j)
    ((A.evalComplex (Complex.torusPoint r θ) *
        (B.evalComplex (Complex.torusPoint r θ) / (B.evalReal ζ : ℂ)) ^ n) /
        ∏ j : Fin d, (1 - Complex.torusPoint r θ j)) *
      ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint r θ j) ^ (k j) =
    pref_c⁻¹ * (((A * B ^ n).divProdOneSub).evalComplex (Complex.torusPoint r θ) /
      ∏ j : Fin d, Complex.torusPoint r θ j ^ (k j)) := by
  intro pref_c
  have hz_mem : Complex.torusPoint r θ ∈ Complex.closedPolydisc r :=
    Complex.polydiscTorus_subset_closedPolydisc r
      (Complex.torusPoint_mem_polydiscTorus (fun j ↦ (hr_pos j).le) θ)
  rw [evalComplex_divProdOneSub (hA_r.mul (hB_r.pow n)) (fun j ↦ (hr_pos j).le) hr_lt hz_mem,
    evalComplex_mul hA_r (hB_r.pow n) hz_mem, evalComplex_pow hB_r hz_mem n]
  dsimp [pref_c]; simp_rw [div_pow, Finset.prod_div_distrib]; rw [inv_div]; ring

/-- Superpolynomial decay `exp(-c n^(1/6)) ≤ K (n^(-1/2))^r` for all `n ≥ 1`. -/
theorem exp_neg_mul_rpow_sixth_le (c : ℝ) (hc : 0 < c) (r : ℕ) :
    ∃ K ≥ 0, ∀ n : ℕ, 1 ≤ n →
      Real.exp (-c * (n : ℝ) ^ ((1 : ℝ) / 6)) ≤ K * ((Real.sqrt (n : ℝ))⁻¹) ^ r := by
  let K : ℝ := ((3 * r).factorial : ℝ) / c ^ (3 * r)
  refine ⟨K, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have harg_pos : 0 < c * (n : ℝ) ^ ((1 : ℝ) / 6) := mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
  have hfac := Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ ((1 : ℝ) / 6)) harg_pos.le (3 * r)
  have hinv : Real.exp (-c * (n : ℝ) ^ ((1 : ℝ) / 6)) =
      (Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / 6)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [hinv]
  have hpow_pos : 0 < (c * (n : ℝ) ^ ((1 : ℝ) / 6)) ^ (3 * r) / ((3 * r).factorial : ℝ) :=
    div_pos (pow_pos harg_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  calc (Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / 6)))⁻¹
      ≤ ((c * (n : ℝ) ^ ((1 : ℝ) / 6)) ^ (3 * r) / ((3 * r).factorial : ℝ))⁻¹ :=
        inv_anti₀ hpow_pos hfac
    _ = K * (((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (3 * r))⁻¹ := by
        dsimp only [K]; rw [mul_pow, inv_div]
        have hc3 : c ^ (3 * r) ≠ 0 := by positivity
        have hn3 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (3 * r) ≠ 0 :=
          pow_ne_zero _ (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hc3, hn3]
    _ = K * ((Real.sqrt (n : ℝ))⁻¹) ^ r := by
        congr 1
        rw [inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 6)) (3 * r),
          ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) r, ← Real.rpow_mul hn_pos.le]
        congr 2; push_cast; ring

/-- Outer-torus tail bound $O(n^{-r/2})$ for `\label{th:asympt_expansion}`. -/
theorem tail_integral_isBigO {d : ℕ} (hd : 1 ≤ d)
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ))
    {D : ℝ} (hD : 0 ≤ D) {κ : ℕ → Fin d →₀ ℕ} {N_κ : ℕ}
    (hκ_bd : ∀ n ≥ N_κ, ∀ j : Fin d, |(κ n j : ℝ) - lam j * (n : ℝ)| ≤ D)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < Real.pi) (r : ℕ) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ
    let y_fn : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹
    let r_fn : ℕ → Fin d → ℝ := fun n j ↦ if j ∈ C then Real.exp (-y_fn n) else ζ j
    let T_cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
    let Q_open : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η
    ∃ C_t ≥ 0, ∃ N_t : ℕ, 1 ≤ N_t ∧ ∀ n ≥ N_t,
      ‖(1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) *
        ∫ θ in T_cube \ Q_open,
          ((A.evalComplex (Complex.torusPoint (r_fn n) θ) *
            (B.evalComplex (Complex.torusPoint (r_fn n) θ) / (B.evalReal ζ : ℂ)) ^ n) /
            ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)) *
          ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)‖ ≤
        C_t * (y_fn n) ^ r := by
  intro ζ S C y_fn r_fn T_cube Q_open
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
  have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  obtain ⟨ρ₁, ⟨hρ₁_nn, hρ₁_lt⟩, N_ρ, hNρ1, htail_bd⟩ :=
    exists_tail_norm_bound hd hrank haper hτ_mem hη_pos hη_lt
  let ρ₂ : ℝ := max ρ₁ (1 / 2)
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ₂_lt : ρ₂ < 1 := max_lt hρ₁_lt (by norm_num)
  have hρ₁_le : ρ₁ ≤ ρ₂ := le_max_left _ _
  let ε : ℝ := -Real.log ρ₂
  have hε_pos : 0 < ε := neg_pos.mpr (Real.log_neg hρ₂_pos hρ₂_lt)
  let M_A : ℝ := ∑' m : Fin d →₀ ℕ, |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j)
  have hMA_nn : 0 ≤ M_A := tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _)
  let C_S : ℝ := ∏ j ∈ S, (1 - ζ j)⁻¹
  have hCS_pos : 0 < C_S := Finset.prod_pos fun j hj ↦ inv_pos.mpr <| sub_pos.mpr <| by
    dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
  let C_lam : ℝ := ∑ j ∈ C, (|lam j| + D)
  have hClam_nn : 0 ≤ C_lam := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C_pre : ℝ := M_A * C_S * ((1 - Real.exp (-1))⁻¹) ^ C.card
  let K_exp : ℝ := ((d + r).factorial : ℝ) / (ε / 2) ^ (d + r)
  let N_sq : ℕ := Nat.ceil ((2 * C_lam / ε) ^ 2) + 1
  let N_t : ℕ := max (max N_ρ N_κ) (max N_sq 1)
  refine ⟨C_pre * K_exp, by positivity, N_t, le_trans (le_max_right _ _) (le_max_right _ _),
    fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn_ρ : N_ρ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_κ : N_κ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_sq : N_sq ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hy_le1 : y_fn n ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn_ge1)
  obtain ⟨hr_pos, hr_lt, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
  have hSC_card : S.card + C.card = d := by
    have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun j hjS hjC ↦
      (mem_subcriticalSet_iff.mp hjS).ne (mem_criticalSet_iff.mp hjC)
    have hunion : S ∪ C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
      rw [Finset.mem_union, mem_subcriticalSet_iff, mem_criticalSet_iff]
      exact lt_or_eq_of_le (hζ_le j)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hT_vol : volume T_cube = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    rw [volume_pi, Measure.pi_pi, Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add,
      ← two_mul, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hvol : (volume (T_cube \ Q_open)).toReal ≤ (2 * Real.pi) ^ d :=
    (ENNReal.toReal_mono (by rw [hT_vol]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)).trans (by rw [hT_vol, ENNReal.toReal_ofReal (by positivity)])
  have hκ_exp : ∀ θ : Fin d → ℝ,
      ‖∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)‖ ≤
        Real.exp (C_lam * Real.sqrt (n : ℝ)) := fun θ ↦ by
    rw [norm_prod]
    have hterm : ∀ j : Fin d,
        ‖((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)‖ =
          if j ∈ C then Real.exp (y_fn n * (κ n j : ℝ)) else 1 := fun j ↦ by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (hζ_pos j).le,
        Complex.norm_torusPoint_apply_of_nonneg (fun i ↦ (hr_pos i).le)]
      split_ifs with hjC
      · rw [show ζ j =
        1 by dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_criticalSet_iff.mp hjC,
          div_eq_mul_inv, one_mul, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, mul_comm]
      · rw [div_self (hζ_pos j).ne', one_pow]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, ← Real.exp_sum,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Real.exp_le_exp.mpr ?_
    rw [← Finset.mul_sum]
    have hsum_κ : (∑ j ∈ C, (κ n j : ℝ)) ≤ C_lam * (n : ℝ) := by
      calc (∑ j ∈ C, (κ n j : ℝ))
          ≤ ∑ j ∈ C, (|lam j| + D) * (n : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have h1 := (abs_le.mp (hκ_bd n hn_κ j)).2
            have h2 : lam j * (n : ℝ) ≤ |lam j| * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hn_pos.le
            nlinarith
        _ = C_lam * (n : ℝ) := by rw [← Finset.sum_mul]
    calc y_fn n * ∑ j ∈ C, (κ n j : ℝ) ≤ y_fn n * (C_lam * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_κ hy_pos.le
      _ = C_lam * Real.sqrt (n : ℝ) := by
          dsimp only [y_fn]
          have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hrt_pos.ne']; nlinarith [hsq]
  have hpt : ∀ θ ∈ T_cube \ Q_open,
      ‖((A.evalComplex (Complex.torusPoint (r_fn n) θ) *
          (B.evalComplex (Complex.torusPoint (r_fn n) θ) / (B.evalReal ζ : ℂ)) ^ n) /
          ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)‖ ≤
      C_pre * (y_fn n)⁻¹ ^ C.card * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n := fun θ hθ ↦ by
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hZ_pos.le]
    have hA_le : ‖A.evalComplex (Complex.torusPoint (r_fn n) θ)‖ ≤ M_A :=
      norm_evalComplex_le_tsum_closedPolydisc (fun j ↦ (hζ_pos j).le) hA_conv
        (Complex.mem_closedPolydisc_iff.mpr fun j ↦ by
          rw [Complex.norm_torusPoint_apply_of_nonneg (fun i ↦ (hr_pos i).le)]; exact hr_le j)
    have hB_le : (‖B.evalComplex (Complex.torusPoint (r_fn n) θ)‖ / B.evalReal ζ) ^ n ≤ ρ₂ ^ n :=
      pow_le_pow_left₀ (by positivity) (((div_le_iff₀ hZ_pos).mpr (htail_bd n hn_ρ θ hθ)).trans
        hρ₁_le) n
    have hden_le : (‖∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)‖)⁻¹ ≤
        C_S * ((1 - Real.exp (-1))⁻¹) ^ C.card * (y_fn n)⁻¹ ^ C.card := by
      have h1 := shrinking_inv_prod_one_sub_le hζ_le hy_pos hy_le1 θ
      simpa [norm_inv, C_S, r_fn, C, S, ζ] using h1
    rw [div_eq_mul_inv]
    calc _ ≤ (M_A * ρ₂ ^ n) * (C_S * ((1 - Real.exp (-1))⁻¹) ^ C.card * (y_fn n)⁻¹ ^ C.card) *
              Real.exp (C_lam * Real.sqrt (n : ℝ)) := by
            gcongr; exact hκ_exp θ
      _ = C_pre * (y_fn n)⁻¹ ^ C.card * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n := by
            dsimp only [C_pre]; ring
  have hint_norm : ‖∫ θ in T_cube \ Q_open,
        ((A.evalComplex (Complex.torusPoint (r_fn n) θ) *
          (B.evalComplex (Complex.torusPoint (r_fn n) θ) / (B.evalReal ζ : ℂ)) ^ n) /
          ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)‖ ≤
      (2 * Real.pi) ^ d * (C_pre * (y_fn n)⁻¹ ^ C.card *
        Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n) := by
    have hbd := norm_setIntegral_le_of_norm_le_const (s := T_cube \ Q_open)
      (hs := measure_lt_top_of_subset Set.sdiff_subset
        (by rw [hT_vol]; exact ENNReal.ofReal_ne_top))
      (C := C_pre * (y_fn n)⁻¹ ^ C.card * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n)
      (fun θ hθ ↦ hpt θ hθ)
    have hC_nn : 0 ≤ C_pre * (y_fn n)⁻¹ ^ C.card * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n :=
      by positivity
    calc _ ≤ C_pre * (y_fn n)⁻¹ ^ C.card * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n *
            (volume (T_cube \ Q_open)).toReal := by simpa [Measure.real] using hbd
      _ ≤ C_pre * (y_fn n)⁻¹ ^ C.card * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n *
            (2 * Real.pi) ^ d := mul_le_mul_of_nonneg_left hvol hC_nn
      _ = _ := by ring
  have hsqrt_le : C_lam * Real.sqrt (n : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have hsq : (2 * C_lam / ε) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((2 * C_lam / ε) ^ 2) ≤ n by omega))
    have hrt : 2 * C_lam / ε ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_lam / ε)]
      exact Real.sqrt_le_sqrt hsq
    have h1 : 2 * C_lam ≤ Real.sqrt (n : ℝ) * ε := (div_le_iff₀ hε_pos).mp hrt
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (n : ℝ))
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hexp_decay : Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n ≤
      K_exp * (n : ℝ) ^ (-(d + r : ℤ)) := by
    have hρ₂_eq : ρ₂ ^ n = Real.exp (-ε * (n : ℝ)) := by
      rw [show -ε * (n : ℝ) = (n : ℝ) * Real.log ρ₂ by dsimp only [ε]; ring,
        mul_comm, Real.exp_mul, Real.exp_log hρ₂_pos, Real.rpow_natCast]
    rw [hρ₂_eq, ← Real.exp_add]
    have hexp_le : Real.exp (C_lam * Real.sqrt (n : ℝ) + -ε * (n : ℝ)) ≤
        Real.exp (-(ε / 2) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    refine hexp_le.trans ?_
    have hfac := Real.pow_div_factorial_le_exp ((ε / 2) * (n : ℝ)) (by positivity) (d + r)
    rw [show -(ε / 2) * (n : ℝ) = -((ε / 2) * (n : ℝ)) by ring, Real.exp_neg]
    have hden_pos : 0 < ((ε / 2) * (n : ℝ)) ^ (d + r) / ((d + r).factorial : ℝ) :=
      div_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    calc (Real.exp ((ε / 2) * (n : ℝ)))⁻¹
        ≤ (((ε / 2) * (n : ℝ)) ^ (d + r) / ((d + r).factorial : ℝ))⁻¹ :=
          inv_anti₀ hden_pos hfac
      _ = K_exp * (n : ℝ) ^ (-(d + r : ℤ)) := by
          dsimp only [K_exp]
          rw [mul_pow, inv_div, zpow_neg, show (d + r : ℤ) = ((d + r : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast]
          have hεn : (ε / 2) ^ (d + r) ≠ 0 := by positivity
          have hn_ne : (n : ℝ) ^ (d + r) ≠ 0 := by positivity
          field_simp [hεn, hn_ne]
  rw [norm_mul, norm_div, norm_one, norm_mul, norm_pow, norm_pow,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)],
    Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
  calc (1 / ((2 * Real.pi) ^ d * (y_fn n) ^ S.card)) * ‖∫ θ in T_cube \ Q_open, _‖
      ≤ (1 / ((2 * Real.pi) ^ d * (y_fn n) ^ S.card)) *
          ((2 * Real.pi) ^ d * (C_pre * (y_fn n)⁻¹ ^ C.card *
            Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = C_pre * (y_fn n)⁻¹ ^ d * (Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₂ ^ n) := by
        have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
        have hpow_d : (y_fn n)⁻¹ ^ d = (y_fn n)⁻¹ ^ S.card * (y_fn n)⁻¹ ^ C.card := by
          rw [← pow_add, hSC_card]
        have hyS : (y_fn n) ^ S.card ≠ 0 := pow_ne_zero _ hy_pos.ne'
        have hyC : (y_fn n) ^ C.card ≠ 0 := pow_ne_zero _ hy_pos.ne'
        rw [hpow_d, inv_pow, inv_pow, inv_pow, one_div]
        field_simp [hpi, hyS, hyC]
        simp only [one_div, y_fn, inv_inv]
        ring
    _ ≤ C_pre * (y_fn n)⁻¹ ^ d * (K_exp * (n : ℝ) ^ (-(d + r : ℤ))) :=
        mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    _ ≤ C_pre * K_exp * (y_fn n) ^ r := by
        have hn_eq : (n : ℝ) = ((y_fn n) ^ 2)⁻¹ := by
          dsimp only [y_fn]; rw [inv_pow, inv_inv, Real.sq_sqrt hn_pos.le]
        have hpow_le : (y_fn n)⁻¹ ^ d * (n : ℝ) ^ (-(d + r : ℤ)) ≤ (y_fn n) ^ r := by
          rw [zpow_neg, show (d + r : ℤ) = ((d + r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
            hn_eq, inv_pow (y_fn n) d, inv_pow ((y_fn n) ^ 2) (d + r), inv_inv, ← pow_mul,
            show 2 * (d + r) = d + (d + r) + r by omega, pow_add, pow_add]
          have hyd : (y_fn n) ^ d ≠ 0 := pow_ne_zero _ hy_pos.ne'
          have h1 : ((y_fn n) ^ d)⁻¹ * (((y_fn n) ^ d * (y_fn n) ^ (d + r)) * (y_fn n) ^ r) =
              (y_fn n) ^ (d + r) * (y_fn n) ^ r := by field_simp [hyd]
          rw [h1]
          exact mul_le_of_le_one_left (pow_nonneg hy_pos.le r) (pow_le_one₀ hy_pos.le hy_le1)
        calc C_pre * (y_fn n)⁻¹ ^ d * (K_exp * (n : ℝ) ^ (-(d + r : ℤ)))
            = C_pre * K_exp * ((y_fn n)⁻¹ ^ d * (n : ℝ) ^ (-(d + r : ℤ))) := by ring
          _ ≤ C_pre * K_exp * (y_fn n) ^ r :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Uniform Gaussian domination of the rescaled local integrand for `\label{th:asympt_expansion}`.
-/
theorem local_gaussian_domination {d : ℕ} (hd : 1 ≤ d)
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam) (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ))
    {D : ℝ} (hD : 0 ≤ D) {κ : ℕ → Fin d →₀ ℕ} {N_κ : ℕ}
    (hκ_bd : ∀ n ≥ N_κ, ∀ j : Fin d, |(κ n j : ℝ) - lam j * (n : ℝ)| ≤ D) :
    let ζ := Real.expVec τ
    let _S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ
    let y_fn : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹
    let r_fn : ℕ → Fin d → ℝ := fun n j ↦ if j ∈ C then Real.exp (-y_fn n) else ζ j
    ∃ η ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ c_g > 0, ∃ C_dom ≥ 0, ∃ N_dom : ℕ, 1 ≤ N_dom ∧
      ∀ n ≥ N_dom, ∀ s : Fin d → ℝ,
        (y_fn n • s) ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-η) η) →
        ‖((y_fn n : ℂ) ^ C.card) *
          (((A.evalComplex (Complex.torusPoint (r_fn n) (y_fn n • s)) *
            (B.evalComplex (Complex.torusPoint (r_fn n) (y_fn n • s)) / (B.evalReal ζ : ℂ)) ^ n) /
            ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) (y_fn n • s) j)) *
          ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) (y_fn n • s) j) ^ (κ n j))‖ ≤
        C_dom * Real.exp (-c_g * ‖s‖ ^ 2) := by
  intro ζ S C y_fn r_fn
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
  have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  have hZ_ne : (B.evalReal ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  set H := B.cumulantHessian τ
  have hH_posDef : H.PosDef :=
    posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank hτ_mem
  obtain ⟨c_H, hcH_pos, hcH_bd⟩ := posDef_lower_bound hH_posDef
  obtain ⟨δ_B, hδB_pos, M_B, hMB_nn, hB_tay⟩ :=
    log_evalComplex_exp_taylor hd hrank hτ_mem hτ_grad
  let η : ℝ := min (min 1 (δ_B / 4)) (c_H / (16 * (M_B + 1)))
  have hη_pos : 0 < η := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_lt : η < Real.pi := hη_le1.trans_lt (by linarith [Real.two_le_pi])
  let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
  let M_A : ℝ := ∑' m : Fin d →₀ ℕ, |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j)
  have hMA_nn : 0 ≤ M_A := tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _)
  let C_S : ℝ := ∏ j ∈ S, (1 - ζ j)⁻¹
  have hCS_pos : 0 < C_S := Finset.prod_pos fun j hj ↦ inv_pos.mpr <| sub_pos.mpr <| by
    dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
  let K_rem : ℝ := (1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) + 4 * M_B * (d : ℝ) +
    (d : ℝ) * D + 2 * ((d : ℝ) * D) ^ 2 / c_H
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C_dom : ℝ := M_A * C_S * ((1 - Real.exp (-1))⁻¹) ^ C.card * Real.exp K_rem
  let N_η : ℕ := Nat.ceil ((1 / η) ^ 2) + 1
  let N_dom : ℕ := max (max N_κ N_η) 1
  refine ⟨η, ⟨hη_pos, hη_lt⟩, c_H / 8, by positivity, C_dom, by positivity,
    N_dom, le_max_right _ _, fun n hn s hs ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_κ : N_κ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_η : N_η ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hy_le_η : y_fn n ≤ η := by
    have h1 : (1 / η) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((1 / η) ^ 2) ≤ n by omega))
    have h2 : 1 / η ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / η)]; exact Real.sqrt_le_sqrt h1
    dsimp only [y_fn]; rw [inv_le_comm₀ (Real.sqrt_pos.mpr hn_pos) hη_pos]
    simpa [one_div] using h2
  have hy_le1 : y_fn n ≤ 1 := hy_le_η.trans hη_le1
  have hy_sq : (n : ℝ) * (y_fn n) ^ 2 = 1 := by
    dsimp only [y_fn]; rw [inv_pow, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
  have hθ_lt : ∀ j : Fin d, |y_fn n * s j| < η := fun j ↦
    abs_lt.mpr (by simpa [Pi.smul_apply, smul_eq_mul] using hs j (Set.mem_univ j))
  have hys_le : y_fn n * ‖s‖ ≤ η := by
    have hle : ∀ j : Fin d, y_fn n * |s j| ≤ η := fun j ↦ by
      have := (hθ_lt j).le; rwa [abs_mul, abs_of_pos hy_pos] at this
    rw [show y_fn n * ‖s‖ = ‖y_fn n • s‖ by
      rw [norm_smul, Real.norm_of_nonneg hy_pos.le]]
    rw [pi_norm_le_iff_of_nonneg hη_pos.le]
    intro j; simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hy_pos] using hle j
  let w : Fin d → ℂ := fun j ↦ Complex.I * (y_fn n : ℂ) * Complex.poleShift C s j
  let z : Fin d → ℂ := Complex.torusPoint (r_fn n) (y_fn n • s)
  have hz_exp : ∀ j : Fin d, z j = (ζ j : ℂ) * Complex.exp (w j) := fun j ↦
    shrinking_torusPoint_eq_exp τ (y_fn n) s j
  have hw_lt : ‖w‖ < δ_B := by
    have h1 := (shrinking_w_norm_le C hy_pos.le s).2
    have hη_δ : η ≤ δ_B / 4 := (min_le_left _ _).trans (min_le_right _ _)
    calc ‖w‖ ≤ y_fn n * (‖s‖ + 1) := h1
      _ = y_fn n * ‖s‖ + y_fn n := by ring
      _ ≤ η + η := add_le_add hys_le hy_le_η
      _ < δ_B := by linarith
  obtain ⟨hBz_ne, hlog_bd⟩ := hB_tay w hw_lt
  have hBz_ne' : B.evalComplex z ≠ 0 := by rwa [show z = fun j ↦ (ζ j : ℂ) * Complex.exp (w j) from
    funext hz_exp]
  have hpow_eq := shrinking_pow_mul_prod_eq (B := B) (lam := lam) (τ := τ) (C := C) (H := H)
    hy_sq (κ n) (fun _ ↦ rfl) hz_exp hBz_ne' hZ_ne
  obtain ⟨hr_pos, _, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
  have hA_le : ‖A.evalComplex z‖ ≤ M_A :=
    norm_evalComplex_le_tsum_closedPolydisc (fun j ↦ (hζ_pos j).le) hA_conv
      (Complex.mem_closedPolydisc_iff.mpr fun j ↦ by
        rw [Complex.norm_torusPoint_apply_of_nonneg (fun i ↦ (hr_pos i).le)]; exact hr_le j)
  have hden_le : (y_fn n) ^ C.card / ‖∏ j : Fin d, (1 - z j)‖ ≤
      C_S * ((1 - Real.exp (-1))⁻¹) ^ C.card := by
    have h1 := shrinking_y_div_prod_one_sub_le hζ_le hy_pos hy_le1 (y_fn n • s)
    simpa [z, r_fn, C, S, ζ, C_S, abs_of_pos hy_pos, Real.expVec_apply] using h1
  have hcube_bd : (n : ℝ) * ‖w‖ ^ 3 ≤ 4 * y_fn n * ‖s‖ ^ 3 + 4 * y_fn n := by
    have hw_norm : ‖w‖ ≤ y_fn n * (‖s‖ + 1) := (shrinking_w_norm_le C hy_pos.le s).2
    have hcub : (‖s‖ + 1) ^ 3 ≤ 4 * ‖s‖ ^ 3 + 4 := by
      have hnn := norm_nonneg s
      nlinarith [sq_nonneg (‖s‖ - 1)]
    calc (n : ℝ) * ‖w‖ ^ 3 ≤ (n : ℝ) * (y_fn n * (‖s‖ + 1)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_norm 3) hn_pos.le
      _ = ((n : ℝ) * (y_fn n) ^ 2) * y_fn n * (‖s‖ + 1) ^ 3 := by rw [mul_pow]; ring
      _ = y_fn n * (‖s‖ + 1) ^ 3 := by rw [hy_sq, one_mul]
      _ ≤ y_fn n * (4 * ‖s‖ ^ 3 + 4) := mul_le_mul_of_nonneg_left hcub hy_pos.le
      _ = 4 * y_fn n * ‖s‖ ^ 3 + 4 * y_fn n := by ring
  have hrem_bd : (n : ℝ) * ‖Complex.log (B.evalComplex z / (B.evalReal ζ : ℂ)) -
        ((∑ j : Fin d, (lam j : ℂ) * w j) +
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k)‖ ≤
      (c_H / 4) * ‖s‖ ^ 2 + 4 * M_B * (d : ℝ) := by
    have hB_z := hlog_bd
    rw [show (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) = z from (funext hz_exp).symm] at hB_z
    have hη_cH : η ≤ c_H / (16 * (M_B + 1)) := min_le_right _ _
    have hMB_η : 4 * M_B * η ≤ c_H / 4 := by
      have h1 : 4 * (M_B + 1) * η ≤ c_H / 4 := by
        have hpos : (0 : ℝ) < 16 * (M_B + 1) := by positivity
        have := (le_div_iff₀ hpos).mp hη_cH; linarith
      nlinarith [hη_pos]
    have h1 : 4 * M_B * (y_fn n * ‖s‖ ^ 3) ≤ (c_H / 4) * ‖s‖ ^ 2 := by
      calc 4 * M_B * (y_fn n * ‖s‖ ^ 3) = (4 * M_B * (y_fn n * ‖s‖)) * ‖s‖ ^ 2 := by ring
        _ ≤ (4 * M_B * η) * ‖s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hys_le (by positivity))
              (sq_nonneg _)
        _ ≤ (c_H / 4) * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_right hMB_η (sq_nonneg _)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    calc (n : ℝ) * ‖_‖ ≤ (n : ℝ) * (M_B * ‖w‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hB_z hn_pos.le
      _ = M_B * ((n : ℝ) * ‖w‖ ^ 3) := by ring
      _ ≤ M_B * (4 * y_fn n * ‖s‖ ^ 3 + 4 * y_fn n) :=
          mul_le_mul_of_nonneg_left hcube_bd hMB_nn
      _ = 4 * M_B * (y_fn n * ‖s‖ ^ 3) + 4 * M_B * y_fn n := by ring
      _ ≤ (c_H / 4) * ‖s‖ ^ 2 + 4 * M_B * (d : ℝ) := by
          gcongr; exact hy_le1.trans hd1
  have hlin_bd : ‖∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖ ≤
      (c_H / 8) * ‖s‖ ^ 2 + (d : ℝ) * D + 2 * ((d : ℝ) * D) ^ 2 / c_H := by
    have hlin := shrinking_lin_err_norm_le (lam := lam) (C := C) (δ := 0) (C_κ := D) hD hn_pos
      rfl s (κ n) (fun j ↦ by simpa using hκ_bd n hn_κ j)
    have hsum_s : (∑ j : Fin d, (|s j| + 1)) ≤ (d : ℝ) * (‖s‖ + 1) := by
      calc (∑ j : Fin d, (|s j| + 1)) ≤ ∑ _j : Fin d, (‖s‖ + 1) :=
            Finset.sum_le_sum fun j _ ↦ by
              linarith [Real.norm_eq_abs (s j) ▸ norm_le_pi_norm s j]
        _ = (d : ℝ) * (‖s‖ + 1) := by simp; ring
    have hnr : (n : ℝ) ^ ((0 : ℝ) - 1 / 2) ≤ 1 := by
      rw [zero_sub, Real.rpow_neg hn_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num))
    have hcs : (d : ℝ) * D * ‖s‖ ≤ (c_H / 8) * ‖s‖ ^ 2 + 2 * ((d : ℝ) * D) ^ 2 / c_H := by
      have hsq : 0 ≤ (c_H * ‖s‖ - 4 * (d : ℝ) * D) ^ 2 := sq_nonneg _
      have hmul : 8 * c_H * ((d : ℝ) * D * ‖s‖) ≤
          8 * c_H * ((c_H / 8) * ‖s‖ ^ 2 + 2 * ((d : ℝ) * D) ^ 2 / c_H) := by
        have hEq : 8 * c_H * ((c_H / 8) * ‖s‖ ^ 2 + 2 * ((d : ℝ) * D) ^ 2 / c_H) -
            8 * c_H * ((d : ℝ) * D * ‖s‖) = (c_H * ‖s‖ - 4 * (d : ℝ) * D) ^ 2 := by
          field_simp [hcH_pos.ne']; ring
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    calc ‖∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖
        ≤ D * (n : ℝ) ^ ((0 : ℝ) - 1 / 2) * ∑ j : Fin d, (|s j| + 1) := hlin
      _ ≤ D * 1 * ((d : ℝ) * (‖s‖ + 1)) := by gcongr
      _ = (d : ℝ) * D * ‖s‖ + (d : ℝ) * D := by ring
      _ ≤ (c_H / 8) * ‖s‖ ^ 2 + (d : ℝ) * D + 2 * ((d : ℝ) * D) ^ 2 / c_H := by linarith
  have hpow_norm : ‖(B.evalComplex z / (B.evalReal ζ : ℂ)) ^ n *
        ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (κ n j)‖ ≤
      Real.exp (K_rem - (c_H / 8) * ‖s‖ ^ 2) := by
    rw [hpow_eq, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rw [Complex.add_re, Complex.sub_re, quadForm_poleShift_re H C s]
    have hre_neg : -(∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j).re ≤
        ‖∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hre_rem : ((n : ℂ) * (Complex.log (B.evalComplex z / (B.evalReal ζ : ℂ)) -
          ((∑ j : Fin d, (lam j : ℂ) * w j) +
            (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k))).re ≤
        (n : ℝ) * ‖Complex.log (B.evalComplex z / (B.evalReal ζ : ℂ)) -
          ((∑ j : Fin d, (lam j : ℂ) * w j) +
            (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k)‖ := by
      let u : ℂ := (n : ℂ) * (Complex.log (B.evalComplex z / (B.evalReal ζ : ℂ)) -
        ((∑ j : Fin d, (lam j : ℂ) * w j) +
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k))
      have h : u.re ≤ ‖u‖ := (le_abs_self u.re).trans (Complex.abs_re_le_norm u)
      simpa only [u, norm_mul, Complex.norm_natCast] using h
    have hquad : c_H * ‖s‖ ^ 2 ≤ dotProduct s (H.mulVec s) :=
      (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq' s) hcH_pos.le).trans (hcH_bd s)
    dsimp only [K_rem]
    linarith [hre_neg, hre_rem, hquad, hrem_bd, hlin_bd]
  have hrearr : ((y_fn n : ℂ) ^ C.card) *
      (((A.evalComplex z * (B.evalComplex z / (B.evalReal ζ : ℂ)) ^ n) /
          ∏ j : Fin d, (1 - z j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (κ n j)) =
      A.evalComplex z * ((y_fn n : ℂ) ^ C.card / ∏ j : Fin d, (1 - z j)) *
        ((B.evalComplex z / (B.evalReal ζ : ℂ)) ^ n *
          ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (κ n j)) := by ring
  change ‖((y_fn n : ℂ) ^ C.card) *
      (((A.evalComplex z * (B.evalComplex z / (B.evalReal ζ : ℂ)) ^ n) /
          ∏ j : Fin d, (1 - z j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (κ n j))‖ ≤ _
  rw [hrearr, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hy_pos.le]
  calc _ ≤ M_A * (C_S * ((1 - Real.exp (-1))⁻¹) ^ C.card) *
          Real.exp (K_rem - (c_H / 8) * ‖s‖ ^ 2) := by
        gcongr
    _ = C_dom * Real.exp (-(c_H / 8) * ‖s‖ ^ 2) := by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        dsimp only [C_dom]
        rw [show -((c_H / 8) * ‖s‖ ^ 2) = -(c_H / 8) * ‖s‖ ^ 2 by ring]
        ring

end Papers.arxiv_2505_06028

end
