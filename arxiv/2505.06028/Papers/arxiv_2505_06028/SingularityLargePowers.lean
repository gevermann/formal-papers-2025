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
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2505_06028.BoundarySaddle

public import Papers.arxiv_2505_06028.SingularityContour
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Large Powers on the Boundary with Singularities (`arXiv:2505.06028`, Appendix A.3)

Formalizes Appendix A.3 (`\label{sec_appendix-Elie-singularity}`, Theorem
`\label{th_large-powers-singularity}`) of Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, *Probability of a Condorcet Winner for Large Electorates:
An Analytic Combinatorics Approach* (`arXiv:2505.06028v1`): positivity of positive-definite Gaussian
orthant integrals, positive definiteness of `criticalInvSubmatrix`, and the multivariate
large-powers asymptotic when the saddle point lies on the unit polydisc boundary ($\zeta_j \le 1$),
proved via a shrinking polydisc contour `r_n(j) = exp(-n^{-1/2})` on critical coordinates and
simple-pole Fourier--Laplace Wick evaluation.

## Main declarations

- `gaussianOrthantIntegral_pos`: strict positivity of `MvPowerSeries.gaussianOrthantIntegral M`
  for any positive-definite real matrix $M$.
- `criticalInvSubmatrix_posDef`: positive definiteness of `MvPowerSeries.criticalInvSubmatrix H τ`
  when `H.PosDef`.
- `isEquivalent_large_powers_singularity`: multivariate large-powers asymptotic with unit-torus
  singularities.
- `isEquivalent_large_powers_singularity_of_doesNotTendToInfOnBoundary`: boundary-non-attainment
  formulation matching the literal wording of Appendix A.3 (`arxiv.tex`, lines 2869–2921).

## Source correspondence

- `arxiv.tex`:
  - Appendix A.3 (`\label{sec_appendix-Elie-singularity}`,
    lines 2857–3100).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

/-! ### 1. Positivity of Positive-Definite Gaussian Orthant Integrals -/
private lemma tendsto_local_integral {d : ℕ} (hd : 1 ≤ d)
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) (hτ_grad : B.cumulantGrad τ = lam)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1) (hA_conv : A.OnClosedPolydisc (Real.expVec τ))
    {δ : ℝ} (hδ : δ < 1 / 2) {κ : ℕ → Fin d →₀ ℕ} (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    let ζ := Real.expVec τ; let S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ; let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    ∃ η ∈ Set.Ioo (0 : ℝ) Real.pi,
      Tendsto (fun n : ℕ ↦
        let y : ℝ := (Real.sqrt (n : ℝ))⁻¹
        let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
        (1 / ((2 * Real.pi : ℂ) ^ d * (y : ℂ) ^ S.card)) *
          ∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-η) η),
            ((A.evalComplex (Complex.torusPoint r θ) *
              (B.evalComplex (Complex.torusPoint r θ) / (B.evalReal ζ : ℂ)) ^ n) /
              ∏ j : Fin d, (1 - Complex.torusPoint r θ j)) *
            ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint r θ j) ^ (κ n j))
        atTop (𝓝 ((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) *
          (((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
            MvPowerSeries.gaussianOrthantIntegral M : ℝ) : ℂ))) := by
  intro ζ S C H M
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
  have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  have hZ_ne : (B.evalReal ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  have hSC_disj : Disjoint S C := disjoint_subcriticalSet_criticalSet τ
  have hSC_univ : S ∪ C = Finset.univ :=
    subcriticalSet_union_criticalSet_eq_univ fun j ↦ Real.exp_le_one_iff.mp (hζ_le j)
  have hSC_card : S.card + C.card = d := by
    rw [← Finset.card_union_of_disjoint hSC_disj, hSC_univ, Finset.card_univ, Fintype.card_fin]
  have hS_lt : ∀ j ∈ S, ζ j < 1 := fun j hj ↦ by
    dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
  have hH_posDef : H.PosDef :=
    posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank hτ_mem
  obtain ⟨δ₁, hδ₁_pos, M₃, hM₃_nn, hTay⟩ := log_evalComplex_exp_taylor hd hrank hτ_mem hτ_grad
  obtain ⟨c_H, hcH_pos, hcH⟩ := posDef_lower_bound hH_posDef
  obtain ⟨C_κ, hCκ_nn, N_κ, hNκ1, hκ_bound⟩ := kappa_uniform_bound hd hκ
  let M_A : ℝ := ∑' m : Fin d →₀ ℕ, |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j)
  have hMA_nn : 0 ≤ M_A := tsum_nonneg fun m ↦
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _)
  let η : ℝ := min (Real.pi / 2) (min (δ₁ / 4) (c_H / (32 * (M₃ + 1))))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_lt : η < Real.pi := (min_le_left _ _).trans_lt (half_lt_self Real.pi_pos)
  have hη_δ₁ : η ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_M₃ : 4 * M₃ * η ≤ c_H / 8 := by
    have hη_le : η ≤ c_H / (32 * (M₃ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * M₃ * η ≤ 4 * (M₃ + 1) * (c_H / (32 * (M₃ + 1))) :=
          mul_le_mul (by linarith) hη_le hη_pos.le (by positivity)
      _ = c_H / 8 := by field_simp [show M₃ + 1 ≠ 0 by positivity]; ring
  let y_fn : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹
  let r_fn : ℕ → Fin d → ℝ := fun n j ↦ if j ∈ C then Real.exp (-y_fn n) else ζ j
  have hy_zero : Tendsto y_fn atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ - 1 / 2)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - δ)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp only [Function.comp_apply]; congr 1; ring
  have hck_zero : Tendsto (fun n : ℕ ↦ C_κ * (n : ℝ) ^ (δ - 1 / 2)) atTop (𝓝 0) := by
    simpa using hrpow_zero.const_mul C_κ
  have hev_N₀ : ∀ᶠ n : ℕ in atTop, y_fn n ≤ η ∧ C_κ * (n : ℝ) ^ (δ - 1 / 2) ≤ min 1 (c_H / 16) :=
    (hy_zero.eventually (ge_mem_nhds hη_pos)).and
      (hck_zero.eventually (ge_mem_nhds (lt_min zero_lt_one (by positivity))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_N₀
  let N₀ : ℕ := max N₁ N_κ
  have hN₀1 : 1 ≤ N₀ := hNκ1.trans (le_max_right N₁ N_κ)
  let Q_open : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η
  let g_int : ℕ → (Fin d → ℝ) → ℂ := fun n θ ↦
    ((A.evalComplex (Complex.torusPoint (r_fn n) θ) *
      (B.evalComplex (Complex.torusPoint (r_fn n) θ) / (B.evalReal ζ : ℂ)) ^ n) /
      ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)) *
    ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)
  let Q_s : ℕ → Set (Fin d → ℝ) := fun n ↦
    Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η / y_fn n) (η / y_fn n)
  let Fn : ℕ → (Fin d → ℝ) → ℂ := fun n s ↦
    if n < N₀ then 0
    else Set.indicator (Q_s n) (fun u ↦ (y_fn n : ℂ) ^ C.card * g_int n (y_fn n • u)) s
  let M_den : ℝ := (∏ j ∈ S, (1 - ζ j)⁻¹) * ((1 - Real.exp (-1))⁻¹) ^ C.card
  have hMden_nn : 0 ≤ M_den := mul_nonneg
    (Finset.prod_nonneg fun j hj ↦ inv_nonneg.mpr (sub_nonneg.mpr (hS_lt j hj).le))
    (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))) _)
  let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
  let C_ind : ℝ := (1 / 2 : ℝ) * dotProduct ind (H.mulVec ind)
  let M_dom : ℝ := M_A * M_den * Real.exp (C_ind + (d : ℝ) * (c_H / 8) + c_H / 8)
  have hMdom_nn : 0 ≤ M_dom := mul_nonneg (mul_nonneg hMA_nn hMden_nn) (Real.exp_pos _).le
  let bound : (Fin d → ℝ) → ℝ := fun s ↦ M_dom * Real.exp (-(c_H / 4) * ∑ j : Fin d, s j ^ 2)
  have hbound_int : Integrable bound := by
    rw [show bound = fun s : Fin d → ℝ ↦ M_dom * ∏ j : Fin d, Real.exp (-(c_H / 4) * s j ^ 2) by
      ext s; simp only [bound, ← Real.exp_sum, Finset.mul_sum]]
    exact (Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-(c_H / 4) * t ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq (by positivity)).const_mul M_dom
  have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) volume := fun n ↦ by
    by_cases hn : n < N₀
    · simp [Fn, hn, aestronglyMeasurable_const]
    · simp only [Fn, hn, ↓reduceIte]
      have hy_pos : 0 < y_fn n :=
        inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN₀1.trans (not_lt.mp hn))))
      obtain ⟨hr_pos, hr_lt, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
      have hr_nn_le : ∀ j, 0 ≤ r_fn n j ∧ r_fn n j ≤ ζ j := fun j ↦ ⟨(hr_pos j).le, hr_le j⟩
      have hcont_t : ∀ j : Fin d, Continuous (fun u : Fin d → ℝ ↦
          Complex.torusPoint (r_fn n) (y_fn n • u) j) := fun j ↦
        (continuous_apply j).comp ((continuous_torusPoint (r_fn n)).comp
          (continuous_const_smul (y_fn n)))
      have hden_ne : ∀ u : Fin d → ℝ,
          (∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) (y_fn n • u) j)) ≠ 0 :=
        fun u ↦ Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
          have hnrm := Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)
            (y_fn n • u) j
          rw [← sub_eq_zero.mp h0, norm_one] at hnrm; linarith [hr_lt j]
      have htz_ne : ∀ u : Fin d → ℝ, ∀ j : Fin d,
          Complex.torusPoint (r_fn n) (y_fn n • u) j ≠ 0 := fun u j h0 ↦ by
        have hnrm := Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)
          (y_fn n • u) j
        rw [h0, norm_zero] at hnrm; linarith [hr_pos j]
      refine (aestronglyMeasurable_indicator_iff
        ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet)).mpr
        (continuous_const.mul ((Continuous.div
          (((continuous_evalComplex_torusPoint (fun j ↦ (hζ_pos j).le) hA_conv hr_nn_le).comp
              (continuous_const_smul (y_fn n))).mul
            ((((continuous_evalComplex_torusPoint (fun j ↦ (hζ_pos j).le) hζ_conv hr_nn_le).comp
                (continuous_const_smul (y_fn n))).div_const _).pow n))
          (continuous_finsetProd _ fun j _ ↦ continuous_const.sub (hcont_t j)) hden_ne).mul
          (continuous_finsetProd _ fun j _ ↦
            (continuous_const.div (hcont_t j) (fun u ↦ htz_ne u j)).pow
              (κ n j)))).aestronglyMeasurable
  have hny2_eq : ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) * y_fn n ^ 2 = 1 := fun {n} hn1 ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    simp only [y_fn, inv_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hFn_le : ∀ n : ℕ, ∀ᵐ s ∂volume, ‖Fn n s‖ ≤ bound s := fun n ↦
    Eventually.of_forall fun s ↦ by
      by_cases hn : n < N₀
      · simp only [Fn, hn, ↓reduceIte, norm_zero]; exact mul_nonneg hMdom_nn (Real.exp_pos _).le
      · simp only [Fn, hn, ↓reduceIte]
        by_cases hs : s ∈ Q_s n
        · rw [Set.indicator_of_mem hs]
          have hnN₁ : N₁ ≤ n := (le_max_left N₁ N_κ).trans (not_lt.mp hn)
          have hnNκ : N_κ ≤ n := (le_max_right N₁ N_κ).trans (not_lt.mp hn)
          have hn1 : 1 ≤ n := hNκ1.trans hnNκ
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
          have hy_le1 : y_fn n ≤ 1 :=
            inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn1))
          obtain ⟨hr_pos, -, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
          let z := Complex.torusPoint (r_fn n) (y_fn n • s)
          let w : Fin d → ℂ := fun j ↦ Complex.I * (y_fn n : ℂ) * Complex.poleShift C s j
          have hw_bd := shrinking_w_norm_le C hy_pos.le s
          have hw_2η : ‖w‖ ≤ 2 * η := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
            have hj := hs j (Set.mem_univ j); rw [Set.mem_Ioo, neg_div] at hj
            have hj_abs : |s j| ≤ η / y_fn n := abs_le.mpr ⟨by linarith [hj.1], hj.2.le⟩
            calc ‖w j‖ ≤ y_fn n * |s j| + y_fn n := (hw_bd.1 j).trans_eq (by ring)
              _ ≤ y_fn n * (η / y_fn n) + y_fn n := by gcongr
              _ = η + y_fn n := by rw [mul_div_cancel₀ _ hy_pos.ne']
              _ ≤ 2 * η := by linarith [(hN₁ n hnN₁).1]
          have hA_bd : ‖A.evalComplex z‖ ≤ M_A :=
            norm_evalComplex_le_tsum_closedPolydisc (fun j ↦ (hζ_pos j).le) hA_conv
              (Complex.mem_closedPolydisc_iff.mpr fun j ↦ by
                rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]
                exact hr_le j)
          have hden_bd : ‖(y_fn n : ℂ) ^ C.card / ∏ j : Fin d, (1 - z j)‖ ≤ M_den :=
            shrinking_y_div_prod_one_sub_le hζ_le hy_pos hy_le1 (y_fn n • s)
          have hz_exp : ∀ j : Fin d, z j = (ζ j : ℂ) * Complex.exp (w j) :=
            shrinking_torusPoint_eq_exp τ (y_fn n) s
          have hBz_eq : B.evalComplex z = B.evalComplex (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) :=
            congr_arg B.evalComplex (funext hz_exp)
          obtain ⟨hBz_ne, hL_tay⟩ := hTay w (by linarith)
          rw [← hBz_eq] at hBz_ne hL_tay
          have hpow_exp := shrinking_pow_mul_prod_eq (B := B) (lam := lam) (H := H)
            (hny2_eq hn1) (κ n) (fun _ ↦ rfl) hz_exp hBz_ne hZ_ne
          let E_tay : ℂ := Complex.log (B.evalComplex z / (B.evalReal ζ : ℂ)) -
            ((∑ j : Fin d, (lam j : ℂ) * w j) +
              (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k)
          have hlin_bd : ‖∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖ ≤
              (c_H / 16) * (∑ j : Fin d, s j ^ 2) + (d : ℝ) * (c_H / 8) := by
            calc ‖∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖
                ≤ C_κ * (n : ℝ) ^ (δ - 1 / 2) * ∑ j : Fin d, (|s j| + 1) :=
                  shrinking_lin_err_norm_le (C := C) hCκ_nn hn_pos rfl s (κ n) (hκ_bound n hnNκ)
              _ ≤ (c_H / 16) * ∑ j : Fin d, (s j ^ 2 + 2) := mul_le_mul
                  ((hN₁ n hnN₁).2.trans (min_le_right _ _)) (Finset.sum_le_sum fun j _ ↦ by
                    nlinarith [sq_abs (s j), sq_nonneg (|s j| - 1 / 2)])
                  (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_add]; ring
          have hcub_bd : ‖(n : ℂ) * E_tay‖ ≤ (c_H / 8) * (∑ j : Fin d, s j ^ 2) + c_H / 8 := by
            have hs_sq : (‖s‖ + 1) ^ 2 ≤ 2 * (‖s‖ ^ 2 + 1) := by nlinarith [sq_nonneg (‖s‖ - 1)]
            have hw3 : ‖w‖ ^ 3 ≤ (2 * η) * (y_fn n ^ 2 * (2 * (‖s‖ ^ 2 + 1))) := by
              rw [pow_succ']
              calc ‖w‖ * ‖w‖ ^ 2 ≤ (2 * η) * (y_fn n * (‖s‖ + 1)) ^ 2 :=
                    mul_le_mul hw_2η (pow_le_pow_left₀ (norm_nonneg w) hw_bd.2 2) (sq_nonneg _)
                      (by positivity)
                _ ≤ (2 * η) * (y_fn n ^ 2 * (2 * (‖s‖ ^ 2 + 1))) := by rw [mul_pow]; gcongr
            calc ‖(n : ℂ) * E_tay‖ ≤ (n : ℝ) * (M₃ * ‖w‖ ^ 3) := by
                  rw [norm_mul, Complex.norm_natCast]
                  exact mul_le_mul_of_nonneg_left hL_tay hn_pos.le
              _ ≤ (n : ℝ) * (M₃ * ((2 * η) * (y_fn n ^ 2 * (2 * (‖s‖ ^ 2 + 1))))) := by gcongr
              _ = ((n : ℝ) * y_fn n ^ 2) * (4 * M₃ * η) * (‖s‖ ^ 2 + 1) := by ring
              _ ≤ (c_H / 8) * ((∑ j : Fin d, s j ^ 2) + 1) := by
                  rw [hny2_eq hn1, one_mul]
                  exact mul_le_mul hη_M₃ (add_le_add (norm_sq_le_sum_sq' s) le_rfl)
                    (by positivity) (by positivity)
              _ = _ := by ring
          have hre_bd : ((-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
                (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) -
              (∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j) +
              (n : ℂ) * E_tay).re ≤
              (C_ind + (d : ℝ) * (c_H / 8) + c_H / 8) - (c_H / 4) * ∑ j : Fin d, s j ^ 2 := by
            have hlin_re : -((∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j).re) ≤
                (1 / 16 : ℝ) * (c_H * ∑ j : Fin d, s j ^ 2) + (d : ℝ) * (c_H / 8) :=
              ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hlin_bd)).trans_eq (by ring)
            have hcub_re : ((n : ℂ) * E_tay).re ≤
                (1 / 8 : ℝ) * (c_H * ∑ j : Fin d, s j ^ 2) + c_H / 8 :=
              ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hcub_bd)).trans_eq (by ring)
            have hS_nn : 0 ≤ c_H * ∑ j : Fin d, s j ^ 2 :=
              mul_nonneg hcH_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            have hgoal_rw : (C_ind + (d : ℝ) * (c_H / 8) + c_H / 8) - (c_H / 4) * ∑ j, s j ^ 2 =
                (C_ind + (d : ℝ) * (c_H / 8) + c_H / 8) - (1 / 4 : ℝ) * (c_H * ∑ j, s j ^ 2) :=
              by ring
            rw [Complex.add_re, Complex.sub_re, quadForm_poleShift_re H C s, hgoal_rw]
            dsimp only [C_ind, ind]; linarith [hcH s]
          rw [show (y_fn n : ℂ) ^ C.card * g_int n (y_fn n • s) = A.evalComplex z *
              ((y_fn n : ℂ) ^ C.card / ∏ j : Fin d, (1 - z j)) *
              ((B.evalComplex z / (B.evalReal ζ : ℂ)) ^ n *
                ∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (κ n j)) by dsimp only [g_int, z]; ring,
            hpow_exp, norm_mul, norm_mul, Complex.norm_exp]
          calc ‖A.evalComplex z‖ * ‖(y_fn n : ℂ) ^ C.card / ∏ j : Fin d, (1 - z j)‖ * Real.exp _
              ≤ M_A * M_den * Real.exp ((C_ind + (d : ℝ) * (c_H / 8) + c_H / 8) -
                  (c_H / 4) * ∑ j : Fin d, s j ^ 2) :=
                mul_le_mul (mul_le_mul hA_bd hden_bd (norm_nonneg _) hMA_nn)
                  (Real.exp_le_exp.mpr hre_bd) (Real.exp_pos _).le (mul_nonneg hMA_nn hMden_nn)
            _ = bound s := by
                simp only [bound, M_dom, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
        · rw [Set.indicator_of_notMem hs, norm_zero]
          exact mul_nonneg hMdom_nn (Real.exp_pos _).le
  have hFn_lim : ∀ᵐ s ∂volume, Tendsto (fun n : ℕ ↦ Fn n s) atTop
      (𝓝 ((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) * Complex.I ^ C.card *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
          (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
        ∏ j ∈ C, ((s j : ℂ) + Complex.I))) :=
    Eventually.of_forall fun s ↦ by
      let z_fn : ℕ → Fin d → ℂ := fun n ↦ Complex.torusPoint (r_fn n) (y_fn n • s)
      let w_fn : ℕ → Fin d → ℂ := fun n j ↦ Complex.I * (y_fn n : ℂ) * Complex.poleShift C s j
      have hev_mem : ∀ᶠ n : ℕ in atTop, N₀ ≤ n ∧ s ∈ Q_s n := by
        have hy_bd : ∀ᶠ n : ℕ in atTop, ∀ j : Fin d, y_fn n * |s j| < η :=
          eventually_all.mpr fun j ↦
            (by simpa using hy_zero.mul_const |s j| :
              Tendsto (fun n ↦ y_fn n * |s j|) atTop (𝓝 0)).eventually (gt_mem_nhds hη_pos)
        filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1, hy_bd] with n hn0 hn1 hj
        refine ⟨hn0, fun j _ ↦ ?_⟩
        have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))
        rw [Set.mem_Ioo, neg_div]; exact abs_lt.mp ((lt_div_iff₀' hy_pos).mpr (hj j))
      have hw_zero : Tendsto w_fn atTop (𝓝 0) := tendsto_pi_nhds.mpr fun j ↦ by
        simpa [w_fn] using ((tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hy_zero)).mul tendsto_const_nhds)
      have htorus_lim : Tendsto z_fn atTop (𝓝 (fun j : Fin d ↦ (ζ j : ℂ))) := by
        refine tendsto_pi_nhds.mpr fun j ↦ ?_
        have hlim_j : Tendsto (fun n ↦ (ζ j : ℂ) * Complex.exp (w_fn n j))
            atTop (𝓝 (ζ j : ℂ)) := by
          simpa using (Complex.continuous_exp.continuousAt.tendsto.comp
            ((continuous_apply j).continuousAt.tendsto.comp hw_zero)).const_mul (ζ j : ℂ)
        exact hlim_j.congr' ((eventually_ge_atTop 1).mono fun n _ ↦
          (shrinking_torusPoint_eq_exp τ (y_fn n) s j).symm)
      have htorus_mem : ∀ᶠ n : ℕ in atTop, z_fn n ∈ Complex.closedPolydisc ζ :=
        (eventually_ge_atTop 1).mono fun n hn ↦ Complex.mem_closedPolydisc_iff.mpr fun j ↦ by
          have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
          obtain ⟨hr_pos, -, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
          rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]; exact hr_le j
      have hA_lim : Tendsto (fun n : ℕ ↦ A.evalComplex (z_fn n)) atTop (𝓝 (A.evalReal ζ : ℂ)) := by
        rw [← A.evalComplex_ofReal ζ]
        exact ((continuousOn_evalComplex_closedPolydisc (fun j ↦ (hζ_pos j).le) hA_conv)
          (fun j ↦ (ζ j : ℂ)) (Complex.real_mem_closedPolydisc fun j ↦ (hζ_pos j).le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htorus_lim htorus_mem)
      have hS_lim : Tendsto (fun n : ℕ ↦ ∏ j ∈ S, (1 - z_fn n j)⁻¹) atTop
          (𝓝 (∏ j ∈ S, (1 - (ζ j : ℂ))⁻¹)) :=
        tendsto_finsetProd _ fun j hj ↦ (tendsto_const_nhds.sub
          ((continuous_apply j).continuousAt.tendsto.comp htorus_lim)).inv₀ fun h0 ↦ by
            have hre := congr_arg Complex.re h0
            simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
            linarith [hS_lt j hj]
      have hC_lim : Tendsto (fun n : ℕ ↦ ∏ j ∈ C, ((y_fn n : ℂ) / (1 - z_fn n j))) atTop
          (𝓝 (Complex.I ^ C.card / ∏ j ∈ C, ((s j : ℂ) + Complex.I))) := by
        have hterm : ∀ j ∈ C, Tendsto (fun n : ℕ ↦ (y_fn n : ℂ) / (1 - z_fn n j)) atTop
            (𝓝 (Complex.I / ((s j : ℂ) + Complex.I))) := fun j hj ↦ by
          have hsI_ne : (s j : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
            simpa using congr_arg Complex.im h0
          have hslope0 : Tendsto (fun t : ℂ ↦ (Complex.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
            simpa [smul_eq_mul, zero_add, Complex.exp_zero, div_eq_inv_mul] using
              (Complex.hasDerivAt_exp 0).tendsto_slope_zero
          have hwj_within : Tendsto (fun n : ℕ ↦ w_fn n j) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((continuous_apply j).continuousAt.tendsto.comp hw_zero)
              ((eventually_ge_atTop 1).mono fun n hn ↦ by
                have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
                simp [w_fn, Complex.poleShift_apply, hj, hy_pos.ne', hsI_ne])
          have hlim_ratio : Tendsto (fun n : ℕ ↦ (Complex.I / ((s j : ℂ) + Complex.I)) *
                ((Complex.exp (w_fn n j) - 1) / w_fn n j)⁻¹)
              atTop (𝓝 (Complex.I / ((s j : ℂ) + Complex.I))) := by
            simpa using tendsto_const_nhds.mul ((hslope0.comp hwj_within).inv₀ one_ne_zero)
          refine hlim_ratio.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
          have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
          have hζj : ζ j = 1 := (Real.expVec_apply τ j).trans (mem_criticalSet_iff.mp hj)
          have hzw : z_fn n j = Complex.exp (w_fn n j) := by
            dsimp only [z_fn, r_fn, ζ] at hζj ⊢
            rw [shrinking_torusPoint_eq_exp τ (y_fn n) s j, hζj, Complex.ofReal_one, one_mul]
          have hne_exp : Complex.exp (w_fn n j) - 1 ≠ 0 := fun h0 ↦ by
            have hnrm : ‖Complex.exp (w_fn n j)‖ = Real.exp (-y_fn n) := by
              rw [← hzw, Complex.norm_torusPoint_apply_of_nonneg fun k ↦
                (shrinkingRadius_props hζ_le hy_pos).1 k |>.le]
              exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
            rw [sub_eq_zero.mp h0, norm_one] at hnrm
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -y_fn n < 0)]
          have h1_ne : 1 - Complex.exp (w_fn n j) ≠ 0 :=
            neg_ne_zero.mp (by rw [neg_sub]; exact hne_exp)
          have hwj_ne : w_fn n j ≠ 0 := by
            simp [w_fn, Complex.poleShift_apply, hj, hy_pos.ne', hsI_ne]
          have hIw : Complex.I * w_fn n j = -(y_fn n : ℂ) * ((s j : ℂ) + Complex.I) := by
            simp only [w_fn, Complex.poleShift_apply, hj, ↓reduceIte]
            linear_combination (y_fn n : ℂ) * ((s j : ℂ) + Complex.I) * Complex.I_mul_I
          dsimp only; rw [hzw, inv_div, ← mul_div_assoc, div_mul_eq_mul_div, hIw]
          field_simp [hsI_ne, hne_exp, h1_ne]; ring
        simpa [Finset.prod_div_distrib] using tendsto_finsetProd C hterm
      have hexp_lim : Tendsto (fun n : ℕ ↦
          (B.evalComplex (z_fn n) / (B.evalReal ζ : ℂ)) ^ n *
            ∏ j : Fin d, ((ζ j : ℂ) / z_fn n j) ^ (κ n j))
          atTop (𝓝 (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k))) := by
        let err_fn : ℕ → ℂ := fun n ↦
          (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) -
          (∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w_fn n j) +
          (n : ℂ) * (Complex.log (B.evalComplex (z_fn n) / (B.evalReal ζ : ℂ)) -
            ((∑ j : Fin d, (lam j : ℂ) * w_fn n j) +
              (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w_fn n j * w_fn n k))
        have hev_eq : ∀ᶠ n : ℕ in atTop,
            (B.evalComplex (z_fn n) / (B.evalReal ζ : ℂ)) ^ n *
              ∏ j : Fin d, ((ζ j : ℂ) / z_fn n j) ^ (κ n j) = Complex.exp (err_fn n) := by
          filter_upwards [eventually_ge_atTop 1,
            hw_zero.eventually (Metric.ball_mem_nhds 0 hδ₁_pos)] with n hn1 hw_lt
          obtain ⟨hBz_ne, -⟩ := hTay (w_fn n) (by simpa [dist_zero_right] using hw_lt)
          rw [← congr_arg B.evalComplex (funext (shrinking_torusPoint_eq_exp τ (y_fn n) s))]
            at hBz_ne
          exact shrinking_pow_mul_prod_eq (B := B) (lam := lam) (H := H) (hny2_eq hn1) (κ n)
            (fun _ ↦ rfl) (shrinking_torusPoint_eq_exp τ (y_fn n) s) hBz_ne hZ_ne
        have hlin_zero : Tendsto (fun n : ℕ ↦
            ∑ j : Fin d, (((κ n j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w_fn n j) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (by simpa only [mul_zero] using hrpow_zero.const_mul (C_κ * ∑ j : Fin d, (|s j| + 1))))
          filter_upwards [eventually_ge_atTop N_κ, eventually_ge_atTop 1] with n hnκ hn1
          exact (shrinking_lin_err_norm_le (C := C) hCκ_nn (Nat.cast_pos.mpr hn1) rfl s (κ n)
            (hκ_bound n hnκ)).trans_eq (by ring)
        have hcub_zero : Tendsto (fun n : ℕ ↦
            (n : ℂ) * (Complex.log (B.evalComplex (z_fn n) / (B.evalReal ζ : ℂ)) -
              ((∑ j : Fin d, (lam j : ℂ) * w_fn n j) +
                (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w_fn n j * w_fn n k)))
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (by simpa using hy_zero.const_mul (M₃ * (‖s‖ + 1) ^ 3)))
          filter_upwards [eventually_ge_atTop 1,
            hw_zero.eventually (Metric.ball_mem_nhds 0 hδ₁_pos)] with n hn1 hw_lt
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hy_pos : 0 ≤ y_fn n := (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)).le
          obtain ⟨-, hlt_tay⟩ := hTay (w_fn n) (by simpa [dist_zero_right] using hw_lt)
          rw [← congr_arg B.evalComplex (funext (shrinking_torusPoint_eq_exp τ (y_fn n) s))]
            at hlt_tay
          rw [norm_mul, Complex.norm_natCast]
          calc (n : ℝ) * ‖_‖ ≤ (n : ℝ) * (M₃ * ‖w_fn n‖ ^ 3) :=
                mul_le_mul_of_nonneg_left hlt_tay hn_pos.le
            _ ≤ (n : ℝ) * (M₃ * (y_fn n * (‖s‖ + 1)) ^ 3) := by
                gcongr; exact (shrinking_w_norm_le C hy_pos s).2
            _ = M₃ * (‖s‖ + 1) ^ 3 * ((n : ℝ) * y_fn n ^ 2 * y_fn n) := by ring
            _ = M₃ * (‖s‖ + 1) ^ 3 * y_fn n := by rw [hny2_eq hn1, one_mul]
        exact (Complex.continuous_exp.continuousAt.tendsto.comp (by
          simpa [err_fn] using (tendsto_const_nhds.sub hlin_zero).add hcub_zero)).congr'
          (hev_eq.mono fun _ h ↦ h.symm)
      have hprod_lim : Tendsto (fun n : ℕ ↦ (y_fn n : ℂ) ^ C.card * g_int n (y_fn n • s)) atTop
          (𝓝 ((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) * Complex.I ^ C.card *
            Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
              (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I))) := by
        have heq_f : ∀ n : ℕ, (y_fn n : ℂ) ^ C.card * g_int n (y_fn n • s) =
            (A.evalComplex (z_fn n) * (∏ j ∈ S, (1 - z_fn n j)⁻¹)) *
            (∏ j ∈ C, ((y_fn n : ℂ) / (1 - z_fn n j))) *
            ((B.evalComplex (z_fn n) / (B.evalReal ζ : ℂ)) ^ n *
              ∏ j : Fin d, ((ζ j : ℂ) / z_fn n j) ^ (κ n j)) := fun n ↦ by
          have hprod_split : (∏ j : Fin d, (1 - z_fn n j)) =
              (∏ j ∈ S, (1 - z_fn n j)) * (∏ j ∈ C, (1 - z_fn n j)) := by
            rw [← Finset.prod_union hSC_disj, hSC_univ]
          dsimp only [g_int, z_fn]
          rw [hprod_split, show (y_fn n : ℂ) ^ C.card = ∏ _ ∈ C, (y_fn n : ℂ) by simp,
            Finset.prod_div_distrib, Finset.prod_inv_distrib]; ring
        simp_rw [heq_f]
        convert ((hA_lim.mul hS_lim).mul hC_lim).mul hexp_lim using 2
        rw [Finset.prod_inv_distrib, Complex.ofReal_prod]
        simp_rw [Complex.ofReal_sub, Complex.ofReal_one, div_eq_mul_inv]; ring
      refine hprod_lim.congr' (hev_mem.mono fun n ⟨hn0, hs_mem⟩ ↦ ?_)
      simp [Fn, not_lt.mpr hn0, Set.indicator_of_mem hs_mem]
  have hdct := tendsto_integral_of_dominated_convergence bound hFn_meas hbound_int hFn_le hFn_lim
  have hwick := Matrix.PosDef.integral_cexp_poleShift_div_prod hH_posDef C
  have hdct_scaled : Tendsto (fun n : ℕ ↦ (1 / (2 * Real.pi : ℂ) ^ d) * ∫ s : Fin d → ℝ, Fn n s)
      atTop (𝓝 ((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) *
        (((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
          MvPowerSeries.gaussianOrthantIntegral M : ℝ) : ℂ))) := by
    have h1 := hdct.const_mul (1 / (2 * Real.pi : ℂ) ^ d)
    have hpull : (fun s : Fin d → ℝ ↦ (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) * Complex.I ^ C.card *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
          ∏ j ∈ C, ((s j : ℂ) + Complex.I)) =
        fun s ↦ ((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) * Complex.I ^ C.card) *
          (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
            ∏ j ∈ C, ((s j : ℂ) + Complex.I)) := by ext s; ring
    rw [hpull, integral_const_mul, show (1 / (2 * Real.pi : ℂ) ^ d) *
        (((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) * Complex.I ^ C.card) * ∫ s : Fin d → ℝ, _) =
        (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) *
          ((Complex.I ^ C.card / (2 * Real.pi : ℂ) ^ d) * ∫ s : Fin d → ℝ, _) by ring,
      hwick] at h1
    dsimp only [M]
    rw [MvPowerSeries.gaussianOrthantIntegral_def, MvPowerSeries.criticalInvSubmatrix_def]
    exact h1
  refine ⟨η, ⟨hη_pos, hη_lt⟩, hdct_scaled.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn0
  have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN₀1.trans hn0)))
  have himg : (fun u : Fin d → ℝ ↦ y_fn n • u) '' Q_s n = Q_open := by
    ext θ; simp only [Set.mem_image, Q_s, Q_open, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Ioo]
    refine ⟨fun ⟨u, hu, h⟩ j ↦ h ▸ ?_,
      fun hθ ↦ ⟨(y_fn n)⁻¹ • θ, fun j ↦ ?_, by ext j; simp [hy_pos.ne']⟩⟩
    · simpa [Pi.smul_apply, smul_eq_mul] using
        ⟨(div_lt_iff₀' hy_pos).mp (hu j).1, (lt_div_iff₀' hy_pos).mp (hu j).2⟩
    · simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      have h1 := mul_lt_mul_of_pos_right (hθ j).1 (inv_pos.mpr hy_pos)
      have h2 := mul_lt_mul_of_pos_right (hθ j).2 (inv_pos.mpr hy_pos)
      exact ⟨by linarith, by linarith⟩
  have hQ_meas : MeasurableSet (Q_s n) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
  have hcov := integral_smul_eq hy_pos.ne' hQ_meas (g_int n)
  rw [himg, abs_of_pos hy_pos] at hcov
  have hFn_int : (∫ s : Fin d → ℝ, Fn n s) =
      (y_fn n : ℂ) ^ C.card * ∫ s in Q_s n, g_int n (y_fn n • s) := by
    simp only [Fn, not_lt.mpr hn0, ↓reduceIte, integral_indicator hQ_meas, integral_const_mul]
  change (1 / (2 * Real.pi : ℂ) ^ d) * ∫ s : Fin d → ℝ, Fn n s =
    (1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) * ∫ θ in Q_open, g_int n θ
  rw [hFn_int, hcov, Complex.ofReal_pow,
    show (y_fn n : ℂ) ^ d = (y_fn n : ℂ) ^ S.card * (y_fn n : ℂ) ^ C.card by
      rw [← pow_add, hSC_card]]
  field_simp [pow_ne_zero S.card (Complex.ofReal_ne_zero.mpr hy_pos.ne')]

private lemma tendsto_tail_integral {d : ℕ} (hd : 1 ≤ d)
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ)) {δ : ℝ} (hδ : δ < 1 / 2) {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ))
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < Real.pi) :
    let ζ := Real.expVec τ; let S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ
    Tendsto (fun n : ℕ ↦
      let y : ℝ := (Real.sqrt (n : ℝ))⁻¹
      let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
      (1 / ((2 * Real.pi : ℂ) ^ d * (y : ℂ) ^ S.card)) *
        ∫ θ in (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)) \
               (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (-η) η)),
          ((A.evalComplex (Complex.torusPoint r θ) *
            (B.evalComplex (Complex.torusPoint r θ) / (B.evalReal ζ : ℂ)) ^ n) /
            ∏ j : Fin d, (1 - Complex.torusPoint r θ j)) *
          ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint r θ j) ^ (κ n j))
      atTop (𝓝 0) := by
  intro ζ S C
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
  have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  have hSC_disj : Disjoint S C := disjoint_subcriticalSet_criticalSet τ
  have hSC_univ : S ∪ C = Finset.univ :=
    subcriticalSet_union_criticalSet_eq_univ fun j ↦ Real.exp_le_one_iff.mp (hζ_le j)
  have hSC_card : S.card + C.card = d := by
    rw [← Finset.card_union_of_disjoint hSC_disj, hSC_univ, Finset.card_univ, Fintype.card_fin]
  have hS_lt : ∀ j ∈ S, ζ j < 1 := fun j hj ↦ by
    dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
  have hC_ζ : ∀ j ∈ C, ζ j = 1 :=
    fun j hj ↦ (Real.expVec_apply τ j).trans (mem_criticalSet_iff.mp hj)
  obtain ⟨ρ₁, ⟨hρ₁_nn, hρ₁_lt⟩, N_tail, hNtail1, htail_bd⟩ :=
    exists_tail_norm_bound hd hrank haper hτ_mem hη_pos hη_lt
  obtain ⟨C_κ, hCκ_nn, N_κ, hNκ1, hκ_bound⟩ := kappa_uniform_bound hd hκ
  let M_A : ℝ := ∑' m : Fin d →₀ ℕ, |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j)
  have hMA_nn : 0 ≤ M_A := tsum_nonneg fun m ↦
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ_pos j).le _)
  let M_den : ℝ := (∏ j ∈ S, (1 - ζ j)⁻¹) * ((1 - Real.exp (-1))⁻¹) ^ C.card
  have hMden_nn : 0 ≤ M_den := mul_nonneg
    (Finset.prod_nonneg fun j hj ↦ inv_nonneg.mpr (sub_nonneg.mpr (hS_lt j hj).le))
    (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))) _)
  let T_η : Set (Fin d → ℝ) := (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) \
    (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η)
  have hT_compact : IsCompact T_η := (isCompact_univ_pi fun _ ↦ isCompact_Icc).diff
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  let C_lam : ℝ := ∑ j ∈ C, (|lam j| + C_κ)
  let C_pre : ℝ := (1 / (2 * Real.pi) ^ d) * M_A * M_den * volume.real T_η
  have h_decay : Tendsto (fun n : ℕ ↦ C_pre * Real.sqrt (n : ℝ) ^ d *
      Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₁ ^ n) atTop (𝓝 0) := by
    by_cases hρ0 : ρ₁ = 0
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      simp [hρ0, Nat.pos_iff_ne_zero.mp hn]
    · have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_ne hρ₁_nn (Ne.symm hρ0)
      let a : ℝ := -Real.log ρ₁
      have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hρ₁_pos hρ₁_lt)
      let C_maj : ℝ := C_pre * Real.exp (C_lam ^ 2 / (2 * a)) * (2 / a) ^ d
      have h_pow_exp : Tendsto (fun n : ℕ ↦
          C_maj * ((a / 2 * (n : ℝ)) ^ d * Real.exp (-(a / 2 * (n : ℝ))))) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ha_pos))).const_mul C_maj
      refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h_pow_exp
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hn_pos.le]; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
      have hρ_eq : ρ₁ ^ n = Real.exp (-a * (n : ℝ)) := by
        rw [← Real.exp_log hρ₁_pos, ← Real.exp_nat_mul]; dsimp [a]; ring_nf
      have hexp_sq : C_lam * Real.sqrt (n : ℝ) - a * (n : ℝ) ≤
          C_lam ^ 2 / (2 * a) - (a / 2 * (n : ℝ)) := by
        have hcomp : 0 ≤ (a / 2) * (Real.sqrt (n : ℝ) - C_lam / a) ^ 2 := by positivity
        have hsq_id : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [ha_pos.ne'] at hcomp ⊢; nlinarith
      have hcancel : (2 / a) ^ d * (a / 2) ^ d = 1 := by
        rw [← mul_pow, show (2 / a) * (a / 2) = 1 by field_simp [ha_pos.ne'], one_pow]
      calc C_pre * Real.sqrt (n : ℝ) ^ d * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₁ ^ n
          = C_pre * Real.sqrt (n : ℝ) ^ d * Real.exp (C_lam * Real.sqrt (n : ℝ) - a * (n : ℝ)) :=
            by rw [hρ_eq, mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C_pre * (n : ℝ) ^ d * Real.exp (C_lam ^ 2 / (2 * a) - (a / 2 * (n : ℝ))) := by gcongr
        _ = C_maj * ((a / 2 * (n : ℝ)) ^ d * Real.exp (-(a / 2 * (n : ℝ)))) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_pow]
            calc C_pre * (n : ℝ) ^ d * (Real.exp (C_lam ^ 2 / (2 * a)) * Real.exp (-(a / 2 * n)))
                = C_pre * Real.exp (C_lam ^ 2 / (2 * a)) * ((2 / a) ^ d * (a / 2) ^ d) *
                    (n : ℝ) ^ d * Real.exp (-(a / 2 * n)) := by rw [hcancel, mul_one]; ring
              _ = _ := by dsimp [C_maj]; ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_decay)
  filter_upwards [eventually_ge_atTop (max N_tail N_κ)] with n hn
  have hn_tail : N_tail ≤ n := (le_max_left _ _).trans hn
  have hn_κ : N_κ ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := hNtail1.trans hn_tail
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let y : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hy_pos : 0 < y := inv_pos.mpr hsn_pos
  have hy_le1 : y ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn1))
  let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
  obtain ⟨hr_pos, -, hr_le⟩ := shrinkingRadius_props hζ_le hy_pos
  have hpre_norm : ‖1 / ((2 * Real.pi : ℂ) ^ d * (y : ℂ) ^ S.card)‖ =
      (1 / (2 * Real.pi) ^ d) * y⁻¹ ^ S.card := by
    rw [show 1 / ((2 * Real.pi : ℂ) ^ d * (y : ℂ) ^ S.card) =
        (((1 / (2 * Real.pi) ^ d) * y⁻¹ ^ S.card : ℝ) : ℂ) by push_cast; rw [inv_pow]; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h_pt_bd : ∀ θ ∈ T_η,
      ‖((A.evalComplex (Complex.torusPoint r θ) *
          (B.evalComplex (Complex.torusPoint r θ) / (B.evalReal ζ : ℂ)) ^ n) /
          ∏ j : Fin d, (1 - Complex.torusPoint r θ j)) *
        ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint r θ j) ^ (κ n j)‖ ≤
      M_A * ρ₁ ^ n * (M_den * y⁻¹ ^ C.card) * Real.exp (C_lam * Real.sqrt (n : ℝ)) := by
    intro θ hθ; let z := Complex.torusPoint r θ
    have hA_bd : ‖A.evalComplex z‖ ≤ M_A :=
      norm_evalComplex_le_tsum_closedPolydisc (fun j ↦ (hζ_pos j).le) hA_conv
        (Complex.mem_closedPolydisc_iff.mpr fun j ↦ by
          rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]; exact hr_le j)
    have hB_bd : ‖(B.evalComplex z / (B.evalReal ζ : ℂ)) ^ n‖ ≤ ρ₁ ^ n := by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ_pos.le]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hZ_pos).mpr (htail_bd n hn_tail θ hθ)) n
    have hden_bd : ‖(∏ j : Fin d, (1 - z j))⁻¹‖ ≤ M_den * y⁻¹ ^ C.card :=
      shrinking_inv_prod_one_sub_le hζ_le hy_pos hy_le1 θ
    have hκ_bd : ‖∏ j : Fin d, ((ζ j : ℂ) / z j) ^ (κ n j)‖ ≤
        Real.exp (C_lam * Real.sqrt (n : ℝ)) := by
      have hprod_split : (∏ j : Fin d, ‖(ζ j : ℂ) / z j‖ ^ (κ n j)) =
          (∏ j ∈ S, ‖(ζ j : ℂ) / z j‖ ^ (κ n j)) * (∏ j ∈ C, ‖(ζ j : ℂ) / z j‖ ^ (κ n j)) := by
        rw [← Finset.prod_union hSC_disj, hSC_univ]
      have hS_one : (∏ j ∈ S, ‖(ζ j : ℂ) / z j‖ ^ (κ n j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hnz : ‖z j‖ = ζ j := by
            rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_left.mp hSC_disj hj)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hζ_pos j).le, hnz,
            div_self (hζ_pos j).ne', one_pow]
      have hC_exp : (∏ j ∈ C, ‖(ζ j : ℂ) / z j‖ ^ (κ n j)) =
          Real.exp (y * ∑ j ∈ C, (κ n j : ℝ)) := by
        have hterm : ∀ j ∈ C, ‖(ζ j : ℂ) / z j‖ ^ (κ n j) = Real.exp (y * (κ n j : ℝ)) :=
          fun j hj ↦ by
            have hnz : ‖z j‖ = Real.exp (-y) := by
              rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]
              exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hζ_pos j).le, hC_ζ j hj, hnz,
              one_div, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, mul_comm]
        rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, Finset.mul_sum]
      rw [norm_prod]; simp_rw [norm_pow]; rw [hprod_split, hS_one, one_mul, hC_exp]
      refine Real.exp_le_exp.mpr ?_
      have hn_rpow : (n : ℝ) ^ δ ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
          (by linarith : δ ≤ 1)
      have hsum_le : ∑ j ∈ C, (κ n j : ℝ) ≤ C_lam * (n : ℝ) := by
        dsimp [C_lam]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hk := (abs_le.mp (hκ_bound n hn_κ j)).2
        have hl : lam j * (n : ℝ) ≤ |lam j| * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hn_pos.le
        have hc : C_κ * (n : ℝ) ^ δ ≤ C_κ * (n : ℝ) := mul_le_mul_of_nonneg_left hn_rpow hCκ_nn
        linarith
      calc y * ∑ j ∈ C, (κ n j : ℝ)
          ≤ y * (C_lam * (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hy_pos.le
        _ = C_lam * ((n : ℝ) * y) := by ring
        _ = C_lam * Real.sqrt (n : ℝ) := by
            congr 1; dsimp [y]; field_simp [hsn_pos.ne']; exact (Real.sq_sqrt hn_pos.le).symm
    have hMprod_nn : 0 ≤ M_A * ρ₁ ^ n * (M_den * y⁻¹ ^ C.card) := by positivity
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul]; gcongr
  have hint_bd := norm_setIntegral_le_of_norm_le_const (hT_compact.measure_lt_top (μ := volume))
    h_pt_bd
  dsimp only; rw [norm_mul, hpre_norm]
  calc (1 / (2 * Real.pi) ^ d) * y⁻¹ ^ S.card * ‖∫ θ in T_η, _‖
      ≤ (1 / (2 * Real.pi) ^ d) * y⁻¹ ^ S.card *
          ((M_A * ρ₁ ^ n * (M_den * y⁻¹ ^ C.card) * Real.exp (C_lam * Real.sqrt (n : ℝ))) *
            volume.real T_η) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = C_pre * (y⁻¹ ^ S.card * y⁻¹ ^ C.card) * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₁ ^ n := by
        dsimp [C_pre]; ring
    _ = C_pre * Real.sqrt (n : ℝ) ^ d * Real.exp (C_lam * Real.sqrt (n : ℝ)) * ρ₁ ^ n := by
        rw [← pow_add, hSC_card, show y⁻¹ = Real.sqrt (n : ℝ) by dsimp [y]; rw [inv_inv]]

/-! ### 4. Main Singularity Large-Powers Asymptotic Theorems (Appendix A.3) -/

private lemma shrinking_onClosedPolydisc {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ} {τ : Fin d → ℝ}
    (hB_conv : B.OnClosedPolydisc (Real.expVec τ)) (hA_conv : A.OnClosedPolydisc (Real.expVec τ))
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1) {y : ℝ} (hy_pos : 0 < y) (n : ℕ) :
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

private lemma shrinking_integrand_eq_pref_mul {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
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

/-- Multivariate large-powers asymptotic on the boundary with unit-torus singularities
(`\label{th_large-powers-singularity}`, `arxiv.tex` Appendix A.3). -/
theorem isEquivalent_large_powers_singularity {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_grad : B.cumulantGrad τ = lam)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ))
    (hA_ne : A.evalReal (Real.expVec τ) ≠ 0)
    {δ : ℝ} (hδ : δ < 1 / 2) {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub))
      (fun n : ℕ ↦
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ d * (n : ℝ) ^ S.card * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M) := by
  intro ζ S H M
  by_cases hd0 : d = 0
  · subst hd0
    have hS_empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
    have hdet1 : H.det = 1 := Matrix.det_fin_zero
    have hG1 : MvPowerSeries.gaussianOrthantIntegral M = 1 := gaussianOrthantIntegral_of_isEmpty M
    have heval0 : ∀ (F : MvPowerSeries (Fin 0) ℝ) (x : Fin 0 → ℝ),
        F.evalReal x = MvPowerSeries.coeff 0 F := fun F x ↦ by
      rw [evalReal_def, tsum_fintype, Finset.univ_unique]
      simp [Subsingleton.elim (default : Fin 0 →₀ ℕ) 0]
    have hmul0 : ∀ F G : MvPowerSeries (Fin 0) ℝ,
        MvPowerSeries.coeff 0 (F * G) = MvPowerSeries.coeff 0 F * MvPowerSeries.coeff 0 G :=
      fun F G ↦ by
        rw [MvPowerSeries.coeff_mul]
        exact Finset.sum_eq_single (0, 0)
          (fun p _ hp ↦ absurd (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hp)
          (fun h0 ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add 0)) h0)
    have hpow0 : ∀ k : ℕ, MvPowerSeries.coeff 0 (B ^ k) = MvPowerSeries.coeff 0 B ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, hmul0, ih, pow_succ]
    have hcoeff_eq : ∀ n : ℕ, MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) =
        (B.evalReal ζ ^ n / ∏ j : Fin 0, ζ j ^ (κ n j)) *
        (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ 0 * (n : ℝ) ^ S.card * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M := fun n ↦ by
      rw [Subsingleton.elim (κ n) 0, divProdOneSub_def, hmul0, coeff_geomProdSeries, mul_one,
        hmul0, hpow0 n, heval0 A ζ, heval0 B ζ, hS_empty, hdet1, hG1]
      simp [mul_comm]
    rw [funext hcoeff_eq]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
    have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
    have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
    have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
    have hZ_ne : (B.evalReal ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
    have hS_lt : ∀ j ∈ S, ζ j < 1 := fun j hj ↦ by
      dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
    have hH_posDef : H.PosDef := posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank
      hτ_mem
    have hM_pos : 0 < MvPowerSeries.gaussianOrthantIntegral M :=
      gaussianOrthantIntegral_pos (criticalInvSubmatrix_posDef hH_posDef τ)
    let C := MvPowerSeries.criticalSet τ
    let L_real : ℝ := (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)) *
      (1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) * MvPowerSeries.gaussianOrthantIntegral M
    have hS_ne : (∏ j ∈ S, (1 - ζ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ (sub_pos.mpr (hS_lt j hj)).ne'
    have hdet_nonneg : 0 ≤ (2 * Real.pi) ^ d * H.det :=
      mul_nonneg (by positivity) hH_posDef.det_pos.le
    have hsqrt_pos : 0 < Real.sqrt ((2 * Real.pi) ^ d * H.det) :=
      Real.sqrt_pos.mpr (mul_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) d) hH_posDef.det_pos)
    have hL_ne : L_real ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero hA_ne hS_ne) (div_ne_zero one_ne_zero hsqrt_pos.ne'))
        hM_pos.ne'
    obtain ⟨η, ⟨hη_pos, hη_lt⟩, hloc⟩ :=
      tendsto_local_integral hd hrank hτ_mem hτ_grad hζ_le hA_conv hδ hκ
    have htail := tendsto_tail_integral hd hrank haper hτ_mem hζ_le hA_conv hδ hκ hη_pos hη_lt
    let y_fn : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹
    let r_fn : ℕ → Fin d → ℝ := fun n j ↦ if j ∈ C then Real.exp (-y_fn n) else ζ j
    let T_cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
    let Q_open : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η
    let g_int : ℕ → (Fin d → ℝ) → ℂ := fun n θ ↦
      ((A.evalComplex (Complex.torusPoint (r_fn n) θ) *
        (B.evalComplex (Complex.torusPoint (r_fn n) θ) / (B.evalReal ζ : ℂ)) ^ n) /
        ∏ j : Fin d, (1 - Complex.torusPoint (r_fn n) θ j)) *
      ∏ j : Fin d, ((ζ j : ℂ) / Complex.torusPoint (r_fn n) θ j) ^ (κ n j)
    have hQ_sub : Q_open ⊆ T_cube := fun θ hθ j _ ↦
      ⟨by linarith [(hθ j (Set.mem_univ j)).1], (hθ j (Set.mem_univ j)).2.le.trans hη_lt.le⟩
    have hsum_c : Tendsto (fun n : ℕ ↦
        (1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) *
          ∫ θ in T_cube, g_int n θ) atTop (𝓝 (L_real : ℂ)) := by
      have hadd := hloc.add htail; rw [add_zero] at hadd
      rw [show ((A.evalReal ζ / ∏ j ∈ S, (1 - ζ j) : ℂ) *
            (((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
              MvPowerSeries.gaussianOrthantIntegral M : ℝ) : ℂ)) = (L_real : ℂ) by
          dsimp [L_real]; push_cast; ring] at hadd
      refine hadd.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
      have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))
      obtain ⟨hr_pos, hr_lt, -⟩ := shrinkingRadius_props hζ_le hy_pos
      obtain ⟨hF_r, hB_r, hA_r⟩ := shrinking_onClosedPolydisc hζ_conv hA_conv hζ_le hy_pos n
      have hint_cube : IntegrableOn (g_int n) T_cube := by
        let pref_c : ℂ := ((B.evalReal ζ : ℂ) ^ n / ∏ j : Fin d, (ζ j : ℂ) ^ (κ n j))
        rw [show g_int n = fun θ ↦ pref_c⁻¹ * (((A * B ^ n).divProdOneSub).evalComplex
            (Complex.torusPoint (r_fn n) θ) /
              ∏ j : Fin d, Complex.torusPoint (r_fn n) θ j ^ (κ n j)) from
          funext fun θ ↦ shrinking_integrand_eq_pref_mul hB_r hA_r hr_pos hr_lt n (κ n) θ]
        exact (integrableOn_evalComplex_div_torusPoint_pow_Icc hr_pos hF_r (κ n)).const_mul pref_c⁻¹
      have hsplit := setIntegral_union Set.disjoint_sdiff_right
        (((isCompact_univ_pi fun _ ↦ isCompact_Icc).diff
          (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).measurableSet)
        (hint_cube.mono_set hQ_sub) (hint_cube.mono_set Set.sdiff_subset)
      rw [Set.union_sdiff_cancel hQ_sub] at hsplit; rw [← mul_add, ← hsplit]
    have hsum_re : Tendsto (fun n : ℕ ↦
        MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) /
          ((B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
            y_fn n ^ S.card)) atTop (𝓝 L_real) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum_c
      simp only [Complex.ofReal_re] at hre
      refine hre.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
      have hy_pos : 0 < y_fn n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))
      obtain ⟨hr_pos, hr_lt, -⟩ := shrinkingRadius_props hζ_le hy_pos
      obtain ⟨hF_r, hB_r, hA_r⟩ := shrinking_onClosedPolydisc hζ_conv hA_conv hζ_le hy_pos n
      let pref : ℝ := (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) * y_fn n ^ S.card
      let pref_c : ℂ := (B.evalReal ζ : ℂ) ^ n / ∏ j : Fin d, (ζ j : ℂ) ^ (κ n j)
      have hint_eq : (∫ θ in T_cube, g_int n θ) = pref_c⁻¹ * ∫ θ in T_cube,
          ((A * B ^ n).divProdOneSub).evalComplex (Complex.torusPoint (r_fn n) θ) /
            ∏ j : Fin d, Complex.torusPoint (r_fn n) θ j ^ (κ n j) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet
          fun θ _ ↦ shrinking_integrand_eq_pref_mul hB_r hA_r hr_pos hr_lt n (κ n) θ
      have h_eq_c : ((MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub) / pref : ℝ) : ℂ) =
          (1 / ((2 * Real.pi : ℂ) ^ d * (y_fn n : ℂ) ^ S.card)) * ∫ θ in T_cube, g_int n θ := by
        rw [Complex.ofReal_div, coeff_eq_torus_integral_Icc hr_pos hF_r (κ n), hint_eq,
          show (pref : ℂ) = pref_c * (y_fn n : ℂ) ^ S.card by dsimp [pref, pref_c]; push_cast; rfl]
        ring
      exact (congr_arg Complex.re h_eq_c).symm.trans (Complex.ofReal_re _)
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hdiv := hsum_re.div_const L_real; rw [div_self hL_ne] at hdiv
    refine hdiv.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsqrt_split : Real.sqrt ((2 * Real.pi) ^ d * (n : ℝ) ^ S.card * H.det) =
        ((Real.sqrt (n : ℝ)) ^ S.card) * Real.sqrt ((2 * Real.pi) ^ d * H.det) := by
      rw [mul_right_comm ((2 * Real.pi) ^ d), Real.sqrt_mul hdet_nonneg,
        sqrt_pow_eq hn_pos.le S.card, mul_comm (Real.sqrt _)]
    dsimp only [Pi.div_apply, y_fn]; rw [hsqrt_split, inv_pow]; dsimp only [L_real]; ring

/-- Literal boundary-non-attainment form of `isEquivalent_large_powers_singularity` matching
Theorem `\label{th_large-powers-singularity}` (`arxiv.tex`, lines 2869–2921). -/
theorem isEquivalent_large_powers_singularity_of_doesNotTendToInfOnBoundary {d : ℕ}
    {B A : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic) (hB_conv : B.ConvergesNear 0)
    (lam : Fin d → ℝ)
    (hbnd : DoesNotTendToInfOnBoundary B.logConvDomain
      (fun t ↦ B.cumulantGF t - ∑ j : Fin d, lam j * t j))
    (τ : Fin d → ℝ) (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_min : ∀ t ∈ B.logConvDomain,
      B.cumulantGF τ - ∑ j : Fin d, lam j * τ j ≤ B.cumulantGF t - ∑ j : Fin d, lam j * t j)
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ))
    (hA_ne : A.evalReal (Real.expVec τ) ≠ 0)
    {δ : ℝ} (hδ : δ < 1 / 2) {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    let ζ := Real.expVec τ
    let S := MvPowerSeries.subcriticalSet τ
    let H := B.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) ((A * B ^ n).divProdOneSub))
      (fun n : ℕ ↦
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)) *
        (A.evalReal ζ / ∏ j ∈ S, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ d * (n : ℝ) ^ S.card * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M) := by
  have hτ_grad : B.cumulantGrad τ = lam := by
    by_cases hd0 : d = 0
    · subst hd0; exact Subsingleton.elim _ _
    · have hB : B ≠ 0 := ne_zero_of_hasFullRank (Nat.pos_of_ne_zero hd0) hrank
      obtain ⟨τ₀, ⟨hτ₀_mem, -, hτ₀_grad⟩, -⟩ :=
        existsUnique_min_cumulantGF_sub_of_doesNotTendToInfOnBoundary hB hrank hB_conv lam hbnd
      have hτ_eq : τ = τ₀ := by
        by_contra hne
        linarith [cumulantGF_sub_lt_of_cumulantGrad_eq_of_mem_logConvDomain hrank
          hτ₀_mem hτ_mem hτ₀_grad hne, hτ_min τ₀ hτ₀_mem]
      simpa [hτ_eq] using hτ₀_grad
  exact isEquivalent_large_powers_singularity hrank haper hτ_mem hτ_grad hζ_le hA_conv hA_ne hδ hκ

end Papers.arxiv_2505_06028

end
