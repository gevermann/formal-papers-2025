module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA
   Airfoil Profiles", arXiv:2501.17590 (v1), https://arxiv.org/abs/2501.17590v1, DOI:
   https://doi.org/10.1007/978-3-319-63082-3_6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17590.ShuOsherScheme
public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse


/-!
# Shu–Osher WENO5 Discretization and Donat–Marquina Characteristic Flux Splitting

Formalization under standard Lean axioms of the Section 2.1 spatial/temporal numerical scheme of
Antonio Baeza, Pep Mulet, and David Zorío, *High Order Extrapolation Techniques for WENO
Finite-Difference Schemes Applied to NACA Airfoil Profiles* (`arXiv:2501.17590v1`):

1. One-dimensional cell-centered mesh, exact `2 * k` ghost-cell count, semi-discrete Shu–Osher
   operator `shuOsherSpatialOp`, telescoping conservation, and Shu–Osher RK3 constant preservation.
2. Fifth-order linear ideal-weight WENO5 interface fluxes (`weno5LinearFluxPos`,
   `weno5LinearFluxNeg`, `weno5LinearSplitFlux`) and full nonlinear Jiang–Shu WENO5 interface
   fluxes (`weno5FluxPos`, `weno5FluxNeg`, `weno5SplitFlux`) reusing
   `PaperLib.NumericalAnalysis.FiniteDifference.Weno5`, with quantitative `O(h^5)` truncation
   error bounds on `C^6` data for both linear and nonlinear WENO5.
3. Donat–Marquina (1996) characteristic flux splitting (`donatMarquinaCharFluxPos`,
   `donatMarquinaCharFluxNeg`, `donatMarquinaInterfaceFlux`) and Marquina–Mulet (2003)
   characteristic nonlinear WENO5 numerical flux (`donatMarquinaWeno5Flux`) for `m × m` systems of
   hyperbolic conservation laws on `EuclideanSpace ℝ (Fin m)`, with exact constant-state
   consistency, scalar reduction, and `O(h^5)` smooth truncation error.

## Main declarations

- **1D mesh, ghost-cell count, and Shu–Osher / RK3 scheme**: `meshStep`, `cellCenter`,
  `strictMono_cellCenter`, `cellCenter_mem_Ioo_iff`, `stencilIndexRange`, `ghostIndexSet1D`,
  `ghostIndexSet1D_eq_union`, `card_ghostIndexSet1D`, `shuOsherSpatialOp`,
  `sum_shuOsherSpatialOp_Ico`, `shuOsherSpatialOp_const`, `shuOsherRK3_shuOsherSpatialOp_const`,
  `shuOsherSampledOp`, `tvdrk3Step_shuOsherSampledOp_const`.
- **Scalar splitting and linear WENO5 accuracy**: `fluxSplitPos`, `fluxSplitNeg`,
  `monotone_fluxSplitPos`, `antitone_fluxSplitNeg`, `weno5LinearFluxPos`, `weno5LinearFluxNeg`,
  `weno5LinearSplitFlux`, `shuOsherSpatialOp_weno5LinearFluxPos_polynomial`,
  `abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le`,
  `exists_weno5LinearFluxPos_truncation_bound_Icc`.
- **Nonlinear Jiang–Shu WENO5 accuracy**: `weno5FluxPos`, `weno5FluxNeg`, `weno5SplitFlux`,
  `weno5FluxPos_const`, `weno5FluxPos_affine`, `weno5FluxPos_step_ne_linear`,
  `abs_weno5PowerWeight_sub_linear_le`, `abs_weno5FluxPos_sub_linear_le`,
  `exists_weno5FluxPos_truncation_bound_Icc`, `exists_weno5FluxNeg_truncation_bound_Icc`,
  `exists_weno5SplitFlux_truncation_bound_Icc`.
- **Donat–Marquina characteristic flux splitting & system WENO5**: `CharEigenframe`,
  `IsBiorthogonalFrame`, `unitCharEigenframe`, `donatMarquinaCharFluxPos`,
  `donatMarquinaCharFluxNeg`, `donatMarquinaInterfaceFlux`, `donatMarquinaInterfaceFlux_const`,
  `donatMarquinaWeno5Flux`, `donatMarquinaWeno5Flux_const`,
  `exists_donatMarquinaWeno5Flux_truncation_bound_Icc`.
-/

public section

open scoped Nat

noncomputable section

namespace Papers.arxiv_2501_17590
section NonlinearWeno5AndDonatMarquina

/-! ### 3. Full Nonlinear Jiang–Shu WENO5 Fluxes and Fifth-Order Accuracy -/

/-- Full nonlinear Jiang–Shu positive-wind WENO5 interface flux ($k = 3, r = 5$) on `w : Fin 6 → ℝ`
using `NumericalAnalysis.weno5ReconPos`. -/
def weno5FluxPos (ε : ℝ) (w : Fin 6 → ℝ) : ℝ :=
  NumericalAnalysis.weno5ReconPos ε (fun j : Fin 5 ↦ w ⟨j.1, by omega⟩)

/-- Full nonlinear Jiang–Shu negative-wind WENO5 interface flux ($k = 3, r = 5$) on `w : Fin 6 → ℝ`
using `NumericalAnalysis.weno5ReconNeg`. -/
def weno5FluxNeg (ε : ℝ) (w : Fin 6 → ℝ) : ℝ :=
  NumericalAnalysis.weno5ReconNeg ε (fun j : Fin 5 ↦ w ⟨j.1 + 1, by omega⟩)

/-- Full nonlinear flux-split Jiang–Shu WENO5 numerical flux combining `f⁺` and `f⁻`
reconstructions. -/
def weno5SplitFlux (ε α : ℝ) (f : ℝ → ℝ) (u : Fin 6 → ℝ) : ℝ :=
  weno5FluxPos ε (fun s ↦ fluxSplitPos α f (u s)) +
    weno5FluxNeg ε (fun s ↦ fluxSplitNeg α f (u s))

theorem weno5FluxPos_def (ε : ℝ) (w : Fin 6 → ℝ) :
    weno5FluxPos ε w = NumericalAnalysis.weno5ReconPos ε (fun j : Fin 5 ↦ w ⟨j.1, by omega⟩) := by
  unfold weno5FluxPos; rfl

theorem weno5FluxNeg_def (ε : ℝ) (w : Fin 6 → ℝ) :
    weno5FluxNeg ε w =
      NumericalAnalysis.weno5ReconNeg ε (fun j : Fin 5 ↦ w ⟨j.1 + 1, by omega⟩) := by
  unfold weno5FluxNeg; rfl

theorem weno5SplitFlux_def (ε α : ℝ) (f : ℝ → ℝ) (u : Fin 6 → ℝ) :
    weno5SplitFlux ε α f u = weno5FluxPos ε (fun s ↦ fluxSplitPos α f (u s)) +
      weno5FluxNeg ε (fun s ↦ fluxSplitNeg α f (u s)) := by
  unfold weno5SplitFlux; rfl

/-- Mirror symmetry between `weno5FluxNeg` and `weno5FluxPos` under `Fin.rev`. -/
theorem weno5FluxNeg_eq_pos_rev (ε : ℝ) (w : Fin 6 → ℝ) :
    weno5FluxNeg ε w = weno5FluxPos ε (fun s ↦ w s.rev) := by
  rw [weno5FluxNeg_def, weno5FluxPos_def, NumericalAnalysis.weno5ReconNeg_def]
  congr 1; ext j; fin_cases j <;> rfl

/-- Constant consistency of `weno5FluxPos` for `0 < ε`. -/
@[simp] theorem weno5FluxPos_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5FluxPos ε (fun _ ↦ c) = c :=
  NumericalAnalysis.weno5ReconPos_const hε c

/-- Constant consistency of `weno5FluxNeg` for `0 < ε`. -/
@[simp] theorem weno5FluxNeg_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    weno5FluxNeg ε (fun _ ↦ c) = c :=
  NumericalAnalysis.weno5ReconNeg_const hε c

/-- Constant flux consistency of `weno5SplitFlux` for `0 < ε`: $\hat{f}(c, \dots, c) = f(c)$. -/
@[simp] theorem weno5SplitFlux_const {ε : ℝ} (hε : 0 < ε) (α : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    weno5SplitFlux ε α f (fun _ ↦ c) = f c := by
  rw [weno5SplitFlux_def, weno5FluxPos_const hε, weno5FluxNeg_const hε,
    fluxSplitPos_add_fluxSplitNeg]

/-- Affine exactness of `weno5FluxPos` for `0 < ε` on `s ↦ a + (s - 2) * b`. -/
theorem weno5FluxPos_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    weno5FluxPos ε ![a - 2 * b, a - b, a, a + b, a + 2 * b, a + 3 * b] = a + b / 2 := by
  rw [weno5FluxPos_def]
  have hvec : (fun j : Fin 5 ↦
      (![a - 2 * b, a - b, a, a + b, a + 2 * b, a + 3 * b] : Fin 6 → ℝ) ⟨j.1, by omega⟩) =
      ![a - 2 * b, a - b, a, a + b, a + 2 * b] := by
    ext j; fin_cases j <;> rfl
  rw [hvec, NumericalAnalysis.weno5ReconPos_affine hε a b]

/-- Genuine nonlinearity witness: across the unit step `![0, 0, 0, 1, 1, 1]` at `ε = 1 / 1000`,
`weno5FluxPos` differs from `weno5LinearFluxPos`. -/
theorem weno5FluxPos_step_ne_linear :
    weno5FluxPos (1 / 1000) ![0, 0, 0, 1, 1, 1] ≠
      weno5LinearFluxPos ![0, 0, 0, 1, 1, 1] := by
  have h1 : weno5FluxPos (1 / 1000) ![0, 0, 0, 1, 1, 1] =
      NumericalAnalysis.weno5ReconPos (1 / 1000) ![0, 0, 0, 1, 1] := by
    rw [weno5FluxPos_def]; congr 1; ext j; fin_cases j <;> rfl
  have h2 : weno5LinearFluxPos ![0, 0, 0, 1, 1, 1] =
      NumericalAnalysis.weno5LinearFlux ![0, 0, 0, 1, 1] := by
    rw [weno5LinearFluxPos_def, NumericalAnalysis.weno5LinearFlux_def]; norm_num
  rw [h1, h2]
  exact NumericalAnalysis.weno5ReconPos_step_ne_linear

/-- Elementary perturbation bound for Jiang–Shu weights: for any `0 < ε` and nonnegative indicators
`β : Fin 3 → ℝ`, `|ω_k - d_k| ≤ (4 / ε) * max_l |β_l - β_0|`. -/
theorem abs_weno5PowerWeight_sub_linear_le {ε : ℝ} (hε : 0 < ε) {β : Fin 3 → ℝ}
    (hβ : ∀ l, 0 ≤ β l) {M : ℝ} (hdiff : ∀ l : Fin 3, |β l - β 0| ≤ M) (k : Fin 3) :
    |NumericalAnalysis.weno5PowerWeight ε 2 β k - NumericalAnalysis.weno5LinearWeight k| ≤
      (4 / ε) * M := by
  let α := NumericalAnalysis.weno5PowerAlpha ε 2 β
  let d := NumericalAnalysis.weno5LinearWeight
  have hα_pos : ∀ l, 0 < α l := fun l ↦ NumericalAnalysis.weno5PowerAlpha_pos hε hβ l
  have hS_pos : 0 < ∑ l : Fin 3, α l := NumericalAnalysis.sum_weno5PowerAlpha_pos hε hβ
  have hd_nn : ∀ l, 0 ≤ d l := fun l ↦ (NumericalAnalysis.weno5LinearWeight_pos l).le
  have hsum_d : ∑ l : Fin 3, d l = 1 := NumericalAnalysis.sum_weno5LinearWeight_eq_one
  have hsub_eq : NumericalAnalysis.weno5PowerWeight ε 2 β k - d k =
      (∑ l : Fin 3, (d l * α k - d k * α l)) / ∑ l : Fin 3, α l := by
    rw [NumericalAnalysis.weno5PowerWeight_def, div_sub' hS_pos.ne']
    congr 1
    calc NumericalAnalysis.weno5PowerAlpha ε 2 β k - (∑ l : Fin 3, α l) * d k
        = (∑ l : Fin 3, d l) * α k - (∑ l : Fin 3, α l) * d k := by
          rw [hsum_d, one_mul]
      _ = ∑ l : Fin 3, (d l * α k - d k * α l) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hdiff 0)
  have hpair : ∀ l : Fin 3, |d l * α k - d k * α l| ≤ (2 * M / ε) * (d l * α k + d k * α l) := by
    intro l
    set a := ε + β k
    set b := ε + β l
    have ha : ε ≤ a := le_add_of_nonneg_right (hβ k)
    have hb : ε ≤ b := le_add_of_nonneg_right (hβ l)
    have ha_pos : 0 < a := lt_of_lt_of_le hε ha
    have hb_pos : 0 < b := lt_of_lt_of_le hε hb
    have hdiff_kl : |b - a| ≤ 2 * M := by
      have h1 : |β l - β k| ≤ |β l - β 0| + |β k - β 0| := by
        rw [abs_sub_comm (β k) (β 0)]
        exact abs_sub_le (β l) (β 0) (β k)
      have hba : b - a = β l - β k := by dsimp only [a, b]; ring
      rw [hba]; linarith [hdiff l, hdiff k]
    have hsum_ab : a + b ≤ (a ^ 2 + b ^ 2) / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    have hinv_diff : |a⁻¹ ^ 2 - b⁻¹ ^ 2| ≤ (2 * M / ε) * (a⁻¹ ^ 2 + b⁻¹ ^ 2) := by
      have hid : a⁻¹ ^ 2 - b⁻¹ ^ 2 = (b - a) * (a + b) / (a ^ 2 * b ^ 2) := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      have hid2 : a⁻¹ ^ 2 + b⁻¹ ^ 2 = (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hid, hid2, abs_div, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2),
        abs_of_pos (by positivity : 0 < a + b)]
      have hnum : |b - a| * (a + b) ≤ (2 * M / ε) * (a ^ 2 + b ^ 2) := by
        calc |b - a| * (a + b) ≤ (2 * M) * ((a ^ 2 + b ^ 2) / ε) :=
              mul_le_mul hdiff_kl hsum_ab (by positivity) (by positivity)
          _ = (2 * M / ε) * (a ^ 2 + b ^ 2) := by ring
      simpa only [div_mul_div_comm, mul_div_assoc] using
        div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ a ^ 2 * b ^ 2)
    have heq_sub : d l * α k - d k * α l = d k * d l * (a⁻¹ ^ 2 - b⁻¹ ^ 2) := by
      simp only [α, d, NumericalAnalysis.weno5PowerAlpha_def, a, b, div_eq_mul_inv, inv_pow]; ring
    have heq_add : d l * α k + d k * α l = d k * d l * (a⁻¹ ^ 2 + b⁻¹ ^ 2) := by
      simp only [α, d, NumericalAnalysis.weno5PowerAlpha_def, a, b, div_eq_mul_inv, inv_pow]; ring
    rw [heq_sub, heq_add, abs_mul, abs_of_nonneg (mul_nonneg (hd_nn k) (hd_nn l))]
    linarith [mul_le_mul_of_nonneg_left hinv_diff (mul_nonneg (hd_nn k) (hd_nn l))]
  have hsum_le : |∑ l : Fin 3, (d l * α k - d k * α l)| ≤ (4 * M / ε) * ∑ l : Fin 3, α l := by
    calc |∑ l : Fin 3, (d l * α k - d k * α l)|
        ≤ ∑ l : Fin 3, |d l * α k - d k * α l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin 3, (2 * M / ε) * (d l * α k + d k * α l) :=
          Finset.sum_le_sum fun l _ ↦ hpair l
      _ = (2 * M / ε) * (α k + d k * ∑ l : Fin 3, α l) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_d, one_mul,
            ← Finset.mul_sum]
      _ ≤ (2 * M / ε) * (2 * ∑ l : Fin 3, α l) := by
          have hαk_le : α k ≤ ∑ l : Fin 3, α l :=
            Finset.single_le_sum (fun l _ ↦ (hα_pos l).le) (Finset.mem_univ k)
          have hdk_le : d k ≤ 1 := by
            fin_cases k <;> norm_num [d, NumericalAnalysis.weno5LinearWeight]
          have hmul : d k * ∑ l : Fin 3, α l ≤ 1 * ∑ l : Fin 3, α l :=
            mul_le_mul_of_nonneg_right hdk_le hS_pos.le
          gcongr; linarith
      _ = (4 * M / ε) * ∑ l : Fin 3, α l := by ring
  rw [hsub_eq, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
  exact hsum_le.trans_eq (by ring)

private def taylorPoly2 (g : ℝ → ℝ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 3,
    Polynomial.C (iteratedDeriv k g x₀ / (k ! : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ k

private lemma taylorPoly2_eval (g : ℝ → ℝ) (x₀ x : ℝ) :
    (taylorPoly2 g x₀).eval x =
      g x₀ + iteratedDeriv 1 g x₀ * (x - x₀) + (iteratedDeriv 2 g x₀ / 2) * (x - x₀) ^ 2 := by
  simp only [taylorPoly2, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero, Nat.factorial, iteratedDeriv_zero]
  push_cast; ring

private lemma abs_sub_taylorPoly2_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {x₀ x M : ℝ}
    (hM : ∀ y ∈ Set.uIcc x₀ x, |iteratedDeriv 3 g y| ≤ M) :
    |g x - (taylorPoly2 g x₀).eval x| ≤ M * |x - x₀| ^ 3 / 6 := by
  by_cases hx : x₀ = x
  · subst hx; rw [taylorPoly2_eval]; simp
  · have htw : taylorWithinEval g 2 (Set.uIcc x₀ x) x₀ x = (taylorPoly2 g x₀).eval x := by
      rw [taylor_within_apply, taylorPoly2_eval]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add]
      have hid : ∀ k ≤ 2, iteratedDerivWithin k g (Set.uIcc x₀ x) x₀ = iteratedDeriv k g x₀ :=
        fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
          (hg.contDiffAt.of_le (by exact_mod_cast (hk.trans (by decide : 2 ≤ 3))))
          Set.left_mem_uIcc
      rw [hid 0 (by decide), hid 1 (by decide), hid 2 (by decide), iteratedDeriv_zero]
      simp only [smul_eq_mul]; push_cast; ring
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hg.contDiffOn
    rw [htw] at hlag
    rw [hlag, show (2 + 1)! = 6 by decide, Nat.cast_ofNat, abs_div, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ (Set.uIoo_subset_uIcc_self hξ)) (by positivity))
      (by norm_num)

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, h⟩ => absurd h (by omega)

private lemma weno5JSBeta_quadratic_eq (a b c x₀ h : ℝ) (k : Fin 3) :
    NumericalAnalysis.weno5JSBeta k
        (NumericalAnalysis.weno5Stencil (fun y ↦ a + b * (y - x₀) + c * (y - x₀) ^ 2) x₀ h) =
      (13 / 3) * c ^ 2 * h ^ 4 + b ^ 2 * h ^ 2 := by
  revert k
  refine fin3_forall ?_ ?_ ?_
  · simp only [NumericalAnalysis.weno5JSBeta_zero, NumericalAnalysis.weno5Stencil_zero,
      NumericalAnalysis.weno5Stencil_one, NumericalAnalysis.weno5Stencil_two]; ring
  · simp only [NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three]; ring
  · simp only [NumericalAnalysis.weno5JSBeta_two, NumericalAnalysis.weno5Stencil_two,
      NumericalAnalysis.weno5Stencil_three, NumericalAnalysis.weno5Stencil_four]; ring

private lemma abs_sq_sub_sq_bound {A B D E : ℝ} (hA : |A| ≤ D) (hB : |B - A| ≤ E) :
    |B ^ 2 - A ^ 2| ≤ E * (2 * D + E) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hA
  have hE : 0 ≤ E := (abs_nonneg _).trans hB
  have hsum : |B + A| ≤ 2 * D + E := by
    calc |B + A| = |(B - A) + 2 * A| := by ring_nf
      _ ≤ |B - A| + |2 * A| := abs_add_le _ _
      _ ≤ E + 2 * D := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      _ = 2 * D + E := by ring
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul hsum hB (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_stencil_error_uniform {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {x h M₃ : ℝ}
    (h3 : ∀ y ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|), |iteratedDeriv 3 g y| ≤ M₃) :
    let q : Fin 5 → ℝ := fun j ↦ (taylorPoly2 g x).eval (x + ((j : ℝ) - 2) * h)
    ∀ j : Fin 5,
      |NumericalAnalysis.weno5Stencil g x h j - q j| ≤ (4 / 3) * M₃ * |h| ^ 3 := by
  have hM3 : 0 ≤ M₃ :=
    (abs_nonneg _).trans (h3 x ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩)
  intro q j
  have hj_dist : |((j : ℝ) - 2) * h| ≤ 2 * |h| := by
    have hj_le : |(j : ℝ) - 2| ≤ 2 := by fin_cases j <;> norm_num
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hj_le (abs_nonneg h)
  have hsub : Set.uIcc x (x + ((j : ℝ) - 2) * h) ⊆ Set.Icc (x - 2 * |h|) (x + 2 * |h|) := by
    intro y hy; rw [Set.mem_uIcc] at hy; rw [Set.mem_Icc]; have hd := abs_le.mp hj_dist
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> constructor <;> linarith
  have hb := abs_sub_taylorPoly2_le hg fun y hy ↦ h3 y (hsub hy)
  have hvj : NumericalAnalysis.weno5Stencil g x h j = g (x + ((j : ℝ) - 2) * h) := by
    fin_cases j <;> simp <;> ring_nf
  have hpow : |((j : ℝ) - 2) * h| ^ 3 ≤ 8 * |h| ^ 3 := by
    calc |((j : ℝ) - 2) * h| ^ 3 ≤ (2 * |h|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hj_dist 3
      _ = 8 * |h| ^ 3 := by ring
  have hdiv : M₃ * |((j : ℝ) - 2) * h| ^ 3 / 6 ≤ (4 / 3) * M₃ * |h| ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hpow hM3; linarith
  rw [hvj]; dsimp only [q] at hb ⊢; rw [add_sub_cancel_left] at hb; exact hb.trans hdiv

/-- Smoothness-indicator agreement bound on `C^3` functions: all three Jiang–Shu indicators on
`weno5Stencil g x h` agree to `O(h^4)` for `|h| ≤ 1`. -/
theorem abs_weno5JSBeta_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {x h M₁ M₂ M₃ : ℝ}
    (h1 : |iteratedDeriv 1 g x| ≤ M₁) (h2 : |iteratedDeriv 2 g x| ≤ M₂)
    (h3 : ∀ y ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|), |iteratedDeriv 3 g y| ≤ M₃)
    (hh1 : |h| ≤ 1) :
    ∀ k : Fin 3,
      |NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil g x h) -
          NumericalAnalysis.weno5JSBeta 0 (NumericalAnalysis.weno5Stencil g x h)| ≤
        2 * ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
          (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃))) * |h| ^ 4 := by
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans h1
  have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans h2
  have hM3 : 0 ≤ M₃ :=
    (abs_nonneg _).trans (h3 x ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩)
  let p := taylorPoly2 g x
  let q : Fin 5 → ℝ := fun j ↦ p.eval (x + ((j : ℝ) - 2) * h)
  let v := NumericalAnalysis.weno5Stencil g x h
  have hq_eq : q = NumericalAnalysis.weno5Stencil (fun y ↦ g x + iteratedDeriv 1 g x * (y - x) +
      (iteratedDeriv 2 g x / 2) * (y - x) ^ 2) x h := by
    ext j; fin_cases j <;> simp [q, p, taylorPoly2_eval] <;> ring_nf
  have hbeta_q : ∀ l : Fin 3,
      NumericalAnalysis.weno5JSBeta l q =
        (13 / 3) * (iteratedDeriv 2 g x / 2) ^ 2 * h ^ 4 +
        (iteratedDeriv 1 g x) ^ 2 * h ^ 2 := fun l ↦ by
    rw [hq_eq]; exact weno5JSBeta_quadratic_eq _ _ _ x h l
  have herr := abs_stencil_error_uniform hg h3
  dsimp only at herr
  have hpow54 : |h| ^ 5 ≤ |h| ^ 4 := by
    have h4 : 0 ≤ |h| ^ 4 := by positivity
    calc |h| ^ 5 = |h| ^ 4 * |h| := by ring
      _ ≤ |h| ^ 4 * 1 := mul_le_mul_of_nonneg_left hh1 h4
      _ = |h| ^ 4 := mul_one _
  have hpow64 : |h| ^ 6 ≤ |h| ^ 4 := by
    have h4 : 0 ≤ |h| ^ 4 := by positivity
    have h2_le : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
    calc |h| ^ 6 = |h| ^ 4 * |h| ^ 2 := by ring
      _ ≤ |h| ^ 4 * 1 := mul_le_mul_of_nonneg_left h2_le h4
      _ = |h| ^ 4 := mul_one _
  have hE_nonneg : 0 ≤ (4 / 3 : ℝ) * M₃ * |h| ^ 3 := by positivity
  have h2diff_sq : ∀ a b c : Fin 5,
      (q a - 2 * q b + q c = iteratedDeriv 2 g x * h ^ 2) →
      |(v a - 2 * v b + v c) ^ 2 - (q a - 2 * q b + q c) ^ 2| ≤
        ((16 / 3 : ℝ) * M₃ * (2 * M₂ + (16 / 3) * M₃)) * |h| ^ 4 := by
    intro a b c hqa
    have hq_bd : |q a - 2 * q b + q c| ≤ M₂ * |h| ^ 2 := by
      rw [hqa, abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)).trans_eq (by rw [sq_abs])
    have hd_bd : |(v a - 2 * v b + v c) - (q a - 2 * q b + q c)| ≤
        (16 / 3 : ℝ) * M₃ * |h| ^ 3 := by
      calc |(v a - 2 * v b + v c) - (q a - 2 * q b + q c)|
          = |(v a - q a) - 2 * (v b - q b) + (v c - q c)| := by ring_nf
        _ ≤ |(v a - q a) - 2 * (v b - q b)| + |v c - q c| := abs_add_le _ _
        _ ≤ (|v a - q a| + |2 * (v b - q b)|) + |v c - q c| := by gcongr; exact abs_sub _ _
        _ = |v a - q a| + 2 * |v b - q b| + |v c - q c| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 4 * ((4 / 3 : ℝ) * M₃ * |h| ^ 3) := by linarith [herr a, herr b, herr c]
        _ = (16 / 3 : ℝ) * M₃ * |h| ^ 3 := by ring
    have hsq := abs_sq_sub_sq_bound hq_bd hd_bd
    calc |(v a - 2 * v b + v c) ^ 2 - (q a - 2 * q b + q c) ^ 2|
        ≤ (16 / 3 : ℝ) * M₃ * |h| ^ 3 * (2 * (M₂ * |h| ^ 2) + (16 / 3) * M₃ * |h| ^ 3) := hsq
      _ = (32 / 3 : ℝ) * M₃ * M₂ * |h| ^ 5 + (256 / 9 : ℝ) * M₃ ^ 2 * |h| ^ 6 := by ring
      _ ≤ (32 / 3 : ℝ) * M₃ * M₂ * |h| ^ 4 + (256 / 9 : ℝ) * M₃ ^ 2 * |h| ^ 4 := by
          gcongr
      _ = ((16 / 3 : ℝ) * M₃ * (2 * M₂ + (16 / 3) * M₃)) * |h| ^ 4 := by ring
  have h1diff_sq : ∀ (V Q : ℝ),
      |Q| ≤ 2 * M₁ * |h| → |V - Q| ≤ (32 / 3 : ℝ) * M₃ * |h| ^ 3 →
      |V ^ 2 - Q ^ 2| ≤ ((32 / 3 : ℝ) * M₃ * (4 * M₁ + (32 / 3) * M₃)) * |h| ^ 4 := by
    intro V Q hQ hVQ
    have hsq := abs_sq_sub_sq_bound hQ hVQ
    calc |V ^ 2 - Q ^ 2|
        ≤ (32 / 3 : ℝ) * M₃ * |h| ^ 3 * (2 * (2 * M₁ * |h|) + (32 / 3) * M₃ * |h| ^ 3) := hsq
      _ = (128 / 3 : ℝ) * M₃ * M₁ * |h| ^ 4 + (1024 / 9 : ℝ) * M₃ ^ 2 * |h| ^ 6 := by ring
      _ ≤ (128 / 3 : ℝ) * M₃ * M₁ * |h| ^ 4 + (1024 / 9 : ℝ) * M₃ ^ 2 * |h| ^ 4 := by
          gcongr
      _ = ((32 / 3 : ℝ) * M₃ * (4 * M₁ + (32 / 3) * M₃)) * |h| ^ 4 := by ring
  have hsingle : ∀ l : Fin 3,
      |NumericalAnalysis.weno5JSBeta l v - NumericalAnalysis.weno5JSBeta l q| ≤
        ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
          (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃))) * |h| ^ 4 := by
    refine fin3_forall ?_ ?_ ?_
    · have hq2 : q 0 - 2 * q 1 + q 2 = iteratedDeriv 2 g x * h ^ 2 := by
        rw [hq_eq]; simp; ring
      have hq1 : q 0 - 4 * q 1 + 3 * q 2 = 2 * iteratedDeriv 1 g x * h := by
        rw [hq_eq]; simp; ring
      have hQ1 : |q 0 - 4 * q 1 + 3 * q 2| ≤ 2 * M₁ * |h| := by
        rw [hq1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      have hVQ1 : |(v 0 - 4 * v 1 + 3 * v 2) - (q 0 - 4 * q 1 + 3 * q 2)| ≤
          (32 / 3 : ℝ) * M₃ * |h| ^ 3 := by
        calc |(v 0 - 4 * v 1 + 3 * v 2) - (q 0 - 4 * q 1 + 3 * q 2)|
            = |(v 0 - q 0) - 4 * (v 1 - q 1) + 3 * (v 2 - q 2)| := by ring_nf
          _ ≤ |(v 0 - q 0) - 4 * (v 1 - q 1)| + |3 * (v 2 - q 2)| := abs_add_le _ _
          _ ≤ (|v 0 - q 0| + |4 * (v 1 - q 1)|) + |3 * (v 2 - q 2)| := by gcongr; exact abs_sub _ _
          _ = |v 0 - q 0| + 4 * |v 1 - q 1| + 3 * |v 2 - q 2| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ ≤ 8 * ((4 / 3 : ℝ) * M₃ * |h| ^ 3) := by linarith [herr 0, herr 1, herr 2]
          _ = (32 / 3 : ℝ) * M₃ * |h| ^ 3 := by ring
      have hb2 := h2diff_sq 0 1 2 hq2
      have hb1 := h1diff_sq _ _ hQ1 hVQ1
      simp only [NumericalAnalysis.weno5JSBeta_zero]
      calc |(13 / 12 * (v 0 - 2 * v 1 + v 2) ^ 2 + 1 / 4 * (v 0 - 4 * v 1 + 3 * v 2) ^ 2) -
              (13 / 12 * (q 0 - 2 * q 1 + q 2) ^ 2 + 1 / 4 * (q 0 - 4 * q 1 + 3 * q 2) ^ 2)|
          = |(13 / 12) * ((v 0 - 2 * v 1 + v 2) ^ 2 - (q 0 - 2 * q 1 + q 2) ^ 2) +
              (1 / 4) * ((v 0 - 4 * v 1 + 3 * v 2) ^ 2 - (q 0 - 4 * q 1 + 3 * q 2) ^ 2)| := by
              ring_nf
        _ ≤ (13 / 12 : ℝ) * |(v 0 - 2 * v 1 + v 2) ^ 2 - (q 0 - 2 * q 1 + q 2) ^ 2| +
              (1 / 4 : ℝ) * |(v 0 - 4 * v 1 + 3 * v 2) ^ 2 - (q 0 - 4 * q 1 + 3 * q 2) ^ 2| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 12),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ _ := by linarith
    · have hq2 : q 1 - 2 * q 2 + q 3 = iteratedDeriv 2 g x * h ^ 2 := by
        rw [hq_eq]; simp; ring
      have hq1 : q 3 - q 1 = 2 * iteratedDeriv 1 g x * h := by
        rw [hq_eq]; simp; ring
      have hQ1 : |q 3 - q 1| ≤ 2 * M₁ * |h| := by
        rw [hq1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      have hVQ1 : |(v 3 - v 1) - (q 3 - q 1)| ≤ (32 / 3 : ℝ) * M₃ * |h| ^ 3 := by
        calc |(v 3 - v 1) - (q 3 - q 1)| = |(v 3 - q 3) - (v 1 - q 1)| := by ring_nf
          _ ≤ |v 3 - q 3| + |v 1 - q 1| := abs_sub _ _
          _ ≤ 2 * ((4 / 3 : ℝ) * M₃ * |h| ^ 3) := by linarith [herr 3, herr 1]
          _ = (8 / 3 : ℝ) * (M₃ * |h| ^ 3) := by ring
          _ ≤ (32 / 3 : ℝ) * (M₃ * |h| ^ 3) :=
              mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hM3 (by positivity))
          _ = (32 / 3 : ℝ) * M₃ * |h| ^ 3 := by ring
      have hb2 := h2diff_sq 1 2 3 hq2
      have hb1 := h1diff_sq _ _ hQ1 hVQ1
      simp only [NumericalAnalysis.weno5JSBeta_one]
      calc |(13 / 12 * (v 1 - 2 * v 2 + v 3) ^ 2 + 1 / 4 * (v 3 - v 1) ^ 2) -
              (13 / 12 * (q 1 - 2 * q 2 + q 3) ^ 2 + 1 / 4 * (q 3 - q 1) ^ 2)|
          = |(13 / 12) * ((v 1 - 2 * v 2 + v 3) ^ 2 - (q 1 - 2 * q 2 + q 3) ^ 2) +
              (1 / 4) * ((v 3 - v 1) ^ 2 - (q 3 - q 1) ^ 2)| := by ring_nf
        _ ≤ (13 / 12 : ℝ) * |(v 1 - 2 * v 2 + v 3) ^ 2 - (q 1 - 2 * q 2 + q 3) ^ 2| +
              (1 / 4 : ℝ) * |(v 3 - v 1) ^ 2 - (q 3 - q 1) ^ 2| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 12),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ _ := by linarith
    · have hq2 : q 2 - 2 * q 3 + q 4 = iteratedDeriv 2 g x * h ^ 2 := by
        rw [hq_eq]; simp; ring
      have hq1 : 3 * q 2 - 4 * q 3 + q 4 = -2 * iteratedDeriv 1 g x * h := by
        rw [hq_eq]; simp; ring
      have hQ1 : |3 * q 2 - 4 * q 3 + q 4| ≤ 2 * M₁ * |h| := by
        rw [hq1, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      have hVQ1 : |(3 * v 2 - 4 * v 3 + v 4) - (3 * q 2 - 4 * q 3 + q 4)| ≤
          (32 / 3 : ℝ) * M₃ * |h| ^ 3 := by
        calc |(3 * v 2 - 4 * v 3 + v 4) - (3 * q 2 - 4 * q 3 + q 4)|
            = |3 * (v 2 - q 2) - 4 * (v 3 - q 3) + (v 4 - q 4)| := by ring_nf
          _ ≤ |3 * (v 2 - q 2) - 4 * (v 3 - q 3)| + |v 4 - q 4| := abs_add_le _ _
          _ ≤ (|3 * (v 2 - q 2)| + |4 * (v 3 - q 3)|) + |v 4 - q 4| := by gcongr; exact abs_sub _ _
          _ = 3 * |v 2 - q 2| + 4 * |v 3 - q 3| + |v 4 - q 4| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ ≤ 8 * ((4 / 3 : ℝ) * M₃ * |h| ^ 3) := by linarith [herr 2, herr 3, herr 4]
          _ = (32 / 3 : ℝ) * M₃ * |h| ^ 3 := by ring
      have hb2 := h2diff_sq 2 3 4 hq2
      have hb1 := h1diff_sq _ _ hQ1 hVQ1
      simp only [NumericalAnalysis.weno5JSBeta_two]
      calc |(13 / 12 * (v 2 - 2 * v 3 + v 4) ^ 2 + 1 / 4 * (3 * v 2 - 4 * v 3 + v 4) ^ 2) -
              (13 / 12 * (q 2 - 2 * q 3 + q 4) ^ 2 + 1 / 4 * (3 * q 2 - 4 * q 3 + q 4) ^ 2)|
          = |(13 / 12) * ((v 2 - 2 * v 3 + v 4) ^ 2 - (q 2 - 2 * q 3 + q 4) ^ 2) +
              (1 / 4) * ((3 * v 2 - 4 * v 3 + v 4) ^ 2 - (3 * q 2 - 4 * q 3 + q 4) ^ 2)| := by
              ring_nf
        _ ≤ (13 / 12 : ℝ) * |(v 2 - 2 * v 3 + v 4) ^ 2 - (q 2 - 2 * q 3 + q 4) ^ 2| +
              (1 / 4 : ℝ) * |(3 * v 2 - 4 * v 3 + v 4) ^ 2 - (3 * q 2 - 4 * q 3 + q 4) ^ 2| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 12),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ _ := by linarith
  intro k
  calc |NumericalAnalysis.weno5JSBeta k v - NumericalAnalysis.weno5JSBeta 0 v|
      = |(NumericalAnalysis.weno5JSBeta k v - NumericalAnalysis.weno5JSBeta k q) -
          (NumericalAnalysis.weno5JSBeta 0 v - NumericalAnalysis.weno5JSBeta 0 q)| := by
          rw [hbeta_q k, hbeta_q 0]; ring_nf
    _ ≤ |NumericalAnalysis.weno5JSBeta k v - NumericalAnalysis.weno5JSBeta k q| +
          |NumericalAnalysis.weno5JSBeta 0 v - NumericalAnalysis.weno5JSBeta 0 q| := abs_sub _ _
    _ ≤ ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
          (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃))) * |h| ^ 4 +
        ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
          (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃))) * |h| ^ 4 :=
        add_le_add (hsingle k) (hsingle 0)
    _ = 2 * ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
          (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃))) * |h| ^ 4 := by ring

/-- Quantitative deviation bound between nonlinear `weno5ReconPos` and `weno5LinearFlux` on `C^3`
functions (`O(h^7)` for `|h| ≤ 1`). -/
theorem abs_weno5ReconPos_sub_linear_le {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    {x h M₁ M₂ M₃ : ℝ} (h1 : |iteratedDeriv 1 g x| ≤ M₁) (h2 : |iteratedDeriv 2 g x| ≤ M₂)
    (h3 : ∀ y ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|), |iteratedDeriv 3 g y| ≤ M₃)
    (hh1 : |h| ≤ 1) :
    |NumericalAnalysis.weno5ReconPos ε (NumericalAnalysis.weno5Stencil g x h) -
        NumericalAnalysis.weno5LinearFlux (NumericalAnalysis.weno5Stencil g x h)| ≤
      (256 / (9 * ε)) * M₃ *
        (2 * ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
          (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃)))) * |h| ^ 7 := by
  have hM3 : 0 ≤ M₃ :=
    (abs_nonneg _).trans (h3 x ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩)
  let p := taylorPoly2 g x
  let q : Fin 5 → ℝ := fun j ↦ p.eval (x + ((j : ℝ) - 2) * h)
  let v := NumericalAnalysis.weno5Stencil g x h
  have hq_eq : q = NumericalAnalysis.weno5Stencil (fun y ↦ g x + iteratedDeriv 1 g x * (y - x) +
      (iteratedDeriv 2 g x / 2) * (y - x) ^ 2) x h := by
    ext j; fin_cases j <;> simp [q, p, taylorPoly2_eval] <;> ring_nf
  have herr := abs_stencil_error_uniform hg h3
  dsimp only at herr
  have hd0 : |(1 / 3 : ℝ) * v 0 - v 1 + v 2 - (1 / 3) * v 3| ≤ (32 / 9 : ℝ) * M₃ * |h| ^ 3 := by
    have hq0 : (1 / 3 : ℝ) * q 0 - q 1 + q 2 - (1 / 3) * q 3 = 0 := by
      rw [hq_eq]; simp; ring
    calc |(1 / 3 : ℝ) * v 0 - v 1 + v 2 - (1 / 3) * v 3|
        = |(1 / 3 : ℝ) * (v 0 - q 0) - (v 1 - q 1) + (v 2 - q 2) - (1 / 3) * (v 3 - q 3)| := by
          rw [← sub_zero ((1 / 3 : ℝ) * v 0 - v 1 + v 2 - (1 / 3) * v 3), ← hq0]; ring_nf
      _ ≤ |(1 / 3 : ℝ) * (v 0 - q 0) - (v 1 - q 1) + (v 2 - q 2)| + |(1 / 3 : ℝ) * (v 3 - q 3)| :=
          abs_sub _ _
      _ ≤ (|(1 / 3 : ℝ) * (v 0 - q 0) - (v 1 - q 1)| + |v 2 - q 2|) +
            |(1 / 3 : ℝ) * (v 3 - q 3)| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|(1 / 3 : ℝ) * (v 0 - q 0)| + |v 1 - q 1|) + |v 2 - q 2|) +
            |(1 / 3 : ℝ) * (v 3 - q 3)| := by gcongr; exact abs_sub _ _
      _ = (1 / 3 : ℝ) * |v 0 - q 0| + |v 1 - q 1| + |v 2 - q 2| + (1 / 3 : ℝ) * |v 3 - q 3| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      _ ≤ (8 / 3 : ℝ) * ((4 / 3 : ℝ) * M₃ * |h| ^ 3) := by
          linarith [herr 0, herr 1, herr 2, herr 3]
      _ = (32 / 9 : ℝ) * M₃ * |h| ^ 3 := by ring
  have hd2 : |(1 / 6 : ℝ) * v 1 - (1 / 2) * v 2 + (1 / 2) * v 3 - (1 / 6) * v 4| ≤
      (32 / 9 : ℝ) * M₃ * |h| ^ 3 := by
    have hq2 : (1 / 6 : ℝ) * q 1 - (1 / 2) * q 2 + (1 / 2) * q 3 - (1 / 6) * q 4 = 0 := by
      rw [hq_eq]; simp; ring
    calc |(1 / 6 : ℝ) * v 1 - (1 / 2) * v 2 + (1 / 2) * v 3 - (1 / 6) * v 4|
        = |(1 / 6 : ℝ) * (v 1 - q 1) - (1 / 2) * (v 2 - q 2) + (1 / 2) * (v 3 - q 3) -
            (1 / 6) * (v 4 - q 4)| := by
          rw [← sub_zero ((1 / 6 : ℝ) * v 1 - (1 / 2) * v 2 + (1 / 2) * v 3 - (1 / 6) * v 4),
            ← hq2]; ring_nf
      _ ≤ |(1 / 6 : ℝ) * (v 1 - q 1) - (1 / 2) * (v 2 - q 2) + (1 / 2) * (v 3 - q 3)| +
            |(1 / 6 : ℝ) * (v 4 - q 4)| := abs_sub _ _
      _ ≤ (|(1 / 6 : ℝ) * (v 1 - q 1) - (1 / 2) * (v 2 - q 2)| + |(1 / 2) * (v 3 - q 3)|) +
            |(1 / 6 : ℝ) * (v 4 - q 4)| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|(1 / 6 : ℝ) * (v 1 - q 1)| + |(1 / 2) * (v 2 - q 2)|) + |(1 / 2) * (v 3 - q 3)|) +
            |(1 / 6 : ℝ) * (v 4 - q 4)| := by gcongr; exact abs_sub _ _
      _ = (1 / 6 : ℝ) * |v 1 - q 1| + (1 / 2 : ℝ) * |v 2 - q 2| +
            (1 / 2 : ℝ) * |v 3 - q 3| + (1 / 6 : ℝ) * |v 4 - q 4| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (4 / 3 : ℝ) * ((4 / 3 : ℝ) * M₃ * |h| ^ 3) := by
          linarith [herr 1, herr 2, herr 3, herr 4]
      _ = (16 / 9 : ℝ) * (M₃ * |h| ^ 3) := by ring
      _ ≤ (32 / 9 : ℝ) * (M₃ * |h| ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hM3 (by positivity))
      _ = (32 / 9 : ℝ) * M₃ * |h| ^ 3 := by ring
  have hbeta := abs_weno5JSBeta_sub_le hg h1 h2 h3 hh1
  set Cβ := 2 * ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
    (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃)))
  have hω0 : |NumericalAnalysis.weno5JSWeight ε v 0 - 1 / 10| ≤ (4 / ε) * (Cβ * |h| ^ 4) := by
    simpa [NumericalAnalysis.weno5JSWeight_def, NumericalAnalysis.weno5LinearWeight] using
      abs_weno5PowerWeight_sub_linear_le hε (fun l ↦ NumericalAnalysis.weno5JSBeta_nonneg l v) hbeta
        0
  have hω2 : |NumericalAnalysis.weno5JSWeight ε v 2 - 3 / 10| ≤ (4 / ε) * (Cβ * |h| ^ 4) := by
    simpa [NumericalAnalysis.weno5JSWeight_def, NumericalAnalysis.weno5LinearWeight] using
      abs_weno5PowerWeight_sub_linear_le hε (fun l ↦ NumericalAnalysis.weno5JSBeta_nonneg l v) hbeta
        2
  have hCβ : 0 ≤ Cβ := by
    have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans h1
    have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans h2
    positivity
  rw [PaperLib.NumericalAnalysis.weno5ReconPos_sub_weno5LinearFlux hε v]
  calc |((NumericalAnalysis.weno5JSWeight ε v 0 - 1 / 10) *
          ((1 / 3) * v 0 - v 1 + v 2 - (1 / 3) * v 3)) +
          ((NumericalAnalysis.weno5JSWeight ε v 2 - 3 / 10) *
            ((1 / 6) * v 1 - (1 / 2) * v 2 + (1 / 2) * v 3 - (1 / 6) * v 4))|
      ≤ |NumericalAnalysis.weno5JSWeight ε v 0 - 1 / 10| *
          |(1 / 3) * v 0 - v 1 + v 2 - (1 / 3) * v 3| +
          |NumericalAnalysis.weno5JSWeight ε v 2 - 3 / 10| *
            |(1 / 6) * v 1 - (1 / 2) * v 2 + (1 / 2) * v 3 - (1 / 6) * v 4| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ ((4 / ε) * (Cβ * |h| ^ 4)) * ((32 / 9) * M₃ * |h| ^ 3) +
          ((4 / ε) * (Cβ * |h| ^ 4)) * ((32 / 9) * M₃ * |h| ^ 3) :=
        add_le_add (mul_le_mul hω0 hd0 (abs_nonneg _) (by positivity))
          (mul_le_mul hω2 hd2 (abs_nonneg _) (by positivity))
    _ = (256 / (9 * ε)) * M₃ * Cβ * |h| ^ 7 := by ring

/-- Uniform compact-interval fifth-order $O(h^5)$ truncation error theorem for **full nonlinear
Jiang–Shu WENO5** `weno5FluxPos ε` on any $g \in C^6(\mathbb{R})$ over $[a, b]$ for $0 < ε$ and
$h \in (0, 1)$. -/
theorem exists_weno5FluxPos_truncation_bound_Icc {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 6 g) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
          (-deriv g x₀)| ≤ C * h ^ 5 := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := exists_weno5LinearFluxPos_truncation_bound_Icc hg a b
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (a - 3) (b + 3)) (hg.continuous_iteratedDeriv 1 (by norm_num)).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (a - 3) (b + 3)) (hg.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  obtain ⟨B₃, hB₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (a - 3) (b + 3)) (hg.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
  let M₁ := max B₁ 0
  let M₂ := max B₂ 0
  let M₃ := max B₃ 0
  have hM1 : 0 ≤ M₁ := le_max_right _ _
  have hM2 : 0 ≤ M₂ := le_max_right _ _
  have hM3 : 0 ≤ M₃ := le_max_right _ _
  let C_nl : ℝ := (256 / (9 * ε)) * M₃ *
    (2 * ((13 / 12 : ℝ) * ((16 / 3) * M₃ * (2 * M₂ + (16 / 3) * M₃)) +
      (1 / 4 : ℝ) * ((32 / 3) * M₃ * (4 * M₁ + (32 / 3) * M₃))))
  have hC_nl : 0 ≤ C_nl := by positivity
  refine ⟨C_lin + 2 * C_nl, by positivity, fun x₀ hx₀ h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ 1 := hh.2.le
  have habs_h : |h| = h := abs_of_pos hh_pos
  have h_diff_bound : ∀ c : ℝ, c ∈ Set.Icc (a - 1) b →
      |weno5FluxPos ε (fun s : Fin 6 ↦ g (c + ((s : ℤ) - 2 : ℝ) * h)) -
        weno5LinearFluxPos (fun s : Fin 6 ↦ g (c + ((s : ℤ) - 2 : ℝ) * h))| ≤ C_nl * h ^ 6 := by
    intro c hc
    have hc1 : |iteratedDeriv 1 g c| ≤ M₁ :=
      (Real.norm_eq_abs _ ▸ hB₁ c ⟨by linarith [hc.1], by linarith [hc.2]⟩).trans
        (le_max_left B₁ 0)
    have hc2 : |iteratedDeriv 2 g c| ≤ M₂ :=
      (Real.norm_eq_abs _ ▸ hB₂ c ⟨by linarith [hc.1], by linarith [hc.2]⟩).trans
        (le_max_left B₂ 0)
    have hc3 : ∀ y ∈ Set.Icc (c - 2 * |h|) (c + 2 * |h|), |iteratedDeriv 3 g y| ≤ M₃ :=
      fun y hy ↦ (Real.norm_eq_abs _ ▸ hB₃ y ⟨by linarith [hc.1, hy.1, habs_h, hh_le],
        by linarith [hc.2, hy.2, habs_h, hh_le]⟩).trans (le_max_left B₃ 0)
    have hrecon := abs_weno5ReconPos_sub_linear_le hε (hg.of_le (by norm_num)) hc1 hc2 hc3
      (by rwa [habs_h])
    have h_eq1 : weno5FluxPos ε (fun s : Fin 6 ↦ g (c + ((s : ℤ) - 2 : ℝ) * h)) =
        NumericalAnalysis.weno5ReconPos ε (NumericalAnalysis.weno5Stencil g c h) := by
      rw [weno5FluxPos_def]; congr 1; ext j; fin_cases j <;> simp <;> ring_nf
    have h_eq2 : weno5LinearFluxPos (fun s : Fin 6 ↦ g (c + ((s : ℤ) - 2 : ℝ) * h)) =
        NumericalAnalysis.weno5LinearFlux (NumericalAnalysis.weno5Stencil g c h) := by
      rw [weno5LinearFluxPos_def, NumericalAnalysis.weno5LinearFlux_def]; norm_num; ring_nf
    rw [habs_h] at hrecon
    rw [h_eq1, h_eq2]
    have hpow76 : h ^ 7 ≤ h ^ 6 := by
      calc h ^ 7 = h ^ 6 * h := by ring
        _ ≤ h ^ 6 * 1 := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ = h ^ 6 := mul_one _
    exact hrecon.trans (mul_le_mul_of_nonneg_left hpow76 hC_nl)
  have hR : |weno5FluxPos ε
        (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h)) -
      weno5LinearFluxPos
        (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h))| ≤
      C_nl * h ^ 6 := by
    have harg : (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h)) =
        fun s : Fin 6 ↦ g (x₀ + ((s : ℤ) - 2 : ℝ) * h) := by
      ext s; congr 1; push_cast; ring
    rw [harg]
    exact h_diff_bound x₀ ⟨by linarith [hx₀.1], hx₀.2⟩
  have hL : |weno5FluxPos ε
        (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h)) -
      weno5LinearFluxPos
        (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h))| ≤
      C_nl * h ^ 6 := by
    have harg : (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h)) =
        fun s : Fin 6 ↦ g ((x₀ - h) + ((s : ℤ) - 2 : ℝ) * h) := by
      ext s; congr 1; push_cast; ring
    rw [harg]
    exact h_diff_bound (x₀ - h) ⟨by linarith [hx₀.1, hh_le], by linarith [hx₀.2, hh_pos]⟩
  have h_op_diff :
      |shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
          shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0| ≤
        2 * C_nl * h ^ 5 := by
    rw [shuOsherSpatialOp_def, shuOsherSpatialOp_def, smul_eq_mul, smul_eq_mul]
    set F_nl_R :=
      weno5FluxPos ε (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h))
    set F_nl_L :=
      weno5FluxPos ε (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h))
    set F_lin_R :=
      weno5LinearFluxPos
        (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h))
    set F_lin_L :=
      weno5LinearFluxPos (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h))
    have hdiv : -(1 / h) * (F_nl_R - F_nl_L) - -(1 / h) * (F_lin_R - F_lin_L) =
        -((F_nl_R - F_lin_R) - (F_nl_L - F_lin_L)) / h := by ring
    rw [hdiv, abs_div, abs_neg, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    calc |(F_nl_R - F_lin_R) - (F_nl_L - F_lin_L)|
        ≤ |F_nl_R - F_lin_R| + |F_nl_L - F_lin_L| := abs_sub _ _
      _ ≤ C_nl * h ^ 6 + C_nl * h ^ 6 := add_le_add hR hL
      _ = 2 * C_nl * h ^ 5 * h := by ring
  calc |shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
          (-deriv g x₀)|
      = |(shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
            shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0) +
          (shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
            (-deriv g x₀))| := by congr 1; ring
    _ ≤ |shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
            shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0| +
          |shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
            (-deriv g x₀)| := abs_add_le _ _
    _ ≤ 2 * C_nl * h ^ 5 + C_lin * h ^ 5 := add_le_add h_op_diff (hlin x₀ hx₀ h hh)
    _ = (C_lin + 2 * C_nl) * h ^ 5 := by ring

/-- Uniform compact-interval fifth-order $O(h^5)$ truncation error theorem for **full nonlinear
Jiang–Shu WENO5** `weno5FluxNeg ε` on any $g \in C^6(\mathbb{R})$ over $[a, b]$ for $0 < ε$ and
$h \in (0, 1)$. -/
theorem exists_weno5FluxNeg_truncation_bound_Icc {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 6 g) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
          (-deriv g x₀)| ≤ C * h ^ 5 := by
  let gNeg : ℝ → ℝ := fun y ↦ g (-y)
  have hgNeg : ContDiff ℝ 6 gNeg := hg.comp contDiff_neg
  obtain ⟨C, hC, hbound⟩ := exists_weno5FluxPos_truncation_bound_Icc hε hgNeg (-b) (-a)
  refine ⟨C, hC, fun x₀ hx₀ h hh ↦ ?_⟩
  have hneg_mem : -x₀ ∈ Set.Icc (-b) (-a) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hdNeg : deriv gNeg (-x₀) = -deriv g x₀ := by
    have hd := ((hg.differentiable (by norm_num) (-(-x₀))).hasDerivAt).comp (-x₀)
      (hasDerivAt_neg (-x₀))
    rw [neg_neg] at hd
    simpa [Function.comp_def, gNeg, mul_neg_one] using hd.deriv
  have h_eq : shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 =
      -shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ gNeg ((-x₀) + (m : ℝ) * h)) 0 := by
    rw [shuOsherSpatialOp_def, shuOsherSpatialOp_def, weno5FluxNeg_eq_pos_rev,
      weno5FluxNeg_eq_pos_rev]
    have hs1 : (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s.rev : ℤ) : ℤ) : ℝ) * h)) =
        fun s : Fin 6 ↦ gNeg ((-x₀) + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h) := by
      ext s; simp only [gNeg]; congr 1
      have hsr : ((s.rev : ℕ) : ℝ) = 5 - ((s : ℕ) : ℝ) := by fin_cases s <;> norm_num
      push_cast; rw [hsr]; ring
    have hs0 : (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s.rev : ℤ) : ℤ) : ℝ) * h)) =
        fun s : Fin 6 ↦ gNeg ((-x₀) + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h) := by
      ext s; simp only [gNeg]; congr 1
      have hsr : ((s.rev : ℕ) : ℝ) = 5 - ((s : ℕ) : ℝ) := by fin_cases s <;> norm_num
      push_cast; rw [hsr]; ring
    rw [hs1, hs0, smul_eq_mul, smul_eq_mul]; ring
  rw [h_eq, show -shuOsherSpatialOp 3 h (weno5FluxPos ε)
      (fun m ↦ gNeg (-x₀ + (m : ℝ) * h)) 0 - (-deriv g x₀) =
    -(shuOsherSpatialOp 3 h (weno5FluxPos ε)
      (fun m ↦ gNeg (-x₀ + (m : ℝ) * h)) 0 - (-deriv gNeg (-x₀))) by
      rw [hdNeg]; ring, abs_neg]
  exact hbound (-x₀) hneg_mem h hh

/-- Uniform compact-interval fifth-order $O(h^5)$ truncation error theorem for the scalar flux-split
nonlinear Jiang–Shu WENO5 scheme `weno5SplitFlux ε α f` on smooth $u, f \in C^6(\mathbb{R})$. -/
theorem exists_weno5SplitFlux_truncation_bound_Icc {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    {f u : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (hu : ContDiff ℝ 6 u) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |shuOsherSpatialOp 3 h (weno5SplitFlux ε α f) (fun m ↦ u (x₀ + (m : ℝ) * h)) 0 -
          (-deriv (fun x ↦ f (u x)) x₀)| ≤ C * h ^ 5 := by
  let gPos : ℝ → ℝ := fun x ↦ fluxSplitPos α f (u x)
  let gNeg : ℝ → ℝ := fun x ↦ fluxSplitNeg α f (u x)
  have hgPos : ContDiff ℝ 6 gPos := by
    simp only [gPos, fluxSplitPos_def]
    exact contDiff_const.mul ((hf.comp hu).add (contDiff_const.mul hu))
  have hgNeg : ContDiff ℝ 6 gNeg := by
    simp only [gNeg, fluxSplitNeg_def]
    exact contDiff_const.mul ((hf.comp hu).sub (contDiff_const.mul hu))
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_weno5FluxPos_truncation_bound_Icc hε hgPos a b
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_weno5FluxNeg_truncation_bound_Icc hε hgNeg a b
  refine ⟨C₁ + C₂, by positivity, fun x₀ hx₀ h hh ↦ ?_⟩
  have hdecomp :
      shuOsherSpatialOp 3 h (weno5SplitFlux ε α f) (fun m ↦ u (x₀ + (m : ℝ) * h)) 0 =
        shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ gPos (x₀ + (m : ℝ) * h)) 0 +
          shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun m ↦ gNeg (x₀ + (m : ℝ) * h)) 0 := by
    simp only [shuOsherSpatialOp_def, weno5SplitFlux_def, gPos, gNeg, smul_eq_mul]; ring
  have hsum_fn : (fun x ↦ f (u x)) = fun x ↦ gPos x + gNeg x :=
    funext fun x ↦ (fluxSplitPos_add_fluxSplitNeg α f (u x)).symm
  have hd_sum : deriv (fun x ↦ f (u x)) x₀ = deriv gPos x₀ + deriv gNeg x₀ := by
    rw [hsum_fn]
    exact deriv_add (hgPos.differentiable (by norm_num) x₀)
      (hgNeg.differentiable (by norm_num) x₀)
  rw [hdecomp, hd_sum]
  calc |(shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ gPos (x₀ + (m : ℝ) * h)) 0 +
          shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun m ↦ gNeg (x₀ + (m : ℝ) * h)) 0) -
          -(deriv gPos x₀ + deriv gNeg x₀)|
      = |(shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ gPos (x₀ + (m : ℝ) * h)) 0 -
            (-deriv gPos x₀)) +
          (shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun m ↦ gNeg (x₀ + (m : ℝ) * h)) 0 -
            (-deriv gNeg x₀))| := by congr 1; ring
    _ ≤ |shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun m ↦ gPos (x₀ + (m : ℝ) * h)) 0 -
            (-deriv gPos x₀)| +
          |shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun m ↦ gNeg (x₀ + (m : ℝ) * h)) 0 -
            (-deriv gNeg x₀)| := abs_add_le _ _
    _ ≤ C₁ * h ^ 5 + C₂ * h ^ 5 := add_le_add (hb₁ x₀ hx₀ h hh) (hb₂ x₀ hx₀ h hh)
    _ = (C₁ + C₂) * h ^ 5 := by ring

/-! ### 4. Donat–Marquina Characteristic Flux Splitting and System WENO5 -/

/-- Characteristic left/right eigenvector frame on `EuclideanSpace ℝ (Fin m)` for an `m × m`
hyperbolic conservation law system. -/
structure CharEigenframe (m : ℕ) where
  /-- Left characteristic eigenvectors $l_0, \dots, l_{m-1}$. -/
  leftVec : Fin m → EuclideanSpace ℝ (Fin m)
  /-- Right characteristic eigenvectors $r_0, \dots, r_{m-1}$. -/
  rightVec : Fin m → EuclideanSpace ℝ (Fin m)

/-- Biorthogonality predicate $\langle r_q, l_p \rangle = \delta_{p q}$ for a `CharEigenframe`. -/
@[expose] def IsBiorthogonalFrame {m : ℕ} (F : CharEigenframe m) : Prop :=
  ∀ p q : Fin m, inner ℝ (F.rightVec q) (F.leftVec p) = if p = q then 1 else 0

/-- Standard coordinate biorthogonal eigenframe on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def unitCharEigenframe (m : ℕ) : CharEigenframe m where
  leftVec p := EuclideanSpace.single p (1 : ℝ)
  rightVec p := EuclideanSpace.single p (1 : ℝ)

theorem isBiorthogonalFrame_unitCharEigenframe (m : ℕ) :
    IsBiorthogonalFrame (unitCharEigenframe m) := fun p q ↦ by
  simp only [unitCharEigenframe, EuclideanSpace.inner_single_right, EuclideanSpace.single,
    PiLp.single_apply]
  by_cases hpq : p = q <;> simp [hpq]

/-- Completeness / spectral reconstruction identity $\sum_p \langle v, l_p \rangle r_p = v$ for
every finite-dimensional biorthogonal eigenframe `F`. -/
theorem IsBiorthogonalFrame.reconstruct {m : ℕ} {F : CharEigenframe m}
    (hF : IsBiorthogonalFrame F) (v : EuclideanSpace ℝ (Fin m)) :
    ∑ p : Fin m, inner ℝ v (F.leftVec p) • F.rightVec p = v := by
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p j ↦ F.leftVec p j
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i q ↦ F.rightVec q i
  have hLR : L * R = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hpq := hF p q
    rw [PiLp.inner_apply] at hpq
    simpa [L, R, RCLike.inner_apply, conj_trivial, mul_comm] using hpq
  have hRL : R * L = 1 := mul_eq_one_comm.mp hLR
  ext i
  rw [show (∑ p : Fin m, inner ℝ v (F.leftVec p) • F.rightVec p) i =
      ∑ p : Fin m, inner ℝ v (F.leftVec p) * F.rightVec p i by simp]
  calc ∑ p : Fin m, inner ℝ v (F.leftVec p) * F.rightVec p i
      = ∑ p : Fin m, (∑ j : Fin m, F.leftVec p j * v j) * F.rightVec p i := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [PiLp.inner_apply]
        simp [RCLike.inner_apply, conj_trivial]
    _ = ∑ j : Fin m, (∑ p : Fin m, F.rightVec p i * F.leftVec p j) * v j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) hRL
        have hij' : ∑ p : Fin m, F.rightVec p i * F.leftVec p j = if i = j then (1 : ℝ) else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply, L, R] using hij
        rw [hij']
    _ = v i := by simp

/-- Positive Donat–Marquina (1996) characteristic flux splitting on the `p`-th characteristic field:
pure left-state upwind when `0 ≤ lamL p ∧ 0 ≤ lamR p`, zero when `lamL p ≤ 0 ∧ lamR p ≤ 0`, and
local Lax–Friedrichs characteristic splitting with wave speed `α p` across sonic points. -/
def donatMarquinaCharFluxPos {m : ℕ} (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lamL lamR α : Fin m → ℝ) (uL _uR : EuclideanSpace ℝ (Fin m)) (p : Fin m) : ℝ :=
  if 0 ≤ lamL p ∧ 0 ≤ lamR p then inner ℝ (f uL) (F.leftVec p)
  else if lamL p ≤ 0 ∧ lamR p ≤ 0 then 0
  else (1 / 2) * (inner ℝ (f uL) (F.leftVec p) + α p * inner ℝ uL (F.leftVec p))

/-- Negative Donat–Marquina (1996) characteristic flux splitting on the `p`-th characteristic field:
zero when `0 ≤ lamL p ∧ 0 ≤ lamR p`, pure right-state upwind when `lamL p ≤ 0 ∧ lamR p ≤ 0`, and
local Lax–Friedrichs characteristic splitting with wave speed `α p` across sonic points. -/
def donatMarquinaCharFluxNeg {m : ℕ} (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lamL lamR α : Fin m → ℝ) (_uL uR : EuclideanSpace ℝ (Fin m)) (p : Fin m) : ℝ :=
  if 0 ≤ lamL p ∧ 0 ≤ lamR p then 0
  else if lamL p ≤ 0 ∧ lamR p ≤ 0 then inner ℝ (f uR) (F.leftVec p)
  else (1 / 2) * (inner ℝ (f uR) (F.leftVec p) - α p * inner ℝ uR (F.leftVec p))

/-- Two-point Donat–Marquina interface numerical flux for an `m × m` hyperbolic system. -/
def donatMarquinaInterfaceFlux {m : ℕ} (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lamL lamR α : Fin m → ℝ) (uL uR : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ p : Fin m,
    (donatMarquinaCharFluxPos F f lamL lamR α uL uR p +
      donatMarquinaCharFluxNeg F f lamL lamR α uL uR p) • F.rightVec p

/-- Exact constant-state flux consistency of `donatMarquinaInterfaceFlux`:
$\hat{f}_{\mathrm{DM}}(c, c) = f(c)$ for every biorthogonal frame `F`. -/
theorem donatMarquinaInterfaceFlux_const {m : ℕ} {F : CharEigenframe m}
    (hF : IsBiorthogonalFrame F) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lamL lamR α : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    donatMarquinaInterfaceFlux F f lamL lamR α c c = f c := by
  have hsum : ∀ p : Fin m,
      donatMarquinaCharFluxPos F f lamL lamR α c c p +
        donatMarquinaCharFluxNeg F f lamL lamR α c c p = inner ℝ (f c) (F.leftVec p) :=
    fun p ↦ by
      simp only [donatMarquinaCharFluxPos, donatMarquinaCharFluxNeg]
      split_ifs <;> ring
  simp only [donatMarquinaInterfaceFlux, hsum]
  exact hF.reconstruct (f c)

/-- Stencil-wise positive Donat–Marquina characteristic flux component for Marquina–Mulet (2003)
characteristic WENO5 reconstruction. -/
def donatMarquinaStencilFluxPos {m : ℕ} (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ)
    (u : Fin 6 → EuclideanSpace ℝ (Fin m)) (p : Fin m) (s : Fin 6) : ℝ :=
  if ∀ q : Fin 6, 0 ≤ lam q p then inner ℝ (f (u s)) (F.leftVec p)
  else if ∀ q : Fin 6, lam q p ≤ 0 then 0
  else (1 / 2) * (inner ℝ (f (u s)) (F.leftVec p) + α p * inner ℝ (u s) (F.leftVec p))

/-- Stencil-wise negative Donat–Marquina characteristic flux component for Marquina–Mulet (2003)
characteristic WENO5 reconstruction. -/
def donatMarquinaStencilFluxNeg {m : ℕ} (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ)
    (u : Fin 6 → EuclideanSpace ℝ (Fin m)) (p : Fin m) (s : Fin 6) : ℝ :=
  if ∀ q : Fin 6, 0 ≤ lam q p then 0
  else if ∀ q : Fin 6, lam q p ≤ 0 then inner ℝ (f (u s)) (F.leftVec p)
  else (1 / 2) * (inner ℝ (f (u s)) (F.leftVec p) - α p * inner ℝ (u s) (F.leftVec p))

/-- Exact pointwise splitting consistency: `φ⁺ + φ⁻ = ⟨f(u_s), l_p⟩` at every stencil node. -/
@[simp] theorem donatMarquinaStencilFluxPos_add_neg {m : ℕ} (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ)
    (u : Fin 6 → EuclideanSpace ℝ (Fin m)) (p : Fin m) (s : Fin 6) :
    donatMarquinaStencilFluxPos F f lam α u p s +
      donatMarquinaStencilFluxNeg F f lam α u p s = inner ℝ (f (u s)) (F.leftVec p) := by
  dsimp only [donatMarquinaStencilFluxPos, donatMarquinaStencilFluxNeg]
  generalize F.leftVec p = lp
  split_ifs <;> ring

/-- Full 6-point nonlinear **characteristic WENO5 + Donat–Marquina** Shu–Osher numerical flux for an
`m × m` hyperbolic conservation law system on `EuclideanSpace ℝ (Fin m)`. -/
def donatMarquinaWeno5Flux {m : ℕ} (ε : ℝ) (F : CharEigenframe m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ)
    (u : Fin 6 → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ p : Fin m,
    (weno5FluxPos ε (donatMarquinaStencilFluxPos F f lam α u p) +
      weno5FluxNeg ε (donatMarquinaStencilFluxNeg F f lam α u p)) • F.rightVec p

/-- Exact constant-state flux consistency of `donatMarquinaWeno5Flux` for `0 < ε` and any
biorthogonal eigenframe `F`: $\hat{f}(c, \dots, c) = f(c)$. -/
theorem donatMarquinaWeno5Flux_const {m : ℕ} {ε : ℝ} (hε : 0 < ε) {F : CharEigenframe m}
    (hF : IsBiorthogonalFrame F) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    donatMarquinaWeno5Flux ε F f lam α (fun _ ↦ c) = f c := by
  simp only [donatMarquinaWeno5Flux]
  have hterm : ∀ p : Fin m,
      weno5FluxPos ε (donatMarquinaStencilFluxPos F f lam α (fun _ ↦ c) p) +
        weno5FluxNeg ε (donatMarquinaStencilFluxNeg F f lam α (fun _ ↦ c) p) =
      inner ℝ (f c) (F.leftVec p) := fun p ↦ by
    have hpos_const : donatMarquinaStencilFluxPos F f lam α (fun _ ↦ c) p = fun _ ↦
        if ∀ q : Fin 6, 0 ≤ lam q p then inner ℝ (f c) (F.leftVec p)
        else if ∀ q : Fin 6, lam q p ≤ 0 then 0
        else (1 / 2) * (inner ℝ (f c) (F.leftVec p) + α p * inner ℝ c (F.leftVec p)) := rfl
    have hneg_const : donatMarquinaStencilFluxNeg F f lam α (fun _ ↦ c) p = fun _ ↦
        if ∀ q : Fin 6, 0 ≤ lam q p then 0
        else if ∀ q : Fin 6, lam q p ≤ 0 then inner ℝ (f c) (F.leftVec p)
        else (1 / 2) * (inner ℝ (f c) (F.leftVec p) - α p * inner ℝ c (F.leftVec p)) := rfl
    rw [hpos_const, hneg_const, weno5FluxPos_const hε, weno5FluxNeg_const hε]
    split_ifs <;> ring
  simp_rw [hterm]
  exact hF.reconstruct (f c)

/-- Constant-state annihilation of the Shu–Osher operator applied to `donatMarquinaWeno5Flux`. -/
theorem shuOsherSpatialOp_donatMarquinaWeno5Flux_const {m : ℕ} (ε h : ℝ)
    (F : CharEigenframe m) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin m)) (j : ℤ) :
    shuOsherSpatialOp 3 h (donatMarquinaWeno5Flux ε F f lam α) (fun _ ↦ c) j = 0 :=
  shuOsherSpatialOp_const 3 h (donatMarquinaWeno5Flux ε F f lam α) c j

/-- Scalar sonic-point reduction: for `m = 1` with `unitCharEigenframe 1` and a sign-changing
wave-speed stencil, `donatMarquinaWeno5Flux` reduces directly to `weno5SplitFlux`. -/
theorem donatMarquinaWeno5Flux_eq_scalar_split {ε : ℝ} (F : CharEigenframe 1)
    (hF : F = unitCharEigenframe 1) (f : ℝ → ℝ) (lam : Fin 6 → Fin 1 → ℝ) (α : ℝ)
    (hnot_pos : ¬ ∀ q : Fin 6, 0 ≤ lam q 0) (hnot_neg : ¬ ∀ q : Fin 6, lam q 0 ≤ 0)
    (u : Fin 6 → EuclideanSpace ℝ (Fin 1)) :
    (donatMarquinaWeno5Flux ε F (fun v ↦ EuclideanSpace.single 0 (f (v 0)))
        lam (fun _ ↦ α) u) 0 =
      weno5SplitFlux ε α f (fun s ↦ u s 0) := by
  have hFl : F.leftVec 0 = EuclideanSpace.single 0 1 := by
    rw [hF]; rfl
  have hFr : F.rightVec 0 = EuclideanSpace.single 0 1 := by
    rw [hF]; rfl
  have hpos_eq : donatMarquinaStencilFluxPos F
      (fun v ↦ EuclideanSpace.single 0 (f (v 0))) lam (fun _ ↦ α) u 0 =
      fun s ↦ fluxSplitPos α f (u s 0) := by
    ext s
    simp only [donatMarquinaStencilFluxPos, hnot_pos, hnot_neg, ite_false, hFl,
      PiLp.inner_apply, Fin.sum_univ_one, EuclideanSpace.single, PiLp.single_apply,
      ite_true, RCLike.inner_apply, conj_trivial, one_mul, fluxSplitPos_def]
  have hneg_eq : donatMarquinaStencilFluxNeg F
      (fun v ↦ EuclideanSpace.single 0 (f (v 0))) lam (fun _ ↦ α) u 0 =
      fun s ↦ fluxSplitNeg α f (u s 0) := by
    ext s
    simp only [donatMarquinaStencilFluxNeg, hnot_pos, hnot_neg, ite_false, hFl,
      PiLp.inner_apply, Fin.sum_univ_one, EuclideanSpace.single, PiLp.single_apply,
      ite_true, RCLike.inner_apply, conj_trivial, one_mul, fluxSplitNeg_def]
  rw [donatMarquinaWeno5Flux, Fin.sum_univ_one, hpos_eq, hneg_eq, hFr]
  simp [EuclideanSpace.single, weno5SplitFlux_def]

/-- Uniform compact-interval fifth-order $O(h^5)$ truncation error theorem for
`donatMarquinaWeno5Flux` on smooth `C^6` system solutions $u, f \circ u : \mathbb{R} \to
\mathbb{R}^m$ with biorthogonal eigenframe `F`. -/
theorem exists_donatMarquinaWeno5Flux_truncation_bound_Icc {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {F : CharEigenframe m} (hF : IsBiorthogonalFrame F)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : Fin 6 → Fin m → ℝ) (α : Fin m → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : ContDiff ℝ 6 u)
    (hfu : ContDiff ℝ 6 (fun x ↦ f (u x))) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      ‖shuOsherSpatialOp 3 h (donatMarquinaWeno5Flux ε F f lam α)
          (fun k ↦ u (x₀ + (k : ℝ) * h)) 0 -
        (-deriv (fun x ↦ f (u x)) x₀)‖ ≤ C * h ^ 5 := by
  classical
  have hcomp_deriv : deriv (fun x ↦ f (u x)) = fun x ↦
      ∑ p : Fin m, deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x • F.rightVec p := by
    ext x
    have hrec : (fun y ↦ f (u y)) =
        fun y ↦ ∑ p : Fin m, inner ℝ (f (u y)) (F.leftVec p) • F.rightVec p :=
      funext fun y ↦ (hF.reconstruct (f (u y))).symm
    have hdiff_p : ∀ p : Fin m, DifferentiableAt ℝ (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x :=
      fun p ↦ DifferentiableAt.inner ℝ (hfu.differentiable (by norm_num) x)
        (differentiableAt_const (F.leftVec p))
    have hhas : HasDerivAt (fun y ↦ ∑ p : Fin m, inner ℝ (f (u y)) (F.leftVec p) • F.rightVec p)
        (∑ p : Fin m, deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x • F.rightVec p) x :=
      HasDerivAt.fun_sum fun p _ ↦ (hdiff_p p).hasDerivAt.smul_const (F.rightVec p)
    rw [hrec, hhas.deriv]
  let charFlux : Fin m → (Fin 6 → EuclideanSpace ℝ (Fin m)) → ℝ := fun p w ↦
    weno5FluxPos ε (donatMarquinaStencilFluxPos F f lam α w p) +
      weno5FluxNeg ε (donatMarquinaStencilFluxNeg F f lam α w p)
  let charOp : Fin m → ℝ → ℝ → ℝ := fun p x₀ h ↦
    -(1 / h) * (charFlux p (fun s : Fin 6 ↦ u (x₀ + (((0 : ℤ) - 3 + 1 + (s : ℤ) : ℤ) : ℝ) * h)) -
      charFlux p (fun s : Fin 6 ↦ u (x₀ + (((0 : ℤ) - 3 + (s : ℤ) : ℤ) : ℝ) * h)))
  have hfield : ∀ p : Fin m, ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |charOp p x₀ h - (-deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x₀)| ≤ C_p * h ^ 5 := by
    intro p
    let fChar : ℝ → ℝ := fun y ↦ inner ℝ (f (u y)) (F.leftVec p)
    let wChar : ℝ → ℝ := fun y ↦ inner ℝ (u y) (F.leftVec p)
    have hfChar : ContDiff ℝ 6 fChar := ContDiff.inner ℝ hfu contDiff_const
    have hwChar : ContDiff ℝ 6 wChar := ContDiff.inner ℝ hu contDiff_const
    by_cases hpos : ∀ q : Fin 6, 0 ≤ lam q p
    · obtain ⟨C_p, hC_p, hb_p⟩ := exists_weno5FluxPos_truncation_bound_Icc hε hfChar a b
      refine ⟨C_p, hC_p, fun x₀ hx₀ h hh ↦ ?_⟩
      have heq_op : charOp p x₀ h =
          shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun k ↦ fChar (x₀ + (k : ℝ) * h)) 0 := by
        have hpos_st : ∀ v, donatMarquinaStencilFluxPos F f lam α v p =
            fun s ↦ inner ℝ (f (v s)) (F.leftVec p) := fun v ↦
          funext fun s ↦ by simp [donatMarquinaStencilFluxPos, hpos]
        have hneg_st : ∀ v, donatMarquinaStencilFluxNeg F f lam α v p = fun _ ↦ 0 := fun v ↦
          funext fun s ↦ by simp [donatMarquinaStencilFluxNeg, hpos]
        simp only [charOp, charFlux, hpos_st, hneg_st, weno5FluxNeg_const hε, add_zero,
          shuOsherSpatialOp_def, smul_eq_mul, fChar]
        rfl
      rw [heq_op]; exact hb_p x₀ hx₀ h hh
    · by_cases hneg : ∀ q : Fin 6, lam q p ≤ 0
      · obtain ⟨C_p, hC_p, hb_p⟩ := exists_weno5FluxNeg_truncation_bound_Icc hε hfChar a b
        refine ⟨C_p, hC_p, fun x₀ hx₀ h hh ↦ ?_⟩
        have heq_op : charOp p x₀ h =
            shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun k ↦ fChar (x₀ + (k : ℝ) * h)) 0 := by
          have hpos_st : ∀ v, donatMarquinaStencilFluxPos F f lam α v p = fun _ ↦ 0 := fun v ↦
            funext fun s ↦ by simp [donatMarquinaStencilFluxPos, hpos, hneg]
          have hneg_st : ∀ v, donatMarquinaStencilFluxNeg F f lam α v p =
              fun s ↦ inner ℝ (f (v s)) (F.leftVec p) := fun v ↦
            funext fun s ↦ by simp [donatMarquinaStencilFluxNeg, hpos, hneg]
          simp only [charOp, charFlux, hpos_st, hneg_st, weno5FluxPos_const hε, zero_add,
            shuOsherSpatialOp_def, smul_eq_mul, fChar]
          rfl
        rw [heq_op]; exact hb_p x₀ hx₀ h hh
      · let gPos : ℝ → ℝ := fun y ↦ (1 / 2) * (fChar y + α p * wChar y)
        let gNeg : ℝ → ℝ := fun y ↦ (1 / 2) * (fChar y - α p * wChar y)
        have hgPos : ContDiff ℝ 6 gPos :=
          contDiff_const.mul (hfChar.add (contDiff_const.mul hwChar))
        have hgNeg : ContDiff ℝ 6 gNeg :=
          contDiff_const.mul (hfChar.sub (contDiff_const.mul hwChar))
        obtain ⟨C₁, hC₁, hb₁⟩ := exists_weno5FluxPos_truncation_bound_Icc hε hgPos a b
        obtain ⟨C₂, hC₂, hb₂⟩ := exists_weno5FluxNeg_truncation_bound_Icc hε hgNeg a b
        refine ⟨C₁ + C₂, by positivity, fun x₀ hx₀ h hh ↦ ?_⟩
        have heq_op : charOp p x₀ h =
            shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun k ↦ gPos (x₀ + (k : ℝ) * h)) 0 +
              shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun k ↦ gNeg (x₀ + (k : ℝ) * h)) 0 := by
          have hpos_st : ∀ v, donatMarquinaStencilFluxPos F f lam α v p =
              fun s ↦ (1 / 2) * (inner ℝ (f (v s)) (F.leftVec p) +
                α p * inner ℝ (v s) (F.leftVec p)) := fun v ↦
            funext fun s ↦ by simp [donatMarquinaStencilFluxPos, hpos, hneg]
          have hneg_st : ∀ v, donatMarquinaStencilFluxNeg F f lam α v p =
              fun s ↦ (1 / 2) * (inner ℝ (f (v s)) (F.leftVec p) -
                α p * inner ℝ (v s) (F.leftVec p)) := fun v ↦
            funext fun s ↦ by simp [donatMarquinaStencilFluxNeg, hpos, hneg]
          have hP1 : (fun s : Fin 6 ↦
              (1 / 2 : ℝ) * (inner ℝ (f (u (x₀ + (((0 : ℤ) - 3 + 1 + (s : ℤ) : ℤ) : ℝ) * h)))
                  (F.leftVec p) +
                α p * inner ℝ (u (x₀ + (((0 : ℤ) - 3 + 1 + (s : ℤ) : ℤ) : ℝ) * h))
                  (F.leftVec p))) =
              fun s : Fin 6 ↦
                gPos (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h) := rfl
          have hP0 : (fun s : Fin 6 ↦
              (1 / 2 : ℝ) * (inner ℝ (f (u (x₀ + (((0 : ℤ) - 3 + (s : ℤ) : ℤ) : ℝ) * h)))
                  (F.leftVec p) +
                α p * inner ℝ (u (x₀ + (((0 : ℤ) - 3 + (s : ℤ) : ℤ) : ℝ) * h))
                  (F.leftVec p))) =
              fun s : Fin 6 ↦
                gPos (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h) := rfl
          have hN1 : (fun s : Fin 6 ↦
              (1 / 2 : ℝ) * (inner ℝ (f (u (x₀ + (((0 : ℤ) - 3 + 1 + (s : ℤ) : ℤ) : ℝ) * h)))
                  (F.leftVec p) -
                α p * inner ℝ (u (x₀ + (((0 : ℤ) - 3 + 1 + (s : ℤ) : ℤ) : ℝ) * h))
                  (F.leftVec p))) =
              fun s : Fin 6 ↦
                gNeg (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h) := rfl
          have hN0 : (fun s : Fin 6 ↦
              (1 / 2 : ℝ) * (inner ℝ (f (u (x₀ + (((0 : ℤ) - 3 + (s : ℤ) : ℤ) : ℝ) * h)))
                  (F.leftVec p) -
                α p * inner ℝ (u (x₀ + (((0 : ℤ) - 3 + (s : ℤ) : ℤ) : ℝ) * h))
                  (F.leftVec p))) =
              fun s : Fin 6 ↦
                gNeg (x₀ + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h) := rfl
          dsimp only [charOp, charFlux]
          rw [hpos_st, hneg_st, hpos_st, hneg_st, hP1, hP0, hN1, hN0,
            shuOsherSpatialOp_def, shuOsherSpatialOp_def, smul_eq_mul, smul_eq_mul]
          ring
        have hsum_fn : fChar = fun y ↦ gPos y + gNeg y := funext fun y ↦ by
          dsimp only [gPos, gNeg]; ring
        have hd_sum : deriv fChar x₀ = deriv gPos x₀ + deriv gNeg x₀ := by
          rw [hsum_fn]
          exact deriv_add (hgPos.differentiable (by norm_num) x₀)
            (hgNeg.differentiable (by norm_num) x₀)
        rw [heq_op,
          show deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x₀ = deriv fChar x₀ from rfl,
          hd_sum]
        calc |(shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun k ↦ gPos (x₀ + (k : ℝ) * h)) 0 +
                shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun k ↦ gNeg (x₀ + (k : ℝ) * h)) 0) -
                -(deriv gPos x₀ + deriv gNeg x₀)|
            = |(shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun k ↦ gPos (x₀ + (k : ℝ) * h)) 0 -
                  (-deriv gPos x₀)) +
                (shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun k ↦ gNeg (x₀ + (k : ℝ) * h)) 0 -
                  (-deriv gNeg x₀))| := by congr 1; ring
          _ ≤ |shuOsherSpatialOp 3 h (weno5FluxPos ε) (fun k ↦ gPos (x₀ + (k : ℝ) * h)) 0 -
                  (-deriv gPos x₀)| +
                |shuOsherSpatialOp 3 h (weno5FluxNeg ε) (fun k ↦ gNeg (x₀ + (k : ℝ) * h)) 0 -
                  (-deriv gNeg x₀)| := abs_add_le _ _
          _ ≤ C₁ * h ^ 5 + C₂ * h ^ 5 := add_le_add (hb₁ x₀ hx₀ h hh) (hb₂ x₀ hx₀ h hh)
          _ = (C₁ + C₂) * h ^ 5 := by ring
  choose C_p hC_p hb_p using hfield
  refine ⟨∑ p : Fin m, C_p p * ‖F.rightVec p‖,
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hC_p p) (norm_nonneg _), fun x₀ hx₀ h hh ↦ ?_⟩
  have hlin : shuOsherSpatialOp 3 h (donatMarquinaWeno5Flux ε F f lam α)
        (fun k ↦ u (x₀ + (k : ℝ) * h)) 0 -
      (-deriv (fun x ↦ f (u x)) x₀) =
      ∑ p : Fin m,
        (charOp p x₀ h - (-deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x₀)) •
          F.rightVec p := by
    rw [hcomp_deriv, shuOsherSpatialOp_def, donatMarquinaWeno5Flux, donatMarquinaWeno5Flux,
      ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [charOp, charFlux, Nat.cast_ofNat, sub_smul, smul_sub, smul_smul]; module
  rw [hlin]
  calc ‖∑ p : Fin m,
          (charOp p x₀ h - (-deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x₀)) •
            F.rightVec p‖
      ≤ ∑ p : Fin m,
          ‖(charOp p x₀ h - (-deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x₀)) •
            F.rightVec p‖ := norm_sum_le _ _
    _ = ∑ p : Fin m,
          |charOp p x₀ h - (-deriv (fun y ↦ inner ℝ (f (u y)) (F.leftVec p)) x₀)| *
            ‖F.rightVec p‖ := by
        refine Finset.sum_congr rfl fun p _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ p : Fin m, (C_p p * h ^ 5) * ‖F.rightVec p‖ :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_right (hb_p p x₀ hx₀ h hh) (norm_nonneg _)
    _ = (∑ p : Fin m, C_p p * ‖F.rightVec p‖) * h ^ 5 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ by ring

end NonlinearWeno5AndDonatMarquina

end Papers.arxiv_2501_17590
