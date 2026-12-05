module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.LaplaceKernel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Optimal Period `h*` and Monotonicity Regimes of the Periodic Energy per Site

Formalizes the critical ferromagnetic coupling `J_p`, constant-state energy per site `e_∞`, strict
convexity of `e(h)` in `1 / h`, Lemma 2.1, uniform energy gap under uniqueness,
sharp decreasing regime `2 * J_p ≤ J`, counterexample at `(3, 2)`, and unique minimizer `(2, 2, 2)`.

## Main declarations
* `criticalFerroCoupling`, `integrableOn_criticalFerroCoupling_kernel`, `criticalFerroCoupling_pos`,
  `criticalFerroCoupling_three`: equation `(8)` (`J_p`) and `J_3 = π^2 / 6`.
* `constantStateEnergyPerSite`, `energy_const_eq`, `tendsto_periodicEnergyPerSite_atTop`: `e_∞`.
* `periodicEnergyPerSite_exists_lt_const`, `periodicEnergyPerSite_minimizers`,
  `periodicEnergyPerSite_minimizers_of_lt_critical`, `exists_periodicEnergyPerSite_gap`: Lemma 2.1.
* `periodicEnergyPerSite_strictAntiOn_of_ge`, `lemma_eh_counterexample`, `unique_minimizer_p2_J2`.

## Source correspondence
* Compiled lines 236–260 of `BraCar.tex` (`arXiv:2503.16230v1`):
  equation `(8)` (line 251) and Lemma 2.1 (`\label{lemma:eh}`, lines 254–257).

## Formalization Notes
* In `arXiv:2503.16230v1`, Lemma 2.1 (`\label{lemma:eh}`, lines 254–257) writes `J_p` instead of
  `2 * criticalFerroCoupling p = 2 * J_p` for `e(h) - e_∞ = (2 / h) * (J - 2 * J_p + o(1))`:
  minimization holds for `J < 2 * J_p`, strict decrease for `2 * J_p ≤ J`, and at `(p, J) = (3, 2)`
  (`lemma_eh_counterexample`) we have `J_3 < 2` yet `e(1) < e(h)`.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory ProbabilityTheory Set

/-- Critical ferromagnetic coupling `J_p` for the `h`-periodic energy per site `e(h)`. -/
noncomputable def criticalFerroCoupling (p : ℝ) : ℝ := (Real.Gamma p)⁻¹ *
  ∫ α : ℝ in Set.Ioi 0, α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2

/-- Unfolding lemma for `criticalFerroCoupling`. -/
theorem criticalFerroCoupling_def (p : ℝ) : criticalFerroCoupling p = (Real.Gamma p)⁻¹ *
    ∫ α : ℝ in Set.Ioi 0, α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2 := by rfl
private noncomputable def laplaceWeight (p α : ℝ) : ℝ :=
  α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2
private theorem laplaceWeight_pos {p α : ℝ} (hα : 0 < α) : 0 < laplaceWeight p α :=
  div_pos (mul_pos (Real.rpow_pos_of_pos hα _) (Real.exp_pos _))
    (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))))
private theorem continuousOn_laplaceWeight (p : ℝ) : ContinuousOn (laplaceWeight p) (Ioi 0) :=
  ((continuousOn_id.rpow_const fun _ hα ↦ Or.inl (ne_of_gt hα)).mul
    continuous_id.neg.rexp.continuousOn).div
    ((continuous_const.sub continuous_id.neg.rexp).pow 2).continuousOn fun _ hα ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)).ne')
private theorem setIntegral_Ioi_pos {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioi 0))
    (hf_pos : ∀ α ∈ Ioi (0 : ℝ), 0 < f α) : 0 < ∫ α : ℝ in Ioi 0, f α := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ (hf_pos α hα).le)) hf_int]
  have hvol : (0 : ENNReal) < volume (Ioc (0 : ℝ) 1) := by simp [Real.volume_Ioc]
  exact hvol.trans_le (measure_mono fun α hα ↦ ⟨(hf_pos α hα.1).ne', hα.1⟩)

/-- Integrability of the critical coupling Laplace kernel on `(0, ∞)` for `2 < p`. -/
theorem integrableOn_criticalFerroCoupling_kernel {p : ℝ} (hp : 2 < p) : MeasureTheory.IntegrableOn
    (fun α : ℝ ↦ α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) (Set.Ioi 0) := by
  refine ((integrableOn_rpow_exp_div_one_sub (p := p - 1) (d := 1 / 2) (N := 1)
      (by linarith) (by positivity) (by positivity)).const_mul 2).mono'
    ((continuousOn_laplaceWeight p).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ ?_))
  have hα0 : 0 < α := hα; have hmul := mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (α / 2)] : α / 2 ≤ Real.exp (α / 2) - 1)
    (Real.exp_pos (-(α / 2))).le
  rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  have hle : (α / 2) * Real.exp (-(α / 2)) ≤ 1 - Real.exp (-α) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -α ≤ -(α / 2))]
  have hden1 : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα0))
  have hnum : α ^ (p - 1) * Real.exp (-α) =
      2 * (α ^ ((p - 1) - 1) * Real.exp (-α * (1 / 2))) * ((α / 2) * Real.exp (-(α / 2))) := by
    rw [show α ^ (p - 1) = α ^ ((p - 1) - 1) * α by
        rw [← Real.rpow_add_one hα0.ne', sub_add_cancel],
      show Real.exp (-α) = Real.exp (-α * (1 / 2)) * Real.exp (-(α / 2)) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  change ‖laplaceWeight p α‖ ≤ _; rw [Real.norm_of_nonneg (laplaceWeight_pos hα0).le]
  dsimp only [laplaceWeight]; rw [sq, ← div_div]
  refine (div_le_div_of_nonneg_left (div_nonneg
    (mul_nonneg (Real.rpow_nonneg hα0.le _) (Real.exp_pos _).le) hden1.le) (by positivity)
    hle).trans_eq ?_
  rw [hnum, div_right_comm, mul_div_cancel_right₀ _ (by positivity), mul_one, mul_div_assoc]

/-- Strict positivity of the critical ferromagnetic coupling `J_p` for `2 < p`. -/
theorem criticalFerroCoupling_pos {p : ℝ} (hp : 2 < p) : 0 < criticalFerroCoupling p := by
  rw [criticalFerroCoupling_def]; exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
    (setIntegral_Ioi_pos (integrableOn_criticalFerroCoupling_kernel hp) fun _ ↦ laplaceWeight_pos)
private theorem hasSum_inv_nat_add_one_sq :
    HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
private theorem gamma_three_eq : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
/-- Exact value `J_3 = π^2 / 6` of the critical ferromagnetic coupling at `p = 3`. -/
theorem criticalFerroCoupling_three : criticalFerroCoupling 3 = Real.pi ^ 2 / 6 := by
  let F : ℕ → ℝ → ℝ := fun k α ↦
    ((k + 1 : ℕ) : ℝ) * (α ^ ((3 : ℝ) - 1) * Real.exp (-α * ((k + 1 : ℕ) : ℝ)))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := fun k ↦
    (integrableOn_rpow_exp_neg (by norm_num) (by positivity)).const_mul _
  have hF_val : ∀ k : ℕ, (∫ α : ℝ in Ioi 0, F k α) = 2 * (1 / ((k + 1 : ℝ) ^ 2)) := by
    intro k; have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlap := gamma_three_eq ▸ one_div_rpow_eq_integral hk_pos (by norm_num : (0 : ℝ) < 3)
    have hint : (∫ α : ℝ in Ioi 0, α ^ ((3 : ℝ) - 1) * Real.exp (-α * ((k + 1 : ℕ) : ℝ))) =
        2 * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 : ℝ)) := by linarith
    have hrpow3 : (((k + 1 : ℕ) : ℝ) ^ (3 : ℝ)) = ((k + 1 : ℝ) ^ 3) := by
      exact_mod_cast Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 3
    rw [integral_const_mul, hint, hrpow3]; push_cast at hk_pos ⊢; field_simp [hk_pos.ne']
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ α : ℝ in Ioi 0, ‖F k α‖) := by
    refine (hasSum_inv_nat_add_one_sq.summable.mul_left 2).congr fun k ↦ ?_
    rw [← hF_val k]; exact (setIntegral_congr_fun measurableSet_Ioi fun α hα ↦
      Real.norm_of_nonneg (by have : 0 < α := hα; positivity)).symm
  have hhs := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hpt : ∀ α ∈ Ioi (0 : ℝ),
      (∑' k : ℕ, F k α) = α ^ ((3 : ℝ) - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2 := by
    intro α hα; have hα0 : 0 < α := hα
    have hr : ‖Real.exp (-α)‖ < 1 :=
      (Real.norm_of_nonneg (Real.exp_pos _).le).trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
    have hgeom0 : HasSum (fun n : ℕ ↦ (n : ℝ) * Real.exp (-α) ^ n)
        (Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) := hasSum_coe_mul_geometric_of_norm_lt_one hr
    have hgeom := (hasSum_nat_add_iff' 1).mpr hgeom0
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hgeom
    have hF_eq : (fun k : ℕ ↦ F k α) =
        fun k : ℕ ↦ α ^ ((3 : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) * Real.exp (-α) ^ (k + 1)) := by
      ext k; dsimp only [F]; rw [← Real.exp_nat_mul]; ring_nf
    rw [hF_eq, tsum_mul_left, hgeom.tsum_eq, mul_div_assoc]
  have hsum_rhs : HasSum (fun k : ℕ ↦ 2 * (1 / ((k + 1 : ℝ) ^ 2)))
      (∫ α : ℝ in Ioi 0, α ^ ((3 : ℝ) - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hpt]; exact hhs.congr_fun fun k ↦ (hF_val k).symm
  rw [criticalFerroCoupling_def, gamma_three_eq,
    hsum_rhs.unique (hasSum_inv_nat_add_one_sq.mul_left 2)]; ring

/-- Asymptotic energy per site `e_∞ = 2 ζ(p) - J` of a constant ferromagnetic spin state. -/
noncomputable def constantStateEnergyPerSite (p J : ℝ) : ℝ :=
  2 * (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p)) - J

/-- Unfolding lemma for `constantStateEnergyPerSite`. -/
theorem constantStateEnergyPerSite_def (p J : ℝ) :
    constantStateEnergyPerSite p J = 2 * (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p)) - J := by rfl

/-- Total energy of a constant spin configuration equals `N * constantStateEnergyPerSite p J`. -/
theorem energy_const_eq {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (J : ℝ) (b : Bool) :
    energy N p J (fun _ ↦ b) = (N : ℝ) * constantStateEnergyPerSite p J := by
  have : NeZero N := ⟨hN.ne'⟩; have hfer : energyFer N J (fun _ ↦ b) = -J * (N : ℝ) := by
    rw [energyFer_def]; simp [isingSpin_mul_self]
  let f0 : ℤ → ℝ := fun k ↦ if k = 0 then 0 else 1 / abs (k : ℝ) ^ p
  have hs_nat : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ p)) :=
    ((Real.summable_one_div_nat_add_rpow 1 p).mpr hp).congr fun _ ↦ by
      rw [abs_of_pos (by positivity)]
  have hpos_eq : (fun n : ℕ ↦ f0 ((n + 1 : ℕ) : ℤ)) = fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ p) := by
    ext n; have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [f0, hne, ↓reduceIte]; push_cast; rw [abs_of_pos (by positivity)]
  have hneg_eq : (fun n : ℕ ↦ f0 (-((n : ℤ) + 1))) = fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ p) := by
    ext n; have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    simp only [f0, hne, ↓reduceIte]; push_cast; rw [abs_neg, abs_of_pos (by positivity)]
  have hs_pos : Summable (fun n : ℕ ↦ f0 (n : ℤ)) := (summable_nat_add_iff 1).mp (hpos_eq ▸ hs_nat)
  have htsum0 : (∑' k : ℤ, f0 k) = 2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := by
    rw [tsum_of_nat_of_neg_add_one hs_pos (hneg_eq ▸ hs_nat), hs_pos.tsum_eq_zero_add, hpos_eq,
      hneg_eq]; simp [f0, two_mul]
  have haf : energyAF N p (fun _ ↦ b) = (N : ℝ) * (2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p)) := by
    rw [energy_eq_full_int_sum hN hp]
    have heach : ∀ i : Fin N, (∑' j : ℤ, if j = (i : ℤ) then (0 : ℝ)
        else isingSpin b * isingSpin b / abs ((i.val : ℝ) - j) ^ p) =
        2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := fun i ↦ by
      rw [← (Equiv.addRight (i.val : ℤ)).tsum_eq, ← htsum0]; refine tsum_congr fun k ↦ ?_
      simp only [Equiv.coe_addRight, isingSpin_mul_self, f0]; by_cases hk : k = 0
      · subst hk; simp
      · have hne : k + (i.val : ℤ) ≠ i.val := by omega
        simp only [hk, hne, ↓reduceIte]
        rw [show (i.val : ℝ) - ((k + i.val : ℤ) : ℝ) = -(k : ℝ) by push_cast; ring, abs_neg]
    simp_rw [heach]; simp [Finset.sum_const, nsmul_eq_mul]
  rw [energy_def, hfer, haf, constantStateEnergyPerSite_def]; ring
private theorem tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t ↦
    (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [id_eq]; ring)
  have hg0 : g 0 ≤ g u := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t).deriv.symm ▸
      mul_nonneg (interior_subset ht) (Real.sinh_nonneg_iff.mpr (interior_subset ht)))
    (le_refl 0) hu hu; simp only [g, zero_mul, Real.sinh_zero, sub_self] at hg0
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos u)]; linarith
private theorem tanh_lt_one (u : ℝ) : Real.tanh u < 1 := by
  linarith [Real.one_sub_tanh u ▸ div_pos (Real.exp_pos (-u)) (Real.cosh_pos u)]
private noncomputable def invPeriodFunc (p J x : ℝ) : ℝ :=
  constantStateEnergyPerSite p J + 2 * x * J -
    (4 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, laplaceWeight p α * (x * Real.tanh (α / (2 * x)))
private theorem periodicEnergyPerSite_eq_invPeriodFunc {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ}
    (hh : 0 < h) : periodicEnergyPerSite p J h = invPeriodFunc p J (1 / (h : ℝ)) := by
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [periodicEnergyPerSite_eq_integral hp J hh, invPeriodFunc, constantStateEnergyPerSite_def]
  have hint : (∫ α : ℝ in Ioi 0,
        laplaceWeight p α * ((1 / (h : ℝ)) * Real.tanh (α / (2 * (1 / (h : ℝ)))))) =
      (1 / (h : ℝ)) * ∫ α : ℝ in Ioi 0, laplaceWeight p α * Real.tanh (α * h / 2) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ by
      rw [show α / (2 * (1 / (h : ℝ))) = α * h / 2 by field_simp [hh_ne]]; ring
  rw [hint]; dsimp only [laplaceWeight]; ring
private theorem integrableOn_laplaceWeight_mul_self {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun α : ℝ ↦ laplaceWeight p α * (α / 2)) (Ioi 0) := IntegrableOn.congr_fun
  ((integrableOn_criticalFerroCoupling_kernel (by linarith : 2 < p + 1)).mul_const (1 / 2 : ℝ))
  (fun α hα ↦ by
    have hα0 : 0 < α := hα; dsimp only [laplaceWeight]
    rw [show (p + 1) - 1 = (p - 1) + 1 by ring, Real.rpow_add_one hα0.ne']; ring)
  measurableSet_Ioi
private theorem norm_invPeriod_kernel_le {p x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    ‖laplaceWeight p α * (x * Real.tanh (α / (2 * x)))‖ ≤ laplaceWeight p α * (α / 2) := by
  have hw := (laplaceWeight_pos (p := p) hα).le; have hu : 0 ≤ α / (2 * x) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hw (mul_nonneg hx.le (Real.tanh_nonneg hu)))]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg hu)
    hx.le).trans_eq (by field_simp [hx.ne'])) hw
private theorem integrableOn_invPeriod_kernel {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun α : ℝ ↦ laplaceWeight p α * (x * Real.tanh (α / (2 * x)))) (Ioi 0) :=
  (integrableOn_laplaceWeight_mul_self hp).mono' (((continuousOn_laplaceWeight p).mul
    (continuous_const.mul (Real.continuous_tanh.comp (continuous_id.div_const (2 * x)))
      ).continuousOn).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun _ hα ↦ norm_invPeriod_kernel_le hx hα))
private theorem tendsto_invPeriodFunc_nhdsWithin_zero {p : ℝ} (hp : 1 < p) (J : ℝ) :
    Tendsto (invPeriodFunc p J) (nhdsWithin 0 (Ioi 0)) (nhds (constantStateEnergyPerSite p J)) := by
  have hint_zero : Tendsto
      (fun x : ℝ ↦ ∫ α : ℝ in Ioi 0, laplaceWeight p α * (x * Real.tanh (α / (2 * x))))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (fun α ↦ laplaceWeight p α * (α / 2)) (eventually_nhdsWithin_of_forall fun _ hx ↦
        (integrableOn_invPeriod_kernel hp hx).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun _ hα ↦ norm_invPeriod_kernel_le hx hα))
      (integrableOn_laplaceWeight_mul_self hp)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ by
        have hα0 : 0 < α := hα; have hw : 0 ≤ laplaceWeight p α := (laplaceWeight_pos hα0).le
        have hid : Tendsto (fun x : ℝ ↦ laplaceWeight p α * x) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
          by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
            (tendsto_id (x := nhds (0 : ℝ)))).const_mul (laplaceWeight p α)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid
          (eventually_nhdsWithin_of_forall fun x hx ↦ by
            have hx0 : 0 < x := hx; exact mul_nonneg hw (mul_nonneg hx0.le
              (Real.tanh_nonneg (by positivity))))
          (eventually_nhdsWithin_of_forall fun x hx ↦ by
            have hx0 : 0 < x := hx; exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right hx0.le (tanh_lt_one (α / (2 * x))).le) hw)))
    rwa [integral_zero] at ht
  have hlin : Tendsto (fun x : ℝ ↦ constantStateEnergyPerSite p J + 2 * x * J)
      (nhdsWithin 0 (Ioi 0)) (nhds (constantStateEnergyPerSite p J + 2 * (0 : ℝ) * J)) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)).mono_left
      nhdsWithin_le_nhds; have hfull := hlin.sub (hint_zero.const_mul (4 / Real.Gamma p))
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at hfull; exact hfull

/-- The `h`-periodic energy per site `e(h)` converges to `constantStateEnergyPerSite p J` as
`h → ∞`. -/
theorem tendsto_periodicEnergyPerSite_atTop {p : ℝ} (hp : 1 < p) (J : ℝ) :
    Filter.Tendsto (periodicEnergyPerSite p J) Filter.atTop
      (nhds (constantStateEnergyPerSite p J)) := by
  have hinv : Tendsto (fun h : ℕ ↦ (1 : ℝ) / (h : ℝ)) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, by
      filter_upwards [eventually_gt_atTop 0] with h hh using one_div_pos.mpr (Nat.cast_pos.mpr hh)⟩
  refine ((tendsto_invPeriodFunc_nhdsWithin_zero hp J).comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (periodicEnergyPerSite_eq_invPeriodFunc hp J hh).symm

private theorem strictConcaveOn_mul_tanh_div {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Ioi 0) (fun x : ℝ ↦ x * Real.tanh (α / (2 * x))) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.tanh (α / (2 * x))
  let ψ : ℝ → ℝ := fun u ↦ Real.tanh u - u * ((Real.cosh u)⁻¹ * (Real.cosh u)⁻¹)
  have hψ_deriv : ∀ u : ℝ,
      HasDerivAt ψ (2 * u * Real.tanh u * ((Real.cosh u)⁻¹ * (Real.cosh u)⁻¹)) u := fun u ↦ by
    refine ((Real.hasDerivAt_tanh u).sub ((hasDerivAt_id u).mul
      ((Real.hasDerivAt_inv_cosh u).mul (Real.hasDerivAt_inv_cosh u)))).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]; field_simp [(Real.cosh_pos u).ne']; ring
  have hu_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y : ℝ ↦ α / (2 * y)) (-(α / (2 * x ^ 2))) x := fun x hx ↦ by
    rw [show (fun y : ℝ ↦ α / (2 * y)) = fun y : ℝ ↦ (α / 2) * y⁻¹ by ext y; ring]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_inv hx.ne').const_mul (α / 2)
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (ψ (α / (2 * x))) x := fun x hx ↦ by
    refine ((hasDerivAt_id x).mul
      ((Real.hasDerivAt_tanh (α / (2 * x))).comp x (hu_deriv x hx))).congr_deriv ?_
    simp only [ψ, Function.comp_apply, id_eq]
    field_simp [hx.ne', (Real.cosh_pos (α / (2 * x))).ne']; ring
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
    (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx0 : 0 < x := hx; have heq : deriv f =ᶠ[nhds x] fun y ↦ ψ (α / (2 * y)) := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy using (hf_deriv y hy).deriv
  have hd2 := ((hψ_deriv (α / (2 * x))).comp x (hu_deriv x hx0)).congr_of_eventuallyEq heq
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
  have ht_pos : 0 < Real.tanh (α / (2 * x)) := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono (by positivity : 0 < α / (2 * x))
  have hc_pos : 0 < (Real.cosh (α / (2 * x)))⁻¹ * (Real.cosh (α / (2 * x)))⁻¹ :=
    mul_pos (inv_pos.mpr (Real.cosh_pos _)) (inv_pos.mpr (Real.cosh_pos _))
  nlinarith [mul_pos (mul_pos (by positivity : 0 < 2 * (α / (2 * x))) ht_pos)
    (mul_pos hc_pos (by positivity : 0 < α / (2 * x ^ 2)))]
private theorem strictConvexOn_invPeriodFunc {p : ℝ} (hp : 1 < p) (J : ℝ) :
    StrictConvexOn ℝ (Ioi 0) (invPeriodFunc p J) := by
  refine ⟨convex_Ioi 0, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have hx₁0 : 0 < x₁ := hx₁; have hx₂0 : 0 < x₂ := hx₂; simp only [smul_eq_mul, invPeriodFunc]
  let g₁ : ℝ → ℝ := fun α ↦ laplaceWeight p α * (x₁ * Real.tanh (α / (2 * x₁)))
  let g₂ : ℝ → ℝ := fun α ↦ laplaceWeight p α * (x₂ * Real.tanh (α / (2 * x₂)))
  let gc : ℝ → ℝ := fun α ↦
    laplaceWeight p α * ((a * x₁ + b * x₂) * Real.tanh (α / (2 * (a * x₁ + b * x₂))))
  have hint1 : IntegrableOn g₁ (Ioi 0) := integrableOn_invPeriod_kernel hp hx₁0
  have hint2 : IntegrableOn g₂ (Ioi 0) := integrableOn_invPeriod_kernel hp hx₂0
  have hintc : IntegrableOn gc (Ioi 0) :=
    integrableOn_invPeriod_kernel hp (by positivity : 0 < a * x₁ + b * x₂)
  have hint_lin : IntegrableOn (fun α ↦ a * g₁ α + b * g₂ α) (Ioi 0) :=
    (hint1.const_mul a).add (hint2.const_mul b)
  have hpos_int : 0 < ∫ α : ℝ in Ioi 0, (gc α - (a * g₁ α + b * g₂ α)) :=
    setIntegral_Ioi_pos (hintc.sub hint_lin) fun α hα ↦ by
      have hconc := (strictConcaveOn_mul_tanh_div hα).2 hx₁ hx₂ hne ha hb hab
      simp only [smul_eq_mul] at hconc; dsimp only [gc, g₁, g₂]
      nlinarith [mul_pos (laplaceWeight_pos (p := p) hα) (sub_pos.mpr hconc)]
  have hlin_eq : (∫ α : ℝ in Ioi 0, (gc α - (a * g₁ α + b * g₂ α))) = (∫ α : ℝ in Ioi 0, gc α) -
      (a * (∫ α : ℝ in Ioi 0, g₁ α) + b * (∫ α : ℝ in Ioi 0, g₂ α)) := by
    rw [integral_sub hintc hint_lin, show (∫ α : ℝ in Ioi 0, a * g₁ α + b * g₂ α) =
      (∫ α : ℝ in Ioi 0, a * g₁ α) + ∫ α : ℝ in Ioi 0, b * g₂ α from
      integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul, integral_const_mul]
  rw [hlin_eq] at hpos_int; dsimp only [gc, g₁, g₂] at hpos_int
  have hG : 0 < 4 / Real.Gamma p := div_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith))
  have haff : constantStateEnergyPerSite p J + 2 * (a * x₁ + b * x₂) * J =
      a * (constantStateEnergyPerSite p J + 2 * x₁ * J) +
        b * (constantStateEnergyPerSite p J + 2 * x₂ * J) := by
    linear_combination -constantStateEnergyPerSite p J * hab
  nlinarith [mul_pos hG hpos_int]
private theorem strictConvexOn_three_points {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    f x₂ < ((x₃ - x₂) / (x₃ - x₁)) * f x₁ + ((x₂ - x₁) / (x₃ - x₁)) * f x₃ := by
  have hden : 0 < x₃ - x₁ := by linarith
  have ha : 0 < (x₃ - x₂) / (x₃ - x₁) := div_pos (by linarith) hden
  have hb : 0 < (x₂ - x₁) / (x₃ - x₁) := div_pos (by linarith) hden
  have h := hf.2 hx₁ (hx₁.trans (h12.trans h23)) (h12.trans h23).ne ha hb
    (by field_simp [hden.ne']; ring)
  rwa [show ((x₃ - x₂) / (x₃ - x₁)) • x₁ + ((x₂ - x₁) / (x₃ - x₁)) • x₃ = x₂ by
    simp only [smul_eq_mul]; field_simp [hden.ne']; ring, smul_eq_mul, smul_eq_mul] at h
private theorem exists_strict_convex_comb {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ f x₂ < a * f x₁ + b * f x₃ := by
  have hden : 0 < x₃ - x₁ := by linarith
  exact ⟨(x₃ - x₂) / (x₃ - x₁), (x₂ - x₁) / (x₃ - x₁), div_pos (by linarith) hden,
    div_pos (by linarith) hden, by field_simp [hden.ne']; ring,
    strictConvexOn_three_points hf hx₁ h12 h23⟩

/-- Existence of a period `h ≥ 1` with strictly lower energy per site than the constant state
whenever `1 < p ≤ 2` or `2 < p` and `J < 2 * criticalFerroCoupling p`. -/
theorem periodicEnergyPerSite_exists_lt_const {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) :
    ∃ h : ℕ, 0 < h ∧ periodicEnergyPerSite p J h < constantStateEnergyPerSite p J := by
  have hG_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos (by linarith)
  suffices hex : ∃ h : ℕ, 0 < h ∧
      J < (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, laplaceWeight p α * Real.tanh (α * h / 2) by
    obtain ⟨h, hh, hlt⟩ := hex; refine ⟨h, hh, ?_⟩; dsimp only [laplaceWeight] at hlt
    rw [periodicEnergyPerSite_eq_integral hp J hh, ← constantStateEnergyPerSite_def]
    nlinarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 / h) (sub_neg.mpr hlt)]
  rcases hregime with hp2 | ⟨hp2, hJ⟩
  · have htanh_pos : 0 < Real.tanh (1 / 2) := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
    let c : ℝ := (2 / Real.Gamma p) * (Real.exp (-1) * Real.tanh (1 / 2))
    obtain ⟨h, hh1, hbig⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity : 0 < c)).eventually_gt_atTop J)).exists
    refine ⟨h, hh1, hbig.trans_le ?_⟩; have hinv_pos : (0 : ℝ) < 1 / (h : ℝ) := by positivity
    have hinv_le1 : (1 / (h : ℝ)) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hh1)
    have hint_sub : IntegrableOn (fun α : ℝ ↦ (Real.exp (-1) * Real.tanh (1 / 2)) * α⁻¹)
        (Ioc (1 / (h : ℝ)) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_le1]
      refine (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ ?_) continuousOn_id).const_mul _
      rw [uIcc_of_le hinv_le1] at hx; simp only [id_eq]; linarith [hx.1]
    have hint_full : IntegrableOn (fun α : ℝ ↦ laplaceWeight p α * Real.tanh (α * h / 2)) (Ioi 0) :=
      integrableOn_periodic_tanh_kernel hp hh1
    have hsub_Ioi : Ioc (1 / (h : ℝ)) 1 ⊆ Ioi 0 :=
      Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hinv_pos.le)
    have hmono1 : (∫ α : ℝ in Ioc (1 / (h : ℝ)) 1, (Real.exp (-1) * Real.tanh (1 / 2)) * α⁻¹) ≤
        ∫ α : ℝ in Ioc (1 / (h : ℝ)) 1, laplaceWeight p α * Real.tanh (α * h / 2) := by
      refine setIntegral_mono_on hint_sub (hint_full.mono_set hsub_Ioi) measurableSet_Ioc fun α hα ↦
        ?_
      have hα0 : 0 < α := hinv_pos.trans hα.1; have h_rpow : α ≤ α ^ (p - 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hα0 hα.2 (by linarith : p - 1 ≤ 1)
      have h_den0 : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hw_ge : Real.exp (-1) * α⁻¹ ≤ laplaceWeight p α := by
        dsimp only [laplaceWeight]; rw [le_div_iff₀ (sq_pos_of_pos h_den0)]
        have h1 : Real.exp (-1) * α⁻¹ * (1 - Real.exp (-α)) ^ 2 ≤ Real.exp (-1) * α⁻¹ * α ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.add_one_le_exp (-α)]) (by positivity)
        have h2 : Real.exp (-1) * α⁻¹ * α ^ 2 = α * Real.exp (-1) := by field_simp [hα0.ne']
        exact (h1.trans_eq h2).trans (mul_le_mul h_rpow (Real.exp_le_exp.mpr (by linarith [hα.2]))
          (Real.exp_pos _).le (Real.rpow_nonneg hα0.le _))
      have ht_ge : Real.tanh (1 / 2) ≤ Real.tanh (α * h / 2) := Real.tanh_strictMono.monotone
        (by linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < h)).mp hα.1.le])
      rw [show (Real.exp (-1) * Real.tanh (1 / 2)) * α⁻¹ =
          (Real.exp (-1) * α⁻¹) * Real.tanh (1 / 2) by ring]
      exact mul_le_mul hw_ge ht_ge htanh_pos.le (laplaceWeight_pos hα0).le
    have hle := hmono1.trans <| setIntegral_mono_set hint_full
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ by
        have hα0 : 0 < α := hα; exact mul_nonneg (laplaceWeight_pos hα0).le
          (Real.tanh_nonneg (by positivity)))) (Eventually.of_forall fun _ hα ↦ hsub_Ioi hα)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hinv_le1,
      integral_inv_of_pos hinv_pos zero_lt_one, one_div_one_div] at hle
    simpa [c, mul_assoc] using mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / Real.Gamma p)
  · have hint_tend : Tendsto
        (fun h : ℕ ↦ ∫ α : ℝ in Ioi 0, laplaceWeight p α * Real.tanh (α * h / 2))
        atTop (nhds (∫ α : ℝ in Ioi 0, laplaceWeight p α)) :=
      tendsto_integral_filter_of_dominated_convergence (laplaceWeight p)
        (by filter_upwards [eventually_gt_atTop 0] with h hh
            exact (integrableOn_periodic_tanh_kernel hp hh).aestronglyMeasurable)
        (by filter_upwards [eventually_gt_atTop 0] with h _
            refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ ?_)
            have hα0 : 0 < α := hα; have hw := (laplaceWeight_pos (p := p) hα0).le
            rw [Real.norm_of_nonneg (mul_nonneg hw (Real.tanh_nonneg (by positivity)))]
            nlinarith [tanh_lt_one (α * h / 2)]) (integrableOn_criticalFerroCoupling_kernel hp2)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ by
          have hα0 : 0 < α := hα; have htop : Tendsto (fun h : ℕ ↦ α * (h : ℝ) / 2) atTop atTop :=
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < α / 2)).congr
              fun _ ↦ by ring
          simpa using (Real.tendsto_tanh_atTop.comp htop).const_mul (laplaceWeight p α)))
    have heq : (2 / Real.Gamma p) * (∫ α : ℝ in Ioi 0, laplaceWeight p α) =
        2 * criticalFerroCoupling p := by
      rw [criticalFerroCoupling_def]; dsimp only [laplaceWeight]; ring
    have htend : Tendsto (fun h : ℕ ↦ (2 / Real.Gamma p) *
        ∫ α : ℝ in Ioi 0, laplaceWeight p α * Real.tanh (α * h / 2))
        atTop (nhds (2 * criticalFerroCoupling p)) := by
      simpa [heq] using hint_tend.const_mul (2 / Real.Gamma p)
    exact ((eventually_gt_atTop 0).and (htend.eventually (lt_mem_nhds hJ))).exists

/-- Minimizer characterization in the modulated regime (`J < 2 * criticalFerroCoupling p`):
the `h`-periodic energy per site `e(h)` attains its global minimum on `{h : ℕ | 0 < h}` at most
two consecutive integers `h*` and `h* + 1`. -/
theorem periodicEnergyPerSite_minimizers {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) : ∃ hStar : ℕ, 0 < hStar ∧
      (∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h) ∧
      (∀ h : ℕ, 0 < h → periodicEnergyPerSite p J h ≤ periodicEnergyPerSite p J hStar →
        h = hStar ∨ h = hStar + 1) := by
  obtain ⟨h₀, hh₀, hlt₀⟩ := periodicEnergyPerSite_exists_lt_const hp hregime
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp <|
    (tendsto_periodicEnergyPerSite_atTop hp J).eventually (lt_mem_nhds hlt₀)
  let H : ℕ := max h₀ H₀; let S : Finset ℕ := Finset.Icc 1 H
  have hh₀_mem : h₀ ∈ S := Finset.mem_Icc.mpr ⟨hh₀, le_max_left _ _⟩
  obtain ⟨h₁, hh₁_mem, hh₁_min⟩ := S.exists_min_image (periodicEnergyPerSite p J) ⟨h₀, hh₀_mem⟩
  let M : Finset ℕ := S.filter fun h ↦ periodicEnergyPerSite p J h ≤ periodicEnergyPerSite p J h₁
  have hM_ne : M.Nonempty := ⟨h₁, Finset.mem_filter.mpr ⟨hh₁_mem, le_rfl⟩⟩
  let hStar : ℕ := M.min' hM_ne; have hhStar_M : hStar ∈ M := Finset.min'_mem M hM_ne
  have hhStar_le1 : periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h₁ :=
    (Finset.mem_filter.mp hhStar_M).2
  have hhStar_pos : 0 < hStar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hhStar_M).1).1
  have hglobal : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if hhH : h ≤ H then hhStar_le1.trans (hh₁_min h (Finset.mem_Icc.mpr ⟨hh, hhH⟩))
      else (hhStar_le1.trans (hh₁_min h₀ hh₀_mem)).trans
        (hH₀ h ((le_max_right h₀ H₀).trans (by omega))).le
  refine ⟨hStar, hhStar_pos, hglobal, fun h hh hle ↦ ?_⟩; have hhH : h ≤ H := by
    by_contra hnot; linarith [hglobal h₀ hh₀, hH₀ h ((le_max_right h₀ H₀).trans (by omega))]
  have hge : hStar ≤ h :=
    Finset.min'_le M h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh, hhH⟩, hle.trans hhStar_le1⟩)
  by_contra hne_pair; rw [not_or] at hne_pair
  obtain ⟨a, b, ha, _, hab, hsc⟩ := exists_strict_convex_comb (strictConvexOn_invPeriodFunc hp J)
    (by positivity : (0 : ℝ) < 1 / h)
    (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (Nat.succ_pos hStar))
      (by exact_mod_cast (by omega : hStar + 1 < h)))
    (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hhStar_pos)
      (by exact_mod_cast Nat.lt_succ_self hStar))
  rw [← periodicEnergyPerSite_eq_invPeriodFunc hp J (by omega : 0 < hStar + 1),
    ← periodicEnergyPerSite_eq_invPeriodFunc hp J hh,
    ← periodicEnergyPerSite_eq_invPeriodFunc hp J hhStar_pos] at hsc
  have hcomb_le : a * periodicEnergyPerSite p J h + b * periodicEnergyPerSite p J hStar ≤
      (a + b) * periodicEnergyPerSite p J hStar := by
    nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
  rw [hab, one_mul] at hcomb_le; linarith [hglobal (hStar + 1) (by omega)]

/-- Corollary of `periodicEnergyPerSite_minimizers` under `0 < J` and
`J < criticalFerroCoupling p`. -/
theorem periodicEnergyPerSite_minimizers_of_lt_critical {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < criticalFerroCoupling p)) : ∃ hStar : ℕ, 0 < hStar ∧
      (∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h) ∧
      (∀ h : ℕ, 0 < h → periodicEnergyPerSite p J h ≤ periodicEnergyPerSite p J hStar →
        h = hStar ∨ h = hStar + 1) := by
  exact periodicEnergyPerSite_minimizers hp <|
    hregime.imp id fun ⟨hp2, hJp⟩ ↦ ⟨hp2, by linarith [hJ.trans hJp]⟩

/-- When `hStar` is the unique minimizer of `e(h)`, there is a strictly positive uniform energy
gap `δ > 0` separating `e(hStar)` from both `e_∞` and `e(h)` for all `h ≠ hStar`. -/
theorem exists_periodicEnergyPerSite_gap {p J : ℝ} {hStar : ℕ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) (hhStar : 0 < hStar)
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h) :
    ∃ δ : ℝ, 0 < δ ∧ periodicEnergyPerSite p J hStar + δ ≤ constantStateEnergyPerSite p J ∧
      ∀ h : ℕ, 0 < h → h ≠ hStar →
        periodicEnergyPerSite p J hStar + δ ≤ periodicEnergyPerSite p J h := by
  obtain ⟨h₁, hh₁, hmin₁, _⟩ := periodicEnergyPerSite_minimizers hp hregime
  have heq₁ : h₁ = hStar := by by_contra hne; linarith [hmin₁ hStar hhStar, huniq h₁ hh₁ hne]
  subst heq₁; obtain ⟨h₀, hh₀, hlt₀⟩ := periodicEnergyPerSite_exists_lt_const hp hregime
  have hlt_inf := (hmin₁ h₀ hh₀).trans_lt hlt₀
  let δ₀ : ℝ := (constantStateEnergyPerSite p J - periodicEnergyPerSite p J h₁) / 2
  have hδ₀_pos : 0 < δ₀ := div_pos (sub_pos.mpr hlt_inf) zero_lt_two
  have hmid : periodicEnergyPerSite p J h₁ + δ₀ < constantStateEnergyPerSite p J := by
    dsimp only [δ₀]; linarith
  obtain ⟨H, hH⟩ := eventually_atTop.mp <|
    (tendsto_periodicEnergyPerSite_atTop hp J).eventually (lt_mem_nhds hmid)
  let T : Finset ℕ := (Finset.Icc 1 (max (h₁ + 1) H)).erase h₁
  obtain ⟨h₂, hh₂T, hh₂_min⟩ := T.exists_min_image (periodicEnergyPerSite p J)
    ⟨h₁ + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_max_left _ _⟩⟩⟩
  let δ₁ : ℝ := periodicEnergyPerSite p J h₂ - periodicEnergyPerSite p J h₁
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr (huniq h₂
    (Finset.mem_Icc.mp (Finset.mem_erase.mp hh₂T).2).1 (Finset.mem_erase.mp hh₂T).1)
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, by linarith [min_le_left δ₀ δ₁], fun h hh hne ↦ ?_⟩
  by_cases hhH : h ≤ max (h₁ + 1) H
  · have hle := hh₂_min h (Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨hh, hhH⟩⟩)
    dsimp only [δ₁]; linarith [min_le_right δ₀ δ₁]
  · linarith [min_le_left δ₀ δ₁, hH h ((le_max_right (h₁ + 1) H).trans (by omega))]

/-- Strict monotonicity in the ferromagnetic-dominated regime (`2 * criticalFerroCoupling p ≤ J`):
for `2 < p` and `2 * J_p ≤ J`, `periodicEnergyPerSite p J` is strictly decreasing on
`{h : ℕ | 0 < h}`. -/
theorem periodicEnergyPerSite_strictAntiOn_of_ge {p J : ℝ} (hp : 2 < p)
    (hJ : 2 * criticalFerroCoupling p ≤ J) :
    StrictAntiOn (periodicEnergyPerSite p J) {h : ℕ | 0 < h} := by
  have hp1 : 1 < p := by linarith
  have hgt_const : ∀ x : ℝ, 0 < x → constantStateEnergyPerSite p J < invPeriodFunc p J x := by
    intro x hx; have hint_w : IntegrableOn (fun α ↦ laplaceWeight p α * x) (Ioi 0) :=
      (integrableOn_criticalFerroCoupling_kernel hp).mul_const x
    have hint_t := integrableOn_invPeriod_kernel (p := p) hp1 hx
    have hpos_diff : 0 < ∫ α : ℝ in Ioi 0,
        (laplaceWeight p α * x - laplaceWeight p α * (x * Real.tanh (α / (2 * x)))) :=
      setIntegral_Ioi_pos (hint_w.sub hint_t) fun α hα ↦ by
        nlinarith [mul_pos (mul_pos (laplaceWeight_pos (p := p) hα) hx)
          (sub_pos.mpr (tanh_lt_one (α / (2 * x))))]
    rw [integral_sub hint_w hint_t, integral_mul_const] at hpos_diff
    have hG : 0 < 4 / Real.Gamma p := div_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith))
    have heq : (4 / Real.Gamma p) * ((∫ α : ℝ in Ioi 0, laplaceWeight p α) * x) =
        4 * x * criticalFerroCoupling p := by
      rw [criticalFerroCoupling_def]; dsimp only [laplaceWeight]; ring
    dsimp only [invPeriodFunc]; nlinarith [mul_pos hG hpos_diff]
  intro h₁ hh₁ h₂ hh₂ hlt; have hh₁0 : 0 < h₁ := hh₁; have hh₂0 : 0 < h₂ := hh₂
  rw [periodicEnergyPerSite_eq_invPeriodFunc hp1 J hh₁0,
    periodicEnergyPerSite_eq_invPeriodFunc hp1 J hh₂0]
  let x₁ : ℝ := 1 / (h₂ : ℝ); let x₂ : ℝ := 1 / (h₁ : ℝ); have hx₁ : 0 < x₁ := by positivity
  have hx₁₂ : x₁ < x₂ := one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hh₁0) (Nat.cast_lt.mpr hlt)
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂; let ε : ℕ → ℝ := fun n ↦ x₁ / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hx₁ (by positivity)
  have hε_tend0 : Tendsto ε atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ ((x₂ - x₁) / (x₂ - ε n)) * invPeriodFunc p J (ε n) +
      ((x₁ - ε n) / (x₂ - ε n)) * invPeriodFunc p J x₂) atTop
      (nhds (((x₂ - x₁) / (x₂ - 0)) * constantStateEnergyPerSite p J +
        ((x₁ - 0) / (x₂ - 0)) * invPeriodFunc p J x₂)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.sub hε_tend0) (by linarith)).mul
      ((tendsto_invPeriodFunc_nhdsWithin_zero hp1 J).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hε_tend0, Eventually.of_forall hε_pos⟩))).add
      (((tendsto_const_nhds.sub hε_tend0).div (tendsto_const_nhds.sub hε_tend0) (by linarith)).mul
        tendsto_const_nhds)
  have hle_lim : invPeriodFunc p J x₁ ≤
      ((x₂ - x₁) / x₂) * constantStateEnergyPerSite p J + (x₁ / x₂) * invPeriodFunc p J x₂ := by
    simpa [sub_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun n ↦
        (strictConvexOn_three_points (strictConvexOn_invPeriodFunc hp1 J) (hε_pos n)
          (div_lt_self hx₁ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hx₁₂).le)
  have hsum : ((x₂ - x₁) / x₂) * invPeriodFunc p J x₂ + (x₁ / x₂) * invPeriodFunc p J x₂ =
      invPeriodFunc p J x₂ := by field_simp [hx₂.ne']; ring
  linarith [mul_lt_mul_of_pos_left (hgt_const x₂ hx₂) (div_pos (by linarith) hx₂ :
    0 < (x₂ - x₁) / x₂)]

private noncomputable def apZeta (p d N : ℝ) : ℝ := ∑' m : ℕ, 1 / (d + (m : ℝ) * N) ^ p
private theorem tanh_half_eq_exp_neg (u : ℝ) :
    Real.tanh (u / 2) = (1 - Real.exp (-u)) / (1 + Real.exp (-u)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp [(by positivity : (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 ≠ 0),
    (by positivity : 1 + Real.exp (-u) ≠ 0)]; linear_combination 2 * he
private theorem exp_neg_mul_nat (α : ℝ) (n : ℕ) :
    Real.exp (-α * (n : ℝ)) = Real.exp (-α) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
private theorem periodicEnergyPerSite_eq_apZeta {p : ℝ} (hp : 1 < p) (J : ℝ) {h m : ℕ}
    (hh : 0 < h) (c : Fin m → ℝ)
    (hpoly : ∀ q : ℝ, q * (1 - q ^ h) ^ 2 = (1 - q) ^ 2 * ∑ k : Fin m, c k * q ^ (k.val + 1)) :
    periodicEnergyPerSite p J h = constantStateEnergyPerSite p J + (2 / (h : ℝ)) *
      (J - 2 * ∑ k : Fin m, c k * apZeta p ((k.val : ℝ) + 1) (2 * (h : ℝ))) := by
  have hG_pos : 0 < Real.Gamma p := Real.Gamma_pos_of_pos (by linarith)
  have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hint : (∫ α : ℝ in Ioi 0,
        (α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) * Real.tanh (α * h / 2)) =
      Real.Gamma p * ∑ k : Fin m, c k * apZeta p ((k.val : ℝ) + 1) (2 * (h : ℝ)) := by
    have hlin : (∫ α : ℝ in Ioi 0, ∑ k : Fin m, c k *
          (α ^ (p - 1) * Real.exp (-α * ((k.val : ℝ) + 1)) /
            (1 - Real.exp (-α * (2 * (h : ℝ)))))) =
        Real.Gamma p * ∑ k : Fin m, c k * apZeta p ((k.val : ℝ) + 1) (2 * (h : ℝ)) := by
      rw [integral_finsetSum Finset.univ fun k _ ↦
        (integrableOn_rpow_exp_div_one_sub hp (by positivity) h2h).const_mul (c k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlap := tsum_inv_add_mul_eq_integral hp (by positivity : 0 < (k.val : ℝ) + 1) h2h
      have hlap' : (∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * ((k.val : ℝ) + 1)) /
          (1 - Real.exp (-α * (2 * (h : ℝ))))) =
          Real.Gamma p * apZeta p ((k.val : ℝ) + 1) (2 * (h : ℝ)) := by
        rw [apZeta, hlap, mul_inv_cancel_left₀ hG_pos.ne']
      rw [integral_const_mul, hlap']; ring
    rw [← hlin]; refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
    have hα0 : 0 < α := hα; set q : ℝ := Real.exp (-α); have hq0 : 0 < q := Real.exp_pos (-α)
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα0)
    have hqh : q ^ h < 1 := pow_lt_one₀ hq0.le hq1 hh.ne'
    have hq2h : q ^ (2 * h) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have htanh : Real.tanh (α * (h : ℝ) / 2) = (1 - q ^ h) / (1 + q ^ h) := by
      rw [tanh_half_eq_exp_neg, show -(α * (h : ℝ)) = -α * (h : ℝ) by ring, exp_neg_mul_nat]
    have hexpN : Real.exp (-α * (2 * (h : ℝ))) = q ^ (2 * h) := by
      rw [show (2 * (h : ℝ)) = ((2 * h : ℕ) : ℝ) by push_cast; ring, exp_neg_mul_nat]
    have hexpk : ∀ k : Fin m, Real.exp (-α * ((k.val : ℝ) + 1)) = q ^ (k.val + 1) := fun k ↦ by
      rw [show ((k.val : ℝ) + 1) = ((k.val + 1 : ℕ) : ℝ) by push_cast; ring, exp_neg_mul_nat]
    rw [htanh]; simp_rw [hexpN, hexpk]
    have hsq : (1 + q ^ h) * (1 - q ^ h) = 1 - q ^ (2 * h) := by
      rw [show 2 * h = h * 2 by ring, pow_mul]; ring
    calc (α ^ (p - 1) * q / (1 - q) ^ 2) * ((1 - q ^ h) / (1 + q ^ h))
        = α ^ (p - 1) * (q * (1 - q ^ h) ^ 2) / ((1 - q) ^ 2 * (1 - q ^ (2 * h))) := by
          rw [← hsq]; field_simp [sub_ne_zero.mpr hq1.ne', (by positivity : 1 + q ^ h ≠ 0),
            sub_ne_zero.mpr hqh.ne']
      _ = α ^ (p - 1) * ((1 - q) ^ 2 * ∑ k : Fin m, c k * q ^ (k.val + 1)) /
            ((1 - q) ^ 2 * (1 - q ^ (2 * h))) := by rw [hpoly q]
      _ = (α ^ (p - 1) * ∑ k : Fin m, c k * q ^ (k.val + 1)) / (1 - q ^ (2 * h)) := by
          field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hq1.ne'), sub_ne_zero.mpr hq2h.ne']
      _ = ∑ k : Fin m, c k * (α ^ (p - 1) * q ^ (k.val + 1) / (1 - q ^ (2 * h))) := by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [periodicEnergyPerSite_eq_integral hp J hh, ← constantStateEnergyPerSite_def, hint,
    ← mul_assoc, div_mul_cancel₀ _ hG_pos.ne']

/-- Counterexample to decreasing monotonicity for `J > J_p`: at `p = 3` and `J = 2`, we have
`2 < 3`, `0 < 2`, and `criticalFerroCoupling 3 < 2` (since `J_3 = π^2 / 6 < 2`), yet
`e(1) < e(h)` for some `h > 1` so `e` is not decreasing. -/
theorem lemma_eh_counterexample : (2 : ℝ) < 3 ∧ (0 : ℝ) < 2 ∧ criticalFerroCoupling 3 < 2 ∧
    ∃ h : ℕ, 1 < h ∧ periodicEnergyPerSite 3 2 1 < periodicEnergyPerSite 3 2 h := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [criticalFerroCoupling_three]; nlinarith [Real.pi_pos, Real.pi_lt_d2]
  · have htail : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ (3 : ℝ)) :=
      ((Real.summable_one_div_nat_add_rpow 1 3).mpr (by norm_num)).congr fun _ ↦ by
        rw [abs_of_pos (by positivity)]
    have hsumm : Summable (fun m : ℕ ↦ 1 / (1 + (m : ℝ) * 2) ^ (3 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
        rcases m with _ | m; · simp
        · exact one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by norm_num))) htail
    have hfin := hsumm.sum_le_tsum (Finset.range 3) (fun _ _ ↦ by positivity)
    have hval : (∑ m ∈ Finset.range 3, 1 / (1 + (m : ℝ) * 2) ^ (3 : ℝ)) = 3527 / 3375 := by
      simp [Finset.sum_range_succ]; norm_num
    have he1 := periodicEnergyPerSite_eq_apZeta (p := 3) (by norm_num) 2 (h := 1) (m := 1)
      (by norm_num) ![1] fun q ↦ by
        simp only [Fin.sum_univ_one, Fin.val_zero, Matrix.cons_val_zero]; ring
    simp only [Fin.sum_univ_one, Fin.val_zero, Matrix.cons_val_zero] at he1
    norm_num at he1; dsimp only [apZeta] at he1
    have he1_lt : periodicEnergyPerSite 3 2 1 < constantStateEnergyPerSite 3 2 := by linarith
    exact ((eventually_gt_atTop 1).and
      ((tendsto_periodicEnergyPerSite_atTop (by norm_num : (1 : ℝ) < 3) 2).eventually
        (lt_mem_nhds he1_lt))).exists
private def finModNatEquiv (M : ℕ) (hM : 0 < M) : Fin M × ℕ ≃ ℕ where
  toFun q := q.2 * M + q.1.val; invFun n := ⟨⟨n % M, Nat.mod_lt n hM⟩, n / M⟩
  left_inv := fun ⟨r, m⟩ ↦ Prod.ext
    (Fin.ext (by dsimp only; rw [Nat.mul_comm m M, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))
    (by dsimp only; rw [Nat.mul_comm m M, Nat.mul_add_div hM, Nat.div_eq_of_lt r.isLt, add_zero])
  right_inv n := by dsimp only; rw [Nat.mul_comm (n / M) M, Nat.div_add_mod]
private theorem apZeta_two_one_one : apZeta 2 1 1 = Real.pi ^ 2 / 6 := by
  dsimp only [apZeta]; rw [show (fun m : ℕ ↦ 1 / (1 + (m : ℝ) * 1) ^ (2 : ℝ)) =
    fun m : ℕ ↦ 1 / ((m + 1 : ℝ) ^ 2) by ext m; rw [Real.rpow_two]; ring_nf,
    hasSum_inv_nat_add_one_sq.tsum_eq]
private theorem apZeta_two_scale {c d N : ℝ} (hc : 0 < c) (hd : 0 < d) (hN : 0 < N) :
    apZeta 2 (c * d) (c * N) = (1 / c ^ 2) * apZeta 2 d N := by
  dsimp only [apZeta]; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  have hpos := add_pos_of_pos_of_nonneg hd (mul_nonneg (Nat.cast_nonneg m) hN.le)
  rw [show c * d + (m : ℝ) * (c * N) = c * (d + (m : ℝ) * N) by ring,
    Real.mul_rpow hc.le hpos.le, Real.rpow_two c]; field_simp [hc.ne']
private theorem apZeta_two_mod_sum {M : ℕ} (hM : 0 < M) :
    (∑ r : Fin M, apZeta 2 ((r.val : ℝ) + 1) M) = Real.pi ^ 2 / 6 := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ) ^ 2)
  have hprod : Summable (fun q : Fin M × ℕ ↦ g (finModNatEquiv M hM q)) :=
    (finModNatEquiv M hM).summable_iff.mpr hasSum_inv_nat_add_one_sq.summable
  have hsplit : (∑' n : ℕ, g n) = ∑ r : Fin M, ∑' m : ℕ, g (m * M + r.val) := by
    rw [← (finModNatEquiv M hM).tsum_eq g, hprod.tsum_prod, tsum_fintype]; rfl
  refine (Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ ?_).trans
    (hsplit.symm.trans hasSum_inv_nat_add_one_sq.tsum_eq)
  dsimp only [apZeta, g]; rw [Real.rpow_two]; congr 2; push_cast; ring
private theorem p2_J2_small_lt : periodicEnergyPerSite 2 2 2 < periodicEnergyPerSite 2 2 1 ∧
    periodicEnergyPerSite 2 2 2 < periodicEnergyPerSite 2 2 3 := by
  have h11 := apZeta_two_one_one; have hm (M : ℕ) (hM : 0 < M := by norm_num) :=
    apZeta_two_mod_sum hM
  have hm2 := hm 2; have hm3 := hm 3; have hm4 := hm 4; have hm6 := hm 6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    add_zero] at hm2 hm3 hm4 hm6; norm_num at hm2 hm3 hm4 hm6
  have sc (c d N : ℝ) (hc : 0 < c := by norm_num) (hd : 0 < d := by norm_num)
      (hN : 0 < N := by norm_num) := apZeta_two_scale hc hd hN
  have h22 := sc 2 1 1; have h24 := sc 2 1 2; have h44 := sc 4 1 1; have h33 := sc 3 1 1
  have h26 := sc 2 1 3; have h46 := sc 2 2 3; have h36 := sc 3 1 2; have h66 := sc 6 1 1
  norm_num at h22 h24 h44 h33 h26 h46 h36 h66
  have he_const : constantStateEnergyPerSite 2 2 = Real.pi ^ 2 / 3 - 2 := by
    rw [constantStateEnergyPerSite_def, show (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (2 : ℝ))) =
      fun n : ℕ ↦ 1 / (1 + (n : ℝ) * 1) ^ (2 : ℝ) by ext n; ring_nf]
    dsimp only [apZeta] at h11; rw [h11]; ring
  have ev {h m : ℕ} (c : Fin m → ℝ) (hh : 0 < h := by norm_num)
      (hp : ∀ q : ℝ, q * (1 - q ^ h) ^ 2 = (1 - q) ^ 2 * ∑ k : Fin m, c k * q ^ (k.val + 1) := by
        intro q; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
          Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]; ring) :=
    periodicEnergyPerSite_eq_apZeta (p := 2) (by norm_num) 2 hh c hp
  have u1 := ev (h := 1) ![1]; have u2 := ev (h := 2) ![1, 2, 1]
  have u3 := ev (h := 3) ![1, 2, 3, 2, 1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, he_const] at u1 u2 u3; norm_num at u1 u2 u3
  have he1 : periodicEnergyPerSite 2 2 1 = 2 - Real.pi ^ 2 / 6 := by linarith
  have he2 : periodicEnergyPerSite 2 2 2 = -Real.pi ^ 2 / 24 := by linarith
  have he3 : periodicEnergyPerSite 2 2 3 = -2 / 3 + 5 * Real.pi ^ 2 / 162 := by linarith
  exact ⟨by rw [he2, he1]; nlinarith [Real.pi_pos, Real.pi_lt_d2],
    by rw [he2, he3]; nlinarith [Real.pi_gt_d2]⟩

/-- For `p = 2` and `J = 2`, `h* = 2` is the unique minimizer of `periodicEnergyPerSite 2 2` on
`{h : ℕ | 0 < h}`. -/
theorem unique_minimizer_p2_J2 :
    ∀ h : ℕ, 0 < h → h ≠ 2 → periodicEnergyPerSite 2 2 2 < periodicEnergyPerSite 2 2 h := by
  obtain ⟨hlt21, hlt23⟩ := p2_J2_small_lt; intro h hh hne2
  rcases lt_trichotomy h 2 with hlt2 | rfl | hgt2
  · exact (show h = 1 by omega) ▸ hlt21
  · exact (hne2 rfl).elim
  · by_cases hh3 : h = 3; · subst hh3; exact hlt23
    · obtain ⟨a, b, ha, hb, hab, hsc⟩ := exists_strict_convex_comb
        (strictConvexOn_invPeriodFunc (by norm_num : (1 : ℝ) < 2) 2)
        (by positivity : (0 : ℝ) < 1 / h)
        (one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 3 < h)))
        (by norm_num : (1 / (3 : ℝ)) < 1 / 2)
      rw [show (1 / (3 : ℝ)) = 1 / ((3 : ℕ) : ℝ) by norm_num,
        show (1 / (2 : ℝ)) = 1 / ((2 : ℕ) : ℝ) by norm_num,
        ← periodicEnergyPerSite_eq_invPeriodFunc (by norm_num) 2 (by norm_num : 0 < 3),
        ← periodicEnergyPerSite_eq_invPeriodFunc (by norm_num) 2 hh,
        ← periodicEnergyPerSite_eq_invPeriodFunc (by norm_num) 2 (by norm_num : 0 < 2)] at hsc
      have hsum3 : (a + b) * periodicEnergyPerSite 2 2 3 = periodicEnergyPerSite 2 2 3 := by
        rw [hab, one_mul]
      have hmul : a * periodicEnergyPerSite 2 2 3 < a * periodicEnergyPerSite 2 2 h := by
        linarith [mul_lt_mul_of_pos_left hlt23 hb]
      exact hlt23.trans (lt_of_mul_lt_mul_left hmul ha.le)

end Papers.arxiv_2503_16230
end
