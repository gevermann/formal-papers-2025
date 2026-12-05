module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moein Khalighi, Leo Lahti, Faïçal Ndaïrou,
   Peter Rashkov, Delfim F. M. Torres, "Fractional modelling of COVID-19 transmission
   incorporating asymptomatic and super-spreader individuals", arXiv:2501.03428 (v1),
   https://arxiv.org/abs/2501.03428, DOI: https://doi.org/10.1016/j.mbs.2024.109373. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Incommensurate Caputo Fractional Derivatives and Generalized Fractional Gronwall Inequality

Formalizes Definition 2.1 and Lemma 2.2 of Section 2
(`\label{sec:propersties}`, lines 156–207) of Khalighi, Lahti, Ndaïrou, Rashkov, and Torres
(2025), *Fractional modelling of COVID-19 transmission incorporating asymptomatic and
super-spreader individuals* (`arXiv:2501.03428v1`), under standard Lean axioms.

## Main declarations

- `incommensurateCaputoDeriv`, `incommensurateCaputoDeriv_apply_eq_integral`,
  `incommensurateCaputoDeriv_apply_eq_intervalIntegral`, `gamma_one_sub_eq_integral`,
  `sum_mul_incommensurateCaputoDeriv_eq_caputoDeriv_sum`,
  `tendsto_incommensurateCaputoDeriv_nhdsLT_one`.
- `fractional_gronwall_inequality_series`, `fractional_gronwall_inequality`,
  `gronwallAmplification`, `fractional_gronwall_const_forcing`,
  `eq_zero_of_fractional_gronwall_zero`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff Nat NNReal Topology

namespace Papers.arxiv_2501_03428

/-! ### 1. Incommensurate Caputo Fractional Derivative on $\mathbb{R}^n$ -/

section IncommensurateCaputo
variable {n : ℕ}
/-- The incommensurate left-sided Caputo fractional derivative ${}^{\mathrm{C}} D^{(\alpha_i)}
x(t)$ of orders $\alpha : \mathrm{Fin}\,n \to \mathbb{R}$ anchored at $0$ for $x : \mathbb{R} \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
noncomputable def incommensurateCaputoDeriv (α : Fin n → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ MeasureTheory.caputoDeriv (α i) 0 (fun s ↦ x s i) t)
/-- Definitional unfolding of `incommensurateCaputoDeriv`. -/
theorem incommensurateCaputoDeriv_def (α : Fin n → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    incommensurateCaputoDeriv α x t =
      WithLp.toLp 2 (fun i ↦ MeasureTheory.caputoDeriv (α i) 0 (fun s ↦ x s i) t) := rfl
/-- Componentwise evaluation of `incommensurateCaputoDeriv`. -/
@[simp, grind =]
theorem incommensurateCaputoDeriv_apply (α : Fin n → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    incommensurateCaputoDeriv α x t i =
      MeasureTheory.caputoDeriv (α i) 0 (fun s ↦ x s i) t := rfl
/-- Integral representation of the $i$-th component of `incommensurateCaputoDeriv`:
$({}^{\mathrm{C}} D^{(\alpha)} x(t))_i = \frac{1}{\Gamma(1 - \alpha_i)} \int_{(0, t)} (t -
s)^{-\alpha_i} x_i'(s)\,\mathrm{d}s$. -/
theorem incommensurateCaputoDeriv_apply_eq_integral (α : Fin n → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    incommensurateCaputoDeriv α x t i = (Real.Gamma (1 - α i))⁻¹ *
        ∫ s in Ioo 0 t, (t - s) ^ (-α i) * deriv (fun u ↦ x u i) s := by
  rw [incommensurateCaputoDeriv_apply, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [show 1 - α i - 1 = -α i by ring, smul_eq_mul, div_eq_inv_mul, mul_assoc]
/-- Interval-integral representation of the $i$-th component of `incommensurateCaputoDeriv` for $t
\ge 0$ (line 176). -/
theorem incommensurateCaputoDeriv_apply_eq_intervalIntegral (α : Fin n → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    incommensurateCaputoDeriv α x t i = (Real.Gamma (1 - α i))⁻¹ *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-α i) * deriv (fun u ↦ x u i) s := by
  rw [incommensurateCaputoDeriv_apply_eq_integral, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]
/-- Euler Gamma integral identity for $\alpha < 1$ (line 179): $\Gamma(1 - \alpha) = \int_{(0,
\infty)} t^{-\alpha} \exp(-t)\,\mathrm{d}t$. -/
theorem gamma_one_sub_eq_integral {α : ℝ} (hα : α < 1) :
    Real.Gamma (1 - α) = ∫ t in Ioi (0 : ℝ), t ^ (-α) * Real.exp (-t) := by
  rw [Real.Gamma_eq_integral (sub_pos.mpr hα)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show 1 - α - 1 = -α by ring, mul_comm]
/-- For $t \le 0$, `incommensurateCaputoDeriv α x t = 0`. -/
@[grind =]
theorem incommensurateCaputoDeriv_of_nonpos (α : Fin n → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≤ 0) :
    incommensurateCaputoDeriv α x t = 0 := by
  ext i
  rw [incommensurateCaputoDeriv_apply, PiLp.zero_apply, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_of_le ht]
/-- At the initial time $t = 0$, `incommensurateCaputoDeriv α x 0 = 0`. -/
@[simp, grind =]
theorem incommensurateCaputoDeriv_zero_time (α : Fin n → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    incommensurateCaputoDeriv α x 0 = 0 := incommensurateCaputoDeriv_of_nonpos α x le_rfl
/-- The incommensurate Caputo fractional derivative of a constant trajectory vanishes. -/
@[simp]
theorem incommensurateCaputoDeriv_const (α : Fin n → ℝ) (c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    incommensurateCaputoDeriv α (fun _ ↦ c) t = 0 := by
  ext i; simp [incommensurateCaputoDeriv_apply]
/-- The incommensurate Caputo fractional derivative of the zero trajectory vanishes. -/
@[simp, grind =]
theorem incommensurateCaputoDeriv_zero (α : Fin n → ℝ) (t : ℝ) :
    incommensurateCaputoDeriv α (0 : ℝ → EuclideanSpace ℝ (Fin n)) t = 0 :=
  incommensurateCaputoDeriv_const α 0 t
/-- `incommensurateCaputoDeriv` commutes with negation. -/
@[simp, grind =]
theorem incommensurateCaputoDeriv_neg (α : Fin n → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    incommensurateCaputoDeriv α (-x) t = -incommensurateCaputoDeriv α x t := by
  ext i
  change MeasureTheory.caputoDeriv (α i) 0 (-(fun s ↦ x s i)) t = _
  rw [← MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDerivOrder_neg,
    MeasureTheory.caputoDerivOrder_one, PiLp.neg_apply, incommensurateCaputoDeriv_apply]
/-- `incommensurateCaputoDeriv` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem incommensurateCaputoDeriv_const_smul (α : Fin n → ℝ) (c : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    incommensurateCaputoDeriv α (c • x) t = c • incommensurateCaputoDeriv α x t := by
  ext i
  change MeasureTheory.caputoDeriv (α i) 0 (c • fun s ↦ x s i) t = _
  rw [← MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDerivOrder_const_smul,
    MeasureTheory.caputoDerivOrder_one, PiLp.smul_apply, smul_eq_mul,
    incommensurateCaputoDeriv_apply, smul_eq_mul]
/-- `incommensurateCaputoDeriv α x t` depends only on the values of `x` on `(0, t)`. -/
theorem incommensurateCaputoDeriv_congr (α : Fin n → ℝ)
    {x y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (h : EqOn x y (Ioo 0 t)) :
    incommensurateCaputoDeriv α x t = incommensurateCaputoDeriv α y t := by
  ext i
  rw [incommensurateCaputoDeriv_apply, incommensurateCaputoDeriv_apply,
    ← MeasureTheory.caputoDerivOrder_one, ← MeasureTheory.caputoDerivOrder_one]
  exact MeasureTheory.caputoDerivOrder_congr fun s hs ↦ congrArg (fun v ↦ v i) (h hs)
/-- Additivity of `incommensurateCaputoDeriv` on trajectories differentiable on `(0, t)` with
Riemann–Liouville integrable derivatives. -/
theorem incommensurateCaputoDeriv_add (α : Fin n → ℝ) {x y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx_diff : ∀ i, ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ (fun u ↦ x u i) s)
    (hy_diff : ∀ i, ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ (fun u ↦ y u i) s)
    (hx_int : ∀ i, MeasureTheory.RiemannLiouvilleIntegrable (1 - α i) 0 (deriv (fun u ↦ x u i)) t)
    (hy_int : ∀ i, MeasureTheory.RiemannLiouvilleIntegrable (1 - α i) 0
      (deriv (fun u ↦ y u i)) t) :
    incommensurateCaputoDeriv α (x + y) t =
      incommensurateCaputoDeriv α x t + incommensurateCaputoDeriv α y t := by
  ext i
  simp only [incommensurateCaputoDeriv_apply, Pi.add_apply, PiLp.add_apply,
    MeasureTheory.caputoDeriv_def]
  rw [← MeasureTheory.riemannLiouvilleIntegral_add (hx_int i) (hy_int i)]
  exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
    deriv_add (hx_diff i s hs) (hy_diff i s hs)
private lemma riemannLiouvilleIntegrable_deriv_sum
    {α₀ : ℝ} {s : Finset (Fin n)} (b : Fin n → ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx_diff : ∀ i ∈ s, ∀ u ∈ Ioo 0 t, DifferentiableAt ℝ (fun r ↦ x r i) u)
    (hx_int : ∀ i ∈ s, MeasureTheory.RiemannLiouvilleIntegrable (1 - α₀) 0
      (deriv (fun r ↦ x r i)) t) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α₀) 0
      (deriv (fun r ↦ ∑ i ∈ s, b i * x r i)) t := by
  have hsum_int : ∀ s' : Finset (Fin n),
      (∀ i ∈ s', MeasureTheory.RiemannLiouvilleIntegrable (1 - α₀) 0 (deriv (fun r ↦ x r i)) t) →
      MeasureTheory.RiemannLiouvilleIntegrable (1 - α₀) 0
        (fun u ↦ ∑ i ∈ s', b i * deriv (fun r ↦ x r i) u) t := by
    intro s'
    classical
    induction s' using Finset.induction_on with
    | empty => intro _; exact MeasureTheory.riemannLiouvilleIntegrable_zero (1 - α₀) 0 t
    | @insert j s' hj ih =>
      intro hint'
      have hj_int := (hint' j (Finset.mem_insert_self j s')).smul (b j)
      have hs'_int := ih fun i hi ↦ hint' i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert hj] using hj_int.add hs'_int
  have h1 := hsum_int s hx_int
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1 ⊢
  refine h1.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  dsimp only; congr 1
  exact (HasDerivAt.fun_sum fun i hi ↦
    (hx_diff i hi u hu).hasDerivAt.const_mul (b i)).deriv.symm
/-- **Commensurate linear-combination identity for `incommensurateCaputoDeriv`**: if $\alpha_i =
\alpha_0$ for all $i \in s$, and each coordinate $u \mapsto x(u)_i$ ($i \in s$) is differentiable
on $(0, t)$ with Riemann–Liouville integrable derivative of order $1 - \alpha_0$, then $\sum_{i
\in s} b_i ({}^{\mathrm{C}} D^{(\alpha)} x(t))_i = {}^{\mathrm{C}} D_{0^+}^{\alpha_0} (\sum_{i \in
s} b_i x_i)(t)$. -/
theorem sum_mul_incommensurateCaputoDeriv_eq_caputoDeriv_sum
    {α : Fin n → ℝ} {α₀ : ℝ} {s : Finset (Fin n)} (b : Fin n → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hα : ∀ i ∈ s, α i = α₀)
    (hx_diff : ∀ i ∈ s, ∀ u ∈ Ioo 0 t, DifferentiableAt ℝ (fun r ↦ x r i) u)
    (hx_int : ∀ i ∈ s, MeasureTheory.RiemannLiouvilleIntegrable (1 - α₀) 0
      (deriv (fun r ↦ x r i)) t) :
    ∑ i ∈ s, b i * incommensurateCaputoDeriv α x t i =
      MeasureTheory.caputoDeriv α₀ 0 (fun r ↦ ∑ i ∈ s, b i * x r i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MeasureTheory.caputoDeriv_const]
  | @insert j s hj ih =>
    have hα_j : α j = α₀ := hα j (Finset.mem_insert_self j s)
    have hα_s : ∀ i ∈ s, α i = α₀ := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have hdiff_j := hx_diff j (Finset.mem_insert_self j s)
    have hdiff_s : ∀ i ∈ s, ∀ u ∈ Ioo 0 t, DifferentiableAt ℝ (fun r ↦ x r i) u :=
      fun i hi ↦ hx_diff i (Finset.mem_insert_of_mem hi)
    have hint_j := hx_int j (Finset.mem_insert_self j s)
    have hint_s : ∀ i ∈ s, MeasureTheory.RiemannLiouvilleIntegrable (1 - α₀) 0
        (deriv (fun r ↦ x r i)) t := fun i hi ↦ hx_int i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, ih hα_s hdiff_s hint_s]
    simp_rw [Finset.sum_insert hj]
    rw [incommensurateCaputoDeriv_apply, hα_j, MeasureTheory.caputoDeriv_def,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    have hterm_j : b j * MeasureTheory.riemannLiouvilleIntegral (1 - α₀) 0
        (deriv (fun r ↦ x r j)) t =
        MeasureTheory.riemannLiouvilleIntegral (1 - α₀) 0 (b j • deriv (fun r ↦ x r j)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    have hint_sum_s := riemannLiouvilleIntegrable_deriv_sum b hdiff_s hint_s
    rw [hterm_j, ← MeasureTheory.riemannLiouvilleIntegral_add (hint_j.smul (b j)) hint_sum_s]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd_j := (hdiff_j u hu).hasDerivAt.const_mul (b j)
    have hd_s : HasDerivAt (fun r ↦ ∑ i ∈ s, b i * x r i)
        (deriv (fun r ↦ ∑ i ∈ s, b i * x r i) u) u := (DifferentiableAt.fun_sum fun i hi ↦
        (hdiff_s i hi u hu).const_mul (b i)).hasDerivAt
    exact (hd_j.add hd_s).deriv.symm
/-- Commensurate linear-combination identity for $C^1$ trajectories on $[0, t]$ with $\alpha_0 <
1$. -/
theorem sum_mul_incommensurateCaputoDeriv_eq_caputoDeriv_sum_of_contDiffOn
    {α : Fin n → ℝ} {α₀ : ℝ} {s : Finset (Fin n)} (b : Fin n → ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hα₀ : α₀ < 1) (hα : ∀ i ∈ s, α i = α₀)
    (hx : ∀ i ∈ s, ContDiffOn ℝ 1 (fun r ↦ x r i) (Icc 0 t)) :
    ∑ i ∈ s, b i * incommensurateCaputoDeriv α x t i =
      MeasureTheory.caputoDeriv α₀ 0 (fun r ↦ ∑ i ∈ s, b i * x r i) t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [incommensurateCaputoDeriv_of_nonpos α x ht, MeasureTheory.caputoDeriv_def,
      MeasureTheory.riemannLiouvilleIntegral_of_le ht]
  · refine sum_mul_incommensurateCaputoDeriv_eq_caputoDeriv_sum b hα
      (fun i hi u hu ↦ ((hx i hi).differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds hu.1 hu.2)) (fun i hi ↦ ?_)
    have hcont := (hx i hi).continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
    have hint := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα₀) hcont
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint ⊢
    refine hint.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
/-- **Order-$1$ limit for `incommensurateCaputoDeriv`** (line 187): for $t > 0$ and a trajectory
$x$ whose $i$-th component has continuous derivative on $[0, t]$, as $\gamma \to 1^-$,
$({}^{\mathrm{C}} D^{(\alpha[i \mapsto \gamma])} x(t))_i \to x_i'(t)$. -/
theorem tendsto_incommensurateCaputoDeriv_update_nhdsLT_one
    (α : Fin n → ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (i : Fin n)
    (ht : 0 < t) (hx : ContinuousOn (deriv (fun s ↦ x s i)) (Icc 0 t)) :
    Tendsto (fun γ : ℝ ↦ incommensurateCaputoDeriv (Function.update α i γ) x t i)
      (𝓝[<] (1 : ℝ)) (𝓝 (deriv (fun s ↦ x s i) t)) := by
  simpa [incommensurateCaputoDeriv_apply] using
    MeasureTheory.tendsto_caputoDeriv_nhdsLT_one ht hx
/-- **Order-$1$ limit for `incommensurateCaputoDeriv` along $\alpha_i \to 1^-$** (line 187). -/
theorem tendsto_incommensurateCaputoDeriv_nhdsLT_one
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (i : Fin n)
    (ht : 0 < t) (hx : ContinuousOn (deriv (fun s ↦ x s i)) (Icc 0 t)) :
    Tendsto (fun α : Fin n → ℝ ↦ incommensurateCaputoDeriv α x t i)
      (Filter.comap (fun α : Fin n → ℝ ↦ α i) (𝓝[<] (1 : ℝ))) (𝓝 (deriv (fun s ↦ x s i) t)) :=
  (MeasureTheory.tendsto_caputoDeriv_nhdsLT_one ht hx).comp tendsto_comap

end IncommensurateCaputo

/-! ### 2. Generalized Fractional Gronwall Inequality (Lemma 2.2) -/

section FractionalGronwall
private lemma fractionalGronwallTerm_sub_right (α w : ℝ) (k : ℕ) (t s a : ℝ) :
    MeasureTheory.fractionalGronwallTerm α w k (t - a) (s - a) =
      MeasureTheory.fractionalGronwallTerm α w k t s := by
  simp only [MeasureTheory.fractionalGronwallTerm_def, sub_sub_sub_cancel_right]
private lemma fractionalGronwallSeries_sub_right (α w t s a : ℝ) :
    MeasureTheory.fractionalGronwallSeries α w (t - a) (s - a) =
      MeasureTheory.fractionalGronwallSeries α w t s := by
  simp only [MeasureTheory.fractionalGronwallSeries_def, fractionalGronwallTerm_sub_right]
/-- Interval integrability of `(T - s)^γ * p s` for `γ > -1` and `p` continuous on `[0, T]`. -/
theorem intervalIntegrable_sub_rpow_mul_of_continuousOn {γ T : ℝ} {p : ℝ → ℝ}
    (hγ : -1 < γ) (hT : 0 ≤ T) (hp : ContinuousOn p (Icc 0 T)) :
    IntervalIntegrable (fun s ↦ (T - s) ^ γ * p s) volume 0 T := by
  have hrl : MeasureTheory.RiemannLiouvilleIntegrable (γ + 1) 0 p T :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith) hp
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
  have hmul : IntegrableOn
      (fun s ↦ Real.Gamma (γ + 1) * (((T - s) ^ (γ + 1 - 1) / Real.Gamma (γ + 1)) • p s))
      (Ioo 0 T) volume := hrl.const_mul (Real.Gamma (γ + 1))
  have hG : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  refine hmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [add_sub_cancel_right, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hG]
/-- **Generalized fractional Gronwall inequality on $[a, b)$** (`\label{thm:gronwall}`, series
kernel form): if $\alpha > 0$, $p, u : \mathbb{R} \to \mathbb{R}$ are non-negative and continuous
on $[a, b]$, $q : \mathbb{R} \to \mathbb{R}$ is non-negative and non-decreasing on $[a, b)$, and
$u(t) \le p(t) + q(t) \int_a^t (t - s)^{\alpha - 1} u(s)\,\mathrm{d}s$ for all $t \in [a, b)$,
then for all $t \in [a, b)$, $u(t) \le p(t) + \int_a^t
\mathrm{fractionalGronwallSeries}\,\alpha\,(q(t))\,t\,s \cdot p(s)\,\mathrm{d}s$. -/
theorem fractional_gronwall_inequality_series {α a b : ℝ} {p u q : ℝ → ℝ} (hα : 0 < α)
    (hp_cont : ContinuousOn p (Icc a b)) (hu_cont : ContinuousOn u (Icc a b))
    (hp_nn : ∀ t ∈ Icc a b, 0 ≤ p t) (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hq_nn : ∀ t ∈ Ico a b, 0 ≤ q t) (hq_mono : MonotoneOn q (Ico a b))
    (hstep : ∀ t ∈ Ico a b, u t ≤ p t + q t * ∫ s in a..t, (t - s) ^ (α - 1) * u s)
    {t : ℝ} (ht : t ∈ Ico a b) :
    u t ≤ p t +
      ∫ s in a..t, MeasureTheory.fractionalGronwallSeries α (q t) t s * p s := by
  let T : ℝ := t - a
  have hT : 0 ≤ T := sub_nonneg.mpr ht.1
  have hsub_co : MapsTo (fun r : ℝ ↦ r + a) (Icc 0 T) (Ico a b) :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
  have hsub_cc : MapsTo (fun r : ℝ ↦ r + a) (Icc 0 T) (Icc a b) :=
    fun r hr ↦ Ico_subset_Icc_self (hsub_co hr)
  let p₀ : ℝ → ℝ := fun r ↦ p (r + a)
  let u₀ : ℝ → ℝ := fun r ↦ u (r + a)
  let q₀ : ℝ → ℝ := fun r ↦ q (r + a)
  have hp₀_cont : ContinuousOn p₀ (Icc 0 T) :=
    hp_cont.comp (continuous_id.add continuous_const).continuousOn hsub_cc
  have hu₀_cont : ContinuousOn u₀ (Icc 0 T) :=
    hu_cont.comp (continuous_id.add continuous_const).continuousOn hsub_cc
  have hp₀_nn : ∀ s ∈ Ioc 0 T, 0 ≤ p₀ s :=
    fun s hs ↦ hp_nn (s + a) (hsub_cc (Ioc_subset_Icc_self hs))
  have hu₀_nn : ∀ s ∈ Ioc 0 T, 0 ≤ u₀ s :=
    fun s hs ↦ hu_nn (s + a) (hsub_cc (Ioc_subset_Icc_self hs))
  have hq₀_nn : ∀ s ∈ Icc 0 T, 0 ≤ q₀ s := fun s hs ↦ hq_nn (s + a) (hsub_co hs)
  have hq₀_mono : MonotoneOn q₀ (Icc 0 T) :=
    fun r hr s hs _ ↦ hq_mono (hsub_co hr) (hsub_co hs) (by linarith)
  have h0 : u₀ 0 ≤ p₀ 0 := by simpa [u₀, p₀] using hstep a ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hstep₀ : ∀ r ∈ Ioc 0 T,
      u₀ r ≤ p₀ r + q₀ r * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u₀ s := by
    intro r hr
    have h1 := hstep (r + a) (hsub_co (Ioc_subset_Icc_self hr))
    have hshift : ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u₀ s =
        ∫ u_var in a..(r + a), (r + a - u_var) ^ (α - 1) * u u_var := by
      have hc := intervalIntegral.integral_comp_sub_right
        (fun s ↦ (r - s) ^ (α - 1) * u₀ s) a (a := a) (b := r + a)
      simp only [sub_self, add_sub_cancel_right] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun u_var _ ↦ ?_
      dsimp only [u₀]; rw [sub_add_cancel, show r - (u_var - a) = r + a - u_var by ring]
    rwa [hshift]
  have hsing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
      IntervalIntegrable
        (fun s ↦ (T - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * p₀ s) volume 0 T := fun k _ ↦ by
    have hkα : 0 < ((k + 1 : ℕ) : ℝ) * α := by positivity
    exact intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) hT hp₀_cont
  have hgr := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable hα hp₀_nn hu₀_nn
    (hp₀_cont.intervalIntegrable_of_Icc hT) (hu₀_cont.intervalIntegrable_of_Icc hT)
    hq₀_nn hq₀_mono h0 hstep₀ ⟨hT, le_rfl⟩ hsing
  have hTa : T + a = t := sub_add_cancel t a
  have hint_shift : ∫ s in (0 : ℝ)..T,
      MeasureTheory.fractionalGronwallSeries α (q₀ T) T s * p₀ s =
      ∫ s in a..t, MeasureTheory.fractionalGronwallSeries α (q t) t s * p s := by
    have hc := intervalIntegral.integral_comp_sub_right
      (fun s ↦ MeasureTheory.fractionalGronwallSeries α (q t) T s * p₀ s) a (a := a) (b := t)
    simp only [sub_self] at hc
    dsimp only [q₀, T] at hgr ⊢
    rw [hTa, ← hc]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [p₀]; rw [sub_add_cancel, fractionalGronwallSeries_sub_right]
  dsimp only [u₀, p₀] at hgr; rw [hTa] at hgr; rwa [hint_shift] at hgr
/-- **Generalized fractional Gronwall inequality on $[a, b)$** (`\label{thm:gronwall}`, Lemma
2.2): if $u(t) \le p(t) + q(t) \int_a^t (t - s)^{\alpha - 1} u(s)\,\mathrm{d}s$ on $[a, b)$, then
$u(t) \le p(t) + \int_a^t \left(\sum_{n = 0}^\infty \frac{(q(t)\Gamma(\alpha))^{n + 1}}{\Gamma((n
+ 1)\alpha)} (t - s)^{(n + 1)\alpha - 1} p(s)\right)\,\mathrm{d}s$ for all $t \in [a, b)$. -/
theorem fractional_gronwall_inequality {α a b : ℝ} {p u q : ℝ → ℝ} (hα : 0 < α)
    (hp_cont : ContinuousOn p (Icc a b)) (hu_cont : ContinuousOn u (Icc a b))
    (hp_nn : ∀ t ∈ Icc a b, 0 ≤ p t) (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hq_nn : ∀ t ∈ Ico a b, 0 ≤ q t) (hq_mono : MonotoneOn q (Ico a b))
    (hstep : ∀ t ∈ Ico a b, u t ≤ p t + q t * ∫ s in a..t, (t - s) ^ (α - 1) * u s)
    {t : ℝ} (ht : t ∈ Ico a b) :
    u t ≤ p t +
      ∫ s in a..t, (∑' n : ℕ,
          (q t * Real.Gamma α) ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) * α) *
            (t - s) ^ (((n + 1 : ℕ) : ℝ) * α - 1) * p s) := by
  refine (fractional_gronwall_inequality_series hα hp_cont hu_cont hp_nn hu_nn hq_nn
    hq_mono hstep ht).trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [MeasureTheory.fractionalGronwallSeries_def, ← tsum_mul_right]; rfl
/-- The fractional Gronwall amplification factor $K_{\alpha, q_0}(t) = 1 + \int_0^t
\sum_{n=0}^\infty \frac{(q_0 \Gamma(\alpha))^{n+1}}{\Gamma((n+1)\alpha)} (t - s)^{(n+1)\alpha -
1}\,\mathrm{d}s$ appearing in lines 309–316 of the proof of Theorem 2.3. -/
noncomputable def gronwallAmplification (α q₀ t : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..t, MeasureTheory.fractionalGronwallSeries α q₀ t s
/-- Definitional unfolding of `gronwallAmplification`. -/
theorem gronwallAmplification_def (α q₀ t : ℝ) :
    gronwallAmplification α q₀ t =
      1 + ∫ s in (0 : ℝ)..t, MeasureTheory.fractionalGronwallSeries α q₀ t s := rfl
/-- Closed-form Mittag–Leffler evaluation of `gronwallAmplification`: for $\alpha > 0$, $q_0 \ge
0$, and $t \ge 0$, $K_{\alpha, q_0}(t) = E_{\alpha, 1}(q_0 \Gamma(\alpha) t^\alpha)$. -/
theorem gronwallAmplification_eq_mittagLeffler {α q₀ t : ℝ}
    (hα : 0 < α) (hq₀ : 0 ≤ q₀) (ht : 0 ≤ t) :
    gronwallAmplification α q₀ t =
      Real.mittagLeffler α 1 (q₀ * Real.Gamma α * t ^ α) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [gronwallAmplification_def, intervalIntegral.integral_same, add_zero,
      Real.zero_rpow hα.ne', mul_zero, Real.mittagLeffler_zero, Real.Gamma_one, inv_one]
  · simpa [gronwallAmplification_def, Real.Gamma_one] using
      MeasureTheory.integral_fractionalGronwallSeries_mul_rpow (β := α) (γ := 1)
        (w := q₀) (t := t) hα zero_lt_one hq₀ ht_pos
/-- For $\alpha > 0$, $q_0 \ge 0$, and $t \ge 0$, `1 ≤ gronwallAmplification α q₀ t`. -/
theorem one_le_gronwallAmplification {α q₀ t : ℝ} (hα : 0 < α) (hq₀ : 0 ≤ q₀) (ht : 0 ≤ t) :
    1 ≤ gronwallAmplification α q₀ t := by
  rw [gronwallAmplification_def, intervalIntegral.integral_of_le ht]
  have hnn : 0 ≤ ∫ s in Ioc 0 t, MeasureTheory.fractionalGronwallSeries α q₀ t s :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      MeasureTheory.fractionalGronwallSeries_nonneg hα hq₀ hs.2
  linarith
/-- Monotonicity of `gronwallAmplification α q₀` on $[0, \infty)$ for $\alpha > 0$ and $q_0 \ge
0$. -/
theorem gronwallAmplification_mono {α q₀ t₁ t₂ : ℝ}
    (hα : 0 < α) (hq₀ : 0 ≤ q₀) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    gronwallAmplification α q₀ t₁ ≤ gronwallAmplification α q₀ t₂ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans h12
  rw [gronwallAmplification_eq_mittagLeffler hα hq₀ ht₁,
    gronwallAmplification_eq_mittagLeffler hα hq₀ ht₂]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  refine MeasureTheory.mittagLeffler_mono_of_nonneg hα zero_lt_one (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₁ h12 hα.le) (by positivity)
/-- **Constant-forcing fractional Gronwall bound on $[0, T]$** (lines 300–317): if $\alpha > 0$,
$C_0 \ge 0$, $q_0 \ge 0$, and $u : \mathbb{R} \to \mathbb{R}$ is non-negative and continuous on
$[0, T]$ satisfying $u(t) \le C_0 + q_0 \int_0^t (t - s)^{\alpha - 1} u(s)\,\mathrm{d}s$ on $[0,
T]$, then $u(t) \le \mathrm{gronwallAmplification}\,\alpha\,q_0\,t \cdot C_0$ on $[0, T]$. -/
theorem fractional_gronwall_const_forcing {α T C₀ q₀ : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α) (hC₀ : 0 ≤ C₀) (hq₀ : 0 ≤ q₀) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hstep : ∀ t ∈ Icc 0 T, u t ≤ C₀ + q₀ * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ≤ gronwallAmplification α q₀ t * C₀ := by
  have hsing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * α < 1 →
      IntervalIntegrable
        (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * α - 1) * C₀) volume 0 t := fun k _ ↦ by
    have hkα : 0 < ((k + 1 : ℕ) : ℝ) * α := by positivity
    exact intervalIntegrable_sub_rpow_mul_of_continuousOn (by linarith) ht.1 continuousOn_const
  have h0 : u 0 ≤ C₀ := by simpa using hstep 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hgr := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable (a := fun _ ↦ C₀)
    (g := fun _ ↦ q₀) hα (fun _ _ ↦ hC₀) (fun s hs ↦ hu_nn s (Ioc_subset_Icc_self hs))
    intervalIntegrable_const (hu_cont.intervalIntegrable_of_Icc (ht.1.trans ht.2))
    (fun _ _ ↦ hq₀) monotoneOn_const h0 (fun r hr ↦ hstep r (Ioc_subset_Icc_self hr))
    ht hsing
  rw [intervalIntegral.integral_mul_const] at hgr
  simpa [gronwallAmplification_def, add_mul, one_mul] using hgr
/-- **Fractional Gronwall uniqueness corollary**: if $\alpha > 0$, $q_0 \ge 0$, and $u :
\mathbb{R} \to \mathbb{R}$ is non-negative and continuous on $[0, T]$ satisfying $u(t) \le q_0
\int_0^t (t - s)^{\alpha - 1} u(s)\,\mathrm{d}s$ on $[0, T]$, then $u(t) = 0$ for all $t \in [0,
T]$. -/
theorem eq_zero_of_fractional_gronwall_zero {α T q₀ : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α) (hq₀ : 0 ≤ q₀) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hstep : ∀ t ∈ Icc 0 T, u t ≤ q₀ * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = 0 := by
  have hle := fractional_gronwall_const_forcing (C₀ := 0) hα le_rfl hq₀ hu_cont hu_nn
    (fun r hr ↦ by simpa using hstep r hr) ht
  rw [mul_zero] at hle
  exact le_antisymm hle (hu_nn t ht)

end FractionalGronwall

end Papers.arxiv_2501_03428
