module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import Papers.arxiv_2512_23317.SpectralBlocks
public import Papers.arxiv_2512_23317.ShiftedNesterovExample

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4.3: Second-Order Equivalence, Essential Rates, and Optimality

Continuation of Section 4.3 (`\eqref{ODEshifted}`, `\eqref{eq:rate:NAGS}`, L870–904) of Ushiyama,
Sato, and Matsuo, *"Essential Convergence Rates of Continuous-Time Models for Optimization
Methods"* (`arXiv:2512.23317`), using only standard Lean axioms:

* `nagsShiftCoord_eq_add_smul_deriv`, `nags_secondOrder_ode_of_id`, and
  `nags_of_secondOrder_ode_id`: bidirectional equivalence between `\eqref{NAGS}` (with
  $\alpha(t) = t$) and `\eqref{ODEshifted}`.
* `nags_rate_convex_asymptotic`: asymptotic $18 \|x_0 - x^\star\|^2 / (7 b \alpha(t)^3)$
  gradient-norm bound for arbitrary `IsTimeRescaling α` via shifted Lyapunov energy.
* `nags_essentialRate_convex_le`, `nags_essentialRate_convex_gt`, `isWorstCaseRate_nags_le`,
  `isWorstCaseRate_nags_gt`, and `nags_optimal_b`: essential worst-case rates in both
  $b \le 2 / \sqrt{L}$ and $b > 2 / \sqrt{L}$ regimes and unique optimality at $b = 2 / \sqrt{L}$
  with rate $9 L^2 \|x_0 - x^\star\|^2 / (7 t^3)$.

## Source correspondence

* `arxiv.tex` Section 1 (`\eqref{ODEshifted}`, `\eqref{eq:rate:NAGS}`, L182–187) & Section 4.3
  (L870–904): `nagsShiftCoord_eq_add_smul_deriv`, `nags_secondOrder_ode_of_id`,
  `nags_of_secondOrder_ode_id`, `nags_rate_convex_asymptotic`, `nags_essentialRate_convex_le`,
  `nags_essentialRate_convex_gt`, `isWorstCaseRate_nags_le`, `isWorstCaseRate_nags_gt`,
  `nags_optimal_b`.

## Formalization Notes

* `arxiv.tex` L873 prints `‖x₀ - xStar‖` missing `^2` (contrast L186), and even with `^2`, the
  finite-time inequality `∀ t > 0` fails on $\mathcal{S}_{0, L}$ (repaired asymptotically in
  `nags_rate_convex_asymptotic`; finite-time counterexample in
  `Papers.arxiv_2512_23317.ShiftedNesterovCounterexample`).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_23317

/-! ### 1. Calculus helpers -/

section Helpers

variable {E : Type*}

private theorem hasDerivAt_of_isOdeSolution [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ → E} {y₀ : E} {y : ℝ → E} (hy : IsOdeSolution v y₀ y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (v (y t) t) t :=
  ((isOdeSolution_iff.1 hy).2.2 t ht).hasDerivAt (Ioi_mem_nhds ht)

private theorem continuousOn_Ici_of_isOdeSolution [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ → E} {y₀ : E} {y : ℝ → E} (hy : IsOdeSolution v y₀ y) :
    ContinuousOn y (Set.Ici 0) := by
  intro t ht
  rcases (ht : 0 ≤ t).eq_or_lt with rfl | hpos
  · exact (isOdeSolution_iff.1 hy).2.1
  · exact (hasDerivAt_of_isOdeSolution hy hpos).continuousAt.continuousWithinAt

private theorem continuous_of_hasLipschitzGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf.hasFDerivAt x).differentiableAt.continuousAt

private theorem hasDerivAt_comp_hasLipschitzGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ f (x s)) ⟪gradient f (x t), v⟫ t := by
  have h := (hf.hasFDerivAt (x t)).comp_hasDerivAt t hx
  simpa only [Function.comp_def, innerSL_apply_apply] using h

private theorem hasDerivAt_norm_sq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, v⟫) t := by
  have h1 := (hasFDerivAt_quadObj (1 : ℝ) (x t)).comp_hasDerivAt t hx
  have hfun : (quadObj 1 ∘ x) = fun s ↦ (1 / 2 : ℝ) * ‖x s‖ ^ 2 := by
    ext s; simp [quadObj_apply]
  rw [hfun] at h1
  have h2 := h1.const_mul 2
  convert h2 using 1
  · ext s; ring
  · simp [one_smul, innerSL_apply_apply]

private theorem hasDerivAt_fst_of_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E × E} {v : E × E} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun s ↦ (y s).1) v.1 t := by
  have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hy
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using h

private theorem hasDerivAt_snd_of_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E × E} {v : E × E} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun s ↦ (y s).2) v.2 t := by
  have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hy
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using h

private theorem lyapunov_le_of_Icc {V dV : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn V (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt V (dV s) s)
    (hnonpos : ∀ s ∈ Set.Ioo a b, dV s ≤ 0) :
    V b ≤ V a := by
  have hdiff : DifferentiableOn ℝ V (interior (Set.Icc a b)) := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  have hle : ∀ s ∈ interior (Set.Icc a b), deriv V s ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    rw [(hderiv s hs).deriv]
    exact hnonpos s hs
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff hle
    (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

end Helpers

/-! ### 2. Second-order equivalence (`\eqref{ODEshifted}`) -/

section SecondOrderEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along any solution `y = (x, v)` of `nagsVec b α f`, the shifted evaluation point equals
$x(t) + \frac{b}{\dot{\alpha}(t)} \dot{x}(t)$ whenever $\alpha(t) \neq 0$ and
$\dot{\alpha}(t) \neq 0$ (matching L873 and L894). -/
theorem nagsShiftCoord_eq_add_smul_deriv {b : ℝ} {α : ℝ → ℝ} {f : E → ℝ} {y₀ : E × E}
    {y : ℝ → E × E} (hy : IsOdeSolution (nagsVec b α f) y₀ y) {t : ℝ} (ht : 0 < t)
    (hα : α t ≠ 0) (hdα : deriv α t ≠ 0) :
    nagsShiftCoord b (α t) (y t) =
      (y t).1 + (b / deriv α t) • deriv (fun s ↦ (y s).1) t := by
  have hdx : deriv (fun s ↦ (y s).1) t = (2 * deriv α t / α t) • ((y t).2 - (y t).1) := by
    have h := (hasDerivAt_fst_of_prod (hasDerivAt_of_isOdeSolution hy ht)).deriv
    simpa [nagsVec_apply] using h
  rw [nagsShiftCoord_eq_add_smul_sub, hdx, smul_smul]
  have hc : b / deriv α t * (2 * deriv α t / α t) = 2 * b / α t := by
    field_simp [hα, hdα]
  rw [hc]

/-- Equation `\eqref{ODEshifted}` (L870): when $\alpha(t) = t$, any solution `(x, v)` of
`nagsVec b id f` satisfies $\ddot{x}(t) + \frac{3}{t} \dot{x}(t) +
\nabla f(x(t) + b \dot{x}(t)) = 0$ for all `t > 0`. -/
theorem nags_secondOrder_ode_of_id {b : ℝ} {f : E → ℝ} {y₀ : E × E} {y : ℝ → E × E}
    (hy : IsOdeSolution (nagsVec b id f) y₀ y) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s ↦ (y s).1)) t + (3 / t) • deriv (fun s ↦ (y s).1) t +
      gradient f ((y t).1 + b • deriv (fun s ↦ (y s).1) t) = 0 := by
  have hdid : ∀ s : ℝ, deriv (id : ℝ → ℝ) s = 1 := fun s ↦ by
    change deriv (fun u : ℝ ↦ u) s = 1; exact congrFun deriv_id'' s
  have hxy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).1) ((2 / s) • ((y s).2 - (y s).1)) s := by
    intro s hs
    have hdy := hasDerivAt_fst_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    simpa [nagsVec_apply, hdid s] using hdy
  have hvy : ∀ s > 0,
      HasDerivAt (fun u ↦ (y u).2) (-(s / 2) • gradient f (nagsShiftCoord b s (y s))) s := by
    intro s hs
    have hdy := hasDerivAt_snd_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    simpa [nagsVec_apply, nagsShiftCoord_apply, hdid s] using hdy
  have hev : deriv (fun u ↦ (y u).1) =ᶠ[𝓝 t] fun s ↦ (2 / s) • ((y s).2 - (y s).1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hxy s hs).deriv
  have hinv : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / t ^ 2) t := by
    simpa [div_eq_mul_inv, mul_neg, neg_div] using (hasDerivAt_inv ht.ne').const_mul (2 : ℝ)
  have hdiff : HasDerivAt (fun s ↦ (y s).2 - (y s).1)
      (-(t / 2) • gradient f (nagsShiftCoord b t (y t)) - (2 / t) • ((y t).2 - (y t).1)) t :=
    (hvy t ht).sub (hxy t ht)
  have hdd_aux := hinv.smul hdiff
  have hdd : deriv (deriv (fun s ↦ (y s).1)) t =
      (2 / t) • (-(t / 2) • gradient f (nagsShiftCoord b t (y t)) -
        (2 / t) • ((y t).2 - (y t).1)) + (-2 / t ^ 2) • ((y t).2 - (y t).1) := by
    rw [hev.deriv_eq]
    exact hdd_aux.deriv
  have hshift : (y t).1 + b • deriv (fun s ↦ (y s).1) t = nagsShiftCoord b t (y t) := by
    have hs := nagsShiftCoord_eq_add_smul_deriv hy ht ht.ne' (by rw [hdid t]; exact one_ne_zero)
    simpa [hdid t, div_one] using hs.symm
  have hdx : deriv (fun s ↦ (y s).1) t = (2 / t) • ((y t).2 - (y t).1) := (hxy t ht).deriv
  let u : E := (y t).2 - (y t).1
  let g : E := gradient f (nagsShiftCoord b t (y t))
  rw [hshift]
  change deriv (deriv (fun s ↦ (y s).1)) t + (3 / t) • deriv (fun s ↦ (y s).1) t + g = 0
  rw [hdd, hdx]
  change (2 / t) • (-(t / 2) • g - (2 / t) • u) + (-2 / t ^ 2) • u +
      (3 / t) • ((2 / t) • u) + g = 0
  rw [smul_sub, smul_smul, smul_smul, smul_smul]
  have hc1 : (2 / t) * (-(t / 2)) = -1 := by field_simp [ht.ne']
  have hc2 : -((2 / t) * (2 / t)) + (-2 / t ^ 2) + (3 / t) * (2 / t) = 0 := by
    field_simp [ht.ne']; ring
  rw [hc1, neg_smul, one_smul]
  have hcomb : (-g - ((2 / t) * (2 / t)) • u) + (-2 / t ^ 2) • u +
        ((3 / t) * (2 / t)) • u + g =
      (-((2 / t) * (2 / t)) + (-2 / t ^ 2) + (3 / t) * (2 / t)) • u := by
    simp only [sub_eq_add_neg, add_smul, neg_smul]
    abel
  rw [hcomb, hc2, zero_smul]

/-- Converse equivalence for `\eqref{ODEshifted}`: any $C^2((0,\infty))$ solution $x$ of
$\ddot{x} + \frac{3}{t}\dot{x} + \nabla f(x + b \dot{x}) = 0$ with $x(0) = x_0$, right-continuous
at $0$, and $(t / 2)\dot{x}(t) \to 0$ as $t \to 0^+$, lifts via
$v(t) = x(t) + \frac{t}{2}\dot{x}(t)$ (`v(0) = x₀`) to a solution of `nagsVec b id f`. -/
theorem nags_of_secondOrder_ode_id {b : ℝ} {f : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hx0 : x 0 = x₀) (hx_cont : ContinuousWithinAt x (Set.Ici 0) 0)
    (hx_diff : ∀ t > 0, DifferentiableAt ℝ x t)
    (hdx_diff : ∀ t > 0, DifferentiableAt ℝ (deriv x) t)
    (hlim : Tendsto (fun t : ℝ ↦ (t / 2) • deriv x t) (𝓝[>] 0) (𝓝 0))
    (hode : ∀ t > 0, deriv (deriv x) t + (3 / t) • deriv x t +
      gradient f (x t + b • deriv x t) = 0) :
    IsOdeSolution (nagsVec b id f) (x₀, x₀)
      (fun t ↦ (x t, if t = 0 then x₀ else x t + (t / 2) • deriv x t)) := by
  let v : ℝ → E := fun t ↦ if t = 0 then x₀ else x t + (t / 2) • deriv x t
  have hv0 : v 0 = x₀ := by simp [v]
  have hv_pos : ∀ t > 0, v t = x t + (t / 2) • deriv x t := fun t ht ↦ by simp [v, ht.ne']
  have hdid : ∀ s : ℝ, deriv (id : ℝ → ℝ) s = 1 := fun s ↦ by
    change deriv (fun u : ℝ ↦ u) s = 1; exact congrFun deriv_id'' s
  rw [isOdeSolution_iff]
  refine ⟨Prod.ext hx0 hv0, ContinuousWithinAt.prodMk hx_cont ?_, ?_⟩
  · change ContinuousWithinAt v (Set.Ici 0) 0
    rw [ContinuousWithinAt, hv0]
    have hzero : Tendsto v (𝓝[{0}] (0 : ℝ)) (𝓝 x₀) := by
      have heq : v =ᶠ[𝓝[{0}] (0 : ℝ)] fun _ ↦ x₀ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Set.mem_singleton_iff.1 ht, hv0]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
    have hpos : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have hx_right : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        rw [← hx0]; exact hx_cont.mono Set.Ioi_subset_Ici_self
      have hadd : Tendsto (fun t ↦ x t + (t / 2) • deriv x t) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + 0)) :=
        hx_right.add hlim
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hv_pos t ht).symm
    have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, nhdsWithin_union]
    exact hzero.sup hpos
  · intro t ht
    have hdx_t : HasDerivAt x (deriv x t) t := (hx_diff t ht).hasDerivAt
    have hddx_t : HasDerivAt (deriv x) (deriv (deriv x) t) t := (hdx_diff t ht).hasDerivAt
    have hv_ev : v =ᶠ[𝓝 t] fun s ↦ x s + (s / 2) • deriv x s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hv_pos s hs
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have hdv_aux : HasDerivAt (fun s ↦ x s + (s / 2) • deriv x s)
        (deriv x t + ((t / 2) • deriv (deriv x) t + (1 / 2 : ℝ) • deriv x t)) t :=
      hdx_t.add (hhalf.smul hddx_t)
    have hdv : HasDerivAt v (-(t / 2) • gradient f (x t + b • deriv x t)) t := by
      have h1 := hdv_aux.congr_of_eventuallyEq hv_ev
      convert h1 using 1
      have hdd_eq : deriv (deriv x) t =
          -(3 / t) • deriv x t - gradient f (x t + b • deriv x t) := by
        have h0 := hode t ht
        rw [eq_sub_iff_add_eq, neg_smul, eq_neg_iff_add_eq_zero]
        simpa [add_assoc, add_comm, add_left_comm] using h0
      rw [hdd_eq, smul_sub, smul_smul]
      have hc1 : t / 2 * (-(3 / t)) = -(3 / 2) := by field_simp [ht.ne']
      rw [hc1]
      have hcancel : deriv x t + ((-(3 / 2 : ℝ)) • deriv x t -
            (t / 2) • gradient f (x t + b • deriv x t) + (1 / 2 : ℝ) • deriv x t) =
          ((1 : ℝ) + -(3 / 2) + 1 / 2) • deriv x t -
            (t / 2) • gradient f (x t + b • deriv x t) := by
        simp only [add_smul, one_smul]; abel
      rw [hcancel]
      norm_num
    have hfst_eq : (2 * deriv (id : ℝ → ℝ) t / id t) • (v t - x t) = deriv x t := by
      rw [hdid t, id_eq, hv_pos t ht, add_sub_cancel_left, smul_smul]
      have h1 : 2 * 1 / t * (t / 2) = 1 := by field_simp [ht.ne']
      rw [h1, one_smul]
    have hshift_eq : nagsShiftCoord b (id t) (x t, v t) = x t + b • deriv x t := by
      rw [nagsShiftCoord_eq_add_smul_sub, id_eq, hv_pos t ht, add_sub_cancel_left, smul_smul]
      have h1 : 2 * b / t * (t / 2) = b := by field_simp [ht.ne']
      rw [h1]
    have hsnd_eq : -((id t * deriv (id : ℝ → ℝ) t) / 2) •
          gradient f (nagsShiftCoord b (id t) (x t, v t)) =
        -(t / 2) • gradient f (x t + b • deriv x t) := by
      rw [hshift_eq, hdid t, id_eq, mul_one]
    have hraw : HasDerivAt (fun s ↦ (x s, v s))
        (deriv x t, -(t / 2) • gradient f (x t + b • deriv x t)) t := by
      simpa using (hdx_t.hasFDerivAt.prodMk hdv.hasFDerivAt).hasDerivAt
    have hpair : HasDerivAt (fun s ↦ (x s, v s)) (nagsVec b id f (x t, v t) t) t := by
      rwa [nagsVec_apply, hfst_eq, hsnd_eq]
    exact hpair.hasDerivWithinAt

end SecondOrderEquivalence

/-! ### 3. Asymptotic $O(1 / (b \alpha(t)^3))$ rate and optimal choice $b = 2/\sqrt{L}$ -/

section NagsRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem nags_trivial_init_eq_xStar {b L : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    (xStar : E) {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L) (hb : 0 < b) (hmin : IsMinOn f Set.univ xStar)
    (hα : IsTimeRescaling α) (hy : IsOdeSolution (nagsVec b α f) (xStar, xStar) y)
    {t : ℝ} (ht : 0 < t) :
    (y t).1 = xStar ∧ (y t).2 = xStar := by
  have hg_star : gradient f xStar = 0 := by
    have h0 : fderiv ℝ f xStar = 0 :=
      (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    rw [gradient, h0, map_zero]
  let x : ℝ → E := fun s ↦ (y s).1
  let v : ℝ → E := fun s ↦ (y s).2
  let u : ℝ → E := fun s ↦ v s - xStar
  let w : ℝ → E := fun s ↦ v s - x s
  let z : ℝ → E := fun s ↦ nagsShiftCoord b (α s) (y s)
  let E₀ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2 + (α s / 2) * ‖w s‖ ^ 2
  let K : ℝ := L * b + L * α t / 2 + L * (α t) ^ 2 / 2
  let M : ℝ := L * α t + K ^ 2 / 3 + 2 * L * b + L * α t
  let F : ℝ → ℝ := fun s ↦ Real.exp (-M * α s) * E₀ s
  have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hy
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuous_fst.comp_continuousOn hy_cont
  have hv_cont : ContinuousOn v (Set.Ici 0) := continuous_snd.comp_continuousOn hy_cont
  have hE_cont : ContinuousOn E₀ (Set.Ici 0) := by
    refine (continuousOn_const.mul ((hv_cont.sub continuousOn_const).norm.pow 2)).add ?_
    exact (hα.continuousOn.div_const 2).mul ((hv_cont.sub hx_cont).norm.pow 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα.continuousOn)).mul
      hE_cont).mono Set.Icc_subset_Ici_self
  have hF_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ dF : ℝ, HasDerivAt F dF s ∧ dF ≤ 0 := by
    intro s ⟨hs0, hst⟩
    have hαs : 0 < α s := hα.pos_of_pos hs0
    have hdαs : 0 < deriv α s := hα.deriv_pos hs0
    have hα_le : α s ≤ α t := hα.strictMonoOn.monotoneOn hs0.le ht.le hst.le
    have hdy := hasDerivAt_of_isOdeSolution hy hs0
    have hdx : HasDerivAt x ((2 * deriv α s / α s) • w s) s := by
      simpa [nagsVec_apply] using hasDerivAt_fst_of_prod hdy
    have hdv : HasDerivAt v (-((α s * deriv α s) / 2) • gradient f (z s)) s := by
      simpa [nagsVec_apply, z] using hasDerivAt_snd_of_prod hdy
    have hdu : HasDerivAt u (-((α s * deriv α s) / 2) • gradient f (z s)) s :=
      hdv.sub_const xStar
    have hdw : HasDerivAt w
        (-((α s * deriv α s) / 2) • gradient f (z s) - (2 * deriv α s / α s) • w s) s :=
      hdv.sub hdx
    have hd_u2 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖u r‖ ^ 2)
        ⟪u s, -((α s * deriv α s) / 2) • gradient f (z s)⟫ s := by
      simpa [mul_assoc] using (hasDerivAt_norm_sq hdu).const_mul (1 / 2 : ℝ)
    have hd_w2 : HasDerivAt (fun r ↦ ‖w r‖ ^ 2)
        (2 * ⟪w s, -((α s * deriv α s) / 2) • gradient f (z s) -
          (2 * deriv α s / α s) • w s⟫) s :=
      hasDerivAt_norm_sq hdw
    have hdα : HasDerivAt (fun r ↦ α r / 2) (deriv α s / 2) s :=
      (hα.differentiableAt_pos hs0).hasDerivAt.div_const 2
    have hdE : HasDerivAt E₀ (deriv α s *
        (-(3 / 2 : ℝ) * ‖w s‖ ^ 2 - (α s / 2) * ⟪u s, gradient f (z s)⟫ -
          ((α s) ^ 2 / 2) * ⟪w s, gradient f (z s)⟫)) s := by
      convert hd_u2.add (hdα.mul hd_w2) using 1
      rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hαs.ne']
      ring
    have hdexp : HasDerivAt (fun r ↦ Real.exp (-M * α r))
        (Real.exp (-M * α s) * (-M * deriv α s)) s :=
      ((hα.differentiableAt_pos hs0).hasDerivAt.const_mul (-M)).exp
    refine ⟨_, hdexp.mul hdE, ?_⟩
    have hz_eq : z s - xStar = u s + (2 * b / α s - 1) • w s := by
      simp only [z, nagsShiftCoord_eq_add_smul_sub, u, w, x, v]
      rw [sub_smul, one_smul]
      abel
    have hgrad_le : ‖gradient f (z s)‖ ≤ L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖) := by
      have h1 : ‖gradient f (z s)‖ ≤ L * ‖z s - xStar‖ := by
        simpa [hg_star] using hf.hasLipschitzGrad.lipschitz (z s) xStar
      have h2 : ‖z s - xStar‖ ≤ ‖u s‖ + (2 * b / α s + 1) * ‖w s‖ := by
        calc
          ‖z s - xStar‖ = ‖u s + (2 * b / α s - 1) • w s‖ := by rw [hz_eq]
          _ ≤ ‖u s‖ + ‖(2 * b / α s - 1) • w s‖ := norm_add_le _ _
          _ = ‖u s‖ + |2 * b / α s - 1| * ‖w s‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖u s‖ + (2 * b / α s + 1) * ‖w s‖ := by
            gcongr
            rw [abs_le]
            constructor <;> linarith [div_pos (mul_pos two_pos hb) hαs]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL.le)
    have hcs1 : -(α s / 2) * ⟪u s, gradient f (z s)⟫ ≤
        (L * α s / 2) * ‖u s‖ ^ 2 + (L * b + L * α s / 2) * (‖u s‖ * ‖w s‖) := by
      have hinner : -⟪u s, gradient f (z s)⟫ ≤ ‖u s‖ * ‖gradient f (z s)‖ := by
        simpa [inner_neg_left] using real_inner_le_norm (-u s) (gradient f (z s))
      have h1 : -⟪u s, gradient f (z s)⟫ ≤ ‖u s‖ * (L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖)) :=
        hinner.trans (mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg _))
      have hmul : -(α s / 2) * ⟪u s, gradient f (z s)⟫ ≤
          (α s / 2) * (‖u s‖ * (L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖))) := by
        simpa [neg_mul] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α s / 2)
      have heq : (α s / 2) * (‖u s‖ * (L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖))) =
          (L * α s / 2) * ‖u s‖ ^ 2 + (L * b + L * α s / 2) * (‖u s‖ * ‖w s‖) := by
        field_simp [hαs.ne']
      linarith
    have hcs2 : -((α s) ^ 2 / 2) * ⟪w s, gradient f (z s)⟫ ≤
        (L * (α s) ^ 2 / 2) * (‖u s‖ * ‖w s‖) + (L * b * α s + L * (α s) ^ 2 / 2) * ‖w s‖ ^ 2 := by
      have hinner : -⟪w s, gradient f (z s)⟫ ≤ ‖w s‖ * ‖gradient f (z s)‖ := by
        simpa [inner_neg_left] using real_inner_le_norm (-w s) (gradient f (z s))
      have h1 : -⟪w s, gradient f (z s)⟫ ≤ ‖w s‖ * (L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖)) :=
        hinner.trans (mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg _))
      have hmul : -((α s) ^ 2 / 2) * ⟪w s, gradient f (z s)⟫ ≤
          ((α s) ^ 2 / 2) * (‖w s‖ * (L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖))) := by
        simpa [neg_mul] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (α s) ^ 2 / 2)
      have heq : ((α s) ^ 2 / 2) * (‖w s‖ * (L * (‖u s‖ + (2 * b / α s + 1) * ‖w s‖))) =
          (L * (α s) ^ 2 / 2) * (‖u s‖ * ‖w s‖) +
            (L * b * α s + L * (α s) ^ 2 / 2) * ‖w s‖ ^ 2 := by
        field_simp [hαs.ne']
      linarith
    have hK_le : (L * b + L * α s / 2 + L * (α s) ^ 2 / 2) * (‖u s‖ * ‖w s‖) ≤
        (K ^ 2 / 6) * ‖u s‖ ^ 2 + (3 / 2 : ℝ) * ‖w s‖ ^ 2 := by
      have hcoeff : L * b + L * α s / 2 + L * (α s) ^ 2 / 2 ≤ K := by
        have hsq : (α s) ^ 2 ≤ (α t) ^ 2 := by nlinarith
        simp only [K]; nlinarith [hL.le]
      have hsq : 0 ≤ (K * ‖u s‖ - 3 * ‖w s‖) ^ 2 := sq_nonneg _
      have ham : K * (‖u s‖ * ‖w s‖) ≤ (K ^ 2 / 6) * ‖u s‖ ^ 2 + (3 / 2 : ℝ) * ‖w s‖ ^ 2 := by
        linarith
      have hnn : 0 ≤ ‖u s‖ * ‖w s‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hcoeff hnn).trans ham
    have hdE_le : -(3 / 2 : ℝ) * ‖w s‖ ^ 2 - (α s / 2) * ⟪u s, gradient f (z s)⟫ -
        ((α s) ^ 2 / 2) * ⟪w s, gradient f (z s)⟫ ≤ M * E₀ s := by
      have hαt : 0 ≤ α t := (hα.pos_of_pos ht).le
      have hE_u : (L * α s / 2 + K ^ 2 / 6) * ‖u s‖ ^ 2 ≤
          (L * α t + K ^ 2 / 3) * ((1 / 2 : ℝ) * ‖u s‖ ^ 2) := by
        have : L * α s ≤ L * α t := mul_le_mul_of_nonneg_left hα_le hL.le
        nlinarith [sq_nonneg ‖u s‖]
      have hE_w : (L * b * α s + L * (α s) ^ 2 / 2) * ‖w s‖ ^ 2 ≤
          (2 * L * b + L * α t) * ((α s / 2) * ‖w s‖ ^ 2) := by
        have h1 : L * b * α s + L * (α s) ^ 2 / 2 = (2 * L * b + L * α s) * (α s / 2) := by ring
        have h2 : 2 * L * b + L * α s ≤ 2 * L * b + L * α t := by
          linarith [mul_le_mul_of_nonneg_left hα_le hL.le]
        rw [h1]
        have hnn : 0 ≤ (α s / 2) * ‖w s‖ ^ 2 := by positivity
        nlinarith
      have hM1 : L * α t + K ^ 2 / 3 ≤ M := by
        have : 0 ≤ 2 * L * b + L * α t := by positivity
        simp only [M]; linarith
      have hM2 : 2 * L * b + L * α t ≤ M := by
        have : 0 ≤ L * α t + K ^ 2 / 3 := by positivity
        simp only [M]; linarith
      have hE_sum : (L * α t + K ^ 2 / 3) * ((1 / 2 : ℝ) * ‖u s‖ ^ 2) +
            (2 * L * b + L * α t) * ((α s / 2) * ‖w s‖ ^ 2) ≤ M * E₀ s := by
        have hnu : 0 ≤ (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by positivity
        have hnw : 0 ≤ (α s / 2) * ‖w s‖ ^ 2 := by positivity
        simp only [E₀]; nlinarith
      linarith
    have hfactor : Real.exp (-M * α s) * (-M * deriv α s) * E₀ s +
        Real.exp (-M * α s) * (deriv α s * (-(3 / 2 : ℝ) * ‖w s‖ ^ 2 -
          (α s / 2) * ⟪u s, gradient f (z s)⟫ - ((α s) ^ 2 / 2) * ⟪w s, gradient f (z s)⟫)) =
        Real.exp (-M * α s) * deriv α s * (-(3 / 2 : ℝ) * ‖w s‖ ^ 2 -
          (α s / 2) * ⟪u s, gradient f (z s)⟫ - ((α s) ^ 2 / 2) * ⟪w s, gradient f (z s)⟫ -
          M * E₀ s) := by ring
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos _).le hdαs.le) (by linarith)
  let dF : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Ioo 0 t then (hF_deriv s hs).choose else 0
  have hFt_le : F t ≤ F 0 :=
    lyapunov_le_of_Icc (dV := dF) ht.le hF_cont
      (fun s hs ↦ by
        dsimp only [dF]; simp only [hs, ↓reduceDIte]; exact (hF_deriv s hs).choose_spec.1)
      (fun s hs ↦ by
        dsimp only [dF]; simp only [hs, ↓reduceDIte]; exact (hF_deriv s hs).choose_spec.2)
  have hF0 : F 0 = 0 := by
    have hy0 := (isOdeSolution_iff.1 hy).1
    simp [F, E₀, u, v, hy0, hα.map_zero]
  have hαt : 0 < α t := hα.pos_of_pos ht
  have hEt_nonneg : 0 ≤ E₀ t := by dsimp only [E₀]; positivity
  have hFt_nonneg : 0 ≤ F t := mul_nonneg (Real.exp_pos _).le hEt_nonneg
  have hFt_zero : F t = 0 := le_antisymm (hFt_le.trans_eq hF0) hFt_nonneg
  have hEt_zero : E₀ t = 0 := (mul_eq_zero.1 hFt_zero).resolve_left (Real.exp_pos _).ne'
  dsimp only [E₀] at hEt_zero
  have hu_zero : u t = 0 := by
    have h1 : (1 / 2 : ℝ) * ‖u t‖ ^ 2 = 0 := by
      have hnn : 0 ≤ (α t / 2) * ‖w t‖ ^ 2 := by positivity
      linarith [hEt_zero, show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖u t‖ ^ 2 by positivity]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
  have hw_zero : w t = 0 := by
    have h1 : (α t / 2) * ‖w t‖ ^ 2 = 0 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u t‖ ^ 2 := by positivity
      linarith [hEt_zero, show (0 : ℝ) ≤ (α t / 2) * ‖w t‖ ^ 2 by positivity]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left (by positivity)))
  have hv_eq : v t = xStar := sub_eq_zero.1 hu_zero
  have hx_eq : x t = xStar := by
    have hsub : v t - x t = 0 := hw_zero
    rw [hv_eq, sub_eq_zero] at hsub
    exact hsub.symm
  exact ⟨hx_eq, hv_eq⟩

private noncomputable def nagsLyap (b : ℝ) (α : ℝ → ℝ)
    (f : E → ℝ) (xStar : E) (y : ℝ → E × E) (r : ℝ) : ℝ :=
  ((α r) ^ 2 / 4 + (2 / 3 : ℝ) * b * α r) * (f (nagsShiftCoord b (α r) (y r)) - f xStar) +
    ((1 + 2 * b / α r) / 2) *
      ‖((y r).2 - xStar) - ((2 / 3) * b / α r) • ((y r).2 - (y r).1)‖ ^ 2 +
    (b / (2 * α r)) * ‖(y r).2 - (y r).1‖ ^ 2

omit [CompleteSpace E] in
private theorem nagsLyap_nonneg {b : ℝ} {α : ℝ → ℝ} {f : E → ℝ} {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (hb : 0 < b) {y : ℝ → E × E} {s : ℝ} (hαs : 0 < α s) :
    0 ≤ nagsLyap b α f xStar y s := by
  have hf_nn : 0 ≤ f (nagsShiftCoord b (α s) (y s)) - f xStar :=
    sub_nonneg.2 (hmin (Set.mem_univ _))
  simp only [nagsLyap]
  positivity

private theorem nagsLyap_deriv_le {b L : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    (xStar : E) {y : ℝ → E × E} (hf : SmoothStronglyConvex 0 L f) (hb : 0 < b)
    (hα : IsTimeRescaling α) (hy : IsOdeSolution (nagsVec b α f) (y 0) y)
    {s : ℝ} (hs : 0 < s) (hA : 16 * b ≤ α s) :
    ∃ dV : ℝ, HasDerivAt (nagsLyap b α f xStar y) dV s ∧
      dV ≤ -(b / 8) * (α s) ^ 2 * deriv α s *
        ‖gradient f (nagsShiftCoord b (α s) (y s))‖ ^ 2 := by
  let A : ℝ := α s
  let u : E := (y s).2 - xStar
  let w : E := (y s).2 - (y s).1
  let z : E := nagsShiftCoord b A (y s)
  let q : E := u - ((2 / 3) * b / A) • w
  let g : E := gradient f z
  have hαs : 0 < A := lt_of_lt_of_le (mul_pos (by norm_num) hb) hA
  have hdα_pos : 0 < deriv α s := hα.deriv_pos hs
  have hdα_s := (hα.differentiableAt_pos hs).hasDerivAt
  have hdy := hasDerivAt_of_isOdeSolution hy hs
  have hdx : HasDerivAt (fun r ↦ (y r).1) ((2 * deriv α s / A) • w) s := by
    simpa [nagsVec_apply] using hasDerivAt_fst_of_prod hdy
  have hdv : HasDerivAt (fun r ↦ (y r).2) (-((A * deriv α s) / 2) • g) s := by
    simpa [nagsVec_apply, z, g, A] using hasDerivAt_snd_of_prod hdy
  have hdu : HasDerivAt (fun r ↦ (y r).2 - xStar) (-((A * deriv α s) / 2) • g) s :=
    hdv.sub_const xStar
  have hdw : HasDerivAt (fun r ↦ (y r).2 - (y r).1)
      (-((A * deriv α s) / 2) • g - (2 * deriv α s / A) • w) s :=
    hdv.sub hdx
  have hd_invα : HasDerivAt (fun r ↦ (α r)⁻¹) (-deriv α s / A ^ 2) s := by
    convert hdα_s.inv hαs.ne' using 1
  have hd_2bα : HasDerivAt (fun r ↦ 2 * b / α r) (-2 * b * deriv α s / A ^ 2) s := by
    convert hd_invα.const_mul (2 * b) using 1
    · ext r; ring
    · ring
  have hdz : HasDerivAt (fun r ↦ nagsShiftCoord b (α r) (y r))
      ((deriv α s / A * (2 - 6 * b / A)) • w - (b * deriv α s) • g) s := by
    have heq : (fun r ↦ nagsShiftCoord b (α r) (y r)) =
        fun r ↦ (y r).1 + (2 * b / α r) • ((y r).2 - (y r).1) :=
      funext fun r ↦ nagsShiftCoord_eq_add_smul_sub b (α r) (y r)
    rw [heq]
    convert hdx.add (hd_2bα.smul hdw) using 1
    have hcg : (2 * b / A) * (-((A * deriv α s) / 2)) = -(b * deriv α s) := by
      field_simp [hαs.ne']
    have hcw : (2 * deriv α s / A) - (2 * b / A) * (2 * deriv α s / A) +
        (-2 * b * deriv α s / A ^ 2) = deriv α s / A * (2 - 6 * b / A) := by
      field_simp [hαs.ne']; ring
    change (deriv α s / A * (2 - 6 * b / A)) • w - (b * deriv α s) • g =
      (2 * deriv α s / A) • w +
        ((2 * b / A) • (-((A * deriv α s) / 2) • g - (2 * deriv α s / A) • w) +
          (-2 * b * deriv α s / A ^ 2) • w)
    have hsub1 : (2 * b / A) • (-((A * deriv α s) / 2) • g - (2 * deriv α s / A) • w) =
        -(b * deriv α s) • g - ((2 * b / A) * (2 * deriv α s / A)) • w := by
      rw [sub_eq_add_neg (-((A * deriv α s) / 2) • g), smul_add, smul_neg, smul_smul, smul_smul,
        hcg, ← sub_eq_add_neg]
    rw [hsub1, ← hcw]
    simp only [sub_eq_add_neg, add_smul, neg_smul]
    abel
  have hdfz : HasDerivAt (fun r ↦ f (nagsShiftCoord b (α r) (y r)) - f xStar)
      ⟪g, (deriv α s / A * (2 - 6 * b / A)) • w - (b * deriv α s) • g⟫ s :=
    (hasDerivAt_comp_hasLipschitzGrad hf.hasLipschitzGrad hdz).sub_const (f xStar)
  have hd_c1 : HasDerivAt (fun r ↦ (α r) ^ 2 / 4 + (2 / 3 : ℝ) * b * α r)
      (deriv α s * (A / 2 + (2 / 3 : ℝ) * b)) s := by
    have h1 := ((hdα_s.pow 2).div_const 4).add (hdα_s.const_mul ((2 / 3 : ℝ) * b))
    convert h1 using 1; ring
  have hd_V1 := hd_c1.mul hdfz
  have hdq : HasDerivAt (fun r ↦ ((y r).2 - xStar) - ((2 / 3) * b / α r) • ((y r).2 - (y r).1))
      ((deriv α s * (-(A / 2 - b / 3))) • g + (deriv α s * (2 * b / A ^ 2)) • w) s := by
    have hd_23bα : HasDerivAt (fun r ↦ (2 / 3 : ℝ) * b / α r)
        (-(2 / 3 : ℝ) * b * deriv α s / A ^ 2) s := by
      convert hd_invα.const_mul ((2 / 3 : ℝ) * b) using 1
      · ext r; ring
      · ring
    convert hdu.sub (hd_23bα.smul hdw) using 1
    have hcg : -((A * deriv α s) / 2) - ((2 / 3 : ℝ) * b / A) * (-((A * deriv α s) / 2)) =
        deriv α s * (-(A / 2 - b / 3)) := by field_simp [hαs.ne']; ring
    have hcw : (2 / 3 : ℝ) * b / A * (2 * deriv α s / A) -
        (-(2 / 3 : ℝ) * b * deriv α s / A ^ 2) = deriv α s * (2 * b / A ^ 2) := by
      field_simp [hαs.ne']; ring
    change (deriv α s * (-(A / 2 - b / 3))) • g + (deriv α s * (2 * b / A ^ 2)) • w =
      -((A * deriv α s) / 2) • g -
        (((2 / 3 : ℝ) * b / A) • (-((A * deriv α s) / 2) • g - (2 * deriv α s / A) • w) +
          (-(2 / 3 : ℝ) * b * deriv α s / A ^ 2) • w)
    conv_rhs => rw [smul_sub, smul_smul, smul_smul]
    rw [← hcg, ← hcw]
    simp only [sub_eq_add_neg, add_smul, neg_smul]
    abel
  have hd_c2 : HasDerivAt (fun r ↦ (1 + 2 * b / α r) / 2) (deriv α s * (-b / A ^ 2)) s := by
    convert ((hd_2bα.const_add 1).div_const 2) using 1; ring
  have hd_V2 := hd_c2.mul (hasDerivAt_norm_sq hdq)
  have hd_c3 : HasDerivAt (fun r ↦ b / (2 * α r)) (deriv α s * (-b / (2 * A ^ 2))) s := by
    convert hd_invα.const_mul (b / 2) using 1
    · ext r; ring
    · ring
  have hd_V3 := hd_c3.mul (hasDerivAt_norm_sq hdw)
  have hsum : HasDerivAt (nagsLyap b α f xStar y)
      (deriv α s * (
        (A / 2 + (2 / 3 : ℝ) * b) * (f z + ⟪g, xStar - z⟫ - f xStar) -
        (b * A ^ 2 / 4 + (2 / 3 : ℝ) * b ^ 2 * A) * ‖g‖ ^ 2 -
        (b / A ^ 2) * ‖q‖ ^ 2 - (5 * b / (2 * A ^ 2)) * ‖w‖ ^ 2 +
        (2 * b ^ 2 / (3 * A)) * ⟪g, q⟫ - (20 * b ^ 2 / (9 * A)) * ⟪g, w⟫ +
        (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * ⟪q, w⟫)) s := by
    change HasDerivAt (fun r ↦ _ + _ + _) _ s
    convert (hd_V1.add hd_V2).add hd_V3 using 1
    have hxsz : xStar - z = -q + (1 - 8 * b / (3 * A)) • w := by
      simp only [q, u, w, z, nagsShiftCoord_eq_add_smul_sub]
      rw [sub_smul, one_smul]
      have h8 : (8 : ℝ) * b / (3 * A) = (2 / 3) * b / A + 2 * b / A := by ring
      rw [h8, add_smul]
      abel
    have hig_xsz : ⟪g, xStar - z⟫ = -⟪g, q⟫ + (1 - 8 * b / (3 * A)) * ⟪g, w⟫ := by
      rw [hxsz, inner_add_right, inner_neg_right, inner_smul_right]
    change _ = deriv α s * (A / 2 + (2 / 3 : ℝ) * b) * (f z - f xStar) +
        (A ^ 2 / 4 + (2 / 3 : ℝ) * b * A) *
          ⟪g, (deriv α s / A * (2 - 6 * b / A)) • w - (b * deriv α s) • g⟫ +
        (deriv α s * (-b / A ^ 2) * ‖q‖ ^ 2 +
          (1 + 2 * b / A) / 2 *
            (2 * ⟪q, (deriv α s * (-(A / 2 - b / 3))) • g +
              (deriv α s * (2 * b / A ^ 2)) • w⟫)) +
        (deriv α s * (-b / (2 * A ^ 2)) * ‖w‖ ^ 2 +
          b / (2 * A) *
            (2 * ⟪w, -((A * deriv α s) / 2) • g - (2 * deriv α s / A) • w⟫))
    rw [hig_xsz]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_comm q g,
      real_inner_comm w g, real_inner_self_eq_norm_sq]
    field_simp [hαs.ne']
    ring
  refine ⟨_, hsum, ?_⟩
  have hconv : (A / 2 + (2 / 3 : ℝ) * b) * (f z + ⟪g, xStar - z⟫ - f xStar) ≤ 0 := by
    have h1 := hf.add_inner_add_half_le z xStar
    have h2 : 0 ≤ A / 2 + (2 / 3 : ℝ) * b := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
  have hgq : (2 * b ^ 2 / (3 * A)) * ⟪g, q⟫ ≤
      (5 * b ^ 3 / 9) * ‖g‖ ^ 2 + (b / (5 * A ^ 2)) * ‖q‖ ^ 2 := by
    have hcs : ⟪g, q⟫ ≤ ‖g‖ * ‖q‖ := real_inner_le_norm g q
    have hmul : (2 * b ^ 2 / (3 * A)) * ⟪g, q⟫ ≤ (2 * b ^ 2 / (3 * A)) * (‖g‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hdiv : 30 * A * b ^ 2 * (‖g‖ * ‖q‖) ≤ 25 * A ^ 2 * b ^ 3 * ‖g‖ ^ 2 + 9 * b * ‖q‖ ^ 2 := by
      nlinarith [sq_nonneg (5 * A * b * ‖g‖ - 3 * ‖q‖), hb.le]
    have hle : (2 * b ^ 2 / (3 * A)) * (‖g‖ * ‖q‖) ≤
        (5 * b ^ 3 / 9) * ‖g‖ ^ 2 + (b / (5 * A ^ 2)) * ‖q‖ ^ 2 := by
      rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 45 * A ^ 2)]
      calc
        ((2 * b ^ 2 / (3 * A)) * (‖g‖ * ‖q‖)) * (45 * A ^ 2)
            = 30 * A * b ^ 2 * (‖g‖ * ‖q‖) := by field_simp [hαs.ne']; ring
        _ ≤ 25 * A ^ 2 * b ^ 3 * ‖g‖ ^ 2 + 9 * b * ‖q‖ ^ 2 := hdiv
        _ = ((5 * b ^ 3 / 9) * ‖g‖ ^ 2 + (b / (5 * A ^ 2)) * ‖q‖ ^ 2) * (45 * A ^ 2) := by
          field_simp [hαs.ne']; ring
    exact hmul.trans hle
  have hgw : -(20 * b ^ 2 / (9 * A)) * ⟪g, w⟫ ≤
      (200 * b ^ 3 / 81) * ‖g‖ ^ 2 + (b / (2 * A ^ 2)) * ‖w‖ ^ 2 := by
    have hcs : -⟪g, w⟫ ≤ ‖g‖ * ‖w‖ := by
      simpa [inner_neg_left] using real_inner_le_norm (-g) w
    have hmul : -(20 * b ^ 2 / (9 * A)) * ⟪g, w⟫ ≤ (20 * b ^ 2 / (9 * A)) * (‖g‖ * ‖w‖) := by
      have : 0 ≤ 20 * b ^ 2 / (9 * A) := by positivity
      nlinarith
    have hdiv : 360 * A * b ^ 2 * (‖g‖ * ‖w‖) ≤
        400 * A ^ 2 * b ^ 3 * ‖g‖ ^ 2 + 81 * b * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (20 * A * b * ‖g‖ - 9 * ‖w‖), hb.le]
    have hle : (20 * b ^ 2 / (9 * A)) * (‖g‖ * ‖w‖) ≤
        (200 * b ^ 3 / 81) * ‖g‖ ^ 2 + (b / (2 * A ^ 2)) * ‖w‖ ^ 2 := by
      rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 162 * A ^ 2)]
      calc
        ((20 * b ^ 2 / (9 * A)) * (‖g‖ * ‖w‖)) * (162 * A ^ 2)
            = 360 * A * b ^ 2 * (‖g‖ * ‖w‖) := by field_simp [hαs.ne']; ring
        _ ≤ 400 * A ^ 2 * b ^ 3 * ‖g‖ ^ 2 + 81 * b * ‖w‖ ^ 2 := hdiv
        _ = ((200 * b ^ 3 / 81) * ‖g‖ ^ 2 + (b / (2 * A ^ 2)) * ‖w‖ ^ 2) * (162 * A ^ 2) := by
          field_simp [hαs.ne']; ring
    exact hmul.trans hle
  have hqw : (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * ⟪q, w⟫ ≤
      (4 * b / (5 * A ^ 2)) * ‖q‖ ^ 2 + (2 * b / A ^ 2) * ‖w‖ ^ 2 := by
    have hc_le : 2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3 ≤ (12 / 5 : ℝ) * (b / A ^ 2) := by
      rw [← sub_nonneg]
      have hid : (12 / 5 : ℝ) * (b / A ^ 2) - (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) =
          (2 * b / (5 * A ^ 3)) * (A - 10 * b) := by
        field_simp [hαs.ne']; ring
      rw [hid]
      exact mul_nonneg (by positivity) (by linarith)
    have hcs : ⟪q, w⟫ ≤ ‖q‖ * ‖w‖ := real_inner_le_norm q w
    have hnn : 0 ≤ ‖q‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hmul : (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * ⟪q, w⟫ ≤
        ((12 / 5 : ℝ) * (b / A ^ 2)) * (‖q‖ * ‖w‖) := by
      calc
        (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * ⟪q, w⟫
            ≤ (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * (‖q‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ ((12 / 5 : ℝ) * (b / A ^ 2)) * (‖q‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right hc_le hnn
    have ham : (12 / 5 : ℝ) * (‖q‖ * ‖w‖) ≤ (4 / 5 : ℝ) * ‖q‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (4 * ‖q‖ - 6 * ‖w‖), sq_nonneg ‖w‖]
    have hmul2 : ((12 / 5 : ℝ) * (b / A ^ 2)) * (‖q‖ * ‖w‖) ≤
        (4 * b / (5 * A ^ 2)) * ‖q‖ ^ 2 + (2 * b / A ^ 2) * ‖w‖ ^ 2 := by
      have hba : 0 ≤ b / A ^ 2 := by positivity
      calc
        ((12 / 5 : ℝ) * (b / A ^ 2)) * (‖q‖ * ‖w‖)
            = (b / A ^ 2) * ((12 / 5 : ℝ) * (‖q‖ * ‖w‖)) := by ring
        _ ≤ (b / A ^ 2) * ((4 / 5 : ℝ) * ‖q‖ ^ 2 + 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ham hba
        _ = (4 * b / (5 * A ^ 2)) * ‖q‖ ^ 2 + (2 * b / A ^ 2) * ‖w‖ ^ 2 := by ring
    exact hmul.trans hmul2
  have hg_coeff : -(b * A ^ 2 / 4 + (2 / 3 : ℝ) * b ^ 2 * A) +
      5 * b ^ 3 / 9 + 200 * b ^ 3 / 81 ≤ -(b * A ^ 2 / 8) := by
    have hA2 : 256 * b ^ 2 ≤ A ^ 2 := by nlinarith
    have hg_nn : 0 ≤ (2 / 3 : ℝ) * b ^ 2 * A := by positivity
    nlinarith [sq_nonneg b, hb.le]
  have hinner_le : (A / 2 + (2 / 3 : ℝ) * b) * (f z + ⟪g, xStar - z⟫ - f xStar) -
        (b * A ^ 2 / 4 + (2 / 3 : ℝ) * b ^ 2 * A) * ‖g‖ ^ 2 -
        (b / A ^ 2) * ‖q‖ ^ 2 - (5 * b / (2 * A ^ 2)) * ‖w‖ ^ 2 +
        (2 * b ^ 2 / (3 * A)) * ⟪g, q⟫ - (20 * b ^ 2 / (9 * A)) * ⟪g, w⟫ +
        (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * ⟪q, w⟫ ≤
      -(b * A ^ 2 / 8) * ‖g‖ ^ 2 := by
    have hq_cancel : -(b / A ^ 2) * ‖q‖ ^ 2 + (b / (5 * A ^ 2)) * ‖q‖ ^ 2 +
        (4 * b / (5 * A ^ 2)) * ‖q‖ ^ 2 = 0 := by ring
    have hw_cancel : -(5 * b / (2 * A ^ 2)) * ‖w‖ ^ 2 + (b / (2 * A ^ 2)) * ‖w‖ ^ 2 +
        (2 * b / A ^ 2) * ‖w‖ ^ 2 = 0 := by ring
    have hg2 : (-(b * A ^ 2 / 4 + (2 / 3 : ℝ) * b ^ 2 * A) +
        5 * b ^ 3 / 9 + 200 * b ^ 3 / 81) * ‖g‖ ^ 2 ≤ -(b * A ^ 2 / 8) * ‖g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hg_coeff (sq_nonneg _)
    linarith
  calc
    deriv α s * ((A / 2 + (2 / 3 : ℝ) * b) * (f z + ⟪g, xStar - z⟫ - f xStar) -
          (b * A ^ 2 / 4 + (2 / 3 : ℝ) * b ^ 2 * A) * ‖g‖ ^ 2 -
          (b / A ^ 2) * ‖q‖ ^ 2 - (5 * b / (2 * A ^ 2)) * ‖w‖ ^ 2 +
          (2 * b ^ 2 / (3 * A)) * ⟪g, q⟫ - (20 * b ^ 2 / (9 * A)) * ⟪g, w⟫ +
          (2 * b / A ^ 2 + 4 * b ^ 2 / A ^ 3) * ⟪q, w⟫)
        ≤ deriv α s * (-(b * A ^ 2 / 8) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_le hdα_pos.le
    _ = -(b / 8) * A ^ 2 * deriv α s * ‖g‖ ^ 2 := by ring

/-- Asymptotic convergence rate for `\eqref{NAGS}` (Section 4.3, L873 / `\eqref{eq:rate:NAGS}`):
for every $f \in \mathcal{S}_{0, L}$ with global minimizer $x^\star$, $b > 0$, time rescaling
$\alpha$, and solution $(x, v)$ starting at $(x_0, x_0)$, there exists $T > 0$ such that for all
$t \ge T$,
$\inf_{s \in (0, t]} \|\nabla f(x(s) + \frac{b}{\dot{\alpha}(s)} \dot{x}(s))\|^2 \le
\frac{18 \|x_0 - x^\star\|^2}{7 b (\alpha(t))^3}$. -/
theorem nags_rate_convex_asymptotic {b L : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L) (hb : 0 < b) (hmin : IsMinOn f Set.univ xStar)
    (hα : IsTimeRescaling α) (hy : IsOdeSolution (nagsVec b α f) (x₀, x₀) y) :
    ∃ T > 0, ∀ t ≥ T,
      sInf ((fun s ↦
          ‖gradient f ((y s).1 + (b / deriv α s) • deriv (fun u ↦ (y u).1) s)‖ ^ 2) ''
          Set.Ioc 0 t) ≤
        18 * ‖x₀ - xStar‖ ^ 2 / (7 * b * (α t) ^ 3) := by
  by_cases hxeq : x₀ = xStar
  · subst hxeq
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hg_star : gradient f x₀ = 0 := by
      have h0 : fderiv ℝ f x₀ = 0 :=
        (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
      rw [gradient, h0, map_zero]
    have hconst : ∀ s ∈ Set.Ioc 0 t,
        ‖gradient f ((y s).1 + (b / deriv α s) • deriv (fun u ↦ (y u).1) s)‖ ^ 2 = 0 := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hxy : ∀ u > 0, (y u).1 = x₀ ∧ (y u).2 = x₀ :=
        fun u hu ↦ nags_trivial_init_eq_xStar x₀ hf hL hb hmin hα hy hu
      have hev : (fun u ↦ (y u).1) =ᶠ[𝓝 s] fun _ ↦ x₀ := by
        filter_upwards [Ioi_mem_nhds hs0] with u hu
        exact (hxy u hu).1
      have hd0 : deriv (fun u ↦ (y u).1) s = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [(hxy s hs0).1, hd0, smul_zero, add_zero, hg_star, norm_zero, zero_pow (by norm_num)]
    have hset : ((fun s ↦
        ‖gradient f ((y s).1 + (b / deriv α s) • deriv (fun u ↦ (y u).1) s)‖ ^ 2) ''
        Set.Ioc 0 t) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_Ioc, Set.mem_singleton_iff]
      refine ⟨fun ⟨s, hs, hrs⟩ ↦ hrs ▸ hconst s hs, fun hr ↦ ⟨t, ⟨by linarith, le_rfl⟩, ?_⟩⟩
      rw [hr, hconst t ⟨by linarith, le_rfl⟩]
    rw [hset, csInf_singleton, sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_div]
  · have hx_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
    let ε : ℝ := 18 * ‖x₀ - xStar‖ ^ 2 / (7 * b)
    have hε : 0 < ε := by positivity
    have hev_T0 : ∀ᶠ s in atTop, 16 * b ≤ α s :=
      hα.tendsto_atTop.eventually (eventually_ge_atTop (16 * b))
    rw [Filter.eventually_atTop] at hev_T0
    obtain ⟨T₀_raw, hT₀_raw⟩ := hev_T0
    let T₀ : ℝ := max T₀_raw 1
    have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hT₀ : ∀ s ≥ T₀, 16 * b ≤ α s := fun s hs ↦ hT₀_raw s ((le_max_left _ _).trans hs)
    let V : ℝ → ℝ := nagsLyap b α f xStar y
    have hV_nonneg : ∀ s ≥ T₀, 0 ≤ V s := fun s hs ↦
      nagsLyap_nonneg hmin hb (lt_of_lt_of_le (mul_pos (by norm_num) hb) (hT₀ s hs))
    have hV_bdd : BddBelow (V '' Set.Ici T₀) := ⟨0, fun _ ⟨s, hs, hVs⟩ ↦ hVs ▸ hV_nonneg s hs⟩
    have hV_ne : (V '' Set.Ici T₀).Nonempty := ⟨V T₀, T₀, le_rfl, rfl⟩
    let Vinf : ℝ := sInf (V '' Set.Ici T₀)
    have hlt_inf : Vinf < Vinf + b * ε / 48 := by linarith [mul_pos hb hε]
    obtain ⟨v₁, ⟨T₁, hT₁_ge, rfl⟩, hVT₁⟩ := exists_lt_of_csInf_lt hV_ne hlt_inf
    have hT₁_pos : 0 < T₁ := hT₀_pos.trans_le hT₁_ge
    have hev_T2 : ∀ᶠ t in atTop, 2 * (α T₁) ^ 3 ≤ (α t) ^ 3 :=
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hα.tendsto_atTop).eventually
        (eventually_ge_atTop (2 * (α T₁) ^ 3))
    rw [Filter.eventually_atTop] at hev_T2
    obtain ⟨T₂, hT₂⟩ := hev_T2
    let T : ℝ := max (T₁ + 1) T₂
    have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
    have ht_T₁ : T₁ < t := by linarith [le_max_left (T₁ + 1) T₂]
    have ht_T₂ : T₂ ≤ t := (le_max_right (T₁ + 1) T₂).trans ht
    have ht_pos : 0 < t := hT₁_pos.trans ht_T₁
    have hαt_ge : 2 * (α T₁) ^ 3 ≤ (α t) ^ 3 := hT₂ t ht_T₂
    have hαt_pos : 0 < α t := hα.pos_of_pos ht_pos
    let S := (fun s ↦ ‖gradient f ((y s).1 + (b / deriv α s) • deriv (fun u ↦ (y u).1) s)‖ ^ 2) ''
      Set.Ioc 0 t
    let m : ℝ := sInf S
    have hS_ne : S.Nonempty := ⟨_, t, ⟨ht_pos, le_rfl⟩, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
    have hm_nn : 0 ≤ m := le_csInf hS_ne fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
    have hm_le : ∀ s ∈ Set.Ioo T₁ t, m ≤ ‖gradient f (nagsShiftCoord b (α s) (y s))‖ ^ 2 := by
      intro s ⟨hs₁, hst⟩
      have hs0 : 0 < s := hT₁_pos.trans hs₁
      have hsh := nagsShiftCoord_eq_add_smul_deriv hy hs0 (hα.pos_of_pos hs0).ne'
        (hα.deriv_pos hs0).ne'
      rw [hsh]
      exact csInf_le hS_bdd ⟨s, ⟨hs0, hst.le⟩, rfl⟩
    have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hy
    have hf_cont : Continuous f := continuous_of_hasLipschitzGrad hf.hasLipschitzGrad
    have hsub : Set.Icc T₁ t ⊆ Set.Ici 0 := fun s hs ↦ hT₁_pos.le.trans hs.1
    have hα_cont : ContinuousOn α (Set.Icc T₁ t) := hα.continuousOn.mono hsub
    have hV_cont : ContinuousOn V (Set.Icc T₁ t) := by
      have hα_ne : ∀ s ∈ Set.Icc T₁ t, α s ≠ 0 :=
        fun s hs ↦ (hα.pos_of_pos (hT₁_pos.trans_le hs.1)).ne'
      have hy_sub : ContinuousOn y (Set.Icc T₁ t) := hy_cont.mono hsub
      have hy1_cont : ContinuousOn (fun s ↦ (y s).1) (Set.Icc T₁ t) :=
        continuous_fst.comp_continuousOn hy_sub
      have hy2_cont : ContinuousOn (fun s ↦ (y s).2) (Set.Icc T₁ t) :=
        continuous_snd.comp_continuousOn hy_sub
      have hz_cont : ContinuousOn (fun s ↦ nagsShiftCoord b (α s) (y s)) (Set.Icc T₁ t) := by
        have heq : (fun s ↦ nagsShiftCoord b (α s) (y s)) =
            fun s ↦ (1 - 2 * b / α s) • (y s).1 + (2 * b / α s) • (y s).2 :=
          funext fun s ↦ nagsShiftCoord_apply b (α s) (y s)
        rw [heq]
        have h1 : ContinuousOn (fun s ↦ 1 - 2 * b / α s) (Set.Icc T₁ t) :=
          continuousOn_const.sub (continuousOn_const.div hα_cont hα_ne)
        have h2 : ContinuousOn (fun s ↦ 2 * b / α s) (Set.Icc T₁ t) :=
          continuousOn_const.div hα_cont hα_ne
        exact (h1.smul hy1_cont).add (h2.smul hy2_cont)
      have hc1 : ContinuousOn (fun s ↦ (α s) ^ 2 / 4 + (2 / 3 : ℝ) * b * α s) (Set.Icc T₁ t) :=
        ((hα_cont.pow 2).div_const 4).add (continuousOn_const.mul hα_cont)
      have hc2 : ContinuousOn (fun s ↦ (1 + 2 * b / α s) / 2) (Set.Icc T₁ t) :=
        (continuousOn_const.add (continuousOn_const.div hα_cont hα_ne)).div_const 2
      have hq_cont : ContinuousOn
          (fun s ↦ ((y s).2 - xStar) - ((2 / 3) * b / α s) • ((y s).2 - (y s).1)) (Set.Icc T₁ t) :=
        (hy2_cont.sub continuousOn_const).sub
          ((continuousOn_const.div hα_cont hα_ne).smul (hy2_cont.sub hy1_cont))
      have hc3 : ContinuousOn (fun s ↦ b / (2 * α s)) (Set.Icc T₁ t) :=
        continuousOn_const.div (continuousOn_const.mul hα_cont)
          (fun s hs ↦ mul_ne_zero two_ne_zero (hα_ne s hs))
      exact ((hc1.mul ((hf_cont.comp_continuousOn hz_cont).sub continuousOn_const)).add
        (hc2.mul (hq_cont.norm.pow 2))).add (hc3.mul ((hy2_cont.sub hy1_cont).norm.pow 2))
    let G : ℝ → ℝ := fun s ↦ V s + (b / 24) * (α s) ^ 3 * m
    have hG_cont : ContinuousOn G (Set.Icc T₁ t) :=
      hV_cont.add ((continuousOn_const.mul (hα_cont.pow 3)).mul continuousOn_const)
    have hG_deriv : ∀ s ∈ Set.Ioo T₁ t, ∃ dG : ℝ, HasDerivAt G dG s ∧ dG ≤ 0 := by
      intro s hs
      have hs0 : 0 < s := hT₁_pos.trans hs.1
      have hA : 16 * b ≤ α s := hT₀ s (hT₁_ge.trans hs.1.le)
      have hy' : IsOdeSolution (nagsVec b α f) (y 0) y := (isOdeSolution_iff.1 hy).1 ▸ hy
      obtain ⟨dV, hdV, hdV_le⟩ := nagsLyap_deriv_le xStar hf hb hα hy' hs0 hA
      have hdα : HasDerivAt α (deriv α s) s := (hα.differentiableAt_pos hs0).hasDerivAt
      have hd_cube : HasDerivAt (fun r ↦ (b / 24) * (α r) ^ 3 * m)
          ((b / 8) * (α s) ^ 2 * deriv α s * m) s := by
        convert (((hdα.pow 3).const_mul (b / 24)).mul_const m) using 1
        ring
      refine ⟨dV + (b / 8) * (α s) ^ 2 * deriv α s * m, hdV.add hd_cube, ?_⟩
      have hfac : 0 ≤ (b / 8) * (α s) ^ 2 * deriv α s :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hα.deriv_pos hs0).le
      have hgm : (b / 8) * (α s) ^ 2 * deriv α s * m ≤
          (b / 8) * (α s) ^ 2 * deriv α s * ‖gradient f (nagsShiftCoord b (α s) (y s))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hm_le s hs) hfac
      linarith
    let dG : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Ioo T₁ t then (hG_deriv s hs).choose else 0
    have hGt_le : G t ≤ G T₁ :=
      lyapunov_le_of_Icc (dV := dG) ht_T₁.le hG_cont
        (fun s hs ↦ by
          dsimp only [dG]; simp only [hs, ↓reduceDIte]; exact (hG_deriv s hs).choose_spec.1)
        (fun s hs ↦ by
          dsimp only [dG]; simp only [hs, ↓reduceDIte]; exact (hG_deriv s hs).choose_spec.2)
    have hV_diff : V T₁ - V t < b * ε / 48 := by
      have ht_ge_T₀ : T₀ ≤ t := hT₁_ge.trans ht_T₁.le
      have hinf_le : Vinf ≤ V t := csInf_le hV_bdd ⟨t, ht_ge_T₀, rfl⟩
      linarith
    have hbound1 : (b / 24) * ((α t) ^ 3 - (α T₁) ^ 3) * m ≤ V T₁ - V t := by
      dsimp only [G] at hGt_le
      linarith
    have hbound2 : (b / 48) * (α t) ^ 3 * m ≤ (b / 24) * ((α t) ^ 3 - (α T₁) ^ 3) * m := by
      have h1 : (α t) ^ 3 / 2 ≤ (α t) ^ 3 - (α T₁) ^ 3 := by linarith
      have h2 : 0 ≤ b * m := mul_nonneg hb.le hm_nn
      nlinarith
    have hstrict : (b / 48) * (α t) ^ 3 * m < b * ε / 48 :=
      hbound2.trans_lt (hbound1.trans_lt hV_diff)
    have hmul_pos : 0 < (b / 48) * (α t) ^ 3 := mul_pos (by positivity) (pow_pos hαt_pos 3)
    have hm_lt : m < ε / (α t) ^ 3 := by
      have h1 : (b / 48) * (α t) ^ 3 * m < (b / 48) * (α t) ^ 3 * (ε / (α t) ^ 3) := by
        calc
          (b / 48) * (α t) ^ 3 * m < b * ε / 48 := hstrict
          _ = (b / 48) * (α t) ^ 3 * (ε / (α t) ^ 3) := by
            field_simp [hαt_pos.ne']
      exact lt_of_mul_lt_mul_left h1 hmul_pos.le
    have hε_eq : ε / (α t) ^ 3 = 18 * ‖x₀ - xStar‖ ^ 2 / (7 * b * (α t) ^ 3) := by
      simp only [ε]; ring
    exact hm_lt.le.trans_eq hε_eq

/-- Essential convergence rate for `\eqref{NAGS}` when $b \le 2 / \sqrt{L}$ (L894):
under `nagsEssentialScale b L` ($\alpha(t) = t / \sqrt{L}$),
$\inf_{s \in (0, t]} \|\nabla f(x(s) + b \sqrt{L} \dot{x}(s))\|^2 \le
\frac{18 L \sqrt{L} \|x_0 - x^\star\|^2}{7 b t^3}$ for sufficiently large $t$. -/
theorem nags_essentialRate_convex_le {b L : ℝ} {f : E → ℝ} {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L) (hb : 0 < b) (hble : b ≤ 2 / Real.sqrt L)
    (hmin : IsMinOn f Set.univ xStar)
    (hy : IsOdeSolution (nagsVec b (nagsEssentialScale b L) f) (x₀, x₀) y) :
    ∃ T > 0, ∀ t ≥ T,
      sInf ((fun s ↦
          ‖gradient f ((y s).1 + (b * Real.sqrt L) • deriv (fun u ↦ (y u).1) s)‖ ^ 2) ''
          Set.Ioc 0 t) ≤
        18 * L * Real.sqrt L * ‖x₀ - xStar‖ ^ 2 / (7 * b * t ^ 3) := by
  obtain ⟨T, hT, hrate⟩ := nags_rate_convex_asymptotic hf hL hb hmin
    (isTimeRescaling_nagsEssentialScale hb hL) hy
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have hs_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  have hslope : ∀ s : ℝ, b / deriv (nagsEssentialScale b L) s = b * Real.sqrt L := fun s ↦ by
    rw [deriv_nagsEssentialScale, nagsEssentialSlope_def]
    simp only [hble, ↓reduceIte]
    field_simp [hs_ne]
  have hαt : (nagsEssentialScale b L t) ^ 3 = t ^ 3 / (L * Real.sqrt L) := by
    rw [nagsEssentialScale_apply]
    simp only [hble, ↓reduceIte]
    rw [div_pow, show (Real.sqrt L) ^ 3 = L * Real.sqrt L by
      calc (Real.sqrt L) ^ 3 = (Real.sqrt L) ^ 2 * Real.sqrt L := by ring
        _ = L * Real.sqrt L := by rw [Real.sq_sqrt hL.le]]
  have hres := hrate t ht
  simp_rw [hslope] at hres
  refine hres.trans_eq ?_
  rw [hαt]
  field_simp [hb.ne', hL.ne', hs_ne]

/-- Essential convergence rate for `\eqref{NAGS}` when $b > 2 / \sqrt{L}$ (L900):
under `nagsEssentialScale b L`,
$\inf_{s \in (0, t]} \|\nabla f(x(s) + \frac{b (b L + \sqrt{(b L)^2 - 4 L})}{2} \dot{x}(s))\|^2 \le
\frac{9 (b L + \sqrt{(b L)^2 - 4 L})^3 \|x_0 - x^\star\|^2}{28 b t^3}$ for sufficiently large
$t$. -/
theorem nags_essentialRate_convex_gt {b L : ℝ} {f : E → ℝ} {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L) (hb : 0 < b) (hbgt : 2 / Real.sqrt L < b)
    (hmin : IsMinOn f Set.univ xStar)
    (hy : IsOdeSolution (nagsVec b (nagsEssentialScale b L) f) (x₀, x₀) y) :
    ∃ T > 0, ∀ t ≥ T,
      sInf ((fun s ↦
          ‖gradient f ((y s).1 +
            (b * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) •
              deriv (fun u ↦ (y u).1) s)‖ ^ 2) '' Set.Ioc 0 t) ≤
        9 * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 * ‖x₀ - xStar‖ ^ 2 /
          (28 * b * t ^ 3) := by
  obtain ⟨T, hT, hrate⟩ := nags_rate_convex_asymptotic hf hL hb hmin
    (isTimeRescaling_nagsEssentialScale hb hL) hy
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have hnot : ¬ b ≤ 2 / Real.sqrt L := not_le.2 hbgt
  have hS_pos : 0 < b * L + Real.sqrt ((b * L) ^ 2 - 4 * L) :=
    add_pos_of_pos_of_nonneg (mul_pos hb hL) (Real.sqrt_nonneg _)
  have hslope : ∀ s : ℝ, b / deriv (nagsEssentialScale b L) s =
      b * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2 := fun s ↦ by
    rw [deriv_nagsEssentialScale, nagsEssentialSlope_def]
    simp only [hnot, ↓reduceIte]
    field_simp [hS_pos.ne']
  have hαt : (nagsEssentialScale b L t) ^ 3 =
      8 * t ^ 3 / (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 := by
    rw [nagsEssentialScale_apply]
    simp only [hnot, ↓reduceIte]
    rw [div_pow, mul_pow]
    norm_num
  have hres := hrate t ht
  simp_rw [hslope] at hres
  refine hres.trans_eq ?_
  rw [hαt]
  field_simp [hb.ne', hS_pos.ne']
  ring

/-- Worst-case / essential rate $18 L \sqrt{L} R^2 / (7 b t^3)$ of `nagsVec` when
$b \le 2 / \sqrt{L}$ (L894). -/
theorem isWorstCaseRate_nags_le {b L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set (E × E)} {sol : (E → ℝ) → (E × E) → ℝ → (E × E)}
    (hL : 0 < L) (hb : 0 < b) (hble : b ≤ 2 / Real.sqrt L)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex 0 L f ∧ IsMinOn f Set.univ xStar)
    (h𝒱 : ∀ y₀ ∈ 𝒱, y₀.1 = y₀.2 ∧ ‖y₀.1 - xStar‖ ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
      IsOdeSolution (nagsVec b (nagsEssentialScale b L) f) y₀ (sol f y₀)) :
    IsWorstCaseRate ℱ 𝒱 sol
      (fun f y t ↦ sInf ((fun s ↦ ‖gradient f ((y s).1 +
        (b * Real.sqrt L) • deriv (fun u ↦ (y u).1) s)‖ ^ 2) '' Set.Ioc 0 t))
      (essentialRate (fun t ↦ 18 * L * Real.sqrt L * R ^ 2 / (7 * b * t ^ 3)) 1) := by
  rw [isWorstCaseRate_iff]
  intro f hf y₀ hy₀
  obtain ⟨hdiag, hR⟩ := h𝒱 y₀ hy₀
  have hy₀_eq : y₀ = (y₀.1, y₀.1) := Prod.ext rfl hdiag.symm
  have hsol' : IsOdeSolution (nagsVec b (nagsEssentialScale b L) f) (y₀.1, y₀.1) (sol f y₀) :=
    hy₀_eq ▸ hsol f hf y₀ hy₀
  obtain ⟨T, hT, hrate⟩ :=
    nags_essentialRate_convex_le (hℱ f hf).1 hL hb hble (hℱ f hf).2 hsol'
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have hsq : ‖y₀.1 - xStar‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (y₀.1 - xStar)]) hR
  have ht_pos : 0 < t := hT.trans_le ht
  refine (hrate t ht).trans ?_
  simp only [essentialRate_apply, div_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)

/-- Worst-case / essential rate $9 (b L + \sqrt{(b L)^2 - 4 L})^3 R^2 / (28 b t^3)$ of `nagsVec`
when $b > 2 / \sqrt{L}$ (L900). -/
theorem isWorstCaseRate_nags_gt {b L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set (E × E)} {sol : (E → ℝ) → (E × E) → ℝ → (E × E)}
    (hL : 0 < L) (hb : 0 < b) (hbgt : 2 / Real.sqrt L < b)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex 0 L f ∧ IsMinOn f Set.univ xStar)
    (h𝒱 : ∀ y₀ ∈ 𝒱, y₀.1 = y₀.2 ∧ ‖y₀.1 - xStar‖ ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
      IsOdeSolution (nagsVec b (nagsEssentialScale b L) f) y₀ (sol f y₀)) :
    IsWorstCaseRate ℱ 𝒱 sol
      (fun f y t ↦ sInf ((fun s ↦ ‖gradient f ((y s).1 +
        (b * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) •
          deriv (fun u ↦ (y u).1) s)‖ ^ 2) '' Set.Ioc 0 t))
      (essentialRate
        (fun t ↦ 9 * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 * R ^ 2 / (28 * b * t ^ 3))
        1) := by
  rw [isWorstCaseRate_iff]
  intro f hf y₀ hy₀
  obtain ⟨hdiag, hR⟩ := h𝒱 y₀ hy₀
  have hy₀_eq : y₀ = (y₀.1, y₀.1) := Prod.ext rfl hdiag.symm
  have hsol' : IsOdeSolution (nagsVec b (nagsEssentialScale b L) f) (y₀.1, y₀.1) (sol f y₀) :=
    hy₀_eq ▸ hsol f hf y₀ hy₀
  obtain ⟨T, hT, hrate⟩ :=
    nags_essentialRate_convex_gt (hℱ f hf).1 hL hb hbgt (hℱ f hf).2 hsol'
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have hsq : ‖y₀.1 - xStar‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (y₀.1 - xStar)]) hR
  have ht_pos : 0 < t := hT.trans_le ht
  refine (hrate t ht).trans ?_
  simp only [essentialRate_apply, div_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)

/-- Essential rate coefficient in Section 4.3 (`L894`, `L900`):
$18 L \sqrt{L} / (7 b)$ if $b \le 2 / \sqrt{L}$ and
$9 (b L + \sqrt{(b L)^2 - 4 L})^3 / (28 b)$ otherwise. -/
noncomputable def nagsRateConst (b L : ℝ) : ℝ :=
  if b ≤ 2 / Real.sqrt L then 18 * L * Real.sqrt L / (7 * b)
  else 9 * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 / (28 * b)

/-- Definitional unfolding of `nagsRateConst`. -/
theorem nagsRateConst_def :
    nagsRateConst = fun b L : ℝ ↦
      if b ≤ 2 / Real.sqrt L then 18 * L * Real.sqrt L / (7 * b)
      else 9 * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 / (28 * b) := by
  rfl

/-- Pointwise evaluation of `nagsRateConst`. -/
@[simp, grind =]
theorem nagsRateConst_apply (b L : ℝ) :
    nagsRateConst b L =
      if b ≤ 2 / Real.sqrt L then 18 * L * Real.sqrt L / (7 * b)
      else 9 * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 / (28 * b) := by
  rfl

/-- At $b = 2 / \sqrt{L}$, `nagsRateConst` equals $9 L^2 / 7$ (L902), and for every $b > 0$,
`9 * L ^ 2 / 7 ≤ nagsRateConst b L` with equality iff $b = 2 / \sqrt{L}$. -/
theorem nags_optimal_b {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    nagsRateConst (2 / Real.sqrt L) L = 9 * L ^ 2 / 7 ∧
      9 * L ^ 2 / 7 ≤ nagsRateConst b L ∧
      (nagsRateConst b L = 9 * L ^ 2 / 7 ↔ b = 2 / Real.sqrt L) := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hval : 18 * L * Real.sqrt L / (7 * (2 / Real.sqrt L)) = 9 * L ^ 2 / 7 := by
    calc
      18 * L * Real.sqrt L / (7 * (2 / Real.sqrt L))
          = 9 * L * (Real.sqrt L) ^ 2 / 7 := by field_simp [hs.ne']; ring
      _ = 9 * L ^ 2 / 7 := by rw [Real.sq_sqrt hL.le]; ring
  have hopt : nagsRateConst (2 / Real.sqrt L) L = 9 * L ^ 2 / 7 := by
    rw [nagsRateConst]
    simp only [le_rfl, ↓reduceIte]
    exact hval
  refine ⟨hopt, ?_, ?_⟩
  · rw [nagsRateConst]
    split_ifs with hble
    · rw [← hval]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hble (by norm_num))
    · push Not at hble
      have h2 : 2 < b * Real.sqrt L := (div_lt_iff₀ hs).1 hble
      have h4 : 4 < (b * Real.sqrt L) ^ 2 := by nlinarith
      have hsqL : 4 < b ^ 2 * L := by
        rw [mul_pow, Real.sq_sqrt hL.le] at h4
        exact h4
      have h4L : 4 * L < (b * L) ^ 2 := by nlinarith [hL]
      have hcube : 4 * b * L ^ 2 < (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 := by
        have hbl : 0 < b * L := mul_pos hb hL
        have hsum : b * L ≤ b * L + Real.sqrt ((b * L) ^ 2 - 4 * L) :=
          le_add_of_nonneg_right (Real.sqrt_nonneg _)
        have h1 : 4 * b * L ^ 2 < (b * L) ^ 3 := by nlinarith
        have h2 : (b * L) ^ 3 ≤ (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 :=
          pow_le_pow_left₀ hbl.le hsum 3
        exact h1.trans_le h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · constructor
    · intro heq
      rw [nagsRateConst] at heq
      split_ifs at heq with hble
      · rw [← hval] at heq
        field_simp [hb.ne', hs.ne'] at heq
        exact (eq_div_iff hs.ne').2 (by linarith)
      · push Not at hble
        have h2 : 2 < b * Real.sqrt L := (div_lt_iff₀ hs).1 hble
        have h4 : 4 < (b * Real.sqrt L) ^ 2 := by nlinarith
        have hsqL : 4 < b ^ 2 * L := by
          rw [mul_pow, Real.sq_sqrt hL.le] at h4
          exact h4
        have h4L : 4 * L < (b * L) ^ 2 := by nlinarith [hL]
        have hcube : 4 * b * L ^ 2 < (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 := by
          have hbl : 0 < b * L := mul_pos hb hL
          have hsum : b * L ≤ b * L + Real.sqrt ((b * L) ^ 2 - 4 * L) :=
            le_add_of_nonneg_right (Real.sqrt_nonneg _)
          have h1 : 4 * b * L ^ 2 < (b * L) ^ 3 := by nlinarith
          have h2 : (b * L) ^ 3 ≤ (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 :=
            pow_le_pow_left₀ hbl.le hsum 3
          exact h1.trans_le h2
        have hgt : 9 * L ^ 2 / 7 <
            9 * (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) ^ 3 / (28 * b) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    · intro hb_eq
      rw [hb_eq, hopt]

end NagsRate

end Papers.arxiv_2512_23317
