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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2512_23317.Defs
public import Papers.arxiv_2512_23317.SpectralBlocks

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Well-Definedness and Repaired Equivalence of Essential Convergence Rates

Formalization of Proposition `\ref{prop:welldef}` (including a Case 1 counterexample to its
literal formulation, the unconditional derivative-limit theorem, and two sharp repairs) and its
companion remark in Section 3 of Ushiyama, Sato, and Matsuo (`arXiv:2512.23317`).

## Source correspondence

* `arxiv.tex` L458–463: `prop_welldef_counterexample` exhibits a genuine
  1-essential gradient flow on `ℝ` with `quadObj 1` showing that arbitrary `IsWorstCaseRate`
  upper bounds (even monotone, nonnegative ones with `0 < a < 1`) need not satisfy the claimed
  two-sided `O`-equivalence without a transport or tightness condition.
* `arxiv.tex` L465–491: `rescaling_deriv_tendsto` proves the unconditional limit
  $\lim_{t \to \infty} \dot{\alpha}(t) = c_2 / c_1$ in full generality (including the case where
  individual orbits in $\mathcal{L}_{g_i}$ have zero limit) via `ℝ≥0∞` `limsup`/`liminf`.
* `arxiv.tex` L492–498: `prop_welldef_repaired_transported` establishes the two-sided
  `O`-equivalence when `β₂ t = β₁ (α t)` for `t > 0`, `AntitoneOn β₁ (Set.Ioi 0)`, `0 ≤ β₁`, and
  `0 < a < 1`; `tightWorstCaseRate` and `prop_welldef_repaired_tight_sup` establish the canonical
  pointwise-supremum repair under time-rescaling invariance.
* `arxiv.tex` L499–508 (Remark): `poly_exponent_unique_of_essential_equiv`,
  `exp_exponent_unique_of_essential_equiv`, `rem_welldef_sharpness_a_lt_one`, and
  `rem_welldef_exp_vs_exp_div_t`.

## Formalization Notes

* `prop:welldef` (`arxiv.tex` L458–463): the literal statement omits three hypotheses needed in
  its proof (L492–496): `0 < a`, monotonicity (`AntitoneOn β₁ (Set.Ioi 0)` with nonnegativity),
  and compatibility of the chosen worst-case upper bounds (`β₂ t = β₁ (α t)` or tightness via
  `tightWorstCaseRate`). Formalized as a Case 1 counterexample (`prop_welldef_counterexample`)
  together with the repaired theorems (`prop_welldef_repaired_transported` and
  `prop_welldef_repaired_tight_sup`).
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2512_23317

/-! ### 1. Case 1 counterexample to literal `\ref{prop:welldef}` -/

section Counterexample

private theorem quadObj_one_gradFlow_spec (y₀ : ℝ) :
    IsOdeSolution (fun y _ ↦ -gradient (quadObj (E := ℝ) 1) y) y₀
      (fun t ↦ Real.exp (-t) * y₀) := by
  rw [isOdeSolution_iff]
  refine ⟨by simp, ?_, fun t _ ↦ ?_⟩
  · exact ((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousWithinAt
  · have hgrad : -gradient (quadObj (E := ℝ) 1) (Real.exp (-t) * y₀) =
        -(Real.exp (-t) * y₀) := by
      simp
    change HasDerivWithinAt (fun s ↦ Real.exp (-s) * y₀)
      (-gradient (quadObj (E := ℝ) 1) (Real.exp (-t) * y₀)) (Set.Ioi 0) t
    rw [hgrad]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * y₀) (-(Real.exp (-t) * y₀)) t := by
      simpa [neg_mul] using ((hasDerivAt_neg t).exp.mul_const y₀)
    exact hd.hasDerivWithinAt

private theorem quadObj_one_gradFlow_unique {y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsOdeSolution (fun y _ ↦ -gradient (quadObj (E := ℝ) 1) y) y₀ y) :
    Set.EqOn y (fun t ↦ Real.exp (-t) * y₀) (Set.Ici 0) := by
  rw [isOdeSolution_iff] at hy
  intro t ht
  rcases (ht : 0 ≤ t).eq_or_lt with rfl | ht_pos
  · simp [hy.1]
  · let z : ℝ → ℝ := fun s ↦ Real.exp s * y s
    have hcont : ContinuousOn z (Set.Icc 0 t) := by
      intro s hs
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · exact (Real.continuous_exp.continuousWithinAt.mul hy.2.1).mono Set.Icc_subset_Ici_self
      · have hdy := (hy.2.2 s hs_pos).hasDerivAt (Ioi_mem_nhds hs_pos)
        exact (Real.continuous_exp.continuousAt.mul hdy.continuousAt).continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt z 0 s := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hdy := (hy.2.2 s hs_pos).hasDerivAt (Ioi_mem_nhds hs_pos)
      have hdy' : HasDerivAt y (-y s) s := by
        simpa [quadObj_gradient] using hdy
      have hdz : HasDerivAt z (Real.exp s * y s + Real.exp s * (-y s)) s :=
        (Real.hasDerivAt_exp s).mul hdy'
      simpa using hdz
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ 0) ht_pos hcont hderiv
    have hz_eq : z t = z 0 := by
      have hne : t - 0 ≠ 0 := sub_ne_zero.2 ht_pos.ne'
      have := (div_eq_zero_iff.1 hξ.symm).resolve_right hne
      linarith
    have hzt : Real.exp t * y t = y₀ := hz_eq.trans (by simp [z, hy.1])
    calc
      y t = Real.exp (-t) * (Real.exp t * y t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-t) * y₀ := by rw [hzt]

private theorem quadObj_one_gradFlow_spectralRadius (y t : ℝ) :
    vecFieldSpectralRadius (fun z _ ↦ -gradient (quadObj (E := ℝ) 1) z) y t = 1 := by
  have heq : (fun z : ℝ ↦ -gradient (quadObj (E := ℝ) 1) z) = fun z ↦ (-1 : ℝ) • z := by
    ext z; simp
  have hjac : vecFieldJacobian (fun z _ ↦ -gradient (quadObj (E := ℝ) 1) z) y t =
      (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    have hfd : HasFDerivAt (fun z : ℝ ↦ (-1 : ℝ) • z)
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) y :=
      (hasFDerivAt_id y).const_smul (-1 : ℝ)
    rw [vecFieldJacobian_def, heq, hfd.fderiv]; simp
  rw [vecFieldSpectralRadius_def, hjac, linearSpectralRadius_smul, linearSpectralRadius_id]
  norm_num

/-- Counterexample to the literal statement of `\ref{prop:welldef}` under `\ref{def:ec}`:
using the genuine `1`-essential gradient flow on `ℝ` for `quadObj 1` over the initial ball
`Metric.closedBall 0 1` and objective-gap metric `Φ f y t = f (y t)`, two monotone nonnegative
worst-case upper bounds `β₁, β₂` satisfying `IsWorstCaseRate` need not obey two-sided
`O`-equivalence even for `a = 1 / 2 ∈ (0, 1)`. -/
theorem prop_welldef_counterexample :
    ∃ (ℱ : Set (ℝ → ℝ)) (𝒱 : Set ℝ) (g₁ g₂ sol₁ sol₂ : (ℝ → ℝ) → ℝ → ℝ → ℝ)
      (c₁ c₂ : ℝ) (Φ : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ) (β₁ β₂ : ℝ → ℝ) (a : ℝ),
      ℱ = {quadObj (E := ℝ) 1} ∧
      𝒱 = Metric.closedBall (0 : ℝ) 1 ∧
      g₁ = (fun f y _ ↦ -gradient f y) ∧
      g₂ = g₁ ∧
      Φ = (fun f y t ↦ f (y t)) ∧
      IsWellPosedOn ℱ 𝒱 g₁ sol₁ ∧
      IsWellPosedOn ℱ 𝒱 g₂ sol₂ ∧
      IsEssentialDynamics ℱ 𝒱 g₁ sol₁ c₁ ∧
      IsEssentialDynamics ℱ 𝒱 g₂ sol₂ c₂ ∧
      TimeRescalingEquiv ℱ g₁ g₂ ∧
      IsWorstCaseRate ℱ 𝒱 sol₁ Φ β₁ ∧
      IsWorstCaseRate ℱ 𝒱 sol₂ Φ β₂ ∧
      (∀ t > 0, 0 ≤ β₁ t ∧ 0 ≤ β₂ t) ∧
      AntitoneOn β₁ (Set.Ioi 0) ∧
      AntitoneOn β₂ (Set.Ioi 0) ∧
      (0 < a ∧ a < 1) ∧
      ¬ (Asymptotics.IsBigO Filter.atTop (fun t ↦ essentialRate β₁ c₁ t)
            (fun t ↦ essentialRate β₂ c₂ (a * t)) ∧
         Asymptotics.IsBigO Filter.atTop (fun t ↦ essentialRate β₂ c₂ t)
            (fun t ↦ essentialRate β₁ c₁ (a * t))) := by
  let ℱ : Set (ℝ → ℝ) := {quadObj (E := ℝ) 1}
  let 𝒱 : Set ℝ := Metric.closedBall (0 : ℝ) 1
  let g : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun f y _ ↦ -gradient f y
  let sol : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun _ y₀ t ↦ Real.exp (-t) * y₀
  let Φ : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun f y t ↦ f (y t)
  let β₁ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  let β₂ : ℝ → ℝ := fun _ ↦ 1
  have hw : IsWellPosedOn ℱ 𝒱 g sol := by
    rw [isWellPosedOn_def]
    intro f hf y₀ _
    rcases Set.mem_singleton_iff.1 hf with rfl
    exact ⟨quadObj_one_gradFlow_spec y₀, fun y hy ↦ quadObj_one_gradFlow_unique hy⟩
  have he : IsEssentialDynamics ℱ 𝒱 g sol 1 := by
    have hmem : (quadObj (E := ℝ) 1, (0 : ℝ)) ∈ convergingDomain ℱ 𝒱 g sol := by
      rw [mem_convergingDomain_iff]
      refine ⟨Set.mem_singleton _, Metric.mem_closedBall_self zero_le_one, (1 : ℝ), ?_⟩
      simp only [g, quadObj_one_gradFlow_spectralRadius]; exact tendsto_const_nhds
    refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨_, hmem⟩ ?_ ?_
    · intro f hf y₀ _; rcases Set.mem_singleton_iff.1 hf with rfl
      simp only [g, quadObj_one_gradFlow_spectralRadius, limsup_const]; exact le_rfl
    · refine le_iSup₂_of_le (quadObj (E := ℝ) 1, (0 : ℝ)) hmem ?_
      simp only [g, quadObj_one_gradFlow_spectralRadius, limsup_const]; exact le_rfl
  have hwc₁ : IsWorstCaseRate ℱ 𝒱 sol Φ β₁ := by
    rw [isWorstCaseRate_iff]
    intro f hf y₀ hy₀; rcases Set.mem_singleton_iff.1 hf with rfl
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hy_abs : |y₀| ≤ 1 := by simpa [𝒱, Real.dist_eq] using hy₀
    have hy_sq : y₀ ^ 2 ≤ 1 := by nlinarith [abs_le.1 hy_abs]
    have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    simp only [Φ, sol, β₁, quadObj_apply, Real.norm_eq_abs, sq_abs]
    calc
      1 / 2 * (Real.exp (-t) * y₀) ^ 2 = (y₀ ^ 2 / 2) * Real.exp (-2 * t) := by
        rw [mul_pow, hexp]; ring
      _ ≤ 1 * Real.exp (-2 * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-2 * t) := one_mul _
  have hwc₂ : IsWorstCaseRate ℱ 𝒱 sol Φ β₂ := by
    rw [isWorstCaseRate_iff]
    intro f hf y₀ hy₀
    rw [isWorstCaseRate_iff] at hwc₁
    obtain ⟨T, hT, hbd⟩ := hwc₁ f hf y₀ hy₀
    refine ⟨T, hT, fun t ht ↦ ?_⟩
    exact (hbd t ht).trans (Real.exp_le_one_iff.2 (by linarith [hT.trans_le ht]))
  refine ⟨ℱ, 𝒱, g, g, sol, sol, 1, 1, Φ, β₁, β₂, 1 / 2, rfl, rfl, rfl, rfl, rfl,
    hw, hw, he, he, (timeRescalingEquiv_equivalence ℱ).refl g, hwc₁, hwc₂,
    fun t _ ↦ ⟨(Real.exp_pos _).le, zero_le_one⟩, ?_, antitoneOn_const,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro t₁ _ t₂ _ hle
    exact Real.exp_le_exp.2 (by linarith)
  · intro ⟨_, h21⟩; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 h21
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hC
    let t : ℝ := max T (max 1 (|C| + 1))
    have hbd := hT t (le_max_left _ _)
    have htC : |C| + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    simp only [essentialRate_apply, div_one, β₁, β₂, Real.norm_eq_abs, abs_one] at hbd
    have heq : -2 * (1 / 2 * t) = -t := by ring
    rw [heq, abs_of_pos (Real.exp_pos (-t))] at hbd
    have hexp_t : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hle_mul : Real.exp t ≤ C := by
      calc
        Real.exp t = 1 * Real.exp t := (one_mul _).symm
        _ ≤ (C * Real.exp (-t)) * Real.exp t :=
          mul_le_mul_of_nonneg_right hbd (Real.exp_pos t).le
        _ = C := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [le_abs_self C]

end Counterexample

/-! ### 2. Unconditional derivative limit for time-rescaled essential dynamics -/

section RescalingDerivLimit

private theorem vecFieldSpectralRadius_rescaled {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {g₁ g₂ : (E → ℝ) → E' → ℝ → E'} {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    {f : E → ℝ} (hrel : ∀ t > 0, ∀ y : E', g₂ f y t = deriv α t • g₁ f y (α t))
    (y : E') {t : ℝ} (ht : 0 < t) :
    vecFieldSpectralRadius (g₂ f) y t =
      deriv α t * vecFieldSpectralRadius (g₁ f) y (α t) := by
  let v : E' → ℝ → E' := fun z _ ↦ g₁ f z (α t)
  have hjac : vecFieldJacobian (g₂ f) y t =
      vecFieldJacobian (fun z s ↦ deriv α t • v z s) y t := by
    have hfun : (fun z : E' ↦ g₂ f z t) = fun z ↦ deriv α t • v z t := by
      ext z; exact hrel t ht z
    simp only [vecFieldJacobian_def, hfun]
  have hjac_v : vecFieldJacobian v y t = vecFieldJacobian (g₁ f) y (α t) := by
    simp only [vecFieldJacobian_def, v]
  rw [vecFieldSpectralRadius_def, hjac, ← vecFieldSpectralRadius_def,
    vecFieldSpectralRadius_smul (hα.deriv_pos ht).ne', abs_of_pos (hα.deriv_pos ht),
    vecFieldSpectralRadius_def, hjac_v, ← vecFieldSpectralRadius_def]

private theorem exists_convergingDomain_gt {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'} {g : (E → ℝ) → E' → ℝ → E'}
    {sol : (E → ℝ) → E' → ℝ → E'} {c r : ℝ}
    (he : IsEssentialDynamics ℱ 𝒱 g sol c) (hr : r < c) :
    ∃ f ∈ ℱ, ∃ y₀ ∈ 𝒱, ∃ l > r,
      Filter.Tendsto (fun t ↦ vecFieldSpectralRadius (g f) (sol f y₀ t) t)
        Filter.atTop (𝓝 l) := by
  rw [isEssentialDynamics_def] at he
  have hofReal_lt : ENNReal.ofReal r < ENNReal.ofReal c :=
    (ENNReal.ofReal_lt_ofReal_iff he.1).2 hr
  have hex : ∃ p ∈ convergingDomain ℱ 𝒱 g sol,
      ENNReal.ofReal r < Filter.limsup
        (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t))
        Filter.atTop := by
    by_contra hnot
    push Not at hnot
    have hle : (⨆ p ∈ convergingDomain ℱ 𝒱 g sol, Filter.limsup
        (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g p.1) (sol p.1 p.2 t) t))
        Filter.atTop) ≤ ENNReal.ofReal r := iSup₂_le hnot
    rw [he.2.2.2] at hle
    exact hofReal_lt.not_ge hle
  obtain ⟨⟨f, y₀⟩, hp_conv, hp_lt⟩ := hex
  rw [mem_convergingDomain_iff] at hp_conv
  obtain ⟨hf, hy₀, l, hl⟩ := hp_conv
  have hl_enn : Filter.Tendsto
      (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
      Filter.atTop (𝓝 (ENNReal.ofReal l)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
  rw [hl_enn.limsup_eq] at hp_lt
  have hr_l : r < l := not_le.1 fun hle ↦ hp_lt.not_ge (ENNReal.ofReal_le_ofReal hle)
  exact ⟨f, hf, y₀, hy₀, l, hr_l, hl⟩

private theorem limsup_spectralRadius_le {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'} {g : (E → ℝ) → E' → ℝ → E'}
    {sol : (E → ℝ) → E' → ℝ → E'} {c : ℝ}
    (he : IsEssentialDynamics ℱ 𝒱 g sol c) {f : E → ℝ} (hf : f ∈ ℱ) {y₀ : E'} (hy₀ : y₀ ∈ 𝒱) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
      Filter.atTop ≤ ENNReal.ofReal c := by
  rw [isEssentialDynamics_def] at he
  calc
    Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f) (sol f y₀ t) t))
        Filter.atTop
        ≤ ⨆ f' ∈ ℱ, ⨆ y' ∈ 𝒱, Filter.limsup
            (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (g f') (sol f' y' t) t))
            Filter.atTop := le_iSup₂_of_le f hf (le_iSup₂_of_le y₀ hy₀ le_rfl)
    _ = ENNReal.ofReal c := he.2.2.1

private theorem deriv_rescaling_limsup_le {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ g₂ sol₁ sol₂ : (E → ℝ) → E' → ℝ → E'} {c₁ c₂ : ℝ}
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hw₂ : IsWellPosedOn ℱ 𝒱 g₂ sol₂)
    (he₁ : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ c₁) (he₂ : IsEssentialDynamics ℱ 𝒱 g₂ sol₂ c₂)
    {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    (hrel : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₂ f y t = deriv α t • g₁ f y (α t)) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (deriv α t)) Filter.atTop ≤
      ENNReal.ofReal (c₂ / c₁) := by
  have hc₁ : 0 < c₁ := (isEssentialDynamics_def ℱ 𝒱 g₁ sol₁ c₁ ▸ he₁).1
  set L_sup := Filter.limsup (fun t ↦ ENNReal.ofReal (deriv α t)) Filter.atTop
  by_contra hlt
  push Not at hlt
  have htend_r : Filter.Tendsto (fun r : ℝ ↦ ENNReal.ofReal (c₂ / r)) (𝓝[<] c₁)
      (𝓝 (ENNReal.ofReal (c₂ / c₁))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div continuousAt_id hc₁.ne')).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr_pos, hr_c₁⟩, hr_lt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsLT hc₁) (htend_r (Iio_mem_nhds hlt)))
  obtain ⟨f, hf, y₀, hy₀, l, hr_l, hl⟩ := exists_convergingDomain_gt he₁ hr_c₁
  have hev_r : ∀ᶠ t in Filter.atTop,
      r ≤ vecFieldSpectralRadius (g₁ f) (sol₁ f y₀ (α t)) (α t) :=
    (hl.comp hα.tendsto_atTop).eventually (Ici_mem_nhds hr_l)
  have hsup₂_p := limsup_spectralRadius_le he₂ hf hy₀
  have hmul_le : L_sup * ENNReal.ofReal r ≤ ENNReal.ofReal c₂ := by
    by_contra hmul_lt
    push Not at hmul_lt
    obtain ⟨M, hMc₂, hM_mul⟩ := exists_between hmul_lt
    have hev_M := Filter.eventually_lt_of_limsup_lt (hsup₂_p.trans_lt hMc₂)
    have hev_div : ∀ᶠ t in Filter.atTop, ENNReal.ofReal (deriv α t) ≤ M / ENNReal.ofReal r := by
      filter_upwards [Filter.eventually_gt_atTop 0, hev_r, hev_M] with t ht hr_t hM_t
      have hsol_eq := sol_eq_comp_timeRescaling hw₂ hw₁ hα hrel hf hy₀ ht.le
      have hspec : vecFieldSpectralRadius (g₂ f) (sol₂ f y₀ t) t =
          deriv α t * vecFieldSpectralRadius (g₁ f) (sol₁ f y₀ (α t)) (α t) := by
        rw [hsol_eq]
        exact vecFieldSpectralRadius_rescaled hα (hrel f hf) (sol₁ f y₀ (α t)) ht
      have hineq : ENNReal.ofReal (deriv α t) * ENNReal.ofReal r ≤ M := by
        calc
          ENNReal.ofReal (deriv α t) * ENNReal.ofReal r
              ≤ ENNReal.ofReal (deriv α t) *
                  ENNReal.ofReal (vecFieldSpectralRadius (g₁ f) (sol₁ f y₀ (α t)) (α t)) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hr_t) zero_le
          _ = ENNReal.ofReal (vecFieldSpectralRadius (g₂ f) (sol₂ f y₀ t) t) := by
            rw [← ENNReal.ofReal_mul (hα.deriv_pos ht).le, hspec]
          _ ≤ M := hM_t.le
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 hineq
    have hL_le : L_sup ≤ M / ENNReal.ofReal r :=
      Filter.limsup_le_of_le (by isBoundedDefault) hev_div
    exact hM_mul.not_ge ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hL_le)
  have hL_div : L_sup ≤ ENNReal.ofReal (c₂ / r) := by
    rw [ENNReal.ofReal_div_of_pos hr_pos]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 hmul_le
  exact hr_lt.not_ge hL_div

private theorem le_deriv_rescaling_liminf {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ g₂ sol₁ sol₂ : (E → ℝ) → E' → ℝ → E'} {c₁ c₂ : ℝ}
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hw₂ : IsWellPosedOn ℱ 𝒱 g₂ sol₂)
    (he₁ : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ c₁) (he₂ : IsEssentialDynamics ℱ 𝒱 g₂ sol₂ c₂)
    {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    (hrel : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₂ f y t = deriv α t • g₁ f y (α t)) :
    ENNReal.ofReal (c₂ / c₁) ≤
      Filter.liminf (fun t ↦ ENNReal.ofReal (deriv α t)) Filter.atTop := by
  have hc₁ : 0 < c₁ := (isEssentialDynamics_def ℱ 𝒱 g₁ sol₁ c₁ ▸ he₁).1
  have hc₂ : 0 < c₂ := (isEssentialDynamics_def ℱ 𝒱 g₂ sol₂ c₂ ▸ he₂).1
  set L_inf := Filter.liminf (fun t ↦ ENNReal.ofReal (deriv α t)) Filter.atTop
  by_contra hlt
  push Not at hlt
  have htend_d : Filter.Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((c₂ - δ) / (c₁ + δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (c₂ / c₁))) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ ENNReal.ofReal ((c₂ - δ) / (c₁ + δ))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by simpa using hc₁.ne'))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδ_pos, _⟩, hδ_lt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT hc₂) (htend_d (Ioi_mem_nhds hlt)))
  let r : ℝ := c₂ - δ
  let m : ℝ := c₁ + δ
  have hm_pos : 0 < m := add_pos hc₁ hδ_pos
  obtain ⟨f, hf, y₀, hy₀, l₂, hr_l₂, hl₂⟩ :=
    exists_convergingDomain_gt he₂ (sub_lt_self c₂ hδ_pos)
  have hev_r : ∀ᶠ t in Filter.atTop, r ≤ vecFieldSpectralRadius (g₂ f) (sol₂ f y₀ t) t :=
    hl₂.eventually (Ici_mem_nhds hr_l₂)
  have hsup₁_q :
      Filter.limsup (fun s ↦ ENNReal.ofReal (vecFieldSpectralRadius (g₁ f) (sol₁ f y₀ s) s))
        Filter.atTop < ENNReal.ofReal m :=
    (limsup_spectralRadius_le he₁ hf hy₀).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hm_pos).2 (lt_add_of_pos_right c₁ hδ_pos))
  have hev_m := hα.tendsto_atTop.eventually (Filter.eventually_lt_of_limsup_lt hsup₁_q)
  have hev_lb : ∀ᶠ t in Filter.atTop, ENNReal.ofReal (r / m) ≤ ENNReal.ofReal (deriv α t) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hev_r, hev_m] with t ht hr_t hm_t
    have hsol_eq := sol_eq_comp_timeRescaling hw₂ hw₁ hα hrel hf hy₀ ht.le
    have hspec : vecFieldSpectralRadius (g₂ f) (sol₂ f y₀ t) t =
        deriv α t * vecFieldSpectralRadius (g₁ f) (sol₁ f y₀ (α t)) (α t) := by
      rw [hsol_eq]
      exact vecFieldSpectralRadius_rescaled hα (hrel f hf) (sol₁ f y₀ (α t)) ht
    have hineq : ENNReal.ofReal r ≤ ENNReal.ofReal (deriv α t) * ENNReal.ofReal m := by
      calc
        ENNReal.ofReal r ≤ ENNReal.ofReal (vecFieldSpectralRadius (g₂ f) (sol₂ f y₀ t) t) :=
          ENNReal.ofReal_le_ofReal hr_t
        _ = ENNReal.ofReal (deriv α t) *
              ENNReal.ofReal (vecFieldSpectralRadius (g₁ f) (sol₁ f y₀ (α t)) (α t)) := by
          rw [hspec, ENNReal.ofReal_mul (hα.deriv_pos ht).le]
        _ ≤ ENNReal.ofReal (deriv α t) * ENNReal.ofReal m :=
          mul_le_mul_of_nonneg_left hm_t.le zero_le
    rw [ENNReal.ofReal_div_of_pos hm_pos]
    exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hm_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 hineq
  exact hδ_lt.not_ge (Filter.le_liminf_of_le (by isBoundedDefault) hev_lb)

/-- Unconditional derivative limit in the proof of `\ref{prop:welldef}` (`arxiv.tex` L465–491):
if `g₁, g₂` are well-posed `c₁, c₂`-essential dynamics related by time rescaling `α`, then
$\lim_{t \to \infty} \dot{\alpha}(t) = c_2 / c_1$. -/
theorem rescaling_deriv_tendsto {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ g₂ sol₁ sol₂ : (E → ℝ) → E' → ℝ → E'} {c₁ c₂ : ℝ}
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hw₂ : IsWellPosedOn ℱ 𝒱 g₂ sol₂)
    (he₁ : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ c₁) (he₂ : IsEssentialDynamics ℱ 𝒱 g₂ sol₂ c₂)
    {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    (hrel : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₂ f y t = deriv α t • g₁ f y (α t)) :
    Filter.Tendsto (deriv α) Filter.atTop (𝓝 (c₂ / c₁)) := by
  have hsup := deriv_rescaling_limsup_le hw₁ hw₂ he₁ he₂ hα hrel
  have hinf := le_deriv_rescaling_liminf hw₁ hw₂ he₁ he₂ hα hrel
  have he₁' := isEssentialDynamics_def ℱ 𝒱 g₁ sol₁ c₁ ▸ he₁
  have he₂' := isEssentialDynamics_def ℱ 𝒱 g₂ sol₂ c₂ ▸ he₂
  have htend_enn : Filter.Tendsto (fun t ↦ ENNReal.ofReal (deriv α t)) Filter.atTop
      (𝓝 (ENNReal.ofReal (c₂ / c₁))) :=
    tendsto_of_le_liminf_of_limsup_le hinf hsup
  have hcont : ContinuousAt ENNReal.toReal (ENNReal.ofReal (c₂ / c₁)) :=
    ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top
  have htend_real : Filter.Tendsto (fun t ↦ (ENNReal.ofReal (deriv α t)).toReal) Filter.atTop
      (𝓝 (c₂ / c₁)) := by
    have hc_pos : 0 ≤ c₂ / c₁ := (div_pos he₂'.1 he₁'.1).le
    simpa [Function.comp_def, ENNReal.toReal_ofReal hc_pos] using hcont.tendsto.comp htend_enn
  refine htend_real.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  exact ENNReal.toReal_ofReal (hα.deriv_pos ht).le

end RescalingDerivLimit

/-! ### 3. Sharp repairs of `\ref{prop:welldef}` -/

section RepairedPropWelldef

private theorem isTimeRescaling_mvt {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    {T t : ℝ} (hT : 0 < T) (ht : T < t) :
    ∃ ξ ∈ Set.Ioo T t, deriv α ξ = (α t - α T) / (t - T) :=
  exists_hasDerivAt_eq_slope α (deriv α) ht
    (hα.continuousOn.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hT.le)))
    fun _ hs ↦ (hα.differentiableAt_pos (hT.trans hs.1)).hasDerivAt

private theorem isTimeRescaling_eventually_bounds {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    {L q₁ q₂ : ℝ} (hlim : Filter.Tendsto (deriv α) Filter.atTop (𝓝 L))
    (hq₁ : q₁ < L) (hq₂ : L < q₂) :
    (∀ᶠ t in Filter.atTop, q₁ * t ≤ α t) ∧ (∀ᶠ t in Filter.atTop, α t ≤ q₂ * t) := by
  constructor
  · let m : ℝ := (q₁ + L) / 2
    have hm₁ : q₁ < m := by simp only [m]; linarith
    have hmL : m < L := by simp only [m]; linarith
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (Ici_mem_nhds hmL))
    let T₁ : ℝ := max T₀ 1
    have hT₁ : 0 < T₁ := by positivity
    refine Filter.eventually_atTop.2 ⟨max T₁ ((m * T₁ - α T₁) / (m - q₁)), fun t ht ↦ ?_⟩
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
    have hslope : α T₁ + m * (t - T₁) ≤ α t := by
      rcases ht1.eq_or_lt with rfl | ht_gt
      · simp
      · obtain ⟨ξ, hξ, hξ_eq⟩ := isTimeRescaling_mvt hα hT₁ ht_gt
        have hm_le : m ≤ deriv α ξ := hT₀ ξ ((le_max_left _ _).trans hξ.1.le)
        rw [hξ_eq, le_div_iff₀ (sub_pos.2 ht_gt)] at hm_le
        linarith
    have hlin := (div_le_iff₀' (sub_pos.2 hm₁)).1 ((le_max_right _ _).trans ht)
    linarith
  · let M : ℝ := (L + q₂) / 2
    have hLM : L < M := by simp only [M]; linarith
    have hMq₂ : M < q₂ := by simp only [M]; linarith
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (Iic_mem_nhds hLM))
    let T₂ : ℝ := max T₀ 1
    have hT₂ : 0 < T₂ := by positivity
    refine Filter.eventually_atTop.2 ⟨max T₂ ((α T₂ - M * T₂) / (q₂ - M)), fun t ht ↦ ?_⟩
    have ht1 : T₂ ≤ t := (le_max_left _ _).trans ht
    have hslope : α t ≤ α T₂ + M * (t - T₂) := by
      rcases ht1.eq_or_lt with rfl | ht_gt
      · simp
      · obtain ⟨ξ, hξ, hξ_eq⟩ := isTimeRescaling_mvt hα hT₂ ht_gt
        have hle_M : deriv α ξ ≤ M := hT₀ ξ ((le_max_left _ _).trans hξ.1.le)
        rw [hξ_eq, div_le_iff₀ (sub_pos.2 ht_gt)] at hle_M
        linarith
    have hlin := (div_le_iff₀' (sub_pos.2 hMq₂)).1 ((le_max_right _ _).trans ht)
    linarith

/-- Sharp repair of `\ref{prop:welldef}` for transported, nonincreasing, nonnegative worst-case
rates: if `β₂ t = β₁ (α t)` for `t > 0`, `AntitoneOn β₁ (Set.Ioi 0)`, `0 ≤ β₁ t` for `t > 0`,
and `0 < a < 1`, then the essential rates satisfy both `O`-bounds in `\ref{prop:welldef}`. -/
theorem prop_welldef_repaired_transported {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ g₂ sol₁ sol₂ : (E → ℝ) → E' → ℝ → E'} {c₁ c₂ : ℝ}
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hw₂ : IsWellPosedOn ℱ 𝒱 g₂ sol₂)
    (he₁ : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ c₁) (he₂ : IsEssentialDynamics ℱ 𝒱 g₂ sol₂ c₂)
    {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    (hrel : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₂ f y t = deriv α t • g₁ f y (α t))
    {β₁ β₂ : ℝ → ℝ} (hβ_eq : ∀ t > 0, β₂ t = β₁ (α t))
    (hβ_anti : AntitoneOn β₁ (Set.Ioi 0)) (hβ_nonneg : ∀ t > 0, 0 ≤ β₁ t)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    Asymptotics.IsBigO Filter.atTop (fun t ↦ essentialRate β₁ c₁ t)
        (fun t ↦ essentialRate β₂ c₂ (a * t)) ∧
      Asymptotics.IsBigO Filter.atTop (fun t ↦ essentialRate β₂ c₂ t)
        (fun t ↦ essentialRate β₁ c₁ (a * t)) := by
  have hc₁ : 0 < c₁ := (isEssentialDynamics_def ℱ 𝒱 g₁ sol₁ c₁ ▸ he₁).1
  have hc₂ : 0 < c₂ := (isEssentialDynamics_def ℱ 𝒱 g₂ sol₂ c₂ ▸ he₂).1
  have hlim := rescaling_deriv_tendsto hw₁ hw₂ he₁ he₂ hα hrel
  obtain ⟨hlow, hupp⟩ := isTimeRescaling_eventually_bounds hα hlim
    (mul_lt_of_lt_one_left (div_pos hc₂ hc₁) ha₁)
    (lt_mul_of_one_lt_left (div_pos hc₂ hc₁) (one_lt_one_div ha₀ ha₁))
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    have ht_at : Filter.Tendsto (fun t : ℝ ↦ a * t / c₂) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (div_pos ha₀ hc₂) tendsto_id).congr
        fun t ↦ by simp only [id_eq]; ring
    filter_upwards [Filter.eventually_gt_atTop 0, ht_at.eventually hupp] with t ht hα_le
    have harg₁ : 0 < t / c₁ := div_pos ht hc₁
    have harg₂ : 0 < a * t / c₂ := div_pos (mul_pos ha₀ ht) hc₂
    have hα_pos : 0 < α (a * t / c₂) := hα.pos_of_pos harg₂
    have hα_le' : α (a * t / c₂) ≤ t / c₁ := by
      have hmul : (1 / a) * (c₂ / c₁) * (a * t / c₂) = t / c₁ := by
        field_simp [ha₀.ne', hc₁.ne', hc₂.ne']
      linarith
    simp only [essentialRate_apply, Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (hβ_nonneg (t / c₁) harg₁), hβ_eq (a * t / c₂) harg₂,
      abs_of_nonneg (hβ_nonneg _ hα_pos)]
    exact hβ_anti hα_pos harg₁ hα_le'
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    have ht_at : Filter.Tendsto (fun t : ℝ ↦ t / c₂) Filter.atTop Filter.atTop := by
      simpa [div_eq_inv_mul] using Filter.Tendsto.const_mul_atTop (inv_pos.2 hc₂) tendsto_id
    filter_upwards [Filter.eventually_gt_atTop 0, ht_at.eventually hlow] with t ht hα_ge
    have harg₁ : 0 < a * t / c₁ := div_pos (mul_pos ha₀ ht) hc₁
    have harg₂ : 0 < t / c₂ := div_pos ht hc₂
    have hα_pos : 0 < α (t / c₂) := hα.pos_of_pos harg₂
    have hα_ge' : a * t / c₁ ≤ α (t / c₂) := by
      have hmul : a * (c₂ / c₁) * (t / c₂) = a * t / c₁ := by field_simp [hc₁.ne', hc₂.ne']
      linarith
    simp only [essentialRate_apply, Real.norm_eq_abs, one_mul]
    rw [hβ_eq (t / c₂) harg₂, abs_of_nonneg (hβ_nonneg _ hα_pos),
      abs_of_nonneg (hβ_nonneg (a * t / c₁) harg₁)]
    exact hβ_anti harg₁ hα_pos hα_ge'

/-- Canonical tight worst-case rate at time `t` obtained by taking the pointwise supremum of
`Φ f (sol f y₀) t` over `(f, y₀) ∈ ℱ ×ˢ 𝒱`. -/
noncomputable def tightWorstCaseRate {E E' : Type*} (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (sol : (E → ℝ) → E' → ℝ → E') (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol p.1 p.2) t) '' (ℱ ×ˢ 𝒱))

/-- Definitional unfolding of `tightWorstCaseRate`. -/
theorem tightWorstCaseRate_def {E E' : Type*} (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (sol : (E → ℝ) → E' → ℝ → E') (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ) :
    tightWorstCaseRate ℱ 𝒱 sol Φ =
      fun t ↦ sSup ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol p.1 p.2) t) '' (ℱ ×ˢ 𝒱)) := by
  rfl

/-- Pointwise evaluation of `tightWorstCaseRate`. -/
@[simp, grind =]
theorem tightWorstCaseRate_apply {E E' : Type*} (ℱ : Set (E → ℝ)) (𝒱 : Set E')
    (sol : (E → ℝ) → E' → ℝ → E') (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ) (t : ℝ) :
    tightWorstCaseRate ℱ 𝒱 sol Φ t =
      sSup ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol p.1 p.2) t) '' (ℱ ×ˢ 𝒱)) := by
  rfl

/-- Sharp repair of `\ref{prop:welldef}` via `tightWorstCaseRate`: when the pointwise supremum is
bounded above at each `t > 0`, and `Φ` is nonnegative, nonincreasing along `sol₁` trajectories on
`(0, ∞)`, depends only on values on `[0, ∞)`, and is invariant under time rescaling `α`, both
`tightWorstCaseRate` functions are valid worst-case rates (`IsWorstCaseRate`) and their essential
rates satisfy both `O`-bounds in `\ref{prop:welldef}`. -/
theorem prop_welldef_repaired_tight_sup {E E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ℱ : Set (E → ℝ)} {𝒱 : Set E'}
    {g₁ g₂ sol₁ sol₂ : (E → ℝ) → E' → ℝ → E'} {c₁ c₂ : ℝ}
    (hw₁ : IsWellPosedOn ℱ 𝒱 g₁ sol₁) (hw₂ : IsWellPosedOn ℱ 𝒱 g₂ sol₂)
    (he₁ : IsEssentialDynamics ℱ 𝒱 g₁ sol₁ c₁) (he₂ : IsEssentialDynamics ℱ 𝒱 g₂ sol₂ c₂)
    {α : ℝ → ℝ} (hα : IsTimeRescaling α)
    (hrel : ∀ f ∈ ℱ, ∀ t > 0, ∀ y : E', g₂ f y t = deriv α t • g₁ f y (α t))
    (Φ : (E → ℝ) → (ℝ → E') → ℝ → ℝ)
    (hbdd : ∀ t > 0,
      BddAbove ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol₁ p.1 p.2) t) '' (ℱ ×ˢ 𝒱)))
    (hΦ_nonneg : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ t > 0, 0 ≤ Φ f (sol₁ f y₀) t)
    (hΦ_anti : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, AntitoneOn (fun t ↦ Φ f (sol₁ f y₀) t) (Set.Ioi 0))
    (hΦ_eqOn : ∀ f ∈ ℱ, ∀ y₁ y₂ : ℝ → E',
      Set.EqOn y₁ y₂ (Set.Ici 0) → ∀ t > 0, Φ f y₁ t = Φ f y₂ t)
    (hΦ_inv : ∀ f ∈ ℱ, ∀ y : ℝ → E', ∀ t > 0, Φ f (fun s ↦ y (α s)) t = Φ f y (α t))
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    IsWorstCaseRate ℱ 𝒱 sol₁ Φ (tightWorstCaseRate ℱ 𝒱 sol₁ Φ) ∧
      IsWorstCaseRate ℱ 𝒱 sol₂ Φ (tightWorstCaseRate ℱ 𝒱 sol₂ Φ) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun t ↦ essentialRate (tightWorstCaseRate ℱ 𝒱 sol₁ Φ) c₁ t)
        (fun t ↦ essentialRate (tightWorstCaseRate ℱ 𝒱 sol₂ Φ) c₂ (a * t)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun t ↦ essentialRate (tightWorstCaseRate ℱ 𝒱 sol₂ Φ) c₂ t)
        (fun t ↦ essentialRate (tightWorstCaseRate ℱ 𝒱 sol₁ Φ) c₁ (a * t)) := by
  let β₁ := tightWorstCaseRate ℱ 𝒱 sol₁ Φ
  let β₂ := tightWorstCaseRate ℱ 𝒱 sol₂ Φ
  have hΦ_eq : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, ∀ t > 0, Φ f (sol₂ f y₀) t = Φ f (sol₁ f y₀) (α t) := by
    intro f hf y₀ hy₀ t ht
    have hsol : Set.EqOn (sol₂ f y₀) (fun s ↦ sol₁ f y₀ (α s)) (Set.Ici 0) :=
      fun s hs ↦ sol_eq_comp_timeRescaling hw₂ hw₁ hα hrel hf hy₀ hs
    rw [hΦ_eqOn f hf _ _ hsol t ht, hΦ_inv f hf (sol₁ f y₀) t ht]
  have himg_eq : ∀ t > 0,
      ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol₂ p.1 p.2) t) '' (ℱ ×ˢ 𝒱)) =
        ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol₁ p.1 p.2) (α t)) '' (ℱ ×ˢ 𝒱)) := by
    intro t ht; ext r; constructor <;> rintro ⟨⟨f, y₀⟩, ⟨hf, hy₀⟩, rfl⟩
    · exact ⟨(f, y₀), ⟨hf, hy₀⟩, (hΦ_eq f hf y₀ hy₀ t ht).symm⟩
    · exact ⟨(f, y₀), ⟨hf, hy₀⟩, hΦ_eq f hf y₀ hy₀ t ht⟩
  have hβ_eq : ∀ t > 0, β₂ t = β₁ (α t) := fun t ht ↦ by
    simp only [β₁, β₂, tightWorstCaseRate_apply, himg_eq t ht]
  have hbdd₂ : ∀ t > 0,
      BddAbove ((fun p : (E → ℝ) × E' ↦ Φ p.1 (sol₂ p.1 p.2) t) '' (ℱ ×ˢ 𝒱)) := fun t ht ↦
    himg_eq t ht ▸ hbdd (α t) (hα.pos_of_pos ht)
  have hne : (ℱ ×ˢ 𝒱).Nonempty := by
    obtain ⟨p, hp⟩ := (isEssentialDynamics_def ℱ 𝒱 g₁ sol₁ c₁ ▸ he₁).2.1
    rw [mem_convergingDomain_iff] at hp
    exact ⟨p, hp.1, hp.2.1⟩
  have hwc₁ : IsWorstCaseRate ℱ 𝒱 sol₁ Φ β₁ := by
    rw [isWorstCaseRate_iff]
    exact fun f hf y₀ hy₀ ↦ ⟨1, zero_lt_one, fun t _ ↦
      le_csSup (hbdd t (by positivity)) ⟨(f, y₀), ⟨hf, hy₀⟩, rfl⟩⟩
  have hwc₂ : IsWorstCaseRate ℱ 𝒱 sol₂ Φ β₂ := by
    rw [isWorstCaseRate_iff]
    exact fun f hf y₀ hy₀ ↦ ⟨1, zero_lt_one, fun t _ ↦
      le_csSup (hbdd₂ t (by positivity)) ⟨(f, y₀), ⟨hf, hy₀⟩, rfl⟩⟩
  have hβ_nonneg : ∀ t > 0, 0 ≤ β₁ t := fun t ht ↦
    Real.sSup_nonneg fun _ ⟨⟨f, y₀⟩, ⟨hf, hy₀⟩, hr⟩ ↦ hr ▸ hΦ_nonneg f hf y₀ hy₀ t ht
  have hβ_anti : AntitoneOn β₁ (Set.Ioi 0) := fun t₁ ht₁ t₂ ht₂ hle ↦
    csSup_le (hne.image _) fun _ ⟨⟨f, y₀⟩, ⟨hf, hy₀⟩, hr⟩ ↦
      hr ▸ (hΦ_anti f hf y₀ hy₀ ht₁ ht₂ hle).trans
        (le_csSup (hbdd t₁ ht₁) ⟨(f, y₀), ⟨hf, hy₀⟩, rfl⟩)
  obtain ⟨h12, h21⟩ := prop_welldef_repaired_transported hw₁ hw₂ he₁ he₂ hα hrel hβ_eq
    hβ_anti hβ_nonneg ha₀ ha₁
  exact ⟨hwc₁, hwc₂, h12, h21⟩

end RepairedPropWelldef

/-! ### 4. Remark on uniqueness of exponents and sharpness of `a < 1` (`arxiv.tex` L499–508) -/

section RemarkConsequences

/-- Uniqueness of inverse-polynomial essential rate exponents (`arxiv.tex` L500): if `t^(-p₁)`
and `t^(-p₂)` are two-sided essentially equivalent across all `a ∈ (0, 1)`, then `p₁ = p₂`. -/
theorem poly_exponent_unique_of_essential_equiv {p₁ p₂ : ℝ}
    (h12 : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ t ^ (-p₁)) (fun t : ℝ ↦ (a * t) ^ (-p₂)))
    (h21 : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ t ^ (-p₂)) (fun t : ℝ ↦ (a * t) ^ (-p₁))) :
    p₁ = p₂ := by
  have le_of_bigO : ∀ {q₁ q₂ : ℝ},
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ t ^ (-q₁))
        (fun t : ℝ ↦ ((1 / 2 : ℝ) * t) ^ (-q₂)) → q₂ ≤ q₁ := by
    intro q₁ q₂ hO
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hO
    have hev : ∀ᶠ t : ℝ in Filter.atTop, t ^ (q₂ - q₁) ≤ C * (1 / 2 : ℝ) ^ (-q₂) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hC] with t ht₁ hCt
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht₁
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hmul : ((1 / 2 : ℝ) * t) ^ (-q₂) = (1 / 2 : ℝ) ^ (-q₂) * t ^ (-q₂) :=
        Real.mul_rpow hhalf.le ht_pos.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
        abs_of_pos (Real.rpow_pos_of_pos (mul_pos hhalf ht_pos) _), hmul] at hCt
      calc
        t ^ (q₂ - q₁) = t ^ (-q₁) * t ^ q₂ := by
          rw [← Real.rpow_add ht_pos, show -q₁ + q₂ = q₂ - q₁ by ring]
        _ ≤ (C * ((1 / 2 : ℝ) ^ (-q₂) * t ^ (-q₂))) * t ^ q₂ :=
          mul_le_mul_of_nonneg_right hCt (Real.rpow_pos_of_pos ht_pos _).le
        _ = C * (1 / 2 : ℝ) ^ (-q₂) * (t ^ (-q₂) * t ^ q₂) := by ring
        _ = C * (1 / 2 : ℝ) ^ (-q₂) := by
          rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨t, hgt, hTt⟩ := (((tendsto_rpow_atTop (sub_pos.2 hlt)).eventually
      (Filter.eventually_gt_atTop (C * (1 / 2 : ℝ) ^ (-q₂)))).and
      (Filter.eventually_ge_atTop T)).exists
    exact hgt.not_ge (hT t hTt)
  exact le_antisymm (le_of_bigO (h21 (1 / 2) (by norm_num)))
    (le_of_bigO (h12 (1 / 2) (by norm_num)))

/-- Uniqueness of exponential essential rate exponents (`arxiv.tex` L501): if `exp (-q₁ * t)`
and `exp (-q₂ * t)` are two-sided essentially equivalent across `a ∈ (0, 1)`, then `q₁ = q₂`. -/
theorem exp_exponent_unique_of_essential_equiv {q₁ q₂ : ℝ}
    (h12 : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-q₁ * t))
        (fun t : ℝ ↦ Real.exp (-q₂ * (a * t))))
    (h21 : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-q₂ * t))
        (fun t : ℝ ↦ Real.exp (-q₁ * (a * t)))) :
    q₁ = q₂ := by
  have le_of_forall_bigO : ∀ {r₁ r₂ : ℝ},
      (∀ a ∈ Set.Ioo (0 : ℝ) 1,
        Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-r₁ * t))
          (fun t : ℝ ↦ Real.exp (-r₂ * (a * t)))) → r₂ ≤ r₁ := by
    intro r₁ r₂ hO
    have ha_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1, a * r₂ ≤ r₁ := by
      intro a ha
      by_contra hlt; push Not at hlt
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 (hO a ha)
      have hev : ∀ᶠ t : ℝ in Filter.atTop, Real.exp ((a * r₂ - r₁) * t) ≤ C := by
        filter_upwards [hC] with t hCt
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _)] at hCt
        calc
          Real.exp ((a * r₂ - r₁) * t) = Real.exp (-r₁ * t) * Real.exp (r₂ * (a * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          _ ≤ (C * Real.exp (-r₂ * (a * t))) * Real.exp (r₂ * (a * t)) :=
            mul_le_mul_of_nonneg_right hCt (Real.exp_pos _).le
          _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
      have htend := Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop (sub_pos.2 hlt) tendsto_id)
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
      obtain ⟨t, hgt, hTt⟩ := ((htend.eventually (Filter.eventually_gt_atTop C)).and
        (Filter.eventually_ge_atTop T)).exists
      exact hgt.not_ge (hT t hTt)
    have htend_a : Filter.Tendsto (fun a : ℝ ↦ a * r₂) (𝓝[<] 1) (𝓝 r₂) := by
      simpa using ((continuousAt_id (x := (1 : ℝ))).mul_const r₂).tendsto.mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto htend_a (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) ha_le)
  exact le_antisymm (le_of_forall_bigO h21) (le_of_forall_bigO h12)

/-- Sharpness of the strict condition `a < 1` (`arxiv.tex` L504–507): for `c₁, c₂ > 0`, the
rescaling `α t = (c₂ / c₁) * (t - Real.log (t + 1))` is a valid time-rescaling with
`lim_{t → ∞} deriv α t = c₂ / c₁`, yet for `β₁ t = Real.exp (-c₁ * t)` and `β₂ t = β₁ (α t)`,
`essentialRate β₂ c₂` is not `O(essentialRate β₁ c₁)`. -/
theorem rem_welldef_sharpness_a_lt_one {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let α : ℝ → ℝ := fun t ↦ (c₂ / c₁) * (t - Real.log (t + 1))
    let β₁ : ℝ → ℝ := fun t ↦ Real.exp (-c₁ * t)
    let β₂ : ℝ → ℝ := fun t ↦ β₁ (α t)
    IsTimeRescaling α ∧
      Filter.Tendsto (deriv α) Filter.atTop (𝓝 (c₂ / c₁)) ∧
      ¬ Asymptotics.IsBigO Filter.atTop (fun t ↦ essentialRate β₂ c₂ t)
          (fun t ↦ essentialRate β₁ c₁ t) := by
  intro α β₁ β₂
  have hderiv_pos : ∀ t > 0, HasDerivAt α ((c₂ / c₁) * (1 - (t + 1)⁻¹)) t := by
    intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (t + 1)) t := by
      simpa using ((hasDerivAt_id t).add_const 1).log ht1
    simpa [α, one_div] using ((hasDerivAt_id t).sub hlog).const_mul (c₂ / c₁)
  have hres : IsTimeRescaling α := by
    rw [isTimeRescaling_iff]
    refine ⟨by simp [α], ?_, fun t ht ↦ ?_, ?_⟩
    · refine continuousOn_const.mul (continuousOn_id.sub fun t ht ↦ ?_)
      have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ici.1 ht]
      exact ((Real.continuousAt_log ht1).comp_of_eq
        ((continuousAt_id (x := t)).add_const (1 : ℝ)) rfl).continuousWithinAt
    · refine ⟨(hderiv_pos t ht).differentiableAt, ?_⟩
      rw [(hderiv_pos t ht).deriv]
      exact mul_pos (div_pos hc₂ hc₁) (sub_pos.2 ((inv_lt_one_iff₀).2 (Or.inr (by linarith))))
    · have hslope : ∀ t ≥ 1, 1 - Real.log 2 + (1 / 2 : ℝ) * (t - 1) ≤ t - Real.log (t + 1) := by
        intro t ht
        rcases ht.eq_or_lt with rfl | ht_gt
        · norm_num
        · let g : ℝ → ℝ := fun s ↦ s - Real.log (s + 1)
          have hcont : ContinuousOn g (Set.Icc 1 t) := by
            refine continuousOn_id.sub fun s hs ↦ ?_
            have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
            exact ((Real.continuousAt_log hs1).comp_of_eq
              ((continuousAt_id (x := s)).add_const (1 : ℝ)) rfl).continuousWithinAt
          have hder : ∀ s ∈ Set.Ioo 1 t, HasDerivAt g (1 - (s + 1)⁻¹) s := fun s hs ↦ by
            simpa [one_div] using (hasDerivAt_id s).fun_sub
              (((hasDerivAt_id s).add_const 1).log (by simp only [id_eq]; linarith [hs.1]))
          obtain ⟨ξ, hξ, hξ_eq⟩ :=
            exists_hasDerivAt_eq_slope g (fun s ↦ 1 - (s + 1)⁻¹) ht_gt hcont hder
          have hhalf : (1 / 2 : ℝ) ≤ 1 - (ξ + 1)⁻¹ := by
            have hinv : (ξ + 1)⁻¹ ≤ 1 / 2 := by
              rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [hξ.1])
            linarith
          rw [hξ_eq, le_div_iff₀ (sub_pos.2 ht_gt)] at hhalf
          have hg1 : g 1 = 1 - Real.log 2 := by norm_num [g]
          linarith
      have htend_base : Filter.Tendsto (fun t : ℝ ↦ t - Real.log (t + 1))
          Filter.atTop Filter.atTop := by
        refine tendsto_atTop_mono' Filter.atTop
          (Filter.eventually_ge_atTop 1 |>.mono fun t ht ↦ hslope t ht) ?_
        simpa [add_comm, sub_eq_add_neg] using ((Filter.Tendsto.const_mul_atTop (by norm_num)
          (tendsto_id.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds)
      exact Filter.Tendsto.const_mul_atTop (div_pos hc₂ hc₁) htend_base
  refine ⟨hres, ?_, ?_⟩
  · have htend_inv : Filter.Tendsto (fun t : ℝ ↦ (c₂ / c₁) * (1 - (t + 1)⁻¹))
        Filter.atTop (𝓝 (c₂ / c₁)) := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ (t + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (c₂ / c₁)
    refine htend_inv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    exact (hderiv_pos t ht).deriv.symm
  · intro hO; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hO
    have hev : ∀ᶠ t : ℝ in Filter.atTop, Real.exp (c₂ * Real.log (t / c₂ + 1)) ≤ C := by
      filter_upwards [Filter.eventually_gt_atTop 0, hC] with t ht hCt
      simp only [essentialRate_apply, β₁, β₂, α, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] at hCt
      have heq₁ : -c₁ * (t / c₁) = -t := by field_simp [hc₁.ne']
      have heq₂ : -c₁ * ((c₂ / c₁) * (t / c₂ - Real.log (t / c₂ + 1))) =
          -t + c₂ * Real.log (t / c₂ + 1) := by
        field_simp [hc₁.ne', hc₂.ne']; ring
      rw [heq₁, heq₂, Real.exp_add] at hCt
      have hmul : Real.exp (-t) * Real.exp (c₂ * Real.log (t / c₂ + 1)) ≤ Real.exp (-t) * C :=
        by linarith
      exact (mul_le_mul_iff_right₀ (Real.exp_pos (-t))).1 hmul
    have htend_log : Filter.Tendsto (fun t : ℝ ↦ Real.exp (c₂ * Real.log (t / c₂ + 1)))
        Filter.atTop Filter.atTop := by
      have ht_div : Filter.Tendsto (fun t : ℝ ↦ t / c₂ + 1) Filter.atTop Filter.atTop := by
        simpa [div_eq_inv_mul] using
          (Filter.Tendsto.const_mul_atTop (inv_pos.2 hc₂) tendsto_id).atTop_add
            tendsto_const_nhds
      exact Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hc₂ (Real.tendsto_log_atTop.comp ht_div))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨t, hgt, hTt⟩ := ((htend_log.eventually (Filter.eventually_gt_atTop C)).and
      (Filter.eventually_ge_atTop T)).exists
    exact hgt.not_ge (hT t hTt)

/-- Sub-exponential indistinguishability remark (`arxiv.tex` L501–502): for every `a ∈ (0, 1)`,
`exp (-t) / t = O(exp (-a * t))` and `exp (-t) = O(exp (-a * t) / (a * t))`, even though
`exp (-t)` is not `O(exp (-t) / t)`. -/
theorem rem_welldef_exp_vs_exp_div_t :
    (∀ a ∈ Set.Ioo (0 : ℝ) 1,
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-t) / t)
        (fun t ↦ Real.exp (-a * t)) ∧
      Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-t))
        (fun t ↦ Real.exp (-a * t) / (a * t))) ∧
    ¬ Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-t))
        (fun t ↦ Real.exp (-t) / t) := by
  constructor
  · intro a ⟨ha₀, ha₁⟩
    constructor
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht_pos.le),
        abs_of_pos (Real.exp_pos _)]
      exact (div_le_self (Real.exp_pos _).le ht).trans (Real.exp_le_exp.2 (by nlinarith))
    · refine Asymptotics.IsBigO.of_bound (a / (1 - a)) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have h1a : 0 < 1 - a := sub_pos.2 ha₁
      have hat : 0 < a * t := mul_pos ha₀ ht_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (div_nonneg (Real.exp_pos _).le hat.le), ← mul_div_assoc]
      have hexp_ge : (1 - a) * t ≤ Real.exp ((1 - a) * t) := by
        linarith [Real.add_one_le_exp ((1 - a) * t)]
      have hmul : a * t * Real.exp (-t) ≤ (a / (1 - a)) * Real.exp (-a * t) := by
        calc
          a * t * Real.exp (-t) = (a / (1 - a)) * ((1 - a) * t) * Real.exp (-t) := by
            field_simp [h1a.ne']
          _ ≤ (a / (1 - a)) * Real.exp ((1 - a) * t) * Real.exp (-t) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hexp_ge (div_nonneg ha₀.le h1a.le)
          _ = (a / (1 - a)) * Real.exp (-a * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact (le_div_iff₀ hat).2 (by linarith)
  · intro hO; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hO
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hC
    let t : ℝ := max T (max 1 (|C| + 1))
    have htT : T ≤ t := le_max_left _ _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
    have htC : |C| + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have hbd := hT t htT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht_pos.le)] at hbd
    have hmul : t * Real.exp (-t) ≤ C * Real.exp (-t) := by
      have h := mul_le_mul_of_nonneg_left hbd ht_pos.le
      rwa [← mul_assoc, mul_comm t C, mul_assoc, mul_div_cancel₀ _ ht_pos.ne'] at h
    have ht_le_C : t ≤ C := (mul_le_mul_iff_left₀ (Real.exp_pos (-t))).1 hmul
    linarith [le_abs_self C]

end RemarkConsequences

end Papers.arxiv_2512_23317
