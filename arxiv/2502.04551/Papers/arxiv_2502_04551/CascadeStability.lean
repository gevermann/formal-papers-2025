module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Ruikun Zhou, Jun Liu, Kirsten
   Morris, "Stability of Jordan Recurrent Neural Network Estimator", arXiv:2502.04551,
   https://arxiv.org/abs/2502.04551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04551.EstimatorDynamics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Comparison Functions, ISS-Lyapunov Stability, and Cascade GAS Theorem

This module formalizes the comparison function classes $\mathcal{K}$, $\mathcal{K}_\infty$, and
$\mathcal{KL}$, global asymptotic stability (GAS), discrete-time input-to-state stability (ISS),
ISS-Lyapunov functions, and the main cascade stability theorem (Theorem 3.6) from Section 3 of
Kaur, Zhou, Liu, and Morris (`arXiv:2502.04551`):

1. **Comparison functions (Definitions 3.1 and 3.2)**: `IsClassK`, `IsClassKInf`, and `IsClassKL`
   on $[0, \infty)$, together with closure under sums, compositions, scalar multiplication, and
   half-time rescaling `halfTimeKL`.
2. **Global asymptotic stability, ISS, and ISS-Lyapunov functions (Definitions 3.3–3.5)**:
   `IsOriginGAS` (including `isOriginGAS_of_classKL_bound`), `prefixSupNorm`, `IsDiscreteISS`,
   `IsInstantaneousISS`, and `IsISSLyapunov`.
3. **Main cascade stability theorem (Theorem 3.6)**: `cascade_isOriginGAS_of_isDiscreteISS`
   (proved unconditionally under causal discrete-time ISS via half-time splitting),
   `cascade_isOriginGAS_of_isInstantaneousISS` (the direct three-term $\mathcal{KL}$ sum bound),
   and the JRN estimator corollary `jrn_cascade_isOriginGAS`.

## Main declarations

- `IsClassK`, `IsClassKInf`, `IsClassKL`, `isClassKInf_const_mul_id`, `isClassKInf_const_mul_sq`,
  `IsClassKL.add`, `IsClassKL.comp_classK_left`, `IsClassKL.comp_classK_right`, `halfTimeKL`,
  `IsClassKL.halfTimeKL`.
- `IsOriginGAS`, `isOriginGAS_of_classKL_bound`, `prefixSupNorm`, `IsDiscreteISS`,
  `IsInstantaneousISS`, `IsISSLyapunov`.
- `cascade_isOriginGAS_of_isDiscreteISS`, `cascade_isOriginGAS_of_isInstantaneousISS`,
  `jrn_cascade_isOriginGAS`.

## Source correspondence

In `root.tex` (`arXiv:2502.04551`,
Section 3 `\label{sec:stability}`):
- Definition 3.1 (lines 146–149): `IsClassK`, `IsClassKInf`.
- Definition 3.2 (lines 150–152): `IsClassKL`.
- Definition 3.3 (lines 154–163, Eqs. (6)–(7)): `IsOriginGAS`, `isOriginGAS_of_classKL_bound`.
- Definition 3.4 (lines 165–171, Eq. (8)): `prefixSupNorm`, `IsDiscreteISS`.
- Definition 3.5 (`\label{Def:ISS}`, lines 173–185, Eqs. (9)–(10)): `IsISSLyapunov`.
- Theorem 3.6 (`\label{thm:stable}`, lines 187–206): `cascade_isOriginGAS_of_isDiscreteISS`,
  `cascade_isOriginGAS_of_isInstantaneousISS`, `jrn_cascade_isOriginGAS`.

## Formalization notes

In the proof of Theorem 3.6, the paper writes
$\|e^{(t)}(\eta, x)\| \le \beta_2(\|\eta\|, t) + \gamma(\|x^{(t)}\|)$ with the time-$t$ norm
$\|x^{(t)}\|$ instead of $\sup_{0 \le s < t} \|x^{(s)}\|$. Theorem 3.6 holds unconditionally under
the standard causal discrete-time ISS bound (`cascade_isOriginGAS_of_isDiscreteISS`) via half-time
splitting, and the direct three-term sum $\beta_1 + \beta_2 + \gamma \circ \beta_1$ holds whenever
the instantaneous bound is satisfied (`cascade_isOriginGAS_of_isInstantaneousISS`).
-/

@[expose] public section

open Filter Dynamics
open scoped Topology NNReal

namespace Papers.arxiv_2502_04551

/-! ### 1. Comparison functions: $\mathcal{K}$, $\mathcal{K}_\infty$, and $\mathcal{KL}$ -/

section ComparisonFunctions

/-- A function $\alpha : \mathbb{R} \to \mathbb{R}$ is a class-$\mathcal{K}$ function on
$[0, \infty)$ if it is continuous on $[0, \infty)$, strictly increasing on $[0, \infty)$, and
satisfies $\alpha(0) = 0$. -/
def IsClassK (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Set.Ici 0) ∧ StrictMonoOn α (Set.Ici 0) ∧ α 0 = 0

/-- Definitional unfolding of `IsClassK`. -/
theorem isClassK_def (α : ℝ → ℝ) :
    IsClassK α ↔ ContinuousOn α (Set.Ici 0) ∧ StrictMonoOn α (Set.Ici 0) ∧ α 0 = 0 := Iff.rfl

/-- A class-$\mathcal{K}_\infty$ function is a class-$\mathcal{K}$ function satisfying
$\alpha(r) \to \infty$ as $r \to \infty$. -/
def IsClassKInf (α : ℝ → ℝ) : Prop :=
  IsClassK α ∧ Tendsto α atTop atTop

/-- Definitional unfolding of `IsClassKInf`. -/
theorem isClassKInf_def (α : ℝ → ℝ) :
    IsClassKInf α ↔ IsClassK α ∧ Tendsto α atTop atTop := Iff.rfl

/-- A function $\beta : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is a class-$\mathcal{KL}$
function on $[0, \infty) \times [0, \infty)$ if it is jointly continuous on $[0, \infty)^2$,
$\beta(\cdot, t)$ is class-$\mathcal{K}$ for every $t \ge 0$, and $\beta(r, \cdot)$ is antitone on
$[0, \infty)$ with $\beta(r, t) \to 0$ as $t \to \infty$ for every $r \ge 0$. -/
def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
  (∀ t ≥ 0, IsClassK (fun r ↦ β r t)) ∧
  (∀ r ≥ 0, AntitoneOn (fun t ↦ β r t) (Set.Ici 0)) ∧
  (∀ r ≥ 0, Tendsto (fun t ↦ β r t) atTop (𝓝 0))

/-- Definitional unfolding of `IsClassKL`. -/
theorem isClassKL_def (β : ℝ → ℝ → ℝ) :
    IsClassKL β ↔
      ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ t ≥ 0, IsClassK (fun r ↦ β r t)) ∧
      (∀ r ≥ 0, AntitoneOn (fun t ↦ β r t) (Set.Ici 0)) ∧
      (∀ r ≥ 0, Tendsto (fun t ↦ β r t) atTop (𝓝 0)) := Iff.rfl

lemma IsClassK.map_zero {α : ℝ → ℝ} (hα : IsClassK α) : α 0 = 0 := hα.2.2

lemma IsClassK.monotoneOn {α : ℝ → ℝ} (hα : IsClassK α) : MonotoneOn α (Set.Ici 0) :=
  hα.2.1.monotoneOn

lemma IsClassK.nonneg {α : ℝ → ℝ} (hα : IsClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := by
  rw [← hα.map_zero]
  exact hα.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr

lemma IsClassK.pos_of_pos {α : ℝ → ℝ} (hα : IsClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r := by
  rw [← hα.map_zero]
  exact hα.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr

lemma IsClassK.add {α₁ α₂ : ℝ → ℝ} (h₁ : IsClassK α₁) (h₂ : IsClassK α₂) :
    IsClassK (fun r ↦ α₁ r + α₂ r) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, by simp [h₁.map_zero, h₂.map_zero]⟩

lemma IsClassK.comp {α₁ α₂ : ℝ → ℝ} (h₁ : IsClassK α₁) (h₂ : IsClassK α₂) :
    IsClassK (fun r ↦ α₁ (α₂ r)) := by
  refine ⟨h₁.1.comp h₂.1 fun r hr ↦ Set.mem_Ici.mpr (h₂.nonneg (Set.mem_Ici.mp hr)), ?_,
    by simp [h₂.map_zero, h₁.map_zero]⟩
  intro a ha b hb hab
  exact h₁.2.1 (Set.mem_Ici.mpr (h₂.nonneg (Set.mem_Ici.mp ha)))
    (Set.mem_Ici.mpr (h₂.nonneg (Set.mem_Ici.mp hb))) (h₂.2.1 ha hb hab)

lemma IsClassK.const_mul {c : ℝ} (hc : 0 < c) {α : ℝ → ℝ} (hα : IsClassK α) :
    IsClassK (fun r ↦ c * α r) :=
  ⟨continuousOn_const.mul hα.1,
    fun _ ha _ hb hab ↦ mul_lt_mul_of_pos_left (hα.2.1 ha hb hab) hc,
    by simp [hα.map_zero]⟩

/-- Linear scaling `r ↦ c * r` with `0 < c` is a class-$\mathcal{K}_\infty$ function. -/
theorem isClassKInf_const_mul_id {c : ℝ} (hc : 0 < c) : IsClassKInf (fun r ↦ c * r) := by
  refine ⟨⟨continuousOn_const.mul continuousOn_id, ?_, by simp⟩, ?_⟩
  · intro a _ b _ hab
    exact mul_lt_mul_of_pos_left hab hc
  · exact tendsto_id.const_mul_atTop hc

/-- Quadratic scaling `r ↦ c * r ^ 2` with `0 < c` is a class-$\mathcal{K}_\infty$ function. -/
theorem isClassKInf_const_mul_sq {c : ℝ} (hc : 0 < c) : IsClassKInf (fun r ↦ c * r ^ 2) := by
  refine ⟨⟨continuousOn_const.mul (continuousOn_id.pow 2), ?_, by simp⟩, ?_⟩
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
    exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hab) hc
  · have hpow : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact hpow.const_mul_atTop hc

lemma IsClassKL.map_zero_left {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) :
    β 0 t = 0 :=
  (hβ.2.1 t ht).map_zero

lemma IsClassKL.nonneg {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ β r t :=
  (hβ.2.1 t ht).nonneg hr

/-- Pointwise sum of two class-$\mathcal{KL}$ functions is class-$\mathcal{KL}$. -/
theorem IsClassKL.add {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : IsClassKL β₁) (h₂ : IsClassKL β₂) :
    IsClassKL (fun r t ↦ β₁ r t + β₂ r t) :=
  ⟨h₁.1.add h₂.1,
    fun t ht ↦ (h₁.2.1 t ht).add (h₂.2.1 t ht),
    fun r hr ↦ (h₁.2.2.1 r hr).add (h₂.2.2.1 r hr),
    fun r hr ↦ by simpa using (h₁.2.2.2 r hr).add (h₂.2.2.2 r hr)⟩

/-- Left composition `(r, t) ↦ γ (β r t)` of a class-$\mathcal{KL}$ function with a
class-$\mathcal{K}$ function is class-$\mathcal{KL}$. -/
theorem IsClassKL.comp_classK_left {γ : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hγ : IsClassK γ) (hβ : IsClassKL β) :
    IsClassKL (fun r t ↦ γ (β r t)) := by
  refine ⟨?_, fun t ht ↦ hγ.comp (hβ.2.1 t ht), ?_, ?_⟩
  · exact hγ.1.comp hβ.1 fun p hp ↦ Set.mem_Ici.mpr (hβ.nonneg hp.1 hp.2)
  · intro r hr t₁ ht₁ t₂ ht₂ ht
    exact hγ.monotoneOn (Set.mem_Ici.mpr (hβ.nonneg hr (Set.mem_Ici.mp ht₂)))
      (Set.mem_Ici.mpr (hβ.nonneg hr (Set.mem_Ici.mp ht₁))) (hβ.2.2.1 r hr ht₁ ht₂ ht)
  · intro r hr
    have htend_nhdsWithin : Tendsto (fun t ↦ β r t) atTop (𝓝[Set.Ici 0] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hβ.2.2.2 r hr, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact Set.mem_Ici.mpr (hβ.nonneg hr ht)
    have hcont : ContinuousWithinAt γ (Set.Ici 0) 0 := hγ.1 0 (Set.mem_Ici.mpr le_rfl)
    have hcomp := hcont.tendsto.comp htend_nhdsWithin
    rw [hγ.map_zero] at hcomp
    exact hcomp

/-- Right composition `(r, t) ↦ β (α r) t` of a class-$\mathcal{KL}$ function with a
class-$\mathcal{K}$ function is class-$\mathcal{KL}$. -/
theorem IsClassKL.comp_classK_right {β : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hβ : IsClassKL β) (hα : IsClassK α) :
    IsClassKL (fun r t ↦ β (α r) t) := by
  have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ (α p.1, p.2))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    fun p hp ↦ ⟨Set.mem_Ici.mpr (hα.nonneg (Set.mem_prod.mp hp).1), (Set.mem_prod.mp hp).2⟩
  have hcont_pair : ContinuousOn (fun p : ℝ × ℝ ↦ (α p.1, p.2))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    (hα.1.comp continuousOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1).prodMk continuousOn_snd
  refine ⟨hβ.1.comp hcont_pair hmap, fun t ht ↦ (hβ.2.1 t ht).comp hα, ?_, ?_⟩
  · intro r hr
    exact hβ.2.2.1 (α r) (hα.nonneg hr)
  · intro r hr
    exact hβ.2.2.2 (α r) (hα.nonneg hr)

/-- Half-time rescaling `halfTimeKL β r t = β r (max 0 ((t - 1) / 2))` of a class-$\mathcal{KL}$
function, used in the discrete-time cascade ISS proof to bound both $\lfloor t / 2 \rfloor$ and
$\lceil t / 2 \rceil$ steps. -/
noncomputable def halfTimeKL (β : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  β r (max 0 ((t - 1) / 2))

/-- `halfTimeKL β` is a class-$\mathcal{KL}$ function whenever `β` is class-$\mathcal{KL}$. -/
theorem IsClassKL.halfTimeKL {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β) :
    IsClassKL (Papers.arxiv_2502_04551.halfTimeKL β) := by
  have htau_cont : Continuous (fun p : ℝ × ℝ ↦ max 0 ((p.2 - 1) / 2)) :=
    continuous_const.max ((continuous_snd.sub continuous_const).div_const 2)
  have htau_mono : Monotone (fun t : ℝ ↦ max 0 ((t - 1) / 2)) := fun a b hab ↦
    max_le_max_left 0 (div_le_div_of_nonneg_right (sub_le_sub_right hab 1) (by norm_num))
  have htau_tendsto : Tendsto (fun t : ℝ ↦ max 0 ((t - 1) / 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ le_max_right 0 ((t - 1) / 2)) ?_
    exact (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).atTop_div_const (by norm_num)
  have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, max 0 ((p.2 - 1) / 2)))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    fun p hp ↦ ⟨(Set.mem_prod.mp hp).1, Set.mem_Ici.mpr (le_max_left 0 _)⟩
  refine ⟨hβ.1.comp (continuousOn_fst.prodMk htau_cont.continuousOn) hmap, ?_, ?_, ?_⟩
  · intro t _
    exact hβ.2.1 (max 0 ((t - 1) / 2)) (le_max_left 0 _)
  · intro r hr t₁ _ t₂ _ ht
    exact hβ.2.2.1 r hr (Set.mem_Ici.mpr (le_max_left 0 _))
      (Set.mem_Ici.mpr (le_max_left 0 _)) (htau_mono ht)
  · intro r hr
    exact (hβ.2.2.2 r hr).comp htau_tendsto

lemma IsClassKL.le_halfTimeKL_div_two {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β)
    {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    β r (t / 2 : ℕ) ≤ Papers.arxiv_2502_04551.halfTimeKL β r t := by
  refine hβ.2.2.1 r hr (Set.mem_Ici.mpr (le_max_left 0 _))
    (Set.mem_Ici.mpr (Nat.cast_nonneg _)) ?_
  refine max_le (Nat.cast_nonneg _) ?_
  have h2 : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.lt_mul_div_succ t (by norm_num : 0 < 2))
  linarith

lemma IsClassKL.le_halfTimeKL_sub_div_two {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β)
    {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    β r (t - t / 2 : ℕ) ≤ Papers.arxiv_2502_04551.halfTimeKL β r t := by
  refine hβ.2.2.1 r hr (Set.mem_Ici.mpr (le_max_left 0 _))
    (Set.mem_Ici.mpr (Nat.cast_nonneg _)) ?_
  refine max_le (Nat.cast_nonneg _) ?_
  have hsub : t ≤ 2 * (t - t / 2) := by omega
  have hsubR : (t : ℝ) ≤ 2 * ((t - t / 2 : ℕ) : ℝ) := by exact_mod_cast hsub
  linarith

end ComparisonFunctions

/-! ### 2. Global asymptotic stability, discrete-time ISS, and ISS-Lyapunov functions -/

section StabilityDefinitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]

/-- Global asymptotic stability (GAS) of the origin for an autonomous discrete-time system
$x^{(t+1)} = f(x^{(t)})$ (Definition 3.3): Lyapunov $\varepsilon$-$\delta$ stability, global
attractivity $\lim_{t \to \infty} x^{(t)}(\xi) = 0$, and a global class-$\mathcal{KL}$ bound
$\|x^{(t)}(\xi)\| \le \beta(\|\xi\|, t)$. -/
def IsOriginGAS (f : E → E) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ ξ : E, ‖ξ‖ < δ →
    ∀ t : ℕ, ‖stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) t‖ < ε) ∧
  (∀ ξ : E, Tendsto (fun t : ℕ ↦ stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) t) atTop (𝓝 0)) ∧
  (∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
    ∀ (ξ : E) (t : ℕ), ‖stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) t‖ ≤ β ‖ξ‖ t)

/-- A global class-$\mathcal{KL}$ trajectory bound $\|x^{(t)}(\xi)\| \le \beta(\|\xi\|, t)$
implies $\varepsilon$-$\delta$ stability, global attractivity, and hence `IsOriginGAS f`. -/
theorem isOriginGAS_of_classKL_bound {f : E → E} {β : ℝ → ℝ → ℝ} (hβ : IsClassKL β)
    (hbound : ∀ (ξ : E) (t : ℕ),
      ‖stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) t‖ ≤ β ‖ξ‖ t) :
    IsOriginGAS f := by
  refine ⟨?_, ?_, β, hβ, hbound⟩
  · intro ε hε
    have hcont : ContinuousWithinAt (fun r ↦ β r 0) (Set.Ici 0) 0 :=
      (hβ.2.1 0 le_rfl).1 0 (Set.mem_Ici.mpr le_rfl)
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_prop⟩ := hcont ε hε
    refine ⟨δ, hδ, fun ξ hξ t ↦ ?_⟩
    have hle1 : ‖stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) t‖ ≤ β ‖ξ‖ t := hbound ξ t
    have hle2 : β ‖ξ‖ t ≤ β ‖ξ‖ 0 :=
      hβ.2.2.1 ‖ξ‖ (norm_nonneg ξ) (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (Nat.cast_nonneg t)) (Nat.cast_nonneg t)
    have hdist : dist (β ‖ξ‖ 0) (β 0 0) < ε :=
      hδ_prop (Set.mem_Ici.mpr (norm_nonneg ξ))
        (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg ξ)] using hξ)
    have hlt3 : β ‖ξ‖ 0 < ε := by
      rw [hβ.map_zero_left le_rfl, Real.dist_eq, sub_zero,
        abs_of_nonneg (hβ.nonneg (norm_nonneg ξ) le_rfl)] at hdist
      exact hdist
    exact (hle1.trans hle2).trans_lt hlt3
  · intro ξ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (hbound ξ) ?_
    exact (hβ.2.2.2 ‖ξ‖ (norm_nonneg ξ)).comp tendsto_natCast_atTop_atTop

/-- Prefix supremum norm $\max_{0 \le s < t} \|u^{(s)}\|$ (equal to $0$ at $t = 0$) of a
discrete-time input sequence $u : \mathbb{N} \to U$. -/
def prefixSupNorm (u : ℕ → U) (t : ℕ) : ℝ :=
  (((Finset.range t).sup (fun s ↦ ‖u s‖₊) : ℝ≥0) : ℝ)

lemma prefixSupNorm_nonneg (u : ℕ → U) (t : ℕ) : 0 ≤ prefixSupNorm u t :=
  NNReal.coe_nonneg _

@[simp]
lemma prefixSupNorm_zero (u : ℕ → U) : prefixSupNorm u 0 = 0 := by
  simp [prefixSupNorm]

lemma norm_le_prefixSupNorm {u : ℕ → U} {s t : ℕ} (hst : s < t) :
    ‖u s‖ ≤ prefixSupNorm u t := by
  exact_mod_cast Finset.le_sup (f := fun k ↦ ‖u k‖₊) (Finset.mem_range.mpr hst)

lemma prefixSupNorm_le {u : ℕ → U} {t : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s < t, ‖u s‖ ≤ B) :
    prefixSupNorm u t ≤ B := by
  let Bnn : ℝ≥0 := ⟨B, hB⟩
  have hnn : (Finset.range t).sup (fun s ↦ ‖u s‖₊) ≤ Bnn := by
    refine Finset.sup_le fun s hs ↦ ?_
    exact_mod_cast h s (Finset.mem_range.mp hs)
  exact_mod_cast hnn

/-- Causal discrete-time input-to-state stability (ISS, Definition 3.4) of
$e^{(t+1)} = g(e^{(t)}, u^{(t)})$: there exist a class-$\mathcal{KL}$ function $\beta$ and a
class-$\mathcal{K}$ function $\gamma$ such that
$\|e^{(t)}(\eta, u)\| \le \beta(\|\eta\|, t) + \gamma(\max_{0 \le s < t} \|u^{(s)}\|)$
for all $\eta \in E$, $u : \mathbb{N} \to U$, and $t \in \mathbb{N}$. -/
def IsDiscreteISS (g : E → U → E) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
    ∀ (η : E) (u : ℕ → U) (t : ℕ),
      ‖stateRollout (fun _ e v ↦ g e v) η u t‖ ≤ β ‖η‖ t + γ (prefixSupNorm u t)

/-- Instantaneous discrete-time ISS bound
$\|e^{(t)}(\eta, u)\| \le \beta(\|\eta\|, t) + \gamma(\|u^{(t)}\|)$, matching Eq. (11) in the
paper's proof of Theorem 3.6. -/
def IsInstantaneousISS (g : E → U → E) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassK γ ∧
    ∀ (η : E) (u : ℕ → U) (t : ℕ),
      ‖stateRollout (fun _ e v ↦ g e v) η u t‖ ≤ β ‖η‖ t + γ ‖u t‖

/-- An ISS-Lyapunov function (Definition 3.5) for
$e^{(t+1)} = g(e^{(t)}, u^{(t)})$ is a continuous function $V : E \to \mathbb{R}$ admitted by
class-$\mathcal{K}_\infty$ functions $\alpha_1, \alpha_2, \alpha_3$ and a class-$\mathcal{K}$
function $\gamma$ satisfying $\alpha_1(\|e\|) \le V(e) \le \alpha_2(\|e\|)$ and
$V(g(e, u)) - V(e) \le -\alpha_3(\|e\|) + \gamma(\|u\|)$. -/
def IsISSLyapunov (g : E → U → E) (V : E → ℝ) : Prop :=
  Continuous V ∧
  ∃ (α₁ α₂ α₃ γ : ℝ → ℝ),
    IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassKInf α₃ ∧ IsClassK γ ∧
    (∀ e : E, α₁ ‖e‖ ≤ V e ∧ V e ≤ α₂ ‖e‖) ∧
    (∀ (e : E) (u : U), V (g e u) - V e ≤ -α₃ ‖e‖ + γ ‖u‖)

end StabilityDefinitions

/-! ### 3. Main cascade stability theorem (Theorem 3.6) and JRN estimator corollary -/

section CascadeTheorem

variable {n m p : ℕ}

private lemma cascade_snd_eq_stateRollout
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (cascadeTraj f g (ξ, η) t).2 =
      stateRollout (fun _ e v ↦ g e v) η (noiselessStateTraj f ξ) t :=
  cascadeTraj_snd f g ξ η t

/-- **Theorem 3.6 (`\label{thm:stable}`, causal discrete-time ISS formulation)**: if the error
system $e^{(t+1)} = g(e^{(t)}, x^{(t)})$ with $x^{(t)}$ as input is discrete-time ISS and the
origin of the noiseless system $x^{(t+1)} = f(x^{(t)})$ is globally asymptotically stable, then
the origin of the cascade system $s^{(t)} = (x^{(t)}, e^{(t)})$ is globally asymptotically
stable. -/
theorem cascade_isOriginGAS_of_isDiscreteISS
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsOriginGAS f) (hg : IsDiscreteISS g) :
    IsOriginGAS
      (fun s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (f s.1, g s.2 s.1)) := by
  obtain ⟨-, -, β₁, hβ₁, hx_bound⟩ := hf
  obtain ⟨β₂, γ, hβ₂, hγ, he_bound⟩ := hg
  let β_e0 : ℝ → ℝ := fun r ↦ β₂ r 0 + γ (β₁ r 0)
  have hβ_e0_classK : IsClassK β_e0 :=
    (hβ₂.2.1 0 le_rfl).add (IsClassK.comp hγ (hβ₁.2.1 0 le_rfl))
  let β_casc : ℝ → ℝ → ℝ :=
    fun r t ↦ β₁ r t + halfTimeKL β₂ (β_e0 r) t + γ (halfTimeKL β₁ r t)
  have hβ_casc : IsClassKL β_casc :=
    (hβ₁.add ((IsClassKL.halfTimeKL hβ₂).comp_classK_right hβ_e0_classK)).add
      (IsClassKL.comp_classK_left hγ (IsClassKL.halfTimeKL hβ₁))
  refine isOriginGAS_of_classKL_bound hβ_casc fun ζ t ↦ ?_
  obtain ⟨ξ, η⟩ := ζ
  have hξ_le : ‖ξ‖ ≤ ‖(ξ, η)‖ := le_max_left ‖ξ‖ ‖η‖
  have hη_le : ‖η‖ ≤ ‖(ξ, η)‖ := le_max_right ‖ξ‖ ‖η‖
  let k : ℕ := t / 2
  let mStep : ℕ := t - k
  have hkm : k + mStep = t := Nat.add_sub_of_le (Nat.div_le_self t 2)
  have hshift := cascadeTraj_add f g (ξ, η) k mStep
  rw [hkm] at hshift
  have hsup_k : prefixSupNorm (noiselessStateTraj f ξ) k ≤ β₁ ‖(ξ, η)‖ 0 := by
    refine prefixSupNorm_le (hβ₁.nonneg (norm_nonneg (ξ, η)) le_rfl) fun s _ ↦ ?_
    have h1 := hx_bound ξ s
    have h2 := hβ₁.2.2.1 ‖ξ‖ (norm_nonneg ξ) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (Nat.cast_nonneg s)) (Nat.cast_nonneg s)
    have h3 := (hβ₁.2.1 0 le_rfl).monotoneOn
      (Set.mem_Ici.mpr (norm_nonneg ξ)) (Set.mem_Ici.mpr (norm_nonneg (ξ, η))) hξ_le
    exact (h1.trans h2).trans h3
  have hek_le : ‖(cascadeTraj f g (ξ, η) k).2‖ ≤ β_e0 ‖(ξ, η)‖ := by
    rw [cascade_snd_eq_stateRollout]
    have h1 := he_bound η (noiselessStateTraj f ξ) k
    have h2 := hβ₂.2.2.1 ‖η‖ (norm_nonneg η) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
    have h3 := (hβ₂.2.1 0 le_rfl).monotoneOn
      (Set.mem_Ici.mpr (norm_nonneg η)) (Set.mem_Ici.mpr (norm_nonneg (ξ, η))) hη_le
    have h4 := hγ.monotoneOn (Set.mem_Ici.mpr (prefixSupNorm_nonneg _ _))
      (Set.mem_Ici.mpr (hβ₁.nonneg (norm_nonneg (ξ, η)) le_rfl)) hsup_k
    exact h1.trans (add_le_add (h2.trans h3) h4)
  have hsup_tail :
      prefixSupNorm (noiselessStateTraj f (cascadeTraj f g (ξ, η) k).1) mStep ≤
        halfTimeKL β₁ ‖(ξ, η)‖ t := by
    refine prefixSupNorm_le
      ((IsClassKL.halfTimeKL hβ₁).nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t))
      fun s _ ↦ ?_
    rw [cascadeTraj_fst, ← noiselessStateTraj_add]
    have h1 := hx_bound ξ (k + s)
    have h2 := hβ₁.2.2.1 ‖ξ‖ (norm_nonneg ξ)
      (Set.mem_Ici.mpr (Nat.cast_nonneg k)) (Set.mem_Ici.mpr (Nat.cast_nonneg (k + s)))
      (by exact_mod_cast Nat.le_add_right k s)
    have h3 := (hβ₁.2.1 (k : ℝ) (Nat.cast_nonneg k)).monotoneOn
      (Set.mem_Ici.mpr (norm_nonneg ξ)) (Set.mem_Ici.mpr (norm_nonneg (ξ, η))) hξ_le
    have h4 := IsClassKL.le_halfTimeKL_div_two hβ₁ (norm_nonneg (ξ, η)) t
    exact ((h1.trans h2).trans h3).trans h4
  have het_le : ‖(cascadeTraj f g (ξ, η) t).2‖ ≤
      halfTimeKL β₂ (β_e0 ‖(ξ, η)‖) t + γ (halfTimeKL β₁ ‖(ξ, η)‖ t) := by
    rw [hshift, cascade_snd_eq_stateRollout]
    have h1 := he_bound (cascadeTraj f g (ξ, η) k).2
      (noiselessStateTraj f (cascadeTraj f g (ξ, η) k).1) mStep
    have h2 := (hβ₂.2.1 (mStep : ℝ) (Nat.cast_nonneg mStep)).monotoneOn
      (Set.mem_Ici.mpr (norm_nonneg _))
      (Set.mem_Ici.mpr (hβ_e0_classK.nonneg (norm_nonneg (ξ, η)))) hek_le
    have h4 := IsClassKL.le_halfTimeKL_sub_div_two hβ₂ (hβ_e0_classK.nonneg (norm_nonneg (ξ, η))) t
    have h5 := hγ.monotoneOn (Set.mem_Ici.mpr (prefixSupNorm_nonneg _ _))
      (Set.mem_Ici.mpr ((IsClassKL.halfTimeKL hβ₁).nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t)))
      hsup_tail
    exact h1.trans (add_le_add (h2.trans h4) h5)
  have hxt_le : ‖(cascadeTraj f g (ξ, η) t).1‖ ≤ β₁ ‖(ξ, η)‖ t := by
    rw [cascadeTraj_fst]
    exact (hx_bound ξ t).trans
      ((hβ₁.2.1 (t : ℝ) (Nat.cast_nonneg t)).monotoneOn
        (Set.mem_Ici.mpr (norm_nonneg ξ)) (Set.mem_Ici.mpr (norm_nonneg (ξ, η))) hξ_le)
  change ‖cascadeTraj f g (ξ, η) t‖ ≤ β_casc ‖(ξ, η)‖ t
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · linarith [(IsClassKL.halfTimeKL hβ₂).nonneg
      (hβ_e0_classK.nonneg (norm_nonneg (ξ, η))) (Nat.cast_nonneg t),
      hγ.nonneg ((IsClassKL.halfTimeKL hβ₁).nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t))]
  · linarith [hβ₁.nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t)]

/-- **Theorem 3.6 (direct three-term $\mathcal{KL}$ sum bound, lines 198–205)**: when the
instantaneous ISS bound $\|e^{(t)}(\eta, u)\| \le \beta_2(\|\eta\|, t) + \gamma(\|u^{(t)}\|)$
holds alongside $\|x^{(t)}(\xi)\| \le \beta_1(\|\xi\|, t)$, the cascade norm satisfies
$\|s^{(t)}(\zeta)\| \le (\beta_1 + \beta_2 + \gamma \circ \beta_1)(\|\zeta\|, t)$, and
the cascade origin is globally asymptotically stable. -/
theorem cascade_isOriginGAS_of_isInstantaneousISS
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsOriginGAS f) (hg : IsInstantaneousISS g) :
    IsOriginGAS
      (fun s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (f s.1, g s.2 s.1)) := by
  obtain ⟨-, -, β₁, hβ₁, hx_bound⟩ := hf
  obtain ⟨β₂, γ, hβ₂, hγ, he_bound⟩ := hg
  let β : ℝ → ℝ → ℝ := fun r t ↦ β₁ r t + β₂ r t + γ (β₁ r t)
  have hβ : IsClassKL β := (hβ₁.add hβ₂).add (IsClassKL.comp_classK_left hγ hβ₁)
  refine isOriginGAS_of_classKL_bound hβ fun ζ t ↦ ?_
  obtain ⟨ξ, η⟩ := ζ
  have hξ_le : ‖ξ‖ ≤ ‖(ξ, η)‖ := le_max_left ‖ξ‖ ‖η‖
  have hη_le : ‖η‖ ≤ ‖(ξ, η)‖ := le_max_right ‖ξ‖ ‖η‖
  have hxt : ‖noiselessStateTraj f ξ t‖ ≤ β₁ ‖(ξ, η)‖ t :=
    (hx_bound ξ t).trans
      ((hβ₁.2.1 (t : ℝ) (Nat.cast_nonneg t)).monotoneOn
        (Set.mem_Ici.mpr (norm_nonneg ξ)) (Set.mem_Ici.mpr (norm_nonneg (ξ, η))) hξ_le)
  have het : ‖stateRollout (fun _ e v ↦ g e v) η (noiselessStateTraj f ξ) t‖ ≤
      β₂ ‖(ξ, η)‖ t + γ (β₁ ‖(ξ, η)‖ t) := by
    have h1 := he_bound η (noiselessStateTraj f ξ) t
    have h2 := (hβ₂.2.1 (t : ℝ) (Nat.cast_nonneg t)).monotoneOn
      (Set.mem_Ici.mpr (norm_nonneg η)) (Set.mem_Ici.mpr (norm_nonneg (ξ, η))) hη_le
    have h3 := hγ.monotoneOn (Set.mem_Ici.mpr (norm_nonneg _))
      (Set.mem_Ici.mpr (hβ₁.nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t))) hxt
    exact h1.trans (add_le_add h2 h3)
  change ‖cascadeTraj f g (ξ, η) t‖ ≤ β ‖(ξ, η)‖ t
  rw [Prod.norm_def, cascadeTraj_fst, cascade_snd_eq_stateRollout]
  refine max_le ?_ ?_
  · linarith [hβ₂.nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t),
      hγ.nonneg (hβ₁.nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t))]
  · linarith [hβ₁.nonneg (norm_nonneg (ξ, η)) (Nat.cast_nonneg t)]

/-- **JRN State Estimator Cascade Stability Corollary**: if the noiseless plant
$x^{(t+1)} = f(x^{(t)})$ is globally asymptotically stable at the origin and the JRN error
system $e^{(t+1)} = g(e^{(t)}, x^{(t)})$ is discrete-time ISS, then for every initial state
$\xi$ and initial estimate $\hat{x}_0$, the joint state and estimation error
$(x^{(t)}(\xi), x^{(t)}(\xi) - \hat{x}^{(t)})$ converges to $(0, 0)$ as $t \to \infty$ and is
globally asymptotically stable at the origin. -/
theorem jrn_cascade_isOriginGAS
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf : IsOriginGAS f)
    (hg : IsDiscreteISS (jrnErrorMap f h W_ay W_ax W_xa σ)) :
    IsOriginGAS (fun s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (f s.1, jrnErrorMap f h W_ay W_ax W_xa σ s.2 s.1)) ∧
    ∀ (ξ xHat₀ : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun t : ℕ ↦
        (noiselessStateTraj f ξ t,
          noiselessStateTraj f ξ t -
            jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ (noiselessMeasTraj f h ξ) t))
        atTop (𝓝 0) := by
  have hcasc := cascade_isOriginGAS_of_isDiscreteISS hf hg
  refine ⟨hcasc, fun ξ xHat₀ ↦ ?_⟩
  have hlim := hcasc.2.1 (ξ, ξ - xHat₀)
  refine hlim.congr fun t ↦ ?_
  rw [← cascadeTraj_def]
  ext1
  · exact cascadeTraj_fst f (jrnErrorMap f h W_ay W_ax W_xa σ) ξ (ξ - xHat₀) t
  · rw [cascade_snd_eq_stateRollout, ← jrnErrorTraj_def, ← jrn_estimation_error_eq_jrnErrorTraj]
    simp

end CascadeTheorem

end Papers.arxiv_2502_04551
