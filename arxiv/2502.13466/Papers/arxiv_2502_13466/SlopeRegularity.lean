module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, M. Konstantinov, N. Zlateva,
   "Subdifferential determination of a primal lower regular function on a Banach space",
   arXiv:2502.13466v1, https://arxiv.org/abs/2502.13466v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.MetricSlope
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Metric Slope Calculus and Order-2 Slope Regularity (`arXiv:2502.13466v1`, Section 2)

Formalization of the first half of Section 2 of M. Ivanov, M. Konstantinov, and N. Zlateva,
*"Subdifferential determination of a primal lower regular function on a Banach space"*
(`arXiv:2502.13466v1`):

1. **Radial Lipschitz bounds, sublevel invariance, and variational principles**:
   `pointLip_radial_le`, `localSlope_le_pointLip_of_localMin` and
   `localSlope_real_le_pointLip_of_localMin`,
   `localSlope_sublevel_eq`, `ekeland_variational_principle`, and `lipschitz_variational_principle`.
2. **Order-$2$ regularly sloped functions**: `IsRegularlySloped`,
   quantitative variational slope realization `regularlySloped_slope_realization`, lower
   semicontinuity of the local slope
   `lowerSemicontinuous_localSlope_of_regularlySloped`, continuity along
   slope-bounded sequences `tendsto_of_bddAbove_localSlope`, discrete
   Gronwall summability `bddAbove_of_gronwall_series`, and `[Nontrivial]`
   witnesses (`isRegularlySloped_of_convexOn`, `exists_nontrivial_isRegularlySloped`,
   `not_isRegularlySloped_sqrt_norm`, `exists_nontrivial_not_isRegularlySloped`).

## Main declarations

- `Papers.arxiv_2502_13466.pointLip_radial_le`,
  `Papers.arxiv_2502_13466.localSlope_le_pointLip_of_localMin`,
  `Papers.arxiv_2502_13466.localSlope_real_le_pointLip_of_localMin`,
  `Papers.arxiv_2502_13466.localSlope_sublevel_eq`,
  `Papers.arxiv_2502_13466.ekeland_variational_principle`,
  `Papers.arxiv_2502_13466.lipschitz_variational_principle`.
- `Papers.arxiv_2502_13466.IsRegularlySloped`,
  `Papers.arxiv_2502_13466.regularlySloped_slope_realization`,
  `Papers.arxiv_2502_13466.lowerSemicontinuous_localSlope_of_regularlySloped`,
  `Papers.arxiv_2502_13466.tendsto_of_bddAbove_localSlope`,
  `Papers.arxiv_2502_13466.bddAbove_of_gronwall_series`.
- `Papers.arxiv_2502_13466.isRegularlySloped_of_convexOn`,
  `Papers.arxiv_2502_13466.exists_nontrivial_isRegularlySloped`,
  `Papers.arxiv_2502_13466.not_isRegularlySloped_sqrt_norm`,
  `Papers.arxiv_2502_13466.exists_nontrivial_not_isRegularlySloped`.

## Source correspondence

- Lemma 3: `pointLip_radial_le`.
- Lemma 4: `localSlope_le_pointLip_of_localMin`,
  `localSlope_real_le_pointLip_of_localMin`.
- Lemma 5: `localSlope_sublevel_eq`.
- Theorem 6: `ekeland_variational_principle`.
- Lemma 7: `lipschitz_variational_principle`.
- Definition 8: `IsRegularlySloped`, `isRegularlySloped_def`,
  `isRegularlySloped_iff`, `isRegularlySloped_iff_sub_le`, `IsRegularlySloped.pos`,
  `IsRegularlySloped.const_mul`.
- Theorem 9: `regularlySloped_slope_realization`.
- Lemma 10: `lowerSemicontinuous_localSlope_of_regularlySloped`.
- Lemma 11: `tendsto_of_bddAbove_localSlope`,
  `IsRegularlySloped.tendsto_of_bddAbove_localSlope`.
- Lemma 12: `bddAbove_of_gronwall_series`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_13466

/-! ### Section 2.1: Radial Lipschitz Estimates and Variational Principles -/

section SlopeCalculus

/-- Radial Lipschitz estimate: for $g(x) := \varphi(d(x, x_0))$ with
$\varphi : [0, +\infty) \to [0, +\infty)$ convex, increasing, continuously right-differentiable on
$[0, +\infty)$, and $\varphi(0) = 0$, $\mathrm{Lip}\, g(x) \le \varphi'(d(x, x_0))$ for all
$x \in X$. -/
theorem pointLip_radial_le {X : Type*} [PseudoMetricSpace X]
    {φ φ' : ℝ → ℝ} {x₀ x : X} (hconv : ConvexOn ℝ (Ici 0) φ) (hmono : MonotoneOn φ (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hcont : ContinuousOn φ' (Ici 0)) (h0 : φ 0 = 0) (hnonneg : ∀ t ≥ 0, 0 ≤ φ t) :
    pointLip (fun y ↦ φ (dist y x₀)) x ≤ ENNReal.ofReal (φ' (dist x x₀)) := by
  set r : ℝ := dist x x₀
  have hr : 0 ≤ r := dist_nonneg
  have hbound : ∀ δ : ℝ, r < δ →
      pointLip (fun y ↦ φ (dist y x₀)) x ≤ ENNReal.ofReal (φ' δ) := by
    intro δ hδ
    have hδ_pos : 0 < δ := hr.trans_lt hδ
    have hφ'_nonneg : 0 ≤ φ' δ := by
      have hslope : 0 ≤ slope φ 0 δ := by
        rw [slope_def_field, h0, sub_zero, sub_zero]
        exact div_nonneg (hnonneg δ hδ_pos.le) hδ_pos.le
      exact hslope.trans
        (hconv.slope_le_of_hasDerivWithinAt self_mem_Ici hδ_pos.le hδ_pos (hderiv δ hδ_pos.le))
    have hφ'_mono : ∀ t ∈ Icc (0 : ℝ) δ, φ' t ≤ φ' δ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | htδ
      · rfl
      exact (hconv.le_slope_of_hasDerivWithinAt ht.1 hδ_pos.le htδ (hderiv t ht.1)).trans
        (hconv.slope_le_of_hasDerivWithinAt ht.1 hδ_pos.le htδ (hderiv δ hδ_pos.le))
    have hlip_Icc : ∀ t₁ ∈ Icc (0 : ℝ) δ, ∀ t₂ ∈ Icc (0 : ℝ) δ,
        dist (φ t₂) (φ t₁) ≤ φ' δ * dist t₂ t₁ := by
      have hord : ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
          u ≤ v → φ v - φ u ≤ φ' δ * (v - u) := fun u hu v hv huv ↦ by
        rcases eq_or_lt_of_le huv with rfl | huv'
        · simp
        have hsl :=
          (hconv.slope_le_of_hasDerivWithinAt hu.1 hv.1 huv' (hderiv v hv.1)).trans (hφ'_mono v hv)
        rwa [slope_def_field, div_le_iff₀ (sub_pos.2 huv')] at hsl
      intro t₁ ht₁ t₂ ht₂
      rcases le_total t₁ t₂ with h12 | h21
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono ht₁.1 ht₂.1 h12)),
          abs_of_nonneg (sub_nonneg.2 h12)]
        exact hord t₁ ht₁ t₂ ht₂ h12
      · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ t₂), abs_sub_comm t₂,
          abs_of_nonneg (sub_nonneg.2 (hmono ht₂.1 ht₁.1 h21)), abs_of_nonneg (sub_nonneg.2 h21)]
        exact hord t₂ ht₂ t₁ ht₁ h21
    refine (pointLip_le_setLip_closedBall _ x (sub_pos.2 hδ)).trans ?_
    refine setLip_le_of_forall_dist_le hφ'_nonneg fun y hy z hz ↦ ?_
    rw [Metric.mem_closedBall] at hy hz
    exact (hlip_Icc _ ⟨dist_nonneg, (dist_triangle y x x₀).trans (by linarith)⟩ _
      ⟨dist_nonneg, (dist_triangle z x x₀).trans (by linarith)⟩).trans
      (mul_le_mul_of_nonneg_left (abs_dist_sub_le z y x₀) hφ'_nonneg)
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (φ' δ))
      (𝓝[>] r) (𝓝 (ENNReal.ofReal (φ' r))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((hcont r hr).mono_left (nhdsWithin_mono _ (Ioi_subset_Ici hr)))
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : r < δ) ↦ hbound δ hδ)

/-- Local minimum slope bound (`\label{lem:nabla<lip}`, extended-real form): if $f$ is proper,
$x_0 \in \mathrm{dom}(f)$, and $f + g$ has a local minimum at $x_0$, then
$|\nabla f|(x_0) \le \mathrm{Lip}\, g(x_0)$. -/
theorem localSlope_le_pointLip_of_localMin {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {g : X → ℝ} {x₀ : X} (hf_prop : IsProperPotential f)
    (hx₀ : x₀ ∈ effDom f) (hmin : IsLocalMin (fun x ↦ f x + (g x : EReal)) x₀) :
    localSlope f x₀ ≤ pointLip g x₀ := by
  rw [localSlope_of_ne_top hx₀, pointLip_def]
  refine le_iInf₂ fun δ hδ ↦ limsup_le_of_le (h := ?_)
  filter_upwards [nhdsWithin_le_nhds (hmin.and (Metric.ball_mem_nhds x₀ hδ))] with y
    ⟨hy_min, hy_ball⟩
  have hle_set : edist (g y) (g x₀) / edist y x₀ ≤ setLip g (Metric.closedBall x₀ δ) := by
    rw [setLip_def]
    exact le_iSup_of_le x₀ (le_iSup_of_le (Metric.mem_closedBall_self hδ.le)
      (le_iSup_of_le y (le_iSup_of_le (Metric.ball_subset_closedBall hy_ball) le_rfl)))
  refine le_trans ?_ (edist_comm x₀ y ▸ hle_set)
  refine ENNReal.div_le_div_right ?_ _
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · simp [hy_top]
  · rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀), ← EReal.coe_toReal hy_top (hf_prop.ne_bot y),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_min
    rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀), ← EReal.coe_toReal hy_top (hf_prop.ne_bot y),
      ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((by linarith : (f x₀).toReal - (f y).toReal ≤ g y - g x₀).trans
      (le_abs_self _))

/-- Local minimum slope bound (`\label{lem:nabla<lip}`, real-valued form): if
$f, g : X \to \mathbb{R}$ and $f + g$ has a local minimum at $x_0$, then
$|\nabla f|(x_0) \le \mathrm{Lip}\, g(x_0)$. -/
theorem localSlope_real_le_pointLip_of_localMin {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {x₀ : X} (hmin : IsLocalMin (fun x ↦ f x + g x) x₀) :
    localSlope (fun x ↦ (f x : EReal)) x₀ ≤ pointLip g x₀ := by
  have hf_prop : IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, x₀, EReal.coe_ne_top _⟩
  refine localSlope_le_pointLip_of_localMin hf_prop (EReal.coe_ne_top _) ?_
  filter_upwards [hmin] with x hx
  simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using hx

/-- Sublevel restriction invariance: for $x_0 \in \mathrm{dom}(f)$
and $Y := \{x \in X : f(x) \le f(x_0)\}$, $|\nabla(f \upharpoonright Y)|(x) = |\nabla f|(x)$
for all $x \in Y$. -/
theorem localSlope_sublevel_eq {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    {x₀ : X} (hx₀ : x₀ ∈ effDom f) (x : {y : X // f y ≤ f x₀}) :
    localSlope (f ∘ Subtype.val) x = localSlope f x.1 := by
  have hx : f x.1 ≠ ⊤ := ne_top_of_le_ne_top hx₀ x.2
  refine le_antisymm (localSlope_restrict_le f {y : X | f y ≤ f x₀} x) ?_
  rw [localSlope_of_ne_top hx, localSlope_of_ne_top (f := f ∘ Subtype.val) (by simpa using hx)]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine sInf_le_sInf fun a ha ↦ ?_
  obtain ⟨W, hW_open, hxW, hWa⟩ := mem_nhdsWithin.1 ha
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 hW_open
  filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hxW), self_mem_nhdsWithin] with z hzV hzne
  by_cases hle : f z ≤ f x.1
  · exact hWa (a := ⟨z, hle.trans x.2⟩) ⟨hzV, fun h ↦ hzne (congrArg Subtype.val h)⟩
  · have hgt : f x.1 < f z := lt_of_not_ge hle
    simp [EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 hgt.le)]

/-- Extended-real Ekeland variational principle: for proper, lower
semicontinuous, bounded-below $f : X \to \overline{\mathbb{R}}$ on a complete metric space,
$x_0 \in \mathrm{dom}(f)$, and $r > 0$, there exists $x_\lambda \in \mathrm{dom}(f)$ with
$r\, d(x_\lambda, x_0) \le f(x_0) - f(x_\lambda)$ and
$f(x_\lambda) < f(x) + r\, d(x_\lambda, x)$ for all $x \neq x_\lambda$. -/
theorem ekeland_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x) {x₀ : X} (hx₀ : x₀ ∈ effDom f)
    {r : ℝ} (hr : 0 < r) :
    ∃ xLam ∈ effDom f,
      f xLam + ((r * dist xLam x₀ : ℝ) : EReal) ≤ f x₀ ∧
      ∀ x ≠ xLam, f xLam < f x + ((r * dist xLam x : ℝ) : EReal) := by
  set Z : Set X := {z : X | f z ≤ f x₀}
  have hZ_closed : IsClosed Z := hf_lsc.isClosed_preimage (f x₀)
  have : CompleteSpace Z := hZ_closed.isComplete.completeSpace_coe
  have hZ_ne_top : ∀ z : Z, f z.1 ≠ ⊤ := fun z ↦ ne_top_of_le_ne_top hx₀ z.2
  have hZ_coe : ∀ z : Z, ((f z.1).toReal : EReal) = f z.1 :=
    fun z ↦ EReal.coe_toReal (hZ_ne_top z) (hf_prop.ne_bot z.1)
  set φ : Z → ℝ := fun z ↦ (f z.1).toReal
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro s
    have heq : φ ⁻¹' Iic s = Subtype.val ⁻¹' (f ⁻¹' Iic (s : EReal)) := by
      ext z; simp only [mem_preimage, mem_Iic, φ]; rw [← EReal.coe_le_coe_iff, hZ_coe z]
    rw [heq]
    exact (hf_lsc.isClosed_preimage (s : EReal)).preimage continuous_subtype_val
  have hφ_bdd : BddBelow (range φ) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hmz : (m : EReal) ≤ f z.1 := hm z.1
    rwa [← hZ_coe z, EReal.coe_le_coe_iff] at hmz
  obtain ⟨⟨xLam, hxLam_mem⟩, hle, hstrict⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hr ⟨x₀, (le_rfl : f x₀ ≤ f x₀)⟩
  simp only [Subtype.dist_eq, φ] at hle hstrict
  refine ⟨xLam, hZ_ne_top ⟨xLam, hxLam_mem⟩, ?_, fun x hx_ne ↦ ?_⟩
  · rw [← hZ_coe ⟨xLam, hxLam_mem⟩, ← hZ_coe ⟨x₀, (le_rfl : f x₀ ≤ f x₀)⟩, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hle
  · by_cases hxZ : x ∈ Z
    · have hne : (⟨x, hxZ⟩ : Z) ≠ ⟨xLam, hxLam_mem⟩ := fun h ↦ hx_ne (congrArg Subtype.val h)
      have hlt := hstrict ⟨x, hxZ⟩ hne
      rw [dist_comm x xLam] at hlt
      rw [← hZ_coe ⟨xLam, hxLam_mem⟩, ← hZ_coe ⟨x, hxZ⟩, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hlt
    · have hnonneg : (0 : EReal) ≤ ((r * dist xLam x : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg hr.le dist_nonneg)
      exact (hxLam_mem.trans_lt (lt_of_not_ge hxZ)).trans_le (le_add_of_nonneg_right hnonneg)

private lemma ereal_add_ne_bot_reg {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) : u + v ≠ ⊥ := by
  cases u <;> cases v <;> simp_all

private lemma lowerSemicontinuous_add_coe_reg {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} (hf_bot : ∀ y, f y ≠ ⊥) (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  intro x a ha
  induction a with
  | bot =>
    exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (ereal_add_ne_bot_reg (hf_bot y) (EReal.coe_ne_bot _))
  | coe r =>
    change (r : EReal) < f x + (g x : EReal) at ha
    obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, (s : EReal) < f x ∧ r - s < g x := by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · exact ⟨r - g x + 1, htop ▸ EReal.coe_lt_top _, by linarith⟩
      · have hlt : r - g x < (f x).toReal := by
          rw [← EReal.coe_toReal htop (hf_bot x), ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          linarith
        let s : ℝ := (r - g x + (f x).toReal) / 2
        refine ⟨s, ?_, by dsimp only [s]; linarith⟩
        rw [← EReal.coe_toReal htop (hf_bot x), EReal.coe_lt_coe_iff]
        dsimp only [s]; linarith
    have hg_ev : ∀ᶠ y in 𝓝 x, r - s < g y :=
      continuousAt_const.eventually_lt hg.continuousAt hs2
    filter_upwards [hf x s hs1, hg_ev] with y hfy hgy
    have hgy' : ((r - s : ℝ) : EReal) < (g y : EReal) := EReal.coe_lt_coe_iff.2 hgy
    calc (r : EReal) = ((s + (r - s) : ℝ) : EReal) := by ring_nf
      _ = (s : EReal) + ((r - s : ℝ) : EReal) := EReal.coe_add s (r - s)
      _ < f y + (g y : EReal) := EReal.add_lt_add hfy hgy'
  | top => exact False.elim (not_top_lt ha)

/-- Lipschitz variational principle: for proper lower semicontinuous $f$,
continuous $g$, and $f + g$ bounded below, every $\varepsilon > 0$ admits
$x_\varepsilon \in \mathrm{dom}(f)$ with $(f + g)(x_\varepsilon) \le \inf(f + g) + \varepsilon$
and $|\nabla f|(x_\varepsilon) \le \mathrm{Lip}\, g(x_\varepsilon) + \varepsilon$. -/
theorem lipschitz_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} {g : X → ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hg_cont : Continuous g)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x + (g x : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ xEps ∈ effDom f,
      (∀ x : X, f xEps + (g xEps : EReal) ≤ f x + (g x : EReal) + (ε : EReal)) ∧
      localSlope f xEps ≤ pointLip g xEps + ENNReal.ofReal ε := by
  set h : X → EReal := fun x ↦ f x + (g x : EReal)
  have hh_prop : IsProperPotential h :=
    ⟨fun x ↦ ereal_add_ne_bot_reg (hf_prop.ne_bot x) (EReal.coe_ne_bot _),
      let ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
      ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩⟩
  have hh_lsc : LowerSemicontinuous h :=
    lowerSemicontinuous_add_coe_reg hf_prop.ne_bot hf_lsc hg_cont
  set I : EReal := ⨅ x : X, h x
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨m, hm⟩ := hbdd
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_iInf hm)
  have hI_ne_top : I ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
    exact ne_top_of_le_ne_top hz₀ (iInf_le h z₀)
  have hI_lt : I < I + (ε : EReal) := by
    rw [← EReal.coe_toReal hI_ne_top hI_ne_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨x₀, hx₀_lt⟩ := iInf_lt_iff.1 hI_lt
  obtain ⟨xEps, hxEps_dom, hxEps_le, hxEps_strict⟩ :=
    ekeland_variational_principle hh_prop hh_lsc hbdd hx₀_lt.ne_top hε
  have hxEps_fdom : xEps ∈ effDom f := fun htop ↦
    hxEps_dom (by simp [h, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  refine ⟨xEps, hxEps_fdom, fun x ↦ ?_, ?_⟩
  · calc h xEps ≤ h xEps + ((ε * dist xEps x₀ : ℝ) : EReal) :=
          le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg hε.le dist_nonneg))
      _ ≤ h x₀ := hxEps_le
      _ ≤ I + (ε : EReal) := hx₀_lt.le
      _ ≤ h x + (ε : EReal) := add_le_add (iInf_le h x) le_rfl
  · set g' : X → ℝ := fun x ↦ g x + ε * dist x xEps
    have hmin : IsLocalMin (fun x ↦ f x + (g' x : EReal)) xEps := by
      refine IsMinOn.isLocalMin (s := univ) (fun x _ ↦ ?_) univ_mem
      rcases eq_or_ne x xEps with rfl | hx
      · simp [g']
      · have hlt := (hxEps_strict x hx).le
        rw [dist_comm xEps x] at hlt
        simpa [g', h, EReal.coe_add, add_assoc] using hlt
    calc localSlope f xEps ≤ pointLip g' xEps :=
          localSlope_le_pointLip_of_localMin hf_prop hxEps_fdom hmin
      _ ≤ pointLip g xEps + pointLip (fun x ↦ ε * dist x xEps) xEps :=
          pointLip_add_le g (fun x ↦ ε * dist x xEps) xEps
      _ = pointLip g xEps + ENNReal.ofReal |ε| * pointLip (fun x ↦ dist x xEps) xEps := by
          rw [pointLip_const_mul]
      _ ≤ pointLip g xEps + ENNReal.ofReal ε * 1 := by
          rw [abs_of_pos hε]
          gcongr
          exact pointLip_dist_le xEps xEps
      _ = pointLip g xEps + ENNReal.ofReal ε := by rw [mul_one]

end SlopeCalculus

/-! ### Section 2.2: Order-2 Regular Slope and Variational Realization -/

section OrderTwoRegularity

/-- A functional $f : X \to \overline{\mathbb{R}}$ is *regularly sloped (of order $2$) with
coefficient $c > 0$* if for every $x \in \mathrm{dom}|\nabla f|$ and
every $y \in X$,
$$f(x) \le f(y) + |\nabla f|(x)\, d(y, x) + c\bigl(1 + |\nabla f|(x)\bigr)\, d(y, x)^2.$$ -/
def IsRegularlySloped {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (c : ℝ) : Prop :=
  0 < c ∧ ∀ x ∈ effDomSlope f, ∀ y : X,
    f x ≤ f y + (((localSlope f x).toReal * dist y x +
      c * (1 + (localSlope f x).toReal) * dist y x ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsRegularlySloped`. -/
theorem isRegularlySloped_def {X : Type*} [PseudoMetricSpace X] (f : X → EReal) (c : ℝ) :
    IsRegularlySloped f c =
      (0 < c ∧ ∀ x ∈ effDomSlope f, ∀ y : X,
        f x ≤ f y + (((localSlope f x).toReal * dist y x +
          c * (1 + (localSlope f x).toReal) * dist y x ^ 2 : ℝ) : EReal)) :=
  rfl

/-- Logical equivalence characterizing `IsRegularlySloped`. -/
@[simp, grind =]
theorem isRegularlySloped_iff {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {c : ℝ} :
    IsRegularlySloped f c ↔
      0 < c ∧ ∀ x ∈ effDomSlope f, ∀ y : X,
        f x ≤ f y + (((localSlope f x).toReal * dist y x +
          c * (1 + (localSlope f x).toReal) * dist y x ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Difference form of `IsRegularlySloped`: $f(x) - (|\nabla f|(x) d(y, x) +
c(1 + |\nabla f|(x)) d(y, x)^2) \le f(y)$. -/
theorem isRegularlySloped_iff_sub_le {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {c : ℝ} :
    IsRegularlySloped f c ↔
      0 < c ∧ ∀ x ∈ effDomSlope f, ∀ y : X,
        f x - (((localSlope f x).toReal * dist y x +
          c * (1 + (localSlope f x).toReal) * dist y x ^ 2 : ℝ) : EReal) ≤ f y := by
  simp only [isRegularlySloped_iff,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]

/-- Positivity of the regularity coefficient $c > 0$. -/
theorem IsRegularlySloped.pos {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {c : ℝ}
    (h : IsRegularlySloped f c) : 0 < c :=
  h.1

private lemma ereal_coe_mul_le_mul_reg {α : ℝ} (hα : 0 < α) {u v : EReal} (huv : u ≤ v) :
    (α : EReal) * u ≤ (α : EReal) * v := by
  cases u <;> cases v <;> simp_all [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos,
    ← EReal.coe_mul]

private lemma ereal_coe_mul_add_coe_reg {α : ℝ} (hα : 0 < α) (u : EReal) (r : ℝ) :
    (α : EReal) * (u + (r : EReal)) = (α : EReal) * u + ((α * r : ℝ) : EReal) := by
  cases u <;> simp [EReal.coe_mul_bot_of_pos hα, EReal.coe_mul_top_of_pos hα,
    ← EReal.coe_add, ← EReal.coe_mul, mul_add]

/-- Scaling an order-2 regularly sloped functional by $\alpha \ge 1$ preserves order-2 slope
regularity with coefficient $\alpha c$. -/
theorem IsRegularlySloped.const_mul {X : Type*} [PseudoMetricSpace X] {f : X → EReal} {c α : ℝ}
    (h : IsRegularlySloped f c) (hα : 1 ≤ α) :
    IsRegularlySloped (fun y ↦ (α : EReal) * f y) (α * c) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  refine ⟨mul_pos hα_pos h.pos, fun x hx y ↦ ?_⟩
  rw [mem_effDomSlope_iff, localSlope_const_mul hα_pos.le] at hx
  have hfx_slope : x ∈ effDomSlope f := fun htop ↦
    hx (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα_pos).ne'])
  have hslope_eq : (localSlope (fun z ↦ (α : EReal) * f z) x).toReal =
      α * (localSlope f x).toReal := by
    rw [localSlope_const_mul hα_pos.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le]
  rw [hslope_eq]
  set r : ℝ := (localSlope f x).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hbase := ereal_coe_mul_le_mul_reg hα_pos (h.2 x hfx_slope y)
  rw [ereal_coe_mul_add_coe_reg hα_pos] at hbase
  refine hbase.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_))
  have h1r : 1 + r ≤ 1 + α * r := by nlinarith
  have hsq : α * (r * dist y x + c * (1 + r) * dist y x ^ 2) =
      (α * r) * dist y x + (α * c) * (1 + r) * dist y x ^ 2 := by ring
  rw [hsq]
  gcongr
  exact mul_nonneg hα_pos.le h.pos.le

private lemma exists_good_step_of_isRegularlySloped {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} {c : ℝ} (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_reg : IsRegularlySloped f c) {xBar : X} (hxBar_dom : xBar ∈ effDom f)
    (hxBar_slope : xBar ∈ effDomSlope f) (hr_pos : 0 < (localSlope f xBar).toReal) {n : ℕ}
    (hn : 1 / (localSlope f xBar).toReal < (n : ℝ)) :
    ∃ y : X, y ≠ xBar ∧ dist xBar y < 1 / (c * (n : ℝ)) ∧
      (localSlope f xBar).toReal - 1 / (n : ℝ) <
        ((f xBar).toReal - (f y).toReal) / dist xBar y ∧
      ((f xBar).toReal - (f y).toReal) / dist xBar y ≤
        (localSlope f xBar).toReal + c * (1 + (localSlope f xBar).toReal) * dist xBar y ∧
      y ∈ effDomSlope f ∧
      (localSlope f y).toReal - (localSlope f xBar).toReal <
        2 * c * ((localSlope f xBar).toReal + 2) * dist xBar y := by
  set r : ℝ := (localSlope f xBar).toReal
  have hn_pos : (0 : ℝ) < n := (div_pos zero_lt_one hr_pos).trans hn
  let rn : ℝ := r - 1 / (n : ℝ)
  have hrn_pos : 0 < rn := sub_pos.2 ((one_div_lt hr_pos hn_pos).1 hn)
  have hc_pos : 0 < c := hf_reg.pos
  set A : ℝ := c * (r + 2)
  have hA_pos : 0 < A := by positivity
  set φ : ℝ → ℝ := fun t ↦ rn * t + A * t ^ 2
  set φ' : ℝ → ℝ := fun t ↦ rn + 2 * A * t
  set gn : X → ℝ := fun x ↦ φ (dist x xBar)
  have hgn_lip : ∀ x : X, pointLip gn x ≤ ENNReal.ofReal (φ' (dist x xBar)) := fun x ↦ by
    have hconv : ConvexOn ℝ (Ici 0) φ := ⟨convex_Ici 0, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, φ]
      have hsq : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
        have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
          linear_combination (a * u ^ 2 + b * v ^ 2) * hab.symm
        nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]
      nlinarith⟩
    have hmono : MonotoneOn φ (Ici 0) := fun u (hu : 0 ≤ u) v (hv : 0 ≤ v) huv ↦ by
      dsimp [φ]; nlinarith [sq_le_sq' (by linarith) huv]
    have hderiv : ∀ t ≥ 0, HasDerivWithinAt φ (φ' t) (Ici 0) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ rn * s) rn t := by
        simpa using (hasDerivAt_id t).const_mul rn
      have h2 : HasDerivAt (fun s : ℝ ↦ A * s ^ 2) (2 * A * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul A using 1
        norm_num
        ring
      exact (h1.add h2).hasDerivWithinAt
    exact pointLip_radial_le hconv hmono hderiv (by fun_prop : Continuous φ').continuousOn
      (by simp [φ]) (fun t ht ↦ by dsimp [φ]; positivity)
  have hgn_cont : Continuous gn := by fun_prop
  have hbdd : ∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x + (gn x : EReal) := by
    refine ⟨(f xBar).toReal - 1 / (4 * c * (n : ℝ) ^ 2), fun x ↦ ?_⟩
    rcases eq_or_ne (f x) ⊤ with htop | htop
    · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hreg := hf_reg.2 xBar hxBar_slope x
    rw [← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar),
      ← EReal.coe_toReal htop (hf_prop.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at hreg
    rw [← EReal.coe_toReal htop (hf_prop.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]
    set d : ℝ := dist x xBar
    have hquad : 0 ≤ c * (d - 1 / (2 * c * (n : ℝ))) ^ 2 := by positivity
    have hid : (r * d + c * (1 + r) * d ^ 2) - gn x =
        1 / (4 * c * (n : ℝ) ^ 2) - c * (d - 1 / (2 * c * (n : ℝ))) ^ 2 := by
      dsimp [gn, φ, rn, A]; field_simp [hc_pos.ne', hn_pos.ne']; ring
    linarith
  have hnot_min : ¬ IsLocalMin (fun x ↦ f x + (gn x : EReal)) xBar := fun hmin ↦ by
    have hle := (localSlope_le_pointLip_of_localMin hf_prop hxBar_dom hmin).trans (hgn_lip xBar)
    simp only [dist_self, mul_zero, add_zero, φ'] at hle
    have hle_real : r ≤ rn := ENNReal.toReal_le_of_le_ofReal hrn_pos.le hle
    have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
    dsimp only [rn] at hle_real; linarith
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, f y₀ + (gn y₀ : EReal) < f xBar + (gn xBar : EReal) := by
    by_contra hge; push Not at hge
    exact hnot_min (IsMinOn.isLocalMin (s := univ) (fun x _ ↦ hge x) univ_mem)
  have hgn_xBar : gn xBar = 0 := by simp [gn, φ]
  rw [hgn_xBar, EReal.coe_zero, add_zero, ← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar)] at hy₀
  have hy₀_ne_top : f y₀ + (gn y₀ : EReal) ≠ ⊤ := hy₀.ne_top
  have hy₀_ne_bot : f y₀ + (gn y₀ : EReal) ≠ ⊥ :=
    ereal_add_ne_bot_reg (hf_prop.ne_bot y₀) (EReal.coe_ne_bot _)
  rw [← EReal.coe_toReal hy₀_ne_top hy₀_ne_bot, EReal.coe_lt_coe_iff] at hy₀
  set ε : ℝ := min (1 / (2 * (n : ℝ))) (((f xBar).toReal - (f y₀ + (gn y₀ : EReal)).toReal) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_lt_inv : ε < 1 / (n : ℝ) :=
    (min_le_left _ _).trans_lt (by rw [one_div_lt_one_div (by positivity) hn_pos]; linarith)
  have hε_lt_gap : ε < (f xBar).toReal - (f y₀ + (gn y₀ : EReal)).toReal :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨y, hy_dom, hy_le, hy_slope⟩ :=
    lipschitz_variational_principle hf_prop hf_lsc hgn_cont hbdd hε_pos
  have hy_real_lt : (f y).toReal + gn y < (f xBar).toReal := by
    have hy₀_le := hy_le y₀
    rw [← EReal.coe_toReal hy₀_ne_top hy₀_ne_bot, ← EReal.coe_add,
      ← EReal.coe_toReal hy_dom (hf_prop.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hy₀_le
    linarith
  have hy_ne : y ≠ xBar := by rintro rfl; linarith [hgn_xBar]
  set d : ℝ := dist xBar y
  have hd_pos : 0 < d := dist_pos.2 hy_ne.symm
  have hd_eq : dist y xBar = d := dist_comm y xBar
  have hgn_y : gn y = rn * d + A * d ^ 2 := by simp [gn, φ, hd_eq]
  have hreg := hf_reg.2 xBar hxBar_slope y
  rw [← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar),
    ← EReal.coe_toReal hy_dom (hf_prop.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff,
    hd_eq] at hreg
  have hquad_lt : rn * d + A * d ^ 2 < r * d + c * (1 + r) * d ^ 2 := by linarith
  have hd_lt : d < 1 / (c * (n : ℝ)) := by
    have hdiff : c * d ^ 2 < (1 / (n : ℝ)) * d := by
      have : (r * d + c * (1 + r) * d ^ 2) - (rn * d + A * d ^ 2) =
          (1 / (n : ℝ)) * d - c * d ^ 2 := by dsimp [rn, A]; ring
      linarith
    have h1 : c * d < 1 / (n : ℝ) :=
      lt_of_mul_lt_mul_right (by convert hdiff using 1; ring) hd_pos.le
    have h2 : c * d * (n : ℝ) < 1 := (lt_div_iff₀ hn_pos).1 h1
    rw [lt_div_iff₀ (mul_pos hc_pos hn_pos)]; linarith
  have hdiv_gt : rn < ((f xBar).toReal - (f y).toReal) / d := by
    rw [lt_div_iff₀ hd_pos]
    have hA_pos_sq : 0 < A * d ^ 2 := by positivity
    linarith [hy_real_lt, hgn_y, hA_pos_sq]
  have hdiv_le : ((f xBar).toReal - (f y).toReal) / d ≤ r + c * (1 + r) * d := by
    rw [div_le_iff₀ hd_pos]; linarith [hreg]
  have hslope_le : localSlope f y ≤ ENNReal.ofReal (φ' d + ε) := by
    have h1 := hy_slope.trans (add_le_add_left (hgn_lip y) _)
    rwa [hd_eq, ← ENNReal.ofReal_add (by dsimp [φ']; positivity) hε_pos.le] at h1
  have hy_slope_dom : y ∈ effDomSlope f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hslope_le
  have hy_slope_lt : (localSlope f y).toReal - r < 2 * c * (r + 2) * d := by
    have h2 := ENNReal.toReal_le_of_le_ofReal (by dsimp [φ']; positivity) hslope_le
    have hφ'_eq : φ' d = r - 1 / (n : ℝ) + 2 * c * (r + 2) * d := by dsimp [φ', rn, A]; ring
    linarith
  exact ⟨y, hy_ne, hd_lt, hdiv_gt, hdiv_le, hy_slope_dom, hy_slope_lt⟩

/-- Order-$2$ slope realization: for regularly sloped $f$ of
order~$2$ with coefficient $c > 0$ and $0 < |\nabla f|(\bar{x}) < \infty$, there exists
$x_n \to \bar{x}$ with $x_n \neq \bar{x}$ realizing $|\nabla f|(\bar{x})$ and satisfying
$|\nabla f|(x_n) - |\nabla f|(\bar{x}) < 2c(|\nabla f|(\bar{x}) + 2)d(\bar{x}, x_n)$ for all
$n > 1 / |\nabla f|(\bar{x})$. -/
theorem regularlySloped_slope_realization {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} {c : ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsRegularlySloped f c) {xBar : X}
    (hpos : 0 < localSlope f xBar) (htop : localSlope f xBar ≠ ⊤) :
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 xBar) ∧ (∀ n, x n ≠ xBar) ∧
      Tendsto (fun n ↦ ((f xBar).toReal - (f (x n)).toReal) / dist xBar (x n))
        atTop (𝓝 (localSlope f xBar).toReal) ∧
      ∀ n : ℕ, 1 / (localSlope f xBar).toReal < (n : ℝ) →
        x n ∈ effDomSlope f ∧
        (localSlope f (x n)).toReal - (localSlope f xBar).toReal <
          2 * c * ((localSlope f xBar).toReal + 2) * dist xBar (x n) := by
  classical
  have hxBar_slope : xBar ∈ effDomSlope f := htop
  have hxBar_dom : xBar ∈ effDom f := effDomSlope_subset_effDom f hxBar_slope
  set r : ℝ := (localSlope f xBar).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' htop
  let N : ℕ := Nat.floor (1 / r) + 1
  have hN : 1 / r < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one (1 / r)
  let step : (n : ℕ) → 1 / r < (n : ℝ) → X := fun n hn ↦
    (exists_good_step_of_isRegularlySloped hf_prop hf_lsc hf_reg hxBar_dom hxBar_slope hr_pos
      hn).choose
  have hstep : ∀ (n : ℕ) (hn : 1 / r < (n : ℝ)),
      step n hn ≠ xBar ∧ dist xBar (step n hn) < 1 / (c * (n : ℝ)) ∧
        r - 1 / (n : ℝ) < ((f xBar).toReal - (f (step n hn)).toReal) / dist xBar (step n hn) ∧
        ((f xBar).toReal - (f (step n hn)).toReal) / dist xBar (step n hn) ≤
          r + c * (1 + r) * dist xBar (step n hn) ∧
        step n hn ∈ effDomSlope f ∧
        (localSlope f (step n hn)).toReal - r <
          2 * c * (r + 2) * dist xBar (step n hn) :=
    fun n hn ↦
      (exists_good_step_of_isRegularlySloped hf_prop hf_lsc hf_reg hxBar_dom hxBar_slope hr_pos
        hn).choose_spec
  let x : ℕ → X := fun n ↦ if hn : 1 / r < (n : ℝ) then step n hn else step N hN
  have hx_eq : ∀ {n : ℕ} (hn : 1 / r < (n : ℝ)), x n = step n hn := fun hn ↦ by
    dsimp only [x]
    split_ifs
    rfl
  have hnat_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hx_lim : Tendsto x atTop (𝓝 xBar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ᶠ n in atTop, dist (x n) xBar ≤ 1 / (c * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : 1 / r < (n : ℝ) := hN.trans_le (Nat.cast_le.2 hn)
      rw [hx_eq hn', dist_comm]
      exact (hstep n hn').2.1.le
    have hzero : Tendsto (fun n : ℕ ↦ 1 / (c * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ 1 / (c * (n : ℝ))) = fun n : ℕ ↦ c⁻¹ * ((n : ℝ)⁻¹) := by
        ext n; ring
      rw [h1, ← mul_zero c⁻¹]
      exact tendsto_const_nhds.mul hnat_inv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ dist_nonneg) hbound
  refine ⟨x, hx_lim, fun n ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp only [x]
    split_ifs with hn
    · exact (hstep n hn).1
    · exact (hstep N hN).1
  · have hlow : ∀ᶠ n : ℕ in atTop,
        r - 1 / (n : ℝ) ≤ ((f xBar).toReal - (f (x n)).toReal) / dist xBar (x n) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : 1 / r < (n : ℝ) := hN.trans_le (Nat.cast_le.2 hn)
      rw [hx_eq hn']; exact (hstep n hn').2.2.1.le
    have hhigh : ∀ᶠ n : ℕ in atTop,
        ((f xBar).toReal - (f (x n)).toReal) / dist xBar (x n) ≤
          r + c * (1 + r) * dist xBar (x n) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : 1 / r < (n : ℝ) := hN.trans_le (Nat.cast_le.2 hn)
      rw [hx_eq hn']; exact (hstep n hn').2.2.2.1
    have hlim_low : Tendsto (fun n : ℕ ↦ r - 1 / (n : ℝ)) atTop (𝓝 r) := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.sub hnat_inv
    have hlim_high : Tendsto (fun n : ℕ ↦ r + c * (1 + r) * dist xBar (x n)) atTop (𝓝 r) := by
      have hd : Tendsto (fun n : ℕ ↦ dist xBar (x n)) atTop (𝓝 0) := by
        simp_rw [dist_comm xBar]; exact tendsto_iff_dist_tendsto_zero.1 hx_lim
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hd)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high hlow hhigh
  · rw [hx_eq hn]
    exact ⟨(hstep n hn).2.2.2.2.1, (hstep n hn).2.2.2.2.2⟩

private lemma quad_slope_mono {c r M d₁ d₂ : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hrM : r ≤ M)
    (hd0 : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    r * d₁ + c * (1 + r) * d₁ ^ 2 ≤ M * d₂ + c * (1 + M) * d₂ ^ 2 := by
  have h1 : r * d₁ ≤ M * d₂ := mul_le_mul hrM hd hd0 hM
  have h2 : c * (1 + r) * d₁ ^ 2 ≤ c * (1 + M) * d₂ ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc.le)
      (sq_le_sq' (by linarith) hd) (sq_nonneg _) (by positivity)
  linarith

private lemma effDom_and_le_of_filter_localSlope_le {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {c M : ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsRegularlySloped f c)
    (hM : 0 ≤ M) (l : Filter X) [l.NeBot] {xBar : X} (hl : l ≤ 𝓝 xBar)
    (hslope : ∀ᶠ z in l, localSlope f z ≤ ENNReal.ofReal M) :
    xBar ∈ effDom f ∧ ∀ y : X,
      f xBar ≤ f y + ((M * dist y xBar + c * (1 + M) * dist y xBar ^ 2 : ℝ) : EReal) := by
  have hc : 0 < c := hf_reg.pos
  have hxBar_dom : xBar ∈ effDom f := by
    intro htop
    obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
    set B : ℝ := (f z₀).toReal + M * (dist z₀ xBar + 1) + c * (1 + M) * (dist z₀ xBar + 1) ^ 2
    have hlt_B : (B : EReal) < f xBar := by rw [htop]; exact EReal.coe_lt_top B
    have hlsc_ev : ∀ᶠ z in l, (B : EReal) < f z := hl (hf_lsc xBar B hlt_B)
    have hball_ev : ∀ᶠ z in l, dist z xBar < 1 := hl (Metric.ball_mem_nhds xBar zero_lt_one)
    obtain ⟨z, hz_slope, hz_gt, hz_ball⟩ :=
      Filter.nonempty_of_mem (hslope.and (hlsc_ev.and hball_ev))
    have hz_sdom : z ∈ effDomSlope f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz_slope
    have hdz : dist z₀ z ≤ dist z₀ xBar + 1 :=
      (dist_triangle z₀ xBar z).trans (by linarith [dist_comm xBar z])
    have hquad := quad_slope_mono hc hM (ENNReal.toReal_le_of_le_ofReal hM hz_slope)
      dist_nonneg hdz
    have hfz_le : f z ≤ (B : EReal) := by
      refine (hf_reg.2 z hz_sdom z₀).trans ?_
      rw [← EReal.coe_toReal hz₀ (hf_prop.ne_bot z₀), ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [B]; linarith
    exact absurd (hz_gt.trans_le hfz_le) (lt_irrefl _)
  refine ⟨hxBar_dom, fun y ↦ ?_⟩
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  by_contra! hlt
  set A : ℝ := (f y).toReal + M * dist y xBar + c * (1 + M) * dist y xBar ^ 2
  have hA_eq :
      f y + ((M * dist y xBar + c * (1 + M) * dist y xBar ^ 2 : ℝ) : EReal) = (A : EReal) := by
    rw [← EReal.coe_toReal hy_top (hf_prop.ne_bot y), ← EReal.coe_add]
    congr 1; dsimp only [A]; ring
  rw [hA_eq, ← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar), EReal.coe_lt_coe_iff] at hlt
  let B : ℝ := (A + (f xBar).toReal) / 2
  have hAB : A < B := by dsimp only [B]; linarith
  have hBx : (B : EReal) < f xBar := by
    rw [← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar), EReal.coe_lt_coe_iff]
    dsimp only [B]; linarith
  have hcont :
      Continuous fun z : X ↦ (f y).toReal + M * dist y z + c * (1 + M) * dist y z ^ 2 := by
    fun_prop
  have hlsc_ev : ∀ᶠ z in l, (B : EReal) < f z := hl (hf_lsc xBar B hBx)
  have hcont_ev : ∀ᶠ z in l, (f y).toReal + M * dist y z + c * (1 + M) * dist y z ^ 2 < B :=
    hl (hcont.continuousAt.eventually_lt continuousAt_const hAB)
  obtain ⟨z, hz_slope, hz_gt, hz_lt⟩ := Filter.nonempty_of_mem (hslope.and (hlsc_ev.and hcont_ev))
  have hz_sdom : z ∈ effDomSlope f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz_slope
  have hquad := quad_slope_mono hc hM (ENNReal.toReal_le_of_le_ofReal hM hz_slope)
    (dist_nonneg (x := y) (y := z)) le_rfl
  have hfz_lt : f z < (B : EReal) := by
    refine (hf_reg.2 z hz_sdom y).trans_lt ?_
    rw [← EReal.coe_toReal hy_top (hf_prop.ne_bot y), ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  exact absurd (hz_gt.trans hfz_lt) (lt_irrefl _)

/-- Lower semicontinuity of the local slope for proper lower
semicontinuous order-$2$ regularly sloped functions. -/
theorem lowerSemicontinuous_localSlope_of_regularlySloped {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {c : ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsRegularlySloped f c) :
    LowerSemicontinuous (localSlope f) := by
  intro x a ha
  obtain ⟨r, hr_pos, har, hrx⟩ :
      ∃ r : ℝ, 0 < r ∧ a < ENNReal.ofReal r ∧ ENNReal.ofReal r < localSlope f x := by
    rcases eq_or_ne (localSlope f x) ⊤ with htop | htop
    · refine ⟨a.toReal + 1, by positivity, ?_, htop ▸ ENNReal.ofReal_lt_top⟩
      conv_lhs => rw [← ENNReal.ofReal_toReal ha.ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    · have ha_pos : 0 < (localSlope f x).toReal :=
        ENNReal.toReal_pos (bot_le.trans_lt ha).ne' htop
      have har_real : a.toReal < (localSlope f x).toReal :=
        (ENNReal.toReal_lt_toReal ha.ne_top htop).2 ha
      let r : ℝ := (a.toReal + (localSlope f x).toReal) / 2
      have hr : 0 < r := half_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg ha_pos)
      refine ⟨r, hr, ?_, ?_⟩
      · conv_lhs => rw [← ENNReal.ofReal_toReal ha.ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (by dsimp only [r]; linarith)
      · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).2 (by dsimp only [r]; linarith)
  by_contra hnot
  set S : Set X := {z : X | localSlope f z ≤ ENNReal.ofReal r}
  have hfreq : ∃ᶠ z in 𝓝 x, z ∈ S := by
    rw [frequently_iff_neBot]
    by_contra hbot
    rw [not_neBot] at hbot
    have hev : ∀ᶠ z in 𝓝 x, ¬ (localSlope f z ≤ ENNReal.ofReal r) := inf_principal_eq_bot.1 hbot
    exact hnot (hev.mono fun z hz ↦ lt_of_le_of_lt har.le (lt_of_not_ge hz))
  have hne : (𝓝[S] x).NeBot := frequently_mem_iff_neBot.1 hfreq
  obtain ⟨hx_dom, hx_quad⟩ := @effDom_and_le_of_filter_localSlope_le _ _ _ _ _ hf_prop hf_lsc
    hf_reg hr_pos.le (𝓝[S] x) hne x nhdsWithin_le_nhds
    (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[S] x, localSlope f z ≤ ENNReal.ofReal r)
  have hslope_le : localSlope f x ≤ ENNReal.ofReal r := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hc : 0 < c := hf_reg.pos
    set δ : ℝ := (ε : ℝ) / (c * (1 + r))
    have hδ : 0 < δ := div_pos hε (by positivity)
    rw [localSlope_of_ne_top hx_dom]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)] with y (hy : dist y x < δ)
    rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
    · simp [hy_top]
    · have hy_real := hx_quad y
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x),
        ← EReal.coe_toReal hy_top (hf_prop.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff]
        at hy_real
      have hquad_le : r * dist y x + c * (1 + r) * dist y x ^ 2 ≤ (r + ε) * dist y x := by
        have h1 : c * (1 + r) * dist y x ≤ ε := by
          have := mul_lt_mul_of_pos_left hy (show 0 < c * (1 + r) by positivity)
          rw [mul_div_cancel₀ _ (by positivity)] at this
          exact this.le
        have h2 : c * (1 + r) * dist y x ^ 2 ≤ ε * dist y x := by
          calc c * (1 + r) * dist y x ^ 2 = (c * (1 + r) * dist y x) * dist y x := by ring
            _ ≤ ε * dist y x := mul_le_mul_of_nonneg_right h1 dist_nonneg
        linarith
      refine ENNReal.div_le_of_le_mul ?_
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x),
        ← EReal.coe_toReal hy_top (hf_prop.ne_bot y), ← EReal.coe_sub, EReal.real_coe_toENNReal,
        edist_comm, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add hr_pos.le ε.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact absurd (hrx.trans_le hslope_le) (lt_irrefl _)

/-- Effective-domain membership and real-value convergence along slope-bounded sequences for
order-$2$ regularly sloped proper lower semicontinuous functionals. -/
theorem IsRegularlySloped.tendsto_of_bddAbove_localSlope {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {c : ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsRegularlySloped f c)
    {x : ℕ → X} {xBar : X} (hx : Tendsto x atTop (𝓝 xBar))
    (hbdd : ∃ M : ℝ, ∀ n, localSlope f (x n) ≤ ENNReal.ofReal M) :
    xBar ∈ effDom f ∧ Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xBar)) ∧
      Tendsto (fun n ↦ (f (x n)).toReal) atTop (𝓝 (f xBar).toReal) := by
  obtain ⟨M, hM⟩ := hbdd
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ n, localSlope f (x n) ≤ ENNReal.ofReal M' :=
    fun n ↦ (hM n).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
  have hslope_map : ∀ᶠ z in Filter.map x atTop, localSlope f z ≤ ENNReal.ofReal M' :=
    eventually_map.2 (Eventually.of_forall hM')
  obtain ⟨hxBar_dom, -⟩ := effDom_and_le_of_filter_localSlope_le hf_prop hf_lsc hf_reg
    hM'_nonneg (Filter.map x atTop) hx hslope_map
  have hx_dom : ∀ n, x n ∈ effDom f :=
    fun n ↦ effDomSlope_subset_effDom f (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM' n))
  have htend_real : Tendsto (fun n ↦ (f (x n)).toReal) atTop (𝓝 (f xBar).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc : 0 < c := hf_reg.pos
    have hlt_xBar : (((f xBar).toReal - ε : ℝ) : EReal) < f xBar := by
      conv_rhs => rw [← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    have hlsc_ev : ∀ᶠ n in atTop, (((f xBar).toReal - ε : ℝ) : EReal) < f (x n) :=
      hx (hf_lsc xBar (((f xBar).toReal - ε : ℝ) : EReal) hlt_xBar)
    have hquad_ev : ∀ᶠ n in atTop,
        M' * dist xBar (x n) + c * (1 + M') * dist xBar (x n) ^ 2 < ε := by
      have hcont :
          Continuous fun z : X ↦ M' * dist xBar z + c * (1 + M') * dist xBar z ^ 2 := by
        fun_prop
      exact hx (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlsc_ev.and hquad_ev)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    rw [← EReal.coe_toReal (hx_dom n) (hf_prop.ne_bot (x n)), EReal.coe_lt_coe_iff] at h1
    have hreg := hf_reg.2 (x n) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM' n)) xBar
    rw [← EReal.coe_toReal (hx_dom n) (hf_prop.ne_bot (x n)),
      ← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hreg
    have hquad_le := quad_slope_mono hc hM'_nonneg
      (ENNReal.toReal_le_of_le_ofReal hM'_nonneg (hM' n))
      (dist_nonneg (x := xBar) (y := x n)) le_rfl
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hxBar_dom, ?_, htend_real⟩
  have hcoe : (fun n ↦ f (x n)) = fun n ↦ ((f (x n)).toReal : EReal) := by
    ext n; exact (EReal.coe_toReal (hx_dom n) (hf_prop.ne_bot (x n))).symm
  rw [hcoe, ← EReal.coe_toReal hxBar_dom (hf_prop.ne_bot xBar)]
  exact (continuous_coe_real_ereal.tendsto _).comp htend_real

/-- Continuity of $f$ along convergent sequences with bounded local slopes. -/
theorem tendsto_of_bddAbove_localSlope {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {c : ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsRegularlySloped f c)
    {x : ℕ → X} {xBar : X} (hx : Tendsto x atTop (𝓝 xBar))
    (hbdd : ∃ M : ℝ, ∀ n, localSlope f (x n) ≤ ENNReal.ofReal M) :
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xBar)) :=
  (hf_reg.tendsto_of_bddAbove_localSlope hf_prop hf_lsc hx hbdd).2.1

/-- Discrete Gronwall series estimate: if $a_n \ge 0$ is summable, $b_n > 0$,
and $b_{n+1} - b_n < 2c(2 + b_n)a_n$ with $c > 0$, then $(b_n)_{n \ge 0}$ is bounded above. -/
theorem bddAbove_of_gronwall_series {a b : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a n)
    (hb_pos : ∀ n, 0 < b n) (ha_sum : Summable a) {c : ℝ} (hc : 0 < c)
    (hstep : ∀ n, b (n + 1) - b n < 2 * c * (2 + b n) * a n) :
    BddAbove (Set.range b) := by
  set B₀ : ℝ := max (b 0) 1
  have hB₀_one : 1 ≤ B₀ := le_max_right (b 0) 1
  have hB₀_zero : b 0 ≤ B₀ := le_max_left (b 0) 1
  set S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, a i
  have hS_nonneg : ∀ n, 0 ≤ S n := fun n ↦ Finset.sum_nonneg fun i _ ↦ ha_nonneg i
  have hS_succ : ∀ n, S (n + 1) = S n + a n := fun n ↦ Finset.sum_range_succ a n
  have hind : ∀ n : ℕ, b n ≤ B₀ * Real.exp (6 * c * S n) := by
    intro n
    induction n with
    | zero => simp [S, hB₀_zero]
    | succ n ih =>
      have h1 : b (n + 1) ≤ b n + 2 * c * (2 + b n) * a n := by linarith [hstep n]
      have hexp_sn : 1 ≤ Real.exp (6 * c * S n) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc.le) (hS_nonneg n))
      have hle_exp : b (n + 1) ≤ (B₀ * Real.exp (6 * c * S n)) * Real.exp (6 * c * a n) := by
        rcases le_or_gt (b n) 1 with hbn | hbn
        · have ha : 0 ≤ a n := ha_nonneg n
          have hmul : 2 * c * (2 + b n) * a n ≤ 2 * c * 3 * a n := by gcongr; linarith
          have h2 : b (n + 1) ≤ Real.exp (6 * c * a n) := by
            have : 2 * c * 3 * a n = 6 * c * a n := by ring
            linarith [Real.add_one_le_exp (6 * c * a n)]
          have h3 : 1 ≤ B₀ * Real.exp (6 * c * S n) :=
            one_le_mul_of_one_le_of_one_le hB₀_one hexp_sn
          have h4 : Real.exp (6 * c * a n) ≤
              (B₀ * Real.exp (6 * c * S n)) * Real.exp (6 * c * a n) := by
            simpa using mul_le_mul_of_nonneg_right h3 (Real.exp_pos (6 * c * a n)).le
          exact h2.trans h4
        · have hadd : 2 + b n ≤ 3 * b n := by linarith
          have hmul : 2 * c * (2 + b n) * a n ≤ 6 * c * b n * a n := by
            have : 2 * c * (2 + b n) * a n ≤ 2 * c * (3 * b n) * a n := by
              gcongr; exact ha_nonneg n
            linarith
          have h2 : b (n + 1) ≤ b n * (1 + 6 * c * a n) := by linarith
          have h3 : b n * (1 + 6 * c * a n) ≤ b n * Real.exp (6 * c * a n) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (6 * c * a n)])
              (hb_pos n).le
          exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le))
      rwa [mul_assoc, ← Real.exp_add, ← mul_add, ← hS_succ] at hle_exp
  set s : ℝ := ∑' i, a i
  have hs_nonneg : 0 ≤ s := tsum_nonneg ha_nonneg
  refine ⟨B₀ * Real.exp (6 * c * s), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hSn_le : S n ≤ s := ha_sum.sum_le_tsum (Finset.range n) fun i _ ↦ ha_nonneg i
  exact (hind n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by gcongr)) (by positivity))

/-! ### Convexity Criterion and Nontrivial Witnesses -/

/-- Every real-valued convex function on a real normed space is regularly sloped of order $2$
for every positive coefficient $c > 0$. -/
theorem isRegularlySloped_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ} (hc : 0 < c) :
    IsRegularlySloped (fun x ↦ (f x : EReal)) c := by
  refine ⟨hc, fun x hx y ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  set v : E := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.2 hyx
  have hd_pos : 0 < dist y x := dist_pos.2 hyx
  have hd_norm : dist y x = ‖v‖ := dist_eq_norm y x
  have hslope_ray : ENNReal.ofReal ((f x - f y) / dist y x) ≤
      localSlope (fun z ↦ (f z : EReal)) x := by
    rw [localSlope_of_ne_top (f := fun z ↦ (f z : EReal)) (EReal.coe_ne_top (f x))]
    have hmap : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 x (by simp)))
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      simpa [add_eq_left] using smul_ne_zero ht.ne' hv_ne
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ENNReal.ofReal ((f x - f y) / dist y x) ≤
          (((f x : EReal) - (f (x + t • v) : EReal)).toENNReal / edist x (x + t • v)) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hcomb : f (x + t • v) ≤ (1 - t) * f x + t * f y := by
        have heq : x + t • v = (1 - t) • x + t • y := by dsimp only [v]; module
        rw [heq]
        simpa [smul_eq_mul] using hf.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht1) ht0.le
          (sub_add_cancel 1 t)
      have hdiv : (f x - f y) / dist y x ≤ (f x - f (x + t • v)) / (t * ‖v‖) := by
        rw [hd_norm, div_le_div_iff₀ (norm_pos_iff.2 hv_ne) (mul_pos ht0 (norm_pos_iff.2 hv_ne))]
        have hmul : t * (f x - f y) ≤ f x - f (x + t • v) := by linarith
        nlinarith [norm_nonneg v]
      have hed : edist x (x + t • v) = ENNReal.ofReal (t * ‖v‖) := by
        rw [edist_dist, dist_eq_norm, show x - (x + t • v) = -(t • v) by abel, norm_neg,
          norm_smul, Real.norm_of_nonneg ht0.le]
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, hed,
        ← ENNReal.ofReal_div_of_pos (mul_pos ht0 (norm_pos_iff.2 hv_ne))]
      exact ENNReal.ofReal_le_ofReal hdiv
    have hconst : ENNReal.ofReal ((f x - f y) / dist y x) =
        limsup (fun _ : ℝ ↦ ENNReal.ofReal ((f x - f y) / dist y x)) (𝓝[>] 0) :=
      (Filter.limsup_const _).symm
    rw [hconst]
    exact (limsup_le_limsup hle).trans
      ((limsup_comp (fun z ↦ (((f x : EReal) - (f z : EReal)).toENNReal / edist x z))
        (fun t : ℝ ↦ x + t • v) (𝓝[>] 0)).trans_le (limsup_le_limsup_of_le hmap))
  have hreal_div : (f x - f y) / dist y x ≤ (localSlope (fun z ↦ (f z : EReal)) x).toReal := by
    have hto := ENNReal.toReal_mono hx hslope_ray
    exact (le_max_left _ 0).trans (by simpa [ENNReal.toReal_ofReal'] using hto)
  have hreal_sub : f x - f y ≤ (localSlope (fun z ↦ (f z : EReal)) x).toReal * dist y x :=
    (div_le_iff₀ hd_pos).1 hreal_div
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hquad_nonneg :
      0 ≤ c * (1 + (localSlope (fun z ↦ (f z : EReal)) x).toReal) * dist y x ^ 2 := by
    have h1 : 0 ≤ (localSlope (fun z ↦ (f z : EReal)) x).toReal := ENNReal.toReal_nonneg
    positivity
  linarith

/-- On any nontrivial real normed space, the extended-real norm $x \mapsto \|x\|$ provides a
non-constant, proper, lower semicontinuous, order-2 regularly sloped functional. -/
theorem exists_nontrivial_isRegularlySloped (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (c : ℝ) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        IsRegularlySloped f c := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine ⟨fun x : E ↦ (‖x‖ : EReal), 1, 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    isRegularlySloped_of_convexOn hconv zero_lt_one⟩
  dsimp only at h
  rw [norm_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
  exact hb (norm_eq_zero.1 h.symm)

/-- On any nontrivial real normed space, $x \mapsto \sqrt{\|x\|}$ fails order-2 slope regularity
for every coefficient $c \in \mathbb{R}$. -/
theorem not_isRegularlySloped_sqrt_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (c : ℝ) :
    ¬ IsRegularlySloped (fun x : E ↦ (Real.sqrt ‖x‖ : EReal)) c := by
  intro hreg
  have hc : 0 < c := hreg.pos
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set δ : ℝ := min 1 (1 / (8 * c))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_c : δ ≤ 1 / (8 * c) := min_le_right _ _
  set x : E := (δ / ‖u‖) • u
  have hx_norm : ‖x‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ_pos
  set K : ℝ := 3 / (5 * Real.sqrt δ)
  have hK_pos : 0 < K := by positivity
  have hslope_le : localSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) x ≤ ENNReal.ofReal K := by
    rw [localSlope_of_ne_top (f := fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) (EReal.coe_ne_top _)]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hδ_pos))] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm_ge : (4 / 9 : ℝ) * δ ≤ ‖z‖ := by
      have hsub := norm_sub_norm_le x z
      rw [hx_norm, norm_sub_rev] at hsub
      linarith
    have hz_sqrt_ge : (2 / 3 : ℝ) * Real.sqrt δ ≤ Real.sqrt ‖z‖ := by
      calc (2 / 3 : ℝ) * Real.sqrt δ = Real.sqrt ((4 / 9 : ℝ) * δ) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 / 9) = 2 / 3 by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num]
        _ ≤ Real.sqrt ‖z‖ := Real.sqrt_le_sqrt hz_norm_ge
    have hsum_pos : 0 < Real.sqrt δ + Real.sqrt ‖z‖ := by positivity
    have hdiff_le : Real.sqrt ‖x‖ - Real.sqrt ‖z‖ ≤ K * dist x z := by
      rw [hx_norm, dist_eq_norm]
      have hmul_sq : (Real.sqrt δ - Real.sqrt ‖z‖) * (Real.sqrt δ + Real.sqrt ‖z‖) =
          δ - ‖z‖ := by
        ring_nf; rw [Real.sq_sqrt hδ_pos.le, Real.sq_sqrt (norm_nonneg z)]
      have hnorm_sub : δ - ‖z‖ ≤ ‖x - z‖ := by rw [← hx_norm]; exact norm_sub_norm_le x z
      have hdiv : Real.sqrt δ - Real.sqrt ‖z‖ ≤ ‖x - z‖ / (Real.sqrt δ + Real.sqrt ‖z‖) := by
        rw [le_div_iff₀ hsum_pos]; linarith
      have hdiv2 : ‖x - z‖ / (Real.sqrt δ + Real.sqrt ‖z‖) ≤
          ‖x - z‖ / ((5 / 3 : ℝ) * Real.sqrt δ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
      have hK_eq : ‖x - z‖ / ((5 / 3 : ℝ) * Real.sqrt δ) = K * ‖x - z‖ := by
        dsimp only [K]; ring
      linarith
    refine ENNReal.div_le_of_le_mul ?_
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul hK_pos.le]
    exact ENNReal.ofReal_le_ofReal hdiff_le
  have hx_sdom : x ∈ effDomSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hslope_le
  have hreg_zero := hreg.2 x hx_sdom 0
  simp only [norm_zero, Real.sqrt_zero, EReal.coe_zero, zero_add, dist_zero_left, hx_norm,
    EReal.coe_le_coe_iff] at hreg_zero
  have hr_le : (localSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) x).toReal ≤ K :=
    ENNReal.toReal_le_of_le_ofReal hK_pos.le hslope_le
  have hdiv_sqrt : δ / Real.sqrt δ = Real.sqrt δ := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hδ_pos.le]
  have h1 : (localSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) x).toReal * δ ≤
      (3 / 5 : ℝ) * Real.sqrt δ := by
    calc (localSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) x).toReal * δ ≤ K * δ :=
          mul_le_mul_of_nonneg_right hr_le hδ_pos.le
      _ = (3 / 5 : ℝ) * (δ / Real.sqrt δ) := by dsimp only [K]; ring
      _ = (3 / 5 : ℝ) * Real.sqrt δ := by rw [hdiv_sqrt]
  have h2 : c * (1 + (localSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) x).toReal) * δ ^ 2 ≤
      c * ((8 / 5 : ℝ) * δ * Real.sqrt δ) := by
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
        _ ≤ 1 * Real.sqrt δ := by gcongr; exact Real.sqrt_le_one.2 hδ_le_one
        _ = Real.sqrt δ := one_mul _
    have hδ_sq : δ ^ 2 ≤ δ * Real.sqrt δ :=
      (sq δ).le.trans (mul_le_mul_of_nonneg_left hδ_le_sqrt hδ_pos.le)
    have h3 : (1 + (localSlope (fun z : E ↦ (Real.sqrt ‖z‖ : EReal)) x).toReal) * δ ^ 2 ≤
        (1 + K) * δ ^ 2 := by gcongr
    have h4 : (1 + K) * δ ^ 2 ≤ (8 / 5 : ℝ) * δ * Real.sqrt δ := by
      have hK_mul : K * δ ^ 2 = (3 / 5 : ℝ) * δ * Real.sqrt δ := by
        calc K * δ ^ 2 = (3 / 5 : ℝ) * δ * (δ / Real.sqrt δ) := by dsimp only [K]; ring
          _ = (3 / 5 : ℝ) * δ * Real.sqrt δ := by rw [hdiv_sqrt]
      nlinarith
    have hmul_c := mul_le_mul_of_nonneg_left (h3.trans h4) hc.le
    linarith
  have hineq : (2 / 5 : ℝ) * Real.sqrt δ ≤ c * ((8 / 5 : ℝ) * δ * Real.sqrt δ) := by linarith
  have hcancel : 1 ≤ 4 * c * δ := by
    have hmul : 1 * ((2 / 5 : ℝ) * Real.sqrt δ) ≤ (4 * c * δ) * ((2 / 5 : ℝ) * Real.sqrt δ) := by
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have h4cd : 4 * c * δ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hδ_le_c (by positivity : (0 : ℝ) ≤ 4 * c)
    have heq : 4 * c * (1 / (8 * c)) = 1 / 2 := by field_simp [hc.ne']; norm_num
    linarith
  linarith

/-- On any nontrivial real normed space, $x \mapsto \sqrt{\|x\|}$ provides a non-constant,
proper, lower semicontinuous functional that fails order-2 slope regularity for every $c \in
\mathbb{R}$. -/
theorem exists_nontrivial_not_isRegularlySloped (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        ∀ c : ℝ, ¬ IsRegularlySloped f c := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  have hlsc : LowerSemicontinuous (fun x : E ↦ (Real.sqrt ‖x‖ : EReal)) :=
    (continuous_coe_real_ereal.comp (Real.continuous_sqrt.comp continuous_norm)).lowerSemicontinuous
  refine ⟨fun x : E ↦ (Real.sqrt ‖x‖ : EReal), 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, hlsc, not_isRegularlySloped_sqrt_norm⟩
  dsimp only at h
  rw [norm_zero, Real.sqrt_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
  exact hb (norm_eq_zero.1 ((Real.sqrt_eq_zero (norm_nonneg b)).1 h.symm))

end OrderTwoRegularity

end Papers.arxiv_2502_13466
