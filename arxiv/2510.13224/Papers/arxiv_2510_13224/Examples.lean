module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Expansiveness for
   flows on noncompact spaces", arXiv:2510.13224, https://arxiv.org/abs/2510.13224. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13224.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2510_13224.DowkerAndLemmas
import Papers.arxiv_2510_13224.MainTheorems
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Examples of Topological Expansive Flows on Noncompact Spaces

Formalization of the examples in Section 1 of *Expansiveness for flows on noncompact spaces*
(`arXiv:2510.13224`):
1. Example 1.3: the trivial flow `ϕ_t = id_X` is topological expansive if and
   only if `X` is discrete (`isTopologicalExpansiveFlow_trivialFlow_iff_discreteTopology`), and
   expansive if and only if `X` is uniformly discrete
   (`isExpansiveFlow_trivialFlow_iff_isUniformlyDiscreteMetric`), illustrated by
   `recipNatSubspace := {1 / (n + 1 : ℝ) | n : ℕ}`.
2. Example 1.5: a nonzero translation flow `ϕ_t(x) = x + t • v` on a normed
   space `X` is topological expansive (`isTopologicalExpansiveFlow_translationFlow`), and is not
   expansive whenever `dim X ≥ 2` (`not_isExpansiveFlow_translationFlow_of_not_span`), while on
   `X = ℝ` with `v = 1` it is expansive (`isExpansiveFlow_translationFlow_real_one`).
3. Example 1.6: the flow `ϕ_t(x, y) = (x + t, e^t y)` of `V(x, y) = (1, y)`
   on `ℝ²` is conjugate to `translationFlow (1, 0)` and hence topological expansive
   (`isTopologicalExpansiveFlow_linExpPlaneFlow`).
4. Examples 1.1 & 1.4: the radial flow `ϕ_t(w) = e^t w` on
   `X = {(x, y, z) ∈ ℝ³ | z = 0, (x, y) ≠ (0, 0)}` and its stereographic conjugate `φ` on
   `Y = S² \ {poles}` are both topological expansive (`isTopologicalExpansiveFlow_radialPlaneFlow`,
   `isTopologicalExpansiveFlow_puncturedSphereFlow`), while neither is Bowen-Walters expansive
   (`not_isExpansiveFlow_radialPlaneFlow`, `not_isExpansiveFlow_puncturedSphereFlow`).

## Main declarations

- `Papers.arxiv_2510_13224.trivialFlow`: trivial flow `ϕ_t = id_X`.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_trivialFlow_iff_discreteTopology`:
  Example 1.3, topological expansivity characterization.
- `Papers.arxiv_2510_13224.isExpansiveFlow_trivialFlow_iff_isUniformlyDiscreteMetric`:
  Example 1.3, Bowen-Walters expansivity characterization.
- `Papers.arxiv_2510_13224.translationFlow`: translation flow `ϕ_t(x) = x + t • v`.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_translationFlow`:
  Example 1.5.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_linExpPlaneFlow`: Example 1.6.
- `Papers.arxiv_2510_13224.radialPlaneFlow`, `Papers.arxiv_2510_13224.puncturedSphereFlow`:
  Examples 1.1 & 1.4.

## Source correspondence

Corresponds to Examples 1.1, 1.3, 1.4, 1.5, and 1.6 in Section 1 of
`expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224`).

## Formalization Notes

See `README.md#formalization-notes` for formal counterexamples and sharpened statements
regarding:
1. Example 1.1 (`\label{jimmy}`, lines 129–134) and Example 1.4 (`\label{patin}`, lines 199–203):
   `not_isExpansiveFlow_radialPlaneFlow` proves `radialPlaneFlow` is not Bowen-Walters expansive
   near the origin, whereas `isTopologicalExpansiveFlow_radialPlaneFlow` and
   `isTopologicalExpansiveFlow_puncturedSphereFlow` prove both flows are topological expansive.
2. Example 1.5 (`\label{jim}`, lines 207–211 & 250): `isExpansiveFlow_translationFlow_real_one`
   proves `translationFlow (1 : ℝ)` on `ℝ` is expansive, whereas
   `not_isExpansiveFlow_translationFlow_of_not_span` proves non-expansivity whenever `v` does not
   span `X`.
-/

@[expose] public section

namespace Papers.arxiv_2510_13224

open Set Filter Topology

/-! ### Example 1.3: trivial flow on discrete and uniformly discrete spaces -/

section TrivialFlow

/-- The trivial flow `ϕ_t = id_X` on a topological space `X`. -/
def trivialFlow (X : Type*) [TopologicalSpace X] : Flow ℝ X where
  toFun _ x := x
  cont' := continuous_snd
  map_add' _ _ _ := rfl
  map_zero' _ := rfl

@[simp]
lemma trivialFlow_apply {X : Type*} [TopologicalSpace X] (t : ℝ) (x : X) :
    trivialFlow X t x = x := rfl

/-- Example 1.3: the trivial flow on a metric space `X` is topological expansive
if and only if `X` is discrete. -/
theorem isTopologicalExpansiveFlow_trivialFlow_iff_discreteTopology
    (X : Type*) [MetricSpace X] :
    IsTopologicalExpansiveFlow (trivialFlow X) ↔ DiscreteTopology X := by
  refine ⟨fun hϕ ↦ ?_, fun hdisc ε hε ↦ ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsing : x ∈ singSet (trivialFlow X) := fun _ ↦ rfl
    obtain ⟨r, hr_pos, hr_ball⟩ := isTopologicalExpansiveFlow_singSet_isolated hϕ hsing
    rw [← hr_ball]
    exact Metric.isOpen_ball
  · have hiso : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := fun x ↦ by
      have hopen : IsOpen ({x} : Set X) := isOpen_discrete {x}
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x (Set.mem_singleton x)
      refine ⟨r, hr_pos, Set.Subset.antisymm hr_sub ?_⟩
      rw [Set.singleton_subset_iff]
      exact Metric.mem_ball_self hr_pos
    choose r hr_pos hr_ball using hiso
    refine ⟨⟨⟨r, continuous_of_discreteTopology⟩, hr_pos⟩, fun x y _ _ _ hdist ↦ ?_⟩
    have hd0 := hdist 0
    simp only [trivialFlow_apply] at hd0
    have hy : y ∈ Metric.ball x (r x) := by
      rw [Metric.mem_ball, dist_comm]
      exact hd0
    rw [hr_ball x, Set.mem_singleton_iff] at hy
    exact ⟨0, ⟨neg_nonpos.mpr hε.le, hε.le⟩, hy.symm⟩

/-- Example 1.3: the trivial flow on a metric space `X` is Bowen-Walters expansive
if and only if `X` is uniformly discrete. -/
theorem isExpansiveFlow_trivialFlow_iff_isUniformlyDiscreteMetric
    (X : Type*) [MetricSpace X] :
    IsExpansiveFlow (trivialFlow X) ↔ IsUniformlyDiscreteMetric X := by
  refine ⟨fun hϕ ↦ ?_, fun ⟨δ, hδ_pos, hδ_ball⟩ ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := hϕ 1 zero_lt_one
    refine ⟨δ, hδ_pos, fun x ↦ Set.Subset.antisymm (fun y hy ↦ ?_) ?_⟩
    · rw [Metric.mem_ball, dist_comm] at hy
      obtain ⟨s, _, hs⟩ := hδ x y (fun _ ↦ 0) continuous_const rfl fun _ ↦ hy
      simp only [trivialFlow_apply] at hs
      exact Set.mem_singleton_iff.mpr hs.symm
    · rw [Set.singleton_subset_iff]
      exact Metric.mem_ball_self hδ_pos
  · refine ⟨δ, hδ_pos, fun x y _ _ _ hdist ↦ ?_⟩
    have hd0 := hdist 0
    simp only [trivialFlow_apply] at hd0
    have hy : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_comm]
      exact hd0
    rw [hδ_ball x, Set.mem_singleton_iff] at hy
    exact ⟨0, ⟨neg_nonpos.mpr hε.le, hε.le⟩, hy.symm⟩

/-- Concrete discrete non-uniformly-discrete subspace `{1 / (n + 1) | n : ℕ} ⊂ ℝ`. -/
def recipNatSubspace : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

/-- `recipNatSubspace` has the discrete topology. -/
theorem discreteTopology_recipNatSubspace : DiscreteTopology recipNatSubspace := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨x, hx⟩
  obtain ⟨n, rfl⟩ := hx
  rw [isOpen_induced_iff]
  let r : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  have hr_pos : 0 < r := by positivity
  refine ⟨Metric.ball (1 / ((n : ℝ) + 1)) r, Metric.isOpen_ball, ?_⟩
  ext ⟨z, hz⟩
  simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun hdist ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hz
    have hmn : m = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hstep1 : r ≤ 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
          dsimp [r]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
        have hsub_eq : 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) =
            ((n : ℝ) - (m : ℝ)) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]
          ring
        have hstep2 : 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) ≤
            1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
          rw [hsub_eq]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)] at hdist
        linarith
      · have hn1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (show n + 2 ≤ m + 1 by omega)
        have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hsub_eq : 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) =
            ((m : ℝ) - (n : ℝ)) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (m : ℝ) + 1 ≠ 0 by positivity]
          ring
        have hstep : r ≤ 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by
          rw [hsub_eq]
          dsimp [r]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 0 ≤ ((n : ℝ) + 1) * (((m : ℝ) - (n : ℝ) - 1) * ((n : ℝ) + 1)) :=
            mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))
          linarith
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub] at hdist
        linarith
    subst hmn
    rfl
  · have hz_eq : z = 1 / ((n : ℝ) + 1) := congrArg Subtype.val heq
    rw [hz_eq, dist_self]
    exact hr_pos

/-- `recipNatSubspace` is not uniformly discrete. -/
theorem not_isUniformlyDiscreteMetric_recipNatSubspace :
    ¬ IsUniformlyDiscreteMetric recipNatSubspace := by
  rintro ⟨δ, hδ_pos, hball⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let x : recipNatSubspace := ⟨1 / ((n : ℝ) + 1), n, rfl⟩
  let y : recipNatSubspace := ⟨1 / ((n + 1 : ℕ) + 1 : ℝ), n + 1, rfl⟩
  have hy_mem : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball]
    change dist (1 / ((n + 1 : ℕ) + 1 : ℝ)) (1 / ((n : ℝ) + 1)) < δ
    rw [Real.dist_eq, abs_of_neg]
    · have h1 : 1 / ((n : ℝ) + 1) - 1 / ((n + 1 : ℕ) + 1 : ℝ) < 1 / (n : ℝ) := by
        push_cast
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 0 < 1 / δ := div_pos zero_lt_one hδ_pos
          linarith
        rw [div_sub_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity)
          hn_pos]
        nlinarith
      have h2 : 1 / (n : ℝ) < δ := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 0 < 1 / δ := div_pos zero_lt_one hδ_pos
          linarith
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hδ_pos).mp hn
        linarith
      linarith
    · push_cast
      rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  rw [hball x, Set.mem_singleton_iff] at hy_mem
  have hval : (y : ℝ) = (x : ℝ) := congrArg Subtype.val hy_mem
  dsimp [x, y] at hval
  push_cast at hval
  rw [div_eq_div_iff (by positivity) (by positivity)] at hval
  linarith

/-- The trivial flow on `recipNatSubspace` is topological expansive. -/
theorem isTopologicalExpansiveFlow_trivialFlow_recipNatSubspace :
    IsTopologicalExpansiveFlow (trivialFlow recipNatSubspace) :=
  (isTopologicalExpansiveFlow_trivialFlow_iff_discreteTopology recipNatSubspace).mpr
    discreteTopology_recipNatSubspace

/-- The trivial flow on `recipNatSubspace` is not Bowen-Walters expansive. -/
theorem not_isExpansiveFlow_trivialFlow_recipNatSubspace :
    ¬ IsExpansiveFlow (trivialFlow recipNatSubspace) := by
  rw [isExpansiveFlow_trivialFlow_iff_isUniformlyDiscreteMetric]
  exact not_isUniformlyDiscreteMetric_recipNatSubspace

end TrivialFlow

/-! ### Example 1.5: translation flows on normed spaces -/

section TranslationFlow

/-- The translation flow `ϕ_t(x) = x + t • v` on a normed `ℝ`-vector space `X`. -/
def translationFlow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (v : X) : Flow ℝ X where
  toFun t x := x + t • v
  cont' := continuous_snd.add (continuous_fst.smul continuous_const)
  map_add' t s x := by
    rw [add_smul, add_comm (t • v) (s • v), ← add_assoc]
  map_zero' x := by
    rw [zero_smul, add_zero]

@[simp]
lemma translationFlow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : X) (t : ℝ) (x : X) :
    translationFlow v t x = x + t • v := rfl

/-- Example 1.5: for every nonzero vector `v` in a normed `ℝ`-space `X`, the
translation flow `ϕ_t(x) = x + t • v` is topological expansive. -/
theorem isTopologicalExpansiveFlow_translationFlow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : X} (hv : v ≠ 0) :
    IsTopologicalExpansiveFlow (translationFlow v) := by
  intro ε hε
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let δfun : X → ℝ := fun x ↦ (1 / 2) * ‖v‖ * ε * Real.exp (-‖x‖)
  have hδ_pos : ∀ x : X, 0 < δfun x := fun x ↦ by
    dsimp [δfun]
    positivity
  refine ⟨⟨⟨δfun, by fun_prop⟩, hδ_pos⟩, fun x y α _ hα0 hdist ↦ ?_⟩
  have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖x + t • v‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max 0 ((B + ‖x‖) / ‖v‖), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htB : (B + ‖x‖) / ‖v‖ ≤ t := le_trans (le_max_right _ _) ht
    have hmul : B + ‖x‖ ≤ t * ‖v‖ := (div_le_iff₀ hv_pos).mp htB
    have htri : ‖t • v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
      calc ‖t • v‖ = ‖(x + t • v) - x‖ := by congr 1; abel
        _ ≤ ‖x + t • v‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul_of_nonneg ht0] at htri
    linarith
  have hδ_tendsto : Tendsto (fun t : ℝ ↦ δfun (x + t • v)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-‖x + t • v‖)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hnorm_tendsto)
    have hmul := hexp.const_mul ((1 / 2) * ‖v‖ * ε)
    simpa [δfun] using hmul
  have hvec_tendsto : Tendsto (fun t : ℝ ↦ (α t - t) • v) atTop (𝓝 (x - y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_tendsto
      (fun t ↦ norm_nonneg _) (fun t ↦ ?_)
    have hdt := (hdist t).le
    simp only [translationFlow_apply, dist_eq_norm] at hdt
    have heq : (α t - t) • v - (x - y) = -((x + t • v) - (y + α t • v)) := by module
    rw [heq, norm_neg]
    exact hdt
  let L : Submodule ℝ X := Submodule.span ℝ ({v} : Set X)
  have hL_closed : IsClosed (L : Set X) := L.isClosed_of_finiteDimensional
  have hmem_L : x - y ∈ L :=
    hL_closed.mem_of_tendsto hvec_tendsto
      (Eventually.of_forall fun t ↦ Submodule.mem_span_singleton.mpr ⟨α t - t, rfl⟩)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_L
  have hy_eq : y = translationFlow v (-r) x := by
    simp only [translationFlow_apply, neg_smul]
    calc y = x - (x - y) := by abel
      _ = x - r • v := by rw [hr]
      _ = x + -(r • v) := sub_eq_add_neg x (r • v)
  have hd0 := hdist 0
  simp only [translationFlow_apply, hα0, zero_smul, add_zero, dist_eq_norm] at hd0
  have hexp0 : Real.exp (-‖x‖) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg x))
  have hδ0_lt : δfun x < ε * ‖v‖ := by
    dsimp [δfun]
    have hve : 0 < ‖v‖ * ε := mul_pos hv_pos hε
    nlinarith
  rw [← hr, norm_smul, Real.norm_eq_abs] at hd0
  have habs_lt : |-r| < ε := by
    rw [abs_neg]
    have hmul_lt : |r| * ‖v‖ < ε * ‖v‖ := lt_trans hd0 hδ0_lt
    exact (mul_lt_mul_iff_of_pos_right hv_pos).mp hmul_lt
  exact ⟨-r, abs_le.mp habs_lt.le, hy_eq.symm⟩

/-- Example 1.5: when `v` does not span `X` (in particular whenever `dim X ≥ 2`),
the translation flow `ϕ_t(x) = x + t • v` is not Bowen-Walters expansive. -/
theorem not_isExpansiveFlow_translationFlow_of_not_span
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : X) (hw : ∃ w : X, ∀ c : ℝ, c • v ≠ w) :
    ¬ IsExpansiveFlow (translationFlow v) := by
  intro hexp
  obtain ⟨δ, hδ_pos, hδ⟩ := hexp 1 zero_lt_one
  obtain ⟨w, hw_not⟩ := hw
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_not 0 (by rw [zero_smul, h0])
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let y : X := (δ / (2 * ‖w‖)) • w
  have hy_norm : ‖y‖ = δ / 2 := by
    dsimp [y]
    rw [norm_smul_of_nonneg (by positivity)]
    field_simp [hw_pos.ne']
  obtain ⟨s, _, hs_eq⟩ := hδ 0 y id continuous_id rfl (fun t ↦ by
    simp only [translationFlow_apply, id_eq, zero_add, dist_eq_norm]
    have heq : t • v - (y + t • v) = -y := by abel
    rw [heq, norm_neg, hy_norm]
    linarith)
  simp only [translationFlow_apply, zero_add] at hs_eq
  have hspan : (((2 * ‖w‖) / δ) * s) • v = w := by
    rw [mul_smul, hs_eq]
    dsimp [y]
    rw [← mul_smul]
    have hcoeff : ((2 * ‖w‖) / δ) * (δ / (2 * ‖w‖)) = 1 := by
      field_simp [hδ_pos.ne', hw_pos.ne']
    rw [hcoeff, one_smul]
  exact hw_not _ hspan

/-- On the 1-dimensional Banach space `X = ℝ` with `v = 1`, the translation flow `ϕ_t(x) = x + t`
is Bowen-Walters expansive (counterexample to the unqualified non-expansivity claim in
Example 1.5). -/
theorem isExpansiveFlow_translationFlow_real_one :
    IsExpansiveFlow (translationFlow (1 : ℝ)) := by
  intro ε hε
  refine ⟨ε, hε, fun x y α _ hα0 hdist ↦ ?_⟩
  have hd0 := hdist 0
  simp only [translationFlow_apply, hα0, zero_smul, add_zero, Real.dist_eq] at hd0
  refine ⟨y - x, abs_le.mp ?_, ?_⟩
  · rw [abs_sub_comm]
    exact hd0.le
  · simp [translationFlow_apply]

end TranslationFlow

/-! ### Example 1.6: linear-exponential flow on `ℝ²` -/

section LinearExpPlaneFlow

/-- The flow `ϕ_t(x, y) = (x + t, e^t y)` generated by `V(x, y) = (1, y)` on `ℝ²`. -/
noncomputable def linExpPlaneFlow : Flow ℝ (ℝ × ℝ) where
  toFun t p := (p.1 + t, Real.exp t * p.2)
  cont' := (continuous_snd.fst.add continuous_fst).prodMk
    ((Real.continuous_exp.comp continuous_fst).mul continuous_snd.snd)
  map_add' t s p := by
    ext <;> dsimp
    · ring
    · rw [Real.exp_add, mul_assoc]
  map_zero' p := by
    ext <;> simp

/-- The homeomorphism `h(x, y) = (x, e^x y)` of `ℝ²` conjugating `translationFlow (1, 0)` to
`linExpPlaneFlow`. -/
noncomputable def planeShearHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, Real.exp p.1 * p.2)
  invFun p := (p.1, Real.exp (-p.1) * p.2)
  left_inv p := by
    ext <;> dsimp
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  right_inv p := by
    ext <;> dsimp
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  continuous_toFun := continuous_fst.prodMk
    ((Real.continuous_exp.comp continuous_fst).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    ((Real.continuous_exp.comp continuous_fst.neg).mul continuous_snd)

/-- Example 1.6: `linExpPlaneFlow` is topologically conjugate to
`translationFlow (1, 0)`. -/
theorem isConjugateFlows_linExpPlaneFlow :
    IsConjugateFlows linExpPlaneFlow (translationFlow ((1 : ℝ), (0 : ℝ))) := by
  refine ⟨planeShearHomeo, fun t p ↦ ?_⟩
  ext <;> dsimp [linExpPlaneFlow, translationFlow, planeShearHomeo]
  · simp
  · simp only [mul_one, mul_zero, add_zero]
    rw [add_comm p.1 t, Real.exp_add, mul_assoc]

/-- Example 1.6: the flow `ϕ_t(x, y) = (x + t, e^t y)` on `ℝ²` is
topological expansive. -/
theorem isTopologicalExpansiveFlow_linExpPlaneFlow :
    IsTopologicalExpansiveFlow linExpPlaneFlow := by
  have hv : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  exact isTopologicalExpansiveFlow_of_isConjugateFlows
    (isTopologicalExpansiveFlow_translationFlow hv)
    isConjugateFlows_linExpPlaneFlow.symm

end LinearExpPlaneFlow

/-! ### Examples 1.1 & 1.4: radial flow on punctured plane
and sphere -/

section RadialAndSphereFlows

/-- Punctured horizontal plane `X = {(x, y, z) ∈ ℝ³ | z = 0, (x, y) ≠ (0, 0)}`. -/
def PuncturedPlane3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w 2 = 0 ∧ (w 0 ≠ 0 ∨ w 1 ≠ 0)}

/-- Twice-punctured unit sphere `Y = S² \ {(0, 0, ±1)}`. -/
def PuncturedSphere2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ‖p‖ = 1 ∧ (p 0 ≠ 0 ∨ p 1 ≠ 0)}

private lemma norm_sq_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma norm_pos_of_mem_puncturedPlane3 {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ PuncturedPlane3) : 0 < ‖w‖ := by
  have hsq : 0 < ‖w‖ ^ 2 := by
    rw [norm_sq_e3, hw.1]
    rcases hw.2 with hx | hy
    · have : 0 < (w 0) ^ 2 := sq_pos_of_ne_zero hx
      have : 0 ≤ (w 1) ^ 2 := sq_nonneg _
      linarith
    · have : 0 ≤ (w 0) ^ 2 := sq_nonneg _
      have : 0 < (w 1) ^ 2 := sq_pos_of_ne_zero hy
      linarith
  exact lt_of_le_of_ne (norm_nonneg w) (sq_pos_iff.mp hsq).symm

private lemma abs_z_lt_one_of_mem_puncturedSphere2 {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ PuncturedSphere2) : |p 2| < 1 := by
  have hsq := norm_sq_e3 p
  rw [hp.1, one_pow] at hsq
  have hxy : 0 < (p 0) ^ 2 + (p 1) ^ 2 := by
    rcases hp.2 with hx | hy
    · have : 0 < (p 0) ^ 2 := sq_pos_of_ne_zero hx
      have : 0 ≤ (p 1) ^ 2 := sq_nonneg _
      linarith
    · have : 0 ≤ (p 0) ^ 2 := sq_nonneg _
      have : 0 < (p 1) ^ 2 := sq_pos_of_ne_zero hy
      linarith
  have hz2 : (p 2) ^ 2 < 1 := by linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Construct a point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkE3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] lemma mkE3_zero (x y z : ℝ) : mkE3 x y z 0 = x := rfl
@[simp] lemma mkE3_one (x y z : ℝ) : mkE3 x y z 1 = y := rfl
@[simp] lemma mkE3_two (x y z : ℝ) : mkE3 x y z 2 = z := rfl

private lemma continuous_mkE3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ mkE3 (f a) (g a) (h a)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> assumption

/-- The radial flow `ϕ_t(w) = e^t w` on `PuncturedPlane3` (Example 1.1). -/
noncomputable def radialPlaneFlow : Flow ℝ PuncturedPlane3 where
  toFun t w := ⟨Real.exp t • w.1, by
    refine ⟨?_, ?_⟩
    · simp [w.2.1]
    · rcases w.2.2 with hx | hy
      · left; exact mul_ne_zero (Real.exp_ne_zero t) hx
      · right; exact mul_ne_zero (Real.exp_ne_zero t) hy⟩
  cont' := Continuous.subtype_mk
    ((Real.continuous_exp.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)) _
  map_add' t s w := by
    ext1
    dsimp
    rw [Real.exp_add, mul_smul]
  map_zero' w := by
    ext1
    simp

@[simp]
lemma radialPlaneFlow_apply_val (t : ℝ) (w : PuncturedPlane3) :
    (radialPlaneFlow t w).1 = Real.exp t • w.1 := rfl

/-- Stereographic projection `PuncturedPlane3 ≃ₜ PuncturedSphere2` from the north pole
`(0, 0, 1)`. -/
noncomputable def stereoHomeo : PuncturedPlane3 ≃ₜ PuncturedSphere2 where
  toFun w :=
    let r2 := (w.1 0) ^ 2 + (w.1 1) ^ 2
    ⟨mkE3 ((2 * w.1 0) / (r2 + 1)) ((2 * w.1 1) / (r2 + 1)) ((r2 - 1) / (r2 + 1)), by
      have hr2_nonneg : 0 ≤ r2 := by dsimp [r2]; positivity
      have hden : r2 + 1 ≠ 0 := by linarith
      refine ⟨?_, ?_⟩
      · let v := mkE3 ((2 * w.1 0) / (r2 + 1)) ((2 * w.1 1) / (r2 + 1)) ((r2 - 1) / (r2 + 1))
        have hsq := norm_sq_e3 v
        simp only [v, mkE3_zero, mkE3_one, mkE3_two] at hsq
        have h1 : ((2 * w.1 0) / (r2 + 1)) ^ 2 + ((2 * w.1 1) / (r2 + 1)) ^ 2 +
            ((r2 - 1) / (r2 + 1)) ^ 2 = 1 := by
          dsimp [r2] at hden ⊢
          field_simp [hden]
          ring
        rw [h1] at hsq
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
      · rcases w.2.2 with hx | hy
        · left
          simp only [mkE3_zero]
          exact div_ne_zero (mul_ne_zero two_ne_zero hx) hden
        · right
          simp only [mkE3_one]
          exact div_ne_zero (mul_ne_zero two_ne_zero hy) hden⟩
  invFun p :=
    ⟨mkE3 (p.1 0 / (1 - p.1 2)) (p.1 1 / (1 - p.1 2)) 0, by
      have hz := (abs_lt.mp (abs_z_lt_one_of_mem_puncturedSphere2 p.2)).2
      have hden : 1 - p.1 2 ≠ 0 := by linarith
      refine ⟨rfl, ?_⟩
      rcases p.2.2 with hx | hy
      · left
        simp only [mkE3_zero]
        exact div_ne_zero hx hden
      · right
        simp only [mkE3_one]
        exact div_ne_zero hy hden⟩
  left_inv w := by
    ext1
    ext i
    let r2 := (w.1 0) ^ 2 + (w.1 1) ^ 2
    have hr2_nonneg : 0 ≤ r2 := by dsimp [r2]; positivity
    have hden : r2 + 1 ≠ 0 := by linarith
    fin_cases i
    · dsimp [r2] at hden ⊢
      field_simp [hden]
      ring
    · dsimp [r2] at hden ⊢
      field_simp [hden]
      ring
    · exact w.2.1.symm
  right_inv p := by
    ext1
    ext i
    have hz := (abs_lt.mp (abs_z_lt_one_of_mem_puncturedSphere2 p.2)).2
    have hden : 1 - p.1 2 ≠ 0 := by linarith
    have hsq := norm_sq_e3 p.1
    rw [p.2.1, one_pow] at hsq
    have hp01 : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 := by linarith
    fin_cases i
    · dsimp
      field_simp [hden]
      rw [show (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 from hp01]
      ring
    · dsimp
      field_simp [hden]
      rw [show (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 from hp01]
      ring
    · dsimp
      field_simp [hden]
      rw [show (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 - (p.1 2) ^ 2 from hp01]
      ring
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous (fun w : PuncturedPlane3 ↦ w.1 i) := fun i ↦
      (continuous_apply i).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)
    refine Continuous.subtype_mk (continuous_mkE3 ?_ ?_ ?_) _
    · exact ((continuous_const.mul (hc 0)).div
        (((hc 0).pow 2 |>.add ((hc 1).pow 2)).add continuous_const) fun w ↦ by positivity)
    · exact ((continuous_const.mul (hc 1)).div
        (((hc 0).pow 2 |>.add ((hc 1).pow 2)).add continuous_const) fun w ↦ by positivity)
    · exact ((((hc 0).pow 2 |>.add ((hc 1).pow 2)).sub continuous_const).div
        (((hc 0).pow 2 |>.add ((hc 1).pow 2)).add continuous_const) fun w ↦ by positivity)
  continuous_invFun := by
    have hc : ∀ i : Fin 3, Continuous (fun p : PuncturedSphere2 ↦ p.1 i) := fun i ↦
      (continuous_apply i).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)
    refine Continuous.subtype_mk (continuous_mkE3 ?_ ?_ continuous_const) _
    · exact ((hc 0).div (continuous_const.sub (hc 2)) fun p ↦ by
        have hz := (abs_lt.mp (abs_z_lt_one_of_mem_puncturedSphere2 p.2)).2
        linarith)
    · exact ((hc 1).div (continuous_const.sub (hc 2)) fun p ↦ by
        have hz := (abs_lt.mp (abs_z_lt_one_of_mem_puncturedSphere2 p.2)).2
        linarith)

/-- The stereographically conjugated flow on `PuncturedSphere2` (Example 1.4). -/
noncomputable def puncturedSphereFlow : Flow ℝ PuncturedSphere2 where
  toFun t p := stereoHomeo (radialPlaneFlow t (stereoHomeo.symm p))
  cont' := stereoHomeo.continuous.comp
    (radialPlaneFlow.cont'.comp (Continuous.prodMk continuous_fst
      (stereoHomeo.symm.continuous.comp continuous_snd)))
  map_add' t s p := by
    change stereoHomeo (radialPlaneFlow (t + s) (stereoHomeo.symm p)) =
      stereoHomeo (radialPlaneFlow t (stereoHomeo.symm
        (stereoHomeo (radialPlaneFlow s (stereoHomeo.symm p)))))
    rw [Homeomorph.symm_apply_apply, radialPlaneFlow.map_add]
  map_zero' p := by
    change stereoHomeo (radialPlaneFlow 0 (stereoHomeo.symm p)) = p
    rw [radialPlaneFlow.map_zero_apply, Homeomorph.apply_symm_apply]

/-- Examples 1.1 & 1.4: `radialPlaneFlow` and
`puncturedSphereFlow` are topologically conjugate via `stereoHomeo`. -/
theorem isConjugateFlows_radialPlane_puncturedSphere :
    IsConjugateFlows radialPlaneFlow puncturedSphereFlow := by
  refine ⟨stereoHomeo.symm, fun t p ↦ ?_⟩
  change radialPlaneFlow t (stereoHomeo.symm p) =
    stereoHomeo.symm (stereoHomeo (radialPlaneFlow t (stereoHomeo.symm p)))
  rw [Homeomorph.symm_apply_apply]

/-- Example 1.1: the radial flow `ϕ_t(w) = e^t w` on `PuncturedPlane3` is
topological expansive. -/
theorem isTopologicalExpansiveFlow_radialPlaneFlow :
    IsTopologicalExpansiveFlow radialPlaneFlow := by
  intro ε hε
  let c : ℝ := min (1 / 2) (1 - Real.exp (-ε))
  have hc_pos : 0 < c :=
    lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)))
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_exp : c ≤ 1 - Real.exp (-ε) := min_le_right _ _
  let δfun : PuncturedPlane3 → ℝ := fun w ↦ c * ‖w.1‖ / (1 + ‖w.1‖)
  have hδ_pos : ∀ w : PuncturedPlane3, 0 < δfun w := fun w ↦ by
    have hw := norm_pos_of_mem_puncturedPlane3 w.2
    dsimp [δfun]
    positivity
  refine ⟨⟨⟨δfun, by
    dsimp [δfun]
    exact (continuous_const.mul (continuous_norm.comp continuous_subtype_val)).div
      (continuous_const.add (continuous_norm.comp continuous_subtype_val))
      fun w ↦ by linarith [norm_nonneg w.1]⟩, hδ_pos⟩, fun w w' α _ hα0 hdist ↦ ?_⟩
  have hw_pos : 0 < ‖w.1‖ := norm_pos_of_mem_puncturedPlane3 w.2
  have hw'_pos : 0 < ‖w'.1‖ := norm_pos_of_mem_puncturedPlane3 w'.2
  have hscaled : ∀ t : ℝ,
      ‖w.1 - Real.exp (α t - t) • w'.1‖ < c * ‖w.1‖ / (1 + Real.exp t * ‖w.1‖) := by
    intro t
    have hdt := hdist t
    change dist (Real.exp t • w.1) (Real.exp (α t) • w'.1) <
      c * ‖Real.exp t • w.1‖ / (1 + ‖Real.exp t • w.1‖) at hdt
    rw [dist_eq_norm, norm_smul_of_nonneg (Real.exp_nonneg t)] at hdt
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hfactor : Real.exp t • (w.1 - Real.exp (α t - t) • w'.1) =
        Real.exp t • w.1 - Real.exp (α t) • w'.1 := by
      rw [smul_sub, smul_smul, ← Real.exp_add, add_sub_cancel]
    have hnorm_fac : Real.exp t * ‖w.1 - Real.exp (α t - t) • w'.1‖ <
        Real.exp t * (c * ‖w.1‖ / (1 + Real.exp t * ‖w.1‖)) := by
      rw [← norm_smul_of_nonneg hexp_pos.le, hfactor]
      calc ‖Real.exp t • w.1 - Real.exp (α t) • w'.1‖
          < c * (Real.exp t * ‖w.1‖) / (1 + Real.exp t * ‖w.1‖) := hdt
        _ = Real.exp t * (c * ‖w.1‖ / (1 + Real.exp t * ‖w.1‖)) := by ring
    exact (mul_lt_mul_iff_of_pos_left hexp_pos).mp hnorm_fac
  have hrhs_tendsto : Tendsto (fun t : ℝ ↦ c * ‖w.1‖ / (1 + Real.exp t * ‖w.1‖)) atTop (𝓝 0) := by
    have hden_tendsto : Tendsto (fun t : ℝ ↦ 1 + Real.exp t * ‖w.1‖) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (Tendsto.atTop_mul_const hw_pos Real.tendsto_exp_atTop)
    exact tendsto_const_nhds.div_atTop hden_tendsto
  have hvec_tendsto : Tendsto (fun t : ℝ ↦ Real.exp (α t - t) • w'.1) atTop (𝓝 w.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
      (fun t ↦ norm_nonneg _) (fun t ↦ ?_)
    rw [norm_sub_rev]
    exact (hscaled t).le
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({w'.1} : Set _)
  have hL_closed : IsClosed (L : Set (EuclideanSpace ℝ (Fin 3))) := L.isClosed_of_finiteDimensional
  have hmem_L : w.1 ∈ L :=
    hL_closed.mem_of_tendsto hvec_tendsto
      (Eventually.of_forall fun t ↦ Submodule.mem_span_singleton.mpr ⟨Real.exp (α t - t), rfl⟩)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem_L
  have h0 := hscaled 0
  rw [hα0, sub_zero, Real.exp_zero, one_smul, ← hr] at h0
  have hrhs0_lt : c * ‖r • w'.1‖ / (1 + 1 * ‖r • w'.1‖) < c * ‖r • w'.1‖ := by
    have hnum_pos : 0 < c * ‖r • w'.1‖ := by
      have : 0 < ‖r • w'.1‖ := hr ▸ hw_pos
      positivity
    rw [div_lt_iff₀ (by positivity)]
    have hexp0 : 0 < 1 * ‖r • w'.1‖ := by
      have : 0 < ‖r • w'.1‖ := hr ▸ hw_pos
      positivity
    nlinarith
  have hdiff0 : ‖r • w'.1 - w'.1‖ < c * ‖r • w'.1‖ := lt_trans h0 hrhs0_lt
  have hsub_smul : r • w'.1 - w'.1 = (r - 1) • w'.1 := by rw [sub_smul, one_smul]
  rw [hsub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc] at hdiff0
  have habs_r : |r - 1| < c * |r| := (mul_lt_mul_iff_of_pos_right hw'_pos).mp hdiff0
  have hr_pos : 0 < r := by
    by_contra hle
    push Not at hle
    have habs_neg : |r| = -r := abs_of_nonpos hle
    have habs_r1 : |r - 1| = -(r - 1) := abs_of_nonpos (by linarith)
    rw [habs_neg, habs_r1] at habs_r
    nlinarith
  have habs_r_eq : |r| = r := abs_of_pos hr_pos
  rw [habs_r_eq] at habs_r
  have h1_sub_inv : 1 - r⁻¹ < c := by
    have hlt1 : r - 1 < c * r := lt_of_le_of_lt (le_abs_self _) habs_r
    have hdiv := (div_lt_div_iff_of_pos_right hr_pos).mpr hlt1
    have h1 : (r - 1) / r = 1 - r⁻¹ := by field_simp [hr_pos.ne']
    have h2 : (c * r) / r = c := by field_simp [hr_pos.ne']
    linarith
  have hinv_sub_1 : r⁻¹ - 1 < c / (1 - c) := by
    have hlt2 : 1 - r < c * r := by linarith [neg_le_abs (r - 1)]
    have hr_gt : 1 - c < r := by nlinarith
    have h1mc_pos : 0 < 1 - c := by linarith
    have hdiv : (1 - r) / r < c := by
      rw [div_lt_iff₀ hr_pos]
      linarith
    have heq : (1 - r) / r = r⁻¹ - 1 := by field_simp [hr_pos.ne']
    rw [heq] at hdiv
    have hbound : c ≤ c / (1 - c) := by
      rw [le_div_iff₀ h1mc_pos]
      nlinarith
    linarith
  have hc_div_exp : c / (1 - c) ≤ Real.exp ε - 1 := by
    have h1mc_pos : 0 < 1 - c := by linarith
    rw [div_le_iff₀ h1mc_pos]
    have hexp_mul : Real.exp (-ε) * Real.exp ε = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
    nlinarith
  let s : ℝ := Real.log r⁻¹
  have hs_exp : Real.exp s = r⁻¹ := Real.exp_log (inv_pos.mpr hr_pos)
  have hs_lo : -ε ≤ s := by
    rw [← Real.exp_le_exp, hs_exp]
    linarith
  have hs_hi : s ≤ ε := by
    rw [← Real.exp_le_exp, hs_exp]
    linarith
  refine ⟨s, ⟨hs_lo, hs_hi⟩, ?_⟩
  ext1
  dsimp [radialPlaneFlow]
  rw [hs_exp, ← hr, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]

/-- Example 1.4: the stereographic conjugate `puncturedSphereFlow` on
`PuncturedSphere2` is topological expansive by Theorem 1. -/
theorem isTopologicalExpansiveFlow_puncturedSphereFlow :
    IsTopologicalExpansiveFlow puncturedSphereFlow :=
  isTopologicalExpansiveFlow_of_isConjugateFlows
    isTopologicalExpansiveFlow_radialPlaneFlow
    isConjugateFlows_radialPlane_puncturedSphere

/-- Counterexample for Example 1.1: `radialPlaneFlow` is not Bowen-Walters
expansive near the origin `(0, 0, 0)`. -/
theorem not_isExpansiveFlow_radialPlaneFlow :
    ¬ IsExpansiveFlow radialPlaneFlow := by
  intro hexp
  obtain ⟨δ, hδ_pos, hδ⟩ := hexp 1 zero_lt_one
  let B : ℝ := Real.exp 2 + 2
  have hB_pos : 0 < B := by positivity
  let w0 : EuclideanSpace ℝ (Fin 3) := mkE3 (δ / (2 * B)) 0 0
  have hw0_mem : w0 ∈ PuncturedPlane3 := ⟨rfl, Or.inl (by dsimp [w0]; positivity)⟩
  let w : PuncturedPlane3 := ⟨w0, hw0_mem⟩
  let w' : PuncturedPlane3 := radialPlaneFlow 2 w
  have hw_norm : ‖w.1‖ = δ / (2 * B) := by
    have hsq := norm_sq_e3 w0
    simp only [w0, mkE3_zero, mkE3_one, mkE3_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hsq
    have hpos : 0 < δ / (2 * B) := by positivity
    nlinarith [norm_nonneg w0]
  let α : ℝ → ℝ := fun t ↦ t - 2 * max 0 (min 1 t)
  have hexp1_le2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  obtain ⟨s, hs, hs_eq⟩ := hδ w w' α (by fun_prop) (by simp [α]) (fun t ↦ by
    change dist (Real.exp t • w.1) (Real.exp (α t) • (Real.exp 2 • w.1)) < δ
    rw [smul_smul, ← Real.exp_add, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hw_norm]
    have habs : |Real.exp t - Real.exp (α t + 2)| < 2 * B := by
      rcases le_or_gt t 0 with ht0 | ht0
      · have hαt : α t = t := by
          dsimp [α]
          rw [min_eq_right (by linarith), max_eq_left ht0, mul_zero, sub_zero]
        rw [hαt, abs_of_neg (by linarith [Real.exp_lt_exp.mpr (by linarith : t < t + 2)])]
        have het1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
        have het2 : Real.exp (t + 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        dsimp [B]
        linarith [Real.exp_pos t, Real.exp_nonneg 2]
      · rcases le_or_gt t 1 with ht1 | ht1
        · have hαt : α t = -t := by
            dsimp [α]
            rw [min_eq_right ht1, max_eq_right ht0.le]
            ring
          rw [hαt]
          have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
          have h2 : Real.exp (-t + 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
          have htri := abs_sub (Real.exp t) (Real.exp (-t + 2))
          rw [abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos (-t + 2))] at htri
          dsimp [B]
          linarith
        · have hαt : α t = t - 2 := by
            dsimp [α]
            rw [min_eq_left ht1.le, max_eq_right zero_le_one]
            ring
          rw [hαt, sub_add_cancel, sub_self, abs_zero]
          positivity
    have hmul_lt : |Real.exp t - Real.exp (α t + 2)| * (δ / (2 * B)) <
        (2 * B) * (δ / (2 * B)) :=
      (mul_lt_mul_iff_of_pos_right (by positivity)).mpr habs
    have hsimp : (2 * B) * (δ / (2 * B)) = δ := by field_simp [hB_pos.ne']
    linarith)
  have hcoord0 : (w'.1) 0 = (radialPlaneFlow s w).1 0 :=
    congrArg (fun u : PuncturedPlane3 ↦ u.1 0) hs_eq.symm
  dsimp [w', w, w0, radialPlaneFlow] at hcoord0
  have hmul_eq : Real.exp 2 * (δ / (2 * B)) = Real.exp s * (δ / (2 * B)) := hcoord0
  have hexp_eq : Real.exp 2 = Real.exp s :=
    (mul_left_inj' (by positivity : δ / (2 * B) ≠ 0)).mp hmul_eq
  have hs2 : (2 : ℝ) = s := Real.exp_injective hexp_eq
  linarith [hs.2]

private lemma dist_stereoHomeo_south_le (w : PuncturedPlane3) :
    dist (stereoHomeo w).1 (mkE3 0 0 (-1)) ≤ 2 * ‖w.1‖ := by
  let r2 := (w.1 0) ^ 2 + (w.1 1) ^ 2
  have hr2_eq : r2 = ‖w.1‖ ^ 2 := by
    have hsq := norm_sq_e3 w.1
    rw [w.2.1] at hsq
    dsimp [r2]
    linarith
  have hr2_nonneg : 0 ≤ r2 := by dsimp [r2]; positivity
  have hden : r2 + 1 ≠ 0 := by linarith
  have hdist_sq : dist (stereoHomeo w).1 (mkE3 0 0 (-1)) ^ 2 ≤ (2 * ‖w.1‖) ^ 2 := by
    rw [dist_eq_norm, norm_sq_e3]
    dsimp [stereoHomeo]
    simp only [sub_zero, sub_neg_eq_add]
    have hid : ((2 * w.1 0) / (r2 + 1)) ^ 2 + ((2 * w.1 1) / (r2 + 1)) ^ 2 +
        ((r2 - 1) / (r2 + 1) + 1) ^ 2 = (4 * r2) / (r2 + 1) := by
      dsimp [r2] at hden ⊢
      field_simp [hden]
      ring
    rw [hid, hr2_eq]
    rw [div_le_iff₀ (by positivity)]
    have hw_sq_nonneg : 0 ≤ ‖w.1‖ ^ 2 := sq_nonneg _
    nlinarith
  have hnonneg1 : 0 ≤ dist (stereoHomeo w).1 (mkE3 0 0 (-1)) := dist_nonneg
  have hnonneg2 : 0 ≤ 2 * ‖w.1‖ := by positivity
  nlinarith

/-- Example 1.4: `puncturedSphereFlow` is not Bowen-Walters expansive. -/
theorem not_isExpansiveFlow_puncturedSphereFlow :
    ¬ IsExpansiveFlow puncturedSphereFlow := by
  intro hexp
  obtain ⟨δ, hδ_pos, hδ⟩ := hexp 1 zero_lt_one
  let B : ℝ := Real.exp 2 + 2
  have hB_pos : 0 < B := by positivity
  let w0 : EuclideanSpace ℝ (Fin 3) := mkE3 (δ / (4 * B)) 0 0
  have hw0_mem : w0 ∈ PuncturedPlane3 := ⟨rfl, Or.inl (by dsimp [w0]; positivity)⟩
  let w : PuncturedPlane3 := ⟨w0, hw0_mem⟩
  let w' : PuncturedPlane3 := radialPlaneFlow 2 w
  let p : PuncturedSphere2 := stereoHomeo w
  let p' : PuncturedSphere2 := stereoHomeo w'
  have hw_norm : ‖w.1‖ = δ / (4 * B) := by
    have hsq := norm_sq_e3 w0
    simp only [w0, mkE3_zero, mkE3_one, mkE3_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hsq
    have hpos : 0 < δ / (4 * B) := by positivity
    nlinarith [norm_nonneg w0]
  let α : ℝ → ℝ := fun t ↦ t - 2 * max 0 (min 1 t)
  have hexp1_le2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  obtain ⟨s, hs, hs_eq⟩ := hδ p p' α (by fun_prop) (by simp [α]) (fun t ↦ by
    have hp1 : puncturedSphereFlow t p = stereoHomeo (radialPlaneFlow t w) := by
      change stereoHomeo (radialPlaneFlow t (stereoHomeo.symm (stereoHomeo w))) = _
      rw [Homeomorph.symm_apply_apply]
    have hp2 : puncturedSphereFlow (α t) p' = stereoHomeo (radialPlaneFlow (α t) w') := by
      change stereoHomeo (radialPlaneFlow (α t) (stereoHomeo.symm (stereoHomeo w'))) = _
      rw [Homeomorph.symm_apply_apply]
    rw [hp1, hp2]
    rcases le_or_gt t 1 with ht1 | ht1
    · have htri :
          dist (stereoHomeo (radialPlaneFlow t w)) (stereoHomeo (radialPlaneFlow (α t) w')) ≤
          dist (stereoHomeo (radialPlaneFlow t w)).1 (mkE3 0 0 (-1)) +
          dist (stereoHomeo (radialPlaneFlow (α t) w')).1 (mkE3 0 0 (-1)) := by
        calc dist (stereoHomeo (radialPlaneFlow t w)) (stereoHomeo (radialPlaneFlow (α t) w'))
            = dist (stereoHomeo (radialPlaneFlow t w)).1
                (stereoHomeo (radialPlaneFlow (α t) w')).1 := rfl
          _ ≤ dist (stereoHomeo (radialPlaneFlow t w)).1 (mkE3 0 0 (-1)) +
              dist (mkE3 0 0 (-1)) (stereoHomeo (radialPlaneFlow (α t) w')).1 := dist_triangle _ _ _
          _ = dist (stereoHomeo (radialPlaneFlow t w)).1 (mkE3 0 0 (-1)) +
              dist (stereoHomeo (radialPlaneFlow (α t) w')).1 (mkE3 0 0 (-1)) := by
                rw [dist_comm (mkE3 0 0 (-1))]
      have h1 := dist_stereoHomeo_south_le (radialPlaneFlow t w)
      have h2 := dist_stereoHomeo_south_le (radialPlaneFlow (α t) w')
      rw [radialPlaneFlow_apply_val, norm_smul_of_nonneg (Real.exp_nonneg t), hw_norm] at h1
      have h2_rw : ‖(radialPlaneFlow (α t) w').1‖ = Real.exp (α t + 2) * (δ / (4 * B)) := by
        dsimp [w', radialPlaneFlow]
        rw [smul_smul, ← Real.exp_add, norm_smul_of_nonneg (Real.exp_nonneg _), hw_norm]
      rw [h2_rw] at h2
      have hboth : Real.exp t < B ∧ Real.exp (α t + 2) < B := by
        rcases le_or_gt t 0 with ht0 | ht0
        · have hαt : α t = t := by
            dsimp [α]
            rw [min_eq_right (by linarith), max_eq_left ht0, mul_zero, sub_zero]
          rw [hαt]
          have het1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
          have het2 : Real.exp (t + 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
          dsimp [B]
          exact ⟨by linarith [Real.exp_nonneg 2], by linarith⟩
        · have hαt : α t = -t := by
            dsimp [α]
            rw [min_eq_right ht1, max_eq_right ht0.le]
            ring
          rw [hαt]
          have het1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
          have het2 : Real.exp (-t + 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
          dsimp [B]
          exact ⟨by linarith, by linarith⟩
      have hbound1 : 2 * (Real.exp t * (δ / (4 * B))) < δ / 2 := by
        have hlt : 2 * (Real.exp t * (δ / (4 * B))) < 2 * (B * (δ / (4 * B))) := by
          gcongr
          exact hboth.1
        have hsimp : 2 * (B * (δ / (4 * B))) = δ / 2 := by
          field_simp [hB_pos.ne']
          norm_num
        linarith
      have hbound2 : 2 * (Real.exp (α t + 2) * (δ / (4 * B))) < δ / 2 := by
        have hlt : 2 * (Real.exp (α t + 2) * (δ / (4 * B))) < 2 * (B * (δ / (4 * B))) := by
          gcongr
          exact hboth.2
        have hsimp : 2 * (B * (δ / (4 * B))) = δ / 2 := by
          field_simp [hB_pos.ne']
          norm_num
        linarith
      linarith
    · have hαt : α t = t - 2 := by
        dsimp [α]
        rw [min_eq_left ht1.le, max_eq_right zero_le_one]
        ring
      have heq_flow : radialPlaneFlow (α t) w' = radialPlaneFlow t w := by
        dsimp [w']
        rw [hαt, ← radialPlaneFlow.map_add, sub_add_cancel]
      rw [heq_flow, dist_self]
      exact hδ_pos)
  have hs_rw : stereoHomeo (radialPlaneFlow s w) = stereoHomeo w' := by
    have h1 : stereoHomeo (radialPlaneFlow s (stereoHomeo.symm p)) = p' := hs_eq
    dsimp [p, p'] at h1
    rwa [Homeomorph.symm_apply_apply] at h1
  have hw'_eq : radialPlaneFlow s w = w' := stereoHomeo.injective hs_rw
  have hcoord0 : (w'.1) 0 = (radialPlaneFlow s w).1 0 :=
    congrArg (fun u : PuncturedPlane3 ↦ u.1 0) hw'_eq.symm
  dsimp [w', w, w0, radialPlaneFlow] at hcoord0
  have hmul_eq : Real.exp 2 * (δ / (4 * B)) = Real.exp s * (δ / (4 * B)) := hcoord0
  have hexp_eq : Real.exp 2 = Real.exp s :=
    (mul_left_inj' (by positivity : δ / (4 * B) ≠ 0)).mp hmul_eq
  have hs2 : (2 : ℝ) = s := Real.exp_injective hexp_eq
  linarith [hs.2]

end RadialAndSphereFlows

end Papers.arxiv_2510_13224
