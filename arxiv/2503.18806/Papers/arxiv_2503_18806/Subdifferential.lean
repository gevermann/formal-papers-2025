module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Zichen Wang, Yifan Bai, Yunxi
   Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen, "Formalization of Algorithms for Optimization with
   Block Structures", arXiv:2503.18806, https://arxiv.org/abs/2503.18806. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Subdifferential Structure of General Functions

This module formalizes Section 2 of *Formalization of Algorithms for Optimization with Block
Structures* (`arXiv:2503.18806`), establishing the Fréchet and limiting (Mordukhovich)
subdifferentials, active domains, critical points, subdifferential graphs, and proximal operator
connections on real inner product spaces and complete real Hilbert spaces under standard Lean
axioms.

## Main Definitions

- `Papers.arxiv_2503_18806.differentialFun`: normalized first-order difference quotient.
- `Papers.arxiv_2503_18806.frechetSubdiff`: Fréchet subdifferential via `Filter.liminf`.
- `Papers.arxiv_2503_18806.limitingSubdiff`: limiting subdifferential via `f`-attentive
  sequences.
- `Papers.arxiv_2503_18806.activeDomain`, `Papers.arxiv_2503_18806.frechetSubdiffValueGraph`,
  `Papers.arxiv_2503_18806.limitingSubdiffGraph`,
  `Papers.arxiv_2503_18806.criticalPoint`.
- `Papers.arxiv_2503_18806.proxSet`: proximal set reusing `TauCeti.moreauYosidaResolvent`.

## Main Results

- `mem_frechetSubdiff_iff`: neighborhood `ε`-`δ` characterization of `frechetSubdiff`.
- `graph_limitingSubdiff_is_f_closed`, `mem_limitingSubdiff_iff_mem_closure_graph`,
  `isClosed_limitingSubdiff`: `f`-attentive closedness and graph-closure characterization.
- `zero_mem_frechetSubdiff_of_isLocalMin`, `isLocalMin_mem_criticalPoint`: Fermat optimality
  rules.
- `hasGradientAt_iff_mem_frechetSubdiff`, `frechetSubdiff_eq_singleton_of_hasGradientAt`,
  `limitingSubdiff_eq_singleton_of_contDiffAt`: smooth subdifferential characterizations.
- `mem_frechetSubdiff_add_iff`, `mem_limitingSubdiff_add_iff`: smooth-perturbation sum rules.
- `sub_mem_frechetSubdiff_of_mem_proxSet`,
  `mem_proxSet_iff_sub_mem_frechetSubdiff_of_convex`,
  `mem_proxSet_iff_sub_mem_limitingSubdiff_of_convex`: proximal subgradient connections.
-/

public section

namespace Papers.arxiv_2503_18806

open Filter Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / (k + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hbc ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hbc (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 : dist (a k) (b k) < ε / 2 := by
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    refine (hab k).trans_le (le_trans ?_ hK₁.le)
    gcongr
  have h2 : dist (b k) c < ε / 2 := hK₂ k ((le_max_right _ _).trans hk)
  calc dist (a k) c ≤ dist (a k) (b k) + dist (b k) c := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### Part A: Proximal Set and General Real Inner Product Spaces -/

section Prox

variable {E : Type*} [NormedAddCommGroup E]

/-- The proximal operator set `proxSet f x = argmin_u (f u + ‖u - x‖^2 / 2)`, realized on
`TauCeti.moreauYosidaResolvent`. -/
noncomputable def proxSet (f : E → ℝ) (x : E) : Set E :=
  TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) 1 x

/-- Definitional unfolding of `proxSet`. -/
theorem proxSet_def (f : E → ℝ) (x : E) :
    proxSet f x = TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) 1 x := by
  rfl

/-- Variational optimality characterization of `proxSet`. -/
@[simp]
theorem mem_proxSet_iff {f : E → ℝ} {x u : E} :
    u ∈ proxSet f x ↔ ∀ y, f u + ‖u - x‖ ^ 2 / 2 ≤ f y + ‖y - x‖ ^ 2 / 2 := by
  rw [proxSet_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div one_pos, NNReal.coe_one, mul_one,
    dist_eq_norm, norm_sub_rev, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- `IsMinOn` characterization of `proxSet`. -/
theorem mem_proxSet_iff_isMinOn {f : E → ℝ} {x u : E} :
    u ∈ proxSet f x ↔ IsMinOn (fun y ↦ f y + ‖y - x‖ ^ 2 / 2) Set.univ u := by
  rw [mem_proxSet_iff, isMinOn_iff]
  exact ⟨fun h y _ ↦ h y, fun h y ↦ h y (Set.mem_univ y)⟩

/-- Scaling equivalence linking `proxSet (c • f)` to `TauCeti.moreauYosidaResolvent` with
parameter `Real.toNNReal c`. -/
theorem mem_proxSet_smul_iff {c : ℝ} (hc : 0 < c) {f : E → ℝ} {x u : E} :
    u ∈ proxSet (c • f) x ↔
      u ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) (Real.toNNReal c) x := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal c := Real.toNNReal_pos.2 hc
  have hτ_coe : ((Real.toNNReal c : ℝ≥0) : ℝ) = c := Real.coe_toNNReal c hc.le
  rw [mem_proxSet_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, hτ_coe, dist_eq_norm,
    norm_sub_rev x u, norm_sub_rev x, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun y ↦ ?_
  have hL : c * (f u + ‖u - x‖ ^ 2 / (2 * c)) = c * f u + ‖u - x‖ ^ 2 / 2 := by
    field_simp [hc.ne']
  have hR : c * (f y + ‖y - x‖ ^ 2 / (2 * c)) = c * f y + ‖y - x‖ ^ 2 / 2 := by
    field_simp [hc.ne']
  constructor
  · intro h
    have hmul : c * (f u + ‖u - x‖ ^ 2 / (2 * c)) ≤ c * (f y + ‖y - x‖ ^ 2 / (2 * c)) := by
      linarith
    exact (mul_le_mul_iff_of_pos_left hc).1 hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hc.le
    linarith

end Prox

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized first-order difference quotient
`y ↦ ((f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ : EReal)` used in the `liminf` definition of the
Fréchet subdifferential. -/
noncomputable def differentialFun (x : E) (f : E → ℝ) (u y : E) : EReal :=
  (((f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)

/-- Definitional unfolding of `differentialFun`. -/
theorem differentialFun_def (x : E) (f : E → ℝ) (u : E) :
    differentialFun x f u =
      fun y ↦ (((f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal) := by
  rfl

/-- Evaluation formula for `differentialFun`. -/
@[simp]
theorem differentialFun_apply (x : E) (f : E → ℝ) (u y : E) :
    differentialFun x f u y = (((f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal) := by
  rfl

/-- The Fréchet (regular) subdifferential of `f : E → ℝ` at `x : E`. -/
noncomputable def frechetSubdiff (f : E → ℝ) (x : E) : Set E :=
  {v : E | (0 : EReal) ≤ Filter.liminf (differentialFun x f v) (𝓝[≠] x)}

/-- Definitional unfolding of `frechetSubdiff`. -/
theorem frechetSubdiff_def (f : E → ℝ) (x : E) :
    frechetSubdiff f x =
      {v : E | (0 : EReal) ≤ Filter.liminf (differentialFun x f v) (𝓝[≠] x)} := by
  rfl

/-- `liminf` membership characterization of `frechetSubdiff`. -/
@[simp]
theorem mem_frechetSubdiff_iff_liminf {f : E → ℝ} {x v : E} :
    v ∈ frechetSubdiff f x ↔
      (0 : EReal) ≤ Filter.liminf (differentialFun x f v) (𝓝[≠] x) :=
  Iff.rfl

/-- The limiting (Mordukhovich) subdifferential of `f : E → ℝ` at `x : E`, defined as the set of
limits of Fréchet subgradients along `f`-attentive sequences. -/
def limitingSubdiff (f : E → ℝ) (x : E) : Set E :=
  {v₀ : E | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
    ∃ v : ℕ → E, (∀ n, v n ∈ frechetSubdiff f (u n)) ∧ Tendsto v atTop (𝓝 v₀)}

/-- Definitional unfolding of `limitingSubdiff`. -/
theorem limitingSubdiff_def (f : E → ℝ) (x : E) :
    limitingSubdiff f x =
      {v₀ : E | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
        ∃ v : ℕ → E, (∀ n, v n ∈ frechetSubdiff f (u n)) ∧ Tendsto v atTop (𝓝 v₀)} := by
  rfl

/-- Membership characterization of `limitingSubdiff`. -/
@[simp]
theorem mem_limitingSubdiff_iff {f : E → ℝ} {x v₀ : E} :
    v₀ ∈ limitingSubdiff f x ↔
      ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
        ∃ v : ℕ → E, (∀ n, v n ∈ frechetSubdiff f (u n)) ∧ Tendsto v atTop (𝓝 v₀) :=
  Iff.rfl

/-- The active domain of `f : E → ℝ`, consisting of points with nonempty limiting
subdifferential. -/
def activeDomain (f : E → ℝ) : Set E :=
  {x | (limitingSubdiff f x).Nonempty}

/-- Definitional unfolding of `activeDomain`. -/
theorem activeDomain_def (f : E → ℝ) :
    activeDomain f = {x | (limitingSubdiff f x).Nonempty} := by
  rfl

/-- Membership characterization of `activeDomain`. -/
@[simp]
theorem mem_activeDomain_iff {f : E → ℝ} {x : E} :
    x ∈ activeDomain f ↔ (limitingSubdiff f x).Nonempty :=
  Iff.rfl

/-- Set-inequality characterization of `activeDomain`. -/
theorem activeDomain_eq_ne_empty (f : E → ℝ) :
    activeDomain f = {x | limitingSubdiff f x ≠ ∅} := by
  ext x
  simp [Set.nonempty_iff_ne_empty]

/-- The `f`-value graph of the Fréchet subdifferential of `f`. -/
def frechetSubdiffValueGraph (f : E → ℝ) : Set (E × ℝ × E) :=
  {p | p.2.1 = f p.1 ∧ p.2.2 ∈ frechetSubdiff f p.1}

/-- Definitional unfolding of `frechetSubdiffValueGraph`. -/
theorem frechetSubdiffValueGraph_def (f : E → ℝ) :
    frechetSubdiffValueGraph f = {p | p.2.1 = f p.1 ∧ p.2.2 ∈ frechetSubdiff f p.1} := by
  rfl

/-- Membership characterization of `frechetSubdiffValueGraph`. -/
@[simp]
theorem mem_frechetSubdiffValueGraph_iff {f : E → ℝ} {p : E × ℝ × E} :
    p ∈ frechetSubdiffValueGraph f ↔ p.2.1 = f p.1 ∧ p.2.2 ∈ frechetSubdiff f p.1 :=
  Iff.rfl

/-- The graph of the limiting subdifferential of `f`. -/
def limitingSubdiffGraph (f : E → ℝ) : Set (E × E) :=
  {p | p.2 ∈ limitingSubdiff f p.1}

/-- Definitional unfolding of `limitingSubdiffGraph`. -/
theorem limitingSubdiffGraph_def (f : E → ℝ) :
    limitingSubdiffGraph f = {p | p.2 ∈ limitingSubdiff f p.1} := by
  rfl

/-- Membership characterization of `limitingSubdiffGraph`. -/
@[simp]
theorem mem_limitingSubdiffGraph_iff {f : E → ℝ} {p : E × E} :
    p ∈ limitingSubdiffGraph f ↔ p.2 ∈ limitingSubdiff f p.1 :=
  Iff.rfl

/-- The set of critical points of `f : E → ℝ`, where `0 ∈ limitingSubdiff f x`. -/
def criticalPoint (f : E → ℝ) : Set E :=
  {x | (0 : E) ∈ limitingSubdiff f x}

/-- Definitional unfolding of `criticalPoint`. -/
theorem criticalPoint_def (f : E → ℝ) :
    criticalPoint f = {x | (0 : E) ∈ limitingSubdiff f x} := by
  rfl

/-- Membership characterization of `criticalPoint`. -/
@[simp]
theorem mem_criticalPoint_iff {f : E → ℝ} {x : E} :
    x ∈ criticalPoint f ↔ (0 : E) ∈ limitingSubdiff f x :=
  Iff.rfl

/-- Neighborhood `ε`-`δ` characterization of the Fréchet subdifferential. -/
theorem mem_frechetSubdiff_iff {f : E → ℝ} {x u : E} :
    u ∈ frechetSubdiff f x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y - f x - ⟪u, y - x⟫_ℝ ≥ -ε * ‖y - x‖ := by
  rw [mem_frechetSubdiff_iff_liminf, Filter.le_liminf_iff]
  constructor
  · intro h ε hε
    have hlt : ((-ε : ℝ) : EReal) < (0 : EReal) := EReal.coe_lt_coe_iff.2 (neg_lt_zero.2 hε)
    have hev := eventually_nhdsWithin_iff.1 (h ((-ε : ℝ) : EReal) hlt)
    refine hev.mono fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx
      simp
    · have hyn : (0 : ℝ) < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hquot : (-ε : ℝ) < (f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ :=
        EReal.coe_lt_coe_iff.1 (by simpa only [differentialFun_apply] using hy hyx)
      have hmul : -ε * ‖y - x‖ < f y - f x - ⟪u, y - x⟫_ℝ := (lt_div_iff₀ hyn).1 hquot
      exact hmul.le
  · intro h b hb
    induction b with
    | bot =>
      exact Eventually.of_forall fun y ↦ EReal.bot_lt_coe _
    | top =>
      exact False.elim (not_lt_of_ge le_top hb)
    | coe r =>
      have hr : r < 0 := EReal.coe_lt_coe_iff.1 hb
      have hε : 0 < (-r) / 2 := half_pos (neg_pos.2 hr)
      have hev : ∀ᶠ y in 𝓝[≠] x, f y - f x - ⟪u, y - x⟫_ℝ ≥ -((-r) / 2) * ‖y - x‖ :=
        (h ((-r) / 2) hε).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev, eventually_mem_nhdsWithin] with y hy hyne
      have hyn : (0 : ℝ) < ‖y - x‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hyne))
      have hdiv : -((-r) / 2) ≤ (f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ :=
        (le_div_iff₀ hyn).2 hy
      have hr_lt : r < (f y - f x - ⟪u, y - x⟫_ℝ) / ‖y - x‖ := by linarith
      simpa [differentialFun_apply, EReal.coe_lt_coe_iff] using hr_lt

/-- Bridge between `frechetSubdiff` and `VariationalAnalysis.frechetSubdiff` via `innerSL ℝ`,
valid on any real inner product space without completeness. -/
theorem mem_frechetSubdiff_iff_variationalAnalysis {f : E → ℝ} {x u : E} :
    u ∈ frechetSubdiff f x ↔
      innerSL ℝ u ∈ VariationalAnalysis.frechetSubdiff (fun y ↦ (f y : EReal)) x := by
  rw [mem_frechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun y ↦ ?_)
  simp only [innerSL_apply_apply]
  constructor <;> intro h <;> linarith

/-- Every Fréchet subgradient belongs to the limiting subdifferential. -/
theorem frechetSubdiff_subset_limitingSubdiff (f : E → ℝ) (x : E) :
    frechetSubdiff f x ⊆ limitingSubdiff f x :=
  fun v hv ↦ ⟨fun _ ↦ x, tendsto_const_nhds, tendsto_const_nhds,
    fun _ ↦ v, fun _ ↦ hv, tendsto_const_nhds⟩

/-- Sequential `f`-attentive closedness of the limiting subdifferential graph. -/
theorem graph_limitingSubdiff_is_f_closed {f : E → ℝ} {xn un : ℕ → E} {x u : E}
    (hx : ∀ n, (xn n, un n) ∈ limitingSubdiffGraph f)
    (hconv : Tendsto (fun n ↦ (xn n, un n)) atTop (𝓝 (x, u)))
    (hf : Tendsto (fun n ↦ f (xn n)) atTop (𝓝 (f x))) :
    (x, u) ∈ limitingSubdiffGraph f := by
  have hx_lim : Tendsto xn atTop (𝓝 x) :=
    (continuous_fst.continuousAt (x := (x, u))).tendsto.comp hconv
  have hu_lim : Tendsto un atTop (𝓝 u) :=
    (continuous_snd.continuousAt (x := (x, u))).tendsto.comp hconv
  have hex : ∀ k : ℕ, ∃ y v : E,
      v ∈ frechetSubdiff f y ∧
      dist y (xn k) < (1 : ℝ) / (k + 1) ∧
      dist (f y) (f (xn k)) < (1 : ℝ) / (k + 1) ∧
      dist v (un k) < (1 : ℝ) / (k + 1) := by
    intro k
    have hmemk : un k ∈ limitingSubdiff f (xn k) := hx k
    rcases mem_limitingSubdiff_iff.1 hmemk with ⟨yk, hyk, hfyk, vk, hvk, hvk_lim⟩
    have hk : (0 : ℝ) < (1 : ℝ) / (k + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hyk (1 / (k + 1)) hk
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hfyk (1 / (k + 1)) hk
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hvk_lim (1 / (k + 1)) hk
    let N : ℕ := max N₁ (max N₂ N₃)
    exact ⟨yk N, vk N, hvk N,
      hN₁ N (le_max_left _ _),
      hN₂ N ((le_max_left _ _).trans (le_max_right _ _)),
      hN₃ N ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose yk vk hmem' hyk hfyk hvk using hex
  rw [mem_limitingSubdiffGraph_iff, mem_limitingSubdiff_iff]
  exact ⟨yk, tendsto_of_dist_lt_one_div hyk hx_lim,
    tendsto_of_dist_lt_one_div hfyk hf,
    vk, hmem', tendsto_of_dist_lt_one_div hvk hu_lim⟩

/-- Characterization of `limitingSubdiff` as the slice of the closure of
`frechetSubdiffValueGraph f`. -/
theorem mem_limitingSubdiff_iff_mem_closure_graph {f : E → ℝ} {x u : E} :
    u ∈ limitingSubdiff f x ↔ (x, f x, u) ∈ closure (frechetSubdiffValueGraph f) := by
  rw [mem_closure_iff_seq_limit, mem_limitingSubdiff_iff]
  constructor
  · rintro ⟨yk, hyk, hfyk, vk, hvk, hvk_lim⟩
    refine ⟨fun n ↦ (yk n, f (yk n), vk n), fun n ↦ ⟨rfl, hvk n⟩, ?_⟩
    exact hyk.prodMk_nhds (hfyk.prodMk_nhds hvk_lim)
  · rintro ⟨p, hp, hlim⟩
    refine ⟨fun n ↦ (p n).1, ?_, ?_, fun n ↦ (p n).2.2, fun n ↦ (hp n).2, ?_⟩
    · exact (continuous_fst.continuousAt (x := (x, f x, u))).tendsto.comp hlim
    · have h21 : Tendsto (fun n ↦ (p n).2.1) atTop (𝓝 (f x)) :=
        ((continuous_fst.comp continuous_snd).continuousAt
          (x := (x, f x, u))).tendsto.comp hlim
      exact h21.congr fun n ↦ (hp n).1
    · exact ((continuous_snd.comp continuous_snd).continuousAt
        (x := (x, f x, u))).tendsto.comp hlim

/-- At every point `x : E`, `limitingSubdiff f x` is closed. -/
theorem isClosed_limitingSubdiff (f : E → ℝ) (x : E) :
    IsClosed (limitingSubdiff f x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro un u hun hlim
  have hmem : (x, u) ∈ limitingSubdiffGraph f :=
    graph_limitingSubdiff_is_f_closed hun (tendsto_const_nhds.prodMk_nhds hlim)
      tendsto_const_nhds
  exact hmem

/-- Fermat first-order optimality condition for the Fréchet subdifferential. -/
theorem zero_mem_frechetSubdiff_of_isLocalMin {f : E → ℝ} {x₀ : E}
    (hx : IsLocalMin f x₀) : (0 : E) ∈ frechetSubdiff f x₀ := by
  rw [mem_frechetSubdiff_iff_variationalAnalysis, map_zero]
  exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (hx.mono fun y hy ↦ EReal.coe_le_coe_iff.2 hy)

/-- Any local minimizer of `f` is a critical point of `f`. -/
theorem isLocalMin_mem_criticalPoint {f : E → ℝ} {x₀ : E}
    (hx : IsLocalMin f x₀) : x₀ ∈ criticalPoint f :=
  frechetSubdiff_subset_limitingSubdiff f x₀ (zero_mem_frechetSubdiff_of_isLocalMin hx)

/-- Necessary Fréchet subdifferential optimality condition for `proxSet`. -/
theorem sub_mem_frechetSubdiff_of_mem_proxSet {f : E → ℝ} {x u : E}
    (h : u ∈ proxSet f x) : x - u ∈ frechetSubdiff f u := by
  rw [mem_frechetSubdiff_iff_variationalAnalysis]
  have h1 := PaperLib.Optimization.innerSL_prox_mem_frechetSubdiff
    (g := fun y ↦ (f y : EReal)) (α := 1) (x := x) (y := u) (v := 0)
    one_pos (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (by simpa [proxSet_def] using h)
  simpa using h1

/-- Necessary limiting subdifferential optimality condition for `proxSet`. -/
theorem sub_mem_limitingSubdiff_of_mem_proxSet {f : E → ℝ} {x u : E}
    (h : u ∈ proxSet f x) : x - u ∈ limitingSubdiff f u :=
  frechetSubdiff_subset_limitingSubdiff f u (sub_mem_frechetSubdiff_of_mem_proxSet h)

private lemma convex_epigraph_coe {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  calc f (a • p.1 + b • q.1)
      ≤ a • f p.1 + b • f q.1 := hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

private lemma proxSet_of_subgradient_ineq {f : E → ℝ} {x u : E}
    (hineq : ∀ y : E, f u + ⟪x - u, y - u⟫_ℝ ≤ f y) : u ∈ proxSet f x := by
  rw [mem_proxSet_iff]
  intro y
  have hsq : ‖y - x‖ ^ 2 = ‖y - u‖ ^ 2 + 2 * ⟪y - u, u - x⟫_ℝ + ‖u - x‖ ^ 2 := by
    have hsub : y - x = (y - u) + (u - x) := by abel
    rw [hsub, norm_add_sq_real]
  have hcomm : ⟪y - u, u - x⟫_ℝ = -⟪x - u, y - u⟫_ℝ := by
    rw [real_inner_comm, show u - x = -(x - u) by abel, inner_neg_left]
  have hy := hineq y
  have hnn : 0 ≤ ‖y - u‖ ^ 2 / 2 := by positivity
  linarith

/-- Necessary and sufficient Fréchet subdifferential optimality condition for `proxSet` of a
convex function. -/
theorem mem_proxSet_iff_sub_mem_frechetSubdiff_of_convex {f : E → ℝ} {x u : E}
    (hconv : ConvexOn ℝ Set.univ f) :
    u ∈ proxSet f x ↔ x - u ∈ frechetSubdiff f u := by
  refine ⟨sub_mem_frechetSubdiff_of_mem_proxSet, fun h ↦ proxSet_of_subgradient_ineq fun y ↦ ?_⟩
  rw [mem_frechetSubdiff_iff_variationalAnalysis,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_coe hconv)] at h
  have hy := TauCeti.add_le_of_mem_subdifferential (VariationalAnalysis.evalPairing E) h y
  rw [VariationalAnalysis.evalPairing_apply, innerSL_apply_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
  exact hy

end InnerProduct

/-! ### Part B: Complete Real Hilbert Spaces -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma toDual_eq_innerSL (u : E) :
    (InnerProductSpace.toDual ℝ E u : E →L[ℝ] ℝ) = innerSL ℝ u := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- Characterization of `frechetSubdiff` in terms of `VariationalAnalysis.frechetSubdiff` and
the Fréchet–Riesz isometry `InnerProductSpace.toDual ℝ E`. -/
theorem mem_frechetSubdiff_iff_toDual {f : E → ℝ} {x u : E} :
    u ∈ frechetSubdiff f x ↔
      InnerProductSpace.toDual ℝ E u ∈
        VariationalAnalysis.frechetSubdiff (fun y ↦ (f y : EReal)) x := by
  rw [toDual_eq_innerSL u, mem_frechetSubdiff_iff_variationalAnalysis]

/-- Characterization of `limitingSubdiff` in terms of `VariationalAnalysis.limitingSubdiff` and
the Fréchet–Riesz isometry `InnerProductSpace.toDual ℝ E`. -/
theorem mem_limitingSubdiff_iff_toDual {f : E → ℝ} {x u : E} :
    u ∈ limitingSubdiff f x ↔
      InnerProductSpace.toDual ℝ E u ∈
        VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x := by
  rw [mem_limitingSubdiff_iff, VariationalAnalysis.mem_limitingSubdiff_iff]
  constructor
  · rintro ⟨yk, hyk, hfyk, vk, hvk, hvk_lim⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, yk,
      fun n ↦ InnerProductSpace.toDual ℝ E (vk n),
      fun n ↦ mem_frechetSubdiff_iff_toDual.1 (hvk n), hyk, ?_, ?_⟩
    · simpa only [EReal.toReal_coe] using hfyk
    · exact ((InnerProductSpace.toDual ℝ E).continuous.tendsto u).comp hvk_lim
  · rintro ⟨_, _, yk, η, hη_mem, hyk, hfyk, hη_lim⟩
    refine ⟨yk, hyk, by simpa only [EReal.toReal_coe] using hfyk,
      fun n ↦ (InnerProductSpace.toDual ℝ E).symm (η n), fun n ↦ ?_, ?_⟩
    · exact mem_frechetSubdiff_iff_toDual.2 (by simpa using hη_mem n)
    · have hback := ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto
        (InnerProductSpace.toDual ℝ E u)).comp hη_lim
      simpa [Function.comp_def] using hback

/-- Image of `limitingSubdiff f x` under `InnerProductSpace.toDual ℝ E` equals
`VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x`. -/
theorem toDual_image_limitingSubdiff (f : E → ℝ) (x : E) :
    InnerProductSpace.toDual ℝ E '' limitingSubdiff f x =
      VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x := by
  ext ξ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_limitingSubdiff_iff_toDual.1 hu
  · intro hξ
    refine ⟨(InnerProductSpace.toDual ℝ E).symm ξ, mem_limitingSubdiff_iff_toDual.2 ?_,
      (InnerProductSpace.toDual ℝ E).apply_symm_apply ξ⟩
    simpa using hξ

/-- A function `f` has gradient `u` at `x` if and only if `u ∈ frechetSubdiff f x` and
`-u ∈ frechetSubdiff (-f) x`. -/
theorem hasGradientAt_iff_mem_frechetSubdiff {f : E → ℝ} {u x : E} :
    HasGradientAt f u x ↔ u ∈ frechetSubdiff f x ∧ -u ∈ frechetSubdiff (-f) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff,
    mem_frechetSubdiff_iff, mem_frechetSubdiff_iff]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · filter_upwards [h hε] with y hy
      rw [Real.norm_eq_abs, abs_le, ← neg_mul] at hy
      linarith
    · filter_upwards [h hε] with y hy
      rw [Real.norm_eq_abs, abs_le, ← neg_mul] at hy
      simp only [Pi.neg_apply, inner_neg_left]
      linarith
  · rintro ⟨h₁, h₂⟩ c hc
    filter_upwards [h₁ c hc, h₂ c hc] with y hy₁ hy₂
    simp only [Pi.neg_apply, inner_neg_left] at hy₂
    rw [Real.norm_eq_abs, abs_le, ← neg_mul]
    constructor <;> linarith

/-- If `f` has gradient `u` at `z`, then `frechetSubdiff f z = {u}`. -/
theorem frechetSubdiff_eq_singleton_of_hasGradientAt {f : E → ℝ} {u z : E}
    (hf : HasGradientAt f u z) : frechetSubdiff f z = {u} := by
  ext v
  rw [mem_frechetSubdiff_iff_toDual, Set.mem_singleton_iff]
  have hfun : (fun y ↦ (f y : EReal)) =
      fun y ↦ VariationalAnalysis.charIndicator (Set.univ : Set E) y + (f y : EReal) := by
    ext y
    simp
  rw [hfun, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt.1 hf),
    VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
    VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds
      (isOpen_univ.mem_nhds (Set.mem_univ z)),
    Set.mem_singleton_iff, sub_eq_zero, (InnerProductSpace.toDual ℝ E).injective.eq_iff]

/-- Functional gradient form of `frechetSubdiff_eq_singleton_of_hasGradientAt`. -/
theorem frechetSubdiff_eq_singleton_gradient {f : E → ℝ} (f' : E → E) (z : E)
    (hf : HasGradientAt f (f' z) z) : frechetSubdiff f z = {f' z} :=
  frechetSubdiff_eq_singleton_of_hasGradientAt hf

/-- If `f` is `C¹` at `z`, then `limitingSubdiff f z = {gradient f z}`. -/
theorem limitingSubdiff_eq_singleton_of_contDiffAt {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 1 f z) : limitingSubdiff f z = {gradient f z} := by
  ext u
  rw [mem_limitingSubdiff_iff_toDual,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf,
    Set.mem_singleton_iff, ← toDual_gradient,
    (InnerProductSpace.toDual ℝ E).injective.eq_iff, Set.mem_singleton_iff]

/-- If `f` has gradient `f' y` on a neighborhood of `z` and `f'` is continuous at `z`, then
`limitingSubdiff f z = {f' z}`. -/
theorem limitingSubdiff_eq_singleton_of_hasGradientAt_continuous {f : E → ℝ} {f' : E → E} {z : E}
    (hg : ∀ᶠ y in 𝓝 z, HasGradientAt f (f' y) y) (hcont : ContinuousAt f' z) :
    limitingSubdiff f z = {f' z} := by
  have hdiff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    hg.mono fun _ hy ↦ hy.differentiableAt
  have hfderiv_eq :
      fderiv ℝ f =ᶠ[𝓝 z] fun y ↦ (InnerProductSpace.toDual ℝ E (f' y) : E →L[ℝ] ℝ) :=
    hg.mono fun _ hy ↦ (hasGradientAt_iff_hasFDerivAt.1 hy).fderiv
  have hcont_fd : ContinuousAt (fderiv ℝ f) z := by
    have hc : ContinuousAt (fun y ↦ (InnerProductSpace.toDual ℝ E (f' y) : E →L[ℝ] ℝ)) z :=
      ((InnerProductSpace.toDual ℝ E).continuous.tendsto (f' z)).comp hcont
    exact hc.congr hfderiv_eq.symm
  have hfd_z : fderiv ℝ f z = InnerProductSpace.toDual ℝ E (f' z) :=
    (hasGradientAt_iff_hasFDerivAt.1 hg.self_of_nhds).fderiv
  ext u
  rw [mem_limitingSubdiff_iff_toDual, Set.mem_singleton_iff]
  have hfun : (fun y ↦ (f y : EReal)) =
      fun y ↦ VariationalAnalysis.charIndicator (Set.univ : Set E) y + (f y : EReal) := by
    ext y
    simp
  rw [hfun,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv hdiff hcont_fd,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (Set.mem_univ z),
    VariationalAnalysis.limitingNormalCone_eq_singleton_zero_of_isOpen
      isOpen_univ (Set.mem_univ z),
    Set.mem_singleton_iff, sub_eq_zero, hfd_z,
    (InnerProductSpace.toDual ℝ E).injective.eq_iff]

/-- Exact sum rule for `frechetSubdiff` when `g` has gradient `g'` at `x`. -/
theorem mem_frechetSubdiff_add_iff {f g : E → ℝ} {g' : E} {x : E}
    (hg : HasGradientAt g g' x) (z : E) :
    z ∈ frechetSubdiff (f + g) x ↔
      ∃ zf ∈ frechetSubdiff f x, ∃ zg ∈ frechetSubdiff g x, z = zf + zg := by
  have hfg : (fun y ↦ ((f + g) y : EReal)) = fun y ↦ (f y : EReal) + (g y : EReal) := by
    ext y
    exact EReal.coe_add (f y) (g y)
  have hsing : frechetSubdiff g x = {g'} := frechetSubdiff_eq_singleton_of_hasGradientAt hg
  rw [mem_frechetSubdiff_iff_toDual, hfg,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt.1 hg),
    ← map_sub, ← mem_frechetSubdiff_iff_toDual, hsing]
  constructor
  · intro h
    exact ⟨z - g', h, g', rfl, (sub_add_cancel z g').symm⟩
  · rintro ⟨zf, hzf, zg, hzg, rfl⟩
    rw [Set.mem_singleton_iff] at hzg
    subst hzg
    simpa using hzf

/-- Set-equality form of the sum rule for `frechetSubdiff`. -/
theorem frechetSubdiff_add {f g : E → ℝ} {g' : E} {x : E}
    (hg : HasGradientAt g g' x) :
    frechetSubdiff (f + g) x =
      {z | ∃ zf ∈ frechetSubdiff f x, ∃ zg ∈ frechetSubdiff g x, z = zf + zg} := by
  ext z
  exact mem_frechetSubdiff_add_iff hg z

/-- Exact sum rule for `limitingSubdiff` when `g` is locally differentiable near `x` with
gradient `g'` continuous at `x`. -/
theorem mem_limitingSubdiff_add_iff {f g : E → ℝ} {g' : E → E} {x : E}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt g (g' y) y) (hcont : ContinuousAt g' x) (z : E) :
    z ∈ limitingSubdiff (f + g) x ↔
      ∃ zf ∈ limitingSubdiff f x, ∃ zg ∈ limitingSubdiff g x, z = zf + zg := by
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    hg.mono fun _ hy ↦ hy.differentiableAt
  have hfderiv_eq :
      fderiv ℝ g =ᶠ[𝓝 x] fun y ↦ (InnerProductSpace.toDual ℝ E (g' y) : E →L[ℝ] ℝ) :=
    hg.mono fun _ hy ↦ (hasGradientAt_iff_hasFDerivAt.1 hy).fderiv
  have hcont_fd : ContinuousAt (fderiv ℝ g) x := by
    have hc : ContinuousAt (fun y ↦ (InnerProductSpace.toDual ℝ E (g' y) : E →L[ℝ] ℝ)) x :=
      ((InnerProductSpace.toDual ℝ E).continuous.tendsto (g' x)).comp hcont
    exact hc.congr hfderiv_eq.symm
  have hfg : (fun y ↦ ((f + g) y : EReal)) = fun y ↦ (f y : EReal) + (g y : EReal) := by
    ext y
    exact EReal.coe_add (f y) (g y)
  have hsing : limitingSubdiff g x = {g' x} :=
    limitingSubdiff_eq_singleton_of_hasGradientAt_continuous hg hcont
  rw [mem_limitingSubdiff_iff_toDual, hfg,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt.1 hg.self_of_nhds) hdiff hcont_fd,
    ← map_sub, ← mem_limitingSubdiff_iff_toDual, hsing]
  constructor
  · intro h
    exact ⟨z - g' x, h, g' x, rfl, (sub_add_cancel z (g' x)).symm⟩
  · rintro ⟨zf, hzf, zg, hzg, rfl⟩
    rw [Set.mem_singleton_iff] at hzg
    subst hzg
    simpa using hzf

/-- Set-equality form of the sum rule for `limitingSubdiff`. -/
theorem limitingSubdiff_add {f g : E → ℝ} {g' : E → E} {x : E}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt g (g' y) y) (hcont : ContinuousAt g' x) :
    limitingSubdiff (f + g) x =
      {z | ∃ zf ∈ limitingSubdiff f x, ∃ zg ∈ limitingSubdiff g x, z = zf + zg} := by
  ext z
  exact mem_limitingSubdiff_add_iff hg hcont z

/-- Necessary and sufficient limiting subdifferential optimality condition for `proxSet` of a
convex function. -/
theorem mem_proxSet_iff_sub_mem_limitingSubdiff_of_convex {f : E → ℝ} {x u : E}
    (hconv : ConvexOn ℝ Set.univ f) :
    u ∈ proxSet f x ↔ x - u ∈ limitingSubdiff f u := by
  refine ⟨sub_mem_limitingSubdiff_of_mem_proxSet, fun h ↦ proxSet_of_subgradient_ineq fun y ↦ ?_⟩
  rw [mem_limitingSubdiff_iff_toDual,
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_coe hconv)] at h
  have hy := TauCeti.add_le_of_mem_subdifferential (VariationalAnalysis.evalPairing E) h y
  rw [VariationalAnalysis.evalPairing_apply, InnerProductSpace.toDual_apply_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
  exact hy

end Hilbert

end Papers.arxiv_2503_18806
