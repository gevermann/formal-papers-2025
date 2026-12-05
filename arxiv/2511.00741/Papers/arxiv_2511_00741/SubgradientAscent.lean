module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Heon Lee, "Projected
   Subgradient Ascent for Convex Maximization", arXiv:2511.00741,
   https://arxiv.org/abs/2511.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Papers.arxiv_2511_00741.LinearProjection

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Projected Subgradient Ascent for Linear and Convex Objectives

Formalization under standard Lean axioms of projected subgradient descent and ascent
trajectories, monotone operator characterizations, weak convergence for linear objectives, and
objective monotonicity for convex maximization over closed and compact convex sets in real Hilbert
spaces:

1. **Projected subgradient descent and ascent trajectories**: `IsPGDSeq` and `IsPGASeq`,
   feasibility preservation $x_k \in S$, global subdifferential nonemptiness and trajectory
   existence for continuous convex objectives, linear-objective subdifferential
   $\partial \langle c, \cdot \rangle = \{c\}$, and duality between projected subgradient ascent
   for $f$ and projected subgradient descent for $-f$ in the linear case.
2. **Monotone operator characterizations and weak convergence for linear objectives**: graph-level
   characterizations of monotone, maximally monotone, and resolvent operators, Fejér monotonicity
   of linear projected gradient ascent with respect to $\mathcal{M}(c)$, and weak convergence of
   $x_{k+1} = P_S(x_k + \eta_k c)$ to a point of $\mathcal{M}(c)$ whenever
   $\sum_{k=0}^\infty \eta_k = \infty$.
3. **Objective monotonicity and convergence criteria**: monotonicity $f(x_k) \le f(x_{k+1})$ along
   any projected subgradient ascent trajectory and finite limit existence whenever $f(S)$ is bounded
   above (in particular when $S$ is compact and $f$ is continuous, or when $H$ is
   finite-dimensional and $S$ is closed and bounded).

## Main declarations

- `Papers.arxiv_2511_00741.IsPGDSeq`, `Papers.arxiv_2511_00741.IsPGASeq`,
  `Papers.arxiv_2511_00741.IsPGDSeq.mem`, `Papers.arxiv_2511_00741.IsPGASeq.mem`,
  `Papers.arxiv_2511_00741.nonempty_hilbertSubdiff_of_convexOn_continuous`,
  `Papers.arxiv_2511_00741.exists_isPGASeq`, `Papers.arxiv_2511_00741.exists_isPGDSeq`,
  `Papers.arxiv_2511_00741.hilbertSubdiff_inner_right`,
  `Papers.arxiv_2511_00741.isPGASeq_inner_iff_isPGDSeq_neg`
- `Papers.arxiv_2511_00741.isSetMonotone_iff_forall_mem_graph`,
  `Papers.arxiv_2511_00741.isMaximalMonotone_iff_graph_maximal`,
  `Papers.arxiv_2511_00741.eq_resolvent_iff_mem_opInv`,
  `Papers.arxiv_2511_00741.isFejerMonotone_pga_linear`,
  `Papers.arxiv_2511_00741.existsUnique_tendsto_toWeakSpace_pga_linear`,
  `Papers.arxiv_2511_00741.tendsto_toWeakSpace_pga_linear`,
  `Papers.arxiv_2511_00741.tendsto_toWeakSpace_pga_linear_of_not_summable`
- `Papers.arxiv_2511_00741.le_eval_succ_of_isPGASeq`,
  `Papers.arxiv_2511_00741.monotone_eval_of_isPGASeq`,
  `Papers.arxiv_2511_00741.exists_tendsto_eval_of_isPGASeq_bddAbove`,
  `Papers.arxiv_2511_00741.exists_tendsto_eval_of_isPGASeq_isCompact`,
  `Papers.arxiv_2511_00741.exists_tendsto_eval_of_isPGASeq_isBounded_finiteDimensional`

## Source correspondence

Anchored to `projection.tex` (`\label{sec:PGA}`, lines 387–599):
- Definitions 3.1 & 3.2 (lines 406–426, 466–467): `IsPGDSeq`, `IsPGASeq`, `IsPGDSeq.mem`,
  `IsPGASeq.mem`, `nonempty_hilbertSubdiff_of_convexOn_continuous`, `exists_isPGASeq`,
  `exists_isPGDSeq`, `hilbertSubdiff_inner_right`, `isPGASeq_inner_iff`,
  `isPGASeq_inner_iff_isPGDSeq_neg`.
- Definitions 3.3–3.6 (lines 478–509): `isSetMonotone_iff_forall_mem_graph`,
  `isMaximalMonotone_iff_graph_maximal`, `eq_resolvent_iff_mem_opInv`.
- `\label{thm:pga-linear-case}` (Theorem 3.7, lines 511–537):
  `pga_linear_succ_eq_resolvent_shiftedNormalConeOp`, `isFejerMonotone_pga_linear`,
  `tendsto_inner_pga_linear`, `existsUnique_tendsto_toWeakSpace_pga_linear`,
  `tendsto_toWeakSpace_pga_linear`, `tendsto_toWeakSpace_pga_linear_of_not_summable`.
- `\label{prop:increasing value convex}` (Proposition 3.9, lines 569–590):
  `le_eval_succ_of_isPGASeq`, `monotone_eval_of_isPGASeq`.
- `\label{cor:bounded domain convex value converges}` (Corollary 3.10, lines 592–599):
  `exists_tendsto_eval_of_isPGASeq_bddAbove`, `exists_tendsto_eval_of_isPGASeq_isCompact`,
  `exists_tendsto_eval_of_isPGASeq_isBounded_finiteDimensional`.

## Formalization Notes

In `arXiv:2511.00741` (`projection.tex`, Corollary 3.10, lines 592–599), boundedness of
$S \subseteq \mathcal{H}$ alone does not imply boundedness of $\{f(x_k)\}_{k \in \mathbb{N}}$ on
infinite-dimensional Hilbert spaces (`exists_lpTwo_closedBall_pga_tendsto_atTop` in
`Papers.arxiv_2511_00741.AccumulationStationarity`); convergence holds whenever $f(S)$ is bounded
above (`exists_tendsto_eval_of_isPGASeq_bddAbove`), in particular when $S$ is compact and $f$ is
continuous on $S$ (`exists_tendsto_eval_of_isPGASeq_isCompact`) or when $\mathcal{H}$ is
finite-dimensional (`exists_tendsto_eval_of_isPGASeq_isBounded_finiteDimensional`).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00741

/-! ### Projected Subgradient Descent and Ascent Trajectories -/

section SubgradientTrajectories

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair of sequences `(x, g)` in `H` is a projected subgradient descent trajectory for `f` over
`S` with step sizes `η : ℕ → ℝ` if `x 0 ∈ S`, `0 ≤ η k`, `g k ∈ ∂f(x k)`, and
`x (k + 1) = P_S(x k - η k • g k)` for every `k : ℕ`. -/
def IsPGDSeq (S : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) : Prop :=
  x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    ∀ k, x (k + 1) = Metric.nearestPointProj S (x k - η k • g k)

/-- Definitional unfolding of `IsPGDSeq`. -/
theorem isPGDSeq_def (S : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) :
    IsPGDSeq S f η x g ↔
      x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k - η k • g k) := Iff.rfl

/-- Logical characterization of `IsPGDSeq`. -/
@[simp, grind =]
theorem isPGDSeq_iff {S : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsPGDSeq S f η x g ↔
      x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k - η k • g k) := Iff.rfl

/-- A pair of sequences `(x, g)` in `H` is a projected subgradient ascent trajectory for `f` over
`S` with step sizes `η : ℕ → ℝ` if `x 0 ∈ S`, `0 ≤ η k`, `g k ∈ ∂f(x k)`, and
`x (k + 1) = P_S(x k + η k • g k)` for every `k : ℕ`. -/
def IsPGASeq (S : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) : Prop :=
  x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    ∀ k, x (k + 1) = Metric.nearestPointProj S (x k + η k • g k)

/-- Definitional unfolding of `IsPGASeq`. -/
theorem isPGASeq_def (S : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) :
    IsPGASeq S f η x g ↔
      x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k + η k • g k) := Iff.rfl

/-- Logical characterization of `IsPGASeq`. -/
@[simp, grind =]
theorem isPGASeq_iff {S : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsPGASeq S f η x g ↔
      x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k + η k • g k) := Iff.rfl

private lemma nearestPointProj_mem_of_isClosed_convex [CompleteSpace H] {S : Set H}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (y : H) :
    Metric.nearestPointProj S y ∈ S := by
  have hunp : y ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]
    trivial
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- Self-projection identity for `Metric.nearestPointProj S x` when `x ∈ S`. -/
theorem nearestPointProj_eq_self_of_mem [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x : H} (hx : x ∈ S) :
    Metric.nearestPointProj S x = x := by
  symm
  rw [eq_nearestPointProj_iff_sub_mem_convexNormalCone ⟨x, hx⟩ hS_closed hS_conv x hx, sub_self]
  exact VariationalAnalysis.zero_mem_convexNormalCone hx

/-- Every iterate `x k` of a projected subgradient descent trajectory over a closed convex subset
`S` of a real Hilbert space belongs to `S`. -/
theorem IsPGDSeq.mem [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} (hpgd : IsPGDSeq S f η x g) (k : ℕ) :
    x k ∈ S := by
  induction k with
  | zero => exact hpgd.1
  | succ k _ =>
    rw [hpgd.2.2.2 k]
    exact nearestPointProj_mem_of_isClosed_convex ⟨x 0, hpgd.1⟩ hS_closed hS_conv _

/-- Every iterate `x k` of a projected subgradient ascent trajectory over a closed convex subset
`S` of a real Hilbert space belongs to `S`. -/
theorem IsPGASeq.mem [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} (hpga : IsPGASeq S f η x g) (k : ℕ) :
    x k ∈ S := by
  induction k with
  | zero => exact hpga.1
  | succ k _ =>
    rw [hpga.2.2.2 k]
    exact nearestPointProj_mem_of_isClosed_convex ⟨x 0, hpga.1⟩ hS_closed hS_conv _

/-- Equivalent characterization of `IsPGDSeq` over closed convex `S` requiring `x k ∈ S` at all
indices `k : ℕ`. -/
theorem isPGDSeq_iff_forall_mem [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsPGDSeq S f η x g ↔
      (∀ k, x k ∈ S) ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k - η k • g k) :=
  ⟨fun h ↦ ⟨h.mem hS_closed hS_conv, h.2⟩, fun h ↦ ⟨h.1 0, h.2⟩⟩

/-- Equivalent characterization of `IsPGASeq` over closed convex `S` requiring `x k ∈ S` at all
indices `k : ℕ`. -/
theorem isPGASeq_iff_forall_mem [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsPGASeq S f η x g ↔
      (∀ k, x k ∈ S) ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k + η k • g k) :=
  ⟨fun h ↦ ⟨h.mem hS_closed hS_conv, h.2⟩, fun h ↦ ⟨h.1 0, h.2⟩⟩

/-- On a real Hilbert space, every continuous convex function `f : H → ℝ` has a nonempty
subdifferential `Optimization.hilbertSubdiff f x` at every point `x : H`. -/
theorem nonempty_hilbertSubdiff_of_convexOn_continuous [CompleteSpace H] {f : H → ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (x : H) :
    (Optimization.hilbertSubdiff f x).Nonempty := by
  let U : Set (H × ℝ) := {p | f p.1 < p.2}
  have hU_open : IsOpen U := isOpen_lt (hf_cont.comp continuous_fst) continuous_snd
  have hU_conv : Convex ℝ U := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hp₁' : f p₁.1 < p₁.2 := hp₁
    have hp₂' : f p₂.1 < p₂.2 := hp₂
    change f (a • p₁.1 + b • p₂.1) < a * p₁.2 + b * p₂.2
    have hcvx := hf_conv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hcvx
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hp₂'
    · have h1 : a * f p₁.1 < a * p₁.2 := mul_lt_mul_of_pos_left hp₁' ha_pos
      have h2 : b * f p₂.1 ≤ b * p₂.2 := mul_le_mul_of_nonneg_left hp₂'.le hb
      linarith
  have hx_notMem : (x, f x) ∉ U := lt_irrefl (f x)
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hU_conv hU_open hx_notMem
  let L : H →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ H ℝ)
  let c : ℝ := φ (0, 1)
  have hdecomp : ∀ y : H, ∀ r : ℝ, φ (y, r) = L y + c * r := fun y r ↦ by
    have heq : ((y, r) : H × ℝ) = (y, 0) + r • ((0 : H), (1 : ℝ)) := by simp
    rw [heq, map_add, map_smul, smul_eq_mul]
    change φ (y, 0) + r * c = L y + c * r
    have hL : φ (y, 0) = L y := rfl
    rw [hL, mul_comm]
  have hc_neg : c < 0 := by
    have h1 := hφ (x, f x + 1) (by change f x < f x + 1; linarith)
    rw [hdecomp x (f x + 1), hdecomp x (f x)] at h1
    linarith
  have hneg_c_pos : 0 < -c := neg_pos.mpr hc_neg
  let g : H := (InnerProductSpace.toDual ℝ H).symm ((-c)⁻¹ • L)
  refine ⟨g, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  have hg_inner : ⟪g, y - x⟫_ℝ = (-c)⁻¹ * (L y - L x) := by
    have hdual := DFunLike.congr_fun
      (LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) ((-c)⁻¹ • L)) (y - x)
    change ⟪g, y - x⟫_ℝ = (-c)⁻¹ * L (y - x) at hdual
    rwa [map_sub] at hdual
  have hle : L y + c * f y ≤ L x + c * f x := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hδ_pos : 0 < ε / (-c) := div_pos hε hneg_c_pos
    have hyU : (y, f y + ε / (-c)) ∈ U := by change f y < f y + ε / (-c); linarith
    have hineq := hφ _ hyU
    rw [hdecomp y (f y + ε / (-c)), hdecomp x (f x)] at hineq
    have hmul : c * (ε / (-c)) = -ε := by field_simp [hc_neg.ne]
    linarith
  rw [hg_inner]
  have hdiv : L y - L x ≤ (-c) * (f y - f x) := by linarith
  have hbound : (L y - L x) / (-c) ≤ f y - f x := (div_le_iff₀' hneg_c_pos).mpr hdiv
  rw [div_eq_inv_mul] at hbound
  linarith

/-- Existence of a feasible projected subgradient ascent trajectory starting from any initial point
`x₀ ∈ S` for any continuous convex function `f : H → ℝ` and nonnegative step-size sequence `η`. -/
theorem exists_isPGASeq [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x₀ : H} (hx₀ : x₀ ∈ S) {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) :
    ∃ x g : ℕ → H, x 0 = x₀ ∧ (∀ k, x k ∈ S) ∧ IsPGASeq S f η x g := by
  choose subgrad hsubgrad using nonempty_hilbertSubdiff_of_convexOn_continuous hf_cont hf_conv
  let x : ℕ → H := Nat.rec x₀ fun k xk ↦ Metric.nearestPointProj S (xk + η k • subgrad xk)
  let g : ℕ → H := fun k ↦ subgrad (x k)
  have hpga : IsPGASeq S f η x g := ⟨hx₀, hη, fun k ↦ hsubgrad (x k), fun _ ↦ rfl⟩
  exact ⟨x, g, rfl, hpga.mem hS_closed hS_conv, hpga⟩

/-- Existence of a feasible projected subgradient descent trajectory starting from any initial
point `x₀ ∈ S` for any continuous convex function `f : H → ℝ` and nonnegative step-size sequence
`η`. -/
theorem exists_isPGDSeq [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x₀ : H} (hx₀ : x₀ ∈ S) {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) :
    ∃ x g : ℕ → H, x 0 = x₀ ∧ (∀ k, x k ∈ S) ∧ IsPGDSeq S f η x g := by
  choose subgrad hsubgrad using nonempty_hilbertSubdiff_of_convexOn_continuous hf_cont hf_conv
  let x : ℕ → H := Nat.rec x₀ fun k xk ↦ Metric.nearestPointProj S (xk - η k • subgrad xk)
  let g : ℕ → H := fun k ↦ subgrad (x k)
  have hpgd : IsPGDSeq S f η x g := ⟨hx₀, hη, fun k ↦ hsubgrad (x k), fun _ ↦ rfl⟩
  exact ⟨x, g, rfl, hpgd.mem hS_closed hS_conv, hpgd⟩

/-- The Hilbert subdifferential of the continuous linear objective `z ↦ ⟪c, z⟫_ℝ` at any point
`x : H` is the singleton `{c}`. -/
@[simp]
theorem hilbertSubdiff_inner_right (c x : H) :
    Optimization.hilbertSubdiff (fun z ↦ ⟪c, z⟫_ℝ) x = {c} := by
  ext p
  rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hineq := h (x + (p - c))
    rw [add_sub_cancel_left] at hineq
    have hrew : ⟪c, x + (p - c)⟫_ℝ = ⟪c, x⟫_ℝ + ⟪c, p - c⟫_ℝ := inner_add_right c x (p - c)
    rw [hrew] at hineq
    have hnorm : ‖p - c‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - c)]))
  · rintro rfl y
    rw [inner_sub_right]
    linarith

/-- Characterization of projected subgradient ascent on a linear objective `z ↦ ⟪c, z⟫_ℝ`: the
subgradient sequence is identically `c` and `x (k + 1) = P_S(x k + η k • c)`. -/
theorem isPGASeq_inner_iff {S : Set H} {c : H} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g ↔
      x 0 ∈ S ∧ (∀ k, 0 ≤ η k) ∧ (∀ k, g k = c) ∧
        ∀ k, x (k + 1) = Metric.nearestPointProj S (x k + η k • c) := by
  rw [isPGASeq_iff]
  refine and_congr_right' <| and_congr_right' ?_
  simp only [hilbertSubdiff_inner_right, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hg, hx⟩
    exact ⟨hg, fun k ↦ by simpa [hg k] using hx k⟩
  · rintro ⟨hg, hx⟩
    exact ⟨hg, fun k ↦ by simpa [hg k] using hx k⟩

/-- For a linear objective `f(z) = ⟪c, z⟫_ℝ`, maximizing `f` with projected subgradient ascent is
equivalent to minimizing `-f(z) = ⟪-c, z⟫_ℝ` with projected subgradient descent via negated
subgradients `-g`. -/
theorem isPGASeq_inner_iff_isPGDSeq_neg {S : Set H} {c : H} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g ↔
      IsPGDSeq S (fun z ↦ -⟪c, z⟫_ℝ) η x (fun k ↦ -g k) := by
  have hneg : (fun z : H ↦ -⟪c, z⟫_ℝ) = fun z ↦ ⟪-c, z⟫_ℝ := by
    funext z
    rw [inner_neg_left]
  rw [hneg, isPGASeq_inner_iff, isPGDSeq_iff]
  simp only [hilbertSubdiff_inner_right, Set.mem_singleton_iff, smul_neg, sub_neg_eq_add]
  refine and_congr_right' <| and_congr_right' ?_
  have heq : (∀ k, -g k = -c) ↔ ∀ k, g k = c :=
    forall_congr' fun _ ↦ neg_inj
  rw [heq]
  constructor
  · rintro ⟨hg, hx⟩
    exact ⟨hg, fun k ↦ by simpa [hg k] using hx k⟩
  · rintro ⟨hg, hx⟩
    exact ⟨hg, fun k ↦ by simpa [hg k] using hx k⟩

end SubgradientTrajectories

/-! ### Monotone Operator Characterizations and Linear PGA Weak Convergence -/

section LinearPGAConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Graph-level characterization of monotonicity for a set-valued operator `T : H → Set H`:
`0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ` for all pairs `p, q ∈ MonotoneOperator.graph T`. -/
theorem isSetMonotone_iff_forall_mem_graph {T : H → Set H} :
    MonotoneOperator.IsSetMonotone T ↔
      ∀ p ∈ MonotoneOperator.graph T, ∀ q ∈ MonotoneOperator.graph T,
        0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ :=
  ⟨fun hT _ hp _ hq ↦ hT hp hq, fun h x y u v hu hv ↦ h (x, u) hu (y, v) hv⟩

/-- Graph-maximality characterization of `MonotoneOperator.IsMaximalMonotone`: a monotone operator
`T : H → Set H` is maximally monotone if and only if no monotone operator `B : H → Set H` strictly
enlarges `MonotoneOperator.graph T`. -/
theorem isMaximalMonotone_iff_graph_maximal {T : H → Set H} :
    MonotoneOperator.IsMaximalMonotone T ↔
      MonotoneOperator.IsSetMonotone T ∧
        ∀ B : H → Set H, MonotoneOperator.IsSetMonotone B →
          MonotoneOperator.graph T ⊆ MonotoneOperator.graph B →
          MonotoneOperator.graph B = MonotoneOperator.graph T := by
  rw [MonotoneOperator.isMaximalMonotone_iff]
  refine and_congr_right fun hmono ↦ ⟨fun hmax B hB hsub ↦ ?_, fun hmax x u hxu ↦ ?_⟩
  · refine Subset.antisymm (fun p hp ↦ ?_) hsub
    exact hmax p.1 p.2 fun y v hv ↦ hB hp (hsub (show (y, v) ∈ MonotoneOperator.graph T from hv))
  · classical
    let B : H → Set H := fun z ↦ if z = x then insert u (T x) else T z
    have hB_mono : MonotoneOperator.IsSetMonotone B := by
      intro z₁ z₂ w₁ w₂ hw₁ hw₂
      dsimp only [B] at hw₁ hw₂
      split_ifs at hw₁ hw₂ with hz₁ hz₂ hz₂
      · subst hz₁ hz₂
        simp [sub_self]
      · subst hz₁
        rcases hw₁ with rfl | hw₁'
        · exact hxu hw₂
        · exact hmono hw₁' hw₂
      · subst hz₂
        rcases hw₂ with rfl | hw₂'
        · rw [show z₁ - z₂ = -(z₂ - z₁) by abel, show w₁ - w₂ = -(w₂ - w₁) by abel,
            inner_neg_left, inner_neg_right, neg_neg]
          exact hxu hw₁
        · exact hmono hw₁ hw₂'
      · exact hmono hw₁ hw₂
    have hsub : MonotoneOperator.graph T ⊆ MonotoneOperator.graph B := by
      rintro ⟨z, w⟩ hzw
      change w ∈ B z
      dsimp only [B]
      split_ifs with hz
      · subst hz; exact Set.mem_insert_of_mem u hzw
      · exact hzw
    have heq := hmax B hB_mono hsub
    have hmemB : (x, u) ∈ MonotoneOperator.graph B := by
      change u ∈ B x
      simp [B]
    rw [heq] at hmemB
    exact hmemB

/-- Relational-inverse characterization of `MonotoneOperator.resolvent T γ x` for maximally
monotone `T` and `γ > 0`: `y = J_{γ T}(x) ↔ y ∈ (Id + γ T)⁻¹(x)`. -/
theorem eq_resolvent_iff_mem_opInv [CompleteSpace H] {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {γ : ℝ} (hγ : 0 < γ) {x y : H} :
    y = MonotoneOperator.resolvent T γ x ↔
      y ∈ MonotoneOperator.opInv
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) (MonotoneOperator.opSmul γ T)) x := by
  rw [hT.eq_resolvent_iff hγ, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff, id_eq, MonotoneOperator.mem_opSmul_iff]
  constructor
  · rintro ⟨u, hu, heq⟩
    exact ⟨y, rfl, γ • u, ⟨u, hu, rfl⟩, heq⟩
  · rintro ⟨_, rfl, _, ⟨u, hu, rfl⟩, heq⟩
    exact ⟨u, hu, heq⟩

/-- Resolvent representation of a positive-step linear projected gradient ascent update:
when `0 < η k`, `x (k + 1) = MonotoneOperator.resolvent (shiftedNormalConeOp S c) (η k) (x k)`. -/
theorem pga_linear_succ_eq_resolvent_shiftedNormalConeOp [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g) {k : ℕ} (hη : 0 < η k) :
    x (k + 1) = MonotoneOperator.resolvent (shiftedNormalConeOp S c) (η k) (x k) := by
  obtain ⟨hx₀, -, hg, hx⟩ := isPGASeq_inner_iff.mp hpga
  rw [hx k, (resolvent_shiftedNormalConeOp_eq_nearestPointProj ⟨x 0, hx₀⟩ hS_closed hS_conv c
    hη (x k)).symm]

private lemma pga_linear_step_energy_ineq [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g) {z : H} (hz : z ∈ S) (k : ℕ) :
    ‖x (k + 1) - z‖ ^ 2 + ‖x k - x (k + 1)‖ ^ 2 + 2 * η k * (⟪c, z⟫_ℝ - ⟪c, x (k + 1)⟫_ℝ) ≤
      ‖x k - z‖ ^ 2 := by
  obtain ⟨hx₀, -, -, hx⟩ := isPGASeq_inner_iff.mp hpga
  have hS_ne : S.Nonempty := ⟨x 0, hx₀⟩
  have hnc : ⟪(x k + η k • c) - x (k + 1), z - x (k + 1)⟫_ℝ ≤ 0 := by
    have hmem := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hS_ne hS_closed hS_conv (x k + η k • c)
    rw [← hx k] at hmem
    exact (VariationalAnalysis.mem_convexNormalCone_iff.mp hmem).2 z hz
  have hexp_nc : ⟪(x k + η k • c) - x (k + 1), z - x (k + 1)⟫_ℝ =
      -⟪x k - x (k + 1), x (k + 1) - z⟫_ℝ + η k * (⟪c, z⟫_ℝ - ⟪c, x (k + 1)⟫_ℝ) := by
    rw [show (x k + η k • c) - x (k + 1) = (x k - x (k + 1)) + η k • c by abel,
      inner_add_left, real_inner_smul_left, inner_sub_right c z (x (k + 1)),
      show z - x (k + 1) = -(x (k + 1) - z) by abel, inner_neg_right]
  have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add (x k) (x (k + 1)) z
  linarith

/-- Every linear projected gradient ascent trajectory on a closed convex subset `S ⊆ H` is Fejér
monotone with respect to the maximizer set `linearMaximizerSet S c`. -/
theorem isFejerMonotone_pga_linear [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {c : H} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g) :
    Metric.IsFejerMonotone (linearMaximizerSet S c) x := by
  rw [Metric.isFejerMonotone_iff]
  intro z hz k
  have hx_succ_mem : x (k + 1) ∈ S := hpga.mem hS_closed hS_conv (k + 1)
  have hsub_nonneg : 0 ≤ ⟪c, z⟫_ℝ - ⟪c, x (k + 1)⟫_ℝ := sub_nonneg.mpr (hz.2 _ hx_succ_mem)
  have hterm_nonneg : 0 ≤ 2 * η k * (⟪c, z⟫_ℝ - ⟪c, x (k + 1)⟫_ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two (hpga.2.1 k)) hsub_nonneg
  have henergy := pga_linear_step_energy_ineq hS_closed hS_conv hpga hz.1 k
  have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x k - x (k + 1)‖]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (x (k + 1) - z), norm_nonneg (x k - z)]

/-- Objective-value optimality for linear projected gradient ascent: if `∑ k, η k = ∞` and
`z ∈ linearMaximizerSet S c`, then `⟪c, x k⟫_ℝ → ⟪c, z⟫_ℝ` as `k → ∞`. -/
theorem tendsto_inner_pga_linear [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {c : H} {η : ℕ → ℝ}
    (hη_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, η k) atTop atTop)
    {x g : ℕ → H} (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g)
    {z : H} (hz : z ∈ linearMaximizerSet S c) :
    Tendsto (fun k ↦ ⟪c, x k⟫_ℝ) atTop (𝓝 ⟪c, z⟫_ℝ) := by
  obtain ⟨hx₀, hη_nonneg, -, hx⟩ := isPGASeq_inner_iff.mp hpga
  have hS_ne : S.Nonempty := ⟨x 0, hx₀⟩
  let d : ℕ → ℝ := fun k ↦ ⟪c, z⟫_ℝ - ⟪c, x k⟫_ℝ
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦
    sub_nonneg.mpr (hz.2 (x k) (hpga.mem hS_closed hS_conv k))
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun k ↦ by
    have hx_mem : x k ∈ S := hpga.mem hS_closed hS_conv k
    have h0 : scaledProj S (x k) c 0 = x k := by
      rw [scaledProj_zero, nearestPointProj_eq_self_of_mem hS_closed hS_conv hx_mem]
    have h1 : scaledProj S (x k) c (η k) = x (k + 1) := by
      rw [scaledProj_def, hx k]
    have hmono : ⟪c, scaledProj S (x k) c 0⟫_ℝ ≤ ⟪c, scaledProj S (x k) c (η k)⟫_ℝ :=
      monotone_inner_scaledProj hS_ne hS_closed hS_conv (x k) c (hη_nonneg k)
    rw [h0, h1] at hmono
    dsimp only [d]
    linarith
  have hd_bdd : BddBelow (range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hd_nonneg k⟩
  set L : ℝ := ⨅ k, d k
  have hd_lim : Tendsto d atTop (𝓝 L) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hd_lim hd_nonneg
  have hL_le : ∀ k, L ≤ d k := fun k ↦ ciInf_le hd_bdd k
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, η k ≤ ‖x 0 - z‖ ^ 2 / (2 * L) := fun n ↦ by
      have htel : ∑ k ∈ Finset.range n, (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) =
          ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 :=
        Finset.sum_range_sub' (fun k ↦ ‖x k - z‖ ^ 2) n
      have hterm : ∀ k ∈ Finset.range n,
          2 * L * η k ≤ ‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2 := fun k _ ↦ by
        have hen := pga_linear_step_energy_ineq hS_closed hS_conv hpga hz.1 k
        have hdk : L ≤ d (k + 1) := hL_le (k + 1)
        have hmul : 2 * η k * L ≤ 2 * η k * d (k + 1) :=
          mul_le_mul_of_nonneg_left hdk (mul_nonneg zero_le_two (hη_nonneg k))
        dsimp only [d] at hmul
        nlinarith [sq_nonneg ‖x k - x (k + 1)‖]
      have h1 : 2 * L * (∑ k ∈ Finset.range n, η k) ≤ ‖x 0 - z‖ ^ 2 := by
        calc 2 * L * (∑ k ∈ Finset.range n, η k)
            = ∑ k ∈ Finset.range n, 2 * L * η k := Finset.mul_sum _ _ _
          _ ≤ ∑ k ∈ Finset.range n, (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) :=
            Finset.sum_le_sum hterm
          _ = ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := htel
          _ ≤ ‖x 0 - z‖ ^ 2 := by nlinarith [sq_nonneg ‖x n - z‖]
      exact (le_div_iff₀' (by positivity)).mpr h1
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hη_sum (‖x 0 - z‖ ^ 2 / (2 * L) + 1)).exists
    linarith [hsum_le N]
  rw [hL_zero] at hd_lim
  have hsub := tendsto_const_nhds (x := ⟪c, z⟫_ℝ) |>.sub hd_lim
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ by dsimp only [d]; ring

private lemma mem_of_tendsto_toWeakSpace_closed_convex {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {u : ℕ → H} {z : H} (hu : ∀ k, u k ∈ S)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    z ∈ S := by
  by_contra hz_notMem
  obtain ⟨L, r, hS_lt, hr_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hz_notMem
  have heval : Tendsto (fun k ↦ L (u k)) atTop (𝓝 (L z)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) L
  have hle : L z ≤ r := le_of_tendsto' heval fun k ↦ (hS_lt (u k) (hu k)).le
  linarith

/-- Existence and uniqueness of the weak limit in `linearMaximizerSet S c` for projected subgradient
ascent on `f(z) = ⟪c, z⟫_ℝ` whenever `linearMaximizerSet S c` is nonempty and
`∑ k, η k = ∞`. -/
theorem existsUnique_tendsto_toWeakSpace_pga_linear [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) {η : ℕ → ℝ}
    (hη_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, η k) atTop atTop)
    {x g : ℕ → H} (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g) :
    ∃! xStar : H, xStar ∈ linearMaximizerSet S c ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hMc
  have hfejer := isFejerMonotone_pga_linear hS_closed hS_conv hpga
  have hval := tendsto_inner_pga_linear hS_closed hS_conv hη_sum hpga hz₀
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace ⟨z₀, hz₀⟩ fun φ hφ z hlim ↦ ?_
  have hz_memS : z ∈ S :=
    mem_of_tendsto_toWeakSpace_closed_convex hS_closed hS_conv
      (fun j ↦ hpga.mem hS_closed hS_conv (φ j)) hlim
  have hinner_z : Tendsto (fun j ↦ ⟪c, x (φ j)⟫_ℝ) atTop (𝓝 ⟪c, z⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ c)
  have hinner_z₀ : Tendsto (fun j ↦ ⟪c, x (φ j)⟫_ℝ) atTop (𝓝 ⟪c, z₀⟫_ℝ) :=
    hval.comp hφ.tendsto_atTop
  have heq_val : ⟪c, z⟫_ℝ = ⟪c, z₀⟫_ℝ := tendsto_nhds_unique hinner_z hinner_z₀
  exact ⟨hz_memS, fun y hy ↦ (hz₀.2 y hy).trans_eq heq_val.symm⟩

/-- Weak convergence of projected subgradient ascent on the linear objective `f(z) = ⟪c, z⟫_ℝ`:
if `S` is closed and convex, `linearMaximizerSet S c` is nonempty, and `∑ k, η k = ∞`, then
`{x k}` converges weakly to a point of `linearMaximizerSet S c`. -/
theorem tendsto_toWeakSpace_pga_linear [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {c : H} (hMc : (linearMaximizerSet S c).Nonempty) {η : ℕ → ℝ}
    (hη_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, η k) atTop atTop)
    {x g : ℕ → H} (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g) :
    ∃ xStar ∈ linearMaximizerSet S c,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hmem, hlim⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_pga_linear hS_closed hS_conv hMc hη_sum hpga
  exact ⟨xStar, hmem, hlim⟩

/-- Variant of `tendsto_toWeakSpace_pga_linear` expressed via `¬ Summable η`. -/
theorem tendsto_toWeakSpace_pga_linear_of_not_summable [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {c : H}
    (hMc : (linearMaximizerSet S c).Nonempty) {η : ℕ → ℝ} (hη : ¬ Summable η)
    {x g : ℕ → H} (hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) η x g) :
    ∃ xStar ∈ linearMaximizerSet S c,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  tendsto_toWeakSpace_pga_linear hS_closed hS_conv hMc
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hpga.2.1).mp hη) hpga

end LinearPGAConvergence

/-! ### Objective-Value Monotonicity and Convergence Criteria -/

section ConvexObjectiveMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-step objective monotonicity along projected subgradient ascent: `f (x k) ≤ f (x (k + 1))`
for every `k : ℕ`. -/
theorem le_eval_succ_of_isPGASeq [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) (k : ℕ) :
    f (x k) ≤ f (x (k + 1)) := by
  have hS_ne : S.Nonempty := ⟨x 0, hpga.1⟩
  have hx_mem : x k ∈ S := hpga.mem hS_closed hS_conv k
  have h0 : scaledProj S (x k) (g k) 0 = x k := by
    rw [scaledProj_zero, nearestPointProj_eq_self_of_mem hS_closed hS_conv hx_mem]
  have h1 : scaledProj S (x k) (g k) (η k) = x (k + 1) := by
    rw [scaledProj_def, hpga.2.2.2 k]
  have hinner : ⟪g k, x k⟫_ℝ ≤ ⟪g k, x (k + 1)⟫_ℝ := by
    have hm : ⟪g k, scaledProj S (x k) (g k) 0⟫_ℝ ≤ ⟪g k, scaledProj S (x k) (g k) (η k)⟫_ℝ :=
      monotone_inner_scaledProj hS_ne hS_closed hS_conv (x k) (g k) (hpga.2.1 k)
    rwa [h0, h1] at hm
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hpga.2.2.1 k) (x (k + 1))
  rw [inner_sub_right] at hsub
  linarith

/-- Objective-value monotonicity for projected subgradient ascent: the sequence `k ↦ f (x k)` is
nondecreasing on `ℕ`. -/
theorem monotone_eval_of_isPGASeq [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) :
    Monotone (fun k ↦ f (x k)) :=
  monotone_nat_of_le_succ (le_eval_succ_of_isPGASeq hS_closed hS_conv hpga)

/-- If `f` is bounded above on the closed convex set `S`, then the objective values `f (x k)` along
any projected subgradient ascent trajectory converge to a finite real limit. -/
theorem exists_tendsto_eval_of_isPGASeq_bddAbove [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) (hbdd : BddAbove (f '' S)) :
    ∃ l : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 l) := by
  have hmono := monotone_eval_of_isPGASeq hS_closed hS_conv hpga
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_range : BddAbove (range fun k ↦ f (x k)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM ⟨x k, hpga.mem hS_closed hS_conv k, rfl⟩
  exact ⟨⨆ k, f (x k), tendsto_atTop_ciSup hmono hbdd_range⟩

/-- On a compact convex set `S ⊆ H`, if `f` is continuous on `S`, then `f (x k)` converges to a
finite real limit along any projected subgradient ascent trajectory. -/
theorem exists_tendsto_eval_of_isPGASeq_isCompact [CompleteSpace H] {S : Set H}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_cont : ContinuousOn f S)
    {η : ℕ → ℝ} {x g : ℕ → H} (hpga : IsPGASeq S f η x g) :
    ∃ l : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 l) :=
  exists_tendsto_eval_of_isPGASeq_bddAbove hS_comp.isClosed hS_conv hpga
    (hS_comp.image_of_continuousOn hf_cont).bddAbove

/-- In a finite-dimensional real Hilbert space, if `S` is closed, convex, and bounded and `f` is
continuous on `S`, then `f (x k)` converges along any projected subgradient ascent trajectory. -/
theorem exists_tendsto_eval_of_isPGASeq_isBounded_finiteDimensional [FiniteDimensional ℝ H]
    {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S)
    {f : H → ℝ} (hf_cont : ContinuousOn f S) {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) :
    ∃ l : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 l) :=
  exists_tendsto_eval_of_isPGASeq_isCompact
    (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd) hS_conv hf_cont hpga

end ConvexObjectiveMonotonicity

end Papers.arxiv_2511_00741
