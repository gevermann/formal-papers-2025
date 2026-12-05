module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Core Definitions, Convexity Properties, Gap Functions, and Algorithm Trajectories

Core domain definitions, convexity and subdifferential properties, dual and modified dual gap
functions, the one-step Polyak feasibility decrease lemma, and pathwise definitions of the
Random Feasibility Steps, Modified Stochastic Korpelevich, and Modified Stochastic Popov methods.

## Main declarations

- `constraintSet`, `feasibleSet`: functional level-set intersection `X = ⋂ a, {x | g a x ≤ 0}`
  and overall feasible domain `S = X ∩ Y`.
- `continuous_of_convexOn_univ`, `hilbertSubdiff_nonempty_of_continuous`,
  `mem_hilbertSubdiff_of_max_zero_pos`, `subgrad_ne_zero_of_pos_of_feasible`,
  `exists_subgrad_bound_of_bounded`, `exists_uniform_subgrad_bound_of_finite`: continuity,
  subdifferential nonemptiness, and subgradient bounds for convex constraint functions.
- `boundedOpConst`, `norm_le_boundedOpConst`, `infDist_eq_norm_sub_metricProj`,
  `infDist_sq_eq_norm_sub_metricProj_sq`: uniform norm bound `B` on `F` over bounded `Y` and
  squared distance to a closed convex set via `Optimization.metricProj`.
- `dualGap`, `modDualGap`, `infeasTermPaper`, `infeasTerm`, `weightedAvg`, `projectedWeightedAvg`:
  dual gap `G`, modified dual gap `Ĝ`, infeasibility violation terms, and weighted averages.
- `polyakFeasStep`, `polyak_feas_one_step`: one-step Polyak feasibility decrease lemma.
- `feasStep`, `feasIter`, `korpelevichU`, `korpelevichV`, `korpelevichX`,
  `popovU`, `popovV`, `popovX`: pathwise iterates of Algorithms 1, 2, and 3.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 2: `\eqref{VI_problem}`, `\label{asum_monotone}`.
- Section 3: `\label{algo_Kor_method}`, `\eqref{errors}`.
- Section 4: `\label{lemma:basiter}`, `\label{algo_proj_steps}`.
- Section 5: `\eqref{bounded_map_eq}`, `\eqref{dg_gap}`,
  `\eqref{mod_dual_gp}`, `\eqref{avg_pt}`, `\eqref{inf_rel}` (where `infeasTerm` takes the absolute
  value inside the supremum over `S`; see `Papers/arxiv_2509_12613/README.md`).
- Section 6: `\label{algo_Popov_method}`, `\eqref{error_Popov}`.
-/

public section

open Set BigOperators Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section ConstraintAndFeasibleSets

variable {H : Type*} {α : Type*}

/-- The intersection `X = ⋂ a, {x | g a x ≤ 0}` of the nonpositive level sets of `g`. -/
def constraintSet (g : α → H → ℝ) : Set H :=
  ⋂ a, {x | g a x ≤ 0}

/-- Definitional unfolding of `constraintSet`. -/
theorem constraintSet_def (g : α → H → ℝ) :
    constraintSet g = ⋂ a, {x | g a x ≤ 0} := by
  unfold constraintSet; rfl

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
theorem mem_constraintSet_iff {g : α → H → ℝ} {x : H} :
    x ∈ constraintSet g ↔ ∀ a, g a x ≤ 0 := by
  simp [constraintSet_def]

/-- The feasible set `S = X ∩ Y` of the variational inequality problem. -/
def feasibleSet (Y : Set H) (g : α → H → ℝ) : Set H :=
  constraintSet g ∩ Y

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (Y : Set H) (g : α → H → ℝ) :
    feasibleSet Y g = constraintSet g ∩ Y := by
  unfold feasibleSet; rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {Y : Set H} {g : α → H → ℝ} {x : H} :
    x ∈ feasibleSet Y g ↔ (∀ a, g a x ≤ 0) ∧ x ∈ Y := by
  simp [feasibleSet_def]

/-- `feasibleSet Y g` is contained in `constraintSet g`. -/
theorem feasibleSet_subset_constraintSet (Y : Set H) (g : α → H → ℝ) :
    feasibleSet Y g ⊆ constraintSet g :=
  inter_subset_left

/-- `feasibleSet Y g` is contained in `Y`. -/
theorem feasibleSet_subset_base (Y : Set H) (g : α → H → ℝ) :
    feasibleSet Y g ⊆ Y :=
  inter_subset_right

end ConstraintAndFeasibleSets

section TopologicalAndConvexSets

/-- If each `g a` is continuous, then `constraintSet g` is closed. -/
theorem isClosed_constraintSet_of_continuous {H α : Type*} [TopologicalSpace H]
    {g : α → H → ℝ} (hcont : ∀ a, Continuous (g a)) : IsClosed (constraintSet g) := by
  rw [constraintSet_def]
  exact isClosed_iInter fun a ↦ isClosed_le (hcont a) continuous_const

/-- Under closed `Y` and continuous `g a`, `feasibleSet Y g` is closed. -/
theorem isClosed_feasibleSet_of_continuous {H α : Type*} [TopologicalSpace H]
    {Y : Set H} {g : α → H → ℝ} (hY : IsClosed Y) (hcont : ∀ a, Continuous (g a)) :
    IsClosed (feasibleSet Y g) :=
  (isClosed_constraintSet_of_continuous hcont).inter hY

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any globally convex real-valued function on a finite-dimensional real normed space is
continuous. -/
theorem continuous_of_convexOn_univ [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  hf.locallyLipschitz.continuous

/-- The positive part `x ↦ max (f x) 0` of a convex function is convex. -/
theorem convexOn_max_zero {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ s (fun x ↦ max (f x) 0) :=
  hf.sup (convexOn_const 0 hf.1)

/-- If each `g a` is convex on `Set.univ`, then `constraintSet g` is convex. -/
theorem convex_constraintSet {α : Type*} {g : α → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ Set.univ (g a)) : Convex ℝ (constraintSet g) := by
  rw [constraintSet_def]
  refine convex_iInter fun a x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ ?_
  have hineq := (hconv a).2 (Set.mem_univ x) (Set.mem_univ y) hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hineq
  exact hineq.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc₁ hx)
    (mul_nonpos_of_nonneg_of_nonpos hc₂ hy))

/-- Under convex `Y` and convex `g a`, `feasibleSet Y g` is convex. -/
theorem convex_feasibleSet {α : Type*} {Y : Set E} {g : α → E → ℝ}
    (hY : Convex ℝ Y) (hconv : ∀ a, ConvexOn ℝ Set.univ (g a)) :
    Convex ℝ (feasibleSet Y g) :=
  (convex_constraintSet hconv).inter hY

end TopologicalAndConvexSets

section SubdifferentialProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a complete real inner product space, every continuous globally convex real function has
a nonempty Hilbert subdifferential at every point. -/
theorem hilbertSubdiff_nonempty_of_continuous [CompleteSpace H] {f : H → ℝ}
    (hfcont : Continuous f) (hfconv : ConvexOn ℝ Set.univ f) (x : H) :
    (Optimization.hilbertSubdiff f x).Nonempty := by
  let strictEpi : Set (H × ℝ) := {p | f p.1 < p.2}
  have hconv : Convex ℝ strictEpi := by
    intro p hp q hq a b ha hb hab
    have hineq := hfconv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hineq
    have hp0 : f p.1 < p.2 := hp
    have hq0 : f q.1 < q.2 := hq
    change f (a • p.1 + b • q.1) < a * p.2 + b * q.2
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq0
    · have h1 : a * f p.1 < a * p.2 := mul_lt_mul_of_pos_left hp0 ha_pos
      have h2 : b * f q.1 ≤ b * q.2 := mul_le_mul_of_nonneg_left hq0.le hb
      linarith
  have hopen : IsOpen strictEpi :=
    isOpen_lt (hfcont.comp continuous_fst) continuous_snd
  have hx_not : (x, f x) ∉ strictEpi := by simp [strictEpi]
  obtain ⟨φ, hsep⟩ := geometric_hahn_banach_point_open hconv hopen hx_not
  have h01_pos : 0 < φ (0, 1) := by
    have hmem1 : (x, f x + 1) ∈ strictEpi := by simp [strictEpi]
    have hlt := hsep (x, f x + 1) hmem1
    have hadd : (x, f x + 1) = (x, f x) + (0, (1 : ℝ)) := by ext <;> simp
    rw [hadd, map_add] at hlt
    linarith
  let c : ℝ := φ (0, 1)
  let lin : H →L[ℝ] ℝ :=
    { toFun := fun v ↦ -φ (v, 0) / c
      map_add' := fun v w ↦ by
        have hadd : (v + w, (0 : ℝ)) = (v, 0) + (w, 0) := by ext <;> simp
        rw [hadd, map_add]; ring
      map_smul' := fun r v ↦ by
        have hsm : (r • v, (0 : ℝ)) = r • (v, (0 : ℝ)) := by ext <;> simp
        rw [hsm, map_smul, smul_eq_mul, RingHom.id_apply]; ring
      cont := by
        have hpair : Continuous (fun v : H ↦ (v, (0 : ℝ))) :=
          continuous_id.prodMk continuous_const
        exact ((φ.continuous.comp hpair).neg).div_const c }
  let d : H := (InnerProductSpace.toDual ℝ H).symm lin
  refine ⟨d, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  have hle_φ : φ (x, f x) ≤ φ (y, f y) := by
    have h_eps : ∀ ε : ℝ, 0 < ε → φ (x, f x) < φ (y, f y) + ε * c := fun ε hε ↦ by
      have hmem : (y, f y + ε) ∈ strictEpi := by simp [strictEpi, hε]
      have hlt := hsep (y, f y + ε) hmem
      have hsplit : (y, f y + ε) = (y, f y) + ε • (0, (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul] at hlt
      exact hlt
    by_contra hgt
    push Not at hgt
    set ε : ℝ := (φ (x, f x) - φ (y, f y)) / (2 * c)
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two h01_pos)
    have hbad := h_eps ε hε
    have hmul : ε * c = (φ (x, f x) - φ (y, f y)) / 2 := by
      dsimp [ε]
      have hc : c ≠ 0 := h01_pos.ne'
      field_simp
    linarith
  have hd_eq : ⟪d, y - x⟫_ℝ = -φ (y - x, 0) / c := by
    rw [← InnerProductSpace.toDual_apply_apply]
    simp only [d, lin, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
  have hdiff : (y, f y) - (x, f x) = (y - x, 0) + (f y - f x) • (0, (1 : ℝ)) := by
    ext <;> simp
  have hφ_sub : 0 ≤ φ ((y, f y) - (x, f x)) := by
    rw [map_sub]
    linarith
  rw [hdiff, map_add, map_smul, smul_eq_mul] at hφ_sub
  have hc_pos : 0 < c := h01_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  rw [hd_eq]
  have hdiv : 0 ≤ (φ (y - x, 0) + (f y - f x) * c) / c := div_nonneg hφ_sub hc_pos.le
  calc f x + (-φ (y - x, 0) / c)
      = f y - (φ (y - x, 0) + (f y - f x) * c) / c := by field_simp; ring
    _ ≤ f y := sub_le_self _ hdiv

/-- At a point `x` where `0 < g x`, every Hilbert subgradient of `fun y ↦ max (g y) 0` at `x`
is also a Hilbert subgradient of `g` at `x` whenever `g` is continuous and convex. -/
theorem mem_hilbertSubdiff_of_max_zero_pos {g : H → ℝ} (hgcont : Continuous g)
    (hgconv : ConvexOn ℝ Set.univ g) {x d : H} (hx : 0 < g x)
    (hd : d ∈ Optimization.hilbertSubdiff (fun y ↦ max (g y) 0) x) :
    d ∈ Optimization.hilbertSubdiff g x := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hd ⊢
  intro y
  have hcont_seg : Continuous (fun t : ℝ ↦ g (x + t • (y - x))) :=
    hgcont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hpos_near : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g (x + t • (y - x)) :=
    (isOpen_lt continuous_const hcont_seg).mem_nhds (by simpa using hx)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hpos_near
  set t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_ball : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hgt : 0 < g (x + t • (y - x)) := hδ ht_ball
  have hsub := hd (x + t • (y - x))
  rw [max_eq_left hx.le, max_eq_left hgt.le, add_sub_cancel_left, real_inner_smul_right] at hsub
  have hconv_seg := hgconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv_seg
  have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by module
  rw [hcomb] at hconv_seg
  have hmul : t * (g x + ⟪d, y - x⟫_ℝ) ≤ t * g y := by linarith
  exact (mul_le_mul_iff_right₀ ht_pos).mp hmul

/-- If `xStar ∈ feasibleSet Y g` and `0 < max (g a z) 0`, then any subgradient of
`fun y ↦ max (g a y) 0` at `z` is nonzero. -/
theorem subgrad_ne_zero_of_pos_of_feasible {α : Type*} {Y : Set H} {g : α → H → ℝ} {a : α}
    {z xStar d : H} (hxStar : xStar ∈ feasibleSet Y g) (hpos : 0 < max (g a z) 0)
    (hd : d ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z) : d ≠ 0 := by
  intro hd0
  rw [Optimization.mem_hilbertSubdiff_iff] at hd
  have h := hd xStar
  rw [hd0, inner_zero_left, add_zero] at h
  have hxS : max (g a xStar) 0 = 0 :=
    max_eq_right ((mem_feasibleSet_iff.mp hxStar).1 a)
  linarith

/-- On a bounded set `Y` in a finite-dimensional real inner product space, any convex function
`g : H → ℝ` has uniformly bounded subgradients over `Y`. -/
theorem exists_subgrad_bound_of_bounded [FiniteDimensional ℝ H] {Y : Set H}
    (hYbnd : Bornology.IsBounded Y) {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∃ M_g > 0, ∀ x ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff g x, ‖d‖ ≤ M_g := by
  have hgcont : Continuous g := continuous_of_convexOn_univ hg
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · obtain ⟨R, hYR⟩ := hYbnd.subset_closedBall y₀
    have hcomp : IsCompact (Metric.closedBall y₀ (R + 1)) := isCompact_closedBall y₀ (R + 1)
    have hR : 0 ≤ R := by
      have h0 := Metric.mem_closedBall.mp (hYR hy₀)
      linarith [dist_self y₀]
    have hne : (Metric.closedBall y₀ (R + 1)).Nonempty :=
      ⟨y₀, Metric.mem_closedBall_self (by linarith)⟩
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hgcont.continuousOn
    refine ⟨max (2 * M) 1, lt_max_of_lt_right zero_lt_one, fun x hx d hd ↦ ?_⟩
    rcases eq_or_ne d 0 with rfl | hd_ne
    · simp [(le_max_right (2 * M) 1).trans' zero_le_one]
    · have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      set z : H := x + (‖d‖⁻¹) • d
      have hz_mem : z ∈ Metric.closedBall y₀ (R + 1) := by
        have hdist_x : dist x y₀ ≤ R := Metric.mem_closedBall.mp (hYR hx)
        have hdist_zx : dist z x ≤ 1 := by
          rw [dist_eq_norm, show z - x = (‖d‖⁻¹) • d by simp [z], norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hdn_pos.le), inv_mul_cancel₀ hdn_pos.ne']
        exact Metric.mem_closedBall.mpr ((dist_triangle z x y₀).trans (by linarith))
      have hx_mem : x ∈ Metric.closedBall y₀ (R + 1) := by
        have hdist_x : dist x y₀ ≤ R := Metric.mem_closedBall.mp (hYR hx)
        exact Metric.mem_closedBall.mpr (by linarith)
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp hd z
      rw [show z - x = (‖d‖⁻¹) • d by simp [z], real_inner_smul_right,
        real_inner_self_eq_norm_sq, show ‖d‖⁻¹ * ‖d‖ ^ 2 = ‖d‖ by field_simp] at hsub
      have hgx : |g x| ≤ M := hM x hx_mem
      have hgz : |g z| ≤ M := hM z hz_mem
      have h1 : ‖d‖ ≤ g z - g x := by linarith
      have h2 : g z - g x ≤ 2 * M := by linarith [(abs_le.mp hgx).1, (abs_le.mp hgz).2]
      exact (h1.trans h2).trans (le_max_left _ _)

/-- For a finite index type `α`, Assumption 1 and Assumption 2 in finite dimensions imply a
uniform subgradient norm bound `M_g > 0` across all `a : α` and `x ∈ Y`. -/
theorem exists_uniform_subgrad_bound_of_finite [FiniteDimensional ℝ H] {α : Type*} [Finite α]
    {Y : Set H} (hYbnd : Bornology.IsBounded Y) {g : α → H → ℝ}
    (hg : ∀ a, ConvexOn ℝ Set.univ (g a)) :
    ∃ M_g > 0, ∀ a, ∀ x ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) x, ‖d‖ ≤ M_g := by
  classical
  have hsingle : ∀ a : α, ∃ M > 0, ∀ x ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) x, ‖d‖ ≤ M :=
    fun a ↦ exists_subgrad_bound_of_bounded hYbnd (hg a)
  choose M hMpos hMbd using hsingle
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨1, zero_lt_one, fun a ↦ (hα.false a).elim⟩
  · have : Fintype α := Fintype.ofFinite α
    have : Nonempty α := hα
    obtain ⟨a₀⟩ := hα
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty M
    refine ⟨Mmax, lt_of_lt_of_le (hMpos a₀) (Finset.le_sup' M (Finset.mem_univ a₀)),
      fun a x hx d hd ↦ (hMbd a x hx d hd).trans (Finset.le_sup' M (Finset.mem_univ a))⟩

end SubdifferentialProperties

section DistanceAndOperatorBounds

/-- Uniform norm bound constant `B = L * √D + M + ‖F xref‖` for `F` on `Y`. -/
def boundedOpConst {H : Type*} [NormedAddCommGroup H] (F : H → H) (L M D : ℝ) (xref : H) : ℝ :=
  L * Real.sqrt D + M + ‖F xref‖

/-- Definitional unfolding of `boundedOpConst`. -/
theorem boundedOpConst_def {H : Type*} [NormedAddCommGroup H] (F : H → H) (L M D : ℝ)
    (xref : H) :
    boundedOpConst F L M D xref = L * Real.sqrt D + M + ‖F xref‖ := by
  unfold boundedOpConst; rfl

/-- `boundedOpConst` is nonnegative whenever `0 ≤ L` and `0 ≤ M`. -/
theorem boundedOpConst_nonneg {H : Type*} [NormedAddCommGroup H] (F : H → H) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (D : ℝ) (xref : H) : 0 ≤ boundedOpConst F L M D xref := by
  rw [boundedOpConst_def]
  have h1 : 0 ≤ L * Real.sqrt D := mul_nonneg hL (Real.sqrt_nonneg D)
  have h2 : 0 ≤ ‖F xref‖ := norm_nonneg _
  linarith

/-- Under diameter bound `‖x - y‖ ^ 2 ≤ D` on `Y` and operator growth
`‖F x - F y‖ ≤ L * ‖x - y‖ + M`, we have `‖F x‖ ≤ boundedOpConst F L M D xref` for all `x ∈ Y`. -/
theorem norm_le_boundedOpConst {H : Type*} [NormedAddCommGroup H] {Y : Set H} {F : H → H}
    {L M D : ℝ} {xref : H} (hL : 0 ≤ L) (hxref : xref ∈ Y)
    (hdiam : ∀ x ∈ Y, ∀ y ∈ Y, ‖x - y‖ ^ 2 ≤ D)
    (hgrowth : ∀ x ∈ Y, ∀ y ∈ Y, ‖F x - F y‖ ≤ L * ‖x - y‖ + M)
    {x : H} (hx : x ∈ Y) :
    ‖F x‖ ≤ boundedOpConst F L M D xref := by
  have hnorm_le : ‖x - xref‖ ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (hdiam x hx xref hxref)
  have htri : ‖F x‖ ≤ ‖F x - F xref‖ + ‖F xref‖ := by
    simpa [sub_add_cancel] using norm_add_le (F x - F xref) (F xref)
  have hgr := hgrowth x hx xref hxref
  have hmul : L * ‖x - xref‖ ≤ L * Real.sqrt D := mul_le_mul_of_nonneg_left hnorm_le hL
  rw [boundedOpConst_def]
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pythagorean descent inequality for `Optimization.metricProj`:
`‖metricProj Z u - x‖ ^ 2 ≤ ‖u - x‖ ^ 2 - ‖u - metricProj Z u‖ ^ 2` for every `x ∈ Z`. -/
theorem norm_metricProj_sub_sq_add_norm_sq_le {Z : Set H} (hZne : Z.Nonempty) (hZcl : IsClosed Z)
    (hZconv : Convex ℝ Z) (u : H) {x : H} (hx : x ∈ Z) :
    ‖Optimization.metricProj Z u - x‖ ^ 2 ≤
      ‖u - x‖ ^ 2 - ‖u - Optimization.metricProj Z u‖ ^ 2 := by
  set p := Optimization.metricProj Z u
  have hin : ⟪u - p, x - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hZne hZcl hZconv u hx
  have hexp :
      ‖u - x‖ ^ 2 = ‖u - p‖ ^ 2 - 2 * ⟪u - p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
    rw [show u - x = (u - p) - (x - p) by abel, norm_sub_sq_real]
  rw [norm_sub_rev p x]
  linarith

/-- Distance from a point `x` to a nonempty closed convex set `S` equals `‖x - metricProj S x‖`. -/
theorem infDist_eq_norm_sub_metricProj {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSconv : Convex ℝ S) (x : H) :
    Metric.infDist x S = ‖x - Optimization.metricProj S x‖ := by
  rw [Metric.infDist_eq_iInf,
    Optimization.metricProj_eq_hilbertProjection hSne hScl hSconv x,
    GameTheory.norm_sub_hilbertProjection_eq_iInf S hSne hScl.isComplete hSconv x]
  simp only [dist_eq_norm]

/-- Squared distance to a nonempty closed convex set `S` equals `‖x - metricProj S x‖ ^ 2`. -/
theorem infDist_sq_eq_norm_sub_metricProj_sq {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSconv : Convex ℝ S) (x : H) :
    Metric.infDist x S ^ 2 = ‖x - Optimization.metricProj S x‖ ^ 2 := by
  rw [infDist_eq_norm_sub_metricProj hSne hScl hSconv x]

end DistanceAndOperatorBounds

section DualGapAndInfeasibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dual gap function `G(y) = sup_{x ∈ S} ⟨F(x), y - x⟩`. -/
def dualGap (S : Set H) (F : H → H) (y : H) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, r = ⟪F x, y - x⟫_ℝ}

/-- Definitional unfolding of `dualGap`. -/
theorem dualGap_def (S : Set H) (F : H → H) (y : H) :
    dualGap S F y = sSup {r : ℝ | ∃ x ∈ S, r = ⟪F x, y - x⟫_ℝ} := by
  unfold dualGap; rfl

/-- Modified dual gap function `Ĝ(y) = |G(y)|`. -/
def modDualGap (S : Set H) (F : H → H) (y : H) : ℝ :=
  |dualGap S F y|

/-- Definitional unfolding of `modDualGap`. -/
theorem modDualGap_def (S : Set H) (F : H → H) (y : H) :
    modDualGap S F y = |dualGap S F y| := by
  unfold modDualGap; rfl

/-- Nonnegativity of `modDualGap`. -/
theorem modDualGap_nonneg (S : Set H) (F : H → H) (y : H) : 0 ≤ modDualGap S F y :=
  abs_nonneg _

/-- Paper infeasibility violation term `V(xHat) = |sup_{x ∈ S} ⟨F(x), xHat - xTil⟩|`
(relation `\eqref{inf_rel}` in the source). -/
def infeasTermPaper (S : Set H) (F : H → H) (xHat xTil : H) : ℝ :=
  |sSup {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat - xTil⟫_ℝ}|

/-- Definitional unfolding of `infeasTermPaper`. -/
theorem infeasTermPaper_def (S : Set H) (F : H → H) (xHat xTil : H) :
    infeasTermPaper S F xHat xTil =
      |sSup {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat - xTil⟫_ℝ}| := by
  unfold infeasTermPaper; rfl

/-- Repaired infeasibility violation term `sup_{x ∈ S} |⟨F(x), xHat - xTil⟩|`, taking the
absolute value inside the supremum so the triangle inequality holds in `\eqref{inf_rel}`. -/
def infeasTerm (S : Set H) (F : H → H) (xHat xTil : H) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫_ℝ|}

/-- Definitional unfolding of `infeasTerm`. -/
theorem infeasTerm_def (S : Set H) (F : H → H) (xHat xTil : H) :
    infeasTerm S F xHat xTil = sSup {r : ℝ | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫_ℝ|} := by
  unfold infeasTerm; rfl

/-- `weightedAvg T γ x = (∑ k ∈ Icc 1 T, γ k)⁻¹ • ∑ k ∈ Icc 1 T, γ k • x k`. -/
def weightedAvg (T : ℕ) (γ : ℕ → ℝ) (x : ℕ → H) : H :=
  (∑ k ∈ Finset.Icc 1 T, γ k)⁻¹ • ∑ k ∈ Finset.Icc 1 T, γ k • x k

/-- Definitional unfolding of `weightedAvg`. -/
theorem weightedAvg_def (T : ℕ) (γ : ℕ → ℝ) (x : ℕ → H) :
    weightedAvg T γ x = (∑ k ∈ Finset.Icc 1 T, γ k)⁻¹ • ∑ k ∈ Finset.Icc 1 T, γ k • x k := by
  unfold weightedAvg; rfl

/-- `projectedWeightedAvg S T γ x` averages `metricProj S (x k)` with weights `γ k`. -/
def projectedWeightedAvg [CompleteSpace H] (S : Set H) (T : ℕ) (γ : ℕ → ℝ) (x : ℕ → H) : H :=
  weightedAvg T γ (fun k ↦ Optimization.metricProj S (x k))

/-- Definitional unfolding of `projectedWeightedAvg`. -/
theorem projectedWeightedAvg_def [CompleteSpace H] (S : Set H) (T : ℕ) (γ : ℕ → ℝ)
    (x : ℕ → H) :
    projectedWeightedAvg S T γ x =
      weightedAvg T γ (fun k ↦ Optimization.metricProj S (x k)) := by
  unfold projectedWeightedAvg; rfl

/-- A weighted average with nonnegative weights summing to a positive scalar preserves convex set
membership. -/
theorem weightedAvg_mem_of_convex {C : Set H} (hC : Convex ℝ C) {T : ℕ} {γ : ℕ → ℝ}
    {x : ℕ → H} (hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k)
    (hγ_sum : 0 < ∑ k ∈ Finset.Icc 1 T, γ k) (hx : ∀ k ∈ Finset.Icc 1 T, x k ∈ C) :
    weightedAvg T γ x ∈ C := by
  rw [weightedAvg_def]
  let w : ℕ → ℝ := fun k ↦ γ k / ∑ j ∈ Finset.Icc 1 T, γ j
  have hw_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ w k := fun k hk ↦
    div_nonneg (hγ_nonneg k hk) hγ_sum.le
  have hw_sum : ∑ k ∈ Finset.Icc 1 T, w k = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hγ_sum.ne'
  have hmem := hC.sum_mem hw_nonneg hw_sum hx
  convert hmem using 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [w, div_eq_inv_mul, smul_smul]

/-- The projected weighted average lies in `S` when `S` is nonempty, closed, and convex. -/
theorem projectedWeightedAvg_mem [CompleteSpace H] {S : Set H} (hSne : S.Nonempty)
    (hScl : IsClosed S) (hSconv : Convex ℝ S) {T : ℕ} {γ : ℕ → ℝ} (x : ℕ → H)
    (hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k)
    (hγ_sum : 0 < ∑ k ∈ Finset.Icc 1 T, γ k) :
    projectedWeightedAvg S T γ x ∈ S :=
  weightedAvg_mem_of_convex hSconv hγ_nonneg hγ_sum
    fun k _ ↦ Optimization.metricProj_mem hSne hScl hSconv (x k)

/-- Boundedness of `F` and `S` ensures `BddAbove` for `dualGap S F y`. -/
theorem dualGap_bddAbove_of_bounded {S : Set H} {F : H → H} {B R : ℝ}
    (hF : ∀ x ∈ S, ‖F x‖ ≤ B) (hS : ∀ x ∈ S, ‖x‖ ≤ R) (y : H) :
    BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, y - x⟫_ℝ} := by
  refine ⟨max B 0 * (‖y‖ + max R 0), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  calc ⟪F x, y - x⟫_ℝ
      ≤ ‖F x‖ * ‖y - x‖ := real_inner_le_norm _ _
    _ ≤ max B 0 * (‖y‖ + max R 0) := by
        refine mul_le_mul ((hF x hx).trans (le_max_left _ _)) ?_ (norm_nonneg _)
          (le_max_right _ _)
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ ‖y‖ + max R 0 := add_le_add le_rfl ((hS x hx).trans (le_max_left _ _))

/-- Boundedness of `F` on `S` ensures `BddAbove` for `infeasTerm S F xHat xTil`. -/
theorem infeasTerm_bddAbove_of_bounded {S : Set H} {F : H → H} {B : ℝ}
    (hF : ∀ x ∈ S, ‖F x‖ ≤ B) (xHat xTil : H) :
    BddAbove {r : ℝ | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫_ℝ|} := by
  refine ⟨max B 0 * ‖xHat - xTil‖, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  calc |⟪F x, xHat - xTil⟫_ℝ|
      ≤ ‖F x‖ * ‖xHat - xTil‖ := abs_real_inner_le_norm _ _
    _ ≤ max B 0 * ‖xHat - xTil‖ :=
        mul_le_mul_of_nonneg_right ((hF x hx).trans (le_max_left _ _)) (norm_nonneg _)

/-- Upper bound `⟪F x, y - x⟫_ℝ ≤ dualGap S F y` when `x ∈ S` and the gap set is bounded above. -/
theorem le_dualGap_of_mem {S : Set H} {F : H → H} {y : H}
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, y - x⟫_ℝ}) {x : H} (hx : x ∈ S) :
    ⟪F x, y - x⟫_ℝ ≤ dualGap S F y :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound `dualGap S F y ≤ c` from a uniform pointwise bound on `S`. -/
theorem dualGap_le_of_forall {S : Set H} (hSne : S.Nonempty) {F : H → H} {y : H} {c : ℝ}
    (hle : ∀ x ∈ S, ⟪F x, y - x⟫_ℝ ≤ c) : dualGap S F y ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hSne
  exact csSup_le ⟨⟪F x₀, y - x₀⟫_ℝ, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hle x hx

/-- For `y ∈ S`, the dual gap is nonnegative (when bounded above). -/
theorem dualGap_nonneg_of_mem {S : Set H} {F : H → H} {y : H} (hy : y ∈ S)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, y - x⟫_ℝ}) :
    0 ≤ dualGap S F y := by
  have h0 := le_dualGap_of_mem hbdd hy
  simpa using h0

/-- For `x ∈ S` with bounded dual-gap set, `dualGap S F x = 0` iff `x` is a Minty solution. -/
theorem dualGap_eq_zero_iff_minty {S : Set H} {F : H → H} {x : H} (hx : x ∈ S)
    (hbdd : BddAbove {r : ℝ | ∃ z ∈ S, r = ⟪F z, x - z⟫_ℝ}) :
    dualGap S F x = 0 ↔ ∀ z ∈ S, 0 ≤ ⟪F z, z - x⟫_ℝ := by
  constructor
  · intro h0 z hz
    have hle := le_dualGap_of_mem hbdd hz
    rw [h0] at hle
    have hneg : z - x = -(x - z) := by abel
    rw [hneg, inner_neg_right]
    linarith
  · intro hminty
    apply le_antisymm
    · refine dualGap_le_of_forall ⟨x, hx⟩ fun z hz ↦ ?_
      have hz' := hminty z hz
      have hneg : x - z = -(z - x) := by abel
      rw [hneg, inner_neg_right]
      linarith
    · exact dualGap_nonneg_of_mem hx hbdd

/-- When `S` is convex and `F` is monotone and continuous on `S`, `dualGap S F x = 0` for `x ∈ S`
is equivalent to solving `VI(S, F)`. -/
theorem dualGap_eq_zero_iff_isVariationalInequalitySol {S : Set H} (hSconv : Convex ℝ S)
    {F : H → H} (hmono : GameTheory.IsMonotoneOperatorOn S F) (hcont : ContinuousOn F S)
    {x : H} (hx : x ∈ S) (hbdd : BddAbove {r : ℝ | ∃ z ∈ S, r = ⟪F z, x - z⟫_ℝ}) :
    dualGap S F x = 0 ↔ GameTheory.IsVariationalInequalitySol S F x := by
  rw [dualGap_eq_zero_iff_minty hx hbdd,
    GameTheory.isVariationalInequalitySol_iff_minty hSconv hmono hcont]
  simp [hx]

/-- If `x ∈ S` is a Minty solution, then `modDualGap S F x = 0`. -/
theorem modDualGap_eq_zero_of_minty {S : Set H} {F : H → H} {x : H} (hx : x ∈ S)
    (hbdd : BddAbove {r : ℝ | ∃ z ∈ S, r = ⟪F z, x - z⟫_ℝ})
    (hminty : ∀ z ∈ S, 0 ≤ ⟪F z, z - x⟫_ℝ) :
    modDualGap S F x = 0 := by
  rw [modDualGap_def, (dualGap_eq_zero_iff_minty hx hbdd).mpr hminty, abs_zero]

/-- Nonnegativity of `infeasTerm`. -/
theorem infeasTerm_nonneg {S : Set H} (hSne : S.Nonempty) (F : H → H) (xHat xTil : H)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫_ℝ|}) :
    0 ≤ infeasTerm S F xHat xTil := by
  obtain ⟨x₀, hx₀⟩ := hSne
  exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)

/-- `infeasTermPaper` is bounded above by `infeasTerm`. -/
theorem infeasTermPaper_le_infeasTerm {S : Set H} (hSne : S.Nonempty) (F : H → H)
    (xHat xTil : H) (hbdd : BddAbove {r : ℝ | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫_ℝ|}) :
    infeasTermPaper S F xHat xTil ≤ infeasTerm S F xHat xTil := by
  obtain ⟨x₀, hx₀⟩ := hSne
  rw [infeasTermPaper_def, abs_le]
  constructor
  · have h1 : -|⟪F x₀, xHat - xTil⟫_ℝ| ≤ ⟪F x₀, xHat - xTil⟫_ℝ := neg_abs_le _
    have h2 : |⟪F x₀, xHat - xTil⟫_ℝ| ≤ infeasTerm S F xHat xTil :=
      le_csSup hbdd ⟨x₀, hx₀, rfl⟩
    have hbdd_raw : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat - xTil⟫_ℝ} := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M, fun r hr ↦ ?_⟩
      rcases hr with ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans (hM ⟨x, hx, rfl⟩)
    have h3 : ⟪F x₀, xHat - xTil⟫_ℝ ≤ sSup {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat - xTil⟫_ℝ} :=
      le_csSup hbdd_raw ⟨x₀, hx₀, rfl⟩
    linarith
  · refine csSup_le ⟨⟪F x₀, xHat - xTil⟫_ℝ, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ ?_
    rw [hr]
    exact (le_abs_self _).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- `infeasTerm S F xHat xTil ≤ B * ‖xHat - xTil‖` when `‖F x‖ ≤ B` on `S`. -/
theorem infeasTerm_le_mul_norm {S : Set H} (hSne : S.Nonempty) {F : H → H} {B : ℝ}
    (hF : ∀ x ∈ S, ‖F x‖ ≤ B) (xHat xTil : H) :
    infeasTerm S F xHat xTil ≤ B * ‖xHat - xTil‖ := by
  obtain ⟨x₀, hx₀⟩ := hSne
  refine csSup_le ⟨|⟪F x₀, xHat - xTil⟫_ℝ|, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ ?_
  rw [hr]
  calc |⟪F x, xHat - xTil⟫_ℝ|
      ≤ ‖F x‖ * ‖xHat - xTil‖ := abs_real_inner_le_norm _ _
    _ ≤ B * ‖xHat - xTil‖ := mul_le_mul_of_nonneg_right (hF x hx) (norm_nonneg _)

/-- Triangle bound for the distance between `weightedAvg` and `projectedWeightedAvg`:
`‖weightedAvg T γ x - projectedWeightedAvg S T γ x‖ ≤ (∑ k, γ k * dist(x k, S)) / ∑ k, γ k`. -/
theorem norm_weightedAvg_sub_projected_le [CompleteSpace H] {S : Set H} (hSne : S.Nonempty)
    (hScl : IsClosed S) (hSconv : Convex ℝ S) {T : ℕ} {γ : ℕ → ℝ} (x : ℕ → H)
    (hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k)
    (hγ_sum : 0 < ∑ k ∈ Finset.Icc 1 T, γ k) :
    ‖weightedAvg T γ x - projectedWeightedAvg S T γ x‖ ≤
      (∑ k ∈ Finset.Icc 1 T, γ k * Metric.infDist (x k) S) / ∑ k ∈ Finset.Icc 1 T, γ k := by
  rw [weightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hγ_sum.le), ← Finset.sum_sub_distrib, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hγ_sum.le
  calc ‖∑ k ∈ Finset.Icc 1 T, (γ k • x k - γ k • Optimization.metricProj S (x k))‖
      ≤ ∑ k ∈ Finset.Icc 1 T, ‖γ k • x k - γ k • Optimization.metricProj S (x k)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 1 T, γ k * Metric.infDist (x k) S := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hγ_nonneg k hk),
          infDist_eq_norm_sub_metricProj hSne hScl hSconv (x k)]

/-- Repaired relation `\eqref{inf_rel}`: for `xTil ∈ S`,
`modDualGap S F xHat ≤ dualGap S F xTil + infeasTerm S F xHat xTil`. -/
theorem modDualGap_le_dualGap_add_infeasTerm {S : Set H} (hSne : S.Nonempty) {F : H → H}
    {xHat xTil : H} (hxTil : xTil ∈ S)
    (hbdd_hat : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat - xTil⟫_ℝ})
    (hbdd_til : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, xTil - x⟫_ℝ})
    (hbdd_abs : BddAbove {r : ℝ | ∃ x ∈ S, r = |⟪F x, xHat - xTil⟫_ℝ|}) :
    modDualGap S F xHat ≤ dualGap S F xTil + infeasTerm S F xHat xTil := by
  obtain ⟨x₀, hx₀⟩ := hSne
  have hG_til_nonneg : 0 ≤ dualGap S F xTil := dualGap_nonneg_of_mem hxTil hbdd_til
  have hV_nonneg : 0 ≤ infeasTerm S F xHat xTil :=
    infeasTerm_nonneg ⟨x₀, hx₀⟩ F xHat xTil hbdd_abs
  rw [modDualGap_def, abs_le]
  constructor
  · have hbdd_hat' : BddAbove {r : ℝ | ∃ x ∈ S, r = ⟪F x, xHat - x⟫_ℝ} := by
      obtain ⟨M₁, hM₁⟩ := hbdd_til
      obtain ⟨M₂, hM₂⟩ := hbdd_hat
      refine ⟨M₁ + M₂, fun r ⟨x, hx, hr⟩ ↦ ?_⟩
      have hsplit : ⟪F x, xHat - x⟫_ℝ = ⟪F x, xTil - x⟫_ℝ + ⟪F x, xHat - xTil⟫_ℝ := by
        rw [← inner_add_right, show xTil - x + (xHat - xTil) = xHat - x by abel]
      rw [hr, hsplit]
      exact add_le_add (hM₁ ⟨x, hx, rfl⟩) (hM₂ ⟨x, hx, rfl⟩)
    have hlow : ⟪F xTil, xHat - xTil⟫_ℝ ≤ dualGap S F xHat :=
      le_dualGap_of_mem hbdd_hat' hxTil
    have habs : -infeasTerm S F xHat xTil ≤ ⟪F xTil, xHat - xTil⟫_ℝ := by
      have h1 : |⟪F xTil, xHat - xTil⟫_ℝ| ≤ infeasTerm S F xHat xTil :=
        le_csSup hbdd_abs ⟨xTil, hxTil, rfl⟩
      linarith [neg_abs_le (⟪F xTil, xHat - xTil⟫_ℝ)]
    linarith
  · refine dualGap_le_of_forall ⟨x₀, hx₀⟩ fun x hx ↦ ?_
    have hsplit : ⟪F x, xHat - x⟫_ℝ = ⟪F x, xTil - x⟫_ℝ + ⟪F x, xHat - xTil⟫_ℝ := by
      rw [← inner_add_right, show xTil - x + (xHat - xTil) = xHat - x by abel]
    have h1 : ⟪F x, xTil - x⟫_ℝ ≤ dualGap S F xTil := le_dualGap_of_mem hbdd_til hx
    have h2 : ⟪F x, xHat - xTil⟫_ℝ ≤ infeasTerm S F xHat xTil :=
      (le_abs_self _).trans (le_csSup hbdd_abs ⟨x, hx, rfl⟩)
    linarith

end DualGapAndInfeasibility

section OneStepFeasibilityAndAlgorithms

/-- Subgradient direction selector used in Algorithm 2 (`Random Feasibility Steps`): uses
`subgradSel a z` when `0 < max (g a z) 0` and fixed nonzero fallback `d₀` otherwise. -/
def feasDirection {H α : Type*} (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (a : α) (z : H) : H :=
  if 0 < max (g a z) 0 then subgradSel a z else d₀

/-- Definitional unfolding of `feasDirection`. -/
theorem feasDirection_def {H α : Type*} (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (a : α) (z : H) :
    feasDirection g subgradSel d₀ a z =
      if 0 < max (g a z) 0 then subgradSel a z else d₀ := by
  unfold feasDirection; rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step Polyak feasibility update `Π_Z [z - (β * h⁺(z) / ‖d‖²) • d]`. -/
def polyakFeasStep (Z : Set H) (h : H → ℝ) (β : ℝ) (d z : H) : H :=
  Optimization.metricProj Z (z - (β * max (h z) 0 / ‖d‖ ^ 2) • d)

/-- Definitional unfolding of `polyakFeasStep`. -/
theorem polyakFeasStep_def (Z : Set H) (h : H → ℝ) (β : ℝ) (d z : H) :
    polyakFeasStep Z h β d z =
      Optimization.metricProj Z (z - (β * max (h z) 0 / ‖d‖ ^ 2) • d) := by
  unfold polyakFeasStep; rfl

/-- `polyakFeasStep` lands in `Z` when `Z` is nonempty, closed, and convex. -/
theorem polyakFeasStep_mem {Z : Set H} (hZne : Z.Nonempty) (hZcl : IsClosed Z)
    (hZconv : Convex ℝ Z) (h : H → ℝ) (β : ℝ) (d z : H) :
    polyakFeasStep Z h β d z ∈ Z := by
  rw [polyakFeasStep_def]
  exact Optimization.metricProj_mem hZne hZcl hZconv _

/-- **One-step Polyak feasibility decrease:**
for nonempty closed convex `Z`, `z ∈ Z`, nonzero subgradient `d ∈ ∂(h⁺)(z)`, `β > 0`, and
feasible `zbar ∈ Z` with `h⁺(zbar) = 0`, we have
`‖polyakFeasStep Z h β d z - zbar‖ ^ 2 ≤ ‖z - zbar‖ ^ 2 - β * (2 - β) * (h⁺(z)) ^ 2 / ‖d‖ ^ 2`. -/
theorem polyak_feas_one_step {Z : Set H} (hZne : Z.Nonempty) (hZcl : IsClosed Z)
    (hZconv : Convex ℝ Z) {h : H → ℝ} {z d zbar : H} {β : ℝ} (hβ : 0 < β)
    (hd : d ∈ Optimization.hilbertSubdiff (fun y ↦ max (h y) 0) z) (hd_ne : d ≠ 0)
    (hzbar : zbar ∈ Z) (hzbar_feas : max (h zbar) 0 = 0) :
    ‖polyakFeasStep Z h β d z - zbar‖ ^ 2 ≤
      ‖z - zbar‖ ^ 2 - β * (2 - β) * (max (h z) 0) ^ 2 / ‖d‖ ^ 2 := by
  let hp : H → ℝ := fun y ↦ max (h y) 0
  let step : H := z - (β * hp z / ‖d‖ ^ 2) • d
  have hproj : ‖Optimization.metricProj Z step - zbar‖ ^ 2 ≤ ‖step - zbar‖ ^ 2 := by
    have hsq := norm_metricProj_sub_sq_add_norm_sq_le hZne hZcl hZconv step hzbar
    linarith [sq_nonneg ‖step - Optimization.metricProj Z step‖]
  have hexp : ‖step - zbar‖ ^ 2 =
      ‖z - zbar‖ ^ 2 - 2 * (β * hp z / ‖d‖ ^ 2) * ⟪d, z - zbar⟫_ℝ +
        β ^ 2 * (hp z) ^ 2 / ‖d‖ ^ 2 := by
    have hgn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne)
    have hrew : step - zbar = (z - zbar) - (β * hp z / ‖d‖ ^ 2) • d := by
      dsimp [step]; abel
    rw [hrew, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z - zbar) d, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : (β * hp z / ‖d‖ ^ 2) ^ 2 * ‖d‖ ^ 2 = β ^ 2 * (hp z) ^ 2 / ‖d‖ ^ 2 := by
      field_simp
    rw [hsq]
    ring
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hd zbar
  rw [hzbar_feas] at hsub
  have hinner : hp z ≤ ⟪d, z - zbar⟫_ℝ := by
    have hneg : zbar - z = -(z - zbar) := by abel
    rw [hneg, inner_neg_right] at hsub
    linarith
  have hcoeff : 0 ≤ β * hp z / ‖d‖ ^ 2 :=
    div_nonneg (mul_nonneg hβ.le (le_max_right _ _)) (sq_nonneg _)
  have hmul : 2 * (β * hp z / ‖d‖ ^ 2) * hp z ≤ 2 * (β * hp z / ‖d‖ ^ 2) * ⟪d, z - zbar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hcoeff)
  have halg : 2 * (β * hp z / ‖d‖ ^ 2) * hp z - β ^ 2 * (hp z) ^ 2 / ‖d‖ ^ 2 =
      β * (2 - β) * (hp z) ^ 2 / ‖d‖ ^ 2 := by
    ring
  rw [polyakFeasStep_def]
  change ‖Optimization.metricProj Z step - zbar‖ ^ 2 ≤ _
  linarith

section Algorithms

variable {α Ξ : Type*}

/-- Single random feasibility update step in Algorithm 2. -/
def feasStep (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (a : α) (z : H) : H :=
  polyakFeasStep Y (g a) β (feasDirection g subgradSel d₀ a z) z

/-- Definitional unfolding of `feasStep`. -/
theorem feasStep_def (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (a : α) (z : H) :
    feasStep Y g subgradSel d₀ β a z =
      polyakFeasStep Y (g a) β (feasDirection g subgradSel d₀ a z) z := by
  unfold feasStep; rfl

/-- Sequence `z_k^i` generated by Algorithm 2 from `z_k^0 = v` using sample path
`i ↦ ω i` (`i ≥ 1` at `0 ↦ 1`, i.e., step `i ↦ i + 1` samples `ω (i + 1)`). -/
def feasIter (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (v : H) (ω : ℕ → α) : ℕ → H
  | 0 => v
  | i + 1 => feasStep Y g subgradSel d₀ β (ω (i + 1))
      (feasIter Y g subgradSel d₀ β v ω i)

/-- Value of `feasIter` at step `0`. -/
@[simp, grind =]
theorem feasIter_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (v : H) (ω : ℕ → α) :
    feasIter Y g subgradSel d₀ β v ω 0 = v := by
  unfold feasIter; rfl

/-- Recurrence equation for `feasIter`. -/
@[simp, grind =]
theorem feasIter_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (v : H) (ω : ℕ → α) (i : ℕ) :
    feasIter Y g subgradSel d₀ β v ω (i + 1) =
      feasStep Y g subgradSel d₀ β (ω (i + 1)) (feasIter Y g subgradSel d₀ β v ω i) := by
  rw [feasIter.eq_2]

/-- Every positive iterate of `feasIter` lies in `Y`. -/
theorem feasIter_mem_of_pos {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (v : H) (ω : ℕ → α) {i : ℕ} (hi : 1 ≤ i) :
    feasIter Y g subgradSel d₀ β v ω i ∈ Y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  rw [feasIter_succ, feasStep_def]
  exact polyakFeasStep_mem hYne hYcl hYconv _ _ _ _

/-- Every iterate of `feasIter` lies in `Y` when `v ∈ Y`. -/
theorem feasIter_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ) {v : H} (hv : v ∈ Y)
    (ω : ℕ → α) (i : ℕ) :
    feasIter Y g subgradSel d₀ β v ω i ∈ Y := by
  cases i with
  | zero => exact hv
  | succ m => exact feasIter_mem_of_pos hYne hYcl hYconv g subgradSel d₀ β v ω (Nat.succ_pos m)

private def korpelevichTraj (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀)
  | k + 1 =>
      let xk := (korpelevichTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k).2.2
      let uNext := Optimization.metricProj Y (xk - αseq k • Fhat xk (ξ₁ (k + 1)))
      let vNext := Optimization.metricProj Y (xk - αseq k • Fhat uNext (ξ₂ (k + 1)))
      let xNext := feasIter Y g subgradSel d₀ β vNext (ω (k + 1)) (Nseq (k + 1))
      (uNext, vNext, xNext)

/-- Auxiliary iterate `u_k` of Algorithm 1 (Modified Stochastic Korpelevich Method). -/
def korpelevichU (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) : H :=
  (korpelevichTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k).1

/-- Intermediate iterate `v_k` of Algorithm 1 (Modified Stochastic Korpelevich Method). -/
def korpelevichV (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) : H :=
  (korpelevichTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k).2.1

/-- Primary iterate `x_k` of Algorithm 1 (Modified Stochastic Korpelevich Method). -/
def korpelevichX (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) : H :=
  (korpelevichTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k).2.2

@[simp, grind =]
theorem korpelevichU_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ 0 = x₀ := by
  unfold korpelevichU korpelevichTraj; rfl

@[simp, grind =]
theorem korpelevichV_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ 0 = x₀ := by
  unfold korpelevichV korpelevichTraj; rfl

@[simp, grind =]
theorem korpelevichX_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ 0 = x₀ := by
  unfold korpelevichX korpelevichTraj; rfl

@[simp, grind =]
theorem korpelevichU_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) :
    korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1) =
      Optimization.metricProj Y
        (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k -
          αseq k • Fhat (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k)
            (ξ₁ (k + 1))) := by
  unfold korpelevichU korpelevichX
  rw [korpelevichTraj.eq_2]

@[simp, grind =]
theorem korpelevichV_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) :
    korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1) =
      Optimization.metricProj Y
        (korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k -
          αseq k • Fhat (korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1))
            (ξ₂ (k + 1))) := by
  unfold korpelevichV korpelevichU korpelevichX
  rw [korpelevichTraj.eq_2]

@[simp, grind =]
theorem korpelevichX_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ₁ ξ₂ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) :
    korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1) =
      feasIter Y g subgradSel d₀ β
        (korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ (k + 1))
        (ω (k + 1)) (Nseq (k + 1)) := by
  unfold korpelevichX korpelevichV
  rw [korpelevichTraj.eq_2]

/-- Every `u_k` iterate of Algorithm 1 lies in `Y` when `x₀ ∈ Y`. -/
theorem korpelevichU_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ : H} (hx₀ : x₀ ∈ Y) (k : ℕ) :
    korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k ∈ Y := by
  cases k with
  | zero => simp [hx₀]
  | succ m =>
      rw [korpelevichU_succ]
      exact Optimization.metricProj_mem hYne hYcl hYconv _

/-- Every `v_k` iterate of Algorithm 1 lies in `Y` when `x₀ ∈ Y`. -/
theorem korpelevichV_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ : H} (hx₀ : x₀ ∈ Y) (k : ℕ) :
    korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k ∈ Y := by
  cases k with
  | zero => simp [hx₀]
  | succ m =>
      rw [korpelevichV_succ]
      exact Optimization.metricProj_mem hYne hYcl hYconv _

/-- Every `x_k` iterate of Algorithm 1 lies in `Y` when `x₀ ∈ Y`. -/
theorem korpelevichX_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ : H} (hx₀ : x₀ ∈ Y) (k : ℕ) :
    korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀ k ∈ Y := by
  cases k with
  | zero => simp [hx₀]
  | succ m =>
      rw [korpelevichX_succ]
      exact feasIter_mem hYne hYcl hYconv g subgradSel d₀ β
        (korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω hx₀
          (m + 1))
        (ω (m + 1)) (Nseq (m + 1))

private def popovTraj (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H)
    (β : ℝ) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀)
  | k + 1 =>
      let prev := popovTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k
      let uk := prev.1
      let xk := prev.2.2
      let uNext := Optimization.metricProj Y (xk - αseq k • Fhat uk (ξ k))
      let vNext := Optimization.metricProj Y (xk - αseq k • Fhat uNext (ξ (k + 1)))
      let xNext := feasIter Y g subgradSel d₀ β vNext (ω (k + 1)) (Nseq (k + 1))
      (uNext, vNext, xNext)

/-- Auxiliary iterate `u_k` of Algorithm 3 (Modified Stochastic Popov Method). -/
def popovU (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) : H :=
  (popovTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k).1

/-- Intermediate iterate `v_k` of Algorithm 3 (Modified Stochastic Popov Method). -/
def popovV (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) : H :=
  (popovTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k).2.1

/-- Primary iterate `x_k` of Algorithm 3 (Modified Stochastic Popov Method). -/
def popovX (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) : H :=
  (popovTraj Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k).2.2

@[simp, grind =]
theorem popovU_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ 0 = x₀ := by
  unfold popovU popovTraj; rfl

@[simp, grind =]
theorem popovV_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ 0 = x₀ := by
  unfold popovV popovTraj; rfl

@[simp, grind =]
theorem popovX_zero (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ 0 = x₀ := by
  unfold popovX popovTraj; rfl

@[simp, grind =]
theorem popovU_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) :
    popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ (k + 1) =
      Optimization.metricProj Y
        (popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k -
          αseq k • Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k) (ξ k)) := by
  unfold popovU popovX
  rw [popovTraj.eq_2]

@[simp, grind =]
theorem popovV_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) :
    popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ (k + 1) =
      Optimization.metricProj Y
        (popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k -
          αseq k • Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ (k + 1))
            (ξ (k + 1))) := by
  unfold popovV popovU popovX
  rw [popovTraj.eq_2]

@[simp, grind =]
theorem popovX_succ (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (k : ℕ) :
    popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ (k + 1) =
      feasIter Y g subgradSel d₀ β
        (popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ (k + 1))
        (ω (k + 1)) (Nseq (k + 1)) := by
  unfold popovX popovV
  rw [popovTraj.eq_2]

/-- Every `u_k` iterate of Algorithm 3 lies in `Y` when `x₀ ∈ Y`. -/
theorem popovU_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ : H} (hx₀ : x₀ ∈ Y) (k : ℕ) :
    popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k ∈ Y := by
  cases k with
  | zero => simp [hx₀]
  | succ m =>
      rw [popovU_succ]
      exact Optimization.metricProj_mem hYne hYcl hYconv _

/-- Every `v_k` iterate of Algorithm 3 lies in `Y` when `x₀ ∈ Y`. -/
theorem popovV_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ : H} (hx₀ : x₀ ∈ Y) (k : ℕ) :
    popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k ∈ Y := by
  cases k with
  | zero => simp [hx₀]
  | succ m =>
      rw [popovV_succ]
      exact Optimization.metricProj_mem hYne hYcl hYconv _

/-- Every `x_k` iterate of Algorithm 3 lies in `Y` when `x₀ ∈ Y`. -/
theorem popovX_mem {Y : Set H} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ : H} (hx₀ : x₀ ∈ Y) (k : ℕ) :
    popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ k ∈ Y := by
  cases k with
  | zero => simp [hx₀]
  | succ m =>
      rw [popovX_succ]
      exact feasIter_mem hYne hYcl hYconv g subgradSel d₀ β
        (popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (m + 1))
        (ω (m + 1)) (Nseq (m + 1))

end Algorithms

end OneStepFeasibilityAndAlgorithms

end

end Papers.arxiv_2509_12613
