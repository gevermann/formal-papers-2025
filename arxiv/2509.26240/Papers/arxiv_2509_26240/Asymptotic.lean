module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichao Cao, Shangzhi Zeng, Jin Zhang, "A
   Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth
   Approximation", arXiv:2509.26240, https://arxiv.org/abs/2509.26240. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2509_26240.SmoothApprox

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Asymptotic Convergence of the Smooth Approximation for Pessimistic Bilevel Optimization

Asymptotic upper/lower bounds, optimal-value convergence, epi-convergence, accumulation-point
optimality, saddle-point trajectory convergence, and uniform upper approximation for `φ_{ρ,σ}(x)`
as `ρ → ∞` and `σ → 0` from `arXiv:2509.26240`, proved under standard Lean axioms.

## Main declarations

- `exists_norm_yStar_zStar_le`, `exists_norm_upperOpt_le`, `pboValue_sub_half_norm_sq_le_smoothPhi`:
  Uniform boundedness and quadratic lower bound (Lemmas A.2, A.4, A.5).
- `limsup_eval_yStar_le_sInf`, `tendsto_eval_yStar_sInf`, `clusterPt_yStar_mem_lowerSolSet`:
  Asymptotic lower-level optimality of `y*_{ρ_k,σ_k}(x_k)` (Lemma A.3).
- `limsup_smoothPhi_le_pboValue`, `limsup_iInf_smoothPhi_le`, `tendsto_iInf_smoothPhi`,
  `tendsto_sInf_smoothPhi`: Pointwise `limsup` and optimal-value convergence (Lemma 2.2, Prop. 2.3).
- `lowerSemicontinuousWithinAt_iff_seq_liminf`, `lowerSemicontinuousOn_iff_seq_liminf`,
  `IsInnerSemicontinuousWithinAt`, `lowerSemicontinuousWithinAt_pboValue_of_innerSemicontinuous`:
  Sequential lower semicontinuity and inner semicontinuity of `S(x)` (Assumption 3, Appendix A.5).
- `pboValue_le_liminf_smoothPhi`, `isMinOn_pboValue_of_clusterPt`, `tendsto_upperOpt`,
  `tendsto_yStar_zStar_upperOpt`, `eventually_smoothPhi_le_pboValue_add`: Epi-convergence,
  minimizer/saddle-point convergence, and uniform upper bound (Lemma 2.4, Thms 2.5–2.6, Lemma B.11).

## Source correspondence and errata

- `neurips_2025.tex` lines 236–296; `appendix.tex` lines 232–622, 1123–1170. Source
  discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory Bornology
open scoped InnerProductSpace

/-! ### Order, semicontinuity, and quadratic coercivity helpers -/

private lemma exists_real_btwn_ereal {x y : EReal} (h : x < y) :
    ∃ a : ℝ, x < a ∧ (a : EReal) < y := by
  obtain ⟨z, hxz, hzy⟩ := exists_between h
  induction z using EReal.rec with
  | bot => exact (not_lt_bot hxz).elim
  | coe a => exact ⟨a, hxz, hzy⟩
  | top => exact (not_top_lt hzy).elim
private lemma limsup_le_of_ereal {u : ℕ → ℝ} {c : ℝ} (hlow : ∃ C, ∀ᶠ k in atTop, C ≤ u k)
    (h : limsup (fun k ↦ (u k : EReal)) atTop ≤ (c : EReal)) : limsup u atTop ≤ c := by
  obtain ⟨C, hC⟩ := hlow
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u := ⟨C, eventually_map.mpr hC⟩
  have hc1 : (c : EReal) < ((c + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (lt_add_one c)
  have hev_up := (eventually_lt_of_limsup_lt (h.trans_lt hc1)).mono
    fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
  rw [limsup_le_iff hbdd_ge.isCobounded_le ⟨c + 1, eventually_map.mpr hev_up⟩]
  exact fun y hy ↦ (eventually_lt_of_limsup_lt (h.trans_lt (EReal.coe_lt_coe_iff.mpr hy))).mono
    fun _ hk ↦ EReal.coe_lt_coe_iff.mp hk
private lemma le_liminf_of_ereal {u : ℕ → ℝ} {c : ℝ} (hup : ∃ C, ∀ᶠ k in atTop, u k ≤ C)
    (h : (c : EReal) ≤ liminf (fun k ↦ (u k : EReal)) atTop) : c ≤ liminf u atTop := by
  obtain ⟨C, hC⟩ := hup
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := ⟨C, eventually_map.mpr hC⟩
  have hc1 : ((c - 1 : ℝ) : EReal) < (c : EReal) := EReal.coe_lt_coe_iff.mpr (sub_one_lt c)
  have hev_low := (eventually_lt_of_lt_liminf (hc1.trans_le h)).mono
    fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
  rw [le_liminf_iff hbdd_le.isCobounded_ge ⟨c - 1, eventually_map.mpr hev_low⟩]
  exact fun y hy ↦ (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hy).trans_le h)).mono
    fun _ hk ↦ EReal.coe_lt_coe_iff.mp hk
private lemma iInf_coe_ereal_eq_sInf {α : Type*} {S : Set α} {g : α → ℝ} (hS : S.Nonempty)
    (hbdd : BddBelow (g '' S)) : (⨅ x ∈ S, (g x : EReal)) = ((sInf (g '' S) : ℝ) : EReal) := by
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_)
    (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩))
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_real_btwn_ereal hc
  obtain ⟨_, ⟨x, hx, rfl⟩, hxg⟩ :=
    exists_lt_of_csInf_lt (hS.image g) (EReal.coe_lt_coe_iff.mp ha_gt)
  exact (biInf_le (fun z ↦ (g z : EReal)) hx).trans_lt ((EReal.coe_lt_coe_iff.mpr hxg).trans ha_lt)
private lemma insert_range_subset {α : Type*} {X : Set α} {xSeq : ℕ → α} {xBar : α}
    (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X) : insert xBar (range xSeq) ⊆ X := by
  rintro x (rfl | ⟨k, rfl⟩); exacts [hxBar, hxSeq k]
private lemma quad_coercive_bound {μ B₁ B₀ r : ℝ} (hμ : 0 < μ) (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀)
    (hr : 0 ≤ r) (hineq : (μ / 2) * r ^ 2 ≤ B₁ * r + B₀) :
    r ≤ max 1 ((2 * B₁ + 2 * B₀ + μ) / μ) := by
  set R := max 1 ((2 * B₁ + 2 * B₀ + μ) / μ); by_contra hgt; push Not at hgt
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hgt
  have hmul : 2 * B₁ + 2 * B₀ + μ ≤ R * μ := (div_le_iff₀ hμ).mp (le_max_right 1 _)
  have hsq : R * r < r ^ 2 := by nlinarith
  have h1 : (μ / 2) * (R * r) < (μ / 2) * r ^ 2 := by nlinarith
  nlinarith [show (B₁ + B₀ + μ / 2) * r ≤ (μ / 2) * (R * r) by nlinarith]
private lemma tendsto_eval_pair {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {g : E₁ → E₂ → ℝ}
    (hg : ContDiff ℝ 1 (uncurryLp g)) {xs : ℕ → E₁} {ys : ℕ → E₂} {x₀ : E₁} {y₀ : E₂}
    (hxs : Tendsto xs atTop (𝓝 x₀)) (hys : Tendsto ys atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ g (xs k) (ys k)) atTop (𝓝 (g x₀ y₀)) :=
  (continuous_uncurryLp hg).continuousAt.tendsto.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.continuousAt.tendsto.comp
      (hxs.prodMk_nhds hys))

/-- Evaluation of `inf_{y ∈ Y} f(x, y)` at any lower-level solution `ŷ ∈ S(x)`. -/
theorem sInf_eval_eq_of_mem_lowerSolSet {E₁ E₂ : Type*} {f : E₁ → E₂ → ℝ} {Y : Set E₂} {x : E₁}
    {yHat : E₂} (hyHat : yHat ∈ lowerSolSet f Y x) : sInf ((f x) '' Y) = f x yHat := by
  have hbdd : BddBelow ((f x) '' Y) := ⟨f x yHat, by rintro _ ⟨y, hy, rfl⟩; exact hyHat.2 hy⟩
  exact le_antisymm (csInf_le hbdd ⟨yHat, hyHat.1, rfl⟩)
    (le_csInf ⟨f x yHat, yHat, hyHat.1, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hyHat.2 hy))

/-- Sequential characterization of `LowerSemicontinuousWithinAt` on a first-countable space. -/
theorem lowerSemicontinuousWithinAt_iff_seq_liminf {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {g : α → ℝ} {X : Set α} {xBar : α} :
    LowerSemicontinuousWithinAt g X xBar ↔ ∀ xSeq : ℕ → α, (∀ k, xSeq k ∈ X) →
      Tendsto xSeq atTop (𝓝 xBar) →
        (g xBar : EReal) ≤ liminf (fun k ↦ (g (xSeq k) : EReal)) atTop := by
  constructor
  · intro hg xSeq hxSeq hx_lim
    rw [le_liminf_iff]; intro c hc
    obtain ⟨a, ha_gt, ha_lt⟩ := exists_real_btwn_ereal hc
    have hx_nhds := tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hxSeq⟩
    exact (hx_nhds.eventually (hg a (EReal.coe_lt_coe_iff.mp ha_lt))).mono fun _ hk ↦
      ha_gt.trans (EReal.coe_lt_coe_iff.mpr hk)
  · intro hseq a ha; by_contra hnot
    have hfreq : ∃ᶠ x in 𝓝 xBar, g x ≤ a ∧ x ∈ X := by
      rw [not_eventually, frequently_nhdsWithin_iff] at hnot
      exact hnot.mono fun _ h ↦ ⟨not_lt.mp h.1, h.2⟩
    obtain ⟨xSeq, hx_lim, hx_prop⟩ := exists_seq_forall_of_frequently hfreq
    have h2 : liminf (fun k ↦ (g (xSeq k) : EReal)) atTop ≤ (a : EReal) :=
      (liminf_le_limsup).trans ((limsup_le_limsup
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hx_prop k).1)).trans_eq
        (limsup_const (a : EReal)))
    linarith [EReal.coe_le_coe_iff.mp ((hseq xSeq (fun k ↦ (hx_prop k).2) hx_lim).trans h2)]

/-- Sequential characterization of `LowerSemicontinuousOn` on a first-countable space. -/
theorem lowerSemicontinuousOn_iff_seq_liminf {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {g : α → ℝ} {X : Set α} :
    LowerSemicontinuousOn g X ↔ ∀ xBar ∈ X, ∀ xSeq : ℕ → α, (∀ k, xSeq k ∈ X) →
      Tendsto xSeq atTop (𝓝 xBar) →
        (g xBar : EReal) ≤ liminf (fun k ↦ (g (xSeq k) : EReal)) atTop := by
  simp only [lowerSemicontinuousOn_iff, lowerSemicontinuousWithinAt_iff_seq_liminf]

/-- Sequential inner semicontinuity of a set-valued map `S : E₁ → Set E₂` within `X` at `x̄`. -/
def IsInnerSemicontinuousWithinAt {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    (S : E₁ → Set E₂) (X : Set E₁) (xBar : E₁) : Prop :=
  ∀ y ∈ S xBar, ∀ xSeq : ℕ → E₁, (∀ k, xSeq k ∈ X) → Tendsto xSeq atTop (𝓝 xBar) →
    ∃ ySeq : ℕ → E₂, (∀ k, ySeq k ∈ S (xSeq k)) ∧ Tendsto ySeq atTop (𝓝 y)
theorem isInnerSemicontinuousWithinAt_def {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] (S : E₁ → Set E₂) (X : Set E₁) (xBar : E₁) :
    IsInnerSemicontinuousWithinAt S X xBar =
      (∀ y ∈ S xBar, ∀ xSeq : ℕ → E₁, (∀ k, xSeq k ∈ X) → Tendsto xSeq atTop (𝓝 xBar) →
        ∃ ySeq : ℕ → E₂, (∀ k, ySeq k ∈ S (xSeq k)) ∧ Tendsto ySeq atTop (𝓝 y)) := rfl
@[simp, grind =]
theorem isInnerSemicontinuousWithinAt_iff {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {S : E₁ → Set E₂} {X : Set E₁} {xBar : E₁} :
    IsInnerSemicontinuousWithinAt S X xBar ↔
      ∀ y ∈ S xBar, ∀ xSeq : ℕ → E₁, (∀ k, xSeq k ∈ X) → Tendsto xSeq atTop (𝓝 xBar) →
        ∃ ySeq : ℕ → E₂, (∀ k, ySeq k ∈ S (xSeq k)) ∧ Tendsto ySeq atTop (𝓝 y) := Iff.rfl

/-- Equivalence with `Dynamics.IsLowerSemicontinuousSetValuedWithinAt` when `S` has nonempty
values on `X`. -/
theorem isInnerSemicontinuousWithinAt_iff_isLowerSemicontinuousSetValuedWithinAt {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂] {S : E₁ → Set E₂} {X : Set E₁} {xBar : E₁}
    (hne : ∀ x ∈ X, (S x).Nonempty) :
    IsInnerSemicontinuousWithinAt S X xBar ↔
      Dynamics.IsLowerSemicontinuousSetValuedWithinAt S X xBar := by
  rw [isInnerSemicontinuousWithinAt_iff, Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]
  constructor
  · intro hinner y hy ε hε; by_contra hnot; push Not at hnot
    choose xSeq hxX hdist hfar using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
    have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun k hk ↦ (hdist k).trans_le ((one_div_le (by positivity) hδ).mpr ?_)⟩
      linarith [show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
    obtain ⟨ySeq, hy_mem, hy_lim⟩ := hinner y hy xSeq hxX hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_lim ε hε
    linarith [hN N le_rfl, hfar N (ySeq N) (hy_mem N)]
  · intro hlsc y hy xSeq hxSeq hx_lim
    have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
    have hex : ∀ k : ℕ, ∃ z ∈ S (xSeq k),
        dist z y < sInf ((dist · y) '' S (xSeq k)) + 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        ((hne _ (hxSeq k)).image (dist · y)) (lt_add_of_pos_right _ (hpos k))
      exact ⟨w, hw, hlt⟩
    choose ySeq hy_mem hy_lt using hex
    refine ⟨ySeq, hy_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hM⟩ := hlsc y hy (ε / 2) (half_pos hε)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hx_lim δ hδ
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / (ε / 2))
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    obtain ⟨w, hwS, hwd⟩ := hM (xSeq k) (hxSeq k) (hK₁ k ((le_max_left _ _).trans hk))
    have hbdd_d : BddBelow ((dist · y) '' S (xSeq k)) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
    have hinf := (csInf_le hbdd_d ⟨w, hwS, rfl⟩).trans_lt hwd
    have hk_eps : 1 / ((k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ (half_pos hε)).mp hK₂,
        show (K₂ : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr ((le_max_right _ _).trans hk)]
    linarith [hy_lt k]

/-! ### Uniform boundedness, continuity of `y*(x)`, and asymptotic convergence -/

section PboContext
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}
private lemma upper_eval_bound_of_strongConcave (hF : IsUpperPboObjective X Y F L_F μ) {x : E₁}
    (hx : x ∈ X) {y₀ y : E₂} (hy₀ : y₀ ∈ Y) (hy : y ∈ Y) :
    F x y ≤ F x y₀ + ‖gradY F x y₀‖ * ‖y - y₀‖ - (μ / 2) * ‖y - y₀‖ ^ 2 := by
  have h1 := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (hF.strongConcave x hx) hy₀ hy (hasFDerivAt_gradY hF.contDiff x y₀)
  linarith [real_inner_le_norm (gradY F x y₀) (y - y₀)]
private lemma lower_eval_bound_of_strongConcave (hF : IsUpperPboObjective X Y F L_F μ) {x : E₁}
    (hx : x ∈ X) {y₀ y : E₂} (hy₀ : y₀ ∈ Y) (hy : y ∈ Y) :
    F x y₀ - (‖gradY F x y₀‖ + L_F * ‖y - y₀‖) * ‖y - y₀‖ ≤ F x y := by
  have h1 := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (hF.strongConcave x hx) hy hy₀ (hasFDerivAt_gradY hF.contDiff x y)
  have hnorm_g : ‖gradY F x y‖ ≤ ‖gradY F x y₀‖ + L_F * ‖y - y₀‖ := by
    linarith [norm_gradY_sub_le_right hF.contDiff hF.grad_lip hx hy hy₀,
      norm_le_insert' (gradY F x y) (gradY F x y₀)]
  have hmul : ‖gradY F x y‖ * ‖y₀ - y‖ ≤ (‖gradY F x y₀‖ + L_F * ‖y - y₀‖) * ‖y - y₀‖ := by
    rw [norm_sub_rev y₀ y]; exact mul_le_mul_of_nonneg_right hnorm_g (norm_nonneg _)
  have hmu_sq : 0 ≤ (μ / 2) * ‖y₀ - y‖ ^ 2 := by nlinarith [hF.mu_pos.le, sq_nonneg ‖y₀ - y‖]
  linarith [real_inner_le_norm (gradY F x y) (y₀ - y)]
private lemma exists_base_bounds_on_compact (hF : ContDiff ℝ 1 (uncurryLp F)) {B : Set E₁}
    (hB_comp : IsCompact B) (y₀ : E₂) :
    ∃ C_F C_G : ℝ, 0 ≤ C_F ∧ 0 ≤ C_G ∧ ∀ x ∈ B, |F x y₀| ≤ C_F ∧ ‖gradY F x y₀‖ ≤ C_G := by
  let emb : E₁ → WithLp 2 (E₁ × E₂) := fun x ↦ WithLp.toLp 2 (x, y₀)
  have hemb := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := y₀)))
  obtain ⟨CF, hCF⟩ := hB_comp.exists_bound_of_continuousOn
    (f := fun x ↦ F x y₀) ((continuous_uncurryLp hF).comp hemb).continuousOn
  obtain ⟨CG, hCG⟩ := hB_comp.exists_bound_of_continuousOn
    (f := fun x ↦ gradY F x y₀) ((continuous_gradY_uncurry hF).comp hemb).continuousOn
  refine ⟨max 0 CF, max 0 CG, le_max_left _ _, le_max_left _ _, fun x hx ↦ ⟨?_, ?_⟩⟩
  · simpa only [Real.norm_eq_abs] using (hCF x hx).trans (le_max_right _ _)
  · exact (hCG x hx).trans (le_max_right _ _)
private lemma exists_sol_and_lower_eval_bound (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {B : Set E₁} (hB_ne : B.Nonempty) (hB_sub : B ⊆ X)
    (hB_bdd : IsBounded B) (hbase : ∀ y₀ : E₂, ∃ CF CG : ℝ, 0 ≤ CF ∧ 0 ≤ CG ∧
      ∀ x ∈ B, |F x y₀| ≤ CF ∧ ‖gradY F x y₀‖ ≤ CG) :
    ∃ y₀ ∈ Y, ∃ CD CF CG Clow : ℝ, 0 ≤ CD ∧ 0 ≤ CF ∧ 0 ≤ CG ∧ 0 ≤ Clow ∧
      ∀ x ∈ B, (|F x y₀| ≤ CF ∧ ‖gradY F x y₀‖ ≤ CG) ∧
        ∃ yHat ∈ lowerSolSet f Y x, ‖yHat‖ ≤ CD ∧ -Clow ≤ F x yHat := by
  obtain ⟨x₀, hx₀B⟩ := hB_ne; obtain ⟨y₀, hy₀_sol⟩ := hf.sol_nonempty x₀ (hB_sub hx₀B)
  obtain ⟨D, hD_bdd, hD_inter⟩ := hf.sol_bdd_intersect B hB_sub hB_bdd
  obtain ⟨CD₀, hCD₀⟩ := isBounded_iff_forall_norm_le.mp hD_bdd
  set CD := max 0 CD₀; set R₀ := CD + ‖y₀‖; obtain ⟨CF, CG, hCF_nn, hCG_nn, hFG⟩ := hbase y₀
  have hCD_nn : 0 ≤ CD := le_max_left _ _; have hL := hF.L_nonneg
  refine ⟨y₀, hy₀_sol.1, CD, CF, CG, CF + (CG + L_F * R₀) * R₀, hCD_nn, hCF_nn, hCG_nn,
    by positivity, fun x hxB ↦ ⟨hFG x hxB, ?_⟩⟩
  obtain ⟨yHat, hyHat_sol, hyHat_D⟩ := hD_inter x hxB
  have hyHat_CD : ‖yHat‖ ≤ CD := (hCD₀ yHat hyHat_D).trans (le_max_right _ _)
  have hdist : ‖yHat - y₀‖ ≤ R₀ := (norm_sub_le yHat y₀).trans (by linarith)
  have hl := lower_eval_bound_of_strongConcave hF (hB_sub hxB) hy₀_sol.1 hyHat_sol.1
  have hprod : (‖gradY F x y₀‖ + L_F * ‖yHat - y₀‖) * ‖yHat - y₀‖ ≤ (CG + L_F * R₀) * R₀ :=
    mul_le_mul (by nlinarith [(hFG x hxB).2]) hdist (norm_nonneg _) (by positivity)
  exact ⟨yHat, hyHat_sol, hyHat_CD, by linarith [neg_le_of_abs_le (hFG x hxB).1]⟩
private lemma exists_norm_upperOpt_le_aux (hY_cl : IsClosed Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {B : Set E₁}
    (hB_sub : B ⊆ X) (hB_bdd : IsBounded B) (hbase : ∀ y₀ : E₂, ∃ CF CG : ℝ, 0 ≤ CF ∧ 0 ≤ CG ∧
      ∀ x ∈ B, |F x y₀| ≤ CF ∧ ‖gradY F x y₀‖ ≤ CG) : ∃ M > 0, ∀ x ∈ B, ‖upperOpt F f Y x‖ ≤ M := by
  by_cases hB_ne : B.Nonempty
  · obtain ⟨y₀, hy₀_Y, _, CF, CG, Clow, _, hCF_nn, hCG_nn, hClow_nn, hB_data⟩ :=
      exists_sol_and_lower_eval_bound hF hf hB_ne hB_sub hB_bdd hbase
    set Ry := max 1 ((2 * CG + 2 * (Clow + CF) + μ) / μ)
    refine ⟨max 1 (Ry + ‖y₀‖), by positivity, fun x hxB ↦ ?_⟩
    have hx : x ∈ X := hB_sub hxB; set ys := upperOpt F f Y x
    obtain ⟨⟨hFx₀, hGx₀⟩, yHat, hyHat_sol, _, hFyHat_low⟩ := hB_data x hxB
    have hys_sol := upperOpt_mem_lowerSolSet hY_cl hF hf hx
    have hmax : F x yHat ≤ F x ys := isMaxOn_upperOpt hY_cl hF hf hx hyHat_sol
    have hu := upper_eval_bound_of_strongConcave hF hx hy₀_Y hys_sol.1
    have hG_mul := mul_le_mul_of_nonneg_right hGx₀ (norm_nonneg (ys - y₀))
    have hr_le := quad_coercive_bound hF.mu_pos hCG_nn (by positivity) (norm_nonneg _)
      (by linarith [le_of_abs_le hFx₀] : (μ / 2) * ‖ys - y₀‖ ^ 2 ≤ CG * ‖ys - y₀‖ + (Clow + CF))
    exact (by linarith [norm_le_insert' ys y₀] : ‖ys‖ ≤ Ry + ‖y₀‖).trans (le_max_right _ _)
  · rw [not_nonempty_iff_eq_empty] at hB_ne
    refine ⟨1, zero_lt_one, fun _ hx ↦ ?_⟩; rw [hB_ne] at hx; exact hx.elim

/-- Uniform boundedness of the upper-level maximizer `y*(x)` on any compact subset `B ⊆ X`. -/
theorem exists_norm_upperOpt_le (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {B : Set E₁} (hB_sub : B ⊆ X) (hB_comp : IsCompact B) :
    ∃ M > 0, ∀ x ∈ B, ‖upperOpt F f Y x‖ ≤ M :=
  exists_norm_upperOpt_le_aux hY_cl hF hf hB_sub hB_comp.isBounded
    (exists_base_bounds_on_compact hF.contDiff hB_comp)

/-- Uniform boundedness of `y*(x)` on bounded `B ⊆ X` when `E₁` is finite-dimensional. -/
theorem exists_norm_upperOpt_le_of_isBounded [FiniteDimensional ℝ E₁] (hY_cl : IsClosed Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {B : Set E₁}
    (hB_sub : B ⊆ X) (hB_bdd : IsBounded B) : ∃ M > 0, ∀ x ∈ B, ‖upperOpt F f Y x‖ ≤ M :=
  exists_norm_upperOpt_le_aux hY_cl hF hf hB_sub hB_bdd fun y₀ ↦ by
    obtain ⟨CF, CG, hCF, hCG, hcl⟩ :=
      exists_base_bounds_on_compact hF.contDiff hB_bdd.isCompact_closure y₀
    exact ⟨CF, CG, hCF, hCG, fun x hx ↦ hcl x (subset_closure hx)⟩
private lemma exists_upperOpt_bound_of_bdd_XY [FiniteDimensional ℝ E₁] (hY_cl : IsClosed Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hXY : IsBounded X ∨ IsBounded Y) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ X, ‖upperOpt F f Y x‖ ≤ M := by
  rcases hXY with hX_bdd | hY_bdd
  · obtain ⟨M, hM_pos, hM⟩ := exists_norm_upperOpt_le_of_isBounded hY_cl hF hf Subset.rfl hX_bdd
    exact ⟨M, hM_pos.le, hM⟩
  · obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hY_bdd
    exact ⟨max 0 M₀, le_max_left _ _, fun x hx ↦
      (hM₀ _ (upperOpt_mem_Y hY_cl hF hf hx)).trans (le_max_right _ _)⟩

/-- Inner semicontinuity of `S(x)` within `X` at `x̄ ∈ X` implies lower semicontinuity of `φ`. -/
theorem lowerSemicontinuousWithinAt_pboValue_of_innerSemicontinuous (hY_cl : IsClosed Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {xBar : E₁}
    (hxBar : xBar ∈ X) (hS : IsInnerSemicontinuousWithinAt (lowerSolSet f Y) X xBar) :
    LowerSemicontinuousWithinAt (pboValue F f Y) X xBar := by
  rw [lowerSemicontinuousWithinAt_iff_seq_liminf]; intro xSeq hxSeq hx_lim
  obtain ⟨ySeq, hy_mem, hy_lim⟩ :=
    hS (upperOpt F f Y xBar) (upperOpt_mem_lowerSolSet hY_cl hF hf hxBar) xSeq hxSeq hx_lim
  have hF_lim := EReal.tendsto_coe.mpr (tendsto_eval_pair hF.contDiff hx_lim hy_lim)
  rw [pboValue_eq_eval_upperOpt hY_cl hF hf hxBar, ← hF_lim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k ↦
    EReal.coe_le_coe_iff.mpr (eval_le_pboValue hY_cl hF hf (hxSeq k) (hy_mem k)))

/-- Lower semicontinuity of `φ` on `X` from `Dynamics.IsLowerSemicontinuousSetValuedOn` of `S`. -/
theorem lowerSemicontinuousOn_pboValue_of_isLowerSemicontinuousSetValuedOn (hY_cl : IsClosed Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hS : Dynamics.IsLowerSemicontinuousSetValuedOn (lowerSolSet f Y) X) :
    LowerSemicontinuousOn (pboValue F f Y) X :=
  fun x hx ↦ lowerSemicontinuousWithinAt_pboValue_of_innerSemicontinuous hY_cl hF hf hx
    ((isInnerSemicontinuousWithinAt_iff_isLowerSemicontinuousSetValuedWithinAt hf.sol_nonempty).mpr
      (hS x hx))

/-- Outer semicontinuity of the lower-level solution map `S(x)` on `X`. -/
theorem isOuterSemicontinuousOn_lowerSolSet (hY_cl : IsClosed Y)
    (hf : IsLowerPboObjective X Y f L_f) :
    Dynamics.IsOuterSemicontinuousOn (lowerSolSet f Y) X := by
  rw [Dynamics.isOuterSemicontinuousOn_iff]
  intro xTilde _ xs ys yTilde _ hxs hmem hys
  exact ⟨hY_cl.mem_of_tendsto hys (Eventually.of_forall fun n ↦ (hmem n).1), fun z hz ↦
    le_of_tendsto_of_tendsto (tendsto_eval_pair hf.contDiff hxs hys)
      (tendsto_eval_pair hf.contDiff hxs tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (hmem n).2 hz)⟩

/-- Continuity of `y*(x)` along sequences `x_k ∈ X` converging to `x̄ ∈ X`. -/
theorem tendsto_upperOpt [FiniteDimensional ℝ E₂] (hY_cl : IsClosed Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hlsc : LowerSemicontinuousOn (pboValue F f Y) X) {xSeq : ℕ → E₁} {xBar : E₁}
    (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ upperOpt F f Y (xSeq k)) atTop (𝓝 (upperOpt F f Y xBar)) := by
  obtain ⟨M, _, hM⟩ := exists_norm_upperOpt_le hY_cl hF hf
    (insert_range_subset hxSeq hxBar) hx_lim.isCompact_insert_range
  have hu_ball : ∀ k, upperOpt F f Y (xSeq k) ∈ Metric.closedBall (0 : E₂) M := fun k ↦
    mem_closedBall_zero_iff.mpr (hM (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩))
  have hosc := Dynamics.isOuterSemicontinuousWithinAt_iff.mp
    ((Dynamics.isOuterSemicontinuousOn_iff.mp (isOuterSemicontinuousOn_lowerSolSet hY_cl hf))
      xBar hxBar)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨yBar, _, ms, hms_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : E₂) M).tendsto_subseq (fun j ↦ hu_ball (ns j))
  have hx_sub := hx_lim.comp (hns.comp hms_mono.tendsto_atTop)
  have hyBar_sol := hosc (fun j ↦ hxSeq (ns (ms j))) hx_sub
    (fun j ↦ upperOpt_mem_lowerSolSet hY_cl hF hf (hxSeq (ns (ms j)))) hy_lim
  have hφ_sub := (tendsto_eval_pair hF.contDiff hx_sub hy_lim).congr fun j ↦
    (pboValue_eq_eval_upperOpt hY_cl hF hf (hxSeq (ns (ms j)))).symm
  have hl := (lowerSemicontinuousWithinAt_iff_seq_liminf.mp (hlsc xBar hxBar))
    (fun j ↦ xSeq (ns (ms j))) (fun j ↦ hxSeq (ns (ms j))) hx_sub
  rw [(EReal.tendsto_coe.mpr hφ_sub).liminf_eq] at hl
  have hyBar_max : IsMaxOn (F xBar) (lowerSolSet f Y xBar) yBar :=
    fun w hw ↦ (eval_le_pboValue hY_cl hF hf hxBar hw).trans (EReal.coe_le_coe_iff.mp hl)
  exact ⟨ms, eq_upperOpt_of_isMaxOn hY_cl hF hf hxBar hyBar_sol hyBar_max ▸ hy_lim⟩

section WithConvexY
variable (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
  (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
include hY_cl hY_conv hF hf

private lemma smoothPhi_le_eval_yStar {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    smoothPhi F f Y ρ σ x ≤ F x (yStar F f Y ρ σ x) := by
  set yk := yStar F f Y ρ σ x
  have hsad : smoothPhi F f Y ρ σ x ≤ regPsi F f ρ σ x yk yk := by
    rw [smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ hσ hx]
    exact saddlePoint_le_regPsi hY_cl hY_conv hF hf hρ hσ hx
      (yStar_mem hY_cl hY_conv hF hf hρ hσ hx)
  rw [regPsi_eq_sub_sq, sub_self, sub_self, norm_zero] at hsad
  nlinarith [hσ.le, sq_nonneg ‖yk‖]
private lemma mul_eval_yStar_sub_le {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X)
    {w : E₂} (hw : w ∈ Y) :
    ρ * (f x (yStar F f Y ρ σ x) - f x w) ≤ (F x (yStar F f Y ρ σ x) - F x w) +
      σ * (‖yStar F f Y ρ σ x - w‖ * ‖zStar F f Y ρ σ x‖) := by
  set yk := yStar F f Y ρ σ x; set zk := zStar F f Y ρ σ x
  have hsad := regPsi_le_saddlePoint hY_cl hY_conv hF hf hρ hσ hx hw
  rw [regPsi_def, regPsi_def] at hsad
  have hcs : ⟪w, zk⟫_ℝ - ⟪yk, zk⟫_ℝ ≤ ‖yk - w‖ * ‖zk‖ := by
    rw [← inner_sub_left, norm_sub_rev]; exact real_inner_le_norm (w - yk) zk
  linarith [mul_le_mul_of_nonneg_left hcs hσ.le]

/-- Distance bound between `z*_{ρ,σ}(x)` and `y*_{ρ,σ}(x)` in terms of any `w ∈ S(x)`. -/
theorem norm_zStar_sub_yStar_le {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X)
    {w : E₂} (hw : w ∈ lowerSolSet f Y x) :
    ‖zStar F f Y ρ σ x - yStar F f Y ρ σ x‖ ≤ ‖w - yStar F f Y ρ σ x‖ := by
  set yk := yStar F f Y ρ σ x; set zk := zStar F f Y ρ σ x
  have hsad := saddlePoint_le_regPsi hY_cl hY_conv hF hf hρ hσ hx hw.1
  rw [regPsi_eq_sub_sq, regPsi_eq_sub_sq] at hsad
  have hρ_term := mul_nonneg hρ.le (sub_nonneg.mpr (hw.2 (zStar_mem hY_cl hY_conv hF hf hρ hσ hx)))
  have hsq := le_of_mul_le_mul_left
    (by linarith : (σ / 2) * ‖zk - yk‖ ^ 2 ≤ (σ / 2) * ‖w - yk‖ ^ 2) (by positivity)
  nlinarith [norm_nonneg (zk - yk), norm_nonneg (w - yk)]

/-- Uniform boundedness of `(y*_{ρ_k,σ_k}(x), z*_{ρ_k,σ_k}(x))` over `k : ℕ` and compact `B ⊆ X`. -/
theorem exists_norm_yStar_zStar_le {ρ σ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k) (hσ_pos : ∀ k, 0 < σ k)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) {B : Set E₁} (hB_sub : B ⊆ X) (hB_comp : IsCompact B) :
    ∃ M > 0, ∀ k : ℕ, ∀ x ∈ B,
      ‖yStar F f Y (ρ k) (σ k) x‖ ≤ M ∧ ‖zStar F f Y (ρ k) (σ k) x‖ ≤ M := by
  by_cases hB_ne : B.Nonempty
  · obtain ⟨y₀, hy₀_Y, CD, CF, CG, Clow, hCD_nn, hCF_nn, hCG_nn, hClow_nn, hB_data⟩ :=
      exists_sol_and_lower_eval_bound hF hf hB_ne hB_sub hB_comp.isBounded
        (exists_base_bounds_on_compact hF.contDiff hB_comp)
    obtain ⟨S₀, hS₀⟩ := isBounded_iff_forall_norm_le.mp
      (hσ_lim.isCompact_insert_range.isBounded.subset (subset_insert 0 (range σ)))
    set S := max 1 S₀; have hS_pos : 0 < S := by positivity
    have hS : ∀ k, σ k ≤ S := fun k ↦ by
      have h1 := hS₀ (σ k) ⟨k, rfl⟩
      rw [Real.norm_of_nonneg (hσ_pos k).le] at h1; exact h1.trans (le_max_right _ _)
    set B₁ := CG + S * CD; set B₀ := Clow + S * CD ^ 2 + CF + S * CD * ‖y₀‖
    set My := max 1 ((2 * B₁ + 2 * B₀ + μ) / μ) + ‖y₀‖
    refine ⟨max 1 (2 * My + CD), by positivity, fun k x hxB ↦ ?_⟩
    have hx : x ∈ X := hB_sub hxB
    obtain ⟨⟨hFx₀, hGx₀⟩, yHat, hyHat_sol, hyHat_norm, hFyHat_low⟩ := hB_data x hxB
    set yk := yStar F f Y (ρ k) (σ k) x; set zk := zStar F f Y (ρ k) (σ k) x
    have hyk_Y := yStar_mem hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hx
    have hzk_Y := zStar_mem hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hx
    have hyHat_sq : (σ k / 2) * ‖yHat‖ ^ 2 ≤ (S / 2) * CD ^ 2 := by
      have h1 : ‖yHat‖ ^ 2 ≤ CD ^ 2 := by nlinarith [norm_nonneg yHat]
      nlinarith [(hσ_pos k).le, hS k, sq_nonneg CD]
    have hpsi_low : -Clow - (S / 2) * CD ^ 2 ≤ regPsi F f (ρ k) (σ k) x yHat zk := by
      rw [regPsi_eq_sub_sq]
      have hρ_nn := mul_nonneg (hρ_pos k).le (sub_nonneg.mpr (hyHat_sol.2 hzk_Y))
      nlinarith [(hσ_pos k).le, sq_nonneg ‖zk - yHat‖]
    have hpsi_up : regPsi F f (ρ k) (σ k) x yk yHat ≤ CF + CG * ‖yk - y₀‖ -
        (μ / 2) * ‖yk - y₀‖ ^ 2 + (S / 2) * CD ^ 2 + S * CD * (‖yk - y₀‖ + ‖y₀‖) := by
      rw [regPsi_def]
      have hρ_nn := mul_nonneg (hρ_pos k).le (sub_nonneg.mpr (hyHat_sol.2 hyk_Y))
      have hFyk := upper_eval_bound_of_strongConcave hF hx hy₀_Y hyk_Y
      have hG_mul := mul_le_mul_of_nonneg_right hGx₀ (norm_nonneg (yk - y₀))
      have hcs : -⟪yk, yHat⟫_ℝ ≤ ‖yk‖ * ‖yHat‖ := by
        linarith [abs_real_inner_le_norm yk yHat, neg_le_abs ⟪yk, yHat⟫_ℝ]
      have hyk_tri : ‖yk‖ ≤ ‖yk - y₀‖ + ‖y₀‖ := by linarith [norm_le_insert' yk y₀]
      have hm := mul_le_mul (hS k)
        (mul_le_mul hyk_tri hyHat_norm (norm_nonneg _) (by positivity))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hS_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hcs (hσ_pos k).le, le_of_abs_le hFx₀]
    have hsad1 := regPsi_le_saddlePoint hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hx hyHat_sol.1
    have hsad2 := saddlePoint_le_regPsi hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hx hyHat_sol.1
    have hr_le := quad_coercive_bound hF.mu_pos (by positivity) (by positivity) (norm_nonneg _)
      (by dsimp only [B₁, B₀]; linarith : (μ / 2) * ‖yk - y₀‖ ^ 2 ≤ B₁ * ‖yk - y₀‖ + B₀)
    have hyk_le : ‖yk‖ ≤ My := by linarith [norm_le_insert' yk y₀]
    have hzk_sub := norm_zStar_sub_yStar_le hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hx hyHat_sol
    have hzk_le : ‖zk‖ ≤ 2 * My + CD := by linarith [norm_le_insert' zk yk, norm_sub_le yHat yk]
    have hMy_nn : 0 ≤ My := le_trans (norm_nonneg yk) hyk_le
    exact ⟨hyk_le.trans ((by linarith : My ≤ 2 * My + CD).trans (le_max_right _ _)),
      hzk_le.trans (le_max_right _ _)⟩
  · rw [not_nonempty_iff_eq_empty] at hB_ne
    refine ⟨1, zero_lt_one, fun _ _ hx ↦ ?_⟩; rw [hB_ne] at hx; exact hx.elim

/-- Eventual uniform boundedness of `(y*_{ρ_k,σ_k}(x), z*_{ρ_k,σ_k}(x))` on compact `B ⊆ X`. -/
theorem exists_eventually_norm_yStar_zStar_le {ρ σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    (hρ_lim : Tendsto ρ atTop atTop) (hσ_lim : Tendsto σ atTop (𝓝 0)) {B : Set E₁}
    (hB_sub : B ⊆ X) (hB_comp : IsCompact B) :
    ∃ M > 0, ∀ᶠ k in atTop, ∀ x ∈ B,
      ‖yStar F f Y (ρ k) (σ k) x‖ ≤ M ∧ ‖zStar F f Y (ρ k) (σ k) x‖ ≤ M := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hρ_lim.eventually_gt_atTop 0)
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_yStar_zStar_le hY_cl hY_conv hF hf
    (fun j ↦ hK₀ (j + K₀) (Nat.le_add_left K₀ j)) (fun j ↦ hσ_pos (j + K₀))
    (hσ_lim.comp (tendsto_add_atTop_nat K₀)) hB_sub hB_comp
  refine ⟨M, hM_pos, eventually_atTop.mpr ⟨K₀, fun k hk x hxB ↦ ?_⟩⟩
  simpa only [Nat.sub_add_cancel hk] using hM (k - K₀) x hxB

/-- Pointwise quadratic lower bound `φ(x) - (σ / 2) ‖y*(x)‖² ≤ φ_{ρ,σ}(x)`. -/
theorem pboValue_sub_half_norm_sq_le_smoothPhi {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    {x : E₁} (hx : x ∈ X) :
    pboValue F f Y x - (σ / 2) * ‖upperOpt F f Y x‖ ^ 2 ≤ smoothPhi F f Y ρ σ x := by
  set ys := upperOpt F f Y x
  have hys_sol := upperOpt_mem_lowerSolSet hY_cl hF hf hx
  have hzk_Y := zStar_mem hY_cl hY_conv hF hf hρ hσ hx
  rw [smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ hσ hx,
    pboValue_eq_eval_upperOpt hY_cl hF hf hx]
  have hsad := regPsi_le_saddlePoint hY_cl hY_conv hF hf hρ hσ hx hys_sol.1
  rw [regPsi_eq_sub_sq] at hsad
  have h1 := mul_nonneg hρ.le (sub_nonneg.mpr (hys_sol.2 hzk_Y))
  nlinarith [hσ.le, sq_nonneg ‖zStar F f Y ρ σ x - ys‖]
private lemma pboValue_sub_bound_le_smoothPhi {ρ σ M : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    {x : E₁} (hx : x ∈ X) (hM : ‖upperOpt F f Y x‖ ≤ M) :
    pboValue F f Y x - (σ / 2) * M ^ 2 ≤ smoothPhi F f Y ρ σ x := by
  have hlow := pboValue_sub_half_norm_sq_le_smoothPhi hY_cl hY_conv hF hf hρ hσ hx
  have hsq : ‖upperOpt F f Y x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (upperOpt F f Y x)]
  nlinarith [hσ.le]

section SeqLimits
variable {ρ σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k)
  (hρ_lim : Tendsto ρ atTop atTop) (hσ_lim : Tendsto σ atTop (𝓝 0))
include hσ_pos hρ_lim hσ_lim
private lemma eventually_eval_yStar_le_bound {xSeq : ℕ → E₁} {xBar : E₁}
    (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    {yHat : E₂} (hyHat : yHat ∈ lowerSolSet f Y xBar) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (f xBar yHat)) ∧
      (∃ C_low : ℝ, ∀ᶠ k in atTop, C_low ≤ f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k))) ∧
      (∃ C_up : ℝ, ∀ᶠ k in atTop, smoothPhi F f Y (ρ k) (σ k) (xSeq k) ≤ C_up) ∧
      ∀ᶠ k in atTop, f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k)) ≤ U k := by
  have hB_comp : IsCompact (insert xBar (range xSeq)) := hx_lim.isCompact_insert_range
  obtain ⟨M, hM_pos, hM_ev⟩ := exists_eventually_norm_yStar_zStar_le hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim (insert_range_subset hxSeq hxBar) hB_comp
  obtain ⟨CF, CG, _, hCG_nn, hFG⟩ := exists_base_bounds_on_compact hF.contDiff hB_comp yHat
  obtain ⟨CFf, CGf, _, hCGf_nn, hFGf⟩ := exists_base_bounds_on_compact hf.contDiff hB_comp yHat
  let U : ℕ → ℝ := fun k ↦
    f (xSeq k) yHat + (CG * (M + ‖yHat‖) + σ k * ((M + ‖yHat‖) * M)) * (ρ k)⁻¹
  have hf_lim := tendsto_eval_pair hf.contDiff hx_lim (tendsto_const_nhds (x := yHat))
  have hinv_ρ : Tendsto (fun k ↦ (ρ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρ_lim
  have hU_lim : Tendsto U atTop (𝓝 (f xBar yHat)) := by
    have hnum := (tendsto_const_nhds (x := CG * (M + ‖yHat‖))).add
      (hσ_lim.mul_const ((M + ‖yHat‖) * M))
    simpa only [U, zero_mul, add_zero, mul_zero] using hf_lim.add (hnum.mul hinv_ρ)
  have hall : ∀ᶠ k in atTop,
      -CFf - CGf * (M + ‖yHat‖) ≤ f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k)) ∧
      smoothPhi F f Y (ρ k) (σ k) (xSeq k) ≤ CF + CG * (M + ‖yHat‖) ∧
      f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k)) ≤ U k := by
    filter_upwards [hρ_lim.eventually_gt_atTop 0, hM_ev] with k hρk hMk
    obtain ⟨hyk_M, hzk_M⟩ := hMk (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩)
    set yk := yStar F f Y (ρ k) (σ k) (xSeq k)
    have hyk_Y := yStar_mem hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k)
    have hdist : ‖yk - yHat‖ ≤ M + ‖yHat‖ := (norm_sub_le yk yHat).trans (by linarith)
    obtain ⟨hfx₀, hgfx₀⟩ := hFGf (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩)
    obtain ⟨hFx₀, hgFx₀⟩ := hFG (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩)
    have hu := upper_eval_bound_of_strongConcave hF (hxSeq k) hyHat.1 hyk_Y
    have hmulF := mul_le_mul hgFx₀ hdist (norm_nonneg _) hCG_nn
    have hmu_sq : 0 ≤ (μ / 2) * ‖yk - yHat‖ ^ 2 := by
      nlinarith [hF.mu_pos.le, sq_nonneg ‖yk - yHat‖]
    refine ⟨?_, ?_, ?_⟩
    · have hconc_f : StrongConcaveOn Y 0 (-(f (xSeq k))) := by
        rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, neg_neg]
        exact strongConvexOn_zero.mpr (hf.convexOn (xSeq k) (hxSeq k))
      have hfd : HasFDerivAt (-(f (xSeq k))) (innerSL ℝ (-gradY f (xSeq k) yHat)) yHat := by
        refine (hasFDerivAt_gradY hf.contDiff (xSeq k) yHat).neg.congr_fderiv ?_; ext w; simp
      have hineq := Optimization.le_add_inner_sub_half_of_strongConcaveOn hconc_f hyHat.1 hyk_Y hfd
      simp only [Pi.neg_apply, inner_neg_left, zero_div, zero_mul, sub_zero] at hineq
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (gradY f (xSeq k) yHat) (yk - yHat))
      linarith [neg_le_of_abs_le hfx₀, mul_le_mul hgfx₀ hdist (norm_nonneg _) hCGf_nn]
    · linarith [smoothPhi_le_eval_yStar hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k),
        le_of_abs_le hFx₀]
    · have hm := mul_eval_yStar_sub_le hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k) hyHat.1
      have hσ_mul := mul_le_mul_of_nonneg_left
        (mul_le_mul hdist hzk_M (norm_nonneg _) (by positivity)) (hσ_pos k).le
      have hdiv := (le_div_iff₀ hρk).mpr (by linarith :
        (f (xSeq k) yk - f (xSeq k) yHat) * ρ k ≤ CG * (M + ‖yHat‖) + σ k * ((M + ‖yHat‖) * M))
      dsimp only [U]; rw [← div_eq_mul_inv]; linarith
  exact ⟨U, hU_lim, ⟨_, hall.mono fun _ h ↦ h.1⟩, ⟨_, hall.mono fun _ h ↦ h.2.1⟩,
    hall.mono fun _ h ↦ h.2.2⟩

/-- Extended-real `limsup` bound
`limsup_{k → ∞} f(x_k, y*_{ρ_k,σ_k}(x_k)) ≤ inf_{y ∈ Y} f(x̄, y)`. -/
theorem limsup_eval_yStar_le_sInf_ereal {xSeq : ℕ → E₁} {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X)
    (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    limsup (fun k ↦ (f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k)) : EReal)) atTop ≤
      ((sInf ((f xBar) '' Y) : ℝ) : EReal) := by
  obtain ⟨yHat, hyHat⟩ := hf.sol_nonempty xBar hxBar
  rw [sInf_eval_eq_of_mem_lowerSolSet hyHat]
  obtain ⟨U, hU_lim, _, _, hev⟩ := eventually_eval_yStar_le_bound hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hyHat
  exact (limsup_le_limsup (hev.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)).trans_eq
    (EReal.tendsto_coe.mpr hU_lim).limsup_eq

/-- Real-valued `limsup` bound `limsup_{k → ∞} f(x_k, y*_{ρ_k,σ_k}(x_k)) ≤ inf_{y ∈ Y} f(x̄, y)`. -/
theorem limsup_eval_yStar_le_sInf {xSeq : ℕ → E₁} {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X)
    (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    limsup (fun k ↦ f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k))) atTop ≤
      sInf ((f xBar) '' Y) := by
  obtain ⟨yHat, hyHat⟩ := hf.sol_nonempty xBar hxBar
  obtain ⟨_, _, hlow, _, _⟩ := eventually_eval_yStar_le_bound hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hyHat
  exact limsup_le_of_ereal hlow
    (limsup_eval_yStar_le_sInf_ereal hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim)

/-- Every accumulation point `ȳ` of `{y*_{ρ_k,σ_k}(x_k)}` lies in `S(x̄)`. -/
theorem clusterPt_yStar_mem_lowerSolSet {xSeq : ℕ → E₁} {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X)
    (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) {yBar : E₂}
    (hacc : MapClusterPt yBar atTop (fun k ↦ yStar F f Y (ρ k) (σ k) (xSeq k))) :
    yBar ∈ lowerSolSet f Y xBar := by
  obtain ⟨yHat, hyHat⟩ := hf.sol_nonempty xBar hxBar
  obtain ⟨U, hU_lim, _, _, hev⟩ := eventually_eval_yStar_le_bound hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hyHat
  obtain ⟨φ, hφ_mono, hy_sub⟩ := hacc.tendsto_subseq
  have hy_mem_ev := (hρ_lim.eventually_gt_atTop 0).mono fun k hρk ↦
    yStar_mem hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k)
  have hyBar_Y := hY_cl.mem_of_tendsto hy_sub (hφ_mono.tendsto_atTop.eventually hy_mem_ev)
  have hle_hat := le_of_tendsto_of_tendsto
    (tendsto_eval_pair hf.contDiff (hx_lim.comp hφ_mono.tendsto_atTop) hy_sub)
    (hU_lim.comp hφ_mono.tendsto_atTop) (hφ_mono.tendsto_atTop.eventually hev)
  exact ⟨hyBar_Y, fun z hz ↦ hle_hat.trans (hyHat.2 hz)⟩
private lemma exists_subseq_yStar_mem_lowerSolSet [FiniteDimensional ℝ E₂] {xSeq : ℕ → E₁}
    {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ yBar ∈ lowerSolSet f Y xBar, ∃ ms : ℕ → ℕ, StrictMono ms ∧
      Tendsto (fun j ↦ yStar F f Y (ρ (ns (ms j))) (σ (ns (ms j))) (xSeq (ns (ms j))))
        atTop (𝓝 yBar) := by
  obtain ⟨M, _, hM_ev⟩ := exists_eventually_norm_yStar_zStar_le hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim (insert_range_subset hxSeq hxBar) hx_lim.isCompact_insert_range
  have hfreq := (hns.eventually (hM_ev.mono fun k hk ↦
    mem_closedBall_zero_iff.mpr (hk (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩)).1)).frequently
  obtain ⟨yBar, _, ms, hms_mono, hy_lim⟩ := (isCompact_closedBall (0 : E₂) M).tendsto_subseq' hfreq
  have hidx_lim : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms_mono.tendsto_atTop
  exact ⟨yBar, clusterPt_yStar_mem_lowerSolSet hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim
    hxSeq hxBar hx_lim (MapClusterPt.of_comp hidx_lim hy_lim.mapClusterPt), ms, hms_mono, hy_lim⟩

/-- In finite-dimensional `E₂`, `f(x_k, y*_{ρ_k,σ_k}(x_k)) → inf_{y ∈ Y} f(x̄, y)`. -/
theorem tendsto_eval_yStar_sInf [FiniteDimensional ℝ E₂] {xSeq : ℕ → E₁} {xBar : E₁}
    (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ f (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k))) atTop
      (𝓝 (sInf ((f xBar) '' Y))) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨yBar, hyBar_sol, ms, hms_mono, hy_lim⟩ := exists_subseq_yStar_mem_lowerSolSet
    hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hns
  exact ⟨ms, sInf_eval_eq_of_mem_lowerSolSet hyBar_sol ▸
    tendsto_eval_pair hf.contDiff (hx_lim.comp (hns.comp hms_mono.tendsto_atTop)) hy_lim⟩
private lemma limsup_smoothPhi_seq_le_pboValue_ereal [FiniteDimensional ℝ E₂] {xSeq : ℕ → E₁}
    {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X)
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    limsup (fun k ↦ (smoothPhi F f Y (ρ k) (σ k) (xSeq k) : EReal)) atTop ≤
      (pboValue F f Y xBar : EReal) := by
  rw [limsup_le_iff]; intro c hc
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_real_btwn_ereal hc
  have hφ_lt_a : pboValue F f Y xBar < a := EReal.coe_lt_coe_iff.mp ha_gt
  have hφ_le_F := (hρ_lim.eventually_gt_atTop 0).mono fun k hρk ↦
    smoothPhi_le_eval_yStar hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k)
  suffices hev_real : ∀ᶠ k in atTop, smoothPhi F f Y (ρ k) (σ k) (xSeq k) < a from
    hev_real.mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mpr hk).trans ha_lt
  by_contra hnot; rw [not_eventually] at hnot
  have hfreq : ∃ᶠ k in atTop, a ≤ F (xSeq k) (yStar F f Y (ρ k) (σ k) (xSeq k)) :=
    (hnot.and_eventually hφ_le_F).mono fun _ ⟨hge, hleF⟩ ↦ by linarith
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨yBar, hyBar_sol, θ, hθ_mono, hy_sub⟩ := exists_subseq_yStar_mem_lowerSolSet
    hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hψ_mono.tendsto_atTop
  have hF_lim := tendsto_eval_pair hF.contDiff
    (hx_lim.comp (hψ_mono.comp hθ_mono).tendsto_atTop) hy_sub
  linarith [ge_of_tendsto' hF_lim fun m ↦ hψ_prop (θ m),
    eval_le_pboValue hY_cl hF hf hxBar hyBar_sol]

/-- Pointwise extended-real `limsup` upper bound `limsup_{k → ∞} φ_{ρ_k,σ_k}(x) ≤ φ(x)`. -/
theorem limsup_smoothPhi_le_pboValue_ereal [FiniteDimensional ℝ E₂] {x : E₁} (hx : x ∈ X) :
    limsup (fun k ↦ (smoothPhi F f Y (ρ k) (σ k) x : EReal)) atTop ≤ (pboValue F f Y x : EReal) :=
  limsup_smoothPhi_seq_le_pboValue_ereal hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim
    (fun _ ↦ hx) hx tendsto_const_nhds

/-- Pointwise real-valued `limsup` upper bound `limsup_{k → ∞} φ_{ρ_k,σ_k}(x) ≤ φ(x)`. -/
theorem limsup_smoothPhi_le_pboValue [FiniteDimensional ℝ E₂] {x : E₁} (hx : x ∈ X) :
    limsup (fun k ↦ smoothPhi F f Y (ρ k) (σ k) x) atTop ≤ pboValue F f Y x := by
  refine limsup_le_of_ereal ⟨pboValue F f Y x - (1 / 2) * ‖upperOpt F f Y x‖ ^ 2, ?_⟩
    (limsup_smoothPhi_le_pboValue_ereal hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hx)
  filter_upwards [hρ_lim.eventually_gt_atTop 0,
    (tendsto_order.mp hσ_lim).2 1 zero_lt_one] with k hρk hσ1
  have hlow := pboValue_sub_half_norm_sq_le_smoothPhi hY_cl hY_conv hF hf hρk (hσ_pos k) hx
  nlinarith [hσ1.le, sq_nonneg ‖upperOpt F f Y x‖]

/-- Optimal-value extended-real `limsup` bound
`limsup_{k → ∞} (inf_{x ∈ X} φ_{ρ_k,σ_k}(x)) ≤ inf_{x ∈ X} φ(x)`. -/
theorem limsup_iInf_smoothPhi_le [FiniteDimensional ℝ E₂] :
    limsup (fun k ↦ ⨅ x ∈ X, (smoothPhi F f Y (ρ k) (σ k) x : EReal)) atTop ≤
      ⨅ x ∈ X, (pboValue F f Y x : EReal) :=
  le_iInf₂ fun x hx ↦ (limsup_le_limsup (Eventually.of_forall fun k ↦
    biInf_le (fun x' ↦ (smoothPhi F f Y (ρ k) (σ k) x' : EReal)) hx)).trans
    (limsup_smoothPhi_le_pboValue_ereal hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hx)

/-- Real-valued `sInf` version of the optimal-value `limsup` bound when `X` is nonempty and
`φ_{ρ_k,σ_k}` is eventually uniformly bounded below on `X`. -/
theorem limsup_sInf_smoothPhi_le [FiniteDimensional ℝ E₂] (hX_ne : X.Nonempty)
    (hbdd : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ X, C ≤ smoothPhi F f Y (ρ k) (σ k) x) :
    limsup (fun k ↦ sInf ((smoothPhi F f Y (ρ k) (σ k)) '' X)) atTop ≤
      sInf ((pboValue F f Y) '' X) := by
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_φ : BddBelow ((pboValue F f Y) '' X) := ⟨C, by
    rintro _ ⟨x, hx, rfl⟩; by_contra hlt
    have hev := eventually_lt_of_limsup_lt ((limsup_smoothPhi_le_pboValue_ereal hY_cl hY_conv hF hf
      hσ_pos hρ_lim hσ_lim hx).trans_lt (EReal.coe_lt_coe_iff.mpr (not_le.mp hlt)))
    obtain ⟨k, hk1, hk2⟩ := (hev.and hC).exists
    linarith [EReal.coe_lt_coe_iff.mp hk1, hk2 x hx]⟩
  have heq : ∀ᶠ k in atTop, ((sInf ((smoothPhi F f Y (ρ k) (σ k)) '' X) : ℝ) : EReal) =
      ⨅ x ∈ X, (smoothPhi F f Y (ρ k) (σ k) x : EReal) :=
    hC.mono fun _ hk ↦
      (iInf_coe_ereal_eq_sInf hX_ne ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hk x hx⟩).symm
  have hlow : ∃ C₀, ∀ᶠ k in atTop, C₀ ≤ sInf ((smoothPhi F f Y (ρ k) (σ k)) '' X) :=
    ⟨C, hC.mono fun _ hk ↦ le_csInf (hX_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hk x hx)⟩
  refine limsup_le_of_ereal hlow ?_
  rw [limsup_congr heq, ← iInf_coe_ereal_eq_sInf hX_ne hbdd_φ]
  exact limsup_iInf_smoothPhi_le hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim

/-- Convergence of the optimal values in `EReal` when either `X` or `Y` is bounded. -/
theorem tendsto_iInf_smoothPhi [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hXY : IsBounded X ∨ IsBounded Y) :
    Tendsto (fun k ↦ ⨅ x ∈ X, (smoothPhi F f Y (ρ k) (σ k) x : EReal)) atTop
      (𝓝 (⨅ x ∈ X, (pboValue F f Y x : EReal))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_
    (limsup_iInf_smoothPhi_le hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim)
  obtain ⟨M, _, hM⟩ := exists_upperOpt_bound_of_bdd_XY hY_cl hF hf hXY
  rw [le_liminf_iff]; intro c hc
  by_cases hX_ne : X.Nonempty
  · obtain ⟨a, ha_gt, ha_lt⟩ := exists_real_btwn_ereal hc
    obtain ⟨b, hb_gt, hb_lt⟩ := exists_real_btwn_ereal ha_lt
    have hab : a < b := EReal.coe_lt_coe_iff.mp hb_gt
    have hb_le : ∀ x ∈ X, b ≤ pboValue F f Y x := fun x hx ↦
      EReal.coe_le_coe_iff.mp (hb_lt.le.trans (biInf_le (fun z ↦ (pboValue F f Y z : EReal)) hx))
    have hσM_lim : Tendsto (fun k ↦ (σ k / 2) * M ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div, zero_mul] using (hσ_lim.div_const 2).mul_const (M ^ 2)
    filter_upwards [hρ_lim.eventually_gt_atTop 0,
      (tendsto_order.mp hσM_lim).2 (b - a) (sub_pos.mpr hab)] with k hρk hσk
    refine ha_gt.trans_le (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_)
    linarith [pboValue_sub_bound_le_smoothPhi hY_cl hY_conv hF hf hρk (hσ_pos k) hx (hM x hx),
      hb_le x hx]
  · rw [not_nonempty_iff_eq_empty] at hX_ne; subst hX_ne
    simp only [mem_empty_iff_false, iInf_false, iInf_top] at hc ⊢
    exact Eventually.of_forall fun _ ↦ hc

/-- Real-valued `sInf` convergence of the optimal values when `X` is nonempty, `φ` is bounded
below on `X`, and either `X` or `Y` is bounded. -/
theorem tendsto_sInf_smoothPhi [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hX_ne : X.Nonempty) (hbdd : BddBelow ((pboValue F f Y) '' X))
    (hXY : IsBounded X ∨ IsBounded Y) :
    Tendsto (fun k ↦ sInf ((smoothPhi F f Y (ρ k) (σ k)) '' X)) atTop
      (𝓝 (sInf ((pboValue F f Y) '' X))) := by
  have he := tendsto_iInf_smoothPhi hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hXY
  rw [iInf_coe_ereal_eq_sInf hX_ne hbdd] at he
  obtain ⟨M, _, hM⟩ := exists_upperOpt_bound_of_bdd_XY hY_cl hF hf hXY; obtain ⟨C₀, hC₀⟩ := hbdd
  have heq_ev : ∀ᶠ k in atTop,
      ((sInf ((smoothPhi F f Y (ρ k) (σ k)) '' X) : ℝ) : EReal) =
        ⨅ x ∈ X, (smoothPhi F f Y (ρ k) (σ k) x : EReal) := by
    filter_upwards [hρ_lim.eventually_gt_atTop 0] with k hρk
    refine (iInf_coe_ereal_eq_sInf hX_ne ⟨C₀ - (σ k / 2) * M ^ 2, ?_⟩).symm; rintro _ ⟨x, hx, rfl⟩
    linarith [pboValue_sub_bound_le_smoothPhi hY_cl hY_conv hF hf hρk (hσ_pos k) hx (hM x hx),
      hC₀ ⟨x, hx, rfl⟩]
  exact EReal.tendsto_coe.mp (he.congr' (heq_ev.mono fun _ hk ↦ hk.symm))

section WithLsc
variable (hlsc : LowerSemicontinuousOn (pboValue F f Y) X)
include hlsc

/-- Extended-real epi-convergence `liminf` inequality `φ(x̄) ≤ liminf_{k → ∞} φ_{ρ_k,σ_k}(x_k)`. -/
theorem pboValue_le_liminf_smoothPhi_ereal {xSeq : ℕ → E₁} {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X)
    (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    (pboValue F f Y xBar : EReal) ≤
      liminf (fun k ↦ (smoothPhi F f Y (ρ k) (σ k) (xSeq k) : EReal)) atTop := by
  obtain ⟨M, _, hM⟩ := exists_norm_upperOpt_le hY_cl hF hf
    (insert_range_subset hxSeq hxBar) hx_lim.isCompact_insert_range
  rw [le_liminf_iff]; intro c hc
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_real_btwn_ereal hc
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_real_btwn_ereal ha_lt
  have hab : a < b := EReal.coe_lt_coe_iff.mp hb_gt
  have hx_nhds := tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hxSeq⟩
  have hev_φ := hx_nhds.eventually ((hlsc xBar hxBar) b (EReal.coe_lt_coe_iff.mp hb_lt))
  have hσM_lim : Tendsto (fun k ↦ (σ k / 2) * M ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (hσ_lim.div_const 2).mul_const (M ^ 2)
  filter_upwards [hρ_lim.eventually_gt_atTop 0, hev_φ,
    (tendsto_order.mp hσM_lim).2 (b - a) (sub_pos.mpr hab)] with k hρk hbk hσk
  have hlow := pboValue_sub_bound_le_smoothPhi hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k)
    (hM (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩))
  exact ha_gt.trans (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- Real-valued epi-convergence `liminf` inequality `φ(x̄) ≤ liminf_{k → ∞} φ_{ρ_k,σ_k}(x_k)`. -/
theorem pboValue_le_liminf_smoothPhi {xSeq : ℕ → E₁} {xBar : E₁} (hxSeq : ∀ k, xSeq k ∈ X)
    (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    pboValue F f Y xBar ≤ liminf (fun k ↦ smoothPhi F f Y (ρ k) (σ k) (xSeq k)) atTop := by
  obtain ⟨yHat, hyHat⟩ := hf.sol_nonempty xBar hxBar
  obtain ⟨_, _, _, hup, _⟩ := eventually_eval_yStar_le_bound hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hyHat
  exact le_liminf_of_ereal hup (pboValue_le_liminf_smoothPhi_ereal hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hlsc hxSeq hxBar hx_lim)

/-- Subsequential convergence of smoothed minimizers: any accumulation point `x̄ ∈ X` of
`x_k ∈ argmin_{x ∈ X} φ_{ρ_k,σ_k}(x)` minimizes `φ` on `X`. -/
theorem isMinOn_pboValue_of_clusterPt [FiniteDimensional ℝ E₂] {xSeq : ℕ → E₁}
    (hxSeq_mem : ∀ k, xSeq k ∈ X)
    (hxSeq_min : ∀ k, IsMinOn (smoothPhi F f Y (ρ k) (σ k)) X (xSeq k))
    {xBar : E₁} (hxBar : xBar ∈ X) (hacc : MapClusterPt xBar atTop xSeq) :
    IsMinOn (pboValue F f Y) X xBar := by
  obtain ⟨φ, hφ_mono, hx_sub⟩ := hacc.tendsto_subseq; intro x hx
  have hρ_sub := hρ_lim.comp hφ_mono.tendsto_atTop; have hσ_sub := hσ_lim.comp hφ_mono.tendsto_atTop
  have h1 := pboValue_le_liminf_smoothPhi_ereal hY_cl hY_conv hF hf
    (fun j ↦ hσ_pos (φ j)) hρ_sub hσ_sub hlsc (fun j ↦ hxSeq_mem (φ j)) hxBar hx_sub
  have h2 : liminf (fun j ↦ (smoothPhi F f Y (ρ (φ j)) (σ (φ j)) (xSeq (φ j)) : EReal)) atTop ≤
      limsup (fun j ↦ (smoothPhi F f Y (ρ (φ j)) (σ (φ j)) x : EReal)) atTop :=
    (liminf_le_limsup).trans (limsup_le_limsup (Eventually.of_forall fun j ↦
      EReal.coe_le_coe_iff.mpr (hxSeq_min (φ j) hx)))
  have h3 := limsup_smoothPhi_le_pboValue_ereal hY_cl hY_conv hF hf
    (fun j ↦ hσ_pos (φ j)) hρ_sub hσ_sub hx
  exact EReal.coe_le_coe_iff.mp ((h1.trans h2).trans h3)

/-- Closed-domain corollary of `isMinOn_pboValue_of_clusterPt`. -/
theorem isMinOn_pboValue_of_clusterPt_of_isClosed [FiniteDimensional ℝ E₂] (hX_cl : IsClosed X)
    {xSeq : ℕ → E₁} (hxSeq_mem : ∀ k, xSeq k ∈ X)
    (hxSeq_min : ∀ k, IsMinOn (smoothPhi F f Y (ρ k) (σ k)) X (xSeq k))
    {xBar : E₁} (hacc : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧ IsMinOn (pboValue F f Y) X xBar := by
  have hxBar := hX_cl.mem_of_mapClusterPt hacc (Eventually.of_forall hxSeq_mem)
  exact ⟨hxBar, isMinOn_pboValue_of_clusterPt hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hlsc hxSeq_mem hxSeq_min hxBar hacc⟩

/-- Asymptotic convergence `y*_{ρ_k,σ_k}(x_k), z*_{ρ_k,σ_k}(x_k) → y*(x̄)`. -/
theorem tendsto_yStar_zStar_upperOpt [FiniteDimensional ℝ E₂] {xSeq : ℕ → E₁} {xBar : E₁}
    (hxSeq : ∀ k, xSeq k ∈ X) (hxBar : xBar ∈ X) (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ yStar F f Y (ρ k) (σ k) (xSeq k)) atTop (𝓝 (upperOpt F f Y xBar)) ∧
      Tendsto (fun k ↦ zStar F f Y (ρ k) (σ k) (xSeq k)) atTop (𝓝 (upperOpt F f Y xBar)) := by
  set yk := fun k ↦ yStar F f Y (ρ k) (σ k) (xSeq k)
  set zk := fun k ↦ zStar F f Y (ρ k) (σ k) (xSeq k); set u := fun k ↦ upperOpt F f Y (xSeq k)
  have hu_lim := tendsto_upperOpt hY_cl hF hf hlsc hxSeq hxBar hx_lim
  have hB_sub := insert_range_subset hxSeq hxBar; have hB_comp := hx_lim.isCompact_insert_range
  obtain ⟨M, hM_pos, hM_ev⟩ := exists_eventually_norm_yStar_zStar_le hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hB_sub hB_comp
  obtain ⟨Mu, _, hMu⟩ := exists_norm_upperOpt_le hY_cl hF hf hB_sub hB_comp
  have hineq_ev : ∀ᶠ k in atTop,
      -(σ k * ((M + Mu) * M)) ≤ F (xSeq k) (yk k) - F (xSeq k) (u k) := by
    filter_upwards [hρ_lim.eventually_gt_atTop 0, hM_ev] with k hρk hMk
    obtain ⟨hyk_M, hzk_M⟩ := hMk (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩)
    have huk_M := hMu (xSeq k) (mem_insert_of_mem _ ⟨k, rfl⟩)
    have huk_sol := upperOpt_mem_lowerSolSet hY_cl hF hf (hxSeq k)
    have hyk_Y := yStar_mem hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k)
    have hm := mul_eval_yStar_sub_le hY_cl hY_conv hF hf hρk (hσ_pos k) (hxSeq k) huk_sol.1
    have hf_nn := mul_nonneg hρk.le (sub_nonneg.mpr (huk_sol.2 hyk_Y))
    have hdist : ‖yk k - u k‖ ≤ M + Mu := (norm_sub_le (yk k) (u k)).trans (by linarith)
    have hσ_mul := mul_le_mul_of_nonneg_left
      (mul_le_mul hdist hzk_M (norm_nonneg _) (by positivity)) (hσ_pos k).le
    linarith
  have hyk_lim : Tendsto yk atTop (𝓝 (upperOpt F f Y xBar)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨yBar, hyBar_sol, ms, hms_mono, hy_sub⟩ := exists_subseq_yStar_mem_lowerSolSet
      hY_cl hY_conv hF hf hσ_pos hρ_lim hσ_lim hxSeq hxBar hx_lim hns
    have hidx : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms_mono.tendsto_atTop
    have hσ_sub : Tendsto (fun j ↦ σ (ns (ms j))) atTop (𝓝 0) := hσ_lim.comp hidx
    have hLHS : Tendsto (fun j ↦ -(σ (ns (ms j)) * ((M + Mu) * M))) atTop (𝓝 0) := by
      simpa only [zero_mul, neg_zero] using (hσ_sub.mul_const ((M + Mu) * M)).neg
    have hRHS := (tendsto_eval_pair hF.contDiff (hx_lim.comp hidx) hy_sub).sub
      (tendsto_eval_pair hF.contDiff (hx_lim.comp hidx) (hu_lim.comp hidx))
    have hdiff_nn := le_of_tendsto_of_tendsto hLHS hRHS (hidx.eventually hineq_ev)
    have hφ_eq := pboValue_eq_eval_upperOpt hY_cl hF hf hxBar
    have hyBar_max : IsMaxOn (F xBar) (lowerSolSet f Y xBar) yBar :=
      fun w hw ↦ (eval_le_pboValue hY_cl hF hf hxBar hw).trans (by linarith)
    exact ⟨ms, eq_upperOpt_of_isMaxOn hY_cl hF hf hxBar hyBar_sol hyBar_max ▸ hy_sub⟩
  refine ⟨hyk_lim, ?_⟩
  have hle_ev : ∀ᶠ k in atTop, ‖zk k - yk k‖ ≤ ‖u k - yk k‖ :=
    (hρ_lim.eventually_gt_atTop 0).mono fun k hρk ↦ norm_zStar_sub_yStar_le hY_cl hY_conv hF hf
      hρk (hσ_pos k) (hxSeq k) (upperOpt_mem_lowerSolSet hY_cl hF hf (hxSeq k))
  have hu_sub_y : Tendsto (fun k ↦ ‖u k - yk k‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu_lim.sub hyk_lim).norm
  have hdiff_zero := squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle_ev hu_sub_y
  simpa only [add_zero, add_sub_cancel] using
    hyk_lim.add (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero)

/-- Uniform eventual upper approximation `φ_{ρ_k,σ_k}(x) ≤ φ(x) + ε` on compact `X`. -/
theorem eventually_smoothPhi_le_pboValue_add [FiniteDimensional ℝ E₂] (hX_comp : IsCompact X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ X, smoothPhi F f Y (ρ k) (σ k) x ≤ pboValue F f Y x + ε := by
  by_contra hnot; rw [not_eventually] at hnot
  have hfreq : ∃ᶠ k in atTop, ∃ x ∈ X, pboValue F f Y x + ε < smoothPhi F f Y (ρ k) (σ k) x :=
    hnot.mono fun _ hk ↦ by push Not at hk; exact hk
  obtain ⟨ψ, hψ_mono, hψ_ex⟩ := extraction_of_frequently_atTop hfreq
  choose xSeq hxSeq hgt using hψ_ex
  obtain ⟨xBar, hxBar, θ, hθ_mono, hx_sub⟩ := hX_comp.tendsto_subseq hxSeq
  have hφ_mono := hψ_mono.comp hθ_mono
  have hx_nhds := tendsto_nhdsWithin_iff.mpr ⟨hx_sub, Eventually.of_forall fun m ↦ hxSeq (θ m)⟩
  have hev_lsc : ∀ᶠ m in atTop, pboValue F f Y xBar - ε / 2 < pboValue F f Y (xSeq (θ m)) :=
    hx_nhds.eventually ((hlsc xBar hxBar) (pboValue F f Y xBar - ε / 2) (by linarith))
  have he_sup := limsup_smoothPhi_seq_le_pboValue_ereal hY_cl hY_conv hF hf
    (fun m ↦ hσ_pos (ψ (θ m))) (hρ_lim.comp hφ_mono.tendsto_atTop)
    (hσ_lim.comp hφ_mono.tendsto_atTop) (fun m ↦ hxSeq (θ m)) hxBar hx_sub
  have hc : (pboValue F f Y xBar : EReal) < ((pboValue F f Y xBar + ε / 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  have hev_up : ∀ᶠ m in atTop,
      smoothPhi F f Y (ρ (ψ (θ m))) (σ (ψ (θ m))) (xSeq (θ m)) < pboValue F f Y xBar + ε / 2 :=
    (eventually_lt_of_limsup_lt (he_sup.trans_lt hc)).mono fun _ hm ↦ EReal.coe_lt_coe_iff.mp hm
  obtain ⟨m, hm_lsc, hm_up⟩ := (hev_lsc.and hev_up).exists; linarith [hgt (θ m)]

/-- Threshold-index form of `eventually_smoothPhi_le_pboValue_add`. -/
theorem exists_smoothPhi_le_pboValue_add [FiniteDimensional ℝ E₂] (hX_comp : IsCompact X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ X, smoothPhi F f Y (ρ k) (σ k) x ≤ pboValue F f Y x + ε :=
  eventually_atTop.mp (eventually_smoothPhi_le_pboValue_add hY_cl hY_conv hF hf
    hσ_pos hρ_lim hσ_lim hlsc hX_comp hε)
end WithLsc
end SeqLimits
end WithConvexY
end PboContext
end Papers.arxiv_2509_26240
