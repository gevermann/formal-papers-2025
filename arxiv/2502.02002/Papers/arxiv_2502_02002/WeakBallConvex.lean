module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2502_02002.BallConvex

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Weak Ball-Convexity and Halved-Exponent Linear Convergence (Appendix E.3)

Formalizes Subsection E.3 (`\label{sec:bpm_lin_conv_weak}`, `main.tex:1465–1525`) of
`arXiv:2502.02002v2` on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

- **Assumption E.18**: `IsWeaklyBallConvexWith`,
  `IsWeaklyBallConvexAt`, `IsWeaklyBallConvex`, and bridges from `IsBallConvex`.
- **Remark E.19 (`main.tex:1480–1482`)**: `exists_pos_radius_isBallConvexWith_zero_of_isBounded`
  proving that any proper potential with nonempty minimizer set and bounded effective domain
  satisfies `brox f t x ⊆ minimizers f`, `IsBallConvexWith f t 0`, and `IsWeaklyBallConvex f t`
  for sufficiently large `t > 0`.
- **Remark E.20 (`main.tex:1484–1486`)**: valid weak-`B_t`-convexity counterparts of Theorem E.1,
  Proposition E.6, Corollary E.9, and witness-specialized (`x_star`) Lemma E.3, Proposition E.7
  (plus singleton-minimizer `infDist` and `convexHull` corollaries), and Corollary E.11, paired
  with the multi-minimizer counterexample `not_remark_e20_multi_minimizer`.
- **Theorem E.21**: two-step separation
  `bpm_two_step_norm_sub_gt_of_isWeaklyBallConvexAt` and halved-exponent linear convergence
  `bpm_weakBallConvex_suboptimality_le`, `bpm_weakBallConvex_suboptimality_rpow_le`,
  `exists_bpm_weakBallConvex_suboptimality_le`, and
  `exists_bpm_weakBallConvex_suboptimality_rpow_le`.

## Formalization Notes

- **Remark E.20 (`main.tex`, lines 1484–1486 in
  `arXiv:2502.02002v2`)**: asserts without qualification that Theorem E.1, Lemma E.3,
  Proposition E.4, Proposition E.6, Proposition E.7, Corollary E.9, and Corollary E.11 continue
  to hold under Assumption E.18.
  Because Assumption E.18 existentially fixes a single optimal point `x_star ∈ minimizers f`,
  Theorem E.1, Proposition E.6, Corollary E.9, and the witness-specialized (`x_star`) versions of
  Lemma E.3, Proposition E.7 (`f u < f x` and, when `u ∉ minimizers f`,
  `‖u - x_star‖ < ‖x - x_star‖`), and Corollary E.11 hold (and all seven hold unconditionally when
  `minimizers f = {x_star}`). However, when `|minimizers f| ≥ 2`, Proposition E.4,
  arbitrary-minimizer Lemma E.3, set-distance decrease `infDist u 𝒳_f < infDist x 𝒳_f` in
  Proposition E.7, and arbitrary-minimizer Corollary E.11 fail on the proper, closed potential
  `weakRemarkCounterexampleObj` on `ℝ^1` (`not_remark_e20_multi_minimizer`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_02002
open Filter Metric Set TauCeti Topology VariationalAnalysis
open scoped Pointwise RealInnerProductSpace

private lemma toReal_lt_toReal_of_lt_w {a b : EReal} (hab : a < b) (ha : a ≠ ⊥) (hb : b ≠ ⊤) :
    a.toReal < b.toReal := by
  rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal (ne_top_of_lt hab) ha,
    EReal.coe_toReal hb (ne_bot_of_gt hab)]

private lemma norm_sub_sq_le_of_inner_pos_w {d : ℕ} {x u y : EuclideanSpace ℝ (Fin d)}
    (h : 0 < ⟪x - u, u - y⟫) : ‖u - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖x - u‖ ^ 2 ∧ ‖u - y‖ ≤ ‖x - y‖ := by
  have h3 := inner_sub_sub_eq_half_norm_sq x y u
  rw [show y - u = -(u - y) by abel, inner_neg_right] at h3
  refine ⟨by linarith, not_lt.1 fun hgt ↦ ?_⟩
  nlinarith [sq_nonneg ‖x - u‖, norm_nonneg (x - y), norm_nonneg (u - y)]

private lemma one_step_algebra_w {Δ₀ Δ₁ c r d₁ : ℝ} (hd₁ : 0 < d₁) (hr : 0 ≤ r)
    (h₁ : Δ₁ ≤ c * (r * d₁)) (h₂ : c * r ^ 2 ≤ Δ₀ - Δ₁) : Δ₁ ≤ (1 + r / d₁)⁻¹ * Δ₀ := by
  have hfac : 0 < 1 + r / d₁ := add_pos_of_pos_of_nonneg one_pos (div_nonneg hr hd₁.le)
  have hmul := mul_le_mul_of_nonneg_right h₁ (div_nonneg hr hd₁.le)
  have hinv := mul_le_mul_of_nonneg_left (show (1 + r / d₁) * Δ₁ ≤ Δ₀ by
    linarith [show c * (r * d₁) * (r / d₁) = c * r ^ 2 by field_simp [hd₁.ne']]) (inv_pos.2 hfac).le
  rwa [inv_mul_cancel_left₀ hfac.ne'] at hinv

private lemma fin1_ext_w {x y : EuclideanSpace ℝ (Fin 1)} : x = y ↔ x 0 = y 0 :=
  ⟨fun h ↦ congrArg (· 0) h, fun h ↦ by ext i; rw [Fin.eq_zero i]; exact h⟩
private lemma fin1_single_w (s : ℝ) : (EuclideanSpace.single (0 : Fin 1) s) 0 = s := by simp
private lemma fin1_norm_w (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma fin1_dist_w (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, fin1_norm_w, PiLp.sub_apply]
private lemma fin1_inner_w (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

section WeakBallConvexDefs
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
  {x_star : EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Weak `B_t`-convexity of `f` at `x_star ∈ minimizers f` with explicit modulus `c`. -/
def IsWeaklyBallConvexWith (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsProperPotential f ∧ x_star ∈ minimizers f ∧ (∀ x, 0 ≤ c x) ∧
    ∀ x ∈ effDom f, ∀ u ∈ brox f t x,
      (f u).toReal - (f x_star).toReal ≤ c x * ⟪x - u, u - x_star⟫ ∧
      c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal

theorem isWeaklyBallConvexWith_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeaklyBallConvexWith f t x_star c = (IsProperPotential f ∧ x_star ∈ minimizers f ∧
      (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x,
        (f u).toReal - (f x_star).toReal ≤ c x * ⟪x - u, u - x_star⟫ ∧
        c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal) := rfl

@[simp, grind =] theorem isWeaklyBallConvexWith_iff :
    IsWeaklyBallConvexWith f t x_star c ↔ IsProperPotential f ∧ x_star ∈ minimizers f ∧
      (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x,
        (f u).toReal - (f x_star).toReal ≤ c x * ⟪x - u, u - x_star⟫ ∧
        c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal := Iff.rfl

/-- Weak `B_t`-convexity of a proper potential `f` relative to a global minimizer `x_star`. -/
def IsWeaklyBallConvexAt (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProperPotential f ∧ x_star ∈ minimizers f ∧
    ∃ c : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x,
      (f u).toReal - (f x_star).toReal ≤ c x * ⟪x - u, u - x_star⟫ ∧
      c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal

theorem isWeaklyBallConvexAt_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) : IsWeaklyBallConvexAt f t x_star =
  (IsProperPotential f ∧ x_star ∈ minimizers f ∧ ∃ c : EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x,
      (f u).toReal - (f x_star).toReal ≤ c x * ⟪x - u, u - x_star⟫ ∧
      c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal) := rfl

@[simp, grind =] theorem isWeaklyBallConvexAt_iff : IsWeaklyBallConvexAt f t x_star ↔
  IsProperPotential f ∧ x_star ∈ minimizers f ∧ ∃ c : EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x,
      (f u).toReal - (f x_star).toReal ≤ c x * ⟪x - u, u - x_star⟫ ∧
      c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal := Iff.rfl

@[grind =] theorem isWeaklyBallConvexAt_iff_exists :
    IsWeaklyBallConvexAt f t x_star ↔ ∃ c, IsWeaklyBallConvexWith f t x_star c :=
  ⟨fun ⟨hp, hm, c, hc, hw⟩ ↦ ⟨c, hp, hm, hc, hw⟩, fun ⟨c, hp, hm, hc, hw⟩ ↦ ⟨hp, hm, c, hc, hw⟩⟩

/-- Weak `B_t`-convexity of `f` (existence of a witness `x_star ∈ minimizers f`). -/
def IsWeaklyBallConvex (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ) : Prop :=
  ∃ x_star, IsWeaklyBallConvexAt f t x_star

theorem isWeaklyBallConvex_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ) :
    IsWeaklyBallConvex f t = ∃ x_star, IsWeaklyBallConvexAt f t x_star := rfl

@[simp, grind =] theorem isWeaklyBallConvex_iff :
    IsWeaklyBallConvex f t ↔ ∃ x_star, IsWeaklyBallConvexAt f t x_star := Iff.rfl

/-- Every `B_t`-convex modulus `c` also witnesses weak `B_t`-convexity at every `x_star`. -/
theorem isWeaklyBallConvexWith_of_isBallConvexWith (hbc : IsBallConvexWith f t c)
    (hx_star : x_star ∈ minimizers f) : IsWeaklyBallConvexWith f t x_star c := by
  refine ⟨hbc.1, hx_star, hbc.2.1, fun x hx u hu ↦ ⟨?_,
    mul_norm_sub_sq_le_sub_of_isBallConvexWith hbc hx hu⟩⟩
  have hu_d := mem_effDom_of_mem_brox (dist_nonneg.trans (mem_closedBall.1 hu.1)) hx hu
  have hxs_d := mem_effDom_of_mem_minimizers hbc.1 hx_star
  have h := hbc.2.2 x hx u hu x_star
  rw [← EReal.coe_toReal hu_d (hbc.1.ne_bot u), ← EReal.coe_toReal hxs_d (hbc.1.ne_bot x_star),
    ← EReal.coe_add, EReal.coe_le_coe_iff, show x_star - u = -(u - x_star) by abel,
    inner_neg_right] at h
  linarith

/-- Every `B_t`-convex potential is weakly `B_t`-convex at every `x_star ∈ minimizers f`. -/
theorem isWeaklyBallConvexAt_of_isBallConvex (hf : IsBallConvex f t)
    (hx_star : x_star ∈ minimizers f) : IsWeaklyBallConvexAt f t x_star :=
  let ⟨c, hbc⟩ := hf
  isWeaklyBallConvexAt_iff_exists.2 ⟨c, isWeaklyBallConvexWith_of_isBallConvexWith hbc hx_star⟩

/-- Every `B_t`-convex potential with nonempty `minimizers f` is weakly `B_t`-convex. -/
theorem isWeaklyBallConvex_of_isBallConvex (hf : IsBallConvex f t)
    (hmin : (minimizers f).Nonempty) : IsWeaklyBallConvex f t :=
  let ⟨xs, hxs⟩ := hmin; ⟨xs, isWeaklyBallConvexAt_of_isBallConvex hf hxs⟩

/-- **Remark E.19** (`main.tex:1480–1482`): on a bounded effective domain with nonempty
`minimizers f`, there exists `t > 0` such that `brox f t x ⊆ minimizers f` for all `x ∈ effDom f`,
so `f` is both `B_t`-convex and weakly `B_t`-convex with zero modulus `c = 0`. -/
theorem exists_pos_radius_isBallConvexWith_zero_of_isBounded (hf_prop : IsProperPotential f)
    (hmin : (minimizers f).Nonempty) (hbdd : Bornology.IsBounded (effDom f)) :
    ∃ t : ℝ, 0 < t ∧ (∀ x ∈ effDom f, brox f t x ⊆ minimizers f) ∧
      IsBallConvexWith f t 0 ∧ IsWeaklyBallConvex f t := by
  obtain ⟨x_star, hx_star⟩ := hmin
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x_star
  let t := max R 1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : ∀ x ∈ effDom f, brox f t x ⊆ minimizers f := fun x hx u hu ↦ by
    have hxs_ball : x_star ∈ closedBall x t := mem_closedBall.2 <| by
      rw [dist_comm]; exact (mem_closedBall.1 (hR hx)).trans (le_max_left R 1)
    exact mem_minimizers_iff.2 fun y ↦
      ((mem_brox_iff.1 hu).2 x_star hxs_ball).trans (mem_minimizers_iff.1 hx_star y)
  have hbc0 : IsBallConvexWith f t 0 := ⟨hf_prop, fun _ ↦ le_rfl, fun x hx u hu y ↦ by
    simp only [Pi.zero_apply, zero_mul, EReal.coe_zero, add_zero]
    exact mem_minimizers_iff.1 (hsub x hx hu) y⟩
  exact ⟨t, ht_pos, hsub, hbc0, isWeaklyBallConvex_of_isBallConvex ⟨0, hbc0⟩ ⟨x_star, hx_star⟩⟩
end WeakBallConvexDefs

section WeakBallConvexProperties
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
  {x u x_star : EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Weak Theorem E.1(i): under `IsWeaklyBallConvexWith`, `c x = 0` implies `u ∈ minimizers f`. -/
theorem mem_minimizers_of_apply_eq_zero_of_weak (hw : IsWeaklyBallConvexWith f t x_star c)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) (hc0 : c x = 0) : u ∈ minimizers f := by
  obtain ⟨hf_prop, hx_star, -, hc_weak⟩ := hw
  have hu_d := mem_effDom_of_mem_brox (dist_nonneg.trans (mem_closedBall.1 hu.1)) hx hu
  have hxs_d := mem_effDom_of_mem_minimizers hf_prop hx_star
  have hle := (hc_weak x hx u hu).1; rw [hc0, zero_mul] at hle
  exact mem_minimizers_iff.2 fun y ↦ (show f u ≤ f x_star by
    rw [← EReal.coe_toReal hu_d (hf_prop.ne_bot u),
      ← EReal.coe_toReal hxs_d (hf_prop.ne_bot x_star), EReal.coe_le_coe_iff]
    linarith).trans (mem_minimizers_iff.1 hx_star y)

/-- Under `IsWeaklyBallConvexWith`, any non-optimal `u ∈ brox f t x` forces `0 < c x`. -/
theorem apply_pos_of_notMem_minimizers_of_weak (hw : IsWeaklyBallConvexWith f t x_star c)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) (hu_not : u ∉ minimizers f) : 0 < c x :=
  lt_of_le_of_ne (hw.2.2.1 x) fun h0 ↦
    hu_not (mem_minimizers_of_apply_eq_zero_of_weak hw hx hu h0.symm)

/-- Updating `c x` to `0` when `u ∈ brox f t x ∩ minimizers f` preserves weak `B_t`-convexity. -/
theorem isWeaklyBallConvexWith_update_zero_of_mem_minimizers
    (hw : IsWeaklyBallConvexWith f t x_star c) (hu : u ∈ brox f t x) (hu_min : u ∈ minimizers f) :
    IsWeaklyBallConvexWith f t x_star (Function.update c x 0) := by
  classical
  obtain ⟨hf_prop, hx_star, hc_nn, hc_weak⟩ := hw
  refine ⟨hf_prop, hx_star, fun z ↦ by by_cases hz : z = x <;> [subst hz; skip] <;>
    simp [*, hc_nn z], fun z hz v hv ↦ ?_⟩
  by_cases hzx : z = x
  · subst hzx; simp only [Function.update_self, zero_mul]
    have hv_min := (brox_subset_minimizers_of_inter_nonempty ⟨u, hu.1, hu_min⟩).2 hv
    have hv_eq : (f v).toReal = (f x_star).toReal := by
      rw [apply_eq_optVal_of_mem_minimizers hv_min, apply_eq_optVal_of_mem_minimizers hx_star]
    refine ⟨by linarith, sub_nonneg.2 ?_⟩
    exact EReal.toReal_le_toReal (mem_minimizers_iff.1 hv_min z) (hf_prop.ne_bot v) hz
  · simpa [Function.update_of_ne hzx] using hc_weak z hz v hv

/-- Weak Theorem E.1(i) (`iff` form): under `IsWeaklyBallConvexAt f t x_star`, for `x ∈ effDom f`
and `u ∈ brox f t x`, there exists a modulus `c` with `c x = 0` iff `u ∈ minimizers f`. -/
theorem exists_isWeaklyBallConvexWith_zero_iff_mem_minimizers (hw : IsWeaklyBallConvexAt f t x_star)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) :
    (∃ c, IsWeaklyBallConvexWith f t x_star c ∧ c x = 0) ↔ u ∈ minimizers f := by
  refine ⟨fun ⟨c, hwc, hc0⟩ ↦ mem_minimizers_of_apply_eq_zero_of_weak hwc hx hu hc0,
    fun hu_min ↦ ?_⟩
  classical
  obtain ⟨c, hwc⟩ := isWeaklyBallConvexAt_iff_exists.1 hw
  exact ⟨Function.update c x 0, isWeaklyBallConvexWith_update_zero_of_mem_minimizers hwc hu hu_min,
    Function.update_self x 0 c⟩

/-- Weak Theorem E.1(ii): under `IsWeaklyBallConvex`, `x ∈ brox f t x ↔ x ∈ minimizers f`. -/
theorem self_mem_brox_iff_mem_minimizers_of_weak (hw : IsWeaklyBallConvex f t) (ht : 0 ≤ t)
    (hx : x ∈ effDom f) : x ∈ brox f t x ↔ x ∈ minimizers f := by
  refine ⟨fun hx_b ↦ ?_, fun hx_m ↦ mem_brox_of_mem_minimizers_of_norm_sub_le hx_m
    (by simp [ht])⟩
  obtain ⟨x_star, hf_prop, hx_star, c, -, hc_weak⟩ := hw
  have h1 := (hc_weak x hx x hx_b).1; rw [sub_self, inner_zero_left, mul_zero] at h1
  exact mem_minimizers_iff.2 fun y ↦ (show f x ≤ f x_star by
    rw [← EReal.coe_toReal hx (hf_prop.ne_bot x),
      ← EReal.coe_toReal (mem_effDom_of_mem_minimizers hf_prop hx_star) (hf_prop.ne_bot x_star),
      EReal.coe_le_coe_iff]; linarith).trans (mem_minimizers_iff.1 hx_star y)

/-- Weak Theorem E.1(iii): for `u ∈ brox f t x`, `f u = f x ↔ x ∈ minimizers f`. -/
theorem apply_brox_eq_self_iff_mem_minimizers_of_weak (hw : IsWeaklyBallConvex f t) (ht : 0 ≤ t)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) : f u = f x ↔ x ∈ minimizers f :=
  ⟨fun heq ↦ (self_mem_brox_iff_mem_minimizers_of_weak hw ht hx).1 <|
    mem_brox_iff.2 ⟨mem_closedBall_self ht, fun z hz ↦ heq ▸ (mem_brox_iff.1 hu).2 z hz⟩,
    fun hxm ↦ le_antisymm ((mem_brox_iff.1 hu).2 x (mem_closedBall_self ht))
      (mem_minimizers_iff.1 hxm u)⟩

/-- Weak Lemma E.3 (witness-specialized): if `u ∈ brox f t x \ minimizers f`, then
`0 < ⟪x - u, u - x_star⟫`. -/
theorem inner_pos_of_notMem_minimizers_of_weak (hw : IsWeaklyBallConvexAt f t x_star)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) (hu_not : u ∉ minimizers f) :
    0 < ⟪x - u, u - x_star⟫ := by
  obtain ⟨hf_prop, hx_star, c, hc_nn, hc_weak⟩ := hw
  have hu_d := mem_effDom_of_mem_brox (dist_nonneg.trans (mem_closedBall.1 hu.1)) hx hu
  have hpos := toReal_lt_toReal_of_lt_w (lt_of_le_of_ne (mem_minimizers_iff.1 hx_star u)
    fun heq ↦ hu_not (mem_minimizers_iff.2 fun y ↦ heq ▸ mem_minimizers_iff.1 hx_star y))
    (hf_prop.ne_bot x_star) hu_d
  exact pos_of_mul_pos_right (by linarith [(hc_weak x hx u hu).1]) (hc_nn x)

/-- Weak Lemma E.3 (`t < infDist x (minimizers f)` form at the witness `x_star`). -/
theorem inner_pos_of_lt_infDist_of_weak (hw : IsWeaklyBallConvexAt f t x_star)
    (hx : x ∈ effDom f) (ht_lt : t < infDist x (minimizers f)) (hu : u ∈ brox f t x) :
    0 < ⟪x - u, u - x_star⟫ :=
  inner_pos_of_notMem_minimizers_of_weak hw hx hu fun hum ↦
    not_le_of_gt ht_lt ((infDist_le_dist_of_mem hum).trans
      (by simpa [dist_comm] using mem_closedBall.1 hu.1))

/-- Weak Proposition E.7 (value decrease): for `x ∈ effDom f \ minimizers f` and `u ∈ brox f t x`
(`0 ≤ t`), `f u < f x`. -/
theorem apply_lt_self_of_mem_brox_of_weak (hw : IsWeaklyBallConvex f t) (ht : 0 ≤ t)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) : f u < f x :=
  lt_of_le_of_ne ((mem_brox_iff.1 hu).2 x (mem_closedBall_self ht)) fun heq ↦
    hx.2 ((apply_brox_eq_self_iff_mem_minimizers_of_weak hw ht hx.1 hu).1 heq)

/-- Weak Proposition E.6: for `0 ≤ t` and
`x ∈ effDom f \ minimizers f`, `closedBall x t` contains `x_bar` with `f x_bar < f x`. -/
theorem exists_lt_on_closedBall_of_notMem_minimizers_of_weak (hw : IsWeaklyBallConvex f t)
    (ht : 0 ≤ t) (hx : x ∈ effDom f \ minimizers f) :
    ∃ x_bar ∈ closedBall x t, f x_bar < f x := by
  by_contra! hge
  exact hx.2 ((self_mem_brox_iff_mem_minimizers_of_weak hw ht hx.1).1
    (mem_brox_iff.2 ⟨mem_closedBall_self ht, hge⟩))

/-- Weak Proposition E.7 (witness distance decrease): for `x ∈ effDom f \ minimizers f`, `0 ≤ t`,
and `u ∈ brox f t x \ minimizers f`, `‖u - x_star‖ < ‖x - x_star‖`. -/
theorem norm_sub_lt_of_notMem_minimizers_of_weak (hw : IsWeaklyBallConvexAt f t x_star)
    (ht : 0 ≤ t) (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x)
    (hu_not : u ∉ minimizers f) : ‖u - x_star‖ < ‖x - x_star‖ := by
  have hsq := (norm_sub_sq_le_of_inner_pos_w
    (inner_pos_of_notMem_minimizers_of_weak hw hx.1 hu hu_not)).1
  have hne : x - u ≠ 0 := sub_ne_zero.2 fun heq ↦
    (apply_lt_self_of_mem_brox_of_weak ⟨x_star, hw⟩ ht hx hu).ne (congrArg f heq.symm)
  have hxu_pos : 0 < ‖x - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  exact lt_of_not_ge fun hge ↦ by
    nlinarith [norm_nonneg (x - x_star), norm_nonneg (u - x_star)]

/-- When `minimizers f = {x_star}` is a singleton, Proposition E.7's set-distance decrease
`infDist u (minimizers f) < infDist x (minimizers f)` holds for every `u ∈ brox f t x`. -/
theorem infDist_lt_of_singleton_minimizers_of_weak (hw : IsWeaklyBallConvexAt f t x_star)
    (hsingle : minimizers f = {x_star}) (ht : 0 ≤ t) (hx : x ∈ effDom f \ minimizers f)
    (hu : u ∈ brox f t x) : infDist u (minimizers f) < infDist x (minimizers f) := by
  rw [hsingle, infDist_singleton, infDist_singleton, dist_eq_norm, dist_eq_norm]
  by_cases hum : u ∈ minimizers f
  · rw [show u = x_star from mem_singleton_iff.1 (hsingle ▸ hum), sub_self, norm_zero]
    exact norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hx.2 (hsingle ▸ mem_singleton_iff.2 heq))
  · exact norm_sub_lt_of_notMem_minimizers_of_weak hw ht hx hu hum

/-- When `minimizers f = {x_star}` is a singleton, Proposition E.4 holds
under weak `B_t`-convexity (`0 ≤ t`). -/
theorem mem_minimizers_of_mem_convexHull_of_singleton_minimizers_of_weak
    (hsingle : minimizers f = {x_star}) (ht : 0 ≤ t) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ convexHull ℝ (minimizers f)) (hu : u ∈ brox f t z) : u ∈ minimizers f := by
  have hzs : z = x_star := by simpa [hsingle] using hz
  subst hzs
  have hxs : z ∈ minimizers f := hsingle ▸ mem_singleton z
  exact mem_minimizers_iff.2 fun y ↦
    ((mem_brox_iff.1 hu).2 z (mem_closedBall_self ht)).trans (mem_minimizers_iff.1 hxs y)

/-- Weak Corollary E.9: quadratic step upper bound on `c x`. -/
theorem mul_norm_sub_sq_le_sub_of_weak (hw : IsWeaklyBallConvexWith f t x_star c)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) :
    c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal :=
  (hw.2.2.2 x hx u hu).2

/-- Divided form of Weak Corollary E.9 for `x ∈ effDom f \ minimizers f` (`0 ≤ t`). -/
theorem le_div_norm_sub_sq_of_weak (hw : IsWeaklyBallConvexWith f t x_star c) (ht : 0 ≤ t)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) :
    c x ≤ ((f x).toReal - (f u).toReal) / ‖x - u‖ ^ 2 :=
  (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
    (apply_lt_self_of_mem_brox_of_weak ⟨x_star, isWeaklyBallConvexAt_iff_exists.2 ⟨c, hw⟩⟩
      ht hx hu).ne (congrArg f heq.symm))))).2 (mul_norm_sub_sq_le_sub_of_weak hw hx.1 hu)

/-- Weak Corollary E.11 (witness-specialized): `(f u).toReal - (f x_star).toReal ≤ c x * (...)`. -/
theorem sub_le_mul_norm_of_weak (hw : IsWeaklyBallConvexWith f t x_star c)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) :
    (f u).toReal - (f x_star).toReal ≤ c x * (‖u - x‖ * ‖u - x_star‖) := by
  have h1 := (hw.2.2.2 x hx u hu).1
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (x - u) (u - x_star)) (hw.2.2.1 x)
  rw [norm_sub_rev u x]; linarith

/-- Divided form of Weak Corollary E.11 at the witness `x_star` (`0 ≤ t`, `u ≠ x_star`). -/
theorem div_mul_norm_le_of_weak (hw : IsWeaklyBallConvexWith f t x_star c) (ht : 0 ≤ t)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) (hne : u ≠ x_star) :
    ((f u).toReal - (f x_star).toReal) / (‖u - x‖ * ‖u - x_star‖) ≤ c x :=
  (div_le_iff₀ (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
    (apply_lt_self_of_mem_brox_of_weak ⟨x_star, isWeaklyBallConvexAt_iff_exists.2 ⟨c, hw⟩⟩
      ht hx hu).ne (congrArg f heq))) (norm_pos_iff.2 (sub_ne_zero.2 hne)))).2
    (by linarith [sub_le_mul_norm_of_weak hw hx.1 hu])
end WeakBallConvexProperties

section RemarkE20Counterexample
/-- Proper, closed potential on `ℝ^1` with `minimizers = {-10, -11/10, 3}` witnessing that the
unrestricted multi-minimizer claims in Remark E.20 fail under Assumption E.18 (`t = 1`). -/
def weakRemarkCounterexampleObj (p : EuclideanSpace ℝ (Fin 1)) : EReal :=
  erealOfReal (fun q ↦ if q 0 = (-11 / 10 : ℝ) ∨ q 0 = (3 : ℝ) then (0 : ℝ) else |q 0 + 10|) p

theorem weakRemarkCounterexampleObj_def (p : EuclideanSpace ℝ (Fin 1)) :
    weakRemarkCounterexampleObj p =
      (((if p 0 = (-11 / 10 : ℝ) ∨ p 0 = (3 : ℝ) then (0 : ℝ) else |p 0 + 10|) : ℝ) : EReal) := rfl

private lemma weakRemarkCounterexample_lsc :
    LowerSemicontinuous weakRemarkCounterexampleObj := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun q ↦ if q 0 = (-11 / 10 : ℝ) ∨ q 0 = (3 : ℝ) then 0 else |q 0 + 10|
  refine lowerSemicontinuous_erealOfReal (lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_)
  let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-11 / 10 : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 : ℝ)
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ↦ |q 0 + 10|) :=
    continuous_abs.comp (((EuclideanSpace.proj (0 : Fin 1)).continuous).add continuous_const)
  by_cases hr : 0 ≤ r
  · have heq : g ⁻¹' Iic r = (fun q : EuclideanSpace ℝ (Fin 1) ↦ |q 0 + 10|) ⁻¹' Iic r ∪
        ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext q; simp only [g, p₁, p₂, mem_preimage, mem_Iic, mem_union, mem_insert_iff,
        mem_singleton_iff, fin1_ext_w, fin1_single_w]
      split_ifs with hq
      · exact ⟨fun _ ↦ Or.inr hq, fun _ ↦ hr⟩
      · exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ False.elim (hq h')⟩
    rw [heq]; exact (isClosed_Iic.preimage hcont).union (((finite_singleton p₂).insert p₁).isClosed)
  · have heq : g ⁻¹' Iic r = ∅ := eq_empty_iff_forall_notMem.2 fun q hq ↦ by
      simp only [g, mem_preimage, mem_Iic] at hq
      split_ifs at hq <;> linarith [abs_nonneg (q 0 + 10)]
    rw [heq]; exact isClosed_empty

private lemma mem_minimizers_weakRemarkCounterexample_iff (p : EuclideanSpace ℝ (Fin 1)) :
    p ∈ minimizers weakRemarkCounterexampleObj ↔
      p 0 = -10 ∨ p 0 = (-11 / 10 : ℝ) ∨ p 0 = 3 := by
  have hg_nn : ∀ q : EuclideanSpace ℝ (Fin 1), (0 : EReal) ≤ weakRemarkCounterexampleObj q :=
    fun q ↦ by
      rw [weakRemarkCounterexampleObj_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      split_ifs <;> positivity
  have hp0 : weakRemarkCounterexampleObj (EuclideanSpace.single 0 (-10 : ℝ)) = 0 := by
    rw [weakRemarkCounterexampleObj_def, fin1_single_w]; norm_num
  constructor
  · intro hm
    have hle := hp0 ▸ mem_minimizers_iff.1 hm (EuclideanSpace.single 0 (-10 : ℝ))
    have h0 : weakRemarkCounterexampleObj p = 0 := le_antisymm hle (hg_nn p)
    rw [weakRemarkCounterexampleObj_def, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
    split_ifs at h0 with hsp
    · exact Or.inr hsp
    · exact Or.inl (by linarith [abs_eq_zero.1 h0])
  · intro hp
    have hval : weakRemarkCounterexampleObj p = 0 := by
      rw [weakRemarkCounterexampleObj_def, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
      rcases hp with h10 | hsp
      · split_ifs <;> [rfl; (rw [h10]; norm_num)]
      · exact ite_eq_left hsp
    exact mem_minimizers_iff.2 fun y ↦ hval ▸ hg_nn y

private lemma isWeaklyBallConvexAt_weakRemarkCounterexample :
    IsWeaklyBallConvexAt weakRemarkCounterexampleObj 1 (EuclideanSpace.single 0 (-10 : ℝ)) := by
  let xs : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-10 : ℝ)
  have hprop : IsProperPotential weakRemarkCounterexampleObj := isProperPotential_erealOfReal _
  have hxs_min : xs ∈ minimizers weakRemarkCounterexampleObj :=
    (mem_minimizers_weakRemarkCounterexample_iff xs).2 (Or.inl (by simp [xs]))
  have hxs_val : (weakRemarkCounterexampleObj xs).toReal = 0 := by
    rw [weakRemarkCounterexampleObj_def, fin1_single_w]; norm_num
  let nearMin (a : ℝ) : Prop := |(-10 : ℝ) - a| ≤ 1 ∨ |(-11 / 10 : ℝ) - a| ≤ 1 ∨ |(3 : ℝ) - a| ≤ 1
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if nearMin (x 0) then 0 else 1
  refine ⟨hprop, hxs_min, c, fun x ↦ by dsimp [c]; split_ifs <;> norm_num, fun x _ u hu ↦ ?_⟩
  by_cases hn : nearMin (x 0)
  · have hc0 : c x = 0 := ite_eq_left hn
    obtain ⟨z0, hz0_m, hz0_d⟩ : ∃ z0 : ℝ, (z0 = -10 ∨ z0 = -11 / 10 ∨ z0 = 3) ∧ |z0 - x 0| ≤ 1 := by
      rcases hn with h1 | h2 | h3
      · exact ⟨-10, Or.inl rfl, h1⟩
      · exact ⟨-11 / 10, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨3, Or.inr (Or.inr rfl), h3⟩
    let pz : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z0
    have hpz_m : pz ∈ minimizers weakRemarkCounterexampleObj :=
      (mem_minimizers_weakRemarkCounterexample_iff pz).2 (by simpa [pz] using hz0_m)
    have hpz_b : pz ∈ closedBall x 1 := by
      rw [mem_closedBall, fin1_dist_w, fin1_single_w]; exact hz0_d
    have hu_m : u ∈ minimizers weakRemarkCounterexampleObj := mem_minimizers_iff.2 fun y ↦
      ((mem_brox_iff.1 hu).2 pz hpz_b).trans (mem_minimizers_iff.1 hpz_m y)
    have hu_v : (weakRemarkCounterexampleObj u).toReal = 0 := by
      rw [apply_eq_optVal_of_mem_minimizers hu_m, ← apply_eq_optVal_of_mem_minimizers hxs_min,
        hxs_val]
    have hx_nn : 0 ≤ (weakRemarkCounterexampleObj x).toReal := by
      rw [weakRemarkCounterexampleObj_def, EReal.toReal_coe]; split_ifs <;> positivity
    rw [hc0, hu_v, hxs_val]; constructor <;> linarith
  · have hc1 : c x = 1 := ite_eq_right hn
    simp only [nearMin, not_or, not_le] at hn
    obtain ⟨hd10, hd11, hd3⟩ := hn
    have hformula : ∀ w : EuclideanSpace ℝ (Fin 1), w ∈ closedBall x 1 →
        weakRemarkCounterexampleObj w = ((|w 0 + 10| : ℝ) : EReal) := fun w hw ↦ by
      rw [mem_closedBall, fin1_dist_w] at hw
      have hnw : ¬(w 0 = (-11 / 10 : ℝ) ∨ w 0 = (3 : ℝ)) := by
        rintro (hw1 | hw2)
        · exact not_le_of_gt hd11 (hw1 ▸ hw)
        · exact not_le_of_gt hd3 (hw2 ▸ hw)
      rw [weakRemarkCounterexampleObj_def, ite_eq_right hnw]
    have hx_f := hformula x (mem_closedBall_self zero_le_one)
    have hu_f := hformula u hu.1
    have hu_b := (mem_closedBall.1 hu.1); rw [fin1_dist_w] at hu_b
    rcases lt_or_gt_of_ne (show x 0 ≠ -10 by intro he; rw [he] at hd10; norm_num at hd10) with
      hlt | hgt
    · have hx11 : x 0 < -11 := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hd10 (abs_le.2 ⟨by linarith, by linarith⟩)
      let w_opt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (x 0 + 1)
      have hw_ball : w_opt ∈ closedBall x 1 := by
        rw [mem_closedBall, fin1_dist_w, fin1_single_w]; norm_num
      have hle_w := (mem_brox_iff.1 hu).2 w_opt hw_ball
      rw [hu_f, hformula w_opt hw_ball, fin1_single_w, EReal.coe_le_coe_iff,
        abs_of_neg (by linarith [(abs_le.1 hu_b).2] : u 0 + 10 < 0),
        abs_of_neg (by linarith : x 0 + 1 + 10 < 0)] at hle_w
      have hu_eq : u 0 = x 0 + 1 := by linarith [(abs_le.1 hu_b).2]
      rw [hc1, hxs_val, hu_f, hx_f, EReal.toReal_coe, EReal.toReal_coe, fin1_inner_w,
        PiLp.sub_apply, PiLp.sub_apply, fin1_norm_w, PiLp.sub_apply, fin1_single_w, hu_eq,
        show |x 0 - (x 0 + 1)| = 1 by rw [show x 0 - (x 0 + 1) = -1 by ring]; norm_num,
        abs_of_neg (by linarith : x 0 + 1 + 10 < 0), abs_of_neg (by linarith : x 0 + 10 < 0)]
      constructor <;> nlinarith
    · have hx9 : -9 < x 0 := by
        by_contra hle; push Not at hle
        exact not_le_of_gt hd10 (abs_le.2 ⟨by linarith, by linarith⟩)
      let w_opt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (x 0 - 1)
      have hw_ball : w_opt ∈ closedBall x 1 := by
        rw [mem_closedBall, fin1_dist_w, fin1_single_w]; norm_num
      have hle_w := (mem_brox_iff.1 hu).2 w_opt hw_ball
      rw [hu_f, hformula w_opt hw_ball, fin1_single_w, EReal.coe_le_coe_iff,
        abs_of_pos (by linarith [(abs_le.1 hu_b).1] : 0 < u 0 + 10),
        abs_of_pos (by linarith : 0 < x 0 - 1 + 10)] at hle_w
      have hu_eq : u 0 = x 0 - 1 := by linarith [(abs_le.1 hu_b).1]
      rw [hc1, hxs_val, hu_f, hx_f, EReal.toReal_coe, EReal.toReal_coe, fin1_inner_w,
        PiLp.sub_apply, PiLp.sub_apply, fin1_norm_w, PiLp.sub_apply, fin1_single_w, hu_eq,
        show |x 0 - (x 0 - 1)| = 1 by rw [show x 0 - (x 0 - 1) = 1 by ring]; norm_num,
        abs_of_pos (by linarith : 0 < x 0 - 1 + 10), abs_of_pos (by linarith : 0 < x 0 + 10)]
      constructor <;> nlinarith

/-- Counterexample to the unrestricted multi-minimizer claims in Remark E.20 (`main.tex:1484–1486`):
`weakRemarkCounterexampleObj` on `ℝ^1` is proper, closed (`LowerSemicontinuous`), and weakly
`B_1`-convex, yet Proposition E.4, arbitrary-minimizer Lemma E.3, set-distance decrease in
Proposition E.7, and arbitrary-minimizer Corollary E.11 all fail. -/
theorem not_remark_e20_multi_minimizer :
    let f := weakRemarkCounterexampleObj
    IsProperPotential f ∧ LowerSemicontinuous f ∧ IsWeaklyBallConvex f 1 ∧
      (∃ z ∈ convexHull ℝ (minimizers f) ∩ effDom f, ∃ u ∈ brox f 1 z, u ∉ minimizers f) ∧
      (∃ x ∈ effDom f, 1 < infDist x (minimizers f) ∧ ∃ u ∈ brox f 1 x,
        ∃ x_star' ∈ minimizers f, ⟪x - u, u - x_star'⟫ ≤ 0) ∧
      (∃ x ∈ effDom f \ minimizers f, ∃ u ∈ brox f 1 x,
        infDist x (minimizers f) < infDist u (minimizers f)) ∧
      (∀ x_star c, IsWeaklyBallConvexWith f 1 x_star c →
        ∃ x ∈ effDom f \ minimizers f, ∃ u ∈ brox f 1 x, ∃ x_star'' ∈ minimizers f,
          u ≠ x_star'' ∧
            c x < ((f u).toReal - (f x_star'').toReal) / (‖u - x‖ * ‖u - x_star''‖)) := by
  intro f
  let p_m10 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-10 : ℝ)
  let p_m11 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-11 / 10 : ℝ)
  let p_3 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 : ℝ)
  let u_m1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
  let x_32 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2 : ℝ)
  let u_12 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hm10 : p_m10 ∈ minimizers f :=
    (mem_minimizers_weakRemarkCounterexample_iff p_m10).2 (Or.inl (by simp [p_m10]))
  have hm11 : p_m11 ∈ minimizers f :=
    (mem_minimizers_weakRemarkCounterexample_iff p_m11).2 (Or.inr (Or.inl (by simp [p_m11])))
  have hm3 : p_3 ∈ minimizers f :=
    (mem_minimizers_weakRemarkCounterexample_iff p_3).2 (Or.inr (Or.inr (by simp [p_3])))
  have hu_m1_brox : u_m1 ∈ brox f 1 0 := mem_brox_iff.2 ⟨by
      rw [mem_closedBall, fin1_dist_w, fin1_single_w, PiLp.zero_apply]; norm_num,
    fun z hz ↦ by
      rw [mem_closedBall, fin1_dist_w, PiLp.zero_apply, sub_zero] at hz
      have h1 := (abs_le.1 hz).1; have h2 := (abs_le.1 hz).2
      have hnz : ¬(z 0 = (-11 / 10 : ℝ) ∨ z 0 = (3 : ℝ)) := by rintro (h | h) <;> linarith
      dsimp only [f, u_m1]
      rw [weakRemarkCounterexampleObj_def, weakRemarkCounterexampleObj_def, fin1_single_w,
        ite_eq_right (by norm_num), ite_eq_right hnz,
        EReal.coe_le_coe_iff, abs_of_pos (by norm_num : (0 : ℝ) < -1 + 10),
        abs_of_pos (by linarith : 0 < z 0 + 10)]
      linarith⟩
  have hu_m1_not : u_m1 ∉ minimizers f := fun hm ↦ by
    rcases (mem_minimizers_weakRemarkCounterexample_iff u_m1).1 hm with h | h | h <;>
      (rw [fin1_single_w] at h; norm_num at h)
  have h0_conv : (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexHull ℝ (minimizers f) := by
    have hcomb : (3 / 13 : ℝ) • p_m10 + (10 / 13 : ℝ) • p_3 = 0 :=
      fin1_ext_w.2 (by simp [p_m10, p_3]; norm_num)
    rw [← hcomb]
    exact (convex_convexHull ℝ (minimizers f)) (subset_convexHull ℝ _ hm10)
      (subset_convexHull ℝ _ hm3) (by norm_num) (by norm_num) (by norm_num)
  have hinf0 : (11 / 10 : ℝ) ≤ infDist (0 : EuclideanSpace ℝ (Fin 1)) (minimizers f) :=
    (le_infDist ⟨p_m10, hm10⟩).2 fun z hz ↦ by
      rw [fin1_dist_w, PiLp.zero_apply, zero_sub, abs_neg]
      rcases (mem_minimizers_weakRemarkCounterexample_iff z).1 hz with h | h | h <;>
        (rw [h]; norm_num)
  have hu_12_brox : u_12 ∈ brox f 1 x_32 := mem_brox_iff.2 ⟨by
      rw [mem_closedBall, fin1_dist_w, fin1_single_w, fin1_single_w]; norm_num,
    fun z hz ↦ by
      rw [mem_closedBall, fin1_dist_w, fin1_single_w] at hz
      have h1 := (abs_le.1 hz).1; have h2 := (abs_le.1 hz).2
      have hnz : ¬(z 0 = (-11 / 10 : ℝ) ∨ z 0 = (3 : ℝ)) := by rintro (h | h) <;> linarith
      dsimp only [f, u_12]
      rw [weakRemarkCounterexampleObj_def, weakRemarkCounterexampleObj_def, fin1_single_w,
        ite_eq_right (by norm_num), ite_eq_right hnz,
        EReal.coe_le_coe_iff, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 + 10),
        abs_of_pos (by linarith : 0 < z 0 + 10)]
      linarith⟩
  have hx32_not : x_32 ∉ minimizers f := fun hm ↦ by
    rcases (mem_minimizers_weakRemarkCounterexample_iff x_32).1 hm with h | h | h <;>
      (rw [fin1_single_w] at h; norm_num at h)
  have hinf_x32 : infDist x_32 (minimizers f) ≤ (3 / 2 : ℝ) :=
    (infDist_le_dist_of_mem hm3).trans_eq (by
      rw [fin1_dist_w, fin1_single_w, fin1_single_w]; norm_num)
  have hinf_u12 : (8 / 5 : ℝ) ≤ infDist u_12 (minimizers f) :=
    (le_infDist ⟨p_m10, hm10⟩).2 fun z hz ↦ by
      rw [fin1_dist_w, fin1_single_w]
      rcases (mem_minimizers_weakRemarkCounterexample_iff z).1 hz with h | h | h <;>
        (rw [h]; norm_num)
  have h0_not : (0 : EuclideanSpace ℝ (Fin 1)) ∉ minimizers f := fun hm ↦ by
    rcases (mem_minimizers_weakRemarkCounterexample_iff 0).1 hm with h | h | h <;>
      (rw [PiLp.zero_apply] at h; norm_num at h)
  refine ⟨isProperPotential_erealOfReal _, weakRemarkCounterexample_lsc,
    ⟨p_m10, isWeaklyBallConvexAt_weakRemarkCounterexample⟩,
    ⟨0, ⟨h0_conv, EReal.coe_ne_top _⟩, u_m1, hu_m1_brox, hu_m1_not⟩,
    ⟨0, EReal.coe_ne_top _, by linarith, u_m1, hu_m1_brox, p_3, hm3, by
      rw [fin1_inner_w, PiLp.sub_apply, PiLp.sub_apply, PiLp.zero_apply, fin1_single_w,
        fin1_single_w]; norm_num⟩,
    ⟨x_32, ⟨EReal.coe_ne_top _, hx32_not⟩, u_12, hu_12_brox, by linarith⟩,
    fun x_star c hwc ↦ ⟨0, ⟨EReal.coe_ne_top _, h0_not⟩, u_m1, hu_m1_brox, p_m11, hm11,
      fun heq ↦ by have h := congrArg (· 0) heq; simp [u_m1, p_m11] at h; norm_num at h, ?_⟩⟩
  have hc_le : c 0 ≤ 1 := by
    have h2 := (hwc.2.2.2 0 (EReal.coe_ne_top _) u_m1 hu_m1_brox).2
    dsimp only [f, u_m1] at h2
    rw [zero_sub, norm_neg, fin1_norm_w, fin1_single_w, weakRemarkCounterexampleObj_def,
      weakRemarkCounterexampleObj_def, PiLp.zero_apply, fin1_single_w, EReal.toReal_coe,
      EReal.toReal_coe] at h2
    norm_num at h2; exact h2
  have hquot : ((f u_m1).toReal - (f p_m11).toReal) / (‖u_m1 - 0‖ * ‖u_m1 - p_m11‖) = 90 := by
    dsimp only [f, u_m1, p_m11]
    rw [sub_zero, fin1_norm_w, fin1_norm_w, PiLp.sub_apply, weakRemarkCounterexampleObj_def,
      weakRemarkCounterexampleObj_def, EReal.toReal_coe, EReal.toReal_coe, fin1_single_w,
      fin1_single_w]
    norm_num
  linarith
end RemarkE20Counterexample

section WeakBallConvexBPM
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
  {x_star : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}

/-- Two-step separation `t < ‖x k - x (k + 2)‖` under weak `B_t`-convexity (`x (k+1) ∉ min`). -/
theorem bpm_two_step_norm_sub_gt_of_isWeaklyBallConvexAt (hw : IsWeaklyBallConvexAt f t x_star)
    (ht : 0 ≤ t) (hseq : IsBPMSeq f (fun _ ↦ t) x) (hx₀ : x 0 ∈ effDom f) {k : ℕ}
    (hxk1_not : x (k + 1) ∉ minimizers f) : t < ‖x k - x (k + 2)‖ := by
  have hdom := (mem_effDom_and_antitone_of_isBPMSeq hseq (fun _ ↦ ht) hx₀).1
  have hflt : f (x (k + 2)) < f (x (k + 1)) :=
    apply_lt_self_of_mem_brox_of_weak ⟨x_star, hw⟩ ht ⟨hdom (k + 1), hxk1_not⟩ (hseq (k + 1))
  exact not_le.1 fun hle ↦ not_le_of_gt hflt ((mem_brox_iff.1 (hseq k)).2 (x (k + 2))
    (mem_closedBall.2 (by rwa [dist_eq_norm, norm_sub_rev])))

private lemma int_ceil_sub_one_div_two_w (K : ℕ) : ⌈((K : ℝ) - 1) / 2⌉ = ((K / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have h1 : 2 * ((K / 2 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.mul_div_le K 2
  have h2 : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
  constructor <;> linarith

private lemma nat_ceil_sub_one_div_two_w {K : ℕ} (hK : 1 ≤ K) :
    ⌈((K - 1 : ℕ) : ℝ) / 2⌉₊ = K / 2 := by
  exact_mod_cast (by rw [Int.natCast_ceil_eq_ceil (by positivity), Nat.cast_sub hK, Nat.cast_one,
    int_ceil_sub_one_div_two_w] : ((⌈((K - 1 : ℕ) : ℝ) / 2⌉₊ : ℕ) : ℤ) = ((K / 2 : ℕ) : ℤ))

/-- **Theorem E.21**: halved-exponent linear rate for `BPM` under
`IsWeaklyBallConvexAt f t x_star` (`0 < t`, `1 ≤ K`). -/
theorem bpm_weakBallConvex_suboptimality_le (hw : IsWeaklyBallConvexAt f t x_star) (ht : 0 < t)
    (hseq : IsBPMSeq f (fun _ ↦ t) x) (hx₀ : x 0 ∈ effDom f) {K : ℕ} (hK : 1 ≤ K) :
    (f (x K)).toReal - (f x_star).toReal ≤
      ((1 + t / ‖x 0 - x_star‖) ^ ⌈((K - 1 : ℕ) : ℝ) / 2⌉₊)⁻¹ *
        ((f (x 0)).toReal - (f x_star).toReal) := by
  obtain ⟨hf_prop, hx_star, c, hc_nn, hc_weak⟩ := hw
  obtain ⟨hdom, hanti_f⟩ := mem_effDom_and_antitone_of_isBPMSeq hseq (fun _ ↦ ht.le) hx₀
  let d₀ := ‖x 0 - x_star‖; let Δ := fun j ↦ (f (x j)).toReal - (f x_star).toReal
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ sub_nonneg.2
    (EReal.toReal_le_toReal (mem_minimizers_iff.1 hx_star (x j)) (hf_prop.ne_bot x_star) (hdom j))
  have hΔ_anti : Antitone Δ := fun i j hij ↦
    sub_le_sub_right (EReal.toReal_le_toReal (hanti_f hij) (hf_prop.ne_bot (x j)) (hdom i)) _
  have hbase_pos : 0 < 1 + t / d₀ := add_pos_of_pos_of_nonneg one_pos (by positivity)
  by_cases hxK : x K ∈ minimizers f
  · change Δ K ≤ ((1 + t / d₀) ^ ⌈((K - 1 : ℕ) : ℝ) / 2⌉₊)⁻¹ * Δ 0
    rw [show Δ K = 0 by dsimp [Δ]; rw [(apply_eq_optVal_of_mem_minimizers hxK).trans
      (apply_eq_optVal_of_mem_minimizers hx_star).symm, sub_self]]
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg hbase_pos.le _)) (hΔ_nn 0)
  · have hnot_min : ∀ j ≤ K, x j ∉ minimizers f := fun j hj hm ↦ hxK <|
      (show j + (K - j) = K by omega) ▸ bpm_mem_minimizers_add hseq (fun _ ↦ ht.le) hm (K - j)
    have hd₀_pos : 0 < d₀ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hnot_min 0 (Nat.zero_le K) (heq ▸ hx_star))
    have hdist_le : ∀ j ≤ K, ‖x j - x_star‖ ≤ d₀ := fun j hj ↦ by
      induction j with
      | zero => exact le_rfl
      | succ m ih =>
          have hpos := toReal_lt_toReal_of_lt_w (lt_of_le_of_ne (mem_minimizers_iff.1 hx_star _)
            fun heq ↦ hnot_min (m + 1) hj (mem_minimizers_iff.2 fun y ↦
              heq ▸ mem_minimizers_iff.1 hx_star y)) (hf_prop.ne_bot x_star) (hdom (m + 1))
          exact (norm_sub_sq_le_of_inner_pos_w (pos_of_mul_pos_right
            (by linarith [(hc_weak (x m) (hdom m) (x (m + 1)) (hseq m)).1])
            (hc_nn (x m)))).2.trans (ih (Nat.le_of_succ_le hj))
    have hone_step : ∀ k < K, Δ (k + 1) ≤ (1 + ‖x k - x (k + 1)‖ / d₀)⁻¹ * Δ k := fun k hk ↦ by
      obtain ⟨h1, h2⟩ := hc_weak (x k) (hdom k) (x (k + 1)) (hseq k)
      exact one_step_algebra_w hd₀_pos (norm_nonneg _) (h1.trans ((mul_le_mul_of_nonneg_left
        (real_inner_le_norm _ _) (hc_nn _)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdist_le (k + 1) hk) (norm_nonneg _)) (hc_nn _))))
        (by dsimp [Δ]; linarith)
    have hpairs : ∀ m, 2 * m ≤ K → Δ (2 * m) ≤ ((1 + t / d₀) ^ m)⁻¹ * Δ 0 := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          let a := ‖x (2 * j) - x (2 * j + 1)‖; let b := ‖x (2 * j + 1) - x (2 * j + 2)‖
          have hsep : t < a + b := (bpm_two_step_norm_sub_gt_of_isWeaklyBallConvexAt
            ⟨hf_prop, hx_star, c, hc_nn, hc_weak⟩ ht.le hseq hx₀
            (hnot_min (2 * j + 1) (by omega))).trans_le <|
              (show x (2 * j) - x (2 * j + 2) =
                (x (2 * j) - x (2 * j + 1)) + (x (2 * j + 1) - x (2 * j + 2)) by abel) ▸
                norm_add_le _ _
          have hprod_ge : 1 + t / d₀ ≤ (1 + b / d₀) * (1 + a / d₀) := by
            linarith [show (1 + b / d₀) * (1 + a / d₀) = 1 + (a + b) / d₀ + (a * b) / d₀ ^ 2 by
                field_simp [hd₀_pos.ne']; ring,
              div_lt_div_of_pos_right hsep hd₀_pos,
              div_nonneg (mul_nonneg (norm_nonneg (x (2 * j) - x (2 * j + 1)))
                (norm_nonneg (x (2 * j + 1) - x (2 * j + 2)))) (sq_nonneg d₀)]
          have hstep : Δ (2 * j + 2) ≤ (1 + t / d₀)⁻¹ * Δ (2 * j) := ((hone_step (2 * j + 1)
            (by omega)).trans (mul_le_mul_of_nonneg_left (hone_step (2 * j) (by omega))
              (inv_nonneg.2 (add_nonneg zero_le_one
                (div_nonneg (norm_nonneg (x (2 * j + 1) - x (2 * j + 2))) hd₀_pos.le)))))
            |>.trans <| by
              rw [← mul_assoc, ← mul_inv_rev, mul_comm (1 + a / d₀)]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ hbase_pos hprod_ge) (hΔ_nn _)
          refine hstep.trans ((mul_le_mul_of_nonneg_left (ih (by omega))
            (inv_nonneg.2 hbase_pos.le)).trans_eq ?_); rw [pow_succ', mul_inv_rev]; ring
    rw [nat_ceil_sub_one_div_two_w hK]
    exact (hΔ_anti (Nat.mul_div_le K 2)).trans (hpairs (K / 2) (Nat.mul_div_le K 2))

/-- Real-power (`Real.rpow`) halved-exponent linear rate under `IsWeaklyBallConvexAt`. -/
theorem bpm_weakBallConvex_suboptimality_rpow_le (hw : IsWeaklyBallConvexAt f t x_star) (ht : 0 < t)
    (hseq : IsBPMSeq f (fun _ ↦ t) x) (hx₀ : x 0 ∈ effDom f) {K : ℕ} (hK : 1 ≤ K) :
    (f (x K)).toReal - (f x_star).toReal ≤
      (1 + t / ‖x 0 - x_star‖) ^ (-((⌈((K : ℝ) - 1) / 2⌉ : ℤ) : ℝ)) *
        ((f (x 0)).toReal - (f x_star).toReal) := by
  rw [int_ceil_sub_one_div_two_w K, Int.cast_natCast,
    Real.rpow_neg (add_nonneg zero_le_one (div_nonneg ht.le (norm_nonneg _))),
    Real.rpow_natCast, ← nat_ceil_sub_one_div_two_w hK]
  exact bpm_weakBallConvex_suboptimality_le hw ht hseq hx₀ hK

/-- Existential form of **Theorem E.21** directly under
`IsWeaklyBallConvex f t`. -/
theorem exists_bpm_weakBallConvex_suboptimality_le (hw : IsWeaklyBallConvex f t) (ht : 0 < t)
    (hseq : IsBPMSeq f (fun _ ↦ t) x) (hx₀ : x 0 ∈ effDom f) {K : ℕ} (hK : 1 ≤ K) :
    ∃ x_star ∈ minimizers f,
      (f (x K)).toReal - (f x_star).toReal ≤
        ((1 + t / ‖x 0 - x_star‖) ^ ⌈((K - 1 : ℕ) : ℝ) / 2⌉₊)⁻¹ *
          ((f (x 0)).toReal - (f x_star).toReal) :=
  let ⟨xs, hxs⟩ := hw; ⟨xs, hxs.2.1, bpm_weakBallConvex_suboptimality_le hxs ht hseq hx₀ hK⟩

/-- Existential `Real.rpow` form of **Theorem E.21** under
`IsWeaklyBallConvex f t`. -/
theorem exists_bpm_weakBallConvex_suboptimality_rpow_le (hw : IsWeaklyBallConvex f t) (ht : 0 < t)
    (hseq : IsBPMSeq f (fun _ ↦ t) x) (hx₀ : x 0 ∈ effDom f) {K : ℕ} (hK : 1 ≤ K) :
    ∃ x_star ∈ minimizers f,
      (f (x K)).toReal - (f x_star).toReal ≤
        (1 + t / ‖x 0 - x_star‖) ^ (-((⌈((K : ℝ) - 1) / 2⌉ : ℤ) : ℝ)) *
          ((f (x 0)).toReal - (f x_star).toReal) :=
  let ⟨xs, hxs⟩ := hw; ⟨xs, hxs.2.1, bpm_weakBallConvex_suboptimality_rpow_le hxs ht hseq hx₀ hK⟩
end WeakBallConvexBPM
end Papers.arxiv_2502_02002
