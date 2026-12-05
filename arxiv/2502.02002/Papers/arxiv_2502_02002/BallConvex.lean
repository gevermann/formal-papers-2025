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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2502_02002.ConvexConvergence

import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Convex.Differentiability

/-!
# Ball-Convexity and Convergence Theory Beyond Convexity

Formalizes Appendix A and Subsections E.1–E.2 of `arXiv:2502.02002v2` on `EuclideanSpace ℝ (Fin
d)` under standard
Lean axioms: `B_t`-convexity, the nonconvex disconnected-minimizer
Example 1, structural properties (`\label{thm:c_global_min}` through
`\label{lemma:ck_diff}`), and `BPM` convergence. Subsection E.3 (`\label{as:defining_weak}` through
`\label{thm:bpm_weak_lin}`) is formalized in `Papers.arxiv_2502_02002.WeakBallConvex`.

## Formalization Notes

- **Theorems E.16 & E.17 (`main.tex`, lines 1438–1463,
  `\label{thm:bppm-ballconvex}` & `\label{thm:conv-bppm-ball-convex}` in `arXiv:2502.02002v2`)**:
  Stated for proper, closed `B_t`-convex `f : ℝ^d → ℝ ∪ {+∞}` without assuming continuity of `f`,
  their proofs rely on `‖x_k - x_{k+1}‖ = t_k` when `B_{t_k}(x_k) ∩ 𝒳_f = ∅` (which needs
  `Continuous f`, as in Proposition E.8, `main.tex:1315`). The proper,
  closed, `B_1`-convex potential `erratumThreePointObj` on `ℝ^1` supported on
  `{0, 51/100, 102/100}` steps from `102/100` to `51/100` (`51/100 < 1`) and violates both
  inequalities at `K = 1` (`not_thm_bppm_ballconvex_without_continuity`,
  `not_thm_conv_bppm_ball_convex_without_continuity`). Adding `Continuous f` restores the sharp
  repaired bounds (`realBPM_ballConvex_prod_le`, `realBPM_ballConvex_mem_minimizers_of_sum_sq_ge`,
  `realBPM_ballConvex_sublinear_le`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_02002
open Filter Metric Set TauCeti Topology VariationalAnalysis
open scoped Pointwise RealInnerProductSpace

private lemma toReal_lt_toReal_of_lt' {a b : EReal} (hab : a < b) (ha : a ≠ ⊥) (hb : b ≠ ⊤) :
    a.toReal < b.toReal := by
  rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal (ne_top_of_lt hab) ha,
    EReal.coe_toReal hb (ne_bot_of_gt hab)]
private lemma sub_le_mul_norm_of_add_inner_le' {d : ℕ} {a b c : ℝ}
    {x u y : EuclideanSpace ℝ (Fin d)} (hc : 0 ≤ c) (h : a + c * ⟪x - u, y - u⟫ ≤ b) :
    a - b ≤ c * (‖x - u‖ * ‖u - y‖) := by
  rw [show ⟪x - u, y - u⟫ = -⟪x - u, u - y⟫ by rw [← inner_neg_right, neg_sub]] at h
  linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm (x - u) (u - y)) hc]
private lemma norm_sub_sq_le_of_inner_pos {d : ℕ} {x u y : EuclideanSpace ℝ (Fin d)}
    (h : 0 < ⟪x - u, u - y⟫) : ‖u - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖x - u‖ ^ 2 ∧ ‖u - y‖ ≤ ‖x - y‖ := by
  have h3 := inner_sub_sub_eq_half_norm_sq x y u
  rw [show y - u = -(u - y) by abel, inner_neg_right] at h3; refine ⟨by linarith, not_lt.1 fun hgt ↦
    ?_⟩; nlinarith [sq_nonneg ‖x - u‖, norm_nonneg (x - y), norm_nonneg (u - y)]
private lemma one_step_algebra {Δ₀ Δ₁ c r d₁ : ℝ} (hd₁ : 0 < d₁) (hr : 0 ≤ r)
    (h₁ : Δ₁ ≤ c * (r * d₁)) (h₂ : c * r ^ 2 ≤ Δ₀ - Δ₁) : Δ₁ ≤ (1 + r / d₁)⁻¹ * Δ₀ := by
  have hfac : 0 < 1 + r / d₁ := add_pos_of_pos_of_nonneg one_pos (div_nonneg hr hd₁.le)
  have hmul := mul_le_mul_of_nonneg_right h₁ (div_nonneg hr hd₁.le)
  have hinv := mul_le_mul_of_nonneg_left (show (1 + r / d₁) * Δ₁ ≤ Δ₀ by
    linarith [show c * (r * d₁) * (r / d₁) = c * r ^ 2 by field_simp [hd₁.ne']]) (inv_pos.2 hfac).le
  rwa [inv_mul_cancel_left₀ hfac.ne'] at hinv
private lemma fin1_ext {x y : EuclideanSpace ℝ (Fin 1)} : x = y ↔ x 0 = y 0 :=
  ⟨fun h ↦ congrArg (· 0) h, fun h ↦ by ext i; rw [Fin.eq_zero i]; exact h⟩
private lemma fin1_single (s : ℝ) : (EuclideanSpace.single (0 : Fin 1) s) 0 = s := by simp
private lemma fin1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma fin1_dist (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, fin1_norm, PiLp.sub_apply]
private lemma fin1_inner (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

section BallConvexDefs
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} {g : EuclideanSpace ℝ (Fin d) → ℝ}
  {t : ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Extended-real `B_t`-convexity of `f` with explicit nonnegative modulus `c : ℝ^d → ℝ`. -/
def IsBallConvexWith (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) : Prop := IsProperPotential f ∧ (∀ x, 0 ≤ c x) ∧
  ∀ x ∈ effDom f, ∀ u ∈ brox f t x, ∀ y, f u + ((c x * ⟪x - u, y - u⟫ : ℝ) : EReal) ≤ f y
theorem isBallConvexWith_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) : IsBallConvexWith f t c = (IsProperPotential f ∧
  (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x, ∀ y,
    f u + ((c x * ⟪x - u, y - u⟫ : ℝ) : EReal) ≤ f y) := rfl
@[simp, grind =] theorem isBallConvexWith_iff : IsBallConvexWith f t c ↔ IsProperPotential f ∧
  (∀ x, 0 ≤ c x) ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x, ∀ y,
    f u + ((c x * ⟪x - u, y - u⟫ : ℝ) : EReal) ≤ f y := Iff.rfl
/-- Extended-real `B_t`-convexity of `f` at radius `t`. -/
def IsBallConvex (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ) : Prop :=
  ∃ c, IsBallConvexWith f t c
theorem isBallConvex_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ) :
    IsBallConvex f t = ∃ c, IsBallConvexWith f t c := rfl
@[simp, grind =] theorem isBallConvex_iff :
    IsBallConvex f t ↔ ∃ c, IsBallConvexWith f t c := Iff.rfl
/-- Real-valued `B_t`-convexity of `f : ℝ^d → ℝ` with explicit nonnegative modulus `c`. -/
def IsRealBallConvexWith (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 ≤ c x) ∧ ∀ x, ∀ u ∈ realBrox f t x, ∀ y, f u + c x * ⟪x - u, y - u⟫ ≤ f y
theorem isRealBallConvexWith_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) : IsRealBallConvexWith f t c =
  ((∀ x, 0 ≤ c x) ∧ ∀ x, ∀ u ∈ realBrox f t x, ∀ y, f u + c x * ⟪x - u, y - u⟫ ≤ f y) := rfl
@[simp, grind =] theorem isRealBallConvexWith_iff : IsRealBallConvexWith g t c ↔
  (∀ x, 0 ≤ c x) ∧ ∀ x, ∀ u ∈ realBrox g t x, ∀ y, g u + c x * ⟪x - u, y - u⟫ ≤ g y := Iff.rfl
/-- Real-valued `B_t`-convexity of `f : ℝ^d → ℝ` at radius `t`. -/
def IsRealBallConvex (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  ∃ c, IsRealBallConvexWith f t c
theorem isRealBallConvex_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsRealBallConvex f t = ∃ c, IsRealBallConvexWith f t c := rfl
@[simp, grind =] theorem isRealBallConvex_iff :
    IsRealBallConvex g t ↔ ∃ c, IsRealBallConvexWith g t c := Iff.rfl
@[grind =] theorem isBallConvexWith_erealOfReal_iff :
    IsBallConvexWith (erealOfReal g) t c ↔ IsRealBallConvexWith g t c := by
  simp only [isBallConvexWith_iff, isProperPotential_erealOfReal, true_and, effDom_erealOfReal,
    mem_univ, forall_true_left, brox_erealOfReal, erealOfReal_apply, ← EReal.coe_add,
    EReal.coe_le_coe_iff, isRealBallConvexWith_iff]
@[grind =] theorem isBallConvex_erealOfReal_iff :
    IsBallConvex (erealOfReal g) t ↔ IsRealBallConvex g t := by
  simp only [isBallConvex_iff, isRealBallConvex_iff, isBallConvexWith_erealOfReal_iff]
private lemma toReal_add_le_of_isBallConvexWith (hbc : IsBallConvexWith f t c)
    {x u y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) (hu : u ∈ brox f t x)
    (hy : y ∈ effDom f) : (f u).toReal + c x * ⟪x - u, y - u⟫ ≤ (f y).toReal := by
  have hu_d := mem_effDom_of_mem_brox (dist_nonneg.trans (mem_closedBall.1 hu.1)) hx hu
  have hineq := hbc.2.2 x hx u hu y
  rwa [← EReal.coe_toReal hu_d (hbc.1.ne_bot u), ← EReal.coe_toReal hy (hbc.1.ne_bot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
/-- Every proper convex extended-real objective is `B_t`-convex for every `t > 0`. -/
theorem isBallConvex_of_convex (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2}) (ht : 0 < t) :
    IsBallConvex f t := by
  classical
  let h := fun x (hx : x ∈ effDom f) ↦
    exists_nonneg_forall_mem_brox_subdifferential hf_prop hf_conv hx ht
  refine ⟨fun x ↦ if hx : x ∈ effDom f then (h x hx).choose else 0, hf_prop,
    fun x ↦ by dsimp only; split_ifs with hx <;> [exact (h x hx).choose_spec.1; exact le_rfl],
    fun x hx u hu y ↦ by simp only [hx, ↓reduceDIte]; exact ((h x hx).choose_spec.2 u hu).2 y⟩
/-- Every real-valued convex objective on `ℝ^d` is `B_t`-convex for every `t > 0`. -/
theorem isRealBallConvex_of_convexOn (hf_conv : ConvexOn ℝ Set.univ g) (ht : 0 < t) :
    IsRealBallConvex g t :=
  isBallConvex_erealOfReal_iff.1 (isBallConvex_of_convex (isProperPotential_erealOfReal g)
    (convex_epigraph_erealOfReal_iff.2 hf_conv) ht)
/-- Normalization of the `B_t`-convexity modulus so `c x = 0 ↔ u ∈ minimizers f`. -/
theorem exists_isBallConvexWith_zero_iff_mem_minimizers (hf : IsBallConvex f t) : ∃ c,
    IsBallConvexWith f t c ∧ ∀ x ∈ effDom f, ∀ u ∈ brox f t x, (c x = 0 ↔ u ∈ minimizers f) := by
  classical
  obtain ⟨c₀, hprop, hc₀_nn, hc₀_ineq⟩ := hf
  let c := fun x ↦ if (brox f t x ∩ minimizers f).Nonempty then (0 : ℝ) else c₀ x
  have hbc : IsBallConvexWith f t c := ⟨hprop,
    fun x ↦ by dsimp [c]; split_ifs <;> [exact le_rfl; exact hc₀_nn x], fun x hx u hu y ↦ by
      dsimp [c]; split_ifs with hne
      · obtain ⟨u₀, hb, hm⟩ := hne
        simpa using mem_minimizers_iff.1 ((brox_subset_minimizers_of_inter_nonempty
          ⟨u₀, hb.1, hm⟩).2 hu) y
      · exact hc₀_ineq x hx u hu y⟩
  exact ⟨c, hbc, fun x hx u hu ↦ ⟨fun hc0 ↦ mem_minimizers_iff.2 fun y ↦ by
    simpa [hc0] using hbc.2.2 x hx u hu y,
    fun hm ↦ by simp [c, show (brox f t x ∩ minimizers f).Nonempty from ⟨u, hu, hm⟩]⟩⟩
/-- Real-valued normalization of the `B_t`-convexity modulus. -/
theorem exists_isRealBallConvexWith_zero_iff_mem_realMinimizers (hf : IsRealBallConvex g t) : ∃ c,
    IsRealBallConvexWith g t c ∧ ∀ x, ∀ u ∈ realBrox g t x, (c x = 0 ↔ u ∈ realMinimizers g) :=
  let ⟨c, hbc, hiff⟩ := exists_isBallConvexWith_zero_iff_mem_minimizers
    (isBallConvex_erealOfReal_iff.2 hf)
  ⟨c, isBallConvexWith_erealOfReal_iff.1 hbc, fun x u hu ↦ by
    simpa using hiff x (by simp) u (by simpa using hu)⟩
end BallConvexDefs

section ExampleNotConn
/-- Four-branch piecewise-linear nonconvex `B_1`-convex function on `ℝ^1`. -/
def exampleNotConn (x : EuclideanSpace ℝ (Fin 1)) : ℝ := let s := x 0
  if s ≤ -1 then -s - 1 else if s ≤ 0 then s + 1 else if s ≤ 1 then -s + 1 else s - 1
theorem exampleNotConn_def (x : EuclideanSpace ℝ (Fin 1)) : exampleNotConn x = (let s := x 0
    if s ≤ -1 then -s - 1 else if s ≤ 0 then s + 1 else if s ≤ 1 then -s + 1 else s - 1) := rfl
private lemma exampleNotConn_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    exampleNotConn x = |(|x 0| - 1)| := by
  rw [exampleNotConn_def]; dsimp; split_ifs with h1 h2 h3
  · rw [abs_of_nonpos (by linarith : x 0 ≤ 0), abs_of_nonneg (by linarith)]
  · rw [abs_of_nonpos h2, abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (not_le.1 h2), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith : 0 < x 0), abs_of_pos (by linarith)]
/-- `exampleNotConn` is not convex on `ℝ^1`. -/
theorem not_convexOn_exampleNotConn : ¬ ConvexOn ℝ Set.univ exampleNotConn := fun hconv ↦ by
  have hmid := hconv.2 (mem_univ (EuclideanSpace.single 0 (-1 : ℝ)))
    (mem_univ (EuclideanSpace.single 0 (1 : ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single 0 1 = 0 from fin1_ext.2 (by simp)] at hmid
  simp only [exampleNotConn_eq_abs, fin1_single, PiLp.zero_apply] at hmid; norm_num at hmid
/-- The global minimizer set of `exampleNotConn` consists of `-1` and `1`. -/
theorem realMinimizers_exampleNotConn : realMinimizers exampleNotConn =
    {EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} := by
  ext x; rw [mem_realMinimizers_iff, mem_insert_iff, mem_singleton_iff, fin1_ext, fin1_ext,
    fin1_single, fin1_single]; refine ⟨fun hx ↦ ?_, fun h y ↦ ?_⟩
  · have hle := hx (EuclideanSpace.single 0 (1 : ℝ))
    simp only [exampleNotConn_eq_abs, fin1_single] at hle; norm_num at hle
    exact (le_or_gt 0 (x 0)).elim (fun h ↦ Or.inr (abs_of_nonneg h ▸ sub_eq_zero.1 hle))
      fun h ↦ Or.inl (by linarith [abs_of_neg h ▸ sub_eq_zero.1 hle])
  · rcases h with h | h <;> rw [exampleNotConn_eq_abs, h, exampleNotConn_eq_abs] <;> norm_num
/-- `realMinimizers exampleNotConn` contains at least two distinct points. -/
theorem nontrivial_realMinimizers_exampleNotConn : (realMinimizers exampleNotConn).Nontrivial :=
  realMinimizers_exampleNotConn.symm ▸ ⟨_, mem_insert _ _, _, mem_insert_of_mem _ (mem_singleton _),
    by rw [ne_eq, fin1_ext, fin1_single, fin1_single]; norm_num⟩
/-- `realMinimizers exampleNotConn` is disconnected in `ℝ^1`. -/
theorem not_isConnected_realMinimizers_exampleNotConn :
    ¬ IsConnected (realMinimizers exampleNotConn) := fun hconn ↦ by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (show (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = fun x ↦ ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫ by
      ext x; rw [fin1_inner, fin1_single]; ring) ▸ continuous_id.inner continuous_const
  obtain ⟨z, _, hzU, hzV⟩ := hconn.isPreconnected {x | x 0 < 0} {x | 0 < x 0}
    (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
    (by rw [realMinimizers_exampleNotConn]; rintro x (rfl | rfl) <;> [left; right] <;> simp)
    ⟨EuclideanSpace.single 0 (-1 : ℝ), by simp [realMinimizers_exampleNotConn]⟩
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [realMinimizers_exampleNotConn]⟩
  exact lt_asymm (show z 0 < 0 from hzU) (show 0 < z 0 from hzV)
private lemma realBrox_exampleNotConn_gt {x : EuclideanSpace ℝ (Fin 1)} (hs : 2 < x 0) :
    realBrox exampleNotConn 1 x = {EuclideanSpace.single 0 (x 0 - 1)} := by
  ext u; rw [mem_realBrox_iff, mem_singleton_iff, fin1_ext, fin1_single]
  simp only [mem_closedBall, fin1_dist, exampleNotConn_eq_abs]
  have hx1 : |x 0 - 1| = x 0 - 1 := abs_of_pos (by linarith)
  refine ⟨fun ⟨hb, hm⟩ ↦ ?_, fun heq ↦ ⟨by rw [heq]; norm_num, fun z hz ↦ ?_⟩⟩
  · have hle := hm (EuclideanSpace.single 0 (x 0 - 1)) (by rw [fin1_single]; norm_num)
    rw [fin1_single, abs_of_pos (by linarith [(abs_le.1 hb).1] : 0 < u 0), hx1,
      abs_of_pos (by linarith [(abs_le.1 hb).1]), abs_of_pos (by linarith)] at hle
    linarith [(abs_le.1 hb).1]
  · rw [heq, hx1, abs_of_pos (by linarith [(abs_le.1 hz).1] : 0 < z 0), abs_of_pos (by linarith),
      abs_of_pos (by linarith [(abs_le.1 hz).1])]; linarith [(abs_le.1 hz).1]
/-- Five-branch closed-form characterization of `realBrox exampleNotConn 1 x`. -/
theorem realBrox_exampleNotConn (x : EuclideanSpace ℝ (Fin 1)) :
    realBrox exampleNotConn 1 x = let s := x 0
      if s < -2 then {EuclideanSpace.single 0 (s + 1)}
      else if s < 0 then {EuclideanSpace.single 0 (-1 : ℝ)}
      else if s = 0 then {EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)}
      else if s ≤ 2 then {EuclideanSpace.single 0 (1 : ℝ)}
      else {EuclideanSpace.single 0 (s - 1)} := by
  have hmid : ∀ {S : Set (EuclideanSpace ℝ (Fin 1))}, S.Nonempty →
      closedBall x 1 ∩ realMinimizers exampleNotConn = S → realBrox exampleNotConn 1 x = S :=
    fun hSne hinter ↦ by rw [← brox_erealOfReal, brox_eq_closedBall_inter_minimizers
      (by rwa [minimizers_erealOfReal, hinter]), minimizers_erealOfReal, hinter]
  have hsing : ∀ {r : ℝ}, (r = -1 ∨ r = 1) → |r - x 0| ≤ 1 → ¬ (|-r - x 0| ≤ 1) →
      realBrox exampleNotConn 1 x = {EuclideanSpace.single 0 r} := fun {r} hr hle hgt ↦
    hmid (singleton_nonempty _) (Set.ext fun u ↦ by
      simp only [mem_inter_iff, realMinimizers_exampleNotConn, mem_insert_iff, mem_singleton_iff,
        mem_closedBall, fin1_dist]
      refine ⟨fun ⟨hb, h⟩ ↦ ?_, fun hu ↦ ⟨by simpa [hu, fin1_single] using hle,
        hr.elim (fun hr' ↦ Or.inl (hr' ▸ hu)) fun hr' ↦ Or.inr (hr' ▸ hu)⟩⟩
      rcases hr with rfl | rfl <;> rcases h with rfl | rfl <;>
        first | rfl | exact False.elim (hgt (by simpa [fin1_single] using hb)))
  dsimp; split_ifs with h1 h2 h3 h4
  · have hsym := realBrox_exampleNotConn_gt (x := -x) (by rw [PiLp.neg_apply]; linarith)
    have h1' : ∀ a b, a ∈ realBrox exampleNotConn 1 b → -a ∈ realBrox exampleNotConn 1 (-b) :=
      fun a b h ↦ mem_realBrox_iff.2 ⟨by simpa [mem_closedBall, dist_neg_neg] using h.1, fun z hz ↦
        by simpa [exampleNotConn_eq_abs] using (mem_realBrox_iff.1 h).2 (-z)
            (mem_closedBall.2 (by simpa [mem_closedBall, ← dist_neg_neg z (-b)] using hz))⟩
    ext u; rw [show u ∈ realBrox exampleNotConn 1 x ↔ -u ∈ realBrox exampleNotConn 1 (-x) from
      ⟨h1' u x, fun h ↦ by simpa using h1' (-u) (-x) h⟩, hsym, mem_singleton_iff, mem_singleton_iff,
      fin1_ext, fin1_ext, PiLp.neg_apply, fin1_single, fin1_single, PiLp.neg_apply]
    exact ⟨by intro h; linarith, by intro h; linarith⟩
  · exact hsing (Or.inl rfl) (abs_le.2 ⟨by linarith, by linarith [not_lt.1 h1]⟩) fun h ↦
      by linarith [(abs_le.1 h).2]
  · refine hmid (insert_nonempty _ _) ?_; rw [realMinimizers_exampleNotConn, inter_eq_right]
    rintro u (rfl | rfl) <;> simp [mem_closedBall, fin1_dist, h3]
  · exact hsing (Or.inr rfl) (abs_le.2 ⟨by linarith, by linarith [not_lt.1 h2]⟩) fun h ↦
      by linarith [(abs_le.1 h).1, lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h3)]
  · exact realBrox_exampleNotConn_gt (not_le.1 h4)
/-- `exampleNotConn` is `B_1`-convex with modulus `c(x) = 1` for `‖x‖ > 2` and `0` otherwise. -/
theorem isRealBallConvexWith_exampleNotConn :
    IsRealBallConvexWith exampleNotConn 1 (fun x ↦ if 2 < ‖x‖ then 1 else 0) := by
  refine ⟨fun x ↦ by dsimp only; split_ifs <;> norm_num, fun x u hu y ↦ ?_⟩
  dsimp only; rw [realBrox_exampleNotConn] at hu; dsimp at hu
  rw [fin1_norm, exampleNotConn_eq_abs, exampleNotConn_eq_abs, fin1_inner]
  simp only [PiLp.sub_apply]; split_ifs at hu with h1 h2 h3 h4
  · obtain rfl := mem_singleton_iff.1 hu
    simp only [fin1_single, show 2 < |x 0| by rw [abs_of_neg (by linarith)]; linarith, ↓reduceIte,
      abs_of_neg (by linarith : x 0 + 1 < 0), abs_of_nonneg (by linarith : 0 ≤ -(x 0 + 1) - 1)]
    linarith [neg_le_abs (y 0), le_abs_self (|y 0| - 1)]
  · obtain rfl := mem_singleton_iff.1 hu
    simp only [fin1_single, not_lt.2 (abs_le.2 ⟨not_lt.1 h1, by linarith⟩), ↓reduceIte]; norm_num
  · simp only [show ¬ (2 < |x 0|) by rw [h3]; norm_num, ↓reduceIte]
    rcases hu with rfl | rfl <;> simp only [fin1_single] <;> norm_num
  · obtain rfl := mem_singleton_iff.1 hu
    simp only [fin1_single, not_lt.2 (abs_le.2 ⟨by linarith [not_lt.1 h2], h4⟩), ↓reduceIte]
    norm_num
  · obtain rfl := mem_singleton_iff.1 hu
    simp only [fin1_single, show 2 < |x 0| by rw [abs_of_pos (by linarith)]; linarith, ↓reduceIte,
      abs_of_pos (by linarith : 0 < x 0 - 1), abs_of_pos (by linarith : 0 < x 0 - 1 - 1)]
    linarith [le_abs_self (y 0), le_abs_self (|y 0| - 1)]
/-- `exampleNotConn` satisfies `IsRealBallConvex exampleNotConn 1`. -/
theorem isRealBallConvex_exampleNotConn : IsRealBallConvex exampleNotConn 1 :=
  ⟨_, isRealBallConvexWith_exampleNotConn⟩
/-- At `x = 0`, `realBrox exampleNotConn 1 0 ⊆ realMinimizers exampleNotConn` yet is nontrivial. -/
theorem realBrox_exampleNotConn_zero_subset_and_nontrivial :
    realBrox exampleNotConn 1 0 ⊆ realMinimizers exampleNotConn ∧
      (realBrox exampleNotConn 1 0).Nontrivial := by
  have h0 : realBrox exampleNotConn 1 0 = realMinimizers exampleNotConn := by
    rw [realBrox_exampleNotConn, realMinimizers_exampleNotConn]; simp
  rw [h0]; exact ⟨Subset.rfl, nontrivial_realMinimizers_exampleNotConn⟩
end ExampleNotConn

section BallConvexProperties
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} {g : EuclideanSpace ℝ (Fin d) → ℝ}
  {t : ℝ} {c c₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x u w x_star : EuclideanSpace ℝ (Fin d)}
/-- Under `IsBallConvexWith f t c`, `c x = 0` (`x ∈ effDom f`) forces `u ∈ minimizers f`. -/
theorem mem_minimizers_of_apply_eq_zero (hbc : IsBallConvexWith f t c) (hx : x ∈ effDom f)
    (hu : u ∈ brox f t x) (hc0 : c x = 0) : u ∈ minimizers f :=
  mem_minimizers_iff.2 fun y ↦ by simpa [hc0] using hbc.2.2 x hx u hu y
/-- If `u ∈ brox f t x` is not a global minimizer (`x ∈ effDom f`), then `0 < c x`. -/
theorem apply_pos_of_notMem_minimizers (hbc : IsBallConvexWith f t c) (hx : x ∈ effDom f)
    (hu : u ∈ brox f t x) (hu_not : u ∉ minimizers f) : 0 < c x :=
  lt_of_le_of_ne (hbc.2.1 x) fun hc0 ↦ hu_not (mem_minimizers_of_apply_eq_zero hbc hx hu hc0.symm)
/-- Setting `c` to `0` at `x` preserves `IsBallConvexWith` when `u ∈ brox f t x ∩ minimizers f`. -/
theorem isBallConvexWith_update_zero_of_mem_minimizers (hbc : IsBallConvexWith f t c)
    (hu : u ∈ brox f t x) (hu_min : u ∈ minimizers f) :
    IsBallConvexWith f t (Function.update c x 0) := by
  classical
  refine ⟨hbc.1, fun z ↦ by by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*, hbc.2.1 z],
    fun z hz v hv y ↦ ?_⟩; by_cases hzx : z = x
  · subst hzx; simpa using mem_minimizers_iff.1
      ((brox_subset_minimizers_of_inter_nonempty ⟨u, hu.1, hu_min⟩).2 hv) y
  · simpa [Function.update_of_ne hzx] using hbc.2.2 z hz v hv y
/-- Fixed-point optimality under `B_t`-convexity (`0 ≤ t`, `x ∈ effDom f`). -/
theorem self_mem_brox_iff_mem_minimizers (hbc : IsBallConvexWith f t c) (ht : 0 ≤ t)
    (hx : x ∈ effDom f) : x ∈ brox f t x ↔ x ∈ minimizers f :=
  ⟨fun hb ↦ mem_minimizers_iff.2 fun y ↦ by simpa using hbc.2.2 x hx x hb y,
    fun hm ↦ mem_brox_of_mem_minimizers_of_norm_sub_le hm (by simpa using ht)⟩
/-- Nonflatness under `B_t`-convexity: `f u = f x ↔ x ∈ minimizers f` for `u ∈ brox f t x`. -/
theorem apply_brox_eq_self_iff_mem_minimizers (hbc : IsBallConvexWith f t c)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) : f u = f x ↔ x ∈ minimizers f := by
  have ht : 0 ≤ t := dist_nonneg.trans (mem_closedBall.1 hu.1)
  refine ⟨fun heq ↦ ?_, fun hx_min ↦
    le_antisymm (apply_le_self_of_mem_brox ht hu) (mem_minimizers_iff.1 hx_min u)⟩
  have hineq := toReal_add_le_of_isBallConvexWith hbc hx hu hx
  rw [heq, real_inner_self_eq_norm_sq] at hineq
  exact (mul_eq_zero.1 (le_antisymm (by linarith) (mul_nonneg (hbc.2.1 x) (sq_nonneg _)))).elim
    (fun hc0 ↦ mem_minimizers_iff.2 fun y ↦
      heq ▸ mem_minimizers_iff.1 (mem_minimizers_of_apply_eq_zero hbc hx hu hc0) y)
    fun hn0 ↦ (self_mem_brox_iff_mem_minimizers hbc ht hx).1
      (sub_eq_zero.1 ((norm_eq_zero (a := x - u)).1 (sq_eq_zero_iff.1 hn0)) ▸ hu)
/-- Single-valuedness (`Subsingleton`) of `brox f t x` when `closedBall x t ∩ minimizers f = ∅`. -/
theorem subsingleton_brox_of_inter_empty_of_isBallConvex (hf : IsBallConvex f t) (hx : x ∈ effDom f)
    (hempty : closedBall x t ∩ minimizers f = ∅) : (brox f t x).Subsingleton := by
  obtain ⟨c, hbc⟩ := hf; intro u₁ hu₁ u₂ hu₂
  have ht : 0 ≤ t := dist_nonneg.trans (mem_closedBall.1 hu₁.1)
  have hu₁_not : u₁ ∉ minimizers f := fun hm ↦ Set.notMem_empty u₁ (hempty ▸ ⟨hu₁.1, hm⟩)
  have h12 := toReal_add_le_of_isBallConvexWith hbc hx hu₁ (mem_effDom_of_mem_brox ht hx hu₂)
  have h21 := toReal_add_le_of_isBallConvexWith hbc hx hu₂ (mem_effDom_of_mem_brox ht hx hu₁)
  have hsum : c x * (⟪x - u₁, u₂ - u₁⟫ + ⟪x - u₂, u₁ - u₂⟫) ≤ 0 := by linarith
  rw [show u₁ - u₂ = -(u₂ - u₁) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
    show x - u₁ - (x - u₂) = u₂ - u₁ by abel, real_inner_self_eq_norm_sq] at hsum
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    (nonpos_of_mul_nonpos_right hsum (apply_pos_of_notMem_minimizers hbc hx hu₁ hu₁_not))
    (sq_nonneg _))))).symm
/-- Unique existence of the broximal point when `closedBall x t ∩ minimizers f = ∅`. -/
theorem existsUnique_mem_brox_of_inter_empty_of_isBallConvex (hf : IsBallConvex f t)
    (hf_lsc : LowerSemicontinuous f) (hx : x ∈ effDom f) (ht : 0 ≤ t)
    (hempty : closedBall x t ∩ minimizers f = ∅) : ∃! u, u ∈ brox f t x :=
  let ⟨u₀, hu₀⟩ := brox_nonempty hf_lsc ht x
  ⟨u₀, hu₀, fun _ hu ↦ subsingleton_brox_of_inter_empty_of_isBallConvex hf hx hempty hu hu₀⟩
/-- Strict positivity of `⟪x - u, u - x_star⟫` when `closedBall x t ∩ minimizers f = ∅`. -/
theorem inner_pos_of_inter_empty_of_isBallConvex (hf : IsBallConvex f t) (hx : x ∈ effDom f)
    (hempty : closedBall x t ∩ minimizers f = ∅) (hu : u ∈ brox f t x)
    (hx_star : x_star ∈ minimizers f) : 0 < ⟪x - u, u - x_star⟫ := by
  obtain ⟨c, hbc⟩ := hf; have ht : 0 ≤ t := dist_nonneg.trans (mem_closedBall.1 hu.1)
  have hu_not : u ∉ minimizers f := fun hm ↦ Set.notMem_empty u (hempty ▸ ⟨hu.1, hm⟩)
  have hlt : f x_star < f u := lt_of_le_of_ne (mem_minimizers_iff.1 hx_star u) fun heq ↦
    hu_not (mem_minimizers_iff.2 fun y ↦ heq ▸ mem_minimizers_iff.1 hx_star y)
  have hpos := toReal_lt_toReal_of_lt' hlt (hbc.1.ne_bot x_star) (mem_effDom_of_mem_brox ht hx hu)
  have hineq := toReal_add_le_of_isBallConvexWith hbc hx hu
    (mem_effDom_of_mem_minimizers hbc.1 hx_star)
  rw [show x_star - u = -(u - x_star) by abel, inner_neg_right] at hineq
  exact pos_of_mul_pos_right (by linarith : 0 < c x * ⟪x - u, u - x_star⟫)
    (apply_pos_of_notMem_minimizers hbc hx hu hu_not).le
/-- Strict positivity of `⟪x - u, u - x_star⟫` whenever `t < infDist x (minimizers f)`. -/
theorem inner_pos_of_lt_infDist_of_isBallConvex (hf : IsBallConvex f t) (hx : x ∈ effDom f)
    (hdist : t < infDist x (minimizers f)) (hu : u ∈ brox f t x) (hx_star : x_star ∈ minimizers f) :
    0 < ⟪x - u, u - x_star⟫ := inner_pos_of_inter_empty_of_isBallConvex hf hx
  (eq_empty_iff_forall_notMem.2 fun _ ⟨hz_b, hz_m⟩ ↦ not_le_of_gt hdist
    ((infDist_le_dist_of_mem hz_m).trans (mem_closedBall'.1 hz_b))) hu hx_star
/-- Any broximal point of `z ∈ convexHull ℝ (minimizers f) ∩ effDom f` lies in `minimizers f`. -/
theorem mem_minimizers_of_mem_convexHull_of_isBallConvex (hf : IsBallConvex f t)
    {z : EuclideanSpace ℝ (Fin d)} (hz_conv : z ∈ convexHull ℝ (minimizers f))
    (hz_dom : z ∈ effDom f) (hu : u ∈ brox f t z) : u ∈ minimizers f := by
  by_contra hu_not
  have hem : closedBall z t ∩ minimizers f = ∅ := eq_empty_iff_forall_notMem.2 fun w hw ↦
    hu_not ((brox_subset_minimizers_of_inter_nonempty ⟨w, hw⟩).2 hu)
  have hsub : minimizers f ⊆ {w | ⟪z - u, w - u⟫ < 0} := fun xs hxs ↦ by
    have hp := inner_pos_of_inter_empty_of_isBallConvex hf hz_dom hem hu hxs
    change ⟪z - u, xs - u⟫ < 0; rw [show xs - u = -(u - xs) by abel, inner_neg_right]; linarith
  have hHc : Convex ℝ {w | ⟪z - u, w - u⟫ < 0} := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change ⟪z - u, (a • w₁ + b • w₂) - u⟫ < 0
    rw [show (a • w₁ + b • w₂) - u = a • (w₁ - u) + b • (w₂ - u) by
      rw [show (a • w₁ + b • w₂) - u = (a • w₁ + b • w₂) - (a + b) • u by rw [hab, one_smul]]
      module, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha_p
    · rw [show b = 1 by linarith]; linarith [show ⟪z - u, w₂ - u⟫ < 0 from hw₂]
    · nlinarith [mul_lt_mul_of_pos_left (show ⟪z - u, w₁ - u⟫ < 0 from hw₁) ha_p,
        mul_nonpos_of_nonneg_of_nonpos hb (show ⟪z - u, w₂ - u⟫ < 0 from hw₂).le]
  have hzH : ⟪z - u, z - u⟫ < 0 := convexHull_min hsub hHc hz_conv
  rw [real_inner_self_eq_norm_sq] at hzH; linarith [sq_nonneg ‖z - u‖]
/-- Nonempty `brox f t z` at `z ∈ convexHull ℝ (minimizers f) ∩ effDom f` gives `infDist ≤ t`. -/
theorem infDist_le_of_mem_convexHull_of_isBallConvex (hf : IsBallConvex f t)
    {z : EuclideanSpace ℝ (Fin d)} (hz_conv : z ∈ convexHull ℝ (minimizers f))
    (hz_dom : z ∈ effDom f) (hne : (brox f t z).Nonempty) : infDist z (minimizers f) ≤ t :=
  let ⟨_, hu⟩ := hne; (infDist_le_dist_of_mem
    (mem_minimizers_of_mem_convexHull_of_isBallConvex hf hz_conv hz_dom hu)).trans
    (mem_closedBall'.1 hu.1)
/-- Local escape property on `closedBall x t` for `0 ≤ t` and `x ∈ effDom f \ minimizers f`. -/
theorem exists_lt_on_closedBall_of_notMem_minimizers (hf : IsBallConvex f t) (ht : 0 ≤ t)
    (hx : x ∈ effDom f \ minimizers f) : ∃ x_bar ∈ closedBall x t, f x_bar < f x := by
  obtain ⟨c, hbc⟩ := hf; by_contra hall; push Not at hall
  exact hx.2 ((self_mem_brox_iff_mem_minimizers hbc ht hx.1).1
    (mem_brox_iff.2 ⟨mem_closedBall_self ht, hall⟩))
/-- Strict objective decrease `f u < f x` for `x ∈ effDom f \ minimizers f` and `u ∈ brox f t x`. -/
theorem apply_lt_self_of_mem_brox_of_isBallConvex (hf : IsBallConvex f t)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) : f u < f x := let ⟨_, hbc⟩ := hf
  lt_of_le_of_ne (apply_le_self_of_mem_brox (dist_nonneg.trans (mem_closedBall.1 hu.1)) hu)
    fun heq ↦ hx.2 ((apply_brox_eq_self_iff_mem_minimizers hbc hx.1 hu).1 heq)
private lemma norm_sub_sq_le_sub_of_inter_empty_of_isBallConvex (hf : IsBallConvex f t)
    (hx : x ∈ effDom f) (hempty : closedBall x t ∩ minimizers f = ∅) (hu : u ∈ brox f t x)
    (hx_star : x_star ∈ minimizers f) : ‖u - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 - ‖x - u‖ ^ 2 :=
  (norm_sub_sq_le_of_inner_pos (inner_pos_of_inter_empty_of_isBallConvex hf hx hempty hu hx_star)).1
/-- Strict decrease of `f` and `infDist · (minimizers f)` for closed `B_t`-convex `f`. -/
theorem infDist_lt_of_mem_brox_of_isBallConvex (hf : IsBallConvex f t)
    (hf_lsc : LowerSemicontinuous f) (hmin_ne : (minimizers f).Nonempty)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) :
    f u < f x ∧ infDist u (minimizers f) < infDist x (minimizers f) := by
  have hflt := apply_lt_self_of_mem_brox_of_isBallConvex hf hx hu
  obtain ⟨x_star, hx_star, hd⟩ := (isClosed_minimizers hf_lsc).exists_infDist_eq_dist hmin_ne x
  rw [dist_eq_norm] at hd; refine ⟨hflt, ?_⟩
  by_cases hinter : (closedBall x t ∩ minimizers f).Nonempty
  · rw [infDist_zero_of_mem ((brox_subset_minimizers_of_inter_nonempty hinter).2 hu), hd]
    exact norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hx.2 (heq ▸ hx_star))
  · have hsq := norm_sub_sq_le_sub_of_inter_empty_of_isBallConvex hf hx.1
      (not_nonempty_iff_eq_empty.1 hinter) hu hx_star
    have hxu_p : 0 < ‖x - u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hflt.ne (congrArg f heq.symm)))
    have hlt_n : ‖u - x_star‖ < ‖x - x_star‖ := not_le.1 fun hge ↦ by
      nlinarith [norm_nonneg (x - x_star), norm_nonneg (u - x_star)]
    linarith [show infDist u (minimizers f) ≤ ‖u - x_star‖ by
      simpa [dist_eq_norm] using infDist_le_dist_of_mem hx_star]
private lemma realBallEnvelope_le_of_mem (hg_cont : Continuous g) {r : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closedBall x r) : realBallEnvelope g r x ≤ g y := by
  obtain ⟨u, hu⟩ := brox_nonempty (lowerSemicontinuous_erealOfReal hg_cont.lowerSemicontinuous)
    (dist_nonneg.trans (mem_closedBall.1 hy)) x
  rw [brox_erealOfReal] at hu; rw [realBallEnvelope_eq_of_mem_realBrox hu]
  exact (mem_realBrox_iff.1 hu).2 y hy
/-- For any continuous `f : ℝ^d → ℝ` and `0 ≤ t`, `realBallEnvelope f t` is continuous on `ℝ^d`. -/
theorem continuous_realBallEnvelope_of_continuous (hg_cont : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (realBallEnvelope g r) := continuous_iff_continuousAt.2 fun x₀ ↦
  Metric.continuousAt_iff.2 fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall x₀ (r + 1)).uniformContinuousOn_of_continuous hg_cont.continuousOn)
      (ε / 2) (half_pos hε)
    have hhalf : ∀ a b, a ∈ closedBall x₀ 1 → b ∈ closedBall x₀ 1 → ‖a - b‖ < δ₁ →
        realBallEnvelope g r a < realBallEnvelope g r b + ε / 2 := fun a b ha hb hab ↦ by
      obtain ⟨u, hu⟩ := brox_nonempty
        (lowerSemicontinuous_erealOfReal hg_cont.lowerSemicontinuous) hr b
      rw [brox_erealOfReal] at hu; let v := u + (a - b)
      have hu_n : ‖u - b‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hu.1
      have hK : ∀ p q, p - q = u - b → q ∈ closedBall x₀ 1 → p ∈ closedBall x₀ (r + 1) :=
        fun p q hpq hq ↦ mem_closedBall.2 <| by
          rw [dist_eq_norm, show p - x₀ = (p - q) + (q - x₀) by abel, hpq]
          linarith [norm_add_le (u - b) (q - x₀),
            show ‖q - x₀‖ ≤ 1 by simpa [mem_closedBall, dist_eq_norm] using hq]
      have hcl := Real.dist_eq (g v) (g u) ▸ huc v (hK v a (by dsimp [v]; abel) ha)
        u (hK u b rfl hb) (by rwa [dist_eq_norm, show v - u = a - b by dsimp [v]; abel])
      rw [realBallEnvelope_eq_of_mem_realBrox hu]
      linarith [realBallEnvelope_le_of_mem hg_cont (x := a) (y := v) (by
        simpa [mem_closedBall, dist_eq_norm, show v - a = u - b by dsimp [v]; abel] using hu_n),
        (abs_lt.1 hcl).2]
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun {x} hx_d ↦ ?_⟩
    have hx_b : x ∈ closedBall x₀ 1 := mem_closedBall.2 (hx_d.le.trans (min_le_left _ _))
    have hx_δ : ‖x - x₀‖ < δ₁ := (dist_eq_norm x x₀ ▸ hx_d).trans_le (min_le_right _ _)
    have h0 : x₀ ∈ closedBall x₀ 1 := mem_closedBall_self zero_le_one
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hhalf x₀ x h0 hx_b (norm_sub_rev x₀ x ▸ hx_δ)],
      by linarith [hhalf x x₀ hx_b h0 hx_δ]⟩
private lemma exists_lt_left_of_continuous {h : ℝ → ℝ} (hg : Continuous h) {a b : ℝ}
    (ha_pos : 0 < a) (ha1 : a ≤ 1) (hga : h a < b) : ∃ τ ∈ Icc (0 : ℝ) 1, τ < a ∧ h τ < b := by
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1 hg.continuousAt (b - h a) (sub_pos.2 hga)
  let r := min (a / 2) (δ / 2); have hr : 0 < r := lt_min (half_pos ha_pos) (half_pos hδ)
  refine ⟨a - r, ⟨by linarith [min_le_left (a / 2) (δ / 2)], by linarith⟩, sub_lt_self a hr, ?_⟩
  linarith [(abs_lt.1 (Real.dist_eq (h (a - r)) (h a) ▸ hδ_lt (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)))).2]
/-- Boundary step-length property for continuous `B_t`-convex functions (`0 < t`): whenever
`closedBall x t ∩ realMinimizers f = ∅`, `realBrox f t x` is a singleton on `‖x - u‖ = t`. -/
theorem existsUnique_mem_realBrox_and_norm_sub_eq (hf_cont : Continuous g)
    (hf_bc : IsRealBallConvex g t) (ht : 0 < t) (hempty : closedBall x t ∩ realMinimizers g = ∅) :
    (∃! u, u ∈ realBrox g t x) ∧ ∀ u ∈ realBrox g t x, ‖x - u‖ = t := by
  have hf_bc' : IsBallConvex (erealOfReal g) t := isBallConvex_erealOfReal_iff.2 hf_bc
  have hlsc := lowerSemicontinuous_erealOfReal hf_cont.lowerSemicontinuous
  have hexu : ∃! u, u ∈ realBrox g t x := by
    simpa using existsUnique_mem_brox_of_inter_empty_of_isBallConvex hf_bc' hlsc
      (x := x) (by simp) ht.le (by simpa using hempty)
  refine ⟨hexu, fun u hu ↦ le_antisymm
    (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hu.1) (not_lt.1 fun hlt ↦ ?_)⟩
  have hu_not : u ∉ realMinimizers g := fun hm ↦ Set.notMem_empty u (hempty ▸ ⟨hu.1, hm⟩)
  obtain ⟨u', hu'_b, hfu'_lt⟩ := exists_lt_on_closedBall_of_notMem_minimizers hf_bc' ht.le
    (x := u) ⟨by simp, by simpa using hu_not⟩
  simp only [erealOfReal_apply, EReal.coe_lt_coe_iff] at hfu'_lt
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ (1 - τ) • x + τ • u'
  have hz_cont : Continuous z := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hu_lt_z : ∀ τ ∈ Ico (0 : ℝ) 1, ‖u - z τ‖ < t := fun τ ⟨h0, h1⟩ ↦ by
    rw [show u - z τ = (1 - τ) • (u - x) + τ • (u - u') by dsimp [z]; module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1.le),
      Real.norm_of_nonneg h0, norm_sub_rev u x]
    nlinarith [sub_pos.2 h1,
      show ‖u - u'‖ ≤ t by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hu'_b]
  have hu_mem_z : ∀ τ ∈ Icc (0 : ℝ) 1, u ∈ closedBall (z τ) t := fun τ ⟨h0, h1⟩ ↦
    (eq_or_lt_of_le h1).elim (fun h ↦ by subst h; simpa [z] using mem_closedBall_comm.1 hu'_b)
      fun hlt1 ↦ mem_closedBall.2 (dist_eq_norm u (z τ) ▸ (hu_lt_z τ ⟨h0, hlt1⟩).le)
  let φ₀ : ℝ → ℝ := fun τ ↦ realBallEnvelope g t (z τ)
  have hφ_cont := (continuous_realBallEnvelope_of_continuous hf_cont ht.le).comp hz_cont
  have hφ1_lt : φ₀ 1 < g u := by
    dsimp [φ₀]; rw [show z 1 = u' by simp [z]]
    exact (realBallEnvelope_le_of_mem hf_cont (mem_closedBall_self ht.le)).trans_lt hfu'_lt
  let S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | φ₀ τ < g u}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hφ1_lt⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hτ ↦ hτ.1.1⟩
  let τ₀ : ℝ := sInf S; have hτ₀_ge : 0 ≤ τ₀ := le_csInf hS_ne fun _ hτ ↦ hτ.1.1
  have hτ₀_lt1 : τ₀ < 1 := let ⟨_, hI, hlt1, hg1⟩ :=
    exists_lt_left_of_continuous hφ_cont zero_lt_one le_rfl hφ1_lt
    (csInf_le hS_bdd ⟨hI, hg1⟩).trans_lt hlt1
  have hφ_τ₀ : φ₀ τ₀ = g u := le_antisymm
    (realBallEnvelope_le_of_mem hf_cont (hu_mem_z τ₀ ⟨hτ₀_ge, hτ₀_lt1.le⟩))
    (not_lt.1 fun hlt₀ ↦ (eq_or_lt_of_le hτ₀_ge).elim
      (fun h0 ↦ by simp [φ₀, z, ← h0, realBallEnvelope_eq_of_mem_realBrox hu] at hlt₀) fun hpos ↦
      let ⟨_, hI, hlt2, hg2⟩ := exists_lt_left_of_continuous hφ_cont hpos hτ₀_lt1.le hlt₀
      not_le_of_gt hlt2 (csInf_le hS_bdd ⟨hI, hg2⟩))
  have hu_b₀ : u ∈ realBrox g t (z τ₀) := mem_realBrox_iff.2
    ⟨hu_mem_z τ₀ ⟨hτ₀_ge, hτ₀_lt1.le⟩, fun y hy ↦ hφ_τ₀ ▸ realBallEnvelope_le_of_mem hf_cont hy⟩
  have hsub_τ₀ : (realBrox g t (z τ₀)).Subsingleton := by
    have hem₀ : closedBall (z τ₀) t ∩ realMinimizers g = ∅ := eq_empty_iff_forall_notMem.2
      fun y ⟨hb, hm⟩ ↦ hu_not <| mem_realMinimizers_iff.2 fun v ↦
        ((mem_realBrox_iff.1 hu_b₀).2 y hb).trans (mem_realMinimizers_iff.1 hm v)
    simpa using subsingleton_brox_of_inter_empty_of_isBallConvex hf_bc'
      (x := z τ₀) (by simp) (by simpa using hem₀)
  obtain ⟨τs, hτs⟩ := Classical.axiomOfChoice fun n : ℕ ↦
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right τ₀ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  have hτs_t : Tendsto τs atTop (𝓝 τ₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := τ₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun n ↦ csInf_le hS_bdd (hτs n).1) fun n ↦ (hτs n).2.le
  obtain ⟨ws, hws⟩ := Classical.axiomOfChoice fun n : ℕ ↦
    show (realBrox g t (z (τs n))).Nonempty by simpa using brox_nonempty hlsc ht.le (z (τs n))
  have hws_lt : ∀ n, g (ws n) < g u := fun n ↦
    realBallEnvelope_eq_of_mem_realBrox (hws n) ▸ (hτs n).1.2
  have hws_bdd : ∀ n, ws n ∈ closedBall x (t + ‖u' - x‖) := fun n ↦ mem_closedBall.2 <| by
    rw [dist_eq_norm, show ws n - x = (ws n - z (τs n)) + τs n • (u' - x) by dsimp [z]; module]
    have h1 := norm_add_le (ws n - z (τs n)) (τs n • (u' - x))
    rw [norm_smul, Real.norm_of_nonneg (hτs n).1.1.1] at h1
    linarith [mul_le_of_le_one_left (norm_nonneg (u' - x)) (hτs n).1.1.2,
      show ‖ws n - z (τs n)‖ ≤ t by simpa [mem_closedBall, dist_eq_norm] using (hws n).1]
  obtain ⟨w_inf, _, φ, hφ_mono, hφ_t⟩ :=
    (isCompact_closedBall x (t + ‖u' - x‖)).tendsto_subseq hws_bdd
  have hnorm_ge : t ≤ ‖w_inf - z τ₀‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (hφ_t.sub tendsto_const_nhds).norm fun n ↦ (not_le.1 fun hle ↦ not_le_of_gt (hws_lt (φ n))
      ((mem_realBrox_iff.1 hu_b₀).2 (ws (φ n))
        (mem_closedBall.2 (dist_eq_norm (ws (φ n)) (z τ₀) ▸ hle)))).le
  have hnorm_le : ‖w_inf - z τ₀‖ ≤ t := le_of_tendsto' (hφ_t.sub
    ((hz_cont.continuousAt.tendsto.comp hτs_t).comp hφ_mono.tendsto_atTop)).norm fun n ↦ by
      simpa [mem_closedBall, dist_eq_norm] using (hws (φ n)).1
  have hw_b : w_inf ∈ realBrox g t (z τ₀) := mem_realBrox_iff.2
    ⟨mem_closedBall.2 (dist_eq_norm w_inf (z τ₀) ▸ hnorm_le), fun y hy ↦ (le_of_tendsto'
      (hf_cont.continuousAt.tendsto.comp hφ_t) fun n ↦ (hws_lt (φ n)).le).trans
        ((mem_realBrox_iff.1 hu_b₀).2 y hy)⟩
  exact (hu_lt_z τ₀ ⟨hτ₀_ge, hτ₀_lt1⟩).ne ((hsub_τ₀ hw_b hu_b₀) ▸ le_antisymm hnorm_le hnorm_ge)
/-- Upper bound `c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal` (`x ∈ effDom f`). -/
theorem mul_norm_sub_sq_le_sub_of_isBallConvexWith (hbc : IsBallConvexWith f t c)
    (hx : x ∈ effDom f) (hu : u ∈ brox f t x) :
    c x * ‖x - u‖ ^ 2 ≤ (f x).toReal - (f u).toReal := by
  have h := toReal_add_le_of_isBallConvexWith hbc hx hu hx
  rw [real_inner_self_eq_norm_sq] at h; linarith
/-- Divided upper bound `c x ≤ ((f x).toReal - (f u).toReal) / ‖x - u‖ ^ 2` for non-optimal `x`. -/
theorem le_div_norm_sub_sq_of_isBallConvexWith (hbc : IsBallConvexWith f t c)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) :
    c x ≤ ((f x).toReal - (f u).toReal) / ‖x - u‖ ^ 2 :=
  (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
    (apply_lt_self_of_mem_brox_of_isBallConvex ⟨c, hbc⟩ hx hu).ne (congrArg f heq.symm))))).2
    (mul_norm_sub_sq_le_sub_of_isBallConvexWith hbc hx.1 hu)
/-- Product lower bound `(f u).toReal - (f x_star).toReal ≤ c x * (‖u - x‖ * ‖u - x_star‖)`. -/
theorem sub_le_mul_norm_of_isBallConvexWith (hbc : IsBallConvexWith f t c) (hx : x ∈ effDom f)
    (hu : u ∈ brox f t x) (hx_star : x_star ∈ minimizers f) :
    (f u).toReal - (f x_star).toReal ≤ c x * (‖u - x‖ * ‖u - x_star‖) :=
  norm_sub_rev x u ▸ sub_le_mul_norm_of_add_inner_le' (hbc.2.1 x)
    (toReal_add_le_of_isBallConvexWith hbc hx hu (mem_effDom_of_mem_minimizers hbc.1 hx_star))
/-- Divided lower bound `((f u).toReal - (f x_star).toReal) / (‖u - x‖ * ‖u - x_star‖) ≤ c x`. -/
theorem div_mul_norm_le_of_isBallConvexWith (hbc : IsBallConvexWith f t c)
    (hx : x ∈ effDom f \ minimizers f) (hu : u ∈ brox f t x) (hx_star : x_star ∈ minimizers f)
    (hne : u ≠ x_star) : ((f u).toReal - (f x_star).toReal) / (‖u - x‖ * ‖u - x_star‖) ≤ c x :=
  (div_le_iff₀ (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
    (apply_lt_self_of_mem_brox_of_isBallConvex ⟨c, hbc⟩ hx hu).ne (congrArg f heq)))
    (norm_pos_iff.2 (sub_ne_zero.2 hne)))).2
    (by linarith [sub_le_mul_norm_of_isBallConvexWith hbc hx.1 hu hx_star])
/-- Two-step weighted modulus decrease outside a `t`-neighborhood of `minimizers f`. -/
theorem subsingleton_and_norm_mul_le_of_inter_empty (hbc : IsBallConvexWith f t c)
    (hx : x ∈ effDom f) (hempty : closedBall x t ∩ minimizers f = ∅) : (brox f t x).Subsingleton ∧
      ∀ u ∈ brox f t x, ∀ w ∈ brox f t u, ‖u - w‖ * c u ≤ ‖x - u‖ * c x := by
  refine ⟨subsingleton_brox_of_inter_empty_of_isBallConvex ⟨c, hbc⟩ hx hempty, fun u hu w hw ↦ ?_⟩
  have ht : 0 ≤ t := dist_nonneg.trans (mem_closedBall.1 hu.1)
  have hu_dom := mem_effDom_of_mem_brox ht hx hu
  have hu_not : u ∉ minimizers f := fun hm ↦ Set.notMem_empty u (hempty ▸ ⟨hu.1, hm⟩)
  have huw_p : 0 < ‖u - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
    (apply_lt_self_of_mem_brox_of_isBallConvex ⟨c, hbc⟩ ⟨hu_dom, hu_not⟩ hw).ne
      (congrArg f heq.symm))
  have hlow := mul_norm_sub_sq_le_sub_of_isBallConvexWith hbc hu_dom hw
  have hhigh := sub_le_mul_norm_of_add_inner_le' (hbc.2.1 x)
    (toReal_add_le_of_isBallConvexWith hbc hx hu (mem_effDom_of_mem_brox ht hu_dom hw))
  exact le_of_mul_le_mul_right (by nlinarith) huw_p
/-- Monotonicity `c u ≤ c x` along active continuous `B_t`-convex steps (`0 < t`). -/
theorem apply_le_of_mem_realBrox_of_inter_empty (hg_cont : Continuous g)
    (hbc : IsRealBallConvexWith g t c₀) (ht : 0 < t)
    (hempty_x : closedBall x t ∩ realMinimizers g = ∅)
    (hempty_u : closedBall u t ∩ realMinimizers g = ∅)
    (hu : u ∈ realBrox g t x) (hw : w ∈ realBrox g t u) : c₀ u ≤ c₀ x := by
  have hmul := (subsingleton_and_norm_mul_le_of_inter_empty
    (isBallConvexWith_erealOfReal_iff.2 hbc) (x := x) (by simp) (by simpa using hempty_x)).2
    u (by simpa using hu) w (by simpa using hw)
  rw [(existsUnique_mem_realBrox_and_norm_sub_eq hg_cont ⟨c₀, hbc⟩ ht hempty_u).2 w hw,
    (existsUnique_mem_realBrox_and_norm_sub_eq hg_cont ⟨c₀, hbc⟩ ht hempty_x).2 u hu] at hmul
  exact le_of_mul_le_mul_left hmul ht
/-- First-order identity `c x • (x - u) = gradient f u` for differentiable `B_t`-convex `f`. -/
theorem smul_sub_eq_gradient_of_isRealBallConvexWith (hbc : IsRealBallConvexWith g t c₀)
    (hu : u ∈ realBrox g t x) (hg_diff : DifferentiableAt ℝ g u) :
    c₀ x • (x - u) = gradient g u := by
  have hmem : c₀ x • (x - u) ∈
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal g) u :=
    (mem_subdifferential_iff _).2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ by
      simp only [erealOfReal_apply, innerₗ_apply_apply, real_inner_smul_right, ← EReal.coe_add,
        EReal.coe_le_coe_iff]; rw [real_inner_comm]; exact hbc.2 x u hu y⟩
  have htoR : (fun z ↦ (erealOfReal g z).toReal) = g := by ext z; simp
  simpa [htoR, eq_comm] using gradient_toReal_eq_of_mem_subdifferential hmem
    (Eventually.of_forall fun z ↦ EReal.coe_ne_top _) (htoR.symm ▸ hg_diff)
/-- Formula `c x = ‖gradient f u‖ / t` for differentiable `B_t`-convex `f` (`0 < t`, `x ≠ u`). -/
theorem apply_eq_norm_gradient_div_of_ne (hg_diff : Differentiable ℝ g)
    (hbc : IsRealBallConvexWith g t c₀) (ht : 0 < t) (hu : u ∈ realBrox g t x) (hne : x ≠ u) :
    c₀ x = ‖gradient g u‖ / t := by
  have hnorm : c₀ x * ‖x - u‖ = ‖gradient g u‖ := by
    rw [← smul_sub_eq_gradient_of_isRealBallConvexWith hbc hu (hg_diff u), norm_smul,
      Real.norm_of_nonneg (hbc.1 x)]
  by_cases hu_m : u ∈ realMinimizers g
  · have hg0 := smul_sub_eq_gradient_of_isRealBallConvexWith hbc (mem_realBrox_iff.2
      ⟨mem_closedBall_self ht.le, fun y _ ↦ mem_realMinimizers_iff.1 hu_m y⟩) (hg_diff u)
    rw [sub_self, smul_zero] at hg0; rw [← hg0, norm_zero] at hnorm ⊢
    rw [(mul_eq_zero.1 hnorm).resolve_right (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)), zero_div]
  · have hem : closedBall x t ∩ realMinimizers g = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦
      hu_m <| by simpa using (brox_subset_minimizers_of_inter_nonempty (f := erealOfReal g)
        ⟨z, hz.1, by simpa using hz.2⟩).2 (by simpa using hu)
    rw [(existsUnique_mem_realBrox_and_norm_sub_eq hg_diff.continuous ⟨c₀, hbc⟩ ht hem).2 u hu]
      at hnorm; exact eq_div_of_mul_eq ht.ne' hnorm
/-- Outside a `t`-neighborhood of `realMinimizers f`, `c x = ‖gradient f u‖ / t` (`0 < t`). -/
theorem apply_eq_norm_gradient_div_of_inter_empty (hg_diff : Differentiable ℝ g)
    (hbc : IsRealBallConvexWith g t c₀) (ht : 0 < t)
    (hempty : closedBall x t ∩ realMinimizers g = ∅) (hu : u ∈ realBrox g t x) :
    c₀ x = ‖gradient g u‖ / t :=
  apply_eq_norm_gradient_div_of_ne hg_diff hbc ht hu fun heq ↦ by
    have hnx := (existsUnique_mem_realBrox_and_norm_sub_eq hg_diff.continuous ⟨c₀, hbc⟩ ht
      hempty).2 u hu; rw [heq, sub_self, norm_zero] at hnx; linarith
/-- Global closed-form `c x = ‖gradient f u‖ / t` for any normalized modulus (`0 < t`). -/
theorem apply_eq_norm_gradient_div_of_normalized (hg_diff : Differentiable ℝ g)
    (hbc : IsRealBallConvexWith g t c₀)
    (hnorm_c : ∀ x, ∀ v ∈ realBrox g t x, (c₀ x = 0 ↔ v ∈ realMinimizers g)) (ht : 0 < t)
    (hu : u ∈ realBrox g t x) : c₀ x = ‖gradient g u‖ / t :=
  (ne_or_eq x u).elim (apply_eq_norm_gradient_div_of_ne hg_diff hbc ht hu) fun heq ↦ by
    subst heq; have hgrad := smul_sub_eq_gradient_of_isRealBallConvexWith hbc hu (hg_diff x)
    rw [sub_self, smul_zero] at hgrad
    rw [(hnorm_c x x hu).2 (by simpa using (self_mem_brox_iff_mem_minimizers
      (isBallConvexWith_erealOfReal_iff.2 hbc) ht.le (by simp)).1 (by simpa using hu)),
      ← hgrad, norm_zero, zero_div]
end BallConvexProperties

section BallConvexBPM
/-- Proper, closed, `B_1`-convex potential on `ℝ^1` supported on `{0, 51/100, 102/100}`. -/
def erratumThreePointObj (p : EuclideanSpace ℝ (Fin 1)) : EReal :=
  if p 0 = 0 then ((0 : ℝ) : EReal) else if p 0 = (51 / 100 : ℝ) then ((1 : ℝ) : EReal)
  else if p 0 = (102 / 100 : ℝ) then ((2 : ℝ) : EReal) else ⊤
theorem erratumThreePointObj_def (p : EuclideanSpace ℝ (Fin 1)) : erratumThreePointObj p =
  (if p 0 = 0 then ((0 : ℝ) : EReal) else if p 0 = (51 / 100 : ℝ) then ((1 : ℝ) : EReal)
    else if p 0 = (102 / 100 : ℝ) then ((2 : ℝ) : EReal) else ⊤) := rfl
private lemma erratumThreePoint_props : IsProperPotential erratumThreePointObj ∧
    LowerSemicontinuous erratumThreePointObj ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ minimizers erratumThreePointObj ∧
    IsBallConvex erratumThreePointObj 1 ∧ ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
      x 0 = EuclideanSpace.single 0 (102 / 100 : ℝ) ∧
      x 1 = EuclideanSpace.single 0 (51 / 100 : ℝ) ∧
      IsBPMSeq erratumThreePointObj (fun _ ↦ 1) x := by
  let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (51 / 100 : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (102 / 100 : ℝ)
  have hprop : IsProperPotential erratumThreePointObj :=
    ⟨fun p ↦ by rw [erratumThreePointObj_def]; split_ifs <;>
        [exact EReal.coe_ne_bot _; exact EReal.coe_ne_bot _; exact EReal.coe_ne_bot _;
         exact top_ne_bot],
      0, by rw [erratumThreePointObj_def, PiLp.zero_apply]; simp⟩
  have hlsc : LowerSemicontinuous erratumThreePointObj :=
    lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ by
      by_cases hy : y = ⊤
      · subst hy; convert isClosed_univ using 1; ext p; simp
      · refine ((((finite_singleton p₂).insert p₁).insert 0).subset fun p hp ↦ ?_).isClosed
        simp only [mem_preimage, mem_Iic, erratumThreePointObj_def] at hp
        simp only [p₁, p₂, mem_insert_iff, mem_singleton_iff, fin1_ext, PiLp.zero_apply,
          fin1_single]
        split_ifs at hp with h0 h1 h2 <;> [exact Or.inl h0; exact Or.inr (Or.inl h1);
          exact Or.inr (Or.inr h2); exact False.elim (hy (top_le_iff.1 hp))]
  have hmin0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ minimizers erratumThreePointObj :=
    mem_minimizers_iff.2 fun y ↦ by
      rw [erratumThreePointObj_def, erratumThreePointObj_def, PiLp.zero_apply]
      simp only [↓reduceIte]; split_ifs <;> norm_num
  have hp₁_ball : p₁ ∈ closedBall p₂ 1 := by
    rw [mem_closedBall, fin1_dist, fin1_single, fin1_single]; norm_num
  have hp₁_val : erratumThreePointObj p₁ = ((1 : ℝ) : EReal) := by
    rw [erratumThreePointObj_def, fin1_single]; norm_num
  have hp₁_brox : p₁ ∈ brox erratumThreePointObj 1 p₂ := mem_brox_iff.2 ⟨hp₁_ball, fun z hz ↦ by
    rw [hp₁_val, erratumThreePointObj_def]; rw [mem_closedBall, fin1_dist, fin1_single] at hz
    split_ifs <;> [linarith [(abs_le.1 hz).1]; exact le_rfl;
      exact EReal.coe_le_coe_iff.2 (by norm_num); exact le_top]⟩
  have hbrox_eq : ∀ u ∈ brox erratumThreePointObj 1 p₂, u = p₁ := fun u hu ↦ by
    have ⟨hu_b, hu_m⟩ := mem_brox_iff.1 hu; have hle := hp₁_val ▸ hu_m p₁ hp₁_ball
    rw [mem_closedBall, fin1_dist, fin1_single] at hu_b; rw [erratumThreePointObj_def] at hle
    refine fin1_ext.2 ?_; rw [fin1_single]; split_ifs at hle with h0 h1 h2 <;>
      [linarith [(abs_le.1 hu_b).1]; exact h1;
       (rw [EReal.coe_le_coe_iff] at hle; norm_num at hle);
       exact False.elim (not_le_of_gt (EReal.coe_lt_top 1) hle)]
  have hbc : IsBallConvex erratumThreePointObj 1 := by
    let c := fun p : EuclideanSpace ℝ (Fin 1) ↦
      if p 0 = (102 / 100 : ℝ) then (10000 / 2601 : ℝ) else 0
    refine ⟨c, hprop, fun p ↦ by dsimp [c]; split_ifs <;> norm_num, fun x hx u hu y ↦ ?_⟩
    rw [mem_effDom_iff, erratumThreePointObj_def] at hx; by_cases hx2 : x 0 = (102 / 100 : ℝ)
    · obtain rfl : u = p₁ := hbrox_eq u
        ((show x = p₂ from fin1_ext.2 (by rw [fin1_single]; exact hx2)) ▸ hu)
      rw [hp₁_val, show c x = 10000 / 2601 by dsimp [c]; rw [hx2]; simp,
        show ⟪x - p₁, y - p₁⟫ = (51 / 100 : ℝ) * (y 0 - 51 / 100) by
          rw [fin1_inner, PiLp.sub_apply, PiLp.sub_apply, hx2, fin1_single]; ring,
        ← EReal.coe_add, erratumThreePointObj_def]
      split_ifs with hy0 hy1 hy2 <;> [(rw [hy0, EReal.coe_le_coe_iff]; norm_num);
        (rw [hy1, EReal.coe_le_coe_iff]; norm_num); (rw [hy2, EReal.coe_le_coe_iff]; norm_num);
        exact le_top]
    · have hx_s : |0 - x 0| ≤ 1 := by split_ifs at hx with hx0 hx1 <;>
        [(rw [hx0]; norm_num); (rw [hx1]; norm_num); exact False.elim (hx rfl)]
      simpa [c, hx2] using mem_minimizers_iff.1 ((brox_subset_minimizers_of_inter_nonempty
        ⟨0, by rwa [mem_closedBall, fin1_dist, PiLp.zero_apply], hmin0⟩).2 hu) y
  let x : ℕ → EuclideanSpace ℝ (Fin 1) | 0 => p₂ | 1 => p₁ | _ + 2 => 0
  refine ⟨hprop, hlsc, hmin0, hbc, x, rfl, rfl, fun
    | 0 => hp₁_brox
    | 1 => mem_brox_of_mem_minimizers_of_norm_sub_le hmin0
        (by change ‖p₁ - 0‖ ≤ 1; rw [sub_zero, fin1_norm, fin1_single]; norm_num)
    | _ + 2 => mem_brox_of_mem_minimizers_of_norm_sub_le hmin0 (by simp [x])⟩
/-- Counterexample: Theorem E.16 fails without continuity. -/
theorem not_thm_bppm_ballconvex_without_continuity :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (x_star : EuclideanSpace ℝ (Fin 1)) (K : ℕ),
      IsProperPotential f ∧ LowerSemicontinuous f ∧ (∀ k, 0 < t k) ∧
      (∀ k, IsBallConvex f (t k)) ∧ x 0 ∈ effDom f ∧ IsBPMSeq f t x ∧ x_star ∈ minimizers f ∧
      (∏ k ∈ Finset.range K, (1 + t k / ‖x (k + 1) - x_star‖)⁻¹) *
        ((f (x 0)).toReal - (f x_star).toReal) < (f (x K)).toReal - (f x_star).toReal := by
  obtain ⟨hp, hl, hm0, hbc, x, hx0, hx1, hseq⟩ := erratumThreePoint_props
  refine ⟨erratumThreePointObj, fun _ ↦ 1, x, 0, 1, hp, hl, fun _ ↦ zero_lt_one, fun _ ↦ hbc,
    by rw [hx0, mem_effDom_iff, erratumThreePointObj_def, fin1_single]; norm_num, hseq, hm0, by
      rw [Finset.prod_range_one, hx0, hx1, sub_zero, fin1_norm, fin1_single]
      simp only [erratumThreePointObj_def, fin1_single, PiLp.zero_apply]; norm_num⟩
/-- Counterexample: Theorem E.17 fails without continuity. -/
theorem not_thm_conv_bppm_ball_convex_without_continuity :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (t₀ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (x_star : EuclideanSpace ℝ (Fin 1)) (K : ℕ),
      IsProperPotential f ∧ LowerSemicontinuous f ∧ 0 < t₀ ∧ IsBallConvex f t₀ ∧
      x 0 ∈ effDom f ∧ IsBPMSeq f (fun _ ↦ t₀) x ∧ x_star ∈ minimizers f ∧ 1 ≤ K ∧
      (2 * ‖x 0 - x_star‖ / (2 * ‖x 0 - x_star‖ + t₀)) *
        (‖x 0 - x_star‖ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) *
        ((f (x 0)).toReal - (f x_star).toReal) < (f (x K)).toReal - (f x_star).toReal := by
  obtain ⟨hp, hl, hm0, hbc, x, hx0, hx1, hseq⟩ := erratumThreePoint_props
  refine ⟨erratumThreePointObj, 1, x, 0, 1, hp, hl, zero_lt_one, hbc,
    by rw [hx0, mem_effDom_iff, erratumThreePointObj_def, fin1_single]; norm_num, hseq, hm0,
    le_rfl, by
      rw [hx0, hx1, sub_zero, fin1_norm, fin1_single]
      simp only [erratumThreePointObj_def, fin1_single, PiLp.zero_apply]; norm_num⟩

section RepairedContinuousBPM
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ} {t₀ : ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
private lemma realBPM_norm_sub_eq_and_dist_sq_le (hf_cont : Continuous f)
    (hbc : ∀ k, IsRealBallConvex f (t k)) (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k) {k : ℕ}
    (hempty : closedBall (x k) (t k) ∩ realMinimizers f = ∅) : ‖x k - x (k + 1)‖ = t k ∧
      (∀ xs ∈ realMinimizers f, ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 - t k ^ 2) ∧
      ((realMinimizers f).Nonempty → infDist (x (k + 1)) (realMinimizers f) ^ 2 ≤
        infDist (x k) (realMinimizers f) ^ 2 - t k ^ 2) := by
  have hnorm := (existsUnique_mem_realBrox_and_norm_sub_eq hf_cont (hbc k) (ht k) hempty).2
    (x (k + 1)) (hseq k)
  have hpt : ∀ xs ∈ realMinimizers f, ‖x (k + 1) - xs‖ ^ 2 ≤ ‖x k - xs‖ ^ 2 - t k ^ 2 :=
    fun xs hxs ↦ hnorm ▸ norm_sub_sq_le_sub_of_inter_empty_of_isBallConvex
      (isBallConvex_erealOfReal_iff.2 (hbc k)) (x := x k) (u := x (k + 1)) (x_star := xs)
      (by simp) (by simpa using hempty) (by simpa using hseq k) (by simpa using hxs)
  refine ⟨hnorm, hpt, fun hmin_ne ↦ ?_⟩
  obtain ⟨xs, hxs, hd⟩ :=
    (isClosed_realMinimizers hf_cont.lowerSemicontinuous).exists_infDist_eq_dist hmin_ne (x k)
  rw [dist_eq_norm] at hd
  nlinarith [infDist_nonneg (x := x (k + 1)) (s := realMinimizers f), norm_nonneg (x (k + 1) - xs),
    hpt xs hxs, congrArg (· ^ 2) hd, show infDist (x (k + 1)) (realMinimizers f) ≤ ‖x (k + 1) - xs‖
      by simpa [dist_eq_norm] using infDist_le_dist_of_mem hxs]
private lemma realBPM_inter_empty_of_later_notMem (hseq : IsRealBPMSeq f t x) (ht : ∀ j, 0 ≤ t j)
    {k K : ℕ} (hk : k < K) (hxK : x K ∉ realMinimizers f) :
    closedBall (x k) (t k) ∩ realMinimizers f = ∅ := by
  by_contra hne; have hseq' := isBPMSeq_erealOfReal_iff.2 hseq
  have hmin := bpm_mem_minimizers_add hseq' ht (bpm_mem_minimizers_of_inter_nonempty hseq' (by
    rw [minimizers_erealOfReal, inter_comm]; exact nonempty_iff_ne_empty.2 hne)) (K - (k + 1))
  rw [show k + 1 + (K - (k + 1)) = K by omega, minimizers_erealOfReal] at hmin; exact hxK hmin
private lemma realBPM_dist_le_init (hbc : ∀ k, IsRealBallConvex f (t k)) (hseq : IsRealBPMSeq f t x)
    (ht : ∀ k, 0 < t k) (hx_star : x_star ∈ realMinimizers f) {j K : ℕ} (hj : j ≤ K)
    (hxK : x K ∉ realMinimizers f) : ‖x j - x_star‖ ≤ ‖x 0 - x_star‖ := by
  induction j with
  | zero => exact le_rfl
  | succ m ih =>
      have hmK := Nat.lt_of_succ_le hj
      have hem := realBPM_inter_empty_of_later_notMem hseq (fun i ↦ (ht i).le) hmK hxK
      exact (norm_sub_sq_le_of_inner_pos (inner_pos_of_inter_empty_of_isBallConvex
        (isBallConvex_erealOfReal_iff.2 (hbc m)) (x := x m) (u := x (m + 1)) (x_star := x_star)
        (by simp) (by simpa using hem) (by simpa using hseq m)
        (by simpa using hx_star))).2.trans (ih hmK.le)
/-- One-step suboptimality contraction of `BPM` for continuous `B_t`-convex objectives. -/
theorem realBPM_ballConvex_one_step_le (hf_cont : Continuous f)
    (hbc : ∀ k, IsRealBallConvex f (t k)) (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k)
    (hx_star : x_star ∈ realMinimizers f) (k : ℕ) :
    f (x (k + 1)) - f x_star ≤ (1 + t k / ‖x (k + 1) - x_star‖)⁻¹ * (f (x k) - f x_star) := by
  by_cases hxk1 : x (k + 1) ∈ realMinimizers f
  · rw [(apply_eq_realOptVal_of_mem_realMinimizers hxk1).trans
      (apply_eq_realOptVal_of_mem_realMinimizers hx_star).symm, sub_self]
    exact mul_nonneg (inv_nonneg.2 (add_nonneg zero_le_one (div_nonneg (ht k).le (norm_nonneg _))))
      (sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star (x k)))
  · have hnorm := (realBPM_norm_sub_eq_and_dist_sq_le hf_cont hbc hseq ht
      (realBPM_inter_empty_of_later_notMem hseq (fun j ↦ (ht j).le) (Nat.lt_succ_self k) hxk1)).1
    obtain ⟨c, hc_nn, hc_ineq⟩ := hbc k
    have h_xk := hc_ineq (x k) (x (k + 1)) (hseq k) (x k)
    rw [real_inner_self_eq_norm_sq, hnorm] at h_xk
    have hsub := sub_le_mul_norm_of_add_inner_le' (hc_nn (x k))
      (hc_ineq (x k) (x (k + 1)) (hseq k) x_star); rw [hnorm] at hsub
    exact one_step_algebra (norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hxk1 (heq ▸ hx_star)))
      (ht k).le hsub (by linarith)
/-- Multi-step product suboptimality bound for `BPM` on continuous `B_t`-convex objectives. -/
theorem realBPM_ballConvex_prod_le (hf_cont : Continuous f) (hbc : ∀ k, IsRealBallConvex f (t k))
    (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx_star : x_star ∈ realMinimizers f) (K : ℕ) :
    f (x K) - f x_star ≤ (∏ k ∈ Finset.range K, (1 + t k / ‖x (k + 1) - x_star‖)⁻¹) *
      (f (x 0) - f x_star) := by
  induction K with
  | zero => simp
  | succ m ih =>
      refine (realBPM_ballConvex_one_step_le hf_cont hbc hseq ht hx_star m).trans
        ((mul_le_mul_of_nonneg_left ih (inv_nonneg.2 (add_nonneg zero_le_one
          (div_nonneg (ht m).le (norm_nonneg _))))).trans_eq (by rw [Finset.prod_range_succ]; ring))
/-- Finite-step global optimality when `infDist (x 0) (realMinimizers f) ^ 2 ≤ ∑ t_k ^ 2`. -/
theorem realBPM_ballConvex_mem_minimizers_of_sum_sq_ge (hf_cont : Continuous f)
    (hbc : ∀ k, IsRealBallConvex f (t k)) (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k)
    (hmin_ne : (realMinimizers f).Nonempty) {K : ℕ}
    (hsum : infDist (x 0) (realMinimizers f) ^ 2 ≤ ∑ k ∈ Finset.range K, t k ^ 2) :
    x K ∈ realMinimizers f := by
  by_contra hxK
  have htel := (Finset.sum_le_sum (s := Finset.range K) fun k hk ↦ show t k ^ 2 ≤
      infDist (x k) (realMinimizers f) ^ 2 - infDist (x (k + 1)) (realMinimizers f) ^ 2 by
    linarith [(realBPM_norm_sub_eq_and_dist_sq_le hf_cont hbc hseq ht
      (realBPM_inter_empty_of_later_notMem hseq (fun j ↦ (ht j).le)
        (Finset.mem_range.1 hk) hxK)).2.2 hmin_ne]).trans_eq
    (Finset.sum_range_sub' (fun j ↦ infDist (x j) (realMinimizers f) ^ 2) K)
  exact hxK ((isClosed_realMinimizers hf_cont.lowerSemicontinuous).mem_iff_infDist_zero hmin_ne
    |>.2 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))))
/-- Constant-radius `O(1 / K)` sublinear convergence on continuous `B_{t₀}`-convex `f`. -/
theorem realBPM_ballConvex_sublinear_le (hf_cont : Continuous f) (hbc : IsRealBallConvex f t₀)
    (ht₀ : 0 < t₀) (hseq : IsRealBPMSeq f (fun _ ↦ t₀) x) (hx_star : x_star ∈ realMinimizers f)
    {K : ℕ} (hK : 1 ≤ K) : f (x K) - f x_star ≤ (2 * ‖x 0 - x_star‖ / (2 * ‖x 0 - x_star‖ + t₀)) *
      (‖x 0 - x_star‖ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) * (f (x 0) - f x_star) := by
  let d₀ := ‖x 0 - x_star‖; let Δ := fun j ↦ f (x j) - f x_star
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star (x j))
  have hΔ_anti : Antitone Δ := antitone_nat_of_succ_le fun m ↦
    sub_le_sub_right ((mem_realBrox_iff.1 (hseq m)).2 (x m) (mem_closedBall_self ht₀.le)) _
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_cases hxK : x K ∈ realMinimizers f
  · change f (x K) - f x_star ≤ (2 * d₀ / (2 * d₀ + t₀)) * (d₀ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) * Δ 0
    rw [(apply_eq_realOptVal_of_mem_realMinimizers hxK).trans
      (apply_eq_realOptVal_of_mem_realMinimizers hx_star).symm, sub_self]
    have : 0 ≤ d₀ := norm_nonneg _; have : 0 ≤ Δ 0 := hΔ_nn 0; positivity
  · have hd₀_pos : 0 < d₀ := norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hxK <| by
      simpa using bpm_mem_minimizers_add (isBPMSeq_erealOfReal_iff.2 hseq) (fun _ ↦ ht₀.le)
        (k := 0) (by simpa [heq] using hx_star) K)
    have hem := fun k (hk : k < K) ↦
      realBPM_inter_empty_of_later_notMem hseq (fun _ ↦ ht₀.le) hk hxK
    have hstep_all := fun k (hk : k < K) ↦
      realBPM_norm_sub_eq_and_dist_sq_le hf_cont (fun _ ↦ hbc) hseq (fun _ ↦ ht₀) (hem k hk)
    obtain ⟨c, hc_nn, hc_ineq⟩ := hbc
    have hc_last_le : ∀ k < K, c (x (K - 1)) ≤ c (x k) := fun k hk ↦ by
      suffices ∀ j, k + j < K → c (x (k + j)) ≤ c (x k) from
        (show K - 1 = k + (K - 1 - k) by omega) ▸ this (K - 1 - k) (by omega)
      intro j; induction j with
      | zero => simp
      | succ j ih => exact fun hkj ↦ (apply_le_of_mem_realBrox_of_inter_empty hf_cont
          ⟨hc_nn, hc_ineq⟩ ht₀ (hem (k + j) (Nat.lt_of_succ_lt hkj)) (hem (k + j + 1) hkj)
          (hseq (k + j)) (hseq (k + j + 1))).trans (ih (by omega))
    have hc_last_lower : (t₀ / (2 * d₀)) * Δ K ≤ c (x (K - 1)) * t₀ ^ 2 / 2 := by
      have hm_succ : K - 1 + 1 = K := by omega
      have h_star := sub_le_mul_norm_of_add_inner_le' (hc_nn (x (K - 1)))
        (hc_ineq (x (K - 1)) (x (K - 1 + 1)) (hseq (K - 1)) x_star)
      have hn_m := (hstep_all (K - 1) (by omega)).1; rw [hm_succ] at h_star hn_m
      have hmul := mul_le_mul_of_nonneg_left ((hn_m ▸ h_star).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (realBPM_dist_le_init (fun _ ↦ ⟨c, hc_nn, hc_ineq⟩) hseq
          (fun _ ↦ ht₀) hx_star le_rfl hxK) ht₀.le) (hc_nn (x (K - 1)))))
        (show 0 ≤ t₀ / (2 * d₀) by positivity)
      linarith [show t₀ / (2 * d₀) * (c (x (K - 1)) * (t₀ * d₀)) = c (x (K - 1)) * t₀ ^ 2 / 2 by
        field_simp [hd₀_pos.ne']]
    have hsum := Finset.sum_le_sum (s := Finset.range K) fun k hk ↦
      show ((2 * d₀ + t₀) / (2 * d₀)) * Δ K ≤
        (Δ 0 / (2 * t₀ ^ 2)) * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) by
      have hk_lt := Finset.mem_range.1 hk; have hn_k := (hstep_all k hk_lt).1
      have h_star := hc_ineq (x k) (x (k + 1)) (hseq k) x_star
      have h3pt := inner_sub_sub_eq_half_norm_sq (x k) x_star (x (k + 1)); rw [hn_k] at h3pt
      have h1 : Δ (k + 1) + c (x k) * t₀ ^ 2 / 2 ≤
          (c (x k) / 2) * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) := by
        dsimp [Δ]; nlinarith [hc_nn (x k)]
      have h_xk := hc_ineq (x k) (x (k + 1)) (hseq k) (x k); rw [real_inner_self_eq_norm_sq, hn_k]
        at h_xk
      have hc_le : c (x k) ≤ Δ 0 / t₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht₀)).2 <| by
        have := hΔ_anti (Nat.zero_le k); have := hΔ_nn (k + 1); dsimp [Δ] at *; linarith
      rw [show (2 * d₀ + t₀) / (2 * d₀) = 1 + t₀ / (2 * d₀) by field_simp [hd₀_pos.ne']]
      refine (by nlinarith [hΔ_anti (show k + 1 ≤ K by omega), hc_last_le k hk_lt,
        sq_pos_of_pos ht₀] : (1 + t₀ / (2 * d₀)) * Δ K ≤ Δ (k + 1) + c (x k) * t₀ ^ 2 / 2).trans
        (h1.trans (mul_le_mul_of_nonneg_right
          (by linarith [show Δ 0 / t₀ ^ 2 / 2 = Δ 0 / (2 * t₀ ^ 2) by ring])
          (by nlinarith [(hstep_all k hk_lt).2.1 x_star hx_star, sq_pos_of_pos ht₀])))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun j ↦ ‖x j - x_star‖ ^ 2) K] at hsum
    have htele := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ‖x K - x_star‖] : d₀ ^ 2 - ‖x K - x_star‖ ^ 2 ≤ d₀ ^ 2)
      (div_nonneg (hΔ_nn 0) (by positivity : 0 ≤ 2 * t₀ ^ 2))
    change Δ K ≤ (2 * d₀ / (2 * d₀ + t₀)) * (d₀ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) * Δ 0
    refine ((le_div_iff₀' (by positivity)).2 (by linarith [hsum.trans htele] :
      ((K : ℝ) * ((2 * d₀ + t₀) / (2 * d₀))) * Δ K ≤ (Δ 0 / (2 * t₀ ^ 2)) * d₀ ^ 2)).trans_eq ?_
    field_simp [hK_pos.ne', ht₀.ne', hd₀_pos.ne', (by positivity : (0 : ℝ) < 2 * d₀ + t₀).ne']
end RepairedContinuousBPM
end BallConvexBPM
end Papers.arxiv_2502_02002
