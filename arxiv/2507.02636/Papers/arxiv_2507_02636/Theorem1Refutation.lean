module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Yousuf Baker, Bolun Xu, "Online
   Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch",
   arXiv:2507.02636 (v2), https://arxiv.org/abs/2507.02636, DOI:
   https://doi.org/10.1016/j.apenergy.2026.127725. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02636.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Literal Theorem 1 Refutations, Exponent Counterexamples, and Rescaled Sublinear Recovery

Formalization of the formal refutations of literal Theorem 1 (`\label{tm}`, `OCO.tex:294,
315–332`), algebraic OCO bound blowups, kernel-regression exponent repair (`OCO.tex:328`), and
asymptotic sublinear dynamic regret recovery criteria from Ning Qi, Yousuf Baker, and Bolun Xu,
*"Online Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid
Dispatch"* (`arXiv:2507.02636v2`), using standard Lean axioms.

## Main Results

1. **Formal refutations of literal Theorem 1**:
   `erratum_theorem1_subgrad_incompatible_with_penalty`,
   `erratum_theorem1_subgrad_incompatible_with_schedule`,
   `erratum_theorem1_witness_unsatisfiable_for_large_T`,
   `erratum_theorem1_oco_bound_superlinear_of_unrescaled`, and
   `erratum_theorem1_rescaled_oco_bound_fails_for_c_ge_half`.
2. **Exponent repair and asymptotic sublinear recovery**:
   `theorem1_reduces_to_literal_at_dim_zero`,
   `erratum_theorem1_exponent_counterexample`,
   `theorem1_rescaled_sublinear_of_sublinear_pathLength`, and
   `theorem1_rescaled_sublinear_of_const_comparator`.
-/

public section

namespace Papers.arxiv_2507_02636

open Filter
open scoped BigOperators InnerProductSpace Topology

/-! ### Private Asymptotic and Algebraic Helpers -/

private theorem ivt_unit_interval {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {μ : ℝ} (h0 : f 0 ≤ μ) (h1 : μ ≤ f 1) : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = μ := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | f t ≤ μ}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, zero_le_one⟩, h0⟩, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  refine ⟨t₀, ht₀_mem, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have h0lt : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1 with h0eq | h0lt
      · exfalso; rw [← h0eq] at hgt; linarith
      · exact h0lt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf t₀ ht₀_mem)
      ((f t₀ - μ) / 2) (by linarith)
    let b : ℝ := max 0 (t₀ - δ / 2)
    have hb_lt : b < t₀ := max_lt h0lt (by linarith)
    have ht₀_le_b : t₀ ≤ b := csSup_le hS_ne fun t ht ↦ by
      by_contra htb
      push Not at htb
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [le_csSup hS_bdd ht],
          by linarith [le_max_right (0 : ℝ) (t₀ - δ / 2)]⟩
      have hft := hδ ht.1 hdist
      rw [Real.dist_eq, abs_lt] at hft
      linarith [ht.2]
    linarith
  · by_contra hlt
    push Not at hlt
    have ht1_lt : t₀ < 1 := by
      rcases eq_or_lt_of_le ht₀_mem.2 with h1eq | h1lt
      · exfalso; rw [h1eq] at hlt; linarith
      · exact h1lt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf t₀ ht₀_mem)
      ((μ - f t₀) / 2) (by linarith)
    let t₁ : ℝ := min 1 (t₀ + δ / 2)
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by linarith [ht₀_mem.1]), min_le_left _ _⟩
    have hdist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_min ht1_lt (by linarith : t₀ < t₀ + δ / 2)],
        by linarith [min_le_right (1 : ℝ) (t₀ + δ / 2)]⟩
    have hft := hδ ht₁_mem hdist
    rw [Real.dist_eq, abs_lt] at hft
    have ht₁_le := le_csSup hS_bdd ⟨ht₁_mem, by linarith⟩
    have : t₀ < t₁ := lt_min ht1_lt (by linarith)
    linarith

private theorem tendsto_rpow_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ x ^ y) atTop atTop := by
  rw [(atTop_basis' 0).tendsto_right_iff]
  intro b hb
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (b ^ y⁻¹)] with x hx₀ hx
  exact (Real.rpow_inv_le_iff_of_pos hb hx₀ hy).mp hx

private theorem tendsto_rpow_neg_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ x ^ (-y)) atTop (𝓝 0) := by
  refine (tendsto_rpow_atTop_local hy).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (Real.rpow_neg hx y).symm

private theorem tendsto_rpow_one_sub_div_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - a) / (T : ℝ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop_local ha).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc
    ((fun x : ℝ ↦ x ^ (-a)) ∘ Nat.cast) T = (T : ℝ) ^ (-a) := rfl
    _ = (T : ℝ) ^ ((1 - a) - 1) := by congr 1; ring
    _ = (T : ℝ) ^ (1 - a) / (T : ℝ) ^ (1 : ℝ) := Real.rpow_sub hT_pos _ _
    _ = (T : ℝ) ^ (1 - a) / (T : ℝ) := by rw [Real.rpow_one]

private theorem ocoExplicitBound_nonneg {d α₀ γ₀ c κ G P_x : ℝ} {T : ℕ} (hγ₀ : 0 < γ₀) :
    G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) ≤
      4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c * Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
  have hlog : 0 ≤ Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) :=
    Real.log_nonneg (one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have h3 : 0 ≤ γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) := by positivity
  have h4 : 0 ≤ 2 / γ₀ * (T : ℝ) ^ c *
      Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by positivity
  linarith

/-! ### 1. Formal Refutations of Literal Theorem 1 (`\label{tm}`, `OCO.tex:294, 315–332`) -/

/-- Penalty-incompatibility refutation: on any convex set `X` of diameter `≤ d` where
`h` is continuous and separates `u₀, v₀ ∈ X` by at least `2 * δ > 0`, and `fReform 0` varies by
at most `M_R`, no `fTED`, `subgrad`, and `hRef` can satisfy `‖subgrad 0 x‖ ≤ G` on `X` once
`G * d + M_R < θ * δ ^ 2`. -/
theorem erratum_theorem1_subgrad_incompatible_with_penalty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}
    (hX_conv : Convex ℝ X) {d G δ M_R θ : ℝ} (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    (hG : 0 ≤ G) (hδ : 0 < δ) (fReform : ℕ → E → ℝ) (h : E → ℝ)
    (hM_R : ∀ u ∈ X, ∀ v ∈ X, |fReform 0 u - fReform 0 v| ≤ M_R)
    (hh_cont : ContinuousOn h X) {u₀ v₀ : E} (hu₀ : u₀ ∈ X) (hv₀ : v₀ ∈ X)
    (hsep : 2 * δ ≤ |h v₀ - h u₀|) (hθ_gt : G * d + M_R < θ * δ ^ 2) :
    ¬ ∃ (fTED : ℕ → E → ℝ) (subgrad : ℕ → E → E) (hRef : ℕ → ℝ),
      (∀ u : E, fTED 0 u = fReform 0 u + θ * (h u - hRef 0) ^ 2) ∧
      (∀ x ∈ X, subgrad 0 x ∈ Optimization.hilbertSubdiff (fTED 0) x) ∧
      (∀ x ∈ X, ‖subgrad 0 x‖ ≤ G) := by
  rintro ⟨fTED, subgrad, hRef, hTED, hsub_mem, hsub_bd⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • u₀ + t • v₀
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) X := fun t ht ↦
    hX_conv hu₀ hv₀ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcomp : ContinuousOn (h ∘ γ) (Set.Icc 0 1) :=
    hh_cont.comp (by fun_prop : Continuous γ).continuousOn hmaps
  have hm : ∃ m ∈ X, h m = (h u₀ + h v₀) / 2 := by
    have hγ0 : (h ∘ γ) 0 = h u₀ := by simp [γ]
    have hγ1 : (h ∘ γ) 1 = h v₀ := by simp [γ]
    rcases le_total (h u₀) (h v₀) with hle | hle
    · obtain ⟨t, ht, htv⟩ := ivt_unit_interval (μ := (h u₀ + h v₀) / 2) hcomp
        (by rw [hγ0]; linarith) (by rw [hγ1]; linarith)
      exact ⟨γ t, hmaps ht, htv⟩
    · obtain ⟨t, ht, htv⟩ := ivt_unit_interval (μ := -((h u₀ + h v₀) / 2)) hcomp.neg
        (by simp only [Pi.neg_apply, hγ0]; linarith) (by simp only [Pi.neg_apply, hγ1]; linarith)
      exact ⟨γ t, hmaps ht, neg_inj.mp htv⟩
  obtain ⟨m, hmX, hm_eq⟩ := hm
  let a := h u₀ - hRef 0; let b := h v₀ - hRef 0; let c := h m - hRef 0
  have hsq_sum : (a ^ 2 - c ^ 2) + (b ^ 2 - c ^ 2) = (b - a) ^ 2 / 2 := by
    rw [show c = (a + b) / 2 by dsimp [a, b, c]; linarith]; ring
  have hsep_sq : 4 * δ ^ 2 ≤ (b - a) ^ 2 := by
    rw [show b - a = h v₀ - h u₀ by dsimp [a, b]; ring, ← sq_abs (h v₀ - h u₀)]
    exact (sq_le_sq' (by linarith) hsep).trans_eq' (by ring)
  have hw : ∃ w ∈ X, δ ^ 2 ≤ (h w - hRef 0) ^ 2 - (h m - hRef 0) ^ 2 := by
    by_cases ha : δ ^ 2 ≤ a ^ 2 - c ^ 2
    · exact ⟨u₀, hu₀, ha⟩
    · exact ⟨v₀, hv₀, by change δ ^ 2 ≤ b ^ 2 - c ^ 2; linarith⟩
  obtain ⟨w, hwX, hw_gap⟩ := hw
  have hd_nn : 0 ≤ d := (norm_nonneg (u₀ - u₀)).trans (hdiam u₀ hu₀ u₀ hu₀)
  have hM_nn : 0 ≤ M_R := (abs_nonneg _).trans (hM_R u₀ hu₀ u₀ hu₀)
  have hθ_pos : 0 < θ := pos_of_mul_pos_left (by linarith [mul_nonneg hG hd_nn]) (sq_nonneg δ)
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hsub_mem w hwX) m
  have hcs : -⟪subgrad 0 w, m - w⟫_ℝ ≤ G * d := by
    rw [← inner_neg_right, neg_sub]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hsub_bd w hwX) (hdiam w hwX m hmX) (norm_nonneg _) hG)
  have hdiff_eq : fTED 0 w - fTED 0 m =
      (fReform 0 w - fReform 0 m) + θ * ((h w - hRef 0) ^ 2 - (h m - hRef 0) ^ 2) := by
    rw [hTED w, hTED m]; ring
  have hMR_lb : -M_R ≤ fReform 0 w - fReform 0 m := (abs_le.mp (hM_R w hwX m hmX)).1
  have hpen_lb := mul_le_mul_of_nonneg_left hw_gap hθ_pos.le
  linarith

/-- Schedule-incompatibility refutation: under the penalty schedule
`schedulePenalty dp T = dp.θ₀ * T ^ dp.c ≤ θ`, any horizon `T` exceeding
`((G * d + M_R) / (dp.θ₀ * δ ^ 2)) ^ (1 / dp.c)` precludes any `T`-independent subgradient bound
`G` on `X`. -/
theorem erratum_theorem1_subgrad_incompatible_with_schedule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}
    (hX_conv : Convex ℝ X) {d G δ M_R : ℝ} (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    (hG : 0 ≤ G) (hδ : 0 < δ) (dp : DispatchParams) (hθ₀ : 0 < dp.θ₀) (hc0 : 0 < dp.c)
    (fReform : ℕ → E → ℝ) (h : E → ℝ)
    (hM_R : ∀ u ∈ X, ∀ v ∈ X, |fReform 0 u - fReform 0 v| ≤ M_R)
    (hh_cont : ContinuousOn h X) {u₀ v₀ : E} (hu₀ : u₀ ∈ X) (hv₀ : v₀ ∈ X)
    (hsep : 2 * δ ≤ |h v₀ - h u₀|) {T : ℕ}
    (hT_gt : ((G * d + M_R) / (dp.θ₀ * δ ^ 2)) ^ (1 / dp.c) < (T : ℝ)) :
    ¬ ∃ (θ : ℝ) (fTED : ℕ → E → ℝ) (subgrad : ℕ → E → E) (hRef : ℕ → ℝ),
      schedulePenalty dp T ≤ θ ∧
      (∀ u : E, fTED 0 u = fReform 0 u + θ * (h u - hRef 0) ^ 2) ∧
      (∀ x ∈ X, subgrad 0 x ∈ Optimization.hilbertSubdiff (fTED 0) x) ∧
      (∀ x ∈ X, ‖subgrad 0 x‖ ≤ G) := by
  rintro ⟨θ, fTED, subgrad, hRef, hsched, hTED, hsub_mem, hsub_bd⟩
  have hd_nn : 0 ≤ d := (norm_nonneg (u₀ - u₀)).trans (hdiam u₀ hu₀ u₀ hu₀)
  have hM_nn : 0 ≤ M_R := (abs_nonneg _).trans (hM_R u₀ hu₀ u₀ hu₀)
  have hden_pos : 0 < dp.θ₀ * δ ^ 2 := mul_pos hθ₀ (sq_pos_of_pos hδ)
  have hbase_nn : 0 ≤ (G * d + M_R) / (dp.θ₀ * δ ^ 2) :=
    div_nonneg (add_nonneg (mul_nonneg hG hd_nn) hM_nn) hden_pos.le
  have hrpow : (G * d + M_R) / (dp.θ₀ * δ ^ 2) < (T : ℝ) ^ dp.c := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hT_gt hc0
    rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel hc0.ne', Real.rpow_one] at hlt
  have h2 := mul_le_mul_of_nonneg_right hsched (sq_nonneg δ)
  rw [schedulePenalty_apply] at h2
  have h1 : G * d + M_R < dp.θ₀ * (T : ℝ) ^ dp.c * δ ^ 2 :=
    ((div_lt_iff₀ hden_pos).mp hrpow).trans_eq (by ring)
  have hθ_gt : G * d + M_R < θ * δ ^ 2 := lt_of_lt_of_le h1 h2
  exact erratum_theorem1_subgrad_incompatible_with_penalty hX_conv hdiam hG hδ fReform h hM_R
    hh_cont hu₀ hv₀ hsep hθ_gt ⟨fTED, subgrad, hRef, hTED, hsub_mem, hsub_bd⟩

/-- Concrete sharp counterexample on `X = [-1, 1]`, `fReform _ x = x`, `h = id`, `G = 4`,
`dp.θ₀ = 1`, `dp.c = 1 / 2`: for every horizon `T ≥ 5`, no `(θ, fTED, subgrad, hRef)` satisfies
the schedule penalty `schedulePenalty dp T ≤ θ` and `‖subgrad 0 x‖ ≤ 4` on `X`. -/
theorem erratum_theorem1_witness_unsatisfiable_for_large_T
    (dp : DispatchParams) (hθ₀ : dp.θ₀ = 1) (hc : dp.c = 1 / 2) {T : ℕ} (hT : 5 ≤ T) :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let fReform : ℕ → ℝ → ℝ := fun _ x ↦ x
    let G : ℝ := 4
    ¬ ∃ (θ : ℝ) (fTED : ℕ → ℝ → ℝ) (subgrad : ℕ → ℝ → ℝ) (hRef : ℕ → ℝ),
      schedulePenalty dp T ≤ θ ∧
      (∀ x ∈ X, fTED 0 x = fReform 0 x + θ * (x - hRef 0) ^ 2) ∧
      (∀ x ∈ X, subgrad 0 x ∈ Optimization.hilbertSubdiff (fTED 0) x) ∧
      (∀ x ∈ X, ‖subgrad 0 x‖ ≤ G) := by
  intro X fReform G
  rintro ⟨θ, fTED, subgrad, hRef, hsched, hTED, hsub_mem, hsub_bd⟩
  have hT5 : (5 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrt_le : Real.sqrt (T : ℝ) ≤ θ := by
    rw [Real.sqrt_eq_rpow]
    simpa only [schedulePenalty_apply, hθ₀, hc, one_mul] using hsched
  have hθ_sq : (5 : ℝ) ≤ θ ^ 2 :=
    (by rwa [Real.sq_sqrt (by linarith)] : (5 : ℝ) ≤ (Real.sqrt (T : ℝ)) ^ 2).trans
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (T : ℝ)]) hsqrt_le)
  have hθ_gt2 : 2 < θ := by
    have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le; nlinarith
  let ε : ℝ := 1 / (8 * θ)
  have hε_pos : 0 < ε := one_div_pos.mpr (by linarith)
  have hε_lt : ε < 1 / 16 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h1m : 1 - ε ∈ X := ⟨by linarith, by linarith⟩
  have hm1 : -1 + ε ∈ X := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hm1_mem : (-1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hs1 := Optimization.mem_hilbertSubdiff_iff.mp (hsub_mem 1 h1_mem) (1 - ε)
  have hsm1 := Optimization.mem_hilbertSubdiff_iff.mp (hsub_mem (-1) hm1_mem) (-1 + ε)
  rw [hTED 1 h1_mem, hTED (1 - ε) h1m] at hs1
  rw [hTED (-1) hm1_mem, hTED (-1 + ε) hm1] at hsm1
  simp only [fReform, RCLike.inner_apply, conj_trivial] at hs1 hsm1
  have hhs1 : 0 ≤ (1 - ε) + θ * (1 - ε - hRef 0) ^ 2 - (1 + θ * (1 - hRef 0) ^ 2) -
      ((1 - ε) - 1) * subgrad 0 1 := by linarith only [hs1]
  have hhsm1 : 0 ≤ (-1 + ε) + θ * (-1 + ε - hRef 0) ^ 2 - (-1 + θ * (-1 - hRef 0) ^ 2) -
      ((-1 + ε) - (-1)) * subgrad 0 (-1) := by linarith only [hsm1]
  have hadd :
      ((1 - ε) + θ * (1 - ε - hRef 0) ^ 2 - (1 + θ * (1 - hRef 0) ^ 2) -
        ((1 - ε) - 1) * subgrad 0 1) +
      ((-1 + ε) + θ * (-1 + ε - hRef 0) ^ 2 - (-1 + θ * (-1 - hRef 0) ^ 2) -
        ((-1 + ε) - (-1)) * subgrad 0 (-1)) =
      ε * (subgrad 0 1 - subgrad 0 (-1)) - 4 * θ * ε + 2 * θ * ε ^ 2 := by ring
  have hsum_nn : 0 ≤ ε * (subgrad 0 1 - subgrad 0 (-1)) - 4 * θ * ε + 2 * θ * ε ^ 2 :=
    hadd ▸ add_nonneg hhs1 hhsm1
  have h2θε : 2 * θ * ε = 1 / 4 := by dsimp [ε]; field_simp [hθ_gt2.ne']; ring
  have hε_sq : 2 * θ * ε ^ 2 = ε / 4 := by calc
    2 * θ * ε ^ 2 = (2 * θ * ε) * ε := by ring
    _ = ε / 4 := by rw [h2θε]; ring
  have hrewrite : ε * (4 * θ - 1 / 4) = 4 * θ * ε - ε / 4 := by ring
  have hmul_lb : ε * (4 * θ - 1 / 4) ≤ ε * (subgrad 0 1 - subgrad 0 (-1)) := by
    linarith only [hsum_nn, hε_sq, hrewrite]
  have hsg_lb := le_of_mul_le_mul_left hmul_lb hε_pos
  have hb1 : |subgrad 0 1| ≤ 4 := by simpa only [Real.norm_eq_abs] using hsub_bd 1 h1_mem
  have hb2 : |subgrad 0 (-1)| ≤ 4 := by simpa only [Real.norm_eq_abs] using hsub_bd (-1) hm1_mem
  have hθ_le : 4 * θ ≤ 33 / 4 := by linarith only [hsg_lb, (abs_le.mp hb1).2, (abs_le.mp hb2).1]
  have hθ_ub : θ ≤ 33 / 16 := by linarith only [hθ_le]
  have hθ_sq_le : θ ^ 2 ≤ (33 / 16 : ℝ) ^ 2 := sq_le_sq' (by linarith only [hθ_gt2]) hθ_ub
  norm_num at hθ_sq_le
  linarith only [hθ_sq, hθ_sq_le]

/-- Algebraic blowup of the unrescaled explicit OCO bound: when `G ≥ g₀ * T ^ c`, the explicit
4-term OCO bound in `ocoRegret_explicit_le` grows at least as `(g₀ ^ 2 * α₀ / (2 * (1 - c))) *
T ^ (1 + c)`, and its ratio to `T` diverges to `+∞` as `T → ∞`. -/
theorem erratum_theorem1_oco_bound_superlinear_of_unrescaled
    {d α₀ γ₀ c κ g₀ : ℝ} (hd : 0 < d) (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ) (hg₀ : 0 < g₀) :
    (∀ {T : ℕ} {P_x G : ℝ}, 1 ≤ T → 0 ≤ P_x → g₀ * (T : ℝ) ^ c ≤ G →
      (g₀ ^ 2 * α₀ / (2 * (1 - c))) * (T : ℝ) ^ (1 + c) ≤
        4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
          G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
          γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
          2 / γ₀ * (T : ℝ) ^ c *
            Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2)) ∧
    (∀ (G P_x : ℕ → ℝ), (∀ T : ℕ, 1 ≤ T → 0 ≤ P_x T) →
      (∀ T : ℕ, 1 ≤ T → g₀ * (T : ℝ) ^ c ≤ G T) →
      Tendsto (fun T : ℕ ↦
        (4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x T / d) ^ (1 - κ) +
          (G T) ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x T / d) ^ κ +
          γ₀ * (G T * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
          2 / γ₀ * (T : ℝ) ^ c *
            Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x T / d)) : ℝ) + 2)) / (T : ℝ))
        atTop atTop) := by
  have hlb : ∀ {T : ℕ} {P_x G : ℝ}, 1 ≤ T → 0 ≤ P_x → g₀ * (T : ℝ) ^ c ≤ G →
      (g₀ ^ 2 * α₀ / (2 * (1 - c))) * (T : ℝ) ^ (1 + c) ≤
        4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
          G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
          γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
          2 / γ₀ * (T : ℝ) ^ c *
            Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
    intro T P_x G hT hPx hG
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hG_nn : 0 ≤ g₀ * (T : ℝ) ^ c := mul_nonneg hg₀.le (Real.rpow_nonneg hT_pos.le c)
    have hG_sq : (g₀ * (T : ℝ) ^ c) ^ 2 ≤ G ^ 2 := sq_le_sq' (by linarith) hG
    have h2c : ((T : ℝ) ^ c) ^ 2 = (T : ℝ) ^ (2 * c) := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ c) 2, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num; ring
    have h1c_add : (T : ℝ) ^ (2 * c) * (T : ℝ) ^ (1 - c) = (T : ℝ) ^ (1 + c) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hu : 1 ≤ (1 + P_x / d) ^ κ := Real.one_le_rpow (by linarith [div_nonneg hPx hd.le]) hκ0
    have hterm2 : (g₀ ^ 2 * α₀ / (2 * (1 - c))) * (T : ℝ) ^ (1 + c) ≤
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ := by
      calc
        (g₀ ^ 2 * α₀ / (2 * (1 - c))) * (T : ℝ) ^ (1 + c)
          = (g₀ * (T : ℝ) ^ c) ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * 1 := by
              rw [← h1c_add, mul_pow, h2c]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG_sq hα₀.le) (by linarith))
                (Real.rpow_nonneg hT_pos.le _)) hu zero_le_one (by positivity)
    have hrest := ocoExplicitBound_nonneg (d := d) (α₀ := α₀) (c := c) (κ := κ) (G := G)
      (P_x := P_x) (T := T) hγ₀
    have h1_nn : 0 ≤ 4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) := by positivity
    linarith
  refine ⟨@hlb, fun G P_x hPx hG ↦ ?_⟩
  have hbase := ((tendsto_rpow_atTop_local hc0).comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (div_pos (mul_pos (sq_pos_of_ne_zero hg₀.ne') hα₀) (by linarith : 0 < 2 * (1 - c)))
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrpow_div : (T : ℝ) ^ (1 + c) / (T : ℝ) = (T : ℝ) ^ c := by
    rw [Real.rpow_add hT_pos, Real.rpow_one, mul_div_cancel_left₀ _ hT_pos.ne']
  simpa only [Function.comp_apply, mul_div_assoc, hrpow_div] using
    div_le_div_of_nonneg_right (hlb hT (hPx T hT) (hG T hT)) hT_pos.le

/-- Even when optimizing `α` and `γ₀` per horizon `T`, if `c ≥ 1 / 2` and `G ≥ g₀ * T ^ c`, the
explicit 4-term OCO bound is at least `(2 * Real.sqrt 2 * d * g₀) * T ^ (c + 1 / 2) ≥
(2 * Real.sqrt 2 * d * g₀) * T`. -/
theorem erratum_theorem1_rescaled_oco_bound_fails_for_c_ge_half
    {d g₀ c κ : ℝ} (hd : 0 < d) (hg₀ : 0 < g₀) (hc_half : 1 / 2 ≤ c) (hc1 : c < 1)
    (hκ0 : 0 ≤ κ) (hκc : κ ≤ c) {T : ℕ} (hT : 1 ≤ T) {P_x α γ₀ G : ℝ}
    (hPx : 0 ≤ P_x) (hα : 0 < α) (hγ₀ : 0 < γ₀) (hG : g₀ * (T : ℝ) ^ c ≤ G) :
    (2 * Real.sqrt 2 * d * g₀) * (T : ℝ) ^ (c + 1 / 2) ≤
      4 * d ^ 2 / α * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) ∧
    (2 * Real.sqrt 2 * d * g₀) * (T : ℝ) ≤
      4 * d ^ 2 / α * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hu_ge1 : 1 ≤ 1 + P_x / d := by linarith [div_nonneg hPx hd.le]
  have hu1k : 1 ≤ (1 + P_x / d) ^ (1 - κ) :=
    Real.one_le_rpow hu_ge1 (sub_nonneg.mpr (hκc.trans hc1.le))
  have huk : 1 ≤ (1 + P_x / d) ^ κ := Real.one_le_rpow hu_ge1 hκ0
  have hG_nn : 0 ≤ g₀ * (T : ℝ) ^ c := mul_nonneg hg₀.le (Real.rpow_nonneg hT_pos.le c)
  have hG_sq : (g₀ * (T : ℝ) ^ c) ^ 2 ≤ G ^ 2 := sq_le_sq' (by linarith) hG
  have h2c : ((T : ℝ) ^ c) ^ 2 = (T : ℝ) ^ (2 * c) := by
    rw [← Real.rpow_natCast ((T : ℝ) ^ c) 2, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num; ring
  have h1c_add : (T : ℝ) ^ (2 * c) * (T : ℝ) ^ (1 - c) = (T : ℝ) ^ (1 + c) := by
    rw [← Real.rpow_add hT_pos]; congr 1; ring
  let A : ℝ := 4 * d ^ 2 / α * (T : ℝ) ^ c
  let B : ℝ := g₀ ^ 2 * α / 2 * (T : ℝ) ^ (1 + c)
  have hA_le : A ≤ 4 * d ^ 2 / α * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) :=
    le_mul_of_one_le_right (by positivity) hu1k
  have hB_le : B ≤ G ^ 2 * α / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ := by
    have hB_eq : B = (g₀ * (T : ℝ) ^ c) ^ 2 * α / 2 * (T : ℝ) ^ (1 - c) := by
      dsimp [B]; rw [← h1c_add, mul_pow, h2c]; ring
    have hdiv_le :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG_sq hα.le)
        (by norm_num : (0 : ℝ) ≤ 2)).trans
        (div_le_div_of_nonneg_left (by positivity) (by linarith : 0 < 2 * (1 - c))
          (by linarith : 2 * (1 - c) ≤ 2))
    rw [hB_eq]
    exact (mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg hT_pos.le (1 - c))).trans
      (le_mul_of_one_le_right (by positivity) huk)
  have hAB_eq : 4 * A * B = ((2 * Real.sqrt 2 * d * g₀) * (T : ℝ) ^ (c + 1 / 2)) ^ 2 := by
    have hpow : ((T : ℝ) ^ (c + 1 / 2)) ^ 2 = (T : ℝ) ^ c * (T : ℝ) ^ (1 + c) := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ (c + 1 / 2)) 2, ← Real.rpow_mul hT_pos.le,
        ← Real.rpow_add hT_pos]; congr 1; norm_num; ring
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc
      4 * A * B = 8 * d ^ 2 * g₀ ^ 2 * ((T : ℝ) ^ c * (T : ℝ) ^ (1 + c)) := by
        dsimp [A, B]; field_simp [hα.ne']; ring
      _ = ((2 * Real.sqrt 2 * d * g₀) * (T : ℝ) ^ (c + 1 / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hpow, hsq2]; ring
  have hamgm := le_of_sq_le_sq
    (by nlinarith [sq_nonneg (A - B), hAB_eq] :
      ((2 * Real.sqrt 2 * d * g₀) * (T : ℝ) ^ (c + 1 / 2)) ^ 2 ≤ (A + B) ^ 2)
    (add_nonneg (by positivity) (by positivity))
  have hrest := ocoExplicitBound_nonneg (d := d) (α₀ := α) (c := c) (κ := κ) (G := G)
    (P_x := P_x) (T := T) hγ₀
  have h1 : (2 * Real.sqrt 2 * d * g₀) * (T : ℝ) ^ (c + 1 / 2) ≤
      4 * d ^ 2 / α * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
    linarith [hamgm, hA_le, hB_le, hrest]
  have hpow_ge : (T : ℝ) ≤ (T : ℝ) ^ (c + 1 / 2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith : (1 : ℝ) ≤ c + 1 / 2)
  exact ⟨h1, (mul_le_mul_of_nonneg_left hpow_ge (by positivity)).trans h1⟩

/-! ### 2. Exponent Repair and Rescaled Sublinear Regret Recovery -/

/-- At zero feature dimension `ι = 0`, the kernel-regression exponent `1 - 2 * c / (4 + ι)`
reduces algebraically to `1 - c / 2`. -/
theorem theorem1_reduces_to_literal_at_dim_zero (c : ℝ) :
    1 - 2 * c / (4 + (0 : ℝ)) = 1 - c / 2 := by
  ring

/-- Counterexample demonstrating that for any positive feature dimension `ι > 0` and `c > 0`,
`1 - c / 2 < 1 - 2 * c / (4 + ι)` and `T ^ (1 - 2 * c / (4 + ι)) / T ^ (1 - c / 2) → +∞` as
`T → ∞`, refuting `\mathcal{O}(T^{1 - c / 2})` in literal Theorem 1 (`OCO.tex:328`). -/
theorem erratum_theorem1_exponent_counterexample {ι c : ℝ} (hι : 0 < ι) (hc : 0 < c) :
    1 - c / 2 < 1 - 2 * c / (4 + ι) ∧
      Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - 2 * c / (4 + ι)) / (T : ℝ) ^ (1 - c / 2))
        atTop atTop ∧
      ∀ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀, C * (T : ℝ) ^ (1 - c / 2) < (T : ℝ) ^ (1 - 2 * c / (4 + ι)) := by
  have hδ : 0 < (1 - 2 * c / (4 + ι)) - (1 - c / 2) := by
    rw [show (1 - 2 * c / (4 + ι)) - (1 - c / 2) = c * ι / (2 * (4 + ι)) by
      field_simp [(by linarith : 4 + ι ≠ 0)]; ring]
    exact div_pos (mul_pos hc hι) (by linarith)
  have htend : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - 2 * c / (4 + ι)) / (T : ℝ) ^ (1 - c / 2))
      atTop atTop := by
    refine ((tendsto_rpow_atTop_local hδ).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact Real.rpow_sub (Nat.cast_pos.mpr hT) _ _
  refine ⟨sub_pos.mp hδ, htend, fun C ↦ ?_⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (C + 1))
  refine ⟨max 1 T₁, fun T hT ↦ ?_⟩
  have hden := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (le_trans (le_max_left _ _) hT)) (1 - c / 2)
  have hmul := (le_div_iff₀ hden).mp (hT₁ T (le_trans (le_max_right _ _) hT))
  rw [add_mul, one_mul] at hmul
  linarith

/-- Under `0 < c_θ < c`, `c + c_θ < 1`, and sublinear path-length conditions
`(1 + P_x T) ^ (1 - κ) / T ^ (1 - c - c_θ) → 0` and `(1 + P_x T) ^ κ / T ^ (c - c_θ) → 0`,
the time-averaged rescaled dynamic regret bound converges to `0` as `T → ∞`. -/
theorem theorem1_rescaled_sublinear_of_sublinear_pathLength
    {C c κ c_θ ι : ℝ} {P_x : ℕ → ℝ} (hc0 : 0 < c) (hι : 0 ≤ ι) (hcθ0 : 0 < c_θ)
    (h1 : Tendsto (fun T : ℕ ↦ (1 + P_x T) ^ (1 - κ) / (T : ℝ) ^ (1 - c - c_θ)) atTop (𝓝 0))
    (h2 : Tendsto (fun T : ℕ ↦ (1 + P_x T) ^ κ / (T : ℝ) ^ (c - c_θ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦
      C * ((T : ℝ) ^ (c + c_θ) * (1 + P_x T) ^ (1 - κ) +
        (T : ℝ) ^ (1 - c + c_θ) * (1 + P_x T) ^ κ +
        (T : ℝ) ^ (1 - 2 * c / (4 + ι)) + (T : ℝ) ^ (1 - c_θ) +
        (T : ℝ) ^ (1 - 2 * c)) / (T : ℝ)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (c + c_θ) * (1 + P_x T) ^ (1 - κ) / (T : ℝ))
      atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hpow : (T : ℝ) ^ (c + c_θ) / (T : ℝ) = ((T : ℝ) ^ (1 - c - c_θ))⁻¹ := by
      calc
        (T : ℝ) ^ (c + c_θ) / (T : ℝ) = (T : ℝ) ^ (c + c_θ) / (T : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (T : ℝ) ^ (-(1 - c - c_θ)) := by rw [← Real.rpow_sub hT_pos]; congr 1; ring
        _ = ((T : ℝ) ^ (1 - c - c_θ))⁻¹ := Real.rpow_neg hT_pos.le (1 - c - c_θ)
    rw [div_eq_mul_inv, mul_comm ((1 + P_x T) ^ (1 - κ)), ← hpow]; ring
  have ht2 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - c + c_θ) * (1 + P_x T) ^ κ / (T : ℝ))
      atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hpow : (T : ℝ) ^ (1 - c + c_θ) / (T : ℝ) = ((T : ℝ) ^ (c - c_θ))⁻¹ := by
      calc
        (T : ℝ) ^ (1 - c + c_θ) / (T : ℝ) = (T : ℝ) ^ (1 - c + c_θ) / (T : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (T : ℝ) ^ (-(c - c_θ)) := by rw [← Real.rpow_sub hT_pos]; congr 1; ring
        _ = ((T : ℝ) ^ (c - c_θ))⁻¹ := Real.rpow_neg hT_pos.le (c - c_θ)
    rw [div_eq_mul_inv, mul_comm ((1 + P_x T) ^ κ), ← hpow]; ring
  have hsum : Tendsto (fun T : ℕ ↦
      ((T : ℝ) ^ (c + c_θ) * (1 + P_x T) ^ (1 - κ) / (T : ℝ) +
        (T : ℝ) ^ (1 - c + c_θ) * (1 + P_x T) ^ κ / (T : ℝ) +
        (T : ℝ) ^ (1 - 2 * c / (4 + ι)) / (T : ℝ) +
        (T : ℝ) ^ (1 - c_θ) / (T : ℝ) +
        (T : ℝ) ^ (1 - 2 * c) / (T : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using (((ht1.add ht2).add (tendsto_rpow_one_sub_div_nat
      (by positivity : 0 < 2 * c / (4 + ι)))).add (tendsto_rpow_one_sub_div_nat hcθ0)).add
      (tendsto_rpow_one_sub_div_nat (by linarith : 0 < 2 * c))
  refine (mul_zero C ▸ hsum.const_mul C).congr' ?_
  filter_upwards with T; ring

/-- Specialization of `theorem1_rescaled_sublinear_of_sublinear_pathLength` to a stationary
comparator (`P_x = fun _ ↦ 0`), proving sublinear regret whenever `0 < c_θ < c` and
`c + c_θ < 1`. -/
theorem theorem1_rescaled_sublinear_of_const_comparator
    {C c κ c_θ ι : ℝ} (hc0 : 0 < c) (hι : 0 ≤ ι) (hcθ0 : 0 < c_θ)
    (hcθ_lt_c : c_θ < c) (hc_add : c + c_θ < 1) :
    Tendsto (fun T : ℕ ↦
      C * ((T : ℝ) ^ (c + c_θ) * (1 + (0 : ℝ)) ^ (1 - κ) +
        (T : ℝ) ^ (1 - c + c_θ) * (1 + (0 : ℝ)) ^ κ +
        (T : ℝ) ^ (1 - 2 * c / (4 + ι)) + (T : ℝ) ^ (1 - c_θ) +
        (T : ℝ) ^ (1 - 2 * c)) / (T : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ (1 + (0 : ℝ)) ^ (1 - κ) / (T : ℝ) ^ (1 - c - c_θ))
      atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop_local (by linarith : 0 < 1 - c - c_θ)).comp
      tendsto_natCast_atTop_atTop).congr' (by
        filter_upwards [eventually_ge_atTop 1] with T _
        dsimp only [Function.comp_def]
        rw [add_zero, Real.one_rpow, one_div, Real.rpow_neg (Nat.cast_nonneg T)])
  have h2 : Tendsto (fun T : ℕ ↦ (1 + (0 : ℝ)) ^ κ / (T : ℝ) ^ (c - c_θ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop_local (sub_pos.mpr hcθ_lt_c)).comp
      tendsto_natCast_atTop_atTop).congr' (by
        filter_upwards [eventually_ge_atTop 1] with T _
        dsimp only [Function.comp_def]
        rw [add_zero, Real.one_rpow, one_div, Real.rpow_neg (Nat.cast_nonneg T)])
  exact theorem1_rescaled_sublinear_of_sublinear_pathLength hc0 hι hcθ0 h1 h2

end Papers.arxiv_2507_02636

end
