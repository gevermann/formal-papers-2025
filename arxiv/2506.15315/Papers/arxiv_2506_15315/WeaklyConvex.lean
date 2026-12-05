module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Papers.arxiv_2506_15315.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv

/-!
# Proximal Operators of Sorted Weakly Convex Penalties

Formalization of Section III (weakly convex sorted penalty kernels and existence/uniqueness of
proximal operators) of arXiv:2506.15315v1: the weak convexity hypothesis for sorted penalty
kernels, strict convexity and coercivity of the isotonic proximal objective for small stepsizes
(`0 < η < 1 / μ`), uniqueness of the proximal point, and full equality between the proximal
mapping and the constrained isotonic minimizer set on `nonnegAntitoneCone p`.

## Main declarations

* `Papers.arxiv_2506_15315.IsWeaklyConvexPenalty`,
  `Papers.arxiv_2506_15315.IsWeaklyConvexPenalty.isWeaklyConvexOn`,
  `Papers.arxiv_2506_15315.IsWeaklyConvexPenalty.convexOn_of_le`
* `Papers.arxiv_2506_15315.strictConvexOn_unsortedProxObj`,
  `Papers.arxiv_2506_15315.strictConvexOn_unsortedProxObj_cone`,
  `Papers.arxiv_2506_15315.existsUnique_isMinOn_unsortedProxObj`,
  `Papers.arxiv_2506_15315.existsUnique_mem_proxMapReal_of_weaklyConvex`,
  `Papers.arxiv_2506_15315.subsingleton_proxMapReal_of_weaklyConvex`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_argmin_cone_of_weaklyConvex`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`, Section III):

* `\label{assumption:scalar_penalty_weak}`: `Papers.arxiv_2506_15315.IsWeaklyConvexPenalty`,
  `Papers.arxiv_2506_15315.IsWeaklyConvexPenalty.isWeaklyConvexOn`,
  `Papers.arxiv_2506_15315.IsWeaklyConvexPenalty.convexOn_of_le`.
* `\label{proposition:weak_convex_exist_unique_prox}`:
  `Papers.arxiv_2506_15315.strictConvexOn_unsortedProxObj`,
  `Papers.arxiv_2506_15315.strictConvexOn_unsortedProxObj_cone`,
  `Papers.arxiv_2506_15315.existsUnique_isMinOn_unsortedProxObj`,
  `Papers.arxiv_2506_15315.existsUnique_mem_proxMapReal_of_weaklyConvex`,
  `Papers.arxiv_2506_15315.subsingleton_proxMapReal_of_weaklyConvex`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedPenalty_eq_argmin_cone_of_weaklyConvex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

/-! ### 1. Weakly convex sorted penalties -/

section WeakConvexity

/-- Weak convexity hypothesis for a sorted penalty kernel `ψ` with weights `lam : Fin p → ℝ`
and modulus `μ > 0`: each scalar slice `z ↦ ψ z (lam i)` is `μ`-weakly convex on `[0, ∞)`. -/
def IsWeaklyConvexPenalty {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ i : Fin p, ConvexOn ℝ (Set.Ici 0) (fun z ↦ ψ z (lam i) + (μ / 2) * z ^ 2)

theorem isWeaklyConvexPenalty_def {p : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin p → ℝ) (μ : ℝ) :
    IsWeaklyConvexPenalty ψ lam μ ↔
      0 < μ ∧ ∀ i : Fin p, ConvexOn ℝ (Set.Ici 0) (fun z ↦ ψ z (lam i) + (μ / 2) * z ^ 2) :=
  Iff.rfl

@[simp, grind =]
theorem isWeaklyConvexPenalty_iff {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ : ℝ} :
    IsWeaklyConvexPenalty ψ lam μ ↔
      0 < μ ∧ ∀ i : Fin p, ConvexOn ℝ (Set.Ici 0) (fun z ↦ ψ z (lam i) + (μ / 2) * z ^ 2) :=
  Iff.rfl

/-- A weakly convex sorted penalty has strictly positive weak convexity modulus `μ > 0`. -/
theorem IsWeaklyConvexPenalty.pos {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ : ℝ}
    (h : IsWeaklyConvexPenalty ψ lam μ) : 0 < μ :=
  h.1

/-- Each coordinate slice of a weakly convex penalty satisfies the quadratic-shift convexity
condition on `[0, ∞)`. -/
theorem IsWeaklyConvexPenalty.convexOn {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ : ℝ}
    (h : IsWeaklyConvexPenalty ψ lam μ) (i : Fin p) :
    ConvexOn ℝ (Set.Ici 0) (fun z ↦ ψ z (lam i) + (μ / 2) * z ^ 2) :=
  h.2 i

/-- Every coordinate slice `z ↦ ψ z (lam i)` of a `μ`-weakly convex penalty satisfies
`NonsmoothOptimization.IsWeaklyConvexOn μ (Set.Ici 0)`. -/
theorem IsWeaklyConvexPenalty.isWeaklyConvexOn {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ}
    {μ : ℝ} (h : IsWeaklyConvexPenalty ψ lam μ) (i : Fin p) :
    NonsmoothOptimization.IsWeaklyConvexOn μ (Set.Ici 0) (fun z ↦ ψ z (lam i)) := by
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  convert h.2 i using 2 with z
  simp [Real.norm_eq_abs, sq_abs]

/-- Monotonicity of weak convexity in the quadratic shift parameter: for any `α ≥ μ`,
`z ↦ ψ z (lam i) + (α / 2) * z ^ 2` is convex on `[0, ∞)`. -/
theorem IsWeaklyConvexPenalty.convexOn_of_le {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ : ℝ}
    (h : IsWeaklyConvexPenalty ψ lam μ) {α : ℝ} (hα : μ ≤ α) (i : Fin p) :
    ConvexOn ℝ (Set.Ici 0) (fun z ↦ ψ z (lam i) + (α / 2) * z ^ 2) := by
  have hmono := (h.isWeaklyConvexOn i).mono hα
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff] at hmono
  convert hmono using 2 with z
  simp [Real.norm_eq_abs, sq_abs]

end WeakConvexity

/-! ### 2. Strict convexity and singleton proximal mapping -/

section StrictConvexityAndProx

private lemma quad_convex_combo (u v : ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
  calc (a * u + b * v) ^ 2
      = (a * u + b * v) ^ 2 := rfl
    _ = (a + b) * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by ring
    _ = 1 * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by rw [hab]
    _ = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by ring

private lemma one_div_two_eta_sub_pos {μ η : ℝ} (hμ0 : 0 < μ) (hη0 : 0 < η) (hημ : η < 1 / μ) :
    0 < 1 / (2 * η) - μ / 2 := by
  have hημ' : η * μ < 1 := (lt_div_iff₀ hμ0).mp hημ
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma scalar_strong_convex_combo {f : ℝ → ℝ} {μ η : ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) (fun z ↦ f z + (μ / 2) * z ^ 2))
    (hμ0 : 0 < μ) (hη0 : 0 < η) (hημ : η < 1 / μ) (y₀ : ℝ)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a * z₁ + b * z₂) + (1 / (2 * η)) * (a * z₁ + b * z₂ - y₀) ^ 2 ≤
      a * (f z₁ + (1 / (2 * η)) * (z₁ - y₀) ^ 2) +
        b * (f z₂ + (1 / (2 * η)) * (z₂ - y₀) ^ 2) -
        (1 / (2 * η) - μ / 2) * a * b * (z₁ - z₂) ^ 2 := by
  have hc := one_div_two_eta_sub_pos hμ0 hη0 hημ
  have hconv := hf.2 hz₁ hz₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  have hsq : (a * z₁ + b * z₂) ^ 2 =
      a * z₁ ^ 2 + b * z₂ ^ 2 - a * b * (z₁ - z₂) ^ 2 := quad_convex_combo z₁ z₂ hab
  have hlin : a * z₁ + b * z₂ - y₀ = a * (z₁ - y₀) + b * (z₂ - y₀) := by
    calc a * z₁ + b * z₂ - y₀ = a * z₁ + b * z₂ - (a + b) * y₀ := by rw [hab, one_mul]
      _ = a * (z₁ - y₀) + b * (z₂ - y₀) := by ring
  have hquad : (a * z₁ + b * z₂ - y₀) ^ 2 =
      a * (z₁ - y₀) ^ 2 + b * (z₂ - y₀) ^ 2 - a * b * (z₁ - z₂) ^ 2 := by
    rw [hlin, quad_convex_combo (z₁ - y₀) (z₂ - y₀) hab]
    ring
  rw [hsq] at hconv
  rw [hquad]
  linarith [hc]

private lemma scalar_weak_lower_bound {f : ℝ → ℝ} {μ η : ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hf : ConvexOn ℝ (Set.Ici 0) (fun z ↦ f z + (μ / 2) * z ^ 2))
    (hμ0 : 0 < μ) (hη0 : 0 < η) (hημ : η < 1 / μ) (y₀ : ℝ) :
    ∃ C : ℝ, ∀ z ≥ 0,
      ((1 / (2 * η) - μ / 2) / 2) * z ^ 2 - C ≤ f z + (1 / (2 * η)) * (z - y₀) ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ f z + (μ / 2) * z ^ 2
  let c : ℝ := 1 / (2 * η) - μ / 2
  have hc : 0 < c := one_div_two_eta_sub_pos hμ0 hη0 hημ
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hcont.add (continuousOn_const.mul (continuousOn_id.pow 2))
  obtain ⟨z₀, _, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (hg_cont.mono Icc_subset_Ici_self)
  have hg_lin : ∀ z ≥ 0, g z₀ - |g 1 - g 0| * z ≤ g z := by
    intro z hz
    rcases le_or_gt z 1 with hz1 | hz1
    · have hm : g z₀ ≤ g z := hz₀_min ⟨hz, hz1⟩
      have hmul : 0 ≤ |g 1 - g 0| * z := mul_nonneg (abs_nonneg _) hz
      linarith
    · have hzpos : 0 < z := lt_trans zero_lt_one hz1
      have ha : 0 ≤ 1 / z := by positivity
      have hb : 0 ≤ 1 - 1 / z := sub_nonneg.mpr ((div_le_one hzpos).mpr hz1.le)
      have hab : 1 / z + (1 - 1 / z) = 1 := by ring
      have hconv := hf.2 hz le_rfl ha hb hab
      simp only [smul_eq_mul] at hconv
      have hcomb : (1 / z) * z + (1 - 1 / z) * 0 = 1 := by
        rw [mul_zero, add_zero, one_div_mul_cancel hzpos.ne']
      rw [hcomb] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hzpos.le
      have h1 : z * g 1 ≤ g z + (z - 1) * g 0 := by
        calc z * g 1 ≤ z * ((1 / z) * g z + (1 - 1 / z) * g 0) := hmul
          _ = g z + (z - 1) * g 0 := by
            have hne : z ≠ 0 := hzpos.ne'
            field_simp [hne]
      have hle : g 0 + (g 1 - g 0) * z ≤ g z := by linarith
      have hg0 : g z₀ ≤ g 0 := hz₀_min (left_mem_Icc.mpr zero_le_one)
      have habs : -(g 1 - g 0) ≤ |g 1 - g 0| := neg_le_abs _
      nlinarith
  let A : ℝ := |g 1 - g 0| + |y₀| / η
  refine ⟨A ^ 2 / (2 * c) - g z₀ - (1 / (2 * η)) * y₀ ^ 2, fun z hz ↦ ?_⟩
  have hcomp : -(A ^ 2 / (2 * c)) ≤ (c / 2) * z ^ 2 - A * z := by
    have hsq : 0 ≤ (c * z - A) ^ 2 := sq_nonneg _
    have hid : (c / 2) * z ^ 2 - A * z + A ^ 2 / (2 * c) = (c * z - A) ^ 2 / (2 * c) := by
      field_simp [hc.ne']; ring
    linarith [div_nonneg hsq (by linarith : 0 ≤ 2 * c)]
  have hlin_y : -(|y₀| / η) * z ≤ -(y₀ / η) * z := by
    have h1 : -|y₀| ≤ -y₀ := neg_le_neg (le_abs_self y₀)
    have h2 : -|y₀| / η ≤ -y₀ / η := div_le_div_of_nonneg_right h1 hη0.le
    rw [neg_div, neg_div] at h2
    exact mul_le_mul_of_nonneg_right h2 hz
  have hgl := hg_lin z hz
  have hexp : f z + (1 / (2 * η)) * (z - y₀) ^ 2 =
      g z + c * z ^ 2 - (y₀ / η) * z + (1 / (2 * η)) * y₀ ^ 2 := by
    dsimp only [g, c]; field_simp [hη0.ne']; ring
  rw [hexp]
  have hA : -A * z ≤ -(|g 1 - g 0| * z) - (y₀ / η) * z := by
    dsimp only [A]; nlinarith [hlin_y]
  change c / 2 * z ^ 2 - (A ^ 2 / (2 * c) - g z₀ - 1 / (2 * η) * y₀ ^ 2) ≤ _
  linarith

private lemma existsUnique_isMinOn_strictConvex_coercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {s : Set E} (hs_closed : IsClosed s) (hs_ne : s.Nonempty)
    {f : E → ℝ} (hf_cont : ContinuousOn f s) (hf_strict : StrictConvexOn ℝ s f)
    {c C : ℝ} (hc : 0 < c) (hf_coerc : ∀ x ∈ s, c * ‖x‖ ^ 2 - C ≤ f x) :
    ∃! x, x ∈ s ∧ IsMinOn f s x := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let R : ℝ := max ‖x₀‖ (Real.sqrt (max 0 ((f x₀ + C + 1) / c))) + 1
  have hx₀_ball : x₀ ∈ s ∩ Metric.closedBall 0 R := by
    refine ⟨hx₀, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    linarith [le_max_left ‖x₀‖ (Real.sqrt (max 0 ((f x₀ + C + 1) / c)))]
  have hcomp : IsCompact (s ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).of_isClosed_subset (hs_closed.inter Metric.isClosed_closedBall)
      Set.inter_subset_right
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    hcomp.exists_isMinOn ⟨x₀, hx₀_ball⟩ (hf_cont.mono Set.inter_subset_left)
  have hxstar_s : xstar ∈ s := hxstar_mem.1
  have hxstar_isMin : IsMinOn f s xstar := by
    intro z hz
    by_cases hz_ball : z ∈ Metric.closedBall 0 R
    · exact hxstar_min ⟨hz, hz_ball⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_ball
      have hR_ge : Real.sqrt (max 0 ((f x₀ + C + 1) / c)) < ‖z‖ := by
        linarith [le_max_right ‖x₀‖ (Real.sqrt (max 0 ((f x₀ + C + 1) / c)))]
      have hsq : max 0 ((f x₀ + C + 1) / c) < ‖z‖ ^ 2 := by
        have h1 : Real.sqrt (max 0 ((f x₀ + C + 1) / c)) ^ 2 < ‖z‖ ^ 2 :=
          pow_lt_pow_left₀ hR_ge (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (le_max_left _ _)] at h1
      have hdiv : (f x₀ + C + 1) / c < ‖z‖ ^ 2 := lt_of_le_of_lt (le_max_right _ _) hsq
      have hmul : f x₀ + C + 1 < c * ‖z‖ ^ 2 := by
        simpa only [mul_comm] using (div_lt_iff₀ hc).mp hdiv
      have hfx : f xstar ≤ f x₀ := hxstar_min hx₀_ball
      change f xstar ≤ f z
      linarith [hf_coerc z hz]
  refine ⟨xstar, ⟨hxstar_s, hxstar_isMin⟩, ?_⟩
  rintro y ⟨hy_s, hy_isMin⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar ∈ s :=
    hf_strict.1 hy_s hxstar_s (by norm_num) (by norm_num) (by norm_num)
  have hlt := hf_strict.2 hy_s hxstar_s hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle1 : f xstar ≤ f ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar) := hxstar_isMin hmid
  have hle2 : f y ≤ f xstar := hy_isMin hxstar_s
  have hle3 : f xstar ≤ f y := hxstar_isMin hy_s
  linarith

/-- Under `IsWeaklyConvexPenalty ψ lam μ` and `0 < η < 1 / μ`, the unsorted proximal objective
`unsortedProxObj ψ lam η y` is strictly convex on the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`. -/
theorem strictConvexOn_unsortedProxObj {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) :
    StrictConvexOn ℝ {x : EuclideanSpace ℝ (Fin p) | ∀ i, 0 ≤ x i}
      (unsortedProxObj ψ lam η y) := by
  have hc := one_div_two_eta_sub_pos hwc.pos hη0 hημ
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin p) | ∀ i, 0 ≤ x i} := by
    intro x hx z hz a b ha hb _ i
    simp only [Set.mem_ofPred_eq] at hx hz
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hz i))
  refine ⟨hconv, fun x hx z hz hxz a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hz
  have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin p),
      ‖y - w‖ ^ 2 = ∑ i : Fin p, (w i - y i) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [sub_sq_comm]
  have hobj_eq : ∀ w : EuclideanSpace ℝ (Fin p),
      unsortedProxObj ψ lam η y w =
        ∑ i : Fin p, (ψ (w i) (lam i) + (1 / (2 * η)) * (w i - y i) ^ 2) := fun w ↦ by
    rw [unsortedProxObj_def, hnorm_eq, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hobj_eq, hobj_eq, hobj_eq]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin p, x i ≠ z i := by
    by_contra h
    push Not at h
    exact hxz (by ext i; exact h i)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hle := scalar_strong_convex_combo (hwc.convexOn i) hwc.pos hη0 hημ (y i)
      (hx i) (hz i) ha.le hb.le hab
    have hnn : 0 ≤ (1 / (2 * η) - μ / 2) * a * b * (x i - z i) ^ 2 := by positivity
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  · have hle := scalar_strong_convex_combo (hwc.convexOn i₀) hwc.pos hη0 hημ (y i₀)
      (hx i₀) (hz i₀) ha.le hb.le hab
    have hpos : 0 < (1 / (2 * η) - μ / 2) * a * b * (x i₀ - z i₀) ^ 2 :=
      mul_pos (mul_pos (mul_pos hc ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith

/-- Under `IsWeaklyConvexPenalty ψ lam μ` and `0 < η < 1 / μ`, `unsortedProxObj ψ lam η y` is
strictly convex on `nonnegAntitoneCone p`. -/
theorem strictConvexOn_unsortedProxObj_cone {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) :
    StrictConvexOn ℝ (nonnegAntitoneCone p) (unsortedProxObj ψ lam η y) :=
  (strictConvexOn_unsortedProxObj hwc hη0 hημ y).subset
    (fun _ hx ↦ (mem_nonnegAntitoneCone_iff.mp hx).2) (convex_nonnegAntitoneCone p)

/-- Under `IsWeaklyConvexPenalty ψ lam μ`, `0 < η < 1 / μ`, and continuity on `[0, ∞)`,
`unsortedProxObj ψ lam η y` attains a unique minimum on `nonnegAntitoneCone p` for any `y`. -/
theorem existsUnique_isMinOn_unsortedProxObj {p : ℕ} {ψ : ℝ → ℝ → ℝ} {lam : Fin p → ℝ} {μ η : ℝ}
    (hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0))
    (hwc : IsWeaklyConvexPenalty ψ lam μ) (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) :
    ∃! x, x ∈ nonnegAntitoneCone p ∧
      IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) x := by
  have hc : 0 < (1 / (2 * η) - μ / 2) / 2 :=
    half_pos (one_div_two_eta_sub_pos hwc.pos hη0 hημ)
  have hbound : ∀ i : Fin p, ∃ C : ℝ, ∀ z ≥ 0,
      ((1 / (2 * η) - μ / 2) / 2) * z ^ 2 - C ≤
        ψ z (lam i) + (1 / (2 * η)) * (z - y i) ^ 2 :=
    fun i ↦ scalar_weak_lower_bound (hcont i) (hwc.convexOn i) hwc.pos hη0 hημ (y i)
  choose Ci hCi using hbound
  have hcoerc : ∀ x ∈ nonnegAntitoneCone p,
      ((1 / (2 * η) - μ / 2) / 2) * ‖x‖ ^ 2 - (∑ i : Fin p, Ci i) ≤
        unsortedProxObj ψ lam η y x := by
    intro x hx
    rw [mem_nonnegAntitoneCone_iff] at hx
    have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin p, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm_yx : ‖y - x‖ ^ 2 = ∑ i : Fin p, (x i - y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [sub_sq_comm]
    rw [unsortedProxObj_def, hnorm_x, hnorm_yx, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hCi i (x i) (hx.2 i)
  have hf_cont : ContinuousOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) := by
    have hsum_cont :
        ContinuousOn (fun x : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin p, ψ (x i) (lam i))
          (nonnegAntitoneCone p) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (hcont i).comp (PiLp.continuous_apply 2 _ i).continuousOn
          (fun _ hx ↦ (mem_nonnegAntitoneCone_iff.mp hx).2 i)
    have hq_cont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin p) ↦ (1 / (2 * η)) * ‖y - x‖ ^ 2)
        (nonnegAntitoneCone p) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn
    have heq : unsortedProxObj ψ lam η y =
        (fun x : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin p, ψ (x i) (lam i)) +
          (fun x : EuclideanSpace ℝ (Fin p) ↦ (1 / (2 * η)) * ‖y - x‖ ^ 2) :=
      funext fun x ↦ unsortedProxObj_def ψ lam η y x
    rw [heq]
    exact hsum_cont.add hq_cont
  exact existsUnique_isMinOn_strictConvex_coercive (isClosed_nonnegAntitoneCone p)
    ⟨0, zero_mem_nonnegAntitoneCone p⟩ hf_cont
    (strictConvexOn_unsortedProxObj_cone hwc hη0 hημ y) hc hcoerc

private lemma monotoneOn_psi_diff {ψ : ℝ → ℝ → ℝ} (hψ : IsSortedPenaltyKernel ψ)
    {l₁ l₂ : ℝ} (hl₂ : 0 ≤ l₂) (hle : l₂ ≤ l₁) :
    MonotoneOn (fun z ↦ ψ z l₁ - ψ z l₂) (Set.Ici 0) := by
  rcases hle.eq_or_lt with rfl | hlt
  · intro a _ b _ _
    simp
  · rcases hl₂.eq_or_lt with rfl | hl₂_pos
    · have hl₁_pos : 0 < l₁ := hlt
      intro a ha b hb hab
      change ψ a l₁ - ψ a 0 ≤ ψ b l₁ - ψ b 0
      rw [hψ.zero_right a ha, hψ.zero_right b hb, sub_zero, sub_zero]
      exact hψ.monotoneOn l₁ hl₁_pos ha hb hab
    · have hl₁_pos : 0 < l₁ := hl₂_pos.trans hlt
      have hcont : ContinuousOn (fun z ↦ ψ z l₁ - ψ z l₂) (Set.Ici 0) :=
        (hψ.continuousOn l₁ hl₁_pos).sub (hψ.continuousOn l₂ hl₂_pos)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
      · rw [interior_Ici]
        exact ((hψ.contDiffOn_Ioi l₁ hl₁_pos).sub
          (hψ.contDiffOn_Ioi l₂ hl₂_pos)).differentiableOn one_ne_zero
      · rw [interior_Ici]
        intro z (hz : 0 < z)
        have h1 : DifferentiableAt ℝ (fun t ↦ ψ t l₁) z :=
          ((hψ.contDiffOn_Ioi l₁ hl₁_pos).differentiableOn one_ne_zero).differentiableAt
            (Ioi_mem_nhds hz)
        have h2 : DifferentiableAt ℝ (fun t ↦ ψ t l₂) z :=
          ((hψ.contDiffOn_Ioi l₂ hl₂_pos).differentiableOn one_ne_zero).differentiableAt
            (Ioi_mem_nhds hz)
        change 0 ≤ deriv ((fun t ↦ ψ t l₁) - (fun t ↦ ψ t l₂)) z
        rw [deriv_sub h1 h2, sub_nonneg]
        exact hψ.deriv_mono_lam z hz hl₂_pos hl₁_pos hlt.le

private lemma antitone_midpoint_pair {p : ℕ} {u : Fin p → ℝ} (hu : Antitone u)
    {k₁ k₂ : Fin p} (hk : k₁.val + 1 = k₂.val) :
    Antitone (fun t ↦ if t = k₁ ∨ t = k₂ then (u k₁ + u k₂) / 2 else u t) := by
  let mid : ℝ := (u k₁ + u k₂) / 2
  have hmid_le : mid ≤ u k₁ := by
    have hle := hu (Fin.le_def.mpr (by omega : k₁.val ≤ k₂.val))
    dsimp only [mid]; linarith
  have hle_mid : u k₂ ≤ mid := by
    have hle := hu (Fin.le_def.mpr (by omega : k₁.val ≤ k₂.val))
    dsimp only [mid]; linarith
  intro a b hab
  by_cases ha : a = k₁ ∨ a = k₂ <;> by_cases hb : b = k₁ ∨ b = k₂
  · simp only [ha, hb, ↓reduceIte, le_rfl]
  · simp only [ha, hb, ↓reduceIte]
    have hkb : k₂ < b := by
      rw [Fin.lt_def]
      have hne1 : b.val ≠ k₁.val := fun h ↦ hb (Or.inl (Fin.ext h))
      have hne2 : b.val ≠ k₂.val := fun h ↦ hb (Or.inr (Fin.ext h))
      rcases ha with ha1 | ha2
      · have h1 : k₁.val ≤ b.val := ha1 ▸ hab
        omega
      · have h1 : k₂.val ≤ b.val := ha2 ▸ hab
        omega
    exact (hu hkb.le).trans hle_mid
  · simp only [ha, hb, ↓reduceIte]
    have hak : a < k₁ := by
      rw [Fin.lt_def]
      have hne1 : a.val ≠ k₁.val := fun h ↦ ha (Or.inl (Fin.ext h))
      have hne2 : a.val ≠ k₂.val := fun h ↦ ha (Or.inr (Fin.ext h))
      rcases hb with hb1 | hb2
      · have h1 : a.val ≤ k₁.val := hb1 ▸ hab
        omega
      · have h1 : a.val ≤ k₂.val := hb2 ▸ hab
        omega
    exact hmid_le.trans (hu hak.le)
  · simp only [ha, hb, ↓reduceIte]
    exact hu hab

private lemma isMinOn_unsortedProxObj_const_on_level {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ) {y xstar : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) (hxstar : xstar ∈ nonnegAntitoneCone p)
    (hmin : IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) xstar) :
    ∀ i j : Fin p, y i = y j → xstar i = xstar j := by
  intro i j hyij
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hyij.symm (le_of_not_ge hij)).symm
  rw [mem_nonnegAntitoneCone_iff] at hy hxstar
  by_contra hne
  have hlt : xstar j < xstar i := lt_of_le_of_ne (hxstar.1 hij) (Ne.symm hne)
  have hex : ∃ m : ℕ, i.val ≤ m ∧ ∃ hm : m + 1 ≤ j.val,
      xstar ⟨m + 1, lt_of_le_of_lt hm j.isLt⟩ <
        xstar ⟨m, lt_of_le_of_lt (Nat.le_of_lt hm) j.isLt⟩ := by
    by_contra hall
    push Not at hall
    have heq_all : ∀ k : ℕ, i.val ≤ k → (hk : k ≤ j.val) →
        xstar ⟨k, lt_of_le_of_lt hk j.isLt⟩ = xstar i := by
      intro k hik hk
      induction k, hik using Nat.le_induction with
      | base => rfl
      | succ k hik ih =>
        have hk_lt : k + 1 ≤ j.val := hk
        have hstep1 : xstar ⟨k, lt_of_le_of_lt (Nat.le_of_lt hk_lt) j.isLt⟩ ≤
            xstar ⟨k + 1, lt_of_le_of_lt hk_lt j.isLt⟩ := hall k hik hk_lt
        have hstep2 : xstar ⟨k + 1, lt_of_le_of_lt hk_lt j.isLt⟩ ≤
            xstar ⟨k, lt_of_le_of_lt (Nat.le_of_lt hk_lt) j.isLt⟩ :=
          hxstar.1 (Fin.le_def.mpr (Nat.le_succ k))
        rw [le_antisymm hstep2 hstep1]
        exact ih (Nat.le_of_lt hk_lt)
    exact hlt.ne (heq_all j.val hij le_rfl)
  obtain ⟨m, him, hm, hstep_lt⟩ := hex
  let k₁ : Fin p := ⟨m, lt_of_le_of_lt (Nat.le_of_lt hm) j.isLt⟩
  let k₂ : Fin p := ⟨m + 1, lt_of_le_of_lt hm j.isLt⟩
  have hk₁k₂ : k₁ < k₂ := Fin.lt_def.mpr (Nat.lt_succ_self m)
  have hy_k : y k₁ = y k₂ := by
    have h1 : y j ≤ y k₂ := hy.1 (Fin.le_def.mpr hm)
    have h2 : y k₂ ≤ y k₁ := hy.1 hk₁k₂.le
    have h3 : y k₁ ≤ y i := hy.1 (Fin.le_def.mpr him)
    linarith
  let mid : ℝ := (xstar k₁ + xstar k₂) / 2
  have hmid_nn : 0 ≤ mid := by
    have h1 := hxstar.2 k₁
    have h2 := hxstar.2 k₂
    dsimp only [mid]; linarith
  let x' : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun t ↦ if t = k₁ ∨ t = k₂ then mid else xstar t)
  have hx'K : x' ∈ nonnegAntitoneCone p := by
    rw [mem_nonnegAntitoneCone_iff]
    refine ⟨antitone_midpoint_pair hxstar.1 rfl, fun t ↦ ?_⟩
    simp only [x']
    split_ifs
    · exact hmid_nn
    · exact hxstar.2 t
  have hle_min : unsortedProxObj ψ lam η y xstar ≤ unsortedProxObj ψ lam η y x' := hmin hx'K
  have hnorm_diff : ∀ w : EuclideanSpace ℝ (Fin p),
      ‖y - w‖ ^ 2 = ∑ t : Fin p, (w t - y t) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [sub_sq_comm]
  have hobj_sum : ∀ w : EuclideanSpace ℝ (Fin p),
      unsortedProxObj ψ lam η y w =
        ∑ t : Fin p, (ψ (w t) (lam t) + (1 / (2 * η)) * (w t - y t) ^ 2) := fun w ↦ by
    rw [unsortedProxObj_def, hnorm_diff, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hobj_sum, hobj_sum] at hle_min
  let term : Fin p → ℝ → ℝ := fun t z ↦ ψ z (lam t) + (1 / (2 * η)) * (z - y t) ^ 2
  have hrest : ∀ t : Fin p, t ∉ ({k₁, k₂} : Finset (Fin p)) →
      term t (x' t) = term t (xstar t) := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [term, x', ht.1, ht.2]
  have hpair_le : term k₁ (x' k₁) + term k₂ (x' k₂) ≥
      term k₁ (xstar k₁) + term k₂ (xstar k₂) := by
    have hsub : ∑ t : Fin p, term t (x' t) - ∑ t : Fin p, term t (xstar t) =
        (term k₁ (x' k₁) + term k₂ (x' k₂)) - (term k₁ (xstar k₁) + term k₂ (xstar k₂)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {k₁, k₂})
        (fun t _ ht ↦ by rw [hrest t ht, sub_self]), Finset.sum_pair hk₁k₂.ne]
      ring
    change ∑ t : Fin p, term t (xstar t) ≤ ∑ t : Fin p, term t (x' t) at hle_min
    linarith
  have hstrict_f2 :
      (ψ mid (lam k₂) + (1 / (2 * η)) * (mid - y k₂) ^ 2) <
        (1 / 2 : ℝ) * (ψ (xstar k₁) (lam k₂) + (1 / (2 * η)) * (xstar k₁ - y k₂) ^ 2) +
          (1 / 2 : ℝ) * (ψ (xstar k₂) (lam k₂) + (1 / (2 * η)) * (xstar k₂ - y k₂) ^ 2) := by
    have hc := one_div_two_eta_sub_pos hwc.pos hη0 hημ
    have hcombo := scalar_strong_convex_combo (hwc.convexOn k₂) hwc.pos hη0 hημ (y k₂)
      (hxstar.2 k₁) (hxstar.2 k₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) * xstar k₁ + (1 / 2 : ℝ) * xstar k₂ = mid := by
      dsimp only [mid]; ring
    rw [hmid_eq] at hcombo
    have hpos : 0 < (1 / (2 * η) - μ / 2) * (1 / 2 : ℝ) * (1 / 2 : ℝ) *
        (xstar k₁ - xstar k₂) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hstep_lt.ne'))
    linarith
  have hmono_diff : ψ mid (lam k₁) - ψ mid (lam k₂) ≤
      ψ (xstar k₁) (lam k₁) - ψ (xstar k₁) (lam k₂) :=
    monotoneOn_psi_diff hψ (hlam_nn k₂) (hlam_anti hk₁k₂.le) hmid_nn (hxstar.2 k₁)
      (by dsimp only [mid]; linarith)
  have hx'1 : x' k₁ = mid := by simp [x']
  have hx'2 : x' k₂ = mid := by simp [x']
  dsimp only [term] at hpair_le
  rw [hx'1, hx'2, hy_k] at hpair_le
  linarith

/-- Under `IsSortedPenaltyKernel ψ`, `Antitone lam`, `∀ i, 0 ≤ lam i`,
`IsWeaklyConvexPenalty ψ lam μ`, and `0 < η < 1 / μ`, the proximal mapping
`proxMapReal (sortedPenalty ψ lam) η y` is a singleton for every `y`. -/
theorem existsUnique_mem_proxMapReal_of_weaklyConvex {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ) (y : EuclideanSpace ℝ (Fin p)) :
    ∃! x, x ∈ proxMapReal (sortedPenalty ψ lam) η y := by
  have hcone : ∀ y₀ : EuclideanSpace ℝ (Fin p), y₀ ∈ nonnegAntitoneCone p →
      ∃! x, x ∈ proxMapReal (sortedPenalty ψ lam) η y₀ := by
    intro y₀ hy₀
    have hcont : ∀ i : Fin p, ContinuousOn (fun z ↦ ψ z (lam i)) (Set.Ici 0) :=
      fun i ↦ hψ.continuousOn_of_nonneg (hlam_nn i)
    obtain ⟨xstar, ⟨hxstar_cone, hxstar_min⟩, hxstar_uniq⟩ :=
      existsUnique_isMinOn_unsortedProxObj hcont hwc hη0 hημ y₀
    have hxstar_mem : xstar ∈ proxMapReal (sortedPenalty ψ lam) η y₀ := by
      have hinter := proxMapReal_sortedPenalty_inter_cone (ψ := ψ) (lam := lam) hη0 hy₀
      have hmem : xstar ∈ {x ∈ nonnegAntitoneCone p |
          IsMinOn (unsortedProxObj ψ lam η y₀) (nonnegAntitoneCone p) x} :=
        ⟨hxstar_cone, hxstar_min⟩
      rw [← hinter] at hmem
      exact hmem.1
    refine ⟨xstar, hxstar_mem, fun x hx ↦ ?_⟩
    have hconst := isMinOn_unsortedProxObj_const_on_level hψ hlam_anti hlam_nn hwc hη0 hημ
      hy₀ hxstar_cone hxstar_min
    have hsorted_mem := exists_mem_cone_of_mem_proxMapReal hη0 hy₀ hx
    have hsorted_eq : WithLp.toLp 2 (sortedAbs x) = xstar :=
      hxstar_uniq (WithLp.toLp 2 (sortedAbs x)) ⟨hsorted_mem.1, hsorted_mem.2⟩
    obtain ⟨hsign, hzero⟩ := mem_proxMapReal_sign hψ hlam_nn hη0 hx
    have hmono := mem_proxMapReal_mono hx
    have hy₀_props := mem_nonnegAntitoneCone_iff.mp hy₀
    have hxstar_props := mem_nonnegAntitoneCone_iff.mp hxstar_cone
    have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
      rcases (hy₀_props.2 i).eq_or_lt with hy0 | hypos
      · rw [hzero i hy0.symm]
      · exact nonneg_of_mul_nonneg_left (hsign i) hypos
    have hdec_eq : TauCeti.decSort (fun i ↦ x i) = fun i ↦ xstar i := by
      have habs_eq : (fun i ↦ |x i|) = fun i ↦ x i := funext fun i ↦ abs_of_nonneg (hx_nn i)
      have hcongr := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ (v : Fin p → ℝ)) hsorted_eq
      change sortedAbs x = fun i ↦ xstar i at hcongr
      rwa [sortedAbs_def, habs_eq] at hcongr
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ x i)
    have hperm : ∀ i, xstar i = x (σ i) := fun i ↦ by
      have h1 := congrFun hdec_eq i
      have h2 := congrFun hσ i
      exact h1.symm.trans h2
    have hcard_eq : ∀ c : ℝ,
        (Finset.univ.filter fun i : Fin p ↦ c ≤ x i).card =
          (Finset.univ.filter fun i : Fin p ↦ c ≤ xstar i).card := fun c ↦ by
      refine Finset.card_bij (fun i _ ↦ σ⁻¹ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [hperm] using hi
      · intro i₁ _ i₂ _ h
        exact σ.symm.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hperm]
    have hle_xstar : ∀ i : Fin p, x i ≤ xstar i := by
      intro i₀
      by_contra hlt
      push Not at hlt
      let c : ℝ := x i₀
      let S : Finset (Fin p) := Finset.univ.filter fun i ↦ c ≤ xstar i
      let T : Finset (Fin p) := Finset.univ.filter fun i ↦ c ≤ x i
      have hsub : S ⊂ T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hxstar_lt : xstar i₀ < xstar i := lt_of_lt_of_le hlt hi
          have hy_lt : y₀ i₀ < y₀ i := by
            rcases lt_trichotomy (y₀ i₀) (y₀ i) with hlt_y | heq_y | hgt_y
            · exact hlt_y
            · exact absurd (hconst i₀ i heq_y) hxstar_lt.ne
            · have hi₀i : i₀ ≤ i := by
                by_contra hnot
                have hii : i ≤ i₀ := le_of_not_ge hnot
                have hyle : y₀ i₀ ≤ y₀ i := hy₀_props.1 hii
                linarith
              have hxle : xstar i ≤ xstar i₀ := hxstar_props.1 hi₀i
              linarith
          exact le_trans le_rfl (hmono i₀ i hy_lt)
        · have hi₀T : i₀ ∈ T := by simp [T, c]
          have hi₀S : i₀ ∈ S := heq ▸ hi₀T
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, c] at hi₀S
          linarith
      have hcard_lt : S.card < T.card := Finset.card_lt_card hsub
      have hcard : T.card = S.card := hcard_eq c
      omega
    have hsum_eq : ∑ i : Fin p, x i = ∑ i : Fin p, xstar i := by
      calc ∑ i : Fin p, x i = ∑ i : Fin p, x (σ i) := (Equiv.sum_comp σ (fun i ↦ x i)).symm
        _ = ∑ i : Fin p, xstar i := Finset.sum_congr rfl fun i _ ↦ (hperm i).symm
    have heq_all : ∀ i : Fin p, x i = xstar i := fun i ↦ by
      by_contra hne_i
      have hlt_i : x i < xstar i := lt_of_le_of_ne (hle_xstar i) hne_i
      have hsum_lt : ∑ j : Fin p, x j < ∑ j : Fin p, xstar j :=
        Finset.sum_lt_sum (fun j _ ↦ hle_xstar j) ⟨i, Finset.mem_univ i, hlt_i⟩
      linarith
    ext i
    exact heq_all i
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ |y i|)
  have hσ_anti : Antitone (fun i ↦ |y (σ i)|) := by
    have heq : (fun i ↦ |y (σ i)|) = TauCeti.decSort (fun i ↦ |y i|) := hσ.symm
    rw [heq]
    exact TauCeti.decSort_antitone (fun i ↦ |y i|)
  let y_sorted : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (sortedAbs y)
  have hy_sorted_cone : y_sorted ∈ nonnegAntitoneCone p :=
    mem_nonnegAntitoneCone_iff.mpr ⟨sortedAbs_antitone y, sortedAbs_nonneg y⟩
  obtain ⟨qstar, hqstar, hqstar_uniq⟩ := hcone y_sorted hy_sorted_cone
  rw [proxMapReal_sortedPenalty_eq_sign_perm_sortedAbs hψ hlam_nn hη0 y σ hσ_anti]
  refine ⟨signMul y (permVec σ⁻¹ qstar), ⟨qstar, hqstar, rfl⟩, ?_⟩
  rintro x ⟨q, hq, rfl⟩
  rw [hqstar_uniq q hq]

/-- Under `IsSortedPenaltyKernel ψ`, `Antitone lam`, `∀ i, 0 ≤ lam i`,
`IsWeaklyConvexPenalty ψ lam μ`, and `0 < η < 1 / μ`, `proxMapReal (sortedPenalty ψ lam) η y`
is a subsingleton. -/
theorem subsingleton_proxMapReal_of_weaklyConvex {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ) (y : EuclideanSpace ℝ (Fin p)) :
    (proxMapReal (sortedPenalty ψ lam) η y).Subsingleton := by
  obtain ⟨_, _, hx_uniq⟩ := existsUnique_mem_proxMapReal_of_weaklyConvex hψ hlam_anti hlam_nn
    hwc hη0 hημ y
  intro a ha b hb
  rw [hx_uniq a ha, hx_uniq b hb]

/-- Under `IsSortedPenaltyKernel ψ`, `Antitone lam`, `∀ i, 0 ≤ lam i`,
`IsWeaklyConvexPenalty ψ lam μ`, `0 < η < 1 / μ`, and `y ∈ nonnegAntitoneCone p`, the proximal
mapping `proxMapReal (sortedPenalty ψ lam) η y` equals the constrained isotonic minimizer set
on `nonnegAntitoneCone p`. -/
theorem proxMapReal_sortedPenalty_eq_argmin_cone_of_weaklyConvex {p : ℕ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsSortedPenaltyKernel ψ) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {μ η : ℝ} (hwc : IsWeaklyConvexPenalty ψ lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) :
    proxMapReal (sortedPenalty ψ lam) η y =
      {x ∈ nonnegAntitoneCone p |
        IsMinOn (unsortedProxObj ψ lam η y) (nonnegAntitoneCone p) x} := by
  rw [← proxMapReal_sortedPenalty_inter_cone hη0 hy]
  refine Set.Subset.antisymm (fun x hx ↦ ⟨hx, ?_⟩) Set.inter_subset_left
  have hsorted := exists_mem_cone_of_mem_proxMapReal hη0 hy hx
  rw [← proxMapReal_sortedPenalty_inter_cone hη0 hy] at hsorted
  obtain ⟨_, _, hx_uniq⟩ := existsUnique_mem_proxMapReal_of_weaklyConvex hψ hlam_anti hlam_nn
    hwc hη0 hημ y
  have heq : x = WithLp.toLp 2 (sortedAbs x) :=
    (hx_uniq x hx).trans (hx_uniq _ hsorted.1).symm
  rw [heq]
  exact hsorted.2

end StrictConvexityAndProx

end Papers.arxiv_2506_15315
