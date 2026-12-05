module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Luschgy, Gilles Pagès, "Locally
   Optimal Functional Quantization", arXiv:2504.08681, https://arxiv.org/abs/2504.08681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08681.LocalMinima

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Strict Local Minima in Hilbert Spaces

This module formalizes Theorem 2.2 (`prop:1.3.5`, compiled `main.tex` lines 272–307) of Harald
Luschgy and Gilles Pagès, *Locally Optimal Functional Quantization* (`arXiv:2504.08681`), together
with a concrete strict local minimum witness `(-(1 / 2), 1 / 2)` for $U([-1, 1])$ on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2504_08681.mem_support_of_isStrictLocalMin`:
  Theorem 2.2, part 1 — every component of a strict local minimum of $G_{r,n}^P$ ($r > 0$) lies in
  $\mathrm{supp}(P)$ when $E$ is a Hilbert space and $\mathrm{supp}(P)$ is convex.
- `Papers.arxiv_2504_08681.accPt_support_of_isStrictLocalMin`:
  for $n \ge 2$ and nontrivial $E$, $\mathrm{supp}(P)$ cannot be a singleton, so every component
  of a strict local minimum is a non-isolated point of $\mathrm{supp}(P)$.
- `Papers.arxiv_2504_08681.injective_of_isStrictLocalMin`,
  `Papers.arxiv_2504_08681.distortion_one_le_cond_of_isStrictLocalMin`,
  `Papers.arxiv_2504_08681.isOptimalQuantizer_singleton_cond_of_isStrictLocalMin`,
  `Papers.arxiv_2504_08681.isStationaryQuantizer_of_isStrictLocalMin`,
  `Papers.arxiv_2504_08681.isAdmissible_of_isStrictLocalMin`,
  `Papers.arxiv_2504_08681.isAdmissibleTuple_of_isStrictLocalMin`:
  Theorem 2.2's transfer of all Theorem 2.1 conclusions to Hilbert-space strict local minima.
- `Papers.arxiv_2504_08681.mem_interior_support_of_isStrictLocalMin`,
  `Papers.arxiv_2504_08681.mem_interior_support_of_isStrictLocalMin_of_two_le`:
  Theorem 2.2, part 2 — when $\mathrm{supp}(P)$ has nonempty interior, every component lies in
  $\mathrm{int}(\mathrm{supp}(P))$ for $r \ge 1$ (provided $P(\{a_i\}) = 0$ for all $i$ when
  $r = 1$, and unconditionally for $r \ge 2$).
- `Papers.arxiv_2504_08681.isStrictLocalMin_uniform_neg_one_one_half`,
  `Papers.arxiv_2504_08681.hilbert_uniform_neg_one_one_half_witness`:
  concrete strict local minimizer `![-(1 / 2), 1 / 2]` for $U([-1, 1])$ on $\mathbb{R}$ across all
  $r > 0$, verifying joint satisfiability of the Hilbert-space hypotheses for $r \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2504.08681`, compiled lines 272–307):
  - Theorem 2.2, support membership and Theorem 2.1 conclusions:
    `mem_support_of_isStrictLocalMin`, `accPt_support_of_isStrictLocalMin`,
    `injective_of_isStrictLocalMin`, `distortion_one_le_cond_of_isStrictLocalMin`,
    `isOptimalQuantizer_singleton_cond_of_isStrictLocalMin`,
    `isStationaryQuantizer_of_isStrictLocalMin`, `isAdmissible_of_isStrictLocalMin`,
    `isAdmissibleTuple_of_isStrictLocalMin`.
  - Theorem 2.2, interior property:
    `mem_interior_support_of_isStrictLocalMin` (sharpened to $r \ge 1$ with $r = 1 \to P(\{a_i\})
    = 0$), `mem_interior_support_of_isStrictLocalMin_of_two_le` ($r \ge 2$).
  - Non-degenerate Hilbert-space witness on $U([-1, 1])$:
    `isStrictLocalMin_uniform_neg_one_one_half`, `hilbert_uniform_neg_one_one_half_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_08681

/-! ### Hilbert-Space Norm Gâteaux Calculus and Support Helpers -/

section HilbertHelpers

private lemma hasGateauxDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) :
    HasGateauxDerivAt (norm : E → ℝ) (‖u‖⁻¹ • innerSL ℝ u) u := by
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ u) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have hsqrt := hsq.sqrt hne
  have heq : (fun y : E ↦ √(‖y‖ ^ 2)) = (norm : E → ℝ) := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  have hf' : (1 / (2 * √(‖u‖ ^ 2))) • (2 • innerSL ℝ u) = ‖u‖⁻¹ • innerSL ℝ u := by
    rw [Real.sqrt_sq (norm_nonneg u), ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]
    congr 1
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    field_simp
  rw [heq, hf'] at hsqrt
  exact hsqrt.hasGateauxDerivAt

private lemma ae_gateauxDifferentiableAt_norm_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (P : Measure E) (b : E) :
    ∀ᵐ x ∂(P.restrict {b}ᶜ), GateauxDifferentiableAt ℝ (norm : E → ℝ) (b - x) := by
  rw [ae_restrict_iff' isClosed_singleton.measurableSet.compl]
  refine Eventually.of_forall fun x hx ↦ ?_
  have hne : b - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  exact (hasGateauxDerivAt_norm_of_ne_zero hne).gateauxDifferentiableAt

private lemma gateauxDeriv_norm_hilbert_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : u ≠ 0) :
    gateauxDeriv ℝ (norm : E → ℝ) u v = ‖u‖⁻¹ * ⟪u, v⟫ := by
  rw [(hasGateauxDerivAt_norm_of_ne_zero hu).gateauxDeriv]
  simp [smul_eq_mul]

private lemma nonempty_support_of_innerRegular {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] [P.InnerRegular] :
    P.support.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h0 : P Set.univ = 0 := by
    have hc : P.supportᶜ = Set.univ := by simp [h]
    rw [← hc]
    exact Measure.measure_compl_support_of_innerRegular
  simp at h0

private lemma exists_pos_le_one_convexCombo_mem_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z w : E} {U : Set E} (hU : U ∈ 𝓝 z) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s • w + (1 - s) • z ∈ U := by
  have hcont : Continuous (fun s : ℝ ↦ s • w + (1 - s) • z) := by fun_prop
  have htend : Tendsto (fun s : ℝ ↦ s • w + (1 - s) • z) (𝓝 (0 : ℝ)) (𝓝 z) :=
    hcont.tendsto' 0 z (by simp)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (htend.eventually hU)
  let s : ℝ := min 1 (δ / 2)
  have hs_pos : 0 < s := lt_min zero_lt_one (half_pos hδ_pos)
  have hs_le : s ≤ 1 := min_le_left _ _
  have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  exact ⟨s, hs_pos, hs_le, hδ s hs_ball⟩

private lemma accPt_of_convex_of_exists_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hconv : Convex ℝ K) (hne : ∃ x ∈ K, ∃ y ∈ K, x ≠ y) {z : E} (hz : z ∈ K) :
    AccPt z (𝓟 K) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨x, hxK, y, hyK, hxy⟩ := hne
  have hw : ∃ w ∈ K, w ≠ z := by
    by_cases hxz : x = z
    · exact ⟨y, hyK, fun hyz ↦ hxy (hxz.trans hyz.symm)⟩
    · exact ⟨x, hxK, hxz⟩
  obtain ⟨w, hwK, hwz⟩ := hw
  obtain ⟨s, hs_pos, hs_le, hmemU⟩ := exists_pos_le_one_convexCombo_mem_nhds (w := w) hU
  let c : E := s • w + (1 - s) • z
  refine ⟨c, ⟨hmemU, hconv hwK hz hs_pos.le (sub_nonneg.2 hs_le) (add_sub_cancel s 1)⟩, ?_⟩
  intro hcz
  have hdiff : c - z = s • (w - z) := by
    dsimp [c]
    module
  rw [hcz, sub_self] at hdiff
  rcases smul_eq_zero.1 hdiff.symm with hs0 | hwz0
  · exact hs_pos.ne' hs0
  · exact hwz (sub_eq_zero.1 hwz0)

end HilbertHelpers

/-! ### Theorem 2.2: Support Membership and Transfer of Theorem 2.1 -/

section HilbertLocalMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Theorem 2.2, part 1**: In a real Hilbert space $E$, if $\mathrm{supp}(P)$ is convex and
$G_{r,n}^P$ ($r > 0$) attains a strict local minimum at $a = (a_1, \dots, a_n)$, then every
component $a_i$ belongs to $\mathrm{supp}(P)$. -/
theorem mem_support_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P] [P.InnerRegular]
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (hconv : Convex ℝ P.support) {a : Fin n → E} (hmin : IsStrictLocalMin (distortion P r n) a)
    (i : Fin n) :
    a i ∈ P.support := by
  classical
  by_contra hai_not
  let K : Set E := P.support
  have hK_ne : K.Nonempty := nonempty_support_of_innerRegular
  have hK_complete : IsComplete K := Measure.isClosed_support.isComplete
  obtain ⟨b, hbK, hb_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_complete hconv (a i)
  have hinner : ∀ x ∈ K, ⟪a i - b, x - b⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hbK).1 hb_min
  have hne_ab : a i ≠ b := fun h ↦ hai_not (h ▸ hbK)
  have hnorm_pos : 0 < ‖a i - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne_ab)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 (isStrictLocalMin_iff.1 hmin)
  obtain ⟨s, hs_pos, hs_le, hys_ball⟩ :=
    exists_pos_le_one_convexCombo_mem_nhds (w := b) (Metric.ball_mem_nhds (a i) hε_pos)
  let ys : E := s • b + (1 - s) • a i
  have hys_ne : ys ≠ a i := by
    intro h
    have hdiff : ys - a i = s • (b - a i) := by
      dsimp [ys]
      module
    rw [h, sub_self] at hdiff
    rcases smul_eq_zero.1 hdiff.symm with hs0 | hba
    · exact hs_pos.ne' hs0
    · exact hne_ab (sub_eq_zero.1 hba).symm
  let a' : Fin n → E := Function.update a i ys
  have ha'_ne : a' ≠ a := fun h ↦ hys_ne (by simpa [a'] using congrFun h i)
  have ha'_ball : a' ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simpa [a'] using Metric.mem_ball.1 hys_ball
    · simpa [a', hki] using hε_pos
  have hstrict_lt : distortion P r n a < distortion P r n a' := hε a' ha'_ball ha'_ne
  have hpt_lt : ∀ x ∈ K, ‖x - ys‖ < ‖x - a i‖ := by
    intro x hxK
    have hys_b : ys - b = (1 - s) • (a i - b) := by
      dsimp [ys]
      module
    have h1 : ys - x = (1 - s) • (a i - b) + (b - x) := by
      rw [← hys_b]
      abel
    have h2 : a i - x = (a i - b) + (b - x) := by abel
    have hsq1 : ‖ys - x‖ ^ 2 = (1 - s) ^ 2 * ‖a i - b‖ ^ 2 +
        2 * (1 - s) * ⟪a i - b, b - x⟫ + ‖b - x‖ ^ 2 := by
      rw [h1, @norm_add_sq ℝ, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs_le),
        inner_smul_left]
      simp only [conj_trivial, RCLike.re_to_real]
      ring
    have hsq2 : ‖a i - x‖ ^ 2 = ‖a i - b‖ ^ 2 + 2 * ⟪a i - b, b - x⟫ + ‖b - x‖ ^ 2 := by
      rw [h2, @norm_add_sq ℝ]
      simp only [RCLike.re_to_real]
    have hbx_nonneg : 0 ≤ ⟪a i - b, b - x⟫ := by
      have h := hinner x hxK
      rw [show b - x = -(x - b) by abel, inner_neg_right]
      linarith
    have hsq_lt : ‖x - ys‖ ^ 2 < ‖x - a i‖ ^ 2 := by
      rw [norm_sub_rev x ys, norm_sub_rev x (a i), hsq1, hsq2]
      have hlt1 : (1 - s) ^ 2 < 1 := by nlinarith
      have hcoef : (1 - s) ^ 2 * ‖a i - b‖ ^ 2 < ‖a i - b‖ ^ 2 :=
        mul_lt_of_lt_one_left (sq_pos_of_pos hnorm_pos) hlt1
      have hterm2 : 2 * (1 - s) * ⟪a i - b, b - x⟫ ≤ 2 * ⟪a i - b, b - x⟫ := by
        nlinarith [hs_pos, hbx_nonneg]
      linarith
    by_contra hge
    exact hsq_lt.not_ge (sq_le_sq' (by linarith [norm_nonneg (x - a i), norm_nonneg (x - ys)])
      (not_lt.1 hge))
  have hae_le : (fun x : E ↦ (Metric.infDist x (Set.range a')) ^ r) ≤ᵐ[P]
      fun x : E ↦ (Metric.infDist x (Set.range a)) ^ r := by
    have hK_ae : ∀ᵐ x ∂P, x ∈ K := by
      rw [ae_iff]
      exact Measure.measure_compl_support_of_innerRegular
    filter_upwards [hK_ae] with x hxK
    refine Real.rpow_le_rpow Metric.infDist_nonneg ?_ hr.le
    have hne_a : (Set.range a).Nonempty := ⟨a i, Set.mem_range_self i⟩
    obtain ⟨y, ⟨k, rfl⟩, hk_min⟩ := (Set.finite_range a).isCompact.exists_infDist_eq_dist hne_a x
    rw [hk_min]
    by_cases hka : a k = a i
    · rw [hka, dist_eq_norm]
      calc Metric.infDist x (Set.range a') ≤ dist x (a' i) :=
            Metric.infDist_le_dist_of_mem (Set.mem_range_self i)
        _ = ‖x - ys‖ := by simp [a', dist_eq_norm]
        _ ≤ ‖x - a i‖ := (hpt_lt x hxK).le
    · have hki : k ≠ i := fun h ↦ hka (congrArg a h)
      exact Metric.infDist_le_dist_of_mem ⟨k, by simp [a', hki]⟩
  let Γa : Finset E := Finset.univ.image a
  let Γa' : Finset E := Finset.univ.image a'
  have hΓa_ne : Γa.Nonempty := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  have hΓa'_ne : Γa'.Nonempty := ⟨a' i, Finset.mem_image_of_mem a' (Finset.mem_univ i)⟩
  have hInt_a : Integrable (fun x : E ↦ (Metric.infDist x (Set.range a)) ^ r) P := by
    rw [show Set.range a = (Γa : Set E) by simp [Γa]]
    exact integrable_infDist_rpow_of_integrable hr hΓa_ne hInt
  have hInt_a' : Integrable (fun x : E ↦ (Metric.infDist x (Set.range a')) ^ r) P := by
    rw [show Set.range a' = (Γa' : Set E) by simp [Γa']]
    exact integrable_infDist_rpow_of_integrable hr hΓa'_ne hInt
  have hle : distortion P r n a' ≤ distortion P r n a := by
    rw [distortion_def, distortion_def]
    exact integral_mono_ae hInt_a' hInt_a hae_le
  exact hstrict_lt.not_ge hle

/-- In a nontrivial Hilbert space with $n \ge 2$, if $\mathrm{supp}(P)$ is convex and $G_{r,n}^P$
($r > 0$) attains a strict local minimum at $a$, then $\mathrm{supp}(P)$ contains at least two
distinct points and hence every component $a_i$ is a non-isolated point of $\mathrm{supp}(P)$. -/
theorem accPt_support_of_isStrictLocalMin [Nontrivial E] {P : Measure E} [IsProbabilityMeasure P]
    [P.InnerRegular] {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (hconv : Convex ℝ P.support) {a : Fin n → E}
    (hmin : IsStrictLocalMin (distortion P r n) a) (i : Fin n) :
    AccPt (a i) (𝓟 P.support) := by
  classical
  have hai_supp : a i ∈ P.support := mem_support_of_isStrictLocalMin hr hInt hconv hmin i
  have hne_two : ∃ x ∈ P.support, ∃ y ∈ P.support, x ≠ y := by
    by_contra hsingle
    push Not at hsingle
    have hK_ne : P.support.Nonempty := nonempty_support_of_innerRegular
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hsub : P.support ⊆ {x₀} := fun y hy ↦ hsingle y hy x₀ hx₀
    have hae_x₀ : ∀ᵐ x ∂P, x = x₀ := by
      have hc : {x₀}ᶜ ⊆ P.supportᶜ := Set.compl_subset_compl.2 hsub
      exact ae_iff.2 (measure_mono_null hc Measure.measure_compl_support_of_innerRegular)
    have hn_pos : 0 < n := by omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image (fun k : Fin n ↦ ‖x₀ - a k‖)
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    let j : Fin n := if i₀ = ⟨0, hn_pos⟩ then ⟨1, by omega⟩ else ⟨0, hn_pos⟩
    have hji₀ : j ≠ i₀ := by
      by_cases hi : i₀ = ⟨0, hn_pos⟩
      · simp only [j, hi, ↓reduceIte, ne_eq, Fin.ext_iff]
        norm_num
      · simp only [j, hi, ↓reduceIte]
        exact Ne.symm hi
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    let w : E := if a j = x₀ then v₀ else a j - x₀
    have hw_ne : w ≠ 0 := by
      by_cases hjx : a j = x₀
      · simpa [w, hjx] using hv₀
      · simpa [w, hjx] using sub_ne_zero.2 hjx
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 (isStrictLocalMin_iff.1 hmin)
    let t : ℝ := min 1 ((ε / 2) / ‖w‖)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (half_pos hε_pos) (norm_pos_iff.2 hw_ne))
    let b : Fin n → E := Function.update a j (a j + t • w)
    have hb_ne : b ≠ a := by
      intro h
      have hj_eq := congrFun h j
      simp only [b, Function.update_self, add_eq_left] at hj_eq
      rcases smul_eq_zero.1 hj_eq with ht0 | hw0
      · exact ht_pos.ne' ht0
      · exact hw_ne hw0
    have hb_ball : b ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro k
      rcases eq_or_ne k j with rfl | hki
      · simp only [b, Function.update_self, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ (ε / 2) / ‖w‖ := min_le_right _ _
        calc t * ‖w‖ ≤ ((ε / 2) / ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg w)
          _ = ε / 2 := div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw_ne)
          _ < ε := half_lt_self hε_pos
      · simpa [b, hki] using hε_pos
    have hinf_a : Metric.infDist x₀ (Set.range a) = ‖x₀ - a i₀‖ := by
      refine le_antisymm ?_ ((Metric.le_infDist ⟨a i₀, Set.mem_range_self i₀⟩).2 ?_)
      · rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (Set.mem_range_self i₀)
      · rintro _ ⟨k, rfl⟩
        rw [dist_eq_norm]
        exact hi₀ k (Finset.mem_univ k)
    have hinf_b : Metric.infDist x₀ (Set.range b) = ‖x₀ - a i₀‖ := by
      refine le_antisymm ?_ ((Metric.le_infDist ⟨b i₀, Set.mem_range_self i₀⟩).2 ?_)
      · rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem ⟨i₀, by simp [b, hji₀.symm]⟩
      · rintro _ ⟨k, rfl⟩
        rw [dist_eq_norm]
        rcases eq_or_ne k j with rfl | hkj
        · simp only [b, Function.update_self]
          by_cases hjx : a j = x₀
          · simp only [w, hjx, ↓reduceIte]
            have h0 : ‖x₀ - a i₀‖ ≤ 0 := by simpa [hjx] using hi₀ j (Finset.mem_univ j)
            exact h0.trans (norm_nonneg _)
          · simp only [w, hjx, ↓reduceIte]
            have hvec : x₀ - (a j + t • (a j - x₀)) = (1 + t) • (x₀ - a j) := by module
            rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith)]
            calc ‖x₀ - a i₀‖ ≤ ‖x₀ - a j‖ := hi₀ j (Finset.mem_univ j)
              _ = 1 * ‖x₀ - a j‖ := (one_mul _).symm
              _ ≤ (1 + t) * ‖x₀ - a j‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        · simp only [b, hkj, Function.update_of_ne, ne_eq, not_false_eq_true]
          exact hi₀ k (Finset.mem_univ k)
    have heq_dist : distortion P r n b = distortion P r n a := by
      rw [distortion_def, distortion_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_x₀] with x hx
      rw [hx, hinf_b, hinf_a]
    have hstrict := hε b hb_ball hb_ne
    linarith
  exact accPt_of_convex_of_exists_ne hconv hne_two hai_supp

/-- **Theorem 2.2 (Hilbert setting, Theorem 2.1(a) part 1)**: if $\mathrm{supp}(P)$ is convex
and $G_{r,n}^P$ ($r > 0$) has a strict local minimum at $a$, then $a$ has pairwise distinct
components (for $n \le 1$, or for all $n$ when $E$ is nontrivial). -/
theorem injective_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P] [P.InnerRegular]
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : n ≤ 1 ∨ Nontrivial E)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (hconv : Convex ℝ P.support) {a : Fin n → E}
    (hmin : IsStrictLocalMin (distortion P r n) a) :
    Function.Injective a := by
  rcases le_or_gt n 1 with hn1 | hn2
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn1
    exact Function.injective_of_subsingleton a
  · have : Nontrivial E := hn.resolve_left (not_le_of_gt hn2)
    have hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support) :=
      accPt_support_of_isStrictLocalMin hr hn2 hInt hconv hmin
    exact injective_of_isLocalMin_of_accPt_support hr hInt hmin.isLocalMin hacc

/-- **Theorem 2.2 (Hilbert setting, Theorem 2.1(a) part 2, distortion form)**: if
$\mathrm{supp}(P)$ is convex, $r \ge 1$, and $G_{r,n}^P$ has a strict local minimum at $a$, then
$a_i$ minimizes $G_{r,1}^{P(\cdot \mid C)}$ for every Borel set
$W_{a_i}(\mathrm{range}(a)) \subseteq C \subseteq V_{a_i}(\mathrm{range}(a))$. -/
theorem distortion_one_le_cond_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P]
    [P.InnerRegular] {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (hconv : Convex ℝ P.support) {a : Fin n → E} (hmin : IsStrictLocalMin (distortion P r n) a)
    {i : Fin n} {C : Set E} (hC_meas : MeasurableSet C)
    (hW : Metric.openVoronoiCell (Set.range a) (a i) ⊆ C)
    (hV : C ⊆ Metric.voronoiCell (Set.range a) (a i)) (y : E) :
    distortion P[|C] r 1 (fun _ ↦ a i) ≤ distortion P[|C] r 1 (fun _ ↦ y) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (a i) y]
  · have hn_pos : 0 < n := i.pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with h1 | hn2
    · subst h1
      have hrange : Set.range a = {a i} := by
        ext z
        simp [Subsingleton.elim i 0, Unique.exists_iff, eq_comm]
      have hW_univ : Metric.openVoronoiCell (Set.range a) (a i) = Set.univ := by
        rw [hrange, Metric.openVoronoiCell_singleton_self]
      have hC_univ : C = Set.univ := Set.univ_subset_iff.1 (hW_univ ▸ hW)
      have hQ : P[|C] = P := by simp [hC_univ]
      rw [hQ, show (fun _ : Fin 1 ↦ a i) = a from funext fun j ↦ by rw [Subsingleton.elim j i]]
      have hconv_dist : ConvexOn ℝ Set.univ (distortion P r 1) := convexOn_distortion_one hr hInt
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 hmin.isLocalMin
      obtain ⟨s, hs_pos, hs_le, hys_ball0⟩ :=
        exists_pos_le_one_convexCombo_mem_nhds (w := y) (Metric.ball_mem_nhds (a i) hε_pos)
      let ys : Fin 1 → E := fun _ ↦ s • y + (1 - s) • a i
      have hys_ball : ys ∈ Metric.ball a ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
        intro k
        rw [Subsingleton.elim k i]
        exact Metric.mem_ball.1 hys_ball0
      have hmin_le : distortion P r 1 a ≤ distortion P r 1 ys := hε ys hys_ball
      have hcombo : ys = s • (fun _ : Fin 1 ↦ y) + (1 - s) • a := by
        ext k
        rw [Subsingleton.elim k i]
        simp [ys]
      have hconv_le : distortion P r 1 ys ≤
          s * distortion P r 1 (fun _ ↦ y) + (1 - s) * distortion P r 1 a := by
        rw [hcombo]
        simpa only [smul_eq_mul] using hconv_dist.2 (Set.mem_univ _) (Set.mem_univ _)
          hs_pos.le (sub_nonneg.2 hs_le) (add_sub_cancel s 1)
      nlinarith [hs_pos]
    · have hacc : ∀ k : Fin n, AccPt (a k) (𝓟 P.support) :=
        accPt_support_of_isStrictLocalMin (zero_lt_one.trans_le hr) (Nat.succ_le_of_lt hn2)
          hInt hconv hmin
      exact distortion_one_le_cond_of_isLocalMin_of_accPt_support hr hInt hmin.isLocalMin hacc
        hC_meas hW hV y

/-- **Theorem 2.2 (Hilbert setting, Theorem 2.1(a) part 2, `optimalQuantizers` form)**: if
$\mathrm{supp}(P)$ is convex, $r \ge 1$, and $G_{r,n}^P$ has a strict local minimum at $a$, then
$\{a_i\} \in \mathcal{C}_{r,1}(P(\cdot \mid C), E)$ for every Borel set
$W_{a_i}(\mathrm{range}(a)) \subseteq C \subseteq V_{a_i}(\mathrm{range}(a))$. -/
theorem isOptimalQuantizer_singleton_cond_of_isStrictLocalMin {P : Measure E}
    [IsProbabilityMeasure P] [P.InnerRegular] {r : ℝ} (hr : 1 ≤ r) {n : ℕ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (hconv : Convex ℝ P.support) {a : Fin n → E}
    (hmin : IsStrictLocalMin (distortion P r n) a) {i : Fin n} {C : Set E}
    (hC_meas : MeasurableSet C) (hW : Metric.openVoronoiCell (Set.range a) (a i) ⊆ C)
    (hV : C ⊆ Metric.voronoiCell (Set.range a) (a i)) :
    ({a i} : Finset E) ∈ optimalQuantizers P[|C] r 1 := by
  rw [mem_optimalQuantizers_iff,
    ← forall_distortion_one_le_iff_isOptimalQuantizer_singleton (zero_lt_one.trans_le hr) (a i)]
  exact distortion_one_le_cond_of_isStrictLocalMin hr hInt hconv hmin hC_meas hW hV

/-- **Theorem 2.2 (Hilbert setting, Theorem 2.1(b) part 1)**: in a real Hilbert space $E$ with
convex $\mathrm{supp}(P)$, for $r \ge 1$ and $n > 0$ (assuming $n = 1$ or $E$ nontrivial), any
strict local minimum $a$ of $G_{r,n}^P$ with $P(\{a_i\}) = 0$ for all $i$ when $r = 1$ induces an
$L^r$-stationary $n$-quantizer $\Gamma = \mathrm{range}(a)$. -/
theorem isStationaryQuantizer_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P]
    [P.InnerRegular] {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) (hn1 : n = 1 ∨ Nontrivial E)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (hconv : Convex ℝ P.support) {a : Fin n → E}
    {Γ : Finset E} (hΓ : (Γ : Set E) = Set.range a)
    (hmin : IsStrictLocalMin (distortion P r n) a) (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) :
    IsStationaryQuantizer P r n Γ := by
  classical
  have hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x) := fun i ↦
    ae_gateauxDifferentiableAt_norm_hilbert P (a i)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · have hai_supp : a ⟨0, hn⟩ ∈ P.support :=
      mem_support_of_isStrictLocalMin (zero_lt_one.trans_le hr) hInt hconv hmin ⟨0, hn⟩
    by_cases htwo : ∃ x ∈ P.support, ∃ y ∈ P.support, x ≠ y
    · have hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support) := fun i ↦
        accPt_of_convex_of_exists_ne hconv htwo
          (mem_support_of_isStrictLocalMin (zero_lt_one.trans_le hr) hInt hconv hmin i)
      exact isStationaryQuantizer_of_isLocalMin_of_accPt_support hr hn hInt hΓ hmin.isLocalMin
        hacc hsmooth hr1
    · push Not at htwo
      let a₀ : E := a ⟨0, hn⟩
      have hsub : P.support ⊆ {a₀} := fun y hy ↦ htwo y hy a₀ hai_supp
      have hcompl_null : P {a₀}ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.2 hsub)
          Measure.measure_compl_support_of_innerRegular
      have hmeas_a₀ : MeasurableSet ({a₀} : Set E) := isClosed_singleton.measurableSet
      have hPa₀ : P {a₀} = 1 := by
        have hc := measure_compl hmeas_a₀ (measure_ne_top P {a₀})
        rw [hcompl_null, measure_univ] at hc
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.1 hc.symm)
      have hr_gt : 1 < r := by
        rcases eq_or_lt_of_le hr with rfl | hgt
        · exfalso
          have h0 : P {a₀} = 0 := hr1 rfl ⟨0, hn⟩
          rw [hPa₀] at h0
          exact one_ne_zero h0
        · exact hgt
      have hrange : Set.range a = {a₀} := by
        ext z
        constructor
        · rintro ⟨k, rfl⟩
          have hk0 : k = ⟨0, hn⟩ := Fin.ext (by omega)
          simp [a₀, hk0]
        · rintro rfl
          exact ⟨⟨0, hn⟩, rfl⟩
      have hΓ_eq : Γ = {a₀} := by
        rw [← Finset.coe_inj, hΓ, hrange, Finset.coe_singleton]
      subst hΓ_eq
      refine isStationaryQuantizer_iff.2 ⟨hr, Finset.singleton_nonempty a₀, by simp [← h1],
        fun h ↦ absurd h hr_gt.ne', fun _ ↦ Set.univ, ?_, ?_⟩
      · refine isVoronoiPartition_iff.2 ⟨fun _ _ ↦ MeasurableSet.univ, fun b hb ↦ ?_, ?_, ?_⟩
        · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hb
          subst hb
          simp only [Finset.coe_singleton, Metric.voronoiCell_singleton_self, Subset.rfl]
        · intro b hb c hc hbc
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hb hc
          exact absurd (hb.trans hc.symm) hbc
        · ext x
          simp
      · intro b hb
        simp only [Finset.mem_singleton] at hb
        subst hb
        have hnull_diff : P (Set.univ \ {a₀}) = 0 := by
          simpa [← Set.compl_eq_univ_sdiff] using hcompl_null
        refine ⟨by rw [measure_univ]; exact zero_lt_one, ?_, ?_, ?_⟩
        · simpa [← Set.compl_eq_univ_sdiff] using ae_gateauxDifferentiableAt_norm_hilbert P a₀
        · exact normDerivIntegrand_isWeakStarScalarlyIntegrable hr
            (ae_gateauxDifferentiableAt_norm_hilbert P a₀) hInt Set.univ
        · exact setGelfandIntegral_of_measure_eq_zero _ hnull_diff
  · have : Nontrivial E := hn1.resolve_left (by omega)
    have hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support) :=
      accPt_support_of_isStrictLocalMin (zero_lt_one.trans_le hr) (Nat.succ_le_of_lt hn2)
        hInt hconv hmin
    exact isStationaryQuantizer_of_isLocalMin_of_accPt_support hr hn hInt hΓ hmin.isLocalMin
      hacc hsmooth hr1

/-- **Theorem 2.2 (Hilbert setting, Theorem 2.1(b) part 2)**: in a real Hilbert space $E$ with
convex $\mathrm{supp}(P)$, for $r \ge 1$ and $n > 0$, any strict local minimum $a$ of $G_{r,n}^P$
with $P(\{a_i\}) = 0$ for all $i$ when $r = 1$ induces a $P$-admissible quantizer
$\mathrm{range}(a)$. -/
theorem isAdmissible_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P] [P.InnerRegular]
    {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (hconv : Convex ℝ P.support) {a : Fin n → E} (hmin : IsStrictLocalMin (distortion P r n) a)
    (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) :
    IsAdmissible P (Set.range a) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · have hrange : Set.range a = {a ⟨0, hn⟩} := by
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        have hk0 : k = ⟨0, hn⟩ := Fin.ext (by omega)
        simp [hk0]
      · rintro rfl
        exact ⟨⟨0, hn⟩, rfl⟩
    rw [isAdmissible_iff, hrange]
    simp
  · rcases subsingleton_or_nontrivial E with hsub | hnt
    · let a₀ : E := a ⟨0, hn⟩
      have hrange : Set.range a = {a₀} := by
        ext z
        constructor
        · rintro ⟨k, rfl⟩
          exact Set.mem_singleton_iff.2 (Subsingleton.elim (a k) a₀)
        · rintro rfl
          exact ⟨⟨0, hn⟩, rfl⟩
      rw [isAdmissible_iff, hrange]
      simp
    · have hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support) :=
        accPt_support_of_isStrictLocalMin (zero_lt_one.trans_le hr) (Nat.succ_le_of_lt hn2)
          hInt hconv hmin
      have hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
          GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x) := fun i ↦
        ae_gateauxDifferentiableAt_norm_hilbert P (a i)
      exact isAdmissible_of_isLocalMin_of_strictConvexSpace hr hn hInt hmin.isLocalMin hacc
        hsmooth hr1

/-- **Theorem 2.2 (Hilbert setting, Theorem 2.1(b) part 2, `IsAdmissibleTuple` form)**: in a real
Hilbert space $E$ with convex $\mathrm{supp}(P)$, for $r \ge 1$ and $n > 0$ (assuming $n = 1$ or
$E$ nontrivial), any strict local minimum $a$ of $G_{r,n}^P$ with $P(\{a_i\}) = 0$ for all $i$
when $r = 1$ is a $P$-admissible $n$-tuple. -/
theorem isAdmissibleTuple_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P]
    [P.InnerRegular] {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) (hn1 : n = 1 ∨ Nontrivial E)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (hconv : Convex ℝ P.support) {a : Fin n → E}
    (hmin : IsStrictLocalMin (distortion P r n) a) (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) :
    IsAdmissibleTuple P a := by
  have hn_or : n ≤ 1 ∨ Nontrivial E := hn1.imp (fun h ↦ h.le) id
  exact isAdmissibleTuple_iff.2
    ⟨injective_of_isStrictLocalMin (zero_lt_one.trans_le hr) hn_or hInt hconv hmin,
      isAdmissible_of_isStrictLocalMin hr hn hInt hconv hmin hr1⟩

/-! ### Theorem 2.2, Part 2: Interior Support Membership -/

/-- **Theorem 2.2, part 2 (sharp $r \ge 1$ form)**: in a real Hilbert space $E$, if
$\mathrm{supp}(P)$ is convex with nonempty interior, $r \ge 1$, $G_{r,n}^P$ has a strict local
minimum at $a = (a_1, \dots, a_n)$, and $P(\{a_i\}) = 0$ for every $i$ when $r = 1$, then every
component $a_i$ belongs to $\mathrm{int}(\mathrm{supp}(P))$. -/
theorem mem_interior_support_of_isStrictLocalMin {P : Measure E} [IsProbabilityMeasure P]
    [P.InnerRegular] {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (hconv : Convex ℝ P.support) {a : Fin n → E} (hmin : IsStrictLocalMin (distortion P r n) a)
    (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) (hne : (interior P.support).Nonempty)
    (i : Fin n) :
    a i ∈ interior P.support := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · obtain ⟨z, hz⟩ := hne
    rwa [Subsingleton.elim (a i) z]
  · have hn : 0 < n := i.pos
    have hai_supp : a i ∈ P.support :=
      mem_support_of_isStrictLocalMin (zero_lt_one.trans_le hr) hInt hconv hmin i
    let Γ : Finset E := Finset.univ.image a
    have hΓ : (Γ : Set E) = Set.range a := by simp [Γ]
    have hstat := isStationaryQuantizer_of_isStrictLocalMin hr hn (Or.inr hnt) hInt hconv hΓ
      hmin hr1
    have hsmooth : ∀ b ∈ Γ, ∀ᵐ x ∂(P.restrict {b}ᶜ),
        GateauxDifferentiableAt ℝ (norm : E → ℝ) (b - x) := fun b _ ↦
      ae_gateauxDifferentiableAt_norm_hilbert P b
    rw [isStationaryQuantizer_iff_forall_integral_eq_zero hr n hInt hsmooth] at hstat
    obtain ⟨_, _, _, C, hC, hstat_cell⟩ := hstat
    have hai_mem_Γ : a i ∈ Γ := by
      rw [← Finset.mem_coe, hΓ]
      exact Set.mem_range_self i
    obtain ⟨_, hint_zero⟩ := hstat_cell (a i) hai_mem_Γ
    by_contra hai_not_int
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hai_not_int
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    have hinner_pos : ∀ x ∈ interior P.support, 0 < ⟪u, a i - x⟫ := by
      intro x hx
      rw [inner_sub_right, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply, sub_pos]
      exact hf x hx
    have hinner_nonneg : ∀ x ∈ P.support, 0 ≤ ⟪u, a i - x⟫ := by
      have hcl : P.support ⊆ closure (interior P.support) := by
        rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne,
          Measure.isClosed_support.closure_eq]
      have hclosed_set : IsClosed {x : E | 0 ≤ ⟪u, a i - x⟫} :=
        isClosed_le continuous_const (by fun_prop)
      have hsub_int : interior P.support ⊆ {x : E | 0 ≤ ⟪u, a i - x⟫} := fun x hx ↦
        (hinner_pos x hx).le
      exact fun x hx ↦ closure_minimal hsub_int hclosed_set (hcl hx)
    let W₀ : Set E := interior P.support ∩ Metric.openVoronoiCell (Set.range a) (a i)
    have hW₀_open : IsOpen W₀ :=
      isOpen_interior.inter (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) (a i))
    have hW₀_ne : W₀.Nonempty := by
      obtain ⟨z, hz_int⟩ := hne
      have hW_open : IsOpen (Metric.openVoronoiCell (Set.range a) (a i)) :=
        Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) (a i)
      have hW_nhds : Metric.openVoronoiCell (Set.range a) (a i) ∈ 𝓝 (a i) :=
        hW_open.mem_nhds (Metric.self_mem_openVoronoiCell (Set.range a) (a i))
      obtain ⟨s, hs_pos, hs_le, hs_W⟩ :=
        exists_pos_le_one_convexCombo_mem_nhds (w := z) hW_nhds
      have hs_eq : a i + s • (z - a i) = s • z + (1 - s) • a i := by module
      exact ⟨a i + s • (z - a i),
        hconv.add_smul_sub_mem_interior hai_supp hz_int ⟨hs_pos, hs_le⟩, hs_eq ▸ hs_W⟩
    obtain ⟨w₀, hw₀⟩ := hW₀_ne
    have hW₀_pos : 0 < P W₀ := by
      have hw₀_supp : w₀ ∈ P.support := interior_subset hw₀.1
      rw [Measure.support_eq_forall_isOpen] at hw₀_supp
      exact hw₀_supp W₀ hw₀ hW₀_open
    have hW₀_sub : W₀ ⊆ C (a i) \ {a i} := by
      intro x hx
      refine ⟨?_, fun hx_eq ↦ hai_not_int (hx_eq ▸ hx.1)⟩
      have hsub := hC.openVoronoiCell_subset hai_mem_Γ
      rw [hΓ] at hsub
      exact hsub hx.2
    let B : Set E := C (a i) \ {a i}
    have hB_meas : MeasurableSet B :=
      (hC.measurableSet hai_mem_Γ).diff isClosed_singleton.measurableSet
    let g : E → ℝ := fun x ↦
      ‖x - a i‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a i - x) u
    have hg_zero : ∫ x in B, g x ∂P = 0 := hint_zero u
    have hg_int : IntegrableOn g B P := by
      have hsc := (normDerivIntegrand_isWeakStarScalarlyIntegrable hr
        (ae_gateauxDifferentiableAt_norm_hilbert P (a i)) hInt (C (a i))) u
      simpa only [IntegrableOn, normDerivIntegrand_apply] using hsc
    have hg_nonneg_ae : 0 ≤ᵐ[P.restrict B] g := by
      have hsupp_ae : ∀ᵐ x ∂P, x ∈ P.support := by
        rw [ae_iff]
        exact Measure.measure_compl_support_of_innerRegular
      have hsupp_B : ∀ᵐ x ∂(P.restrict B), x ∈ P.support :=
        ae_mono Measure.restrict_le_self hsupp_ae
      have hmem_B : ∀ᵐ x ∂(P.restrict B), x ∈ B := ae_restrict_mem hB_meas
      filter_upwards [hsupp_B, hmem_B] with x hx_supp hxB
      have hne_ax : a i - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxB.2)
      have hpow_nonneg : 0 ≤ ‖x - a i‖ ^ (r - 1) := Real.rpow_nonneg (norm_nonneg _) _
      have hgd_eq : gateauxDeriv ℝ (norm : E → ℝ) (a i - x) u =
          ‖a i - x‖⁻¹ * ⟪u, a i - x⟫ := by
        rw [gateauxDeriv_norm_hilbert_apply hne_ax, real_inner_comm]
      have hgd_nonneg : 0 ≤ gateauxDeriv ℝ (norm : E → ℝ) (a i - x) u := by
        rw [hgd_eq]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hinner_nonneg x hx_supp)
      exact mul_nonneg hpow_nonneg hgd_nonneg
    have hW₀_supp : W₀ ⊆ Function.support g ∩ B := by
      intro x hxW
      refine ⟨?_, hW₀_sub hxW⟩
      have hx_ne : x ≠ a i := (hW₀_sub hxW).2
      have hne_ax : a i - x ≠ 0 := sub_ne_zero.2 hx_ne.symm
      have hpow_pos : 0 < ‖x - a i‖ ^ (r - 1) :=
        Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx_ne)) _
      have hgd_pos : 0 < gateauxDeriv ℝ (norm : E → ℝ) (a i - x) u := by
        rw [gateauxDeriv_norm_hilbert_apply hne_ax, real_inner_comm]
        exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne_ax)) (hinner_pos x hxW.1)
      exact (mul_pos hpow_pos hgd_pos).ne'
    have hsupp_pos : 0 < P (Function.support g ∩ B) :=
      lt_of_lt_of_le hW₀_pos (measure_mono hW₀_supp)
    have hg_pos : 0 < ∫ x in B, g x ∂P :=
      (setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg_ae hg_int).2 hsupp_pos
    linarith

/-- **Theorem 2.2, part 2 ($r \ge 2$ form)**: in a real Hilbert space $E$, if $\mathrm{supp}(P)$
is convex with nonempty interior, $r \ge 2$, and $G_{r,n}^P$ has a strict local minimum at
$a = (a_1, \dots, a_n)$, then every component $a_i$ belongs to $\mathrm{int}(\mathrm{supp}(P))$
(holding unconditionally for $r \ge 2$, without requiring $P(\{a_i\}) = 0$ when $r > 2$). -/
theorem mem_interior_support_of_isStrictLocalMin_of_two_le {P : Measure E}
    [IsProbabilityMeasure P] [P.InnerRegular] {r : ℝ} (hr : 2 ≤ r) {n : ℕ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (hconv : Convex ℝ P.support) {a : Fin n → E}
    (hmin : IsStrictLocalMin (distortion P r n) a) (hne : (interior P.support).Nonempty)
    (i : Fin n) :
    a i ∈ interior P.support :=
  mem_interior_support_of_isStrictLocalMin (by linarith) hInt hconv hmin
    (fun h ↦ absurd h (by linarith)) hne i

end HilbertLocalMin

/-! ### Non-Degenerate Hilbert-Space Witness on $U([-1, 1])$ -/

section UniformWitness

private lemma intervalIntegral_sub_rpow_right {c d r : ℝ} (hcd : c ≤ d) (hr : 0 < r) :
    ∫ x in c..d, |x - c| ^ r = (d - c) ^ (r + 1) / (r + 1) := by
  have hcongr : ∫ x in c..d, |x - c| ^ r = ∫ x in c..d, (x - c) ^ r := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hcd] at hx
    rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ r) c, sub_self,
    integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]

private lemma intervalIntegral_sub_rpow_left {c d r : ℝ} (hcd : c ≤ d) (hr : 0 < r) :
    ∫ x in c..d, |x - d| ^ r = (d - c) ^ (r + 1) / (r + 1) := by
  have hcongr : ∫ x in c..d, |x - d| ^ r = ∫ x in c..d, (d - x) ^ r := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hcd] at hx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) d, sub_self,
    integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]

private lemma four_mul_half_rpow_lt_sum {t₁ t₂ t₃ t₄ p : ℝ} (hp : 1 < p)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (ht₄ : 0 ≤ t₄)
    (hsum : t₁ + t₂ + t₃ + t₄ = 2)
    (hne : ¬(t₁ = 1 / 2 ∧ t₂ = 1 / 2 ∧ t₃ = 1 / 2 ∧ t₄ = 1 / 2)) :
    4 * (1 / 2 : ℝ) ^ p < t₁ ^ p + t₂ ^ p + t₃ ^ p + t₄ ^ p := by
  let u₁ : ℝ := (t₁ + t₂) / 2
  let u₂ : ℝ := (t₃ + t₄) / 2
  have hu₁_nonneg : 0 ≤ u₁ := div_nonneg (add_nonneg ht₁ ht₂) zero_le_two
  have hu₂_nonneg : 0 ≤ u₂ := div_nonneg (add_nonneg ht₃ ht₄) zero_le_two
  have hconv := (strictConvexOn_rpow hp).convexOn
  have hle1 : u₁ ^ p ≤ (t₁ ^ p + t₂ ^ p) / 2 := by
    have h := hconv.2 (Set.mem_Ici.2 ht₁) (Set.mem_Ici.2 ht₂) one_half_pos.le one_half_pos.le
      (add_halves 1)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂ = u₁ by dsimp [u₁]; ring] at h
    linarith
  have hle2 : u₂ ^ p ≤ (t₃ ^ p + t₄ ^ p) / 2 := by
    have h := hconv.2 (Set.mem_Ici.2 ht₃) (Set.mem_Ici.2 ht₄) one_half_pos.le one_half_pos.le
      (add_halves 1)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * t₃ + (1 / 2 : ℝ) * t₄ = u₂ by dsimp [u₂]; ring] at h
    linarith
  have hle3 : (1 / 2 : ℝ) ^ p ≤ (u₁ ^ p + u₂ ^ p) / 2 := by
    have hu_avg : (1 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₂ = 1 / 2 := by
      dsimp [u₁, u₂]
      linarith
    have h := hconv.2 (Set.mem_Ici.2 hu₁_nonneg) (Set.mem_Ici.2 hu₂_nonneg) one_half_pos.le
      one_half_pos.le (add_halves 1)
    simp only [smul_eq_mul] at h
    rw [hu_avg] at h
    linarith
  by_cases h12 : t₁ = t₂
  · by_cases h34 : t₃ = t₄
    · have hu_ne : u₁ ≠ u₂ := by
        intro hu_eq
        apply hne
        have ht13 : t₁ = t₃ := by
          dsimp [u₁, u₂] at hu_eq
          linarith
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hlt3 : (1 / 2 : ℝ) ^ p < (u₁ ^ p + u₂ ^ p) / 2 := by
        have h := (strictConvexOn_rpow hp).2 (Set.mem_Ici.2 hu₁_nonneg)
          (Set.mem_Ici.2 hu₂_nonneg) hu_ne one_half_pos one_half_pos (add_halves 1)
        simp only [smul_eq_mul] at h
        rw [show (1 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₂ = 1 / 2 by dsimp [u₁, u₂]; linarith] at h
        linarith
      linarith
    · have hlt2 : u₂ ^ p < (t₃ ^ p + t₄ ^ p) / 2 := by
        have h := (strictConvexOn_rpow hp).2 (Set.mem_Ici.2 ht₃) (Set.mem_Ici.2 ht₄) h34
          one_half_pos one_half_pos (add_halves 1)
        simp only [smul_eq_mul] at h
        rw [show (1 / 2 : ℝ) * t₃ + (1 / 2 : ℝ) * t₄ = u₂ by dsimp [u₂]; ring] at h
        linarith
      linarith
  · have hlt1 : u₁ ^ p < (t₁ ^ p + t₂ ^ p) / 2 := by
      have h := (strictConvexOn_rpow hp).2 (Set.mem_Ici.2 ht₁) (Set.mem_Ici.2 ht₂) h12
        one_half_pos one_half_pos (add_halves 1)
      simp only [smul_eq_mul] at h
      rw [show (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂ = u₁ by dsimp [u₁]; ring] at h
      linarith
    linarith

private lemma integral_infDist_uniform_two {r : ℝ} (hr : 0 < r) {b : Fin 2 → ℝ}
    (hb : b ∈ Metric.ball (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) (1 / 4)) :
    ∫ x in (-1 : ℝ)..1, (Metric.infDist x (Set.range b)) ^ r =
      ((b 0 + 1) ^ (r + 1) + ((b 1 - b 0) / 2) ^ (r + 1) + ((b 1 - b 0) / 2) ^ (r + 1) +
        (1 - b 1) ^ (r + 1)) / (r + 1) := by
  have hb0_ball : |b 0 - -(1 / 2)| < 1 / 4 := by
    simpa [Real.dist_eq] using (dist_le_pi_dist b ![-(1 / 2), 1 / 2] 0).trans_lt
      (Metric.mem_ball.1 hb)
  have hb1_ball : |b 1 - 1 / 2| < 1 / 4 := by
    simpa [Real.dist_eq] using (dist_le_pi_dist b ![-(1 / 2), 1 / 2] 1).trans_lt
      (Metric.mem_ball.1 hb)
  have hb0_lo : -1 ≤ b 0 := by linarith [(abs_lt.1 hb0_ball).1]
  have hb0_hi : b 0 < -(1 / 4 : ℝ) := by linarith [(abs_lt.1 hb0_ball).2]
  have hb1_lo : (1 / 4 : ℝ) < b 1 := by linarith [(abs_lt.1 hb1_ball).1]
  have hb1_hi : b 1 ≤ 1 := by linarith [(abs_lt.1 hb1_ball).2]
  let m : ℝ := (b 0 + b 1) / 2
  have hbm₀ : b 0 ≤ m := by dsimp [m]; linarith
  have hbm₁ : m ≤ b 1 := by dsimp [m]; linarith
  have hcont_inf : Continuous (fun x : ℝ ↦ (Metric.infDist x (Set.range b)) ^ r) :=
    (Metric.continuous_infDist_pt (Set.range b)).rpow_const fun _ ↦ Or.inr hr.le
  have hcont_abs0 : Continuous (fun x : ℝ ↦ |x - b 0| ^ r) :=
    ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hr.le
  have hcont_abs1 : Continuous (fun x : ℝ ↦ |x - b 1| ^ r) :=
    ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hr.le
  have hsplit_main :
      ∫ x in (-1 : ℝ)..1, (Metric.infDist x (Set.range b)) ^ r =
        (∫ x in (-1 : ℝ)..m, (Metric.infDist x (Set.range b)) ^ r) +
          ∫ x in m..1, (Metric.infDist x (Set.range b)) ^ r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_inf.intervalIntegrable (-1) m) (hcont_inf.intervalIntegrable m 1)).symm
  have hleft_congr :
      ∫ x in (-1 : ℝ)..m, (Metric.infDist x (Set.range b)) ^ r =
        ∫ x in (-1 : ℝ)..m, |x - b 0| ^ r := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hinf_eq : Metric.infDist x (Set.range b) = |x - b 0| := by
      refine le_antisymm ?_ ((Metric.le_infDist ⟨b 0, Set.mem_range_self 0⟩).2 ?_)
      · rw [← Real.dist_eq]
        exact Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)
      · rintro _ ⟨k, rfl⟩
        rw [Real.dist_eq]
        fin_cases k
        · exact le_rfl
        · dsimp [m] at hx ⊢
          rcases le_total x (b 0) with hx0 | hx0
          · rw [abs_of_nonpos (sub_nonpos.2 hx0), abs_of_nonpos (sub_nonpos.2 (by linarith))]
            linarith
          · rw [abs_of_nonneg (sub_nonneg.2 hx0), abs_of_nonpos (sub_nonpos.2 (by linarith [hx.2]))]
            linarith [hx.2]
    rw [hinf_eq]
  have hright_congr :
      ∫ x in m..1, (Metric.infDist x (Set.range b)) ^ r =
        ∫ x in m..1, |x - b 1| ^ r := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hinf_eq : Metric.infDist x (Set.range b) = |x - b 1| := by
      refine le_antisymm ?_ ((Metric.le_infDist ⟨b 1, Set.mem_range_self 1⟩).2 ?_)
      · rw [← Real.dist_eq]
        exact Metric.infDist_le_dist_of_mem (Set.mem_range_self 1)
      · rintro _ ⟨k, rfl⟩
        rw [Real.dist_eq]
        fin_cases k
        · dsimp [m] at hx ⊢
          rcases le_total x (b 1) with hx1 | hx1
          · rw [abs_of_nonpos (sub_nonpos.2 hx1), abs_of_nonneg (sub_nonneg.2 (by linarith [hx.1]))]
            linarith [hx.1]
          · rw [abs_of_nonneg (sub_nonneg.2 hx1), abs_of_nonneg (sub_nonneg.2 (by linarith))]
            linarith
        · exact le_rfl
    rw [hinf_eq]
  have hsplit_left :
      ∫ x in (-1 : ℝ)..m, |x - b 0| ^ r =
        (∫ x in (-1 : ℝ)..b 0, |x - b 0| ^ r) + ∫ x in b 0..m, |x - b 0| ^ r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs0.intervalIntegrable (-1) (b 0)) (hcont_abs0.intervalIntegrable (b 0) m)).symm
  have hsplit_right :
      ∫ x in m..1, |x - b 1| ^ r =
        (∫ x in m..b 1, |x - b 1| ^ r) + ∫ x in b 1..1, |x - b 1| ^ r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs1.intervalIntegrable m (b 1)) (hcont_abs1.intervalIntegrable (b 1) 1)).symm
  rw [hsplit_main, hleft_congr, hright_congr, hsplit_left, hsplit_right,
    intervalIntegral_sub_rpow_left hb0_lo hr, intervalIntegral_sub_rpow_right hbm₀ hr,
    intervalIntegral_sub_rpow_left hbm₁ hr, intervalIntegral_sub_rpow_right hb1_hi hr]
  have hm0 : m - b 0 = (b 1 - b 0) / 2 := by dsimp [m]; ring
  have hm1 : b 1 - m = (b 1 - b 0) / 2 := by dsimp [m]; ring
  rw [hm0, hm1, sub_neg_eq_add]
  ring

/-- Concrete Hilbert-space strict local minimum witness on $\mathbb{R}$: for
$P = U([-1, 1])$ and every $r > 0$, $(-(1 / 2), 1 / 2)$ is a strict local minimum of
$G_{r,2}^P$. -/
theorem isStrictLocalMin_uniform_neg_one_one_half {r : ℝ} (hr : 0 < r) :
    IsStrictLocalMin (distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 2)
      ![-(1 / 2), 1 / 2] := by
  let a : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
  rw [isStrictLocalMin_iff]
  refine Metric.eventually_nhds_iff_ball.2 ⟨1 / 4, by norm_num, fun b hb hne ↦ ?_⟩
  have ha_mem : a ∈ Metric.ball a (1 / 4) := Metric.mem_ball_self (by norm_num)
  have hInt_b := integral_infDist_uniform_two hr hb
  have hInt_a := integral_infDist_uniform_two hr ha_mem
  have ha0 : a 0 = -(1 / 2) := by simp [a]
  have ha1 : a 1 = 1 / 2 := by simp [a]
  have hb0_ball : |b 0 - -(1 / 2)| < 1 / 4 := by
    simpa [a, Real.dist_eq] using (dist_le_pi_dist b a 0).trans_lt (Metric.mem_ball.1 hb)
  have hb1_ball : |b 1 - 1 / 2| < 1 / 4 := by
    simpa [a, Real.dist_eq] using (dist_le_pi_dist b a 1).trans_lt (Metric.mem_ball.1 hb)
  have ht₁_nonneg : 0 ≤ b 0 + 1 := by linarith [(abs_lt.1 hb0_ball).1]
  have ht₂_nonneg : 0 ≤ (b 1 - b 0) / 2 := by
    linarith [(abs_lt.1 hb0_ball).2, (abs_lt.1 hb1_ball).1]
  have ht₄_nonneg : 0 ≤ 1 - b 1 := by linarith [(abs_lt.1 hb1_ball).2]
  have hsum_t : (b 0 + 1) + (b 1 - b 0) / 2 + (b 1 - b 0) / 2 + (1 - b 1) = 2 := by ring
  have hne_t : ¬(b 0 + 1 = 1 / 2 ∧ (b 1 - b 0) / 2 = 1 / 2 ∧
      (b 1 - b 0) / 2 = 1 / 2 ∧ 1 - b 1 = 1 / 2) := by
    rintro ⟨ht1, _, _, ht4⟩
    apply hne
    ext k
    fin_cases k
    · simpa [a] using (by linarith : b 0 = -(1 / 2))
    · simpa [a] using (by linarith : b 1 = 1 / 2)
  have hlt_sum := four_mul_half_rpow_lt_sum (by linarith : 1 < r + 1)
    ht₁_nonneg ht₂_nonneg ht₂_nonneg ht₄_nonneg hsum_t hne_t
  have hInt_lt :
      ∫ x in (-1 : ℝ)..1, (Metric.infDist x (Set.range a)) ^ r <
        ∫ x in (-1 : ℝ)..1, (Metric.infDist x (Set.range b)) ^ r := by
    rw [hInt_a, hInt_b, ha0, ha1]
    have ha_simp : (-(1 / 2) + 1 : ℝ) ^ (r + 1) + ((1 / 2 - -(1 / 2)) / 2) ^ (r + 1) +
        ((1 / 2 - -(1 / 2)) / 2) ^ (r + 1) + (1 - 1 / 2) ^ (r + 1) =
        4 * (1 / 2 : ℝ) ^ (r + 1) := by
      have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      have hdiff : ((1 / 2 : ℝ) - -(1 / 2)) / 2 = 1 / 2 := by norm_num
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf, hdiff, hsub]
      ring
    rw [ha_simp]
    exact div_lt_div_of_pos_right hlt_sum (by linarith)
  simp only [distortion_def,
    TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  exact mul_lt_mul_of_pos_left hInt_lt (by norm_num)

/-- Joint intended-domain satisfiability witness for Theorem 2.2: for $P = U([-1, 1])$ on
$\mathbb{R}$ and any $r \ge 1$, the strict local minimum `![-(1 / 2), 1 / 2]` satisfies all
hypotheses of Theorem 2.2 (convex support with nonempty interior, finite $r$-th moment, and zero
point masses at the grid points), so its components lie in $\mathrm{int}(\mathrm{supp}(P))$ and
$\{-(1 / 2), 1 / 2\}$ is an $L^r$-stationary, $P$-admissible $2$-quantizer. -/
theorem hilbert_uniform_neg_one_one_half_witness {r : ℝ} (hr : 1 ≤ r) :
    (∀ i : Fin 2, (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) i ∈
        interior (TauCeti.Probability.uniformMeasure (-1) 1).support) ∧
      IsStationaryQuantizer (TauCeti.Probability.uniformMeasure (-1) 1) r 2
        {-(1 / 2 : ℝ), 1 / 2} ∧
      IsAdmissibleTuple (TauCeti.Probability.uniformMeasure (-1) 1) ![-(1 / 2), 1 / 2] := by
  let P := TauCeti.Probability.uniformMeasure (-1) 1
  let a : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
  have : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hInt : Integrable (fun x : ℝ ↦ ‖x‖ ^ r) P := by
    refine TauCeti.Probability.integrable_uniformMeasure ?_
    have hcont : Continuous (fun x : ℝ ↦ ‖x‖ ^ r) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hr_pos.le
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsupp : P.support = Set.Icc (-1) 1 :=
    TauCeti.Probability.support_uniformMeasure (by norm_num)
  have hconv : Convex ℝ P.support := by
    rw [hsupp]
    exact convex_Icc (-1) 1
  have hne : (interior P.support).Nonempty := by
    rw [hsupp, interior_Icc]
    exact ⟨0, by norm_num, by norm_num⟩
  have hmin : IsStrictLocalMin (distortion P r 2) a :=
    isStrictLocalMin_uniform_neg_one_one_half hr_pos
  have hr1 : r = 1 → ∀ i : Fin 2, P {a i} = 0 := by
    intro _ i
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
  have hrange : (({-(1 / 2 : ℝ), 1 / 2} : Finset ℝ) : Set ℝ) = Set.range a := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, a]
    constructor <;> rintro (rfl | rfl) <;> simp
  exact ⟨mem_interior_support_of_isStrictLocalMin hr hInt hconv hmin hr1 hne,
    isStationaryQuantizer_of_isStrictLocalMin hr (by norm_num) (Or.inr inferInstance) hInt hconv
      hrange hmin hr1,
    isAdmissibleTuple_of_isStrictLocalMin hr (by norm_num) (Or.inr inferInstance) hInt hconv hmin
      hr1⟩

end UniformWitness

end Papers.arxiv_2504_08681
