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

public import Papers.arxiv_2504_08681.Stationarity
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local Minima of $L^r$-Distortion Functions in Banach Spaces

This module formalizes Theorem 2.1 (`thm:1.3.4`) and the accompanying $U([-1, 1])$ non-strict local
minimum examples (compiled `main.tex` lines 209–271) of Harald Luschgy and Gilles Pagès,
*Locally Optimal Functional Quantization* (`arXiv:2504.08681`).

## Main declarations

- `Papers.arxiv_2504_08681.IsStrictLocalMin`:
  predicate asserting that $f$ attains a strict local minimum at $a$.
- `Papers.arxiv_2504_08681.injective_of_isLocalMin_of_accPt_support`:
  Theorem 2.1(a), part 1 — every local minimum of $G_{r,n}^P$ ($r > 0$) whose components are
  non-isolated points of $\mathrm{supp}(P)$ has pairwise distinct components.
- `Papers.arxiv_2504_08681.distortion_one_le_cond_of_isLocalMin_of_accPt_support`,
  `Papers.arxiv_2504_08681.isOptimalQuantizer_singleton_cond_of_isLocalMin_of_accPt_support`,
  `Papers.arxiv_2504_08681.forall_distortion_one_le_iff_isOptimalQuantizer_singleton`:
  Theorem 2.1(a), part 2 — for $r \ge 1$, every component $a_i$ is a $1$-point $L^r$-optimal
  quantizer for $P(\cdot \mid C)$ whenever $W_{a_i}(\Gamma) \subseteq C \subseteq V_{a_i}(\Gamma)$.
- `Papers.arxiv_2504_08681.isStationaryQuantizer_of_isLocalMin_of_accPt_support`:
  Theorem 2.1(b), part 1 — for $r \ge 1$ under $P$-a.e. Gâteaux differentiability of the norm (and
  $P(\{a_i\}) = 0$ for all $i$ when $r = 1$), $\Gamma = \mathrm{range}(a)$ is an $L^r$-stationary
  $n$-quantizer for $P$.
- `Papers.arxiv_2504_08681.isAdmissible_of_isLocalMin_of_strictConvexSpace`,
  `Papers.arxiv_2504_08681.isAdmissibleTuple_of_isLocalMin_of_strictConvexSpace`:
  Theorem 2.1(b), part 2 — if $E$ is strictly convex, then $\Gamma = \mathrm{range}(a)$ (and the
  tuple $a$) is $P$-admissible.
- `Papers.arxiv_2504_08681.isLocalMin_uniform_neg_one_one_two`,
  `Papers.arxiv_2504_08681.not_isStrictLocalMin_uniform_neg_one_one_two`,
  `Papers.arxiv_2504_08681.isLocalMin_uniform_neg_one_one_three`,
  `Papers.arxiv_2504_08681.not_isStrictLocalMin_uniform_neg_one_one_three`:
  non-strict local minimizers $(0, 3)$ ($n = 2$) and $(0, 3, 3)$ ($n = 3$) of
  $G_{r,n}^{U([-1, 1])}$ for every $r > 0$, illustrating components outside $\mathrm{supp}(P)$
  and repeated components.

## Source correspondence

- `main.tex` (`arXiv:2504.08681`, compiled lines 209–271):
  - Theorem 2.1 part `(a)`:
    `injective_of_isLocalMin_of_accPt_support`,
    `distortion_one_le_cond_of_isLocalMin_of_accPt_support`,
    `isOptimalQuantizer_singleton_cond_of_isLocalMin_of_accPt_support`,
    `forall_distortion_one_le_iff_isOptimalQuantizer_singleton`.
  - Theorem 2.1 part `(b)`:
    `isStationaryQuantizer_of_isLocalMin_of_accPt_support`,
    `isAdmissible_of_isLocalMin_of_strictConvexSpace`,
    `isAdmissibleTuple_of_isLocalMin_of_strictConvexSpace`.
  - Non-strict local minimizers for $U([-1, 1])$ (compiled line 270):
    `isLocalMin_uniform_neg_one_one_two`, `not_isStrictLocalMin_uniform_neg_one_one_two`,
    `isLocalMin_uniform_neg_one_one_three`, `not_isStrictLocalMin_uniform_neg_one_one_three`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_08681

/-! ### Strict Local Minima -/

section StrictLocalMin

/-- Predicate asserting that `f : α → β` attains a strict local minimum at `a : α`:
$f(a) < f(x)$ for all $x \ne a$ in some neighborhood of $a$. -/
def IsStrictLocalMin {α β : Type*} [TopologicalSpace α] [Preorder β] (f : α → β) (a : α) :
    Prop :=
  ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x

/-- Definitional unfolding of `IsStrictLocalMin`. -/
lemma isStrictLocalMin_def {α β : Type*} [TopologicalSpace α] [Preorder β] (f : α → β) (a : α) :
    IsStrictLocalMin f a = ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by
  rfl

/-- Characterization of `IsStrictLocalMin`. -/
@[simp, grind =]
lemma isStrictLocalMin_iff {α β : Type*} [TopologicalSpace α] [Preorder β] {f : α → β} {a : α} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by
  exact Iff.rfl

/-- Punctured-neighborhood characterization of `IsStrictLocalMin`. -/
lemma isStrictLocalMin_iff_nhdsNE {α β : Type*} [TopologicalSpace α] [Preorder β] {f : α → β}
    {a : α} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝[≠] a, f a < f x := by
  rw [isStrictLocalMin_iff, eventually_nhdsWithin_iff]
  rfl

/-- Every strict local minimum is a local minimum. -/
theorem IsStrictLocalMin.isLocalMin {α β : Type*} [TopologicalSpace α] [Preorder β] {f : α → β}
    {a : α} (h : IsStrictLocalMin f a) :
    IsLocalMin f a := by
  filter_upwards [h] with x hx
  rcases eq_or_ne x a with rfl | hne
  · exact le_rfl
  · exact (hx hne).le

end StrictLocalMin

/-! ### Theorem 2.1: Banach-Space Local Minima -/

section BanachLocalMin

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

private lemma mem_support_of_accPt_support {P : Measure E} {x : E}
    (hx : AccPt x (𝓟 P.support)) : x ∈ P.support :=
  isClosed_iff_accPt.1 Measure.isClosed_support x hx

private lemma measure_pos_of_mem_support_of_isOpen {P : Measure E} {x : E}
    (hx : x ∈ P.support) {U : Set E} (hU_open : IsOpen U) (hxU : x ∈ U) : 0 < P U := by
  rw [Measure.support_eq_forall_isOpen] at hx
  exact hx U hxU hU_open

private lemma measurableSet_singleton_of_opensMeasurable [OpensMeasurableSpace E] (x : E) :
    MeasurableSet ({x} : Set E) :=
  isClosed_singleton.measurableSet

private lemma integrable_rpow_cond_of_integrable {P : Measure E} {r : ℝ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {C : Set E} (hC : 0 < P C) :
    Integrable (fun x : E ↦ ‖x‖ ^ r) P[|C] := by
  rw [ProbabilityTheory.cond]
  exact hInt.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hC.ne')

private lemma integral_infDist_lt_of_openVoronoiCell_pos [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) {Γ : Finset E} (hΓ : Γ.Nonempty) {c : E}
    (hc : c ∉ Γ) (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (hpos : 0 < P (Metric.openVoronoiCell (insert c (Γ : Set E)) c)) :
    ∫ x, (Metric.infDist x (insert c (Γ : Set E))) ^ r ∂P <
      ∫ x, (Metric.infDist x (Γ : Set E)) ^ r ∂P := by
  classical
  let W : Set E := Metric.openVoronoiCell (insert c (Γ : Set E)) c
  let Γ₁ : Finset E := insert c Γ
  have hΓ₁_ne : Γ₁.Nonempty := ⟨c, Finset.mem_insert_self c Γ⟩
  have hΓ₁_coe : (Γ₁ : Set E) = insert c (Γ : Set E) := Finset.coe_insert c Γ
  have hInt₀ : Integrable (fun x : E ↦ (Metric.infDist x (Γ : Set E)) ^ r) P :=
    integrable_infDist_rpow_of_integrable hr hΓ hInt
  have hInt₁ : Integrable (fun x : E ↦ (Metric.infDist x (insert c (Γ : Set E))) ^ r) P := by
    rw [← hΓ₁_coe]
    exact integrable_infDist_rpow_of_integrable hr hΓ₁_ne hInt
  have hdiff_int : Integrable
      (fun x : E ↦ (Metric.infDist x (Γ : Set E)) ^ r -
        (Metric.infDist x (insert c (Γ : Set E))) ^ r) P :=
    hInt₀.sub hInt₁
  have hnonneg : ∀ x : E,
      0 ≤ (Metric.infDist x (Γ : Set E)) ^ r -
        (Metric.infDist x (insert c (Γ : Set E))) ^ r := by
    intro x
    refine sub_nonneg.2 (Real.rpow_le_rpow Metric.infDist_nonneg ?_ hr.le)
    exact Metric.infDist_le_infDist_of_subset (Set.subset_insert c (Γ : Set E)) hΓ
  have hlt_W : ∀ x ∈ W,
      0 < (Metric.infDist x (Γ : Set E)) ^ r -
        (Metric.infDist x (insert c (Γ : Set E))) ^ r := by
    intro x hxW
    have hinf_eq : Metric.infDist x (insert c (Γ : Set E)) = dist x c := by
      refine (Metric.dist_eq_infDist_of_mem_voronoiCell (Set.mem_insert c (Γ : Set E)) ?_).symm
      exact Metric.openVoronoiCell_subset_voronoiCell (insert c (Γ : Set E)) c hxW
    obtain ⟨y₀, hy₀, hy₀_min⟩ := (Γ.finite_toSet.isCompact).exists_infDist_eq_dist hΓ x
    have hy₀_ne : y₀ ≠ c := fun h ↦ hc (h ▸ hy₀)
    have hdist_lt : Metric.infDist x (insert c (Γ : Set E)) < Metric.infDist x (Γ : Set E) := by
      rw [hinf_eq, hy₀_min]
      exact (Metric.mem_openVoronoiCell_iff.1 hxW) y₀ (Set.mem_insert_of_mem c hy₀) hy₀_ne
    exact sub_pos.2 (Real.rpow_lt_rpow Metric.infDist_nonneg hdist_lt hr)
  have hsupp_pos :
      0 < P (Function.support (fun x : E ↦
        (Metric.infDist x (Γ : Set E)) ^ r -
          (Metric.infDist x (insert c (Γ : Set E))) ^ r)) := by
    refine lt_of_lt_of_le hpos (measure_mono fun x hxW ↦ ?_)
    exact (hlt_W x hxW).ne'
  have hpos_int :
      0 < ∫ x, ((Metric.infDist x (Γ : Set E)) ^ r -
        (Metric.infDist x (insert c (Γ : Set E))) ^ r) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg) hdiff_int]
    exact hsupp_pos
  rw [integral_sub hInt₀ hInt₁, sub_pos] at hpos_int
  exact hpos_int

/-- **Theorem 2.1(a), part 1**: Every local minimum of $G_{r,n}^P$ ($r > 0$) whose components are
non-isolated points of $\mathrm{supp}(P)$ has pairwise distinct components. -/
theorem injective_of_isLocalMin_of_accPt_support [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E}
    (hmin : IsLocalMin (distortion P r n) a) (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support)) :
    Function.Injective a := by
  classical
  by_contra hnot
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 hmin
  let Γ : Finset E := Finset.univ.image a
  have hΓ_ne : Γ.Nonempty := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  have hΓ_coe : (Γ : Set E) = Set.range a := by simp [Γ]
  let S : Set E := ((Γ : Set E) \ {a i})ᶜ
  have hS_open : IsOpen S :=
    (Γ.finite_toSet.sdiff (t := {a i})).isClosed.isOpen_compl
  have ha_mem_S : a i ∈ S := by simp [S]
  let U : Set E := Metric.ball (a i) ε ∩ S
  have hU_nhds : U ∈ 𝓝 (a i) :=
    (Metric.isOpen_ball.inter hS_open).mem_nhds ⟨Metric.mem_ball_self hε_pos, ha_mem_S⟩
  obtain ⟨c, ⟨hcU, hc_supp⟩, hc_ne⟩ := (accPt_iff_nhds.1 (hacc i)) U hU_nhds
  have hc_ball : c ∈ Metric.ball (a i) ε := hcU.1
  have hc_S : c ∈ S := hcU.2
  have hc_not_Γ : c ∉ Γ := by
    intro hcΓ
    exact hc_S ⟨hcΓ, hc_ne⟩
  let a' : Fin n → E := Function.update a i c
  have ha'_ball : a' ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simpa [a'] using Metric.mem_ball.1 hc_ball
    · simpa [a', hki] using hε_pos
  have hle : distortion P r n a ≤ distortion P r n a' := hε a' ha'_ball
  have hrange_a' : Set.range a' = insert c (Γ : Set E) := by
    rw [hΓ_coe]
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      rcases eq_or_ne k i with rfl | hki
      · simp [a']
      · exact Set.mem_insert_of_mem c ⟨k, by simp [a', hki]⟩
    · intro hy
      rcases hy with rfl | ⟨k, rfl⟩
      · exact ⟨i, by simp [a']⟩
      · rcases eq_or_ne k i with rfl | hki
        · exact ⟨j, by simp [a', hij_ne.symm, hij_eq]⟩
        · exact ⟨k, by simp [a', hki]⟩
  have hpos_W : 0 < P (Metric.openVoronoiCell (insert c (Γ : Set E)) c) := by
    refine measure_pos_of_mem_support_of_isOpen hc_supp ?_ (Metric.self_mem_openVoronoiCell _ c)
    rw [← Finset.coe_insert]
    exact Metric.isOpen_openVoronoiCell_of_finite (insert c Γ).finite_toSet c
  have hlt : distortion P r n a' < distortion P r n a := by
    rw [distortion_def, distortion_def, hrange_a', ← hΓ_coe]
    exact integral_infDist_lt_of_openVoronoiCell_pos hr hΓ_ne hc_not_Γ hInt hpos_W
  exact hlt.not_ge hle

/-- **Theorem 2.1(a), part 2** (distortion form): for $r \ge 1$, every component $a_i$ of a local
minimum $a$ with components in non-isolated points of $\mathrm{supp}(P)$ minimizes the $1$-point
$L^r$-distortion of $P(\cdot \mid C)$ for every Borel set
$W_{a_i}(\mathrm{range}(a)) \subseteq C \subseteq V_{a_i}(\mathrm{range}(a))$. -/
theorem distortion_one_le_cond_of_isLocalMin_of_accPt_support [NormedSpace ℝ E]
    [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E}
    (hmin : IsLocalMin (distortion P r n) a) (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support))
    {i : Fin n} {C : Set E} (hC_meas : MeasurableSet C)
    (hW : Metric.openVoronoiCell (Set.range a) (a i) ⊆ C)
    (hV : C ⊆ Metric.voronoiCell (Set.range a) (a i)) (y : E) :
    distortion P[|C] r 1 (fun _ ↦ a i) ≤ distortion P[|C] r 1 (fun _ ↦ y) := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ha_inj : Function.Injective a :=
    injective_of_isLocalMin_of_accPt_support hr_pos hInt hmin hacc
  let Γ : Finset E := Finset.univ.image a
  have hΓ_coe : (Γ : Set E) = Set.range a := by simp [Γ]
  have hai_mem : a i ∈ Γ := by
    rw [← Finset.mem_coe, hΓ_coe]
    exact Set.mem_range_self i
  have hC_pos : 0 < P C := by
    refine lt_of_lt_of_le ?_ (measure_mono hW)
    exact measure_pos_of_mem_support_of_isOpen (mem_support_of_accPt_support (hacc i))
      (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) (a i))
      (Metric.self_mem_openVoronoiCell _ (a i))
  have hC_ne_top : P C ≠ ⊤ := measure_ne_top P C
  have : IsProbabilityMeasure P[|C] := ProbabilityTheory.cond_isProbabilityMeasure hC_pos.ne'
  by_contra! hlt
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 hmin
  have hcont : Continuous (fun s : ℝ ↦ s • y + (1 - s) • a i) := by fun_prop
  have htend : Tendsto (fun s : ℝ ↦ s • y + (1 - s) • a i) (𝓝 (0 : ℝ)) (𝓝 (a i)) :=
    hcont.tendsto' 0 (a i) (by simp)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (Metric.tendsto_nhds.1 htend ε hε_pos)
  let s : ℝ := min 1 (δ / 2)
  have hs_pos : 0 < s := lt_min zero_lt_one (half_pos hδ_pos)
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_lt_δ : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let ys : E := s • y + (1 - s) • a i
  have hys_ball : ys ∈ Metric.ball (a i) ε := hδ s hs_lt_δ
  have hIntQ : Integrable (fun x : E ↦ ‖x‖ ^ r) P[|C] :=
    integrable_rpow_cond_of_integrable hInt hC_pos
  have hconv := convexOn_distortion_one hr hIntQ
  have hcombo :
      (fun _ : Fin 1 ↦ ys) = s • (fun _ : Fin 1 ↦ y) + (1 - s) • (fun _ : Fin 1 ↦ a i) := by
    ext _
    simp [ys]
  have hconv_le :
      distortion P[|C] r 1 (fun _ ↦ ys) ≤
        s * distortion P[|C] r 1 (fun _ ↦ y) +
          (1 - s) * distortion P[|C] r 1 (fun _ ↦ a i) := by
    rw [hcombo]
    simpa only [smul_eq_mul] using
      hconv.2 (Set.mem_univ (fun _ ↦ y)) (Set.mem_univ (fun _ ↦ a i))
        hs_pos.le (sub_nonneg.2 hs_le_one) (add_sub_cancel s 1)
  have hdist_Q_lt :
      distortion P[|C] r 1 (fun _ ↦ ys) < distortion P[|C] r 1 (fun _ ↦ a i) := by
    refine hconv_le.trans_lt ?_
    nlinarith [hlt, hs_pos]
  have hset_lt : ∫ x in C, ‖x - ys‖ ^ r ∂P < ∫ x in C, ‖x - a i‖ ^ r ∂P := by
    simp only [distortion_eq_integral_norm_sub_rpow_one] at hdist_Q_lt
    rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure] at hdist_Q_lt
    have hcoeff : 0 < (P C)⁻¹.toReal := by
      rw [ENNReal.toReal_inv]
      exact inv_pos.2 (ENNReal.toReal_pos hC_pos.ne' hC_ne_top)
    exact lt_of_mul_lt_mul_left hdist_Q_lt hcoeff.le
  obtain ⟨Cfam, hCfam, hCfam_i⟩ :=
    exists_isVoronoiPartition_with_cell Γ hai_mem hC_meas (hΓ_coe ▸ hW) (hΓ_coe ▸ hV)
  rw [hΓ_coe] at hCfam
  let b : Fin n → E := Function.update a i ys
  have hb_ball : b ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simpa [b] using Metric.mem_ball.1 hys_ball
    · simpa [b, hki] using hε_pos
  have hmin_le : distortion P r n a ≤ distortion P r n b := hε b hb_ball
  let Γb : Finset E := Finset.univ.image b
  have hΓb_ne : Γb.Nonempty := ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩
  have hΓb_coe : (Γb : Set E) = Set.range b := by simp [Γb]
  let Γa : Finset E := Finset.univ.image a
  have hΓa_ne : Γa.Nonempty := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  have hΓa_coe : (Γa : Set E) = Set.range a := by simp [Γa]
  have hInt_b : Integrable (fun x : E ↦ (Metric.infDist x (Set.range b)) ^ r) P := by
    rw [← hΓb_coe]
    exact integrable_infDist_rpow_of_integrable hr_pos hΓb_ne hInt
  have hInt_a : Integrable (fun x : E ↦ (Metric.infDist x (Set.range a)) ^ r) P := by
    rw [← hΓa_coe]
    exact integrable_infDist_rpow_of_integrable hr_pos hΓa_ne hInt
  have hmeas_C : ∀ j : Fin n, MeasurableSet (Cfam (a j)) := fun j ↦
    hCfam.measurableSet (Set.mem_range_self j)
  have hdisj_C : Pairwise (Function.onFun Disjoint fun j : Fin n ↦ Cfam (a j)) := fun j₁ j₂ hj ↦
    hCfam.pairwiseDisjoint (Set.mem_range_self j₁) (Set.mem_range_self j₂) (ha_inj.ne hj)
  have hcov_C : (⋃ j : Fin n, Cfam (a j)) = Set.univ := by
    rw [← hCfam.iUnion_eq_univ]
    ext x
    simp
  have hsplit_b : distortion P r n b =
      ∑ j : Fin n, ∫ x in Cfam (a j), (Metric.infDist x (Set.range b)) ^ r ∂P := by
    rw [distortion_def, ← setIntegral_univ, ← hcov_C]
    exact integral_iUnion_fintype hmeas_C hdisj_C fun j ↦ hInt_b.integrableOn
  have hsplit_a : distortion P r n a =
      ∑ j : Fin n, ∫ x in Cfam (a j), (Metric.infDist x (Set.range a)) ^ r ∂P := by
    rw [distortion_def, ← setIntegral_univ, ← hcov_C]
    exact integral_iUnion_fintype hmeas_C hdisj_C fun j ↦ hInt_a.integrableOn
  have hterm_le : ∀ j : Fin n, j ≠ i →
      ∫ x in Cfam (a j), (Metric.infDist x (Set.range b)) ^ r ∂P ≤
        ∫ x in Cfam (a j), (Metric.infDist x (Set.range a)) ^ r ∂P := by
    intro j hji
    refine setIntegral_mono_on hInt_b.integrableOn hInt_a.integrableOn (hmeas_C j) fun x hx ↦ ?_
    have hinf_a : Metric.infDist x (Set.range a) = ‖x - a j‖ := by
      rw [← dist_eq_norm]
      exact (Metric.dist_eq_infDist_of_mem_voronoiCell (Set.mem_range_self j)
        (hCfam.subset_voronoiCell (Set.mem_range_self j) hx)).symm
    have hinf_b : Metric.infDist x (Set.range b) ≤ ‖x - a j‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨j, by simp [b, hji]⟩
    rw [hinf_a]
    exact Real.rpow_le_rpow Metric.infDist_nonneg hinf_b hr_pos.le
  have hterm_i_lt :
      ∫ x in Cfam (a i), (Metric.infDist x (Set.range b)) ^ r ∂P <
        ∫ x in Cfam (a i), (Metric.infDist x (Set.range a)) ^ r ∂P := by
    have hInt_ys : IntegrableOn (fun x : E ↦ ‖x - ys‖ ^ r) C P :=
      (integrable_norm_sub_rpow_of_integrable hr_pos hInt ys).integrableOn
    have hle_b : ∫ x in Cfam (a i), (Metric.infDist x (Set.range b)) ^ r ∂P ≤
        ∫ x in C, ‖x - ys‖ ^ r ∂P := by
      rw [hCfam_i]
      refine setIntegral_mono_on hInt_b.integrableOn hInt_ys hC_meas fun x _ ↦ ?_
      refine Real.rpow_le_rpow Metric.infDist_nonneg ?_ hr_pos.le
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨i, by simp [b]⟩
    have heq_a : ∫ x in Cfam (a i), (Metric.infDist x (Set.range a)) ^ r ∂P =
        ∫ x in C, ‖x - a i‖ ^ r ∂P := by
      rw [hCfam_i]
      refine setIntegral_congr_fun hC_meas fun x hx ↦ ?_
      have hinf_a : Metric.infDist x (Set.range a) = ‖x - a i‖ := by
        rw [← dist_eq_norm]
        exact (Metric.dist_eq_infDist_of_mem_voronoiCell (Set.mem_range_self i)
          (hV hx)).symm
      rw [hinf_a]
    linarith [hle_b, hset_lt, heq_a]
  have hsum_lt : distortion P r n b < distortion P r n a := by
    rw [hsplit_b, hsplit_a]
    exact Finset.sum_lt_sum (fun j _ ↦ by
      rcases eq_or_ne j i with rfl | hji
      · exact hterm_i_lt.le
      · exact hterm_le j hji) ⟨i, Finset.mem_univ i, hterm_i_lt⟩
  exact hsum_lt.not_ge hmin_le

/-- Equivalence between $1$-point distortion minimality $y_0 \in \mathrm{argmin}_y G_{r,1}^Q(y)$
and singleton optimal quantizer membership $\{y_0\} \in \mathcal{C}_{r,1}(Q, E)$ for $r > 0$. -/
theorem forall_distortion_one_le_iff_isOptimalQuantizer_singleton {Q : Measure E} {r : ℝ}
    (hr : 0 < r) (y₀ : E) :
    (∀ y : E, distortion Q r 1 (fun _ ↦ y₀) ≤ distortion Q r 1 (fun _ ↦ y)) ↔
      IsOptimalQuantizer Q r 1 ({y₀} : Finset E) := by
  classical
  constructor
  · intro hmin
    refine isOptimalQuantizer_iff.2 ⟨Finset.singleton_nonempty y₀, by simp, ?_⟩
    refine le_antisymm ?_ (quantizationError_le_quantizerError Q r (Finset.singleton_nonempty y₀)
      (by simp))
    rw [quantizationError_def]
    refine le_csInf ⟨quantizerError Q r ({y₀} : Finset E), {y₀}, Finset.singleton_nonempty y₀,
      by simp, rfl⟩ ?_
    rintro _ ⟨Γ, hΓ_ne, hΓ_card, rfl⟩
    have hcard_one : Γ.card = 1 := by
      have hpos : 0 < Γ.card := Finset.card_pos.2 hΓ_ne
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hcard_one
    subst hy
    have hpow : (quantizerError Q r ({y₀} : Finset E)) ^ r ≤
        (quantizerError Q r ({y} : Finset E)) ^ r := by
      have h1 : (quantizerError Q r ({y₀} : Finset E)) ^ r =
          distortion Q r 1 (fun _ ↦ y₀) := by
        rw [distortion_eq_quantizerError_rpow_of_range Q hr.ne']
        ext z; simp [eq_comm]
      have h2 : (quantizerError Q r ({y} : Finset E)) ^ r =
          distortion Q r 1 (fun _ ↦ y) := by
        rw [distortion_eq_quantizerError_rpow_of_range Q hr.ne']
        ext z; simp [eq_comm]
      rw [h1, h2]
      exact hmin y
    calc quantizerError Q r ({y₀} : Finset E)
      _ = ((quantizerError Q r ({y₀} : Finset E)) ^ r) ^ r⁻¹ :=
          (Real.rpow_rpow_inv (quantizerError_nonneg Q r _) hr.ne').symm
      _ ≤ ((quantizerError Q r ({y} : Finset E)) ^ r) ^ r⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (quantizerError_nonneg Q r _) r) hpow
            (inv_nonneg.2 hr.le)
      _ = quantizerError Q r ({y} : Finset E) :=
          Real.rpow_rpow_inv (quantizerError_nonneg Q r _) hr.ne'
  · intro hopt y
    have hle := (isOptimalQuantizer_iff.1 hopt).2.2 ▸
      quantizationError_le_quantizerError Q r (Finset.singleton_nonempty y) (by simp)
    have h1 : distortion Q r 1 (fun _ ↦ y₀) = (quantizerError Q r ({y₀} : Finset E)) ^ r := by
      rw [distortion_eq_quantizerError_rpow_of_range Q hr.ne']
      ext z; simp [eq_comm]
    have h2 : distortion Q r 1 (fun _ ↦ y) = (quantizerError Q r ({y} : Finset E)) ^ r := by
      rw [distortion_eq_quantizerError_rpow_of_range Q hr.ne']
      ext z; simp [eq_comm]
    rw [h1, h2]
    exact Real.rpow_le_rpow (quantizerError_nonneg Q r _) hle hr.le

/-- **Theorem 2.1(a), part 2** (`optimalQuantizers` form): for $r \ge 1$, every component $a_i$
of a local minimum $a$ with components in non-isolated points of $\mathrm{supp}(P)$ yields an
optimal $1$-quantizer $\{a_i\} \in \mathcal{C}_{r,1}(P(\cdot \mid C), E)$. -/
theorem isOptimalQuantizer_singleton_cond_of_isLocalMin_of_accPt_support [NormedSpace ℝ E]
    [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E}
    (hmin : IsLocalMin (distortion P r n) a) (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support))
    {i : Fin n} {C : Set E} (hC_meas : MeasurableSet C)
    (hW : Metric.openVoronoiCell (Set.range a) (a i) ⊆ C)
    (hV : C ⊆ Metric.voronoiCell (Set.range a) (a i)) :
    ({a i} : Finset E) ∈ optimalQuantizers P[|C] r 1 := by
  rw [mem_optimalQuantizers_iff,
    ← forall_distortion_one_le_iff_isOptimalQuantizer_singleton (zero_lt_one.trans_le hr) (a i)]
  exact fun y ↦ distortion_one_le_cond_of_isLocalMin_of_accPt_support hr hInt hmin hacc hC_meas
    hW hV y

private lemma integral_set_normDerivIntegrand_eq_zero_of_isLocalMin [NormedSpace ℝ E]
    [CompleteSpace E] [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    {a : Fin n → E} (hmin : IsLocalMin (distortion P r n) a)
    (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support))
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) {i : Fin n} {C : Set E}
    (hC_meas : MeasurableSet C)
    (hW : Metric.openVoronoiCell (Set.range a) (a i) ⊆ C)
    (hV : C ⊆ Metric.voronoiCell (Set.range a) (a i)) (v : E) :
    ∫ x in C \ {a i}, ‖x - a i‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a i - x) v ∂P = 0 := by
  have hC_pos : 0 < P C := by
    refine lt_of_lt_of_le ?_ (measure_mono hW)
    exact measure_pos_of_mem_support_of_isOpen (mem_support_of_accPt_support (hacc i))
      (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) (a i))
      (Metric.self_mem_openVoronoiCell _ (a i))
  have hC_ne_top : P C ≠ ⊤ := measure_ne_top P C
  let Q : Measure E := P[|C]
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hC_pos.ne'
  have hIntQ : Integrable (fun x : E ↦ ‖x‖ ^ r) Q :=
    integrable_rpow_cond_of_integrable hInt hC_pos
  have hsmoothQ : ∀ᵐ x ∂(Q.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x) := by
    have hrest : Q.restrict {a i}ᶜ = (P C)⁻¹ • (P.restrict C).restrict {a i}ᶜ := by
      rw [show Q = (P C)⁻¹ • P.restrict C from rfl, Measure.restrict_smul]
    rw [hrest]
    have hle : (P.restrict C).restrict {a i}ᶜ ≤ P.restrict {a i}ᶜ :=
      Measure.restrict_mono_measure Measure.restrict_le_self {a i}ᶜ
    exact Measure.ae_smul_measure (ae_mono hle (hsmooth i)) _
  have hr1Q : r = 1 → Q {a i} = 0 := by
    intro h
    rw [show Q = P[|C] from rfl, ProbabilityTheory.cond_apply hC_meas]
    have h0 : P {a i} = 0 := hr1 h i
    rw [measure_mono_null Set.inter_subset_right h0, mul_zero]
  have hderiv := hasGateauxDerivAt_distortion_one_point hr hIntQ (fun _ ↦ a i) hsmoothQ hr1Q
  have hminQ : IsLocalMin (distortion Q r 1) (fun _ ↦ a i) := by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    have hb : b = fun _ : Fin 1 ↦ b 0 := by
      ext j
      rw [Subsingleton.elim j 0]
    rw [hb]
    exact distortion_one_le_cond_of_isLocalMin_of_accPt_support hr hInt hmin hacc hC_meas hW hV
      (b 0)
  have hgrad0 : distortionGrad Q r 1 (fun _ ↦ Set.univ) (fun _ ↦ a i) = 0 :=
    hminQ.hasGateauxDerivAt_eq_zero hderiv
  have h0 := DFunLike.congr_fun hgrad0 (fun _ ↦ v)
  rw [zero_apply, distortionGrad_apply, Fin.sum_univ_one,
    distortionGradComponent_apply] at h0
  have hsc := normDerivIntegrand_isWeakStarScalarlyIntegrable hr hsmoothQ hIntQ Set.univ
  rw [setGelfandIntegral_apply hsc v] at h0
  have hint_Q :
      ∫ x in Set.univ \ {a i}, ‖x - a i‖ ^ (r - 1) *
        gateauxDeriv ℝ (norm : E → ℝ) (a i - x) v ∂Q = 0 := by
    simpa [normDerivIntegrand_apply] using (mul_eq_zero.1 h0).resolve_left
      (zero_lt_one.trans_le hr).ne'
  have hrestrict_eq : Q.restrict (Set.univ \ {a i}) = (P C)⁻¹ • P.restrict (C \ {a i}) := by
    rw [show Q = (P C)⁻¹ • P.restrict C from rfl, Measure.restrict_smul,
      Measure.restrict_restrict
        (MeasurableSet.univ.diff (measurableSet_singleton_of_opensMeasurable (a i)))]
    congr 2
    ext x
    simp [Set.mem_sdiff, and_comm]
  rw [hrestrict_eq, integral_smul_measure] at hint_Q
  have hcoeff : (P C)⁻¹.toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_pos hC_pos.ne' hC_ne_top).ne'
  exact (smul_eq_zero.1 hint_Q).resolve_left hcoeff

/-- **Theorem 2.1(b), part 1**: For $r \ge 1$, under $P$-a.e. Gâteaux differentiability of the norm
(and $P(\{a_i\}) = 0$ for every $i$ when $r = 1$), any local minimum $a$ with $0 < n$ whose
components are non-isolated points of $\mathrm{supp}(P)$ induces an $L^r$-stationary $n$-quantizer
$\Gamma = \mathrm{range}(a)$. -/
theorem isStationaryQuantizer_of_isLocalMin_of_accPt_support [NormedSpace ℝ E] [CompleteSpace E]
    [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E}
    {Γ : Finset E} (hΓ : (Γ : Set E) = Set.range a) (hmin : IsLocalMin (distortion P r n) a)
    (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support))
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) :
    IsStationaryQuantizer P r n Γ := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ha_inj : Function.Injective a :=
    injective_of_isLocalMin_of_accPt_support hr_pos hInt hmin hacc
  let i₀ : Fin n := ⟨0, hn⟩
  have hΓ_ne : Γ.Nonempty := by
    refine ⟨a i₀, ?_⟩
    rw [← Finset.mem_coe, hΓ]
    exact Set.mem_range_self i₀
  have hΓ_card : Γ.card = n := by
    have hΓ_eq : Γ = Finset.univ.image a := by
      rw [← Finset.coe_inj, hΓ, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hΓ_eq, Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
  have hr1_set : r = 1 → P (Γ : Set E) = 0 := by
    intro h
    rw [hΓ, Set.range_eq_iUnion]
    exact measure_iUnion_null fun i ↦ hr1 h i
  have hsmooth_Γ : ∀ b ∈ Γ, ∀ᵐ x ∂(P.restrict {b}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (b - x) := by
    intro b hb
    rw [← Finset.mem_coe, hΓ] at hb
    obtain ⟨i, rfl⟩ := hb
    exact hsmooth i
  rw [isStationaryQuantizer_iff_forall_integral_eq_zero hr n hInt hsmooth_Γ]
  obtain ⟨C, hC⟩ := exists_isVoronoiPartition Γ hΓ_ne
  refine ⟨hΓ_ne, hΓ_card, hr1_set, C, hC, ?_⟩
  intro b hb
  have hb_range : b ∈ Set.range a := by rwa [← hΓ, Finset.mem_coe]
  obtain ⟨i, rfl⟩ := hb_range
  have hC_meas : MeasurableSet (C (a i)) := hC.measurableSet hb
  have hW : Metric.openVoronoiCell (Set.range a) (a i) ⊆ C (a i) := by
    rw [← hΓ]
    exact hC.openVoronoiCell_subset hb
  have hV : C (a i) ⊆ Metric.voronoiCell (Set.range a) (a i) := by
    rw [← hΓ]
    exact hC.subset_voronoiCell hb
  have hC_pos : 0 < P (C (a i)) := by
    refine lt_of_lt_of_le ?_ (measure_mono hW)
    exact measure_pos_of_mem_support_of_isOpen (mem_support_of_accPt_support (hacc i))
      (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) (a i))
      (Metric.self_mem_openVoronoiCell _ (a i))
  refine ⟨hC_pos, fun v ↦ ?_⟩
  exact integral_set_normDerivIntegrand_eq_zero_of_isLocalMin hr hInt hmin hacc hsmooth hr1
    hC_meas hW hV v

omit [MeasurableSpace E] in
private lemma gateauxDeriv_norm_lt_zero_of_strictConvex [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {a₁ a₂ x : E} (hne : a₁ ≠ a₂) (heq : ‖a₁ - x‖ = ‖a₂ - x‖)
    (hdiff : GateauxDifferentiableAt ℝ (norm : E → ℝ) (a₁ - x)) :
    gateauxDeriv ℝ (norm : E → ℝ) (a₁ - x) (a₂ - a₁) < 0 := by
  let u : E := (1 / 2 : ℝ) • (a₁ - x) + (1 / 2 : ℝ) • (a₂ - x)
  have hdiff_ne : a₁ - x ≠ a₂ - x := fun h ↦ hne (sub_left_inj.1 h)
  have hu_lt : ‖u‖ < ‖a₁ - x‖ :=
    norm_combo_lt_of_ne le_rfl heq.symm.le hdiff_ne one_half_pos one_half_pos (add_halves 1)
  have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (‖(a₁ - x) + t • (a₂ - a₁)‖ - ‖a₁ - x‖) / t ≤ 2 * (‖u‖ - ‖a₁ - x‖) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h2t_pos : 0 ≤ 2 * t := by linarith
    have h12t_nonneg : 0 ≤ 1 - 2 * t := by linarith [ht.2]
    have hcomb : (a₁ - x) + t • (a₂ - a₁) = (1 - 2 * t) • (a₁ - x) + (2 * t) • u := by
      simp only [u, smul_add, smul_smul, show (2 * t) * (1 / 2 : ℝ) = t by ring]
      module
    have htri : ‖(a₁ - x) + t • (a₂ - a₁)‖ ≤ (1 - 2 * t) * ‖a₁ - x‖ + (2 * t) * ‖u‖ := by
      calc ‖(a₁ - x) + t • (a₂ - a₁)‖
        _ = ‖(1 - 2 * t) • (a₁ - x) + (2 * t) • u‖ := by rw [hcomb]
        _ ≤ ‖(1 - 2 * t) • (a₁ - x)‖ + ‖(2 * t) • u‖ := norm_add_le _ _
        _ = (1 - 2 * t) * ‖a₁ - x‖ + (2 * t) * ‖u‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h12t_nonneg,
              Real.norm_of_nonneg h2t_pos]
    rw [div_le_iff₀ ht_pos]
    nlinarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ ‖(a₁ - x) + t • (a₂ - a₁)‖)
      (gateauxDeriv ℝ (norm : E → ℝ) (a₁ - x) (a₂ - a₁)) 0 := hdiff.hasGateauxDerivAt _
  have hslope_tendsto :
      Tendsto (fun t : ℝ ↦ (‖(a₁ - x) + t • (a₂ - a₁)‖ - ‖a₁ - x‖) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (gateauxDeriv ℝ (norm : E → ℝ) (a₁ - x) (a₂ - a₁))) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (ht : 0 < _) ↦ ht.ne'
    have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hderiv).mono_left (nhdsWithin_mono 0 hsub)
    refine hs.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hev_mem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  have hle_lim : gateauxDeriv ℝ (norm : E → ℝ) (a₁ - x) (a₂ - a₁) ≤ 2 * (‖u‖ - ‖a₁ - x‖) :=
    le_of_tendsto hslope_tendsto (eventually_of_mem hev_mem hslope_le)
  linarith [hu_lt]

/-- **Theorem 2.1(b), part 2**: Under the hypotheses of Theorem 2.1(b), if $E$ is strictly convex,
then $\Gamma = \mathrm{range}(a)$ is $P$-admissible. -/
theorem isAdmissible_of_isLocalMin_of_strictConvexSpace [NormedSpace ℝ E] [CompleteSpace E]
    [StrictConvexSpace ℝ E] [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E}
    (hmin : IsLocalMin (distortion P r n) a) (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support))
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) :
    IsAdmissible P (Set.range a) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ha_inj : Function.Injective a :=
    injective_of_isLocalMin_of_accPt_support hr_pos hInt hmin hacc
  let Γ : Set E := Set.range a
  let U : Set E := ⋃ b ∈ Γ, Metric.openVoronoiCell Γ b
  have hU_open : IsOpen U :=
    isOpen_biUnion fun b _ ↦ Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) b
  have hinter_null : ∀ i j : Fin n, i ≠ j →
      P (Metric.voronoiCell Γ (a i) ∩ Metric.voronoiCell Γ (a j)) = 0 := by
    intro i j hij
    have hne : a i ≠ a j := ha_inj.ne hij
    let W : Set E := Metric.openVoronoiCell Γ (a i)
    let B : Set E := Metric.voronoiCell Γ (a i) ∩ Metric.voronoiCell Γ (a j)
    let C₂ : Set E := W ∪ B
    have hW_meas : MeasurableSet W :=
      (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) (a i)).measurableSet
    have hB_meas : MeasurableSet B :=
      ((Metric.isClosed_voronoiCell Γ (a i)).inter
        (Metric.isClosed_voronoiCell Γ (a j))).measurableSet
    have hC₂_meas : MeasurableSet C₂ := hW_meas.union hB_meas
    have hW_sub_V : W ⊆ Metric.voronoiCell Γ (a i) :=
      Metric.openVoronoiCell_subset_voronoiCell Γ (a i)
    have hC₂_sub_V : C₂ ⊆ Metric.voronoiCell Γ (a i) :=
      Set.union_subset hW_sub_V Set.inter_subset_left
    have hdisj : Disjoint W B := by
      refine Set.disjoint_left.2 fun x hxW hxB ↦ ?_
      have hlt : dist x (a i) < dist x (a j) :=
        (Metric.mem_openVoronoiCell_iff.1 hxW) (a j) (Set.mem_range_self j) hne.symm
      have hle : dist x (a j) ≤ dist x (a i) :=
        (Metric.mem_voronoiCell_iff.1 hxB.2) (a i) (Set.mem_range_self i)
      exact hlt.not_ge hle
    have hai_not_B : a i ∉ B := by
      intro haiB
      have hle : dist (a i) (a j) ≤ dist (a i) (a i) :=
        (Metric.mem_voronoiCell_iff.1 haiB.2) (a i) (Set.mem_range_self i)
      rw [dist_self, dist_le_zero] at hle
      exact hne hle
    have hC₂_sdiff : C₂ \ {a i} = (W \ {a i}) ∪ B := by
      ext x
      simp only [C₂, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxW | hxB, hne_x⟩
        · exact Or.inl ⟨hxW, hne_x⟩
        · exact Or.inr hxB
      · rintro (⟨hxW, hne_x⟩ | hxB)
        · exact ⟨Or.inl hxW, hne_x⟩
        · exact ⟨Or.inr hxB, fun hx_eq ↦ hai_not_B (hx_eq ▸ hxB)⟩
    have hdisj_sdiff : Disjoint (W \ {a i}) B := hdisj.mono_left Set.sdiff_subset
    have hInt₁ :
        ∫ x in W \ {a i}, ‖x - a i‖ ^ (r - 1) *
          gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i) ∂P = 0 :=
      integral_set_normDerivIntegrand_eq_zero_of_isLocalMin hr hInt hmin hacc hsmooth hr1
        hW_meas Subset.rfl hW_sub_V (a j - a i)
    have hInt₂ :
        ∫ x in C₂ \ {a i}, ‖x - a i‖ ^ (r - 1) *
          gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i) ∂P = 0 :=
      integral_set_normDerivIntegrand_eq_zero_of_isLocalMin hr hInt hmin hacc hsmooth hr1
        hC₂_meas Set.subset_union_left hC₂_sub_V (a j - a i)
    let f : E → ℝ := fun x ↦
      -(‖x - a i‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i))
    have hW_int : IntegrableOn (fun x ↦ ‖x - a i‖ ^ (r - 1) *
        gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i)) (W \ {a i}) P := by
      have hsc := (normDerivIntegrand_isWeakStarScalarlyIntegrable hr (hsmooth i) hInt W)
        (a j - a i)
      simpa only [IntegrableOn, normDerivIntegrand_apply] using hsc
    have hB_int_raw : IntegrableOn (fun x ↦ ‖x - a i‖ ^ (r - 1) *
        gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i)) B P := by
      have hsc := (normDerivIntegrand_isWeakStarScalarlyIntegrable hr (hsmooth i) hInt B)
        (a j - a i)
      have hB_eq : B \ {a i} = B := Set.sdiff_singleton_eq_self hai_not_B
      rw [hB_eq] at hsc
      simpa only [IntegrableOn, normDerivIntegrand_apply] using hsc
    have hB_eq_zero :
        ∫ x in B, ‖x - a i‖ ^ (r - 1) *
          gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i) ∂P = 0 := by
      rw [hC₂_sdiff, setIntegral_union hdisj_sdiff hB_meas hW_int hB_int_raw,
        hInt₁, zero_add] at hInt₂
      exact hInt₂
    have hf_zero : ∫ x in B, f x ∂P = 0 := by
      simp only [f, integral_neg, hB_eq_zero, neg_zero]
    have hB_sub : B ⊆ {a i}ᶜ := Set.subset_compl_singleton_iff.2 hai_not_B
    have hae_diff : ∀ᵐ x ∂(P.restrict B),
        GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x) :=
      ae_mono (Measure.restrict_mono hB_sub le_rfl) (hsmooth i)
    have hf_pos_ae : ∀ᵐ x ∂(P.restrict B), 0 < f x := by
      have hae_B : ∀ᵐ x ∂(P.restrict B), x ∈ B := ae_restrict_mem hB_meas
      filter_upwards [hae_diff, hae_B] with x hdiff hxB
      have heq_norm : ‖a i - x‖ = ‖a j - x‖ := by
        have h1 : dist x (a i) ≤ dist x (a j) :=
          (Metric.mem_voronoiCell_iff.1 hxB.1) (a j) (Set.mem_range_self j)
        have h2 : dist x (a j) ≤ dist x (a i) :=
          (Metric.mem_voronoiCell_iff.1 hxB.2) (a i) (Set.mem_range_self i)
        rw [norm_sub_rev (a i) x, norm_sub_rev (a j) x, ← dist_eq_norm, ← dist_eq_norm]
        exact le_antisymm h1 h2
      have hx_ne : x ≠ a i := fun h ↦ hai_not_B (h ▸ hxB)
      have hpow_pos : 0 < ‖x - a i‖ ^ (r - 1) :=
        Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx_ne)) _
      have hgd_neg : gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i) < 0 :=
        gateauxDeriv_norm_lt_zero_of_strictConvex hne heq_norm hdiff
      change 0 < -(‖x - a i‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (a j - a i))
      exact neg_pos.2 (mul_neg_of_pos_of_neg hpow_pos hgd_neg)
    have hf_nonneg_ae : 0 ≤ᵐ[P.restrict B] f := hf_pos_ae.mono fun _ h ↦ h.le
    by_contra hB_ne0
    have hB_pos : 0 < P B := pos_iff_ne_zero.2 hB_ne0
    have hsupp_pos : 0 < P (Function.support f ∩ B) := by
      have hcompl_null : (P.restrict B) (Function.support f)ᶜ = 0 := by
        have h_ae : ∀ᵐ x ∂(P.restrict B), x ∈ Function.support f :=
          hf_pos_ae.mono fun _ hx ↦ hx.ne'
        simpa only [Set.compl_def] using ae_iff.1 h_ae
      have hrest_pos : 0 < (P.restrict B) (Function.support f) := by
        have hlt : 0 < (P.restrict B) Set.univ := by
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact hB_pos
        by_contra h0
        have hle0 : (P.restrict B) (Function.support f) = 0 := le_zero_iff.1 (not_lt.1 h0)
        have hsub : (P.restrict B) Set.univ ≤
            (P.restrict B) (Function.support f) + (P.restrict B) (Function.support f)ᶜ :=
          le_trans (measure_mono (fun x _ ↦ by
            by_cases hx : x ∈ Function.support f
            · exact Or.inl hx
            · exact Or.inr hx)) (measure_union_le _ _)
        rw [hle0, hcompl_null, add_zero] at hsub
        exact hlt.not_ge hsub
      rwa [Measure.restrict_apply' hB_meas] at hrest_pos
    have hf_int_pos : 0 < ∫ x in B, f x ∂P :=
      (setIntegral_pos_iff_support_of_nonneg_ae hf_nonneg_ae hB_int_raw.neg).2 hsupp_pos
    linarith
  have hUc_sub :
      Uᶜ ⊆ ⋃ i : Fin n, ⋃ j : { j : Fin n // i ≠ j },
        (Metric.voronoiCell Γ (a i) ∩ Metric.voronoiCell Γ (a j.1)) := by
    intro x hxU
    have hΓ_ne : Γ.Nonempty := ⟨a ⟨0, hn⟩, Set.mem_range_self _⟩
    have hx_cov : x ∈ ⋃ b ∈ Γ, Metric.voronoiCell Γ b := by
      rw [Metric.iUnion_voronoiCell_of_finite (Set.finite_range a) hΓ_ne]
      exact Set.mem_univ x
    obtain ⟨_, ⟨i, rfl⟩, hxVi⟩ := Set.mem_iUnion₂.1 hx_cov
    have hx_not_W : x ∉ Metric.openVoronoiCell Γ (a i) := fun hxW ↦
      hxU (Set.mem_iUnion₂.2 ⟨a i, Set.mem_range_self i, hxW⟩)
    rw [Metric.mem_openVoronoiCell_iff] at hx_not_W
    push Not at hx_not_W
    obtain ⟨_, ⟨j, rfl⟩, hji_ne, hle_dist⟩ := hx_not_W
    have hij : i ≠ j := fun h ↦ hji_ne (congrArg a h.symm)
    have hxVj : x ∈ Metric.voronoiCell Γ (a j) := by
      refine Metric.mem_voronoiCell_iff.2 fun z hz ↦ ?_
      exact hle_dist.trans ((Metric.mem_voronoiCell_iff.1 hxVi) z hz)
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨⟨j, hij⟩, hxVi, hxVj⟩⟩
  have hUc_null : P Uᶜ = 0 := by
    refine measure_mono_null hUc_sub ?_
    exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ hinter_null i j.1 j.2
  rw [isAdmissible_iff]
  have hcompl := measure_compl hU_open.measurableSet (measure_ne_top P U)
  rw [hUc_null, measure_univ] at hcompl
  have hle1 : P U ≤ 1 := prob_le_one
  exact le_antisymm hle1 (by
    by_contra! hlt
    have hpos : 0 < 1 - P U := tsub_pos_of_lt hlt
    exact hpos.ne' hcompl.symm)

/-- **Theorem 2.1(b), part 2** (`IsAdmissibleTuple` form): under the hypotheses of Theorem 2.1(b),
if $E$ is strictly convex, then $a$ is a $P$-admissible $n$-tuple. -/
theorem isAdmissibleTuple_of_isLocalMin_of_strictConvexSpace [NormedSpace ℝ E] [CompleteSpace E]
    [StrictConvexSpace ℝ E] [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E}
    (hmin : IsLocalMin (distortion P r n) a) (hacc : ∀ i : Fin n, AccPt (a i) (𝓟 P.support))
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : r = 1 → ∀ i : Fin n, P {a i} = 0) :
    IsAdmissibleTuple P a :=
  isAdmissibleTuple_iff.2
    ⟨injective_of_isLocalMin_of_accPt_support (zero_lt_one.trans_le hr) hInt hmin hacc,
      isAdmissible_of_isLocalMin_of_strictConvexSpace hr hn hInt hmin hacc hsmooth hr1⟩

end BanachLocalMin

/-! ### Non-Strict Local Minima for $U([-1, 1])$ -/

section UniformExamples

private lemma intervalIntegral_abs_le_intervalIntegral_abs_sub {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ∫ x in (-1 : ℝ)..1, |x| ^ r ≤ ∫ x in (-1 : ℝ)..1, |x - y| ^ r := by
  wlog hy : 0 ≤ y generalizing y
  · have hy_neg : 0 ≤ -y := neg_nonneg.2 (le_of_not_ge hy)
    have hsub := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun x ↦ |x - (-y)| ^ r)
    have hcomp : ∫ x in (-1 : ℝ)..1, |x - (-y)| ^ r = ∫ x in (-1 : ℝ)..1, |x - y| ^ r := by
      simpa only [neg_neg, show ∀ x : ℝ, |-x - (-y)| = |x - y| from fun x ↦ by
        rw [← abs_neg]; congr 1; ring] using hsub.symm
    rw [← hcomp]
    exact this (-y) hy_neg
  have hcont : Continuous (fun u : ℝ ↦ |u| ^ r) := continuous_abs.rpow_const fun _ ↦ Or.inr hr.le
  rcases le_or_gt 2 y with hy2 | hy2
  · refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont.intervalIntegrable (-1) 1)
      ((hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable (-1) 1)
      fun x hx ↦ ?_
    refine Real.rpow_le_rpow (abs_nonneg x) ?_ hr.le
    have hx_le : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2⟩
    have hxy_ge : 1 ≤ |x - y| := by
      rw [abs_of_nonpos (by linarith [hx.2, hy2])]
      linarith [hx.2, hy2]
    exact hx_le.trans hxy_ge
  · have hshift : ∫ x in (-1 : ℝ)..1, |x - y| ^ r = ∫ u in (-1 - y)..(1 - y), |u| ^ r :=
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ |u| ^ r) y
    rw [hshift]
    have hsplit_l :
        ∫ u in (-1 : ℝ)..1, |u| ^ r =
          (∫ u in (-1 : ℝ)..(1 - y), |u| ^ r) + ∫ u in (1 - y)..1, |u| ^ r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1) (1 - y))
        (hcont.intervalIntegrable (1 - y) 1)).symm
    have hsplit_r :
        ∫ u in (-1 - y)..(1 - y), |u| ^ r =
          (∫ u in (-1 - y)..(-1), |u| ^ r) + ∫ u in (-1 : ℝ)..(1 - y), |u| ^ r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1 - y) (-1))
        (hcont.intervalIntegrable (-1) (1 - y))).symm
    rw [hsplit_l, hsplit_r]
    have hupper : ∫ u in (1 - y)..1, |u| ^ r ≤ y := by
      have h1 : ∫ u in (1 - y)..1, |u| ^ r ≤ ∫ _ in (1 - y)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcont.intervalIntegrable (1 - y) 1) intervalIntegrable_const fun u hu ↦ ?_
        have habs : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1, hy2], hu.2⟩
        simpa using Real.rpow_le_rpow (abs_nonneg u) habs hr.le
      simpa [intervalIntegral.integral_const] using h1
    have hlower : y ≤ ∫ u in (-1 - y)..(-1), |u| ^ r := by
      have h1 : ∫ _ in (-1 - y)..(-1), (1 : ℝ) ≤ ∫ u in (-1 - y)..(-1), |u| ^ r := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hcont.intervalIntegrable (-1 - y) (-1)) fun u hu ↦ ?_
        have habs : 1 ≤ |u| := by
          rw [abs_of_nonpos (by linarith [hu.2])]
          linarith [hu.2]
        simpa using Real.rpow_le_rpow zero_le_one habs hr.le
      simpa [intervalIntegral.integral_const] using h1
    linarith

private lemma distortion_one_zero_le_uniform {r : ℝ} (hr : 0 < r) (y : ℝ) :
    distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 1 (fun _ ↦ 0) ≤
      distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 1 (fun _ ↦ y) := by
  simp only [distortion_eq_integral_norm_sub_rpow_one, Real.norm_eq_abs, sub_zero]
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num),
    TauCeti.Probability.integral_uniformMeasure (by norm_num), smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral_abs_le_intervalIntegral_abs_sub hr y)
    (by norm_num)

private lemma distortion_uniform_ball_eq_one {n : ℕ} (r : ℝ)
    {a b : Fin n → ℝ} (hn : 0 < n) (ha0 : a ⟨0, hn⟩ = 0)
    (haj : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → 3 ≤ a j)
    (hb : b ∈ Metric.ball a (1 / 2)) :
    distortion (TauCeti.Probability.uniformMeasure (-1) 1) r n b =
      distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 1 (fun _ ↦ b ⟨0, hn⟩) := by
  let P := TauCeti.Probability.uniformMeasure (-1) 1
  let i₀ : Fin n := ⟨0, hn⟩
  have hrange_ne : (Set.range b).Nonempty := ⟨b i₀, Set.mem_range_self i₀⟩
  have hae_eq :
      (fun x : ℝ ↦ (Metric.infDist x (Set.range b)) ^ r) =ᵐ[P]
        fun x : ℝ ↦ ‖x - b i₀‖ ^ r := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    have hx_le : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2⟩
    have hb0 : |b i₀| < 1 / 2 := by
      have hd := (dist_le_pi_dist b a i₀).trans_lt (Metric.mem_ball.1 hb)
      simpa [i₀, ha0, Real.dist_eq] using hd
    have hdist0 : dist x (b i₀) < 3 / 2 := by
      rw [Real.dist_eq]
      calc |x - b i₀| ≤ |x| + |b i₀| := abs_sub x (b i₀)
        _ < 1 + 1 / 2 := by linarith
        _ = 3 / 2 := by norm_num
    have hinf_eq : Metric.infDist x (Set.range b) = ‖x - b i₀‖ := by
      refine le_antisymm ?_ ?_
      · rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (Set.mem_range_self i₀)
      · rw [Metric.le_infDist hrange_ne]
        rintro _ ⟨j, rfl⟩
        rcases eq_or_ne j i₀ with rfl | hji
        · rw [dist_eq_norm]
        · have hbj : |b j - a j| < 1 / 2 := by
            simpa [Real.dist_eq] using (dist_le_pi_dist b a j).trans_lt (Metric.mem_ball.1 hb)
          have hbj_gt : 5 / 2 < b j := by
            have h3 := haj j hji
            linarith [(abs_lt.1 hbj).1]
          have hdistj : 3 / 2 < dist x (b j) := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.2])]
            linarith [hx.2]
          rw [← dist_eq_norm]
          exact hdist0.le.trans hdistj.le
    rw [hinf_eq]
  rw [distortion_def, distortion_eq_integral_norm_sub_rpow_one]
  exact integral_congr_ae hae_eq

/-- Line-270 counterexample ($n = 2$): for $P = U([-1, 1])$ on $\mathbb{R}$ and every $r > 0$,
$(0, 3)$ is a local minimum of $G_{r,2}^P$ with $3 \notin \mathrm{supp}(P)$. -/
theorem isLocalMin_uniform_neg_one_one_two {r : ℝ} (hr : 0 < r) :
    IsLocalMin (distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 2) ![0, 3] := by
  refine Metric.eventually_nhds_iff_ball.2 ⟨1 / 2, by norm_num, fun b hb ↦ ?_⟩
  have haj : ∀ j : Fin 2, j ≠ 0 → 3 ≤ (![0, 3] : Fin 2 → ℝ) j := by
    intro j hj
    fin_cases j <;> simp_all
  have h1 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 2) (by simp) haj hb
  have h0 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 2) (by simp) haj
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  rw [h0, h1]
  exact distortion_one_zero_le_uniform hr (b 0)

/-- Line-270 counterexample ($n = 2$): for $P = U([-1, 1])$ on $\mathbb{R}$ and any $r \in
\mathbb{R}$ (in particular $r > 0$), $(0, 3)$ is not a strict local minimum of $G_{r,2}^P$. -/
theorem not_isStrictLocalMin_uniform_neg_one_one_two (r : ℝ) :
    ¬ IsStrictLocalMin (distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 2) ![0, 3] := by
  intro hstrict
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 hstrict
  let δ : ℝ := min (1 / 4) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
  let b : Fin 2 → ℝ := ![0, 3 + δ]
  have hb_ne : b ≠ ![0, 3] := by
    intro h
    have h1 := congrFun h 1
    simp [b] at h1
    linarith
  have hb_ball : b ∈ Metric.ball (![0, 3] : Fin 2 → ℝ) (1 / 2) := by
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)]
    intro k
    fin_cases k
    · simp [b]
    · simp only [b, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
      rw [show (3 + δ) - 3 = δ by ring, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by norm_num)
  have hb_ε : b ∈ Metric.ball (![0, 3] : Fin 2 → ℝ) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    fin_cases k
    · simpa [b] using hε_pos
    · simp only [b, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
      rw [show (3 + δ) - 3 = δ by ring, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  have haj : ∀ j : Fin 2, j ≠ 0 → 3 ≤ (![0, 3] : Fin 2 → ℝ) j := by
    intro j hj
    fin_cases j <;> simp_all
  have h1 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 2) (by simp) haj hb_ball
  have h0 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 2) (by simp) haj
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have hb0 : b ⟨0, by norm_num⟩ = 0 := by simp [b]
  have ha0 : (![0, 3] : Fin 2 → ℝ) ⟨0, by norm_num⟩ = 0 := by simp
  rw [hb0] at h1
  rw [ha0] at h0
  have hlt := hε b hb_ε hb_ne
  linarith

/-- Line-270 counterexample ($n = 3$): for $P = U([-1, 1])$ on $\mathbb{R}$ and every $r > 0$,
$(0, 3, 3)$ is a local minimum of $G_{r,3}^P$ with repeated components outside
$\mathrm{supp}(P)$. -/
theorem isLocalMin_uniform_neg_one_one_three {r : ℝ} (hr : 0 < r) :
    IsLocalMin (distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 3) ![0, 3, 3] := by
  refine Metric.eventually_nhds_iff_ball.2 ⟨1 / 2, by norm_num, fun b hb ↦ ?_⟩
  have haj : ∀ j : Fin 3, j ≠ 0 → 3 ≤ (![0, 3, 3] : Fin 3 → ℝ) j := by
    intro j hj
    fin_cases j <;> simp_all
  have h1 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 3) (by simp) haj hb
  have h0 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 3) (by simp) haj
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  rw [h0, h1]
  exact distortion_one_zero_le_uniform hr (b 0)

/-- Line-270 counterexample ($n = 3$): for $P = U([-1, 1])$ on $\mathbb{R}$ and any $r \in
\mathbb{R}$ (in particular $r > 0$), $(0, 3, 3)$ is not a strict local minimum of $G_{r,3}^P$. -/
theorem not_isStrictLocalMin_uniform_neg_one_one_three (r : ℝ) :
    ¬ IsStrictLocalMin (distortion (TauCeti.Probability.uniformMeasure (-1) 1) r 3) ![0, 3, 3] := by
  intro hstrict
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.1 hstrict
  let δ : ℝ := min (1 / 4) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
  let b : Fin 3 → ℝ := ![0, 3 + δ, 3]
  have hb_ne : b ≠ ![0, 3, 3] := by
    intro h
    have h1 := congrFun h 1
    simp [b] at h1
    linarith
  have hb_ball : b ∈ Metric.ball (![0, 3, 3] : Fin 3 → ℝ) (1 / 2) := by
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)]
    intro k
    fin_cases k
    · simp [b]
    · simp only [b, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
      rw [show (3 + δ) - 3 = δ by ring, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by norm_num)
    · simp [b]
  have hb_ε : b ∈ Metric.ball (![0, 3, 3] : Fin 3 → ℝ) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    fin_cases k
    · simpa [b] using hε_pos
    · simp only [b, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
      rw [show (3 + δ) - 3 = δ by ring, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
    · simpa [b] using hε_pos
  have haj : ∀ j : Fin 3, j ≠ 0 → 3 ≤ (![0, 3, 3] : Fin 3 → ℝ) j := by
    intro j hj
    fin_cases j <;> simp_all
  have h1 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 3) (by simp) haj hb_ball
  have h0 := distortion_uniform_ball_eq_one r (by norm_num : 0 < 3) (by simp) haj
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have hb0 : b ⟨0, by norm_num⟩ = 0 := by simp [b]
  have ha0 : (![0, 3, 3] : Fin 3 → ℝ) ⟨0, by norm_num⟩ = 0 := by simp
  rw [hb0] at h1
  rw [ha0] at h0
  have hlt := hε b hb_ε hb_ne
  linarith

end UniformExamples

end Papers.arxiv_2504_08681
