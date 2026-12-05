module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04168.DiscreteCurves

/-! # Nonlocal Discretization and Consistency Core
Appendix D.1 (`arXiv:2505.04168`, `main.tex:3227-3450`): nonlocal kernel discretization
(`rescaledKernel`, `epanechnikovKernel`, `discreteArcDist`, `nonlocalWeight`, `ppcNonlocal`),
`alg:coupled-lloyd-nonlocal`, `prop:discrete-nonlocal-to-continuum`, and shared discrete-to-
continuum and endpoint helpers used by `SemiSupervisedCurves` and `CurveVariants` under standard
Lean axioms. -/

public section
namespace Papers.arxiv_2505_04168
open MeasureTheory ProbabilityTheory Set Filter Function TauCeti TauCeti.Probability
open scoped NNReal ENNReal unitInterval Topology

section NonlocalDiscretization

/-- Rescaled kernel `w_h(t) = h⁻¹ * w(t / h)` (`main.tex:3248`). -/
noncomputable def rescaledKernel (w : ℝ → ℝ) (h t : ℝ) : ℝ := h⁻¹ * w (t / h)
theorem rescaledKernel_def (w : ℝ → ℝ) : rescaledKernel w = fun h t ↦ h⁻¹ * w (t / h) := by rfl
@[simp] theorem rescaledKernel_apply (w : ℝ → ℝ) (h t : ℝ) :
    rescaledKernel w h t = h⁻¹ * w (t / h) := by rfl
theorem rescaledKernel_nonneg {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ rescaledKernel w h t := mul_nonneg (inv_nonneg.mpr hh) (hw _)

/-- Concrete Epanechnikov kernel `(max 0 (1 - |t| ^ p)) ^ q` on `[0, 1]` (`main.tex:3251`). -/
noncomputable def epanechnikovKernel (p q t : ℝ) : ℝ :=
  Set.indicator (Icc (0 : ℝ) 1) (fun u ↦ (max 0 (1 - |u| ^ p)) ^ q) t
theorem epanechnikovKernel_def (p q : ℝ) : epanechnikovKernel p q =
    Set.indicator (Icc (0 : ℝ) 1) (fun u ↦ (max 0 (1 - |u| ^ p)) ^ q) := by rfl
@[simp] theorem epanechnikovKernel_apply_mem (p q : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    epanechnikovKernel p q t = (max 0 (1 - |t| ^ p)) ^ q := Set.indicator_of_mem ht _
@[simp] theorem epanechnikovKernel_apply_notMem (p q : ℝ) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    epanechnikovKernel p q t = 0 := Set.indicator_of_notMem ht _
theorem epanechnikovKernel_nonneg (p q t : ℝ) : 0 ≤ epanechnikovKernel p q t :=
  epanechnikovKernel_def p q ▸ Set.indicator_nonneg
    (fun _ _ ↦ Real.rpow_nonneg (le_max_left 0 _) q) t
theorem epanechnikovKernel_zero_pos {p : ℝ} (hp : 0 < p) (q : ℝ) :
    0 < epanechnikovKernel p q 0 := by simp [hp.ne']

/-- Arcwise distance between knots `j` and `k` along `knots` (`main.tex:3268-3272`). -/
noncomputable def discreteArcDist {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ min j.1 k.1 ≤ i.1 ∧ i.1 < max j.1 k.1),
    dist (knots i.castSucc) (knots i.succ)
theorem discreteArcDist_def {X : Type*} [PseudoMetricSpace X] {K : ℕ} (knots : Fin (K + 1) → X) :
    discreteArcDist knots = fun j k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ min j.1 k.1 ≤ i.1
      ∧ i.1 < max j.1 k.1), dist (knots i.castSucc) (knots i.succ) := by rfl
theorem discreteArcDist_apply {X : Type*} [PseudoMetricSpace X] {K : ℕ} (knots : Fin (K + 1) → X)
    (j k : Fin (K + 1)) : discreteArcDist knots j k = ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦
      min j.1 k.1 ≤ i.1 ∧ i.1 < max j.1 k.1), dist (knots i.castSucc) (knots i.succ) := by rfl
@[simp] theorem discreteArcDist_self {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (j : Fin (K + 1)) : discreteArcDist knots j j = 0 := by
  rw [discreteArcDist_apply, Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by simp, Finset.sum_empty]
theorem discreteArcDist_nonneg {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) : 0 ≤ discreteArcDist knots j k :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg
theorem discreteArcDist_comm {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) :
    discreteArcDist knots j k = discreteArcDist knots k j := by
  simp only [discreteArcDist_apply, min_comm j.1 k.1, max_comm j.1 k.1]
theorem discreteArcDist_le_discreteLen {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) :
    discreteArcDist knots j k ≤ discreteLen knots :=
  discreteArcDist_apply knots j k ▸ discreteLen_apply knots ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ dist_nonneg
private lemma dist_le_discreteArcDist_of_le {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) {a b : ℕ} (ha : a ≤ b) (hb : b < K + 1) :
    dist (knots ⟨a, Nat.lt_of_le_of_lt ha hb⟩) (knots ⟨b, hb⟩) ≤
      discreteArcDist knots ⟨a, Nat.lt_of_le_of_lt ha hb⟩ ⟨b, hb⟩ := by
  induction b, ha using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmK : m < K := Nat.lt_of_succ_lt_succ hb; have hmk : m < K + 1 := Nat.lt_succ_of_lt hmK
    have hstep : discreteArcDist knots ⟨a, Nat.lt_of_le_of_lt hm.step hb⟩ ⟨m + 1, hb⟩ =
        discreteArcDist knots ⟨a, Nat.lt_of_le_of_lt hm hmk⟩ ⟨m, hmk⟩ +
          dist (knots ⟨m, hmk⟩) (knots ⟨m + 1, hb⟩) := by
      rw [discreteArcDist_apply, discreteArcDist_apply, min_eq_left hm.step,
        max_eq_right hm.step, min_eq_left hm, max_eq_right hm,
        show Finset.univ.filter (fun i : Fin K ↦ a ≤ i.1 ∧ i.1 < m + 1) = insert ⟨m, hmK⟩
          (Finset.univ.filter fun i : Fin K ↦ a ≤ i.1 ∧ i.1 < m) by
          ext; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]; rfl
    exact hstep ▸ (dist_triangle _ (knots ⟨m, hmk⟩) _).trans (add_le_add (ih hmk) le_rfl)
theorem dist_le_discreteArcDist {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) :
    dist (knots j) (knots k) ≤ discreteArcDist knots j k := by
  wlog hjk : j.1 ≤ k.1 generalizing j k
  · rw [dist_comm, discreteArcDist_comm]; exact this k j (Nat.le_of_not_ge hjk)
  exact dist_le_discreteArcDist_of_le knots hjk k.2

/-- Normalized nonlocal kernel weight `C_j⁻¹ * w_{h_j}(arcDist(j, k) / L)`
(`main.tex:3262, 3275`). -/
noncomputable def nonlocalWeight {X : Type*} [PseudoMetricSpace X] (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) : ℝ :=
  (∑ k' : Fin (K + 1), rescaledKernel w (h j) (discreteArcDist knots j k' / discreteLen knots))⁻¹
    * rescaledKernel w (h j) (discreteArcDist knots j k / discreteLen knots)
theorem nonlocalWeight_def {X : Type*} [PseudoMetricSpace X] (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) : nonlocalWeight w h knots = fun j k ↦
      (∑ k', rescaledKernel w (h j) (discreteArcDist knots j k' / discreteLen knots))⁻¹ *
        rescaledKernel w (h j) (discreteArcDist knots j k / discreteLen knots) := by rfl
@[simp] theorem nonlocalWeight_apply {X : Type*} [PseudoMetricSpace X] (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) (j k : Fin (K + 1)) :
    nonlocalWeight w h knots j k = (∑ k', rescaledKernel w (h j)
      (discreteArcDist knots j k' / discreteLen knots))⁻¹ *
      rescaledKernel w (h j) (discreteArcDist knots j k / discreteLen knots) := by rfl
theorem nonlocalWeight_denom_pos {X : Type*} [PseudoMetricSpace X] {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0) {K : ℕ} {h : Fin (K + 1) → ℝ}
    (knots : Fin (K + 1) → X) {j : Fin (K + 1)} (hh : 0 < h j) : 0 < ∑ k' : Fin (K + 1),
      rescaledKernel w (h j) (discreteArcDist knots j k' / discreteLen knots) :=
  (show 0 < rescaledKernel w (h j) (discreteArcDist knots j j / discreteLen knots) by
    simpa [rescaledKernel_apply] using mul_pos (inv_pos.mpr hh) hw_zero).trans_le <|
    Finset.single_le_sum (f := fun k' ↦
      rescaledKernel w (h j) (discreteArcDist knots j k' / discreteLen knots))
      (fun _ _ ↦ rescaledKernel_nonneg hw_nonneg hh.le _) (Finset.mem_univ j)
theorem nonlocalWeight_nonneg {X : Type*} [PseudoMetricSpace X] {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) {K : ℕ} {h : Fin (K + 1) → ℝ} (knots : Fin (K + 1) → X)
    {j : Fin (K + 1)} (hh : 0 ≤ h j) (k : Fin (K + 1)) : 0 ≤ nonlocalWeight w h knots j k :=
  mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ rescaledKernel_nonneg hw_nonneg hh _))
    (rescaledKernel_nonneg hw_nonneg hh _)
theorem sum_nonlocalWeight {X : Type*} [PseudoMetricSpace X] {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0) {K : ℕ} {h : Fin (K + 1) → ℝ}
    (knots : Fin (K + 1) → X) {j : Fin (K + 1)} (hh : 0 < h j) :
    ∑ k : Fin (K + 1), nonlocalWeight w h knots j k = 1 := by
  simp_rw [nonlocalWeight_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (nonlocalWeight_denom_pos hw_nonneg hw_zero knots hh).ne'
theorem discreteArcDist_le_of_nonlocalWeight_ne_zero {X : Type*} [PseudoMetricSpace X]
    {w : ℝ → ℝ} (hw_supp : ∀ t ∉ Icc (0 : ℝ) 1, w t = 0) {K : ℕ} {h : Fin (K + 1) → ℝ}
    (knots : Fin (K + 1) → X) {j k : Fin (K + 1)} (hh : 0 < h j)
    (hne : nonlocalWeight w h knots j k ≠ 0) :
    discreteArcDist knots j k ≤ h j * discreteLen knots := by
  rcases eq_or_lt_of_le (discreteLen_nonneg knots) with hlen0 | hlen
  · rw [le_antisymm (hlen0 ▸ discreteArcDist_le_discreteLen knots j k)
      (discreteArcDist_nonneg knots j k), ← hlen0, mul_zero]
  · have hm : discreteArcDist knots j k / discreteLen knots / h j ∈ Icc (0 : ℝ) 1 := by
      by_contra hnot; rw [nonlocalWeight_apply, rescaledKernel_apply] at hne
      exact hne (by rw [hw_supp _ hnot, mul_zero, mul_zero])
    exact (div_le_iff₀ hlen).mp ((div_le_iff₀ hh).mp hm.2 |>.trans_eq (one_mul _))

/-- Nonlocal fit term in `PPC_w^K` (`main.tex:3262`). -/
noncomputable def ppcNonlocalFit {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : ℝ := ∑ j : Fin (K + 1), ∑ k : Fin (K + 1),
  nonlocalWeight w h knots j k * ∫ x in voronoiCell knots j, dist x (knots k) ^ 2 ∂(Λ : Measure X)
theorem ppcNonlocalFit_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ) :
    (ppcNonlocalFit Λ w h (K := K)) = fun knots ↦ ∑ j, ∑ k, nonlocalWeight w h knots j k *
      ∫ x in voronoiCell knots j, dist x (knots k) ^ 2 ∂(Λ : Measure X) := by rfl
@[simp] theorem ppcNonlocalFit_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : ppcNonlocalFit Λ w h knots = ∑ j, ∑ k,
      nonlocalWeight w h knots j k *
        ∫ x in voronoiCell knots j, dist x (knots k) ^ 2 ∂(Λ : Measure X) := by rfl

/-- Nonlocal discrete principal curve objective `PPC_w^K(Λ)(knots)` (`main.tex:3262`). -/
noncomputable def ppcNonlocal {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : ℝ := ppcNonlocalFit Λ w h knots + β * discreteLen knots
theorem ppcNonlocal_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ) :
    (ppcNonlocal Λ β w h (K := K)) =
      fun knots ↦ ppcNonlocalFit Λ w h knots + β * discreteLen knots := by rfl
@[simp] theorem ppcNonlocal_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) :
    ppcNonlocal Λ β w h knots = ppcNonlocalFit Λ w h knots + β * discreteLen knots := by rfl
theorem ppcNonlocalFit_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) {K : ℕ} {h : Fin (K + 1) → ℝ}
    (hh : ∀ j, 0 ≤ h j) (knots : Fin (K + 1) → X) : 0 ≤ ppcNonlocalFit Λ w h knots :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (nonlocalWeight_nonneg hw knots (hh j) k) (integral_nonneg fun _ ↦ sq_nonneg _)
theorem ppcNonlocal_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 ≤ β) {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) {K : ℕ}
    {h : Fin (K + 1) → ℝ} (hh : ∀ j, 0 ≤ h j) (knots : Fin (K + 1) → X) :
    0 ≤ ppcNonlocal Λ β w h knots :=
  add_nonneg (ppcNonlocalFit_nonneg Λ hw hh knots) (mul_nonneg hβ (discreteLen_nonneg knots))

/-- Exact empirical nonlocal double-sum identity (`main.tex:3260-3263`). -/
theorem ppcNonlocal_empirical_eq_sum {ι X : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (pts : ι → X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : ppcNonlocal (empiricalMeasureOfFintype pts) β w h knots =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : Fin (K + 1), ∑ j : Fin (K + 1),
        ∑ i ∈ Finset.univ.filter (fun i ↦ voronoiIndex knots (pts i) = j),
          dist (pts i) (knots k) ^ 2 * nonlocalWeight w h knots j k + β * discreteLen knots := by
  have hint (j k : Fin (K + 1)) : ∫ x in voronoiCell knots j, dist x (knots k) ^ 2
        ∂(empiricalMeasureOfFintype pts : Measure X) = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i ↦ voronoiIndex knots (pts i) = j),
        dist (pts i) (knots k) ^ 2 := by
    have hsm : StronglyMeasurable
        ((voronoiCell knots j).indicator (fun y ↦ dist y (knots k) ^ 2)) :=
      ((continuous_id.dist continuous_const).pow 2).stronglyMeasurable.indicator
        (measurableSet_voronoiCell knots j)
    rw [← integral_indicator (measurableSet_voronoiCell knots j),
      integral_empiricalMeasureOfFintype (x := pts) hsm, smul_eq_mul, Finset.sum_filter]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : voronoiIndex knots (pts i) = j <;> simp [hi])
  rw [ppcNonlocal_apply, ppcNonlocalFit_apply]; congr 1
  simp_rw [hint, mul_left_comm (nonlocalWeight w h knots _ _) (Fintype.card ι : ℝ)⁻¹]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-- Nonlocal objective with fixed Voronoi assignment `part` (`alg:coupled-lloyd-nonlocal`). -/
noncomputable def nonlocalAssignedObj {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (part : X → Fin (K + 1)) (knots : Fin (K + 1) → X) : ℝ :=
  (∑ j : Fin (K + 1), ∑ k : Fin (K + 1), nonlocalWeight w h knots j k *
    ∫ x in {x | part x = j}, dist x (knots k) ^ 2 ∂(Λ : Measure X)) + β * discreteLen knots
theorem nonlocalAssignedObj_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (part : X → Fin (K + 1)) : nonlocalAssignedObj Λ β w h part = fun knots ↦ (∑ j, ∑ k,
      nonlocalWeight w h knots j k * ∫ x in {x | part x = j}, dist x (knots k) ^ 2
        ∂(Λ : Measure X)) + β * discreteLen knots := by rfl
@[simp] theorem nonlocalAssignedObj_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (part : X → Fin (K + 1)) (knots : Fin (K + 1) → X) :
    nonlocalAssignedObj Λ β w h part knots = (∑ j, ∑ k, nonlocalWeight w h knots j k *
      ∫ x in {x | part x = j}, dist x (knots k) ^ 2 ∂(Λ : Measure X)) +
      β * discreteLen knots := by rfl
theorem ppcNonlocal_eq_nonlocalAssignedObj {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) :
    ppcNonlocal Λ β w h knots = nonlocalAssignedObj Λ β w h (voronoiIndex knots) knots := by
  simp only [ppcNonlocal_apply, ppcNonlocalFit_apply, nonlocalAssignedObj_apply, voronoiCell_def]

/-- One iteration of Nonlocal Coupled Lloyd's Algorithm (`alg:coupled-lloyd-nonlocal`). -/
noncomputable def coupledLloydNonlocalStep {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : Fin (K + 1) → X :=
  let ordered := knots ∘ tspOrder knots; let part := voronoiIndex ordered
  let _ : Decidable (∃ knots', IsMinOn (nonlocalAssignedObj Λ β w h part) Set.univ knots') :=
    Classical.propDecidable _
  if hmin : ∃ knots', IsMinOn (nonlocalAssignedObj Λ β w h part) Set.univ knots' then
    Classical.choose hmin
  else ordered
theorem coupledLloydNonlocalStep_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) : coupledLloydNonlocalStep Λ β w h knots =
      let ordered := knots ∘ tspOrder knots; let part := voronoiIndex ordered
      let _ : Decidable (∃ knots', IsMinOn (nonlocalAssignedObj Λ β w h part) Set.univ knots') :=
        Classical.propDecidable _
      if hmin : ∃ knots', IsMinOn (nonlocalAssignedObj Λ β w h part) Set.univ knots' then
        Classical.choose hmin
      else ordered := by rfl
theorem coupledLloydNonlocalStep_isMinOn {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ} (h : Fin (K + 1) → ℝ)
    (knots : Fin (K + 1) → X) (hmin : ∃ knots', IsMinOn
      (nonlocalAssignedObj Λ β w h (voronoiIndex (knots ∘ tspOrder knots))) Set.univ knots') :
    IsMinOn (nonlocalAssignedObj Λ β w h (voronoiIndex (knots ∘ tspOrder knots))) Set.univ
      (coupledLloydNonlocalStep Λ β w h knots) := by
  classical
  rw [coupledLloydNonlocalStep_def]; dsimp only; split_ifs; exact Classical.choose_spec hmin
theorem coupledLloydNonlocalStep_nonlocalAssignedObj_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (w : ℝ → ℝ) {K : ℕ}
    (h : Fin (K + 1) → ℝ) (knots : Fin (K + 1) → X) :
    nonlocalAssignedObj Λ β w h (voronoiIndex (knots ∘ tspOrder knots))
      (coupledLloydNonlocalStep Λ β w h knots) ≤
      ppcNonlocal Λ β w h (knots ∘ tspOrder knots) := by
  classical
  rw [ppcNonlocal_eq_nonlocalAssignedObj, coupledLloydNonlocalStep_def]; dsimp only
  split_ifs with h1 <;> [exact (Classical.choose_spec h1) (mem_univ _); exact le_rfl]

private lemma integrable_dist_sq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (y : X) :
    Integrable (fun x ↦ dist x y ^ 2) (Λ : Measure X) :=
  ((continuous_id.dist continuous_const).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Step 1 for nonlocal consistency: `PPC^K(Λ) ≤ PPC_w^K(Λ)` (`main.tex:3343-3364`). -/
theorem ppcDiscrete_le_ppcNonlocal {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0) {K : ℕ}
    {h : Fin (K + 1) → ℝ} (hh : ∀ j, 0 < h j) (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β knots ≤ ppcNonlocal Λ β w h knots := by
  rw [ppcDiscrete_apply, ppcNonlocal_apply, ppcNonlocalFit_apply, ppcFitSet_range_eq_sum_voronoi]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
  rw [← one_mul (∫ x in voronoiCell knots j, dist x (knots j) ^ 2 ∂(Λ : Measure X)),
    ← sum_nonlocalWeight hw_nonneg hw_zero knots (hh j), Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (integrable_dist_sq Λ _).integrableOn
      (integrable_dist_sq Λ _).integrableOn (measurableSet_voronoiCell knots j) fun x hx ↦
        pow_le_pow_left₀ dist_nonneg (by
          rw [mem_voronoiCell] at hx; simpa [hx] using dist_voronoiIndex_le knots x k) 2)
    (nonlocalWeight_nonneg hw_nonneg knots (hh j).le k)

/-- Step 2 for nonlocal consistency: upper bound on `PPC_w^K` via `PPC^K`
(`main.tex:3381-3425`). -/
theorem ppcNonlocal_le_ppcDiscrete_add {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0)
    (hw_supp : ∀ t ∉ Icc (0 : ℝ) 1, w t = 0) {K : ℕ} {h : Fin (K + 1) → ℝ}
    (hh_pos : ∀ j, 0 < h j) {hbar : ℝ} (hh_le : ∀ j, h j ≤ hbar) (knots : Fin (K + 1) → X) :
    ppcNonlocal Λ β w h knots ≤ ppcDiscrete Λ β knots +
      (2 * Metric.diam (Set.univ : Set X) * (hbar * discreteLen knots) +
        (hbar * discreteLen knots) ^ 2) := by
  let D := Metric.diam (Set.univ : Set X); let L := discreteLen knots
  let E : ℝ := 2 * D * (hbar * L) + (hbar * L) ^ 2; have hL0 := discreteLen_nonneg knots
  have hhbar0 : 0 ≤ hbar := (hh_pos 0).le.trans (hh_le 0)
  have hcell (j k : Fin (K + 1)) : nonlocalWeight w h knots j k *
        ∫ x in voronoiCell knots j, dist x (knots k) ^ 2 ∂(Λ : Measure X) ≤
      nonlocalWeight w h knots j k * (∫ x in voronoiCell knots j, dist x (knots j) ^ 2
        ∂(Λ : Measure X) + ((Λ : Measure X) (voronoiCell knots j)).toReal * E) := by
    by_cases hw0 : nonlocalWeight w h knots j k = 0; · rw [hw0, zero_mul, zero_mul]
    have hjk : dist (knots j) (knots k) ≤ hbar * L := (dist_le_discreteArcDist knots j k).trans
      ((discreteArcDist_le_of_nonlocalWeight_ne_zero hw_supp knots (hh_pos j) hw0).trans
        (mul_le_mul_of_nonneg_right (hh_le j) hL0))
    refine mul_le_mul_of_nonneg_left (le_of_le_of_eq (setIntegral_mono_on (integrable_dist_sq Λ
      _).integrableOn ((integrable_dist_sq Λ _).add (integrable_const E)).integrableOn
      (measurableSet_voronoiCell knots j) fun x _ ↦ by
        have hxD : dist x (knots j) ≤ D :=
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ _)
        have hsq := pow_le_pow_left₀ dist_nonneg
          ((dist_triangle x (knots j) (knots k)).trans (add_le_add le_rfl hjk)) 2
        change dist x (knots k) ^ 2 ≤ dist x (knots j) ^ 2 + E; dsimp only [E]
        nlinarith [mul_nonneg hhbar0 hL0]) ?_)
      (nonlocalWeight_nonneg hw_nonneg knots (hh_pos j).le k)
    simp only [Pi.add_apply, integral_add (integrable_dist_sq Λ _).integrableOn
      (integrable_const E).integrableOn, setIntegral_const, smul_eq_mul, Measure.real_def]
  have hmeas_sum : ∑ j : Fin (K + 1), ((Λ : Measure X) (voronoiCell knots j)).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ← measure_biUnion_finset
      (fun _ _ _ _ hij ↦ pairwise_disjoint_voronoiCell knots hij) (fun j _ ↦
        measurableSet_voronoiCell knots j), show (⋃ j ∈ (Finset.univ : Finset (Fin (K + 1))),
        voronoiCell knots j) = Set.univ by simpa using iUnion_voronoiCell knots,
      measure_univ, ENNReal.toReal_one]
  rw [ppcNonlocal_apply, ppcNonlocalFit_apply, ppcDiscrete_apply, ppcFitSet_range_eq_sum_voronoi]
  have hfit : ∑ j : Fin (K + 1), ∑ k : Fin (K + 1), nonlocalWeight w h knots j k *
        ∫ x in voronoiCell knots j, dist x (knots k) ^ 2 ∂(Λ : Measure X) ≤ (∑ j : Fin (K + 1),
      ∫ x in voronoiCell knots j, dist x (knots j) ^ 2 ∂(Λ : Measure X)) + E :=
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcell j k).trans_eq <| by
      simp_rw [← Finset.sum_mul, fun j ↦ sum_nonlocalWeight hw_nonneg hw_zero knots (hh_pos j),
        one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hmeas_sum, one_mul]
  linarith

/-- Grid time `knotTime 0` is `0` when `0 < K`. -/
theorem knotTime_zero {K : ℕ} (hK : 0 < K) : knotTime (0 : Fin (K + 1)) = 0 :=
  Subtype.ext (by simp [knotTime_coe hK])

/-- Grid time `knotTime (Fin.last K)` is `1` when `0 < K`. -/
theorem knotTime_last {K : ℕ} (hK : 0 < K) : knotTime (Fin.last K) = 1 :=
  Subtype.ext (by simp [knotTime_coe hK, (Nat.cast_pos.mpr hK).ne'])

private lemma isBoundedUnder_ge_zero {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr (Eventually.of_forall hf)⟩
private lemma isBoundedUnder_le_const {f : ℕ → ℝ} {B : ℝ} (h : ∀ k, f k ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop f := ⟨B, eventually_map.mpr (Eventually.of_forall h)⟩

/-- Length penalty lower bound `β * curveLen γ ≤ ppc Λ β γ`. -/
theorem mul_curveLen_le_ppc {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) (γ : C(I, X)) : β * curveLen γ ≤ ppc Λ β γ :=
  ppc_def Λ β γ ▸ le_add_of_nonneg_left (ppcFit_nonneg Λ γ)

/-- Discrete length penalty lower bound `β * discreteLen knots ≤ ppcDiscrete Λ β knots`. -/
theorem mul_discreteLen_le_ppcDiscrete {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) :
    β * discreteLen knots ≤ ppcDiscrete Λ β knots :=
  ppcDiscrete_apply Λ β knots ▸ le_add_of_nonneg_left (ppcFitSet_nonneg Λ _)

/-- Discrete polygonal length of sampled knots on an AC curve is bounded by `curveLen η`. -/
theorem discreteLen_sampleKnots_le_of_isAC {X : Type*} [PseudoMetricSpace X] {η : C(I, X)}
    (hη : IsACCurve η) (K : ℕ) : discreteLen (sampleKnots η K) ≤ curveLen η := by
  rcases eq_or_ne K 0 with rfl | hK; · simpa using curveLen_nonneg η
  have hKp := Nat.pos_of_ne_zero hK
  have hch := ofReal_discreteChainLength_le_curveLength (γ := (η : I → X)) fun i j hij ↦ by
    change (knotTime i : ℝ) ≤ (knotTime j : ℝ); rw [knotTime_coe hKp, knotTime_coe hKp]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
  rw [discreteChainLength_apply, show (∑ i : Fin K, dist (η (knotTime i.castSucc))
    (η (knotTime i.succ))) = discreteLen (sampleKnots η K) by rw [discreteLen_apply]; simp] at hch
  have hr := ENNReal.toReal_mono hη.curveLength_lt_top.ne hch
  rwa [ENNReal.toReal_ofReal (discreteLen_nonneg _), ← curveLen_def] at hr

/-- Upper bound on `ppcDiscrete Λ β (sampleKnots η K)` via `diam(X)^2 + β * curveLen η`. -/
theorem ppcDiscrete_sampleKnots_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 ≤ β) {η : C(I, X)}
    (hη : IsACCurve η) (K : ℕ) :
    ppcDiscrete Λ β (sampleKnots η K) ≤ Metric.diam (Set.univ : Set X) ^ 2 + β * curveLen η :=
  ppcDiscrete_apply Λ β _ ▸ add_le_add (ppcFitSet_le_diam_sq _ _)
    (mul_le_mul_of_nonneg_left (discreteLen_sampleKnots_le_of_isAC hη K) hβ)

/-- Weak-* convergence of discrete fit sets along uniform knot samples of a Lipschitz curve. -/
theorem tendsto_ppcFitSet_sampleKnots_of_lipschitz {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {η : C(I, X)} {L : ℝ≥0} (hLip : LipschitzWith L η) :
    Tendsto (fun n ↦ ppcFitSet (Λ n) (Set.range (sampleKnots η (M n)))) atTop
      (𝓝 (ppcFit Λ₀ η)) := by
  let sc (K : ℕ) (t : I) : X := sampleKnots η K ⟨⌊(K : ℝ) * t⌋₊,
    Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg K) t.2.2))⟩
  have hcurve : Tendsto (fun n ↦ ppcFitFun (Λ n) (sc (M n))) atTop (𝓝 (ppcFitFun Λ₀ η)) :=
    ppcFitFun_tendsto_of_tendsto hΛ fun ε hε ↦ by
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((L : ℝ) / ε)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.eventually_ge_atTop (max K₀ 1))
      refine ⟨N, fun n hn t ↦ ?_⟩
      have hMn1 : 1 ≤ M n := (le_max_right K₀ 1).trans (hN n hn)
      have hMn0 : (0 : ℝ) < M n := Nat.cast_pos.mpr hMn1
      have hdist : dist (sc (M n) t) (η t) ≤ (L : ℝ) / M n := by
        dsimp only [sc]; rw [sampleKnots_apply, div_eq_mul_one_div]
        refine (hLip.dist_le_mul _ t).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        rw [Subtype.dist_eq, Real.dist_eq, knotTime_coe hMn1, abs_sub_comm]
        change |t - (⌊(M n : ℝ) * t⌋₊ : ℝ) / M n| ≤ 1 / M n
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' hMn0).mpr
          (Nat.floor_le (mul_nonneg hMn0.le t.2.1))))]
        linarith [(lt_div_iff₀' hMn0).mpr (Nat.lt_floor_add_one ((M n : ℝ) * t)),
          add_div (⌊(M n : ℝ) * t⌋₊ : ℝ) 1 (M n)]
      exact hdist.trans_lt ((div_lt_iff₀ hMn0).mpr (by
        linarith [(div_lt_iff₀ hε).mp
          (hK₀.trans_le (Nat.cast_le.mpr ((le_max_left K₀ 1).trans (hN n hn))))]))
  rw [ppcFit_eq_ppcFitFun]; refine hcurve.congr' ?_
  filter_upwards [hM.eventually_ge_atTop 1] with n hn
  have hrg : Set.range (sc (M n)) = Set.range (sampleKnots η (M n)) := Subset.antisymm
    (by rintro _ ⟨t, rfl⟩; exact Set.mem_range_self _)
    (by rintro _ ⟨k, rfl⟩; refine ⟨knotTime k, congrArg (sampleKnots η (M n)) (Fin.ext ?_)⟩
        change ⌊(M n : ℝ) * (knotTime k : ℝ)⌋₊ = k.1
        rw [knotTime_coe hn, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne', Nat.floor_natCast])
  rw [ppcFitFun_apply, ppcFitSet_apply, hrg]

/-- Limsup upper bound from uniform knot-sampling comparison along Lipschitz curves. -/
theorem limsup_ppcDiscrete_le_of_sampleKnots {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) {η : C(I, X)}
    (hη : IsACCurve η) {L : ℝ≥0} (hLip : LipschitzWith L η)
    (hle : ∀ k, D k ≤ ppcDiscrete (Λ k) β (sampleKnots η (M k))) :
    limsup D atTop ≤ ppc Λ₀ β η :=
  have hup : Tendsto (fun k ↦ ppcFitSet (Λ k) (Set.range (sampleKnots η (M k))) +
      β * curveLen η) atTop (𝓝 (ppc Λ₀ β η)) := ppc_def Λ₀ β η ▸
    (tendsto_ppcFitSet_sampleKnots_of_lipschitz hΛ hM hLip).add tendsto_const_nhds
  (limsup_le_limsup (Eventually.of_forall fun k ↦ (hle k).trans (ppcDiscrete_apply (Λ k) β _ ▸
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (discreteLen_sampleKnots_le_of_isAC hη _) hβ)))
    (isBoundedUnder_ge_zero hD).isCoboundedUnder_le hup.isBoundedUnder_le).trans_eq hup.limsup_eq

/-- Core subsequential optimality and length-convergence step for constrained discrete curves. -/
theorem discrete_to_continuum_core {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β)
    {P : C(I, X) → Prop} {γ_star : ℕ → C(I, X)} (hγ_ac : ∀ n, IsACCurve (γ_star n))
    {D_val : ℕ → ℝ} (hD_nonneg : ∀ n, 0 ≤ D_val n) {B : ℝ} (hD_bdd : ∀ n, D_val n ≤ B)
    (h_ppc_le : ∀ n, ppc (Λ n) β (γ_star n) ≤ D_val n) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {γ₀ : C(I, X)} (hlim : Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀)) (hac₀ : IsACCurve γ₀)
    (hP₀ : P γ₀) (hbound : ∀ η : C(I, X), IsACCurve η → P η →
      limsup (fun k ↦ D_val (φ k)) atTop ≤ ppc Λ₀ β η) :
    (∀ η : C(I, X), IsACCurve η → P η → ppc Λ₀ β γ₀ ≤ ppc Λ₀ β η) ∧
      Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) := by
  have hΛφ := hΛ.comp hφ.tendsto_atTop
  have hbdd_up := isBoundedUnder_le_const fun k ↦ hD_bdd (φ k)
  have hbdd_pg := isBoundedUnder_ge_zero fun k ↦ ppc_nonneg (Λ (φ k)) hβ.le (γ_star (φ k))
  have hbdd_pu := isBoundedUnder_le_const fun k ↦ (h_ppc_le (φ k)).trans (hD_bdd (φ k))
  have hlsc := ppc_liminf_le hΛφ hβ (fun k ↦ hγ_ac (φ k)) hac₀ hlim hbdd_pu.isCoboundedUnder_ge
  have hpt := tendsto_of_le_liminf_of_limsup_le hlsc ((limsup_le_limsup
    (Eventually.of_forall fun k ↦ h_ppc_le (φ k)) hbdd_pg.isCoboundedUnder_le hbdd_up).trans
    (hbound γ₀ hac₀ hP₀)) hbdd_pu
  have hmul : Tendsto (fun k ↦ β * curveLen (γ_star (φ k))) atTop (𝓝 (β * curveLen γ₀)) := by
    rw [← show ppc Λ₀ β γ₀ - ppcFit Λ₀ γ₀ = β * curveLen γ₀ by rw [ppc_def, add_sub_cancel_left]]
    exact (hpt.sub (ppcFit_tendsto hΛφ hlim)).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [ppc_def, add_sub_cancel_left]
  exact ⟨fun η hη hP ↦ (hlsc.trans (liminf_le_liminf (Eventually.of_forall fun k ↦ h_ppc_le (φ k))
      hbdd_pg hbdd_up.isCoboundedUnder_ge)).trans ((liminf_le_limsup hbdd_up
      (isBoundedUnder_ge_zero fun k ↦ hD_nonneg (φ k))).trans (hbound η hη hP)),
    by simpa [mul_comm, hβ.ne'] using hmul.div_const β⟩

/-- General subsequential discrete-to-continuum convergence framework over closed constraints. -/
theorem discrete_to_continuum_constSpeed_main {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β)
    {P : C(I, X) → Prop} {γ_star : ℕ → C(I, X)} (hγ_cs : ∀ n, HasConstSpeed (γ_star n))
    {D_val : ℕ → ℝ} (hD_nonneg : ∀ n, 0 ≤ D_val n) {B : ℝ} (hD_bdd : ∀ n, D_val n ≤ B)
    (h_ppc_le : ∀ n, ppc (Λ n) β (γ_star n) ≤ D_val n)
    (h_len_le : ∀ n, β * curveLen (γ_star n) ≤ D_val n)
    (hP_lim : ∀ {φ : ℕ → ℕ} {γ₀ : C(I, X)}, StrictMono φ → Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) →
      P γ₀) (hbound : ∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto (γ_star ∘ φ) atTop
      (𝓝 γ₀) → IsACCurve γ₀ → ∀ η : C(I, X), IsACCurve η → P η →
      limsup (fun k ↦ D_val (φ k)) atTop ≤ ppc Λ₀ β η) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ HasConstSpeed γ₀ ∧ P γ₀ ∧
      Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) ∧ (∀ η : C(I, X), IsACCurve η → P η →
        ppc Λ₀ β γ₀ ≤ ppc Λ₀ β η) ∧ Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop
        (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) →
      IsACCurve γ₀ → P γ₀ ∧ (∀ η : C(I, X), IsACCurve η → P η → ppc Λ₀ β γ₀ ≤ ppc Λ₀ β η) ∧
        HasConstSpeed γ₀ ∧ Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop
          (𝓝 (curveLen γ₀))) := by
  have hpart2 : ∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) →
      IsACCurve γ₀ → P γ₀ ∧ (∀ η : C(I, X), IsACCurve η → P η → ppc Λ₀ β γ₀ ≤ ppc Λ₀ β η) ∧
        HasConstSpeed γ₀ ∧ Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) :=
    fun φ γ₀ hφ hlim hac₀ ↦
      let ⟨hmin₀, hlen⟩ := discrete_to_continuum_core hΛ hβ (fun n ↦ (hγ_cs n).isACCurve)
        hD_nonneg hD_bdd h_ppc_le hφ hlim hac₀ (hP_lim hφ hlim) (hbound φ γ₀ hφ hlim hac₀)
      ⟨hP_lim hφ hlim, hmin₀, hasConstSpeed_of_tendsto_of_tendsto_curveLen (γ_star ∘ φ) γ₀
        (fun k ↦ hγ_cs (φ k)) (fun t ↦ (continuous_eval_const t).tendsto γ₀ |>.comp hlim) hlen,
        hlen⟩
  obtain ⟨φ, γ₀, hφ, hac₀, hlim, _⟩ := curveLen_compact_of_constSpeed_bdd γ_star hγ_cs
    ⟨B / β, by rintro _ ⟨n, rfl⟩; exact (le_div_iff₀' hβ).mpr ((h_len_le n).trans (hD_bdd n))⟩
  obtain ⟨hP₀, hmin₀, hcs₀, hlen₀⟩ := hpart2 φ γ₀ hφ hlim hac₀
  exact ⟨⟨φ, γ₀, hφ, hcs₀, hP₀, hlim, hmin₀, hlen₀⟩, hpart2⟩

/-- Discrete-to-continuum convergence for `δ_n`-near minimizers of `ppcNonlocal`
(`prop:discrete-nonlocal-to-continuum`, `main.tex:3283-3289, 3328-3450`). -/
theorem discrete_nonlocal_to_continuum_approx {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {β : ℝ} (hβ : 0 < β) {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0)
    (hw_supp : ∀ t ∉ Icc (0 : ℝ) 1, w t = 0) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {h : ∀ n, Fin (M n + 1) → ℝ} (hh_pos : ∀ n j, 0 < h n j) {hbar : ℕ → ℝ}
    (hh_le : ∀ n j, h n j ≤ hbar n) (hhbar_tend : Tendsto hbar atTop (𝓝 0)) {δ : ℕ → ℝ}
    (hδ_tend : Tendsto δ atTop (𝓝 0)) {knots_star : ∀ n, Fin (M n + 1) → X}
    (hnear : ∀ n (knots : Fin (M n + 1) → X),
      ppcNonlocal (Λ n) β w (h n) (knots_star n) ≤ ppcNonlocal (Λ n) β w (h n) knots + δ n) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ HasConstSpeed γ₀ ∧ Tendsto ((fun n ↦
      piecewiseGeodesicConstSpeed (knots_star n)) ∘ φ) atTop (𝓝 γ₀) ∧ IsPPCMinimizer Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop
        (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto ((fun n ↦ piecewiseGeodesicConstSpeed
      (knots_star n)) ∘ φ) atTop (𝓝 γ₀) → IsACCurve γ₀ → IsPPCMinimizer Λ₀ β γ₀ ∧
        HasConstSpeed γ₀ ∧ Tendsto (fun k ↦ curveLen
          (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop (𝓝 (curveLen γ₀))) := by
  let D := Metric.diam (Set.univ : Set X); obtain ⟨x₀⟩ := Λ₀.nonempty
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ_tend.eventually (Iio_mem_nhds one_pos))
  let Δ := max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ δ)
  have hdisc_bdd : ∀ n, ppcDiscrete (Λ n) β (knots_star n) ≤ D ^ 2 + Δ := fun n ↦ by
    have h3 := ppcNonlocal_le_ppcDiscrete_add (Λ n) β hw_nonneg hw_zero hw_supp
      (hh_pos n) (hh_le n) (fun _ ↦ x₀)
    rw [discreteLen_const, mul_zero, mul_zero, zero_pow two_ne_zero, add_zero, add_zero] at h3
    have hΔ : δ n ≤ Δ := if hn : n < N then (Finset.le_sup' δ
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _) else
      (hN n (not_lt.mp hn)).le.trans (le_max_left _ _)
    linarith [ppcDiscrete_le_ppcNonlocal (Λ n) β hw_nonneg hw_zero (hh_pos n) (knots_star n),
      hnear n (fun _ ↦ x₀), ppcDiscrete_le_diam_sq (Λ n) β (K := M n) x₀, hΔ]
  have hmain := discrete_to_continuum_constSpeed_main hΛ hβ (P := fun _ ↦ True)
    (fun n ↦ piecewiseGeodesicConstSpeed_hasConstSpeed _) (fun n ↦ ppcDiscrete_nonneg (Λ n)
      hβ.le _) hdisc_bdd (fun n ↦ ppc_piecewiseGeodesicConstSpeed_le (Λ n) β _)
    (fun n ↦ by rw [piecewiseGeodesicConstSpeed_curveLen, ← discreteLen_apply]
                exact mul_discreteLen_le_ppcDiscrete (Λ n) β _) (fun _ _ ↦ trivial)
    (fun φ _ hφ _ _ η hη _ ↦ by
      let η_hat := constSpeedReparam η; have hη_hat := constSpeedReparam_hasConstSpeed hη
      have h1 : Tendsto (fun k ↦ hbar (φ k) * curveLen η_hat) atTop (𝓝 0) := by
        simpa using (hhbar_tend.comp hφ.tendsto_atTop).mul_const (curveLen η_hat)
      let err (k : ℕ) :=
        2 * D * (hbar (φ k) * curveLen η_hat) + (hbar (φ k) * curveLen η_hat) ^ 2 + δ (φ k)
      have herr : Tendsto err atTop (𝓝 0) := by simpa [err] using
        ((tendsto_const_nhds.mul h1).add (h1.pow 2)).add (hδ_tend.comp hφ.tendsto_atTop)
      have hle : ∀ k, ppcDiscrete (Λ (φ k)) β (knots_star (φ k)) ≤
          ppcDiscrete (Λ (φ k)) β (sampleKnots η_hat (M (φ k))) + err k := fun k ↦ by
        have hh0 : 0 ≤ hbar (φ k) := (hh_pos (φ k) 0).le.trans (hh_le (φ k) 0)
        have hm := mul_le_mul_of_nonneg_left (discreteLen_sampleKnots_le hη_hat (M (φ k))) hh0
        dsimp only [err]; linarith [ppcDiscrete_le_ppcNonlocal (Λ (φ k)) β hw_nonneg hw_zero
          (hh_pos (φ k)) (knots_star (φ k)), hnear (φ k) (sampleKnots η_hat (M (φ k))),
          ppcNonlocal_le_ppcDiscrete_add (Λ (φ k)) β hw_nonneg hw_zero hw_supp
            (hh_pos (φ k)) (hh_le (φ k)) (sampleKnots η_hat (M (φ k))),
          pow_le_pow_left₀ (mul_nonneg hh0 (discreteLen_nonneg _)) hm 2, mul_le_mul_of_nonneg_left
            hm (mul_nonneg two_pos.le (Metric.diam_nonneg (s := (Set.univ : Set X))))]
      have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ppcDiscrete (Λ (φ k)) β
          (sampleKnots η_hat (M (φ k)))) := isBoundedUnder_le_const fun k ↦
        ppcDiscrete_sampleKnots_le (Λ (φ k)) hβ.le hη_hat.isACCurve _
      let ⟨E, hE⟩ := herr.isBoundedUnder_le
      have hsup := (limsup_add_le (isBoundedUnder_ge_zero fun k ↦
        ppcDiscrete_nonneg (Λ (φ k)) hβ.le _) hbdd herr.isBoundedUnder_ge.isCoboundedUnder_le
        herr.isBoundedUnder_le).trans_eq (by rw [herr.limsup_eq, add_zero])
      exact ((limsup_le_limsup (Eventually.of_forall hle) (isBoundedUnder_ge_zero fun k ↦
        ppcDiscrete_nonneg (Λ (φ k)) hβ.le _).isCoboundedUnder_le ⟨_, eventually_map.mpr
        ((eventually_map.mp hE).mono fun _ hk ↦ add_le_add (ppcDiscrete_sampleKnots_le _
          hβ.le hη_hat.isACCurve _) hk)⟩).trans (hsup.trans (discrete_to_continuum_step2
          (hΛ.comp hφ.tendsto_atTop) hβ.le (hM.comp hφ.tendsto_atTop) hη_hat))).trans_eq
        (ppc_constSpeedReparam Λ₀ β hη))
  exact ⟨let ⟨φ, γ₀, hφ, hcs₀, _, hlim, hmin₀, hlen₀⟩ := hmain.1; ⟨φ, γ₀, hφ, hcs₀, hlim,
      (isPPCMinimizer_iff Λ₀ β γ₀).mpr ⟨hcs₀.isACCurve, fun η hη ↦ hmin₀ η hη trivial⟩, hlen₀⟩,
    fun φ γ₀ hφ hlim hac₀ ↦ let ⟨_, hmin₀, hcs₀, hlen₀⟩ := hmain.2 φ γ₀ hφ hlim hac₀
      ⟨(isPPCMinimizer_iff Λ₀ β γ₀).mpr ⟨hac₀, fun η hη ↦ hmin₀ η hη trivial⟩, hcs₀, hlen₀⟩⟩

/-- Discrete-to-continuum convergence for exact minimizers of `ppcNonlocal`
(`prop:discrete-nonlocal-to-continuum`). -/
theorem discrete_nonlocal_to_continuum {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {β : ℝ} (hβ : 0 < β) {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ w t) (hw_zero : 0 < w 0)
    (hw_supp : ∀ t ∉ Icc (0 : ℝ) 1, w t = 0) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {h : ∀ n, Fin (M n + 1) → ℝ} (hh_pos : ∀ n j, 0 < h n j) {hbar : ℕ → ℝ}
    (hh_le : ∀ n j, h n j ≤ hbar n) (hhbar_tend : Tendsto hbar atTop (𝓝 0))
    {knots_star : ∀ n, Fin (M n + 1) → X}
    (hmin : ∀ n, IsMinOn (ppcNonlocal (Λ n) β w (h n)) Set.univ (knots_star n)) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ ∧ HasConstSpeed γ₀ ∧ Tendsto ((fun n ↦
      piecewiseGeodesicConstSpeed (knots_star n)) ∘ φ) atTop (𝓝 γ₀) ∧ IsPPCMinimizer Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop
        (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ → Tendsto ((fun n ↦ piecewiseGeodesicConstSpeed
      (knots_star n)) ∘ φ) atTop (𝓝 γ₀) → IsACCurve γ₀ → IsPPCMinimizer Λ₀ β γ₀ ∧
        HasConstSpeed γ₀ ∧ Tendsto (fun k ↦ curveLen
          (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop (𝓝 (curveLen γ₀))) :=
  discrete_nonlocal_to_continuum_approx hΛ hβ hw_nonneg hw_zero hw_supp hM hh_pos hh_le hhbar_tend
    (δ := 0) tendsto_const_nhds fun n knots ↦ by simpa using hmin n (mem_univ knots)

end NonlocalDiscretization

section SharedCurveHelpers

/-- Constant-speed reparametrization preserves the initial point `γ 0`. -/
theorem constSpeedReparam_zero {X : Type*} [MetricSpace X] {γ : C(I, X)} (hγ : IsACCurve γ) :
    constSpeedReparam γ 0 = γ 0 := by
  obtain ⟨φ, _, _, _, h0, _, _, _, hc, rfl⟩ := const_speed_reparam hγ
  simpa [h0] using (hc 0).symm

/-- Constant-speed reparametrization preserves the terminal point `γ 1`. -/
theorem constSpeedReparam_one {X : Type*} [MetricSpace X] {γ : C(I, X)} (hγ : IsACCurve γ) :
    constSpeedReparam γ 1 = γ 1 := by
  obtain ⟨φ, _, _, _, _, h1, _, _, hc, rfl⟩ := const_speed_reparam hγ
  simpa [h1] using (hc 1).symm

/-- Constant-speed piecewise geodesic starts at `knots 0` for `0 < K`. -/
theorem constSpeedReparam_piecewiseGeodesic_zero {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] {K : ℕ} (hK : 0 < K) (knots : Fin (K + 1) → X) :
    constSpeedReparam (piecewiseGeodesic knots) 0 = knots 0 := by
  rw [constSpeedReparam_zero (piecewiseGeodesic_isACCurve _), ← knotTime_zero hK,
    piecewiseGeodesic_knot]

/-- Constant-speed piecewise geodesic ends at `knots (Fin.last K)` for `0 < K`. -/
theorem constSpeedReparam_piecewiseGeodesic_last {X : Type*} [MetricSpace X]
    [IsGeodesicSpace X] {K : ℕ} (hK : 0 < K) (knots : Fin (K + 1) → X) :
    constSpeedReparam (piecewiseGeodesic knots) 1 = knots (Fin.last K) := by
  rw [constSpeedReparam_one (piecewiseGeodesic_isACCurve _), ← knotTime_last hK,
    piecewiseGeodesic_knot]

private lemma one_div_add_one_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by positivity)
private lemma tendsto_add_one_div (M : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ M + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 M) := by
  simpa using (tendsto_const_nhds (x := M)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
private lemma exists_minimizing_seq {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (P : α → Prop)
    (hex : ∃ a, P a) : ∃ (m : ℝ) (a : ℕ → α), (∀ x, P x → m ≤ f x) ∧
      ∀ n : ℕ, P (a n) ∧ f (a n) < m + 1 / ((n : ℝ) + 1) := by
  let S : Set ℝ := {r | ∃ x, P x ∧ f x = r}; obtain ⟨x₀, hx₀⟩ := hex
  have hS : S.Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  choose x hx hlt using fun n : ℕ ↦
    let ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt hS
      (lt_add_of_pos_right (sInf S) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    (⟨x, hx, h⟩ : ∃ x, P x ∧ f x < sInf S + 1 / ((n : ℝ) + 1))
  exact ⟨sInf S, x, fun z hz ↦ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ hf _⟩ ⟨z, hz, rfl⟩,
    fun n ↦ ⟨hx n, hlt n⟩⟩

/-- Upper bound on `ppc` by discrete fit plus `β * L` when all knots lie on `γ`. -/
theorem ppc_le_of_range_curveLen {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {γ : C(I, X)} {K : ℕ} (knots : Fin (K + 1) → X) (hsub : Set.range knots ⊆ Set.range γ)
    {L : ℝ} (hlen : curveLen γ = L) : ppc Λ β γ ≤ ppcFitSet Λ (Set.range knots) + β * L :=
  ppc_def Λ β γ ▸ ppcFit_eq_ppcFitFun Λ γ ▸ ppcFitFun_eq_ppcFitSet Λ γ ▸ hlen ▸
    add_le_add (ppcFitSet_mono Λ (Set.range_nonempty _) hsub) le_rfl

/-- Existence of constant-speed `PPC` minimizers over a closed, reparametrization-invariant
predicate `P`. -/
theorem exists_constSpeed_minimizer_of_closed {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 < β)
    {P : C(I, X) → Prop} (hP_rep : ∀ {η : C(I, X)}, IsACCurve η → P η → P (constSpeedReparam η))
    (hP_cl : ∀ {γ : ℕ → C(I, X)} {φ : ℕ → ℕ} {γ_star : C(I, X)}, (∀ n, P (γ n)) →
      Tendsto (γ ∘ φ) atTop (𝓝 γ_star) → P γ_star) (hex : ∃ η : C(I, X), IsACCurve η ∧ P η) :
    ∃ γ : C(I, X), HasConstSpeed γ ∧ IsACCurve γ ∧ P γ ∧
      ∀ η : C(I, X), IsACCurve η → P η → ppc Λ β γ ≤ ppc Λ β η := by
  obtain ⟨M, η, hM_le, hη⟩ := exists_minimizing_seq (ppc Λ β) (ppc_nonneg Λ hβ.le)
    (fun η ↦ IsACCurve η ∧ P η) hex
  let γ : ℕ → C(I, X) := fun n ↦ constSpeedReparam (η n)
  have hγ_cs : ∀ n, HasConstSpeed (γ n) := fun n ↦ constSpeedReparam_hasConstSpeed (hη n).1.1
  have hγ_P : ∀ n, P (γ n) := fun n ↦ hP_rep (hη n).1.1 (hη n).1.2
  have hγ_lt : ∀ n, ppc Λ β (γ n) < M + 1 / ((n : ℝ) + 1) :=
    fun n ↦ (ppc_constSpeedReparam Λ β (hη n).1.1).symm ▸ (hη n).2
  obtain ⟨φ, γ_star, hφ, hac, hlim, _⟩ := curveLen_compact_of_constSpeed_bdd γ hγ_cs
    ⟨(M + 1) / β, by rintro _ ⟨n, rfl⟩; exact (le_div_iff₀' hβ).mpr (by
      dsimp; linarith [mul_curveLen_le_ppc Λ β (γ n), hγ_lt n, one_div_add_one_le_one n])⟩
  have hp_lim : Tendsto (fun k ↦ ppc Λ β (γ (φ k))) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_add_one_div M hφ)
      (fun k ↦ hM_le (γ (φ k)) ⟨(hγ_cs (φ k)).isACCurve, hγ_P (φ k)⟩) fun k ↦ (hγ_lt (φ k)).le
  have hlsc := ppc_liminf_le tendsto_const_nhds hβ (fun k ↦ (hγ_cs (φ k)).isACCurve) hac hlim
    hp_lim.isCoboundedUnder_ge
  rw [hp_lim.liminf_eq] at hlsc
  exact ⟨constSpeedReparam γ_star, constSpeedReparam_hasConstSpeed hac,
    (constSpeedReparam_hasConstSpeed hac).isACCurve, hP_rep hac (hP_cl hγ_P hlim),
    fun η hη hP ↦ (ppc_constSpeedReparam Λ β hac).trans_le (hlsc.trans (hM_le η ⟨hη, hP⟩))⟩

end SharedCurveHelpers

end Papers.arxiv_2505_04168
