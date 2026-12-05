module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence of
   Birkhoff ergodic averages", arXiv:2507.16740, https://arxiv.org/abs/2507.16740v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2507_16740.Defs

/-!
# Rokhlin Tower Boundary Estimates, Mean Decorrelation, and Single-Step Slowdown

This module formalizes the intermediate analytical and ergodic-theoretic steps in Section 1 and
Section 2 of Valery V. Ryzhikov, *"Slow convergence of Birkhoff ergodic averages"*
(`arXiv:2507.16740v1`):

- Pointwise ergodic convergence in probability (`tendsto_measureReal_cubeErgodicAverage_sub_lt`),
  providing arbitrarily large times $N > M$ where
  $\mu(\{x : |A(x, N, g) - \int g\,d\mu| < \eta\}) > 1 - \delta$ (`e00slow.tex:42`,
  `e00slow.tex:64`).
- Quantitative $Q_N$-orbit boundary measure bound (`measureReal_cubeOrbitBoundary_tower_le`) for
  any disjoint Rokhlin cube tower $E = \bigsqcup_{w \in Q_h} (w +_{\mathrm{v}} B)$ of height
  $h \ge N \ge 1$.
- Integral invariance of cubic ergodic averages (`integral_cubeErgodicAverage`) and asymptotic
  von Neumann mean-ergodic decorrelation (`exists_height_tower_integral_indicator_compl_sub_lt`)
  showing that for large tower heights $h$, $C = X \setminus E$ satisfies
  $\left|\int_X g \mathbf{1}_C\,d\mu - \mu(C) \int_X g\,d\mu\right| < \delta$ (`e00slow.tex:46–53`).
- Single-step slowdown construction (`exists_single_step_slowdown_tower`) producing a time
  $N > M$ and a Rokhlin cube tower $E = \bigsqcup_{w \in Q_h} (w +_{\mathrm{v}} B)$ of prescribed
  measure $\varepsilon \in (0, 1)$ that simultaneously concentrates $A(x, N, g)$, has small
  $Q_N$-orbit boundary, shifts the integral by $\approx \varepsilon \int g\,d\mu$, and forces
  $\mu(\{x : |A(x, N, g \mathbf{1}_{X \setminus E}) - \int g \mathbf{1}_{X \setminus E}\,d\mu|
  > \varepsilon / 2\}) > 1 - \delta$ when $\int g\,d\mu = 2$ (`e00slow.tex:41–69`).

## Main declarations

- `Papers.arxiv_2507_16740.tendsto_measureReal_cubeErgodicAverage_sub_lt`,
  `Papers.arxiv_2507_16740.exists_gt_measureReal_cubeErgodicAverage_sub_lt`: convergence in
  measure of cubic ergodic averages.
- `Papers.arxiv_2507_16740.measureReal_cubeOrbitBoundary_tower_le`: upper bound
  $((h + N)/h)^n - ((h - N)/h)^n$ on the real measure of the $Q_N$-orbit boundary of a height-$h$
  Rokhlin cube tower.
- `Papers.arxiv_2507_16740.integral_cubeErgodicAverage`: measure-preserving invariance
  $\int_X A(x, M, g)\,d\mu = \int_X g\,d\mu$.
- `Papers.arxiv_2507_16740.exists_height_tower_integral_indicator_compl_sub_lt`,
  `Papers.arxiv_2507_16740.integral_sub_integral_indicator_compl_gt`: von Neumann mean-ergodic
  decorrelation on tower complements and the $0.9 \varepsilon \int f_0\,d\mu$ integral drop.
- `Papers.arxiv_2507_16740.exists_single_step_slowdown_tower`,
  `Papers.arxiv_2507_16740.measureReal_single_step_deviation_gt`: single-step Rokhlin tower
  slowdown construction and deviation bound.

## Source correspondence

- `e00slow.tex` (lines 41–45, 63–65, 114–117, 136–138):
  `tendsto_measureReal_cubeErgodicAverage_sub_lt`,
  `exists_gt_measureReal_cubeErgodicAverage_sub_lt`.
- `e00slow.tex` (lines 46–53, 119–126):
  `integral_cubeErgodicAverage`,
  `exists_height_tower_integral_indicator_compl_sub_lt`,
  `integral_sub_integral_indicator_compl_gt`.
- `e00slow.tex` (lines 54–69, 96, 127–143, 169):
  `measureReal_cubeOrbitBoundary_tower_le`,
  `exists_single_step_slowdown_tower`,
  `measureReal_single_step_deviation_gt`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2507_16740

/-! ### 1. Convergence in Probability of Cubic Ergodic Averages -/

section ErgodicConcentration

variable {n : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]

/-- Measurability of `cubeErgodicAverage n (· +ᵥ ·) N g` for an `AEStronglyMeasurable` observable.
-/
theorem aestronglyMeasurable_cubeErgodicAverage [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ] (N : ℕ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (cubeErgodicAverage n (· +ᵥ ·) N g) μ := by
  have hsum : AEStronglyMeasurable (fun x ↦ ∑ z ∈ cubeBox n N, g (z +ᵥ x)) μ :=
    Finset.aestronglyMeasurable_fun_sum (cubeBox n N) fun z _ ↦
      hg.comp_measurePreserving (measurePreserving_vadd z μ)
  exact aestronglyMeasurable_const.mul hsum

private lemma integrable_finset_sum_apply {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    {μ : Measure X} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    {μ : Measure X} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_apply s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of `cubeErgodicAverage n (· +ᵥ ·) N g` for an integrable observable `g`. -/
theorem integrable_cubeErgodicAverage [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ] (N : ℕ) {g : X → ℝ}
    (hg : Integrable g μ) :
    Integrable (cubeErgodicAverage n (· +ᵥ ·) N g) μ := by
  have hsum : Integrable (fun x ↦ ∑ z ∈ cubeBox n N, g (z +ᵥ x)) μ :=
    integrable_finset_sum_apply (cubeBox n N) (f := fun z x ↦ g (z +ᵥ x)) fun z _ ↦
      ((measurePreserving_vadd z μ).integrable_comp hg.aestronglyMeasurable).mpr hg
  exact hsum.const_mul (((N ^ n : ℕ) : ℝ)⁻¹)

/-- Space integral invariance: for `1 ≤ N`, the integral of `cubeErgodicAverage n (· +ᵥ ·) N g`
equals `∫ x, g x ∂μ`. -/
theorem integral_cubeErgodicAverage [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ] {N : ℕ} (hN : 1 ≤ N) {g : X → ℝ}
    (hg : Integrable g μ) :
    ∫ x, cubeErgodicAverage n (· +ᵥ ·) N g x ∂μ = ∫ x, g x ∂μ := by
  have hfn : cubeErgodicAverage n (· +ᵥ ·) N g =
      fun x ↦ ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n N, g (z +ᵥ x) := by
    ext x
    exact cubeErgodicAverage_apply n (· +ᵥ ·) N g x
  rw [hfn, integral_const_mul,
    integral_finset_sum_apply (cubeBox n N) (f := fun z x ↦ g (z +ᵥ x)) fun z _ ↦
      ((measurePreserving_vadd z μ).integrable_comp hg.aestronglyMeasurable).mpr hg]
  have hterm : ∑ z ∈ cubeBox n N, ∫ x, g (z +ᵥ x) ∂μ = ∑ _ ∈ cubeBox n N, ∫ x, g x ∂μ :=
    Finset.sum_congr rfl fun z _ ↦
      (measurePreserving_vadd z μ).integral_comp (MeasurableEquiv.vadd z).measurableEmbedding g
  rw [hterm, Finset.sum_const, card_cubeBox, nsmul_eq_mul]
  have hpos : ((N ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

/-- By Birkhoff's pointwise ergodic theorem along cubes, the probability of small deviation
`{x : |A(x, N, g) - ∫ g dμ| < η}` converges to `1` as `N → ∞`. -/
theorem tendsto_measureReal_cubeErgodicAverage_sub_lt [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {g : X → ℝ} (hg : Integrable g μ) {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun N : ℕ ↦
        μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η})
      atTop (𝓝 1) := by
  let bad : ℕ → Set X := fun N ↦
    {x : X | η ≤ |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ|}
  have hbad_nm : ∀ N, NullMeasurableSet (bad N) μ := fun N ↦ by
    have h1 : AEStronglyMeasurable
        (fun x ↦ |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ|) μ :=
      ((aestronglyMeasurable_cubeErgodicAverage N hg.aestronglyMeasurable).sub
        aestronglyMeasurable_const).norm
    exact h1.aemeasurable.nullMeasurable measurableSet_Ici
  have hbad_tendsto : Tendsto (fun N : ℕ ↦ μ.real (bad N)) atTop (𝓝 0) := by
    have hint_eq : ∀ N,
        μ.real (bad N) = ∫ x, (bad N).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := fun N ↦ by
      have h1 := setIntegral_const (μ := μ) (s := bad N) (1 : ℝ)
      rw [← integral_indicator₀ (hbad_nm N), smul_eq_mul, mul_one] at h1
      exact h1.symm
    simp_rw [hint_eq]
    have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro N
      exact aestronglyMeasurable_const.indicator₀ (hbad_nm N)
    · exact integrable_const (1 : ℝ)
    · intro N
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ bad N <;> simp [hx]
    · filter_upwards [tendsto_cubeErgodicAverage_ae (n := n) hg] with x hx
      have hdist : Tendsto
          (fun N : ℕ ↦ |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ|)
          atTop (𝓝 0) := by
        simpa using (hx.sub (tendsto_const_nhds (x := ∫ y, g y ∂μ))).abs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hdist.eventually (gt_mem_nhds hη)] with N hN
      have hnot : x ∉ bad N := not_le_of_gt hN
      simp [hnot]
  have hcompl_eq : ∀ N,
      μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η} =
        1 - μ.real (bad N) := fun N ↦ by
    have hset : {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η} = (bad N)ᶜ := by
      ext x
      simp [bad, not_le]
    rw [hset, measureReal_compl₀ (hbad_nm N), probReal_univ]
  simp_rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub hbad_tendsto

/-- Existence of an arbitrarily large scale `N > M` at which `{x : |A(x, N, g) - ∫ g dμ| < η}` has
measure strictly greater than `1 - δ` (corresponding to lines 42 and 64 of `e00slow.tex`). -/
theorem exists_gt_measureReal_cubeErgodicAverage_sub_lt [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {g : X → ℝ} (hg : Integrable g μ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, M < N ∧ 1 ≤ N ∧
      1 - δ < μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η} := by
  have hlim := tendsto_measureReal_cubeErgodicAverage_sub_lt (n := n) hg hη
  have hlt : 1 - δ < 1 := sub_lt_self 1 hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hlt))
  refine ⟨max (M + 1) N₀, lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _),
    le_trans (Nat.le_add_left 1 M) (le_max_left _ _), hN₀ _ (le_max_right _ _)⟩

end ErgodicConcentration

/-! ### 2. $Q_N$-Orbit Boundary Measure Bound for Rokhlin Cube Towers -/

section TowerBoundaryBound

variable {n : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]
  [MeasurableConstVAdd (Fin n → ℤ) X]

/-- For any pairwise disjoint Rokhlin cube tower $E = \bigsqcup_{w \in Q_h} (w +_{\mathrm{v}} B)$
of height `h ≥ N ≥ 1`, the $Q_N$-orbit boundary $\partial_{Q_N} E$ has real measure at most
$(((h + N) / h)^n - ((h - N) / h)^n) \mu.real(E)$, and in particular at most
$((h + N) / h)^n - ((h - N) / h)^n$. -/
theorem measureReal_cubeOrbitBoundary_tower_le {μ : Measure X} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure (Fin n → ℤ) X μ] {N h : ℕ} (hN : 1 ≤ N) (hNh : N ≤ h)
    {B : Set X} (hBm : MeasurableSet B)
    (hdisj : Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B)) :
    let E : Set X := ⋃ z ∈ cubeBox n h, z +ᵥ B
    μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E) ≤
      (((h + N : ℝ) / (h : ℝ)) ^ n - ((h - N : ℝ) / (h : ℝ)) ^ n) := by
  intro E
  let innerBox : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (0 : ℤ) ((h - N : ℕ) : ℤ)
  let outerBox : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 - (N : ℤ)) (h : ℤ)
  let innerSet : Set X := ⋃ u ∈ innerBox, u +ᵥ B
  let outerSet : Set X := ⋃ u ∈ outerBox, u +ᵥ B
  have hinner_m : MeasurableSet innerSet :=
    MeasurableSet.biUnion innerBox.countable_toSet fun u _ ↦
      (measurableEmbedding_const_vadd u).measurableSet_image.mpr hBm
  have hinner_sub_outer : innerSet ⊆ outerSet := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨u, hu, hxB⟩
    refine mem_iUnion₂.mpr ⟨u, Fintype.mem_piFinset.mpr fun i ↦ ?_, hxB⟩
    have hui := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu i)
    rw [Finset.mem_Icc]
    omega
  have hbd_sub : cubeOrbitBoundary n (· +ᵥ ·) N E ⊆ outerSet \ innerSet := by
    intro x hx
    rw [mem_cubeOrbitBoundary_iff] at hx
    rcases hx with ⟨⟨z₁, hz₁, hz₁E⟩, ⟨z₂, hz₂, hz₂E⟩⟩
    refine ⟨?_, ?_⟩
    · rcases mem_iUnion₂.mp hz₁E with ⟨w, hw, b, hbB, hwb⟩
      refine mem_iUnion₂.mpr ⟨w - z₁, Fintype.mem_piFinset.mpr fun i ↦ ?_, b, hbB, ?_⟩
      · have hwi := (mem_cubeBox_iff n h w).mp hw i
        have hz₁i := (mem_cubeBox_iff n N z₁).mp hz₁ i
        rw [Finset.mem_Icc]
        dsimp only [Pi.sub_apply]
        omega
      · dsimp only at hwb ⊢
        calc (w - z₁) +ᵥ b = (-z₁) +ᵥ (w +ᵥ b) := by rw [sub_eq_neg_add, add_vadd]
          _ = (-z₁) +ᵥ (z₁ +ᵥ x) := by rw [hwb]
          _ = x := neg_vadd_vadd z₁ x
    · intro hxin
      rcases mem_iUnion₂.mp hxin with ⟨u, hu, b, hbB, rfl⟩
      apply hz₂E
      refine mem_iUnion₂.mpr ⟨z₂ + u, (mem_cubeBox_iff n h _).mpr fun i ↦ ?_, b, hbB, ?_⟩
      · have hz₂i := (mem_cubeBox_iff n N z₂).mp hz₂ i
        have hui := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu i)
        dsimp only [Pi.add_apply]
        omega
      · dsimp only
        rw [add_vadd]
  have hinner_disj :
      (innerBox : Set (Fin n → ℤ)).PairwiseDisjoint (fun u ↦ u +ᵥ B) := by
    intro u₁ hu₁ u₂ hu₂ hne
    let oneVec : Fin n → ℤ := fun _ ↦ 1
    have hw₁ : oneVec + u₁ ∈ cubeBox n h := (mem_cubeBox_iff n h _).mpr fun i ↦ by
      have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu₁ i)
      dsimp only [oneVec, Pi.add_apply]
      omega
    have hw₂ : oneVec + u₂ ∈ cubeBox n h := (mem_cubeBox_iff n h _).mpr fun i ↦ by
      have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu₂ i)
      dsimp only [oneVec, Pi.add_apply]
      omega
    have hwne : (⟨oneVec + u₁, hw₁⟩ : cubeBox n h) ≠ ⟨oneVec + u₂, hw₂⟩ := fun heq ↦
      hne (add_left_cancel (congrArg Subtype.val heq))
    have hdisj' : Disjoint ((oneVec + u₁) +ᵥ B) ((oneVec + u₂) +ᵥ B) := hdisj hwne
    change Disjoint (u₁ +ᵥ B) (u₂ +ᵥ B)
    rw [Set.disjoint_left] at hdisj' ⊢
    rintro x ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, hbb⟩
    dsimp only at hbb ⊢
    refine hdisj' ⟨b₁, hb₁, add_vadd oneVec u₁ b₁⟩ ⟨b₂, hb₂, ?_⟩
    dsimp only
    rw [add_vadd, hbb]
  have hinner_card : innerBox.card = (h - N) ^ n := by
    rw [Fintype.card_piFinset]
    have hc : (Finset.Ico (0 : ℤ) ((h - N : ℕ) : ℤ)).card = h - N := by
      rw [Int.card_Ico]
      omega
    simp [hc]
  have houter_card : outerBox.card = (h + N) ^ n := by
    rw [Fintype.card_piFinset]
    have hc : (Finset.Icc (1 - (N : ℤ)) (h : ℤ)).card = h + N := by
      rw [Int.card_Icc]
      omega
    simp [hc]
  have hinner_meas : μ innerSet = (((h - N) ^ n : ℕ) : ℝ≥0∞) * μ B := by
    calc μ innerSet = ∑ u ∈ innerBox, μ (u +ᵥ B) :=
          measure_biUnion_finset hinner_disj
            (fun u _ ↦ (measurableEmbedding_const_vadd u).measurableSet_image.mpr hBm)
      _ = ∑ _ ∈ innerBox, μ B := Finset.sum_congr rfl fun u _ ↦ measure_vadd (μ := μ) u B
      _ = (((h - N) ^ n : ℕ) : ℝ≥0∞) * μ B := by
          rw [Finset.sum_const, hinner_card, nsmul_eq_mul]
  have houter_le : μ outerSet ≤ (((h + N) ^ n : ℕ) : ℝ≥0∞) * μ B := by
    calc μ outerSet ≤ ∑ u ∈ outerBox, μ (u +ᵥ B) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ outerBox, μ B := Finset.sum_congr rfl fun u _ ↦ measure_vadd (μ := μ) u B
      _ = (((h + N) ^ n : ℕ) : ℝ≥0∞) * μ B := by
          rw [Finset.sum_const, houter_card, nsmul_eq_mul]
  have hE_meas : μ E = ((h ^ n : ℕ) : ℝ≥0∞) * μ B := by
    calc μ E = ∑ z ∈ cubeBox n h, μ (z +ᵥ B) :=
          measure_biUnion_finset
            (fun z₁ hz₁ z₂ hz₂ hne ↦ hdisj (show (⟨z₁, hz₁⟩ : cubeBox n h) ≠ ⟨z₂, hz₂⟩ from
              fun heq ↦ hne (congrArg Subtype.val heq)))
            (fun z _ ↦ (measurableEmbedding_const_vadd z).measurableSet_image.mpr hBm)
      _ = ∑ _ ∈ cubeBox n h, μ B := Finset.sum_congr rfl fun z _ ↦ measure_vadd (μ := μ) z B
      _ = ((h ^ n : ℕ) : ℝ≥0∞) * μ B := by
          rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
  have hB_le : ((h ^ n : ℕ) : ℝ) * μ.real B ≤ 1 := by
    have h1 : ((h ^ n : ℕ) : ℝ≥0∞) * μ B ≤ 1 := hE_meas ▸ prob_le_one
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, ← measureReal_def] at h2
  have hdiff_real :
      μ.real (outerSet \ innerSet) ≤
        ((((h + N : ℕ) : ℝ) ^ n - (((h - N : ℕ) : ℝ) ^ n))) * μ.real B := by
    have hsdiff : μ (outerSet \ innerSet) + μ innerSet = μ outerSet := by
      have h1 := measure_sdiff_add_inter (μ := μ) outerSet hinner_m
      rwa [Set.inter_eq_right.mpr hinner_sub_outer] at h1
    have hadd_real : μ.real (outerSet \ innerSet) + μ.real innerSet = μ.real outerSet := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← hsdiff,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    have h1 : μ.real outerSet ≤ (((h + N : ℕ) : ℝ) ^ n) * μ.real B := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (measure_ne_top μ B)) houter_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, ← measureReal_def] at this
    have h2 : μ.real innerSet = (((h - N : ℕ) : ℝ) ^ n) * μ.real B := by
      rw [measureReal_def, hinner_meas, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow,
        ← measureReal_def]
    linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN hNh)
  have hhn_pos : (0 : ℝ) < (h : ℝ) ^ n := pow_pos hh_pos n
  have hsub_cast : ((h - N : ℕ) : ℝ) = (h : ℝ) - (N : ℝ) := Nat.cast_sub hNh
  have hadd_cast : ((h + N : ℕ) : ℝ) = (h : ℝ) + (N : ℝ) := Nat.cast_add h N
  have hnonneg_diff : 0 ≤ ((h : ℝ) + (N : ℝ)) ^ n - ((h : ℝ) - (N : ℝ)) ^ n := by
    have h0 : 0 ≤ (h : ℝ) - (N : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hNh)
    have hle : (h : ℝ) - (N : ℝ) ≤ (h : ℝ) + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact sub_nonneg.mpr (pow_le_pow_left₀ h0 hle n)
  calc μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E)
    _ ≤ μ.real (outerSet \ innerSet) := measureReal_mono hbd_sub
    _ ≤ (((h : ℝ) + (N : ℝ)) ^ n - ((h : ℝ) - (N : ℝ)) ^ n) * μ.real B := by
        simpa [hsub_cast, hadd_cast] using hdiff_real
    _ ≤ (((h : ℝ) + (N : ℝ)) ^ n - ((h : ℝ) - (N : ℝ)) ^ n) * (1 / ((h : ℝ) ^ n)) := by
        refine mul_le_mul_of_nonneg_left ?_ hnonneg_diff
        rw [le_div_iff₀' hhn_pos]
        simpa [Nat.cast_pow] using hB_le
    _ = (((h + N : ℝ) / (h : ℝ)) ^ n - ((h - N : ℝ) / (h : ℝ)) ^ n) := by
        rw [mul_one_div, sub_div, div_pow, div_pow]

/-- Limit of the Rokhlin cube tower $Q_N$-orbit boundary bound as the tower height $h \to \infty$:
$((h + N) / h)^n - ((h - N) / h)^n \to 0$. -/
theorem tendsto_tower_boundary_bound (n N : ℕ) :
    Tendsto
      (fun h : ℕ ↦ (((h + N : ℝ) / (h : ℝ)) ^ n - ((h - N : ℝ) / (h : ℝ)) ^ n))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun h : ℕ ↦ (N : ℝ) / (h : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hplus : Tendsto (fun h : ℕ ↦ ((h + N : ℝ) / (h : ℝ)) ^ n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun h : ℕ ↦ (1 : ℝ) + (N : ℝ) / (h : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    rw [← one_pow n]
    refine (h1.pow n).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hh0 : (h : ℝ) ≠ 0 := by positivity
    congr 1
    field_simp [hh0]
  have hminus : Tendsto (fun h : ℕ ↦ ((h - N : ℝ) / (h : ℝ)) ^ n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun h : ℕ ↦ (1 : ℝ) - (N : ℝ) / (h : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    rw [← one_pow n]
    refine (h1.pow n).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hh0 : (h : ℝ) ≠ 0 := by positivity
    congr 1
    field_simp [hh0]
  simpa using hplus.sub hminus

end TowerBoundaryBound

/-! ### 3. Von Neumann Mean-Ergodic Decorrelation on Tower Complements -/

section TowerDecorrelation

variable {n : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]
  [MeasurableVAdd₂ (Fin n → ℤ) X]

private def clampReal (R : ℝ) (y : ℝ) : ℝ :=
  max (-R) (min R y)

private lemma abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    |clampReal R y| ≤ R := by
  dsimp [clampReal]
  rw [abs_le]
  constructor
  · exact le_max_left (-R) (min R y)
  · exact max_le (by linarith) (min_le_left R y)

private lemma abs_sub_clampReal_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    |y - clampReal R y| ≤ |y| := by
  dsimp [clampReal]
  by_cases h1 : R < y
  · have hmin : min R y = R := min_eq_left h1.le
    rw [hmin, max_eq_right (by linarith)]
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (lt_of_le_of_lt hR h1)]
    linarith
  · push Not at h1
    rw [min_eq_right h1]
    by_cases h2 : y < -R
    · rw [max_eq_left h2.le]
      have hy_neg : y < 0 := by linarith
      rw [abs_of_neg (by linarith), abs_of_neg hy_neg]
      linarith
    · push Not at h2
      rw [max_eq_right h2, sub_self, abs_zero]
      exact abs_nonneg y

private lemma clampReal_eq_self_of_abs_le {R y : ℝ} (hy : |y| ≤ R) :
    clampReal R y = y := by
  rcases abs_le.mp hy with ⟨h1, h2⟩
  dsimp [clampReal]
  rw [min_eq_right h2, max_eq_right h1]

private lemma measurable_clampReal (R : ℝ) : Measurable (clampReal R) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- For any integrable observable `g` and any `δ > 0`, there exists a threshold height `h₀ ≥ 1`
such that every pairwise disjoint Rokhlin cube tower
$E = \bigsqcup_{w \in Q_h} (w +_{\mathrm{v}} B)$ of height `h ≥ h₀` with complement `C = Eᶜ`
satisfies the decorrelation inequality `|∫ x, C.indicator g x ∂μ - μ.real C * ∫ x, g x ∂μ| < δ`
(formalizing lines 46–51 of `e00slow.tex`). -/
theorem exists_height_tower_integral_indicator_compl_sub_lt
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {g : X → ℝ} (hg : Integrable g μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧
      ∀ {h : ℕ}, h₀ ≤ h → ∀ {B : Set X}, MeasurableSet B →
        Pairwise (Disjoint on fun z : cubeBox n h ↦ z.1 +ᵥ B) →
        let E : Set X := ⋃ z ∈ cubeBox n h, z +ᵥ B
        |∫ x, Eᶜ.indicator g x ∂μ - μ.real Eᶜ * ∫ x, g x ∂μ| < δ := by
  let gClamped : ℕ → X → ℝ := fun R x ↦ clampReal (R : ℝ) (g x)
  have hgC_asm : ∀ R : ℕ, AEStronglyMeasurable (gClamped R) μ := fun R ↦
    (measurable_clampReal (R : ℝ)).comp_aemeasurable hg.aemeasurable
      |>.aestronglyMeasurable
  have hgC_int : ∀ R : ℕ, Integrable (gClamped R) μ := fun R ↦
    Integrable.mono' (integrable_const (R : ℝ)) (hgC_asm R)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_clampReal_le (Nat.cast_nonneg R) (g x))
  have htrunc_lim :
      Tendsto (fun R : ℕ ↦ ∫ x, |g x - gClamped R x| ∂μ) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |g x|) ?_ hg.norm ?_ ?_
    · intro R
      exact (hg.aestronglyMeasurable.sub (hgC_asm R)).norm
    · intro R
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_sub_clampReal_le (Nat.cast_nonneg R) (g x)
    · refine Eventually.of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge |g x|
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hle : |g x| ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
      dsimp only [gClamped]
      rw [clampReal_eq_self_of_abs_le hle, sub_self, abs_zero]
  have hδ4 : 0 < δ / 4 := by linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htrunc_lim.eventually (gt_mem_nhds hδ4))
  let R : ℕ := R₀ + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_err : ∫ x, |g x - gClamped R x| ∂μ < δ / 4 := hR₀ R (Nat.le_succ R₀)
  have hL1_lim :
      Tendsto
        (fun M : ℕ ↦
          ∫ x, |cubeErgodicAverage n (· +ᵥ ·) M (gClamped R) x - ∫ y, gClamped R y ∂μ| ∂μ)
        atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (R : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro M
      exact ((aestronglyMeasurable_cubeErgodicAverage M (hgC_asm R)).sub
        aestronglyMeasurable_const).norm
    · intro M
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |cubeErgodicAverage n (· +ᵥ ·) M (gClamped R) x| ≤ (R : ℝ) := by
        refine (abs_cubeErgodicAverage_le n (· +ᵥ ·) M (gClamped R) x).trans ?_
        rw [cubeErgodicAverage_apply]
        have hsum_le : ∑ z ∈ cubeBox n M, |gClamped R (z +ᵥ x)| ≤
            ∑ _ ∈ cubeBox n M, (R : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ abs_clampReal_le (Nat.cast_nonneg R) _
        calc ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n M, |gClamped R (z +ᵥ x)|
          _ ≤ ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ _ ∈ cubeBox n M, (R : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((M ^ n : ℕ) : ℝ)⁻¹ * (((M ^ n : ℕ) : ℝ) * (R : ℝ)) := by
              rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
          _ ≤ (R : ℝ) := by
              by_cases hMn : (M ^ n : ℕ) = 0
              · simp [hMn, hR_pos.le]
              · have hne : ((M ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMn
                rw [inv_mul_cancel_left₀ hne]
      have h2 : |∫ y, gClamped R y ∂μ| ≤ (R : ℝ) := by
        calc |∫ y, gClamped R y ∂μ|
          _ ≤ ∫ y, |gClamped R y| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _ : X, (R : ℝ) ∂μ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const (R : ℝ))
                (Eventually.of_forall fun y ↦ abs_clampReal_le (Nat.cast_nonneg R) (g y))
          _ = (R : ℝ) := by simp
      calc |cubeErgodicAverage n (· +ᵥ ·) M (gClamped R) x - ∫ y, gClamped R y ∂μ|
        _ ≤ |cubeErgodicAverage n (· +ᵥ ·) M (gClamped R) x| + |∫ y, gClamped R y ∂μ| :=
            abs_sub _ _
        _ ≤ (R : ℝ) + (R : ℝ) := add_le_add h1 h2
        _ = 2 * (R : ℝ) := by ring
    · filter_upwards [tendsto_cubeErgodicAverage_ae (n := n) (hgC_int R)] with x hx
      simpa using (hx.sub (tendsto_const_nhds (x := ∫ y, gClamped R y ∂μ))).abs
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hL1_lim.eventually (gt_mem_nhds hδ4))
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM_err :
      ∫ x, |cubeErgodicAverage n (· +ᵥ ·) M (gClamped R) x - ∫ y, gClamped R y ∂μ| ∂μ < δ / 4 :=
    hM₀ M (le_max_right 1 M₀)
  have hbd_lim := tendsto_tower_boundary_bound n M
  have hδR : 0 < (δ / 4) / (2 * (R : ℝ)) := by positivity
  obtain ⟨h₁, hh₁⟩ := Filter.eventually_atTop.mp (hbd_lim.eventually (gt_mem_nhds hδR))
  let h₀ : ℕ := max M h₁
  refine ⟨h₀, le_trans hM1 (le_max_left M h₁), fun {h} hh {B} hBm hdisj ↦ ?_⟩
  intro E
  have hMh : M ≤ h := le_trans (le_max_left M h₁) hh
  have hh₁_le : h₁ ≤ h := le_trans (le_max_right M h₁) hh
  have hEm : MeasurableSet E :=
    MeasurableSet.biUnion (cubeBox n h).countable_toSet fun z _ ↦
      (measurableEmbedding_const_vadd z).measurableSet_image.mpr hBm
  have hbd_meas : MeasurableSet (cubeOrbitBoundary n (· +ᵥ ·) M E) :=
    measurableSet_cubeOrbitBoundary n (fun z ↦ measurable_const_vadd z) M hEm
  have hbd_le : μ.real (cubeOrbitBoundary n (· +ᵥ ·) M E) < (δ / 4) / (2 * (R : ℝ)) :=
    (measureReal_cubeOrbitBoundary_tower_le hM1 hMh hBm hdisj).trans_lt (hh₁ h hh₁_le)
  let z₀ : Fin n → ℤ := fun _ ↦ 1
  have hz₀ : z₀ ∈ cubeBox n M := (mem_cubeBox_iff n M z₀).mpr fun _ ↦ by
    dsimp [z₀]
    exact ⟨le_rfl, by exact_mod_cast hM1⟩
  let C : Set X := Eᶜ
  have hCm : MeasurableSet C := hEm.compl
  let Cshift : Set X := (fun x : X ↦ z₀ +ᵥ x) ⁻¹' C
  have hCshift_m : MeasurableSet Cshift := (measurable_const_vadd z₀) hCm
  have hμCshift : μ.real Cshift = μ.real C := by
    rw [measureReal_def, measureReal_def,
      (measurePreserving_vadd z₀ μ).measure_preimage hCm.nullMeasurableSet]
  have hstep1 :
      |∫ x, C.indicator g x ∂μ - ∫ x, C.indicator (gClamped R) x ∂μ| < δ / 4 := by
    have hsub : (fun x ↦ C.indicator g x - C.indicator (gClamped R) x) =
        C.indicator (fun x ↦ g x - gClamped R x) := by
      ext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [← integral_sub (hg.indicator hCm) ((hgC_int R).indicator hCm), hsub]
    calc |∫ x, C.indicator (fun x ↦ g x - gClamped R x) x ∂μ|
      _ ≤ ∫ x, |C.indicator (fun x ↦ g x - gClamped R x) x| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |g x - gClamped R x| ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hg.sub (hgC_int R)).norm (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ C <;> simp [hx]
      _ < δ / 4 := hR_err
  have hstep4 :
      |μ.real C * ∫ x, gClamped R x ∂μ - μ.real C * ∫ x, g x ∂μ| < δ / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg,
      ← integral_sub (hgC_int R) hg]
    have hμC_le : μ.real C ≤ 1 := measureReal_le_one
    have hint_lt : |∫ x, (gClamped R x - g x) ∂μ| < δ / 4 := by
      calc |∫ x, (gClamped R x - g x) ∂μ|
        _ ≤ ∫ x, |gClamped R x - g x| ∂μ := abs_integral_le_integral_abs
        _ = ∫ x, |g x - gClamped R x| ∂μ :=
            integral_congr_ae (Eventually.of_forall fun x ↦ abs_sub_comm _ _)
        _ < δ / 4 := hR_err
    calc μ.real C * |∫ x, (gClamped R x - g x) ∂μ|
      _ ≤ 1 * |∫ x, (gClamped R x - g x) ∂μ| :=
          mul_le_mul_of_nonneg_right hμC_le (abs_nonneg _)
      _ = |∫ x, (gClamped R x - g x) ∂μ| := one_mul _
      _ < δ / 4 := hint_lt
  have hstep2 :
      |∫ x, C.indicator (gClamped R) x ∂μ -
        ∫ x, Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x ∂μ| < δ / 4 := by
    rw [← integral_cubeErgodicAverage (n := n) hM1 ((hgC_int R).indicator hCm),
      ← integral_sub (integrable_cubeErgodicAverage (n := n) M ((hgC_int R).indicator hCm))
        ((integrable_cubeErgodicAverage (n := n) M (hgC_int R)).indicator hCshift_m)]
    have hpt : ∀ x : X,
        |cubeErgodicAverage n (· +ᵥ ·) M (C.indicator (gClamped R)) x -
          Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x| ≤
          (cubeOrbitBoundary n (· +ᵥ ·) M E).indicator (fun _ ↦ 2 * (R : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ cubeOrbitBoundary n (· +ᵥ ·) M E
      · rw [indicator_of_mem hx]
        have h1 : |cubeErgodicAverage n (· +ᵥ ·) M (C.indicator (gClamped R)) x| ≤ (R : ℝ) := by
          refine (abs_cubeErgodicAverage_le n (· +ᵥ ·) M _ x).trans ?_
          rw [cubeErgodicAverage_apply]
          have hsum_le : ∑ z ∈ cubeBox n M, |C.indicator (gClamped R) (z +ᵥ x)| ≤
              ∑ _ ∈ cubeBox n M, (R : ℝ) :=
            Finset.sum_le_sum fun z _ ↦ by
              by_cases hz : z +ᵥ x ∈ C
              · rw [indicator_of_mem hz]
                exact abs_clampReal_le (Nat.cast_nonneg R) _
              · rw [indicator_of_notMem hz, abs_zero]
                exact Nat.cast_nonneg R
          calc ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n M, |C.indicator (gClamped R) (z +ᵥ x)|
            _ ≤ ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ _ ∈ cubeBox n M, (R : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (R : ℝ) := by
                rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
                have hpos : ((M ^ n : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hpos]
        have h2 : |Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x| ≤
            (R : ℝ) := by
          by_cases hxC : x ∈ Cshift
          · rw [indicator_of_mem hxC]
            refine (abs_cubeErgodicAverage_le n (· +ᵥ ·) M _ x).trans ?_
            rw [cubeErgodicAverage_apply]
            have hsum_le : ∑ z ∈ cubeBox n M, |gClamped R (z +ᵥ x)| ≤
                ∑ _ ∈ cubeBox n M, (R : ℝ) :=
              Finset.sum_le_sum fun z _ ↦ abs_clampReal_le (Nat.cast_nonneg R) _
            calc ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubeBox n M, |gClamped R (z +ᵥ x)|
              _ ≤ ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ _ ∈ cubeBox n M, (R : ℝ) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = (R : ℝ) := by
                  rw [Finset.sum_const, card_cubeBox, nsmul_eq_mul]
                  have hpos : ((M ^ n : ℕ) : ℝ) ≠ 0 := by positivity
                  field_simp [hpos]
          · rw [indicator_of_notMem hxC, abs_zero]
            exact Nat.cast_nonneg R
        calc |cubeErgodicAverage n (· +ᵥ ·) M (C.indicator (gClamped R)) x -
              Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x|
          _ ≤ |cubeErgodicAverage n (· +ᵥ ·) M (C.indicator (gClamped R)) x| +
              |Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x| := abs_sub _ _
          _ ≤ (R : ℝ) + (R : ℝ) := add_le_add h1 h2
          _ = 2 * (R : ℝ) := by ring
      · rw [indicator_of_notMem hx]
        rcases cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary n (· +ᵥ ·) hM1 E
            (gClamped R) hx with ⟨hzero, hallE⟩ | ⟨heq, hallNotE⟩
        · have hnotC : x ∉ Cshift := fun hmem ↦ hmem (hallE z₀ hz₀)
          rw [hzero, indicator_of_notMem hnotC, sub_self, abs_zero]
        · have hmemC : x ∈ Cshift := hallNotE z₀ hz₀
          rw [heq, indicator_of_mem hmemC, sub_self, abs_zero]
    calc |∫ x, (cubeErgodicAverage n (· +ᵥ ·) M (C.indicator (gClamped R)) x -
            Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x) ∂μ|
      _ ≤ ∫ x, |cubeErgodicAverage n (· +ᵥ ·) M (C.indicator (gClamped R)) x -
            Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (cubeOrbitBoundary n (· +ᵥ ·) M E).indicator (fun _ ↦ 2 * (R : ℝ)) x ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_const (2 * (R : ℝ))).indicator hbd_meas)
            (Eventually.of_forall hpt)
      _ = 2 * (R : ℝ) * μ.real (cubeOrbitBoundary n (· +ᵥ ·) M E) := by
          rw [integral_indicator_const _ hbd_meas, smul_eq_mul, mul_comm]
      _ < 2 * (R : ℝ) * ((δ / 4) / (2 * (R : ℝ))) :=
          mul_lt_mul_of_pos_left hbd_le (by positivity)
      _ = δ / 4 := mul_div_cancel₀ (δ / 4) (by positivity)
  have hstep3 :
      |∫ x, Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x ∂μ -
        μ.real C * ∫ x, gClamped R x ∂μ| < δ / 4 := by
    have hconst : μ.real C * ∫ x, gClamped R x ∂μ =
        ∫ x, Cshift.indicator (fun _ ↦ ∫ y, gClamped R y ∂μ) x ∂μ := by
      rw [integral_indicator_const _ hCshift_m, smul_eq_mul, hμCshift]
    rw [hconst,
      ← integral_sub ((integrable_cubeErgodicAverage (n := n) M (hgC_int R)).indicator hCshift_m)
        ((integrable_const _).indicator hCshift_m)]
    calc |∫ x, (Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x -
            Cshift.indicator (fun _ ↦ ∫ y, gClamped R y ∂μ) x) ∂μ|
      _ ≤ ∫ x, |Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x -
            Cshift.indicator (fun _ ↦ ∫ y, gClamped R y ∂μ) x| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |cubeErgodicAverage n (· +ᵥ ·) M (gClamped R) x - ∫ y, gClamped R y ∂μ| ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_cubeErgodicAverage (n := n) M (hgC_int R)).sub (integrable_const _)).norm
            (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ Cshift <;> simp [hx]
      _ < δ / 4 := hM_err
  calc |∫ x, C.indicator g x ∂μ - μ.real C * ∫ x, g x ∂μ|
    _ ≤ |∫ x, C.indicator g x ∂μ - ∫ x, C.indicator (gClamped R) x ∂μ| +
        |∫ x, C.indicator (gClamped R) x ∂μ -
          ∫ x, Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x ∂μ| +
        |∫ x, Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x ∂μ -
          μ.real C * ∫ x, gClamped R x ∂μ| +
        |μ.real C * ∫ x, gClamped R x ∂μ - μ.real C * ∫ x, g x ∂μ| := by
        have htri1 := abs_sub_le (∫ x, C.indicator g x ∂μ)
          (∫ x, C.indicator (gClamped R) x ∂μ) (μ.real C * ∫ x, g x ∂μ)
        have htri2 := abs_sub_le (∫ x, C.indicator (gClamped R) x ∂μ)
          (∫ x, Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x ∂μ)
          (μ.real C * ∫ x, g x ∂μ)
        have htri3 := abs_sub_le
          (∫ x, Cshift.indicator (cubeErgodicAverage n (· +ᵥ ·) M (gClamped R)) x ∂μ)
          (μ.real C * ∫ x, gClamped R x ∂μ)
          (μ.real C * ∫ x, g x ∂μ)
        linarith
    _ < δ / 4 + δ / 4 + δ / 4 + δ / 4 := by linarith
    _ = δ := by ring

/-- When `E` has measure `ε`, `C = Eᶜ`, and `|∫ C.indicator g dμ - μ.real C * ∫ g dμ| < δ` with
`δ ≤ (1 / 10) * ε * ∫ g dμ`, the integral drop satisfies
`∫ g dμ - ∫ C.indicator g dμ > (9 / 10) * ε * ∫ g dμ` (formalizing line 53 of `e00slow.tex`). -/
theorem integral_sub_integral_indicator_compl_gt {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Set X} (hEm : MeasurableSet E) {g : X → ℝ} {ε δ : ℝ}
    (hμE : μ.real E = ε)
    (hdecorr : |∫ x, Eᶜ.indicator g x ∂μ - μ.real Eᶜ * ∫ x, g x ∂μ| < δ)
    (hδ : δ ≤ (1 / 10 : ℝ) * ε * ∫ x, g x ∂μ) :
    (9 / 10 : ℝ) * ε * ∫ x, g x ∂μ < ∫ x, g x ∂μ - ∫ x, Eᶜ.indicator g x ∂μ := by
  have hcompl : μ.real Eᶜ = 1 - ε := by
    rw [measureReal_compl hEm, probReal_univ, hμE]
  have h1 := (abs_lt.mp hdecorr).2
  rw [hcompl] at h1
  linarith

end TowerDecorrelation

/-! ### 4. Single-Step Rokhlin Tower Slowdown Construction -/

section SingleStepSlowdown

variable {n : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]

/-- Single-step Rokhlin cube tower slowdown lemma (formalizing lines 41–69 and 96 of `e00slow.tex`):
given an essentially free ergodic `Fin n → ℤ` action (`1 ≤ n`) on a countably separated atomless
probability space `(X, μ)`, an integrable observable `g : X → ℝ`, target tower measure
`ε ∈ (0, 1)`, concentration tolerance `η > 0`, measure/decorrelation tolerance `δ > 0`, and
scale bound `M : ℕ`, there exist a scale `N > M` (`1 ≤ N`) and a measurable tower set `E ⊆ X`
of exact measure `μ E = ENNReal.ofReal ε` (`μ.real E = ε`) such that:
1. `1 - δ / 2 < μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η}`,
2. `μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E) < δ / 2`,
3. `|∫ x, Eᶜ.indicator g x ∂μ - (1 - ε) * ∫ x, g x ∂μ| < δ`. -/
theorem exists_single_step_slowdown_tower [MeasurableSpace.CountablySeparated X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] (hn : 1 ≤ n)
    {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {g : X → ℝ} (hg : Integrable g μ) {ε η δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hδ : 0 < δ) (M : ℕ) :
    ∃ (N : ℕ) (E : Set X),
      M < N ∧ 1 ≤ N ∧ MeasurableSet E ∧
      μ E = ENNReal.ofReal ε ∧ μ.real E = ε ∧
      1 - δ / 2 < μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| < η} ∧
      μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E) < δ / 2 ∧
      |∫ x, Eᶜ.indicator g x ∂μ - (1 - ε) * ∫ x, g x ∂μ| < δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨N, hMN, hN1, hNconc⟩ :=
    exists_gt_measureReal_cubeErgodicAverage_sub_lt (n := n) hg hη hδ2 M
  obtain ⟨h₀, _, hdecorr⟩ :=
    exists_height_tower_integral_indicator_compl_sub_lt (n := n) hg hδ
  have hbd_lim := tendsto_tower_boundary_bound n N
  obtain ⟨h₁, hh₁⟩ := Filter.eventually_atTop.mp (hbd_lim.eventually (gt_mem_nhds hδ2))
  let h : ℕ := max N (max h₀ h₁)
  have hNh : N ≤ h := le_max_left N _
  have hh₀h : h₀ ≤ h := le_trans (le_max_left h₀ h₁) (le_max_right N _)
  have hh₁h : h₁ ≤ h := le_trans (le_max_right h₀ h₁) (le_max_right N _)
  have hh1 : 1 ≤ h := le_trans hN1 hNh
  obtain ⟨B, hBm, hBdisj, hBmeas⟩ :=
    exists_rokhlin_cube_tower_measure_eq hn hfree hh1 hε0 hε1
  let E : Set X := ⋃ z ∈ cubeBox n h, z +ᵥ B
  have hEm : MeasurableSet E :=
    MeasurableSet.biUnion (cubeBox n h).countable_toSet fun z _ ↦
      (measurableEmbedding_const_vadd z).measurableSet_image.mpr hBm
  have hμE_real : μ.real E = ε := by
    rw [measureReal_def, hBmeas, ENNReal.toReal_ofReal hε0.le]
  have hμEc_real : μ.real Eᶜ = 1 - ε := by
    rw [measureReal_compl hEm, probReal_univ, hμE_real]
  have hbd_lt : μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E) < δ / 2 :=
    (measureReal_cubeOrbitBoundary_tower_le hN1 hNh hBm hBdisj).trans_lt (hh₁ h hh₁h)
  have hdec : |∫ x, Eᶜ.indicator g x ∂μ - (1 - ε) * ∫ x, g x ∂μ| < δ := by
    rw [← hμEc_real]
    exact hdecorr hh₀h hBm hBdisj
  exact ⟨N, E, hMN, hN1, hEm, hBmeas, hμE_real, hNconc, hbd_lt, hdec⟩

/-- Single-step deviation bound (formalizing lines 60 and 69 of `e00slow.tex`): when
`∫ x, g x ∂μ ≥ 1` and `ε ≤ 1 / 2`, if `N ≥ 1` and `E` satisfy the single-step conditions with
`η = (1 / 10) * ε * ∫ g dμ` and `δ ≤ (1 / 10) * ε * ∫ g dμ`, then for `g₁ = Eᶜ.indicator g`,
`1 - δ < μ.real {x : X | (ε / 2) * ∫ g dμ < |cubeErgodicAverage n (· +ᵥ ·) N g₁ x - ∫ g₁ dμ|}`. -/
theorem measureReal_single_step_deviation_gt {μ : Measure X} [IsFiniteMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) {E : Set X}
    {g : X → ℝ} {ε δ : ℝ} (hε_half : ε ≤ 1 / 2)
    (hIg1 : 1 ≤ ∫ x, g x ∂μ) (hδ_le : δ ≤ (1 / 10 : ℝ) * ε * ∫ x, g x ∂μ)
    (hconc :
      1 - δ / 2 <
        μ.real {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| <
          (1 / 10 : ℝ) * ε * ∫ y, g y ∂μ})
    (hbd : μ.real (cubeOrbitBoundary n (· +ᵥ ·) N E) < δ / 2)
    (hdec : |∫ x, Eᶜ.indicator g x ∂μ - (1 - ε) * ∫ x, g x ∂μ| < δ) :
    let g₁ : X → ℝ := Eᶜ.indicator g
    1 - δ <
      μ.real {x : X | (ε / 2) * ∫ y, g y ∂μ <
        |cubeErgodicAverage n (· +ᵥ ·) N g₁ x - ∫ y, g₁ y ∂μ|} := by
  intro g₁
  let good : Set X :=
    {x : X | |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| <
      (1 / 10 : ℝ) * ε * ∫ y, g y ∂μ}
  let bd : Set X := cubeOrbitBoundary n (· +ᵥ ·) N E
  let dev : Set X :=
    {x : X | (ε / 2) * ∫ y, g y ∂μ <
      |cubeErgodicAverage n (· +ᵥ ·) N g₁ x - ∫ y, g₁ y ∂μ|}
  have hsub : good \ bd ⊆ dev := by
    rintro x ⟨hxgood, hxnbd⟩
    change (ε / 2) * ∫ y, g y ∂μ < |cubeErgodicAverage n (· +ᵥ ·) N g₁ x - ∫ y, g₁ y ∂μ|
    have hdec_bounds := abs_lt.mp hdec
    rcases cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary n (· +ᵥ ·) hN E g
        hxnbd with ⟨hzero, _⟩ | ⟨heq, _⟩
    · change cubeErgodicAverage n (· +ᵥ ·) N g₁ x = 0 at hzero
      rw [hzero, zero_sub, abs_neg]
      have hg₁_lower : (ε / 2) * ∫ y, g y ∂μ < ∫ y, g₁ y ∂μ := by
        have h1 : (1 - ε) * ∫ y, g y ∂μ - δ < ∫ y, g₁ y ∂μ := by linarith [hdec_bounds.1]
        have h2 : (ε / 2) * ∫ y, g y ∂μ ≤ (1 - ε) * ∫ y, g y ∂μ - δ := by
          nlinarith
        exact lt_of_le_of_lt h2 h1
      exact hg₁_lower.trans_le (le_abs_self _)
    · change cubeErgodicAverage n (· +ᵥ ·) N g₁ x = cubeErgodicAverage n (· +ᵥ ·) N g x at heq
      rw [heq]
      have hgood_lt :
          |cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g y ∂μ| <
            (1 / 10 : ℝ) * ε * ∫ y, g y ∂μ := hxgood
      have hgood_bounds := abs_lt.mp hgood_lt
      have hdiff_gt : (ε / 2) * ∫ y, g y ∂μ <
          cubeErgodicAverage n (· +ᵥ ·) N g x - ∫ y, g₁ y ∂μ := by
        nlinarith [hgood_bounds.1, hdec_bounds.2]
      exact hdiff_gt.trans_le (le_abs_self _)
  have hgood_diff : μ.real good - μ.real bd ≤ μ.real (good \ bd) := by
    have hcov : good ⊆ (good \ bd) ∪ bd := fun x hx ↦
      by_cases (fun h : x ∈ bd ↦ Or.inr h) (fun h ↦ Or.inl ⟨hx, h⟩)
    have h1 : μ.real good ≤ μ.real ((good \ bd) ∪ bd) := measureReal_mono hcov
    have h2 : μ.real ((good \ bd) ∪ bd) ≤ μ.real (good \ bd) + μ.real bd :=
      measureReal_union_le _ _
    linarith
  have hdev_ge : μ.real (good \ bd) ≤ μ.real dev := measureReal_mono hsub
  change 1 - δ < μ.real dev
  have hconc' : 1 - δ / 2 < μ.real good := hconc
  have hbd' : μ.real bd < δ / 2 := hbd
  linarith

end SingleStepSlowdown

end Papers.arxiv_2507_16740
