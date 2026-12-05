module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00463.QuotientTower

/-!
# Tower Boundaries and Single-Step Perturbation (`aa25arx.tex:67–68, 97–116`)

This module formalizes the outer and inner boundary sets $\Delta_k \setminus U_k$ and
$\Delta_k \cap U_k$ of a Rokhlin cube tower $U_k = \bigsqcup_{w \in Q_{h_k}} T^w B_k$ at
averaging scale $N_k$ from Section 2 of Valery V. Ryzhikov, *"Slow convergence almost everywhere of
ergodic averages"* (`arXiv:2508.00463`, `aa25arx.tex:97–116`), together with the uniform
long-interval deviation mechanism of Remark 2 (`aa25arx.tex:67–68`) and single-step/interval
perturbation lemmas without essential freeness via `Papers.«arxiv-2508.00463».QuotientTower`.

## Main declarations

- `Papers.«arxiv-2508.00463».outerTowerBoundary`: outer boundary $\Delta_k \setminus U_k$.
- `Papers.«arxiv-2508.00463».innerTowerBoundary`: inner boundary $\Delta_k \cap U_k$.
- `Papers.«arxiv-2508.00463».towerBoundary`, `mem_towerBoundary_iff`: total boundary $\Delta_k$.
- `Papers.«arxiv-2508.00463».measure_outerTowerBoundary_le`: outer boundary measure bound.
- `Papers.«arxiv-2508.00463».measure_innerTowerBoundary_le`: inner boundary measure bound.
- `Papers.«arxiv-2508.00463».cubicErgodicAverage_indicator_compl_eq_of_not_mem`: invariance.
- `Papers.«arxiv-2508.00463».cubicErgodicAverage_indicator_compl_eq_zero_of_mem_sdiff`: vanishing.
- `Papers.«arxiv-2508.00463».exists_uniform_deviation_on_interval`: Remark 2 on $[N_1, M]$.
- `Papers.«arxiv-2508.00463».exists_uniform_deviation_on_iterated_power_interval`: Remark 2 on
  $[N_1, N_1^{N_1^{N_1}}]$ (`aa25arx.tex:67–68`).
- `Papers.«arxiv-2508.00463».exists_interval_tower_perturbation`: perturbation on $[N_0, q N_0]$.
- `Papers.«arxiv-2508.00463».exists_single_step_tower_perturbation`: inductive step `(k)`.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2508_00463

public section

/-- The outer boundary $\Delta_k \setminus U_k = \{x \notin U_k : \exists z \in Q_N,\,
T^z x \in U_k\}$ of a tower $U_k = \bigcup_{w \in Q_h} (w +ᵥ B)$ at scale $N$
(`aa25arx.tex:101–102`). -/
def outerTowerBoundary (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (h : ℕ) (B : Set X) (N : ℕ) : Set X :=
  let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
  {x : X | x ∉ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∈ U}

@[simp]
theorem mem_outerTowerBoundary_iff {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {h N : ℕ} {B : Set X} {x : X} :
    x ∈ outerTowerBoundary n h B N ↔
      x ∉ (⋃ w ∈ cubicSet n h, w +ᵥ B) ∧
        ∃ z ∈ cubicSet n N, z +ᵥ x ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B) := Iff.rfl

/-- The inner boundary $\Delta_k \cap U_k = \{x \in U_k : \exists z \in Q_N,\,
T^z x \notin U_k\}$ of a tower $U_k = \bigcup_{w \in Q_h} (w +ᵥ B)$ at scale $N$
(`aa25arx.tex:106`). -/
def innerTowerBoundary (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (h : ℕ) (B : Set X) (N : ℕ) : Set X :=
  let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
  {x : X | x ∈ U ∧ ∃ z ∈ cubicSet n N, z +ᵥ x ∉ U}

@[simp]
theorem mem_innerTowerBoundary_iff {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {h N : ℕ} {B : Set X} {x : X} :
    x ∈ innerTowerBoundary n h B N ↔
      x ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B) ∧
        ∃ z ∈ cubicSet n N, z +ᵥ x ∉ (⋃ w ∈ cubicSet n h, w +ᵥ B) := Iff.rfl

/-- The total boundary $\Delta_k = (\Delta_k \setminus U_k) \cup (\Delta_k \cap U_k)$
(`aa25arx.tex:97`). -/
def towerBoundary (n : ℕ) {X : Type*} [VAdd (Fin n → ℤ) X]
    (h : ℕ) (B : Set X) (N : ℕ) : Set X :=
  outerTowerBoundary n h B N ∪ innerTowerBoundary n h B N

@[simp]
theorem mem_towerBoundary_iff {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {h N : ℕ} {B : Set X} {x : X} :
    x ∈ towerBoundary n h B N ↔
      x ∈ outerTowerBoundary n h B N ∨ x ∈ innerTowerBoundary n h B N := Iff.rfl

private lemma measurableSet_cubicTower {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {h : ℕ} {B : Set X} (hBm : MeasurableSet B) :
    MeasurableSet (⋃ w ∈ cubicSet n h, w +ᵥ B) :=
  MeasurableSet.biUnion (cubicSet n h).countable_toSet fun w _ ↦
    (measurableEmbedding_const_vadd w).measurableSet_image.mpr hBm

private lemma measurableSet_biUnion_neg_vadd {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (N : ℕ) {S : Set X} (hSm : MeasurableSet S) :
    MeasurableSet (⋃ z ∈ cubicSet n N, (-z) +ᵥ S) :=
  MeasurableSet.biUnion (cubicSet n N).countable_toSet fun z _ ↦
    (measurableEmbedding_const_vadd (-z)).measurableSet_image.mpr hSm

/-- Measurability of `outerTowerBoundary` when `B` is measurable. -/
theorem measurableSet_outerTowerBoundary {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {h N : ℕ} {B : Set X} (hBm : MeasurableSet B) :
    MeasurableSet (outerTowerBoundary n h B N) := by
  let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
  have hUm : MeasurableSet U := measurableSet_cubicTower hBm
  have heq : outerTowerBoundary n h B N = (Set.univ \ U) ∩ ⋃ z ∈ cubicSet n N, (-z) +ᵥ U := by
    ext x
    simp only [outerTowerBoundary, U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_univ, true_and, mem_iUnion, exists_prop, mem_vadd_set_iff_neg_vadd_mem, neg_neg]
  rw [heq]
  exact (MeasurableSet.univ.diff hUm).inter (measurableSet_biUnion_neg_vadd N hUm)

/-- Measurability of `innerTowerBoundary` when `B` is measurable. -/
theorem measurableSet_innerTowerBoundary {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {h N : ℕ} {B : Set X} (hBm : MeasurableSet B) :
    MeasurableSet (innerTowerBoundary n h B N) := by
  let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
  have hUm : MeasurableSet U := measurableSet_cubicTower hBm
  have heq : innerTowerBoundary n h B N = U ∩ ⋃ z ∈ cubicSet n N, (-z) +ᵥ (Set.univ \ U) := by
    ext x
    simp only [innerTowerBoundary, U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_univ, true_and, mem_iUnion, exists_prop, mem_vadd_set_iff_neg_vadd_mem, neg_neg]
  rw [heq]
  exact hUm.inter (measurableSet_biUnion_neg_vadd N (MeasurableSet.univ.diff hUm))

/-- Measurability of `towerBoundary` when `B` is measurable. -/
theorem measurableSet_towerBoundary {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {h N : ℕ} {B : Set X} (hBm : MeasurableSet B) :
    MeasurableSet (towerBoundary n h B N) :=
  (measurableSet_outerTowerBoundary hBm).union (measurableSet_innerTowerBoundary hBm)

/-- Monotonicity of `outerTowerBoundary` in the averaging scale `N`. -/
theorem outerTowerBoundary_mono {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {h N M : ℕ} (hNM : N ≤ M) (B : Set X) :
    outerTowerBoundary n h B N ⊆ outerTowerBoundary n h B M :=
  fun _ ⟨hxU, z, hz, hzx⟩ ↦ ⟨hxU, z, MeasureTheory.cubeBox_mono n hNM hz, hzx⟩

/-- Monotonicity of `towerBoundary` in the averaging scale `N`. -/
theorem towerBoundary_mono {n : ℕ} {X : Type*} [VAdd (Fin n → ℤ) X]
    {h N M : ℕ} (hNM : N ≤ M) (B : Set X) :
    towerBoundary n h B N ⊆ towerBoundary n h B M :=
  Set.union_subset_union (outerTowerBoundary_mono hNM B)
    fun _ ⟨hxU, z, hz, hzx⟩ ↦ ⟨hxU, z, MeasureTheory.cubeBox_mono n hNM hz, hzx⟩

private lemma measure_cubicTower_eq {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    {h : ℕ} {B : Set X} (hBm : MeasurableSet B)
    (hBdisj : Pairwise (Disjoint on fun w : cubeBox n h ↦ w.1 +ᵥ B)) :
    μ (⋃ w ∈ cubicSet n h, w +ᵥ B) = ((h ^ n : ℕ) : ℝ≥0∞) * μ B := by
  calc μ (⋃ w ∈ cubicSet n h, w +ᵥ B)
    _ = ∑ w ∈ cubicSet n h, μ (w +ᵥ B) :=
        measure_biUnion_finset
          (fun w₁ hw₁ w₂ hw₂ hne ↦ hBdisj (show (⟨w₁, hw₁⟩ : cubeBox n h) ≠ ⟨w₂, hw₂⟩ from
            fun heq ↦ hne (congrArg Subtype.val heq)))
          (fun w _ ↦ (measurableEmbedding_const_vadd w).measurableSet_image.mpr hBm)
    _ = ∑ _ ∈ cubicSet n h, μ B := Finset.sum_congr rfl fun w _ ↦ measure_vadd (μ := μ) w B
    _ = ((h ^ n : ℕ) : ℝ≥0∞) * μ B := by
        rw [Finset.sum_const, card_cubicSet, nsmul_eq_mul]

private lemma measure_biUnion_vadd_le {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    (s : Finset (Fin n → ℤ)) (B : Set X) :
    μ (⋃ d ∈ s, d +ᵥ B) ≤ ((s.card : ℕ) : ℝ≥0∞) * μ B := by
  calc μ (⋃ d ∈ s, d +ᵥ B)
    _ ≤ ∑ d ∈ s, μ (d +ᵥ B) := measure_biUnion_finset_le _ _
    _ = ∑ _ ∈ s, μ B := Finset.sum_congr rfl fun d _ ↦ measure_vadd (μ := μ) d B
    _ = ((s.card : ℕ) : ℝ≥0∞) * μ B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Outer boundary measure bound (`aa25arx.tex:103`)**: for a disjoint $Q_h$-tower
$U = \bigsqcup_{w \in Q_h} (w +ᵥ B)$ ($h \ge 1$) and scale $N \ge 1$,
$$\mu(\Delta_k \setminus U_k) \le \mu(U_k) \cdot
\mathrm{ENNReal.ofReal}\left(\left(\frac{h + N}{h}\right)^n - 1\right).$$ -/
theorem measure_outerTowerBoundary_le {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    {h : ℕ} (hh : 1 ≤ h) {N : ℕ} {B : Set X} (hBm : MeasurableSet B)
    (hBdisj : Pairwise (Disjoint on fun w : cubeBox n h ↦ w.1 +ᵥ B)) :
    let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
    μ (outerTowerBoundary n h B N) ≤
      μ U * ENNReal.ofReal ((((h : ℝ) + (N : ℝ)) / (h : ℝ)) ^ n - 1) := by
  intro U
  let extBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦
    Finset.Icc (1 - (N : ℤ)) (h : ℤ)
  let diffBox : Finset (Fin n → ℤ) := extBox \ cubicSet n h
  have hsub_ext : cubicSet n h ⊆ extBox := fun w hw ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (by
      have hwi := (mem_cubicSet_iff n h w).mp hw i; omega)
  have hout_sub : outerTowerBoundary n h B N ⊆ ⋃ d ∈ diffBox, d +ᵥ B := by
    rintro x ⟨hxU, z, hz, hzx⟩
    rcases mem_iUnion₂.mp hzx with ⟨w, hw, b, hbB, hzw⟩
    have hx_eq : (w - z) +ᵥ b = x := by
      dsimp only at hzw
      calc (w - z) +ᵥ b = (-z) +ᵥ (w +ᵥ b) := by rw [← add_vadd]; congr 1; abel
        _ = (-z) +ᵥ (z +ᵥ x) := by rw [hzw]
        _ = x := neg_vadd_vadd z x
    have hwz_ext : w - z ∈ extBox := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (by
      have hwi := (mem_cubicSet_iff n h w).mp hw i
      have hzi := (mem_cubicSet_iff n N z).mp hz i
      dsimp only [Pi.sub_apply]; omega)
    have hwz_not : w - z ∉ cubicSet n h := fun hwzc ↦
      hxU (mem_iUnion₂.mpr ⟨w - z, hwzc, b, hbB, hx_eq⟩)
    exact mem_iUnion₂.mpr ⟨w - z, Finset.mem_sdiff.mpr ⟨hwz_ext, hwz_not⟩, b, hbB, hx_eq⟩
  have hdiff_card : diffBox.card = (h + N) ^ n - h ^ n := by
    rw [Finset.card_sdiff_of_subset hsub_ext, card_cubicSet, Fintype.card_piFinset]
    have hc : (Finset.Icc (1 - (N : ℤ)) (h : ℤ)).card = h + N := by rw [Int.card_Icc]; omega
    rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcast_eq : ((diffBox.card : ℕ) : ℝ≥0∞) =
      ((h ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((((h : ℝ) + (N : ℝ)) / (h : ℝ)) ^ n - 1) := by
    have hhn_pos : (0 : ℝ) < ((h : ℝ) ^ n) := by positivity
    have hsub_real : (((h + N : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) =
        ((h ^ n : ℕ) : ℝ) * ((((h : ℝ) + (N : ℝ)) / (h : ℝ)) ^ n - 1) := by
      rw [mul_sub, mul_one, div_pow]; push_cast; field_simp [hhn_pos.ne']
    rw [hdiff_card, ← ENNReal.ofReal_natCast,
      Nat.cast_sub (Nat.pow_le_pow_left (by omega) n), Nat.cast_pow, Nat.cast_pow,
      hsub_real, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc μ (outerTowerBoundary n h B N)
    _ ≤ ((diffBox.card : ℕ) : ℝ≥0∞) * μ B :=
        (measure_mono hout_sub).trans (measure_biUnion_vadd_le diffBox B)
    _ = μ U * ENNReal.ofReal ((((h : ℝ) + (N : ℝ)) / (h : ℝ)) ^ n - 1) := by
        rw [hcast_eq, measure_cubicTower_eq hBm hBdisj]; ring

/-- **Inner boundary measure bound (`aa25arx.tex:107`)**: for a disjoint $Q_h$-tower
$U = \bigsqcup_{w \in Q_h} (w +ᵥ B)$ ($N \le h$, $1 \le h$),
$$\mu(\Delta_k \cap U_k) \le \mu(U_k) \cdot
\mathrm{ENNReal.ofReal}\left(1 - \left(\frac{h - N}{h}\right)^n\right).$$ -/
theorem measure_innerTowerBoundary_le {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    {h N : ℕ} (hh : 1 ≤ h) (hNh : N ≤ h) {B : Set X} (hBm : MeasurableSet B)
    (hBdisj : Pairwise (Disjoint on fun w : cubeBox n h ↦ w.1 +ᵥ B)) :
    let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
    μ (innerTowerBoundary n h B N) ≤
      μ U * ENNReal.ofReal (1 - (((h : ℝ) - (N : ℝ)) / (h : ℝ)) ^ n) := by
  intro U
  let coreBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦
    Finset.Icc (1 : ℤ) ((h : ℤ) - (N : ℤ))
  let shellBox : Finset (Fin n → ℤ) := cubicSet n h \ coreBox
  have hcore_sub : coreBox ⊆ cubicSet n h := fun w hw ↦
    (mem_cubicSet_iff n h w).mpr fun i ↦ by
      have hwi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw i); omega
  have hin_sub : innerTowerBoundary n h B N ⊆ ⋃ d ∈ shellBox, d +ᵥ B := by
    rintro x ⟨hxU, z, hz, hzx⟩
    rcases mem_iUnion₂.mp hxU with ⟨w, hw, b, hbB, rfl⟩
    have hw_not_core : w ∉ coreBox := by
      intro hwcore; apply hzx
      refine mem_iUnion₂.mpr ⟨z + w, (mem_cubicSet_iff n h _).mpr fun i ↦ ?_, b, hbB, ?_⟩
      · have hwi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hwcore i)
        have hzi := (mem_cubicSet_iff n N z).mp hz i
        dsimp only [Pi.add_apply]; omega
      · dsimp only; exact add_vadd z w b
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hw_not_core⟩, b, hbB, rfl⟩
  have hshell_card : shellBox.card = h ^ n - (h - N) ^ n := by
    rw [Finset.card_sdiff_of_subset hcore_sub, card_cubicSet, Fintype.card_piFinset]
    have hc : (Finset.Icc (1 : ℤ) ((h : ℤ) - (N : ℤ))).card = h - N := by rw [Int.card_Icc]; omega
    rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcast_eq : ((shellBox.card : ℕ) : ℝ≥0∞) =
      ((h ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - (((h : ℝ) - (N : ℝ)) / (h : ℝ)) ^ n) := by
    have hhn_pos : (0 : ℝ) < ((h : ℝ) ^ n) := by positivity
    have hsub_real : (((h : ℕ) : ℝ) ^ n - ((h - N : ℕ) : ℝ) ^ n) =
        ((h ^ n : ℕ) : ℝ) * (1 - (((h : ℝ) - (N : ℝ)) / (h : ℝ)) ^ n) := by
      rw [mul_sub, mul_one, div_pow, Nat.cast_sub hNh]; push_cast; field_simp [hhn_pos.ne']
    rw [hshell_card, ← ENNReal.ofReal_natCast,
      Nat.cast_sub (Nat.pow_le_pow_left (by omega) n), Nat.cast_pow, Nat.cast_pow,
      hsub_real, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc μ (innerTowerBoundary n h B N)
    _ ≤ ((shellBox.card : ℕ) : ℝ≥0∞) * μ B :=
        (measure_mono hin_sub).trans (measure_biUnion_vadd_le shellBox B)
    _ = μ U * ENNReal.ofReal (1 - (((h : ℝ) - (N : ℝ)) / (h : ℝ)) ^ n) := by
        rw [hcast_eq, measure_cubicTower_eq hBm hBdisj]; ring

/-- **Exact invariance of cubic averages off $U_k \cup \Delta_k$ (`aa25arx.tex:98`)**: if
$x \notin U \cup \Delta(U, N)$, then $z +ᵥ x \notin U$ for every $z \in Q_N$, so
$A(x, N, f \mathbf{1}_{X \setminus U}) = A(x, N, f)$. -/
theorem cubicErgodicAverage_indicator_compl_eq_of_not_mem {n : ℕ} {X : Type*}
    [VAdd (Fin n → ℤ) X] (h N : ℕ) (B : Set X)
    [DecidablePred (· ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B))] (f : X → ℝ) {x : X}
    (hxU : x ∉ (⋃ w ∈ cubicSet n h, w +ᵥ B))
    (hxB : x ∉ towerBoundary n h B N) :
    cubicErgodicAverage n N (fun y ↦ if y ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B) then 0 else f y) x =
      cubicErgodicAverage n N f x := by
  classical
  simp only [cubicErgodicAverage_apply]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzU : z +ᵥ x ∉ (⋃ w ∈ cubicSet n h, w +ᵥ B) := fun hzx ↦ hxB (Or.inl ⟨hxU, z, hz, hzx⟩)
  simp only [hzU, ↓reduceIte]

/-- **Exact vanishing of cubic averages on $U_k \setminus \Delta_k$ (`aa25arx.tex:110`)**: if
$x \in U \setminus \Delta(U, N)$, then $z +ᵥ x \in U$ for every $z \in Q_N$, so
$A(x, N, f \mathbf{1}_{X \setminus U}) = 0$. -/
theorem cubicErgodicAverage_indicator_compl_eq_zero_of_mem_sdiff {n : ℕ} {X : Type*}
    [VAdd (Fin n → ℤ) X] (h N : ℕ) (B : Set X)
    [DecidablePred (· ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B))] (f : X → ℝ) {x : X}
    (hxU : x ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B))
    (hxB : x ∉ towerBoundary n h B N) :
    cubicErgodicAverage n N
      (fun y ↦ if y ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B) then 0 else f y) x = 0 := by
  classical
  simp only [cubicErgodicAverage_apply]
  have hsum0 : ∑ z ∈ cubicSet n N,
      (if z +ᵥ x ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B) then 0 else f (z +ᵥ x)) = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hzU : z +ᵥ x ∈ (⋃ w ∈ cubicSet n h, w +ᵥ B) := by
      by_contra hzx; exact hxB (Or.inr ⟨hxU, z, hz, hzx⟩)
    simp only [hzU, ↓reduceIte]
  rw [hsum0, mul_zero]

private lemma ofReal_one_sub_lt_measure_compl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {S : Set X} (hSm : MeasurableSet S) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hS_lt : μ S < ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) < μ (Set.univ \ S) := by
  have hsum : μ S + μ (Set.univ \ S) = 1 := by
    have h1 := measure_sdiff_add_inter (μ := μ) Set.univ hSm
    rwa [Set.univ_inter, measure_univ, add_comm] at h1
  have h1δ : ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
  have hle1 : ENNReal.ofReal δ ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1.le
  rw [h1δ]
  refine ENNReal.sub_lt_of_lt_add hle1 ?_
  rw [add_comm, ← hsum]
  exact ENNReal.add_lt_add_right (measure_ne_top μ _) hS_lt

private lemma integral_abs_sub_indicator_compl_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set X} (hUm : MeasurableSet U) {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {a δ η : ℝ} (hδ0 : 0 < δ)
    (haI_le : a * ∫ x, f x ∂μ ≤ δ / 4) (hη_le : η ≤ δ / 4)
    (hInt_close : |∫ x in Set.univ \ U, f x ∂μ - (1 - a) * ∫ x, f x ∂μ| < η) :
    ∫ x, |f x - (Set.univ \ U).indicator f x| ∂μ < δ := by
  have hdiff_eq : ∀ x, |f x - (Set.univ \ U).indicator f x| = U.indicator f x := fun x ↦ by
    by_cases hxU : x ∈ U <;> simp [hxU, abs_of_nonneg (hf0 x)]
  have hsplit : ∫ x in U, f x ∂μ + ∫ x in Set.univ \ U, f x ∂μ = ∫ x, f x ∂μ := by
    have h2 := setIntegral_union (disjoint_sdiff_self_right (x := U) (y := Set.univ))
      (MeasurableSet.univ.diff hUm) hf.integrableOn hf.integrableOn
    rw [Set.union_sdiff_cancel (Set.subset_univ U), setIntegral_univ] at h2
    exact h2.symm
  have hlow := (abs_lt.mp hInt_close).1
  simp_rw [hdiff_eq]
  rw [integral_indicator hUm]
  nlinarith [hδ0]

private lemma indicator_compl_eq_ite {X : Type*} (U : Set X) [DecidablePred (· ∈ U)] (f : X → ℝ) :
    (Set.univ \ U).indicator f = fun x ↦ if x ∈ U then 0 else f x :=
  funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]

/-- **Remark 2 (`aa25arx.tex:67–68`)**: for an ergodic measure-preserving $\mathbb{Z}^n$-action
($n \ge 1$) on a countably separated atomless probability space $(X, \mu)$, any nonnegative
$f \in L^1(X, \mu)$ with $\int_X f \, d\mu > 1$, any finite interval $[N_1, M]$ ($1 \le N_1 \le M$,
such as $[N_1, N_1^{N_1^{N_1}}]$), and any $\delta \in (0, 1)$, there exist a measurable set $U$ of
measure $\min(\delta / (4 \int f), 1 / 4)$ such that $f_1 = f \mathbf{1}_{X \setminus U}$ satisfies
$\int_X |f - f_1| \, d\mu < \delta$ and for all $x$ in a measurable set $G$ of measure
$> 1 - \delta$ and all $N \in [N_1, M]$, the deviation $|A(x, N, f_1) - \int_X f_1 \, d\mu|$
exceeds $\frac{1}{2} \int_X f \, d\mu$ on $U \cap G$ (where $A(x, N, f_1) = 0$) and matches
$A(x, N, f)$ off $U$. -/
theorem exists_uniform_deviation_on_interval {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (hf_int : 1 < ∫ x, f x ∂μ) {N₁ M : ℕ} (hN₁ : 1 ≤ N₁) (hN₁M : N₁ ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (U G : Set X),
      MeasurableSet U ∧ MeasurableSet G ∧
      ENNReal.ofReal (1 - δ) < μ G ∧
      let f₁ : X → ℝ := (Set.univ \ U).indicator f
      Integrable f₁ μ ∧ (∀ x, 0 ≤ f₁ x) ∧
      ∫ x, |f x - f₁ x| ∂μ < δ ∧
      ∀ x ∈ G, ∀ N ∈ Finset.Icc N₁ M,
        (x ∈ U → cubicErgodicAverage n N f₁ x = 0 ∧
          (1 / 2) * ∫ y, f y ∂μ < |cubicErgodicAverage n N f₁ x - ∫ y, f₁ y ∂μ|) ∧
        (x ∉ U → cubicErgodicAverage n N f₁ x = cubicErgodicAverage n N f x) := by
  classical
  let I : ℝ := ∫ x, f x ∂μ
  have hI_pos : 0 < I := zero_lt_one.trans hf_int
  let a : ℝ := min (δ / (4 * I)) (1 / 4)
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have haI_le : a * I ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hI_pos.le).trans_eq
      (by have hIne : I ≠ 0 := hI_pos.ne'; field_simp [hIne])
  let η : ℝ := min (δ / 4) (I / 8)
  obtain ⟨U, hUm, _hUmeas, hInt_close, hOut_lt, hIn_lt⟩ :=
    exists_almostInvariant_set_and_setIntegral_close hn hf ha0 ha1
      (lt_min (by positivity) (by positivity) : 0 < η) M (hN₁.trans hN₁M)
      (by positivity : 0 < δ / 2)
  let Δ : Set X := setBoundary n U M
  have hΔm : MeasurableSet Δ := measurableSet_setBoundary hUm
  have hInt_f₁ : (1 / 2) * I < ∫ y, (Set.univ \ U).indicator f y ∂μ := by
    rw [integral_indicator (MeasurableSet.univ.diff hUm)]
    have hlow := (abs_lt.mp hInt_close).1
    have hη_le : η ≤ I / 8 := min_le_right _ _
    have ha_le_quarter : a ≤ 1 / 4 := min_le_right _ _
    dsimp [I] at hlow hη_le ⊢; nlinarith [hδ1, hI_pos]
  have hΔ_lt : μ Δ < ENNReal.ofReal δ := by
    calc μ Δ
      _ ≤ μ (outerSetBoundary n U M) + μ (innerSetBoundary n U M) := measure_union_le _ _
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hOut_lt hIn_lt
      _ = ENNReal.ofReal (δ / 2 + δ / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal δ := by congr 1; ring
  refine ⟨U, Set.univ \ Δ, hUm, MeasurableSet.univ.diff hΔm,
    ofReal_one_sub_lt_measure_compl hΔm hδ0 hδ1 hΔ_lt,
    hf.indicator (MeasurableSet.univ.diff hUm),
    fun x ↦ Set.indicator_nonneg (fun y _ ↦ hf0 y) x,
    integral_abs_sub_indicator_compl_lt hUm hf hf0 hδ0 haI_le (min_le_left _ _) hInt_close,
    fun x hxG N hN ↦ ?_⟩
  have hxΔ : x ∉ setBoundary n U N := fun hxb ↦
    hxG.2 (setBoundary_mono (Finset.mem_Icc.mp hN).2 U hxb)
  refine ⟨fun hxU ↦ ?_, fun hxU ↦ ?_⟩
  · have havg0 : cubicErgodicAverage n N ((Set.univ \ U).indicator f) x = 0 := by
      rw [indicator_compl_eq_ite]
      exact cubicErgodicAverage_indicator_compl_eq_zero_of_mem_set_sdiff U N f hxU hxΔ
    refine ⟨havg0, ?_⟩
    rw [havg0, zero_sub, abs_neg,
      abs_of_pos ((by positivity : (0 : ℝ) < (1 / 2) * I).trans hInt_f₁)]
    exact hInt_f₁
  · rw [indicator_compl_eq_ite]
    exact cubicErgodicAverage_indicator_compl_eq_of_not_mem_set U N f hxU hxΔ

/-- **Remark 2 (`aa25arx.tex:67–68`) on iterated-power intervals**: for an ergodic
measure-preserving $\mathbb{Z}^n$-action ($n \ge 1$) on a countably separated atomless probability
space $(X, \mu)$, any nonnegative $f \in L^1(X, \mu)$ with $\int_X f \, d\mu > 0$,
$\delta \in (0, 1/2)$, $\eta > 0$, and $M_0 \in \mathbb{N}$, there exist $c > 0$, $N_1 > M_0$,
and a measurable set $U$ such that $f_1 = f \mathbf{1}_{X \setminus U}$ satisfies
$\int_X |f - f_1| \, d\mu < \delta$ and on a measurable set $G$ of measure $> 1 - \delta$, for all
$N \in [N_1, N_1^{N_1^{N_1}}]$, the deviation $|A(x, N, f_1) - \int_X f_1 \, d\mu|$ exceeds
$c / 2$ and stays within $\eta$ of $c$. -/
theorem exists_uniform_deviation_on_iterated_power_interval {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (hf_int : 0 < ∫ x, f x ∂μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {η : ℝ} (hη : 0 < η) (M₀ : ℕ) :
    ∃ (c : ℝ) (N₁ : ℕ) (U G : Set X),
      0 < c ∧ M₀ < N₁ ∧
      MeasurableSet U ∧ MeasurableSet G ∧ ENNReal.ofReal (1 - δ) < μ G ∧
      let f₁ : X → ℝ := (Set.univ \ U).indicator f
      Integrable f₁ μ ∧ (∀ x, 0 ≤ f₁ x) ∧ ∫ x, |f x - f₁ x| ∂μ < δ ∧
      ∀ x ∈ G, ∀ N ∈ Finset.Icc N₁ (N₁ ^ (N₁ ^ N₁)),
        c / 2 < |cubicErgodicAverage n N f₁ x - ∫ y, f₁ y ∂μ| ∧
        |(|cubicErgodicAverage n N f₁ x - ∫ y, f₁ y ∂μ|) - c| < η := by
  classical
  let I : ℝ := ∫ x, f x ∂μ
  have hI_pos : 0 < I := hf_int
  let a : ℝ := min (δ / (4 * I)) (δ / 4)
  have ha0 : 0 < a := lt_min (by positivity) (by positivity)
  have ha_le_d4 : a ≤ δ / 4 := min_le_right _ _
  have ha1 : a < 1 := ha_le_d4.trans_lt (by linarith)
  have haI_le : a * I ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hI_pos.le).trans_eq
      (by have hIne : I ≠ 0 := hI_pos.ne'; field_simp [hIne])
  let c : ℝ := a * I
  have hc0 : 0 < c := mul_pos ha0 hI_pos
  let η' : ℝ := min (η / 3) (min (c / 6) (δ / 4))
  have hη' : 0 < η' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨N₁, E_erg, hN₁_gt, hEerg_m, hEerg_lt, hEerg_good⟩ :=
    exists_cubicErgodicAverage_forall_ge_lt (n := n) hf (max 1 M₀) hη'
      (by positivity : (0 : ℝ) < δ / 4)
  have hN₁_1 : 1 ≤ N₁ := ((le_max_left 1 M₀).trans_lt hN₁_gt).le
  let M : ℕ := N₁ ^ (N₁ ^ N₁)
  have hM1 : 1 ≤ M := hN₁_1.trans
    ((pow_one N₁).symm.trans_le (Nat.pow_le_pow_right hN₁_1 (Nat.one_le_pow _ _ hN₁_1)))
  obtain ⟨U, hUm, hUmeas, hInt_close, hOut_lt, hIn_lt⟩ :=
    exists_almostInvariant_set_and_setIntegral_close hn hf ha0 ha1 hη' M hM1
      (by positivity : 0 < δ / 8)
  let Δ : Set X := setBoundary n U M
  have hΔ_lt : μ Δ < ENNReal.ofReal (δ / 4) := by
    calc μ Δ
      _ ≤ μ (outerSetBoundary n U M) + μ (innerSetBoundary n U M) := measure_union_le _ _
      _ < ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 8) := ENNReal.add_lt_add hOut_lt hIn_lt
      _ = ENNReal.ofReal (δ / 8 + δ / 8) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (δ / 4) := by congr 1; ring
  let S : Set X := E_erg ∪ U ∪ Δ
  have hSm : MeasurableSet S := (hEerg_m.union hUm).union (measurableSet_setBoundary hUm)
  have hS_lt : μ S < ENNReal.ofReal δ := by
    calc μ S ≤ μ (E_erg ∪ U) + μ Δ := measure_union_le _ _
      _ ≤ (μ E_erg + μ U) + μ Δ := add_le_add_left (measure_union_le _ _) _
      _ = (μ E_erg + μ Δ) + μ U := by ac_rfl
      _ < (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) + ENNReal.ofReal (δ / 4) :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ U)
            (ENNReal.add_lt_add hEerg_lt hΔ_lt) (hUmeas ▸ ENNReal.ofReal_le_ofReal ha_le_d4)
      _ = ENNReal.ofReal (δ / 4 + δ / 4 + δ / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ0).mpr (by linarith)
  refine ⟨c, N₁, U, Set.univ \ S, hc0, (le_max_right 1 M₀).trans_lt hN₁_gt, hUm,
    MeasurableSet.univ.diff hSm,
    ofReal_one_sub_lt_measure_compl hSm hδ0 (hδ1.trans (by norm_num)) hS_lt,
    hf.indicator (MeasurableSet.univ.diff hUm),
    fun x ↦ Set.indicator_nonneg (fun y _ ↦ hf0 y) x,
    integral_abs_sub_indicator_compl_lt hUm hf hf0 hδ0 haI_le
      ((min_le_right _ _).trans (min_le_right _ _)) hInt_close,
    fun x hxG N hN ↦ ?_⟩
  have hxS : x ∉ S := hxG.2
  have hxU : x ∉ U := fun h1 ↦ hxS (Or.inl (Or.inr h1))
  have hxΔ : x ∉ setBoundary n U N := fun h1 ↦
    hxS (Or.inr (setBoundary_mono (Finset.mem_Icc.mp hN).2 U h1))
  have havg_eq : cubicErgodicAverage n N ((Set.univ \ U).indicator f) x =
      cubicErgodicAverage n N f x := by
    rw [indicator_compl_eq_ite]
    exact cubicErgodicAverage_indicator_compl_eq_of_not_mem_set U N f hxU hxΔ
  have h1 := abs_lt.mp (hEerg_good x (fun h1 ↦ hxS (Or.inl (Or.inl h1))) N
    (Finset.mem_Icc.mp hN).1)
  have h2 := abs_lt.mp hInt_close
  have hη'_c : η' ≤ c / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'_η : η' ≤ η / 3 := min_le_left _ _
  have hdiff_c : |(cubicErgodicAverage n N ((Set.univ \ U).indicator f) x -
      ∫ y, (Set.univ \ U).indicator f y ∂μ) - c| < 2 * η' := by
    rw [havg_eq, integral_indicator (MeasurableSet.univ.diff hUm), abs_lt]
    dsimp [c, I] at h1 h2 ⊢; constructor <;> linarith
  have hpos_diff : c / 2 < cubicErgodicAverage n N ((Set.univ \ U).indicator f) x -
      ∫ y, (Set.univ \ U).indicator f y ∂μ := by linarith [(abs_lt.mp hdiff_c).1]
  have habs : |cubicErgodicAverage n N ((Set.univ \ U).indicator f) x -
      ∫ y, (Set.univ \ U).indicator f y ∂μ| =
      cubicErgodicAverage n N ((Set.univ \ U).indicator f) x -
      ∫ y, (Set.univ \ U).indicator f y ∂μ := abs_of_pos (by linarith [hc0, hpos_diff])
  refine ⟨hpos_diff.trans_le (le_abs_self _), ?_⟩
  rw [habs]; exact hdiff_c.trans (by linarith [hη'_η])

/-- **Multi-scale interval tower perturbation**: given `n ≥ 1`, `a ∈ (0, 1/8)`, `M₀ : ℕ`,
`q ≥ 1`, `δ_bdry > 0`, and nonnegative `f ∈ L^1(X, μ)` with `1 + 2 * a < ∫ x, f x ∂μ`, there
exist `N₀ > max 1 M₀`, `N = q * N₀`, a measurable set `U` of measure `ENNReal.ofReal (2 * a)`, and
an exceptional measurable set `E` of measure `< ENNReal.ofReal a` such that
`f' = (Set.univ \ U).indicator f` has small integral change,
`μ (outerSetBoundary n U N) < ENNReal.ofReal δ_bdry`, and `f'` satisfies `A(x, j, f') = 0` on
`U \ E` and `A(x, j, f') - ∫ f' > a + a / 2` off `U ∪ E` for every scale
`j ∈ Finset.Icc N₀ N`. -/
theorem exists_interval_tower_perturbation {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha0 : 0 < a) (ha_small : a < 1 / 8)
    (M₀ : ℕ) {q : ℕ} (hq : 1 ≤ q) {δ_bdry : ℝ} (hδ_bdry : 0 < δ_bdry) :
    ∃ (N₀ N : ℕ) (U E : Set X),
      max 1 M₀ < N₀ ∧ N = q * N₀ ∧ MeasurableSet U ∧ MeasurableSet E ∧
      let f' : X → ℝ := (Set.univ \ U).indicator f
      μ U = ENNReal.ofReal (2 * a) ∧
      μ E < ENNReal.ofReal a ∧
      μ (outerSetBoundary n U N) < ENNReal.ofReal δ_bdry ∧
      Integrable f' μ ∧ (∀ x, 0 ≤ f' x) ∧
      (1 < ∫ x, f x ∂μ → 1.9 * a * ∫ x, f x ∂μ < ∫ x, f x ∂μ - ∫ x, f' x ∂μ) ∧
      (1 < ∫ x, f x ∂μ → ∫ x, f x ∂μ - ∫ x, f' x ∂μ < 2.01 * a * ∫ x, f x ∂μ) ∧
      (1 + 2 * a < ∫ x, f x ∂μ →
        ∀ x ∉ E, ∀ j ∈ Finset.Icc N₀ N,
          (x ∈ U → cubicErgodicAverage n j f' x = 0) ∧
          (x ∉ U → a + a / 2 < cubicErgodicAverage n j f' x - ∫ y, f' y ∂μ)) := by
  classical
  obtain ⟨N₀, E_erg, hN₀_gt, hEerg_m, hEerg_lt, hEerg_good⟩ :=
    exists_cubicErgodicAverage_forall_ge_lt (n := n) hf (max 1 M₀)
      (by positivity : (0 : ℝ) < a / 100) (by positivity : (0 : ℝ) < a / 100)
  let N : ℕ := q * N₀
  have hN1 : 1 ≤ N := Nat.mul_pos hq ((le_max_left 1 M₀).trans_lt hN₀_gt).le
  let δ_min : ℝ := min (a / 4) δ_bdry
  have hδ_min : 0 < δ_min := lt_min (by positivity) hδ_bdry
  obtain ⟨U, hUm, hUmeas, hInt_close, hOut_lt_min, hIn_lt_min⟩ :=
    exists_almostInvariant_set_and_setIntegral_close hn hf
      (by positivity : 0 < 2 * a) (by linarith : 2 * a < 1)
      (by positivity : 0 < a / 100) N hN1 hδ_min
  let Δ : Set X := setBoundary n U N
  have hOut_lt : μ (outerSetBoundary n U N) < ENNReal.ofReal δ_bdry :=
    hOut_lt_min.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hΔ_lt : μ Δ < ENNReal.ofReal (a / 2) := by
    have hOut_a4 : μ (outerSetBoundary n U N) < ENNReal.ofReal (a / 4) :=
      hOut_lt_min.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hIn_a4 : μ (innerSetBoundary n U N) < ENNReal.ofReal (a / 4) :=
      hIn_lt_min.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    calc μ Δ
      _ ≤ μ (outerSetBoundary n U N) + μ (innerSetBoundary n U N) := measure_union_le _ _
      _ < ENNReal.ofReal (a / 4) + ENNReal.ofReal (a / 4) := ENNReal.add_lt_add hOut_a4 hIn_a4
      _ = ENNReal.ofReal (a / 4 + a / 4) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (a / 2) := by congr 1; ring
  have hE_lt : μ (E_erg ∪ Δ) < ENNReal.ofReal a := by
    calc μ (E_erg ∪ Δ) ≤ μ E_erg + μ Δ := measure_union_le _ _
      _ < ENNReal.ofReal (a / 100) + ENNReal.ofReal (a / 2) :=
          ENNReal.add_lt_add hEerg_lt hΔ_lt
      _ = ENNReal.ofReal (a / 100 + a / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal a := (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (by linarith)
  have hInt_f'_eq : ∫ x, (Set.univ \ U).indicator f x ∂μ = ∫ x in Set.univ \ U, f x ∂μ :=
    integral_indicator (MeasurableSet.univ.diff hUm)
  have hhigh := (abs_lt.mp hInt_close).2
  have hlow := (abs_lt.mp hInt_close).1
  refine ⟨N₀, N, U, E_erg ∪ Δ, hN₀_gt, rfl, hUm,
    hEerg_m.union (measurableSet_setBoundary hUm), hUmeas, hE_lt, hOut_lt,
    hf.indicator (MeasurableSet.univ.diff hUm),
    fun x ↦ Set.indicator_nonneg (fun y _ ↦ hf0 y) x,
    fun hI1 ↦ by rw [hInt_f'_eq]; nlinarith [ha0, hI1],
    fun hI1 ↦ by rw [hInt_f'_eq]; nlinarith [ha0, hI1],
    fun hI_gt x hxE j hj ↦ ?_⟩
  have hxΔj : x ∉ setBoundary n U j := fun h1 ↦
    hxE (Or.inr (setBoundary_mono (Finset.mem_Icc.mp hj).2 U h1))
  have hf_close : |cubicErgodicAverage n j f x - ∫ y, f y ∂μ| < a / 100 :=
    hEerg_good x (fun h1 ↦ hxE (Or.inl h1)) j (Finset.mem_Icc.mp hj).1
  refine ⟨fun hxU ↦ ?_, fun hxU ↦ ?_⟩
  · rw [indicator_compl_eq_ite]
    exact cubicErgodicAverage_indicator_compl_eq_zero_of_mem_set_sdiff U j f hxU hxΔj
  · have havg_eq : cubicErgodicAverage n j ((Set.univ \ U).indicator f) x =
        cubicErgodicAverage n j f x := by
      rw [indicator_compl_eq_ite]
      exact cubicErgodicAverage_indicator_compl_eq_of_not_mem_set U j f hxU hxΔj
    rw [havg_eq, hInt_f'_eq]
    have h1 := (abs_lt.mp hf_close).1; nlinarith [ha0, hI_gt]

/-- **Single-step inductive perturbation (`(k)`, `aa25arx.tex:90–116`)**: given `n ≥ 1`,
`a ∈ (0, 1/8)`, `M₀ : ℕ`, `δ_bdry > 0`, and nonnegative `f ∈ L^1(X, μ)` with
`1 + 2 * a < ∫ x, f x ∂μ`, there exist `N > max 1 M₀`, a measurable set `U` of measure
`ENNReal.ofReal (2 * a)`, and an exceptional measurable set `E` of measure `< ENNReal.ofReal a`
such that for `f' = (Set.univ \ U).indicator f`:
1. `1.9 * a * ∫ f dμ < ∫ f dμ - ∫ f' dμ < 2.01 * a * ∫ f dμ`,
2. `μ (outerSetBoundary n U N) < ENNReal.ofReal δ_bdry`, and
3. for every `x ∉ E`, `|A(x, N, f') - ∫ f' dμ| > a + a / 2`. -/
theorem exists_single_step_tower_perturbation {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha0 : 0 < a) (ha_small : a < 1 / 8)
    (M₀ : ℕ) {δ_bdry : ℝ} (hδ_bdry : 0 < δ_bdry) :
    ∃ (N : ℕ) (U E : Set X),
      max 1 M₀ < N ∧ MeasurableSet U ∧ MeasurableSet E ∧
      let f' : X → ℝ := (Set.univ \ U).indicator f
      μ U = ENNReal.ofReal (2 * a) ∧
      μ E < ENNReal.ofReal a ∧
      μ (outerSetBoundary n U N) < ENNReal.ofReal δ_bdry ∧
      Integrable f' μ ∧ (∀ x, 0 ≤ f' x) ∧
      (1 < ∫ x, f x ∂μ → 1.9 * a * ∫ x, f x ∂μ < ∫ x, f x ∂μ - ∫ x, f' x ∂μ) ∧
      (1 < ∫ x, f x ∂μ → ∫ x, f x ∂μ - ∫ x, f' x ∂μ < 2.01 * a * ∫ x, f x ∂μ) ∧
      (1 + 2 * a < ∫ x, f x ∂μ →
        ∀ x ∉ E, (x ∈ U → cubicErgodicAverage n N f' x = 0) ∧
          (x ∉ U → a + a / 2 < cubicErgodicAverage n N f' x - ∫ y, f' y ∂μ)) := by
  obtain ⟨N₀, N, U, E, hN₀, hN_eq, hUm, hEm, hUmeas, hElt, hOut,
    hf'int, hf'0, hlow, hhigh, hstep⟩ :=
    exists_interval_tower_perturbation hn hf hf0 ha0 ha_small M₀ le_rfl hδ_bdry
  have hN0_eq : N = N₀ := by omega
  clear hN_eq; subst N
  exact ⟨N₀, U, E, hN₀, hUm, hEm, hUmeas, hElt, hOut, hf'int, hf'0, hlow, hhigh,
    fun hI x hxE ↦ hstep hI x hxE N₀ (Finset.left_mem_Icc.mpr le_rfl)⟩

end

end Papers.arxiv_2508_00463
