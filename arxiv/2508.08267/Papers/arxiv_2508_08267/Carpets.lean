module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Jeneva Clark, "Grationality, With a
   Spoon", arXiv:2508.08267 (v1), https://arxiv.org/abs/2508.08267. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Carpets Theorem and Tennenbaum's Square Descent

Formalization of the Carpets Theorem (Theorem 2.1, `\label{thm:carpets}`) and its application to
Tennenbaum's geometric proof of the irrationality of `\sqrt{2}` (Subsection 2.4,
`\label{Tennenbaum}`) from L. Jeneva Clark, *Grationality, With a Spoon* (`arXiv:2508.08267v1`).

## Main declarations

* `Papers.«arxiv-2508.08267».carpetLayerCount`, `uncarpetedRegion`, `singlyCarpetedRegion`,
  `doublyCarpetedRegion`: layer-multiplicity decomposition of a room covered by carpets.
* `Papers.«arxiv-2508.08267».carpets_theorem_general`, `carpets_theorem`, `carpets_theorem_two`,
  `carpets_theorem_two_witness`: general multi-layer excess identity, the Carpets Theorem equating
  doubly carpeted area with uncarpeted area, and a non-vacuous witness instance.
* `Papers.«arxiv-2508.08267».tennenbaum_two_squares_descent`,
  `Papers.«arxiv-2508.08267».no_sq_eq_two_mul_sq`,
  `Papers.«arxiv-2508.08267».irrational_sqrt_two_tennenbaum`: Tennenbaum's opposite-corner square
  carpet descent proving `a^2 = 2 b^2` has no positive integer solutions and `√2` is irrational.

## Source correspondence

* Subsection 2.3 (`\label{thm:carpets}`): `carpets_theorem`, `carpets_theorem_two`,
  `carpets_theorem_general`, `carpets_theorem_two_witness`.
* Subsection 2.4 (`\label{Tennenbaum}`): `tennenbaum_two_squares_descent`, `no_sq_eq_two_mul_sq`,
  `irrational_sqrt_two_tennenbaum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_08267

open MeasureTheory Set
open scoped ENNReal

section CarpetsMeasure

variable {α ι : Type*}

/-- Number of carpets in the indexed family `C : ι → Set α` covering a point `x : α`. -/
noncomputable def carpetLayerCount [Fintype ι] (C : ι → Set α) (x : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ x ∈ C i).card

/-- Definitional unfolding of `carpetLayerCount`. -/
theorem carpetLayerCount_def [Fintype ι] (C : ι → Set α) (x : α)
    [DecidablePred fun i ↦ x ∈ C i] :
    carpetLayerCount C x = (Finset.univ.filter fun i ↦ x ∈ C i).card := by
  classical
  unfold carpetLayerCount
  congr 1
  ext i
  simp

/-- A point has layer count `0` if and only if it lies in no carpet. -/
@[simp]
theorem carpetLayerCount_eq_zero_iff [Fintype ι] (C : ι → Set α) (x : α) :
    carpetLayerCount C x = 0 ↔ x ∉ ⋃ i, C i := by
  classical
  simp [carpetLayerCount, Finset.filter_eq_empty_iff]

/-- The uncarpeted region `R \ ⋃ i, C i` of a room `R` covered by carpets `C`. -/
def uncarpetedRegion (R : Set α) (C : ι → Set α) : Set α :=
  R \ ⋃ i, C i

/-- Definitional unfolding of `uncarpetedRegion`. -/
theorem uncarpetedRegion_def (R : Set α) (C : ι → Set α) :
    uncarpetedRegion R C = R \ ⋃ i, C i := by
  unfold uncarpetedRegion
  rfl

/-- The singly carpeted region `{x ∈ R | carpetLayerCount C x = 1}` of `R`. -/
noncomputable def singlyCarpetedRegion [Fintype ι] (R : Set α) (C : ι → Set α) : Set α :=
  {x ∈ R | carpetLayerCount C x = 1}

/-- Definitional unfolding of `singlyCarpetedRegion`. -/
theorem singlyCarpetedRegion_def [Fintype ι] (R : Set α) (C : ι → Set α) :
    singlyCarpetedRegion R C = {x ∈ R | carpetLayerCount C x = 1} := by
  unfold singlyCarpetedRegion
  rfl

/-- The doubly carpeted region `{x ∈ R | carpetLayerCount C x = 2}` of `R`. -/
noncomputable def doublyCarpetedRegion [Fintype ι] (R : Set α) (C : ι → Set α) : Set α :=
  {x ∈ R | carpetLayerCount C x = 2}

/-- Definitional unfolding of `doublyCarpetedRegion`. -/
theorem doublyCarpetedRegion_def [Fintype ι] (R : Set α) (C : ι → Set α) :
    doublyCarpetedRegion R C = {x ∈ R | carpetLayerCount C x = 2} := by
  unfold doublyCarpetedRegion
  rfl

private lemma measurable_carpetLayerCount [MeasurableSpace α] [Fintype ι]
    {C : ι → Set α} (hC : ∀ i, MeasurableSet (C i)) :
    Measurable (carpetLayerCount C) := by
  classical
  have heq : carpetLayerCount C = fun x ↦ ∑ i : ι, (C i).indicator (fun _ ↦ (1 : ℕ)) x := by
    ext x
    simp only [carpetLayerCount, Finset.card_filter, Set.indicator_apply]
  rw [heq]
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦
    Measurable.indicator measurable_const (hC i)

private lemma carpetLayerCount_le_card [Fintype ι] (C : ι → Set α) (x : α) :
    carpetLayerCount C x ≤ Fintype.card ι := by
  classical
  simpa [carpetLayerCount] using
    (Finset.card_filter_le Finset.univ fun i ↦ x ∈ C i)

private lemma sum_measureReal_carpets_eq [MeasurableSpace α] (μ : Measure α) [Fintype ι]
    {R : Set α} (hR : MeasurableSet R) (hR_fin : μ R ≠ ⊤)
    {C : ι → Set α} (hC : ∀ i, MeasurableSet (C i)) (hCR : ∀ i, C i ⊆ R) :
    ∑ i : ι, μ.real (C i) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (k : ℝ) * μ.real {x ∈ R | carpetLayerCount C x = k} := by
  classical
  have hlayer_meas : ∀ k : ℕ, MeasurableSet {x ∈ R | carpetLayerCount C x = k} := fun k ↦
    hR.inter ((measurable_carpetLayerCount hC) (measurableSet_singleton k))
  have hdisj : PairwiseDisjoint (Finset.range (Fintype.card ι + 1) : Set ℕ)
      fun k ↦ {x ∈ R | carpetLayerCount C x = k} := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun x hxa hxb ↦ hab (hxa.2.symm.trans hxb.2)
  have hunion_R : (⋃ k ∈ Finset.range (Fintype.card ι + 1),
      {x ∈ R | carpetLayerCount C x = k}) = R := by
    ext x
    simp only [mem_iUnion, mem_sep_iff, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, _, hxR, _⟩ ↦ hxR,
      fun hxR ↦ ⟨carpetLayerCount C x, Nat.lt_succ_of_le (carpetLayerCount_le_card C x), hxR, rfl⟩⟩
  have hCi_split : ∀ i : ι, μ.real (C i) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        μ.real (C i ∩ {x ∈ R | carpetLayerCount C x = k}) := by
    intro i
    have hCi_eq : C i = ⋃ k ∈ Finset.range (Fintype.card ι + 1),
        (C i ∩ {x ∈ R | carpetLayerCount C x = k}) := by
      rw [← Set.inter_iUnion₂, hunion_R, Set.inter_eq_left.mpr (hCR i)]
    have hCi_fin : ∀ k ∈ Finset.range (Fintype.card ι + 1),
        μ (C i ∩ {x ∈ R | carpetLayerCount C x = k}) ≠ ⊤ := fun k _ ↦
      ne_top_of_le_ne_top hR_fin
        (measure_mono (Set.inter_subset_right.trans fun _ hx ↦ hx.1))
    calc
      μ.real (C i)
        = μ.real (⋃ k ∈ Finset.range (Fintype.card ι + 1),
            (C i ∩ {x ∈ R | carpetLayerCount C x = k})) := by rw [← hCi_eq]
      _ = ∑ k ∈ Finset.range (Fintype.card ι + 1),
            μ.real (C i ∩ {x ∈ R | carpetLayerCount C x = k}) :=
          measureReal_biUnion_finset
            (fun a ha b hb hab ↦
              (hdisj ha hb hab).mono Set.inter_subset_right Set.inter_subset_right)
            (fun k _ ↦ (hC i).inter (hlayer_meas k)) hCi_fin
  simp_rw [hCi_split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set Lk := {x ∈ R | carpetLayerCount C x = k}
  have hLk_meas : MeasurableSet Lk := hlayer_meas k
  have hLk_fin : μ Lk ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono fun _ hx ↦ hx.1)
  let act : α → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x ∈ C i
  have hact_meas : Measurable act := by
    refine measurable_to_countable fun y ↦ ?_
    set S : Finset ι := act y
    have heqS : act ⁻¹' {S} = (⋂ i ∈ S, C i) ∩ (⋂ i ∈ Finset.univ \ S, (C i)ᶜ) := by
      ext x
      simp only [act, mem_preimage, mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_inter_iff, mem_iInter, Finset.mem_sdiff, mem_compl_iff]
      exact ⟨fun h ↦ ⟨fun i hiS ↦ (h i).mpr hiS, fun i hiS hxi ↦ hiS ((h i).mp hxi)⟩,
        fun ⟨h1, h2⟩ i ↦ ⟨fun hxi ↦ by_contra fun hnot ↦ h2 i hnot hxi, h1 i⟩⟩
    rw [heqS]
    exact (MeasurableSet.biInter S.countable_toSet fun i _ ↦ hC i).inter
      (MeasurableSet.biInter (Finset.univ \ S).countable_toSet fun i _ ↦ (hC i).compl)
  let P := (Finset.univ : Finset ι).powersetCard k
  let E : Finset ι → Set α := fun S ↦ Lk ∩ act ⁻¹' {S}
  have hE_meas : ∀ S : Finset ι, MeasurableSet (E S) := fun S ↦
    hLk_meas.inter (hact_meas (measurableSet_singleton S))
  have hE_disj : PairwiseDisjoint (P : Set (Finset ι)) E := fun S _ T _ hST ↦
    Set.disjoint_left.mpr fun x hxS hxT ↦ hST (hxS.2.symm.trans hxT.2)
  have hE_fin : ∀ S : Finset ι, μ (E S) ≠ ⊤ := fun S ↦
    ne_top_of_le_ne_top hLk_fin (measure_mono Set.inter_subset_left)
  have hLk_eq : Lk = ⋃ S ∈ P, E S := by
    ext x
    simp only [P, E, act, Lk, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_inter_iff, mem_preimage, mem_singleton_iff, mem_sep_iff, carpetLayerCount]
    exact ⟨fun hx ↦ ⟨Finset.univ.filter (fun i ↦ x ∈ C i), hx.2, hx, rfl⟩,
      fun ⟨S, hScard, hxLk, hS⟩ ↦ ⟨hxLk.1, by rw [hS]; exact hScard⟩⟩
  have hCiLk_eq : ∀ i : ι, C i ∩ Lk = ⋃ S ∈ P.filter (fun S ↦ i ∈ S), E S := by
    intro i
    ext x
    simp only [P, E, act, Lk, mem_inter_iff, mem_iUnion, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, mem_preimage, mem_singleton_iff, mem_sep_iff, carpetLayerCount]
    constructor
    · rintro ⟨hxi, hxLk⟩
      refine ⟨Finset.univ.filter (fun j ↦ x ∈ C j), ⟨hxLk.2, ?_⟩, hxLk, rfl⟩
      simp [hxi]
    · rintro ⟨S, ⟨hScard, hiS⟩, hxLk, hS⟩
      have hmem : i ∈ Finset.univ.filter (fun j ↦ x ∈ C j) := by
        rw [hS]; exact hiS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨hmem, hxLk⟩
  have hsum_i : ∀ i : ι, μ.real (C i ∩ Lk) =
      ∑ S ∈ P, (if i ∈ S then μ.real (E S) else 0) := by
    intro i
    rw [hCiLk_eq i,
      measureReal_biUnion_finset (hE_disj.subset (Finset.filter_subset _ _))
        (fun S _ ↦ hE_meas S) (fun S _ ↦ hE_fin S),
      Finset.sum_filter]
  simp_rw [hsum_i]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ P, ∑ i : ι, (if i ∈ S then μ.real (E S) else 0) = (k : ℝ) * μ.real (E S) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      hScard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hLk_eq,
    measureReal_biUnion_finset hE_disj (fun S _ ↦ hE_meas S) (fun S _ ↦ hE_fin S)]

private lemma measureReal_room_eq_sum_layers [MeasurableSpace α] (μ : Measure α) [Fintype ι]
    {R : Set α} (hR : MeasurableSet R) (hR_fin : μ R ≠ ⊤)
    {C : ι → Set α} (hC : ∀ i, MeasurableSet (C i)) :
    μ.real R =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        μ.real {x ∈ R | carpetLayerCount C x = k} := by
  have hlayer_meas : ∀ k : ℕ, MeasurableSet {x ∈ R | carpetLayerCount C x = k} := fun k ↦
    hR.inter ((measurable_carpetLayerCount hC) (measurableSet_singleton k))
  have hdisj : PairwiseDisjoint (Finset.range (Fintype.card ι + 1) : Set ℕ)
      fun k ↦ {x ∈ R | carpetLayerCount C x = k} := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun x hxa hxb ↦ hab (hxa.2.symm.trans hxb.2)
  have hunion_R : (⋃ k ∈ Finset.range (Fintype.card ι + 1),
      {x ∈ R | carpetLayerCount C x = k}) = R := by
    ext x
    simp only [mem_iUnion, mem_sep_iff, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, _, hxR, _⟩ ↦ hxR,
      fun hxR ↦ ⟨carpetLayerCount C x, Nat.lt_succ_of_le (carpetLayerCount_le_card C x), hxR, rfl⟩⟩
  have hfin : ∀ k ∈ Finset.range (Fintype.card ι + 1),
      μ {x ∈ R | carpetLayerCount C x = k} ≠ ⊤ := fun k _ ↦
    ne_top_of_le_ne_top hR_fin (measure_mono fun _ hx ↦ hx.1)
  have hR_eq : μ.real R = μ.real (⋃ k ∈ Finset.range (Fintype.card ι + 1),
      {x ∈ R | carpetLayerCount C x = k}) := by rw [hunion_R]
  rw [hR_eq]
  exact measureReal_biUnion_finset hdisj (fun k _ ↦ hlayer_meas k) hfin

/-- **General Carpets Theorem**: when a finite-measure room `R` contains measurable carpets `Cᵢ`
whose measures sum to `μ.real R`, the excess overlap measure `∑_{k ≥ 2} (k - 1) μ.real {count = k}`
equals the uncarpeted measure `μ.real (uncarpetedRegion R C)`. -/
theorem carpets_theorem_general [MeasurableSpace α] (μ : Measure α) [Fintype ι]
    {R : Set α} (hR : MeasurableSet R) (hR_fin : μ R ≠ ⊤)
    {C : ι → Set α} (hC : ∀ i, MeasurableSet (C i)) (hCR : ∀ i, C i ⊆ R)
    (harea : ∑ i : ι, μ.real (C i) = μ.real R) :
    ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
        ((k : ℝ) - 1) * μ.real {x ∈ R | carpetLayerCount C x = k} =
      μ.real (uncarpetedRegion R C) := by
  have hsum_C := sum_measureReal_carpets_eq μ hR hR_fin hC hCR
  have hsum_R := measureReal_room_eq_sum_layers μ hR hR_fin hC
  have huncarp : {x ∈ R | carpetLayerCount C x = 0} = uncarpetedRegion R C := by
    ext x
    simp [uncarpetedRegion_def, carpetLayerCount_eq_zero_iff]
  have hdiff : ∑ k ∈ Finset.range (Fintype.card ι + 1),
      ((k : ℝ) - 1) * μ.real {x ∈ R | carpetLayerCount C x = k} = 0 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    linarith
  have hsplit : ∑ k ∈ Finset.range (Fintype.card ι + 1),
      ((k : ℝ) - 1) * μ.real {x ∈ R | carpetLayerCount C x = k} =
      -μ.real {x ∈ R | carpetLayerCount C x = 0} +
        ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
          ((k : ℝ) - 1) * μ.real {x ∈ R | carpetLayerCount C x = k} := by
    rcases eq_or_ne (Fintype.card ι) 0 with hcard0 | hcard_pos
    · have hIcc : Finset.Icc 2 (Fintype.card ι) = ∅ := by
        rw [hcard0]
        decide
      rw [hIcc, hcard0]
      simp
    · have h0_mem : 0 ∈ Finset.range (Fintype.card ι + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have h1_mem : 1 ∈ (Finset.range (Fintype.card ι + 1)).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have herase_eq : ((Finset.range (Fintype.card ι + 1)).erase 0).erase 1 =
          Finset.Icc 2 (Fintype.card ι) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [herase_eq]
      norm_num
  rw [hsplit, huncarp] at hdiff
  linarith

/-- **The Carpets Theorem** (Theorem 2.1, `\label{thm:carpets}`): when carpets inside a room `R`
have combined area equal to `μ.real R` and almost every point of `R` is covered by at most two
carpets, the doubly carpeted area equals the uncarpeted area. -/
theorem carpets_theorem [MeasurableSpace α] (μ : Measure α) [Fintype ι]
    {R : Set α} (hR : MeasurableSet R) (hR_fin : μ R ≠ ⊤)
    {C : ι → Set α} (hC : ∀ i, MeasurableSet (C i)) (hCR : ∀ i, C i ⊆ R)
    (harea : ∑ i : ι, μ.real (C i) = μ.real R)
    (hatmost2 : ∀ᵐ x ∂μ, x ∈ R → carpetLayerCount C x ≤ 2) :
    μ.real (doublyCarpetedRegion R C) = μ.real (uncarpetedRegion R C) := by
  have hgen := carpets_theorem_general μ hR hR_fin hC hCR harea
  have hzero_ge3 : ∀ k ∈ Finset.Icc 2 (Fintype.card ι), k ≠ 2 →
      ((k : ℝ) - 1) * μ.real {x ∈ R | carpetLayerCount C x = k} = 0 := by
    intro k hk hk2
    have hk_ge3 : 3 ≤ k := by
      rw [Finset.mem_Icc] at hk
      omega
    have hset : {x ∈ R | carpetLayerCount C x = k} =
        {x | ¬ (x ∈ R → carpetLayerCount C x ≠ k)} := by
      ext x
      simp
    have hnull : μ {x ∈ R | carpetLayerCount C x = k} = 0 := by
      rw [hset, ← ae_iff]
      filter_upwards [hatmost2] with x hx hxR hxk
      have hle := hx hxR
      omega
    simp [measureReal_def, hnull]
  by_cases h2 : 2 ∈ Finset.Icc 2 (Fintype.card ι)
  · rw [← Finset.add_sum_erase _ _ h2] at hgen
    have hrest : ∑ k ∈ (Finset.Icc 2 (Fintype.card ι)).erase 2,
        ((k : ℝ) - 1) * μ.real {x ∈ R | carpetLayerCount C x = k} = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hzero_ge3 k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk)
    rw [hrest, add_zero] at hgen
    have hcoeff : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hcoeff, one_mul] at hgen
    exact hgen
  · have hemp : Finset.Icc 2 (Fintype.card ι) = ∅ := by
      rw [Finset.mem_Icc] at h2
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty] at hgen
    have hset2 : doublyCarpetedRegion R C =
        {x | ¬ (x ∈ R → carpetLayerCount C x ≠ 2)} := by
      ext x
      simp [doublyCarpetedRegion_def]
    have hnull2 : μ (doublyCarpetedRegion R C) = 0 := by
      rw [hset2, ← ae_iff]
      filter_upwards [hatmost2] with x _ _ hx2
      have hle := carpetLayerCount_le_card C x
      rw [Finset.mem_Icc] at h2
      omega
    have huncarp_zero : μ.real (uncarpetedRegion R C) = 0 := hgen.symm
    rw [huncarp_zero, measureReal_def, hnull2, ENNReal.toReal_zero]

/-- **Carpets Theorem for Two Carpets**: for two measurable carpets `C₁, C₂ ⊆ R` whose areas sum
to `μ.real R`, the overlap area `μ.real (C₁ ∩ C₂)` equals the uncarpeted area
`μ.real (R \ (C₁ ∪ C₂))`. -/
theorem carpets_theorem_two [MeasurableSpace α] (μ : Measure α)
    {R C₁ C₂ : Set α} (hR : MeasurableSet R) (hR_fin : μ R ≠ ⊤)
    (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂)
    (hC₁R : C₁ ⊆ R) (hC₂R : C₂ ⊆ R)
    (harea : μ.real C₁ + μ.real C₂ = μ.real R) :
    μ.real (C₁ ∩ C₂) = μ.real (R \ (C₁ ∪ C₂)) := by
  classical
  let C : Fin 2 → Set α := ![C₁, C₂]
  have hC : ∀ i : Fin 2, MeasurableSet (C i) := fun i ↦ by fin_cases i <;> assumption
  have hCR : ∀ i : Fin 2, C i ⊆ R := fun i ↦ by fin_cases i <;> assumption
  have hsum : ∑ i : Fin 2, μ.real (C i) = μ.real R := by
    simpa [Fin.sum_univ_two, C] using harea
  have hatmost2 : ∀ᵐ x ∂μ, x ∈ R → carpetLayerCount C x ≤ 2 :=
    Filter.Eventually.of_forall fun x _ ↦ by
      simpa using carpetLayerCount_le_card C x
  have hthm := carpets_theorem μ hR hR_fin hC hCR hsum hatmost2
  have hdoubly : doublyCarpetedRegion R C = C₁ ∩ C₂ := by
    ext x
    simp only [doublyCarpetedRegion_def, mem_sep_iff, mem_inter_iff]
    constructor
    · rintro ⟨_, hcard⟩
      have hcard' : (Finset.univ.filter fun i : Fin 2 ↦ x ∈ C i).card = 2 := by
        simpa [carpetLayerCount] using hcard
      have hsub : Finset.univ.filter (fun i : Fin 2 ↦ x ∈ C i) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard')
      have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ x ∈ C i) := by
        rw [hsub]; exact Finset.mem_univ _
      have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ x ∈ C i) := by
        rw [hsub]; exact Finset.mem_univ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨hx₁, hx₂⟩
      refine ⟨hC₁R hx₁, ?_⟩
      have huniv : Finset.univ.filter (fun i : Fin 2 ↦ x ∈ C i) = Finset.univ := by
        ext i
        fin_cases i <;> simp [C, hx₁, hx₂]
      simp [carpetLayerCount, huniv]
  have huncarp : uncarpetedRegion R C = R \ (C₁ ∪ C₂) := by
    ext x
    simp [uncarpetedRegion_def, Fin.exists_fin_two, C]
  rwa [hdoubly, huncarp] at hthm

end CarpetsMeasure

section Tennenbaum

/-- Planar box `[x₁, x₂] × [y₁, y₂]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarRect (x₁ x₂ y₁ y₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc x₁ x₂ ∧ p 1 ∈ Icc y₁ y₂}

/-- Definitional unfolding of `planarRect`. -/
theorem planarRect_def (x₁ x₂ y₁ y₂ : ℝ) :
    planarRect x₁ x₂ y₁ y₂ = {p | p 0 ∈ Icc x₁ x₂ ∧ p 1 ∈ Icc y₁ y₂} := by
  unfold planarRect
  rfl

private lemma planarRect_eq_preimage (x₁ x₂ y₁ y₂ : ℝ) :
    planarRect x₁ x₂ y₁ y₂ =
      (WithLp.ofLp) ⁻¹'
        Set.pi univ (fun i : Fin 2 ↦ if i = 0 then Icc x₁ x₂ else Icc y₁ y₂) := by
  ext p
  simp [planarRect_def, Fin.forall_fin_two]

private lemma planarRect_measurableSet (x₁ x₂ y₁ y₂ : ℝ) :
    MeasurableSet (planarRect x₁ x₂ y₁ y₂) := by
  rw [planarRect_eq_preimage]
  exact (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private lemma volume_real_planarRect {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    volume.real (planarRect x₁ x₂ y₁ y₂) = (x₂ - x₁) * (y₂ - y₁) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  rw [planarRect_eq_preimage, measureReal_def, hmp.measure_preimage
      (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]

private lemma volume_planarRect_ne_top (x₁ x₂ y₁ y₂ : ℝ) :
    volume (planarRect x₁ x₂ y₁ y₂) ≠ ⊤ := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  rw [planarRect_eq_preimage, hmp.measure_preimage
      (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.pi_pi, Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc, ne_eq, ENNReal.mul_eq_top,
    ENNReal.ofReal_ne_top, false_and, and_false, or_self, not_false_eq_true]

/-- **Tennenbaum's Geometric Descent** (Subsection 2.4, `\label{Tennenbaum}`, Figure 7):
placing two `b × b` square carpets in opposite corners of an `a × a` square room (`a² = 2 b²`)
produces a `(2b - a) × (2b - a)` doubly carpeted overlap square and two `(a - b) × (a - b)`
uncarpeted corner squares, yielding strictly smaller positive integers `a' = 2b - a` and
`b' = a - b` with `(a')² = 2 (b')²`. -/
theorem tennenbaum_two_squares_descent {a b : ℕ} (hb : 1 ≤ b)
    (heq : a ^ 2 = 2 * b ^ 2) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ a' < a ∧ b' < b ∧ a' ^ 2 = 2 * b' ^ 2 := by
  have hba : b < a := by nlinarith
  have ha2b : a < 2 * b := by nlinarith
  let room := planarRect 0 a 0 a
  let c₁ := planarRect 0 b 0 b
  let c₂ := planarRect ((a : ℝ) - b) a ((a : ℝ) - b) a
  have hba_r : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hba
  have ha2b_r : (a : ℝ) < 2 * (b : ℝ) := by exact_mod_cast ha2b
  have hc₁R : c₁ ⊆ room := fun p hp ↦ by
    simp only [c₁, room, planarRect_def, mem_ofPred_eq, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hba_r.le⟩, ⟨hp.2.1, hp.2.2.trans hba_r.le⟩⟩
  have hc₂R : c₂ ⊆ room := fun p hp ↦ by
    simp only [c₂, room, planarRect_def, mem_ofPred_eq, mem_Icc] at hp ⊢
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have hc₁_area : volume.real c₁ = (b : ℝ) ^ 2 := by
    dsimp only [c₁]
    rw [volume_real_planarRect (Nat.cast_nonneg b) (Nat.cast_nonneg b)]
    ring
  have hc₂_area : volume.real c₂ = (b : ℝ) ^ 2 := by
    dsimp only [c₂]
    rw [volume_real_planarRect (x₁ := (a : ℝ) - b) (x₂ := a) (y₁ := (a : ℝ) - b) (y₂ := a)
      (by linarith) (by linarith)]
    ring
  have hroom_area : volume.real room = (a : ℝ) ^ 2 := by
    dsimp only [room]
    rw [volume_real_planarRect (Nat.cast_nonneg a) (Nat.cast_nonneg a)]
    ring
  have harea : volume.real c₁ + volume.real c₂ = volume.real room := by
    rw [hc₁_area, hc₂_area, hroom_area]
    have heq_r : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by exact_mod_cast heq
    linarith
  have hcarpets := carpets_theorem_two volume (planarRect_measurableSet 0 a 0 a)
    (volume_planarRect_ne_top 0 a 0 a) (planarRect_measurableSet 0 b 0 b)
    (planarRect_measurableSet ((a : ℝ) - b) a ((a : ℝ) - b) a) hc₁R hc₂R harea
  have hinter : c₁ ∩ c₂ = planarRect ((a : ℝ) - b) b ((a : ℝ) - b) b := by
    ext p
    simp only [c₁, c₂, planarRect_def, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, h0b0⟩, ⟨_, h0b1⟩⟩, ⟨⟨h1a0, _⟩, ⟨h1a1, _⟩⟩⟩
      exact ⟨⟨h1a0, h0b0⟩, ⟨h1a1, h0b1⟩⟩
    · rintro ⟨⟨h1a0, h0b0⟩, ⟨h1a1, h0b1⟩⟩
      exact ⟨⟨⟨by linarith, h0b0⟩, ⟨by linarith, h0b1⟩⟩,
        ⟨⟨h1a0, by linarith⟩, ⟨h1a1, by linarith⟩⟩⟩
  let u₁ := planarRect 0 ((a : ℝ) - b) b a
  let u₂ := planarRect b a 0 ((a : ℝ) - b)
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hnull_coord0 : ∀ c : ℝ, volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} = 0 := by
    intro c
    have heq0 : {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} =
        (WithLp.ofLp) ⁻¹'
          Set.pi univ (fun i : Fin 2 ↦ if i = 0 then {c} else univ) := by
      ext p
      simp
    rw [heq0, hmp.measure_preimage
        (MeasurableSet.univ_pi fun i : Fin 2 ↦ by fin_cases i <;> simp).nullMeasurableSet,
      show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_pi, Fin.prod_univ_two]
    simp
  have hnull_coord1 : ∀ c : ℝ, volume {p : EuclideanSpace ℝ (Fin 2) | p 1 = c} = 0 := by
    intro c
    have heq1 : {p : EuclideanSpace ℝ (Fin 2) | p 1 = c} =
        (WithLp.ofLp) ⁻¹'
          Set.pi univ (fun i : Fin 2 ↦ if i = 0 then univ else {c}) := by
      ext p
      simp
    rw [heq1, hmp.measure_preimage
        (MeasurableSet.univ_pi fun i : Fin 2 ↦ by fin_cases i <;> simp).nullMeasurableSet,
      show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_pi, Fin.prod_univ_two]
    simp
  have hu_ae : volume (room \ (c₁ ∪ c₂)) = volume (u₁ ∪ u₂) := by
    have hae : ∀ᵐ p ∂volume, (p ∈ room \ (c₁ ∪ c₂)) = (p ∈ u₁ ∪ u₂) := by
      rw [ae_iff]
      refine measure_mono_null ?_
        (measure_union_null
          (measure_union_null (hnull_coord0 ((a : ℝ) - b)) (hnull_coord1 ((a : ℝ) - b)))
          (measure_union_null (hnull_coord0 (b : ℝ)) (hnull_coord1 (b : ℝ))))
      intro p hp
      simp only [mem_ofPred_eq, mem_union] at hp ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨hne0, hne1⟩, ⟨hneb0, hneb1⟩⟩ := hnot
      apply hp
      simp only [room, c₁, c₂, u₁, u₂, planarRect_def, mem_sdiff, mem_union, mem_ofPred_eq, mem_Icc]
      apply propext
      constructor
      · rintro ⟨⟨⟨hx0, hxa⟩, ⟨hy0, hya⟩⟩, hnotc⟩
        push Not at hnotc
        obtain ⟨hnot1, hnot2⟩ := hnotc
        by_cases hxb : p 0 ≤ b
        · have hyb : (b : ℝ) < p 1 := hnot1 ⟨hx0, hxb⟩ hy0
          have hxab : p 0 < (a : ℝ) - b := by
            by_contra hge
            have := hnot2 ⟨by linarith, hxa⟩ (by linarith)
            linarith
          exact Or.inl ⟨⟨hx0, hxab.le⟩, ⟨hyb.le, hya⟩⟩
        · have hyab : p 1 < (a : ℝ) - b := by
            by_contra hge
            have := hnot2 ⟨by linarith, hxa⟩ (by linarith)
            linarith
          exact Or.inr ⟨⟨by linarith, hxa⟩, ⟨hy0, hyab.le⟩⟩
      · rintro (⟨⟨hx0, hxab⟩, ⟨hyb, hya⟩⟩ | ⟨⟨hxb, hxa⟩, ⟨hy0, hyab⟩⟩)
        · refine ⟨⟨⟨hx0, by linarith⟩, ⟨by linarith, hya⟩⟩, ?_⟩
          rintro (⟨_, ⟨_, hy_le⟩⟩ | ⟨⟨hx_ge, _⟩, _⟩)
          · exact hneb1 (by linarith)
          · exact hne0 (by linarith)
        · refine ⟨⟨⟨by linarith, hxa⟩, ⟨hy0, by linarith⟩⟩, ?_⟩
          rintro (⟨⟨_, hx_le⟩, _⟩ | ⟨_, ⟨hy_ge, _⟩⟩)
          · exact hneb0 (by linarith)
          · exact hne1 (by linarith)
    exact measure_congr (hae.mono fun p hp ↦ Iff.of_eq hp)
  have hu_disj : Disjoint u₁ u₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    simp only [u₁, u₂, planarRect_def, mem_ofPred_eq, mem_Icc] at hp₁ hp₂
    linarith [hp₁.1.2, hp₂.1.1]
  have huncarp_area : volume.real (room \ (c₁ ∪ c₂)) = 2 * ((a : ℝ) - b) ^ 2 := by
    rw [measureReal_def, hu_ae, ← measureReal_def,
      measureReal_union hu_disj (planarRect_measurableSet b a 0 ((a : ℝ) - b))
        (volume_planarRect_ne_top 0 ((a : ℝ) - b) b a)
        (volume_planarRect_ne_top b a 0 ((a : ℝ) - b)),
      volume_real_planarRect (sub_nonneg.mpr hba_r.le) hba_r.le,
      volume_real_planarRect hba_r.le (sub_nonneg.mpr hba_r.le)]
    ring
  have hinter_area : volume.real (c₁ ∩ c₂) = (2 * (b : ℝ) - a) ^ 2 := by
    rw [hinter, volume_real_planarRect (by linarith) (by linarith)]
    ring
  rw [hinter_area, huncarp_area] at hcarpets
  refine ⟨2 * b - a, a - b, by omega, by omega, by omega, by omega, ?_⟩
  have hcast1 : ((2 * b - a : ℕ) : ℝ) = 2 * (b : ℝ) - a := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hcast2 : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := Nat.cast_sub hba.le
  have hreal_eq : (((2 * b - a) ^ 2 : ℕ) : ℝ) = ((2 * (a - b) ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [hcast1, hcast2]
    exact hcarpets
  exact_mod_cast hreal_eq

/-- Corollary of Tennenbaum's geometric descent: there do not exist positive integers `a, b` with
`a² = 2 b²`. -/
theorem no_sq_eq_two_mul_sq : ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ^ 2 = 2 * b ^ 2 := by
  rintro ⟨a, b, ha, hb, heq⟩
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    obtain ⟨a', b', ha', hb', hlt, _, heq'⟩ := tennenbaum_two_squares_descent hb heq
    exact ih a' hlt b' ha' hb' heq'

/-- **Irrationality of `√2`** (Subsection 2.4, `\label{Tennenbaum}`): derived directly from
Tennenbaum's geometric square descent (`no_sq_eq_two_mul_sq`). -/
theorem irrational_sqrt_two_tennenbaum : Irrational (Real.sqrt 2) := by
  rw [irrational_iff_ne_rational]
  rintro a b hb hsq
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hsq
  have hsq2 : ((a : ℝ) / (b : ℝ)) ^ 2 = 2 := by
    rw [← hsq, Real.sq_sqrt (by norm_num)]
  have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hreal_eq : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by
    field_simp [hb_ne] at hsq2
    linarith
  have hint_eq : a ^ 2 = 2 * b ^ 2 := by exact_mod_cast hreal_eq
  have hnat_eq : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs]
    exact hint_eq
  exact no_sq_eq_two_mul_sq
    ⟨a.natAbs, b.natAbs, Int.natAbs_pos.mpr ha0, Int.natAbs_pos.mpr hb, hnat_eq⟩

/-- Non-vacuous witness instantiating `carpets_theorem_two` and `carpets_theorem` on a `2 × 1`
planar room `R = [0, 2] × [0, 1]` covered by two `1 × 1` square carpets `C₁ = [0, 1] × [0, 1]`
and `C₂ = [1/2, 3/2] × [0, 1]`, yielding strictly positive overlap and uncarpeted area `1 / 2`. -/
theorem carpets_theorem_two_witness :
    let R : Set (EuclideanSpace ℝ (Fin 2)) := planarRect 0 2 0 1
    let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := planarRect 0 1 0 1
    let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := planarRect (1 / 2) (3 / 2) 0 1
    volume.real (C₁ ∩ C₂) = volume.real (R \ (C₁ ∪ C₂)) ∧
      volume.real (C₁ ∩ C₂) = 1 / 2 := by
  intro R C₁ C₂
  have hC₁R : C₁ ⊆ R := fun p hp ↦ by
    simp only [C₁, R, planarRect_def, mem_ofPred_eq, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  have hC₂R : C₂ ⊆ R := fun p hp ↦ by
    simp only [C₂, R, planarRect_def, mem_ofPred_eq, mem_Icc] at hp ⊢
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have harea : volume.real C₁ + volume.real C₂ = volume.real R := by
    simp only [C₁, C₂, R]
    rw [volume_real_planarRect (by norm_num) (by norm_num),
      volume_real_planarRect (by norm_num) (by norm_num),
      volume_real_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hcarpets := carpets_theorem_two volume (planarRect_measurableSet 0 2 0 1)
    (volume_planarRect_ne_top 0 2 0 1) (planarRect_measurableSet 0 1 0 1)
    (planarRect_measurableSet (1 / 2) (3 / 2) 0 1) hC₁R hC₂R harea
  have hinter : C₁ ∩ C₂ = planarRect (1 / 2) 1 0 1 := by
    ext p
    simp only [C₁, C₂, planarRect_def, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hp0_le⟩, hp1⟩, ⟨⟨hp0_ge, _⟩, _⟩⟩
      exact ⟨⟨hp0_ge, hp0_le⟩, hp1⟩
    · rintro ⟨⟨hp0_ge, hp0_le⟩, hp1⟩
      exact ⟨⟨⟨by linarith, hp0_le⟩, hp1⟩, ⟨⟨hp0_ge, by linarith⟩, hp1⟩⟩
  have hinter_val : volume.real (C₁ ∩ C₂) = 1 / 2 := by
    rw [hinter, volume_real_planarRect (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hcarpets, hinter_val⟩

end Tennenbaum

end Papers.arxiv_2508_08267
