module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2507_22682.ConvexGeometryBasic

import Mathlib.Tactic.FinCases

/-!
# Worked Lattice and Convex Geometry Examples (Figures 2 and 3)

Formalization of Figures 2 and 3 from `arXiv:2507.22682v3`:

1. **Figure 2**: Parametric convex geometries `fig2Closure k` on `Fin (k + 2)` (`2 ≤ k`) with
   convex dimension `k` and a maximal sublattice whose complement has unique minimum `(1)` and
   `k` maximal elements (noting the caption's `n` vs `k = n - 2` indexing between base-set size
   and number of chains/maxima).
2. **Figure 3**: 14-element lattice `Fig3` that is neither `SD_∨` nor `SD_∧`, admitting a maximal
   sublattice complement `{w, x, y, z}` with 2 minimal and 2 maximal elements.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

open ClosureOperator

/-! ### 1. Figure 2: Convex Geometries with `k` Maximal Elements in `complSet M` -/

section Figure2

/-- Generating linear orders `fig2Chain k i` on `Fin (k + 2)` for Figure 2 (`2 ≤ k`).
Chain `0` is standard `0 < 1 < ... < k + 1`; chain `i` (`i.val ≠ 0`) swaps `0` and `i.val + 2`. -/
@[instance_reducible]
def fig2Chain (k : ℕ) (i : Fin k) : LinearOrder (Fin (k + 2)) :=
  if _ : i.val = 0 then (inferInstance : LinearOrder (Fin (k + 2)))
  else LinearOrder.lift'
    (Equiv.swap (0 : Fin (k + 2)) ⟨i.val + 2, by omega⟩) (Equiv.injective _)

/-- Definitional equality for `fig2Chain`. -/
theorem fig2Chain_def (k : ℕ) (i : Fin k) :
    fig2Chain k i =
      if _ : i.val = 0 then (inferInstance : LinearOrder (Fin (k + 2)))
      else LinearOrder.lift'
        (Equiv.swap (0 : Fin (k + 2)) ⟨i.val + 2, by omega⟩) (Equiv.injective _) := by rfl

theorem fig2Chain_le_iff_of_val_eq_zero {k : ℕ} {i : Fin k} (hi : i.val = 0)
    (a b : Fin (k + 2)) :
    @LE.le (Fin (k + 2)) (fig2Chain k i).toLE a b ↔ a ≤ b := by
  rw [fig2Chain_def, dite_eq_left_of_eq_true (eq_true hi)]

theorem fig2Chain_le_iff_of_val_ne_zero {k : ℕ} {i : Fin k} (hi : i.val ≠ 0)
    (a b : Fin (k + 2)) :
    @LE.le (Fin (k + 2)) (fig2Chain k i).toLE a b ↔
      Equiv.swap (0 : Fin (k + 2)) ⟨i.val + 2, by omega⟩ a ≤
        Equiv.swap (0 : Fin (k + 2)) ⟨i.val + 2, by omega⟩ b := by
  rw [fig2Chain_def, dite_eq_right_of_eq_false (eq_false hi)]; rfl

private lemma fin_one_val {k : ℕ} : (1 : Fin (k + 2)).val = 1 :=
  show 1 % (k + 2) = 1 from Nat.mod_eq_of_lt (by omega)
private lemma fin_two_val {k : ℕ} (hk : 1 ≤ k) : (2 : Fin (k + 2)).val = 2 :=
  show 2 % (k + 2) = 2 from Nat.mod_eq_of_lt (by omega)
private lemma fin_one_ne_zero {k : ℕ} : (1 : Fin (k + 2)) ≠ 0 :=
  Fin.ne_of_val_ne (by rw [fin_one_val, Fin.val_zero]; omega)
private lemma fin_two_ne_zero {k : ℕ} (hk : 1 ≤ k) : (2 : Fin (k + 2)) ≠ 0 :=
  Fin.ne_of_val_ne (by rw [fin_two_val hk, Fin.val_zero]; omega)
private lemma fin_two_ne_one {k : ℕ} (hk : 1 ≤ k) : (2 : Fin (k + 2)) ≠ 1 :=
  Fin.ne_of_val_ne (by rw [fin_two_val hk, fin_one_val]; omega)

private def fig2Key (k : ℕ) (i : Fin k) : Fin (k + 2) :=
  if i.val = 0 then 0 else ⟨i.val + 2, by omega⟩

private lemma fig2Key_of_ne_zero {k : ℕ} {i : Fin k} (hi : i.val ≠ 0) :
    (fig2Key k i).val = i.val + 2 := by simp [fig2Key, hi]

private lemma fig2Key_ne_one {k : ℕ} (i : Fin k) : fig2Key k i ≠ 1 := by
  by_cases hi : i.val = 0
  · simp [fig2Key, hi, fin_one_ne_zero.symm]
  · intro h; have hv := congrArg Fin.val h
    rw [fig2Key_of_ne_zero hi, fin_one_val] at hv; omega

private lemma fig2Key_ne_two {k : ℕ} (i : Fin k) : fig2Key k i ≠ 2 := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  by_cases hi : i.val = 0
  · simp [fig2Key, hi, (fin_two_ne_zero hk1).symm]
  · intro h; have hv := congrArg Fin.val h
    rw [fig2Key_of_ne_zero hi, fin_two_val hk1] at hv; omega

private lemma fig2Key_inj {k : ℕ} : Function.Injective (fig2Key k) := fun i j hij ↦ by
  dsimp [fig2Key] at hij; split_ifs at hij with hi hj
  · exact Fin.ext (hi.trans hj.symm)
  · have hv := congrArg Fin.val hij; simp only [Fin.val_zero] at hv; omega
  · have hv := congrArg Fin.val hij; simp only [Fin.val_zero] at hv; omega
  · exact Fin.ext (by have hv : i.val + 2 = j.val + 2 := congrArg Fin.val hij; omega)

private lemma fig2Chain_le_iff {k : ℕ} (i : Fin k) (a b : Fin (k + 2)) :
    @LE.le (Fin (k + 2)) (fig2Chain k i).toLE a b ↔
      Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) a ≤
        Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) b := by
  by_cases hi : i.val = 0
  · rw [fig2Chain_le_iff_of_val_eq_zero hi]; simp [fig2Key, hi]
  · rw [fig2Chain_le_iff_of_val_ne_zero hi]; simp [fig2Key, hi]

/-- The convex geometry closure operator of Figure 2 on `Fin (k + 2)`. -/
def fig2Closure (k : ℕ) : ClosureOperator (Set (Fin (k + 2))) :=
  (Set.isClosureSpace_closureJoinFam fun i : Fin k ↦
    (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (fig2Chain k i)).1).closureOperator

/-- Definitional equality for `fig2Closure`. -/
theorem fig2Closure_def (k : ℕ) :
    fig2Closure k = (Set.isClosureSpace_closureJoinFam fun i : Fin k ↦
      (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily
        (fig2Chain k i)).1).closureOperator := by rfl

/-- Intersection representation of `fig2Closure k`. -/
theorem fig2Closure_eq_iInter (k : ℕ) (Y : Set (Fin (k + 2))) :
    fig2Closure k Y = ⋂ i : Fin k,
      {x : Fin (k + 2) | ∃ y ∈ Y, @LE.le (Fin (k + 2)) (fig2Chain k i).toLE x y} := by
  rw [fig2Closure_def, Set.IsClosureSpace.coe_closureOperator, Set.convexityHull_closureJoinFam]
  · exact Set.iInter_congr fun i ↦ Set.convexityHull_linearOrderLowerSetFamily (fig2Chain k i) Y
  · exact fun i ↦ (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (fig2Chain k i)).1

/-- For `2 ≤ k`, `fig2Closure k` is a convex geometry. -/
theorem isConvexGeometry_fig2Closure {k : ℕ} (hk : 2 ≤ k) :
    (fig2Closure k).IsConvexGeometry := by
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [ClosureOperator.isConvexGeometry_iff_isConvexGeometryFamily, fig2Closure_def,
    ClosureOperator.closedSetFamily_closureOperator]
  exact Set.IsConvexGeometryFamily.closureJoinFam fun i ↦
    (Set.isMonotoneConvexGeometry_linearOrderLowerSetFamily (fig2Chain k i)).1

/-- Complement set `{(1), C_0(1), ..., C_{k-1}(1)}` of the Figure 2 maximal sublattice. -/
def fig2ComplSet (k : ℕ) : Set (fig2Closure k).Closeds :=
  {ptClosed (fig2Closure k) 1} ∪ Set.range
    (fun i : Fin k ↦ cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) i 1)

/-- Definitional equality for `fig2ComplSet`. -/
theorem fig2ComplSet_def (k : ℕ) :
    fig2ComplSet k = {ptClosed (fig2Closure k) 1} ∪ Set.range
      (fun i : Fin k ↦
        cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) i 1) := by rfl

theorem mem_fig2ComplSet_iff {k : ℕ} (A : (fig2Closure k).Closeds) :
    A ∈ fig2ComplSet k ↔ A = ptClosed (fig2Closure k) 1 ∨ ∃ i : Fin k,
      A = cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) i 1 := by
  simp only [fig2ComplSet_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, eq_comm]

theorem fig2ComplSet_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    fig2ComplSet k = {ptClosed (fig2Closure k) 1} ∪ {A |
      A = cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) ⟨0, by omega⟩ 1 ∨
      ∃ i : Fin k, i ≠ ⟨0, by omega⟩ ∧
        A = cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) i 1} := by
  ext A
  simp only [mem_fig2ComplSet_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · by_cases h0 : i = ⟨0, by omega⟩
    · exact Or.inl (h0 ▸ hi)
    · exact Or.inr ⟨i, h0, hi⟩
  · rintro (h0 | ⟨i, _, hi⟩)
    · exact ⟨⟨0, by omega⟩, h0⟩
    · exact ⟨i, hi⟩

private lemma mem_coe_cgChainPt_fig2_one_iff {k : ℕ} (i : Fin k) (z : Fin (k + 2)) :
    z ∈ ((cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) i 1 :
      (fig2Closure k).Closeds) : Set (Fin (k + 2))) ↔ z = 1 ∨ z = fig2Key k i := by
  rw [mem_cgChainPt_iff, fig2Chain_le_iff]
  let σ := Equiv.swap (0 : Fin (k + 2)) (fig2Key k i)
  have h1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne fin_one_ne_zero (fig2Key_ne_one i).symm
  rw [show Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) 1 = 1 from h1]
  change (σ z).val ≤ (1 : Fin (k + 2)).val ↔ z = 1 ∨ z = fig2Key k i
  rw [fin_one_val]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases (show (σ z).val = 0 ∨ (σ z).val = 1 by omega) with h0 | h1'
    · exact Or.inr (σ.injective ((Fin.ext h0).trans (Equiv.swap_apply_right _ _).symm))
    · exact Or.inl (σ.injective ((Fin.ext (h1'.trans fin_one_val.symm)).trans h1.symm))
  · rintro (rfl | rfl)
    · rw [show σ 1 = 1 from h1, fin_one_val]
    · simp [σ]

private lemma coe_ptClosed_fig2_one {k : ℕ} (hk : 2 ≤ k) :
    ((ptClosed (fig2Closure k) 1 : (fig2Closure k).Closeds) : Set (Fin (k + 2))) = {1} := by
  ext z; rw [coe_ptClosed, fig2Closure_eq_iInter, Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h i ↦ ⟨1, rfl, h ▸ @le_refl _ (fig2Chain k i).toPreorder 1⟩⟩
  have hmem (i : Fin k) : z = 1 ∨ z = fig2Key k i := by
    obtain ⟨y, hy, hle⟩ := hz i; rw [Set.mem_singleton_iff] at hy
    exact (mem_coe_cgChainPt_fig2_one_iff i z).mp (by rw [mem_cgChainPt_iff]; exact hy ▸ hle)
  rcases hmem ⟨0, by omega⟩ with rfl | h0
  · rfl
  · rcases hmem ⟨1, by omega⟩ with rfl | h1
    · rfl
    · have hv := congrArg Fin.val (h0.symm.trans h1); simp [fig2Key] at hv

private lemma coe_ptClosed_fig2_key {k : ℕ} (i : Fin k) :
    ((ptClosed (fig2Closure k) (fig2Key k i) : (fig2Closure k).Closeds) :
      Set (Fin (k + 2))) = {fig2Key k i} := by
  ext z; rw [coe_ptClosed, fig2Closure_eq_iInter, Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h j ↦ ⟨fig2Key k i, rfl, h ▸ @le_refl _ (fig2Chain k j).toPreorder _⟩⟩
  obtain ⟨y, hy, hle⟩ := hz i; rw [Set.mem_singleton_iff] at hy
  rw [hy, fig2Chain_le_iff, Equiv.swap_apply_right] at hle
  exact (Equiv.swap 0 (fig2Key k i)).injective
    ((Fin.ext (Nat.eq_zero_of_le_zero hle)).trans (Equiv.swap_apply_right _ _).symm)

private lemma coe_ptClosed_fig2_two {k : ℕ} (hk : 2 ≤ k) :
    ((ptClosed (fig2Closure k) 2 : (fig2Closure k).Closeds) : Set (Fin (k + 2))) = {1, 2} := by
  ext z; rw [coe_ptClosed, fig2Closure_eq_iInter, Set.mem_iInter, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun hz ↦ ?_, fun hz i ↦ ⟨2, rfl, ?_⟩⟩
  · obtain ⟨y0, hy0, hzy0⟩ := hz ⟨0, by omega⟩; rw [Set.mem_singleton_iff] at hy0
    rw [hy0, fig2Chain_le_iff_of_val_eq_zero rfl] at hzy0
    obtain ⟨y1, hy1, hzy1⟩ := hz ⟨1, by omega⟩; rw [Set.mem_singleton_iff] at hy1
    rw [hy1, fig2Chain_le_iff] at hzy1
    have hsw2 : Equiv.swap (0 : Fin (k + 2)) (fig2Key k ⟨1, by omega⟩) 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (fin_two_ne_zero hk1) (fig2Key_ne_two ⟨1, by omega⟩).symm
    have hneq0 : z ≠ 0 := fun h0 ↦ by
      rw [h0, Equiv.swap_apply_left, hsw2] at hzy1
      have hle : (fig2Key k ⟨1, by omega⟩).val ≤ (2 : Fin (k + 2)).val := hzy1
      rw [fig2Key_of_ne_zero (show (⟨1, by omega⟩ : Fin k).val ≠ 0 from Nat.one_ne_zero),
        fin_two_val hk1] at hle
      change 1 + 2 ≤ 2 at hle; omega
    have hzle : z.val ≤ 2 := by
      change z.val ≤ (2 : Fin (k + 2)).val at hzy0; rwa [fin_two_val hk1] at hzy0
    have hzne : z.val ≠ 0 := fun h ↦ hneq0 (Fin.ext h)
    rcases (show z.val = 1 ∨ z.val = 2 by omega) with h1 | h2
    · exact Or.inl (Fin.ext (h1.trans fin_one_val.symm))
    · exact Or.inr (Fin.ext (h2.trans (fin_two_val hk1).symm))
  · rw [fig2Chain_le_iff]
    have hsw2 : Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (fin_two_ne_zero hk1) (fig2Key_ne_two i).symm
    have hsw1 : Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) 1 = 1 :=
      Equiv.swap_apply_of_ne_of_ne fin_one_ne_zero (fig2Key_ne_one i).symm
    rcases hz with rfl | rfl
    · rw [hsw1, hsw2]; change (1 : Fin (k + 2)).val ≤ (2 : Fin (k + 2)).val
      rw [fin_one_val, fin_two_val hk1]; omega
    · rw [hsw2]

private lemma two_not_mem_of_mem_fig2ComplSet {k : ℕ} (hk : 2 ≤ k)
    {X : (fig2Closure k).Closeds} (hX : X ∈ fig2ComplSet k) :
    (2 : Fin (k + 2)) ∉ (X : Set (Fin (k + 2))) := fun h2X ↦ by
  rcases (mem_fig2ComplSet_iff X).mp hX with rfl | ⟨i, rfl⟩
  · rw [coe_ptClosed_fig2_one hk, Set.mem_singleton_iff] at h2X
    exact fin_two_ne_one (by omega) h2X
  · rcases (mem_coe_cgChainPt_fig2_one_iff i 2).mp h2X with h21 | h2k
    · exact fin_two_ne_one (by omega) h21
    · exact (fig2Key_ne_two i).symm h2k

private lemma two_mem_of_not_mem_fig2ComplSet {k : ℕ} (hk : 2 ≤ k)
    {A : (fig2Closure k).Closeds} (h1 : (1 : Fin (k + 2)) ∈ (A : Set (Fin (k + 2))))
    (hA : A ∉ fig2ComplSet k) : (2 : Fin (k + 2)) ∈ (A : Set (Fin (k + 2))) := by
  by_contra h2
  have h2' : (2 : Fin (k + 2)) ∉ fig2Closure k (A : Set (Fin (k + 2))) := by rwa [A.2.closure_eq]
  rw [fig2Closure_eq_iInter, Set.mem_iInter, not_forall] at h2'
  obtain ⟨i, hi⟩ := h2'
  rw [Set.mem_ofPred_eq, not_exists] at hi
  have hsw2 : Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (fin_two_ne_zero (by omega)) (fig2Key_ne_two i).symm
  have hsub : (A : Set (Fin (k + 2))) ⊆ ((cgChainPt (fig2Closure k) (fig2Chain k)
      (fig2Closure_eq_iInter k) i 1 : (fig2Closure k).Closeds) : Set (Fin (k + 2))) := by
    intro y hy
    have hnot : ¬ @LE.le (Fin (k + 2)) (fig2Chain k i).toLE 2 y := fun hle ↦ hi y ⟨hy, hle⟩
    rw [fig2Chain_le_iff, hsw2] at hnot
    have hlt : (Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) y).val < 2 := by
      have : ¬ (2 : Fin (k + 2)).val ≤ (Equiv.swap 0 (fig2Key k i) y).val := hnot
      rw [fin_two_val (by omega)] at this; omega
    rw [mem_coe_cgChainPt_fig2_one_iff]
    rcases (show (Equiv.swap 0 (fig2Key k i) y).val = 0 ∨
        (Equiv.swap 0 (fig2Key k i) y).val = 1 by omega) with h0 | h1'
    · exact Or.inr ((Equiv.swap 0 (fig2Key k i)).injective
        ((Fin.ext h0).trans (Equiv.swap_apply_right _ _).symm))
    · have hsw1 : Equiv.swap (0 : Fin (k + 2)) (fig2Key k i) 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne fin_one_ne_zero (fig2Key_ne_one i).symm
      exact Or.inl ((Equiv.swap 0 (fig2Key k i)).injective
        ((Fin.ext (h1'.trans fin_one_val.symm)).trans hsw1.symm))
  by_cases hki : fig2Key k i ∈ (A : Set (Fin (k + 2)))
  · refine hA ((mem_fig2ComplSet_iff A).mpr (Or.inr ⟨i, Subtype.ext (Set.Subset.antisymm hsub
      fun y hy ↦ ?_)⟩))
    rcases (mem_coe_cgChainPt_fig2_one_iff i y).mp hy with rfl | rfl <;> assumption
  · refine hA ((mem_fig2ComplSet_iff A).mpr (Or.inl (Subtype.ext ?_)))
    rw [coe_ptClosed_fig2_one hk]
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr h1)
    exact ((mem_coe_cgChainPt_fig2_one_iff i y).mp (hsub hy)).resolve_right
      fun hk_eq ↦ hki (hk_eq ▸ hy)

private theorem isSublattice_compl_fig2ComplSet (k : ℕ) : IsSublattice (fig2ComplSet k)ᶜ := by
  by_cases hk : 2 ≤ k
  · refine ⟨fun A hA B hB hAB ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
    · rcases (mem_fig2ComplSet_iff (A ⊔ B)).mp hAB with hpt | ⟨i, hCi⟩
      · have hbot (X : (fig2Closure k).Closeds) (hX : X ≤ A ⊔ B) (hXn : X ∉ fig2ComplSet k) :
            X = ⊥ := Subtype.ext <| by
          have h1n : (1 : Fin (k + 2)) ∉ (X : Set (Fin (k + 2))) := fun h1X ↦
            hXn ((mem_fig2ComplSet_iff X).mpr (Or.inl (Subtype.ext (by
              rw [coe_ptClosed_fig2_one hk]
              refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.singleton_subset_iff.mpr h1X)
              have hz' := (hpt ▸ hX) hz; rwa [coe_ptClosed_fig2_one hk] at hz'))))
          rw [coe_bot_closeds, Set.bot_eq_empty, (isConvexGeometry_fig2Closure hk).closure_empty]
          ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
          have hz' := (hpt ▸ hX) hz; rw [coe_ptClosed_fig2_one hk, Set.mem_singleton_iff] at hz'
          exact h1n (hz' ▸ hz)
        rw [hbot A le_sup_left hA, bot_sup_eq] at hAB; exact hB hAB
      · have hle_k (X : (fig2Closure k).Closeds) (hX : X ≤ A ⊔ B) (hXn : X ∉ fig2ComplSet k) :
            X ≤ ptClosed (fig2Closure k) (fig2Key k i) := fun z hz ↦ by
          rcases (mem_coe_cgChainPt_fig2_one_iff i z).mp ((hCi ▸ hX) hz) with rfl | rfl
          · exfalso; refine hXn ((mem_fig2ComplSet_iff X).mpr (Or.inl (Subtype.ext ?_)))
            rw [coe_ptClosed_fig2_one hk]
            refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr hz)
            rcases (mem_coe_cgChainPt_fig2_one_iff i w).mp ((hCi ▸ hX) hw) with rfl | rfl
            · rfl
            · exfalso; refine hXn ((mem_fig2ComplSet_iff X).mpr (Or.inr ⟨i, Subtype.ext ?_⟩))
              refine Set.Subset.antisymm (fun u hu ↦ (hCi ▸ hX) hu) fun u hu ↦ ?_
              rcases (mem_coe_cgChainPt_fig2_one_iff i u).mp hu with rfl | rfl <;> assumption
          · rw [coe_ptClosed_fig2_key i]; rfl
        have h1m : (1 : Fin (k + 2)) ∈ (ptClosed (fig2Closure k) (fig2Key k i) : Set _) :=
          (sup_le (hle_k A le_sup_left hA) (hle_k B le_sup_right hB))
            (hCi ▸ (ptClosed_le_iff _ 1 _).mp (ptClosed_le_cgChainPt _ _ _ i 1))
        rw [coe_ptClosed_fig2_key i, Set.mem_singleton_iff] at h1m
        exact (fig2Key_ne_one i).symm h1m
    · have h1m : ∀ X ∈ fig2ComplSet k, (1 : Fin (k + 2)) ∈ (X : Set (Fin (k + 2))) := by
        rintro X hX; rcases (mem_fig2ComplSet_iff X).mp hX with rfl | ⟨i, rfl⟩
        · exact (ptClosed_le_iff _ 1 _).mp le_rfl
        · exact (ptClosed_le_iff _ 1 _).mp (ptClosed_le_cgChainPt _ _ _ i 1)
      have h1AB : (1 : Fin (k + 2)) ∈ ((A ⊓ B : (fig2Closure k).Closeds) : Set (Fin (k + 2))) :=
        h1m _ hAB
      exact two_not_mem_of_mem_fig2ComplSet hk hAB
        ⟨two_mem_of_not_mem_fig2ComplSet hk h1AB.1 hA,
         two_mem_of_not_mem_fig2ComplSet hk h1AB.2 hB⟩
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have huniv : ∀ X : (fig2Closure 0).Closeds, X = ⊤ := fun X ↦ Subtype.ext <| by
        rw [← X.2.closure_eq, fig2Closure_eq_iInter, coe_top_closeds, Set.top_eq_univ]
        ext z; simp
      have hc : (fig2ComplSet 0)ᶜ = ∅ := by
        ext X; simp only [Set.mem_compl_iff, mem_fig2ComplSet_iff, IsEmpty.exists_iff, or_false,
          Set.mem_empty_iff_false, iff_false, not_not]; exact (huniv X).trans (huniv _).symm
      rw [hc]; exact ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
    · have htot : ∀ A B : (fig2Closure 1).Closeds, A ≤ B ∨ B ≤ A := fun A B ↦ by
        have hch (X : (fig2Closure 1).Closeds) : X ∈ Set.range
            (cgChain (fig2Closure 1) (fig2Chain 1) (fig2Closure_eq_iInter 1) 0) :=
          ⟨X, le_antisymm
            ((le_iInf fun i ↦ Fin.eq_zero i ▸ le_rfl).trans_eq
              (eq_iInf_cgChain _ (fig2Chain 1) (fig2Closure_eq_iInter 1) X).symm)
            (le_cgChain _ _ _ 0 X)⟩
        exact (isChain_range_cgChain _ _ _ 0).total (hch A) (hch B)
      refine ⟨fun A hA B hB hAB ↦ (htot A B).elim
          (fun h ↦ hB (sup_eq_right.mpr h ▸ hAB)) (fun h ↦ hA (sup_eq_left.mpr h ▸ hAB)),
        fun A hA B hB hAB ↦ (htot A B).elim
          (fun h ↦ hA (inf_eq_left.mpr h ▸ hAB)) (fun h ↦ hB (inf_eq_right.mpr h ▸ hAB))⟩

/-- The maximal sublattice of Figure 2 (`(fig2ComplSet k)ᶜ`) in `(fig2Closure k).Closeds`. -/
def fig2MaxSublattice (k : ℕ) : Sublattice (fig2Closure k).Closeds :=
  Sublattice.ofIsSublattice (fig2ComplSet k)ᶜ (isSublattice_compl_fig2ComplSet k)

@[simp] theorem complSet_fig2MaxSublattice (k : ℕ) :
    complSet (fig2MaxSublattice k) = fig2ComplSet k := by
  rw [complSet_def]; exact compl_compl _

/-- For `2 ≤ k`, `fig2MaxSublattice k` is a maximal sublattice of `(fig2Closure k).Closeds`. -/
theorem isMaximalSublattice_fig2MaxSublattice {k : ℕ} (hk : 2 ≤ k) :
    IsMaximalSublattice (fig2MaxSublattice k) := by
  let c := fig2Closure k
  let C := cgChainPt c (fig2Chain k) (fig2Closure_eq_iInter k)
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ ?_, fun T hMT ↦ Sublattice.coe_eq_univ.mp <|
      Set.eq_univ_iff_forall.mpr fun A ↦ ?_⟩
  · exact (htop ▸ Sublattice.mem_top _ : ptClosed c 1 ∈ fig2MaxSublattice k)
      ((mem_fig2ComplSet_iff _).mpr (Or.inl rfl))
  · obtain ⟨w, hwT, hwM⟩ := Set.not_subset.mp hMT.not_ge
    have hwC : w ∈ fig2ComplSet k := not_not.mp hwM
    have hpt2_mem : ptClosed c 2 ∈ fig2MaxSublattice k := fun h ↦
      two_not_mem_of_mem_fig2ComplSet hk h ((ptClosed_le_iff c 2 _).mp le_rfl)
    have hpt1_eq : ptClosed c 2 ⊓ w = ptClosed c 1 := by
      apply Subtype.ext; rw [coe_inf_closeds, coe_ptClosed_fig2_two hk, coe_ptClosed_fig2_one hk]
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz, hzw⟩ ↦ hz.resolve_right fun h2 ↦
          two_not_mem_of_mem_fig2ComplSet hk hwC (h2 ▸ hzw),
        fun hz ↦ ⟨Or.inl hz, hz ▸ ?_⟩⟩
      rcases (mem_fig2ComplSet_iff w).mp hwC with rfl | ⟨i, rfl⟩
      · exact (ptClosed_le_iff c 1 _).mp le_rfl
      · exact (ptClosed_le_iff c 1 _).mp (ptClosed_le_cgChainPt _ _ _ i 1)
    have hpt1_T : ptClosed c 1 ∈ T := hpt1_eq ▸ T.inf_mem (hMT.le hpt2_mem) hwT
    have hC_T : ∀ i : Fin k, C i 1 ∈ T := fun i ↦ by
      have hptk_mem : ptClosed c (fig2Key k i) ∈ fig2MaxSublattice k := fun h ↦ by
        have h1 : (1 : Fin (k + 2)) ∈ (ptClosed c (fig2Key k i) : Set (Fin (k + 2))) := by
          rcases (mem_fig2ComplSet_iff _).mp h with heq | ⟨j, heq⟩
          · rw [heq]; exact (ptClosed_le_iff c 1 _).mp le_rfl
          · rw [heq]; exact (ptClosed_le_iff c 1 _).mp (ptClosed_le_cgChainPt _ _ _ j 1)
        rw [coe_ptClosed_fig2_key i, Set.mem_singleton_iff] at h1
        exact (fig2Key_ne_one i).symm h1
      have hsup_eq : ptClosed c 1 ⊔ ptClosed c (fig2Key k i) = C i 1 := by
        refine le_antisymm (sup_le (ptClosed_le_cgChainPt _ _ _ i 1) ?_) ?_
        · intro z hz; rw [coe_ptClosed_fig2_key i, Set.mem_singleton_iff] at hz
          rw [hz, mem_coe_cgChainPt_fig2_one_iff]; exact Or.inr rfl
        · intro z hz
          rcases (mem_coe_cgChainPt_fig2_one_iff i z).mp hz with rfl | rfl
          · exact (le_sup_left : ptClosed c 1 ≤ _) ((ptClosed_le_iff c 1 _).mp le_rfl)
          · exact (le_sup_right : ptClosed c (fig2Key k i) ≤ _)
              ((ptClosed_le_iff c (fig2Key k i) _).mp le_rfl)
      exact hsup_eq ▸ T.sup_mem hpt1_T (hMT.le hptk_mem)
    by_cases hAM : A ∈ fig2MaxSublattice k
    · exact hMT.le hAM
    · rcases (mem_fig2ComplSet_iff A).mp (not_not.mp hAM) with rfl | ⟨i, rfl⟩
      · exact hpt1_T
      · exact hC_T i

/-- `ptClosed (fig2Closure k) 1` is the unique minimum of `complSet (fig2MaxSublattice k)`. -/
theorem isLeast_complSet_fig2MaxSublattice (k : ℕ) :
    IsLeast (complSet (fig2MaxSublattice k)) (ptClosed (fig2Closure k) 1) := by
  rw [complSet_fig2MaxSublattice]
  refine ⟨(mem_fig2ComplSet_iff _).mpr (Or.inl rfl), fun A hA ↦ ?_⟩
  rcases (mem_fig2ComplSet_iff A).mp hA with rfl | ⟨i, rfl⟩
  · exact le_rfl
  · exact ptClosed_le_cgChainPt _ _ _ i 1

/-- For `2 ≤ k`, `complSet (fig2MaxSublattice k)` has exact cardinality `k` maximal elements. -/
theorem card_maximals_complSet_fig2MaxSublattice {k : ℕ} (hk : 2 ≤ k) :
    Nat.card {m : (fig2Closure k).Closeds // Maximal (· ∈ complSet (fig2MaxSublattice k)) m} =
      k := by
  let c := fig2Closure k
  let C := cgChainPt c (fig2Chain k) (fig2Closure_eq_iInter k)
  have hnot_le : ∀ {i j : Fin k}, i ≠ j → ¬ C i 1 ≤ C j 1 := fun {i j} hij hle ↦ by
    rcases (mem_coe_cgChainPt_fig2_one_iff j _).mp
        (hle ((mem_coe_cgChainPt_fig2_one_iff i _).mpr (Or.inr rfl))) with h1 | hkj
    · exact fig2Key_ne_one i h1
    · exact hij (fig2Key_inj hkj)
  have hpt_lt : ∀ i : Fin k, ptClosed c 1 < C i 1 := fun i ↦
    lt_of_le_of_ne (ptClosed_le_cgChainPt _ _ _ i 1) fun heq ↦ by
      have hm := (mem_coe_cgChainPt_fig2_one_iff i (fig2Key k i)).mpr (Or.inr rfl)
      have hm' : fig2Key k i ∈ (ptClosed c 1 : Set (Fin (k + 2))) := heq ▸ hm
      rw [coe_ptClosed_fig2_one hk, Set.mem_singleton_iff] at hm'
      exact fig2Key_ne_one i hm'
  let f : Fin k → {m : c.Closeds // Maximal (· ∈ complSet (fig2MaxSublattice k)) m} :=
    fun i ↦ ⟨C i 1, by
      simp only [complSet_fig2MaxSublattice, Maximal]
      refine ⟨(mem_fig2ComplSet_iff _).mpr (Or.inr ⟨i, rfl⟩), fun B hB hCB ↦ ?_⟩
      rcases (mem_fig2ComplSet_iff B).mp hB with rfl | ⟨j, rfl⟩
      · exact False.elim ((hpt_lt i).not_ge hCB)
      · by_cases hij : i = j
        · exact hij ▸ le_rfl
        · exact False.elim (hnot_le hij hCB)⟩
  have hbij : Function.Bijective f :=
    ⟨fun i j hij ↦ by_contra fun hne ↦ hnot_le hne (congrArg Subtype.val hij).le,
     fun ⟨m, hm⟩ ↦ by
       have hm' : m ∈ fig2ComplSet k := by simpa [complSet_fig2MaxSublattice] using hm.1
       rcases (mem_fig2ComplSet_iff m).mp hm' with rfl | ⟨i, rfl⟩
       · refine False.elim ((hpt_lt ⟨0, by omega⟩).not_ge (hm.2 ?_ (hpt_lt ⟨0, by omega⟩).le))
         dsimp only; rw [complSet_fig2MaxSublattice, mem_fig2ComplSet_iff]
         exact Or.inr ⟨⟨0, by omega⟩, rfl⟩
       · exact ⟨i, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- For `2 ≤ k`, `fig2Closure k` has convex dimension `k`. -/
theorem convexDim_fig2Closure {k : ℕ} (hk : 2 ≤ k) : (fig2Closure k).convexDim = k := by
  have hc := isConvexGeometry_fig2Closure hk
  refine le_antisymm ?_ ?_
  · rw [hc.convexDim_le_iff, hasConvexDimAtMost_iff_exists_linearOrder]
    exact ⟨fig2Chain k, fig2Closure_eq_iInter k⟩
  · have hlt : ptClosed (fig2Closure k) 1 <
        cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) ⟨0, by omega⟩ 1 := by
      refine lt_of_le_of_ne
        (ptClosed_le_cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k)
          ⟨0, by omega⟩ 1) fun heq ↦ ?_
      have h0 : (0 : Fin (k + 2)) ∈ (ptClosed (fig2Closure k) 1 : Set (Fin (k + 2))) := by
        rw [heq, mem_coe_cgChainPt_fig2_one_iff]; exact Or.inr rfl
      rw [coe_ptClosed_fig2_one hk, Set.mem_singleton_iff] at h0
      exact fin_one_ne_zero h0.symm
    have hcard : 1 < (complSet (fig2MaxSublattice k)).ncard :=
      Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
        ⟨⟨ptClosed (fig2Closure k) 1, by
            rw [complSet_fig2MaxSublattice, mem_fig2ComplSet_iff]; exact Or.inl rfl,
          cgChainPt (fig2Closure k) (fig2Chain k) (fig2Closure_eq_iInter k) ⟨0, by omega⟩ 1, by
            rw [complSet_fig2MaxSublattice, mem_fig2ComplSet_iff]
            exact Or.inr ⟨⟨0, by omega⟩, rfl⟩, hlt.ne⟩, Set.toFinite _⟩
    calc k = Nat.card {m : (fig2Closure k).Closeds //
          Maximal (· ∈ complSet (fig2MaxSublattice k)) m} :=
        (card_maximals_complSet_fig2MaxSublattice hk).symm
      _ ≤ (fig2Closure k).convexDim := card_maximals_complSet_le_convexDim_of_isMaximalSublattice
        hc (isMaximalSublattice_fig2MaxSublattice hk) hcard

end Figure2

/-! ### 2. Figure 3: 14-Element Non-`SD_∨`, Non-`SD_∧` Lattice -/

section Figure3

/-- Carrier of the 14-element lattice of Figure 3 (`Fin 14`). -/
structure Fig3 : Type where
  /-- Underlying index in `Fin 14`. -/
  val : Fin 14
  deriving DecidableEq, Repr

instance instFintypeFig3 : Fintype Fig3 :=
  Fintype.ofEquiv (Fin 14) ⟨Fig3.mk, Fig3.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Bottom element `0` of `Fig3`. -/
def fig3Zero : Fig3 := ⟨0⟩
/-- Atom `a` of `Fig3`. -/
def fig3A : Fig3 := ⟨1⟩
/-- Atom `b` of `Fig3`. -/
def fig3B : Fig3 := ⟨2⟩
/-- Element `p` of `Fig3`. -/
def fig3P : Fig3 := ⟨3⟩
/-- Element `u` of `Fig3`. -/
def fig3U : Fig3 := ⟨4⟩
/-- Element `z` of `Fig3` (complement minimal element). -/
def fig3Z : Fig3 := ⟨5⟩
/-- Element `x` of `Fig3` (complement minimal element). -/
def fig3X : Fig3 := ⟨6⟩
/-- Element `w` of `Fig3` (complement maximal element). -/
def fig3W : Fig3 := ⟨7⟩
/-- Element `y` of `Fig3` (complement maximal element). -/
def fig3Y : Fig3 := ⟨8⟩
/-- Element `v` of `Fig3`. -/
def fig3V : Fig3 := ⟨9⟩
/-- Element `s` of `Fig3`. -/
def fig3S : Fig3 := ⟨10⟩
/-- Coatom `q` of `Fig3`. -/
def fig3Q : Fig3 := ⟨11⟩
/-- Coatom `r` of `Fig3`. -/
def fig3R : Fig3 := ⟨12⟩
/-- Top element `1` of `Fig3`. -/
def fig3Top : Fig3 := ⟨13⟩

private def fig3DownMaskNat (i : ℕ) : ℕ :=
  match i with
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 11 | 4 => 23 | 5 => 37 | 6 => 67
  | 7 => 203 | 8 => 375 | 9 => 579 | 10 => 1061 | 11 => 2763 | 12 => 6007 | _ => 16383

/-- 14-bit downset bitmask `fig3DownMask x` encoding `{k < 14 | k ≤ x}` for `Fig3`. -/
def fig3DownMask (x : Fig3) : ℕ := fig3DownMaskNat x.val.1

private def fig3SupRow (i : ℕ) : ℕ :=
  match i with
  | 0 => 62129658859368976 | 1 => 62131857885770769 | 2 => 62165051034096194
  | 3 => 62414591310511411 | 4 => 62167250060497988 | 5 => 62165051034359173
  | 6 => 62131857886050406 | 7 => 62414591310527863 | 8 => 62167250060761224
  | 9 => 62131876194466969 | 10 => 62165068286843594 | 11 => 62414592451395003
  | 12 => 62167267312196812 | _ => 62449914832870877

private def fig3InfRow (i : ℕ) : ℕ :=
  match i with
  | 0 => 0 | 1 => 4802740089851920 | 2 => 9572356823581184 | 3 => 13845124253560848
  | 4 => 19160175812547088 | 5 => 23930892058755584 | 6 => 28816440538763280
  | 7 => 33337632620621840 | 8 => 38392095900439056 | 9 => 43224647067570192
  | 10 => 47861762637300224 | 11 => 52267030962843664 | 12 => 57590874591466000
  | _ => 62129658859368976

private def fig3SupNat (a b : ℕ) : ℕ := ((fig3SupRow a >>> (4 * b)) &&& 15) % 14
private def fig3InfNat (a b : ℕ) : ℕ := ((fig3InfRow a >>> (4 * b)) &&& 15) % 14

/-- Fast `O(1)` join on `Fig3` via bit-packed table. -/
def fig3Sup (x y : Fig3) : Fig3 := ⟨⟨fig3SupNat x.val.1 y.val.1, Nat.mod_lt _ (by decide)⟩⟩

/-- Fast `O(1)` meet on `Fig3` via bit-packed table. -/
def fig3Inf (x y : Fig3) : Fig3 := ⟨⟨fig3InfNat x.val.1 y.val.1, Nat.mod_lt _ (by decide)⟩⟩

instance instLEFig3 : LE Fig3 := ⟨fun x y ↦ fig3DownMask x &&& fig3DownMask y = fig3DownMask x⟩

instance instDecidableLEFig3 (x y : Fig3) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (fig3DownMask x &&& fig3DownMask y = fig3DownMask x))

private lemma f3_mask_inj :
    ∀ a b : Fin 14, fig3DownMaskNat a.1 = fig3DownMaskNat b.1 → a = b := by decide

private lemma f3_sup_axioms :
    (∀ a b : Fin 14,
      fig3DownMaskNat a.1 &&& fig3DownMaskNat (fig3SupNat a.1 b.1) = fig3DownMaskNat a.1) ∧
    (∀ a b : Fin 14,
      fig3DownMaskNat b.1 &&& fig3DownMaskNat (fig3SupNat a.1 b.1) = fig3DownMaskNat b.1) ∧
    (∀ a b c : Fin 14,
      fig3DownMaskNat a.1 &&& fig3DownMaskNat c.1 = fig3DownMaskNat a.1 →
      fig3DownMaskNat b.1 &&& fig3DownMaskNat c.1 = fig3DownMaskNat b.1 →
      fig3DownMaskNat (fig3SupNat a.1 b.1) &&& fig3DownMaskNat c.1 =
        fig3DownMaskNat (fig3SupNat a.1 b.1)) := by decide

private lemma f3_inf_axioms :
    (∀ a b : Fin 14,
      fig3DownMaskNat (fig3InfNat a.1 b.1) &&& fig3DownMaskNat a.1 =
        fig3DownMaskNat (fig3InfNat a.1 b.1)) ∧
    (∀ a b : Fin 14,
      fig3DownMaskNat (fig3InfNat a.1 b.1) &&& fig3DownMaskNat b.1 =
        fig3DownMaskNat (fig3InfNat a.1 b.1)) ∧
    (∀ a b c : Fin 14,
      fig3DownMaskNat a.1 &&& fig3DownMaskNat b.1 = fig3DownMaskNat a.1 →
      fig3DownMaskNat a.1 &&& fig3DownMaskNat c.1 = fig3DownMaskNat a.1 →
      fig3DownMaskNat a.1 &&& fig3DownMaskNat (fig3InfNat b.1 c.1) =
        fig3DownMaskNat a.1) := by decide

private lemma f3_bounds_axioms :
    (∀ a : Fin 14, fig3DownMaskNat a.1 &&& fig3DownMaskNat 13 = fig3DownMaskNat a.1) ∧
    (∀ a : Fin 14, fig3DownMaskNat 0 &&& fig3DownMaskNat a.1 = fig3DownMaskNat 0) := by decide

instance instPartialOrderFig3 : PartialOrder Fig3 where
  le := (· ≤ ·)
  le_refl x := Nat.and_self (fig3DownMask x)
  le_trans _ _ _ h1 h2 := by
    change fig3DownMask _ &&& fig3DownMask _ = fig3DownMask _ at h1 h2 ⊢
    rw [← h1, Nat.and_assoc, h2]
  le_antisymm x y h1 h2 := by
    change fig3DownMaskNat x.val.1 &&& fig3DownMaskNat y.val.1 = fig3DownMaskNat x.val.1 at h1
    change fig3DownMaskNat y.val.1 &&& fig3DownMaskNat x.val.1 = fig3DownMaskNat y.val.1 at h2
    exact congrArg Fig3.mk (f3_mask_inj x.val y.val (by rw [← h1, Nat.and_comm, h2]))

instance instDecidableLTFig3 (x y : Fig3) : Decidable (x < y) :=
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

instance instLatticeFig3 : Lattice Fig3 where
  sup := fig3Sup
  le_sup_left a b := by exact f3_sup_axioms.1 a.1 b.1
  le_sup_right a b := by exact f3_sup_axioms.2.1 a.1 b.1
  sup_le a b c h1 h2 := by exact f3_sup_axioms.2.2 a.1 b.1 c.1 h1 h2
  inf := fig3Inf
  inf_le_left a b := by exact f3_inf_axioms.1 a.1 b.1
  inf_le_right a b := by exact f3_inf_axioms.2.1 a.1 b.1
  le_inf a b c h1 h2 := by exact f3_inf_axioms.2.2 a.1 b.1 c.1 h1 h2

instance instBoundedOrderFig3 : BoundedOrder Fig3 where
  top := fig3Top
  le_top a := by exact f3_bounds_axioms.1 a.1
  bot := fig3Zero
  bot_le a := by exact f3_bounds_axioms.2 a.1

/-- `Fig3` is not join-semidistributive (`u ⊔ x = y = u ⊔ z`, `u ⊔ (x ⊓ z) = u ≠ y`). -/
theorem not_isJoinSemidistributive_fig3 : ¬ Lattice.IsJoinSemidistributive Fig3 := fun h ↦ by
  have h1 : fig3U ⊔ fig3X = fig3U ⊔ fig3Z := by decide
  have hne : fig3U ⊔ (fig3X ⊓ fig3Z) ≠ fig3U ⊔ fig3X := by decide
  exact hne (h.sup_inf_eq_of_sup_eq h1)

/-- `Fig3` is not meet-semidistributive (`v ⊓ w = x = v ⊓ y`, `v ⊓ (w ⊔ y) = v ≠ x`). -/
theorem not_isMeetSemidistributive_fig3 : ¬ Lattice.IsMeetSemidistributive Fig3 := fun h ↦ by
  have h1 : fig3V ⊓ fig3W = fig3V ⊓ fig3Y := by decide
  have hne : fig3V ⊓ (fig3W ⊔ fig3Y) ≠ fig3V ⊓ fig3W := by decide
  exact hne (h.inf_sup_eq_of_inf_eq h1)

private lemma f3_compl_supClosed : ∀ a b : Fin 14, (a.1 < 5 ∨ 8 < a.1) →
    (b.1 < 5 ∨ 8 < b.1) → (fig3SupNat a.1 b.1 < 5 ∨ 8 < fig3SupNat a.1 b.1) := by decide

private lemma f3_compl_infClosed : ∀ a b : Fin 14, (a.1 < 5 ∨ 8 < a.1) →
    (b.1 < 5 ∨ 8 < b.1) → (fig3InfNat a.1 b.1 < 5 ∨ 8 < fig3InfNat a.1 b.1) := by decide

private lemma fig3_eq_iff (a b : Fig3) : a = b ↔ a.val.1 = b.val.1 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases a; exact congrArg Fig3.mk (Fin.ext h)⟩

private lemma mem_fig3_compl_iff (x : Fig3) :
    x ∈ ({fig3W, fig3X, fig3Y, fig3Z}ᶜ : Set Fig3) ↔ x.val.1 < 5 ∨ 8 < x.val.1 := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, fig3_eq_iff]
  change (x.val.1 ≠ 7 ∧ x.val.1 ≠ 6 ∧ x.val.1 ≠ 8 ∧ x.val.1 ≠ 5) ↔ _; omega

/-- Sublattice `M = {w, x, y, z}ᶜ` of `Fig3`. -/
def fig3MaxSublattice : Sublattice Fig3 :=
  Sublattice.ofIsSublattice ({fig3W, fig3X, fig3Y, fig3Z}ᶜ)
    ⟨fun a ha b hb ↦ (mem_fig3_compl_iff (a ⊔ b)).mpr
      (f3_compl_supClosed a.val b.val ((mem_fig3_compl_iff a).mp ha)
        ((mem_fig3_compl_iff b).mp hb)),
     fun a ha b hb ↦ (mem_fig3_compl_iff (a ⊓ b)).mpr
      (f3_compl_infClosed a.val b.val ((mem_fig3_compl_iff a).mp ha)
        ((mem_fig3_compl_iff b).mp hb))⟩

@[simp] theorem complSet_fig3MaxSublattice :
    complSet fig3MaxSublattice = {fig3W, fig3X, fig3Y, fig3Z} := by
  rw [complSet_def]; exact compl_compl _

/-- `fig3MaxSublattice` is a maximal sublattice of `Fig3`. -/
theorem isMaximalSublattice_fig3MaxSublattice : IsMaximalSublattice fig3MaxSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ (htop ▸ Sublattice.mem_top fig3W : fig3W ∈ fig3MaxSublattice) (by simp),
    fun T hMT ↦ Sublattice.coe_eq_univ.mp <| Set.eq_univ_iff_forall.mpr fun a ↦ ?_⟩
  obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hMT.not_ge
  have hp : fig3P ∈ T := hMT.le (by simp [fig3MaxSublattice, fig3P, fig3W, fig3X, fig3Y, fig3Z])
  have hu : fig3U ∈ T := hMT.le (by simp [fig3MaxSublattice, fig3U, fig3W, fig3X, fig3Y, fig3Z])
  have hv : fig3V ∈ T := hMT.le (by simp [fig3MaxSublattice, fig3V, fig3W, fig3X, fig3Y, fig3Z])
  have hs : fig3S ∈ T := hMT.le (by simp [fig3MaxSublattice, fig3S, fig3W, fig3X, fig3Y, fig3Z])
  have hcases (x : Fig3) (hx : x ∉ fig3MaxSublattice) :
      x = fig3W ∨ x = fig3X ∨ x = fig3Y ∨ x = fig3Z := by
    simpa [fig3MaxSublattice] using not_not.mp hx
  have hX : fig3X ∈ T := by
    rcases hcases t htM with rfl | rfl | rfl | rfl
    · exact (show fig3W ⊓ fig3V = fig3X by decide) ▸ T.inf_mem htT hv
    · exact htT
    · exact (show fig3Y ⊓ fig3V = fig3X by decide) ▸ T.inf_mem htT hv
    · exact (show fig3Y ⊓ fig3V = fig3X by decide) ▸
        T.inf_mem ((show fig3Z ⊔ fig3U = fig3Y by decide) ▸ T.sup_mem htT hu) hv
  have hW : fig3W ∈ T := (show fig3X ⊔ fig3P = fig3W by decide) ▸ T.sup_mem hX hp
  have hY : fig3Y ∈ T := (show fig3X ⊔ fig3U = fig3Y by decide) ▸ T.sup_mem hX hu
  have hZ : fig3Z ∈ T := (show fig3Y ⊓ fig3S = fig3Z by decide) ▸ T.inf_mem hY hs
  by_cases ha : a ∈ fig3MaxSublattice
  · exact hMT.le ha
  · rcases hcases a ha with rfl | rfl | rfl | rfl <;> assumption

private lemma f3_min_iff : ∀ a : Fin 14,
    ((a.1 = 7 ∨ a.1 = 6 ∨ a.1 = 8 ∨ a.1 = 5) ∧
      ∀ b : Fin 14, (b.1 = 7 ∨ b.1 = 6 ∨ b.1 = 8 ∨ b.1 = 5) →
        fig3DownMaskNat b.1 &&& fig3DownMaskNat a.1 = fig3DownMaskNat b.1 →
        fig3DownMaskNat a.1 &&& fig3DownMaskNat b.1 = fig3DownMaskNat a.1) ↔
      (a.1 = 6 ∨ a.1 = 5) := by decide

private lemma f3_max_iff : ∀ a : Fin 14,
    ((a.1 = 7 ∨ a.1 = 6 ∨ a.1 = 8 ∨ a.1 = 5) ∧
      ∀ b : Fin 14, (b.1 = 7 ∨ b.1 = 6 ∨ b.1 = 8 ∨ b.1 = 5) →
        fig3DownMaskNat a.1 &&& fig3DownMaskNat b.1 = fig3DownMaskNat a.1 →
        fig3DownMaskNat b.1 &&& fig3DownMaskNat a.1 = fig3DownMaskNat b.1) ↔
      (a.1 = 7 ∨ a.1 = 8) := by decide

private lemma mem_complSet_fig3_iff (z : Fig3) :
    z ∈ complSet fig3MaxSublattice ↔
      z.val.1 = 7 ∨ z.val.1 = 6 ∨ z.val.1 = 8 ∨ z.val.1 = 5 := by
  rw [complSet_fig3MaxSublattice]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fig3_eq_iff]; rfl

theorem minimal_complSet_fig3MaxSublattice_iff (a : Fig3) :
    Minimal (· ∈ complSet fig3MaxSublattice) a ↔ a = fig3X ∨ a = fig3Z := by
  have hiff := f3_min_iff a.val
  simp only [Minimal, mem_complSet_fig3_iff, fig3_eq_iff]
  exact ⟨fun ⟨ha, hmin⟩ ↦ hiff.mp ⟨ha, fun b hb hba ↦
      hmin (show (⟨b⟩ : Fig3).val.1 = 7 ∨ _ from hb) hba⟩,
    fun ha ↦ ⟨(hiff.mpr ha).1, fun b hb hba ↦ (hiff.mpr ha).2 b.val hb hba⟩⟩

theorem maximal_complSet_fig3MaxSublattice_iff (a : Fig3) :
    Maximal (· ∈ complSet fig3MaxSublattice) a ↔ a = fig3W ∨ a = fig3Y := by
  have hiff := f3_max_iff a.val
  simp only [Maximal, mem_complSet_fig3_iff, fig3_eq_iff]
  exact ⟨fun ⟨ha, hmax⟩ ↦ hiff.mp ⟨ha, fun b hb hab ↦
      hmax (show (⟨b⟩ : Fig3).val.1 = 7 ∨ _ from hb) hab⟩,
    fun ha ↦ ⟨(hiff.mpr ha).1, fun b hb hab ↦ (hiff.mpr ha).2 b.val hb hab⟩⟩

/-- `complSet fig3MaxSublattice` has 2 minimal elements (`x` and `z`). -/
theorem card_minimals_complSet_fig3MaxSublattice :
    Nat.card {m : Fig3 // Minimal (· ∈ complSet fig3MaxSublattice) m} = 2 := by
  let f : Fin 2 → {m : Fig3 // Minimal (· ∈ complSet fig3MaxSublattice) m}
    | 0 => ⟨fig3X, (minimal_complSet_fig3MaxSublattice_iff fig3X).mpr (Or.inl rfl)⟩
    | 1 => ⟨fig3Z, (minimal_complSet_fig3MaxSublattice_iff fig3Z).mpr (Or.inr rfl)⟩
  have hbij : Function.Bijective f :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f, fig3X, fig3Z],
     fun ⟨m, hm⟩ ↦ by rcases (minimal_complSet_fig3MaxSublattice_iff m).mp hm with rfl | rfl
                      · exact ⟨0, rfl⟩
                      · exact ⟨1, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- `complSet fig3MaxSublattice` has 2 maximal elements (`w` and `y`). -/
theorem card_maximals_complSet_fig3MaxSublattice :
    Nat.card {m : Fig3 // Maximal (· ∈ complSet fig3MaxSublattice) m} = 2 := by
  let f : Fin 2 → {m : Fig3 // Maximal (· ∈ complSet fig3MaxSublattice) m}
    | 0 => ⟨fig3W, (maximal_complSet_fig3MaxSublattice_iff fig3W).mpr (Or.inl rfl)⟩
    | 1 => ⟨fig3Y, (maximal_complSet_fig3MaxSublattice_iff fig3Y).mpr (Or.inr rfl)⟩
  have hbij : Function.Bijective f :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f, fig3W, fig3Y],
     fun ⟨m, hm⟩ ↦ by rcases (maximal_complSet_fig3MaxSublattice_iff m).mp hm with rfl | rfl
                      · exact ⟨0, rfl⟩
                      · exact ⟨1, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end Figure3


end Papers.arxiv_2507_22682
