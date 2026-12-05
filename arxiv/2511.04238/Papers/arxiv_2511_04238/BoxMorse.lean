module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04238.BoxSimplices
public import PaperLib.AlgebraicTopology.SimplicialComplex.GreedyMorse

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators

/-!
# Discrete Morse Matching and Critical-Cell Dimension Bounds on $\Delta_m^{n, 2}$

Construction of the anti-lexicographic greedy acyclic matching `boxMorseMatching n m` on the
augmented face poset of $\Delta_m^{n, 2} = \mathrm{VR}(\mathcal{G}_m^n; 2)$ and characterization
of its critical cells for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips Complexes of Integer
Lattices*), proved under standard Lean axioms.

## Main declarations
- `antiLexBoxOrder`, `boxMorseMatching`, `isPartialMatching_boxMorseMatching`,
  `isAcyclicMatching_boxMorseMatching`, `not_isCritical_empty_boxMorseMatching`.
- Proposition 4.7 (`smallestvertex`): `exists_le_mem_boxMorseMatching_of_lt_insert_mem`,
  `not_isCritical_boxMorseMatching_of_exists_lt_insert_mem`,
  `not_isCritical_boxMorseMatching_of_min_erase`.
- Lemma 4.8 (`lemma:critical_1`): `not_isCritical_boxMorseMatching_of_card_one`,
  `not_isCritical_boxMorseMatching_of_card_two`, `no_critical_dim_zero_or_one_boxMorseMatching`.
- Lemma 4.9 (`lemma:critical_2`): `not_isCritical_boxMorseMatching_of_card_three`.
- Lemma 4.10 (`lemma:critical_4 or more`): `not_isCritical_boxMorseMatching_of_five_le_card`.
- Summary corollary: `card_eq_four_of_criticalFace_boxMorseMatching`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Equation `\label{equation:matching}` (L1317–1332), Proposition 4.7 (`\label{smallestvertex}`,
  L1335–1341), Lemma 4.8 (`\label{lemma:critical_1}`, L1344–1383), Lemma 4.9
  (`\label{lemma:critical_2}`, L1386–1494), and Lemma 4.10 (`\label{lemma:critical_4 or more}`,
  L1499–1536).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph

/-! ### 1. Anti-Lexicographic Order and Greedy Matching on $\Delta_m^{n, 2}$ -/

/-- Anti-lexicographic `LinearOrder` on `gridBoxSet n m`, passed explicitly to
`AbstractSimplicialComplex.greedyFaceMatching` without installing a global instance. -/
@[instance_reducible]
def antiLexBoxOrder (n m : ℕ) : LinearOrder (gridBoxSet n m) where
  le x y := antiLexLe x.1 y.1
  lt x y := antiLexLt x.1 y.1
  le_refl x := antiLexLe_refl x.1
  le_trans _ _ _ := antiLexLe.trans
  lt_iff_le_not_ge x y :=
    ⟨fun h ↦ ⟨antiLexLe_iff.mpr (Or.inr h),
        fun hba ↦ (antiLexLe_iff.mp hba).elim (fun heq ↦ h.ne heq.symm) h.asymm⟩,
      fun ⟨hab, hnba⟩ ↦ (antiLexLe_iff.mp hab).resolve_left
        fun heq ↦ hnba (antiLexLe_iff.mpr (Or.inl heq.symm))⟩
  le_antisymm _ _ hab hba := Subtype.ext (hab.antisymm hba)
  le_total x y := antiLexLe_total x.1 y.1
  toDecidableLE x y := instDecidableRelAntiLexLe n x.1 y.1
  toDecidableEq := inferInstance
  toDecidableLT x y := instDecidableRelAntiLexLt n x.1 y.1

/-- The strict order of `antiLexBoxOrder n m` coincides with `antiLexLt`. -/
@[simp] theorem antiLexBoxOrder_lt_iff {n m : ℕ} {x y : gridBoxSet n m} :
    @LT.lt _ (antiLexBoxOrder n m).toLT x y ↔ antiLexLt x.1 y.1 := Iff.rfl

/-- The weak order of `antiLexBoxOrder n m` coincides with `antiLexLe`. -/
@[simp] theorem antiLexBoxOrder_le_iff {n m : ℕ} {x y : gridBoxSet n m} :
    @LE.le _ (antiLexBoxOrder n m).toLE x y ↔ antiLexLe x.1 y.1 := Iff.rfl

/-- The greedy acyclic matching $\mu^{\Delta_m^{n, 2}}$ on the augmented face poset of
`boxRipsComplex n m 2` under the anti-lexicographic order. -/
def boxMorseMatching (n m : ℕ) :
    Set ((boxRipsComplex n m 2).AugmentedFace × (boxRipsComplex n m 2).AugmentedFace) :=
  @AbstractSimplicialComplex.greedyFaceMatching _ (antiLexBoxOrder n m) (boxRipsComplex n m 2)

/-- Definitional equation for `boxMorseMatching`. -/
theorem boxMorseMatching_def (n m : ℕ) :
    boxMorseMatching n m =
      @AbstractSimplicialComplex.greedyFaceMatching _ (antiLexBoxOrder n m)
        (boxRipsComplex n m 2) := by rfl

/-- `boxMorseMatching n m` is a partial matching on `(boxRipsComplex n m 2).AugmentedFace`. -/
theorem isPartialMatching_boxMorseMatching (n m : ℕ) :
    Order.IsPartialMatching (boxMorseMatching n m) :=
  @AbstractSimplicialComplex.isPartialMatching_greedyFaceMatching _ (antiLexBoxOrder n m)
    (boxRipsComplex n m 2)

/-- `boxMorseMatching n m` is an acyclic matching on `(boxRipsComplex n m 2).AugmentedFace`. -/
theorem isAcyclicMatching_boxMorseMatching (n m : ℕ) :
    Order.IsAcyclicMatching (boxMorseMatching n m) :=
  @AbstractSimplicialComplex.isAcyclicMatching_greedyFaceMatching _ (antiLexBoxOrder n m)
    (boxRipsComplex n m 2)

private lemma not_antiLexLt_zero_of_mem_gridBoxSet {n m : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ gridBoxSet n m) : ¬ antiLexLt x 0 := by
  rw [antiLexLt_iff]
  rintro ⟨i, hi, _⟩
  have h0 := (mem_gridBoxSet_iff.mp hx i).1
  simp only [Pi.zero_apply] at hi
  omega

private lemma antiLexLe_zero_of_mem_gridBoxSet {n m : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ gridBoxSet n m) : antiLexLe 0 x := by
  rcases antiLexLt_trichotomy 0 x with hlt | heq | hgt
  · exact antiLexLe_iff.mpr (Or.inr hlt)
  · exact antiLexLe_iff.mpr (Or.inl heq)
  · exact (not_antiLexLt_zero_of_mem_gridBoxSet hx hgt).elim

/-- The empty face is matched with `{0}` and hence is not critical in `boxMorseMatching n m`. -/
theorem not_isCritical_empty_boxMorseMatching (n m : ℕ) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨∅, Or.inl rfl⟩ := by
  let v₀ : gridBoxSet n m := ⟨0, zero_mem_gridBoxSet n m⟩
  have hm := @AbstractSimplicialComplex.empty_singleton_mem_greedyFaceMatching _
    (antiLexBoxOrder n m) (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2) v₀
    fun u _ ↦ antiLexLe_zero_of_mem_gridBoxSet u.2
  exact Order.not_isCritical_fst_of_mem hm

/-! ### 2. Proposition 4.7 and Downward-Matching Criterion -/

/-- **Upward matching bound** for `boxMorseMatching n m`: if `x` is anti-lexicographically smaller
than every vertex of `σ` and `insert x σ ∈ boxRipsComplex n m 2`, then `σ` is matched upward at
some vertex `v ⪯ x` strictly smaller than every vertex of `σ`. -/
theorem exists_le_mem_boxMorseMatching_of_lt_insert_mem {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) {x : gridBoxSet n m}
    (hx_lt : ∀ y ∈ σ, antiLexLt x.1 y.1) (hx_ins : insert x σ ∈ boxRipsComplex n m 2) :
    ∃ (v : gridBoxSet n m) (hv : insert v σ ∈ boxRipsComplex n m 2),
      antiLexLe v.1 x.1 ∧ (∀ y ∈ σ, antiLexLt v.1 y.1) ∧
        (⟨σ, Or.inr hσ⟩, ⟨insert v σ, Or.inr hv⟩) ∈ boxMorseMatching n m :=
  @AbstractSimplicialComplex.exists_le_mem_greedyFaceMatching_of_lt_insert_mem _
    (antiLexBoxOrder n m) (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2)
    σ hσ x hx_lt hx_ins

/-- If there exists a vertex `x` strictly smaller than every vertex of `σ` in the
anti-lexicographic order such that `insert x σ` is a simplex of `boxRipsComplex n m 2`, then `σ` is
not critical in `boxMorseMatching n m`. -/
theorem not_isCritical_boxMorseMatching_of_exists_lt_insert_mem {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2)
    (hex : ∃ x : gridBoxSet n m,
      (∀ y ∈ σ, antiLexLt x.1 y.1) ∧ insert x σ ∈ boxRipsComplex n m 2) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ :=
  @AbstractSimplicialComplex.not_isCritical_greedyFaceMatching_of_exists_lt_insert_mem _
    (antiLexBoxOrder n m) (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2) σ hσ hex

/-- **Matched-from-below criterion**: if `v ∈ σ` is the anti-lexicographic minimum of `σ` and no
vertex `x ≺ v` forms a simplex with `σ.erase v`, then `(σ.erase v, σ) ∈ boxMorseMatching n m` and
hence `σ` is not critical. -/
theorem not_isCritical_boxMorseMatching_of_min_erase {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2)
    {v : gridBoxSet n m} (hv : v ∈ σ)
    (hmin : ∀ y ∈ σ.erase v, antiLexLt v.1 y.1)
    (hno : ∀ x : gridBoxSet n m, antiLexLt x.1 v.1 →
      insert x (σ.erase v) ∉ boxRipsComplex n m 2) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  let τ : Finset (gridBoxSet n m) := σ.erase v
  have hτ : τ = ∅ ∨ τ ∈ boxRipsComplex n m 2 :=
    τ.eq_empty_or_nonempty.imp_right fun hne ↦
      mem_boxRipsComplex_iff.mpr ⟨hne, fun a ha b hb ↦
        (mem_boxRipsComplex_iff.mp hσ).2 a (Finset.erase_subset v σ ha)
          b (Finset.erase_subset v σ hb)⟩
  let x_aug : (boxRipsComplex n m 2).AugmentedFace := ⟨τ, hτ⟩
  have hins : insert v τ = σ := Finset.insert_erase hv
  have hm := @AbstractSimplicialComplex.mem_greedyFaceMatching_of_forall_lt _
    (antiLexBoxOrder n m) (boxRipsComplex n m 2) (finite_faces_boxRipsComplex n m 2)
    v x_aug (Finset.notMem_erase v σ) (hins.symm ▸ hσ) fun u hu ↦
      ⟨fun huτ ↦ antiLexLt.asymm (antiLexBoxOrder_lt_iff.mp hu) (hmin u huτ),
        hno u (antiLexBoxOrder_lt_iff.mp hu)⟩
  have heq : (⟨insert v τ, Or.inr (hins.symm ▸ hσ)⟩ :
      (boxRipsComplex n m 2).AugmentedFace) = ⟨σ, Or.inr hσ⟩ := Subtype.ext hins
  rw [heq] at hm
  exact Order.not_isCritical_snd_of_mem hm

private lemma not_isCritical_boxMorseMatching_of_zero_mem {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2)
    (h0 : (⟨0, zero_mem_gridBoxSet n m⟩ : gridBoxSet n m) ∈ σ) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  refine not_isCritical_boxMorseMatching_of_min_erase hσ h0 (fun y hy ↦ ?_) fun x hx ↦ ?_
  · have hne : (0 : Fin n → ℤ) ≠ y.1 := fun h ↦
      (Finset.mem_erase.mp hy).1 (Subtype.ext h.symm)
    exact antiLexLe_and_ne_iff.mp ⟨antiLexLe_zero_of_mem_gridBoxSet y.2, hne⟩
  · exact (not_antiLexLt_zero_of_mem_gridBoxSet x.2 hx).elim

/-! ### 3. Coordinate, Distance, and Anti-Lexicographic Helpers -/

private lemma shiftOne_false_mem_gridBoxSet {n m : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ gridBoxSet n m) {i : Fin n} (hi : 0 < v i) :
    shiftOne v (i, false) ∈ gridBoxSet n m := by
  refine mem_gridBoxSet_iff.mpr fun j ↦ ?_
  have hvj := mem_gridBoxSet_iff.mp hv j
  rw [shiftOne_apply]; split_ifs with hj
  · subst hj; simp only [SignedCoord.signVal_mk_false]; omega
  · exact hvj

private lemma antiLexLt_shiftOne_false_of_lt {n : ℕ} (v : Fin n → ℤ) {i j : Fin n}
    (hji : j < i) : antiLexLt (shiftOne v (i, false)) (shiftOne v (j, false)) := by
  refine antiLexLt_iff.mpr ⟨i, ?_, fun t ht ↦ ?_⟩
  · simp [hji.ne']
  · simp [ht.ne', (hji.trans ht).ne']

private lemma intL1Dist_shiftThree_shiftOne_fst {n : ℕ} (v : Fin n → ℤ)
    {u₁ u₂ u₃ : SignedCoord n} (h23 : u₂.1 ≠ u₃.1) :
    intL1Dist (shiftOne (shiftPair v u₁ u₂) u₃) (shiftOne v u₁) = 2 := by
  rw [shiftPair_def v u₁ u₂, ← shiftPair_def (shiftOne v u₁) u₂ u₃, intL1Dist_comm]
  exact intL1Dist_self_shiftPair_of_ne (shiftOne v u₁) h23

private lemma intL1Dist_shiftThree_shiftOne_snd {n : ℕ} (v : Fin n → ℤ)
    {u₁ u₂ u₃ : SignedCoord n} (h13 : u₁.1 ≠ u₃.1) :
    intL1Dist (shiftOne (shiftPair v u₁ u₂) u₃) (shiftOne v u₂) = 2 := by
  rw [shiftPair_comm v u₁ u₂, shiftPair_def v u₂ u₁,
    ← shiftPair_def (shiftOne v u₂) u₁ u₃, intL1Dist_comm]
  exact intL1Dist_self_shiftPair_of_ne (shiftOne v u₂) h13

private lemma intL1Dist_shiftThree_shiftOne_thd {n : ℕ} (v : Fin n → ℤ)
    {u₁ u₂ u₃ : SignedCoord n} (h12 : u₁.1 ≠ u₂.1) :
    intL1Dist (shiftOne (shiftPair v u₁ u₂) u₃) (shiftOne v u₃) = 2 := by
  have heq : shiftOne (shiftPair v u₁ u₂) u₃ = shiftPair (shiftOne v u₃) u₁ u₂ := by
    rw [shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint,
      shiftPair_eq_add_intAxisPoint, shiftOne_eq_add_intAxisPoint,
      add_assoc v _ _, add_right_comm v _ _, ← add_assoc]
  rw [heq, intL1Dist_comm]
  exact intL1Dist_self_shiftPair_of_ne (shiftOne v u₃) h12

private lemma intL1Dist_sum_ge_two_coords {n : ℕ} (x y : Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) :
    (x i - y i).natAbs + (x j - y j).natAbs ≤ intL1Dist x y := by
  rw [intL1Dist_def, intL1Norm_def]
  simp only [Pi.sub_apply]
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin n ↦ (x t - y t).natAbs) hsub
  rw [Finset.sum_pair hij] at hle
  exact hle

private lemma intL1Dist_sum_ge_three_coords {n : ℕ} (x y : Fin n → ℤ) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (x i - y i).natAbs + (x j - y j).natAbs + (x k - y k).natAbs ≤ intL1Dist x y := by
  rw [intL1Dist_def, intL1Norm_def]
  simp only [Pi.sub_apply]
  have hsub : ({i, j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin n ↦ (x t - y t).natAbs) hsub
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ← add_assoc] at hle
  exact hle

private lemma intL1Dist_le_two_eq_of_two_coords {n : ℕ} {x y : Fin n → ℤ}
    (hd : intL1Dist x y ≤ 2) {i j : Fin n} (hij : i ≠ j)
    (hsum : 2 ≤ (x i - y i).natAbs + (x j - y j).natAbs) :
    ∀ t : Fin n, t ≠ i → t ≠ j → x t = y t := by
  intro t hti htj
  have h3 := intL1Dist_sum_ge_three_coords x y hij hti.symm htj.symm
  omega

private lemma intL1Dist_le_two_eq_of_one_coord {n : ℕ} {x y : Fin n → ℤ}
    (hd : intL1Dist x y ≤ 2) {i : Fin n} (hi : 2 ≤ (x i - y i).natAbs) :
    ∀ t : Fin n, t ≠ i → x t = y t := by
  intro t hti
  have h2 := intL1Dist_sum_ge_two_coords x y hti.symm
  omega

private lemma insert_mem_boxRipsComplex_two_of_subset_closedGridNbhd {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} {v z : gridBoxSet n m}
    (hsub : σ.image Subtype.val ⊆ closedGridNbhd v.1) (hz : z.1 ∈ closedGridNbhd v.1) :
    insert z σ ∈ boxRipsComplex n m 2 := by
  refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty z σ, fun a ha b hb ↦ ?_⟩
  have ha' : intL1Dist v.1 a.1 ≤ 1 := by
    rcases Finset.mem_insert.mp ha with rfl | haσ
    · exact mem_closedGridNbhd_iff.mp hz
    · exact mem_closedGridNbhd_iff.mp (hsub (Finset.mem_image_of_mem _ haσ))
  have hb' : intL1Dist v.1 b.1 ≤ 1 := by
    rcases Finset.mem_insert.mp hb with rfl | hbσ
    · exact mem_closedGridNbhd_iff.mp hz
    · exact mem_closedGridNbhd_iff.mp (hsub (Finset.mem_image_of_mem _ hbσ))
  have htri := intL1Dist_triangle a.1 v.1 b.1
  rw [intL1Dist_comm a.1 v.1] at htri
  omega

private lemma antiLexLt_shiftOne_false_cases {n m : ℕ} {v x : Fin n → ℤ}
    (hx : x ∈ gridBoxSet n m) {i : Fin n} (hv_gt : ∀ l : Fin n, i < l → v l = 0)
    (hlt : antiLexLt x (shiftOne v (i, false))) :
    (∀ l : Fin n, i < l → x l = 0) ∧
      (x i ≤ v i - 2 ∨
        (x i = v i - 1 ∧ ∃ s : Fin n, s < i ∧ x s < v s ∧
          ∀ t : Fin n, s < t → t < i → x t = v t)) := by
  obtain ⟨k, hk_lt, hk_gt⟩ := antiLexLt_iff.mp hlt
  have hki : k ≤ i := by
    by_contra hnot
    have hik : i < k := lt_of_not_ge hnot
    have h0 : shiftOne v (i, false) k = 0 := by simp [hik.ne', hv_gt k hik]
    have hxk : 0 ≤ x k := (mem_gridBoxSet_iff.mp hx k).1
    omega
  have hx_gt : ∀ l : Fin n, i < l → x l = 0 := fun l hl ↦ by
    have hkl : k < l := lt_of_le_of_lt hki hl
    have heq := hk_gt l hkl
    rw [shiftOne_apply] at heq
    simp only [hl.ne', ↓reduceIte, hv_gt l hl] at heq
    exact heq
  refine ⟨hx_gt, ?_⟩
  rcases eq_or_lt_of_le hki with rfl | hk_lt_i
  · left
    simp only [shiftOne_apply, ↓reduceIte, SignedCoord.signVal_mk_false] at hk_lt
    omega
  · right
    have hxi : x i = v i - 1 := by
      have heq := hk_gt i hk_lt_i
      simp only [shiftOne_apply, ↓reduceIte, SignedCoord.signVal_mk_false] at heq
      omega
    have hxk_lt : x k < v k := by
      simp only [shiftOne_apply, hk_lt_i.ne, ↓reduceIte] at hk_lt
      exact hk_lt
    refine ⟨hxi, k, hk_lt_i, hxk_lt, fun t hkt hti ↦ ?_⟩
    have heq := hk_gt t hkt
    simp only [shiftOne_apply, hti.ne, ↓reduceIte] at heq
    exact heq

/-- Core uniqueness bound (Case A): if `x i₀ ≤ v i₀ - 2`, then at most one point of
`closedGridNbhd v \ {shiftOne v (i₀, false)}` lies within Manhattan distance `2` of `x`. -/
private lemma eq_of_dist_le_two_of_le_sub_two {n : ℕ} {v x y₁ y₂ : Fin n → ℤ} {i₀ : Fin n}
    (hxi : x i₀ ≤ v i₀ - 2)
    (hy₁ : y₁ ∈ closedGridNbhd v) (hy₁_ne : y₁ ≠ shiftOne v (i₀, false))
    (hy₂ : y₂ ∈ closedGridNbhd v) (hy₂_ne : y₂ ≠ shiftOne v (i₀, false))
    (hd₁ : intL1Dist x y₁ ≤ 2) (hd₂ : intL1Dist x y₂ ≤ 2) : y₁ = y₂ := by
  have hchar : ∀ {y : Fin n → ℤ}, y ∈ closedGridNbhd v → y ≠ shiftOne v (i₀, false) →
      intL1Dist x y ≤ 2 →
      (y = v ∧ ∀ t : Fin n, t ≠ i₀ → x t = v t) ∨
        (∃ u : SignedCoord n, y = shiftOne v u ∧ u.1 ≠ i₀ ∧
          x u.1 = v u.1 + SignedCoord.signVal u ∧
          ∀ t : Fin n, t ≠ i₀ → t ≠ u.1 → x t = v t) := by
    intro y hy hy_ne hd
    rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp hy with hy_eq | ⟨u, hy_eq⟩
    · rw [hy_eq] at hd ⊢
      left
      have hge : 2 ≤ (x i₀ - v i₀).natAbs := by omega
      exact ⟨rfl, intL1Dist_le_two_eq_of_one_coord hd hge⟩
    · rw [hy_eq] at hy_ne hd ⊢
      right
      have hu_ne : u.1 ≠ i₀ := by
        intro h
        rcases u with ⟨ui, ub⟩
        dsimp only at h; subst h
        cases ub
        · exact hy_ne rfl
        · have h3 : 3 ≤ (x ui - shiftOne v (ui, true) ui).natAbs := by simp; omega
          have hsingle : (x ui - shiftOne v (ui, true) ui).natAbs ≤
              intL1Dist x (shiftOne v (ui, true)) := by
            rw [intL1Dist_def, intL1Norm_def]
            exact Finset.single_le_sum (f := fun t : Fin n ↦
              (x t - shiftOne v (ui, true) t).natAbs) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ ui)
          omega
      have hge_i : 2 ≤ (x i₀ - shiftOne v u i₀).natAbs := by
        rw [shiftOne_apply]; simp [hu_ne.symm]; omega
      have hrest := intL1Dist_le_two_eq_of_one_coord hd hge_i
      have hxu : x u.1 = v u.1 + SignedCoord.signVal u := by
        have := hrest u.1 hu_ne
        simpa [shiftOne_apply] using this
      refine ⟨u, rfl, hu_ne, hxu, fun t hti htu ↦ ?_⟩
      have := hrest t hti
      simpa [shiftOne_apply, htu] using this
  rcases hchar hy₁ hy₁_ne hd₁ with ⟨h1eq, h1⟩ | ⟨u₁, h1eq, hu₁_ne, hxu₁, hrest₁⟩ <;>
    rcases hchar hy₂ hy₂_ne hd₂ with ⟨h2eq, h2⟩ | ⟨u₂, h2eq, hu₂_ne, hxu₂, hrest₂⟩
  · exact h1eq.trans h2eq.symm
  · have := h1 u₂.1 hu₂_ne
    exact (SignedCoord.signVal_ne_zero u₂ (by omega)).elim
  · have := h2 u₁.1 hu₁_ne
    exact (SignedCoord.signVal_ne_zero u₁ (by omega)).elim
  · rw [h1eq, h2eq]
    have hfst : u₁.1 = u₂.1 := by
      by_contra hne
      have := hrest₂ u₁.1 hu₁_ne hne
      exact SignedCoord.signVal_ne_zero u₁ (by omega)
    rcases SignedCoord.eq_or_eq_neg_of_fst_eq hfst with rfl | hneg
    · rfl
    · have : SignedCoord.signVal u₁ = SignedCoord.signVal u₂ := by
        rw [hfst] at hxu₁; omega
      rw [hneg, SignedCoord.signVal_neg] at this
      exact (SignedCoord.signVal_ne_zero u₂ (by omega)).elim

/-- Core uniqueness bound (Case B): if `x i₀ = v i₀ - 1` and `x s < v s` for some `s ≠ i₀`, then at
most one point of `closedGridNbhd v \ {shiftOne v (i₀, false), shiftOne v (s, false)}` lies within
Manhattan distance `2` of `x`. -/
private lemma eq_of_dist_le_two_of_sub_one_lt {n : ℕ} {v x y₁ y₂ : Fin n → ℤ} {i₀ s : Fin n}
    (hsi : s ≠ i₀) (hxi : x i₀ = v i₀ - 1) (hxs : x s < v s)
    (hy₁ : y₁ ∈ closedGridNbhd v) (hy₁_ne₁ : y₁ ≠ shiftOne v (i₀, false))
    (hy₁_ne₂ : y₁ ≠ shiftOne v (s, false))
    (hy₂ : y₂ ∈ closedGridNbhd v) (hy₂_ne₁ : y₂ ≠ shiftOne v (i₀, false))
    (hy₂_ne₂ : y₂ ≠ shiftOne v (s, false))
    (hd₁ : intL1Dist x y₁ ≤ 2) (hd₂ : intL1Dist x y₂ ≤ 2) : y₁ = y₂ := by
  have hchar : ∀ {y : Fin n → ℤ}, y ∈ closedGridNbhd v →
      y ≠ shiftOne v (i₀, false) → y ≠ shiftOne v (s, false) → intL1Dist x y ≤ 2 →
      (y = v ∧ ∀ t : Fin n, t ≠ i₀ → t ≠ s → x t = v t) ∨
        (∃ u : SignedCoord n, y = shiftOne v u ∧ u.1 ≠ i₀ ∧ u.1 ≠ s ∧
          x u.1 = v u.1 + SignedCoord.signVal u ∧
          ∀ t : Fin n, t ≠ i₀ → t ≠ s → t ≠ u.1 → x t = v t) := by
    intro y hy hy_ne₁ hy_ne₂ hd
    rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp hy with hy_eq | ⟨u, hy_eq⟩
    · rw [hy_eq] at hd ⊢
      left
      have hsum : 2 ≤ (x i₀ - v i₀).natAbs + (x s - v s).natAbs := by omega
      exact ⟨rfl, intL1Dist_le_two_eq_of_two_coords hd hsi.symm hsum⟩
    · rw [hy_eq] at hy_ne₁ hy_ne₂ hd ⊢
      right
      have hui : u.1 ≠ i₀ := by
        intro h
        rcases u with ⟨ui, ub⟩; dsimp only at h; subst h
        cases ub
        · exact hy_ne₁ rfl
        · have h2 := intL1Dist_sum_ge_two_coords x (shiftOne v (ui, true)) hsi.symm
          simp only [shiftOne_apply, ↓reduceIte, hsi, SignedCoord.signVal_mk_true] at h2
          omega
      have hus : u.1 ≠ s := by
        intro h
        rcases u with ⟨us, ub⟩; dsimp only at h; subst h
        cases ub
        · exact hy_ne₂ rfl
        · have h2 := intL1Dist_sum_ge_two_coords x (shiftOne v (us, true)) hsi.symm
          simp only [shiftOne_apply, ↓reduceIte, hsi.symm, SignedCoord.signVal_mk_true] at h2
          omega
      have hsum : 2 ≤ (x i₀ - shiftOne v u i₀).natAbs + (x s - shiftOne v u s).natAbs := by
        simp only [shiftOne_apply, hui.symm, hus.symm, ↓reduceIte]
        omega
      have hrest := intL1Dist_le_two_eq_of_two_coords hd hsi.symm hsum
      have hxu : x u.1 = v u.1 + SignedCoord.signVal u := by
        have := hrest u.1 hui hus
        simpa [shiftOne_apply] using this
      refine ⟨u, rfl, hui, hus, hxu, fun t hti hts htu ↦ ?_⟩
      have := hrest t hti hts
      simpa [shiftOne_apply, htu] using this
  rcases hchar hy₁ hy₁_ne₁ hy₁_ne₂ hd₁ with ⟨h1eq, h1⟩ | ⟨u₁, h1eq, hu₁i, hu₁s, hxu₁, hrest₁⟩ <;>
    rcases hchar hy₂ hy₂_ne₁ hy₂_ne₂ hd₂ with ⟨h2eq, h2⟩ | ⟨u₂, h2eq, hu₂i, hu₂s, hxu₂, hrest₂⟩
  · exact h1eq.trans h2eq.symm
  · have := h1 u₂.1 hu₂i hu₂s
    exact (SignedCoord.signVal_ne_zero u₂ (by omega)).elim
  · have := h2 u₁.1 hu₁i hu₁s
    exact (SignedCoord.signVal_ne_zero u₁ (by omega)).elim
  · rw [h1eq, h2eq]
    have hfst : u₁.1 = u₂.1 := by
      by_contra hne
      have := hrest₂ u₁.1 hu₁i hu₁s hne
      exact SignedCoord.signVal_ne_zero u₁ (by omega)
    rcases SignedCoord.eq_or_eq_neg_of_fst_eq hfst with rfl | hneg
    · rfl
    · have : SignedCoord.signVal u₁ = SignedCoord.signVal u₂ := by
        rw [hfst] at hxu₁; omega
      rw [hneg, SignedCoord.signVal_neg] at this
      exact (SignedCoord.signVal_ne_zero u₂ (by omega)).elim

/-- Closed-neighborhood helper for the `S_neg = ∅` case shared by Lemmas 4.8 and 4.9. -/
private lemma not_isCritical_of_subset_closedGridNbhd_no_neg {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) {v : gridBoxSet n m}
    (hsub : σ.image Subtype.val ⊆ closedGridNbhd v.1)
    (hnoneg : ∀ y ∈ σ, ∀ i : Fin n, y.1 ≠ shiftOne v.1 (i, false)) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  have hv_le : ∀ y ∈ σ, antiLexLe v.1 y.1 := fun y hy ↦ by
    rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp
        (hsub (Finset.mem_image_of_mem _ hy)) with hvy | ⟨⟨j, b⟩, hvy⟩
    · rw [hvy]; exact antiLexLe_refl v.1
    · cases b
      · exact (hnoneg y hy j hvy).elim
      · exact antiLexLe_iff.mpr (Or.inr (hvy ▸ antiLexLt_self_shiftOne_true v.1 j))
  by_cases hvσ : v ∈ σ
  · by_cases hex : ∃ l : Fin n, 0 < v.1 l
    · obtain ⟨l, hl⟩ := hex
      let z : gridBoxSet n m := ⟨shiftOne v.1 (l, false), shiftOne_false_mem_gridBoxSet v.2 hl⟩
      refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, fun y hy ↦ ?_, ?_⟩
      · have hzv : antiLexLt z.1 v.1 := antiLexLt_shiftOne_false v.1 l
        rcases antiLexLe_iff.mp (hv_le y hy) with hvy | hvy
        · exact hvy ▸ hzv
        · exact hzv.trans hvy
      · exact insert_mem_boxRipsComplex_two_of_subset_closedGridNbhd hsub
          (mem_closedGridNbhd_iff.mpr (by simp [z]))
    · push Not at hex
      have hv0 : v = ⟨0, zero_mem_gridBoxSet n m⟩ := Subtype.ext (funext fun l ↦ by
        have := (mem_gridBoxSet_iff.mp v.2 l).1; have := hex l
        simp only [Pi.zero_apply]; omega)
      exact not_isCritical_boxMorseMatching_of_zero_mem hσ (hv0 ▸ hvσ)
  · refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨v, fun y hy ↦ ?_, ?_⟩
    · exact antiLexLe_and_ne_iff.mp ⟨hv_le y hy, fun h ↦ hvσ (Subtype.ext h ▸ hy)⟩
    · exact insert_mem_boxRipsComplex_two_of_subset_closedGridNbhd hsub
        (mem_closedGridNbhd_iff.mpr (by simp))

/-! ### 4. Lemma 4.8: No Critical Cells of Dimension 0 or 1 -/

/-- `boxMorseMatching n m` has no critical 0-simplices (`σ.card = 1`). -/
theorem not_isCritical_boxMorseMatching_of_card_one {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) (hcard : σ.card = 1) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  by_cases hex : ∃ i : Fin n, 0 < v.1 i
  · obtain ⟨i, hi⟩ := hex
    let z : gridBoxSet n m := ⟨shiftOne v.1 (i, false), shiftOne_false_mem_gridBoxSet v.2 hi⟩
    refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton.mp hy]
      exact antiLexLt_shiftOne_false v.1 i
    · refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty z {v}, fun a ha b hb ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [z]
  · push Not at hex
    have hv0 : v = ⟨0, zero_mem_gridBoxSet n m⟩ := Subtype.ext (funext fun l ↦ by
      have := (mem_gridBoxSet_iff.mp v.2 l).1; have := hex l
      simp only [Pi.zero_apply]; omega)
    exact not_isCritical_boxMorseMatching_of_zero_mem hσ (by simp [hv0])

/-- `boxMorseMatching n m` has no critical 1-simplices (`σ.card = 2`). -/
theorem not_isCritical_boxMorseMatching_of_card_two {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) (hcard : σ.card = 2) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  suffices hord : ∀ {v w : gridBoxSet n m}, antiLexLt v.1 w.1 →
      ∀ (hvw : ({v, w} : Finset (gridBoxSet n m)) ∈ boxRipsComplex n m 2),
      ¬ Order.IsCritical (boxMorseMatching n m) ⟨{v, w}, Or.inr hvw⟩ by
    rcases antiLexLt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact hord hlt hσ
    · exact (hab (Subtype.ext heq)).elim
    · have hswap : ({a, b} : Finset (gridBoxSet n m)) = {b, a} := Finset.pair_comm a b
      have hσ' : ({b, a} : Finset (gridBoxSet n m)) ∈ boxRipsComplex n m 2 := hswap ▸ hσ
      have heqAug : (⟨{a, b}, Or.inr hσ⟩ : (boxRipsComplex n m 2).AugmentedFace) =
          ⟨{b, a}, Or.inr hσ'⟩ := Subtype.ext hswap
      rw [heqAug]
      exact hord hgt hσ'
  intro v w hvw hvw_mem
  have hdist_le : intL1Dist v.1 w.1 ≤ 2 :=
    (mem_boxRipsComplex_iff.mp hvw_mem).2 v (by simp) w (by simp)
  have hdist_pos : 0 < intL1Dist v.1 w.1 :=
    Nat.pos_of_ne_zero fun h0 ↦ hvw.ne (intL1Dist_eq_zero_iff.mp h0)
  have hvw_ne : v ≠ w := fun h ↦ hvw.ne (congrArg Subtype.val h)
  rcases (show intL1Dist v.1 w.1 = 1 ∨ intL1Dist v.1 w.1 = 2 by omega) with hd1 | hd2
  · -- Case (i): `d(v, w) = 1`
    have hsub : ({v, w} : Finset (gridBoxSet n m)).image Subtype.val ⊆ closedGridNbhd v.1 := by
      intro z hz
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rw [mem_closedGridNbhd_iff]
      · simp
      · omega
    refine not_isCritical_of_subset_closedGridNbhd_no_neg hvw_mem hsub fun y hy i hyeq ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy_eq | hy_eq
    · rw [hy_eq] at hyeq
      exact (antiLexLt_shiftOne_false v.1 i).ne hyeq.symm
    · rw [hy_eq] at hyeq
      exact hvw.asymm (hyeq ▸ antiLexLt_shiftOne_false v.1 i)
  · -- `d(v, w) = 2`
    rcases eq_shiftStep_two_or_shiftPair_of_intL1Dist_eq_two hd2 with
      ⟨i, hstep | hstep⟩ | ⟨u₁, u₂, hu12, hpair⟩
    · -- Case (iv): `w = shiftStep v i 2`
      by_cases hex : ∃ k : Fin n, i < k ∧ 0 < v.1 k
      · obtain ⟨k, hik, hvk⟩ := hex
        let zVec : Fin n → ℤ := shiftPair v.1 (i, true) (k, false)
        have hz_box : zVec ∈ gridBoxSet n m := by
          refine mem_gridBoxSet_iff.mpr fun t ↦ ?_
          dsimp only [zVec]
          rw [shiftPair_apply_of_ne v.1 (u := (i, true)) (v := (k, false)) hik.ne t]
          split_ifs with hti htk
          · subst hti
            have hwm := (mem_gridBoxSet_iff.mp w.2 t).2
            have hvt := (mem_gridBoxSet_iff.mp v.2 t).1
            rw [hstep, shiftStep_apply] at hwm; simp only [↓reduceIte] at hwm
            simp only [SignedCoord.signVal_mk_true]; omega
          · subst htk
            have hvm := (mem_gridBoxSet_iff.mp v.2 t).2
            simp only [SignedCoord.signVal_mk_false]; omega
          · exact mem_gridBoxSet_iff.mp v.2 t
        let z : gridBoxSet n m := ⟨zVec, hz_box⟩
        have hzv : antiLexLt z.1 v.1 := antiLexLt_shiftPair_false_of_lt v.1 hik
        have hdzw : intL1Dist z.1 w.1 = 2 := by
          have hw_eq : w.1 = shiftOne (shiftOne v.1 (i, true)) (i, true) := by
            ext t; rw [hstep, shiftStep_apply, shiftOne_apply, shiftOne_apply]
            by_cases ht : t = i <;> simp [ht]; omega
          rw [hw_eq, show z.1 = shiftOne (shiftOne v.1 (i, true)) (k, false) from
              shiftPair_def v.1 _ _, intL1Dist_shiftOne_shiftOne]
          simp [hik.ne']
        refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hvw_mem
          ⟨z, fun y hy ↦ ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hzv
          · exact hzv.trans hvw
        · refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty z {v, w}, fun p hp q hq ↦ ?_⟩
          have hdz : ∀ y ∈ ({v, w} : Finset (gridBoxSet n m)), intL1Dist z.1 y.1 ≤ 2 :=
            fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with hy_eq | hy_eq
            · rw [hy_eq, intL1Dist_comm, intL1Dist_self_shiftPair_of_ne v.1 hik.ne]
            · rw [hy_eq]; omega
          rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
            rcases Finset.mem_insert.mp hq with rfl | hqσ
          · simp
          · exact hdz q hqσ
          · rw [intL1Dist_comm]; exact hdz p hpσ
          · exact (mem_boxRipsComplex_iff.mp hvw_mem).2 p hpσ q hqσ
      · push Not at hex
        have hv_gt : ∀ k : Fin n, i < k → v.1 k = 0 := fun k hk ↦ by
          have h0 := (mem_gridBoxSet_iff.mp v.2 k).1; have := hex k hk; omega
        refine not_isCritical_boxMorseMatching_of_min_erase hvw_mem (v := v) (by simp)
          (fun y hy ↦ by
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy.2 with rfl | rfl
            · exact (hy.1 rfl).elim
            · exact hvw)
          fun x hxv hx_mem ↦ ?_
        have hxw : intL1Dist x.1 w.1 ≤ 2 :=
          (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) w
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, by simp⟩))
        obtain ⟨k, hk_lt, hk_gt⟩ := antiLexLt_iff.mp hxv
        have hki : k ≤ i := by
          by_contra hnot
          have hik : i < k := lt_of_not_ge hnot
          have h0 := (mem_gridBoxSet_iff.mp x.2 k).1
          rw [hv_gt k hik] at hk_lt; omega
        rcases eq_or_lt_of_le hki with rfl | hki_lt
        · have hsingle : (x.1 k - w.1 k).natAbs ≤ intL1Dist x.1 w.1 := by
            rw [intL1Dist_def, intL1Norm_def]
            exact Finset.single_le_sum (f := fun t : Fin n ↦ (x.1 t - w.1 t).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          rw [hstep] at hxw hsingle
          rw [shiftStep_apply] at hsingle; simp only [↓reduceIte] at hsingle; omega
        · have h2 := intL1Dist_sum_ge_two_coords x.1 w.1 hki_lt.ne
          have hxi : x.1 i = v.1 i := hk_gt i hki_lt
          rw [hstep] at hxw h2
          rw [shiftStep_apply, shiftStep_apply] at h2
          simp only [↓reduceIte, hki_lt.ne] at h2
          omega
    · -- `w = shiftStep v i (-2)` contradicts `v ≺ w`
      have hlt : antiLexLt w.1 v.1 := antiLexLt_iff.mpr
        ⟨i, by rw [hstep, shiftStep_apply]; simp,
          fun t ht ↦ by rw [hstep, shiftStep_apply]; simp [ht.ne']⟩
      exact (hvw.asymm hlt).elim
    · -- `w = shiftPair v u₁ u₂`, WLOG `u₁.1 < u₂.1`
      suffices hpair_ord : ∀ {a₁ a₂ : SignedCoord n}, a₁.1 < a₂.1 →
          w.1 = shiftPair v.1 a₁ a₂ →
          ¬ Order.IsCritical (boxMorseMatching n m) ⟨{v, w}, Or.inr hvw_mem⟩ by
        rcases lt_or_gt_of_ne hu12 with hlt | hgt
        · exact hpair_ord hlt hpair
        · exact hpair_ord hgt (by rwa [shiftPair_comm])
      intro a₁ a₂ ha12 hw_eq
      rcases a₁ with ⟨i, b₁⟩; rcases a₂ with ⟨j, b₂⟩
      dsimp only at ha12
      cases b₂
      · exact (hvw.asymm (hw_eq ▸ antiLexLt_shiftPair_false_of_lt v.1 ha12)).elim
      · cases b₁
        · -- Case (iii): `w = shiftPair v (i, false) (j, true)`
          have hvi : 0 < v.1 i := by
            have h0 := (mem_gridBoxSet_iff.mp w.2 i).1
            rw [hw_eq, shiftPair_apply_of_ne v.1 ha12.ne i] at h0
            simp only [↓reduceIte, SignedCoord.signVal_mk_false] at h0; omega
          let z : gridBoxSet n m := ⟨shiftOne v.1 (i, false), shiftOne_false_mem_gridBoxSet v.2 hvi⟩
          have hzv : antiLexLt z.1 v.1 := antiLexLt_shiftOne_false v.1 i
          refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hvw_mem
            ⟨z, fun y hy ↦ ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hzv
            · exact hzv.trans hvw
          · refine mem_boxRipsComplex_iff.mpr
              ⟨Finset.insert_nonempty z {v, w}, fun p hp q hq ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · simp
            · simp [z]
            · rw [hw_eq]; simp [z]
            · simp [z]
            · simp
            · omega
            · rw [intL1Dist_comm, hw_eq]; simp [z]
            · rw [intL1Dist_comm]; omega
            · simp
        · -- Case (ii): `w = shiftPair v (i, true) (j, true)` with `i < j`
          by_cases hex : ∃ s : Fin n, i < s ∧ 0 < v.1 s
          · obtain ⟨s, his, hvs⟩ := hex
            let zVec : Fin n → ℤ := shiftPair v.1 (i, true) (s, false)
            have hz_box : zVec ∈ gridBoxSet n m := by
              refine mem_gridBoxSet_iff.mpr fun t ↦ ?_
              dsimp only [zVec]
              rw [shiftPair_apply_of_ne v.1 (u := (i, true)) (v := (s, false)) his.ne t]
              split_ifs with hti hts
              · subst hti
                have hwm := (mem_gridBoxSet_iff.mp w.2 t).2
                have hvt := (mem_gridBoxSet_iff.mp v.2 t).1
                rw [hw_eq, shiftPair_apply_of_ne v.1 ha12.ne t] at hwm
                simp only [↓reduceIte, SignedCoord.signVal_mk_true] at hwm ⊢; omega
              · subst hts
                have hvm := (mem_gridBoxSet_iff.mp v.2 t).2
                simp only [SignedCoord.signVal_mk_false]; omega
              · exact mem_gridBoxSet_iff.mp v.2 t
            let z : gridBoxSet n m := ⟨zVec, hz_box⟩
            have hzv : antiLexLt z.1 v.1 := antiLexLt_shiftPair_false_of_lt v.1 his
            have hdzw : intL1Dist z.1 w.1 ≤ 2 := by
              rw [hw_eq, show z.1 = shiftPair v.1 (i, true) (s, false) from rfl,
                intL1Dist_shiftPair_shiftPair_left]
              split_ifs <;> omega
            refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hvw_mem
              ⟨z, fun y hy ↦ ?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact hzv
              · exact hzv.trans hvw
            · refine mem_boxRipsComplex_iff.mpr
                ⟨Finset.insert_nonempty z {v, w}, fun p hp q hq ↦ ?_⟩
              have hdz : ∀ y ∈ ({v, w} : Finset (gridBoxSet n m)), intL1Dist z.1 y.1 ≤ 2 :=
                fun y hy ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with hy_eq | hy_eq
                  · rw [hy_eq, intL1Dist_comm, intL1Dist_self_shiftPair_of_ne v.1 his.ne]
                  · rw [hy_eq]; exact hdzw
              rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
                rcases Finset.mem_insert.mp hq with rfl | hqσ
              · simp
              · exact hdz q hqσ
              · rw [intL1Dist_comm]; exact hdz p hpσ
              · exact (mem_boxRipsComplex_iff.mp hvw_mem).2 p hpσ q hqσ
          · push Not at hex
            have hv_gt : ∀ s : Fin n, i < s → v.1 s = 0 := fun s hs ↦ by
              have h0 := (mem_gridBoxSet_iff.mp v.2 s).1; have := hex s hs; omega
            refine not_isCritical_boxMorseMatching_of_min_erase hvw_mem (v := v) (by simp)
              (fun y hy ↦ by
                simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy.2 with rfl | rfl
                · exact (hy.1 rfl).elim
                · exact hvw)
              fun x hxv hx_mem ↦ ?_
            have hxw : intL1Dist x.1 w.1 ≤ 2 :=
              (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) w
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, by simp⟩))
            obtain ⟨k, hk_lt, hk_gt⟩ := antiLexLt_iff.mp hxv
            have hki : k ≤ i := by
              by_contra hnot
              have hik : i < k := lt_of_not_ge hnot
              have h0 := (mem_gridBoxSet_iff.mp x.2 k).1
              rw [hv_gt k hik] at hk_lt; omega
            have hxj : x.1 j = 0 := by
              rw [hk_gt j (lt_of_le_of_lt hki ha12), hv_gt j ha12]
            rcases eq_or_lt_of_le hki with rfl | hki_lt
            · have h2 := intL1Dist_sum_ge_two_coords x.1 w.1 ha12.ne
              rw [hw_eq] at hxw h2
              rw [shiftPair_apply_of_ne v.1 ha12.ne k, shiftPair_apply_of_ne v.1 ha12.ne j] at h2
              simp only [↓reduceIte, ha12.ne', SignedCoord.signVal_mk_true, hxj, hv_gt j ha12] at h2
              omega
            · have h3 := intL1Dist_sum_ge_three_coords x.1 w.1 hki_lt.ne (hki_lt.trans ha12).ne
                ha12.ne
              have hxi : x.1 i = v.1 i := hk_gt i hki_lt
              rw [hw_eq] at hxw h3
              rw [shiftPair_apply_of_ne v.1 ha12.ne k, shiftPair_apply_of_ne v.1 ha12.ne i,
                shiftPair_apply_of_ne v.1 ha12.ne j] at h3
              simp only [hki_lt.ne, (hki_lt.trans ha12).ne, ha12.ne', ↓reduceIte,
                SignedCoord.signVal_mk_true, hxj, hv_gt j ha12] at h3
              omega

/-- `boxMorseMatching n m` yields no critical cells of dimension `0` or `1` (`σ.card = 1` or
`σ.card = 2`). -/
theorem no_critical_dim_zero_or_one_boxMorseMatching {n m : ℕ} {σ : Finset (gridBoxSet n m)}
    (hσ : σ ∈ boxRipsComplex n m 2) (hcard : σ.card = 1 ∨ σ.card = 2) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ :=
  hcard.elim (not_isCritical_boxMorseMatching_of_card_one hσ)
    (not_isCritical_boxMorseMatching_of_card_two hσ)

/-! ### 5. Lemma 4.9: No Critical Cells of Dimension 2 -/

/-- `boxMorseMatching n m` yields no critical 2-simplices (`σ.card = 3`). -/
theorem not_isCritical_boxMorseMatching_of_card_three {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) (hcard : σ.card = 3) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  obtain ⟨v, hsub⟩ := triangle_subset_closedGridNbhd_box_of_mem hσ hcard
  let negIdx : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ∃ y ∈ σ, y.1 = shiftOne v.1 (i, false)
  have hneg_card_le : negIdx.card ≤ 3 := by
    have hinj : ∀ i ∈ negIdx, shiftOne v.1 (i, false) ∈ σ.image Subtype.val := fun i hi ↦ by
      obtain ⟨y, hy, hyeq⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨y, hy, hyeq⟩
    have hsub_img : negIdx.image (fun i : Fin n ↦ shiftOne v.1 (i, false)) ⊆
        σ.image Subtype.val := fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact hinj i hi
    have h1 := Finset.card_le_card hsub_img
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
          congrArg Prod.fst (shiftOne_injective_right v.1 h)),
        Finset.card_image_of_injective _ Subtype.coe_injective, hcard] at h1
    exact h1
  rcases (show negIdx.card = 0 ∨ negIdx.card = 1 ∨ negIdx.card = 2 ∨ negIdx.card = 3 by omega) with
    hc0 | hc1 | hc2 | hc3
  · -- Subcase (i): no negative shifts of `v` in `σ`
    refine not_isCritical_of_subset_closedGridNbhd_no_neg hσ hsub fun y hy i hyeq ↦ ?_
    have hi : i ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, y, hy, hyeq⟩
    rw [Finset.card_eq_zero.mp hc0] at hi
    exact Finset.notMem_empty i hi
  · -- Subcase (ii): exactly one negative shift `i₀` of `v` in `σ`
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc1
    have hi₀_mem : i₀ ∈ negIdx := hi₀_eq.symm ▸ Finset.mem_singleton_self i₀
    obtain ⟨y₀, hy₀σ, hy₀_eq⟩ := (Finset.mem_filter.mp hi₀_mem).2
    have hy₀_lt : ∀ y ∈ σ.erase y₀, antiLexLt y₀.1 y.1 := fun y hy ↦ by
      obtain ⟨hy_ne, hyσ⟩ := Finset.mem_erase.mp hy
      rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp
          (hsub (Finset.mem_image_of_mem _ hyσ)) with hvy | ⟨⟨j, b⟩, hvy⟩
      · rw [hy₀_eq, hvy]; exact antiLexLt_shiftOne_false v.1 i₀
      · cases b
        · have hj : j ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hyσ, hvy⟩
          rw [hi₀_eq, Finset.mem_singleton] at hj
          exact (hy_ne (Subtype.ext (hvy.trans (hj ▸ hy₀_eq.symm)))).elim
        · rw [hy₀_eq, hvy]
          exact (antiLexLt_shiftOne_false v.1 i₀).trans (antiLexLt_self_shiftOne_true v.1 j)
    by_cases hex : ∃ l : Fin n, i₀ < l ∧ 0 < v.1 l
    · obtain ⟨l, hil, hvl⟩ := hex
      let z : gridBoxSet n m := ⟨shiftOne v.1 (l, false), shiftOne_false_mem_gridBoxSet v.2 hvl⟩
      have hzy₀ : antiLexLt z.1 y₀.1 := hy₀_eq ▸ antiLexLt_shiftOne_false_of_lt v.1 hil
      refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, fun y hy ↦ ?_, ?_⟩
      · by_cases hyy₀ : y = y₀
        · exact hyy₀ ▸ hzy₀
        · exact hzy₀.trans (hy₀_lt y (Finset.mem_erase.mpr ⟨hyy₀, hy⟩))
      · exact insert_mem_boxRipsComplex_two_of_subset_closedGridNbhd hsub
          (mem_closedGridNbhd_iff.mpr (by simp [z]))
    · push Not at hex
      have hv_gt : ∀ l : Fin n, i₀ < l → v.1 l = 0 := fun l hl ↦ by
        have h0 := (mem_gridBoxSet_iff.mp v.2 l).1; have := hex l hl; omega
      refine not_isCritical_boxMorseMatching_of_min_erase hσ hy₀σ hy₀_lt fun x hxy₀ hx_mem ↦ ?_
      have herase_card : (σ.erase y₀).card = 2 := by rw [Finset.card_erase_of_mem hy₀σ, hcard]
      obtain ⟨y₁, y₂, hy₁₂, herase_eq⟩ := Finset.card_eq_two.mp herase_card
      have hy₁_er : y₁ ∈ σ.erase y₀ := by rw [herase_eq]; simp
      have hy₂_er : y₂ ∈ σ.erase y₀ := by rw [herase_eq]; simp
      have hy₁σ : y₁ ∈ σ := (Finset.mem_erase.mp hy₁_er).2
      have hy₂σ : y₂ ∈ σ := (Finset.mem_erase.mp hy₂_er).2
      have hy₁_nbhd : y₁.1 ∈ closedGridNbhd v.1 := hsub (Finset.mem_image_of_mem _ hy₁σ)
      have hy₂_nbhd : y₂.1 ∈ closedGridNbhd v.1 := hsub (Finset.mem_image_of_mem _ hy₂σ)
      have hy₁_ne0 : y₁.1 ≠ shiftOne v.1 (i₀, false) := fun h ↦
        (Finset.mem_erase.mp hy₁_er).1 (Subtype.ext (h.trans hy₀_eq.symm))
      have hy₂_ne0 : y₂.1 ≠ shiftOne v.1 (i₀, false) := fun h ↦
        (Finset.mem_erase.mp hy₂_er).1 (Subtype.ext (h.trans hy₀_eq.symm))
      have hd₁ : intL1Dist x.1 y₁.1 ≤ 2 := (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₁
        (Finset.mem_insert_of_mem hy₁_er)
      have hd₂ : intL1Dist x.1 y₂.1 ≤ 2 := (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₂
        (Finset.mem_insert_of_mem hy₂_er)
      obtain ⟨_, hcaseA | ⟨hxi, s, hsi, hxs, _⟩⟩ :=
        antiLexLt_shiftOne_false_cases x.2 hv_gt (hy₀_eq ▸ hxy₀)
      · exact hy₁₂ (Subtype.ext (eq_of_dist_le_two_of_le_sub_two hcaseA
          hy₁_nbhd hy₁_ne0 hy₂_nbhd hy₂_ne0 hd₁ hd₂))
      · have hy₁_nes : y₁.1 ≠ shiftOne v.1 (s, false) := fun h ↦ by
          have hs : s ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ s, y₁, hy₁σ, h⟩
          rw [hi₀_eq, Finset.mem_singleton] at hs; exact hsi.ne hs
        have hy₂_nes : y₂.1 ≠ shiftOne v.1 (s, false) := fun h ↦ by
          have hs : s ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ s, y₂, hy₂σ, h⟩
          rw [hi₀_eq, Finset.mem_singleton] at hs; exact hsi.ne hs
        exact hy₁₂ (Subtype.ext (eq_of_dist_le_two_of_sub_one_lt hsi.ne hxi hxs
          hy₁_nbhd hy₁_ne0 hy₁_nes hy₂_nbhd hy₂_ne0 hy₂_nes hd₁ hd₂))
  · -- Two negative shifts in `σ` (Subcase (iii) with `v ∈ σ`, or Subcase (iv))
    obtain ⟨a, b, hab, hneg_eq⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨j₀, i₀, hji, hneg_pair⟩ : ∃ j₀ i₀ : Fin n, j₀ < i₀ ∧ negIdx = {i₀, j₀} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, by rw [hneg_eq, Finset.pair_comm]⟩
      · exact ⟨b, a, hgt, hneg_eq⟩
    obtain ⟨y_i, hy_iσ, hy_i_eq⟩ :=
      (Finset.mem_filter.mp (by rw [hneg_pair]; simp : i₀ ∈ negIdx)).2
    obtain ⟨y_j, hy_jσ, hy_j_eq⟩ :=
      (Finset.mem_filter.mp (by rw [hneg_pair]; simp : j₀ ∈ negIdx)).2
    have hyij_ne : y_i ≠ y_j := fun h ↦
      hji.ne' (congrArg Prod.fst (shiftOne_injective_right v.1
        (hy_i_eq.symm.trans ((congrArg Subtype.val h).trans hy_j_eq))))
    have hvi : 0 < v.1 i₀ := by
      have h0 := (mem_gridBoxSet_iff.mp y_i.2 i₀).1
      rw [hy_i_eq, shiftOne_apply] at h0; simp only [↓reduceIte, SignedCoord.signVal_mk_false] at h0
      omega
    have hvj : 0 < v.1 j₀ := by
      have h0 := (mem_gridBoxSet_iff.mp y_j.2 j₀).1
      rw [hy_j_eq, shiftOne_apply] at h0; simp only [↓reduceIte, SignedCoord.signVal_mk_false] at h0
      omega
    have hrem_card : ((σ.erase y_i).erase y_j).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyij_ne.symm, hy_jσ⟩),
        Finset.card_erase_of_mem hy_iσ, hcard]
    obtain ⟨y₃, hy₃_eq_set⟩ := Finset.card_eq_one.mp hrem_card
    have hy₃_mem : y₃ ∈ (σ.erase y_i).erase y_j := by rw [hy₃_eq_set]; simp
    have hy₃_nej : y₃ ≠ y_j := (Finset.mem_erase.mp hy₃_mem).1
    have hy₃_nei : y₃ ≠ y_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃_mem).2).1
    have hy₃σ : y₃ ∈ σ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃_mem).2).2
    have hσ_eq : σ = {y_i, y_j, y₃} := by
      ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        by_cases h1 : y = y_i
        · exact Or.inl h1
        · by_cases h2 : y = y_j
          · exact Or.inr (Or.inl h2)
          · have : y ∈ (σ.erase y_i).erase y_j :=
              Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hy⟩⟩
            rw [hy₃_eq_set, Finset.mem_singleton] at this
            exact Or.inr (Or.inr this)
      · rintro (rfl | rfl | rfl) <;> assumption
    have hyij_lt : antiLexLt y_i.1 y_j.1 :=
      hy_i_eq ▸ hy_j_eq ▸ antiLexLt_shiftOne_false_of_lt v.1 hji
    rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp
        (hsub (Finset.mem_image_of_mem _ hy₃σ)) with hy₃v | ⟨⟨k₀, b₃⟩, hy₃_shift⟩
    · -- Subcase (iii) part 1: `y₃ = v`
      let zVec : Fin n → ℤ := shiftPair v.1 (i₀, false) (j₀, false)
      have hz_box : zVec ∈ gridBoxSet n m := by
        refine mem_gridBoxSet_iff.mpr fun t ↦ ?_
        dsimp only [zVec]
        rw [shiftPair_apply_of_ne v.1 (u := (i₀, false)) (v := (j₀, false)) hji.ne' t]
        have hvt := mem_gridBoxSet_iff.mp v.2 t
        split_ifs with h1 h2
        · subst h1; simp only [SignedCoord.signVal_mk_false]; omega
        · subst h2; simp only [SignedCoord.signVal_mk_false]; omega
        · exact hvt
      let z : gridBoxSet n m := ⟨zVec, hz_box⟩
      have hzyi : antiLexLt z.1 y_i.1 := by
        rw [hy_i_eq, show z.1 = shiftOne (shiftOne v.1 (i₀, false)) (j₀, false) from
          shiftPair_def v.1 _ _]
        exact antiLexLt_shiftOne_false (shiftOne v.1 (i₀, false)) j₀
      refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, fun y hy ↦ ?_, ?_⟩
      · rw [hσ_eq] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hzyi
        · exact hzyi.trans hyij_lt
        · exact (hzyi.trans hyij_lt).trans (hy_j_eq ▸ hy₃v ▸ antiLexLt_shiftOne_false v.1 j₀)
      · refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty z σ, fun p hp q hq ↦ ?_⟩
        have hdz : ∀ y ∈ σ, intL1Dist z.1 y.1 ≤ 2 := fun y hy ↦ by
          rw [hσ_eq] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · rw [hy_i_eq, intL1Dist_comm]; simp [z, zVec]
          · rw [hy_j_eq, intL1Dist_comm, show z.1 = shiftPair v.1 (j₀, false) (i₀, false) from
              shiftPair_comm v.1 _ _]; simp
          · rw [hy₃v, intL1Dist_comm, intL1Dist_self_shiftPair_of_ne v.1 hji.ne']
        rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
          rcases Finset.mem_insert.mp hq with rfl | hqσ
        · simp
        · exact hdz q hqσ
        · rw [intL1Dist_comm]; exact hdz p hpσ
        · exact (mem_boxRipsComplex_iff.mp hσ).2 p hpσ q hqσ
    · -- `y₃ = shiftOne v (k₀, b₃)`; `b₃ = false` impossible since `negIdx = {i₀, j₀}`
      cases b₃
      · have hk : k₀ ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, y₃, hy₃σ, hy₃_shift⟩
        rw [hneg_pair, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact (hy₃_nei (Subtype.ext (hy₃_shift.trans hy_i_eq.symm))).elim
        · exact (hy₃_nej (Subtype.ext (hy₃_shift.trans hy_j_eq.symm))).elim
      · -- Subcase (iv): `σ = {v^{i₀⁻}, v^{j₀⁻}, v^{k₀⁺}}` with `j₀ < i₀`
        have hy_i_lt : ∀ y ∈ σ.erase y_i, antiLexLt y_i.1 y.1 := fun y hy ↦ by
          rw [hσ_eq] at hy
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl | rfl
          · exact (hy.1 rfl).elim
          · exact hyij_lt
          · rw [hy_i_eq, hy₃_shift]
            exact (antiLexLt_shiftOne_false v.1 i₀).trans (antiLexLt_self_shiftOne_true v.1 k₀)
        by_cases hex : ∃ l : Fin n, i₀ < l ∧ 0 < v.1 l
        · obtain ⟨l, hil, hvl⟩ := hex
          let z : gridBoxSet n m := ⟨shiftOne v.1 (l, false), shiftOne_false_mem_gridBoxSet v.2 hvl⟩
          have hzyi : antiLexLt z.1 y_i.1 := hy_i_eq ▸ antiLexLt_shiftOne_false_of_lt v.1 hil
          refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, fun y hy ↦ ?_, ?_⟩
          · by_cases hyy : y = y_i
            · exact hyy ▸ hzyi
            · exact hzyi.trans (hy_i_lt y (Finset.mem_erase.mpr ⟨hyy, hy⟩))
          · exact insert_mem_boxRipsComplex_two_of_subset_closedGridNbhd hsub
              (mem_closedGridNbhd_iff.mpr (by simp [z]))
        · push Not at hex
          have hv_gt : ∀ l : Fin n, i₀ < l → v.1 l = 0 := fun l hl ↦ by
            have h0 := (mem_gridBoxSet_iff.mp v.2 l).1; have := hex l hl; omega
          by_cases hkj : k₀ < j₀
          · -- `k₀ < j₀ < i₀`: insert `z = v^{i₀⁻, j₀⁻, k₀⁺}`
            have hki : k₀ < i₀ := hkj.trans hji
            let zVec : Fin n → ℤ :=
              shiftOne (shiftPair v.1 (i₀, false) (j₀, false)) (k₀, true)
            have hz_eval : ∀ t : Fin n, zVec t =
                if t = k₀ then v.1 k₀ + 1
                else if t = i₀ then v.1 i₀ - 1
                else if t = j₀ then v.1 j₀ - 1
                else v.1 t := fun t ↦ by
              dsimp only [zVec]
              rw [shiftOne_apply]
              by_cases htk : t = k₀
              · subst htk
                rw [shiftPair_apply_of_ne v.1 (u := (i₀, false)) (v := (j₀, false)) hji.ne' t]
                simp [hki.ne, hkj.ne]
              · simp only [htk, ↓reduceIte]
                rw [shiftPair_apply_of_ne v.1 (u := (i₀, false)) (v := (j₀, false)) hji.ne' t]
                split_ifs <;> simp <;> omega
            have hvk_lt : v.1 k₀ < (m : ℤ) := by
              have hle := (mem_gridBoxSet_iff.mp y₃.2 k₀).2
              rw [hy₃_shift, shiftOne_apply] at hle
              simp only [↓reduceIte, SignedCoord.signVal_mk_true] at hle; omega
            have hz_box : zVec ∈ gridBoxSet n m := by
              refine mem_gridBoxSet_iff.mpr fun t ↦ ?_
              rw [hz_eval t]
              have hvt := mem_gridBoxSet_iff.mp v.2 t
              split_ifs with h1 h2 h3
              · subst h1; omega
              · subst h2; omega
              · subst h3; omega
              · exact hvt
            let z : gridBoxSet n m := ⟨zVec, hz_box⟩
            have hzyi : antiLexLt z.1 y_i.1 := by
              refine antiLexLt_iff.mpr ⟨j₀, ?_, fun t ht ↦ ?_⟩
              · dsimp only [z]; rw [hz_eval j₀, hy_i_eq, shiftOne_apply]
                simp [hkj.ne', hji.ne]
              · dsimp only [z]; rw [hz_eval t, hy_i_eq, shiftOne_apply]
                simp [(hkj.trans ht).ne', ht.ne']
                split_ifs <;> omega
            have hdz_i : intL1Dist z.1 y_i.1 = 2 :=
              hy_i_eq ▸ intL1Dist_shiftThree_shiftOne_fst v.1 hkj.ne'
            have hdz_j : intL1Dist z.1 y_j.1 = 2 :=
              hy_j_eq ▸ intL1Dist_shiftThree_shiftOne_snd v.1 hki.ne'
            have hdz_3 : intL1Dist z.1 y₃.1 = 2 :=
              hy₃_shift ▸ intL1Dist_shiftThree_shiftOne_thd v.1 hji.ne'
            refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ
              ⟨z, fun y hy ↦ ?_, ?_⟩
            · by_cases hyy : y = y_i
              · exact hyy ▸ hzyi
              · exact hzyi.trans (hy_i_lt y (Finset.mem_erase.mpr ⟨hyy, hy⟩))
            · refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty z σ, fun p hp q hq ↦ ?_⟩
              have hdz : ∀ y ∈ σ, intL1Dist z.1 y.1 ≤ 2 := fun y hy ↦ by
                rw [hσ_eq] at hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl | rfl <;> omega
              rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
                rcases Finset.mem_insert.mp hq with rfl | hqσ
              · simp
              · exact hdz q hqσ
              · rw [intL1Dist_comm]; exact hdz p hpσ
              · exact (mem_boxRipsComplex_iff.mp hσ).2 p hpσ q hqσ
          · -- `j₀ ≤ k₀`: matched from below at `y_i`
            have hjk : j₀ ≤ k₀ := le_of_not_gt hkj
            refine not_isCritical_boxMorseMatching_of_min_erase hσ hy_iσ hy_i_lt
              fun x hxyi hx_mem ↦ ?_
            have hy_j_ins : y_j ∈ insert x (σ.erase y_i) :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyij_ne.symm, hy_jσ⟩)
            have hy₃_ins : y₃ ∈ insert x (σ.erase y_i) :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy₃_nei, hy₃σ⟩)
            have hd_j : intL1Dist x.1 y_j.1 ≤ 2 :=
              (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y_j hy_j_ins
            have hd_3 : intL1Dist x.1 y₃.1 ≤ 2 :=
              (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₃ hy₃_ins
            obtain ⟨hx_gt, hcaseA | ⟨hxi, s, hsi, hxs, hx_mid⟩⟩ :=
              antiLexLt_shiftOne_false_cases x.2 hv_gt (hy_i_eq ▸ hxyi)
            · have hy_j_nbhd : y_j.1 ∈ closedGridNbhd v.1 := hsub (Finset.mem_image_of_mem _ hy_jσ)
              have hy₃_nbhd : y₃.1 ∈ closedGridNbhd v.1 := hsub (Finset.mem_image_of_mem _ hy₃σ)
              have hy_j_ne0 : y_j.1 ≠ shiftOne v.1 (i₀, false) := fun h ↦
                hyij_ne (Subtype.ext (hy_i_eq.trans h.symm))
              have hy₃_ne0 : y₃.1 ≠ shiftOne v.1 (i₀, false) := fun h ↦
                hy₃_nei (Subtype.ext (h.trans hy_i_eq.symm))
              exact hy₃_nej (Subtype.ext (eq_of_dist_le_two_of_le_sub_two hcaseA
                hy₃_nbhd hy₃_ne0 hy_j_nbhd hy_j_ne0 hd_3 hd_j))
            · by_cases hsj : s = j₀
              · subst hsj
                -- Since `s ≤ k₀`, `intL1Dist x y₃ ≥ 3`
                rw [hy₃_shift] at hd_3
                rcases eq_or_lt_of_le hjk with rfl | hsk
                · have h2 := intL1Dist_sum_ge_two_coords x.1 (shiftOne v.1 (s, true)) hsi.ne
                  rw [shiftOne_apply, shiftOne_apply] at h2
                  simp only [↓reduceIte, hsi.ne', SignedCoord.signVal_mk_true] at h2; omega
                · rcases lt_trichotomy k₀ i₀ with hki | rfl | hik
                  · have hxk : x.1 k₀ = v.1 k₀ := hx_mid k₀ hsk hki
                    have h3 := intL1Dist_sum_ge_three_coords x.1 (shiftOne v.1 (k₀, true))
                      hsi.ne hsk.ne hki.ne'
                    rw [shiftOne_apply, shiftOne_apply, shiftOne_apply] at h3
                    simp only [↓reduceIte, hsk.ne, hki.ne', SignedCoord.signVal_mk_true] at h3
                    omega
                  · have h2 := intL1Dist_sum_ge_two_coords x.1 (shiftOne v.1 (k₀, true)) hsi.ne
                    rw [shiftOne_apply, shiftOne_apply] at h2
                    simp only [↓reduceIte, hsi.ne, SignedCoord.signVal_mk_true] at h2; omega
                  · have hxk : x.1 k₀ = 0 := hx_gt k₀ hik
                    have hvk0 : v.1 k₀ = 0 := hv_gt k₀ hik
                    have h3 := intL1Dist_sum_ge_three_coords x.1 (shiftOne v.1 (k₀, true))
                      hsi.ne hsk.ne hik.ne
                    rw [shiftOne_apply, shiftOne_apply, shiftOne_apply] at h3
                    simp only [↓reduceIte, hsk.ne, hik.ne, SignedCoord.signVal_mk_true] at h3
                    omega
              · have hy_j_nbhd : y_j.1 ∈ closedGridNbhd v.1 :=
                  hsub (Finset.mem_image_of_mem _ hy_jσ)
                have hy₃_nbhd : y₃.1 ∈ closedGridNbhd v.1 :=
                  hsub (Finset.mem_image_of_mem _ hy₃σ)
                have hy_j_ne0 : y_j.1 ≠ shiftOne v.1 (i₀, false) := fun h ↦
                  hyij_ne (Subtype.ext (hy_i_eq.trans h.symm))
                have hy₃_ne0 : y₃.1 ≠ shiftOne v.1 (i₀, false) := fun h ↦
                  hy₃_nei (Subtype.ext (h.trans hy_i_eq.symm))
                have hy_j_nes : y_j.1 ≠ shiftOne v.1 (s, false) := fun h ↦
                  hsj (congrArg Prod.fst (shiftOne_injective_right v.1 (hy_j_eq.symm.trans h))).symm
                have hy₃_nes : y₃.1 ≠ shiftOne v.1 (s, false) := fun h ↦ by
                  have := shiftOne_injective_right v.1 (hy₃_shift.symm.trans h)
                  simp at this
                exact hy₃_nej (Subtype.ext (eq_of_dist_le_two_of_sub_one_lt hsi.ne hxi hxs
                  hy₃_nbhd hy₃_ne0 hy₃_nes hy_j_nbhd hy_j_ne0 hy_j_nes hd_3 hd_j))
  · -- Subcase (iii) part 2: three negative shifts in `σ`
    obtain ⟨a, b, c, hab, hac, hbc, hneg_eq⟩ := Finset.card_eq_three.mp hc3
    have hsort : ∃ k₀ j₀ i₀ : Fin n, k₀ < j₀ ∧ j₀ < i₀ ∧ negIdx = {i₀, j₀, k₀} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, h1, h3, by
          rw [hneg_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact ⟨a, c, b, h2, h3, by
          rw [hneg_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact (lt_asymm (h1.trans h3) h2).elim
      · exact ⟨c, a, b, h2, h1, by
          rw [hneg_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact ⟨b, a, c, h1, h2, by
          rw [hneg_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact (lt_asymm (h3.trans h1) h2).elim
      · exact ⟨b, c, a, h3, h2, by
          rw [hneg_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact ⟨c, b, a, h3, h1, hneg_eq⟩
    obtain ⟨k₀, j₀, i₀, hkj, hji, hneg_triple⟩ := hsort
    have hki : k₀ < i₀ := hkj.trans hji
    obtain ⟨y_i, hy_iσ, hy_i_eq⟩ :=
      (Finset.mem_filter.mp (by rw [hneg_triple]; simp : i₀ ∈ negIdx)).2
    obtain ⟨y_j, hy_jσ, hy_j_eq⟩ :=
      (Finset.mem_filter.mp (by rw [hneg_triple]; simp : j₀ ∈ negIdx)).2
    obtain ⟨y_k, hy_kσ, hy_k_eq⟩ :=
      (Finset.mem_filter.mp (by rw [hneg_triple]; simp : k₀ ∈ negIdx)).2
    have hσ_eq : σ = {y_i, y_j, y_k} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · have hne1 : y_i ≠ y_j := fun h ↦
          hji.ne' (congrArg Prod.fst (shiftOne_injective_right v.1
            (hy_i_eq.symm.trans ((congrArg Subtype.val h).trans hy_j_eq))))
        have hne2 : y_i ≠ y_k := fun h ↦
          hki.ne' (congrArg Prod.fst (shiftOne_injective_right v.1
            (hy_i_eq.symm.trans ((congrArg Subtype.val h).trans hy_k_eq))))
        have hne3 : y_j ≠ y_k := fun h ↦
          hkj.ne' (congrArg Prod.fst (shiftOne_injective_right v.1
            (hy_j_eq.symm.trans ((congrArg Subtype.val h).trans hy_k_eq))))
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton, hcard]
    let zVec : Fin n → ℤ := shiftOne (shiftPair v.1 (i₀, false) (j₀, false)) (k₀, false)
    have hz_eval : ∀ t : Fin n, zVec t =
        if t = k₀ then v.1 k₀ - 1
        else if t = i₀ then v.1 i₀ - 1
        else if t = j₀ then v.1 j₀ - 1
        else v.1 t := fun t ↦ by
      dsimp only [zVec]
      rw [shiftOne_apply]
      by_cases htk : t = k₀
      · subst htk
        rw [shiftPair_apply_of_ne v.1 (u := (i₀, false)) (v := (j₀, false)) hji.ne' t]
        simp [hki.ne, hkj.ne]; omega
      · simp only [htk, ↓reduceIte]
        rw [shiftPair_apply_of_ne v.1 (u := (i₀, false)) (v := (j₀, false)) hji.ne' t]
        split_ifs <;> simp <;> omega
    have hvi : 0 < v.1 i₀ := by
      have h0 := (mem_gridBoxSet_iff.mp y_i.2 i₀).1
      rw [hy_i_eq, shiftOne_apply] at h0; simp only [↓reduceIte, SignedCoord.signVal_mk_false] at h0
      omega
    have hvj : 0 < v.1 j₀ := by
      have h0 := (mem_gridBoxSet_iff.mp y_j.2 j₀).1
      rw [hy_j_eq, shiftOne_apply] at h0; simp only [↓reduceIte, SignedCoord.signVal_mk_false] at h0
      omega
    have hvk : 0 < v.1 k₀ := by
      have h0 := (mem_gridBoxSet_iff.mp y_k.2 k₀).1
      rw [hy_k_eq, shiftOne_apply] at h0; simp only [↓reduceIte, SignedCoord.signVal_mk_false] at h0
      omega
    have hz_box : zVec ∈ gridBoxSet n m := by
      refine mem_gridBoxSet_iff.mpr fun t ↦ ?_
      rw [hz_eval t]; have hvt := mem_gridBoxSet_iff.mp v.2 t
      split_ifs with h1 h2 h3
      · subst h1; omega
      · subst h2; omega
      · subst h3; omega
      · exact hvt
    let z : gridBoxSet n m := ⟨zVec, hz_box⟩
    have hzyi : antiLexLt z.1 y_i.1 := by
      refine antiLexLt_iff.mpr ⟨j₀, ?_, fun t ht ↦ ?_⟩
      · dsimp only [z]; rw [hz_eval j₀, hy_i_eq, shiftOne_apply]
        simp [hkj.ne', hji.ne]
      · dsimp only [z]; rw [hz_eval t, hy_i_eq, shiftOne_apply]
        simp [(hkj.trans ht).ne', ht.ne']
        split_ifs <;> omega
    have hdz_i : intL1Dist z.1 y_i.1 = 2 :=
      hy_i_eq ▸ intL1Dist_shiftThree_shiftOne_fst v.1 hkj.ne'
    have hdz_j : intL1Dist z.1 y_j.1 = 2 :=
      hy_j_eq ▸ intL1Dist_shiftThree_shiftOne_snd v.1 hki.ne'
    have hdz_k : intL1Dist z.1 y_k.1 = 2 :=
      hy_k_eq ▸ intL1Dist_shiftThree_shiftOne_thd v.1 hji.ne'
    refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, fun y hy ↦ ?_, ?_⟩
    · rw [hσ_eq] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hzyi
      · exact hzyi.trans (hy_i_eq ▸ hy_j_eq ▸ antiLexLt_shiftOne_false_of_lt v.1 hji)
      · exact hzyi.trans (hy_i_eq ▸ hy_k_eq ▸ antiLexLt_shiftOne_false_of_lt v.1 hki)
    · refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty z σ, fun p hp q hq ↦ ?_⟩
      have hdz : ∀ y ∈ σ, intL1Dist z.1 y.1 ≤ 2 := fun y hy ↦ by
        rw [hσ_eq] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> omega
      rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
        rcases Finset.mem_insert.mp hq with rfl | hqσ
      · simp
      · exact hdz q hqσ
      · rw [intL1Dist_comm]; exact hdz p hpσ
      · exact (mem_boxRipsComplex_iff.mp hσ).2 p hpσ q hqσ

/-! ### 6. Lemma 4.10: No Critical Cells of Dimension 4 or More -/

/-- `boxMorseMatching n m` yields no critical cells of dimension 4 or more (`5 ≤ σ.card`). -/
theorem not_isCritical_boxMorseMatching_of_five_le_card {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) (hcard : 5 ≤ σ.card) :
    ¬ Order.IsCritical (boxMorseMatching n m) ⟨σ, Or.inr hσ⟩ := by
  obtain ⟨v, hsub⟩ := exists_closedGridNbhd_superset_of_five_le_card_boxRipsComplex hσ hcard
  let negIdx : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ∃ y ∈ σ, y.1 = shiftOne v.1 (i, false)
  rcases negIdx.eq_empty_or_nonempty with hEmpty | hNe
  · -- Case (i): no negative shifts of `v` in `σ`
    refine not_isCritical_of_subset_closedGridNbhd_no_neg hσ hsub fun y hy i hyeq ↦ ?_
    have hi : i ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, y, hy, hyeq⟩
    rw [hEmpty] at hi; exact Finset.notMem_empty i hi
  · -- Case (ii): at least one negative shift of `v` in `σ`
    let j₀ : Fin n := negIdx.max' hNe
    have hj₀_mem : j₀ ∈ negIdx := Finset.max'_mem negIdx hNe
    obtain ⟨y₀, hy₀σ, hy₀_eq⟩ := (Finset.mem_filter.mp hj₀_mem).2
    have hy₀_lt : ∀ y ∈ σ.erase y₀, antiLexLt y₀.1 y.1 := fun y hy ↦ by
      obtain ⟨hy_ne, hyσ⟩ := Finset.mem_erase.mp hy
      rcases mem_closedGridNbhd_iff_eq_or_exists_shiftOne.mp
          (hsub (Finset.mem_image_of_mem _ hyσ)) with hvy | ⟨⟨p, b⟩, hvy⟩
      · rw [hy₀_eq, hvy]; exact antiLexLt_shiftOne_false v.1 j₀
      · cases b
        · have hp_mem : p ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ p, y, hyσ, hvy⟩
          have hp_le : p ≤ j₀ := Finset.le_max' negIdx p hp_mem
          rcases eq_or_lt_of_le hp_le with rfl | hp_lt
          · exact (hy_ne (Subtype.ext (hvy.trans hy₀_eq.symm))).elim
          · rw [hy₀_eq, hvy]; exact antiLexLt_shiftOne_false_of_lt v.1 hp_lt
        · rw [hy₀_eq, hvy]
          exact (antiLexLt_shiftOne_false v.1 j₀).trans (antiLexLt_self_shiftOne_true v.1 p)
    by_cases hex : ∃ l : Fin n, j₀ < l ∧ 0 < v.1 l
    · obtain ⟨l, hjl, hvl⟩ := hex
      let z : gridBoxSet n m := ⟨shiftOne v.1 (l, false), shiftOne_false_mem_gridBoxSet v.2 hvl⟩
      have hzy₀ : antiLexLt z.1 y₀.1 := hy₀_eq ▸ antiLexLt_shiftOne_false_of_lt v.1 hjl
      refine not_isCritical_boxMorseMatching_of_exists_lt_insert_mem hσ ⟨z, fun y hy ↦ ?_, ?_⟩
      · by_cases hyy₀ : y = y₀
        · exact hyy₀ ▸ hzy₀
        · exact hzy₀.trans (hy₀_lt y (Finset.mem_erase.mpr ⟨hyy₀, hy⟩))
      · exact insert_mem_boxRipsComplex_two_of_subset_closedGridNbhd hsub
          (mem_closedGridNbhd_iff.mpr (by simp [z]))
    · push Not at hex
      have hv_gt : ∀ l : Fin n, j₀ < l → v.1 l = 0 := fun l hl ↦ by
        have h0 := (mem_gridBoxSet_iff.mp v.2 l).1; have := hex l hl; omega
      refine not_isCritical_boxMorseMatching_of_min_erase hσ hy₀σ hy₀_lt fun x hxy₀ hx_mem ↦ ?_
      have herase_ge : 4 ≤ (σ.erase y₀).card := by
        rw [Finset.card_erase_of_mem hy₀σ]; omega
      obtain ⟨_, hcaseA | ⟨hxj, s, hsj, hxs, _⟩⟩ :=
        antiLexLt_shiftOne_false_cases x.2 hv_gt (hy₀_eq ▸ hxy₀)
      · obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (σ.erase y₀).card)
        have hy₁_nbhd : y₁.1 ∈ closedGridNbhd v.1 :=
          hsub (Finset.mem_image_of_mem _ (Finset.mem_erase.mp hy₁).2)
        have hy₂_nbhd : y₂.1 ∈ closedGridNbhd v.1 :=
          hsub (Finset.mem_image_of_mem _ (Finset.mem_erase.mp hy₂).2)
        have hy₁_ne0 : y₁.1 ≠ shiftOne v.1 (j₀, false) := fun h ↦
          (Finset.mem_erase.mp hy₁).1 (Subtype.ext (h.trans hy₀_eq.symm))
        have hy₂_ne0 : y₂.1 ≠ shiftOne v.1 (j₀, false) := fun h ↦
          (Finset.mem_erase.mp hy₂).1 (Subtype.ext (h.trans hy₀_eq.symm))
        have hd₁ : intL1Dist x.1 y₁.1 ≤ 2 :=
          (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₁ (Finset.mem_insert_of_mem hy₁)
        have hd₂ : intL1Dist x.1 y₂.1 ≤ 2 :=
          (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₂ (Finset.mem_insert_of_mem hy₂)
        exact hy₁₂ (Subtype.ext (eq_of_dist_le_two_of_le_sub_two hcaseA
          hy₁_nbhd hy₁_ne0 hy₂_nbhd hy₂_ne0 hd₁ hd₂))
      · let T : Finset (gridBoxSet n m) :=
          (σ.erase y₀).filter fun y ↦ y.1 ≠ shiftOne v.1 (s, false)
        have hT_card : 1 < T.card := by
          let bad : Finset (gridBoxSet n m) :=
            (σ.erase y₀).filter fun y ↦ y.1 = shiftOne v.1 (s, false)
          have hbad_le : bad.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
            Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have hsum := Finset.card_filter_add_card_filter_not
            (s := σ.erase y₀) (p := fun y : gridBoxSet n m ↦ y.1 = shiftOne v.1 (s, false))
          have hbad_eq : bad = (σ.erase y₀).filter fun y ↦ y.1 = shiftOne v.1 (s, false) := rfl
          have hT_eq : T = (σ.erase y₀).filter fun y ↦ ¬ y.1 = shiftOne v.1 (s, false) := rfl
          rw [← hbad_eq, ← hT_eq] at hsum
          omega
        obtain ⟨y₁, hy₁T, y₂, hy₂T, hy₁₂⟩ := Finset.one_lt_card.mp hT_card
        have hy₁ := (Finset.mem_filter.mp hy₁T).1
        have hy₂ := (Finset.mem_filter.mp hy₂T).1
        have hy₁_nes : y₁.1 ≠ shiftOne v.1 (s, false) := (Finset.mem_filter.mp hy₁T).2
        have hy₂_nes : y₂.1 ≠ shiftOne v.1 (s, false) := (Finset.mem_filter.mp hy₂T).2
        have hy₁_nbhd : y₁.1 ∈ closedGridNbhd v.1 :=
          hsub (Finset.mem_image_of_mem _ (Finset.mem_erase.mp hy₁).2)
        have hy₂_nbhd : y₂.1 ∈ closedGridNbhd v.1 :=
          hsub (Finset.mem_image_of_mem _ (Finset.mem_erase.mp hy₂).2)
        have hy₁_ne0 : y₁.1 ≠ shiftOne v.1 (j₀, false) := fun h ↦
          (Finset.mem_erase.mp hy₁).1 (Subtype.ext (h.trans hy₀_eq.symm))
        have hy₂_ne0 : y₂.1 ≠ shiftOne v.1 (j₀, false) := fun h ↦
          (Finset.mem_erase.mp hy₂).1 (Subtype.ext (h.trans hy₀_eq.symm))
        have hd₁ : intL1Dist x.1 y₁.1 ≤ 2 :=
          (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₁ (Finset.mem_insert_of_mem hy₁)
        have hd₂ : intL1Dist x.1 y₂.1 ≤ 2 :=
          (mem_boxRipsComplex_iff.mp hx_mem).2 x (by simp) y₂ (Finset.mem_insert_of_mem hy₂)
        exact hy₁₂ (Subtype.ext (eq_of_dist_le_two_of_sub_one_lt hsj.ne hxj hxs
          hy₁_nbhd hy₁_ne0 hy₁_nes hy₂_nbhd hy₂_ne0 hy₂_nes hd₁ hd₂))

/-! ### 7. Concentration of Critical Cells in Dimension 3 -/

/-- Every critical face of `boxMorseMatching n m` is a 3-simplex (`γ.1.card = 4`). -/
theorem card_eq_four_of_criticalFace_boxMorseMatching {n m : ℕ}
    (γ : (boxRipsComplex n m 2).CriticalFace (boxMorseMatching n m)) : γ.1.card = 4 := by
  obtain ⟨hγ_mem, hγ_crit⟩ := γ.2
  have hpos : 1 ≤ γ.1.card := Finset.card_pos.mpr (mem_boxRipsComplex_iff.mp hγ_mem).1
  have hne1 : γ.1.card ≠ 1 := fun h ↦ not_isCritical_boxMorseMatching_of_card_one hγ_mem h hγ_crit
  have hne2 : γ.1.card ≠ 2 := fun h ↦ not_isCritical_boxMorseMatching_of_card_two hγ_mem h hγ_crit
  have hne3 : γ.1.card ≠ 3 := fun h ↦ not_isCritical_boxMorseMatching_of_card_three hγ_mem h hγ_crit
  have hlt5 : ¬ 5 ≤ γ.1.card := fun h ↦
    not_isCritical_boxMorseMatching_of_five_le_card hγ_mem h hγ_crit
  omega

end Papers.arxiv_2511_04238
