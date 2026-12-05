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

public import Papers.arxiv_2511_04238.Defs
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsLattice
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators

/-!
# Simplicial Preliminaries, Box Exhaustion, and Step-Link Complexes

Simplicial homotopy preliminaries, integer-lattice Vietoris–Rips complexes, Cayley word-metric
bridges, box clamping retractions, anti-lexicographic step-link complexes, and coordinate-bound
filtrations for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips Complexes of Integer Lattices*),
proved under standard Lean axioms.

## Main declarations
- Preliminaries: `link_deletion_wedge_homotopyEquiv`, `isDominatedBy_iff_forall_insert_mem`,
  `flag_homotopyEquiv_restrict_compl_of_closedNeighborhood_subset`.
- Rips, clamping, Cayley & box exhaustion: `intRipsComplex`, `intRipsClampSimplicialMap`,
  `stdIntGenSet`, `stdIntCayleyIso`, `boxGraph`, `boxRipsComplex`, `cubeRipsComplex`,
  `contractibleSpace_intRipsComplex_of_forall_boxRipsComplex`.
- Truncated boxes & step-link reduction: `gridBoxOrderIso`, `boxVertexAt`, `remBoxSet`,
  `shiftedRemBoxSet`, `stepLinkSet`, `nonempty_stepLinkSet`, `stepLinkComplex`,
  `contractibleSpace_boxRipsComplex_of_forall_stepLinkComplex`.
- Vertex subsets: `leHalfFloorSet`, `pairHalfCeilSet`, `ltHalfFloorSet`, `tripleBoundSet`,
  `quadBoundSet`, `strictQuadSupportSet`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  `\label{Preliminaries}` (`\label{Link and Deletion}`,
  L234–301), `\label{sec:vr1}` (L323–812), `\label{prop:retract}` (L1581–1589).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Topology Combinatorics.Grid SimpleGraph TauCeti TauCeti.SetLike ContinuousMap
open scoped Topology.Homotopy

noncomputable section

/-! ### 1. Simplicial Preliminaries: Link-Deletion Wedge and Flag Vertex Domination -/

/-- If the link-to-deletion map of a vertex `v` in an abstract simplicial complex `K` is
nullhomotopic, then `|K|` is homotopy equivalent to the wedge sum of `|K \ {v}|` and the
unreduced suspension `Σ |lk(v, K)|`. -/
theorem link_deletion_wedge_homotopyEquiv {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {v : ι}
    (hnull : (K.linkToRestrictCompl v).Nullhomotopic) :
    ∃ d₀ : (K.restrict ({v}ᶜ : Set ι)).Realization,
      Nonempty (K.Realization ≃ₕ AbstractSimplicialComplex.BinaryWedgeSum d₀
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
            {v}).Realization)) :=
  K.exists_homotopyEquiv_wedge_of_link_nullhomotopic hnull

/-- Vertex `a` is dominated by `b` in `K` iff `a ≠ b` and adjoining `b` to any simplex of `K`
containing `a` again yields a simplex of `K`. -/
theorem isDominatedBy_iff_forall_insert_mem {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {a b : ι} :
    K.IsDominatedBy a b ↔ a ≠ b ∧ ∀ σ ∈ K, a ∈ σ → insert b σ ∈ K :=
  K.isDominatedBy_iff_insert

/-- In a flag simplicial complex `K`, if `a ≠ b` and `N[a, K] ⊆ N[b, K]`, then `|K|` is
homotopy equivalent to `|K \ {a}|`. -/
theorem flag_homotopyEquiv_restrict_compl_of_closedNeighborhood_subset {ι : Type*}
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) {a b : ι} (hab : a ≠ b)
    (hsub : K.closedNeighborhood a ⊆ K.closedNeighborhood b) :
    Nonempty (K.Realization ≃ₕ (K.restrict ({a}ᶜ : Set ι)).Realization) :=
  ⟨hflag.homotopyEquivRestrictComplOfClosedNeighborhoodSubset hab hsub⟩

/-! ### 2. Integer Lattice Rips Complexes, Box Clamping, and Cayley Bridge -/

/-- The Vietoris–Rips complex $\mathcal{VR}(\mathbb{Z}^n; r)$ of $\mathbb{Z}^n$ at scale $r$. -/
def intRipsComplex (n r : ℕ) : AbstractSimplicialComplex (Fin n → ℤ) :=
  (intLatticeGraph n).ripsComplex r
lemma intRipsComplex_def (n r : ℕ) :
    intRipsComplex n r = (intLatticeGraph n).ripsComplex r := by rfl
@[simp, grind =] theorem mem_intRipsComplex_iff {n r : ℕ} {σ : Finset (Fin n → ℤ)} :
    σ ∈ intRipsComplex n r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, intL1Dist x y ≤ r := by
  rw [intRipsComplex_def, mem_ripsComplex_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [intLatticeGraph_dist_eq_intL1Dist]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(connected_intLatticeGraph n) x y, h⟩⟩

/-- `intRipsComplex n r` is a flag complex. -/
theorem isFlag_intRipsComplex (n r : ℕ) : (intRipsComplex n r).IsFlag := by
  rw [intRipsComplex_def]; exact isFlag_ripsComplex (intLatticeGraph n) r

/-- Adjacency in the `1`-skeleton of `intRipsComplex n r`. -/
@[grind =] theorem oneSkeleton_intRipsComplex_adj {n r : ℕ} {x y : Fin n → ℤ} :
    (intRipsComplex n r).oneSkeleton.Adj x y ↔ x ≠ y ∧ intL1Dist x y ≤ r := by
  rw [intRipsComplex_def, oneSkeleton_ripsComplex, ripsGraph_adj,
    intLatticeGraph_dist_eq_intL1Dist]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(connected_intLatticeGraph n) x y, h⟩⟩

/-- Monotonicity of `intRipsComplex n r` in `r`. -/
theorem intRipsComplex_mono {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    intRipsComplex n r₁ ≤ intRipsComplex n r₂ :=
  fun _ hσ ↦ mem_intRipsComplex_iff.mpr ⟨(mem_intRipsComplex_iff.mp hσ).1,
    fun x hx y hy ↦ ((mem_intRipsComplex_iff.mp hσ).2 x hx y hy).trans h⟩

@[simp] theorem intRipsComplex_zero (n : ℕ) : intRipsComplex n 0 = ⊥ := by
  rw [intRipsComplex_def, ripsComplex_zero]

/-- Realization homeomorphism between `intRipsComplex n r` and `vietorisRipsComplexLE` on
`PiLp 1 (fun _ : Fin n ↦ ℤ)`. -/
def intRipsRealizationHomeomorphVietorisRipsLE (n r : ℕ) :
    (intRipsComplex n r).Realization ≃ₜ
      (AbstractSimplicialComplex.vietorisRipsComplexLE
        (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization := by
  rw [intRipsComplex_def]; exact intLatticeRipsRealizationHomeomorph n r

/-- Equivalence between `ZaremskyRipsContractibilityConjectureAt n` and contractibility of
`(intRipsComplex n r).Realization` for all `r ≥ n`. -/
theorem zaremskyRipsContractibilityConjectureAt_iff_intRipsComplex {n : ℕ} :
    ZaremskyRipsContractibilityConjectureAt n ↔
      ∀ r : ℕ, n ≤ r → ContractibleSpace (intRipsComplex n r).Realization := by
  rw [zaremskyRipsContractibilityConjectureAt_iff]
  exact forall₂_congr fun r _ ↦ by rw [intRipsComplex_def]

/-- Every `closedGridNbhd x` is a simplex of `intRipsComplex n 2`. -/
theorem closedGridNbhd_mem_intRipsComplex_two {n : ℕ} (x : Fin n → ℤ) :
    closedGridNbhd x ∈ intRipsComplex n 2 := by
  refine mem_intRipsComplex_iff.mpr
    ⟨⟨x, mem_closedGridNbhd_iff.mpr (by simp)⟩, fun a ha b hb ↦ ?_⟩
  calc intL1Dist a b ≤ intL1Dist a x + intL1Dist x b := intL1Dist_triangle a x b
    _ = intL1Dist x a + intL1Dist x b := by rw [intL1Dist_comm a x]
    _ ≤ 1 + 1 := Nat.add_le_add (mem_closedGridNbhd_iff.mp ha) (mem_closedGridNbhd_iff.mp hb)

/-- Simplex membership characterization for any vertex restriction of `intRipsComplex n r`. -/
theorem mem_restrict_intRipsComplex_iff {n r : ℕ} {S : Set (Fin n → ℤ)} {σ : Finset S} :
    σ ∈ (intRipsComplex n r).restrict S ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, intL1Dist x.1 y.1 ≤ r := by
  have hcoe : ((@Finset.image _ _ (Classical.decEq _) Subtype.val σ : Finset (Fin n → ℤ)) :
      Set (Fin n → ℤ)) = Subtype.val '' (σ : Set S) :=
    @Finset.coe_image _ _ (Classical.decEq _) _ _
  have hmem : ∀ z : Fin n → ℤ,
      z ∈ @Finset.image _ _ (Classical.decEq _) Subtype.val σ ↔ ∃ x ∈ σ, x.1 = z := fun z ↦ by
    rw [← Finset.mem_coe, hcoe, Set.mem_image]; simp
  rw [AbstractSimplicialComplex.mem_restrict_iff, mem_intRipsComplex_iff, ← Finset.coe_nonempty,
    hcoe, Set.image_nonempty, Finset.coe_nonempty]
  refine and_congr_right fun _ ↦ ?_; simp only [hmem]
  exact ⟨fun h x hx y hy ↦ h x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩,
    fun h _ ⟨x, hx, hx₁⟩ _ ⟨y, hy, hy₁⟩ ↦ by subst hx₁ hy₁; exact h x hx y hy⟩

/-- Simplicial subtype inclusion map from `(intRipsComplex n r).restrict S` into
`intRipsComplex n r`. -/
def intRipsRestrictInclusion {n r : ℕ} (S : Set (Fin n → ℤ)) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((intRipsComplex n r).restrict S).toPreAbstractSimplicialComplex
      (intRipsComplex n r).toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_restrict_intRipsComplex_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_intRipsComplex_iff]
    refine ⟨hσ.1.image _, fun u hu v hv ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact hσ.2 x hx y hy
theorem intRipsRestrictInclusion_def {n r : ℕ} (S : Set (Fin n → ℤ)) :
    ⇑(intRipsRestrictInclusion (n := n) (r := r) S) = Subtype.val := by rfl
@[simp, grind =] theorem intRipsRestrictInclusion_apply {n r : ℕ} (S : Set (Fin n → ℤ)) (u : S) :
    intRipsRestrictInclusion (n := n) (r := r) S u = u.1 := by rfl

/-- Simplicial clamping retraction from `intRipsComplex n r` onto its restriction to
`Set.Icc a b`. -/
def intRipsClampSimplicialMap {n r : ℕ} {a b : Fin n → ℤ} (hab : a ≤ b) :
    PreAbstractSimplicialComplex.SimplicialMap
      (intRipsComplex n r).toPreAbstractSimplicialComplex
      ((intRipsComplex n r).restrict (Set.Icc a b)).toPreAbstractSimplicialComplex where
  toFun x := ⟨clampIcc a b x, clampIcc_mem_Icc hab x⟩
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_intRipsComplex_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_restrict_intRipsComplex_iff]
    refine ⟨hσ.1.image _, fun u hu v hv ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact (intL1Dist_clampIcc_le a b x y).trans (hσ.2 x hx y hy)
theorem intRipsClampSimplicialMap_def {n r : ℕ} {a b : Fin n → ℤ} (hab : a ≤ b) :
    ⇑(intRipsClampSimplicialMap (r := r) hab) =
      fun x ↦ ⟨clampIcc a b x, clampIcc_mem_Icc hab x⟩ := by rfl
@[simp, grind =] theorem intRipsClampSimplicialMap_apply {n r : ℕ} {a b : Fin n → ℤ}
    (hab : a ≤ b) (x : Fin n → ℤ) :
    intRipsClampSimplicialMap (r := r) hab x = ⟨clampIcc a b x, clampIcc_mem_Icc hab x⟩ := by rfl

/-- Pointwise left-inverse of `intRipsClampSimplicialMap hab` with `Subtype.val`. -/
theorem intRipsClampSimplicialMap_coe {n r : ℕ} {a b : Fin n → ℤ} (hab : a ≤ b)
    (u : Set.Icc a b) : intRipsClampSimplicialMap (r := r) hab u.1 = u :=
  Subtype.ext (clampIcc_eq_self_of_mem_Icc u.2)

/-- `intRipsClampSimplicialMap hab` is a left inverse to
`intRipsRestrictInclusion (Set.Icc a b)`. -/
@[simp] theorem intRipsClampSimplicialMap_comp_intRipsRestrictInclusion {n r : ℕ}
    {a b : Fin n → ℤ} (hab : a ≤ b) :
    (intRipsClampSimplicialMap (r := r) hab).comp
      (intRipsRestrictInclusion (n := n) (r := r) (Set.Icc a b)) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        ((intRipsComplex n r).restrict (Set.Icc a b)).toPreAbstractSimplicialComplex := by
  apply DFunLike.ext; intro u
  rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply, intRipsRestrictInclusion_apply,
    intRipsClampSimplicialMap_coe]

/-- Pointwise left-inverse property of `intRipsClampSimplicialMap hab` on realizations. -/
theorem leftInverse_realizationMap_intRipsClampSimplicialMap {n r : ℕ}
    {a b : Fin n → ℤ} (hab : a ≤ b) :
    Function.LeftInverse
      (intRipsClampSimplicialMap (r := r) hab).realizationMap
      (intRipsRestrictInclusion (n := n) (r := r) (Set.Icc a b)).realizationMap := fun z ↦ by
  rw [← ContinuousMap.comp_apply,
    ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    intRipsClampSimplicialMap_comp_intRipsRestrictInclusion hab,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ContinuousMap.id_apply]

/-- Standard symmetric generating set $\{\pm e_1, \dots, \pm e_n\}$ of
`Multiplicative (Fin n → ℤ)`. -/
def stdIntGenSet (n : ℕ) : Set (Multiplicative (Fin n → ℤ)) :=
  {g | ∃ i : Fin n, g = Multiplicative.ofAdd (intAxisPoint n i 1) ∨
    g = Multiplicative.ofAdd (intAxisPoint n i (-1))}
lemma stdIntGenSet_def (n : ℕ) :
    stdIntGenSet n = {g | ∃ i : Fin n, g = Multiplicative.ofAdd (intAxisPoint n i 1) ∨
      g = Multiplicative.ofAdd (intAxisPoint n i (-1))} := by rfl
@[simp, grind =] theorem mem_stdIntGenSet_iff {n : ℕ} {g : Multiplicative (Fin n → ℤ)} :
    g ∈ stdIntGenSet n ↔ ∃ i : Fin n, g = Multiplicative.ofAdd (intAxisPoint n i 1) ∨
      g = Multiplicative.ofAdd (intAxisPoint n i (-1)) := by rw [stdIntGenSet_def]; rfl

/-- The identity element does not belong to `stdIntGenSet n`. -/
theorem one_notMem_stdIntGenSet (n : ℕ) :
    (1 : Multiplicative (Fin n → ℤ)) ∉ stdIntGenSet n := by
  rw [mem_stdIntGenSet_iff]; rintro ⟨i, h | h⟩ <;>
    { have hi := congrFun (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans h)) i
      simp at hi }

/-- `stdIntGenSet n` is a symmetric generating set of `Multiplicative (Fin n → ℤ)`. -/
theorem isSymmetricGeneratingSet_stdIntGenSet (n : ℕ) :
    Group.IsSymmetricGeneratingSet (stdIntGenSet n) := by
  refine ⟨?_, eq_top_iff.mpr fun g _ ↦ ?_⟩
  · ext x; simp only [Set.mem_inv, mem_stdIntGenSet_iff]
    refine ⟨?_, ?_⟩ <;> rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inr (by rw [← inv_inv x, h, ← ofAdd_neg, intAxisPoint_neg])⟩
    · exact ⟨i, Or.inl (by rw [← inv_inv x, h, ← ofAdd_neg, intAxisPoint_neg, neg_neg])⟩
    · exact ⟨i, Or.inr (by rw [h, ← ofAdd_neg, intAxisPoint_neg])⟩
    · exact ⟨i, Or.inl (by rw [h, ← ofAdd_neg, intAxisPoint_neg, neg_neg])⟩
  · let x : Fin n → ℤ := Multiplicative.toAdd g
    have hg_prod : ∏ i : Fin n, Multiplicative.ofAdd (intAxisPoint n i (x i)) = g := by
      rw [← ofAdd_sum, show ∑ i : Fin n, intAxisPoint n i (x i) = x by
        ext j; simp [Finset.sum_apply, intAxisPoint_apply], ofAdd_toAdd]
    rw [← hg_prod]; refine Subgroup.prod_mem _ fun i _ ↦ ?_
    have hpow : (Multiplicative.ofAdd (intAxisPoint n i 1)) ^ (x i) =
        Multiplicative.ofAdd (intAxisPoint n i (x i)) := by
      rw [← ofAdd_zsmul]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
    rw [← hpow]
    exact Subgroup.zpow_mem _
      (Subgroup.subset_closure (mem_stdIntGenSet_iff.mpr ⟨i, Or.inl rfl⟩)) (x i)

/-- Graph isomorphism between `rightCayley (stdIntGenSet n)` and `intLatticeGraph n`. -/
def stdIntCayleyIso (n : ℕ) : rightCayley (stdIntGenSet n) ≃g intLatticeGraph n where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' {u v} := by
    rw [rightCayley_adj_of_symm (isSymmetricGeneratingSet_stdIntGenSet n).inv_eq,
      intLatticeGraph_adj_iff_exists_unique_coord, mem_stdIntGenSet_iff]
    constructor
    · rintro ⟨i, hrest, habs⟩
      rw [← Int.natCast_natAbs] at habs
      refine ⟨fun hEq ↦ by subst hEq; simp at habs, i, ?_⟩
      rcases (show v.toAdd i - u.toAdd i = 1 ∨ v.toAdd i - u.toAdd i = -1 by omega) with hp | hn
      · left; apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; ext j
        by_cases hj : j = i
        · subst hj; simpa [← sub_eq_add_neg] using hp
        · have h0 := hrest j hj; simp [hj, h0]
      · right; apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; ext j
        by_cases hj : j = i
        · subst hj; simpa [← sub_eq_add_neg] using hn
        · have h0 := hrest j hj; simp [hj, h0]
    · rintro ⟨_, i, h1 | h1⟩ <;>
        { have hdiff := congrArg Multiplicative.toAdd h1
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, ← sub_eq_add_neg] at hdiff
          refine ⟨i, fun j hj ↦ ?_, ?_⟩
          · have hj0 := congrFun hdiff j; simp only [Pi.sub_apply, intAxisPoint_apply, hj,
              ↓reduceIte] at hj0; omega
          · have hi1 := congrFun hdiff i; simp only [Pi.sub_apply, intAxisPoint_apply,
              ↓reduceIte] at hi1; rw [← Int.natCast_natAbs]; omega }

@[simp, grind =] theorem stdIntCayleyIso_apply (n : ℕ) (g : Multiplicative (Fin n → ℤ)) :
    stdIntCayleyIso n g = Multiplicative.toAdd g := by rfl

@[simp, grind =] theorem stdIntCayleyIso_symm_apply (n : ℕ) (x : Fin n → ℤ) :
    (stdIntCayleyIso n).symm x = Multiplicative.ofAdd x := by rfl

/-- Word-metric distance over `stdIntGenSet n` coincides with `intL1Dist`. -/
theorem wordLength_stdIntGenSet_sub (n : ℕ) (x y : Fin n → ℤ) :
    Group.wordLength (stdIntGenSet n) (Multiplicative.ofAdd (y - x)) = intL1Dist x y := by
  rw [show Multiplicative.ofAdd (y - x) = Multiplicative.ofAdd y * (Multiplicative.ofAdd x)⁻¹ by
      rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg],
    ← dist_rightCayley_eq_wordLength (isSymmetricGeneratingSet_stdIntGenSet n),
    ← stdIntCayleyIso_symm_apply, ← stdIntCayleyIso_symm_apply, (stdIntCayleyIso n).symm.dist_eq,
    intLatticeGraph_dist_eq_intL1Dist]

@[simp] theorem wordLength_stdIntGenSet_ofAdd (n : ℕ) (x : Fin n → ℤ) :
    Group.wordLength (stdIntGenSet n) (Multiplicative.ofAdd x) = intL1Norm x := by
  simpa using wordLength_stdIntGenSet_sub n 0 x

/-- Induced finite-box subgraph $\mathcal{G}_m^n = \mathbb{Z}^n[\{0, \dots, m\}^n]$. -/
def boxGraph (n m : ℕ) : SimpleGraph (gridBoxSet n m) :=
  (intLatticeGraph n).induce (gridBoxSet n m)
lemma boxGraph_def (n m : ℕ) :
    boxGraph n m = (intLatticeGraph n).induce (gridBoxSet n m) := by rfl
@[simp, grind =] theorem boxGraph_adj {n m : ℕ} {x y : gridBoxSet n m} :
    (boxGraph n m).Adj x y ↔ (intLatticeGraph n).Adj x.1 y.1 := by rw [boxGraph_def]; rfl
@[simp] theorem dist_boxGraph {n m : ℕ} (x y : gridBoxSet n m) :
    (boxGraph n m).dist x y = intL1Dist x.1 y.1 := by
  revert x y; rw [boxGraph_def, gridBoxSet_def]; exact intLatticeGraph_induce_Icc_dist

/-- Finite-box Vietoris–Rips complex $\Delta_m^{n, r}$. -/
def boxRipsComplex (n m r : ℕ) : AbstractSimplicialComplex (gridBoxSet n m) :=
  (intRipsComplex n r).restrict (gridBoxSet n m)
lemma boxRipsComplex_def (n m r : ℕ) :
    boxRipsComplex n m r = (intRipsComplex n r).restrict (gridBoxSet n m) := by rfl

/-- `(boxGraph n m).ripsComplex r` coincides with `boxRipsComplex n m r`. -/
theorem boxGraph_ripsComplex_eq_boxRipsComplex (n m r : ℕ) :
    (boxGraph n m).ripsComplex r = boxRipsComplex n m r := by
  rw [boxGraph_def, boxRipsComplex_def, intRipsComplex_def, gridBoxSet_def]
  exact intLatticeGraph_induce_Icc_ripsComplex_eq_restrict 0 (fun _ ↦ (m : ℤ)) r

@[simp, grind =] theorem mem_boxRipsComplex_iff {n m r : ℕ} {σ : Finset (gridBoxSet n m)} :
    σ ∈ boxRipsComplex n m r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, intL1Dist x.1 y.1 ≤ r := by
  rw [boxRipsComplex_def, mem_restrict_intRipsComplex_iff]

/-- `boxRipsComplex n m r` is a flag complex. -/
theorem isFlag_boxRipsComplex (n m r : ℕ) : (boxRipsComplex n m r).IsFlag := by
  rw [boxRipsComplex_def]; exact (isFlag_intRipsComplex n r).restrict (gridBoxSet n m)

/-- Adjacency in the `1`-skeleton of `boxRipsComplex n m r`. -/
@[grind =] theorem oneSkeleton_boxRipsComplex_adj {n m r : ℕ} {x y : gridBoxSet n m} :
    (boxRipsComplex n m r).oneSkeleton.Adj x y ↔ x ≠ y ∧ intL1Dist x.1 y.1 ≤ r := by
  rw [boxRipsComplex_def, AbstractSimplicialComplex.oneSkeleton_restrict, induce_adj,
    oneSkeleton_intRipsComplex_adj, Subtype.coe_ne_coe]

/-- Finiteness of the face set of `boxRipsComplex n m r`. -/
theorem finite_faces_boxRipsComplex (n m r : ℕ) : (boxRipsComplex n m r).faces.Finite :=
  Set.toFinite _

/-- Unit hypercube Vietoris–Rips complex $\mathcal{VR}(\{0, 1\}^n; r)$. -/
abbrev cubeRipsComplex (n r : ℕ) : AbstractSimplicialComplex (cubeSet n) := boxRipsComplex n 1 r
lemma cubeRipsComplex_def (n r : ℕ) : cubeRipsComplex n r = boxRipsComplex n 1 r := by rfl

/-- Translation homeomorphism between realizations of restrictions of `intRipsComplex n r`. -/
def intRipsRestrictTranslateHomeomorph (n r : ℕ) (t : Fin n → ℤ)
    {S T : Set (Fin n → ℤ)} (hST : ∀ x : Fin n → ℤ, x ∈ S ↔ x + t ∈ T) :
    ((intRipsComplex n r).restrict S).Realization ≃ₜ
      ((intRipsComplex n r).restrict T).Realization := by
  let f : PreAbstractSimplicialComplex.SimplicialMap
      ((intRipsComplex n r).restrict S).toPreAbstractSimplicialComplex
      ((intRipsComplex n r).restrict T).toPreAbstractSimplicialComplex :=
    { toFun := fun u ↦ ⟨u.1 + t, (hST u.1).mp u.2⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_restrict_intRipsComplex_iff] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        simpa only [intL1Dist_add_right] using hσ.2 x hx y hy }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      ((intRipsComplex n r).restrict T).toPreAbstractSimplicialComplex
      ((intRipsComplex n r).restrict S).toPreAbstractSimplicialComplex :=
    { toFun := fun v ↦ ⟨v.1 - t, (hST (v.1 - t)).mpr (by simpa only [sub_add_cancel] using v.2)⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_restrict_intRipsComplex_iff] at hσ ⊢
        refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        simpa only [sub_eq_add_neg, intL1Dist_add_right] using hσ.2 x hx y hy }
  have hf : ∀ u, (f u).1 = u.1 + t := fun _ ↦ rfl
  have hg : ∀ v, (g v).1 = v.1 - t := fun _ ↦ rfl
  exact f.realizationHomeomorph g
    (DFunLike.ext _ _ fun v ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact Subtype.ext (by rw [hg, hf, add_sub_cancel_right]))
    (DFunLike.ext _ _ fun u ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact Subtype.ext (by rw [hf, hg, sub_add_cancel]))

/-- Exhaustion reduction from `boxRipsComplex n m r` (`m > 0`) to `intRipsComplex n r`. -/
theorem contractibleSpace_intRipsComplex_of_forall_boxRipsComplex {n r : ℕ}
    (hc : ∀ m : ℕ, 0 < m → ContractibleSpace (boxRipsComplex n m r).Realization) :
    ContractibleSpace (intRipsComplex n r).Realization := by
  have : Nonempty (Fin n → ℤ) := ⟨0⟩
  refine (intRipsComplex n r).contractibleSpace_realization_of_forall_finset_subset_contractible
    fun F ↦ ?_
  let M : ℕ := max 1 (F.sup intLInfNorm)
  let S : Set (Fin n → ℤ) := {x : Fin n → ℤ | ∀ i : Fin n, -(M : ℤ) ≤ x i ∧ x i ≤ (M : ℤ)}
  have hFS : (F : Set (Fin n → ℤ)) ⊆ S := fun x hx i ↦ by
    have := (natAbs_le_intLInfNorm x i).trans
      ((Finset.le_sup (f := intLInfNorm) hx).trans (le_max_right 1 _))
    omega
  have hST : ∀ x : Fin n → ℤ, x ∈ S ↔ x + (fun _ ↦ (M : ℤ)) ∈ gridBoxSet n (2 * M) := fun x ↦ by
    rw [Set.mem_ofPred_eq, mem_gridBoxSet_iff]
    exact forall_congr' fun _ ↦ by simp only [Pi.add_apply]; push_cast; omega
  have hm_pos : 0 < 2 * M := by have := le_max_left 1 (F.sup intLInfNorm); omega
  have hcB : ContractibleSpace
      ((intRipsComplex n r).restrict (gridBoxSet n (2 * M))).Realization := by
    rw [← boxRipsComplex_def]; exact hc (2 * M) hm_pos
  exact ⟨S, hFS, (intRipsRestrictTranslateHomeomorph n r (fun _ ↦ (M : ℤ)) hST).contractibleSpace⟩

/-! ### 3. Anti-Lexicographic Truncation and Step-Link Reduction -/

/-- Anti-lexicographic order isomorphism enumerating `gridBoxFinset n m`. -/
def gridBoxOrderIso (n m : ℕ) :
    Fin ((m + 1) ^ n) ≃o {x : AntiLex n // x.toVec ∈ gridBoxFinset n m} :=
  let s : Finset (AntiLex n) := (gridBoxFinset n m).map AntiLex.ofVec.toEmbedding
  have hs : s.card = (m + 1) ^ n := by rw [Finset.card_map, card_gridBoxFinset]
  (s.orderIsoOfFin hs).trans
    { toFun := fun u ↦ ⟨u.1, by
        obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp u.2; simpa [← heq] using hx⟩
      invFun := fun v ↦ ⟨v.1, Finset.mem_map.mpr ⟨v.1.toVec, v.2, by simp⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- The `α`-th lattice point of `gridBoxSet n m` in anti-lexicographic order. -/
def boxVertexAt (n m α : ℕ) (hα : α < (m + 1) ^ n) : Fin n → ℤ :=
  (gridBoxOrderIso n m ⟨α, hα⟩).1.toVec
lemma boxVertexAt_def (n m α : ℕ) (hα : α < (m + 1) ^ n) :
    boxVertexAt n m α hα = (gridBoxOrderIso n m ⟨α, hα⟩).1.toVec := by rfl

/-- Every `boxVertexAt n m α hα` belongs to `gridBoxSet n m`. -/
theorem boxVertexAt_mem_gridBoxSet {n m α : ℕ} (hα : α < (m + 1) ^ n) :
    boxVertexAt n m α hα ∈ gridBoxSet n m := by
  rw [boxVertexAt_def, mem_gridBoxSet_iff, ← mem_gridBoxFinset_iff]
  exact (gridBoxOrderIso n m ⟨α, hα⟩).2

@[simp] theorem antiLexLt_boxVertexAt_iff {n m α β : ℕ} (hα : α < (m + 1) ^ n)
    (hβ : β < (m + 1) ^ n) :
    antiLexLt (boxVertexAt n m α hα) (boxVertexAt n m β hβ) ↔ α < β := by
  rw [boxVertexAt_def, boxVertexAt_def]
  exact ((gridBoxOrderIso n m).lt_iff_lt (x := ⟨α, hα⟩) (y := ⟨β, hβ⟩)).trans Fin.lt_def
@[simp] theorem antiLexLe_boxVertexAt_iff {n m α β : ℕ} (hα : α < (m + 1) ^ n)
    (hβ : β < (m + 1) ^ n) :
    antiLexLe (boxVertexAt n m α hα) (boxVertexAt n m β hβ) ↔ α ≤ β := by
  rw [boxVertexAt_def, boxVertexAt_def]
  exact ((gridBoxOrderIso n m).le_iff_le (x := ⟨α, hα⟩) (y := ⟨β, hβ⟩)).trans Fin.le_def
@[simp] theorem boxVertexAt_inj {n m α β : ℕ} (hα : α < (m + 1) ^ n) (hβ : β < (m + 1) ^ n) :
    boxVertexAt n m α hα = boxVertexAt n m β hβ ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h1 := (antiLexLe_boxVertexAt_iff hα hβ).mp (antiLexLe_iff.mpr (Or.inl h))
  have h2 := (antiLexLe_boxVertexAt_iff hβ hα).mp (antiLexLe_iff.mpr (Or.inl h.symm))
  omega

/-- Every point of `gridBoxSet n m` occurs as `boxVertexAt n m β hβ`. -/
theorem exists_boxVertexAt_of_mem_gridBoxSet {n m : ℕ} {w : Fin n → ℤ} (hw : w ∈ gridBoxSet n m) :
    ∃ (β : ℕ) (hβ : β < (m + 1) ^ n), boxVertexAt n m β hβ = w := by
  let idx :=
    (gridBoxOrderIso n m).symm ⟨⟨w⟩, mem_gridBoxFinset_iff.mpr (mem_gridBoxSet_iff.mp hw)⟩
  refine ⟨idx.1, idx.2, ?_⟩
  rw [boxVertexAt_def, show (⟨idx.1, idx.2⟩ : Fin ((m + 1) ^ n)) = idx from rfl,
    (gridBoxOrderIso n m).apply_symm_apply]

/-- Truncated box $\mathcal{H}_m^{n, \alpha}$ after removing the first `α` vertices. -/
def remBoxSet (n m α : ℕ) : Set (Fin n → ℤ) :=
  gridBoxSet n m \ {w | ∃ (β : ℕ) (hβ : β < (m + 1) ^ n), β < α ∧ w = boxVertexAt n m β hβ}
lemma remBoxSet_def (n m α : ℕ) : remBoxSet n m α =
    gridBoxSet n m \
      {w | ∃ (β : ℕ) (hβ : β < (m + 1) ^ n), β < α ∧ w = boxVertexAt n m β hβ} := by rfl
@[simp] theorem remBoxSet_zero (n m : ℕ) : remBoxSet n m 0 = gridBoxSet n m := by
  ext w; simp [remBoxSet_def]

/-- Characterization of `remBoxSet n m α` for `α < (m + 1) ^ n`. -/
theorem mem_remBoxSet_iff {n m α : ℕ} (hα : α < (m + 1) ^ n) {w : Fin n → ℤ} :
    w ∈ remBoxSet n m α ↔ w ∈ gridBoxSet n m ∧ antiLexLe (boxVertexAt n m α hα) w := by
  rw [remBoxSet_def, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine and_congr_right fun hw ↦ ?_
  obtain ⟨γ, hγ, rfl⟩ := exists_boxVertexAt_of_mem_gridBoxSet hw
  rw [antiLexLe_boxVertexAt_iff hα hγ]
  refine ⟨fun hnot ↦ not_lt.mp fun hlt ↦ hnot ⟨γ, hγ, hlt, rfl⟩, fun hle ⟨β, hβ, hβα, hEq⟩ ↦ ?_⟩
  have := (boxVertexAt_inj hγ hβ).mp hEq; omega

/-- `boxVertexAt n m α hα` belongs to `remBoxSet n m α`. -/
theorem boxVertexAt_mem_remBoxSet {n m α : ℕ} (hα : α < (m + 1) ^ n) :
    boxVertexAt n m α hα ∈ remBoxSet n m α :=
  (mem_remBoxSet_iff hα).mpr ⟨boxVertexAt_mem_gridBoxSet hα, antiLexLe_refl _⟩

/-- Deleting `boxVertexAt n m α hα` from `remBoxSet n m α` yields `remBoxSet n m (α + 1)`. -/
theorem remBoxSet_diff_boxVertexAt {n m α : ℕ} (hα : α < (m + 1) ^ n) :
    remBoxSet n m α \ {boxVertexAt n m α hα} = remBoxSet n m (α + 1) := by
  ext w; simp only [remBoxSet_def, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hw, hnot⟩, hne⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hnot⟩ ↦
    ⟨⟨hw, fun ⟨β, hβ, hlt, he⟩ ↦ hnot ⟨β, hβ, Nat.lt_succ_of_lt hlt, he⟩⟩,
      fun hEq ↦ hnot ⟨α, hα, Nat.lt_succ_self α, hEq⟩⟩⟩
  rintro ⟨β, hβ, hβlt, rfl⟩
  exact (Nat.lt_succ_iff_lt_or_eq.mp hβlt).elim (fun hlt ↦ hnot ⟨β, hβ, hlt, rfl⟩)
    fun hEq ↦ hne (by subst hEq; rfl)

private lemma antiLexLe_top_of_mem_gridBoxSet {n m : ℕ} {w : Fin n → ℤ}
    (hw : w ∈ gridBoxSet n m) : antiLexLe w (fun _ ↦ (m : ℤ)) := by
  rcases antiLexLe_total w (fun _ ↦ (m : ℤ)) with hle | hge
  · exact hle
  · rcases antiLexLe_iff.mp hge with hEq | hlt
    · exact antiLexLe_iff.mpr (Or.inl hEq.symm)
    · obtain ⟨i, hi, _⟩ := antiLexLt_iff.mp hlt
      have := (mem_gridBoxSet_iff.mp hw i).2; omega

/-- The final vertex `boxVertexAt n m ((m + 1) ^ n - 1) _` is `fun _ ↦ (m : ℤ)`. -/
theorem boxVertexAt_last (n m : ℕ) :
    boxVertexAt n m ((m + 1) ^ n - 1)
      (Nat.sub_one_lt (pow_ne_zero n (Nat.succ_ne_zero m))) = fun _ ↦ (m : ℤ) := by
  have hlast : (m + 1) ^ n - 1 < (m + 1) ^ n :=
    Nat.sub_one_lt (pow_ne_zero n (Nat.succ_ne_zero m))
  obtain ⟨β, hβ, hEq⟩ := exists_boxVertexAt_of_mem_gridBoxSet (top_mem_gridBoxSet n m)
  have hle : (m + 1) ^ n - 1 ≤ β := by
    rw [← antiLexLe_boxVertexAt_iff hlast hβ, hEq]
    exact antiLexLe_top_of_mem_gridBoxSet (boxVertexAt_mem_gridBoxSet hlast)
  have hβ_eq : (m + 1) ^ n - 1 = β := le_antisymm hle (Nat.le_sub_one_of_lt hβ)
  subst hβ_eq; exact hEq

/-- At `α = (m + 1) ^ n - 1`, `remBoxSet n m α` is the singleton `{fun _ ↦ (m : ℤ)}`. -/
theorem remBoxSet_last (n m : ℕ) :
    remBoxSet n m ((m + 1) ^ n - 1) = {fun _ : Fin n ↦ (m : ℤ)} := by
  have hlast : (m + 1) ^ n - 1 < (m + 1) ^ n :=
    Nat.sub_one_lt (pow_ne_zero n (Nat.succ_ne_zero m))
  ext w; rw [mem_remBoxSet_iff hlast, boxVertexAt_last, Set.mem_singleton_iff]
  exact ⟨fun ⟨hw, hle⟩ ↦ (antiLexLe_top_of_mem_gridBoxSet hw).antisymm hle,
    fun hEq ↦ by rw [hEq]; exact ⟨top_mem_gridBoxSet n m, antiLexLe_refl _⟩⟩

/-- Origin-shifted truncated box
$V(Y_m^{n, \alpha}) = \{x - \delta \mid x \in \mathcal{H}_m^{n, \alpha}\}$. -/
def shiftedRemBoxSet (n m α : ℕ) (hα : α < (m + 1) ^ n) : Set (Fin n → ℤ) :=
  {y | ∃ x ∈ remBoxSet n m α, y = x - boxVertexAt n m α hα}
lemma shiftedRemBoxSet_def (n m α : ℕ) (hα : α < (m + 1) ^ n) :
    shiftedRemBoxSet n m α hα =
      {y | ∃ x ∈ remBoxSet n m α, y = x - boxVertexAt n m α hα} := by rfl
@[simp, grind =] theorem mem_shiftedRemBoxSet_iff {n m α : ℕ} (hα : α < (m + 1) ^ n)
    {y : Fin n → ℤ} : y ∈ shiftedRemBoxSet n m α hα ↔
      y + boxVertexAt n m α hα ∈ gridBoxSet n m ∧ antiLexLe 0 y := by
  rw [shiftedRemBoxSet_def, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hgrid, hle⟩ ↦
    ⟨y + boxVertexAt n m α hα, ?_, (add_sub_cancel_right y (boxVertexAt n m α hα)).symm⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [sub_add_cancel, antiLexLe_zero_sub_iff]; exact (mem_remBoxSet_iff hα).mp hx
  · rw [mem_remBoxSet_iff hα]
    exact ⟨hgrid, by simpa only [zero_add] using (antiLexLe_add_right 0 y _).mpr hle⟩

/-- The origin belongs to `shiftedRemBoxSet n m α hα`. -/
theorem zero_mem_shiftedRemBoxSet (n m α : ℕ) (hα : α < (m + 1) ^ n) :
    (0 : Fin n → ℤ) ∈ shiftedRemBoxSet n m α hα := by
  rw [mem_shiftedRemBoxSet_iff, zero_add]; exact ⟨boxVertexAt_mem_gridBoxSet hα, antiLexLe_refl 0⟩

@[simp] theorem add_boxVertexAt_mem_remBoxSet_and_ne_zero_iff {n m α : ℕ}
    (hα : α < (m + 1) ^ n) {y : Fin n → ℤ} :
    (y + boxVertexAt n m α hα ∈ remBoxSet n m α ∧ y ≠ 0) ↔
      (y + boxVertexAt n m α hα ∈ gridBoxSet n m ∧ antiLexLt 0 y) := by
  rw [mem_remBoxSet_iff hα, show antiLexLe (boxVertexAt n m α hα) (y + boxVertexAt n m α hα) ↔
      antiLexLe 0 y by simpa only [zero_add] using antiLexLe_add_right 0 y (boxVertexAt n m α hα),
    and_assoc, ne_comm (a := y), antiLexLe_and_ne_iff]

/-- Nonzero elements of `shiftedRemBoxSet n m α hα` satisfy `0 ≺ y`. -/
theorem mem_shiftedRemBoxSet_and_ne_zero_iff {n m α : ℕ} (hα : α < (m + 1) ^ n)
    {y : Fin n → ℤ} : (y ∈ shiftedRemBoxSet n m α hα ∧ y ≠ 0) ↔
      (y + boxVertexAt n m α hα ∈ gridBoxSet n m ∧ antiLexLt 0 y) := by
  rw [mem_shiftedRemBoxSet_iff hα, and_assoc, ne_comm (a := y), antiLexLe_and_ne_iff]

/-- Vertex set $V(\Gamma_n^{\alpha, r})$ of the step-link complex for shift `δ : Fin n → ℤ`. -/
def stepLinkSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (Fin n → ℤ) :=
  {x | x + δ ∈ gridBoxSet n m ∧ antiLexLt 0 x ∧ intL1Norm x ≤ r}
lemma stepLinkSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    stepLinkSet n m δ r = {x | x + δ ∈ gridBoxSet n m ∧ antiLexLt 0 x ∧ intL1Norm x ≤ r} := by rfl
@[simp, grind =] theorem mem_stepLinkSet_iff {n m r : ℕ} {δ x : Fin n → ℤ} :
    x ∈ stepLinkSet n m δ r ↔ x + δ ∈ gridBoxSet n m ∧ antiLexLt 0 x ∧ intL1Norm x ≤ r := by
  rw [stepLinkSet_def]; rfl

/-- When `δ ∈ gridBoxSet n m`, `δ ≠ fun _ ↦ (m : ℤ)`, and `1 ≤ r`, `stepLinkSet n m δ r` is
nonempty. -/
theorem nonempty_stepLinkSet {n m r : ℕ} {δ : Fin n → ℤ} (hδ : δ ∈ gridBoxSet n m)
    (hne : δ ≠ fun _ ↦ (m : ℤ)) (hr : 1 ≤ r) : (stepLinkSet n m δ r).Nonempty := by
  have hex : ∃ i : Fin n, δ i < (m : ℤ) := by
    by_contra hall; push Not at hall; apply hne; ext i
    exact le_antisymm (mem_gridBoxSet_iff.mp hδ i).2 (hall i)
  obtain ⟨i, hi⟩ := hex
  refine ⟨intAxisPoint n i 1, mem_stepLinkSet_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine mem_gridBoxSet_iff.mpr fun j ↦ ?_
    have hδj := mem_gridBoxSet_iff.mp hδ j
    simp only [Pi.add_apply, intAxisPoint_apply]
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]; omega
  · exact antiLexLt_zero_iff.mpr ⟨i, by simp, fun j hj ↦ by simp [hj.ne']⟩
  · simpa [intL1Norm_intAxisPoint] using hr

/-- Coordinate bound `(x i).natAbs ≤ r` for `x ∈ stepLinkSet n m δ r`. -/
theorem natAbs_le_of_mem_stepLinkSet {n m r : ℕ} {δ x : Fin n → ℤ}
    (hx : x ∈ stepLinkSet n m δ r) (i : Fin n) : (x i).natAbs ≤ r :=
  (natAbs_le_intLInfNorm x i).trans
    ((intLInfNorm_le_intL1Norm x).trans (mem_stepLinkSet_iff.mp hx).2.2)

/-- Top coordinate bounds `0 ≤ x (n - 1) ≤ r` for `x ∈ stepLinkSet n m δ r` when `n > 0`. -/
theorem last_coord_bounds_of_mem_stepLinkSet {n m r : ℕ} {δ x : Fin n → ℤ}
    (hx : x ∈ stepLinkSet n m δ r) (hn : 0 < n) :
    0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
      x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ (r : ℤ) := by
  have := natAbs_le_of_mem_stepLinkSet hx ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  exact ⟨last_coord_nonneg_of_antiLexLt_zero (mem_stepLinkSet_iff.mp hx).2.1 hn, by omega⟩

/-- Finiteness of `stepLinkSet n m δ r`. -/
theorem finite_stepLinkSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : (stepLinkSet n m δ r).Finite :=
  (Finset.finite_toSet (intL1Ball 0 r)).subset fun _ hx ↦
    mem_intL1Ball.mpr (by simpa using (mem_stepLinkSet_iff.mp hx).2.2)

/-- Closure of `stepLinkSet` under `shrinkTowardZero` when `0 ≺ shrinkTowardZero x S`. -/
theorem shrinkTowardZero_mem_stepLinkSet {n m r : ℕ} {δ x : Fin n → ℤ} {S : Finset (Fin n)}
    (hδ : δ ∈ gridBoxSet n m) (hx : x ∈ stepLinkSet n m δ r)
    (hpos : antiLexLt 0 (shrinkTowardZero x S)) :
    shrinkTowardZero x S ∈ stepLinkSet n m δ r := by
  obtain ⟨hxδ, _, hnorm⟩ := mem_stepLinkSet_iff.mp hx
  exact mem_stepLinkSet_iff.mpr ⟨shrinkTowardZero_add_mem_gridBoxSet S hδ hxδ, hpos,
    (intL1Norm_shrinkTowardZero_le x S).trans hnorm⟩

/-- Open `1`-skeleton neighborhood of `0` in `shiftedRemBoxSet` equals `stepLinkSet`. -/
theorem neighborSet_zero_shiftedRemBoxSet_eq_stepLinkSet (n m r α : ℕ) (hα : α < (m + 1) ^ n) :
    {z ∈ shiftedRemBoxSet n m α hα | (intRipsComplex n r).oneSkeleton.Adj 0 z} =
      stepLinkSet n m (boxVertexAt n m α hα) r := by
  ext z; simp only [Set.mem_ofPred_eq, oneSkeleton_intRipsComplex_adj, intL1Dist_zero_left,
    ne_comm (a := (0 : Fin n → ℤ)), ← and_assoc, mem_shiftedRemBoxSet_and_ne_zero_iff hα,
    mem_stepLinkSet_iff]

/-- Step-link Vietoris–Rips subcomplex $\Gamma_n^{\alpha, r}$ for shift `δ : Fin n → ℤ`. -/
def stepLinkComplex (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    AbstractSimplicialComplex (stepLinkSet n m δ r) :=
  (intRipsComplex n r).restrict (stepLinkSet n m δ r)
lemma stepLinkComplex_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    stepLinkComplex n m δ r = (intRipsComplex n r).restrict (stepLinkSet n m δ r) := by rfl
@[simp, grind =] theorem mem_stepLinkComplex_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {σ : Finset (stepLinkSet n m δ r)} :
    σ ∈ stepLinkComplex n m δ r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, intL1Dist x.1 y.1 ≤ r := by
  rw [stepLinkComplex_def, mem_restrict_intRipsComplex_iff]

/-- Simplex membership for any vertex restriction of `stepLinkComplex n m δ r`. -/
theorem mem_restrict_stepLinkComplex_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {U : Set (stepLinkSet n m δ r)} {σ : Finset U} :
    σ ∈ (stepLinkComplex n m δ r).restrict U ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, intL1Dist x.1.1 y.1.1 ≤ r := by
  have hcoe : ((@Finset.image _ _ (Classical.decEq _) Subtype.val σ :
      Finset (stepLinkSet n m δ r)) : Set (stepLinkSet n m δ r)) = Subtype.val '' (σ : Set U) :=
    @Finset.coe_image _ _ (Classical.decEq _) _ _
  have hmem : ∀ z : stepLinkSet n m δ r,
      z ∈ @Finset.image _ _ (Classical.decEq _) Subtype.val σ ↔ ∃ x ∈ σ, x.1 = z := fun z ↦ by
    rw [← Finset.mem_coe, hcoe, Set.mem_image]; simp
  rw [AbstractSimplicialComplex.mem_restrict_iff, mem_stepLinkComplex_iff, ← Finset.coe_nonempty,
    hcoe, Set.image_nonempty, Finset.coe_nonempty]
  refine and_congr_right fun _ ↦ ?_; simp only [hmem]
  exact ⟨fun h x hx y hy ↦ h x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩,
    fun h _ ⟨x, hx, hx₁⟩ _ ⟨y, hy, hy₁⟩ ↦ by subst hx₁ hy₁; exact h x hx y hy⟩

/-- `stepLinkComplex n m δ r` is a flag complex. -/
theorem isFlag_stepLinkComplex (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    (stepLinkComplex n m δ r).IsFlag := by
  rw [stepLinkComplex_def]; exact (isFlag_intRipsComplex n r).restrict (stepLinkSet n m δ r)

/-- Adjacency in the `1`-skeleton of `stepLinkComplex n m δ r`. -/
@[grind =] theorem oneSkeleton_stepLinkComplex_adj {n m r : ℕ} {δ : Fin n → ℤ}
    {x y : stepLinkSet n m δ r} :
    (stepLinkComplex n m δ r).oneSkeleton.Adj x y ↔ x ≠ y ∧ intL1Dist x.1 y.1 ≤ r := by
  rw [stepLinkComplex_def, AbstractSimplicialComplex.oneSkeleton_restrict, induce_adj,
    oneSkeleton_intRipsComplex_adj, Subtype.coe_ne_coe]

/-- Homeomorphism between the `1`-skeleton neighborhood of `boxVertexAt n m α hα` in `remBoxSet`
and `stepLinkComplex n m (boxVertexAt n m α hα) r`. -/
def remBoxNeighborHomeomorphStepLink (n m r α : ℕ) (hα : α < (m + 1) ^ n) :
    ((intRipsComplex n r).restrict
      {z ∈ remBoxSet n m α |
        (intRipsComplex n r).oneSkeleton.Adj (boxVertexAt n m α hα) z}).Realization ≃ₜ
      (stepLinkComplex n m (boxVertexAt n m α hα) r).Realization := by
  rw [stepLinkComplex_def]
  refine intRipsRestrictTranslateHomeomorph n r (-boxVertexAt n m α hα) fun z ↦ ?_
  simp only [Set.mem_ofPred_eq, oneSkeleton_intRipsComplex_adj, mem_stepLinkSet_iff,
    ← sub_eq_add_neg, sub_add_cancel, antiLexLt_zero_sub_iff]
  rw [mem_remBoxSet_iff hα, intL1Dist_comm (boxVertexAt n m α hα) z, intL1Dist_def]
  exact ⟨fun ⟨⟨hz, hle⟩, hne, hd⟩ ↦ ⟨hz, antiLexLe_and_ne_iff.mp ⟨hle, hne⟩, hd⟩,
    fun ⟨hz, hlt, hd⟩ ↦ ⟨⟨hz, antiLexLe_iff.mpr (Or.inr hlt)⟩, hlt.ne, hd⟩⟩

/-- Homeomorphism between the link of `0` in `shiftedRemBoxSet` and `stepLinkComplex`. -/
def shiftedRemBoxLinkZeroHomeomorph (n m r α : ℕ) (hα : α < (m + 1) ^ n) :
    (PreAbstractSimplicialComplex.link
      ((intRipsComplex n r).restrict (shiftedRemBoxSet n m α hα)).toPreAbstractSimplicialComplex
      {⟨0, zero_mem_shiftedRemBoxSet n m α hα⟩}).Realization ≃ₜ
      (stepLinkComplex n m (boxVertexAt n m α hα) r).Realization := by
  let S := shiftedRemBoxSet n m α hα
  let v₀ : S := ⟨0, zero_mem_shiftedRemBoxSet n m α hα⟩
  let L := (intRipsComplex n r).restrict S
  let N : Set S := L.oneSkeleton.neighborSet v₀
  let T : Set (Fin n → ℤ) := stepLinkSet n m (boxVertexAt n m α hα) r
  have hST : ∀ x : Fin n → ℤ, x ∈ S ∧ (intRipsComplex n r).oneSkeleton.Adj 0 x ↔ x ∈ T :=
    Set.ext_iff.mp (neighborSet_zero_shiftedRemBoxSet_eq_stepLinkSet n m r α hα)
  have hNT : ∀ u : S, u ∈ N ↔ u.1 ∈ T := fun u ↦ by
    change L.oneSkeleton.Adj v₀ u ↔ u.1 ∈ T
    rw [AbstractSimplicialComplex.oneSkeleton_restrict, induce_adj]
    exact ⟨fun h ↦ (hST u.1).mp ⟨u.2, h⟩, fun h ↦ ((hST u.1).mpr h).2⟩
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (L.restrict N).toPreAbstractSimplicialComplex
      (stepLinkComplex n m (boxVertexAt n m α hα) r).toPreAbstractSimplicialComplex :=
    { toFun := fun u ↦ ⟨u.1.1, (hNT u.1).mp u.2⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ
        have hne : σ.Nonempty := ((L.restrict N).isRelLowerSet_faces hσ).1
        rw [AbstractSimplicialComplex.mem_restrict_iff, mem_restrict_intRipsComplex_iff] at hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_stepLinkComplex_iff]
        refine ⟨hne.image _, fun a ha b hb ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        exact hσ.2 u.1 (@Finset.mem_image_of_mem _ _ (Classical.decEq S) σ Subtype.val u hu)
          w.1 (@Finset.mem_image_of_mem _ _ (Classical.decEq S) σ Subtype.val w hw) }
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (stepLinkComplex n m (boxVertexAt n m α hα) r).toPreAbstractSimplicialComplex
      (L.restrict N).toPreAbstractSimplicialComplex :=
    { toFun := fun z ↦ ⟨⟨z.1, ((hST z.1).mpr z.2).1⟩, (hNT _).mpr z.2⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_stepLinkComplex_iff] at hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_restrict_iff, mem_restrict_intRipsComplex_iff]
        let σ' := σ.image fun z : T ↦ (⟨⟨z.1, ((hST z.1).mpr z.2).1⟩, (hNT _).mpr z.2⟩ : N)
        have hcoe : ((@Finset.image _ _ (Classical.decEq S) Subtype.val σ' : Finset S) : Set S) =
            Subtype.val '' (σ' : Set N) := @Finset.coe_image _ _ (Classical.decEq S) _ _
        refine ⟨by rw [← Finset.coe_nonempty, hcoe, Set.image_nonempty, Finset.coe_nonempty]
                   exact hσ.1.image _, fun a ha b hb ↦ ?_⟩
        rw [← Finset.mem_coe, hcoe] at ha hb
        obtain ⟨_, hu, rfl⟩ := ha
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨_, hv, rfl⟩ := hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact hσ.2 x hx y hy }
  exact (((isFlag_intRipsComplex n r).restrict S).linkRealizationHomeomorphRestrictNeighborSet
    v₀).trans <| f.realizationHomeomorph g
      (DFunLike.ext _ _ fun _ ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
          PreAbstractSimplicialComplex.SimplicialMap.id_apply]; rfl)
      (DFunLike.ext _ _ fun _ ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
          PreAbstractSimplicialComplex.SimplicialMap.id_apply]; rfl)

/-- Single-step vertex removal on `remBoxSet` from contractibility of `stepLinkComplex`. -/
theorem nonempty_homotopyEquiv_remBoxSet_succ_of_contractible_stepLinkComplex {n m r α : ℕ}
    (hα : α < (m + 1) ^ n)
    (hc : ContractibleSpace (stepLinkComplex n m (boxVertexAt n m α hα) r).Realization) :
    Nonempty (((intRipsComplex n r).restrict (remBoxSet n m α)).Realization ≃ₕ
      ((intRipsComplex n r).restrict (remBoxSet n m (α + 1))).Realization) := by
  let _ := hc
  have h :=
    (isFlag_intRipsComplex n r).nonempty_homotopyEquiv_restrict_diff_singleton_of_contractible
      (boxVertexAt_mem_remBoxSet hα)
      (remBoxNeighborHomeomorphStepLink n m r α hα).contractibleSpace
  rwa [remBoxSet_diff_boxVertexAt hα] at h

/-- Inductive vertex-removal reduction from `stepLinkComplex` to `boxRipsComplex`. -/
theorem contractibleSpace_boxRipsComplex_of_forall_stepLinkComplex {n m r : ℕ}
    (hc : ∀ δ ∈ gridBoxSet n m, δ ≠ (fun _ ↦ (m : ℤ)) →
      ContractibleSpace (stepLinkComplex n m δ r).Realization) :
    ContractibleSpace (boxRipsComplex n m r).Realization := by
  have hpos : 0 < (m + 1) ^ n := Nat.pos_of_ne_zero (pow_ne_zero n (Nat.succ_ne_zero m))
  suffices hstep : ∀ k : ℕ, ContractibleSpace
      ((intRipsComplex n r).restrict (remBoxSet n m ((m + 1) ^ n - 1 - k))).Realization by
    have hc0 := hstep ((m + 1) ^ n - 1)
    rwa [Nat.sub_self, remBoxSet_zero, ← boxRipsComplex_def] at hc0
  intro k; induction k with
  | zero =>
    rw [Nat.sub_zero, remBoxSet_last]
    let topPt : ({fun _ : Fin n ↦ (m : ℤ)} : Set (Fin n → ℤ)) :=
      ⟨fun _ ↦ (m : ℤ), Set.mem_singleton _⟩
    let L := (intRipsComplex n r).restrict ({fun _ : Fin n ↦ (m : ℤ)} : Set (Fin n → ℤ))
    exact AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := topPt)
      ⟨L.singleton_mem topPt, fun σ hσ ↦ by
        obtain ⟨u, hu⟩ := (L.isRelLowerSet_faces hσ).1
        have hu_eq : topPt = u := Subtype.ext (Set.mem_singleton_iff.mp u.2).symm
        rwa [hu_eq, Finset.insert_eq_of_mem hu]⟩
  | succ k ih =>
    by_cases hk : (m + 1) ^ n - 1 ≤ k
    · rwa [show (m + 1) ^ n - 1 - (k + 1) = 0 by omega, ← show (m + 1) ^ n - 1 - k = 0 by omega]
    · let α := (m + 1) ^ n - 1 - (k + 1)
      have hα : α < (m + 1) ^ n := by omega
      have hδ_ne : boxVertexAt n m α hα ≠ (fun _ ↦ (m : ℤ)) := by
        rw [← boxVertexAt_last n m]
        exact fun hEq ↦ (show α ≠ (m + 1) ^ n - 1 by omega) ((boxVertexAt_inj hα _).mp hEq)
      obtain ⟨e⟩ := nonempty_homotopyEquiv_remBoxSet_succ_of_contractible_stepLinkComplex hα
        (hc _ (boxVertexAt_mem_gridBoxSet hα) hδ_ne)
      rw [show α + 1 = (m + 1) ^ n - 1 - k by omega] at e
      let _ := ih; exact e.contractibleSpace

/-! ### 4. Coordinate-Bound and Tuple-Sum Subsets of `stepLinkSet` -/

/-- Subset of `stepLinkSet n m δ r` with `|x i| ≤ halfFloor r` for all `i`. -/
def leHalfFloorSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | ∀ i : Fin n, |x.1 i| ≤ (halfFloor r : ℤ)}
theorem leHalfFloorSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    leHalfFloorSet n m δ r = {x | ∀ i : Fin n, |x.1 i| ≤ (halfFloor r : ℤ)} := by rfl
@[simp, grind =] theorem mem_leHalfFloorSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} :
    x ∈ leHalfFloorSet n m δ r ↔ ∀ i : Fin n, |x.1 i| ≤ (halfFloor r : ℤ) := by rfl

/-- Subset of `stepLinkSet n m δ r` with `|x i| ≤ halfFloor r` and `|x j| + |x k| ≤ halfCeil r`
for `j ≠ k`. -/
def pairHalfCeilSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | (∀ i : Fin n, |x.1 i| ≤ (halfFloor r : ℤ)) ∧
    ∀ j k : Fin n, j ≠ k → |x.1 j| + |x.1 k| ≤ (halfCeil r : ℤ)}
theorem pairHalfCeilSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : pairHalfCeilSet n m δ r =
    {x | (∀ i : Fin n, |x.1 i| ≤ (halfFloor r : ℤ)) ∧
      ∀ j k : Fin n, j ≠ k → |x.1 j| + |x.1 k| ≤ (halfCeil r : ℤ)} := by rfl
@[simp, grind =] theorem mem_pairHalfCeilSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} : x ∈ pairHalfCeilSet n m δ r ↔
      (∀ i : Fin n, |x.1 i| ≤ (halfFloor r : ℤ)) ∧
        ∀ j k : Fin n, j ≠ k → |x.1 j| + |x.1 k| ≤ (halfCeil r : ℤ) := by rfl

/-- Subset of `stepLinkSet n m δ r` with `|x i| < halfFloor r` and `|x j| + |x k| ≤ halfCeil r`
for `j ≠ k`. -/
def ltHalfFloorSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | (∀ i : Fin n, |x.1 i| < (halfFloor r : ℤ)) ∧
    ∀ j k : Fin n, j ≠ k → |x.1 j| + |x.1 k| ≤ (halfCeil r : ℤ)}
theorem ltHalfFloorSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : ltHalfFloorSet n m δ r =
    {x | (∀ i : Fin n, |x.1 i| < (halfFloor r : ℤ)) ∧
      ∀ j k : Fin n, j ≠ k → |x.1 j| + |x.1 k| ≤ (halfCeil r : ℤ)} := by rfl
@[simp, grind =] theorem mem_ltHalfFloorSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} : x ∈ ltHalfFloorSet n m δ r ↔
      (∀ i : Fin n, |x.1 i| < (halfFloor r : ℤ)) ∧
        ∀ j k : Fin n, j ≠ k → |x.1 j| + |x.1 k| ≤ (halfCeil r : ℤ) := by rfl

/-- Subset of `ltHalfFloorSet` with `∑ i ∈ S, |x i| < r - 1` for `#S = 3`. -/
def tripleBoundSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | x ∈ ltHalfFloorSet n m δ r ∧
    ∀ S : Finset (Fin n), S.card = 3 → ∑ i ∈ S, |x.1 i| < (r : ℤ) - 1}
theorem tripleBoundSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : tripleBoundSet n m δ r =
    {x | x ∈ ltHalfFloorSet n m δ r ∧
      ∀ S : Finset (Fin n), S.card = 3 → ∑ i ∈ S, |x.1 i| < (r : ℤ) - 1} := by rfl
@[simp, grind =] theorem mem_tripleBoundSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} : x ∈ tripleBoundSet n m δ r ↔ x ∈ ltHalfFloorSet n m δ r ∧
      ∀ S : Finset (Fin n), S.card = 3 → ∑ i ∈ S, |x.1 i| < (r : ℤ) - 1 := by rfl

/-- Subset of `tripleBoundSet` with `∑ i ∈ S, |x i| ≤ r - 1` for `#S = 4`. -/
def quadBoundSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | x ∈ tripleBoundSet n m δ r ∧
    ∀ S : Finset (Fin n), S.card = 4 → ∑ i ∈ S, |x.1 i| ≤ (r : ℤ) - 1}
theorem quadBoundSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : quadBoundSet n m δ r =
    {x | x ∈ tripleBoundSet n m δ r ∧
      ∀ S : Finset (Fin n), S.card = 4 → ∑ i ∈ S, |x.1 i| ≤ (r : ℤ) - 1} := by rfl
@[simp, grind =] theorem mem_quadBoundSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} : x ∈ quadBoundSet n m δ r ↔ x ∈ tripleBoundSet n m δ r ∧
      ∀ S : Finset (Fin n), S.card = 4 → ∑ i ∈ S, |x.1 i| ≤ (r : ℤ) - 1 := by rfl

/-- Subset of `ltHalfFloorSet` excluding vertices supported in `#S = 4` with
`∑ i ∈ S, |x i| ≥ r - 1`. -/
def strictQuadSupportSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) : Set (stepLinkSet n m δ r) :=
  {x | x ∈ ltHalfFloorSet n m δ r ∧ ¬ ∃ S : Finset (Fin n), S.card = 4 ∧
    ∑ i ∈ S, |x.1 i| ≥ (r : ℤ) - 1 ∧ ∀ s : Fin n, s ∉ S → x.1 s = 0}
theorem strictQuadSupportSet_def (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    strictQuadSupportSet n m δ r = {x | x ∈ ltHalfFloorSet n m δ r ∧
      ¬ ∃ S : Finset (Fin n), S.card = 4 ∧ ∑ i ∈ S, |x.1 i| ≥ (r : ℤ) - 1 ∧
        ∀ s : Fin n, s ∉ S → x.1 s = 0} := by rfl
@[simp, grind =] theorem mem_strictQuadSupportSet_iff {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} : x ∈ strictQuadSupportSet n m δ r ↔ x ∈ ltHalfFloorSet n m δ r ∧
      ¬ ∃ S : Finset (Fin n), S.card = 4 ∧ ∑ i ∈ S, |x.1 i| ≥ (r : ℤ) - 1 ∧
        ∀ s : Fin n, s ∉ S → x.1 s = 0 := by rfl

theorem pairHalfCeilSet_subset_leHalfFloorSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    pairHalfCeilSet n m δ r ⊆ leHalfFloorSet n m δ r :=
  fun _ hx ↦ (mem_pairHalfCeilSet_iff.mp hx).1
theorem ltHalfFloorSet_subset_pairHalfCeilSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    ltHalfFloorSet n m δ r ⊆ pairHalfCeilSet n m δ r :=
  fun _ hx ↦ ⟨fun i ↦ ((mem_ltHalfFloorSet_iff.mp hx).1 i).le, (mem_ltHalfFloorSet_iff.mp hx).2⟩
theorem tripleBoundSet_subset_ltHalfFloorSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    tripleBoundSet n m δ r ⊆ ltHalfFloorSet n m δ r :=
  fun _ hx ↦ (mem_tripleBoundSet_iff.mp hx).1
theorem quadBoundSet_subset_tripleBoundSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    quadBoundSet n m δ r ⊆ tripleBoundSet n m δ r :=
  fun _ hx ↦ (mem_quadBoundSet_iff.mp hx).1
theorem strictQuadSupportSet_subset_ltHalfFloorSet (n m : ℕ) (δ : Fin n → ℤ) (r : ℕ) :
    strictQuadSupportSet n m δ r ⊆ ltHalfFloorSet n m δ r :=
  fun _ hx ↦ (mem_strictQuadSupportSet_iff.mp hx).1

end

end Papers.arxiv_2511_04238
