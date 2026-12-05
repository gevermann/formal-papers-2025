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

public import Papers.arxiv_2511_04238.BoxHomotopy
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TauCeti.AlgebraicTopology.Singular.Reduced

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Basic.Countable.Small
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Simple Connectivity, Scale-2 Homotopy Type, and Conjecture 5.4

Simple connectivity of $\mathcal{VR}(\mathbb{Z}^n; r)$ for all $r \ge 2$ (Theorems 4.14 and 1.5),
homotopy equivalence of $\mathcal{VR}(\mathbb{Z}^n; 2)$ with a countable infinite wedge of
$3$-spheres for $n \ge 3$ (Theorems 4.15 and 1.4), and Section 5 questions and Conjecture 5.4
(including its implication of Zaremsky's contractibility conjecture) for `arXiv:2511.04238 (v1)`
(*On the Vietoris-Rips Complexes of Integer Lattices*), proved under standard Lean axioms.

## Main declarations
- Symmetric boxes and directed exhaustion:
  `symBoxSet`, `symBoxSet_def`, `mem_symBoxSet_iff`.
- Theorems 4.14 and 1.5 (`theorem:simplyconnected_inside`, `thm:simplyconnected_intro`):
  `simplyConnectedSpace_intRipsComplex_two`, `simplyConnectedSpace_intRipsComplex`,
  `simplyConnectedSpace_vietorisRipsComplexLE`.
- Theorems 4.15 and 1.4 (`thm:(Z^n;2)`, `thm:r=2_Intro`):
  `isZero_singularHomology_intRipsComplex_two`, `homotopyEquiv_intRipsComplex_two_sphereWedge_nat`,
  `homotopyEquiv_vietorisRipsComplexLE_two_sphereWedge_nat`.
- Section 5 questions and Conjecture 5.4 (`conj:homoloyof_lattices_and_cube`):
  `ScaleThreeWedgeQuestion`, `IntermediateScaleSphereWedgeQuestion`,
  `LatticeCubeHomologyConjecture`, `contractibleSpace_cubeRipsComplex_of_le`,
  `zaremskyRipsContractibilityConjecture_of_latticeCubeHomologyConjecture`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Theorems 1.4–1.5 (`\label{thm:r=2_Intro}`, L216–226),
  Theorems 4.14–4.15 (`\label{theorem:simplyconnected_inside}`,
  L1604–1627), and Section 5 Questions 5.2–5.3 & Conjecture 5.4
  (`\label{conj:homoloyof_lattices_and_cube}`, L1734–1755).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph AlgebraicTopology CategoryTheory Limits
open scoped ContinuousMap DirectSum

/-! ### 1. Symmetric Boxes and Translation Equivalence to $\Delta_{2M}^{n, r}$ -/

/-- The symmetric integer lattice box $\{-M, \dots, M\}^n \subseteq \mathbb{Z}^n$. -/
def symBoxSet (n M : ℕ) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ | ∀ i : Fin n, -(M : ℤ) ≤ x i ∧ x i ≤ (M : ℤ)}

/-- Definitional unfolding of `symBoxSet`. -/
lemma symBoxSet_def (n M : ℕ) :
    symBoxSet n M = {x : Fin n → ℤ | ∀ i : Fin n, -(M : ℤ) ≤ x i ∧ x i ≤ (M : ℤ)} := by rfl

/-- Membership characterization for `symBoxSet n M`. -/
@[simp, grind =] theorem mem_symBoxSet_iff {n M : ℕ} {x : Fin n → ℤ} :
    x ∈ symBoxSet n M ↔ ∀ i : Fin n, -(M : ℤ) ≤ x i ∧ x i ≤ (M : ℤ) := Iff.rfl

private lemma symBoxSet_eq_Icc (n M : ℕ) :
    symBoxSet n M = Set.Icc (fun _ : Fin n ↦ -(M : ℤ)) (fun _ : Fin n ↦ (M : ℤ)) := by
  ext x
  simp only [mem_symBoxSet_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

private lemma symBoxSet_mono {n M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    symBoxSet n M₁ ⊆ symBoxSet n M₂ := fun _ hx i ↦ by
  have hi := mem_symBoxSet_iff.mp hx i
  omega

private lemma subset_symBoxSet_sup {n : ℕ} (V : Finset (Fin n → ℤ)) :
    (V : Set (Fin n → ℤ)) ⊆ symBoxSet n (V.sup intLInfNorm) := fun x hx i ↦ by
  have h1 := (natAbs_le_intLInfNorm x i).trans (Finset.le_sup (f := intLInfNorm) hx)
  omega

private noncomputable def symBoxHomeomorphBox (n M r : ℕ) :
    ((intRipsComplex n r).restrict (symBoxSet n M)).Realization ≃ₜ
      (boxRipsComplex n (2 * M) r).Realization := by
  have hST : ∀ x : Fin n → ℤ,
      x ∈ symBoxSet n M ↔ x + (fun _ : Fin n ↦ (M : ℤ)) ∈ gridBoxSet n (2 * M) := fun x ↦ by
    rw [mem_symBoxSet_iff, mem_gridBoxSet_iff]
    exact forall_congr' fun _ ↦ by simp only [Pi.add_apply]; push_cast; omega
  rw [boxRipsComplex_def]
  exact intRipsRestrictTranslateHomeomorph n r (fun _ ↦ (M : ℤ)) hST

private lemma simplyConnectedSpace_symBox_two (n M : ℕ) :
    SimplyConnectedSpace ((intRipsComplex n 2).restrict (symBoxSet n M)).Realization := by
  have := simplyConnectedSpace_boxRipsComplex_two n (2 * M)
  exact (symBoxHomeomorphBox n M 2).toHomotopyEquiv.simplyConnectedSpace

private def restrictSubsetSimplicialMap {n r : ℕ} {S T : Set (Fin n → ℤ)} (hST : S ⊆ T) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((intRipsComplex n r).restrict S).toPreAbstractSimplicialComplex
      ((intRipsComplex n r).restrict T).toPreAbstractSimplicialComplex where
  toFun u := ⟨u.1, hST u.2⟩
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_restrict_intRipsComplex_iff] at hσ ⊢
    refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact hσ.2 x hx y hy

private lemma realizationMap_intRipsRestrictInclusion_eq (n r : ℕ) (S : Set (Fin n → ℤ)) :
    (intRipsRestrictInclusion (n := n) (r := r) S).realizationMap =
      @PreAbstractSimplicialComplex.SimplicialMap.realizationMap _ _ (Classical.decEq _) _ _
        ((intRipsComplex n r).restrictInclusion S) := by
  refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    @PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _ (Classical.decEq _) _ _
      ((intRipsComplex n r).restrictInclusion S) x,
    intRipsRestrictInclusion_def, AbstractSimplicialComplex.coe_restrictInclusion]

private lemma isClosedEmbedding_intRipsRestrictInclusion (n r : ℕ) (S : Set (Fin n → ℤ)) :
    Topology.IsClosedEmbedding (intRipsRestrictInclusion (n := n) (r := r) S).realizationMap := by
  rw [realizationMap_intRipsRestrictInclusion_eq]
  exact (intRipsComplex n r).isClosedEmbedding_restrictInclusion_realizationMap S

private lemma mem_range_intRipsRestrictInclusion (n r : ℕ) (S : Set (Fin n → ℤ))
    (x : (intRipsComplex n r).Realization) :
    x ∈ Set.range (intRipsRestrictInclusion (n := n) (r := r) S).realizationMap ↔
      (x.1.support : Set (Fin n → ℤ)) ⊆ S := by
  rw [realizationMap_intRipsRestrictInclusion_eq]
  exact (intRipsComplex n r).mem_range_restrictInclusion_realizationMap S x

private lemma intRipsRestrictInclusion_comp_subset {n r : ℕ} {S T : Set (Fin n → ℤ)}
    (hST : S ⊆ T) :
    (intRipsRestrictInclusion (n := n) (r := r) T).realizationMap.comp
        (restrictSubsetSimplicialMap (n := n) (r := r) hST).realizationMap =
      (intRipsRestrictInclusion (n := n) (r := r) S).realizationMap := by
  rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  congr 1
  exact DFunLike.ext _ _ fun _ ↦ by
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, intRipsRestrictInclusion_apply,
      intRipsRestrictInclusion_apply]
    rfl

/-! ### 2. Theorem 4.14 (Base Case $r = 2$) -/

private lemma pathConnectedSpace_intRipsComplex_two (n : ℕ) :
    PathConnectedSpace (intRipsComplex n 2).Realization := by
  classical
  refine ⟨⟨(intRipsComplex n 2).vertex 0⟩, fun x y ↦ ?_⟩
  let V : Finset (Fin n → ℤ) := x.1.support ∪ y.1.support
  let M : ℕ := V.sup intLInfNorm
  have hVS : (V : Set (Fin n → ℤ)) ⊆ symBoxSet n M := subset_symBoxSet_sup V
  have hxS : (x.1.support : Set (Fin n → ℤ)) ⊆ symBoxSet n M :=
    (Finset.coe_subset.mpr Finset.subset_union_left).trans hVS
  have hyS : (y.1.support : Set (Fin n → ℤ)) ⊆ symBoxSet n M :=
    (Finset.coe_subset.mpr Finset.subset_union_right).trans hVS
  let jM := (intRipsRestrictInclusion (n := n) (r := 2) (symBoxSet n M)).realizationMap
  obtain ⟨x', hx'⟩ := (mem_range_intRipsRestrictInclusion n 2 (symBoxSet n M) x).mpr hxS
  obtain ⟨y', hy'⟩ := (mem_range_intRipsRestrictInclusion n 2 (symBoxSet n M) y).mpr hyS
  have := simplyConnectedSpace_symBox_two n M
  have hjoin : Joined x' y' := PathConnectedSpace.joined x' y'
  have hmap := hjoin.map jM.continuous
  rwa [hx', hy'] at hmap

/-- `(intRipsComplex n 2).Realization` is simply connected for all `n : ℕ`. -/
theorem simplyConnectedSpace_intRipsComplex_two (n : ℕ) :
    SimplyConnectedSpace (intRipsComplex n 2).Realization := by
  have := pathConnectedSpace_intRipsComplex_two n
  refine simply_connected_iff_paths_homotopic.mpr
    ⟨inferInstance, fun x y ↦ ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p₁ p₂ ↦ Quotient.sound ?_⟩⟩
  let f : C(unitInterval ⊕ unitInterval, (intRipsComplex n 2).Realization) :=
    ⟨Sum.elim p₁ p₂, p₁.continuous.sumElim p₂.continuous⟩
  have hcomp : IsCompact (Set.range f) := isCompact_range f.continuous
  obtain ⟨V, g, hg⟩ :=
    AbstractSimplicialComplex.exists_finite_restrict_factorization (intRipsComplex n 2) f hcomp
  let M : ℕ := V.sup intLInfNorm
  have hVM : (V : Set (Fin n → ℤ)) ⊆ symBoxSet n M := subset_symBoxSet_sup V
  let jM := (intRipsRestrictInclusion (n := n) (r := 2) (symBoxSet n M)).realizationMap
  let g' : C(unitInterval ⊕ unitInterval,
      ((intRipsComplex n 2).restrict (symBoxSet n M)).Realization) :=
    (restrictSubsetSimplicialMap (n := n) (r := 2) hVM).realizationMap.comp g
  have hg' : jM.comp g' = f := by
    dsimp only [g', jM]
    rw [← ContinuousMap.comp_assoc, intRipsRestrictInclusion_comp_subset hVM,
      realizationMap_intRipsRestrictInclusion_eq, hg]
  have hjM_inj : Function.Injective jM :=
    (isClosedEmbedding_intRipsRestrictInclusion n 2 (symBoxSet n M)).injective
  let x' := g' (Sum.inl 0)
  let y' := g' (Sum.inl 1)
  have hsrc : g' (Sum.inr 0) = x' := hjM_inj <| by
    have h1 := congrFun (congrArg DFunLike.coe hg') (Sum.inr 0)
    have h2 := congrFun (congrArg DFunLike.coe hg') (Sum.inl 0)
    simpa [f] using h1.trans (p₂.source.trans p₁.source.symm |>.trans h2.symm)
  have htgt : g' (Sum.inr 1) = y' := hjM_inj <| by
    have h1 := congrFun (congrArg DFunLike.coe hg') (Sum.inr 1)
    have h2 := congrFun (congrArg DFunLike.coe hg') (Sum.inl 1)
    simpa [f] using h1.trans (p₂.target.trans p₁.target.symm |>.trans h2.symm)
  let q₁ : Path x' y' :=
    { toFun := fun t ↦ g' (Sum.inl t)
      continuous_toFun := g'.continuous.comp continuous_inl
      source' := rfl
      target' := rfl }
  let q₂ : Path x' y' :=
    { toFun := fun t ↦ g' (Sum.inr t)
      continuous_toFun := g'.continuous.comp continuous_inr
      source' := hsrc
      target' := htgt }
  have := simplyConnectedSpace_symBox_two n M
  have hhom : q₁.Homotopic q₂ := SimplyConnectedSpace.paths_homotopic q₁ q₂
  obtain ⟨H⟩ := hhom
  refine ⟨{
    toFun := fun s ↦ jM (H s)
    continuous_toFun := jM.continuous.comp H.continuous
    map_zero_left := fun t ↦ by
      have h0 : H (0, t) = q₁ t := H.toHomotopy.apply_zero t
      rw [h0]
      exact congrFun (congrArg DFunLike.coe hg') (Sum.inl t)
    map_one_left := fun t ↦ by
      have h1 : H (1, t) = q₂ t := H.toHomotopy.apply_one t
      rw [h1]
      exact congrFun (congrArg DFunLike.coe hg') (Sum.inr t)
    prop' := fun s t ht ↦ by
      dsimp only [ContinuousMap.coe_mk]
      rcases ht with rfl | rfl
      · have h0 : H (s, 0) = q₁ 0 := H.prop s 0 (Or.inl rfl)
        rw [h0]
        exact congrFun (congrArg DFunLike.coe hg') (Sum.inl 0)
      · have h1 : H (s, 1) = q₁ 1 := H.prop s 1 (Or.inr rfl)
        rw [h1]
        exact congrFun (congrArg DFunLike.coe hg') (Sum.inl 1) }⟩

/-! ### 3. Manhattan 1-Skeleton Straightening and Theorem 4.14 / Theorem 1.5 -/

private def minAntiLex {n : ℕ} (s : Finset (Fin n → ℤ)) (hs : s.Nonempty) : Fin n → ℤ :=
  ((s.image AntiLex.ofVec).min' (hs.image _)).toVec

private def maxAntiLex {n : ℕ} (s : Finset (Fin n → ℤ)) (hs : s.Nonempty) : Fin n → ℤ :=
  ((s.image AntiLex.ofVec).max' (hs.image _)).toVec

private lemma minAntiLex_eq_of_eq {n : ℕ} {s t : Finset (Fin n → ℤ)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    minAntiLex s hs = minAntiLex t ht := by subst h; rfl

private lemma maxAntiLex_eq_of_eq {n : ℕ} {s t : Finset (Fin n → ℤ)}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    maxAntiLex s hs = maxAntiLex t ht := by subst h; rfl

private lemma minAntiLex_mem {n : ℕ} (s : Finset (Fin n → ℤ)) (hs : s.Nonempty) :
    minAntiLex s hs ∈ s := by
  have h := Finset.min'_mem (s.image AntiLex.ofVec) (hs.image _)
  obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp h
  simpa [minAntiLex, ← hx_eq] using hx

private lemma maxAntiLex_mem {n : ℕ} (s : Finset (Fin n → ℤ)) (hs : s.Nonempty) :
    maxAntiLex s hs ∈ s := by
  have h := Finset.max'_mem (s.image AntiLex.ofVec) (hs.image _)
  obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp h
  simpa [maxAntiLex, ← hx_eq] using hx

private lemma minAntiLex_singleton {n : ℕ} (x : Fin n → ℤ) :
    minAntiLex {x} (Finset.singleton_nonempty x) = x := by
  simp [minAntiLex]

private lemma maxAntiLex_singleton {n : ℕ} (x : Fin n → ℤ) :
    maxAntiLex {x} (Finset.singleton_nonempty x) = x := by
  simp [maxAntiLex]

private lemma minAntiLex_pair_of_lt {n : ℕ} {u v : Fin n → ℤ} (h : antiLexLt u v) :
    minAntiLex {u, v} (Finset.insert_nonempty u {v}) = u := by
  have hle : AntiLex.ofVec u ≤ AntiLex.ofVec v := by
    change antiLexLe (AntiLex.ofVec u).toVec (AntiLex.ofVec v).toVec
    rw [AntiLex.toVec_ofVec, AntiLex.toVec_ofVec]
    exact antiLexLe_iff.mpr (Or.inr h)
  have hmin : (({u, v} : Finset (Fin n → ℤ)).image AntiLex.ofVec).min'
      ((Finset.insert_nonempty u {v}).image _) = AntiLex.ofVec u := by
    refine le_antisymm
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_insert_self u {v}, rfl⟩))
      (Finset.le_min' _ _ _ fun a ha ↦ ?_)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact le_rfl
    · exact hle
  dsimp only [minAntiLex]
  rw [hmin, AntiLex.toVec_ofVec]

private lemma maxAntiLex_pair_of_lt {n : ℕ} {u v : Fin n → ℤ} (h : antiLexLt u v) :
    maxAntiLex {u, v} (Finset.insert_nonempty u {v}) = v := by
  have hle : AntiLex.ofVec u ≤ AntiLex.ofVec v := by
    change antiLexLe (AntiLex.ofVec u).toVec (AntiLex.ofVec v).toVec
    rw [AntiLex.toVec_ofVec, AntiLex.toVec_ofVec]
    exact antiLexLe_iff.mpr (Or.inr h)
  have hmax : (({u, v} : Finset (Fin n → ℤ)).image AntiLex.ofVec).max'
      ((Finset.insert_nonempty u {v}).image _) = AntiLex.ofVec v := by
    refine le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), rfl⟩))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hle
    · exact le_rfl
  dsimp only [maxAntiLex]
  rw [hmax, AntiLex.toVec_ofVec]

private lemma antiLexLt_minAntiLex_maxAntiLex_of_ne {n : ℕ} {s : Finset (Fin n → ℤ)}
    (hs : s.Nonempty) (hne : minAntiLex s hs ≠ maxAntiLex s hs) :
    antiLexLt (minAntiLex s hs) (maxAntiLex s hs) := by
  have hle : (s.image AntiLex.ofVec).min' (hs.image _) ≤
      (s.image AntiLex.ofVec).max' (hs.image _) :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hne' : (s.image AntiLex.ofVec).min' (hs.image _) ≠
      (s.image AntiLex.ofVec).max' (hs.image _) := fun heq ↦ hne (congrArg AntiLex.toVec heq)
  exact lt_of_le_of_ne hle hne'

private lemma finset_eq_pair_minAntiLex_maxAntiLex {n : ℕ} {s : Finset (Fin n → ℤ)}
    (hs : s.Nonempty) (hcard : s.card ≤ 2) :
    s = {minAntiLex s hs, maxAntiLex s hs} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    by_contra hne
    push Not at hne
    have h3 : ({minAntiLex s hs, maxAntiLex s hs, w} : Finset (Fin n → ℤ)) ⊆ s := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact minAntiLex_mem s hs
      · exact maxAntiLex_mem s hs
      · exact hw
    have hne_mm : minAntiLex s hs ≠ maxAntiLex s hs := fun heq ↦ by
      have hmin_le : (s.image AntiLex.ofVec).min' (hs.image _) ≤ AntiLex.ofVec w :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      have hle_max : AntiLex.ofVec w ≤ (s.image AntiLex.ofVec).max' (hs.image _) :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      have heq' : (s.image AntiLex.ofVec).min' (hs.image _) =
          (s.image AntiLex.ofVec).max' (hs.image _) := AntiLex.ext heq
      have hw_eq : AntiLex.ofVec w = (s.image AntiLex.ofVec).min' (hs.image _) :=
        le_antisymm (heq' ▸ hle_max) hmin_le
      have hw_vec : w = minAntiLex s hs := by
        simpa [minAntiLex, AntiLex.toVec_ofVec] using congrArg AntiLex.toVec hw_eq
      exact hne.1 hw_vec
    have hcard3 : ({minAntiLex s hs, maxAntiLex s hs, w} : Finset (Fin n → ℤ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne.2.symm]
      · simp [hne_mm, hne.1.symm]
    have := Finset.card_le_card h3
    omega
  · rintro (rfl | rfl)
    · exact minAntiLex_mem s hs
    · exact maxAntiLex_mem s hs

private noncomputable def manhattanStep {n : ℕ} (x y : Fin n → ℤ) : Fin n → ℤ :=
  if h : ∃ i : Fin n, x i ≠ y i then
    let i := Classical.choose h
    Function.update x i (if x i < y i then x i + 1 else x i - 1)
  else x

private lemma intL1Dist_manhattanStep_le {n : ℕ} (x y : Fin n → ℤ) :
    intL1Dist x (manhattanStep x y) ≤ 1 := by
  classical
  unfold manhattanStep
  split_ifs with h
  · set i := Classical.choose h
    rw [intL1Dist_def, intL1Norm_def]
    simp only [Pi.sub_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji ↦ by
      simp [Function.update_of_ne hji]), Function.update_self]
    split_ifs <;> omega
  · simp

private lemma intL1Dist_manhattanStep_right {n : ℕ} (x y : Fin n → ℤ) :
    intL1Dist (manhattanStep x y) y = intL1Dist x y - 1 := by
  classical
  unfold manhattanStep
  split_ifs with h
  · let i := Classical.choose h
    have hi : x i ≠ y i := Classical.choose_spec h
    rw [intL1Dist_def, intL1Dist_def, intL1Norm_def, intL1Norm_def]
    simp only [Pi.sub_apply]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ (Function.update x i
        (if x i < y i then x i + 1 else x i - 1) j - y j).natAbs) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ (x j - y j).natAbs) (Finset.mem_univ i)
    have herase : ∑ j ∈ Finset.univ.erase i,
        (Function.update x i (if x i < y i then x i + 1 else x i - 1) j - y j).natAbs =
        ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← h1, ← h2, Function.update_self, herase]
    split_ifs <;> omega
  · push Not at h
    have hxy : x = y := funext h
    subst hxy
    simp

private noncomputable def manhattanIter {n : ℕ} (x y : Fin n → ℤ) (j : ℕ) : Fin n → ℤ :=
  (fun z ↦ manhattanStep z y)^[j] x

private lemma manhattanIter_zero {n : ℕ} (x y : Fin n → ℤ) : manhattanIter x y 0 = x := rfl

private lemma manhattanIter_succ {n : ℕ} (x y : Fin n → ℤ) (j : ℕ) :
    manhattanIter x y (j + 1) = manhattanStep (manhattanIter x y j) y :=
  Function.iterate_succ_apply' _ j x

private lemma intL1Dist_manhattanIter_succ {n : ℕ} (x y : Fin n → ℤ) (j : ℕ) :
    intL1Dist (manhattanIter x y j) (manhattanIter x y (j + 1)) ≤ 1 := by
  rw [manhattanIter_succ]
  exact intL1Dist_manhattanStep_le _ y

private lemma intL1Dist_manhattanIter_right {n : ℕ} (x y : Fin n → ℤ) (j : ℕ) :
    intL1Dist (manhattanIter x y j) y = intL1Dist x y - j := by
  induction j with
  | zero => simp [manhattanIter_zero]
  | succ j ih =>
    rw [manhattanIter_succ, intL1Dist_manhattanStep_right, ih]
    omega

private lemma manhattanIter_dist {n : ℕ} (x y : Fin n → ℤ) :
    manhattanIter x y (intL1Dist x y) = y := by
  have h := intL1Dist_manhattanIter_right x y (intL1Dist x y)
  rw [Nat.sub_self] at h
  exact intL1Dist_eq_zero_iff.mp h

private lemma intL1Dist_manhattanIter_le_sub {n : ℕ} (x y : Fin n → ℤ) {i j : ℕ} (hij : i ≤ j) :
    intL1Dist (manhattanIter x y i) (manhattanIter x y j) ≤ j - i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      calc intL1Dist (manhattanIter x y i) (manhattanIter x y (j + 1))
          ≤ intL1Dist (manhattanIter x y i) (manhattanIter x y j) +
            intL1Dist (manhattanIter x y j) (manhattanIter x y (j + 1)) :=
          intL1Dist_triangle _ _ _
        _ ≤ (j - i) + 1 := Nat.add_le_add (ih hij') (intL1Dist_manhattanIter_succ x y j)
        _ = j + 1 - i := by omega

private noncomputable def manhattanFinset {n : ℕ} (x y : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (Finset.range (intL1Dist x y + 1)).image (manhattanIter x y)

private lemma left_mem_manhattanFinset {n : ℕ} (x y : Fin n → ℤ) :
    x ∈ manhattanFinset x y :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), manhattanIter_zero x y⟩

private lemma right_mem_manhattanFinset {n : ℕ} (x y : Fin n → ℤ) :
    y ∈ manhattanFinset x y :=
  Finset.mem_image.mpr ⟨intL1Dist x y, Finset.mem_range.mpr (Nat.lt_succ_self _),
    manhattanIter_dist x y⟩

private lemma manhattanFinset_mem_intRipsComplex {n r : ℕ} {x y : Fin n → ℤ}
    (hxy : intL1Dist x y ≤ r) : manhattanFinset x y ∈ intRipsComplex n r := by
  refine mem_intRipsComplex_iff.mpr ⟨⟨x, left_mem_manhattanFinset x y⟩, fun u hu v hv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_range] at hi hj
  rcases le_total i j with hij | hji
  · exact (intL1Dist_manhattanIter_le_sub x y hij).trans (by omega)
  · rw [intL1Dist_comm]
    exact (intL1Dist_manhattanIter_le_sub x y hji).trans (by omega)

private lemma pair_mem_intRipsComplex {n r : ℕ} {u v : Fin n → ℤ} (huv : intL1Dist u v ≤ r) :
    ({u, v} : Finset (Fin n → ℤ)) ∈ intRipsComplex n r := by
  refine mem_intRipsComplex_iff.mpr ⟨Finset.insert_nonempty u {v}, fun a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · exact huv
  · rwa [intL1Dist_comm]
  · simp

private noncomputable def mkStandardSimplex {ι : Type*} {σ : Finset ι} (x : ι →₀ ℝ)
    (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) (hsupp : x.support ⊆ σ) :
    AbstractSimplicialComplex.StandardSimplex σ :=
  ⟨x, by
    classical
    convert AbstractSimplicialComplex.mem_standardSimplex_iff.mpr ⟨hnn, hsum, hsupp⟩ using 1
    rw [Finset.coe_image]⟩

private noncomputable def vertexInStandardSimplex {ι : Type*} {σ : Finset ι} {u : ι} (hu : u ∈ σ) :
    AbstractSimplicialComplex.StandardSimplex σ :=
  mkStandardSimplex (Finsupp.single u (1 : ℝ))
    (fun w ↦ by by_cases h : u = w <;> simp [h])
    (by simp)
    (fun w hw ↦ by
      have hne := Finsupp.mem_support_iff.mp hw
      by_contra hwσ
      have huw : u ≠ w := fun h ↦ hwσ (h ▸ hu)
      exact hne (Finsupp.single_eq_of_ne huw.symm))

private noncomputable def edgePathTwo {n : ℕ} (u v : Fin n → ℤ) (huv : intL1Dist u v ≤ 2) :
    Path ((intRipsComplex n 2).vertex u) ((intRipsComplex n 2).vertex v) := by
  let K₂ := intRipsComplex n 2
  let σ : TauCeti.SetLike.Face K₂ := ⟨{u, v}, pair_mem_intRipsComplex huv⟩
  let pu : AbstractSimplicialComplex.StandardSimplex σ.1 :=
    vertexInStandardSimplex (Finset.mem_insert_self u {v})
  let pv : AbstractSimplicialComplex.StandardSimplex σ.1 :=
    vertexInStandardSimplex (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  refine
    { toFun := fun t ↦ K₂.faceInclusion σ
        (AbstractSimplicialComplex.StandardSimplex.lineMap pu pv t)
      continuous_toFun := (K₂.continuous_faceInclusion σ).comp ?_
      source' := Subtype.ext (by
        simp [AbstractSimplicialComplex.faceInclusion_val, pu, vertexInStandardSimplex,
          mkStandardSimplex])
      target' := Subtype.ext (by
        simp [AbstractSimplicialComplex.faceInclusion_val, pv, vertexInStandardSimplex,
          mkStandardSimplex]) }
  rw [continuous_induced_rng]
  refine continuous_pi fun w ↦ ?_
  simp only [Function.comp_apply, AbstractSimplicialComplex.StandardSimplex.coe_lineMap,
    AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  fun_prop

private lemma support_edgePathTwo_subset {n : ℕ} (u v : Fin n → ℤ) (huv : intL1Dist u v ≤ 2)
    (t : unitInterval) :
    (edgePathTwo u v huv t).1.support ⊆ {u, v} := by
  dsimp only [edgePathTwo, Path.coe_mk_mk]
  rw [AbstractSimplicialComplex.faceInclusion_val]
  exact AbstractSimplicialComplex.StandardSimplex.support_subset _

private noncomputable def manhattanPathAux {n : ℕ} (x y : Fin n → ℤ) :
    (k : ℕ) → Path ((intRipsComplex n 2).vertex x)
      ((intRipsComplex n 2).vertex (manhattanIter x y k))
  | 0 => Path.refl ((intRipsComplex n 2).vertex x)
  | k + 1 => (manhattanPathAux x y k).trans
      (edgePathTwo (manhattanIter x y k) (manhattanIter x y (k + 1))
        ((intL1Dist_manhattanIter_succ x y k).trans (by decide)))

private lemma support_manhattanPathAux_subset {n : ℕ} (x y : Fin n → ℤ) (k : ℕ)
    (t : unitInterval) :
    (manhattanPathAux x y k t).1.support ⊆ (Finset.range (k + 1)).image (manhattanIter x y) := by
  induction k generalizing t with
  | zero =>
    change ((intRipsComplex n 2).vertex x).1.support ⊆ _
    rw [AbstractSimplicialComplex.support_vertex]
    simp [manhattanIter_zero]
  | succ k ih =>
    simp only [manhattanPathAux, Path.trans_apply]
    split_ifs with ht
    · exact (ih _).trans (Finset.image_subset_image (Finset.range_mono (Nat.le_succ _)))
    · refine (support_edgePathTwo_subset _ _ _ _).trans ?_
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩

private noncomputable def manhattanPath {n : ℕ} (x y : Fin n → ℤ) :
    Path ((intRipsComplex n 2).vertex x) ((intRipsComplex n 2).vertex y) :=
  (manhattanPathAux x y (intL1Dist x y)).cast rfl
    (congrArg (intRipsComplex n 2).vertex (manhattanIter_dist x y).symm)

private lemma manhattanPath_self {n : ℕ} (x : Fin n → ℤ) (t : unitInterval) :
    manhattanPath x x t = (intRipsComplex n 2).vertex x := by
  dsimp only [manhattanPath, Path.cast_coe]
  have h0 : intL1Dist x x = 0 := intL1Dist_self x
  rw [h0]
  rfl

private lemma support_manhattanPath_subset {n : ℕ} (x y : Fin n → ℤ) (t : unitInterval) :
    (manhattanPath x y t).1.support ⊆ manhattanFinset x y := by
  dsimp only [manhattanPath, Path.cast_coe]
  exact support_manhattanPathAux_subset x y (intL1Dist x y) t

private lemma mem_unitInterval_realization_coord {ι : Type*} (K : AbstractSimplicialComplex ι)
    (p : K.Realization) (v : ι) : p.1 v ∈ unitInterval := by
  refine ⟨AbstractSimplicialComplex.Realization.nonneg K p v, ?_⟩
  by_cases hv : v ∈ p.1.support
  · have hsum : ∑ w ∈ p.1.support, p.1 w = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one K p
    rw [← hsum]
    exact Finset.single_le_sum (fun w _ ↦ AbstractSimplicialComplex.Realization.nonneg K p w) hv
  · rw [Finsupp.notMem_support_iff.mp hv]
    norm_num

private lemma pathConnectedSpace_intRipsComplex {n r : ℕ} (hr : 2 ≤ r) :
    PathConnectedSpace (intRipsComplex n r).Realization := by
  let K := intRipsComplex n r
  let K₂ := intRipsComplex n 2
  let ι₂ := AbstractSimplicialComplex.realizationMap (intRipsComplex_mono (n := n) hr)
  have hcont₂ : Continuous ι₂ := AbstractSimplicialComplex.continuous_realizationMap _
  have := pathConnectedSpace_intRipsComplex_two n
  have hjoin_vert : ∀ x : K.Realization, ∃ v : Fin n → ℤ, Joined x (K.vertex v) := fun x ↦ by
    have hne : x.1.support.Nonempty :=
      K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
    obtain ⟨v, hv⟩ := hne
    let σ : TauCeti.SetLike.Face K := ⟨x.1.support, K.support_mem x⟩
    let px : AbstractSimplicialComplex.StandardSimplex σ.1 :=
      mkStandardSimplex x.1 (AbstractSimplicialComplex.Realization.nonneg K x)
        (AbstractSimplicialComplex.Realization.sum_eq_one K x) Finset.Subset.rfl
    let pv : AbstractSimplicialComplex.StandardSimplex σ.1 := vertexInStandardSimplex hv
    refine ⟨v, ⟨{
      toFun := fun t ↦ K.faceInclusion σ
        (AbstractSimplicialComplex.StandardSimplex.lineMap px pv t)
      continuous_toFun := (K.continuous_faceInclusion σ).comp (by
        rw [continuous_induced_rng]
        refine continuous_pi fun w ↦ ?_
        simp only [Function.comp_apply, AbstractSimplicialComplex.StandardSimplex.coe_lineMap,
          AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        fun_prop)
      source' := Subtype.ext (by
        simp [AbstractSimplicialComplex.faceInclusion_val, px, mkStandardSimplex])
      target' := Subtype.ext (by
        simp [AbstractSimplicialComplex.faceInclusion_val, pv, vertexInStandardSimplex,
          mkStandardSimplex]) }⟩⟩
  refine ⟨⟨K.vertex 0⟩, fun x y ↦ ?_⟩
  obtain ⟨u, hxu⟩ := hjoin_vert x
  obtain ⟨v, hyv⟩ := hjoin_vert y
  have huv₂ : Joined (K₂.vertex u) (K₂.vertex v) := PathConnectedSpace.joined _ _
  have huv : Joined (K.vertex u) (K.vertex v) := by
    have hmap := huv₂.map hcont₂
    have hu : ι₂ (K₂.vertex u) = K.vertex u := Subtype.ext (by simp [ι₂])
    have hv : ι₂ (K₂.vertex v) = K.vertex v := Subtype.ext (by simp [ι₂])
    rwa [hu, hv] at hmap
  exact (hxu.trans huv).trans hyv.symm

private lemma surjective_homotopyGroupMap_skeleton_one (n r : ℕ) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin 1) (x := ((intRipsComplex n r).skeleton 1).vertex 0)
        (⟨AbstractSimplicialComplex.realizationMap ((intRipsComplex n r).skeleton_le 1),
          AbstractSimplicialComplex.continuous_realizationMap _⟩ :
          C(((intRipsComplex n r).skeleton 1).Realization, (intRipsComplex n r).Realization))
        rfl) := by
  let K := intRipsComplex n r
  let K₁ := K.skeleton 1
  let ι₁ : C(K₁.Realization, K.Realization) :=
    ⟨AbstractSimplicialComplex.realizationMap (K.skeleton_le 1),
      AbstractSimplicialComplex.continuous_realizationMap _⟩
  let : LinearOrder (Fin n → ℤ) :=
    LinearOrder.lift' (AntiLex.ofVec (n := n)) AntiLex.ofVec.injective
  let : Topology.CWComplex (Set.univ : Set K.Realization) := K.realizationCWComplex
  let X₁ : Set K.Realization :=
    (Topology.RelCWComplex.skeletonLT (Set.univ : Set K.Realization) 2 : Set K.Realization)
  have hX₁_range : X₁ = Set.range ι₁ := by
    have h1 := K.skeletonLT_realizationCWComplex 2
    have h2 := K.range_realizationMap_skeleton 1
    ext x
    simp only [X₁, h1, h2, ι₁, ContinuousMap.coe_mk, Set.mem_ofPred_eq]
    change ((x.1.support.card : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) ↔ _
    rw [ENat.natCast_le_natCast]
  have hemb₁ : Topology.IsEmbedding ι₁ :=
    (AbstractSimplicialComplex.isClosedEmbedding_realizationMap (K.skeleton_le 1)).isEmbedding
  let eRange : K₁.Realization ≃ₜ Set.range ι₁ :=
    (Equiv.ofInjective ι₁ hemb₁.injective).toHomeomorphOfIsInducing
      (hemb₁.codRestrict (Set.range ι₁) Set.mem_range_self).isInducing
  let e₁ : K₁.Realization ≃ₜ X₁ := eRange.trans (Homeomorph.setCongr hX₁_range.symm)
  let x₀ : K₁.Realization := K₁.vertex 0
  let a₀ : X₁ := e₁ x₀
  have hsurj_sk := TauCeti.surjective_homotopyGroupMap_skeletonLT
    (X := K.Realization) (C := Set.univ) (D := ∅) (n := 1) (A := X₁) (N := Fin 1)
    (by simp) rfl (Set.subset_univ X₁) a₀
  let eUniv : (Set.univ : Set K.Realization) ≃ₜ K.Realization := Homeomorph.Set.univ K.Realization
  have hι₁_eq : (eUniv : C((Set.univ : Set K.Realization), K.Realization)).comp
      ((ContinuousMap.inclusion (Set.subset_univ X₁)).comp (e₁ : C(K₁.Realization, X₁))) = ι₁ := by
    ext p; rfl
  have hcomp : HomotopyGroup.map (N := Fin 1) (x := x₀) ι₁ rfl =
      HomotopyGroup.map (N := Fin 1) (eUniv : C(_, K.Realization)) rfl ∘
        (HomotopyGroup.map (N := Fin 1) (ContinuousMap.inclusion (Set.subset_univ X₁)) rfl ∘
          HomotopyGroup.map (N := Fin 1) (e₁ : C(K₁.Realization, X₁)) rfl) := by
    funext γ
    rw [Function.comp_apply, Function.comp_apply,
      HomotopyGroup.map_comp_apply (f := (e₁ : C(K₁.Realization, X₁)))
        (g := ContinuousMap.inclusion (Set.subset_univ X₁)) rfl rfl,
      HomotopyGroup.map_comp_apply
        (f := (ContinuousMap.inclusion (Set.subset_univ X₁)).comp (e₁ : C(K₁.Realization, X₁)))
        (g := (eUniv : C((Set.univ : Set K.Realization), K.Realization))) rfl rfl]
    congr 1
  rw [hcomp]
  have hsurj_homeo : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      (e : A ≃ₜ B) (a : A),
      Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := a) (e : C(A, B)) rfl) := by
    intro A B _ _ e a γ
    refine ⟨HomotopyGroup.map (N := Fin 1) (e.symm : C(B, A)) (e.symm_apply_apply a) γ, ?_⟩
    rw [HomotopyGroup.map_comp_apply]
    have hid : (e : C(A, B)).comp (e.symm : C(B, A)) = ContinuousMap.id B := by
      ext b; exact e.apply_symm_apply b
    have hmap_id : HomotopyGroup.map (N := Fin 1)
        ((e : C(A, B)).comp (e.symm : C(B, A))) (by simp) γ =
        HomotopyGroup.map (N := Fin 1) (ContinuousMap.id B) rfl γ := by
      congr 1
    exact hmap_id.trans (HomotopyGroup.map_id_apply (N := Fin 1) γ)
  exact (hsurj_homeo eUniv _).comp (hsurj_sk.comp (hsurj_homeo e₁ x₀))

/-- For all `n : ℕ` and `r ≥ 2`, `(intRipsComplex n r).Realization` is simply connected. -/
theorem simplyConnectedSpace_intRipsComplex {n r : ℕ} (hr : 2 ≤ r) :
    SimplyConnectedSpace (intRipsComplex n r).Realization := by
  let K := intRipsComplex n r
  let K₁ := K.skeleton 1
  let K₂ := intRipsComplex n 2
  have : PathConnectedSpace K.Realization := pathConnectedSpace_intRipsComplex hr
  -- Define the 1-skeleton straightening map `φ : |K₁| → |K₂|`.
  let φFun : K₁.Realization → K₂.Realization := fun p ↦
    let hne : p.1.support.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem (K₁.support_mem p)
    let a := minAntiLex p.1.support hne
    let b := maxAntiLex p.1.support hne
    manhattanPath a b ⟨p.1 b, mem_unitInterval_realization_coord K₁ p b⟩
  have hφ_face : ∀ (σ : TauCeti.SetLike.Face K₁)
      (q : AbstractSimplicialComplex.StandardSimplex σ.1),
      let hne : σ.1.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem σ.2
      let u := minAntiLex σ.1 hne
      let v := maxAntiLex σ.1 hne
      φFun (K₁.faceInclusion σ q) =
        manhattanPath u v ⟨(K₁.faceInclusion σ q).1 v,
          mem_unitInterval_realization_coord K₁ (K₁.faceInclusion σ q) v⟩ := by
    intro σ q
    dsimp only
    set hσne : σ.1.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem σ.2
    set u := minAntiLex σ.1 hσne
    set v := maxAntiLex σ.1 hσne
    set p := K₁.faceInclusion σ q
    set hpne : p.1.support.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem (K₁.support_mem p)
    have hsub : p.1.support ⊆ σ.1 := by
      simpa only [p, AbstractSimplicialComplex.faceInclusion_val] using
        AbstractSimplicialComplex.StandardSimplex.support_subset q
    have hσ_eq : σ.1 = {u, v} :=
      finset_eq_pair_minAntiLex_maxAntiLex hσne (AbstractSimplicialComplex.mem_skeleton.mp σ.2).2
    have hpsupp_sub : p.1.support ⊆ {u, v} := hσ_eq ▸ hsub
    by_cases huv_eq : u = v
    · have hps : p.1.support = {u} := by
        have hsub' : p.1.support ⊆ {u} := by
          simpa only [huv_eq, Finset.pair_eq_singleton] using hpsupp_sub
        refine Finset.Subset.antisymm hsub' (Finset.singleton_subset_iff.mpr ?_)
        obtain ⟨z, hz⟩ := hpne
        rwa [← Finset.mem_singleton.mp (hsub' hz)]
      have ha : minAntiLex p.1.support hpne = u :=
        (minAntiLex_eq_of_eq hpne (Finset.singleton_nonempty u) hps).trans (minAntiLex_singleton u)
      have hb : maxAntiLex p.1.support hpne = u :=
        (maxAntiLex_eq_of_eq hpne (Finset.singleton_nonempty u) hps).trans (maxAntiLex_singleton u)
      dsimp only [φFun]
      rw [ha, hb, ← huv_eq, manhattanPath_self]
    · have huv_lt : antiLexLt u v := antiLexLt_minAntiLex_maxAntiLex_of_ne hσne huv_eq
      by_cases hu_mem : u ∈ p.1.support <;> by_cases hv_mem : v ∈ p.1.support
      · have hps : p.1.support = {u, v} := Finset.Subset.antisymm hpsupp_sub fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have ha : minAntiLex p.1.support hpne = u :=
          (minAntiLex_eq_of_eq hpne (Finset.insert_nonempty u {v}) hps).trans
            (minAntiLex_pair_of_lt huv_lt)
        have hb : maxAntiLex p.1.support hpne = v :=
          (maxAntiLex_eq_of_eq hpne (Finset.insert_nonempty u {v}) hps).trans
            (maxAntiLex_pair_of_lt huv_lt)
        dsimp only [φFun]
        rw [ha, hb]
      · have hps : p.1.support = {u} := by
          ext z
          exact ⟨fun hz ↦ by
            have := hpsupp_sub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_right fun hzv ↦ hv_mem (hzv ▸ hz),
            fun hz ↦ (Finset.mem_singleton.mp hz) ▸ hu_mem⟩
        have ha : minAntiLex p.1.support hpne = u :=
          (minAntiLex_eq_of_eq hpne (Finset.singleton_nonempty u) hps).trans
            (minAntiLex_singleton u)
        have hb : maxAntiLex p.1.support hpne = u :=
          (maxAntiLex_eq_of_eq hpne (Finset.singleton_nonempty u) hps).trans
            (maxAntiLex_singleton u)
        have hpv0 : p.1 v = 0 := Finsupp.notMem_support_iff.mp hv_mem
        dsimp only [φFun]
        rw [ha, hb, manhattanPath_self]
        have ht0 : (⟨p.1 v, mem_unitInterval_realization_coord K₁ p v⟩ : unitInterval) = 0 :=
          Subtype.ext hpv0
        rw [ht0, Path.source]
      · have hps : p.1.support = {v} := by
          ext z
          exact ⟨fun hz ↦ by
            have := hpsupp_sub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_left fun hzu ↦ hu_mem (hzu ▸ hz),
            fun hz ↦ (Finset.mem_singleton.mp hz) ▸ hv_mem⟩
        have ha : minAntiLex p.1.support hpne = v :=
          (minAntiLex_eq_of_eq hpne (Finset.singleton_nonempty v) hps).trans
            (minAntiLex_singleton v)
        have hb : maxAntiLex p.1.support hpne = v :=
          (maxAntiLex_eq_of_eq hpne (Finset.singleton_nonempty v) hps).trans
            (maxAntiLex_singleton v)
        have hpv1 : p.1 v = 1 := by
          have hsum := AbstractSimplicialComplex.Realization.sum_eq_one K₁ p
          rw [Finsupp.sum, hps, Finset.sum_singleton] at hsum
          exact hsum
        dsimp only [φFun]
        rw [ha, hb, manhattanPath_self]
        have ht1 : (⟨p.1 v, mem_unitInterval_realization_coord K₁ p v⟩ : unitInterval) = 1 :=
          Subtype.ext hpv1
        rw [ht1, Path.target]
      · exfalso
        obtain ⟨z, hz⟩ := hpne
        have := hpsupp_sub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hu_mem hz
        · exact hv_mem hz
  have hφ_cont : Continuous φFun := by
    rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
    intro σ
    set hσne : σ.1.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem σ.2
    set u := minAntiLex σ.1 hσne
    set v := maxAntiLex σ.1 hσne
    have hcoord : Continuous fun q : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        (⟨(K₁.faceInclusion σ q).1 v,
          mem_unitInterval_realization_coord K₁ (K₁.faceInclusion σ q) v⟩ : unitInterval) :=
      Continuous.subtype_mk
        (((continuous_apply v).comp K₁.continuous_realization_coe).comp
          (K₁.continuous_faceInclusion σ)) _
    exact ((manhattanPath u v).continuous.comp hcoord).congr fun q ↦ (hφ_face σ q).symm
  let φ : C(K₁.Realization, K₂.Realization) := ⟨φFun, hφ_cont⟩
  let ι₁ : C(K₁.Realization, K.Realization) :=
    ⟨AbstractSimplicialComplex.realizationMap (K.skeleton_le 1),
      AbstractSimplicialComplex.continuous_realizationMap _⟩
  let ι₂ : C(K₂.Realization, K.Realization) :=
    ⟨AbstractSimplicialComplex.realizationMap (intRipsComplex_mono (n := n) hr),
      AbstractSimplicialComplex.continuous_realizationMap _⟩
  -- Build the straight-line homotopy `H : ι₁.Homotopy (ι₂.comp φ)`.
  have hmem_H : ∀ (s : unitInterval) (p : K₁.Realization),
      AffineMap.lineMap (ι₁ p).1 (ι₂ (φ p)).1 (s : ℝ) ∈ (K.standardGeometricComplex).space := by
    intro s p
    have hpne : p.1.support.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem (K₁.support_mem p)
    let a := minAntiLex p.1.support hpne
    let b := maxAntiLex p.1.support hpne
    have hdist : intL1Dist a b ≤ r :=
      (mem_intRipsComplex_iff.mp (AbstractSimplicialComplex.mem_skeleton.mp (K₁.support_mem p)).1).2
        a (minAntiLex_mem _ hpne) b (maxAntiLex_mem _ hpne)
    let S := manhattanFinset a b
    have hSK : S ∈ K := manhattanFinset_mem_intRipsComplex hdist
    let x₁ : AbstractSimplicialComplex.StandardSimplex S :=
      mkStandardSimplex (ι₁ p).1 (AbstractSimplicialComplex.Realization.nonneg K (ι₁ p))
        (AbstractSimplicialComplex.Realization.sum_eq_one K (ι₁ p)) fun w hw ↦ by
        have hw' : w ∈ p.1.support := by
          simpa only [ι₁, ContinuousMap.coe_mk, AbstractSimplicialComplex.realizationMap_val]
            using hw
        rw [finset_eq_pair_minAntiLex_maxAntiLex hpne
          (AbstractSimplicialComplex.mem_skeleton.mp (K₁.support_mem p)).2,
          Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with rfl | rfl
        · exact left_mem_manhattanFinset a b
        · exact right_mem_manhattanFinset a b
    let x₂ : AbstractSimplicialComplex.StandardSimplex S :=
      mkStandardSimplex (ι₂ (φ p)).1 (AbstractSimplicialComplex.Realization.nonneg K (ι₂ (φ p)))
        (AbstractSimplicialComplex.Realization.sum_eq_one K (ι₂ (φ p))) (by
        have hsupp : (ι₂ (φ p)).1.support = (φ p).1.support := by
          simp only [ι₂, ContinuousMap.coe_mk, AbstractSimplicialComplex.realizationMap_val]
        rw [hsupp]
        exact support_manhattanPath_subset a b _)
    refine AbstractSimplicialComplex.mem_realization_iff.mpr ⟨S, hSK, ?_⟩
    simpa only [AbstractSimplicialComplex.StandardSimplex.coe_lineMap, x₁, x₂,
      mkStandardSimplex] using
      (AbstractSimplicialComplex.StandardSimplex.lineMap x₁ x₂ s).2
  let H : ι₁.Homotopy (ι₂.comp φ) :=
    { toFun := fun q ↦ ⟨AffineMap.lineMap (ι₁ q.2).1 (ι₂ (φ q.2)).1 (q.1 : ℝ), hmem_H q.1 q.2⟩
      continuous_toFun := by
        rw [AbstractSimplicialComplex.continuous_prod_iff_faceInclusion]
        intro σ
        set hσne : σ.1.Nonempty := K₁.isRelLowerSet_faces.prop_of_mem σ.2
        set u := minAntiLex σ.1 hσne
        set v := maxAntiLex σ.1 hσne
        have hdist : intL1Dist u v ≤ r :=
          (mem_intRipsComplex_iff.mp (AbstractSimplicialComplex.mem_skeleton.mp σ.2).1).2
            u (minAntiLex_mem _ hσne) v (maxAntiLex_mem _ hσne)
        let S : TauCeti.SetLike.Face K :=
          ⟨manhattanFinset u v, manhattanFinset_mem_intRipsComplex hdist⟩
        have hσ_sub_S : σ.1 ⊆ S.1 := fun w hw ↦ by
          rw [finset_eq_pair_minAntiLex_maxAntiLex hσne
            (AbstractSimplicialComplex.mem_skeleton.mp σ.2).2,
            Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact left_mem_manhattanFinset u v
          · exact right_mem_manhattanFinset u v
        let lift : unitInterval × AbstractSimplicialComplex.StandardSimplex σ.1 →
            AbstractSimplicialComplex.StandardSimplex S.1 := fun p ↦
          let y₁ : AbstractSimplicialComplex.StandardSimplex S.1 :=
            mkStandardSimplex (ι₁ (K₁.faceInclusion σ p.2)).1
              (AbstractSimplicialComplex.Realization.nonneg K _)
              (AbstractSimplicialComplex.Realization.sum_eq_one K _) (by
                simpa only [ι₁, ContinuousMap.coe_mk, AbstractSimplicialComplex.realizationMap_val,
                  AbstractSimplicialComplex.faceInclusion_val] using
                  (AbstractSimplicialComplex.StandardSimplex.support_subset p.2).trans hσ_sub_S)
          let y₂ : AbstractSimplicialComplex.StandardSimplex S.1 :=
            mkStandardSimplex (ι₂ (φ (K₁.faceInclusion σ p.2))).1
              (AbstractSimplicialComplex.Realization.nonneg K _)
              (AbstractSimplicialComplex.Realization.sum_eq_one K _) (by
                have hsupp : (ι₂ (φ (K₁.faceInclusion σ p.2))).1.support =
                    (φ (K₁.faceInclusion σ p.2)).1.support := by
                  simp only [ι₂, ContinuousMap.coe_mk,
                    AbstractSimplicialComplex.realizationMap_val]
                rw [hsupp]
                have hφ_eq := hφ_face σ p.2
                change (φFun (K₁.faceInclusion σ p.2)).1.support ⊆ S.1
                rw [hφ_eq]
                exact support_manhattanPath_subset u v _)
          AbstractSimplicialComplex.StandardSimplex.lineMap y₁ y₂ p.1
        have hlift_cont : Continuous lift := by
          rw [continuous_induced_rng]
          refine continuous_pi fun w ↦ ?_
          simp only [Function.comp_apply, lift,
            AbstractSimplicialComplex.StandardSimplex.coe_lineMap,
            AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            mkStandardSimplex]
          have hc1 : Continuous fun p : unitInterval ×
              AbstractSimplicialComplex.StandardSimplex σ.1 ↦
              (ι₁ (K₁.faceInclusion σ p.2)).1 w :=
            ((continuous_apply w).comp K.continuous_realization_coe).comp
              (ι₁.continuous.comp ((K₁.continuous_faceInclusion σ).comp continuous_snd))
          have hc2 : Continuous fun p : unitInterval ×
              AbstractSimplicialComplex.StandardSimplex σ.1 ↦
              (ι₂ (φ (K₁.faceInclusion σ p.2))).1 w :=
            ((continuous_apply w).comp K.continuous_realization_coe).comp
              (ι₂.continuous.comp (φ.continuous.comp
                ((K₁.continuous_faceInclusion σ).comp continuous_snd)))
          fun_prop
        exact ((K.continuous_faceInclusion S).comp hlift_cont).congr fun p ↦ Subtype.ext
          ((AbstractSimplicialComplex.faceInclusion_val K S (lift p)).trans
            (AbstractSimplicialComplex.StandardSimplex.coe_lineMap _ _ _))
      map_zero_left p := Subtype.ext (by simp)
      map_one_left p := Subtype.ext (by simp) }
  let x₀ : K₁.Realization := K₁.vertex 0
  have hsurj_ι₁ := surjective_homotopyGroupMap_skeleton_one n r
  have : SimplyConnectedSpace K₂.Realization := simplyConnectedSpace_intRipsComplex_two n
  have hsub_K₂ : Subsingleton (HomotopyGroup (Fin 1) K₂.Realization (φ x₀)) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.2 inferInstance
  have hsub_K : Subsingleton (HomotopyGroup (Fin 1) K.Realization (ι₁ x₀)) := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨u', rfl⟩ := hsurj_ι₁ u
    obtain ⟨v', rfl⟩ := hsurj_ι₁ v
    have hH := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin 1) H x₀
    have hEq : ∀ w : HomotopyGroup (Fin 1) K₁.Realization x₀,
        TauCeti.homotopyGroupEquivOfPath (H.evalAt x₀)
          (HomotopyGroup.map (N := Fin 1) ι₁ rfl w) =
          HomotopyGroup.map (N := Fin 1) (ι₂.comp φ) rfl w := fun w ↦
      (congrFun hH w).symm
    refine (TauCeti.homotopyGroupEquivOfPath (H.evalAt x₀)).injective ?_
    rw [hEq u', hEq v',
      ← HomotopyGroup.map_comp_apply (f := φ) (g := ι₂) rfl rfl,
      ← HomotopyGroup.map_comp_apply (f := φ) (g := ι₂) rfl rfl,
      Subsingleton.elim (HomotopyGroup.map (N := Fin 1) φ rfl u')
        (HomotopyGroup.map (N := Fin 1) φ rfl v')]
  have hsub_fg₀ : Subsingleton (FundamentalGroup K.Realization (ι₁ x₀)) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.1 hsub_K
  refine TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.mpr
    ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (ι₁ x₀) x
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toEquiv.subsingleton_congr.1 hsub_fg₀

/-- **Metric Vietoris–Rips form of Theorems 4.13 and 1.5**: for `r ≥ 2`, the metric Vietoris–Rips
complex `vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) r` is simply connected. -/
theorem simplyConnectedSpace_vietorisRipsComplexLE {n r : ℕ} (hr : 2 ≤ r) :
    SimplyConnectedSpace (AbstractSimplicialComplex.vietorisRipsComplexLE
      (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization := by
  have := simplyConnectedSpace_intRipsComplex (n := n) hr
  exact (intRipsRealizationHomeomorphVietorisRipsLE n r).symm.toHomotopyEquiv.simplyConnectedSpace

/-! ### 4. Directed Homology Exhaustion and Theorems 4.14 & 1.4 -/

private lemma free_of_retracted_filtration {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    (N : ℕ → Submodule R M) (hmono : ∀ {a b}, a ≤ b → N a ≤ N b)
    (htop : ⨆ j, N j = ⊤)
    (P : ℕ → M →ₗ[R] M) (hP_mem : ∀ j x, P j x ∈ N j)
    (hP_fix : ∀ j {x}, x ∈ N j → P j x = x)
    (hfinfree : ∀ j, ∃ (ι : Type) (_ : Finite ι), Nonempty (Module.Basis ι R (N j))) :
    Module.Free R M := by
  classical
  let K : ℕ → Submodule R M := fun j ↦ match j with
    | 0 => N 0
    | j + 1 => N (j + 1) ⊓ LinearMap.ker (P j)
  have hK_le : ∀ j, K j ≤ N j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact inf_le_left
  have hK_disj : ∀ j, Disjoint (K (j + 1)) (N j) := fun j ↦ by
    rw [Submodule.disjoint_def]
    intro x hxK hxN
    exact (hP_fix j hxN).symm.trans (LinearMap.mem_ker.mp hxK.2)
  have hK_sup_le : ∀ j, (⨆ i ≤ j, K i) = N j := fun j ↦ by
    induction j with
    | zero => simp [K]
    | succ j ih =>
      refine le_antisymm (iSup₂_le fun i hi ↦ (hK_le i).trans (hmono hi)) fun x hx ↦ ?_
      have h1 : P j x ∈ ⨆ i ≤ j + 1, K i := by
        have hPj : P j x ∈ ⨆ i ≤ j, K i := ih.symm ▸ hP_mem j x
        have hm : (⨆ i ≤ j, K i) ≤ ⨆ i ≤ j + 1, K i :=
          iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Nat.le_succ_of_le hi) le_rfl
        exact hm hPj
      have h2 : x - P j x ∈ K (j + 1) := by
        refine ⟨Submodule.sub_mem _ hx (hmono (Nat.le_succ j) (hP_mem j x)), ?_⟩
        change x - P j x ∈ LinearMap.ker (P j)
        rw [LinearMap.mem_ker, map_sub, hP_fix j (hP_mem j x), sub_self]
      have h2' : x - P j x ∈ ⨆ i ≤ j + 1, K i :=
        Submodule.mem_iSup_of_mem (j + 1) (Submodule.mem_iSup_of_mem le_rfl h2)
      have hsum : P j x + (x - P j x) = x := add_sub_cancel _ _
      rw [← hsum]
      exact Submodule.add_mem _ h1 h2'
  have hK_top : ⨆ j, K j = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun j ↦ ?_
    rw [← hK_sup_le j]
    exact iSup₂_le fun i _ ↦ le_iSup K i
  have hInt : DirectSum.IsInternal K := by
    refine ⟨?_, (LinearMap.range_eq_top (f := DirectSum.coeLinearMap K)).1
      ((Submodule.iSup_eq_range_dfinsupp_lsum K).symm.trans hK_top)⟩
    intro f g hfg
    have hsub : DirectSum.coeAddMonoidHom K (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    suffices h0 : ∀ d : ⨁ j : ℕ, K j, DirectSum.coeAddMonoidHom K d = 0 → d = 0 from
      sub_eq_zero.mp (h0 (f - g) hsub)
    intro d hd
    by_contra hd0
    have hemp : d.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      fun h ↦ hd0 (DFinsupp.support_eq_empty.mp h)
    let top := d.support.max' hemp
    have htop_mem : top ∈ d.support := Finset.max'_mem _ hemp
    have hsum0 : ∑ j ∈ d.support, (d j : M) = 0 := by
      rwa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hd
    have htop_zero : d top = 0 := by
      cases htop : top with
      | zero =>
        have hsupp : d.support = {0} := by
          ext j
          simp only [Finset.mem_singleton]
          exact ⟨fun hj ↦ Nat.eq_zero_of_le_zero (htop ▸ Finset.le_max' _ j hj),
            fun hj ↦ hj ▸ htop ▸ htop_mem⟩
        rw [hsupp, Finset.sum_singleton] at hsum0
        exact Subtype.ext hsum0
      | succ j =>
        have herase : (d (j + 1) : M) + ∑ i ∈ d.support.erase (j + 1), (d i : M) = 0 := by
          rw [← htop]
          exact (Finset.add_sum_erase d.support (fun i ↦ (d i : M)) htop_mem).trans hsum0
        have hmem_N : (d (j + 1) : M) ∈ N j := by
          have heq : (d (j + 1) : M) = - ∑ i ∈ d.support.erase (j + 1), (d i : M) :=
            eq_neg_of_add_eq_zero_left herase
          rw [heq]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
          have hi_lt : i < j + 1 := lt_of_le_of_ne
            (htop ▸ Finset.le_max' _ i (Finset.mem_of_mem_erase hi))
            (Finset.ne_of_mem_erase hi)
          exact hmono (Nat.le_of_lt_succ hi_lt) (hK_le i (d i).2)
        have h0 : (d (j + 1) : M) = 0 :=
          Submodule.disjoint_def.mp (hK_disj j) _ (d (j + 1)).2 hmem_N
        exact Subtype.ext h0
    exact (DFinsupp.mem_support_toFun d top).mp htop_mem htop_zero
  have hbasisK : ∀ j : ℕ, ∃ (ιj : Type) (_ : Module.Basis ιj R (K j)), True := fun j ↦ by
    obtain ⟨ι, hfin, ⟨bN⟩⟩ := hfinfree j
    let K' : Submodule R (N j) := (K j).comap (N j).subtype
    let hK'e : K' ≃ₗ[R] K j :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1, hK_le j y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨k, ⟨bK'⟩⟩ := Submodule.nonempty_basis_of_pid bN K'
    exact ⟨Fin k, bK'.map hK'e, trivial⟩
  choose ιK bK _ using hbasisK
  exact Module.Free.of_basis (hInt.collectedBasis bK)

private lemma exists_basis_range_of_injective {R A B ι : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Injective f) (e : A ≃ₗ[R] (ι →₀ R)) :
    Nonempty (Module.Basis ι R (LinearMap.range f)) :=
  ⟨Module.Basis.ofRepr ((LinearEquiv.ofInjective f hf).symm.trans e)⟩

private lemma card_le_finrank_of_injective_equiv {R A B ι : Type*} [Ring R] [StrongRankCondition R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Finite R B] [Fintype ι]
    (f : A →ₗ[R] B) (hf : Function.Injective f) (e : A ≃ₗ[R] (ι →₀ R)) :
    Fintype.card ι ≤ Module.finrank R B := by
  have hinj : Function.Injective (f.comp e.symm.toLinearMap) := hf.comp e.symm.injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_finsupp_self] at hle

private noncomputable def symBoxFunctor (n : ℕ) : ℕ ⥤ TopCat.{0} where
  obj M := TopCat.of ((intRipsComplex n 2).restrict (symBoxSet n M)).Realization
  map {M₁ M₂} f := TopCat.ofHom
    (restrictSubsetSimplicialMap (n := n) (r := 2) (symBoxSet_mono (leOfHom f))).realizationMap
  map_id M := by
    apply TopCat.ext; intro x
    change ((restrictSubsetSimplicialMap (n := n) (r := 2)
      (symBoxSet_mono le_rfl)).realizationMap x) = x
    have hid : restrictSubsetSimplicialMap (n := n) (r := 2) (symBoxSet_mono (M₁ := M) le_rfl) =
        PreAbstractSimplicialComplex.SimplicialMap.id _ :=
      DFunLike.ext _ _ fun _ ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]; rfl
    rw [hid, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]; rfl
  map_comp {M₁ M₂ M₃} f g := by
    apply TopCat.ext; intro x
    change ((restrictSubsetSimplicialMap (n := n) (r := 2)
      (symBoxSet_mono (leOfHom (f ≫ g)))).realizationMap x) = _
    have hcomp : restrictSubsetSimplicialMap (n := n) (r := 2)
        (symBoxSet_mono (leOfHom (f ≫ g))) =
      (restrictSubsetSimplicialMap (n := n) (r := 2) (symBoxSet_mono (leOfHom g))).comp
        (restrictSubsetSimplicialMap (n := n) (r := 2) (symBoxSet_mono (leOfHom f))) :=
      DFunLike.ext _ _ fun _ ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]; rfl
    rw [hcomp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]; rfl

private noncomputable def symBoxCocone (n : ℕ) : Cocone (symBoxFunctor n) where
  pt := TopCat.of (intRipsComplex n 2).Realization
  ι :=
    { app := fun M ↦ TopCat.ofHom
        (intRipsRestrictInclusion (n := n) (r := 2) (symBoxSet n M)).realizationMap
      naturality := fun M₁ M₂ f ↦ by
        apply TopCat.ext; intro x
        exact congrFun (congrArg DFunLike.coe
          (intRipsRestrictInclusion_comp_subset (n := n) (r := 2) (symBoxSet_mono (leOfHom f)))) x }

private noncomputable def isColimitSingularHomologySymBox (n k : ℕ) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).mapCocone
      (symBoxCocone n)) := by
  refine TauCeti.isColimitMapCoconeSingularHomology (ModuleCat.of ℤ ℤ) k (symBoxCocone n)
    (fun M ↦ (isClosedEmbedding_intRipsRestrictInclusion n 2 (symBoxSet n M)).isEmbedding)
    fun K hK ↦ ?_
  obtain ⟨V, hV⟩ := AbstractSimplicialComplex.exists_finset_support_subset_of_isCompact hK
  refine ⟨V.sup intLInfNorm, fun x hx ↦ ?_⟩
  let x' : (intRipsComplex n 2).Realization := x
  exact (mem_range_intRipsRestrictInclusion n 2 (symBoxSet n (V.sup intLInfNorm)) x').mpr
    ((Finset.coe_subset.mpr (hV x hx)).trans (subset_symBoxSet_sup V))

private def symBoxIccCastSimplicialMap (n M : ℕ) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((intRipsComplex n 2).restrict
        (Set.Icc (fun _ : Fin n ↦ -(M : ℤ))
          (fun _ : Fin n ↦ (M : ℤ)))).toPreAbstractSimplicialComplex
      ((intRipsComplex n 2).restrict (symBoxSet n M)).toPreAbstractSimplicialComplex where
  toFun u := ⟨u.1, (symBoxSet_eq_Icc n M).symm ▸ u.2⟩
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_restrict_intRipsComplex_iff] at hσ ⊢
    refine ⟨hσ.1.image _, fun u hu v hv ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact hσ.2 x hx y hy

private noncomputable def symBoxClampRetract (n M : ℕ) :
    (symBoxCocone n).pt ⟶ (symBoxFunctor n).obj M := by
  have hab : (fun _ : Fin n ↦ -(M : ℤ)) ≤ (fun _ : Fin n ↦ (M : ℤ)) :=
    fun _ ↦ neg_le_self (Nat.cast_nonneg M)
  exact TopCat.ofHom
    ((symBoxIccCastSimplicialMap n M).comp (intRipsClampSimplicialMap (r := 2) hab)).realizationMap

private lemma symBoxCocone_comp_clampRetract (n M : ℕ) :
    (symBoxCocone n).ι.app M ≫ symBoxClampRetract n M = 𝟙 ((symBoxFunctor n).obj M) := by
  have hab : (fun _ : Fin n ↦ -(M : ℤ)) ≤ (fun _ : Fin n ↦ (M : ℤ)) :=
    fun _ ↦ neg_le_self (Nat.cast_nonneg M)
  have hcomp :
      ((symBoxIccCastSimplicialMap n M).comp (intRipsClampSimplicialMap (r := 2) hab)).comp
        (intRipsRestrictInclusion (n := n) (r := 2) (symBoxSet n M)) =
      PreAbstractSimplicialComplex.SimplicialMap.id _ := by
    refine DFunLike.ext _ _ fun u ↦ Subtype.ext ?_
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply,
      intRipsRestrictInclusion_apply, intRipsClampSimplicialMap_apply]
    exact clampIcc_eq_self_of_mem_Icc ((symBoxSet_eq_Icc n M) ▸ u.2)
  apply TopCat.ext
  intro (x : ((intRipsComplex n 2).restrict (symBoxSet n M)).Realization)
  change (((symBoxIccCastSimplicialMap n M).comp
      (intRipsClampSimplicialMap (r := 2) hab)).realizationMap
    ((intRipsRestrictInclusion (n := n) (r := 2) (symBoxSet n M)).realizationMap x)) = x
  rw [← ContinuousMap.comp_apply, ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    hcomp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]; rfl

/-- All singular homology groups `H_k((intRipsComplex n 2).Realization; ℤ)` vanish for
`k ≥ 2`, `k ≠ 3`. -/
theorem isZero_singularHomology_intRipsComplex_two {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≠ 3) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (intRipsComplex n 2).Realization)) := by
  let Hk := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)
  have hc := isColimitSingularHomologySymBox n k
  have hzero : ∀ M : ℕ, IsZero (Hk.obj ((symBoxFunctor n).obj M)) := fun M ↦ by
    have he : Hk.obj ((symBoxFunctor n).obj M) ≅
        Hk.obj (TopCat.of (boxRipsComplex n (2 * M) 2).Realization) :=
      Hk.mapIso (TopCat.isoOfHomeo (symBoxHomeomorphBox n M 2))
    exact (isZero_singularHomology_boxRipsComplex_two n (2 * M) k hk hk3).of_iso he
  rw [IsZero.iff_id_eq_zero]
  exact hc.hom_ext fun M ↦ (hzero M).eq_of_src _ _

private lemma free_countable_not_finite_singularHomology_three {n : ℕ} (hn : 3 ≤ n) :
    let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (intRipsComplex n 2).Realization)
    Module.Free ℤ H ∧ Countable H ∧ ¬ Module.Finite ℤ H := by
  classical
  let H₃ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)
  let H := H₃.obj (symBoxCocone n).pt
  have hc := isColimitSingularHomologySymBox n 3
  let ι : ∀ M : ℕ, H₃.obj ((symBoxFunctor n).obj M) ⟶ H := fun M ↦
    H₃.map ((symBoxCocone n).ι.app M)
  let r : ∀ M : ℕ, H ⟶ H₃.obj ((symBoxFunctor n).obj M) := fun M ↦
    H₃.map (symBoxClampRetract n M)
  have hcomp : ∀ M : ℕ, ι M ≫ r M = 𝟙 _ := fun M ↦ by
    change H₃.map ((symBoxCocone n).ι.app M) ≫ H₃.map (symBoxClampRetract n M) = _
    rw [← H₃.map_comp, symBoxCocone_comp_clampRetract, H₃.map_id]
  have hinj : ∀ M : ℕ, Function.Injective (ι M).hom := fun M ↦
    Function.LeftInverse.injective (g := (r M).hom) fun y ↦
      congrArg (fun f : H₃.obj ((symBoxFunctor n).obj M) ⟶ _ ↦ f.hom y) (hcomp M)
  let N : ℕ → Submodule ℤ H := fun M ↦ LinearMap.range (ι M).hom
  have hN_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → N M₁ ≤ N M₂ := fun {M₁ M₂} hle x hx ↦ by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(H₃.map ((symBoxFunctor n).map (homOfLE hle))).hom y, ?_⟩
    have hw : (symBoxFunctor n).map (homOfLE hle) ≫ (symBoxCocone n).ι.app M₂ =
        (symBoxCocone n).ι.app M₁ := (symBoxCocone n).w (homOfLE hle)
    have hHw : H₃.map ((symBoxFunctor n).map (homOfLE hle)) ≫ ι M₂ = ι M₁ := by
      change H₃.map ((symBoxFunctor n).map (homOfLE hle)) ≫ H₃.map ((symBoxCocone n).ι.app M₂) =
        H₃.map ((symBoxCocone n).ι.app M₁)
      rw [← H₃.map_comp, hw]
    exact congrArg (fun f : H₃.obj ((symBoxFunctor n).obj M₁) ⟶ H ↦ f.hom y) hHw
  let P : ℕ → H →ₗ[ℤ] H := fun M ↦ (ι M).hom.comp (r M).hom
  have hP_mem : ∀ (M : ℕ) (x : H), P M x ∈ N M := fun M x ↦ ⟨(r M).hom x, rfl⟩
  have hP_fix : ∀ (M : ℕ) {x : H}, x ∈ N M → P M x = x := fun M x hx ↦ by
    obtain ⟨y, rfl⟩ := hx
    dsimp only [P, LinearMap.comp_apply]
    exact congrArg (ι M).hom
      (congrArg (fun f : H₃.obj ((symBoxFunctor n).obj M) ⟶ _ ↦ f.hom y) (hcomp M))
  have hN_top : ⨆ M : ℕ, N M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨M, y, hy⟩ := Concrete.isColimit_exists_rep _ hc x
    exact Submodule.mem_iSup_of_mem M ⟨y, hy⟩
  have hfinCrit : ∀ j : ℕ,
      Finite ((boxRipsComplex n (2 * j) 2).CriticalFace (boxMorseMatching n (2 * j))) := fun j ↦ by
    have : Finite (boxRipsComplex n (2 * j) 2).faces :=
      (finite_faces_boxRipsComplex n (2 * j) 2).to_subtype
    exact Finite.of_injective
      (fun γ : (boxRipsComplex n (2 * j) 2).CriticalFace (boxMorseMatching n (2 * j)) ↦
        (⟨γ.1, γ.2.1⟩ : (boxRipsComplex n (2 * j) 2).faces))
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : (boxRipsComplex n (2 * j) 2).faces ↦ p.1) h)
  have hBox_equiv : ∀ M : ℕ, Nonempty (H₃.obj ((symBoxFunctor n).obj M) ≃ₗ[ℤ]
      ((boxRipsComplex n (2 * M) 2).CriticalFace (boxMorseMatching n (2 * M)) →₀ ℤ)) := fun M ↦ by
    obtain ⟨eBox⟩ := nonempty_singularHomology_boxRipsComplex_two_linearEquiv n (2 * M)
    let eHomeo : H₃.obj ((symBoxFunctor n).obj M) ≃ₗ[ℤ]
        H₃.obj (TopCat.of (boxRipsComplex n (2 * M) 2).Realization) :=
      (H₃.mapIso (TopCat.isoOfHomeo (symBoxHomeomorphBox n M 2))).toLinearEquiv
    exact ⟨eHomeo.trans eBox⟩
  -- Part (1): `Module.Free ℤ H`.
  have hfree : Module.Free ℤ H :=
    free_of_retracted_filtration N (fun h ↦ hN_mono h) hN_top P hP_mem hP_fix fun j ↦ by
      obtain ⟨eM⟩ := hBox_equiv j
      exact ⟨_, hfinCrit j, exists_basis_range_of_injective (ι j).hom (hinj j) eM⟩
  -- Part (2): `Countable H`.
  have hcount : Countable H := by
    have hcountM : ∀ M : ℕ, Countable (H₃.obj ((symBoxFunctor n).obj M)) := fun M ↦ by
      obtain ⟨eM⟩ := hBox_equiv M
      have := hfinCrit M
      let : Fintype ((boxRipsComplex n (2 * M) 2).CriticalFace (boxMorseMatching n (2 * M))) :=
        Fintype.ofFinite _
      exact (Equiv.countable_iff (eM.toEquiv.trans Finsupp.equivFunOnFinite)).mpr inferInstance
    have hunion : (Set.univ : Set H) = ⋃ M : ℕ, Set.range (ι M).hom := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
      obtain ⟨M, y, hy⟩ := Concrete.isColimit_exists_rep _ hc x
      exact ⟨M, y, hy⟩
    have hc_univ : (Set.univ : Set H).Countable := by
      rw [hunion]
      exact Set.countable_iUnion fun M ↦ by
        have := hcountM M
        exact Set.countable_range (ι M).hom
    exact Set.countable_univ_iff.mp hc_univ
  -- Part (3): `¬ Module.Finite ℤ H`.
  have hnotfin : ¬ Module.Finite ℤ H := by
    intro hfin
    let M : ℕ := Module.finrank ℤ H + 2
    have hm3 : 3 ≤ 2 * M := by omega
    obtain ⟨eM⟩ := hBox_equiv M
    have := hfinCrit M
    let : Fintype ((boxRipsComplex n (2 * M) 2).CriticalFace (boxMorseMatching n (2 * M))) :=
      Fintype.ofFinite _
    have hle_rank := card_le_finrank_of_injective_equiv (ι M).hom (hinj M) eM
    rw [← Nat.card_eq_fintype_card] at hle_rank
    have hge := card_criticalFace_boxMorseMatching_ge hn hm3
    have hpow : 2 * M - 2 ≤ (2 * M - 2) ^ 3 := Nat.le_self_pow (by decide) _
    omega
  exact ⟨hfree, hcount, hnotfin⟩

/-- For `3 ≤ n`, `(intRipsComplex n 2).Realization` is homotopy equivalent to the wedge sum of
countably infinitely many 3-spheres. -/
theorem homotopyEquiv_intRipsComplex_two_sphereWedge_nat {n : ℕ} (hn : 3 ≤ n) :
    Nonempty ((intRipsComplex n 2).Realization ≃ₕ TopCat.sphereWedge.{0} (fun _ : ℕ ↦ 3)) := by
  have : SimplyConnectedSpace (intRipsComplex n 2).Realization :=
    simplyConnectedSpace_intRipsComplex_two n
  have : TauCeti.CWType (intRipsComplex n 2).Realization := (intRipsComplex n 2).cwType_realization
  obtain ⟨hfree, hcount, hnotfin⟩ := free_countable_not_finite_singularHomology_three hn
  exact TopCat.nonempty_homotopyEquiv_sphereWedge_nat_of_countable_not_finite
    (X := (intRipsComplex n 2).Realization) (d := 3) (by decide)
    (fun k hk hk3 ↦ isZero_singularHomology_intRipsComplex_two k hk hk3) hnotfin

/-- For `3 ≤ n`, the metric Vietoris–Rips complex
`vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) 2` is homotopy equivalent to the wedge sum of
countably infinitely many 3-spheres. -/
theorem homotopyEquiv_vietorisRipsComplexLE_two_sphereWedge_nat {n : ℕ} (hn : 3 ≤ n) :
    Nonempty ((AbstractSimplicialComplex.vietorisRipsComplexLE
      (PiLp 1 (fun _ : Fin n ↦ ℤ)) 2 (by norm_num)).Realization ≃ₕ
        TopCat.sphereWedge.{0} (fun _ : ℕ ↦ 3)) := by
  obtain ⟨e⟩ := homotopyEquiv_intRipsComplex_two_sphereWedge_nat hn
  exact ⟨(intRipsRealizationHomeomorphVietorisRipsLE n 2).symm.toHomotopyEquiv.trans e⟩

/-! ### 5. Section 5 Questions 5.2, 5.3, and Conjecture 5.4 -/

/-- Whether, for `n ≥ 4`, `(intRipsComplex n 3).Realization` is homotopy equivalent to a wedge sum
of countably infinitely many `4`-spheres and `7`-spheres. -/
def ScaleThreeWedgeQuestion (n : ℕ) : Prop :=
  4 ≤ n → Nonempty ((intRipsComplex n 3).Realization ≃ₕ
    TopCat.sphereWedge.{0} (fun k : ℕ ↦ if k % 2 = 0 then 4 else 7))

/-- Definitional unfolding of `ScaleThreeWedgeQuestion`. -/
lemma scaleThreeWedgeQuestion_def (n : ℕ) :
    ScaleThreeWedgeQuestion n = (4 ≤ n → Nonempty ((intRipsComplex n 3).Realization ≃ₕ
      TopCat.sphereWedge.{0} (fun k : ℕ ↦ if k % 2 = 0 then 4 else 7))) := by rfl

/-- Characterization of `ScaleThreeWedgeQuestion`. -/
@[simp] theorem scaleThreeWedgeQuestion_iff (n : ℕ) :
    ScaleThreeWedgeQuestion n ↔ (4 ≤ n → Nonempty ((intRipsComplex n 3).Realization ≃ₕ
      TopCat.sphereWedge.{0} (fun k : ℕ ↦ if k % 2 = 0 then 4 else 7))) := Iff.rfl

/-- Whether, for `2 < r < n`, `(intRipsComplex n r).Realization` is homotopy equivalent to a wedge
sum of spheres. -/
def IntermediateScaleSphereWedgeQuestion (n r : ℕ) : Prop :=
  2 < r → r < n → ∃ (J : Type) (dim : J → ℕ),
    Nonempty ((intRipsComplex n r).Realization ≃ₕ TopCat.sphereWedge.{0} dim)

/-- Definitional unfolding of `IntermediateScaleSphereWedgeQuestion`. -/
lemma intermediateScaleSphereWedgeQuestion_def (n r : ℕ) :
    IntermediateScaleSphereWedgeQuestion n r =
      (2 < r → r < n → ∃ (J : Type) (dim : J → ℕ),
        Nonempty ((intRipsComplex n r).Realization ≃ₕ TopCat.sphereWedge.{0} dim)) := by rfl

/-- Characterization of `IntermediateScaleSphereWedgeQuestion`. -/
@[simp] theorem intermediateScaleSphereWedgeQuestion_iff (n r : ℕ) :
    IntermediateScaleSphereWedgeQuestion n r ↔
      (2 < r → r < n → ∃ (J : Type) (dim : J → ℕ),
        Nonempty ((intRipsComplex n r).Realization ≃ₕ TopCat.sphereWedge.{0} dim)) := Iff.rfl

/-- For all `n r i : ℕ`, the reduced integral singular homology of
`(intRipsComplex n r).Realization` is nonzero if and only if that of
`(cubeRipsComplex n r).Realization` is nonzero. -/
def LatticeCubeHomologyConjecture : Prop :=
  ∀ n r i : ℕ,
    ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
        (TopCat.of (intRipsComplex n r).Realization)) ↔
      ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
        (TopCat.of (cubeRipsComplex n r).Realization))

/-- Definitional unfolding of `LatticeCubeHomologyConjecture`. -/
lemma latticeCubeHomologyConjecture_def :
    LatticeCubeHomologyConjecture =
      (∀ n r i : ℕ,
        ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
            (TopCat.of (intRipsComplex n r).Realization)) ↔
          ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
            (TopCat.of (cubeRipsComplex n r).Realization))) := by rfl

/-- Characterization of `LatticeCubeHomologyConjecture`. -/
@[simp] theorem latticeCubeHomologyConjecture_iff :
    LatticeCubeHomologyConjecture ↔
      (∀ n r i : ℕ,
        ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
            (TopCat.of (intRipsComplex n r).Realization)) ↔
          ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
            (TopCat.of (cubeRipsComplex n r).Realization))) := Iff.rfl

/-- For `n ≤ r`, the hypercube Vietoris–Rips complex $\mathcal{VR}(\{0, 1\}^n; r)$ is a full
simplex (hence a cone over the origin) and therefore contractible. -/
theorem contractibleSpace_cubeRipsComplex_of_le {n r : ℕ} (hnr : n ≤ r) :
    ContractibleSpace (cubeRipsComplex n r).Realization := by
  let apex : cubeSet n := ⟨0, zero_mem_gridBoxSet n 1⟩
  refine AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := apex)
    ⟨(cubeRipsComplex n r).singleton_mem apex, fun σ _ ↦ ?_⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    cubeRipsComplex_def, mem_boxRipsComplex_iff]
  refine ⟨Finset.insert_nonempty apex σ, fun x _ y _ ↦ ?_⟩
  have hdist : intL1Dist x.1 y.1 ≤ n := by
    rw [intL1Dist_def, intL1Norm_def]
    calc ∑ i : Fin n, (x.1 i - y.1 i).natAbs
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by
          have hx := mem_gridBoxSet_iff.mp x.2 i
          have hy := mem_gridBoxSet_iff.mp y.2 i
          omega
      _ = n := by simp
  exact hdist.trans hnr

/-- `LatticeCubeHomologyConjecture` implies Zaremsky's contractibility conjecture
(`SimpleGraph.ZaremskyRipsContractibilityConjecture`). -/
theorem zaremskyRipsContractibilityConjecture_of_latticeCubeHomologyConjecture
    (h : LatticeCubeHomologyConjecture) : SimpleGraph.ZaremskyRipsContractibilityConjecture := by
  rw [SimpleGraph.zaremskyRipsContractibilityConjecture_iff]
  intro n
  by_cases hn0 : n = 0
  · subst hn0; exact zaremskyRipsContractibilityConjectureAt_zero
  · by_cases hn1 : n = 1
    · subst hn1; exact zaremskyRipsContractibilityConjectureAt_one
    · rw [zaremskyRipsContractibilityConjectureAt_iff_intRipsComplex]
      intro r hnr
      have hr2 : 2 ≤ r := by omega
      have : SimplyConnectedSpace (intRipsComplex n r).Realization :=
        simplyConnectedSpace_intRipsComplex hr2
      have : TauCeti.CWType (intRipsComplex n r).Realization :=
        (intRipsComplex n r).cwType_realization
      have : ContractibleSpace (cubeRipsComplex n r).Realization :=
        contractibleSpace_cubeRipsComplex_of_le hnr
      have hvanish : ∀ k : ℕ, 1 ≤ k →
          IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of (intRipsComplex n r).Realization)) := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hcube : IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ)
            (m + 1)).obj (TopCat.of (cubeRipsComplex n r).Realization)) :=
          TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace
            (ModuleCat.of ℤ ℤ) _ (m + 1)
        have hred : IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ)
            (m + 1)).obj (TopCat.of (intRipsComplex n r).Realization)) := by
          by_contra hne
          exact ((latticeCubeHomologyConjecture_iff.mp h n r (m + 1)).mp hne) hcube
        exact hred.of_iso
          (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app
            (TopCat.of (intRipsComplex n r).Realization)).symm)
      let H₂ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (intRipsComplex n r).Realization)
      have hzero2 : IsZero H₂ := hvanish 2 (by decide)
      have hid0 : (𝟙 H₂ : H₂ ⟶ H₂) = 0 := hzero2.eq_of_src _ _
      have hsub2 : Subsingleton H₂ := by
        refine ⟨fun a b ↦ ?_⟩
        have ha : a = 0 := by simpa using congrArg (fun f : H₂ ⟶ H₂ ↦ f.hom a) hid0
        have hb : b = 0 := by simpa using congrArg (fun f : H₂ ⟶ H₂ ↦ f.hom b) hid0
        exact ha.trans hb.symm
      let eEmpty : H₂ ≃ₗ[ℤ] (Empty →₀ ℤ) :=
        { toFun := fun _ ↦ 0
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      obtain ⟨e⟩ := TopCat.nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv
        (X := (intRipsComplex n r).Realization) (d := 2) (by decide) (J := Empty)
        (fun k hk _ ↦ hvanish k (by omega)) eEmpty
      have : ContractibleSpace (TopCat.sphereWedge.{0} (fun _ : Empty ↦ 2)) :=
        TopCat.contractibleSpace_sphereWedge_of_isEmpty _
      exact e.contractibleSpace

end Papers.arxiv_2511_04238
