module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.Ultrahomogeneous

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Clopen Partitions, Back-and-Forth Homeomorphisms, and Subdivision Refinements

This module provides the clopen partition infrastructure used in Section 3
(`\label{sec:good-ultra}`) of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Cylinder partitions**: `cylinderPartition n` and `exists_cylinderPartition_refines_clopen`.
2. **Back-and-forth homeomorphisms**: `exists_homeomorph_of_partitionIsoChain` and
   `mapHomeomorph_eq_of_partitionIsoChain`, constructing a homeomorphism of `2^ℕ` from a
   compatible refining sequence of clopen partition isomorphisms.
3. **Fraïssé chain lifting and subdivision**: `exists_next_fraisse_clopenPartition` and
   `refineClopenPartitionBySubdivision`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Topology Set
open scoped ENNReal NNReal Topology

section ClopenPartitionHelpers

/-- The standard partition of `2^ℕ` into the `2^n` basic cylinders of length `n`. -/
noncomputable def cylinderPartition (n : ℕ) : ClopenPartition := by
  classical
  exact
    { cells := Finset.univ.image fun w : Fin n → Bool ↦
        (⟨PiNat.wordCylinder (List.ofFn w), PiNat.isClopen_wordCylinder _⟩ :
          TopologicalSpace.Clopens CantorSpace)
      nonempty_cells := fun _ hc ↦ by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hc; exact PiNat.wordCylinder_nonempty _
      pairwiseDisjoint := fun _ hc₁ _ hc₂ hne ↦ by
        obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hc₂
        dsimp only [onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne
        have hw : w₁ = w₂ := funext fun i ↦ by
          simp only [TopologicalSpace.Clopens.coe_mk, PiNat.wordCylinder_eq_iInter, mem_iInter,
            List.length_ofFn, List.getElem_ofFn] at hx₁ hx₂
          rw [← hx₁ i i.2, ← hx₂ i i.2]
        rw [hw]
      iUnion_eq_univ := by
        ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
        refine ⟨⟨PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i),
          PiNat.isClopen_wordCylinder _⟩,
          Finset.mem_image.mpr ⟨fun i : Fin n ↦ x i, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff]
        intro i _; simp only [List.getElem_ofFn] }

lemma mem_cylinderPartition_cells_iff (n : ℕ) (c : TopologicalSpace.Clopens CantorSpace) :
    c ∈ (cylinderPartition n).cells ↔
      ∃ w : Fin n → Bool,
        (⟨PiNat.wordCylinder (List.ofFn w), PiNat.isClopen_wordCylinder _⟩ :
          TopologicalSpace.Clopens CantorSpace) = c := by
  classical
  exact Finset.mem_image.trans
    ⟨fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_univ w, hw⟩⟩

/-- The canonical cylinder partition of length `n` refines the cylinder partition of length `m`
whenever `m ≤ n`, by restricting prefix words to their first `m` coordinates. -/
noncomputable def cylinderPartition_refines_of_le {m n : ℕ} (hmn : m ≤ n) :
    (cylinderPartition n).Refines (cylinderPartition m) where
  toFun c :=
    let w : Fin n → Bool := ((mem_cylinderPartition_cells_iff n c.1).mp c.2).choose
    let w' : Fin m → Bool := fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
    ⟨⟨PiNat.wordCylinder (List.ofFn w'), PiNat.isClopen_wordCylinder _⟩,
      (mem_cylinderPartition_cells_iff m _).mpr ⟨w', rfl⟩⟩
  subset c := by
    let w : Fin n → Bool := ((mem_cylinderPartition_cells_iff n c.1).mp c.2).choose
    have hcw := ((mem_cylinderPartition_cells_iff n c.1).mp c.2).choose_spec
    intro x hx; rw [← hcw] at hx
    simp only [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff,
      List.length_ofFn, List.getElem_ofFn] at hx ⊢
    intro i hi; exact hx i (Nat.lt_of_lt_of_le hi hmn)

private lemma exists_wordCylinder_mem_subset {U : Set CantorSpace} (hUo : IsOpen U)
    {x : CantorSpace} (hx : x ∈ U) :
    ∃ w : List Bool, x ∈ PiNat.wordCylinder w ∧ PiNat.wordCylinder w ⊆ U := by
  have hnhds : U ∈ 𝓝 x := hUo.mem_nhds hx
  rw [nhds_pi] at hnhds
  obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
  let n : ℕ := hI.toFinset.sup id + 1
  refine ⟨List.ofFn fun i : Fin n ↦ x i, ?_, fun z hz ↦ ht_sub fun i hi ↦ ?_⟩
  · rw [PiNat.mem_wordCylinder_iff]; intro i _; simp only [List.getElem_ofFn]
  · rw [PiNat.mem_wordCylinder_iff] at hz
    have hin : i < (List.ofFn fun j : Fin n ↦ x j).length := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
    rw [hz i hin]; simp only [List.getElem_ofFn]; exact mem_of_mem_nhds (ht_mem i)

/-- Every clopen set `U` in `2^ℕ` is a union of cells of `cylinderPartition n` for sufficiently
large `n`. -/
lemma exists_cylinderPartition_refines_clopen (U : TopologicalSpace.Clopens CantorSpace) :
    ∃ n : ℕ, ∀ c : (cylinderPartition n).cells,
      (c.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
        Disjoint (c.1 : Set CantorSpace) (U : Set CantorSpace) := by
  classical
  let W := { w : List Bool // PiNat.wordCylinder w ⊆ (U : Set CantorSpace) }
  have hcov : (U : Set CantorSpace) ⊆ ⋃ w : W, PiNat.wordCylinder w.1 := fun x hxU ↦ by
    obtain ⟨w, hxw, hwU⟩ := exists_wordCylinder_mem_subset U.isClopen.isOpen hxU
    exact mem_iUnion.mpr ⟨⟨w, hwU⟩, hxw⟩
  obtain ⟨S, hS_cov⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun w : W ↦ PiNat.wordCylinder w.1) (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
  let N : ℕ := S.sup (fun w : W ↦ w.1.length)
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨w, hcw⟩ := (mem_cylinderPartition_cells_iff N c.1).mp c.2
  by_cases hmeet : ((c.1 : Set CantorSpace) ∩ (U : Set CantorSpace)).Nonempty
  · left; obtain ⟨x, hxc, hxU⟩ := hmeet
    obtain ⟨w₀, hw₀S, hxw₀⟩ := mem_iUnion₂.mp (hS_cov hxU)
    have hw₀_len : w₀.1.length ≤ N := Finset.le_sup (f := fun w : W ↦ w.1.length) hw₀S
    refine Set.Subset.trans (fun z hzc ↦ ?_) w₀.2
    rw [← hcw] at hzc hxc
    simp only [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff,
      List.length_ofFn, List.getElem_ofFn] at hzc hxc hxw₀ ⊢
    intro i hi; have hiN : i < N := lt_of_lt_of_le hi hw₀_len
    rw [hzc i hiN, ← hxc i hiN]; exact hxw₀ i hi
  · right; rwa [Set.not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hmeet

lemma eq_on_lt_of_refines_cylinderPartition {n : ℕ} {P : ClopenPartition}
    (cP : P.Refines (cylinderPartition n)) (p : P.cells) {x y : CantorSpace}
    (hx : x ∈ (p.1 : Set CantorSpace)) (hy : y ∈ (p.1 : Set CantorSpace))
    {i : ℕ} (hi : i < n) : x i = y i := by
  have hx' := cP.subset p hx; have hy' := cP.subset p hy
  obtain ⟨w, hcw⟩ := (mem_cylinderPartition_cells_iff n (cP.toFun p).1).mp (cP.toFun p).2
  rw [← hcw] at hx' hy'
  simp only [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff,
    List.length_ofFn, List.getElem_ofFn] at hx' hy'
  rw [hx' i hi, hy' i hi]

lemma measure_biUnion_cells_real (μ : ProbabilityMeasure CantorSpace)
    {Q : ClopenPartition} (S : Finset Q.cells) :
    ((μ (⋃ q ∈ S, (q.1 : Set CantorSpace)) : ℝ≥0) : ℝ) =
      ∑ q ∈ S, ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hdisj : (S : Set Q.cells).PairwiseDisjoint (fun q ↦ (q.1 : Set CantorSpace)) :=
    fun q₁ _ q₂ _ hne ↦ Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hm := measure_biUnion_finset (μ := (μ : Measure CantorSpace)) hdisj
    (fun q _ ↦ q.1.isClopen.isClosed.measurableSet)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hm
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hm
  have hm' : (μ (⋃ q ∈ S, (q.1 : Set CantorSpace)) : ℝ≥0∞) =
      ↑(∑ q ∈ S, μ (q.1 : Set CantorSpace)) := by push_cast; exact hm
  rw [ENNReal.coe_inj] at hm'
  have hr := congrArg NNReal.toReal hm'
  push_cast at hr; exact hr

lemma finset_sup_coe_eq_iUnion {α : Type*} (S : Finset α)
    (f : α → TopologicalSpace.Clopens CantorSpace) :
    ((S.sup f : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) =
      ⋃ a ∈ S, (f a : Set CantorSpace) := by
  ext x; simp only [TopologicalSpace.Clopens.coe_finset_sup, mem_iUnion, exists_prop]

lemma sum_fiber_equiv {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : α ≃ β) (f : β → γ) (c : γ) (w : β → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a : α ↦ f (e a) = c), w (e a)) =
      ∑ b ∈ Finset.univ.filter (fun b : β ↦ f b = c), w b :=
  Finset.sum_bij (fun a _ ↦ e a)
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)
    (fun _ _ ↦ rfl)

private lemma ClopenPartition.subdivide {Q : ClopenPartition}
    {ι : Q.cells → Type*} [∀ q, Finite (ι q)]
    (part : ∀ q, ι q → TopologicalSpace.Clopens CantorSpace)
    (hne : ∀ q x, (part q x : Set CantorSpace).Nonempty)
    (hdisj : ∀ q, Pairwise (Disjoint on fun x ↦ (part q x : Set CantorSpace)))
    (hunion : ∀ q, (⋃ x, (part q x : Set CantorSpace)) = (q.1 : Set CantorSpace)) :
    ∃ (Q' : ClopenPartition) (e : Q'.cells ≃ Σ q : Q.cells, ι q) (π : Q'.Refines Q),
      (∀ a, (e.symm a).1 = part a.1 a.2) ∧ (∀ c, π.toFun c = (e c).1) := by
  classical
  have : ∀ q, Fintype (ι q) := fun q ↦ Fintype.ofFinite (ι q)
  let cell (a : Σ q : Q.cells, ι q) := part a.1 a.2
  have hsub : ∀ a, (cell a : Set CantorSpace) ⊆ (a.1.1 : Set CantorSpace) := fun a ↦ by
    dsimp only [cell]; rw [← hunion a.1]
    exact subset_iUnion (fun x ↦ (part a.1 x : Set CantorSpace)) a.2
  have hdisj_all :
      Pairwise (Disjoint on fun a : Σ q : Q.cells, ι q ↦ (cell a : Set CantorSpace)) := by
    rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ hne'
    by_cases hq : q₁ = q₂
    · subst hq; exact hdisj q₁ fun hx ↦ hne' (congrArg (Sigma.mk q₁) hx)
    · exact (Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hq)).mono (hsub _) (hsub _)
  have hinj : Function.Injective cell := fun a b h ↦ by
    by_contra hne'; have hd := hdisj_all hne'; dsimp only [onFun] at hd
    rw [h, disjoint_self, Set.bot_eq_empty] at hd
    obtain ⟨z, hz⟩ := hne b.1 b.2
    change z ∈ (cell b : Set CantorSpace) at hz; rw [hd] at hz; exact hz
  let Q' : ClopenPartition :=
    { cells := Finset.univ.image cell
      nonempty_cells := fun _ hc ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc; exact hne a.1 a.2
      pairwiseDisjoint := fun _ hc₁ _ hc₂ hne' ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc₂
        exact hdisj_all fun h ↦ hne' (congrArg cell h)
      iUnion_eq_univ := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_iUnion, exists_prop,
          exists_exists_eq_and, mem_univ, iff_true]
        obtain ⟨q, hzq, -⟩ := Q.existsUnique_mem z; rw [← hunion q] at hzq
        obtain ⟨x, hzx⟩ := mem_iUnion.mp hzq; exact ⟨⟨q, x⟩, hzx⟩ }
  let e : Q'.cells ≃ Σ q : Q.cells, ι q :=
    { toFun := fun c ↦ (Finset.mem_image.mp c.2).choose
      invFun := fun a ↦ ⟨cell a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      left_inv := fun c ↦ Subtype.ext (Finset.mem_image.mp c.2).choose_spec.2
      right_inv := fun a ↦ hinj
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).choose_spec.2 }
  exact ⟨Q', e, { toFun := fun c ↦ (e c).1, subset := fun c ↦
    ((Finset.mem_image.mp c.2).choose_spec.2).symm ▸ hsub (e c) }, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma ClopenPartition.ofFin {n : ℕ}
    (part : Fin n → TopologicalSpace.Clopens CantorSpace)
    (hne : ∀ i, (part i : Set CantorSpace).Nonempty)
    (hdisj : Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)))
    (hunion : (⋃ i, (part i : Set CantorSpace)) = Set.univ) :
    ∃ (P : ClopenPartition) (e : Fin n ≃ P.cells), ∀ i, (e i).1 = part i := by
  obtain ⟨P, e, -, hsymm, -⟩ := trivialClopenPartition.subdivide (ι := fun _ ↦ Fin n)
    (fun _ i ↦ part i) (fun _ i ↦ hne i) (fun _ ↦ hdisj)
    (fun q ↦ hunion.trans (congrArg SetLike.coe (Finset.mem_singleton.mp q.2).symm))
  let q₀ : trivialClopenPartition.cells := ⟨⊤, Finset.mem_singleton_self _⟩
  let e₀ : Fin n ≃ Σ q : trivialClopenPartition.cells, Fin n :=
    { toFun := fun i ↦ ⟨q₀, i⟩, invFun := fun a ↦ a.2, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨q, i⟩ ↦ by
        obtain rfl : q = q₀ := Subtype.ext (Finset.mem_singleton.mp q.2); rfl }
  exact ⟨P, e₀.trans e.symm, fun i ↦ hsymm ⟨q₀, i⟩⟩

end ClopenPartitionHelpers

section FraisseConstruction

/-- Categorical structure on `\mathcal{F}_V` (`MeasPartition V`). -/
local instance instCategoryMeasPartition (V : Set ℝ) : Category.{0, 0} (MeasPartition V) where
  Hom A B := MeasPartitionHom A B
  id A := MeasPartitionHom.id A
  comp f g := MeasPartitionHom.comp g f
  id_comp _ := MeasPartitionHom.ext fun _ ↦ rfl
  comp_id _ := MeasPartitionHom.ext fun _ ↦ rfl
  assoc _ _ _ := MeasPartitionHom.ext fun _ ↦ rfl

lemma countable_measPartitionHom {V : Set ℝ} (A B : MeasPartition V) :
    Countable (MeasPartitionHom A B) :=
  Function.Injective.countable (f := fun f : MeasPartitionHom A B ↦ f.toFun) fun _ _ h ↦
    MeasPartitionHom.ext fun p ↦ congrFun h p

/-- Decompose any positive element `v ∈ V` of a group-like set `V` into `k + 1` positive elements
of `V` summing to `v`. -/
lemma exists_pos_sum_eq_of_isGroupLike {V : Set ℝ} (hV : IsGroupLike V) :
    ∀ (k : ℕ) {v : ℝ} (_ : v ∈ V) (_ : 0 < v),
      ∃ w : Fin (k + 1) → ℝ, (∀ i, w i ∈ V ∧ 0 < w i) ∧ (∑ i, w i = v)
  | 0, v, hvV, hv_pos => ⟨fun _ ↦ v, fun _ ↦ ⟨hvV, hv_pos⟩, by simp⟩
  | k + 1, v, hvV, hv_pos => by
    obtain ⟨w0, hw0V, hw0_pos, hw0_lt⟩ := hV.exists_mem_Ioo le_rfl hv_pos (hV.le_one hvV)
    obtain ⟨w_tail, hw_prop, hw_sum⟩ := exists_pos_sum_eq_of_isGroupLike hV k
      (hV.sub_mem_of_le hw0V hvV hw0_lt.le) (sub_pos.mpr hw0_lt)
    refine ⟨Fin.cases w0 w_tail, fun i ↦ Fin.cases ⟨hw0V, hw0_pos⟩ hw_prop i, ?_⟩
    rw [Fin.sum_univ_succ]; simp [hw_sum]

/-- Lift an object `A : MeasPartition V` so that each cell `c : A.P.cells` splits into `m c ≥ 1`
positive-weight subcells. -/
lemma exists_measPartition_lift_card {V : Set ℝ} (hV : IsGroupLike V)
    (A : MeasPartition V) [DecidableEq A.P.cells]
    (m : A.P.cells → ℕ) (hm : ∀ c : A.P.cells, 1 ≤ m c) :
    ∃ (B : MeasPartition V) (π : MeasPartitionHom B A),
      ∀ c : A.P.cells,
        (Finset.univ.filter (fun b : B.P.cells ↦ π.toFun b = c)).card = m c := by
  classical
  have hdecomp : ∀ c : A.P.cells,
      ∃ w : Fin (m c) → ℝ, (∀ i, w i ∈ V ∧ 0 < w i) ∧ (∑ i, w i = A.val c) := fun c ↦ by
    have hmc : 1 ≤ m c := hm c; generalize hn : m c = n at hmc ⊢
    rcases n with _ | k
    · omega
    · exact exists_pos_sum_eq_of_isGroupLike hV k (A.mem_V c) (A.pos c)
  choose w hw_prop hw_sum using hdecomp
  let ι := Σ c : A.P.cells, Fin (m c)
  have : Nonempty ι := by
    obtain ⟨c₀, -⟩ := A.P.existsUnique_mem (fun _ ↦ false); exact ⟨⟨c₀, ⟨0, hm c₀⟩⟩⟩
  obtain ⟨PB, eB, -⟩ := exists_clopenPartition_equiv_fintype ι
  let B : MeasPartition V :=
    { P := PB, val := fun b ↦ w (eB.symm b).1 (eB.symm b).2
      mem_V := fun b ↦ (hw_prop (eB.symm b).1 (eB.symm b).2).1
      pos := fun b ↦ (hw_prop (eB.symm b).1 (eB.symm b).2).2
      sum_eq_one := by
        have hval : ∀ x : ι, w (eB.symm (eB x)).1 (eB.symm (eB x)).2 = w x.1 x.2 :=
          fun x ↦ congrArg (fun a : ι ↦ w a.1 a.2) (eB.symm_apply_apply x)
        rw [← eB.sum_comp (fun b : PB.cells ↦ w (eB.symm b).1 (eB.symm b).2)]
        simp_rw [hval]; rw [Fintype.sum_sigma]; simp_rw [hw_sum]
        exact A.sum_eq_one }
  have hbij_fib (c : A.P.cells) :
      ∀ b ∈ Finset.univ.filter (fun p : PB.cells ↦ (eB.symm p).1 = c),
        ∃ i, ∃ (_ : i ∈ Finset.univ), eB ⟨c, i⟩ = b := fun b hb ↦ by
    have hc_eq : (eB.symm b).1 = c := (Finset.mem_filter.mp hb).2
    obtain ⟨c', i', hidx⟩ : ∃ c' i', eB.symm b = ⟨c', i'⟩ := ⟨_, _, rfl⟩
    rw [hidx] at hc_eq; dsimp only at hc_eq; subst hc_eq
    exact ⟨i', Finset.mem_univ _, (congrArg eB hidx).symm.trans (eB.apply_symm_apply b)⟩
  let π : MeasPartitionHom B A :=
    { toFun := fun b ↦ (eB.symm b).1
      surjective := fun c ↦ ⟨eB ⟨c, ⟨0, hm c⟩⟩, by simp⟩
      sum_fiber_eq := fun c ↦ by
        have hval : ∀ x : ι,
            (@ite ℝ ((eB.symm (eB x)).1 = c) (Classical.propDecidable _)
              (w (eB.symm (eB x)).1 (eB.symm (eB x)).2) 0) =
              if x.1 = c then w x.1 x.2 else 0 := fun x ↦ by
          have hx : eB.symm (eB x) = x := eB.symm_apply_apply x
          have hfst : (eB.symm (eB x)).1 = x.1 := congrArg Sigma.fst hx
          split_ifs with h₁ h₂
          · exact congrArg (fun a : ι ↦ w a.1 a.2) hx
          · exact absurd (hfst.symm.trans h₁) h₂
          · exact absurd (hfst.trans ‹x.1 = c›) h₁
          · rfl
        refine Eq.trans ?_
          (Finset.sum_congr rfl fun p _ ↦ by dsimp only [B])
        rw [← eB.sum_comp (fun p : PB.cells ↦
          @ite ℝ ((eB.symm p).1 = c) (Classical.propDecidable _)
            (w (eB.symm p).1 (eB.symm p).2) 0)]
        simp_rw [hval]
        rw [Fintype.sum_sigma,
          Finset.sum_eq_single c
            (fun c' _ hne ↦ Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hw_sum] }
  refine ⟨B, π, fun c ↦ Eq.symm ?_⟩
  dsimp only [π]; rw [← Fintype.card_fin (m c)]
  exact Finset.card_bij (fun i _ ↦ eB ⟨c, i⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eB.injective h)).2) (hbij_fib c)

/-- Inductive step realizing a Fraïssé chain in `\mathcal{F}_V` as concrete refining clopen
partitions `Q_k` of `2^ℕ` refining `cylinderPartition k`. -/
lemma exists_next_fraisse_clopenPartition {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch)
    (k : ℕ) (idx_k : ℕ) (Q_k : ClopenPartition)
    (e_k : Q_k.cells ≃ (ch.obj idx_k).P.cells) :
    ∃ (idx_next : ℕ) (hidx : idx_k < idx_next) (Q_next : ClopenPartition)
      (π : Q_next.Refines Q_k) (e_next : Q_next.cells ≃ (ch.obj idx_next).P.cells)
      (_ : Q_next.Refines (cylinderPartition (k + 1))),
      ∀ q : Q_next.cells,
        e_k (π.toFun q) = (ch.proj (Nat.le_of_lt hidx)).toFun (e_next q) := by
  classical
  let Q' : ClopenPartition := Q_k.sup (cylinderPartition (k + 1))
  let ρ₁ : Q'.Refines Q_k := Q_k.refinesLeft (cylinderPartition (k + 1))
  let ρ₂ : Q'.Refines (cylinderPartition (k + 1)) := Q_k.refinesRight (cylinderPartition (k + 1))
  let fibQ' (c : (ch.obj idx_k).P.cells) : Finset Q'.cells :=
    Finset.univ.filter (fun q' : Q'.cells ↦ ρ₁.toFun q' = e_k.symm c)
  have hfibQ'_pos : ∀ c : (ch.obj idx_k).P.cells, 1 ≤ (fibQ' c).card := fun c ↦ by
    obtain ⟨q', hq'⟩ := ρ₁.surjective (e_k.symm c)
    exact Finset.card_pos.mpr ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ q', hq'⟩⟩
  obtain ⟨L, π_L, hcard_L⟩ :=
    exists_measPartition_lift_card hV (ch.obj idx_k) (fun c ↦ (fibQ' c).card) hfibQ'_pos
  obtain ⟨j, hij, r, hr_comm⟩ := hFraisse.2 idx_k L π_L
  let idx_next : ℕ := max (idx_k + 1) j
  have hidx_lt : idx_k < idx_next := Nat.lt_of_lt_of_le (Nat.lt_succ_self idx_k) (le_max_left _ _)
  let p : ch.obj idx_next ⟶ L := ch.proj (le_max_right _ _) ≫ r
  have hp_comm : p ≫ π_L = ch.proj (Nat.le_of_lt hidx_lt) := by
    dsimp only [p]; rw [Category.assoc, hr_comm]; exact (ch.proj_trans hij (le_max_right _ _)).symm
  let fibL (c : (ch.obj idx_k).P.cells) : Finset L.P.cells :=
    Finset.univ.filter (fun b : L.P.cells ↦ π_L.toFun b = c)
  let e_fib (c : (ch.obj idx_k).P.cells) : fibQ' c ≃ fibL c :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact (hcard_L c).symm)
  let b_of (q' : Q'.cells) : L.P.cells :=
    (e_fib (e_k (ρ₁.toFun q'))
      ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ q', (e_k.symm_apply_apply _).symm⟩⟩).1
  have hb_of_proj : ∀ q' : Q'.cells, π_L.toFun (b_of q') = e_k (ρ₁.toFun q') := fun q' ↦
    (Finset.mem_filter.mp
      (e_fib (e_k (ρ₁.toFun q'))
        ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ q', (e_k.symm_apply_apply _).symm⟩⟩).2).2
  have he_fib_congr : ∀ {c₁ c₂ : (ch.obj idx_k).P.cells} (h : c₁ = c₂)
      (x₁ : fibQ' c₁) (x₂ : fibQ' c₂), x₁.1 = x₂.1 → (e_fib c₁ x₁).1 = (e_fib c₂ x₂).1 := by
    rintro _ _ rfl x₁ x₂ hx; exact congrArg Subtype.val (congrArg (e_fib _) (Subtype.ext hx))
  have hb_of_bij : Function.Bijective b_of := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun b ↦ ?_⟩
    · have hc_eq : e_k (ρ₁.toFun q₁) = e_k (ρ₁.toFun q₂) := by
        rw [← hb_of_proj q₁, ← hb_of_proj q₂, h]
      have hρ_eq : ρ₁.toFun q₁ = ρ₁.toFun q₂ := e_k.injective hc_eq
      let c := e_k (ρ₁.toFun q₁)
      have h1 : (e_fib c ⟨q₁, Finset.mem_filter.mpr
          ⟨Finset.mem_univ q₁, (e_k.symm_apply_apply _).symm⟩⟩).1 =
          (e_fib c ⟨q₂, Finset.mem_filter.mpr
            ⟨Finset.mem_univ q₂, hρ_eq.symm.trans (e_k.symm_apply_apply _).symm⟩⟩).1 :=
        h.trans (he_fib_congr hc_eq.symm _ _ rfl)
      exact congrArg Subtype.val ((e_fib c).injective (Subtype.ext h1))
    · let c := π_L.toFun b
      have hb_mem : b ∈ fibL c := Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩
      let q'_sub := (e_fib c).symm ⟨b, hb_mem⟩
      have hq'_c : e_k (ρ₁.toFun q'_sub.1) = c := by
        rw [(Finset.mem_filter.mp q'_sub.2).2, e_k.apply_symm_apply]
      exact ⟨q'_sub.1, (he_fib_congr hq'_c _ q'_sub rfl).trans
        (congrArg Subtype.val ((e_fib c).apply_symm_apply ⟨b, hb_mem⟩))⟩
  let e_Q'L : Q'.cells ≃ L.P.cells := Equiv.ofBijective b_of hb_of_bij
  let FibNext (q' : Q'.cells) := { d : (ch.obj idx_next).P.cells // p.toFun d = e_Q'L q' }
  have : ∀ q' : Q'.cells, Nonempty (FibNext q') := fun q' ↦ by
    obtain ⟨d, hd⟩ := p.surjective (e_Q'L q'); exact ⟨⟨d, hd⟩⟩
  have hpart : ∀ q' : Q'.cells,
      ∃ part : FibNext q' → TopologicalSpace.Clopens CantorSpace,
        (∀ x, (part x : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun x ↦ (part x : Set CantorSpace)) ∧
        (⋃ x, (part x : Set CantorSpace)) = (q'.1 : Set CantorSpace) :=
    fun q' ↦ exists_clopen_subpartition (Q'.nonempty_cells q'.1 q'.2) (FibNext q')
  choose part hpart_ne hpart_disj hpart_union using hpart
  obtain ⟨Q_next, e_sub, π_Q', -, hπ_Q'⟩ := Q'.subdivide part hpart_ne hpart_disj hpart_union
  let e_ι_next : (Σ q' : Q'.cells, FibNext q') ≃ (ch.obj idx_next).P.cells :=
    { toFun := fun x ↦ x.2.1, invFun := fun d ↦ ⟨e_Q'L.symm (p.toFun d), ⟨d, by simp⟩⟩
      left_inv := by rintro ⟨q', ⟨d, hd⟩⟩; have hq : e_Q'L.symm (p.toFun d) = q' := by
                       rw [hd, Equiv.symm_apply_apply]
                     subst hq; rfl
      right_inv := fun _ ↦ rfl }
  let e_next : Q_next.cells ≃ (ch.obj idx_next).P.cells := e_sub.trans e_ι_next
  let π : Q_next.Refines Q_k :=
    { toFun := fun q ↦ ρ₁.toFun (π_Q'.toFun q)
      subset := fun q ↦ (π_Q'.subset q).trans (ρ₁.subset _) }
  refine ⟨idx_next, hidx_lt, Q_next, π, e_next,
    { toFun := fun q ↦ ρ₂.toFun (π_Q'.toFun q)
      subset := fun q ↦ (π_Q'.subset q).trans (ρ₂.subset _) }, fun q ↦ ?_⟩
  have h1 : π_Q'.toFun q = e_Q'L.symm (p.toFun (e_next q)) := by
    rw [hπ_Q' q]; apply e_Q'L.injective; rw [Equiv.apply_symm_apply]; exact (e_sub q).2.2.symm
  dsimp only [π]; rw [← hb_of_proj _, h1]
  change π_L.toFun (e_Q'L (e_Q'L.symm (p.toFun (e_next q)))) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun f : ch.obj idx_next ⟶ ch.obj idx_k ↦ f.toFun (e_next q)) hp_comm

end FraisseConstruction

section AkinUniqueness

lemma measure_eq_sum_fiber_refines_real (μ : ProbabilityMeasure CantorSpace)
    {Q P : ClopenPartition} (π : Q.Refines P) [DecidableEq P.cells] (p : P.cells) :
    ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      ∑ q ∈ Finset.univ.filter (fun q : Q.cells ↦ π.toFun q = p),
        ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hunion : (p.1 : Set CantorSpace) =
      ⋃ q ∈ Finset.univ.filter (fun q : Q.cells ↦ π.toFun q = p), (q.1 : Set CantorSpace) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hxq⟩ ↦ hq ▸ π.subset q hxq⟩
    obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x; refine ⟨q, Subtype.ext ?_, hxq⟩
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwiseDisjoint (π.toFun q).2 p.2 hne) (π.subset q hxq) hx
  rw [hunion, measure_biUnion_cells_real]

private lemma exists_clopen_subpartition_measure_of_hasSubsetCondition
    {μ : ProbabilityMeasure CantorSpace} (hsub : HasSubsetCondition μ)
    (U : TopologicalSpace.Clopens CantorSpace) :
    ∀ (m : ℕ) (_ : 0 < m) (w : Fin m → ℝ),
      (∀ i, w i ∈ clopenValuesSet μ ∧ 0 < w i) →
      (∑ i, w i = ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ)) →
      ∃ part : Fin m → TopologicalSpace.Clopens CantorSpace,
        (∀ i, (part i : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) ∧
        (⋃ i, (part i : Set CantorSpace)) = (U : Set CantorSpace) ∧
        (∀ i, ((μ (part i : Set CantorSpace) : ℝ≥0) : ℝ) = w i)
  | 0, hm, _, _, _ => absurd hm (Nat.not_lt_zero 0)
  | 1, _, w, hw, hsum => by
    have hw0 : ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) = w 0 := by rw [← hsum, Fin.sum_univ_one]
    have hUne : (U : Set CantorSpace).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hw0; linarith [(hw 0).2]
    refine ⟨fun _ ↦ U, fun _ ↦ hUne, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by ext x; simp, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact hw0
  | m + 2, _, w, hw, hsum => by
    have hsplit : w 0 + ∑ j : Fin (m + 1), w j.succ = ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [← Fin.sum_univ_succ, hsum]
    have htail_pos : 0 < ∑ j : Fin (m + 1), w j.succ :=
      Finset.sum_pos (fun j _ ↦ (hw j.succ).2) Finset.univ_nonempty
    obtain ⟨A₀, hA₀⟩ := (hw 0).1
    obtain ⟨W₀, hW₀U, hW₀A₀⟩ := hsub A₀ U (by linarith)
    have hW₀_real : ((μ (W₀ : Set CantorSpace) : ℝ≥0) : ℝ) = w 0 := by rw [hW₀A₀, hA₀]
    have hW₀_ne : (W₀ : Set CantorSpace).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hW₀_real; linarith [(hw 0).2]
    let U₁ : TopologicalSpace.Clopens CantorSpace := U \ W₀
    have hU₁_real : ((μ (U₁ : Set CantorSpace) : ℝ≥0) : ℝ) = ∑ j : Fin (m + 1), w j.succ := by
      have hmeas_diff := measure_sdiff (μ := (μ : Measure CantorSpace)) hW₀U
        W₀.isClopen.isClosed.measurableSet.nullMeasurableSet (measure_ne_top _ _)
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ENNReal.coe_sub, ENNReal.coe_inj] at hmeas_diff
      have hle : μ (W₀ : Set CantorSpace) ≤ μ (U : Set CantorSpace) := by
        rw [hW₀A₀]; exact NNReal.coe_le_coe.mp (by linarith)
      have hr := congrArg NNReal.toReal hmeas_diff
      rw [NNReal.coe_sub hle, hW₀_real] at hr
      dsimp only [U₁]; rw [TopologicalSpace.Clopens.coe_sdiff]; linarith
    obtain ⟨part_tail, hne_tail, hdisj_tail, hunion_tail, hmeas_tail⟩ :=
      exists_clopen_subpartition_measure_of_hasSubsetCondition hsub U₁ (m + 1) (Nat.succ_pos m)
        (fun j ↦ w j.succ) (fun j ↦ hw j.succ) hU₁_real.symm
    refine ⟨Fin.cases W₀ part_tail, fun i ↦ Fin.cases hW₀_ne hne_tail i, ?_, ?_,
      fun i ↦ Fin.cases hW₀_real hmeas_tail i⟩
    · intro i; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro j hij; revert hij; refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        exact disjoint_sdiff_self_right.mono_right (hunion_tail ▸ subset_iUnion _ j')
      · intro j hij; revert hij
        refine Fin.cases (fun _ ↦ ?_) (fun j' hij ↦ hdisj_tail fun h ↦ hij (congrArg Fin.succ h)) j
        exact (disjoint_sdiff_self_right.mono_right (hunion_tail ▸ subset_iUnion _ i')).symm
    · ext x; simp only [mem_iUnion]
      dsimp only [U₁] at hunion_tail; rw [TopologicalSpace.Clopens.coe_sdiff] at hunion_tail
      rw [← union_sdiff_cancel hW₀U, ← hunion_tail, mem_union, mem_iUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi⟩; revert hi; exact Fin.cases Or.inl (fun i' hi ↦ Or.inr ⟨i', hi⟩) i
      · rintro (hx0 | ⟨i', hxi'⟩)
        · exact ⟨0, hx0⟩
        · exact ⟨i'.succ, hxi'⟩

private noncomputable def limitMapOfChain
    (P R : ℕ → ClopenPartition)
    (f : ∀ n, (P n).cells ≃ (R n).cells) (x : CantorSpace) : CantorSpace :=
  fun n ↦
    let cellP := ((P (n + 1)).existsUnique_mem x).choose
    ((R (n + 1)).nonempty_cells (f (n + 1) cellP).1 (f (n + 1) cellP).2).some n

private lemma limitMapOfChain_mem
    (P R : ℕ → ClopenPartition)
    (πP : ∀ n, (P (n + 1)).Refines (P n)) (πR : ∀ n, (R (n + 1)).Refines (R n))
    (cR : ∀ n, (R n).Refines (cylinderPartition n))
    (f : ∀ n, (P n).cells ≃ (R n).cells)
    (hcomm : ∀ n (p : (P (n + 1)).cells), f n ((πP n).toFun p) = (πR n).toFun (f (n + 1) p))
    (x : CantorSpace) (n : ℕ) :
    limitMapOfChain P R f x ∈ ((f n ((P n).existsUnique_mem x).choose).1 : Set CantorSpace) := by
  let cellP (m : ℕ) : (P m).cells := ((P m).existsUnique_mem x).choose
  have hmemP (m : ℕ) : x ∈ ((cellP m).1 : Set CantorSpace) :=
    ((P m).existsUnique_mem x).choose_spec.1
  have hπP (m : ℕ) : (πP m).toFun (cellP (m + 1)) = cellP m :=
    ((P m).existsUnique_mem x).choose_spec.2 _ ((πP m).subset _ (hmemP (m + 1)))
  let approx (k : ℕ) : CantorSpace :=
    ((R (k + 1)).nonempty_cells (f (k + 1) (cellP (k + 1))).1
      (f (k + 1) (cellP (k + 1))).2).some
  have happrox_mem (k : ℕ) : approx k ∈ ((f (k + 1) (cellP (k + 1))).1 : Set CantorSpace) :=
    ((R (k + 1)).nonempty_cells (f (k + 1) (cellP (k + 1))).1
      (f (k + 1) (cellP (k + 1))).2).some_mem
  have hsubIter (m d : ℕ) :
      ((f (m + d + 1) (cellP (m + d + 1))).1 : Set CantorSpace) ⊆
        ((f (m + 1) (cellP (m + 1))).1 : Set CantorSpace) := by
    induction d with
    | zero => exact Subset.rfl
    | succ d ih =>
      have hsub := (πR (m + d + 1)).subset (f (m + d + 1 + 1) (cellP (m + d + 1 + 1)))
      rw [← hcomm (m + d + 1), hπP (m + d + 1)] at hsub; exact hsub.trans ih
  have hiter (m d : ℕ) : approx (m + d) ∈ ((f (m + 1) (cellP (m + 1))).1 : Set CantorSpace) :=
    hsubIter m d (happrox_mem (m + d))
  have htend : Tendsto approx atTop (𝓝 (limitMapOfChain P R f x)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr'
      (Eventually.mono (eventually_ge_atTop i) fun k hk ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact (eq_on_lt_of_refines_cylinderPartition (cR (i + 1)) (f (i + 1) (cellP (i + 1)))
          (hiter i d) (happrox_mem i) (Nat.lt_succ_self i)).symm)
  have hmem_succ : limitMapOfChain P R f x ∈
      ((f (n + 1) (cellP (n + 1))).1 : Set CantorSpace) :=
    ((f (n + 1) (cellP (n + 1))).1).isClopen.isClosed.mem_of_tendsto htend
      (Eventually.mono (eventually_ge_atTop n) fun k hk ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hiter n d)
  have hsub := (πR n).subset (f (n + 1) (cellP (n + 1))) hmem_succ
  rwa [← hcomm n, hπP n] at hsub

private lemma continuous_limitMapOfChain
    (P R : ℕ → ClopenPartition) (f : ∀ n, (P n).cells ≃ (R n).cells) :
    Continuous (limitMapOfChain P R f) := by
  refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun y ↦
    (continuousAt_const (y := limitMapOfChain P R f y n)).congr ?_
  let cy := ((P (n + 1)).existsUnique_mem y).choose
  refine Filter.mem_of_superset
    (cy.1.isClopen.isOpen.mem_nhds ((P (n + 1)).existsUnique_mem y).choose_spec.1) fun z hz ↦ ?_
  have hcz : ((P (n + 1)).existsUnique_mem z).choose = cy :=
    (((P (n + 1)).existsUnique_mem z).choose_spec.2 cy hz).symm
  exact congrArg
    (fun p : (P (n + 1)).cells ↦
      ((R (n + 1)).nonempty_cells (f (n + 1) p).1 (f (n + 1) p).2).some n) hcz.symm

lemma exists_homeomorph_of_partitionIsoChain
    (P R : ℕ → ClopenPartition)
    (πP : ∀ n, (P (n + 1)).Refines (P n)) (πR : ∀ n, (R (n + 1)).Refines (R n))
    (cP : ∀ n, (P n).Refines (cylinderPartition n))
    (cR : ∀ n, (R n).Refines (cylinderPartition n))
    (f : ∀ n, (P n).cells ≃ (R n).cells)
    (hcomm : ∀ n (p : (P (n + 1)).cells), f n ((πP n).toFun p) = (πR n).toFun (f (n + 1) p)) :
    ∃ φ : CantorSpace ≃ₜ CantorSpace,
      ∀ n (p : (P n).cells),
        (φ : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
          ((f n p).1 : Set CantorSpace) := by
  let g : ∀ n, (R n).cells ≃ (P n).cells := fun n ↦ (f n).symm
  have hcomm_symm : ∀ n (r : (R (n + 1)).cells),
      g n ((πR n).toFun r) = (πP n).toFun (g (n + 1) r) := fun n r ↦ by
    apply (f n).injective; dsimp only [g]
    rw [(f n).apply_symm_apply, hcomm n, (f (n + 1)).apply_symm_apply]
  let toFun := limitMapOfChain P R f
  let invFun := limitMapOfChain R P g
  have hto_mem := limitMapOfChain_mem P R πP πR cR f hcomm
  have hinv_mem := limitMapOfChain_mem R P πR πP cP g hcomm_symm
  have heqP {x : CantorSpace} {n : ℕ} {p : (P n).cells} (hx : x ∈ (p.1 : Set CantorSpace)) :
      ((P n).existsUnique_mem x).choose = p :=
    (((P n).existsUnique_mem x).choose_spec.2 p hx).symm
  have heqR {y : CantorSpace} {n : ℕ} {r : (R n).cells} (hy : y ∈ (r.1 : Set CantorSpace)) :
      ((R n).existsUnique_mem y).choose = r :=
    (((R n).existsUnique_mem y).choose_spec.2 r hy).symm
  have hleft : LeftInverse invFun toFun := fun x ↦ funext fun n ↦ by
    have hcr : ((R (n + 1)).existsUnique_mem (toFun x)).choose =
        f (n + 1) ((P (n + 1)).existsUnique_mem x).choose := heqR (hto_mem x (n + 1))
    have hm1 := hinv_mem (toFun x) (n + 1); rw [hcr] at hm1; dsimp only [g] at hm1
    rw [(f (n + 1)).symm_apply_apply] at hm1
    exact eq_on_lt_of_refines_cylinderPartition (cP (n + 1)) _
      hm1 ((P (n + 1)).existsUnique_mem x).choose_spec.1 (Nat.lt_succ_self n)
  have hright : RightInverse invFun toFun := fun y ↦ funext fun n ↦ by
    have hcp : ((P (n + 1)).existsUnique_mem (invFun y)).choose =
        g (n + 1) ((R (n + 1)).existsUnique_mem y).choose := heqP (hinv_mem y (n + 1))
    have hm1 := hto_mem (invFun y) (n + 1); rw [hcp] at hm1; dsimp only [g] at hm1
    rw [(f (n + 1)).apply_symm_apply] at hm1
    exact eq_on_lt_of_refines_cylinderPartition (cR (n + 1)) _
      hm1 ((R (n + 1)).existsUnique_mem y).choose_spec.1 (Nat.lt_succ_self n)
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, continuous_limitMapOfChain P R f,
    continuous_limitMapOfChain R P g⟩, fun n p ↦ ?_⟩
  ext y; simp only [mem_image]
  refine ⟨by rintro ⟨x, hxp, rfl⟩; have h1 := hto_mem x n; rwa [heqP hxp] at h1, fun hy ↦ ?_⟩
  refine ⟨invFun y, ?_, hright y⟩
  have h1 := hinv_mem y n; rw [heqR hy] at h1; exact (f n).symm_apply_apply p ▸ h1

private lemma probabilityMeasure_eq_of_forall_clopens {μ ν : ProbabilityMeasure CantorSpace}
    (h : ∀ U : TopologicalSpace.Clopens CantorSpace,
      (μ : Measure CantorSpace) (U : Set CantorSpace) =
        (ν : Measure CantorSpace) (U : Set CantorSpace)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  have htop : (inferInstance : TopologicalSpace CantorSpace) =
      TopologicalSpace.generateFrom (Set.range (PiNat.wordCylinder (α := Bool))) := by
    refine le_antisymm (le_generateFrom ?_) ?_
    · rintro _ ⟨w, rfl⟩; exact PiNat.isOpen_wordCylinder w
    · intro U hUo
      have hU_eq : U = ⋃ (w : List Bool) (_ : PiNat.wordCylinder w ⊆ U),
          PiNat.wordCylinder w := by
        ext x; simp only [mem_iUnion, exists_prop]
        refine ⟨fun hxU ↦ ?_, fun ⟨w, hwU, hxw⟩ ↦ hwU hxw⟩
        obtain ⟨w, hxw, hwU⟩ := exists_wordCylinder_mem_subset hUo hxU; exact ⟨w, hwU, hxw⟩
      rw [hU_eq]
      refine @isOpen_iUnion CantorSpace _ (TopologicalSpace.generateFrom _) _ fun w ↦ ?_
      refine @isOpen_iUnion CantorSpace _ (TopologicalSpace.generateFrom _) _ fun _ ↦ ?_
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨w, rfl⟩
  have hborel : (inferInstance : MeasurableSpace CantorSpace) =
      MeasurableSpace.generateFrom (Set.range (PiNat.wordCylinder (α := Bool))) := by
    rw [BorelSpace.measurable_eq (α := CantorSpace)]; exact borel_eq_generateFrom_of_subbasis htop
  have hpi : IsPiSystem (Set.range (PiNat.wordCylinder (α := Bool))) := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ ⟨y, hyv, hyw⟩
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hyv hyw with hvw | hwv
    · exact ⟨w, (inter_eq_right.mpr hvw.wordCylinder_subset).symm⟩
    · exact ⟨v, (inter_eq_left.mpr hwv.wordCylinder_subset).symm⟩
  refine ext_of_generate_finite
    (Set.range (PiNat.wordCylinder (α := Bool))) hborel hpi ?_ (by simp)
  rintro _ ⟨w, rfl⟩; exact h ⟨PiNat.wordCylinder w, PiNat.isClopen_wordCylinder w⟩

lemma mapHomeomorph_eq_of_partitionIsoChain
    {μ ν : ProbabilityMeasure CantorSpace}
    (P R : ℕ → ClopenPartition)
    (cP : ∀ n, (P n).Refines (cylinderPartition n))
    (f : ∀ n, (P n).cells ≃ (R n).cells)
    (hiso : ∀ n (p : (P n).cells),
      μ (p.1 : Set CantorSpace) = ν ((f n p).1 : Set CantorSpace))
    (φ : CantorSpace ≃ₜ CantorSpace)
    (himg : ∀ n (p : (P n).cells),
      (φ : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
        ((f n p).1 : Set CantorSpace)) :
    mapHomeomorph φ μ = ν := by
  classical
  refine probabilityMeasure_eq_of_forall_clopens fun U ↦ ?_
  have hmap_val : (mapHomeomorph φ μ : Measure CantorSpace) (U : Set CantorSpace) =
      (μ : Measure CantorSpace)
        ((φ : CantorSpace → CantorSpace) ⁻¹' (U : Set CantorSpace)) := by
    have hcoe : ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
        (μ : Measure CantorSpace).map φ := ProbabilityMeasure.toMeasure_map μ
    rw [hcoe, Measure.map_apply φ.continuous.measurable U.isClopen.isClosed.measurableSet]
  obtain ⟨m, hm⟩ := exists_cylinderPartition_refines_clopen ⟨_, U.isClopen.preimage φ.continuous⟩
  let S' : Finset (P m).cells := Finset.univ.filter
    (fun p : (P m).cells ↦
      (p.1 : Set CantorSpace) ⊆ (φ : CantorSpace → CantorSpace) ⁻¹' (U : Set CantorSpace))
  have hpre_eq' : (φ : CantorSpace → CantorSpace) ⁻¹' (U : Set CantorSpace) =
      ⋃ p ∈ S', (p.1 : Set CantorSpace) := by
    ext x; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hxp⟩ ↦ hp hxp⟩
    obtain ⟨p, hxp, -⟩ := (P m).existsUnique_mem x; refine ⟨p, ?_, hxp⟩
    rcases hm ((cP m).toFun p) with hsub | hdisj
    · exact ((cP m).subset p).trans hsub
    · exact absurd hx (Set.disjoint_left.mp hdisj ((cP m).subset p hxp))
  have hU_eq' : (U : Set CantorSpace) = ⋃ p ∈ S', ((f m p).1 : Set CantorSpace) := by
    rw [← φ.surjective.image_preimage (U : Set CantorSpace), hpre_eq', image_iUnion]
    refine iUnion_congr fun p ↦ ?_
    rw [image_iUnion]; exact iUnion_congr fun _ ↦ himg m p
  have hdisjP' : (S' : Set (P m).cells).PairwiseDisjoint (fun p ↦ (p.1 : Set CantorSpace)) :=
    fun p₁ _ p₂ _ hne ↦ (P m).pairwiseDisjoint p₁.2 p₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hdisjR' :
      (S' : Set (P m).cells).PairwiseDisjoint (fun p ↦ ((f m p).1 : Set CantorSpace)) :=
    fun p₁ _ p₂ _ hne ↦ (R m).pairwiseDisjoint (f m p₁).2 (f m p₂).2
      (Subtype.coe_ne_coe.mpr ((f m).injective.ne hne))
  rw [hmap_val, hpre_eq',
    measure_biUnion_finset hdisjP' (fun p _ ↦ p.1.isClopen.isClosed.measurableSet)]
  conv_rhs => rw [hU_eq']
  rw [measure_biUnion_finset hdisjR' (fun p _ ↦ (f m p).1.isClopen.isClosed.measurableSet)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hiso m p]

lemma refineClopenPartitionBySubdivision
    {μ : ProbabilityMeasure CantorSpace} (hsub : HasSubsetCondition μ)
    (P Q : ClopenPartition) (ρ : Q.Refines P) [DecidableEq P.cells]
    (hposQ : ∀ q : Q.cells, 0 < ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ))
    (e : ∀ p : P.cells,
      Fin (Finset.univ.filter (fun q : Q.cells ↦ ρ.toFun q = p)).card ≃
        { q : Q.cells // q ∈ Finset.univ.filter (fun q : Q.cells ↦ ρ.toFun q = p) })
    (m : P.cells → ℕ) (w : ∀ p : P.cells, Fin (m p) → ℝ)
    (g : ∀ p : P.cells,
      Fin (m p) → Fin (Finset.univ.filter (fun q : Q.cells ↦ ρ.toFun q = p)).card)
    (hw_prop : ∀ p s, w p s ∈ clopenValuesSet μ ∧ 0 < w p s)
    (hg_sum : ∀ p i,
      ((μ ((e p i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ g p s = i), w p s) :
    ∃ (P' : ClopenPartition) (eP' : P'.cells ≃ Σ p : P.cells, Fin (m p))
      (πP : P'.Refines P) (πQ : P'.Refines Q),
      (∀ a, ((μ ((eP'.symm a).1 : Set CantorSpace) : ℝ≥0) : ℝ) = w a.1 a.2) ∧
      (∀ c, πP.toFun c = (eP' c).1) ∧
      (∀ c, πQ.toFun c = (e (eP' c).1 (g (eP' c).1 (eP' c).2)).1) := by
  classical
  let S (p : P.cells) : Finset Q.cells := Finset.univ.filter (fun q : Q.cells ↦ ρ.toFun q = p)
  let idxQ (q : Q.cells) : Fin (S (ρ.toFun q)).card :=
    (e (ρ.toFun q)).symm ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let Fib (q : Q.cells) := { s : Fin (m (ρ.toFun q)) // g (ρ.toFun q) s = idxQ q }
  have hFib_ne : ∀ q, Nonempty (Fib q) := fun q ↦ by
    have hsum := hg_sum (ρ.toFun q) (idxQ q)
    rw [congrArg Subtype.val ((e (ρ.toFun q)).apply_symm_apply _)] at hsum
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hfilt0 : Finset.univ.filter (fun s : Fin (m (ρ.toFun q)) ↦
        g (ρ.toFun q) s = idxQ q) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hs ↦ hemp.false ⟨s, hs⟩
    rw [hfilt0, Finset.sum_empty] at hsum; linarith [hposQ q]
  let eFib (q : Q.cells) : Fin (Fintype.card (Fib q)) ≃ Fib q := (Fintype.equivFin (Fib q)).symm
  have hpart : ∀ q : Q.cells,
      ∃ part : Fib q → TopologicalSpace.Clopens CantorSpace,
        (∀ x, (part x : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun x ↦ (part x : Set CantorSpace)) ∧
        (⋃ x, (part x : Set CantorSpace)) = (q.1 : Set CantorSpace) ∧
        (∀ x, ((μ (part x : Set CantorSpace) : ℝ≥0) : ℝ) = w (ρ.toFun q) x.1) := fun q ↦ by
    have hsum_fib : (∑ k : Fin (Fintype.card (Fib q)), w (ρ.toFun q) (eFib q k).1) =
        ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [(eFib q).sum_comp (fun x : Fib q ↦ w (ρ.toFun q) x.1)]
      have h1 := hg_sum (ρ.toFun q) (idxQ q)
      rw [congrArg Subtype.val ((e (ρ.toFun q)).apply_symm_apply _)] at h1
      rw [h1, ← Finset.sum_subtype _
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))]
    obtain ⟨part, hne, hdisj, hunion, hmeas⟩ :=
      exists_clopen_subpartition_measure_of_hasSubsetCondition hsub q.1
        (Fintype.card (Fib q)) (@Fintype.card_pos _ _ (hFib_ne q))
        (fun k ↦ w (ρ.toFun q) (eFib q k).1) (fun k ↦ hw_prop (ρ.toFun q) (eFib q k).1) hsum_fib
    refine ⟨fun x ↦ part ((eFib q).symm x), fun x ↦ hne _,
      fun x y hxy ↦ hdisj ((eFib q).symm.injective.ne hxy), ?_, fun x ↦ ?_⟩
    · rw [← hunion]; ext z₀; simp only [mem_iUnion]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨(eFib q).symm x, hx⟩, fun ⟨k, hk⟩ ↦ ⟨eFib q k, by simpa using hk⟩⟩
    · rw [hmeas ((eFib q).symm x), (eFib q).apply_symm_apply]
  choose part hpart_ne hpart_disj hpart_union hpart_meas using hpart
  obtain ⟨P', e_sub, πQ, hsymm_sub, hπQ⟩ := Q.subdivide part hpart_ne hpart_disj hpart_union
  have he_congr : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂)
      (i₁ : Fin (S p₁).card) (i₂ : Fin (S p₂).card),
      i₁.1 = i₂.1 → (e p₁ i₁).1 = (e p₂ i₂).1 := by
    rintro _ _ rfl i₁ i₂ hv; exact congrArg (fun i ↦ (e _ i).1) (Fin.ext hv)
  have hg_congr : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂) (s₁ : Fin (m p₁)) (s₂ : Fin (m p₂)),
      s₁.1 = s₂.1 → (g p₁ s₁).1 = (g p₂ s₂).1 := by
    rintro _ _ rfl s₁ s₂ hv; exact congrArg (fun s ↦ (g _ s).1) (Fin.ext hv)
  have hw_congr : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂) (s₁ : Fin (m p₁)) (s₂ : Fin (m p₂)),
      s₁.1 = s₂.1 → w p₁ s₁ = w p₂ s₂ := by
    rintro _ _ rfl s₁ s₂ hv; exact congrArg (w _) (Fin.ext hv)
  have hcell_idx (p : P.cells) (s : Fin (m p)) :
      g (ρ.toFun (e p (g p s)).1)
        (Fin.cast (congrArg m (Finset.mem_filter.mp (e p (g p s)).2).2.symm) s) =
      idxQ (e p (g p s)).1 := by
    have hq : ρ.toFun (e p (g p s)).1 = p := (Finset.mem_filter.mp (e p (g p s)).2).2
    dsimp only [idxQ]; apply (e _).injective; rw [(e _).apply_symm_apply]
    exact Subtype.ext (he_congr hq _ _ (hg_congr hq _ s rfl))
  have hsigma_fib : ∀ {q₁ q₂ : Q.cells} (hq : q₁ = q₂) (x₁ : Fib q₁) (x₂ : Fib q₂),
      x₁.1.1 = x₂.1.1 → (⟨q₁, x₁⟩ : Σ q : Q.cells, Fib q) = ⟨q₂, x₂⟩ := by
    rintro _ _ rfl x₁ x₂ hv; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext hv)))
  have hsigma_pm : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂) (s₁ : Fin (m p₁)) (s₂ : Fin (m p₂)),
      s₁.1 = s₂.1 → (⟨p₁, s₁⟩ : Σ p : P.cells, Fin (m p)) = ⟨p₂, s₂⟩ := by
    rintro _ _ rfl s₁ s₂ hv; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  let e_fib : (Σ q : Q.cells, Fib q) ≃ (Σ p : P.cells, Fin (m p)) :=
    { toFun := fun ⟨q, x⟩ ↦ ⟨ρ.toFun q, x.1⟩
      invFun := fun ⟨p, s⟩ ↦
        ⟨(e p (g p s)).1,
          ⟨Fin.cast (congrArg m (Finset.mem_filter.mp (e p (g p s)).2).2.symm) s, hcell_idx p s⟩⟩
      left_inv := by
        rintro ⟨q, ⟨s, hs⟩⟩
        have heq : (e (ρ.toFun q) (g (ρ.toFun q) s)).1 = q := by
          rw [hs]; exact congrArg Subtype.val ((e _).apply_symm_apply _)
        exact hsigma_fib heq _ _ rfl
      right_inv := by
        rintro ⟨p, s⟩
        have hq : ρ.toFun (e p (g p s)).1 = p := (Finset.mem_filter.mp (e p (g p s)).2).2
        exact hsigma_pm hq _ _ rfl }
  let eP' : P'.cells ≃ Σ p : P.cells, Fin (m p) := e_sub.trans e_fib
  let πP : P'.Refines P :=
    { toFun := fun c ↦ ρ.toFun (πQ.toFun c), subset := fun c ↦ (πQ.subset c).trans (ρ.subset _) }
  refine ⟨P', eP', πP, πQ, fun a ↦ ?_,
    fun c ↦ by dsimp only [πP, eP', Equiv.trans_apply, e_fib]; rw [hπQ c]; rfl, fun c ↦ ?_⟩
  · rw [show eP'.symm a = e_sub.symm (e_fib.symm a) from rfl, hsymm_sub, hpart_meas]
    exact hw_congr (Finset.mem_filter.mp (e a.1 (g a.1 a.2)).2).2 _ a.2 rfl
  · rw [hπQ c]
    have hidx : g (ρ.toFun (e_sub c).1) (e_sub c).2.1 = idxQ (e_sub c).1 := (e_sub c).2.2
    change (e_sub c).1 = (e (ρ.toFun (e_sub c).1) (g (ρ.toFun (e_sub c).1) (e_sub c).2.1)).1
    rw [hidx]; dsimp only [idxQ]; rw [Equiv.apply_symm_apply]

end AkinUniqueness

end Papers.arxiv_2501_17098
