module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.FaceGroup

/-!
# Intrinsic Combinatorial Description of the Face Group

This module formalizes Section 5 (lines 1037–1085) of Lupton, Scoville, and Staecker
(`arXiv:2503.23651v2`) under standard Lean axioms: combinatorial edge loops and the edge group of a
based simplicial complex `(X, x₀)`, intrinsic face spheres as coherent sequences of edge loops, the
elementary row-repetition, column-repetition, and four-square interior vertex ("spider") moves,
the single-vertex spider-move decomposition of contiguity between face spheres, the equivalence
between the intrinsic move relation and extension-contiguity equivalence, and the resulting group
isomorphism `IntrinsicFaceGroup X x₀ ≃* FaceGroup X x₀`.

## Main declarations

- `Papers.arxiv_2503_23651.EdgeLoop`, `Papers.arxiv_2503_23651.EdgeLoop.equivBasedIntervalMap`,
  `Papers.arxiv_2503_23651.EdgeLoopMove`, `Papers.arxiv_2503_23651.EdgeLoopEquiv`,
  `Papers.arxiv_2503_23651.EdgeGroup`:
  combinatorial edge loops in `(X, x₀)`, their correspondence with based simplicial interval maps
  `(I_m, ∂I_m) → (X, x₀)`, elementary vertex repetition and triangle replacement moves, and the
  edge group quotient.
- `Papers.arxiv_2503_23651.IntrinsicFaceSphere`,
  `Papers.arxiv_2503_23651.intrinsicFaceSphereEquiv`:
  intrinsic face spheres `(l^0, …, l^n)` and their canonical bijection with `FaceSphere X x₀ m n`.
- `Papers.arxiv_2503_23651.IntrinsicMove`, `Papers.arxiv_2503_23651.IntrinsicEquiv`,
  `Papers.arxiv_2503_23651.intrinsicEquiv_iff_extContiguityEquiv`:
  elementary row-repetition, column-repetition, and four-square interior replacement ("spider")
  moves and their exact equivalence with `ExtContiguityEquiv`.
- `Papers.arxiv_2503_23651.IntrinsicFaceGroup`,
  `Papers.arxiv_2503_23651.instCommGroupIntrinsicFaceGroup`,
  `Papers.arxiv_2503_23651.intrinsicFaceGroupMulEquiv`:
  the intrinsic face group, its abelian group structure, and its canonical multiplicative
  isomorphism with `FaceGroup X x₀`.

## Source correspondence

- `\label{sec: combinatorial face group}` — edge loops and edge group
  (`main.tex`, lines 1042–1049):
  `EdgeLoop`, `EdgeLoop.const`, `EdgeLoop.repeatVertex`, `EdgeLoop.equivBasedIntervalMap`,
  `EdgeLoopMove`, `EdgeLoopEquiv`, `EdgeGroup`.
- `\label{sec: combinatorial face group}` — intrinsic face spheres and intrinsic face group
  (`main.tex`, lines 1051–1085):
  `IntrinsicFaceSphere`, `intrinsicFaceSphereEquiv`, `IntrinsicMove`, `IntrinsicEquiv`,
  `intrinsicEquiv_of_areContiguous`, `intrinsicEquiv_iff_extContiguityEquiv`,
  `IntrinsicFaceGroup`, `instCommGroupIntrinsicFaceGroup`, `intrinsicFaceGroupMulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Combinatorial Edge Loops and the Edge Group -/

/-- A combinatorial **edge loop** of length `m` in a based abstract simplicial complex `(X, x₀)`:
a vertex sequence `(v_0, …, v_m)` with `v_0 = v_m = x₀` such that every consecutive pair
`{v_i, v_{i + 1}}` is a face of `X`. -/
structure EdgeLoop {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (m : ℕ) where
  /-- The underlying vertex sequence `Fin (m + 1) → ι`. -/
  toFun : Fin (m + 1) → ι
  /-- Initial endpoint equals `x₀`. -/
  apply_zero : toFun 0 = x₀
  /-- Terminal endpoint equals `x₀`. -/
  apply_last : toFun (Fin.last m) = x₀
  /-- Every adjacent pair `{v_i, v_{i + 1}}` is a face of `X`. -/
  edge_mem : ∀ i : Fin m, ({toFun i.castSucc, toFun i.succ} : Finset ι) ∈ X

namespace EdgeLoop

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m : ℕ}

/-- View an `EdgeLoop` as a function `Fin (m + 1) → ι`. -/
instance instFunLike : FunLike (EdgeLoop X x₀ m) (Fin (m + 1)) ι where
  coe l := l.toFun
  coe_injective l₁ l₂ h := by cases l₁; cases l₂; congr

@[ext]
theorem ext {l₁ l₂ : EdgeLoop X x₀ m} (h : ∀ i, l₁ i = l₂ i) : l₁ = l₂ :=
  DFunLike.ext l₁ l₂ h

@[simp]
theorem toFun_eq_coe (l : EdgeLoop X x₀ m) : l.toFun = ⇑l := by rfl

@[simp, grind =]
theorem coe_mk (f : Fin (m + 1) → ι) (h₀ : f 0 = x₀) (hlast : f (Fin.last m) = x₀)
    (hedge : ∀ i : Fin m, ({f i.castSucc, f i.succ} : Finset ι) ∈ X) :
    ⇑(EdgeLoop.mk f h₀ hlast hedge : EdgeLoop X x₀ m) = f := by rfl

@[simp, grind =]
theorem zero_apply (l : EdgeLoop X x₀ m) : l 0 = x₀ := l.apply_zero

@[simp, grind =]
theorem last_apply (l : EdgeLoop X x₀ m) : l (Fin.last m) = x₀ := l.apply_last

/-- Every consecutive pair `{l i, l (i + 1)}` is a face of `X`. -/
theorem step_mem (l : EdgeLoop X x₀ m) (i : Fin m) :
    ({l i.castSucc, l i.succ} : Finset ι) ∈ X := l.edge_mem i

/-- The constant edge loop `(x₀, …, x₀)` of length `m` at the basepoint `x₀`. -/
def const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m : ℕ) : EdgeLoop X x₀ m where
  toFun _ := x₀
  apply_zero := rfl
  apply_last := rfl
  edge_mem _ := by
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self x₀)]
    exact X.singleton_mem x₀

@[simp]
theorem coe_const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m : ℕ) :
    ⇑(const X x₀ m) = fun _ ↦ x₀ := by rfl

@[simp, grind =]
theorem const_apply (X : AbstractSimplicialComplex ι) (x₀ : ι) (m : ℕ) (i : Fin (m + 1)) :
    const X x₀ m i = x₀ := by rfl

/-- Every edge loop of length `0` equals the constant loop `const X x₀ 0`. -/
theorem eq_const_of_zero (l : EdgeLoop X x₀ 0) : l = const X x₀ 0 := by
  ext i
  rw [Fin.eq_zero i, zero_apply, const_apply]

/-- View an `EdgeLoop` as a simplicial map `(intervalAsc m) → X`. -/
def toSimplicialMap (l : EdgeLoop X x₀ m) :
    SimplicialMap (intervalAsc m).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex
    where
  toFun := l
  map_face' σ hσ := by
    obtain ⟨hne, hstep⟩ := mem_intervalAsc.mp hσ
    let a : Fin (m + 1) := σ.min' hne
    by_cases ha : a.val < m
    · let i : Fin m := ⟨a.val, ha⟩
      have hsub : σ.image l ⊆ {l i.castSucc, l i.succ} := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hle : a.val ≤ x.val := Fin.le_def.mp (σ.min'_le x hx)
        have hhi : x.val ≤ a.val + 1 := (hstep x hx a (σ.min'_mem hne)).1
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases (show x.val = a.val ∨ x.val = a.val + 1 by omega) with h | h
        · exact Or.inl (congrArg l (Fin.ext h))
        · exact Or.inr (congrArg l (Fin.ext h))
      exact (X.isRelLowerSet_faces (l.step_mem i)).2 hsub (hne.image l)
    · have ham : a.val = m := by have := a.isLt; omega
      have hsub : σ.image l ⊆ {l a} := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hle : a.val ≤ x.val := Fin.le_def.mp (σ.min'_le x hx)
        have hlt := x.isLt
        exact Finset.mem_singleton.mpr (congrArg l (Fin.ext (by omega)))
      exact (X.isRelLowerSet_faces (X.singleton_mem (l a))).2 hsub (hne.image l)

@[simp]
theorem coe_toSimplicialMap (l : EdgeLoop X x₀ m) : ⇑l.toSimplicialMap = ⇑l := by rfl

@[simp, grind =]
theorem toSimplicialMap_apply (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) :
    l.toSimplicialMap i = l i := by rfl

/-- The simplicial map associated to an `EdgeLoop` maps `intervalBoundary m` into `ofVertex x₀`. -/
theorem mapsSubcomplex_intervalBoundary (l : EdgeLoop X x₀ m) :
    l.toSimplicialMap.MapsSubcomplex (intervalBoundary m) (ofVertex x₀) := by
  rw [SimplicialMap.mapsSubcomplex_iff]
  intro σ hσ
  rcases mem_intervalBoundary.mp hσ with rfl | rfl <;>
    simp [Finset.image_singleton]

/-- Build an `EdgeLoop` from a based simplicial map `(intervalAsc m, intervalBoundary m) → (X, x₀)`.
-/
def ofBasedIntervalMap
    (φ : SimplicialMap
      (intervalAsc m).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hφ : φ.MapsSubcomplex (intervalBoundary m) (ofVertex x₀)) :
    EdgeLoop X x₀ m where
  toFun := φ
  apply_zero := by
    have h := mem_ofVertex_iff.mp (hφ.map_face (mem_intervalBoundary.mpr (Or.inl rfl)))
    rwa [Finset.image_singleton, Finset.singleton_inj] at h
  apply_last := by
    have h := mem_ofVertex_iff.mp (hφ.map_face (mem_intervalBoundary.mpr (Or.inr rfl)))
    rwa [Finset.image_singleton, Finset.singleton_inj] at h
  edge_mem i := by
    have h := φ.map_face (step_mem_intervalAsc i)
    rwa [Finset.image_insert, Finset.image_singleton] at h

@[simp, grind =]
theorem ofBasedIntervalMap_apply
    (φ : SimplicialMap
      (intervalAsc m).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hφ : φ.MapsSubcomplex (intervalBoundary m) (ofVertex x₀)) (i : Fin (m + 1)) :
    ofBasedIntervalMap φ hφ i = φ i := by rfl

/-- Canonical equivalence between combinatorial edge loops of length `m` in `(X, x₀)` and based
simplicial maps `(intervalAsc m, intervalBoundary m) → (X, x₀)`. -/
def equivBasedIntervalMap :
    EdgeLoop X x₀ m ≃
      { φ : SimplicialMap
          (intervalAsc m).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex //
        φ.MapsSubcomplex (intervalBoundary m) (ofVertex x₀) } where
  toFun l := ⟨l.toSimplicialMap, l.mapsSubcomplex_intervalBoundary⟩
  invFun φ := ofBasedIntervalMap φ.1 φ.2
  left_inv l := by ext i; rfl
  right_inv φ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)

@[simp]
theorem equivBasedIntervalMap_apply_val (l : EdgeLoop X x₀ m) :
    (equivBasedIntervalMap l).1 = l.toSimplicialMap := by rfl

@[simp]
theorem equivBasedIntervalMap_symm_apply
    (φ : { φ : SimplicialMap
        (intervalAsc m).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex //
      φ.MapsSubcomplex (intervalBoundary m) (ofVertex x₀) })
    (i : Fin (m + 1)) :
    equivBasedIntervalMap.symm φ i = φ.1 i := by rfl

/-- Repeat the `i`-th vertex of an edge loop `l` (`l ∘ intervalShrink m i`). -/
def repeatVertex (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) : EdgeLoop X x₀ (m + 1) where
  toFun := l ∘ intervalShrink m i
  apply_zero := by simp
  apply_last := by simp
  edge_mem k := by
    dsimp only [Function.comp_apply]
    by_cases hk₁ : k.val + 1 ≤ i.val
    · have hklt : k.val < m := by have := i.isLt; omega
      let k₀ : Fin m := ⟨k.val, hklt⟩
      have hc : intervalShrink m i k.castSucc = k₀.castSucc := by
        apply Fin.ext; rw [val_intervalShrink_apply, Fin.val_castSucc, Fin.val_castSucc]
        dsimp only [k₀]; split_ifs <;> omega
      have hs : intervalShrink m i k.succ = k₀.succ := by
        apply Fin.ext; rw [val_intervalShrink_apply, Fin.val_succ, Fin.val_succ]
        dsimp only [k₀]; split_ifs; omega
      rw [hc, hs]
      exact l.step_mem k₀
    · by_cases hk₂ : k.val ≤ i.val
      · have hc : intervalShrink m i k.castSucc = i := by
          apply Fin.ext; rw [val_intervalShrink_apply, Fin.val_castSucc]; split_ifs; omega
        have hs : intervalShrink m i k.succ = i := by
          apply Fin.ext; rw [val_intervalShrink_apply, Fin.val_succ]; split_ifs; omega
        rw [hc, hs, Finset.insert_eq_of_mem (Finset.mem_singleton_self (l i))]
        exact X.singleton_mem (l i)
      · have hklt : k.val - 1 < m := by have := k.isLt; omega
        let k₀ : Fin m := ⟨k.val - 1, hklt⟩
        have hc : intervalShrink m i k.castSucc = k₀.castSucc := by
          apply Fin.ext; rw [val_intervalShrink_apply, Fin.val_castSucc, Fin.val_castSucc]
          dsimp only [k₀]; split_ifs; omega
        have hs : intervalShrink m i k.succ = k₀.succ := by
          apply Fin.ext; rw [val_intervalShrink_apply, Fin.val_succ, Fin.val_succ]
          dsimp only [k₀]; split_ifs; omega
        rw [hc, hs]
        exact l.step_mem k₀

@[simp]
theorem coe_repeatVertex (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) :
    ⇑(l.repeatVertex i) = l ∘ intervalShrink m i := by rfl

@[simp, grind =]
theorem repeatVertex_apply (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) (k : Fin (m + 2)) :
    l.repeatVertex i k = l (intervalShrink m i k) := by rfl

@[simp]
theorem const_repeatVertex (X : AbstractSimplicialComplex ι) (x₀ : ι) (m : ℕ)
    (i : Fin (m + 1)) :
    (const X x₀ m).repeatVertex i = const X x₀ (m + 1) := by
  ext k; simp

/-- Replace the `i`-th interior vertex of an edge loop `l` (`0 < i < m`) by a vertex `v'` whenever
`{l_{i - 1}, l_i, v'}` and `{l_i, v', l_{i + 1}}` are simplices of `X`. -/
def replaceInterior (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) (hi₀ : 0 < i.val) (him : i.val < m)
    (v' : ι)
    (hleft : ({l ⟨i.val - 1, by omega⟩, l i, v'} : Finset ι) ∈ X)
    (hright : ({l i, v', l ⟨i.val + 1, by omega⟩} : Finset ι) ∈ X) :
    EdgeLoop X x₀ m where
  toFun k := if k = i then v' else l k
  apply_zero := by
    split_ifs with h
    · exfalso; simp [← h] at hi₀
    · exact l.apply_zero
  apply_last := by
    split_ifs with h
    · exfalso; simp [← h] at him
    · exact l.apply_last
  edge_mem k := by
    by_cases h₁ : k.castSucc = i <;> by_cases h₂ : k.succ = i <;>
      simp only [h₁, h₂, ↓reduceIte]
    · exfalso
      have := congrArg Fin.val h₁; have := congrArg Fin.val h₂
      simp at *; omega
    · have hk_next : k.succ = ⟨i.val + 1, by omega⟩ := by
        apply Fin.ext; have := congrArg Fin.val h₁; simp at *; omega
      rw [hk_next]
      refine (X.isRelLowerSet_faces hright).2 ?_ (Finset.insert_nonempty _ _)
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
    · have hk_prev : k.castSucc = ⟨i.val - 1, by omega⟩ := by
        apply Fin.ext; have := congrArg Fin.val h₂; simp at *; omega
      rw [hk_prev]
      refine (X.isRelLowerSet_faces hleft).2 ?_ (Finset.insert_nonempty _ _)
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
    · exact l.step_mem k

@[simp, grind =]
theorem replaceInterior_apply (l : EdgeLoop X x₀ m) (i : Fin (m + 1))
    (hi₀ : 0 < i.val) (him : i.val < m) (v' : ι)
    (hleft : ({l ⟨i.val - 1, by omega⟩, l i, v'} : Finset ι) ∈ X)
    (hright : ({l i, v', l ⟨i.val + 1, by omega⟩} : Finset ι) ∈ X) (k : Fin (m + 1)) :
    l.replaceInterior i hi₀ him v' hleft hright k = if k = i then v' else l k := by rfl

/-- Reverse an edge loop `l` via `i ↦ l (m - i)`. -/
def reverse (l : EdgeLoop X x₀ m) : EdgeLoop X x₀ m where
  toFun i := l ⟨m - i.val, by omega⟩
  apply_zero := by
    rw [show (⟨m - (0 : Fin (m + 1)).val, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp)]
    exact l.apply_last
  apply_last := by
    rw [show (⟨m - (Fin.last m).val, _⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp)]
    exact l.apply_zero
  edge_mem i := by
    let i' : Fin m := ⟨m - 1 - i.val, by omega⟩
    have h₁ : (⟨m - i.castSucc.val, by omega⟩ : Fin (m + 1)) = i'.succ :=
      Fin.ext (by simp [i']; omega)
    have h₂ : (⟨m - i.succ.val, by omega⟩ : Fin (m + 1)) = i'.castSucc :=
      Fin.ext (by simp [i']; omega)
    rw [h₁, h₂, Finset.pair_comm]
    exact l.step_mem i'

@[simp, grind =]
theorem reverse_apply (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) :
    l.reverse i = l ⟨m - i.val, by omega⟩ := by rfl

@[simp]
theorem const_reverse (X : AbstractSimplicialComplex ι) (x₀ : ι) (m : ℕ) :
    (const X x₀ m).reverse = const X x₀ m := by ext i; simp

end EdgeLoop

/-- Sigma type of combinatorial edge loops of all lengths in `(X, x₀)`. -/
abbrev SigmaEdgeLoop {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι) :=
  Σ m : ℕ, EdgeLoop X x₀ m

/-- Elementary generating moves on combinatorial edge loops in `(X, x₀)`:
(i) repeating a vertex (`repeatVertex`) and
(ii) replacing an interior vertex `v_i` by `v'_i` across two triangles `{v_{i-1}, v_i, v'_i}` and
`{v_i, v'_i, v_{i+1}}` (`replaceVertex`). -/
inductive EdgeLoopMove {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    SigmaEdgeLoop X x₀ → SigmaEdgeLoop X x₀ → Prop
  | repeatVertex {m : ℕ} (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) :
      EdgeLoopMove X x₀ ⟨m, l⟩ ⟨m + 1, l.repeatVertex i⟩
  | replaceVertex {m : ℕ} (l l' : EdgeLoop X x₀ m) (i : Fin (m + 1))
      (hi₀ : 0 < i.val) (him : i.val < m)
      (hagree : ∀ k : Fin (m + 1), k ≠ i → l' k = l k)
      (hleft : ({l ⟨i.val - 1, by omega⟩, l i, l' i} : Finset ι) ∈ X)
      (hright : ({l i, l' i, l ⟨i.val + 1, by omega⟩} : Finset ι) ∈ X) :
      EdgeLoopMove X x₀ ⟨m, l⟩ ⟨m, l'⟩

/-- Convenience constructor for `EdgeLoopMove.replaceVertex` using `EdgeLoop.replaceInterior`. -/
theorem EdgeLoopMove.of_replaceInterior {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m : ℕ}
    (l : EdgeLoop X x₀ m) (i : Fin (m + 1)) (hi₀ : 0 < i.val) (him : i.val < m) (v' : ι)
    (hleft : ({l ⟨i.val - 1, by omega⟩, l i, v'} : Finset ι) ∈ X)
    (hright : ({l i, v', l ⟨i.val + 1, by omega⟩} : Finset ι) ∈ X) :
    EdgeLoopMove X x₀ ⟨m, l⟩ ⟨m, l.replaceInterior i hi₀ him v' hleft hright⟩ :=
  EdgeLoopMove.replaceVertex l (l.replaceInterior i hi₀ him v' hleft hright) i hi₀ him
    (fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim)
    (by simpa using hleft)
    (by simpa using hright)

/-- Equivalence relation on edge loops generated by `EdgeLoopMove`. -/
def EdgeLoopEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} :
    SigmaEdgeLoop X x₀ → SigmaEdgeLoop X x₀ → Prop :=
  Relation.EqvGen (EdgeLoopMove X x₀)

theorem edgeLoopEquiv_def {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {a b : SigmaEdgeLoop X x₀} :
    EdgeLoopEquiv a b ↔ Relation.EqvGen (EdgeLoopMove X x₀) a b := by rfl

/-- Setoid of combinatorial edge loops under `EdgeLoopEquiv`. -/
def edgeLoopSetoid {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) : Setoid (SigmaEdgeLoop X x₀) where
  r := EdgeLoopEquiv
  iseqv := Relation.EqvGen.is_equivalence _

/-- The **edge group** carrier of `(X, x₀)` as the quotient of all combinatorial edge loops modulo
`EdgeLoopEquiv`. -/
def EdgeGroup {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι) : Type _ :=
  Quotient (edgeLoopSetoid X x₀)

/-- Equivalence class `[l] ∈ EdgeGroup X x₀` of an edge loop `l : EdgeLoop X x₀ m`. -/
def EdgeGroup.mk {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m : ℕ} (l : EdgeLoop X x₀ m) : EdgeGroup X x₀ :=
  Quotient.mk (edgeLoopSetoid X x₀) ⟨m, l⟩

@[simp]
theorem EdgeGroup.mk_eq_mk_iff {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m₁ m₂ : ℕ}
    {l₁ : EdgeLoop X x₀ m₁} {l₂ : EdgeLoop X x₀ m₂} :
    EdgeGroup.mk l₁ = EdgeGroup.mk l₂ ↔ EdgeLoopEquiv ⟨m₁, l₁⟩ ⟨m₂, l₂⟩ :=
  Quotient.eq (r := edgeLoopSetoid X x₀)

/-! ### 2. Intrinsic Face Spheres and Canonical Bijection with `FaceSphere` -/

/-- An **intrinsic face sphere** ("face sphere (bis)") of dimensions `m × n` in `(X, x₀)`: a
sequence `(l^0, …, l^n)` of `n + 1` edge loops of length `m` in `(X, x₀)` such that `l^0` and `l^n`
are constant at `x₀` and every `2 × 2` square `{v^j_i, v^j_{i+1}, v^{j+1}_i, v^{j+1}_{i+1}}` is a
simplex of `X`. -/
structure IntrinsicFaceSphere {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) where
  /-- The `j`-th horizontal row edge loop `l^j` (`0 ≤ j ≤ n`). -/
  row : Fin (n + 1) → EdgeLoop X x₀ m
  /-- The bottom row `l^0` is the constant loop at `x₀`. -/
  row_zero : row 0 = EdgeLoop.const X x₀ m
  /-- The top row `l^n` is the constant loop at `x₀`. -/
  row_last : row (Fin.last n) = EdgeLoop.const X x₀ m
  /-- Every adjacent `2 × 2` vertex square between rows `j` and `j + 1` is a face of `X`. -/
  square_mem : ∀ (i : Fin m) (j : Fin n),
    ({row j.castSucc i.castSucc, row j.castSucc i.succ,
      row j.succ i.castSucc, row j.succ i.succ} : Finset ι) ∈ X

namespace IntrinsicFaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}

/-- Two intrinsic face spheres are equal iff all row loops agree entrywise. -/
@[ext]
theorem ext {s₁ s₂ : IntrinsicFaceSphere X x₀ m n}
    (h : ∀ (j : Fin (n + 1)) (i : Fin (m + 1)), s₁.row j i = s₂.row j i) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext j; exact EdgeLoop.ext (h j)

/-- Row-level extensionality for `IntrinsicFaceSphere`. -/
theorem ext_row {s₁ s₂ : IntrinsicFaceSphere X x₀ m n}
    (h : ∀ j : Fin (n + 1), s₁.row j = s₂.row j) : s₁ = s₂ :=
  ext fun j i ↦ congrArg (fun l : EdgeLoop X x₀ m ↦ l i) (h j)

@[simp, grind =]
theorem row_zero_apply (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1)) :
    s.row 0 i = x₀ := by
  rw [s.row_zero, EdgeLoop.const_apply]

@[simp, grind =]
theorem row_last_apply (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1)) :
    s.row (Fin.last n) i = x₀ := by
  rw [s.row_last, EdgeLoop.const_apply]

@[grind =]
theorem row_apply_zero (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) :
    s.row j 0 = x₀ := (s.row j).zero_apply

@[grind =]
theorem row_apply_last (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) :
    s.row j (Fin.last m) = x₀ := (s.row j).last_apply

/-- The constant intrinsic face sphere of size `m × n` at `x₀`. -/
def const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    IntrinsicFaceSphere X x₀ m n where
  row _ := EdgeLoop.const X x₀ m
  row_zero := rfl
  row_last := rfl
  square_mem _ _ := by
    simp only [EdgeLoop.const_apply, Finset.insert_eq_of_mem (Finset.mem_singleton_self x₀)]
    exact X.singleton_mem x₀

@[simp]
theorem const_row (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) (j : Fin (n + 1)) :
    (const X x₀ m n).row j = EdgeLoop.const X x₀ m := by rfl

@[grind =]
theorem const_row_apply (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ)
    (j : Fin (n + 1)) (i : Fin (m + 1)) :
    (const X x₀ m n).row j i = x₀ := by rfl

/-- Convert an `IntrinsicFaceSphere` to a `FaceSphere` via `p ↦ s.row p.2 p.1`. -/
def toFaceSphere (s : IntrinsicFaceSphere X x₀ m n) : FaceSphere X x₀ m n :=
  FaceSphere.ofBlocks (fun p ↦ s.row p.2 p.1)
    (fun i j ↦ by
      by_cases hij : i.val < m ∧ j.val < n
      · let i₀ : Fin m := ⟨i.val, hij.1⟩
        let j₀ : Fin n := ⟨j.val, hij.2⟩
        have hi₀ : i = i₀.castSucc := Fin.ext rfl
        have hi₁ : clampSucc m i = i₀.succ := Fin.ext (by simp [i₀]; omega)
        have hj₀ : j = j₀.castSucc := Fin.ext rfl
        have hj₁ : clampSucc n j = j₀.succ := Fin.ext (by simp [j₀]; omega)
        rw [rectUnitBlock_def, hi₁, hj₁, hi₀, hj₀]
        simp only [Finset.image_insert, Finset.image_singleton]
        exact s.square_mem i₀ j₀
      · have hsub : (rectUnitBlock m n i j).image (fun p ↦ s.row p.2 p.1) ⊆ {x₀} := by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          rw [Finset.mem_singleton]
          have him : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
          have hjn : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
          rcases (show i.val = m ∨ j.val = n by omega) with hm | hn
          · have hp₁ : p.1 = Fin.last m := by
              rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;>
                exact Fin.ext (by simp [hm])
            rw [hp₁, s.row_apply_last]
          · have hp₂ : p.2 = Fin.last n := by
              rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;>
                exact Fin.ext (by simp [hn])
            rw [hp₂, s.row_last_apply]
        exact (X.isRelLowerSet_faces (X.singleton_mem x₀)).2 hsub
          ((rectUnitBlock_nonempty m n i j).image _))
    (fun p hp ↦ by
      rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
      · rw [h₁, s.row_apply_zero]
      · rw [h₁, s.row_apply_last]
      · rw [h₂, s.row_zero_apply]
      · rw [h₂, s.row_last_apply])

@[simp, grind =]
theorem toFaceSphere_apply (s : IntrinsicFaceSphere X x₀ m n) (p : Fin (m + 1) × Fin (n + 1)) :
    s.toFaceSphere p = s.row p.2 p.1 :=
  FaceSphere.ofBlocks_apply _ _ _ p

end IntrinsicFaceSphere

/-- Extract the `j`-th horizontal row of a `FaceSphere` as an `EdgeLoop`. -/
def FaceSphere.rowLoop {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m n : ℕ} (f : FaceSphere X x₀ m n) (j : Fin (n + 1)) : EdgeLoop X x₀ m where
  toFun i := f (i, j)
  apply_zero := f.apply_zero_left j
  apply_last := f.apply_last_left j
  edge_mem i := by
    have hmem : ({(i.castSucc, j), (i.succ, j)} : Finset (Fin (m + 1) × Fin (n + 1))) ∈
        rectComplex m n := by
      rw [mem_rectComplex]
      refine ⟨Finset.insert_nonempty _ _, fun p hp q hq ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp <;> omega
    simpa only [Finset.image_insert, Finset.image_singleton] using f.map_face hmem

@[simp, grind =]
theorem FaceSphere.rowLoop_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (j : Fin (n + 1)) (i : Fin (m + 1)) :
    f.rowLoop j i = f (i, j) := by rfl

/-- Convert a `FaceSphere` to an `IntrinsicFaceSphere` row-by-row via `j ↦ (i ↦ f (i, j))`. -/
def FaceSphere.toIntrinsicFaceSphere {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) : IntrinsicFaceSphere X x₀ m n where
  row := f.rowLoop
  row_zero := EdgeLoop.ext fun i ↦ f.apply_zero_right i
  row_last := EdgeLoop.ext fun i ↦ f.apply_last_right i
  square_mem i j := by
    have hmem :
        ({(i.castSucc, j.castSucc), (i.succ, j.castSucc),
          (i.castSucc, j.succ), (i.succ, j.succ)} :
          Finset (Fin (m + 1) × Fin (n + 1))) ∈ rectComplex m n := by
      rw [mem_rectComplex]
      refine ⟨Finset.insert_nonempty _ _, fun p hp q hq ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl <;> simp <;> omega
    simpa only [Finset.image_insert, Finset.image_singleton, FaceSphere.rowLoop_apply] using
      f.map_face hmem

/-- Canonical bijection between `IntrinsicFaceSphere X x₀ m n` and `FaceSphere X x₀ m n`, sending
`s` to `p ↦ s.row p.2 p.1` and `f` to `j ↦ (i ↦ f (i, j))`. -/
def intrinsicFaceSphereEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} :
    IntrinsicFaceSphere X x₀ m n ≃ FaceSphere X x₀ m n where
  toFun := IntrinsicFaceSphere.toFaceSphere
  invFun := FaceSphere.toIntrinsicFaceSphere
  left_inv s := by ext j i; exact s.toFaceSphere_apply (i, j)
  right_inv f := by ext ⟨i, j⟩; exact f.toIntrinsicFaceSphere.toFaceSphere_apply (i, j)

@[simp, grind =]
theorem intrinsicFaceSphereEquiv_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (s : IntrinsicFaceSphere X x₀ m n) (p : Fin (m + 1) × Fin (n + 1)) :
    intrinsicFaceSphereEquiv s p = s.row p.2 p.1 :=
  s.toFaceSphere_apply p

@[simp, grind =]
theorem intrinsicFaceSphereEquiv_symm_row_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (j : Fin (n + 1)) (i : Fin (m + 1)) :
    (intrinsicFaceSphereEquiv.symm f).row j i = f (i, j) := by rfl

@[simp]
theorem intrinsicFaceSphereEquiv_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    intrinsicFaceSphereEquiv (IntrinsicFaceSphere.const X x₀ m n) =
      FaceSphere.const X x₀ m n := by
  ext p; simp

@[simp]
theorem intrinsicFaceSphereEquiv_symm_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    intrinsicFaceSphereEquiv.symm (FaceSphere.const X x₀ m n) =
      IntrinsicFaceSphere.const X x₀ m n := by
  ext j i; simp

/-! ### 3. Operations and Elementary Moves on `IntrinsicFaceSphere` -/

namespace IntrinsicFaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}

/-- Repeat the `j`-th horizontal row of an intrinsic face sphere (`(l^0, …, l^j, l^j, …, l^n)`). -/
def repeatRow (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) :
    IntrinsicFaceSphere X x₀ m (n + 1) where
  row k := s.row (intervalShrink n j k)
  row_zero := by simp [s.row_zero]
  row_last := by simp [s.row_last]
  square_mem i k := by
    have hf := ((intrinsicFaceSphereEquiv s).extend 0 0 j 1).toIntrinsicFaceSphere.square_mem i k
    simpa only [FaceSphere.toIntrinsicFaceSphere, FaceSphere.rowLoop_apply, FaceSphere.extend_apply,
      intervalShrinkIter_zero, SimplicialMap.id_apply, intervalShrinkIter_one,
      intrinsicFaceSphereEquiv_apply] using hf

@[simp]
theorem repeatRow_row (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (s.repeatRow j).row k = s.row (intervalShrink n j k) := by rfl

@[grind =]
theorem repeatRow_row_apply (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1))
    (k : Fin (n + 2)) (i : Fin (m + 1)) :
    (s.repeatRow j).row k i = s.row (intervalShrink n j k) i := by rfl

@[simp]
theorem intrinsicFaceSphereEquiv_repeatRow (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) :
    intrinsicFaceSphereEquiv (s.repeatRow j) = (intrinsicFaceSphereEquiv s).extend 0 0 j 1 := by
  ext ⟨i, k⟩
  rw [intrinsicFaceSphereEquiv_apply, repeatRow_row_apply, FaceSphere.extend_apply,
    intervalShrinkIter_zero, SimplicialMap.id_apply, intervalShrinkIter_one,
    intrinsicFaceSphereEquiv_apply]

/-- Repeat the `i`-th vertical column across every row of an intrinsic face sphere. -/
def repeatCol (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1)) :
    IntrinsicFaceSphere X x₀ (m + 1) n where
  row j := (s.row j).repeatVertex i
  row_zero := by rw [s.row_zero, EdgeLoop.const_repeatVertex]
  row_last := by rw [s.row_last, EdgeLoop.const_repeatVertex]
  square_mem k j := by
    have hf := ((intrinsicFaceSphereEquiv s).extend i 1 0 0).toIntrinsicFaceSphere.square_mem k j
    simpa only [FaceSphere.toIntrinsicFaceSphere, FaceSphere.rowLoop_apply, FaceSphere.extend_apply,
      intervalShrinkIter_one, intervalShrinkIter_zero, SimplicialMap.id_apply,
      intrinsicFaceSphereEquiv_apply, EdgeLoop.repeatVertex_apply] using hf

@[simp]
theorem repeatCol_row (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (s.repeatCol i).row j = (s.row j).repeatVertex i := by rfl

@[grind =]
theorem repeatCol_row_apply (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1))
    (j : Fin (n + 1)) (k : Fin (m + 2)) :
    (s.repeatCol i).row j k = s.row j (intervalShrink m i k) := by rfl

@[simp]
theorem intrinsicFaceSphereEquiv_repeatCol (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1)) :
    intrinsicFaceSphereEquiv (s.repeatCol i) = (intrinsicFaceSphereEquiv s).extend i 1 0 0 := by
  ext ⟨k, j⟩
  rw [intrinsicFaceSphereEquiv_apply, repeatCol_row_apply, FaceSphere.extend_apply,
    intervalShrinkIter_one, intervalShrinkIter_zero, SimplicialMap.id_apply,
    intrinsicFaceSphereEquiv_apply]

/-- Diagonal block product `s₁ · s₂` of intrinsic face spheres matching `FaceSphere.mul`. -/
def mul {r t : ℕ} (s₁ : IntrinsicFaceSphere X x₀ m n) (s₂ : IntrinsicFaceSphere X x₀ r t) :
    IntrinsicFaceSphere X x₀ (m + r + 1) (n + t + 1) :=
  intrinsicFaceSphereEquiv.symm
    ((intrinsicFaceSphereEquiv s₁).mul (intrinsicFaceSphereEquiv s₂))

@[simp]
theorem intrinsicFaceSphereEquiv_mul {r t : ℕ}
    (s₁ : IntrinsicFaceSphere X x₀ m n) (s₂ : IntrinsicFaceSphere X x₀ r t) :
    intrinsicFaceSphereEquiv (s₁.mul s₂) =
      (intrinsicFaceSphereEquiv s₁).mul (intrinsicFaceSphereEquiv s₂) :=
  intrinsicFaceSphereEquiv.apply_symm_apply _

@[simp, grind =]
theorem mul_row_apply {r t : ℕ}
    (s₁ : IntrinsicFaceSphere X x₀ m n) (s₂ : IntrinsicFaceSphere X x₀ r t)
    (j : Fin (n + t + 2)) (i : Fin (m + r + 2)) :
    (s₁.mul s₂).row j i =
      if h₁ : i.val ≤ m ∧ j.val ≤ n then
        s₁.row ⟨j.val, Nat.lt_succ_of_le h₁.2⟩ ⟨i.val, Nat.lt_succ_of_le h₁.1⟩
      else if h₂ : m + 1 ≤ i.val ∧ n + 1 ≤ j.val then
        s₂.row ⟨j.val - (n + 1), by have := j.isLt; omega⟩
          ⟨i.val - (m + 1), by have := i.isLt; omega⟩
      else x₀ := by
  dsimp only [mul]
  rw [intrinsicFaceSphereEquiv_symm_row_apply, FaceSphere.mul_apply]
  split_ifs <;> simp

/-- Horizontal reflection `s̃` reversing each row edge loop, matching `FaceSphere.inv`. -/
def inv (s : IntrinsicFaceSphere X x₀ m n) : IntrinsicFaceSphere X x₀ m n where
  row j := (s.row j).reverse
  row_zero := by rw [s.row_zero, EdgeLoop.const_reverse]
  row_last := by rw [s.row_last, EdgeLoop.const_reverse]
  square_mem i j := by
    let i' : Fin m := ⟨m - 1 - i.val, by omega⟩
    have h₁ : (⟨m - i.castSucc.val, by omega⟩ : Fin (m + 1)) = i'.succ :=
      Fin.ext (by simp [i']; omega)
    have h₂ : (⟨m - i.succ.val, by omega⟩ : Fin (m + 1)) = i'.castSucc :=
      Fin.ext (by simp [i']; omega)
    simp only [EdgeLoop.reverse_apply, h₁, h₂]
    refine (X.isRelLowerSet_faces (s.square_mem i' j)).2 ?_ (Finset.insert_nonempty _ _)
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto

@[simp]
theorem inv_row (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) :
    s.inv.row j = (s.row j).reverse := by rfl

@[grind =]
theorem inv_row_apply (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) (i : Fin (m + 1)) :
    s.inv.row j i = s.row j ⟨m - i.val, by omega⟩ := by rfl

@[simp]
theorem intrinsicFaceSphereEquiv_inv (s : IntrinsicFaceSphere X x₀ m n) :
    intrinsicFaceSphereEquiv s.inv = (intrinsicFaceSphereEquiv s).inv := by
  ext ⟨i, j⟩; simp

end IntrinsicFaceSphere

/-- Sigma type of all intrinsic face spheres across all rectangular dimensions `m, n : ℕ`. -/
abbrev SigmaIntrinsicFaceSphere {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :=
  Σ m n : ℕ, IntrinsicFaceSphere X x₀ m n

/-- Elementary generating moves on `SigmaIntrinsicFaceSphere X x₀`:
- `repeatRow`: move (i) repeating row `j`,
- `repeatCol`: move (ii) repeating column `i` across every row,
- `spider`: move (iii) changing a single strictly interior entry `(i, j)` (`1 ≤ i ≤ m - 1`,
  `1 ≤ j ≤ n - 1`) when all four `5`-element simplices surrounding `(i, j)` belong to `X`. -/
inductive IntrinsicMove {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    SigmaIntrinsicFaceSphere X x₀ → SigmaIntrinsicFaceSphere X x₀ → Prop
  | repeatRow {m n : ℕ} (s : IntrinsicFaceSphere X x₀ m n) (j : Fin (n + 1)) :
      IntrinsicMove X x₀ ⟨m, n, s⟩ ⟨m, n + 1, s.repeatRow j⟩
  | repeatCol {m n : ℕ} (s : IntrinsicFaceSphere X x₀ m n) (i : Fin (m + 1)) :
      IntrinsicMove X x₀ ⟨m, n, s⟩ ⟨m + 1, n, s.repeatCol i⟩
  | spider {m n : ℕ} (s s' : IntrinsicFaceSphere X x₀ m n)
      (i : Fin (m + 1)) (j : Fin (n + 1))
      (hi₁ : 1 ≤ i.val) (him : i.val < m)
      (hj₁ : 1 ≤ j.val) (hjn : j.val < n)
      (hagree : ∀ (i' : Fin (m + 1)) (j' : Fin (n + 1)),
        (i', j') ≠ (i, j) → s'.row j' i' = s.row j' i')
      (hbl : ({s.row ⟨j.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩,
               s.row ⟨j.val - 1, by omega⟩ i,
               s.row j ⟨i.val - 1, by omega⟩,
               s.row j i, s'.row j i} : Finset ι) ∈ X)
      (hbr : ({s.row ⟨j.val - 1, by omega⟩ i,
               s.row ⟨j.val - 1, by omega⟩ ⟨i.val + 1, by omega⟩,
               s.row j i,
               s.row j ⟨i.val + 1, by omega⟩, s'.row j i} : Finset ι) ∈ X)
      (htl : ({s.row j ⟨i.val - 1, by omega⟩,
               s.row j i,
               s.row ⟨j.val + 1, by omega⟩ ⟨i.val - 1, by omega⟩,
               s.row ⟨j.val + 1, by omega⟩ i, s'.row j i} : Finset ι) ∈ X)
      (htr : ({s.row j i,
               s.row j ⟨i.val + 1, by omega⟩,
               s.row ⟨j.val + 1, by omega⟩ i,
               s.row ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩, s'.row j i} : Finset ι) ∈ X) :
      IntrinsicMove X x₀ ⟨m, n, s⟩ ⟨m, n, s'⟩

/-- Equivalence relation on `SigmaIntrinsicFaceSphere X x₀` generated by `IntrinsicMove`. -/
def IntrinsicEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} :
    SigmaIntrinsicFaceSphere X x₀ → SigmaIntrinsicFaceSphere X x₀ → Prop :=
  Relation.EqvGen (IntrinsicMove X x₀)

theorem intrinsicEquiv_def {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {a b : SigmaIntrinsicFaceSphere X x₀} :
    IntrinsicEquiv a b ↔ Relation.EqvGen (IntrinsicMove X x₀) a b := by rfl

namespace IntrinsicEquiv

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

@[simp]
theorem refl (a : SigmaIntrinsicFaceSphere X x₀) : IntrinsicEquiv a a :=
  Relation.EqvGen.refl a

theorem of_move {a b : SigmaIntrinsicFaceSphere X x₀} (h : IntrinsicMove X x₀ a b) :
    IntrinsicEquiv a b :=
  Relation.EqvGen.rel a b h

theorem symm {a b : SigmaIntrinsicFaceSphere X x₀} (h : IntrinsicEquiv a b) :
    IntrinsicEquiv b a :=
  Relation.EqvGen.symm a b h

theorem trans {a b c : SigmaIntrinsicFaceSphere X x₀}
    (h₁ : IntrinsicEquiv a b) (h₂ : IntrinsicEquiv b c) : IntrinsicEquiv a c :=
  Relation.EqvGen.trans a b c h₁ h₂

end IntrinsicEquiv

/-! ### 4. Spider-Move Decomposition and Equivalence with `ExtContiguityEquiv` -/

/-- Any single interior `spider` move between intrinsic face spheres `s` and `s'` yields contiguous
face spheres `(intrinsicFaceSphereEquiv s).AreContiguous (intrinsicFaceSphereEquiv s')`. -/
theorem areContiguous_of_spider {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {s s' : IntrinsicFaceSphere X x₀ m n}
    {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hi₁ : 1 ≤ i.val) (him : i.val < m)
    (hj₁ : 1 ≤ j.val) (hjn : j.val < n)
    (hagree : ∀ (i' : Fin (m + 1)) (j' : Fin (n + 1)),
      (i', j') ≠ (i, j) → s'.row j' i' = s.row j' i')
    (hbl : ({s.row ⟨j.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩,
             s.row ⟨j.val - 1, by omega⟩ i,
             s.row j ⟨i.val - 1, by omega⟩,
             s.row j i, s'.row j i} : Finset ι) ∈ X)
    (hbr : ({s.row ⟨j.val - 1, by omega⟩ i,
             s.row ⟨j.val - 1, by omega⟩ ⟨i.val + 1, by omega⟩,
             s.row j i,
             s.row j ⟨i.val + 1, by omega⟩, s'.row j i} : Finset ι) ∈ X)
    (htl : ({s.row j ⟨i.val - 1, by omega⟩,
             s.row j i,
             s.row ⟨j.val + 1, by omega⟩ ⟨i.val - 1, by omega⟩,
             s.row ⟨j.val + 1, by omega⟩ i, s'.row j i} : Finset ι) ∈ X)
    (htr : ({s.row j i,
             s.row j ⟨i.val + 1, by omega⟩,
             s.row ⟨j.val + 1, by omega⟩ i,
             s.row ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩, s'.row j i} : Finset ι) ∈ X) :
    (intrinsicFaceSphereEquiv s).AreContiguous (intrinsicFaceSphereEquiv s') := by
  let f := intrinsicFaceSphereEquiv s
  let f' := intrinsicFaceSphereEquiv s'
  let iPrev : Fin (m + 1) := ⟨i.val - 1, by omega⟩
  let jPrev : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  rw [FaceSphere.areContiguous_iff_rectUnitBlock]
  intro a b
  by_cases hmem : (i, j) ∈ rectUnitBlock m n a b
  · have ham : a.val < m := by
      by_contra hge
      have haeq : a.val = m := by have := a.isLt; omega
      rcases mem_rectUnitBlock.mp hmem with h | h | h | h <;>
        (have := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.1.val) h
         simp only [val_clampSucc, haeq] at this; omega)
    have hbn : b.val < n := by
      by_contra hge
      have hbeq : b.val = n := by have := b.isLt; omega
      rcases mem_rectUnitBlock.mp hmem with h | h | h | h <;>
        (have := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.2.val) h
         simp only [val_clampSucc, hbeq] at this; omega)
    have hca_val : (clampSucc m a).val = a.val + 1 :=
      (val_clampSucc m a).trans (Nat.min_eq_left ham)
    have hcb_val : (clampSucc n b).val = b.val + 1 :=
      (val_clampSucc n b).trans (Nat.min_eq_left hbn)
    have ha_cases : a = iPrev ∨ a = i := by
      rcases mem_rectUnitBlock.mp hmem with h | h | h | h
      · exact Or.inr (congrArg Prod.fst h).symm
      · left; apply Fin.ext
        have := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.1.val) h
        dsimp only [iPrev] at this ⊢; rw [hca_val] at this; omega
      · exact Or.inr (congrArg Prod.fst h).symm
      · left; apply Fin.ext
        have := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.1.val) h
        dsimp only [iPrev] at this ⊢; rw [hca_val] at this; omega
    have hb_cases : b = jPrev ∨ b = j := by
      rcases mem_rectUnitBlock.mp hmem with h | h | h | h
      · exact Or.inr (congrArg Prod.snd h).symm
      · exact Or.inr (congrArg Prod.snd h).symm
      · left; apply Fin.ext
        have := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.2.val) h
        dsimp only [jPrev] at this ⊢; rw [hcb_val] at this; omega
      · left; apply Fin.ext
        have := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.2.val) h
        dsimp only [jPrev] at this ⊢; rw [hcb_val] at this; omega
    have hne : ((rectUnitBlock m n a b).image f ∪ (rectUnitBlock m n a b).image f').Nonempty :=
      ((rectUnitBlock_nonempty m n a b).image f).mono Finset.subset_union_left
    have hsub : (rectUnitBlock m n a b).image f ∪ (rectUnitBlock m n a b).image f' ⊆
        {s.row b a, s.row b (clampSucc m a), s.row (clampSucc n b) a,
         s.row (clampSucc n b) (clampSucc m a), s'.row j i} := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
        rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;> simp [f]
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
        by_cases hpij : p = (i, j)
        · subst hpij; simp [f']
        · have heq : f' p = f p :=
            (intrinsicFaceSphereEquiv_apply s' p).trans
              ((hagree p.1 p.2 hpij).trans (intrinsicFaceSphereEquiv_apply s p).symm)
          rw [heq]
          rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;> simp [f]
    rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
    · have hca : clampSucc m iPrev = i := Fin.ext (by simp [iPrev]; omega)
      have hcb : clampSucc n jPrev = j := Fin.ext (by simp [jPrev]; omega)
      rw [ha, hb] at hsub hne ⊢
      rw [hca, hcb] at hsub
      exact (X.isRelLowerSet_faces hbl).2 hsub hne
    · have hca : clampSucc m iPrev = i := Fin.ext (by simp [iPrev]; omega)
      have hcb : clampSucc n j = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [ha, hb] at hsub hne ⊢
      rw [hca, hcb] at hsub
      exact (X.isRelLowerSet_faces htl).2 hsub hne
    · have hca : clampSucc m i = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp; omega)
      have hcb : clampSucc n jPrev = j := Fin.ext (by simp [jPrev]; omega)
      rw [ha, hb] at hsub hne ⊢
      rw [hca, hcb] at hsub
      exact (X.isRelLowerSet_faces hbr).2 hsub hne
    · have hca : clampSucc m i = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp; omega)
      have hcb : clampSucc n j = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [ha, hb] at hsub hne ⊢
      rw [hca, hcb] at hsub
      exact (X.isRelLowerSet_faces htr).2 hsub hne
  · have heq : (rectUnitBlock m n a b).image f' = (rectUnitBlock m n a b).image f :=
      Finset.image_congr fun p hp ↦
        (intrinsicFaceSphereEquiv_apply s' p).trans
          ((hagree p.1 p.2 (fun hpij ↦ hmem (hpij ▸ hp))).trans
            (intrinsicFaceSphereEquiv_apply s p).symm)
    rw [heq, Finset.union_idempotent]
    exact f.map_face (rectUnitBlock_mem_rectComplex m n a b)

/-- Every elementary `IntrinsicMove` induces `ExtContiguityEquiv` on the corresponding
`FaceSphere`s. -/
theorem IntrinsicMove.extContiguityEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {a b : SigmaIntrinsicFaceSphere X x₀} (h : IntrinsicMove X x₀ a b) :
    ExtContiguityEquiv (intrinsicFaceSphereEquiv a.2.2) (intrinsicFaceSphereEquiv b.2.2) := by
  cases h with
  | repeatRow s j =>
    rw [IntrinsicFaceSphere.intrinsicFaceSphereEquiv_repeatRow]
    exact (ExtContiguityEquiv.of_extend (intrinsicFaceSphereEquiv s) 0 0 j 1).symm
  | repeatCol s i =>
    rw [IntrinsicFaceSphere.intrinsicFaceSphereEquiv_repeatCol]
    exact (ExtContiguityEquiv.of_extend (intrinsicFaceSphereEquiv s) i 1 0 0).symm
  | spider s s' i j hi₁ him hj₁ hjn hagree hbl hbr htl htr =>
    exact ExtContiguityEquiv.of_areContiguous
      (areContiguous_of_spider hi₁ him hj₁ hjn hagree hbl hbr htl htr)

private def faceSphereDiffFinset {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f g : FaceSphere X x₀ m n) : Finset (Fin (m + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p ↦ f p ≠ g p

private theorem interior_of_apply_ne {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {f g : FaceSphere X x₀ m n} {p : Fin (m + 1) × Fin (n + 1)} (hne : f p ≠ g p) :
    1 ≤ p.1.val ∧ p.1.val < m ∧ 1 ≤ p.2.val ∧ p.2.val < n := by
  have hnotbd : p ∉ (rectBoundary m n).vertices := fun hbd ↦
    hne ((f.map_boundary hbd).trans (g.map_boundary hbd).symm)
  rw [mem_vertices_rectBoundary] at hnotbd
  push Not at hnotbd
  obtain ⟨⟨hi₀, him⟩, ⟨hj₀, hjn⟩⟩ := hnotbd
  have hi₀' : p.1.val ≠ 0 := fun h ↦ hi₀ (Fin.ext h)
  have him' : p.1.val ≠ m := fun h ↦ him (Fin.ext h)
  have hj₀' : p.2.val ≠ 0 := fun h ↦ hj₀ (Fin.ext h)
  have hjn' : p.2.val ≠ n := fun h ↦ hjn (Fin.ext h)
  have := p.1.isLt; have := p.2.isLt
  omega

private theorem five_subset_block_union {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {f g : FaceSphere X x₀ m n} (hfg : f.AreContiguous g)
    (a : Fin (m + 1)) (b : Fin (n + 1)) (ham : a.val < m) (hbn : b.val < n)
    (p₀ : Fin (m + 1) × Fin (n + 1))
    (hp₀ : p₀ ∈ rectUnitBlock m n a b) :
    ({f (a, b),
      f (⟨a.val + 1, by omega⟩, b),
      f (a, ⟨b.val + 1, by omega⟩),
      f (⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩),
      g p₀} : Finset ι) ∈ X := by
  have hunion := FaceSphere.areContiguous_iff_rectUnitBlock.mp hfg a b
  have hca : clampSucc m a = ⟨a.val + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hcb : clampSucc n b = ⟨b.val + 1, by omega⟩ := Fin.ext (by simp; omega)
  refine (X.isRelLowerSet_faces hunion).2 ?_ (Finset.insert_nonempty _ _)
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f (mem_rectUnitBlock.mpr (Or.inl rfl)))
  · rw [← hca]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem f (mem_rectUnitBlock.mpr (Or.inr (Or.inl rfl))))
  · rw [← hcb]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem f (mem_rectUnitBlock.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  · rw [← hca, ← hcb]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem f (mem_rectUnitBlock.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g hp₀)

private theorem intrinsicEquiv_of_areContiguous_card {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} :
    ∀ (k : ℕ) (f g : FaceSphere X x₀ m n),
      f.AreContiguous g → (faceSphereDiffFinset f g).card = k →
      IntrinsicEquiv ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
        ⟨m, n, intrinsicFaceSphereEquiv.symm g⟩
  | 0, f, g, _, hcard => by
    have heq : f = g := by
      ext p
      by_contra hne
      have hp : p ∈ faceSphereDiffFinset f g :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
      exact Finset.card_ne_zero_of_mem hp hcard
    subst heq
    exact IntrinsicEquiv.refl _
  | k + 1, f, g, hfg, hcard => by
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < (faceSphereDiffFinset f g).card)
    have hne₀ : f p₀ ≠ g p₀ := (Finset.mem_filter.mp hp₀).2
    obtain ⟨hi₁, him, hj₁, hjn⟩ := interior_of_apply_ne hne₀
    let i := p₀.1
    let j := p₀.2
    let f₁Fun : Fin (m + 1) × Fin (n + 1) → ι := fun p ↦ if p = p₀ then g p₀ else f p
    have hf₁_or : ∀ p, f₁Fun p = f p ∨ f₁Fun p = g p := fun p ↦ by
      dsimp only [f₁Fun]; split_ifs with hp
      · subst hp; exact Or.inr rfl
      · exact Or.inl rfl
    have hblock_sub : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)),
        (rectUnitBlock m n a b).image f₁Fun ⊆
          (rectUnitBlock m n a b).image f ∪ (rectUnitBlock m n a b).image g := by
      intro a b v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      rcases hf₁_or p with h | h <;> rw [h]
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f hp)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g hp)
    let f₁ : FaceSphere X x₀ m n :=
      FaceSphere.ofBlocks f₁Fun
        (fun a b ↦ (X.isRelLowerSet_faces
            (FaceSphere.areContiguous_iff_rectUnitBlock.mp hfg a b)).2
          (hblock_sub a b) ((rectUnitBlock_nonempty m n a b).image f₁Fun))
        (fun p hp ↦ by
          have hpne : p ≠ p₀ := fun heq ↦ by
            subst heq; exact hne₀ ((f.map_boundary hp).trans (g.map_boundary hp).symm)
          dsimp only [f₁Fun]
          rw [ite_eq_right_iff.mpr fun h ↦ (hpne h).elim]
          exact f.map_boundary hp)
    have hf₁g : f₁.AreContiguous g := by
      rw [FaceSphere.areContiguous_iff_rectUnitBlock]
      intro a b
      refine (X.isRelLowerSet_faces (FaceSphere.areContiguous_iff_rectUnitBlock.mp hfg a b)).2 ?_
        (((rectUnitBlock_nonempty m n a b).image f₁).mono Finset.subset_union_left)
      refine Finset.union_subset ?_ Finset.subset_union_right
      simpa only [f₁, FaceSphere.coe_ofBlocks] using hblock_sub a b
    have hmove : IntrinsicMove X x₀
        ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
        ⟨m, n, intrinsicFaceSphereEquiv.symm f₁⟩ := by
      refine IntrinsicMove.spider
        (intrinsicFaceSphereEquiv.symm f) (intrinsicFaceSphereEquiv.symm f₁)
        i j hi₁ him hj₁ hjn
        (fun i' j' hne ↦ ?_) ?_ ?_ ?_ ?_
      · simp only [intrinsicFaceSphereEquiv_symm_row_apply, f₁, FaceSphere.ofBlocks_apply, f₁Fun]
        exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      · simp only [intrinsicFaceSphereEquiv_symm_row_apply, f₁, FaceSphere.ofBlocks_apply, f₁Fun,
          show (i, j) = p₀ from Prod.eta p₀, ↓reduceIte]
        have hbl_mem : p₀ ∈ rectUnitBlock m n ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ := by
          refine mem_rectUnitBlock.mpr (Or.inr (Or.inr (Or.inr ?_)))
          exact Prod.ext (Fin.ext (by simp [i]; omega)) (Fin.ext (by simp [j]; omega))
        simpa only [show (⟨(i.val - 1) + 1, _⟩ : Fin (m + 1)) = i from Fin.ext (by simp; omega),
          show (⟨(j.val - 1) + 1, _⟩ : Fin (n + 1)) = j from Fin.ext (by simp; omega)] using
          five_subset_block_union hfg ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
            (by simp; omega) (by simp; omega) p₀ hbl_mem
      · simp only [intrinsicFaceSphereEquiv_symm_row_apply, f₁, FaceSphere.ofBlocks_apply, f₁Fun,
          show (i, j) = p₀ from Prod.eta p₀, ↓reduceIte]
        have hbr_mem : p₀ ∈ rectUnitBlock m n i ⟨j.val - 1, by omega⟩ := by
          refine mem_rectUnitBlock.mpr (Or.inr (Or.inr (Or.inl ?_)))
          exact Prod.ext rfl (Fin.ext (by simp [j]; omega))
        simpa only [show (⟨(j.val - 1) + 1, _⟩ : Fin (n + 1)) = j from Fin.ext (by simp; omega)]
          using five_subset_block_union hfg i ⟨j.val - 1, by omega⟩
            him (by simp; omega) p₀ hbr_mem
      · simp only [intrinsicFaceSphereEquiv_symm_row_apply, f₁, FaceSphere.ofBlocks_apply, f₁Fun,
          show (i, j) = p₀ from Prod.eta p₀, ↓reduceIte]
        have htl_mem : p₀ ∈ rectUnitBlock m n ⟨i.val - 1, by omega⟩ j := by
          refine mem_rectUnitBlock.mpr (Or.inr (Or.inl ?_))
          exact Prod.ext (Fin.ext (by simp [i]; omega)) rfl
        simpa only [show (⟨(i.val - 1) + 1, _⟩ : Fin (m + 1)) = i from Fin.ext (by simp; omega)]
          using five_subset_block_union hfg ⟨i.val - 1, by omega⟩ j
            (by simp; omega) hjn p₀ htl_mem
      · simp only [intrinsicFaceSphereEquiv_symm_row_apply, f₁, FaceSphere.ofBlocks_apply, f₁Fun,
          show (i, j) = p₀ from Prod.eta p₀, ↓reduceIte]
        have htr_mem : p₀ ∈ rectUnitBlock m n i j :=
          mem_rectUnitBlock.mpr (Or.inl (Prod.eta p₀).symm)
        exact five_subset_block_union hfg i j him hjn p₀ htr_mem
    have hdiff_eq : faceSphereDiffFinset f₁ g = (faceSphereDiffFinset f g).erase p₀ := by
      ext p
      simp only [faceSphereDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, f₁, FaceSphere.ofBlocks_apply, f₁Fun]
      by_cases hp : p = p₀
      · subst hp; simp
      · simp [hp]
    have hcard₁ : (faceSphereDiffFinset f₁ g).card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem hp₀, hcard]
      rfl
    exact (IntrinsicEquiv.of_move hmove).trans
      (intrinsicEquiv_of_areContiguous_card k f₁ g hf₁g hcard₁)

/-- Any contiguity `f.AreContiguous g` between same-sized face spheres decomposes into a finite
sequence of single-vertex `spider` moves (`IntrinsicEquiv`). -/
theorem intrinsicEquiv_of_areContiguous {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) :
    IntrinsicEquiv ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
      ⟨m, n, intrinsicFaceSphereEquiv.symm g⟩ :=
  intrinsicEquiv_of_areContiguous_card (faceSphereDiffFinset f g).card f g h rfl

/-- Any contiguity equivalence `f.ContiguityEquiv g` between same-sized face spheres implies
`IntrinsicEquiv` of the corresponding intrinsic face spheres. -/
theorem intrinsicEquiv_of_contiguityEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    IntrinsicEquiv ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
      ⟨m, n, intrinsicFaceSphereEquiv.symm g⟩ := by
  rw [FaceSphere.contiguityEquiv_def] at h
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (intrinsicEquiv_of_areContiguous hbc)

private theorem trivialExt_succ_left_eq_repeatCol {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (r : ℕ) :
    intrinsicFaceSphereEquiv.symm (f.trivialExt (r + 1) 0) =
      (intrinsicFaceSphereEquiv.symm (f.trivialExt r 0)).repeatCol (Fin.last (m + r)) := by
  apply intrinsicFaceSphereEquiv.injective
  rw [IntrinsicFaceSphere.intrinsicFaceSphereEquiv_repeatCol,
    intrinsicFaceSphereEquiv.apply_symm_apply, intrinsicFaceSphereEquiv.apply_symm_apply]
  ext p
  rw [FaceSphere.extend_apply, FaceSphere.trivialExt_def, FaceSphere.extend_apply,
    FaceSphere.trivialExt_def, FaceSphere.extend_apply]
  simp only [intervalShrinkIter_zero, SimplicialMap.id_apply]
  apply congrArg f
  refine Prod.ext (Fin.ext ?_) rfl
  simpa [val_intervalShrinkIter_last_apply] using
    congrArg Fin.val (intervalShrinkIter_last_comp_last_apply m r 1 p.1).symm

private theorem trivialExt_succ_right_eq_repeatRow {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (r s : ℕ) :
    intrinsicFaceSphereEquiv.symm (f.trivialExt r (s + 1)) =
      (intrinsicFaceSphereEquiv.symm (f.trivialExt r s)).repeatRow (Fin.last (n + s)) := by
  apply intrinsicFaceSphereEquiv.injective
  rw [IntrinsicFaceSphere.intrinsicFaceSphereEquiv_repeatRow,
    intrinsicFaceSphereEquiv.apply_symm_apply, intrinsicFaceSphereEquiv.apply_symm_apply]
  ext p
  rw [FaceSphere.extend_apply, FaceSphere.trivialExt_def, FaceSphere.extend_apply,
    FaceSphere.trivialExt_def, FaceSphere.extend_apply]
  simp only [intervalShrinkIter_zero, SimplicialMap.id_apply]
  apply congrArg f
  refine Prod.ext rfl (Fin.ext ?_)
  simpa [val_intervalShrinkIter_last_apply] using
    congrArg Fin.val (intervalShrinkIter_last_comp_last_apply n s 1 p.2).symm

/-- Every trivial extension `f.trivialExt r s` is related to `f` under `IntrinsicEquiv` via `r`
rightmost `repeatCol` moves followed by `s` topmost `repeatRow` moves. -/
theorem intrinsicEquiv_trivialExt {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (r s : ℕ) :
    IntrinsicEquiv ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
      ⟨m + r, n + s, intrinsicFaceSphereEquiv.symm (f.trivialExt r s)⟩ := by
  have hcol : ∀ r₀ : ℕ,
      IntrinsicEquiv ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
        ⟨m + r₀, n, intrinsicFaceSphereEquiv.symm (f.trivialExt r₀ 0)⟩ := by
    intro r₀
    induction r₀ with
    | zero =>
      change IntrinsicEquiv ⟨m, n, intrinsicFaceSphereEquiv.symm f⟩
        ⟨m, n, intrinsicFaceSphereEquiv.symm (f.trivialExt 0 0)⟩
      rw [FaceSphere.trivialExt_zero_zero]
      exact .refl _
    | succ r₀ ih =>
      rw [trivialExt_succ_left_eq_repeatCol]
      exact ih.trans (.of_move (IntrinsicMove.repeatCol _ _))
  have hrow : ∀ s₀ : ℕ,
      IntrinsicEquiv ⟨m + r, n, intrinsicFaceSphereEquiv.symm (f.trivialExt r 0)⟩
        ⟨m + r, n + s₀, intrinsicFaceSphereEquiv.symm (f.trivialExt r s₀)⟩ := by
    intro s₀
    induction s₀ with
    | zero => exact .refl _
    | succ s₀ ih =>
      rw [trivialExt_succ_right_eq_repeatRow]
      exact ih.trans (.of_move (IntrinsicMove.repeatRow _ _))
  exact (hcol r).trans (hrow s)

private theorem sigmaIntrinsic_cast_eq {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m₁ n₁ m₂ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : FaceSphere X x₀ m₁ n₁) :
    (⟨m₂, n₂, intrinsicFaceSphereEquiv.symm (f.cast hm hn)⟩ : SigmaIntrinsicFaceSphere X x₀) =
      ⟨m₁, n₁, intrinsicFaceSphereEquiv.symm f⟩ := by
  subst hm; subst hn; simp

private theorem extContiguityEquiv_of_intrinsicEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {a b : SigmaIntrinsicFaceSphere X x₀} (h : IntrinsicEquiv a b) :
    ExtContiguityEquiv (intrinsicFaceSphereEquiv a.2.2) (intrinsicFaceSphereEquiv b.2.2) := by
  rw [intrinsicEquiv_def] at h
  induction h with
  | rel _ _ hmove => exact hmove.extContiguityEquiv
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two intrinsic face spheres are related by `IntrinsicEquiv` if and only if their corresponding
`FaceSphere`s are extension-contiguity equivalent (`ExtContiguityEquiv`). -/
theorem intrinsicEquiv_iff_extContiguityEquiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m₁ n₁ m₂ n₂ : ℕ}
    {s₁ : IntrinsicFaceSphere X x₀ m₁ n₁} {s₂ : IntrinsicFaceSphere X x₀ m₂ n₂} :
    IntrinsicEquiv ⟨m₁, n₁, s₁⟩ ⟨m₂, n₂, s₂⟩ ↔
      ExtContiguityEquiv (intrinsicFaceSphereEquiv s₁) (intrinsicFaceSphereEquiv s₂) := by
  refine ⟨extContiguityEquiv_of_intrinsicEquiv, fun h ↦ ?_⟩
  obtain ⟨r₁, r₂, t₁, t₂, hm, hn, hcont⟩ := extContiguityEquiv_def.mp h
  let f₁ := intrinsicFaceSphereEquiv s₁
  let f₂ := intrinsicFaceSphereEquiv s₂
  have hs₁ : s₁ = intrinsicFaceSphereEquiv.symm f₁ :=
    (intrinsicFaceSphereEquiv.symm_apply_apply s₁).symm
  have hs₂ : s₂ = intrinsicFaceSphereEquiv.symm f₂ :=
    (intrinsicFaceSphereEquiv.symm_apply_apply s₂).symm
  rw [hs₁, hs₂]
  have hmid := intrinsicEquiv_of_contiguityEquiv hcont
  rw [sigmaIntrinsic_cast_eq hm hn (f₁.trivialExt r₁ t₁)] at hmid
  exact (intrinsicEquiv_trivialExt f₁ r₁ t₁).trans
    (hmid.trans (intrinsicEquiv_trivialExt f₂ r₂ t₂).symm)

/-! ### 5. The Intrinsic Face Group and Isomorphism with `FaceGroup` -/

/-- Setoid on `SigmaIntrinsicFaceSphere X x₀` generated by `IntrinsicEquiv`. -/
def intrinsicFaceSphereSetoid {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) : Setoid (SigmaIntrinsicFaceSphere X x₀) where
  r := IntrinsicEquiv
  iseqv := Relation.EqvGen.is_equivalence _

/-- The **intrinsic face group** of `(X, x₀)`: equivalence classes of intrinsic face spheres across
all rectangular dimensions modulo `IntrinsicEquiv`. -/
def IntrinsicFaceGroup {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) : Type _ :=
  Quotient (intrinsicFaceSphereSetoid X x₀)

namespace IntrinsicFaceGroup

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- Equivalence class `[s] ∈ IntrinsicFaceGroup X x₀` of an intrinsic face sphere `s`. -/
def mk {m n : ℕ} (s : IntrinsicFaceSphere X x₀ m n) : IntrinsicFaceGroup X x₀ :=
  Quotient.mk (intrinsicFaceSphereSetoid X x₀) ⟨m, n, s⟩

@[simp]
theorem mk_eq_mk_iff {m₁ n₁ m₂ n₂ : ℕ}
    {s₁ : IntrinsicFaceSphere X x₀ m₁ n₁} {s₂ : IntrinsicFaceSphere X x₀ m₂ n₂} :
    mk s₁ = mk s₂ ↔ IntrinsicEquiv ⟨m₁, n₁, s₁⟩ ⟨m₂, n₂, s₂⟩ :=
  Quotient.eq (r := intrinsicFaceSphereSetoid X x₀)

/-- Induction principle for predicates on `IntrinsicFaceGroup X x₀`. -/
@[elab_as_elim]
theorem ind {motive : IntrinsicFaceGroup X x₀ → Prop}
    (h : ∀ {m n : ℕ} (s : IntrinsicFaceSphere X x₀ m n), motive (mk s))
    (x : IntrinsicFaceGroup X x₀) : motive x :=
  Quotient.inductionOn x fun ⟨_, _, s⟩ ↦ h s

/-- Diagonal block multiplication on `IntrinsicFaceGroup X x₀`. -/
protected def mul : IntrinsicFaceGroup X x₀ → IntrinsicFaceGroup X x₀ → IntrinsicFaceGroup X x₀ :=
  Quotient.lift₂
    (fun a b : SigmaIntrinsicFaceSphere X x₀ ↦ mk (a.2.2.mul b.2.2))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      rw [mk_eq_mk_iff, intrinsicEquiv_iff_extContiguityEquiv,
        IntrinsicFaceSphere.intrinsicFaceSphereEquiv_mul,
        IntrinsicFaceSphere.intrinsicFaceSphereEquiv_mul]
      exact ExtContiguityEquiv.mul
        (intrinsicEquiv_iff_extContiguityEquiv.mp ha)
        (intrinsicEquiv_iff_extContiguityEquiv.mp hb))

/-- Identity element `[c_{x₀}]` of `IntrinsicFaceGroup X x₀`. -/
protected def one : IntrinsicFaceGroup X x₀ :=
  mk (IntrinsicFaceSphere.const X x₀ 0 0)

/-- Inverse `[s]⁻¹ = [s̃]` on `IntrinsicFaceGroup X x₀`. -/
protected def inv : IntrinsicFaceGroup X x₀ → IntrinsicFaceGroup X x₀ :=
  Quotient.lift
    (fun a : SigmaIntrinsicFaceSphere X x₀ ↦ mk a.2.2.inv)
    (fun a b hab ↦ by
      rw [mk_eq_mk_iff, intrinsicEquiv_iff_extContiguityEquiv,
        IntrinsicFaceSphere.intrinsicFaceSphereEquiv_inv,
        IntrinsicFaceSphere.intrinsicFaceSphereEquiv_inv, ← FaceGroup.mk_eq_mk_iff,
        ← FaceGroup.inv_mk, ← FaceGroup.inv_mk]
      exact congrArg Inv.inv
        (FaceGroup.mk_eq_mk_iff.mpr (intrinsicEquiv_iff_extContiguityEquiv.mp hab)))

/-- `Mul` instance on `IntrinsicFaceGroup X x₀`. -/
instance instMul : Mul (IntrinsicFaceGroup X x₀) where
  mul := IntrinsicFaceGroup.mul

/-- `One` instance on `IntrinsicFaceGroup X x₀`. -/
instance instOne : One (IntrinsicFaceGroup X x₀) where
  one := IntrinsicFaceGroup.one

/-- `Inv` instance on `IntrinsicFaceGroup X x₀`. -/
instance instInv : Inv (IntrinsicFaceGroup X x₀) where
  inv := IntrinsicFaceGroup.inv

@[simp]
theorem mk_mul_mk {m n r t : ℕ}
    (s₁ : IntrinsicFaceSphere X x₀ m n) (s₂ : IntrinsicFaceSphere X x₀ r t) :
    mk s₁ * mk s₂ = mk (s₁.mul s₂) := by rfl

/-- The identity element of `IntrinsicFaceGroup X x₀` is represented by
`IntrinsicFaceSphere.const X x₀ 0 0`. -/
theorem one_eq_mk_const :
    (1 : IntrinsicFaceGroup X x₀) = mk (IntrinsicFaceSphere.const X x₀ 0 0) := by rfl

@[simp]
theorem mk_const (m n : ℕ) :
    mk (IntrinsicFaceSphere.const X x₀ m n) = 1 := by
  rw [one_eq_mk_const, mk_eq_mk_iff, intrinsicEquiv_iff_extContiguityEquiv,
    intrinsicFaceSphereEquiv_const, intrinsicFaceSphereEquiv_const]
  exact extContiguityEquiv_const X x₀ m n 0 0

@[simp]
theorem inv_mk {m n : ℕ} (s : IntrinsicFaceSphere X x₀ m n) :
    (mk s)⁻¹ = mk s.inv := by rfl

/-- Forward map `IntrinsicFaceGroup X x₀ → FaceGroup X x₀` sending `[s] ↦ [s.toFaceSphere]`. -/
def toFaceGroup : IntrinsicFaceGroup X x₀ → FaceGroup X x₀ :=
  Quotient.lift
    (fun a : SigmaIntrinsicFaceSphere X x₀ ↦ FaceGroup.mk (intrinsicFaceSphereEquiv a.2.2))
    (fun _ _ hab ↦ FaceGroup.mk_eq_mk_iff.mpr (intrinsicEquiv_iff_extContiguityEquiv.mp hab))

/-- Inverse map `FaceGroup X x₀ → IntrinsicFaceGroup X x₀` sending
`[f] ↦ [f.toIntrinsicFaceSphere]`. -/
def ofFaceGroup : FaceGroup X x₀ → IntrinsicFaceGroup X x₀ :=
  FaceGroup.lift
    (fun f ↦ mk (intrinsicFaceSphereEquiv.symm f))
    (fun hab ↦ mk_eq_mk_iff.mpr <|
      intrinsicEquiv_iff_extContiguityEquiv.mpr <| by
        simpa only [intrinsicFaceSphereEquiv.apply_symm_apply] using hab)

@[simp]
theorem toFaceGroup_mk {m n : ℕ} (s : IntrinsicFaceSphere X x₀ m n) :
    toFaceGroup (mk s) = FaceGroup.mk (intrinsicFaceSphereEquiv s) := by rfl

@[simp]
theorem ofFaceGroup_mk {m n : ℕ} (f : FaceSphere X x₀ m n) :
    ofFaceGroup (FaceGroup.mk f) = mk (intrinsicFaceSphereEquiv.symm f) :=
  FaceGroup.lift_mk (fun g ↦ mk (intrinsicFaceSphereEquiv.symm g))
    (fun hab ↦ mk_eq_mk_iff.mpr <|
      intrinsicEquiv_iff_extContiguityEquiv.mpr <| by
        simpa only [intrinsicFaceSphereEquiv.apply_symm_apply] using hab)
    f

theorem leftInverse_ofFaceGroup_toFaceGroup :
    Function.LeftInverse (ofFaceGroup (X := X) (x₀ := x₀)) toFaceGroup :=
  ind fun s ↦ by simp

theorem rightInverse_ofFaceGroup_toFaceGroup :
    Function.RightInverse (ofFaceGroup (X := X) (x₀ := x₀)) toFaceGroup :=
  FaceGroup.ind fun f ↦ by simp

theorem injective_toFaceGroup :
    Function.Injective (toFaceGroup (X := X) (x₀ := x₀)) :=
  leftInverse_ofFaceGroup_toFaceGroup.injective

theorem toFaceGroup_mul (a b : IntrinsicFaceGroup X x₀) :
    toFaceGroup (a * b) = toFaceGroup a * toFaceGroup b := by
  refine ind (fun s₁ ↦ ind (fun s₂ ↦ ?_) b) a
  simp

theorem toFaceGroup_one : toFaceGroup (1 : IntrinsicFaceGroup X x₀) = 1 := by
  rw [one_eq_mk_const, toFaceGroup_mk, intrinsicFaceSphereEquiv_const, FaceGroup.mk_const]

theorem toFaceGroup_inv (a : IntrinsicFaceGroup X x₀) :
    toFaceGroup a⁻¹ = (toFaceGroup a)⁻¹ := by
  refine ind (fun s ↦ ?_) a
  simp

end IntrinsicFaceGroup

/-- Abelian group structure on `IntrinsicFaceGroup X x₀` with diagonal multiplication, constant
identity, and row-reversal inverse. -/
instance instCommGroupIntrinsicFaceGroup {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    CommGroup (IntrinsicFaceGroup X x₀) where
  mul_assoc a b c := IntrinsicFaceGroup.injective_toFaceGroup <| by
    rw [IntrinsicFaceGroup.toFaceGroup_mul, IntrinsicFaceGroup.toFaceGroup_mul,
      IntrinsicFaceGroup.toFaceGroup_mul, IntrinsicFaceGroup.toFaceGroup_mul, mul_assoc]
  one_mul a := IntrinsicFaceGroup.injective_toFaceGroup <| by
    rw [IntrinsicFaceGroup.toFaceGroup_mul, IntrinsicFaceGroup.toFaceGroup_one, one_mul]
  mul_one a := IntrinsicFaceGroup.injective_toFaceGroup <| by
    rw [IntrinsicFaceGroup.toFaceGroup_mul, IntrinsicFaceGroup.toFaceGroup_one, mul_one]
  inv_mul_cancel a := IntrinsicFaceGroup.injective_toFaceGroup <| by
    rw [IntrinsicFaceGroup.toFaceGroup_mul, IntrinsicFaceGroup.toFaceGroup_inv,
      IntrinsicFaceGroup.toFaceGroup_one, inv_mul_cancel]
  mul_comm a b := IntrinsicFaceGroup.injective_toFaceGroup <| by
    rw [IntrinsicFaceGroup.toFaceGroup_mul, IntrinsicFaceGroup.toFaceGroup_mul, mul_comm]

/-- Canonical multiplicative group isomorphism between the combinatorial `IntrinsicFaceGroup X x₀`
and `FaceGroup X x₀`. -/
def intrinsicFaceGroupMulEquiv {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    IntrinsicFaceGroup X x₀ ≃* FaceGroup X x₀ where
  toFun := IntrinsicFaceGroup.toFaceGroup
  invFun := IntrinsicFaceGroup.ofFaceGroup
  left_inv := IntrinsicFaceGroup.leftInverse_ofFaceGroup_toFaceGroup
  right_inv := IntrinsicFaceGroup.rightInverse_ofFaceGroup_toFaceGroup
  map_mul' := IntrinsicFaceGroup.toFaceGroup_mul

@[simp, grind =]
theorem intrinsicFaceGroupMulEquiv_mk {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (s : IntrinsicFaceSphere X x₀ m n) :
    intrinsicFaceGroupMulEquiv X x₀ (IntrinsicFaceGroup.mk s) =
      FaceGroup.mk (intrinsicFaceSphereEquiv s) := by rfl

@[simp, grind =]
theorem intrinsicFaceGroupMulEquiv_symm_mk {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) :
    (intrinsicFaceGroupMulEquiv X x₀).symm (FaceGroup.mk f) =
      IntrinsicFaceGroup.mk (intrinsicFaceSphereEquiv.symm f) :=
  IntrinsicFaceGroup.ofFaceGroup_mk f

end Papers.arxiv_2503_23651
end
