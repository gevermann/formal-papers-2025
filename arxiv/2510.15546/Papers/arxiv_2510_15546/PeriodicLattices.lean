module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2510_15546.GraphAmenability

import Mathlib.Tactic.FinCases

/-!
# Infinite Periodic Lattice Graphs

Formalizes all eight infinite periodic lattice graphs of Section 7 (`app:bloch`,
`tab:lattices-combined`) of Ennaceur and Jadlaoui (`arXiv:2510.15546`), establishing exact
regularity degrees, bipartiteness or non-bipartiteness, and Følner amenability for each lattice.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `squareLatticeGraph` (`d = 4`, bipartite, amenable).
* `triangularLatticeGraph` (`d = 6`, non-bipartite, amenable).
* `cubicLatticeGraph` (`d = 6`, bipartite, amenable).
* `bccLatticeGraph` (`d = 8`, bipartite, amenable).
* `fccLatticeGraph` (`d = 12`, non-bipartite, amenable), with `FccIdx`, `fccStep`,
  `fccNeighbors`, `mem_fccNeighbors`.
* `kagomeLatticeGraph` (`d = 4`, non-bipartite, amenable), with `kagomeNeighbors` and
  `kagomeLatticeGraph_adj_iff_triangles`.
* `diamondLatticeGraph` (`d = 4`, bipartite, amenable).
* `hypercubic4LatticeGraph` (`d = 8`, bipartite, amenable).

## Source correspondence

* Subsection `app:bloch` and Table `tab:lattices-combined` (`0712_v26.tex`, lines 1429–1462,
  1573–1596): explicit definitions, regularity, bipartiteness/non-bipartiteness, and amenability
  of the eight periodic lattices.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open Finset SimpleGraph

/-! ### 2. All eight infinite periodic lattice `SimpleGraph`s -/

/-- 1. The infinite square lattice graph on `ℤ²` (`Fin 2 → ℤ`), with vertex degree `d = 4`. -/
def squareLatticeGraph : SimpleGraph (Fin 2 → ℤ) where
  Adj x y := ∑ i : Fin 2, |y i - x i| = 1
  symm := ⟨fun _ _ h ↦ by simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp]
lemma squareLatticeGraph_adj (x y : Fin 2 → ℤ) :
    squareLatticeGraph.Adj x y ↔ ∑ i : Fin 2, |y i - x i| = 1 := Iff.rfl

/-- `squareLatticeGraph` is `4`-regular. -/
theorem isRegularOfDeg_squareLatticeGraph : IsRegularOfDeg squareLatticeGraph 4 :=
  isRegularOfDeg_hypercubic 2 squareLatticeGraph fun _ _ ↦ Iff.rfl

/-- Explicit proper `2`-coloring of `squareLatticeGraph` by coordinate-sum parity. -/
def squareLatticeColoring : squareLatticeGraph.Coloring (Fin 2) :=
  Coloring.mk hypercubicParityColor fun hxy ↦ hypercubicParityColor_ne_of_sum_abs_eq_one hxy

/-- `squareLatticeGraph` is bipartite. -/
theorem isBipartite_squareLatticeGraph : squareLatticeGraph.IsBipartite :=
  ⟨squareLatticeColoring⟩

/-- `squareLatticeGraph` is amenable. -/
theorem isGraphAmenable_squareLatticeGraph : IsGraphAmenable squareLatticeGraph :=
  isGraphAmenable_of_bounded_lattice (F := PUnit.{1}) (Equiv.prodPUnit (Fin 2 → ℤ)).symm
    fun _ _ hxy i ↦ (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans hxy.le

/-- 2. The infinite planar triangular lattice graph on `ℤ × ℤ`, with primitive displacements
`{(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}` and vertex degree `d = 6`. -/
def triangularLatticeGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    (q.1 - p.1, q.2 - p.2) ∈
      ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))
  symm := ⟨fun _ _ h ↦ by simp at h ⊢; omega⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp]
lemma triangularLatticeGraph_adj (p q : ℤ × ℤ) :
    triangularLatticeGraph.Adj p q ↔
      (q.1 - p.1, q.2 - p.2) ∈
        ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := Iff.rfl

/-- `triangularLatticeGraph` is `6`-regular. -/
theorem isRegularOfDeg_triangularLatticeGraph : IsRegularOfDeg triangularLatticeGraph 6 := by
  intro p
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
  have hS : S.card = 6 := by decide
  refine ⟨S.map ⟨fun d ↦ p + d, add_right_injective p⟩, ?_, by rw [card_map, hS]⟩
  intro q
  simp only [mem_map, Function.Embedding.coeFn_mk, triangularLatticeGraph_adj]
  exact ⟨fun ⟨d, hd, hq⟩ ↦ hq ▸ by simpa [S] using hd,
    fun hq ↦ ⟨(q.1 - p.1, q.2 - p.2), hq, Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)⟩⟩

/-- `triangularLatticeGraph` is non-bipartite, witnessed by the triangle `(0,0), (1,0), (1,1)`. -/
theorem not_isBipartite_triangularLatticeGraph : ¬ triangularLatticeGraph.IsBipartite :=
  not_isBipartite_of_triangle (u := (0, 0)) (v := (1, 0)) (w := (1, 1))
    (by simp) (by simp) (by simp)

/-- `triangularLatticeGraph` is amenable. -/
theorem isGraphAmenable_triangularLatticeGraph : IsGraphAmenable triangularLatticeGraph := by
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) × PUnit.{1} :=
    { toFun := fun p ↦ (![p.1, p.2], PUnit.unit)
      invFun := fun q ↦ (q.1 0, q.1 1)
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ Prod.ext (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)) rfl }
  refine isGraphAmenable_of_bounded_lattice e fun u v huv ↦ ?_
  simp only [triangularLatticeGraph_adj, mem_insert, mem_singleton, Prod.mk.injEq] at huv
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    (simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, abs_le]; omega)

/-- 3. The infinite cubic lattice graph on `ℤ³` (`Fin 3 → ℤ`), with vertex degree `d = 6`. -/
def cubicLatticeGraph : SimpleGraph (Fin 3 → ℤ) where
  Adj x y := ∑ i : Fin 3, |y i - x i| = 1
  symm := ⟨fun _ _ h ↦ by simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp]
lemma cubicLatticeGraph_adj (x y : Fin 3 → ℤ) :
    cubicLatticeGraph.Adj x y ↔ ∑ i : Fin 3, |y i - x i| = 1 := Iff.rfl

/-- `cubicLatticeGraph` is `6`-regular. -/
theorem isRegularOfDeg_cubicLatticeGraph : IsRegularOfDeg cubicLatticeGraph 6 :=
  isRegularOfDeg_hypercubic 3 cubicLatticeGraph fun _ _ ↦ Iff.rfl

/-- Explicit proper `2`-coloring of `cubicLatticeGraph` by coordinate-sum parity. -/
def cubicLatticeColoring : cubicLatticeGraph.Coloring (Fin 2) :=
  Coloring.mk hypercubicParityColor fun hxy ↦ hypercubicParityColor_ne_of_sum_abs_eq_one hxy

/-- `cubicLatticeGraph` is bipartite. -/
theorem isBipartite_cubicLatticeGraph : cubicLatticeGraph.IsBipartite :=
  ⟨cubicLatticeColoring⟩

/-- `cubicLatticeGraph` is amenable. -/
theorem isGraphAmenable_cubicLatticeGraph : IsGraphAmenable cubicLatticeGraph :=
  isGraphAmenable_of_bounded_lattice (F := PUnit.{1}) (Equiv.prodPUnit (Fin 3 → ℤ)).symm
    fun _ _ hxy i ↦ (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans hxy.le

/-- 4. The infinite body-centered cubic (BCC) lattice graph on `(Fin 3 → ℤ) × Bool`, joining each
`(x, false)` to the `8` sites `(y, true)` satisfying `∀ i, y i = x i ∨ y i = x i - 1`. -/
def bccLatticeGraph : SimpleGraph ((Fin 3 → ℤ) × Bool) where
  Adj u v :=
    (u.2 = false ∧ v.2 = true ∧ ∀ i : Fin 3, v.1 i = u.1 i ∨ v.1 i = u.1 i - 1) ∨
      (u.2 = true ∧ v.2 = false ∧ ∀ i : Fin 3, u.1 i = v.1 i ∨ u.1 i = v.1 i - 1)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

@[simp]
lemma bccLatticeGraph_adj_false_true (x y : Fin 3 → ℤ) :
    bccLatticeGraph.Adj (x, false) (y, true) ↔ ∀ i : Fin 3, y i = x i ∨ y i = x i - 1 := by
  simp [bccLatticeGraph]

/-- `bccLatticeGraph` is `8`-regular. -/
theorem isRegularOfDeg_bccLatticeGraph : IsRegularOfDeg bccLatticeGraph 8 := by
  let T : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦ ({0, -1} : Finset ℤ)
  have hT_card : T.card = 8 := by
    have h2 : ({0, -1} : Finset ℤ).card = 2 := by decide
    simp [T, h2]
  refine isRegularOfDeg_bipartiteSublattice bccLatticeGraph T hT_card
    (fun x y ↦ ?_) (fun x y b ↦ by cases b <;> simp [bccLatticeGraph])
  simp only [bccLatticeGraph_adj_false_true, T, Fintype.mem_piFinset, mem_insert, mem_singleton,
    Pi.sub_apply]
  exact forall_congr' fun _ ↦ by omega

/-- Explicit proper `2`-coloring of `bccLatticeGraph` by sublattice index. -/
def bccLatticeColoring : bccLatticeGraph.Coloring (Fin 2) :=
  Coloring.mk (fun u ↦ if u.2 then 1 else 0) fun h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]

/-- `bccLatticeGraph` is bipartite. -/
theorem isBipartite_bccLatticeGraph : bccLatticeGraph.IsBipartite :=
  ⟨bccLatticeColoring⟩

/-- `bccLatticeGraph` is amenable. -/
theorem isGraphAmenable_bccLatticeGraph : IsGraphAmenable bccLatticeGraph := by
  refine isGraphAmenable_of_bounded_lattice (Equiv.refl _) fun _ _ huv i ↦ ?_
  rw [Equiv.refl_apply, Equiv.refl_apply, abs_le]
  rcases huv with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> specialize h i <;> omega

/-- 5. The infinite face-centered cubic (FCC) lattice graph on `Fin 3 → ℤ`, with primitive
displacements `±eᵢ` and `±(eᵢ - eⱼ)` (`i ≠ j`) and vertex degree `d = 12`. -/
def fccLatticeGraph : SimpleGraph (Fin 3 → ℤ) where
  Adj x y :=
    (∃ i : Fin 3, y - x = Pi.single i 1 ∨ y - x = Pi.single i (-1)) ∨
      ∃ i j : Fin 3, i ≠ j ∧ y - x = Pi.single i 1 - Pi.single j 1
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨i, h | h⟩ | ⟨i, j, hij, h⟩
    · exact Or.inl ⟨i, Or.inr (by
        ext k; have hk := congrFun h k; simp [Pi.single_apply] at hk ⊢; omega)⟩
    · exact Or.inl ⟨i, Or.inl (by
        ext k; have hk := congrFun h k; simp [Pi.single_apply] at hk ⊢; omega)⟩
    · exact Or.inr ⟨j, i, hij.symm, by ext k; have hk := congrFun h k; simp at hk ⊢; omega⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨i, h | h⟩ | ⟨i, j, hij, h⟩
    · have hk := congrFun h i; simp at hk
    · have hk := congrFun h i; simp at hk
    · have hk := congrFun h i; simp [Pi.single_eq_of_ne hij] at hk⟩

@[simp]
lemma fccLatticeGraph_adj (x y : Fin 3 → ℤ) :
    fccLatticeGraph.Adj x y ↔
      (∃ i : Fin 3, y - x = Pi.single i 1 ∨ y - x = Pi.single i (-1)) ∨
        ∃ i j : Fin 3, i ≠ j ∧ y - x = Pi.single i 1 - Pi.single j 1 := Iff.rfl

/-- Neighbor displacement index type for `fccLatticeGraph`. -/
abbrev FccIdx := (Fin 3 × Bool) ⊕ { p : Fin 3 × Fin 3 // p.1 ≠ p.2 }

/-- Displacement vector in `Fin 3 → ℤ` indexed by `FccIdx`. -/
def fccStep : FccIdx → (Fin 3 → ℤ)
  | Sum.inl p => Pi.single p.1 (if p.2 then 1 else -1)
  | Sum.inr p => Pi.single p.1.1 1 - Pi.single p.1.2 1

@[simp]
lemma fccStep_inl (p : Fin 3 × Bool) :
    fccStep (Sum.inl p) = Pi.single p.1 (if p.2 then 1 else -1) := rfl

@[simp]
lemma fccStep_inr (p : { q : Fin 3 × Fin 3 // q.1 ≠ q.2 }) :
    fccStep (Sum.inr p) = Pi.single p.1.1 1 - Pi.single p.1.2 1 := rfl

/-- Injectivity of `fccStep`. -/
theorem fccStep_injective : Function.Injective fccStep := by
  intro a b h
  have hsum_inl : ∀ p : Fin 3 × Bool, ∑ k : Fin 3, fccStep (Sum.inl p) k = if p.2 then 1 else -1 :=
    fun p ↦ by simp [fccStep]
  have hsum_inr : ∀ p : { q : Fin 3 × Fin 3 // q.1 ≠ q.2 },
      ∑ k : Fin 3, fccStep (Sum.inr p) k = 0 :=
    fun p ↦ by simp [fccStep, sum_sub_distrib]
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      congr 1; rcases p with ⟨i₁, b₁⟩; rcases q with ⟨i₂, b₂⟩
      by_cases hij : i₁ = i₂
      · subst hij; have hv := congrFun h i₁; dsimp [fccStep] at hv
        rw [Pi.single_eq_same, Pi.single_eq_same] at hv; cases b₁ <;> cases b₂ <;> simp_all
      · exfalso; have hv := congrFun h i₁; dsimp [fccStep] at hv
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hv; cases b₁ <;> omega
    | inr q =>
      have hs : ∑ k : Fin 3, fccStep (Sum.inl p) k = ∑ k : Fin 3, fccStep (Sum.inr q) k := by rw [h]
      rw [hsum_inl, hsum_inr] at hs; cases p.2 <;> omega
  | inr p =>
    cases b with
    | inl q =>
      have hs : ∑ k : Fin 3, fccStep (Sum.inr p) k = ∑ k : Fin 3, fccStep (Sum.inl q) k := by rw [h]
      rw [hsum_inr, hsum_inl] at hs; cases q.2 <;> omega
    | inr q =>
      congr 1; apply Subtype.ext; rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩; rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
      have hij₁' : i₁ ≠ j₁ := hij₁
      have hi : i₁ = i₂ := by
        by_contra hne; have hv := congrFun h i₁; dsimp [fccStep] at hv
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij₁', Pi.single_eq_of_ne hne] at hv
        by_cases hij : i₁ = j₂ <;> simp [hij] at hv
      have hj : j₁ = j₂ := by
        by_contra hne; have hv := congrFun h j₁; dsimp [fccStep] at hv
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hij₁'.symm, Pi.single_eq_of_ne hne] at hv
        by_cases hij : j₁ = i₂ <;> simp [hij] at hv
      exact Prod.ext hi hj

/-- Explicit `12`-element neighbor finset of `x` in `fccLatticeGraph`. -/
def fccNeighbors (x : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  (univ : Finset FccIdx).map ⟨fun idx ↦ x + fccStep idx,
    fun _ _ h ↦ fccStep_injective (add_left_cancel h)⟩

lemma fccNeighbors_def (x : Fin 3 → ℤ) :
    fccNeighbors x = (univ : Finset FccIdx).map ⟨fun idx ↦ x + fccStep idx,
      fun _ _ h ↦ fccStep_injective (add_left_cancel h)⟩ := rfl

/-- Summing a function over `fccNeighbors x` equals summing over `FccIdx`. -/
theorem sum_fccNeighbors {M : Type*} [AddCommMonoid M] (x : Fin 3 → ℤ) (g : (Fin 3 → ℤ) → M) :
    ∑ y ∈ fccNeighbors x, g y = ∑ idx : FccIdx, g (x + fccStep idx) := by
  rw [fccNeighbors_def, sum_map]; rfl

/-- Membership characterization for `fccNeighbors`. -/
theorem mem_fccNeighbors (x y : Fin 3 → ℤ) :
    y ∈ fccNeighbors x ↔ fccLatticeGraph.Adj x y := by
  simp only [fccNeighbors, mem_map, mem_univ, true_and, fccLatticeGraph_adj]
  constructor
  · rintro ⟨a, rfl⟩
    cases a with
    | inl p =>
      rcases p with ⟨i, b⟩
      cases b
      · exact Or.inl ⟨i, Or.inr (by simp [fccStep])⟩
      · exact Or.inl ⟨i, Or.inl (by simp [fccStep])⟩
    | inr p =>
      exact Or.inr ⟨p.1.1, p.1.2, p.2, by simp [fccStep]⟩
  · rintro (⟨i, h | h⟩ | ⟨i, j, hij, h⟩)
    · exact ⟨Sum.inl (i, true), by simp [fccStep, ← h, add_sub_cancel]⟩
    · exact ⟨Sum.inl (i, false), by simp [fccStep, ← h, add_sub_cancel]⟩
    · exact ⟨Sum.inr ⟨(i, j), hij⟩, by simp [fccStep, ← h, add_sub_cancel]⟩

/-- `fccLatticeGraph` is `12`-regular. -/
theorem isRegularOfDeg_fccLatticeGraph : IsRegularOfDeg fccLatticeGraph 12 := by
  have hcard : Fintype.card FccIdx = 12 := by decide
  exact fun x ↦ ⟨fccNeighbors x, mem_fccNeighbors x,
    by rw [fccNeighbors, card_map, card_univ, hcard]⟩

/-- `fccLatticeGraph` is non-bipartite, witnessed by the triangle `0, e₀, e₁`. -/
theorem not_isBipartite_fccLatticeGraph : ¬ fccLatticeGraph.IsBipartite := by
  refine not_isBipartite_of_triangle (u := (0 : Fin 3 → ℤ))
    (v := Pi.single 0 1) (w := Pi.single 1 1) ?_ ?_ ?_
  · exact Or.inl ⟨0, Or.inl (by simp)⟩
  · exact Or.inr ⟨1, 0, by decide, rfl⟩
  · refine Or.inl ⟨1, Or.inr ?_⟩
    ext k; by_cases hk : k = 1 <;> simp [hk]

/-- `fccLatticeGraph` is amenable. -/
theorem isGraphAmenable_fccLatticeGraph : IsGraphAmenable fccLatticeGraph := by
  refine isGraphAmenable_of_bounded_lattice (F := PUnit.{1}) (Equiv.prodPUnit (Fin 3 → ℤ)).symm
    fun x y hxy k ↦ ?_
  change |y k - x k| ≤ 1
  rw [abs_le]
  rcases hxy with ⟨i, h | h⟩ | ⟨i, j, hij, h⟩
  · have hk := congrFun h k
    by_cases hik : k = i
    · subst hik; simp at hk; omega
    · simp [Pi.single_eq_of_ne hik] at hk; omega
  · have hk := congrFun h k
    by_cases hik : k = i
    · subst hik; simp at hk; omega
    · simp [Pi.single_eq_of_ne hik] at hk; omega
  · have hk := congrFun h k
    by_cases hik : k = i
    · subst hik; simp [Pi.single_eq_of_ne hij] at hk; omega
    · by_cases hjk : k = j
      · subst hjk; simp [Pi.single_eq_of_ne hik] at hk; omega
      · simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk] at hk; omega

/-- Explicit `4`-element neighbor set of each vertex in `kagomeLatticeGraph`. -/
def kagomeNeighbors (v : (ℤ × ℤ) × Fin 3) : Finset ((ℤ × ℤ) × Fin 3) :=
  let a := v.1.1
  let b := v.1.2
  match v.2 with
  | ⟨0, _⟩ => {((a, b), 1), ((a, b), 2), ((a - 1, b), 1), ((a, b - 1), 2)}
  | ⟨1, _⟩ => {((a, b), 0), ((a, b), 2), ((a + 1, b), 0), ((a + 1, b - 1), 2)}
  | ⟨2, _⟩ => {((a, b), 0), ((a, b), 1), ((a, b + 1), 0), ((a - 1, b + 1), 1)}

@[simp]
lemma kagomeNeighbors_zero (a b : ℤ) :
    kagomeNeighbors ((a, b), 0) =
      {((a, b), 1), ((a, b), 2), ((a - 1, b), 1), ((a, b - 1), 2)} := rfl

@[simp]
lemma kagomeNeighbors_one (a b : ℤ) :
    kagomeNeighbors ((a, b), 1) =
      {((a, b), 0), ((a, b), 2), ((a + 1, b), 0), ((a + 1, b - 1), 2)} := rfl

@[simp]
lemma kagomeNeighbors_two (a b : ℤ) :
    kagomeNeighbors ((a, b), 2) =
      {((a, b), 0), ((a, b), 1), ((a, b + 1), 0), ((a - 1, b + 1), 1)} := rfl

/-- 6. The infinite planar Kagome lattice graph on `(ℤ × ℤ) × Fin 3`, formed by upward triangles
`{((a,b),0), ((a,b),1), ((a,b),2)}` and downward triangles
`{((a,b),0), ((a-1,b),1), ((a,b-1),2)}`, with vertex degree `d = 4`. -/
def kagomeLatticeGraph : SimpleGraph ((ℤ × ℤ) × Fin 3) where
  Adj u v := v ∈ kagomeNeighbors u
  symm := ⟨fun u v huv ↦ by
    rcases u with ⟨⟨a, b⟩, i⟩; rcases v with ⟨⟨c, d⟩, j⟩
    fin_cases i <;> fin_cases j <;> simp [kagomeNeighbors] at huv ⊢ <;> omega⟩
  loopless := ⟨fun u hu ↦ by
    rcases u with ⟨⟨a, b⟩, i⟩; fin_cases i <;> simp [kagomeNeighbors] at hu⟩

@[simp]
lemma kagomeLatticeGraph_adj (u v : (ℤ × ℤ) × Fin 3) :
    kagomeLatticeGraph.Adj u v ↔ v ∈ kagomeNeighbors u := Iff.rfl

/-- Characterization of `kagomeLatticeGraph` adjacency by upward and downward corner-sharing
triangles. -/
theorem kagomeLatticeGraph_adj_iff_triangles (u v : (ℤ × ℤ) × Fin 3) :
    kagomeLatticeGraph.Adj u v ↔
      u ≠ v ∧
        ((∃ a b : ℤ, u ∈ ({((a, b), 0), ((a, b), 1), ((a, b), 2)} : Finset ((ℤ × ℤ) × Fin 3)) ∧
            v ∈ ({((a, b), 0), ((a, b), 1), ((a, b), 2)} : Finset ((ℤ × ℤ) × Fin 3))) ∨
          (∃ a b : ℤ,
            u ∈ ({((a, b), 0), ((a - 1, b), 1), ((a, b - 1), 2)} : Finset ((ℤ × ℤ) × Fin 3)) ∧
            v ∈ ({((a, b), 0), ((a - 1, b), 1), ((a, b - 1), 2)} : Finset ((ℤ × ℤ) × Fin 3)))) := by
  rcases u with ⟨⟨a, b⟩, i⟩; rcases v with ⟨⟨c, d⟩, j⟩
  constructor
  · intro huv
    refine ⟨fun heq ↦ kagomeLatticeGraph.loopless.irrefl _ (heq ▸ huv), ?_⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (by simp [kagomeNeighbors] at huv)
    · rcases (by simpa [kagomeNeighbors] using huv :
          (c = a ∧ d = b) ∨ (c = a - 1 ∧ d = b)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨a, b, by simp, by simp [hc, hd]⟩
      · exact Or.inr ⟨a, b, by simp, by simp [hc, hd]⟩
    · rcases (by simpa [kagomeNeighbors] using huv :
          (c = a ∧ d = b) ∨ (c = a ∧ d = b - 1)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨a, b, by simp, by simp [hc, hd]⟩
      · exact Or.inr ⟨a, b, by simp, by simp [hc, hd]⟩
    · rcases (by simpa [kagomeNeighbors] using huv :
          (c = a ∧ d = b) ∨ (c = a + 1 ∧ d = b)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨a, b, by simp, by simp [hc, hd]⟩
      · exact Or.inr ⟨a + 1, b, by simp, by simp [hc, hd]⟩
    · exact False.elim (by simp [kagomeNeighbors] at huv)
    · rcases (by simpa [kagomeNeighbors] using huv :
          (c = a ∧ d = b) ∨ (c = a + 1 ∧ d = b - 1)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨a, b, by simp, by simp [hc, hd]⟩
      · exact Or.inr ⟨a + 1, b, by simp, by simp [hc, hd]⟩
    · rcases (by simpa [kagomeNeighbors] using huv :
          (c = a ∧ d = b) ∨ (c = a ∧ d = b + 1)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨a, b, by simp, by simp [hc, hd]⟩
      · exact Or.inr ⟨a, b + 1, by simp, by simp [hc, hd]⟩
    · rcases (by simpa [kagomeNeighbors] using huv :
          (c = a ∧ d = b) ∨ (c = a - 1 ∧ d = b + 1)) with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨a, b, by simp, by simp [hc, hd]⟩
      · exact Or.inr ⟨a, b + 1, by simp, by simp [hc, hd]⟩
    · exact False.elim (by simp [kagomeNeighbors] at huv)
  · rintro ⟨hne, ⟨x, y, hu, hv⟩ | ⟨x, y, hu, hv⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [kagomeNeighbors] at hu hv hne ⊢ <;> omega
    · fin_cases i <;> fin_cases j <;> simp [kagomeNeighbors] at hu hv hne ⊢ <;> omega

/-- `kagomeLatticeGraph` is `4`-regular. -/
theorem isRegularOfDeg_kagomeLatticeGraph : IsRegularOfDeg kagomeLatticeGraph 4 := by
  rintro ⟨⟨a, b⟩, i⟩
  refine ⟨kagomeNeighbors ((a, b), i), fun _ ↦ Iff.rfl, ?_⟩
  fin_cases i
  · dsimp [kagomeNeighbors]
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_pair (by simp)]
  · dsimp [kagomeNeighbors]
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_pair (by simp)]
  · dsimp [kagomeNeighbors]
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_pair (by simp)]

/-- `kagomeLatticeGraph` is non-bipartite, witnessed by the triangle
`((0,0),0), ((0,0),1), ((0,0),2)`. -/
theorem not_isBipartite_kagomeLatticeGraph : ¬ kagomeLatticeGraph.IsBipartite :=
  not_isBipartite_of_triangle (u := ((0, 0), 0)) (v := ((0, 0), 1)) (w := ((0, 0), 2))
    (by simp [kagomeNeighbors]) (by simp [kagomeNeighbors]) (by simp [kagomeNeighbors])

/-- `kagomeLatticeGraph` is amenable. -/
theorem isGraphAmenable_kagomeLatticeGraph : IsGraphAmenable kagomeLatticeGraph := by
  let e : (ℤ × ℤ) × Fin 3 ≃ (Fin 2 → ℤ) × Fin 3 :=
    { toFun := fun v ↦ (![v.1.1, v.1.2], v.2)
      invFun := fun w ↦ ((w.1 0, w.1 1), w.2)
      left_inv := fun v ↦ by simp
      right_inv := fun w ↦ Prod.ext (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)) rfl }
  refine isGraphAmenable_of_bounded_lattice e fun u v huv ↦ ?_
  rcases u with ⟨⟨a, b⟩, i⟩; rcases v with ⟨⟨c, d⟩, j⟩
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    (fin_cases i <;> fin_cases j <;> simp [kagomeNeighbors, e, abs_le] at huv ⊢ <;> omega)

/-- 7. The infinite 3D diamond lattice graph on `(Fin 3 → ℤ) × Bool`, joining each `(x, false)` to
`(y, true)` iff `y = x` or `y = x - eᵢ` (`i = 0, 1, 2`), with vertex degree `d = 4`. -/
def diamondLatticeGraph : SimpleGraph ((Fin 3 → ℤ) × Bool) where
  Adj u v :=
    (u.2 = false ∧ v.2 = true ∧
        (v.1 = u.1 ∨ v.1 = u.1 - Pi.single 0 1 ∨ v.1 = u.1 - Pi.single 1 1 ∨
          v.1 = u.1 - Pi.single 2 1)) ∨
      (u.2 = true ∧ v.2 = false ∧
        (u.1 = v.1 ∨ u.1 = v.1 - Pi.single 0 1 ∨ u.1 = v.1 - Pi.single 1 1 ∨
          u.1 = v.1 - Pi.single 2 1))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

@[simp]
lemma diamondLatticeGraph_adj_false_true (x y : Fin 3 → ℤ) :
    diamondLatticeGraph.Adj (x, false) (y, true) ↔
      y = x ∨ y = x - Pi.single 0 1 ∨ y = x - Pi.single 1 1 ∨ y = x - Pi.single 2 1 := by
  simp [diamondLatticeGraph]

/-- `diamondLatticeGraph` is `4`-regular. -/
theorem isRegularOfDeg_diamondLatticeGraph : IsRegularOfDeg diamondLatticeGraph 4 := by
  let step : Option (Fin 3) → (Fin 3 → ℤ)
    | none => 0
    | some i => -Pi.single i 1
  have hinj : Function.Injective step := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exfalso; have hv := congrFun h j; simp [step] at hv
    | some i =>
      cases b with
      | none => exfalso; have hv := congrFun h i; simp [step] at hv
      | some j =>
        congr 1; by_contra hij
        have hv := congrFun h i; simp [step, Pi.single_eq_of_ne hij] at hv
  refine isRegularOfDeg_bipartiteSublattice diamondLatticeGraph
    ((univ : Finset (Option (Fin 3))).map ⟨step, hinj⟩) (by simp)
    (fun x y ↦ ?_) (fun x y b ↦ by cases b <;> simp [diamondLatticeGraph])
  simp only [diamondLatticeGraph_adj_false_true, mem_map, mem_univ, true_and,
    Function.Embedding.coeFn_mk, Option.exists]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (by simp [step])
    · exact Or.inr ⟨0, by simp [step]⟩
    · exact Or.inr ⟨1, by simp [step]⟩
    · exact Or.inr ⟨2, by simp [step]⟩
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl (sub_eq_zero.mp h.symm)
    · fin_cases i
      · exact Or.inr (Or.inl (by ext k; have hk := congrFun h k; simp [step] at hk ⊢; omega))
      · exact Or.inr (Or.inr (Or.inl (by
          ext k; have hk := congrFun h k; simp [step] at hk ⊢; omega)))
      · exact Or.inr (Or.inr (Or.inr (by
          ext k; have hk := congrFun h k; simp [step] at hk ⊢; omega)))

/-- Explicit proper `2`-coloring of `diamondLatticeGraph` by sublattice index. -/
def diamondLatticeColoring : diamondLatticeGraph.Coloring (Fin 2) :=
  Coloring.mk (fun u ↦ if u.2 then 1 else 0) fun h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]

/-- `diamondLatticeGraph` is bipartite. -/
theorem isBipartite_diamondLatticeGraph : diamondLatticeGraph.IsBipartite :=
  ⟨diamondLatticeColoring⟩

/-- `diamondLatticeGraph` is amenable. -/
theorem isGraphAmenable_diamondLatticeGraph : IsGraphAmenable diamondLatticeGraph := by
  refine isGraphAmenable_of_bounded_lattice (Equiv.refl _) fun u v huv i ↦ ?_
  rw [Equiv.refl_apply, Equiv.refl_apply, abs_le]
  have hsingle : ∀ j : Fin 3, |(Pi.single j (1 : ℤ) : Fin 3 → ℤ) i| ≤ 1 := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  rcases huv with ⟨_, _, h | h | h | h⟩ | ⟨_, _, h | h | h | h⟩
  · rw [h]; omega
  · have hi := congrFun h i; have hs := abs_le.mp (hsingle 0); simp at hi; omega
  · have hi := congrFun h i; have hs := abs_le.mp (hsingle 1); simp at hi; omega
  · have hi := congrFun h i; have hs := abs_le.mp (hsingle 2); simp at hi; omega
  · rw [h]; omega
  · have hi := congrFun h i; have hs := abs_le.mp (hsingle 0); simp at hi; omega
  · have hi := congrFun h i; have hs := abs_le.mp (hsingle 1); simp at hi; omega
  · have hi := congrFun h i; have hs := abs_le.mp (hsingle 2); simp at hi; omega

/-- 8. The infinite 4D hypercubic lattice graph on `ℤ⁴` (`Fin 4 → ℤ`), with vertex degree
`d = 8`. -/
def hypercubic4LatticeGraph : SimpleGraph (Fin 4 → ℤ) where
  Adj x y := ∑ i : Fin 4, |y i - x i| = 1
  symm := ⟨fun _ _ h ↦ by simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp]
lemma hypercubic4LatticeGraph_adj (x y : Fin 4 → ℤ) :
    hypercubic4LatticeGraph.Adj x y ↔ ∑ i : Fin 4, |y i - x i| = 1 := Iff.rfl

/-- `hypercubic4LatticeGraph` is `8`-regular. -/
theorem isRegularOfDeg_hypercubic4LatticeGraph : IsRegularOfDeg hypercubic4LatticeGraph 8 :=
  isRegularOfDeg_hypercubic 4 hypercubic4LatticeGraph fun _ _ ↦ Iff.rfl

/-- Explicit proper `2`-coloring of `hypercubic4LatticeGraph` by coordinate-sum parity. -/
def hypercubic4LatticeColoring : hypercubic4LatticeGraph.Coloring (Fin 2) :=
  Coloring.mk hypercubicParityColor fun hxy ↦ hypercubicParityColor_ne_of_sum_abs_eq_one hxy

/-- `hypercubic4LatticeGraph` is bipartite. -/
theorem isBipartite_hypercubic4LatticeGraph : hypercubic4LatticeGraph.IsBipartite :=
  ⟨hypercubic4LatticeColoring⟩

/-- `hypercubic4LatticeGraph` is amenable. -/
theorem isGraphAmenable_hypercubic4LatticeGraph : IsGraphAmenable hypercubic4LatticeGraph :=
  isGraphAmenable_of_bounded_lattice (F := PUnit.{1}) (Equiv.prodPUnit (Fin 4 → ℤ)).symm
    fun _ _ hxy i ↦ (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans hxy.le


end Papers.arxiv_2510_15546
