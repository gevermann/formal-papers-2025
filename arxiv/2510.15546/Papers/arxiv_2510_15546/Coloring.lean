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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.GroupTheory.Perm.Fin

/-!
# Ordered Colorings and Color-Sorting Parity

This module formalizes the combinatorial foundations of Section 5 of Ennaceur and Jadlaoui
(`arXiv:2510.15546`): proper ordered vertex colorings of simple graphs, the greedy `ℕ`-coloring of
every countable graph, the color-sorting permutation `π_c` and color sign `S` on simplices, the
codimension-one face color-parity relation, and the three-color counterexample showing the
necessity of the color-rank term `j_i = π_c⁻¹(i)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `IsOrderedColorable`, `isOrderedColorable_of_coloring`: proper vertex colorings into linearly
  ordered types.
* `greedyNatColoring`, `exists_nat_coloring_of_countable`, `isOrderedColorable_of_countable`:
  greedy `ℕ`-coloring of every countable graph.
* `coloring_injective_on_clique`, `card_le_of_clique_coloring`: clique injectivity and bound
  `k + 1 ≤ p` for `(Fin p)`-colored graphs.
* `sortPerm`, `strictMono_comp_sortPerm`, `sortPerm_unique`, `sortPerm_comp_perm`,
  `sortPerm_of_strictMono`, `sortPerm_face_of_strictMono`: color-sorting permutations.
* `colorSign`, `colorSign_comp_perm`, `colorSign_comp_even_perm`: color sign `ℤˣ`.
* `permParity`, `sign_sortPerm_face`, `colorSign_face`, `colorSign_face_div_complex`,
  `permParity_sortPerm_face`: codimension-one face color-parity formulas.
* `sign_sortPerm_three_one_two`, `sortPerm_inv_three_one_two_two`,
  `sign_sortPerm_face_three_one_two_two`, `sign_sortPerm_face_three_one_two_ne`,
  `permParity_sortPerm_face_three_one_two_ne`: counterexample witness for `![3, 1, 2]` at `i = 2`.

## Source correspondence

* `def:coloring` (`0712_v26.tex`, lines 906–918): `IsOrderedColorable`,
  `isOrderedColorable_of_colorable`, `greedyNatColoring`, `exists_nat_coloring_of_countable`,
  `isOrderedColorable_of_countable`, `coloring_injective_on_clique`.
* Section 5, Example 3 (`0712_v26.tex`, line 1114): `card_le_of_clique_coloring`.
* Equation `(5.1)` / `eq:color-sign` (`0712_v26.tex`, lines 922–928): `sortPerm`,
  `strictMono_comp_sortPerm`, `sortPerm_unique`, `sortPerm_comp_perm`, `colorSign`,
  `colorSign_comp_perm`, `colorSign_comp_even_perm`.
* `lem:color-parity` and `eq:color-parity-correct` (`0712_v26.tex`, lines 932–965):
  `sign_sortPerm_face`, `colorSign_face`, `colorSign_face_div_complex`,
  `permParity_sortPerm_face`, `sortPerm_face_of_strictMono`.
* `rem:color-parity-correction` (`0712_v26.tex`, lines 943–945):
  `sign_sortPerm_three_one_two`, `sortPerm_inv_three_one_two_two`,
  `sign_sortPerm_face_three_one_two_two`, `sign_sortPerm_face_three_one_two_ne`,
  `permParity_sortPerm_face_three_one_two_ne`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2510_15546

/-! ### Ordered colorings and greedy `ℕ`-colorings -/

section OrderedColoring

/-- A simple graph `G` is ordered-colorable if it admits a proper vertex coloring with values in
some linearly ordered color type. -/
def IsOrderedColorable {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (C : Type u) (_ : LinearOrder C), Nonempty (G.Coloring C)

theorem isOrderedColorable_def {V : Type u} (G : SimpleGraph V) :
    IsOrderedColorable G ↔ ∃ (C : Type u) (_ : LinearOrder C), Nonempty (G.Coloring C) :=
  Iff.rfl

/-- Any proper vertex coloring of `G` into a linearly ordered type `C` (in any universe) witnesses
`IsOrderedColorable G`, obtained by pulling the linear order back to the color-equivalence quotient
of `V`. -/
theorem isOrderedColorable_of_coloring {V : Type u} {G : SimpleGraph V} {C : Type v}
    [LinearOrder C] (c : G.Coloring C) : IsOrderedColorable G := by
  let instLO : LinearOrder (Quotient (Setoid.ker c)) :=
    LinearOrder.lift' (Setoid.kerLift c) (Setoid.kerLift_injective c)
  refine ⟨Quotient (Setoid.ker c), instLO, ⟨SimpleGraph.Coloring.mk (Quotient.mk _) ?_⟩⟩
  intro x y hadj hq
  exact c.valid hadj (Quotient.exact hq)

/-- Every `p`-colorable graph is ordered-colorable via the standard linear order on `Fin p`. -/
theorem isOrderedColorable_of_colorable {V : Type u} {G : SimpleGraph V} {p : ℕ}
    (h : G.Colorable p) : IsOrderedColorable G := by
  obtain ⟨c⟩ := h
  exact isOrderedColorable_of_coloring c

/-- The greedy proper `ℕ`-coloring of a simple graph on `ℕ`, assigning to each vertex `n` the
least natural number not used by any adjacent predecessor `m < n`. -/
noncomputable def greedyNatColoring (G : SimpleGraph ℕ) : G.Coloring ℕ :=
  let color : ℕ → ℕ :=
    Nat.lt_wfRel.wf.fix fun n rec ↦
      sInf {c : ℕ | ∀ (m : ℕ) (hm : m < n), G.Adj m n → rec m hm ≠ c}
  SimpleGraph.Coloring.mk color fun {x y} hadj ↦ by
    have hcolor : ∀ n, color n = sInf {c : ℕ | ∀ m < n, G.Adj m n → color m ≠ c} := fun n ↦
      WellFounded.fix_eq _ _ n
    have hmem : ∀ n, color n ∈ {c : ℕ | ∀ m < n, G.Adj m n → color m ≠ c} := fun n ↦ by
      rw [hcolor n]
      refine Nat.sInf_mem ⟨(Finset.range n).sup color + 1, fun m hm _ heq ↦ ?_⟩
      have hle : color m ≤ (Finset.range n).sup color :=
        Finset.le_sup (f := color) (Finset.mem_range.mpr hm)
      omega
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hmem y x hlt hadj
    · exact (G.ne_of_adj hadj rfl).elim
    · exact (hmem x y hgt hadj.symm).symm

/-- Under `greedyNatColoring G`, vertex `n` receives a color at most `c` whenever `c` is avoided by
all adjacent predecessors `m < n`. -/
theorem greedyNatColoring_le_of_forall_lt {G : SimpleGraph ℕ} {n c : ℕ}
    (hc : ∀ m < n, G.Adj m n → greedyNatColoring G m ≠ c) :
    greedyNatColoring G n ≤ c := by
  have hcolor : greedyNatColoring G n =
      sInf {k : ℕ | ∀ m < n, G.Adj m n → greedyNatColoring G m ≠ k} :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ n
  rw [hcolor]
  exact Nat.sInf_le hc

/-- Every natural number strictly below `greedyNatColoring G n` occurs as the color of some
adjacent predecessor `m < n`. -/
theorem exists_lt_adj_of_lt_greedyNatColoring {G : SimpleGraph ℕ} {n c : ℕ}
    (hc : c < greedyNatColoring G n) :
    ∃ m < n, G.Adj m n ∧ greedyNatColoring G m = c := by
  by_contra! h
  exact hc.not_ge (greedyNatColoring_le_of_forall_lt h)

/-- Every simple graph on a countable vertex type admits a proper vertex coloring with values in
`ℕ`, constructed greedily along an injection of `V` into `ℕ`. -/
theorem exists_nat_coloring_of_countable {V : Type u} [Countable V] (G : SimpleGraph V) :
    Nonempty (G.Coloring ℕ) := by
  obtain ⟨e, he⟩ := exists_injective_nat V
  let G' : SimpleGraph ℕ :=
    { Adj a b := ∃ x y, G.Adj x y ∧ e x = a ∧ e y = b
      symm := ⟨fun _ _ ⟨x, y, hadj, hx, hy⟩ ↦ ⟨y, x, hadj.symm, hy, hx⟩⟩
      loopless := ⟨fun a ⟨x, y, hadj, hx, hy⟩ ↦ G.ne_of_adj hadj (he (hx.trans hy.symm))⟩ }
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ greedyNatColoring G' (e v)) fun {x y} hadj ↦ ?_⟩
  exact (greedyNatColoring G').valid ⟨x, y, hadj, rfl, rfl⟩

/-- Every simple graph on a countable vertex type is ordered-colorable. -/
theorem isOrderedColorable_of_countable {V : Type u} [Countable V] (G : SimpleGraph V) :
    IsOrderedColorable G := by
  obtain ⟨c⟩ := exists_nat_coloring_of_countable G
  exact isOrderedColorable_of_coloring c

/-- Any proper vertex coloring is injective on the vertices of an ordered `(k + 1)`-clique. -/
theorem coloring_injective_on_clique {V : Type*} {G : SimpleGraph V} {C : Type*}
    (c : G.Coloring C) {k : ℕ} {x : Fin (k + 1) → V}
    (hx : ∀ i j, i ≠ j → G.Adj (x i) (x j)) :
    Function.Injective (c ∘ x) :=
  c.injective_comp_of_pairwise_adj x fun _ _ hne ↦ hx _ _ hne

/-- If a graph admits a proper `(Fin p)`-coloring and contains a `(k + 1)`-clique, then
`k + 1 ≤ p`. -/
theorem card_le_of_clique_coloring {V : Type*} {G : SimpleGraph V} {p k : ℕ}
    (c : G.Coloring (Fin p)) {x : Fin (k + 1) → V}
    (hx : ∀ i j, i ≠ j → G.Adj (x i) (x j)) :
    k + 1 ≤ p := by
  simpa using Fintype.card_le_of_injective (c ∘ x) (coloring_injective_on_clique c hx)

end OrderedColoring

/-! ### Color-sorting permutation and color sign -/

section SortPermAndColorSign

variable {n : ℕ} {C : Type*} [LinearOrder C]

/-- The permutation of `Fin n` that sorts a tuple `f : Fin n → C` into nondecreasing order
(and strictly increasing order whenever `f` is injective). -/
def sortPerm (f : Fin n → C) : Equiv.Perm (Fin n) := Tuple.sort f

theorem sortPerm_def (f : Fin n → C) : sortPerm f = Tuple.sort f := rfl

/-- Composing any tuple `f` with `sortPerm f` produces a monotone tuple. -/
theorem monotone_comp_sortPerm (f : Fin n → C) : Monotone (f ∘ sortPerm f) :=
  Tuple.monotone_sort f

/-- Composing an injective tuple `f` with `sortPerm f` produces a strictly monotone tuple. -/
theorem strictMono_comp_sortPerm {f : Fin n → C} (hf : Function.Injective f) :
    StrictMono (f ∘ sortPerm f) :=
  (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)

/-- For an injective tuple `f`, `sortPerm f` is the unique permutation `π` such that `f ∘ π` is
strictly monotone. -/
theorem sortPerm_unique {f : Fin n → C} (hf : Function.Injective f) {π : Equiv.Perm (Fin n)}
    (hπ : StrictMono (f ∘ π)) : π = sortPerm f :=
  DFunLike.coe_injective <| hf.comp_left <| Tuple.comp_sort_eq_comp_iff_monotone.mpr hπ.monotone

/-- Precomposing an injective tuple `f` with a permutation `σ` transforms `sortPerm` by left
multiplication with `σ⁻¹`. -/
theorem sortPerm_comp_perm {f : Fin n → C} (hf : Function.Injective f) (σ : Equiv.Perm (Fin n)) :
    sortPerm (f ∘ σ) = σ⁻¹ * sortPerm f := by
  symm
  refine sortPerm_unique (hf.comp σ.injective) ?_
  have hcomp : (f ∘ σ) ∘ ⇑(σ⁻¹ * sortPerm f) = f ∘ sortPerm f := by ext j; simp
  exact hcomp ▸ strictMono_comp_sortPerm hf

/-- Sorting a permuted tuple `x ∘ σ` according to the permuted colors `f ∘ σ` recovers the same
canonical representative `x ∘ sortPerm f` whenever `f` is injective. -/
theorem comp_perm_comp_sortPerm {α : Type*} (x : Fin n → α) {f : Fin n → C}
    (hf : Function.Injective f) (σ : Equiv.Perm (Fin n)) :
    (x ∘ σ) ∘ sortPerm (f ∘ σ) = x ∘ sortPerm f := by
  rw [sortPerm_comp_perm hf σ]; ext j; simp

@[simp]
theorem comp_sortPerm_comp_perm (f : Fin n → C) (σ : Equiv.Perm (Fin n)) :
    (f ∘ σ) ∘ sortPerm (f ∘ σ) = f ∘ sortPerm f :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

/-- If `f` is strictly monotone, its sorting permutation is `1`. -/
theorem sortPerm_of_strictMono {f : Fin n → C} (hf : StrictMono f) : sortPerm f = 1 :=
  Tuple.sort_eq_refl_iff_monotone.mpr hf.monotone

@[simp]
theorem sortPerm_comp_sortPerm (f : Fin n → C) : sortPerm (f ∘ sortPerm f) = 1 :=
  Tuple.sort_eq_refl_iff_monotone.mpr (Tuple.monotone_sort f)

/-- The color sign `S(f) ∈ ℤˣ` of a tuple `f : Fin n → C`, defined as the sign of `sortPerm f`. -/
def colorSign (f : Fin n → C) : ℤˣ := Equiv.Perm.sign (sortPerm f)

theorem colorSign_def (f : Fin n → C) : colorSign f = Equiv.Perm.sign (sortPerm f) := rfl

/-- A strictly monotone tuple has color sign `1`. -/
theorem colorSign_of_strictMono {f : Fin n → C} (hf : StrictMono f) : colorSign f = 1 := by
  rw [colorSign_def, sortPerm_of_strictMono hf, map_one]

@[simp]
theorem colorSign_comp_sortPerm (f : Fin n → C) : colorSign (f ∘ sortPerm f) = 1 := by
  rw [colorSign_def, sortPerm_comp_sortPerm, map_one]

/-- Precomposing an injective tuple `f` with a permutation `σ` multiplies `colorSign f` by
`Equiv.Perm.sign σ`. -/
theorem colorSign_comp_perm {f : Fin n → C} (hf : Function.Injective f) (σ : Equiv.Perm (Fin n)) :
    colorSign (f ∘ σ) = Equiv.Perm.sign σ * colorSign f := by
  rw [colorSign_def, colorSign_def, sortPerm_comp_perm hf σ, map_mul, map_inv,
    Int.units_inv_eq_self]

/-- Precomposing an injective tuple `f` with an even permutation leaves `colorSign f` unchanged. -/
theorem colorSign_comp_even_perm {f : Fin n → C} (hf : Function.Injective f)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) :
    colorSign (f ∘ σ) = colorSign f := by
  rw [colorSign_comp_perm hf σ, hσ, one_mul]

end SortPermAndColorSign

/-! ### Face color-parity formulas -/

section FaceParity

/-- The additive parity `ε(π) ∈ ZMod 2` of a permutation `π`, equal to `0` when `π` is even and
`1` when `π` is odd. -/
def permParity {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : ZMod 2 :=
  if Equiv.Perm.sign π = 1 then 0 else 1

theorem permParity_def {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    permParity π = if Equiv.Perm.sign π = 1 then 0 else 1 := rfl

private def unitsParity (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

private lemma unitsParity_mul (u v : ℤˣ) :
    unitsParity (u * v) = unitsParity u + unitsParity v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private lemma unitsParity_neg_one_pow (m : ℕ) :
    unitsParity ((-1 : ℤˣ) ^ m) = (m : ZMod 2) := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, unitsParity_mul, ih, Nat.cast_add, Nat.cast_one]; rfl

@[simp]
theorem permParity_one {α : Type*} [Fintype α] [DecidableEq α] :
    permParity (1 : Equiv.Perm α) = 0 := by simp [permParity]

@[simp]
theorem permParity_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    permParity π = 0 ↔ Equiv.Perm.sign π = 1 := by simp [permParity]

@[simp]
theorem permParity_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    permParity π = 1 ↔ Equiv.Perm.sign π = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [permParity, h]

/-- The additive parity of a product of permutations is the sum of their parities in `ZMod 2`. -/
theorem permParity_mul {α : Type*} [Fintype α] [DecidableEq α] (π τ : Equiv.Perm α) :
    permParity (π * τ) = permParity π + permParity τ := by
  change unitsParity (Equiv.Perm.sign (π * τ)) =
    unitsParity (Equiv.Perm.sign π) + unitsParity (Equiv.Perm.sign τ)
  rw [map_mul, unitsParity_mul]

@[simp]
theorem permParity_inv {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    permParity π⁻¹ = permParity π := by simp [permParity]

@[simp]
theorem neg_one_pow_permParity_val {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    (-1 : ℤˣ) ^ (permParity π).val = Equiv.Perm.sign π := by
  rw [permParity]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> decide

/-- Every codimension-one face `f ∘ i.succAbove` of a strictly monotone tuple `f` is already
strictly monotone, so its sorting permutation is `1`. -/
theorem sortPerm_face_of_strictMono {k : ℕ} {C : Type*} [LinearOrder C] {f : Fin (k + 2) → C}
    (hf : StrictMono f) (i : Fin (k + 2)) :
    sortPerm (f ∘ i.succAbove) = 1 :=
  sortPerm_of_strictMono (hf.comp (Fin.strictMono_succAbove i))

/-- Face color-parity formula in `ℤˣ`: for an injective color tuple `f : Fin (k + 2) → C` and face
index `i : Fin (k + 2)`, the sign of the face-sorting permutation `sortPerm (f ∘ i.succAbove)`
equals `Equiv.Perm.sign (sortPerm f) * (-1) ^ (i + (sortPerm f)⁻¹ i)`. -/
theorem sign_sortPerm_face {k : ℕ} {C : Type*} [LinearOrder C]
    (f : Fin (k + 2) → C) (hf : Function.Injective f) (i : Fin (k + 2)) :
    Equiv.Perm.sign (sortPerm (f ∘ i.succAbove)) =
      Equiv.Perm.sign (sortPerm f) * (-1 : ℤˣ) ^ ((i : ℕ) + ((sortPerm f)⁻¹ i : ℕ)) := by
  set π : Equiv.Perm (Fin (k + 2)) := sortPerm f
  set j : Fin (k + 2) := π⁻¹ i
  let Θ : Equiv.Perm (Fin (k + 2)) := i.cycleRange * π * j.cycleRange.symm
  have hπj : π j = i := π.apply_symm_apply i
  have hΘ0 : Θ 0 = 0 := by
    simp [Θ, hπj]
  let e : Equiv.Perm (Fin (k + 1)) := (Equiv.Perm.decomposeFin Θ).2
  have hΘ_decomp : Θ = Equiv.Perm.decomposeFin.symm (0, e) := by
    have hp : (Equiv.Perm.decomposeFin Θ).1 = 0 := by
      calc
        (Equiv.Perm.decomposeFin Θ).1 =
            Equiv.Perm.decomposeFin.symm
              ((Equiv.Perm.decomposeFin Θ).1, (Equiv.Perm.decomposeFin Θ).2) 0 :=
          (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
        _ = Θ 0 := congrArg (· 0) (Equiv.Perm.decomposeFin.symm_apply_apply Θ)
        _ = 0 := hΘ0
    exact (Equiv.Perm.decomposeFin.symm_apply_apply Θ).symm.trans
      (congrArg Equiv.Perm.decomposeFin.symm (Prod.ext hp rfl))
  have he_succAbove : ∀ m : Fin (k + 1), i.succAbove (e m) = π (j.succAbove m) := fun m ↦ by
    have hm : Θ m.succ = (e m).succ := by
      rw [hΘ_decomp, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    have hm' : i.cycleRange (π (j.succAbove m)) = (e m).succ := by
      simpa [Θ] using hm
    calc
      i.succAbove (e m) = i.cycleRange.symm (e m).succ := (Fin.cycleRange_symm_succ i (e m)).symm
      _ = i.cycleRange.symm (i.cycleRange (π (j.succAbove m))) := by rw [← hm']
      _ = π (j.succAbove m) := i.cycleRange.symm_apply_apply _
  have he_eq : e = sortPerm (f ∘ i.succAbove) := by
    refine sortPerm_unique (hf.comp (Fin.succAbove_right_injective)) ?_
    have hcomp : (f ∘ i.succAbove) ∘ e = (f ∘ π) ∘ j.succAbove := by
      ext m
      exact congrArg f (he_succAbove m)
    rw [hcomp]
    exact (strictMono_comp_sortPerm hf).comp (Fin.strictMono_succAbove j)
  have hsign : Equiv.Perm.sign Θ = Equiv.Perm.sign e := by
    rw [hΘ_decomp, Equiv.Perm.decomposeFin.symm_sign]
    simp
  have hΘ_sign :
      Equiv.Perm.sign Θ = Equiv.Perm.sign π * (-1 : ℤˣ) ^ ((i : ℕ) + (j : ℕ)) := by
    have hj_symm : Equiv.Perm.sign j.cycleRange.symm = (-1 : ℤˣ) ^ (j : ℕ) := by
      change Equiv.Perm.sign (j.cycleRange)⁻¹ = (-1 : ℤˣ) ^ (j : ℕ)
      rw [map_inv, Int.units_inv_eq_self, Fin.sign_cycleRange]
    rw [show Θ = i.cycleRange * π * j.cycleRange.symm from rfl, map_mul, map_mul,
      Fin.sign_cycleRange, hj_symm, pow_add]
    ac_rfl
  rw [← he_eq, ← hsign, hΘ_sign]

/-- Face color-sign formula: omitting vertex `i` from an injective color tuple `f` multiplies
`colorSign f` by `(-1) ^ (i + (sortPerm f)⁻¹ i)`. -/
theorem colorSign_face {k : ℕ} {C : Type*} [LinearOrder C]
    (f : Fin (k + 2) → C) (hf : Function.Injective f) (i : Fin (k + 2)) :
    colorSign (f ∘ i.succAbove) =
      colorSign f * (-1 : ℤˣ) ^ ((i : ℕ) + ((sortPerm f)⁻¹ i : ℕ)) :=
  sign_sortPerm_face f hf i

/-- Complex ratio form of the face color-sign formula: the ratio of the face color sign to the
simplex color sign in `ℂ` equals `(-1) ^ (i + (sortPerm f)⁻¹ i)`. -/
theorem colorSign_face_div_complex {k : ℕ} {C : Type*} [LinearOrder C]
    (f : Fin (k + 2) → C) (hf : Function.Injective f) (i : Fin (k + 2)) :
    ((colorSign (f ∘ i.succAbove) : ℤ) : ℂ) / ((colorSign f : ℤ) : ℂ) =
      (-1 : ℂ) ^ ((i : ℕ) + ((sortPerm f)⁻¹ i : ℕ)) := by
  have hne : ((colorSign f : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (colorSign f) with h | h <;> simp [h]
  have hmul : ((colorSign (f ∘ i.succAbove) : ℤ) : ℂ) =
      ((colorSign f : ℤ) : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + ((sortPerm f)⁻¹ i : ℕ)) := by
    rw [colorSign_face f hf i, Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hmul, mul_div_cancel_left₀ _ hne]

/-- Congruence form of the face color-parity formula in `ZMod 2`:
`ε(π_{c,i}) = ε(π_c) + i + π_c⁻¹(i)` in `ZMod 2`. -/
theorem permParity_sortPerm_face {k : ℕ} {C : Type*} [LinearOrder C]
    (f : Fin (k + 2) → C) (hf : Function.Injective f) (i : Fin (k + 2)) :
    permParity (sortPerm (f ∘ i.succAbove)) =
      permParity (sortPerm f) + ((i : ℕ) : ZMod 2) + (((sortPerm f)⁻¹ i : ℕ) : ZMod 2) := by
  change unitsParity (Equiv.Perm.sign (sortPerm (f ∘ i.succAbove))) =
    unitsParity (Equiv.Perm.sign (sortPerm f)) + ((i : ℕ) : ZMod 2) +
      (((sortPerm f)⁻¹ i : ℕ) : ZMod 2)
  rw [sign_sortPerm_face f hf i, unitsParity_mul, unitsParity_neg_one_pow, Nat.cast_add, add_assoc]

end FaceParity

/-! ### Concrete three-color witness (`![3, 1, 2]`, `i = 2`) -/

section ParityCounterexample

private lemma injective_three_one_two : Function.Injective (![3, 1, 2] : Fin 3 → ℕ) := by decide

private lemma sortPerm_three_one_two : sortPerm (![3, 1, 2] : Fin 3 → ℕ) = finRotate 3 :=
  (sortPerm_unique injective_three_one_two (by decide)).symm

private lemma sortPerm_face_three_one_two_two :
    sortPerm ((![3, 1, 2] : Fin 3 → ℕ) ∘ (2 : Fin 3).succAbove) = Equiv.swap 0 1 :=
  (sortPerm_unique (injective_three_one_two.comp Fin.succAbove_right_injective) (by decide)).symm

/-- For the color tuple `f = ![3, 1, 2] : Fin 3 → ℕ`, the sorting permutation is the 3-cycle
`(0 1 2)` and therefore has sign `1`. -/
theorem sign_sortPerm_three_one_two :
    Equiv.Perm.sign (sortPerm (![3, 1, 2] : Fin 3 → ℕ)) = 1 := by
  rw [sortPerm_three_one_two, sign_finRotate]
  rfl

/-- For `f = ![3, 1, 2] : Fin 3 → ℕ`, the color `f 2 = 2` has sorted rank `(sortPerm f)⁻¹ 2 = 1`. -/
theorem sortPerm_inv_three_one_two_two :
    (sortPerm (![3, 1, 2] : Fin 3 → ℕ))⁻¹ 2 = 1 := by
  rw [sortPerm_three_one_two]
  decide

/-- Omitting index `i = 2` from `f = ![3, 1, 2] : Fin 3 → ℕ` leaves the face `![3, 1]`, whose
sorting permutation is a single transposition of sign `-1`. -/
theorem sign_sortPerm_face_three_one_two_two :
    Equiv.Perm.sign (sortPerm ((![3, 1, 2] : Fin 3 → ℕ) ∘ (2 : Fin 3).succAbove)) = -1 := by
  rw [sortPerm_face_three_one_two_two, Equiv.Perm.sign_swap (by decide)]

/-- Concrete witness that `Equiv.Perm.sign (sortPerm (f ∘ i.succAbove))` does not equal
`Equiv.Perm.sign (sortPerm f) * (-1) ^ i` in general without the color-rank exponent
`(sortPerm f)⁻¹ i`. -/
theorem sign_sortPerm_face_three_one_two_ne :
    Equiv.Perm.sign (sortPerm ((![3, 1, 2] : Fin 3 → ℕ) ∘ (2 : Fin 3).succAbove)) ≠
      Equiv.Perm.sign (sortPerm (![3, 1, 2] : Fin 3 → ℕ)) * (-1 : ℤˣ) ^ (2 : ℕ) := by
  rw [sign_sortPerm_face_three_one_two_two, sign_sortPerm_three_one_two]
  decide

/-- Concrete `ZMod 2` witness that `ε(π_{c,i}) ≠ ε(π_c) + i` for `f = ![3, 1, 2]` and `i = 2`. -/
theorem permParity_sortPerm_face_three_one_two_ne :
    permParity (sortPerm ((![3, 1, 2] : Fin 3 → ℕ) ∘ (2 : Fin 3).succAbove)) ≠
      permParity (sortPerm (![3, 1, 2] : Fin 3 → ℕ)) + ((2 : ℕ) : ZMod 2) := by
  rw [permParity_def, permParity_def, sign_sortPerm_face_three_one_two_two,
    sign_sortPerm_three_one_two]
  decide

end ParityCounterexample

end Papers.arxiv_2510_15546
