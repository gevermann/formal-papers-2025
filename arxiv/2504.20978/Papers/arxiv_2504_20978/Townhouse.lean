module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Townhouse Graphs and Prescribed `3`-Coloring Graph Sizes

This module formalizes the townhouse graph family `TH_n` and Lemma `lem:townhouse` from Section 3
of Shamil Asgarli, Sara Krehbiel, and Howard W. Levinson, "Coloring graphs as complete graph
invariants" (`arXiv:2504.20978`):

- `TownhouseVertex`, `townhouseGraph`: the `n`-house townhouse graph `TH_n` consisting of `n`
  consecutive `5`-vertex house graphs sharing vertical walls and consecutive roof gable edges.
- `townhouseGraph_connected`, `townhouseGraph_chromaticNumber`: for `n ≥ 1`, `TH_n` is connected
  and has chromatic number `3`.
- `townhouseColoring`, `townhouseColoringEquiv`, `townhousePerm`: explicit parameterization of
  all proper `3`-colorings of `TH_n` by `Equiv.Perm (Fin 3) × Fin (n + 2)` together with public
  eave/roof locking lemmas across colorings and recoloring edges.
- `recoloringGraph_townhouseGraph_iso`: for `n ≥ 1`, `(townhouseGraph n).recoloringGraph (Fin 3)`
  is isomorphic to `disjointUnion (fun _ : Fin 6 ↦ pathGraph (n + 2))`.
- `exists_chromaticThree_card_recoloringGraph` (`lem:townhouse`): for every `r ≥ 1`, there exists
  a finite `3`-chromatic graph whose `3`-coloring graph has `6 * r` vertices.

All results are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 1: Townhouse Graph `TH_n`, Adjacency, Connectivity, and Chromatic Number -/

section TownhouseDefinition

/-- Vertices of the `n`-house townhouse graph `TH_n`: `n + 1` floor vertices, `n + 1` eave
vertices, and `n` roof vertices. -/
inductive TownhouseVertex (n : ℕ) : Type
  | floor (i : Fin (n + 1))
  | eave (i : Fin (n + 1))
  | roof (k : Fin n)
  deriving DecidableEq

instance instFintypeTownhouseVertex (n : ℕ) : Fintype (TownhouseVertex n) :=
  let e : TownhouseVertex n ≃ Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n :=
    { toFun := fun v ↦ match v with
        | .floor i => .inl i
        | .eave i => .inr (.inl i)
        | .roof k => .inr (.inr k)
      invFun := fun x ↦ match x with
        | .inl i => .floor i
        | .inr (.inl i) => .eave i
        | .inr (.inr k) => .roof k
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun x ↦ by rcases x with i | (i | k) <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- The `n`-house townhouse graph `TH_n` (`n ≥ 1` in the source paper; also well-defined for
`n = 0`). -/
def townhouseGraph (n : ℕ) : SimpleGraph (TownhouseVertex n) where
  Adj u v := match u, v with
    | .floor i, .floor j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | .floor i, .eave j => i = j
    | .eave i, .floor j => i = j
    | .eave i, .eave j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | .eave i, .roof k => i = k.castSucc ∨ i = k.succ
    | .roof k, .eave i => i = k.castSucc ∨ i = k.succ
    | .roof k, .roof l => k.1 + 1 = l.1 ∨ l.1 + 1 = k.1
    | .floor _, .roof _ => False
    | .roof _, .floor _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> dsimp only at h ⊢ <;>
    first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> dsimp only at h <;> omega⟩

theorem townhouseGraph_def (n : ℕ) :
    (townhouseGraph n).Adj = fun u v ↦ match u, v with
      | .floor i, .floor j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      | .floor i, .eave j => i = j
      | .eave i, .floor j => i = j
      | .eave i, .eave j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      | .eave i, .roof k => i = k.castSucc ∨ i = k.succ
      | .roof k, .eave i => i = k.castSucc ∨ i = k.succ
      | .roof k, .roof l => k.1 + 1 = l.1 ∨ l.1 + 1 = k.1
      | .floor _, .roof _ => False
      | .roof _, .floor _ => False := by rfl

@[simp]
theorem townhouseGraph_adj_floor_floor {n : ℕ} (i j : Fin (n + 1)) :
    (townhouseGraph n).Adj (.floor i) (.floor j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  rfl

@[simp]
theorem townhouseGraph_adj_floor_eave {n : ℕ} (i j : Fin (n + 1)) :
    (townhouseGraph n).Adj (.floor i) (.eave j) ↔ i = j := by
  rfl

@[simp]
theorem townhouseGraph_adj_eave_floor {n : ℕ} (i j : Fin (n + 1)) :
    (townhouseGraph n).Adj (.eave i) (.floor j) ↔ i = j := by
  rfl

@[simp]
theorem townhouseGraph_adj_eave_eave {n : ℕ} (i j : Fin (n + 1)) :
    (townhouseGraph n).Adj (.eave i) (.eave j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  rfl

@[simp]
theorem townhouseGraph_adj_eave_roof {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (townhouseGraph n).Adj (.eave i) (.roof k) ↔ i = k.castSucc ∨ i = k.succ := by
  rfl

@[simp]
theorem townhouseGraph_adj_roof_eave {n : ℕ} (k : Fin n) (i : Fin (n + 1)) :
    (townhouseGraph n).Adj (.roof k) (.eave i) ↔ i = k.castSucc ∨ i = k.succ := by
  rfl

@[simp]
theorem townhouseGraph_adj_roof_roof {n : ℕ} (k l : Fin n) :
    (townhouseGraph n).Adj (.roof k) (.roof l) ↔ k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 := by
  rfl

@[simp]
theorem townhouseGraph_adj_floor_roof {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    ¬(townhouseGraph n).Adj (.floor i) (.roof k) := by
  exact id

@[simp]
theorem townhouseGraph_adj_roof_floor {n : ℕ} (k : Fin n) (i : Fin (n + 1)) :
    ¬(townhouseGraph n).Adj (.roof k) (.floor i) := by
  exact id

instance instDecidableRelTownhouseGraphAdj (n : ℕ) :
    DecidableRel (townhouseGraph n).Adj
  | .floor i, .floor j => decidable_of_iff _ (townhouseGraph_adj_floor_floor i j).symm
  | .floor i, .eave j => decidable_of_iff _ (townhouseGraph_adj_floor_eave i j).symm
  | .floor i, .roof k => isFalse (townhouseGraph_adj_floor_roof i k)
  | .eave i, .floor j => decidable_of_iff _ (townhouseGraph_adj_eave_floor i j).symm
  | .eave i, .eave j => decidable_of_iff _ (townhouseGraph_adj_eave_eave i j).symm
  | .eave i, .roof k => decidable_of_iff _ (townhouseGraph_adj_eave_roof i k).symm
  | .roof k, .floor i => isFalse (townhouseGraph_adj_roof_floor k i)
  | .roof k, .eave i => decidable_of_iff _ (townhouseGraph_adj_roof_eave k i).symm
  | .roof k, .roof l => decidable_of_iff _ (townhouseGraph_adj_roof_roof k l).symm

/-- Every townhouse graph `TH_n` is connected. -/
theorem townhouseGraph_connected (n : ℕ) : (townhouseGraph n).Connected := by
  have : Nonempty (TownhouseVertex n) := ⟨.floor 0⟩
  have hfloor : ∀ (m : ℕ) (hm : m < n + 1),
      (townhouseGraph n).Reachable (.floor 0) (.floor ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro hm; exact Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (Adj.reachable ?_)
      simp
  have hreach : ∀ v : TownhouseVertex n, (townhouseGraph n).Reachable (.floor 0) v := by
    intro v
    cases v with
    | floor i => exact hfloor i.1 i.2
    | eave i => exact (hfloor i.1 i.2).trans (Adj.reachable (by simp))
    | roof k =>
      have hadj1 : (townhouseGraph n).Adj (.floor k.castSucc) (.eave k.castSucc) := by simp
      have hadj2 : (townhouseGraph n).Adj (.eave k.castSucc) (.roof k) := by simp
      exact (hfloor k.castSucc.1 k.castSucc.2).trans
        (hadj1.reachable.trans hadj2.reachable)
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

end TownhouseDefinition

/-! ### Part 2: Canonical `3`-Colorings and Eave/Roof Locking -/

section TownhouseColorings

/-- Canonical residue class modulo `3` in `Fin 3`. -/
def modThree (m : ℕ) : Fin 3 :=
  ⟨m % 3, Nat.mod_lt m (by decide)⟩

theorem modThree_def (m : ℕ) :
    modThree m = ⟨m % 3, Nat.mod_lt m (by decide)⟩ := by rfl

@[simp]
theorem modThree_zero : modThree 0 = 0 := by rfl

theorem modThree_one : modThree 1 = 1 := by rfl

theorem modThree_two : modThree 2 = 2 := by rfl

@[simp]
theorem modThree_add_one (m : ℕ) : modThree (m + 1) = modThree m + 1 := by
  apply Fin.ext
  change (m + 1) % 3 = (m % 3 + 1) % 3
  omega

private lemma modThree_add_one_ne (m : ℕ) : modThree (m + 1) ≠ modThree m := by
  rw [modThree_add_one]
  intro h
  have : ∀ x : Fin 3, x + 1 ≠ x := by decide
  exact this (modThree m) h

private lemma modThree_ne_add_two (m : ℕ) : modThree m ≠ modThree m + 2 := by
  intro h
  have : ∀ x : Fin 3, x ≠ x + 2 := by decide
  exact this (modThree m) h

private lemma modThree_add_one_ne_add_two (m : ℕ) : modThree (m + 1) ≠ modThree m + 2 := by
  rw [modThree_add_one]
  intro h
  have : ∀ x : Fin 3, x + 1 ≠ x + 2 := by decide
  exact this (modThree m) h

private lemma floor_adj_valid {n : ℕ} (j : Fin (n + 2)) {i₁ i₂ : Fin (n + 1)}
    (h : i₁.1 + 1 = i₂.1) :
    modThree i₁.1 + (if i₁.1 < j.1 then 1 else 2) ≠
      modThree i₂.1 + (if i₂.1 < j.1 then 1 else 2) := by
  have hcast : modThree i₂.1 = modThree i₁.1 + 1 := by rw [← h, modThree_add_one]
  rw [hcast]
  have hall : ∀ x y z : Fin 3, (y = 1 ∨ y = 2) → (z = 1 ∨ z = 2) → (z = 2 → y = 2) →
      x + z ≠ x + 1 + y := by decide
  refine hall (modThree i₁.1) _ _ (by split_ifs <;> simp) (by split_ifs <;> simp) (fun h2 ↦ ?_)
  split_ifs at h2 ⊢ <;> first | exact False.elim ((by decide : (1 : Fin 3) ≠ 2) h2) | omega

private lemma floor_eave_valid (b : Fin 3) (hb : b = 1 ∨ b = 2) (m : ℕ) :
    modThree m + b ≠ modThree m := by
  have hall : ∀ x y : Fin 3, (y = 1 ∨ y = 2) → x + y ≠ x := by decide
  exact hall (modThree m) b hb

/-- The canonical proper `3`-coloring of `TH_n` determined by a color permutation
`σ : Equiv.Perm (Fin 3)` and a floor-path threshold `j : Fin (n + 2)`. -/
def townhouseColoring (n : ℕ) (σ : Equiv.Perm (Fin 3)) (j : Fin (n + 2)) :
    (townhouseGraph n).Coloring (Fin 3) :=
  let raw : TownhouseVertex n → Fin 3
    | .floor i => σ (modThree i.1 + if i.1 < j.1 then 1 else 2)
    | .eave i => σ (modThree i.1)
    | .roof k => σ (modThree k.1 + 2)
  Coloring.mk raw fun {u v} h ↦ by
    cases u with
    | floor i₁ =>
      cases v with
      | floor i₂ =>
        simp only [townhouseGraph_adj_floor_floor] at h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        rcases h with h12 | h21
        · exact floor_adj_valid j h12
        · exact (floor_adj_valid j h21).symm
      | eave i₂ =>
        simp only [townhouseGraph_adj_floor_eave] at h; subst h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        exact floor_eave_valid _ (by split_ifs <;> simp) i₁.1
      | roof k => exact False.elim (townhouseGraph_adj_floor_roof i₁ k h)
    | eave i₁ =>
      cases v with
      | floor i₂ =>
        simp only [townhouseGraph_adj_eave_floor] at h; subst h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        exact (floor_eave_valid _ (by split_ifs <;> simp) i₁.1).symm
      | eave i₂ =>
        simp only [townhouseGraph_adj_eave_eave] at h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        rcases h with h12 | h21
        · rw [← h12]; exact (modThree_add_one_ne i₁.1).symm
        · rw [← h21]; exact modThree_add_one_ne i₂.1
      | roof k =>
        simp only [townhouseGraph_adj_eave_roof] at h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        rcases h with rfl | rfl
        · exact modThree_ne_add_two k.1
        · exact modThree_add_one_ne_add_two k.1
    | roof k₁ =>
      cases v with
      | floor i => exact False.elim (townhouseGraph_adj_roof_floor k₁ i h)
      | eave i =>
        simp only [townhouseGraph_adj_roof_eave] at h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        rcases h with rfl | rfl
        · exact (modThree_ne_add_two k₁.1).symm
        · exact (modThree_add_one_ne_add_two k₁.1).symm
      | roof k₂ =>
        simp only [townhouseGraph_adj_roof_roof] at h
        simp only [raw, ne_eq, σ.injective.eq_iff]
        have hne : ∀ x : Fin 3, x + 2 ≠ x + 1 + 2 := by decide
        rcases h with h12 | h21
        · rw [← h12, modThree_add_one]; exact hne (modThree k₁.1)
        · rw [← h21, modThree_add_one]; exact (hne (modThree k₂.1)).symm

@[simp]
theorem townhouseColoring_floor (n : ℕ) (σ : Equiv.Perm (Fin 3)) (j : Fin (n + 2))
    (i : Fin (n + 1)) :
    townhouseColoring n σ j (.floor i) =
      σ (modThree i.1 + if i.1 < j.1 then 1 else 2) := by rfl

@[simp]
theorem townhouseColoring_eave (n : ℕ) (σ : Equiv.Perm (Fin 3)) (j : Fin (n + 2))
    (i : Fin (n + 1)) :
    townhouseColoring n σ j (.eave i) = σ (modThree i.1) := by rfl

@[simp]
theorem townhouseColoring_roof (n : ℕ) (σ : Equiv.Perm (Fin 3)) (j : Fin (n + 2))
    (k : Fin n) :
    townhouseColoring n σ j (.roof k) = σ (modThree k.1 + 2) := by rfl

/-- For `n ≥ 1`, every townhouse graph `TH_n` has chromatic number `3`. -/
theorem townhouseGraph_chromaticNumber {n : ℕ} (hn : 1 ≤ n) :
    (townhouseGraph n).chromaticNumber = 3 := by
  have hle : (townhouseGraph n).chromaticNumber ≤ 3 := by
    have hcol : (townhouseGraph n).Colorable 3 :=
      (townhouseColoring n (Equiv.refl _) 0).colorable
    simpa using hcol.chromaticNumber_le
  have hge : (3 : ℕ∞) ≤ (townhouseGraph n).chromaticNumber := by
    let k0 : Fin n := ⟨0, hn⟩
    let f : Fin 3 → TownhouseVertex n
      | 0 => .eave k0.castSucc
      | 1 => .eave k0.succ
      | 2 => .roof k0
    have hpair : Pairwise fun a b : Fin 3 ↦ (townhouseGraph n).Adj (f a) (f b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, k0, Fin.ext_iff]
    exact le_chromaticNumber_of_pairwise_adj (by simp) f hpair
  exact le_antisymm hle hge

private lemma fin3Triple_left_inv :
    ∀ c0 c1 c2 : Fin 3, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ∀ x : Fin 3, (fun y ↦ if y = c0 then (0 : Fin 3) else if y = c1 then 1 else 2)
        (match x with | 0 => c0 | 1 => c1 | 2 => c2) = x := by
  decide

private lemma fin3Triple_right_inv :
    ∀ c0 c1 c2 : Fin 3, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ∀ y : Fin 3, (match (if y = c0 then (0 : Fin 3) else if y = c1 then 1 else 2) with
        | 0 => c0 | 1 => c1 | 2 => c2) = y := by
  decide

/-- For `n ≥ 1`, the color permutation associated with any proper `3`-coloring `α` of `TH_n`,
sending `0 ↦ α (eave 0)`, `1 ↦ α (eave 1)`, and `2 ↦ α (roof 0)`. -/
def townhousePerm {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3)) :
    Equiv.Perm (Fin 3) :=
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let k0 : Fin n := ⟨0, hn⟩
  let c0 := α (.eave i0)
  let c1 := α (.eave i1)
  let c2 := α (.roof k0)
  { toFun := fun x ↦ match x with | 0 => c0 | 1 => c1 | 2 => c2
    invFun := fun y ↦ if y = c0 then 0 else if y = c1 then 1 else 2
    left_inv := fin3Triple_left_inv c0 c1 c2
      (α.valid (by simp [i0, i1]))
      (α.valid (by simp [i0, k0, Fin.ext_iff]))
      (α.valid (by simp [i1, k0, Fin.ext_iff]))
    right_inv := fin3Triple_right_inv c0 c1 c2
      (α.valid (by simp [i0, i1]))
      (α.valid (by simp [i0, k0, Fin.ext_iff]))
      (α.valid (by simp [i1, k0, Fin.ext_iff])) }

@[simp]
theorem townhousePerm_zero {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3)) :
    townhousePerm hn α 0 = α (.eave ⟨0, by omega⟩) := by rfl

@[simp]
theorem townhousePerm_one {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3)) :
    townhousePerm hn α 1 = α (.eave ⟨1, by omega⟩) := by rfl

@[simp]
theorem townhousePerm_two {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3)) :
    townhousePerm hn α 2 = α (.roof ⟨0, hn⟩) := by rfl

private lemma fin3_eq_add_one_of_ne :
    ∀ a x : Fin 3, x ≠ a → x ≠ a + 2 → x = a + 1 := by decide

private lemma fin3_eq_of_ne_add_one_add_two :
    ∀ a x : Fin 3, x ≠ a + 1 → x ≠ a + 2 → x = a := by decide

private lemma townhouse_eave_roof_eq_aux {n : ℕ} (hn : 1 ≤ n)
    (α : (townhouseGraph n).Coloring (Fin 3)) :
    ∀ m : ℕ,
      (∀ hm : m < n + 1, α (.eave ⟨m, hm⟩) = townhousePerm hn α (modThree m)) ∧
      (∀ hm' : m < n, α (.roof ⟨m, hm'⟩) = townhousePerm hn α (modThree m + 2)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun hm ↦ ?_, fun hm' ↦ ?_⟩
    · simp
    · simp
  | succ m ih =>
    have heave : ∀ hm : m + 1 < n + 1,
        α (.eave ⟨m + 1, hm⟩) = townhousePerm hn α (modThree (m + 1)) := by
      intro hm
      have hmn : m < n := by omega
      have hne1 : α (.eave ⟨m + 1, hm⟩) ≠ α (.eave ⟨m, by omega⟩) :=
        α.valid (by simp)
      have hne2 : α (.eave ⟨m + 1, hm⟩) ≠ α (.roof ⟨m, hmn⟩) :=
        α.valid (by simp [Fin.ext_iff])
      rw [ih.1 (by omega)] at hne1
      rw [ih.2 hmn] at hne2
      let σ := townhousePerm hn α
      have hx1 : σ.symm (α (.eave ⟨m + 1, hm⟩)) ≠ modThree m :=
        fun h ↦ hne1 (by simpa [σ] using congrArg σ h)
      have hx2 : σ.symm (α (.eave ⟨m + 1, hm⟩)) ≠ modThree m + 2 :=
        fun h ↦ hne2 (by simpa [σ] using congrArg σ h)
      have hxeq := fin3_eq_add_one_of_ne (modThree m) _ hx1 hx2
      rw [← modThree_add_one] at hxeq
      simpa [σ] using congrArg σ hxeq
    refine ⟨heave, fun hm' ↦ ?_⟩
    have hmn : m < n := by omega
    have hne1 : α (.roof ⟨m + 1, hm'⟩) ≠ α (.eave ⟨m + 1, by omega⟩) :=
      α.valid (by simp [Fin.ext_iff])
    have hne2 : α (.roof ⟨m + 1, hm'⟩) ≠ α (.roof ⟨m, hmn⟩) :=
      α.valid (by simp)
    rw [heave (by omega), modThree_add_one] at hne1
    rw [ih.2 hmn] at hne2
    let σ := townhousePerm hn α
    have hy1 : σ.symm (α (.roof ⟨m + 1, hm'⟩)) ≠ modThree m + 1 :=
      fun h ↦ hne1 (by simpa [σ] using congrArg σ h)
    have hy2 : σ.symm (α (.roof ⟨m + 1, hm'⟩)) ≠ modThree m + 2 :=
      fun h ↦ hne2 (by simpa [σ] using congrArg σ h)
    have hyeq := fin3_eq_of_ne_add_one_add_two (modThree m) _ hy1 hy2
    have hmod : modThree (m + 1) + 2 = modThree m := by
      rw [modThree_add_one, add_assoc]
      have : (1 + 2 : Fin 3) = 0 := by decide
      rw [this, add_zero]
    rw [← hmod] at hyeq
    simpa [σ] using congrArg σ hyeq

/-- For `n ≥ 1`, every proper `3`-coloring `α` of `TH_n` agrees on all eave vertices with
`townhousePerm hn α (modThree i.1)`. -/
theorem townhouse_eave_eq {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3))
    (i : Fin (n + 1)) :
    α (.eave i) = townhousePerm hn α (modThree i.1) := by
  exact (townhouse_eave_roof_eq_aux hn α i.1).1 i.2

/-- For `n ≥ 1`, every proper `3`-coloring `α` of `TH_n` agrees on all roof vertices with
`townhousePerm hn α (modThree k.1 + 2)`. -/
theorem townhouse_roof_eq {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3))
    (k : Fin n) :
    α (.roof k) = townhousePerm hn α (modThree k.1 + 2) := by
  exact (townhouse_eave_roof_eq_aux hn α k.1).2 k.2

private lemma fin3_eq_of_ne_pair :
    ∀ y1 y2 z1 z2 : Fin 3, y1 ≠ y2 → z1 ≠ y1 → z1 ≠ y2 → z2 ≠ y1 → z2 ≠ y2 → z1 = z2 := by
  decide

private lemma perm_fin3_eq_of_eq_two {σ₁ σ₂ : Equiv.Perm (Fin 3)} {a b : Fin 3}
    (hab : a ≠ b) (ha : σ₁ a = σ₂ a) (hb : σ₁ b = σ₂ b) : σ₁ = σ₂ := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · subst hxa; exact ha
  · by_cases hxb : x = b
    · subst hxb; exact hb
    · exact fin3_eq_of_ne_pair (σ₁ a) (σ₁ b) (σ₁ x) (σ₂ x)
        (σ₁.injective.ne hab) (σ₁.injective.ne hxa) (σ₁.injective.ne hxb)
        (ha ▸ σ₂.injective.ne hxa) (hb ▸ σ₂.injective.ne hxb)

/-- For `n ≥ 1`, two proper `3`-colorings of `TH_n` that agree on `eave 0` and `roof 0` have the
same eave/roof permutation and therefore agree on all eave and roof vertices. -/
theorem townhousePerm_eq_of_zero {n : ℕ} (hn : 1 ≤ n)
    {α β : (townhouseGraph n).Coloring (Fin 3)}
    (he0 : α (.eave ⟨0, by omega⟩) = β (.eave ⟨0, by omega⟩))
    (hr0 : α (.roof ⟨0, hn⟩) = β (.roof ⟨0, hn⟩)) :
    townhousePerm hn α = townhousePerm hn β :=
  perm_fin3_eq_of_eq_two (a := 0) (b := 2) (by decide) he0 hr0

/-- For `n ≥ 1`, two proper `3`-colorings of `TH_n` that agree on `eave n` and `roof (n - 1)`
have the same eave/roof permutation. -/
theorem townhousePerm_eq_of_last {n : ℕ} (hn : 1 ≤ n)
    {α β : (townhouseGraph n).Coloring (Fin 3)}
    (hen : α (.eave ⟨n, Nat.lt_succ_self n⟩) = β (.eave ⟨n, Nat.lt_succ_self n⟩))
    (hrn : α (.roof ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
      β (.roof ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    townhousePerm hn α = townhousePerm hn β := by
  have he := townhouse_eave_eq hn α ⟨n, Nat.lt_succ_self n⟩
  have he' := townhouse_eave_eq hn β ⟨n, Nat.lt_succ_self n⟩
  have hr := townhouse_roof_eq hn α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hr' := townhouse_roof_eq hn β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have h1 : townhousePerm hn α (modThree n) = townhousePerm hn β (modThree n) := by
    rw [← he, ← he', hen]
  have h2 : townhousePerm hn α (modThree (n - 1) + 2) =
      townhousePerm hn β (modThree (n - 1) + 2) := by
    rw [← hr, ← hr', hrn]
  have hne : modThree n ≠ modThree (n - 1) + 2 := by
    have hsucc : n = (n - 1) + 1 := by omega
    rw [hsucc]
    exact modThree_add_one_ne_add_two (n - 1)
  exact perm_fin3_eq_of_eq_two hne h1 h2

/-- Adjacent colorings in `(townhouseGraph n).recoloringGraph (Fin 3)` (`n ≥ 1`) share the
same eave/roof permutation. -/
theorem townhousePerm_eq_of_recoloring_adj {n : ℕ} (hn : 1 ≤ n)
    {α β : (townhouseGraph n).Coloring (Fin 3)}
    (hadj : ((townhouseGraph n).recoloringGraph (Fin 3)).Adj α β) :
    townhousePerm hn α = townhousePerm hn β := by
  rcases hadj with ⟨_, v, hv⟩
  by_cases hv0 : v = .eave ⟨0, by omega⟩
  · have h1 : α (.eave ⟨1, by omega⟩) = β (.eave ⟨1, by omega⟩) :=
      hv _ (by rw [hv0]; intro h; injection h with hi; simp [Fin.ext_iff] at hi)
    have h2 : α (.roof ⟨0, hn⟩) = β (.roof ⟨0, hn⟩) :=
      hv _ (by rw [hv0]; intro h; cases h)
    exact perm_fin3_eq_of_eq_two (a := 1) (b := 2) (by decide) h1 h2
  · by_cases hv2 : v = .roof ⟨0, hn⟩
    · have h0 : α (.eave ⟨0, by omega⟩) = β (.eave ⟨0, by omega⟩) :=
        hv _ (by rw [hv2]; intro h; cases h)
      have h1 : α (.eave ⟨1, by omega⟩) = β (.eave ⟨1, by omega⟩) :=
        hv _ (by rw [hv2]; intro h; cases h)
      exact perm_fin3_eq_of_eq_two (a := 0) (b := 1) (by decide) h0 h1
    · exact townhousePerm_eq_of_zero hn (hv _ fun h ↦ hv0 h.symm) (hv _ fun h ↦ hv2 h.symm)

/-- Adjacent colorings in `(townhouseGraph n).recoloringGraph (Fin 3)` (`n ≥ 1`) agree on every
eave vertex. -/
theorem townhouse_eave_eq_of_recoloring_adj {n : ℕ} (hn : 1 ≤ n)
    {α β : (townhouseGraph n).Coloring (Fin 3)}
    (hadj : ((townhouseGraph n).recoloringGraph (Fin 3)).Adj α β) (i : Fin (n + 1)) :
    α (.eave i) = β (.eave i) := by
  rw [townhouse_eave_eq hn α i, townhouse_eave_eq hn β i,
    townhousePerm_eq_of_recoloring_adj hn hadj]

/-- Adjacent colorings in `(townhouseGraph n).recoloringGraph (Fin 3)` (`n ≥ 1`) agree on every
roof vertex. -/
theorem townhouse_roof_eq_of_recoloring_adj {n : ℕ} (hn : 1 ≤ n)
    {α β : (townhouseGraph n).Coloring (Fin 3)}
    (hadj : ((townhouseGraph n).recoloringGraph (Fin 3)).Adj α β) (k : Fin n) :
    α (.roof k) = β (.roof k) := by
  rw [townhouse_roof_eq hn α k, townhouse_roof_eq hn β k,
    townhousePerm_eq_of_recoloring_adj hn hadj]

end TownhouseColorings

/-! ### Part 3: Classification of `3`-Colorings and Isomorphism `C_3(TH_n) ≃g 6 P_{n+2}` -/

section TownhouseRecoloringIso

private def floorShift {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3))
    (i : Fin (n + 1)) : Fin 3 :=
  (townhousePerm hn α).symm (α (.floor i)) - modThree i.1

private lemma floorShift_ne_zero {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3))
    (i : Fin (n + 1)) : floorShift hn α i ≠ 0 := by
  have hvalid : α (.floor i) ≠ α (.eave i) := α.valid (by simp)
  rw [townhouse_eave_eq hn α i] at hvalid
  intro h0
  apply hvalid
  have h0' : (townhousePerm hn α).symm (α (.floor i)) = modThree i.1 := sub_eq_zero.mp h0
  simpa using congrArg (townhousePerm hn α) h0'

private lemma floorShift_one_or_two {n : ℕ} (hn : 1 ≤ n)
    (α : (townhouseGraph n).Coloring (Fin 3)) (i : Fin (n + 1)) :
    floorShift hn α i = 1 ∨ floorShift hn α i = 2 := by
  have hne := floorShift_ne_zero hn α i
  have hfin3 : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
  exact hfin3 _ hne

private lemma floorShift_step_two {n : ℕ} (hn : 1 ≤ n)
    (α : (townhouseGraph n).Coloring (Fin 3)) {m : ℕ} (hm : m + 1 < n + 1)
    (h2 : floorShift hn α ⟨m, by omega⟩ = 2) :
    floorShift hn α ⟨m + 1, hm⟩ = 2 := by
  have hadj : (townhouseGraph n).Adj (.floor ⟨m, by omega⟩) (.floor ⟨m + 1, hm⟩) := by simp
  have hvalid := α.valid hadj
  have hlhs : α (.floor ⟨m, by omega⟩) =
      townhousePerm hn α (modThree m + floorShift hn α ⟨m, by omega⟩) := by
    rw [floorShift, add_sub_cancel, Equiv.apply_symm_apply]
  have hrhs : α (.floor ⟨m + 1, hm⟩) =
      townhousePerm hn α (modThree (m + 1) + floorShift hn α ⟨m + 1, hm⟩) := by
    rw [floorShift, add_sub_cancel, Equiv.apply_symm_apply]
  rw [hlhs, hrhs, h2, modThree_add_one] at hvalid
  have hne : modThree m + 2 ≠ modThree m + 1 + floorShift hn α ⟨m + 1, hm⟩ :=
    fun h ↦ hvalid (congrArg (townhousePerm hn α) h)
  rcases floorShift_one_or_two hn α ⟨m + 1, hm⟩ with h1 | h2'
  · rw [h1] at hne
    have hcontra : ∀ x : Fin 3, x + 2 = x + 1 + 1 := by decide
    exact False.elim (hne (hcontra (modThree m)))
  · exact h2'

private lemma floorShift_ge_two {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3))
    {i₀ i : Fin (n + 1)} (hi₀ : floorShift hn α i₀ = 2) (hle : i₀.1 ≤ i.1) :
    floorShift hn α i = 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hgen : ∀ (k : ℕ) (hk : i₀.1 + k < n + 1),
      floorShift hn α ⟨i₀.1 + k, hk⟩ = 2 := by
    intro k
    induction k with
    | zero => intro hk; simpa using hi₀
    | succ k ih =>
      intro hk
      exact floorShift_step_two hn α hk (ih (by omega))
  have hi_eq : i = ⟨i₀.1 + d, by omega⟩ := Fin.ext hd
  rw [hi_eq]
  exact hgen d (by omega)

private def floorThreshold {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3)) :
    Fin (n + 2) :=
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ floorShift hn α i = 2
  if hS : S.Nonempty then ⟨(S.min' hS).1, by omega⟩ else ⟨n + 1, by omega⟩

private lemma floorShift_eq_ite {n : ℕ} (hn : 1 ≤ n) (α : (townhouseGraph n).Coloring (Fin 3))
    (i : Fin (n + 1)) :
    floorShift hn α i = if i.1 < (floorThreshold hn α).1 then 1 else 2 := by
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ floorShift hn α i = 2
  change floorShift hn α i =
    if i.1 < (if hS : S.Nonempty then (⟨(S.min' hS).1, by omega⟩ : Fin (n + 2))
      else ⟨n + 1, by omega⟩).1 then 1 else 2
  split_ifs with hS hlt₁ hlt₂
  · change i.1 < (S.min' hS).1 at hlt₁
    have hnot : i ∉ S := fun hi ↦ by
      have hle : (S.min' hS).1 ≤ i.1 := S.min'_le i hi
      omega
    have hne2 : floorShift hn α i ≠ 2 := by
      intro h2
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    rcases floorShift_one_or_two hn α i with h1 | h2
    · exact h1
    · exact False.elim (hne2 h2)
  · change ¬(i.1 < (S.min' hS).1) at hlt₁
    have hmin_mem : S.min' hS ∈ S := S.min'_mem hS
    have hmin2 : floorShift hn α (S.min' hS) = 2 := (Finset.mem_filter.mp hmin_mem).2
    exact floorShift_ge_two hn α hmin2 (by omega)
  · have hnot : i ∉ S := fun hi ↦ hS ⟨i, hi⟩
    have hne2 : floorShift hn α i ≠ 2 := by
      intro h2
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    rcases floorShift_one_or_two hn α i with h1 | h2
    · exact h1
    · exact False.elim (hne2 h2)
  · exact False.elim (hlt₂ i.2)

private lemma townhousePerm_townhouseColoring {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin 3))
    (j : Fin (n + 2)) :
    townhousePerm hn (townhouseColoring n σ j) = σ := by
  apply Equiv.ext
  intro x
  fin_cases x <;> simp

private lemma floorThreshold_townhouseColoring {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin 3))
    (j : Fin (n + 2)) :
    floorThreshold hn (townhouseColoring n σ j) = j := by
  have hshift : ∀ i : Fin (n + 1),
      floorShift hn (townhouseColoring n σ j) i = if i.1 < j.1 then 1 else 2 := by
    intro i
    simp [floorShift, townhousePerm_townhouseColoring]
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦
    floorShift hn (townhouseColoring n σ j) i = 2
  change (if hS : S.Nonempty then (⟨(S.min' hS).1, by omega⟩ : Fin (n + 2))
    else ⟨n + 1, by omega⟩) = j
  have hmem : ∀ i : Fin (n + 1), i ∈ S ↔ j.1 ≤ i.1 := by
    intro i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hshift i]
    split_ifs with hlt
    · constructor
      · intro h; exact False.elim ((by decide : (1 : Fin 3) ≠ 2) h)
      · intro hle; omega
    · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  by_cases hj : j.1 = n + 1
  · have hempty : ¬S.Nonempty := by
      rintro ⟨i, hi⟩
      have hle := (hmem i).mp hi
      omega
    split_ifs
    exact Fin.ext hj.symm
  · have hlt : j.1 < n + 1 := by omega
    let j0 : Fin (n + 1) := ⟨j.1, hlt⟩
    have hj0 : j0 ∈ S := (hmem j0).mpr le_rfl
    have hS : S.Nonempty := ⟨j0, hj0⟩
    split_ifs
    have hmin_le : S.min' hS ≤ j0 := S.min'_le j0 hj0
    have hle_min : j0 ≤ S.min' hS := (hmem (S.min' hS)).mp (S.min'_mem hS)
    have hmin_eq : S.min' hS = j0 := le_antisymm hmin_le hle_min
    apply Fin.ext
    dsimp only
    rw [congrArg Fin.val hmin_eq]

/-- Explicit bijection between `Equiv.Perm (Fin 3) × Fin (n + 2)` and proper `3`-colorings of
`TH_n` (`n ≥ 1`). -/
def townhouseColoringEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Equiv.Perm (Fin 3) × Fin (n + 2)) ≃ (townhouseGraph n).Coloring (Fin 3) where
  toFun p := townhouseColoring n p.1 p.2
  invFun α := (townhousePerm hn α, floorThreshold hn α)
  left_inv p := by
    rcases p with ⟨σ, j⟩
    exact Prod.ext (townhousePerm_townhouseColoring hn σ j)
      (floorThreshold_townhouseColoring hn σ j)
  right_inv α := by
    apply DFunLike.ext
    intro v
    cases v with
    | floor i =>
      rw [townhouseColoring_floor, ← floorShift_eq_ite hn α i, floorShift, add_sub_cancel,
        Equiv.apply_symm_apply]
    | eave i =>
      rw [townhouseColoring_eave]
      exact (townhouse_eave_eq hn α i).symm
    | roof k =>
      rw [townhouseColoring_roof]
      exact (townhouse_roof_eq hn α k).symm

@[simp]
theorem townhouseColoringEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin 3) × Fin (n + 2)) :
    townhouseColoringEquiv hn p = townhouseColoring n p.1 p.2 := by rfl

private lemma threshold_step_aux {n : ℕ} {a b : Fin (n + 2)} (i₀ : Fin (n + 1))
    (hlt : a.1 < b.1) (hi₀ : ¬(i₀.1 < a.1 ↔ i₀.1 < b.1))
    (hsame : ∀ i : Fin (n + 1), i ≠ i₀ → (i.1 < a.1 ↔ i.1 < b.1)) :
    a.1 + 1 = b.1 := by
  have hbound : a.1 ≤ i₀.1 ∧ i₀.1 < b.1 := by omega
  by_contra hstep
  have h2 : a.1 + 1 < b.1 := by omega
  by_cases hlt' : a.1 < i₀.1
  · let i : Fin (n + 1) := ⟨a.1, by omega⟩
    have hine : i ≠ i₀ := fun h ↦ by simp [i, Fin.ext_iff] at h; omega
    have hsame_i := hsame i hine
    simp [i] at hsame_i
    omega
  · let i : Fin (n + 1) := ⟨i₀.1 + 1, by omega⟩
    have hine : i ≠ i₀ := fun h ↦ by simp [i, Fin.ext_iff] at h
    have hsame_i := hsame i hine
    simp [i] at hsame_i
    omega

private lemma threshold_adj_of_unique_floor_diff (n : ℕ) {j₁ j₂ : Fin (n + 2)}
    (i₀ : Fin (n + 1))
    (hdiff : (if i₀.1 < j₁.1 then (1 : Fin 3) else 2) ≠ if i₀.1 < j₂.1 then 1 else 2)
    (hsame : ∀ i : Fin (n + 1), i ≠ i₀ →
      (if i.1 < j₁.1 then (1 : Fin 3) else 2) = if i.1 < j₂.1 then 1 else 2) :
    (pathGraph (n + 2)).Adj j₁ j₂ := by
  rw [pathGraph_adj]
  have hne : j₁.1 ≠ j₂.1 := fun heq ↦ hdiff (by rw [heq])
  have hcond : ∀ (a b : ℕ) (i : Fin (n + 1)),
      ((if i.1 < a then (1 : Fin 3) else 2) = if i.1 < b then 1 else 2) ↔
        (i.1 < a ↔ i.1 < b) := by
    intro a b i; split_ifs <;> simp_all; omega
  have hi₀ : ¬(i₀.1 < j₁.1 ↔ i₀.1 < j₂.1) := fun h ↦ hdiff ((hcond j₁.1 j₂.1 i₀).mpr h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (threshold_step_aux i₀ hlt hi₀ fun i hi ↦ (hcond j₁.1 j₂.1 i).mp (hsame i hi))
  · exact Or.inr (threshold_step_aux i₀ hgt (fun h ↦ hi₀ h.symm)
      fun i hi ↦ ((hcond j₁.1 j₂.1 i).mp (hsame i hi)).symm)

private lemma townhouseColoring_recoloring_adj_step {n : ℕ} (σ : Equiv.Perm (Fin 3))
    {j₁ j₂ : Fin (n + 2)} (h12 : j₁.1 + 1 = j₂.1) :
    ((townhouseGraph n).recoloringGraph (Fin 3)).Adj
      (townhouseColoring n σ j₁) (townhouseColoring n σ j₂) := by
  let i₀ : Fin (n + 1) := ⟨j₁.1, by omega⟩
  refine recoloringGraph_adj_of_ne (.floor i₀) ?_ fun w hw ↦ ?_
  · simp only [townhouseColoring_floor, ne_eq, σ.injective.eq_iff, add_right_inj]
    have hlt1 : ¬(i₀.1 < j₁.1) := by simp [i₀]
    have hlt2 : i₀.1 < j₂.1 := by simp [i₀, ← h12]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt2))]
    decide
  · cases w with
    | floor i =>
      have hine : i.1 ≠ j₁.1 := fun h ↦ hw (congrArg TownhouseVertex.floor (Fin.ext h))
      have hiff : (i.1 < j₁.1) ↔ (i.1 < j₂.1) := by omega
      simp [hiff]
    | eave i => simp
    | roof k => simp

private lemma townhouseColoring_recoloring_adj_iff {n : ℕ} (hn : 1 ≤ n)
    (p q : Equiv.Perm (Fin 3) × Fin (n + 2)) :
    ((townhouseGraph n).recoloringGraph (Fin 3)).Adj
        (townhouseColoring n p.1 p.2) (townhouseColoring n q.1 q.2) ↔
      p.1 = q.1 ∧ (pathGraph (n + 2)).Adj p.2 q.2 := by
  rcases p with ⟨σ₁, j₁⟩
  rcases q with ⟨σ₂, j₂⟩
  dsimp only
  constructor
  · intro hadj
    have hperm : σ₁ = σ₂ := by
      have hp := townhousePerm_eq_of_recoloring_adj hn hadj
      rwa [townhousePerm_townhouseColoring, townhousePerm_townhouseColoring] at hp
    subst hperm
    refine ⟨rfl, ?_⟩
    rcases hadj with ⟨hne, v, hv⟩
    cases v with
    | floor i₀ =>
      have hi₀_ne : townhouseColoring n σ₁ j₁ (.floor i₀) ≠
          townhouseColoring n σ₁ j₂ (.floor i₀) := by
        intro heq; apply hne; apply DFunLike.ext; intro w
        by_cases hw : w = .floor i₀
        · rw [hw]; exact heq
        · exact hv w hw
      simp only [townhouseColoring_floor, ne_eq, σ₁.injective.eq_iff, add_right_inj] at hi₀_ne
      refine threshold_adj_of_unique_floor_diff n i₀ hi₀_ne fun i hi ↦ ?_
      have hfi := hv (.floor i) fun h ↦ hi (by injection h)
      simpa [townhouseColoring_floor] using hfi
    | eave i₀ =>
      exfalso; apply hne; apply DFunLike.ext; intro w
      by_cases hw : w = .eave i₀
      · rw [hw]; simp
      · exact hv w hw
    | roof k₀ =>
      exfalso; apply hne; apply DFunLike.ext; intro w
      by_cases hw : w = .roof k₀
      · rw [hw]; simp
      · exact hv w hw
  · rintro ⟨rfl, hadj⟩
    rw [pathGraph_adj] at hadj
    rcases hadj with h12 | h21
    · exact townhouseColoring_recoloring_adj_step σ₁ h12
    · exact (townhouseColoring_recoloring_adj_step σ₁ h21).symm

/-- For `n ≥ 1`, the `3`-recoloring graph of `TH_n` is isomorphic to the disjoint union of
`6` paths `P_{n + 2}`. -/
theorem recoloringGraph_townhouseGraph_iso {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ((townhouseGraph n).recoloringGraph (Fin 3) ≃g
      disjointUnion (fun _ : Fin 6 ↦ pathGraph (n + 2))) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  let ePerm : Equiv.Perm (Fin 3) ≃ Fin 6 := Fintype.equivFinOfCardEq hcard
  let eSigma : (Σ _ : Fin 6, Fin (n + 2)) ≃ Equiv.Perm (Fin 3) × Fin (n + 2) :=
    { toFun := fun p ↦ (ePerm.symm p.1, p.2)
      invFun := fun p ↦ ⟨ePerm p.1, p.2⟩
      left_inv := fun ⟨s, j⟩ ↦ by simp
      right_inv := fun ⟨σ, j⟩ ↦ by simp }
  let e : (Σ _ : Fin 6, Fin (n + 2)) ≃ (townhouseGraph n).Coloring (Fin 3) :=
    eSigma.trans (townhouseColoringEquiv hn)
  refine ⟨RelIso.symm
    { toEquiv := e
      map_rel_iff' := fun {p q} ↦ ?_ }⟩
  change ((townhouseGraph n).recoloringGraph (Fin 3)).Adj
      (townhouseColoring n (ePerm.symm p.1) p.2)
      (townhouseColoring n (ePerm.symm q.1) q.2) ↔
    (disjointUnion (fun _ : Fin 6 ↦ pathGraph (n + 2))).Adj p q
  rw [townhouseColoring_recoloring_adj_iff hn (ePerm.symm p.1, p.2) (ePerm.symm q.1, q.2)]
  rcases p with ⟨sp, jp⟩
  rcases q with ⟨sq, jq⟩
  dsimp only
  rw [ePerm.symm.injective.eq_iff, disjointUnion_adj]
  dsimp only
  constructor
  · rintro ⟨rfl, hadj⟩
    exact ⟨rfl, hadj⟩
  · rintro ⟨rfl, hadj⟩
    exact ⟨rfl, hadj⟩

end TownhouseRecoloringIso

/-! ### Part 4: Prescribed `3`-Coloring Graph Sizes (`lem:townhouse`) -/

section TownhouseLemma

private def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma pawGraph_chromaticNumber : pawGraph.chromaticNumber = 3 := by
  have hcol : pawGraph.Colorable 3 := by
    let col : Fin 4 → Fin 3 := fun u ↦ match u with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 1
    have hall : ∀ u v : Fin 4, pawGraph.Adj u v → col u ≠ col v := by decide
    exact (Coloring.mk col fun {u v} h ↦ hall u v h).colorable
  have hge : (3 : ℕ∞) ≤ pawGraph.chromaticNumber := by
    let f : Fin 3 → Fin 4 := fun i ↦ i.castSucc
    have hall : ∀ a b : Fin 3, a ≠ b → pawGraph.Adj (f a) (f b) := by decide
    exact le_chromaticNumber_of_pairwise_adj (by simp) f (fun _ _ hab ↦ hall _ _ hab)
  exact le_antisymm hcol.chromaticNumber_le hge

private lemma card_pawGraph_coloring :
    Nat.card (pawGraph.Coloring (Fin 3)) = 12 := by
  let e : pawGraph.Coloring (Fin 3) ≃
      { f : Fin 4 → Fin 3 // ∀ u v : Fin 4, pawGraph.Adj u v → f u ≠ f v } :=
    { toFun := fun c ↦ ⟨c, fun _ _ h ↦ c.valid h⟩
      invFun := fun f ↦ Coloring.mk f.1 fun h ↦ f.2 _ _ h
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private lemma card_top_fin3_coloring :
    Nat.card ((⊤ : SimpleGraph (Fin 3)).Coloring (Fin 3)) = 6 := by
  let e : (⊤ : SimpleGraph (Fin 3)).Coloring (Fin 3) ≃
      { f : Fin 3 → Fin 3 // ∀ u v : Fin 3, u ≠ v → f u ≠ f v } :=
    { toFun := fun c ↦ ⟨c, fun _ _ h ↦ c.valid h⟩
      invFun := fun f ↦ Coloring.mk f.1 fun h ↦ f.2 _ _ h
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- For every `r ≥ 1`, there exists a finite graph `G` with `χ(G) = 3` whose `3`-coloring graph
has exactly `6 * r` vertices (`lem:townhouse`). -/
theorem exists_chromaticThree_card_recoloringGraph (r : ℕ) (hr : 1 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.chromaticNumber = 3 ∧ Nat.card (G.Coloring (Fin 3)) = 6 * r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨Fin 3, inferInstance, ⊤, ?_, ?_⟩
    · rw [chromaticNumber_top, Fintype.card_fin]
      norm_num
    · simpa using card_top_fin3_coloring
  · rcases eq_or_lt_of_le (show 2 ≤ r from hr2) with rfl | hr3
    · exact ⟨Fin 4, inferInstance, pawGraph, pawGraph_chromaticNumber,
        by simpa using card_pawGraph_coloring⟩
    · refine ⟨TownhouseVertex (r - 2), inferInstance, townhouseGraph (r - 2),
        townhouseGraph_chromaticNumber (by omega), ?_⟩
      obtain ⟨e⟩ := recoloringGraph_townhouseGraph_iso (n := r - 2) (by omega)
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      omega

end TownhouseLemma

end Papers.arxiv_2504_20978
