module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Gadget Graphs, Walk Homomorphisms, Potentials, and Flow Routing

Formalizes the gadget graph $\texttt{Gad}(m)$ from Kun–Tóth Section 3.3.2 (`\label{lemma:surgery}`,
L391–395) for arbitrary degree $d \ge 3$ and $m \ge 1$, together with:
1. Vertex degrees (`d - 1` at `gadLeft`/`gadRight` and `d` at all internal vertices),
   connectivity, bipartiteness (`gadBipartiteColor`), and linear potentials with gradient bounded
   by `|b - a| / (2m + 1)`.
2. Graph homomorphisms `gadHomOfWalk` from `gadGraph d m hm` into any target graph `H` realizing a
   walk of length `2 * m + 1`.
3. Rational flow routing `gadFlow` of value `c : ℚ` from `gadLeft` to `gadRight` with zero
   internal divergence.
-/

public section

namespace Papers.arxiv_2512_17071

section GadgetGraph

/-- Vertex type of the gadget graph `Gad(m)` of degree parameter `d ≥ 3` and length `m ≥ 1`:
two distinguished endpoints `gadLeft`, `gadRight` plus `2 * m` layers of `d - 1` vertices. -/
abbrev GadVert (d m : ℕ) : Type := Unit ⊕ Unit ⊕ (Fin (2 * m) × Fin (d - 1))

/-- Left distinguished endpoint `u` of `Gad(m)`. -/
def gadLeft (d m : ℕ) : GadVert d m := Sum.inl ()

/-- Right distinguished endpoint `v` of `Gad(m)`. -/
def gadRight (d m : ℕ) : GadVert d m := Sum.inr (Sum.inl ())

/-- Internal layer vertex `(l, j)` of `Gad(m)` (`l : Fin (2 * m)`, `j : Fin (d - 1)`). -/
def gadLayer {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) : GadVert d m :=
  Sum.inr (Sum.inr (l, j))

lemma gadLeft_def (d m : ℕ) : gadLeft d m = Sum.inl () := by rfl
lemma gadRight_def (d m : ℕ) : gadRight d m = Sum.inr (Sum.inl ()) := by rfl
lemma gadLayer_def {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadLayer l j = Sum.inr (Sum.inr (l, j)) := by rfl

@[simp] lemma gadLeft_ne_gadRight (d m : ℕ) : gadLeft d m ≠ gadRight d m := by
  simp [gadLeft_def, gadRight_def]

@[simp] lemma gadRight_ne_gadLeft (d m : ℕ) : gadRight d m ≠ gadLeft d m :=
  (gadLeft_ne_gadRight d m).symm

@[simp] lemma gadLeft_ne_gadLayer {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadLeft d m ≠ gadLayer l j := by
  simp [gadLeft_def, gadLayer_def]

@[simp] lemma gadLayer_ne_gadLeft {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadLayer l j ≠ gadLeft d m :=
  (gadLeft_ne_gadLayer l j).symm

@[simp] lemma gadRight_ne_gadLayer {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadRight d m ≠ gadLayer l j := by
  simp [gadRight_def, gadLayer_def]

@[simp] lemma gadLayer_ne_gadRight {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadLayer l j ≠ gadRight d m :=
  (gadRight_ne_gadLayer l j).symm

@[simp] lemma gadLayer_inj {d m : ℕ} {l₁ l₂ : Fin (2 * m)} {j₁ j₂ : Fin (d - 1)} :
    gadLayer l₁ j₁ = gadLayer l₂ j₂ ↔ l₁ = l₂ ∧ j₁ = j₂ := by
  simp [gadLayer_def]

/-- Induction/case-elimination helper for `GadVert d m` in terms of `gadLeft`, `gadRight`, and
`gadLayer`. -/
lemma gadVert_cases {d m : ℕ} {P : GadVert d m → Prop}
    (hL : P (gadLeft d m)) (hR : P (gadRight d m))
    (hM : ∀ (l : Fin (2 * m)) (j : Fin (d - 1)), P (gadLayer l j)) (x : GadVert d m) : P x := by
  rcases x with ⟨⟩ | ⟨⟨⟩ | ⟨l, j⟩⟩
  · exact hL
  · exact hR
  · exact hM l j

/-- Depth coordinate `0, 1, ..., 2*m + 1` along `GadVert d m`. -/
def gadDepth {d m : ℕ} : GadVert d m → ℕ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl ()) => 2 * m + 1
  | Sum.inr (Sum.inr (l, _)) => l.1 + 1

@[simp] lemma gadDepth_left (d m : ℕ) : gadDepth (gadLeft d m) = 0 := by rfl
@[simp] lemma gadDepth_right (d m : ℕ) : gadDepth (gadRight d m) = 2 * m + 1 := by rfl
@[simp] lemma gadDepth_layer {d m : ℕ} (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadDepth (gadLayer l j) = l.1 + 1 := by rfl

lemma gadDepth_le {d m : ℕ} (x : GadVert d m) : gadDepth x ≤ 2 * m + 1 := by
  induction x using gadVert_cases with
  | hL => simp
  | hR => simp
  | hM l j => simp only [gadDepth_layer]; omega

/-- Adjacency predicate for `Gad(m)`: `K_{d-1, d-1}` between layers `2i` and `2i+1`,
matching edges between `2i+1` and `2i+2`, and endpoints joined to layers `0` and `2m-1`. -/
def gadAdjRel {d m : ℕ} : GadVert d m → GadVert d m → Prop
  | Sum.inl (), Sum.inr (Sum.inr (l, _)) => l.1 = 0
  | Sum.inr (Sum.inr (l, _)), Sum.inl () => l.1 = 0
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (l, _)) => l.1 = 2 * m - 1
  | Sum.inr (Sum.inr (l, _)), Sum.inr (Sum.inl ()) => l.1 = 2 * m - 1
  | Sum.inr (Sum.inr (l₁, j₁)), Sum.inr (Sum.inr (l₂, j₂)) =>
      (Even l₁.1 ∧ l₂.1 = l₁.1 + 1) ∨
      (Even l₂.1 ∧ l₁.1 = l₂.1 + 1) ∨
      (Odd l₁.1 ∧ l₂.1 = l₁.1 + 1 ∧ j₁ = j₂) ∨
      (Odd l₂.1 ∧ l₁.1 = l₂.1 + 1 ∧ j₁ = j₂)
  | _, _ => False

instance instDecidableRelGadAdjRel {d m : ℕ} :
    DecidableRel (gadAdjRel (d := d) (m := m))
  | Sum.inl (), Sum.inl () => isFalse (by simp [gadAdjRel])
  | Sum.inl (), Sum.inr (Sum.inl ()) => isFalse (by simp [gadAdjRel])
  | Sum.inl (), Sum.inr (Sum.inr (l, _)) => decidable_of_iff (l.1 = 0) (by simp [gadAdjRel])
  | Sum.inr (Sum.inl ()), Sum.inl () => isFalse (by simp [gadAdjRel])
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => isFalse (by simp [gadAdjRel])
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (l, _)) =>
      decidable_of_iff (l.1 = 2 * m - 1) (by simp [gadAdjRel])
  | Sum.inr (Sum.inr (l, _)), Sum.inl () => decidable_of_iff (l.1 = 0) (by simp [gadAdjRel])
  | Sum.inr (Sum.inr (l, _)), Sum.inr (Sum.inl ()) =>
      decidable_of_iff (l.1 = 2 * m - 1) (by simp [gadAdjRel])
  | Sum.inr (Sum.inr (l₁, j₁)), Sum.inr (Sum.inr (l₂, j₂)) =>
      decidable_of_iff
        ((Even l₁.1 ∧ l₂.1 = l₁.1 + 1) ∨ (Even l₂.1 ∧ l₁.1 = l₂.1 + 1) ∨
          (Odd l₁.1 ∧ l₂.1 = l₁.1 + 1 ∧ j₁ = j₂) ∨
          (Odd l₂.1 ∧ l₁.1 = l₂.1 + 1 ∧ j₁ = j₂))
        (by simp [gadAdjRel])

/-- The simple graph `Gad(m)` on `GadVert d m`. -/
def gadGraph (d m : ℕ) (_hm : 1 ≤ m) : SimpleGraph (GadVert d m) where
  Adj := gadAdjRel
  symm := ⟨by
    intro a b h
    rcases a with u | u | ⟨l₁, j₁⟩ <;> rcases b with v | v | ⟨l₂, j₂⟩ <;>
      simp only [gadAdjRel] at h ⊢ <;> tauto⟩
  loopless := ⟨by
    intro a h
    rcases a with u | u | ⟨l, j⟩ <;> simp only [gadAdjRel] at h
    rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega⟩

instance instDecidableRelGadGraph {d m : ℕ} (hm : 1 ≤ m) :
    DecidableRel (gadGraph d m hm).Adj :=
  fun a b ↦ decidable_of_iff (gadAdjRel a b) (by simp [gadGraph])

lemma gadGraph_adj_left_left {d m : ℕ} (hm : 1 ≤ m) :
    ¬ (gadGraph d m hm).Adj (gadLeft d m) (gadLeft d m) := by
  change ¬ gadAdjRel (Sum.inl () : GadVert d m) (Sum.inl ())
  simp [gadAdjRel]

@[simp] lemma gadGraph_adj_left_right {d m : ℕ} (hm : 1 ≤ m) :
    ¬ (gadGraph d m hm).Adj (gadLeft d m) (gadRight d m) := by
  change ¬ gadAdjRel (Sum.inl () : GadVert d m) (Sum.inr (Sum.inl ()))
  simp [gadAdjRel]

@[simp] lemma gadGraph_adj_right_left {d m : ℕ} (hm : 1 ≤ m) :
    ¬ (gadGraph d m hm).Adj (gadRight d m) (gadLeft d m) := by
  change ¬ gadAdjRel (Sum.inr (Sum.inl ()) : GadVert d m) (Sum.inl ())
  simp [gadAdjRel]

lemma gadGraph_adj_right_right {d m : ℕ} (hm : 1 ≤ m) :
    ¬ (gadGraph d m hm).Adj (gadRight d m) (gadRight d m) := by
  change ¬ gadAdjRel (Sum.inr (Sum.inl ()) : GadVert d m) (Sum.inr (Sum.inl ()))
  simp [gadAdjRel]

@[simp] lemma gadGraph_adj_left_layer {d m : ℕ} (hm : 1 ≤ m) (l : Fin (2 * m)) (j : Fin (d - 1)) :
    (gadGraph d m hm).Adj (gadLeft d m) (gadLayer l j) ↔ l.1 = 0 := by rfl

@[simp] lemma gadGraph_adj_layer_left {d m : ℕ} (hm : 1 ≤ m) (l : Fin (2 * m)) (j : Fin (d - 1)) :
    (gadGraph d m hm).Adj (gadLayer l j) (gadLeft d m) ↔ l.1 = 0 := by rfl

@[simp] lemma gadGraph_adj_right_layer {d m : ℕ} (hm : 1 ≤ m) (l : Fin (2 * m))
    (j : Fin (d - 1)) :
    (gadGraph d m hm).Adj (gadRight d m) (gadLayer l j) ↔ l.1 = 2 * m - 1 := by rfl

@[simp] lemma gadGraph_adj_layer_right {d m : ℕ} (hm : 1 ≤ m) (l : Fin (2 * m))
    (j : Fin (d - 1)) :
    (gadGraph d m hm).Adj (gadLayer l j) (gadRight d m) ↔ l.1 = 2 * m - 1 := by rfl

lemma gadGraph_adj_layer_layer {d m : ℕ} (hm : 1 ≤ m) (l₁ l₂ : Fin (2 * m))
    (j₁ j₂ : Fin (d - 1)) :
    (gadGraph d m hm).Adj (gadLayer l₁ j₁) (gadLayer l₂ j₂) ↔
      (Even l₁.1 ∧ l₂.1 = l₁.1 + 1) ∨
      (Even l₂.1 ∧ l₁.1 = l₂.1 + 1) ∨
      (Odd l₁.1 ∧ l₂.1 = l₁.1 + 1 ∧ j₁ = j₂) ∨
      (Odd l₂.1 ∧ l₁.1 = l₂.1 + 1 ∧ j₁ = j₂) := by rfl

lemma gadDepth_eq_of_adj {d m : ℕ} (hm : 1 ≤ m) {x y : GadVert d m}
    (h : (gadGraph d m hm).Adj x y) :
    gadDepth y = gadDepth x + 1 ∨ gadDepth x = gadDepth y + 1 := by
  induction x using gadVert_cases <;> induction y using gadVert_cases
  · exact absurd h (gadGraph_adj_left_left hm)
  · exact absurd h (gadGraph_adj_left_right hm)
  · rw [gadGraph_adj_left_layer] at h; simp [h]
  · exact absurd h (gadGraph_adj_right_left hm)
  · exact absurd h (gadGraph_adj_right_right hm)
  · rw [gadGraph_adj_right_layer] at h; simp only [gadDepth_right, gadDepth_layer]; omega
  · rw [gadGraph_adj_layer_left] at h; simp [h]
  · rw [gadGraph_adj_layer_right] at h; simp only [gadDepth_layer, gadDepth_right]; omega
  · rw [gadGraph_adj_layer_layer] at h
    rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;>
      simp only [gadDepth_layer] <;> omega

/-- Parity coloring `x ↦ Even (gadDepth x)` gives a proper 2-coloring of `Gad(m)` separating
`gadLeft` (`true`) from `gadRight` (`false`). -/
def gadBipartiteColor {d m : ℕ} (x : GadVert d m) : Bool :=
  decide (Even (gadDepth x))

lemma gadBipartiteColor_left (d m : ℕ) : gadBipartiteColor (gadLeft d m) = true := by
  simp [gadBipartiteColor]

lemma gadBipartiteColor_right (d m : ℕ) : gadBipartiteColor (gadRight d m) = false := by
  simp [gadBipartiteColor]

lemma gadBipartiteColor_ne_of_adj {d m : ℕ} (hm : 1 ≤ m) {x y : GadVert d m}
    (h : (gadGraph d m hm).Adj x y) :
    gadBipartiteColor x ≠ gadBipartiteColor y := by
  simp only [gadBipartiteColor, ne_eq, decide_eq_decide]
  rcases gadDepth_eq_of_adj hm h with h1 | h1
  · rw [h1, Nat.even_add_one]; tauto
  · rw [h1, Nat.even_add_one]; tauto

theorem gadGraph_degree_leftEnd {d m : ℕ} (hm : 1 ≤ m) :
    (gadGraph d m hm).degree (gadLeft d m) = d - 1 := by
  have hl0 : 0 < 2 * m := by omega
  let l0 : Fin (2 * m) := ⟨0, hl0⟩
  have hmem : (gadGraph d m hm).neighborFinset (gadLeft d m) =
      Finset.univ.image (fun j : Fin (d - 1) ↦ gadLayer l0 j) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    induction x using gadVert_cases with
    | hL => simp
    | hR => simp
    | hM l j =>
      rw [gadGraph_adj_left_layer]
      refine ⟨fun h ↦ ⟨j, by rw [gadLayer_inj]; exact ⟨Fin.ext h.symm, rfl⟩⟩, fun ⟨a, ha⟩ ↦ ?_⟩
      rw [gadLayer_inj] at ha
      simpa [l0] using congrArg Fin.val ha.1.symm
  rw [SimpleGraph.degree, hmem, Finset.card_image_of_injective _
    (fun _ _ h ↦ (gadLayer_inj.mp h).2), Finset.card_univ, Fintype.card_fin]

theorem gadGraph_degree_rightEnd {d m : ℕ} (hm : 1 ≤ m) :
    (gadGraph d m hm).degree (gadRight d m) = d - 1 := by
  have hl1 : 2 * m - 1 < 2 * m := by omega
  let l1 : Fin (2 * m) := ⟨2 * m - 1, hl1⟩
  have hmem : (gadGraph d m hm).neighborFinset (gadRight d m) =
      Finset.univ.image (fun j : Fin (d - 1) ↦ gadLayer l1 j) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    induction x using gadVert_cases with
    | hL => simp
    | hR => simp
    | hM l j =>
      rw [gadGraph_adj_right_layer]
      refine ⟨fun h ↦ ⟨j, by rw [gadLayer_inj]; exact ⟨Fin.ext h.symm, rfl⟩⟩, fun ⟨a, ha⟩ ↦ ?_⟩
      rw [gadLayer_inj] at ha
      simpa [l1] using congrArg Fin.val ha.1.symm
  rw [SimpleGraph.degree, hmem, Finset.card_image_of_injective _
    (fun _ _ h ↦ (gadLayer_inj.mp h).2), Finset.card_univ, Fintype.card_fin]

theorem gadGraph_degree_layer {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (l : Fin (2 * m)) (j : Fin (d - 1)) :
    (gadGraph d m hm).degree (gadLayer l j) = d := by
  classical
  rcases Nat.even_or_odd l.1 with heven | hodd
  · have hl1 : l.1 + 1 < 2 * m := by rcases heven with ⟨k, hk⟩; omega
    let lnext : Fin (2 * m) := ⟨l.1 + 1, hl1⟩
    let prevVert : GadVert d m :=
      if h0 : l.1 = 0 then gadLeft d m else gadLayer ⟨l.1 - 1, by omega⟩ j
    have hmem : (gadGraph d m hm).neighborFinset (gadLayer l j) =
        insert prevVert (Finset.univ.image (fun j' : Fin (d - 1) ↦ gadLayer lnext j')) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        induction x using gadVert_cases with
        | hL =>
          rw [gadGraph_adj_layer_left] at hx
          exact Or.inl (by simp [prevVert, hx])
        | hR =>
          rw [gadGraph_adj_layer_right] at hx
          rcases heven with ⟨k, hk⟩; omega
        | hM l' j' =>
          rw [gadGraph_adj_layer_layer] at hx
          rcases hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h1, _⟩ | ⟨hodd', h1, hj⟩
          · exact Or.inr ⟨j', by rw [gadLayer_inj]; exact ⟨Fin.ext h.symm, rfl⟩⟩
          · exfalso
            have h2 : Even (l'.1 + 1) := h ▸ heven
            rw [Nat.even_add_one] at h2
            exact h2 ‹Even l'.1›
          · exact absurd heven (Nat.not_even_iff_odd.mpr h1)
          · have hl0 : l.1 ≠ 0 := by omega
            left
            simp only [prevVert, dite_eq_right hl0, gadLayer_inj]
            exact ⟨Fin.ext (by dsimp; omega), hj.symm⟩
      · rintro (rfl | ⟨j', hj'⟩)
        · dsimp [prevVert]
          split_ifs with hl0
          · rw [gadGraph_adj_layer_left]; exact hl0
          · rw [gadGraph_adj_layer_layer]
            right; right; right
            refine ⟨?_, by dsimp; omega, rfl⟩
            rcases heven with ⟨k, hk⟩
            exact ⟨k - 1, by dsimp; omega⟩
        · rw [← hj', gadGraph_adj_layer_layer]
          exact Or.inl ⟨heven, rfl⟩
    have hnot : prevVert ∉ Finset.univ.image (fun j' : Fin (d - 1) ↦ gadLayer lnext j') := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j' hj'
      dsimp [prevVert] at hj'
      split_ifs at hj' with hl0
      · exact (gadLeft_ne_gadLayer lnext j') hj'.symm
      · rw [gadLayer_inj, Fin.ext_iff] at hj'
        dsimp [lnext] at hj'
        omega
    rw [SimpleGraph.degree, hmem, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (gadLayer_inj.mp h).2),
      Finset.card_univ, Fintype.card_fin]
    omega
  · have hlprev : l.1 - 1 < 2 * m := by omega
    let lprev : Fin (2 * m) := ⟨l.1 - 1, hlprev⟩
    let nextVert : GadVert d m :=
      if htop : l.1 = 2 * m - 1 then gadRight d m else gadLayer ⟨l.1 + 1, by omega⟩ j
    have hmem : (gadGraph d m hm).neighborFinset (gadLayer l j) =
        insert nextVert (Finset.univ.image (fun j' : Fin (d - 1) ↦ gadLayer lprev j')) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        induction x using gadVert_cases with
        | hL =>
          rw [gadGraph_adj_layer_left] at hx
          rcases hodd with ⟨k, hk⟩; omega
        | hR =>
          rw [gadGraph_adj_layer_right] at hx
          exact Or.inl (by simp [nextVert, hx])
        | hM l' j' =>
          rw [gadGraph_adj_layer_layer] at hx
          rcases hx with ⟨he, _⟩ | ⟨_, h⟩ | ⟨_, h1, hj⟩ | ⟨ho', h1, _⟩
          · exact absurd he (Nat.not_even_iff_odd.mpr hodd)
          · exact Or.inr ⟨j', by
              rw [gadLayer_inj]; exact ⟨Fin.ext (by dsimp [lprev]; omega), rfl⟩⟩
          · have htop : l.1 ≠ 2 * m - 1 := by omega
            left
            simp only [nextVert, dite_eq_right htop, gadLayer_inj]
            exact ⟨Fin.ext (by dsimp; exact h1), hj.symm⟩
          · exfalso
            have he' : Even l.1 := by rw [h1]; exact ho'.add_one
            exact (Nat.not_even_iff_odd.mpr hodd) he'
      · rintro (rfl | ⟨j', hj'⟩)
        · dsimp [nextVert]
          split_ifs with htop
          · rw [gadGraph_adj_layer_right]; exact htop
          · rw [gadGraph_adj_layer_layer]
            exact Or.inr (Or.inr (Or.inl ⟨hodd, rfl, rfl⟩))
        · rw [← hj', gadGraph_adj_layer_layer]
          right; left
          rcases hodd with ⟨k, hk⟩
          exact ⟨⟨k, by dsimp [lprev]; omega⟩, by dsimp [lprev]; omega⟩
    have hnot : nextVert ∉ Finset.univ.image (fun j' : Fin (d - 1) ↦ gadLayer lprev j') := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j' hj'
      dsimp [nextVert] at hj'
      split_ifs at hj' with htop
      · exact (gadRight_ne_gadLayer lprev j') hj'.symm
      · rw [gadLayer_inj, Fin.ext_iff] at hj'
        dsimp [lprev] at hj'
        omega
    rw [SimpleGraph.degree, hmem, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (gadLayer_inj.mp h).2),
      Finset.card_univ, Fintype.card_fin]
    omega

/-- Connectivity of `Gad(m)` for all `2 ≤ d` and `1 ≤ m`. -/
theorem gadGraph_connected {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (gadGraph d m hm).Connected := by
  have j0 : Fin (d - 1) := ⟨0, by omega⟩
  have hlayer : ∀ (n : ℕ) (hn : n < 2 * m) (j : Fin (d - 1)),
      (gadGraph d m hm).Reachable (gadLeft d m) (gadLayer ⟨n, hn⟩ j) := by
    intro n
    induction n with
    | zero =>
      intro hn j
      exact SimpleGraph.Adj.reachable ((gadGraph_adj_left_layer hm ⟨0, hn⟩ j).mpr rfl)
    | succ n ih =>
      intro hn j
      have hpre := ih (by omega) j
      rcases Nat.even_or_odd n with he | ho
      · exact hpre.trans (SimpleGraph.Adj.reachable
          ((gadGraph_adj_layer_layer hm _ _ _ _).mpr (Or.inl ⟨he, rfl⟩)))
      · exact hpre.trans (SimpleGraph.Adj.reachable
          ((gadGraph_adj_layer_layer hm _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨ho, rfl, rfl⟩)))))
  have hright : (gadGraph d m hm).Reachable (gadLeft d m) (gadRight d m) := by
    have hl : 2 * m - 1 < 2 * m := by omega
    exact (hlayer (2 * m - 1) hl j0).trans (SimpleGraph.Adj.reachable
      ((gadGraph_adj_layer_right hm ⟨2 * m - 1, hl⟩ j0).mpr rfl))
  have hto : ∀ z : GadVert d m, (gadGraph d m hm).Reachable (gadLeft d m) z := fun z ↦ by
    induction z using gadVert_cases with
    | hL => exact SimpleGraph.Reachable.refl _
    | hR => exact hright
    | hM l j => exact hlayer l.1 l.2 j
  exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩

/-- Standard spine path in `Gad(m)` along coordinate `j₀ : Fin (d - 1)` from `gadLeft` to
`gadRight`, having length `2 * m + 1`. -/
def gadSpineVertex {d m : ℕ} (j₀ : Fin (d - 1)) (t : Fin (2 * m + 2)) : GadVert d m :=
  if h0 : t.1 = 0 then gadLeft d m
  else if htop : t.1 = 2 * m + 1 then gadRight d m
  else gadLayer ⟨t.1 - 1, by omega⟩ j₀

lemma gadSpineVertex_zero {d m : ℕ} (j₀ : Fin (d - 1)) :
    gadSpineVertex j₀ ⟨0, by omega⟩ = gadLeft d m := by
  simp [gadSpineVertex]

lemma gadSpineVertex_last {d m : ℕ} (j₀ : Fin (d - 1)) :
    gadSpineVertex j₀ ⟨2 * m + 1, by omega⟩ = gadRight d m := by
  simp [gadSpineVertex]

lemma gadSpineVertex_mid {d m : ℕ} (j₀ : Fin (d - 1)) (l : Fin (2 * m)) :
    gadSpineVertex j₀ ⟨l.1 + 1, by omega⟩ = gadLayer l j₀ := by
  simp [gadSpineVertex, l.isLt.ne]

lemma gadSpineVertex_adj {d m : ℕ} (hm : 1 ≤ m) (j₀ : Fin (d - 1))
    (t : Fin (2 * m + 1)) :
    (gadGraph d m hm).Adj (gadSpineVertex j₀ ⟨t.1, by omega⟩)
      (gadSpineVertex j₀ ⟨t.1 + 1, by omega⟩) := by
  have ht := t.isLt
  by_cases ht0 : t.1 = 0
  · simp only [gadSpineVertex, dite_eq_left ht0, dite_eq_right (show t.1 + 1 ≠ 0 by omega),
      dite_eq_right (show t.1 + 1 ≠ 2 * m + 1 by omega), gadGraph_adj_left_layer]
    dsimp; omega
  · by_cases htop : t.1 = 2 * m
    · simp only [gadSpineVertex, dite_eq_right ht0, dite_eq_right (show t.1 ≠ 2 * m + 1 by omega),
        dite_eq_right (show t.1 + 1 ≠ 0 by omega),
        dite_eq_left (show t.1 + 1 = 2 * m + 1 by omega), gadGraph_adj_layer_right]
      omega
    · simp only [gadSpineVertex, dite_eq_right ht0, dite_eq_right (show t.1 ≠ 2 * m + 1 by omega),
        dite_eq_right (show t.1 + 1 ≠ 0 by omega),
        dite_eq_right (show t.1 + 1 ≠ 2 * m + 1 by omega)]
      rw [gadGraph_adj_layer_layer]
      rcases Nat.even_or_odd (t.1 - 1) with he | ho
      · exact Or.inl ⟨he, by dsimp; omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ho, by dsimp; omega, rfl⟩))

lemma gadSpineVertex_depth {d m : ℕ} (j₀ : Fin (d - 1)) (t : Fin (2 * m + 2)) :
    gadDepth (gadSpineVertex j₀ t) = t.1 := by
  by_cases h0 : t.1 = 0
  · simp [gadSpineVertex, h0]
  · by_cases htop : t.1 = 2 * m + 1
    · simp [gadSpineVertex, htop]
    · have := t.isLt
      simp only [gadSpineVertex, dite_eq_right h0, dite_eq_right htop, gadDepth_layer]
      omega

/-- Mapping a walk `w : H.Walk a b` of length `2 * m + 1` in any simple graph `H` to a graph
homomorphism `Gad(m) →g H` sending layer `l` to `w.getVert (l + 1)`. -/
def gadHomOfWalk {V : Type*} {H : SimpleGraph V} {d m : ℕ} (hm : 1 ≤ m)
    {a b : V} (w : H.Walk a b) (hw : w.length = 2 * m + 1) :
    gadGraph d m hm →g H where
  toFun x := w.getVert (gadDepth x)
  map_rel' := by
    intro x y hadj
    have hxle := gadDepth_le x
    have hyle := gadDepth_le y
    rcases gadDepth_eq_of_adj hm hadj with h1 | h1
    · rw [h1]; exact w.adj_getVert_succ (by omega)
    · rw [h1]; exact (w.adj_getVert_succ (by omega)).symm

@[simp] lemma gadHomOfWalk_left {V : Type*} {H : SimpleGraph V} {d m : ℕ} (hm : 1 ≤ m)
    {a b : V} (w : H.Walk a b) (hw : w.length = 2 * m + 1) :
    gadHomOfWalk hm w hw (gadLeft d m) = a := by
  change w.getVert (gadDepth (gadLeft d m)) = a
  rw [gadDepth_left, w.getVert_zero]

@[simp] lemma gadHomOfWalk_right {V : Type*} {H : SimpleGraph V} {d m : ℕ} (hm : 1 ≤ m)
    {a b : V} (w : H.Walk a b) (hw : w.length = 2 * m + 1) :
    gadHomOfWalk hm w hw (gadRight d m) = b := by
  change w.getVert (gadDepth (gadRight d m)) = b
  rw [gadDepth_right, ← hw, w.getVert_length]

@[simp] lemma gadHomOfWalk_layer {V : Type*} {H : SimpleGraph V} {d m : ℕ} (hm : 1 ≤ m)
    {a b : V} (w : H.Walk a b) (hw : w.length = 2 * m + 1)
    (l : Fin (2 * m)) (j : Fin (d - 1)) :
    gadHomOfWalk hm w hw (gadLayer l j) = w.getVert (l.1 + 1) := by
  change w.getVert (gadDepth (gadLayer l j)) = w.getVert (l.1 + 1)
  rw [gadDepth_layer]

/-- Linear potential on `GadVert d m` interpolating linearly from `valL` at `gadLeft` to
`valR` at `gadRight`. -/
noncomputable def gadLinearPotential {d m : ℕ} (valL valR : ℝ) (x : GadVert d m) : ℝ :=
  valL + (valR - valL) * ((gadDepth x : ℝ) / (2 * m + 1 : ℝ))

theorem gadLinearPotential_left {d m : ℕ} (valL valR : ℝ) :
    gadLinearPotential valL valR (gadLeft d m) = valL := by
  simp [gadLinearPotential]

theorem gadLinearPotential_right {d m : ℕ} (valL valR : ℝ) :
    gadLinearPotential valL valR (gadRight d m) = valR := by
  have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  simp only [gadLinearPotential, gadDepth_right, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  rw [div_self hne, mul_one, add_sub_cancel]

theorem gadLinearPotential_mem_Icc {d m : ℕ} {lo hi valL valR : ℝ}
    (hL : valL ∈ Set.Icc lo hi) (hR : valR ∈ Set.Icc lo hi) (x : GadVert d m) :
    gadLinearPotential valL valR x ∈ Set.Icc lo hi := by
  have hden : (0 : ℝ) < 2 * m + 1 := by positivity
  have ht0 : (0 : ℝ) ≤ (gadDepth x : ℝ) / (2 * m + 1 : ℝ) := by positivity
  have hle : gadDepth x ≤ 2 * m + 1 := gadDepth_le x
  have ht1 : (gadDepth x : ℝ) / (2 * m + 1 : ℝ) ≤ 1 :=
    (div_le_one hden).mpr (by exact_mod_cast hle)
  have hrew : gadLinearPotential valL valR x =
      (1 - (gadDepth x : ℝ) / (2 * m + 1 : ℝ)) * valL +
      ((gadDepth x : ℝ) / (2 * m + 1 : ℝ)) * valR := by
    simp only [gadLinearPotential]; ring
  rw [hrew]
  exact ⟨by nlinarith [hL.1, hR.1], by nlinarith [hL.2, hR.2]⟩

theorem abs_gadLinearPotential_sub_le {d m : ℕ} (hm : 1 ≤ m) (valL valR : ℝ)
    {x y : GadVert d m} (h : (gadGraph d m hm).Adj x y) :
    |gadLinearPotential valL valR y - gadLinearPotential valL valR x| ≤
      |valR - valL| / (2 * m + 1 : ℝ) := by
  have hden : (0 : ℝ) < 2 * m + 1 := by positivity
  have hdiff : ∀ a b : GadVert d m,
      gadDepth b = gadDepth a + 1 →
      gadLinearPotential valL valR b - gadLinearPotential valL valR a =
        (valR - valL) / (2 * m + 1 : ℝ) := by
    intro a b hab
    simp only [gadLinearPotential, hab, Nat.cast_add, Nat.cast_one]
    ring
  rcases gadDepth_eq_of_adj hm h with h1 | h1
  · rw [hdiff x y h1, abs_div, abs_of_pos hden]
  · rw [← abs_neg, neg_sub, hdiff y x h1, abs_div, abs_of_pos hden]

end GadgetGraph

section GadgetFlow

private def gadFlowFwd {d m : ℕ} (hd : 3 ≤ d) (c : ℚ) (x y : GadVert d m) : ℚ :=
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  match x, y with
  | Sum.inl (), Sum.inr (Sum.inr (l, j)) => if l.1 = 0 ∧ j = j0 then c else 0
  | Sum.inr (Sum.inr (l, j)), Sum.inr (Sum.inl ()) =>
      if l.1 = 2 * m - 1 ∧ j = j0 then c else 0
  | Sum.inr (Sum.inr (l₁, j₁)), Sum.inr (Sum.inr (l₂, j₂)) =>
      if l₂.1 = l₁.1 + 1 ∧ j₁ = j0 ∧ j₂ = j0 then c else 0
  | _, _ => 0

/-- Explicit flow on `GadVert d m` routing value `c` from `gadLeft` to `gadRight` along spine
index `j₀ = 0`, and `0` on all other edges. -/
def gadFlow {d m : ℕ} (hd : 3 ≤ d) (c : ℚ) (x y : GadVert d m) : ℚ :=
  if gadDepth y = gadDepth x + 1 then gadFlowFwd hd c x y
  else if gadDepth x = gadDepth y + 1 then -gadFlowFwd hd c y x
  else 0

lemma gadFlow_antisymm {d m : ℕ} (hd : 3 ≤ d) (c : ℚ) (x y : GadVert d m) :
    gadFlow hd c y x = -gadFlow hd c x y := by
  dsimp only [gadFlow]
  by_cases h1 : gadDepth x = gadDepth y + 1 <;> by_cases h2 : gadDepth y = gadDepth x + 1
  · omega
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, neg_neg]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, neg_zero]

lemma abs_gadFlow_le {d m : ℕ} (hd : 3 ≤ d) (c : ℚ) (x y : GadVert d m) :
    |gadFlow hd c x y| ≤ |c| := by
  have hfwd : ∀ a b : GadVert d m, |gadFlowFwd hd c a b| ≤ |c| := fun a b ↦ by
    rcases a with ⟨⟩ | ⟨⟨⟩ | ⟨l₁, j₁⟩⟩ <;> rcases b with ⟨⟩ | ⟨⟨⟩ | ⟨l₂, j₂⟩⟩ <;>
      dsimp only [gadFlowFwd]
    all_goals first | simp | (split_ifs <;> simp)
  dsimp only [gadFlow]
  split_ifs
  · exact hfwd x y
  · rw [abs_neg]; exact hfwd y x
  · simp

lemma gadFlow_eq_zero_of_not_adj {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (c : ℚ)
    {x y : GadVert d m} (hnot : ¬ (gadGraph d m hm).Adj x y) :
    gadFlow hd c x y = 0 := by
  have hfwd : ∀ a b : GadVert d m,
      ¬ (gadGraph d m hm).Adj a b → gadFlowFwd hd c a b = 0 := by
    intro a b hab
    induction a using gadVert_cases with
    | hL =>
      induction b using gadVert_cases with
      | hL => rfl
      | hR => rfl
      | hM l₂ j₂ =>
        rw [gadLeft_def, gadLayer_def]
        dsimp only [gadFlowFwd]
        split_ifs with h
        · exact absurd ((gadGraph_adj_left_layer hm l₂ j₂).mpr h.1) hab
        · rfl
    | hR =>
      induction b using gadVert_cases with
      | hL => rfl
      | hR => rfl
      | hM _ _ => rfl
    | hM l₁ j₁ =>
      induction b using gadVert_cases with
      | hL => rfl
      | hR =>
        rw [gadLayer_def, gadRight_def]
        dsimp only [gadFlowFwd]
        split_ifs with h
        · exact absurd ((gadGraph_adj_layer_right hm l₁ j₁).mpr h.1) hab
        · rfl
      | hM l₂ j₂ =>
        rw [gadLayer_def, gadLayer_def]
        dsimp only [gadFlowFwd]
        split_ifs with h
        · rcases Nat.even_or_odd l₁.1 with he | ho
          · exact absurd ((gadGraph_adj_layer_layer hm l₁ l₂ j₁ j₂).mpr (Or.inl ⟨he, h.1⟩)) hab
          · exact absurd ((gadGraph_adj_layer_layer hm l₁ l₂ j₁ j₂).mpr
              (Or.inr (Or.inr (Or.inl ⟨ho, h.1, h.2.1.trans h.2.2.symm⟩)))) hab
        · rfl
  dsimp only [gadFlow]
  split_ifs
  · exact hfwd x y hnot
  · rw [hfwd y x fun h ↦ hnot h.symm, neg_zero]
  · rfl

private lemma sum_gadVert {d m : ℕ} (g : GadVert d m → ℚ) :
    ∑ y : GadVert d m, g y =
      g (gadLeft d m) + g (gadRight d m) +
        ∑ l : Fin (2 * m), ∑ j : Fin (d - 1), g (gadLayer l j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  simp only [gadLeft_def, gadRight_def, gadLayer_def, add_assoc]

lemma gadFlow_left_sum {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (c : ℚ) :
    ∑ y : GadVert d m, gadFlow hd c (gadLeft d m) y = c := by
  rw [sum_gadVert]
  have hL : gadFlow hd c (gadLeft d m) (gadLeft d m) = 0 := by simp [gadFlow]
  have hR : gadFlow hd c (gadLeft d m) (gadRight d m) = 0 := by
    dsimp only [gadFlow]; rw [gadDepth_left, gadDepth_right]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hM : ∀ (l : Fin (2 * m)) (j : Fin (d - 1)),
      gadFlow hd c (gadLeft d m) (gadLayer l j) =
        if l.1 = 0 ∧ j = ⟨0, by omega⟩ then c else 0 := fun l j ↦ by
    dsimp only [gadFlow]; rw [gadDepth_left, gadDepth_layer]
    by_cases hl : l.1 = 0
    · rw [ite_eq_left (by omega)]
      simp only [gadLeft_def, gadLayer_def, gadFlowFwd, hl, true_and]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h ↦ hl h.1)]
  simp_rw [hL, hR, hM]
  have hinner : ∀ l : Fin (2 * m),
      ∑ j : Fin (d - 1), (if l.1 = 0 ∧ j = (⟨0, by omega⟩ : Fin (d - 1)) then c else 0) =
        if l = ⟨0, by omega⟩ then c else 0 := fun l ↦ by
    by_cases hl : l.1 = 0
    · have hl' : l = ⟨0, by omega⟩ := Fin.ext hl
      simp [hl', Finset.sum_ite_eq']
    · have hl' : l ≠ ⟨0, by omega⟩ := fun h ↦ hl (congrArg Fin.val h)
      simp [hl, hl']
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]

lemma gadFlow_right_sum {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) (c : ℚ) :
    ∑ y : GadVert d m, gadFlow hd c (gadRight d m) y = -c := by
  rw [sum_gadVert]
  have hL : gadFlow hd c (gadRight d m) (gadLeft d m) = 0 := by
    dsimp only [gadFlow]; rw [gadDepth_left, gadDepth_right]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hR : gadFlow hd c (gadRight d m) (gadRight d m) = 0 := by simp [gadFlow]
  have hM : ∀ (l : Fin (2 * m)) (j : Fin (d - 1)),
      gadFlow hd c (gadRight d m) (gadLayer l j) =
        if l.1 = 2 * m - 1 ∧ j = ⟨0, by omega⟩ then -c else 0 := fun l j ↦ by
    dsimp only [gadFlow]; rw [gadDepth_right, gadDepth_layer]
    by_cases hl : l.1 = 2 * m - 1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [gadRight_def, gadLayer_def, gadFlowFwd, hl, true_and]
      split_ifs <;> ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h ↦ hl h.1)]
  simp_rw [hL, hR, hM]
  have hinner : ∀ l : Fin (2 * m),
      ∑ j : Fin (d - 1),
        (if l.1 = 2 * m - 1 ∧ j = (⟨0, by omega⟩ : Fin (d - 1)) then -c else 0) =
        if l = ⟨2 * m - 1, by omega⟩ then -c else 0 := fun l ↦ by
    by_cases hl : l.1 = 2 * m - 1
    · have hl' : l = ⟨2 * m - 1, by omega⟩ := Fin.ext hl
      simp [hl', Finset.sum_ite_eq']
    · have hl' : l ≠ ⟨2 * m - 1, by omega⟩ := fun h ↦ hl (congrArg Fin.val h)
      simp [hl, hl']
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]

lemma gadFlow_layer_sum {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (l : Fin (2 * m)) (j : Fin (d - 1)) (c : ℚ) :
    ∑ y : GadVert d m, gadFlow hd c (gadLayer l j) y = 0 := by
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  rw [sum_gadVert]
  have hL : gadFlow hd c (gadLayer l j) (gadLeft d m) =
      if l.1 = 0 ∧ j = j0 then -c else 0 := by
    dsimp only [gadFlow]; rw [gadDepth_left, gadDepth_layer]
    by_cases h0 : l.1 = 0
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [gadLeft_def, gadLayer_def, gadFlowFwd, h0, true_and, j0]
      split_ifs <;> ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h ↦ h0 h.1)]
  have hR : gadFlow hd c (gadLayer l j) (gadRight d m) =
      if l.1 = 2 * m - 1 ∧ j = j0 then c else 0 := by
    dsimp only [gadFlow]; rw [gadDepth_right, gadDepth_layer]
    by_cases htop : l.1 = 2 * m - 1
    · rw [ite_eq_left (by omega)]
      simp only [gadRight_def, gadLayer_def, gadFlowFwd, htop, true_and, j0]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h ↦ htop h.1)]
  have hM : ∀ (l' : Fin (2 * m)) (j' : Fin (d - 1)),
      gadFlow hd c (gadLayer l j) (gadLayer l' j') =
        (if l'.1 = l.1 + 1 ∧ j = j0 ∧ j' = j0 then c else 0) +
        (if l.1 = l'.1 + 1 ∧ j' = j0 ∧ j = j0 then -c else 0) := fun l' j' ↦ by
    dsimp only [gadFlow]; rw [gadDepth_layer, gadDepth_layer]
    by_cases hn : l'.1 = l.1 + 1
    · have hp : l.1 ≠ l'.1 + 1 := by omega
      have hrhs : (if l.1 = l'.1 + 1 ∧ j' = j0 ∧ j = j0 then -c else 0) = 0 :=
        ite_eq_right (fun h ↦ hp h.1)
      rw [ite_eq_left (by omega), hrhs, add_zero, gadLayer_def, gadLayer_def]
      dsimp only [gadFlowFwd]
    · by_cases hp : l.1 = l'.1 + 1
      · have hlhs : (if l'.1 = l.1 + 1 ∧ j = j0 ∧ j' = j0 then c else 0) = 0 :=
          ite_eq_right (fun h ↦ hn h.1)
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hlhs, zero_add,
          gadLayer_def, gadLayer_def]
        dsimp only [gadFlowFwd]
        by_cases hj : j = j0 <;> by_cases hj' : j' = j0 <;> simp [hp, j0, hj, hj']
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h ↦ hn h.1),
          ite_eq_right (fun h ↦ hp h.1), add_zero]
  rw [hL, hR]
  simp_rw [hM, Finset.sum_add_distrib]
  by_cases hj : j = j0
  · subst hj
    have hsum1 : ∑ l' : Fin (2 * m), ∑ j' : Fin (d - 1),
        (if l'.1 = l.1 + 1 ∧ j0 = j0 ∧ j' = j0 then c else 0) =
        if l.1 = 2 * m - 1 then 0 else c := by
      have hinner : ∀ l' : Fin (2 * m), ∑ j' : Fin (d - 1),
          (if l'.1 = l.1 + 1 ∧ j0 = j0 ∧ j' = j0 then c else 0) =
          if l'.1 = l.1 + 1 then c else 0 := fun l' ↦ by
        rw [Finset.sum_eq_single j0]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      rw [Finset.sum_congr rfl fun l' _ ↦ hinner l']
      by_cases htop : l.1 = 2 * m - 1
      · rw [ite_eq_left htop]
        exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right (by have := l'.isLt; omega)
      · rw [ite_eq_right htop]
        let l₀ : Fin (2 * m) := ⟨l.1 + 1, by omega⟩
        rw [Finset.sum_eq_single l₀]
        · dsimp [l₀]; simp
        · intro b _ hb
          exact ite_eq_right (fun h ↦ hb (Fin.ext h))
        · intro hmem; exact absurd (Finset.mem_univ l₀) hmem
    have hsum2 : ∑ l' : Fin (2 * m), ∑ j' : Fin (d - 1),
        (if l.1 = l'.1 + 1 ∧ j' = j0 ∧ j0 = j0 then -c else 0) =
        if l.1 = 0 then 0 else -c := by
      have hinner : ∀ l' : Fin (2 * m), ∑ j' : Fin (d - 1),
          (if l.1 = l'.1 + 1 ∧ j' = j0 ∧ j0 = j0 then -c else 0) =
          if l.1 = l'.1 + 1 then -c else 0 := fun l' ↦ by
        rw [Finset.sum_eq_single j0]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      rw [Finset.sum_congr rfl fun l' _ ↦ hinner l']
      by_cases h0 : l.1 = 0
      · rw [ite_eq_left h0]
        exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right (by omega)
      · rw [ite_eq_right h0]
        let l₀ : Fin (2 * m) := ⟨l.1 - 1, by omega⟩
        rw [Finset.sum_eq_single l₀]
        · dsimp [l₀]; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        · intro b _ hb
          exact ite_eq_right (fun h ↦ hb (Fin.ext (by dsimp [l₀]; omega)))
        · intro hmem; exact absurd (Finset.mem_univ l₀) hmem
    rw [hsum1, hsum2]
    by_cases h0 : l.1 = 0 <;> by_cases htop : l.1 = 2 * m - 1
    · omega
    · rw [ite_eq_left ⟨h0, rfl⟩, ite_eq_right (fun h ↦ htop h.1),
        ite_eq_right htop, ite_eq_left h0]; ring
    · rw [ite_eq_right (fun h ↦ h0 h.1), ite_eq_left ⟨htop, rfl⟩,
        ite_eq_left htop, ite_eq_right h0]; ring
    · rw [ite_eq_right (fun h ↦ h0 h.1), ite_eq_right (fun h ↦ htop h.1),
        ite_eq_right htop, ite_eq_right h0]; ring
  · simp [hj]

end GadgetFlow

end Papers.arxiv_2512_17071
