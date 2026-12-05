module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Pritam
   Chandra Pramanik, "Cancellation of a critical pair in discrete Morse theory and its effect on
   (co)boundary operators", arXiv:2502.06520, https://arxiv.org/abs/2502.06520, DOI:
   https://doi.org/10.1016/j.aam.2026.103094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Order.Lattice
import Mathlib.Data.Nat.Bitwise

/-!
# Matching Complex `M(K_7)` Model, Edge Ordering, and Bitmask Encoding

Canonical model of the matching complex `M(K_7)` as the independence complex of the line graph
of `K_7`, lexicographic and colexicographic orderings on the 21 edges, 21-bit face bitmask
encoding `faceMask`/`maskToFinset`, cardinality bound `1 ≤ |σ| ≤ 3`, and exact 231-face
enumeration `allFaces231` (`arXiv:2502.06520`, Section 4 / Appendix A), under standard Lean
axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2502_06520

open TauCeti.SetLike (Face)
open AbstractSimplicialComplex

/-! ### 1. Canonical carrier for `M(K_7)`, edge ordering, and bitmask encoding -/

/-- The complete graph `K_7` on `Fin 7`. -/
abbrev K7Graph : SimpleGraph (Fin 7) := ⊤

/-- The 21 edges of `K_7`. -/
abbrev K7Edge := K7Graph.edgeSet

/-- The matching complex `M(K_7)` as the independence complex of the line graph of `K_7`. -/
abbrev K7MatchingComplex : AbstractSimplicialComplex K7Edge := K7Graph.lineGraph.indepComplex

/-- Lexicographic enumeration of the 21 ordered pairs `(i, j)` with `i < j` in `Fin 7`. -/
@[expose] def lexPair (k : Fin 21) : {p : Fin 7 × Fin 7 // p.1 < p.2} :=
  match k.1 with
  | 0  => ⟨(0, 1), by decide⟩ | 1  => ⟨(0, 2), by decide⟩ | 2  => ⟨(0, 3), by decide⟩
  | 3  => ⟨(0, 4), by decide⟩ | 4  => ⟨(0, 5), by decide⟩ | 5  => ⟨(0, 6), by decide⟩
  | 6  => ⟨(1, 2), by decide⟩ | 7  => ⟨(1, 3), by decide⟩ | 8  => ⟨(1, 4), by decide⟩
  | 9  => ⟨(1, 5), by decide⟩ | 10 => ⟨(1, 6), by decide⟩ | 11 => ⟨(2, 3), by decide⟩
  | 12 => ⟨(2, 4), by decide⟩ | 13 => ⟨(2, 5), by decide⟩ | 14 => ⟨(2, 6), by decide⟩
  | 15 => ⟨(3, 4), by decide⟩ | 16 => ⟨(3, 5), by decide⟩ | 17 => ⟨(3, 6), by decide⟩
  | 18 => ⟨(4, 5), by decide⟩ | 19 => ⟨(4, 6), by decide⟩ | _  => ⟨(5, 6), by decide⟩

private def pairToFin21 (p : {p : Fin 7 × Fin 7 // p.1 < p.2}) : Fin 21 :=
  ⟨p.1.1.1 * (13 - p.1.1.1) / 2 + (p.1.2.1 - p.1.1.1 - 1), by
    rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
    change a * (13 - a) / 2 + (b - a - 1) < 21
    have hlt : a < b := hab
    rcases a with _ | _ | _ | _ | _ | _ | _ | n <;> simp_all <;> omega⟩

private def fin21EquivPair : Fin 21 ≃ {p : Fin 7 × Fin 7 // p.1 < p.2} where
  toFun := lexPair
  invFun := pairToFin21
  left_inv := by decide
  right_inv := by decide

/-- Equivalence between edges of `K_7` and strictly ordered vertex pairs `(i, j)` with `i < j`. -/
def k7EdgePairEquiv : K7Edge ≃ {p : Fin 7 × Fin 7 // p.1 < p.2} where
  toFun e :=
    ⟨Sym2.lift ⟨fun a b ↦ if a < b then (a, b) else (b, a), fun a b ↦ by
        by_cases h : a < b
        · simp [h, not_lt.mpr h.le]
        · by_cases h' : b < a
          · simp [h, h']
          · have hab : a = b := le_antisymm (not_lt.mp h') (not_lt.mp h)
            subst hab; simp⟩ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := by simpa [K7Graph] using he
        change (if a < b then (a, b) else (b, a)).1 < (if a < b then (a, b) else (b, a)).2
        by_cases h : a < b
        · simp [h]
        · simp [h, lt_of_le_of_ne (not_lt.mp h) hne.symm]⟩
  invFun p := ⟨s(p.1.1, p.1.2), by simp [ne_of_lt p.2]⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      apply Subtype.ext
      by_cases h : a < b
      · simp [h]
      · simp [h, Sym2.eq_swap]
  right_inv p := by
    apply Subtype.ext
    change (if p.1.1 < p.1.2 then (p.1.1, p.1.2) else (p.1.2, p.1.1)) = p.1
    simp [p.2]

/-- Lexicographic bijection `Fin 21 ≃ K7Edge`. -/
def fin21EquivK7Edge : Fin 21 ≃ K7Edge :=
  fin21EquivPair.trans k7EdgePairEquiv.symm

/-- Lexicographic linear order on the 21 edges of `K_7`. -/
@[instance_reducible] def k7EdgeLinearOrder : LinearOrder K7Edge :=
  LinearOrder.lift' fin21EquivK7Edge.symm fin21EquivK7Edge.symm.injective

/-- Scoped lexicographic `LinearOrder` on `K7Edge` (never registered globally). -/
scoped instance (priority := high) instLinearOrderK7Edge : LinearOrder K7Edge :=
  k7EdgeLinearOrder

/-- Scoped lexicographic `PartialOrder` on `K7Edge` aligned with `instLinearOrderK7Edge`. -/
scoped instance (priority := high) instPartialOrderK7Edge : PartialOrder K7Edge :=
  k7EdgeLinearOrder.toPartialOrder

/-- Scoped lexicographic `Preorder` on `K7Edge` aligned with `instLinearOrderK7Edge`. -/
scoped instance (priority := high) instPreorderK7Edge : Preorder K7Edge :=
  k7EdgeLinearOrder.toPreorder

/-- Scoped lexicographic `LT` on `K7Edge` aligned with `instLinearOrderK7Edge`. -/
scoped instance (priority := high) instLTK7Edge : LT K7Edge :=
  k7EdgeLinearOrder.toLT

/-- Scoped lexicographic `LE` on `K7Edge` aligned with `instLinearOrderK7Edge`. -/
scoped instance (priority := high) instLEK7Edge : LE K7Edge :=
  k7EdgeLinearOrder.toLE

open scoped Papers.arxiv_2502_06520

/-- The `t`-th edge index (`0 ≤ t < 21`) in colexicographic order (`j = 1..6`, `i = 0..j-1`). -/
@[expose] def colexIdx (t : Fin 21) : Fin 21 :=
  let colexIndices : List (Fin 21) :=
    [0, 1, 6, 2, 7, 11, 3, 8, 12, 15, 4, 9, 13, 16, 18, 5, 10, 14, 17, 19, 20]
  colexIndices[t.1]'(Nat.lt_of_lt_of_eq t.2 rfl)

/-- The 21 edges of `K_7` in colexicographic order (`j = 1..6`, `i = 0..j-1`). -/
def colexK7Edges : List K7Edge :=
  (List.finRange 21).map fun t ↦ fin21EquivK7Edge (colexIdx t)

/-- Length of `colexK7Edges`. -/
theorem colexK7Edges_length : colexK7Edges.length = 21 := by
  simp [colexK7Edges]

/-- Indexing formula for `colexK7Edges`. -/
theorem colexK7Edges_getElem {s : ℕ} (hs : s < 21) (hlen : s < colexK7Edges.length) :
    colexK7Edges[s]'hlen = fin21EquivK7Edge (colexIdx ⟨s, hs⟩) := by
  simp [colexK7Edges]

/-- Order-preservation equivalence for `fin21EquivK7Edge` under `k7EdgeLinearOrder`. -/
theorem fin21EquivK7Edge_lt_iff (a b : Fin 21) :
    fin21EquivK7Edge a < fin21EquivK7Edge b ↔ a < b := by
  change fin21EquivK7Edge.symm (fin21EquivK7Edge a) < fin21EquivK7Edge.symm (fin21EquivK7Edge b) ↔
    a < b
  simp

private theorem k7Edge_lt_iff (e₁ e₂ : K7Edge) :
    e₁ < e₂ ↔ fin21EquivK7Edge.symm e₁ < fin21EquivK7Edge.symm e₂ := Iff.rfl

/-- Lexicographic characterization of `k7EdgeLinearOrder`. -/
theorem k7EdgeLinearOrder_lt_iff (e₁ e₂ : K7Edge) :
    e₁ < e₂ ↔ (k7EdgePairEquiv e₁).1.1 < (k7EdgePairEquiv e₂).1.1 ∨
      ((k7EdgePairEquiv e₁).1.1 = (k7EdgePairEquiv e₂).1.1 ∧
        (k7EdgePairEquiv e₁).1.2 < (k7EdgePairEquiv e₂).1.2) := by
  obtain ⟨a, rfl⟩ := fin21EquivK7Edge.surjective e₁
  obtain ⟨b, rfl⟩ := fin21EquivK7Edge.surjective e₂
  rw [fin21EquivK7Edge_lt_iff]
  simp only [fin21EquivK7Edge, Equiv.trans_apply, Equiv.apply_symm_apply]
  change a < b ↔ (lexPair a).1.1 < (lexPair b).1.1 ∨
    ((lexPair a).1.1 = (lexPair b).1.1 ∧ (lexPair a).1.2 < (lexPair b).1.2)
  revert a b; decide

/-- Two-bit vertex mask `2^i ||| 2^j` of the `k`-th edge of `K_7`. -/
@[expose] def edgeVertMask (k : Fin 21) : ℕ :=
  (1 <<< (lexPair k).1.1.1) ||| (1 <<< (lexPair k).1.2.1)

/-- Boolean vertex-disjointness test for edges `a` and `b` of `K_7`. -/
@[expose] def eDisj (a b : Fin 21) : Bool :=
  (edgeVertMask a &&& edgeVertMask b) == 0

/-- Definitional equation for `eDisj`. -/
theorem eDisj_def (a b : Fin 21) :
    eDisj a b = ((edgeVertMask a &&& edgeVertMask b) == 0) := rfl

/-- Non-adjacency in the line graph of `K_7` expressed via `eDisj`. -/
theorem lineGraph_not_adj_iff (a b : Fin 21) :
    ¬ K7Graph.lineGraph.Adj (fin21EquivK7Edge a) (fin21EquivK7Edge b) ↔
      a = b ∨ eDisj a b = true := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  have heq : (fin21EquivK7Edge a = fin21EquivK7Edge b) ↔ a = b := fin21EquivK7Edge.injective.eq_iff
  have hex : (∃ v : Fin 7, v ∈ (fin21EquivK7Edge a).1 ∧ v ∈ (fin21EquivK7Edge b).1) ↔
      eDisj a b = false := by
    change (∃ v : Fin 7, v ∈ s((lexPair a).1.1, (lexPair a).1.2) ∧
      v ∈ s((lexPair b).1.1, (lexPair b).1.2)) ↔ eDisj a b = false
    revert a b; decide
  by_cases hab : a = b
  · subst hab; simp
  · simp [heq, hab, hex]

/-- 21-bit integer mask encoding a finite set of edges of `K_7`. -/
def faceMask (σ : Finset K7Edge) : ℕ :=
  (Finset.univ.filter fun k : Fin 21 ↦ fin21EquivK7Edge k ∈ σ).sum fun k ↦ 2 ^ k.1

/-- Decode a 21-bit integer mask into a `Finset K7Edge`. -/
def maskToFinset (m : ℕ) : Finset K7Edge :=
  (Finset.univ.filter fun k : Fin 21 ↦ m.testBit k.1).map fin21EquivK7Edge.toEmbedding

private theorem testBit_two_pow_add_of_lt {a x k : ℕ} (hx : x < 2 ^ a) :
    (2 ^ a + x).testBit k = (decide (a = k) || x.testBit k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy k a with hka | rfl | hak
  · have hdiv : (2 ^ a + x) / 2 ^ k = 2 ^ (a - k) + x / 2 ^ k := by
      rw [show 2 ^ a = 2 ^ k * 2 ^ (a - k) by rw [← Nat.pow_add, Nat.add_sub_cancel' hka.le],
        Nat.mul_add_div (Nat.two_pow_pos k)]
    have heven : 2 ^ (a - k) % 2 = 0 := by
      have h1 : 1 ≤ a - k := by omega
      have hpow : 2 ^ (a - k) = 2 * 2 ^ (a - k - 1) := by
        calc 2 ^ (a - k) = 2 ^ (a - k - 1 + 1) := by rw [Nat.sub_add_cancel h1]
          _ = 2 * 2 ^ (a - k - 1) := by rw [Nat.pow_succ, mul_comm]
      rw [hpow]
      omega
    have hne : a ≠ k := ne_of_gt hka
    simp [hne, hdiv, Nat.add_mod, heven]
  · have hdiv : (2 ^ k + x) / 2 ^ k = 1 := by
      rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.two_pow_pos k),
        Nat.div_eq_of_lt hx]
    simp [hdiv]
  · have hlt : 2 ^ a + x < 2 ^ k := by
      have h1 : 2 ^ a + x < 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hak)
    have hlt2 : x < 2 ^ k := lt_trans hx (Nat.pow_lt_pow_right (by omega) hak)
    have hne : a ≠ k := ne_of_lt hak
    simp [hne, Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hlt2]

private theorem sum_pow_two_lt (S : Finset ℕ) (n : ℕ) (hS : ∀ i ∈ S, i < n) :
    S.sum (fun i ↦ 2 ^ i) < 2 ^ n := by
  induction n generalizing S with
  | zero =>
    have hE : S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by have := hS i hi; omega
    simp [hE]
  | succ m ih =>
    by_cases hm : m ∈ S
    · rw [← Finset.add_sum_erase _ _ hm]
      have hlt := ih (S.erase m) fun i hi ↦ by
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        have := hS i him; omega
      rw [Nat.pow_succ]; omega
    · have hlt := ih S fun i hi ↦ by
        have := hS i hi
        have hne : i ≠ m := fun h ↦ hm (h ▸ hi)
        omega
      rw [Nat.pow_succ]; omega

private theorem testBit_sum_pow_two_nat (S : Finset ℕ) (k : ℕ) :
    (S.sum fun i ↦ 2 ^ i).testBit k = decide (k ∈ S) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (hmax a h)
    rw [Finset.sum_insert has, testBit_two_pow_add_of_lt (sum_pow_two_lt s a hmax), ih]
    by_cases hka : a = k
    · subst hka; simp
    · have hka' : k ≠ a := Ne.symm hka
      simp [hka, hka']

/-- Bit `k` of `faceMask σ` tests membership of edge `fin21EquivK7Edge k` in `σ`. -/
theorem testBit_faceMask (σ : Finset K7Edge) (k : Fin 21) :
    (faceMask σ).testBit k.1 = decide (fin21EquivK7Edge k ∈ σ) := by
  unfold faceMask
  let S : Finset ℕ := (Finset.univ.filter fun i : Fin 21 ↦ fin21EquivK7Edge i ∈ σ).map
    ⟨Fin.val, Fin.val_injective⟩
  have hsum : (Finset.univ.filter fun i : Fin 21 ↦ fin21EquivK7Edge i ∈ σ).sum (fun i ↦ 2 ^ i.1) =
      S.sum (fun i ↦ 2 ^ i) := by
    simp [S]
  rw [hsum, testBit_sum_pow_two_nat]
  simp [S]

/-- Strict upper bound `faceMask σ < 2 ^ 21`. -/
theorem faceMask_lt (σ : Finset K7Edge) : faceMask σ < 2 ^ 21 := by
  unfold faceMask
  let S : Finset ℕ := (Finset.univ.filter fun i : Fin 21 ↦ fin21EquivK7Edge i ∈ σ).map
    ⟨Fin.val, Fin.val_injective⟩
  have hsum : (Finset.univ.filter fun i : Fin 21 ↦ fin21EquivK7Edge i ∈ σ).sum (fun i ↦ 2 ^ i.1) =
      S.sum (fun i ↦ 2 ^ i) := by simp [S]
  rw [hsum]
  exact sum_pow_two_lt S 21 fun i hi ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2

/-- Left-inverse property `maskToFinset (faceMask σ) = σ`. -/
theorem maskToFinset_faceMask (σ : Finset K7Edge) : maskToFinset (faceMask σ) = σ := by
  ext e
  obtain ⟨k, rfl⟩ := fin21EquivK7Edge.surjective e
  simp [maskToFinset, testBit_faceMask]

/-- Cardinality of `maskToFinset m` equals the number of set bits of `m` below `21`. -/
theorem card_maskToFinset (m : ℕ) :
    (maskToFinset m).card = (Finset.univ.filter fun k : Fin 21 ↦ m.testBit k.1).card := by
  simp [maskToFinset]

/-- Injectivity of `faceMask`. -/
theorem faceMask_injective : Function.Injective faceMask :=
  Function.LeftInverse.injective maskToFinset_faceMask

/-- Right-inverse property `faceMask (maskToFinset m) = m` for `m < 2 ^ 21`. -/
theorem faceMask_maskToFinset {m : ℕ} (hm : m < 2 ^ 21) :
    faceMask (maskToFinset m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 21
  · let k : Fin 21 := ⟨i, hi⟩
    change (faceMask (maskToFinset m)).testBit k.1 = m.testBit k.1
    rw [testBit_faceMask]
    simp [maskToFinset]
  · have hge : 21 ≤ i := not_lt.mp hi
    have hlt1 : faceMask (maskToFinset m) < 2 ^ i :=
      lt_of_lt_of_le (faceMask_lt _) (Nat.pow_le_pow_right (by omega) hge)
    have hlt2 : m < 2 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Bitmask effect of inserting an absent edge `fin21EquivK7Edge k` into `σ`. -/
theorem faceMask_insert {σ : Finset K7Edge} {k : Fin 21} (hk : fin21EquivK7Edge k ∉ σ) :
    faceMask (insert (fin21EquivK7Edge k) σ) = faceMask σ + 2 ^ k.1 := by
  unfold faceMask
  have hf : Finset.univ.filter
      (fun i : Fin 21 ↦ fin21EquivK7Edge i ∈ insert (fin21EquivK7Edge k) σ) =
      insert k (Finset.univ.filter fun i : Fin 21 ↦ fin21EquivK7Edge i ∈ σ) := by
    ext i; simp [fin21EquivK7Edge.injective.eq_iff]
  rw [hf, Finset.sum_insert (by simp [hk]), add_comm]

/-- Bitmask effect of erasing a present edge `fin21EquivK7Edge k` from `σ`. -/
theorem faceMask_erase {σ : Finset K7Edge} {k : Fin 21} (hk : fin21EquivK7Edge k ∈ σ) :
    faceMask (σ.erase (fin21EquivK7Edge k)) + 2 ^ k.1 = faceMask σ := by
  have h1 := faceMask_insert (σ := σ.erase (fin21EquivK7Edge k)) (k := k) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hk] at h1
  exact h1.symm

/-- Bitmask of a singleton edge `{fin21EquivK7Edge k}`. -/
theorem faceMask_singleton (k : Fin 21) : faceMask {fin21EquivK7Edge k} = 2 ^ k.1 := by
  have := faceMask_insert (σ := ∅) (k := k) (Finset.notMem_empty _)
  simpa [faceMask] using this

private theorem nat_xor_add_two_mul_and (a b : ℕ) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit ba a ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b _ =>
      rw [Nat.xor_bit, Nat.land_bit]
      have := ih b
      cases ba <;> cases bb <;> simp [Nat.bit_val] <;> omega

/-- Toggling an unset bit via XOR equals adding `2 ^ n`. -/
theorem xor_two_pow_eq_add {m n : ℕ} (h : m.testBit n = false) :
    m ^^^ (1 <<< n) = m + 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]
  have hand : m &&& 2 ^ n = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : n = i
    · subst hi; simp [h]
    · simp [hi]
  have hsum := nat_xor_add_two_mul_and m (2 ^ n)
  rw [hand] at hsum
  omega

/-- Toggling a set bit via XOR satisfies `(m ^^^ (1 <<< n)) + 2 ^ n = m`. -/
theorem xor_two_pow_add_eq {m n : ℕ} (h : m.testBit n = true) :
    (m ^^^ (1 <<< n)) + 2 ^ n = m := by
  have hfalse : (m ^^^ (1 <<< n)).testBit n = false := by
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [h]
  have h1 := xor_two_pow_eq_add hfalse
  rw [← h1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ### 2. Cardinality bound `1 ≤ |σ| ≤ 3` and exact 231-face enumeration -/

/-- Every face `σ` of `M(K_7)` has between `1` and `3` mutually vertex-disjoint edges. -/
theorem card_le_three_of_mem_k7Matching {σ : Finset K7Edge} (hσ : σ ∈ K7MatchingComplex) :
    1 ≤ σ.card ∧ σ.card ≤ 3 := by
  rw [SimpleGraph.mem_indepComplex_iff] at hσ
  obtain ⟨hne, hind⟩ := hσ
  refine ⟨Finset.one_le_card.mpr hne, ?_⟩
  let vs : K7Edge → Finset (Fin 7) := fun e ↦ {(k7EdgePairEquiv e).1.1, (k7EdgePairEquiv e).1.2}
  have hcard_vs : ∀ e ∈ σ, (vs e).card = 2 := fun e _ ↦
    Finset.card_pair (ne_of_lt (k7EdgePairEquiv e).2)
  have hdisj : (σ : Set K7Edge).PairwiseDisjoint vs := by
    intro e₁ he₁ e₂ he₂ hne_e
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have hadj : K7Graph.lineGraph.Adj e₁ e₂ := by
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨hne_e, v, ?_, ?_⟩
      · have h1 : e₁.1 = s((k7EdgePairEquiv e₁).1.1, (k7EdgePairEquiv e₁).1.2) := by
          have hs := congrArg Subtype.val (k7EdgePairEquiv.symm_apply_apply e₁).symm
          simpa [k7EdgePairEquiv] using hs
        rw [h1, Sym2.mem_iff]; simpa [vs] using hv₁
      · have h2 : e₂.1 = s((k7EdgePairEquiv e₂).1.1, (k7EdgePairEquiv e₂).1.2) := by
          have hs := congrArg Subtype.val (k7EdgePairEquiv.symm_apply_apply e₂).symm
          simpa [k7EdgePairEquiv] using hs
        rw [h2, Sym2.mem_iff]; simpa [vs] using hv₂
    exact hind he₁ he₂ hne_e hadj
  have hbi : (σ.biUnion vs).card = ∑ e ∈ σ, (vs e).card := Finset.card_biUnion hdisj
  have hsum : ∑ e ∈ σ, (vs e).card = 2 * σ.card := by
    rw [Finset.sum_congr rfl hcard_vs, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (σ.biUnion vs).card ≤ 7 := by
    simpa using Finset.card_le_univ (σ.biUnion vs)
  omega

/-- Bitmasks of all 21 `0`-faces of `M(K_7)`. -/
@[expose] def faces0Masks : List ℕ :=
  (List.finRange 21).map fun a ↦ 2 ^ a.1

/-- Bitmasks of all 105 `1`-faces of `M(K_7)`. -/
@[expose] def faces1Masks : List ℕ :=
  (List.finRange 21).flatMap fun a ↦
    ((List.finRange 21).filter fun b ↦ a < b && eDisj a b).map fun b ↦ 2 ^ a.1 + 2 ^ b.1

/-- Bitmasks of all 105 `2`-faces of `M(K_7)`. -/
@[expose] def faces2Masks : List ℕ :=
  (List.finRange 21).flatMap fun a ↦
    ((List.finRange 21).filter fun b ↦ a < b && eDisj a b).flatMap fun b ↦
      ((List.finRange 21).filter fun c ↦ b < c && eDisj a c && eDisj b c).map
        fun c ↦ 2 ^ a.1 + 2 ^ b.1 + 2 ^ c.1

/-- Explicit list of all 231 bitmasks of faces of `M(K_7)`
(21 `0`-faces, 105 `1`-faces, 105 `2`-faces). -/
@[expose] def allFaces231 : List ℕ :=
  faces0Masks ++ faces1Masks ++ faces2Masks

private theorem allFaces231_length : allFaces231.length = 231 := by decide +kernel

private theorem allFaces231_nodup : allFaces231.Nodup := by decide +kernel

/-- Every bitmask in `allFaces231` is strictly less than `2 ^ 21`. -/
theorem allFaces231_lt : ∀ m ∈ allFaces231, m < 2 ^ 21 := by decide +kernel

/-- Symmetry of the edge vertex-disjointness predicate `eDisj`. -/
theorem eDisj_symm {a b : Fin 21} (h : eDisj a b = true) : eDisj b a = true := by
  revert a b h; decide

/-- Exact characterization of faces of `M(K_7)` via the 231 explicit bitmasks. -/
theorem mem_k7Matching_iff {σ : Finset K7Edge} :
    σ ∈ K7MatchingComplex ↔ faceMask σ ∈ allFaces231 := by
  constructor
  · intro hσ
    obtain ⟨h1, h3⟩ := card_le_three_of_mem_k7Matching hσ
    have hind := (SimpleGraph.mem_indepComplex_iff.mp hσ).2
    have hdisj : ∀ a b : Fin 21, fin21EquivK7Edge a ∈ σ → fin21EquivK7Edge b ∈ σ →
        a ≠ b → eDisj a b = true := fun a b ha hb hne ↦ by
      have hna := hind ha hb (fin21EquivK7Edge.injective.ne hne)
      exact ((lineGraph_not_adj_iff a b).mp hna).resolve_left hne
    have hcases : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
    rcases hcases with hc | hc | hc
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨a, rfl⟩ := fin21EquivK7Edge.surjective e
      rw [faceMask_singleton]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
    · obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨a, rfl⟩ := fin21EquivK7Edge.surjective e₁
      obtain ⟨b, rfl⟩ := fin21EquivK7Edge.surjective e₂
      have hab : a ≠ b := fun h ↦ hne (congrArg fin21EquivK7Edge h)
      clear h1 h3 hc
      wlog hlt : a < b generalizing a b
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
        rw [Finset.pair_comm] at hσ hind hdisj ⊢
        exact this b a (fin21EquivK7Edge.injective.ne hab.symm) hσ hind hdisj hab.symm hba
      have hd : eDisj a b = true := hdisj a b (by simp) (by simp) hab
      have hm : faceMask {fin21EquivK7Edge a, fin21EquivK7Edge b} = 2 ^ a.1 + 2 ^ b.1 := by
        rw [faceMask_insert (by simp [hne]), faceMask_singleton, add_comm]
      rw [hm]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [faces1Masks, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨a, b, ⟨hlt, hd⟩, rfl⟩
    · obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hc
      obtain ⟨a, rfl⟩ := fin21EquivK7Edge.surjective e₁
      obtain ⟨b, rfl⟩ := fin21EquivK7Edge.surjective e₂
      obtain ⟨c, rfl⟩ := fin21EquivK7Edge.surjective e₃
      let s : Finset (Fin 21) := {a, b, c}
      have hs_card : s.card = 3 := by
        have ha : a ≠ b := fun h ↦ h12 (congrArg _ h)
        have hb : a ≠ c := fun h ↦ h13 (congrArg _ h)
        have hc' : b ≠ c := fun h ↦ h23 (congrArg _ h)
        simp [s, ha, hb, hc']
      let f := s.orderEmbOfFin hs_card
      let x := f 0; let y := f 1; let z := f 2
      have hxy : x < y := f.strictMono (by decide)
      have hyz : y < z := f.strictMono (by decide)
      have hxz : x < z := lt_trans hxy hyz
      have hs_eq : s = {x, y, z} := by
        rw [← Finset.image_orderEmbOfFin_univ s hs_card]
        ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [x, y, z, f]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      have hσ_eq : ({fin21EquivK7Edge a, fin21EquivK7Edge b, fin21EquivK7Edge c} :
          Finset K7Edge) = {fin21EquivK7Edge x, fin21EquivK7Edge y, fin21EquivK7Edge z} := by
        have hmap : ({fin21EquivK7Edge a, fin21EquivK7Edge b, fin21EquivK7Edge c} :
            Finset K7Edge) = s.image fin21EquivK7Edge := by simp [s]
        rw [hmap, hs_eq]; simp
      have hxσ : fin21EquivK7Edge x ∈ ({fin21EquivK7Edge a, fin21EquivK7Edge b,
          fin21EquivK7Edge c} : Finset K7Edge) := by rw [hσ_eq]; simp
      have hyσ : fin21EquivK7Edge y ∈ ({fin21EquivK7Edge a, fin21EquivK7Edge b,
          fin21EquivK7Edge c} : Finset K7Edge) := by rw [hσ_eq]; simp
      have hzσ : fin21EquivK7Edge z ∈ ({fin21EquivK7Edge a, fin21EquivK7Edge b,
          fin21EquivK7Edge c} : Finset K7Edge) := by rw [hσ_eq]; simp
      have hdx : eDisj x y = true := hdisj x y hxσ hyσ (ne_of_lt hxy)
      have hdy : eDisj x z = true := hdisj x z hxσ hzσ (ne_of_lt hxz)
      have hdz : eDisj y z = true := hdisj y z hyσ hzσ (ne_of_lt hyz)
      have hm : faceMask ({fin21EquivK7Edge a, fin21EquivK7Edge b, fin21EquivK7Edge c} :
          Finset K7Edge) = 2 ^ x.1 + 2 ^ y.1 + 2 ^ z.1 := by
        rw [hσ_eq,
          faceMask_insert (by simp [fin21EquivK7Edge.injective.eq_iff, ne_of_lt hxy, ne_of_lt hxz]),
          faceMask_insert (by simp [fin21EquivK7Edge.injective.eq_iff, ne_of_lt hyz]),
          faceMask_singleton]
        omega
      rw [hm]
      refine List.mem_append_right _ ?_
      simp only [faces2Masks, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨x, y, ⟨hxy, hdx⟩, z, ⟨⟨hyz, hdy⟩, hdz⟩, rfl⟩
  · intro hm
    have hmk : ∀ (S : Finset (Fin 21)), S.Nonempty →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → eDisj a b = true) →
        faceMask σ = S.sum (fun k ↦ 2 ^ k.1) → σ ∈ K7MatchingComplex := by
      intro S hSne hSdisj hEq
      have hσeq : σ = S.image fin21EquivK7Edge := by
        apply faceMask_injective
        rw [hEq]
        unfold faceMask
        congr 1
        ext k; simp [fin21EquivK7Edge.injective.eq_iff]
      rw [hσeq, SimpleGraph.mem_indepComplex_iff]
      refine ⟨hSne.image _, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at he₁ he₂
      obtain ⟨a, ha, rfl⟩ := he₁
      obtain ⟨b, hb, rfl⟩ := he₂
      have hab : a ≠ b := fun h ↦ hne (congrArg _ h)
      exact (lineGraph_not_adj_iff a b).mpr (.inr (hSdisj a ha b hb hab))
    rcases List.mem_append.mp hm with hm01 | hm2
    · rcases List.mem_append.mp hm01 with hm0 | hm1
      · simp only [faces0Masks, List.mem_map, List.mem_finRange, true_and] at hm0
        obtain ⟨a, ha⟩ := hm0
        exact hmk {a} (Finset.singleton_nonempty a) (by simp) (by simpa using ha.symm)
      · simp only [faces1Masks, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hm1
        obtain ⟨a, b, ⟨hlt, hd⟩, hEq⟩ := hm1
        refine hmk {a, b} (by simp) (fun x hx y hy hxy ↦ ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hd
          · exact eDisj_symm hd
          · exact absurd rfl hxy
        · rw [Finset.sum_pair (ne_of_lt hlt)]; exact hEq.symm
    · simp only [faces2Masks, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hm2
      obtain ⟨a, b, ⟨hab, hdab⟩, c, ⟨⟨hbc, hdac⟩, hdbc⟩, hEq⟩ := hm2
      have hac : a < c := lt_trans hab hbc
      refine hmk {a, b, c} (by simp) (fun x hx y hy hxy ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hdab
        · exact hdac
        · exact eDisj_symm hdab
        · exact absurd rfl hxy
        · exact hdbc
        · exact eDisj_symm hdac
        · exact eDisj_symm hdbc
        · exact absurd rfl hxy
      · rw [Finset.sum_insert (by simp [ne_of_lt hab, ne_of_lt hac]),
          Finset.sum_pair (ne_of_lt hbc), ← hEq]; omega

/-- Index in `Fin 231` of a face `γ` of `M(K_7)`. -/
def faceToFin231 (γ : Face K7MatchingComplex) : Fin 231 :=
  let idx := allFaces231.idxOf (faceMask γ.1)
  ⟨idx, by
    have hmem : faceMask γ.1 ∈ allFaces231 := mem_k7Matching_iff.mp γ.2
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hlen := allFaces231_length
    omega⟩

/-- Injectivity of `faceToFin231`. -/
theorem faceToFin231_injective : Function.Injective faceToFin231 := by
  intro γ₁ γ₂ h
  have hidx : allFaces231.idxOf (faceMask γ₁.1) = allFaces231.idxOf (faceMask γ₂.1) :=
    congrArg Fin.val h
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_k7Matching_iff.mp γ₁.2))
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_k7Matching_iff.mp γ₂.2))
  have hm : faceMask γ₁.1 = faceMask γ₂.1 := by
    rw [← h1, ← h2]; congr 1
  exact Subtype.ext (faceMask_injective hm)

/-- Every realization-cell space of `M(K_7)` has cardinality at most `231`. -/
theorem natCard_realizationCell_k7Matching_le (q : ℕ) :
    Nat.card (K7MatchingComplex.RealizationCell q) ≤ 231 := by
  have hinj : Function.Injective (fun c : K7MatchingComplex.RealizationCell q ↦
      faceToFin231 c.1) := fun c₁ c₂ h ↦ Subtype.ext (faceToFin231_injective h)
  simpa using Nat.card_le_card_of_injective _ hinj

end Papers.arxiv_2502_06520
