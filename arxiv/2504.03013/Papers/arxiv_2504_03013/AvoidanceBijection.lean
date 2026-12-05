module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2504_03013.WordDefs
import Mathlib.Data.Fintype.Powerset

/-!
# Bijection for $(2^m - 1)$-Color Compositions (Proposition 3.2)

This module formalizes Proposition 3.2 of
`main.tex` (`arXiv:2504.03013`):
- the canonical structure `TwoPowSubOneColorComp` of $(2^m - 1)$-color compositions built on
  `Composition`, together with its cardinality formula verifying $2^i - 1$ colors per part of
  size $i$;
- the explicit four-operation dot-and-bar bijection between $(2^m - 1)$-color compositions of
  $n + 1$ and $4$-ary words of length $n$ avoiding the strings 2-4 and 3-4 (`Avoids24And34`);
- the explicit maximal $1^d 3 \mapsto 3 4^d$ (0-indexed $0^d 2 \mapsto 2 3^d$) substitution
  bijection between `Avoids24And34` and $4$-ary words avoiding 1-3 and 2-4 (`Avoids13And24`);
- their composition giving Proposition 3.2.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

/-! ## $(2^m - 1)$-color compositions -/

/-- A $(2^m - 1)$-color composition of $n$: a composition `comp` of $n$ in which each part of
size $i$ carries a nonempty subset of `Fin i` (corresponding to the $2^i - 1$ colors). -/
structure TwoPowSubOneColorComp (n : ℕ) where
  /-- The underlying composition of $n$. -/
  comp : Composition n
  /-- For each part $j$, the nonempty subset of circled dots among its `comp.blocksFun j` dots. -/
  colors : ∀ j : Fin comp.length, { S : Finset (Fin (comp.blocksFun j)) // S.Nonempty }

/-- Equivalence between `TwoPowSubOneColorComp n` and the sigma type of compositions with
nonempty color subsets on every part. -/
def twoPowSubOneColorCompEquivSigma (n : ℕ) :
    TwoPowSubOneColorComp n ≃
      Σ c : Composition n,
        ∀ j : Fin c.length, { S : Finset (Fin (c.blocksFun j)) // S.Nonempty } where
  toFun x := ⟨x.comp, x.colors⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (TwoPowSubOneColorComp n) :=
  Fintype.ofEquiv _ (twoPowSubOneColorCompEquivSigma n).symm

/-- Every part of size $i$ admits $2^i - 1$ nonempty color subsets of `Fin i`. -/
theorem card_nonempty_finset_fin (i : ℕ) :
    Fintype.card { S : Finset (Fin i) // S.Nonempty } = 2 ^ i - 1 := by
  have heq : { S : Finset (Fin i) // S.Nonempty } ≃ { S : Finset (Fin i) // ¬ S = ∅ } :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.nonempty_iff_ne_empty
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin]
  have h1 : Fintype.card { S : Finset (Fin i) // S = ∅ } = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨∅, rfl⟩, fun ⟨S, hS⟩ ↦ Subtype.ext hS⟩
  rw [h1]

/-- The number of $(2^m - 1)$-color compositions of $n$ is
$\sum_{c} \prod_j (2^{c_j} - 1)$ over all compositions $c$ of $n$. -/
theorem card_twoPowSubOneColorComp (n : ℕ) :
    Fintype.card (TwoPowSubOneColorComp n) =
      ∑ c : Composition n, ∏ j : Fin c.length, (2 ^ c.blocksFun j - 1) := by
  rw [Fintype.card_congr (twoPowSubOneColorCompEquivSigma n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ card_nonempty_finset_fin (c.blocksFun j)

/-! ## Avoidance classes on $4$-ary words -/

/-- A $4$-ary word avoids 1-3 and 2-4 (0-indexed `0-2` and `1-3`) iff `ascDiffCount 2 w = 0`. -/
def Avoids13And24 {n : ℕ} (w : Word 4 n) : Prop :=
  ascDiffCount 2 w = 0

theorem avoids13And24_def {n : ℕ} (w : Word 4 n) :
    Avoids13And24 w = (ascDiffCount 2 w = 0) :=
  (rfl)

instance {n : ℕ} : DecidablePred (@Avoids13And24 n) :=
  fun w ↦ decidable_of_iff (ascDiffCount 2 w = 0) (by rw [avoids13And24_def])

theorem avoids13And24_iff {n : ℕ} (w : Word 4 n) :
    Avoids13And24 w ↔
      ∀ i : Fin (n - 1),
        ¬ ((w ⟨i.1, by omega⟩ = 0 ∧ w ⟨i.1 + 1, by omega⟩ = 2) ∨
          (w ⟨i.1, by omega⟩ = 1 ∧ w ⟨i.1 + 1, by omega⟩ = 3)) := by
  rw [avoids13And24_def, ascDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hbad
    have hi := h (Finset.mem_univ i)
    rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
  · intro h i _ heq
    apply h i
    have hlt1 : (w ⟨i.1, by omega⟩ : ℕ) < 4 := (w _).isLt
    have hlt2 : (w ⟨i.1 + 1, by omega⟩ : ℕ) < 4 := (w _).isLt
    have hval : (w ⟨i.1, by omega⟩ : ℕ) = 0 ∨ (w ⟨i.1, by omega⟩ : ℕ) = 1 := by omega
    rcases hval with h0 | h1
    · exact Or.inl ⟨Fin.ext h0, Fin.ext (by omega)⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext (by omega)⟩

/-- A $4$-ary word avoids 2-4 and 3-4 (0-indexed `1-3` and `2-3`). -/
def Avoids24And34 {n : ℕ} (w : Word 4 n) : Prop :=
  ∀ i : Fin (n - 1),
    ¬ ((w ⟨i.1, by omega⟩ = 1 ∨ w ⟨i.1, by omega⟩ = 2) ∧ w ⟨i.1 + 1, by omega⟩ = 3)

theorem avoids24And34_def {n : ℕ} (w : Word 4 n) :
    Avoids24And34 w =
      (∀ i : Fin (n - 1),
        ¬ ((w ⟨i.1, by omega⟩ = 1 ∨ w ⟨i.1, by omega⟩ = 2) ∧ w ⟨i.1 + 1, by omega⟩ = 3)) :=
  (rfl)

instance {n : ℕ} : DecidablePred (@Avoids24And34 n) :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin (n - 1),
      ¬ ((w ⟨i.1, by omega⟩ = 1 ∨ w ⟨i.1, by omega⟩ = 2) ∧ w ⟨i.1 + 1, by omega⟩ = 3))
    (by rw [avoids24And34_def])

/-! ## List-level avoidance helpers -/

private def avoids24And34List : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬ ((a = 1 ∨ a = 2) ∧ b = 3) ∧ avoids24And34List (b :: t)

private def avoids13And24List : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬ ((a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3)) ∧ avoids13And24List (b :: t)

private theorem avoids24And34List_iff_forall (l : List (Fin 4)) :
    avoids24And34List l ↔
      ∀ i : Fin (l.length - 1),
        ¬ ((l[i.1]'(by omega) = 1 ∨ l[i.1]'(by omega) = 2) ∧ l[i.1 + 1]'(by omega) = 3) := by
  induction l with
  | nil => simp [avoids24And34List]
  | cons a t ih =>
    cases t with
    | nil => simp [avoids24And34List]
    | cons b r =>
      simp only [avoids24And34List, ih, List.length_cons]
      constructor
      · rintro ⟨hab, hr⟩ ⟨idx, hidx⟩
        cases idx with
        | zero => exact hab
        | succ m => exact hr ⟨m, by omega⟩
      · intro h
        refine ⟨h ⟨0, by omega⟩, fun ⟨m, hm⟩ ↦ h ⟨m + 1, by omega⟩⟩

private theorem avoids13And24List_iff_forall (l : List (Fin 4)) :
    avoids13And24List l ↔
      ∀ i : Fin (l.length - 1),
        ¬ ((l[i.1]'(by omega) = 0 ∧ l[i.1 + 1]'(by omega) = 2) ∨
          (l[i.1]'(by omega) = 1 ∧ l[i.1 + 1]'(by omega) = 3)) := by
  induction l with
  | nil => simp [avoids13And24List]
  | cons a t ih =>
    cases t with
    | nil => simp [avoids13And24List]
    | cons b r =>
      simp only [avoids13And24List, ih, List.length_cons]
      constructor
      · rintro ⟨hab, hr⟩ ⟨idx, hidx⟩
        cases idx with
        | zero => exact hab
        | succ m => exact hr ⟨m, by omega⟩
      · intro h
        refine ⟨h ⟨0, by omega⟩, fun ⟨m, hm⟩ ↦ h ⟨m + 1, by omega⟩⟩

private theorem avoids24And34_iff_list {n : ℕ} (w : Word 4 n) :
    Avoids24And34 w ↔ avoids24And34List (List.ofFn w) := by
  rw [avoids24And34List_iff_forall, avoids24And34_def]
  constructor
  · intro h ⟨i, hi⟩
    rw [List.length_ofFn] at hi
    simpa [List.getElem_ofFn] using h ⟨i, hi⟩
  · intro h ⟨i, hi⟩
    have hi' : i < (List.ofFn w).length - 1 := by rw [List.length_ofFn]; exact hi
    simpa [List.getElem_ofFn] using h ⟨i, hi'⟩

private theorem avoids13And24_iff_list {n : ℕ} (w : Word 4 n) :
    Avoids13And24 w ↔ avoids13And24List (List.ofFn w) := by
  rw [avoids13And24List_iff_forall, avoids13And24_iff]
  constructor
  · intro h ⟨i, hi⟩
    rw [List.length_ofFn] at hi
    simpa [List.getElem_ofFn] using h ⟨i, hi⟩
  · intro h ⟨i, hi⟩
    have hi' : i < (List.ofFn w).length - 1 := by rw [List.length_ofFn]; exact hi
    simpa [List.getElem_ofFn] using h ⟨i, hi'⟩

private def wordOfList {n : ℕ} (l : List (Fin 4)) (hl : l.length = n) : Word 4 n :=
  fun i ↦ l[i.1]'(hl ▸ i.isLt)

private theorem ofFn_wordOfList {n : ℕ} (l : List (Fin 4)) (hl : l.length = n) :
    List.ofFn (wordOfList l hl) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn, hl]
  · intro i hi1 hi2
    simp [wordOfList]

/-! ## First explicit bijection: four-operation dot-and-bar encoding -/

private structure DotBar (n : ℕ) where
  blocks : List (List Bool)
  has_true : ∀ b ∈ blocks, true ∈ b
  sum_len : (blocks.map List.length).sum = n

private theorem dotBar_ext {n : ℕ} {d₁ d₂ : DotBar n} (h : d₁.blocks = d₂.blocks) : d₁ = d₂ := by
  cases d₁; cases d₂; simp only [DotBar.mk.injEq]; exact h

private theorem twoPowSubOneColorComp_ext {n : ℕ} {x y : TwoPowSubOneColorComp n}
    (hc : x.comp = y.comp)
    (hcol : ∀ (j₁ : Fin x.comp.length) (j₂ : Fin y.comp.length), j₁.1 = j₂.1 →
      ∀ (k : ℕ) (hk₁ : k < x.comp.blocksFun j₁) (hk₂ : k < y.comp.blocksFun j₂),
        ⟨k, hk₁⟩ ∈ (x.colors j₁).1 ↔ ⟨k, hk₂⟩ ∈ (y.colors j₂).1) : x = y := by
  rcases x with ⟨c, colx⟩
  rcases y with ⟨c', coly⟩
  dsimp only at hc
  subst hc
  congr 1
  funext j
  apply Subtype.ext
  ext ⟨k, hk⟩
  exact hcol j j rfl k hk hk

private def twoPowSubOneColorCompToDotBar {n : ℕ} (x : TwoPowSubOneColorComp n) : DotBar n where
  blocks := List.ofFn fun j : Fin x.comp.length ↦
    List.ofFn fun t : Fin (x.comp.blocksFun j) ↦ decide (t ∈ (x.colors j).1)
  has_true b hb := by
    rw [List.mem_ofFn] at hb
    rcases hb with ⟨j, rfl⟩
    rw [List.mem_ofFn]
    rcases (x.colors j).2 with ⟨t, ht⟩
    exact ⟨t, by simp [ht]⟩
  sum_len := by
    have hmap :
        (List.ofFn fun j : Fin x.comp.length ↦
          List.ofFn fun t : Fin (x.comp.blocksFun j) ↦ decide (t ∈ (x.colors j).1)).map
            List.length = x.comp.blocks := by
      rw [List.map_ofFn]
      have : (List.length ∘ fun j : Fin x.comp.length ↦
          List.ofFn fun t : Fin (x.comp.blocksFun j) ↦ decide (t ∈ (x.colors j).1)) =
          x.comp.blocksFun := by
        funext j
        simp
      rw [this, Composition.ofFn_blocksFun]
    rw [hmap, x.comp.blocks_sum]

private def dotBarToTwoPowSubOneColorComp {n : ℕ} (d : DotBar n) : TwoPowSubOneColorComp n :=
  let c : Composition n := {
    blocks := d.blocks.map List.length
    blocks_pos := fun {i} hi ↦ by
      rw [List.mem_map] at hi
      rcases hi with ⟨b, hb, rfl⟩
      exact List.length_pos_of_mem (d.has_true b hb)
    blocks_sum := d.sum_len
  }
  { comp := c
    colors := fun j ↦
      have hj : j.1 < d.blocks.length := by
        have hlen : c.length = d.blocks.length := by simp [c, Composition.length]
        omega
      have hbf : c.blocksFun j = d.blocks[j.1].length := by
        simp [c, Composition.blocksFun]
      ⟨Finset.univ.filter fun t : Fin (c.blocksFun j) ↦
          d.blocks[j.1][t.1]'(Nat.lt_of_lt_of_eq t.isLt hbf) = true, by
        have hmem : true ∈ d.blocks[j.1] := d.has_true _ (List.getElem_mem hj)
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
        exact ⟨⟨k, Nat.lt_of_lt_of_eq hk hbf.symm⟩, by simp [hget]⟩⟩ }

private theorem mem_dotBarToTwoPowSubOneColorComp_colors {n : ℕ} (d : DotBar n)
    (j : Fin (dotBarToTwoPowSubOneColorComp d).comp.length)
    (t : Fin ((dotBarToTwoPowSubOneColorComp d).comp.blocksFun j))
    (hj : j.1 < d.blocks.length) (ht : t.1 < (d.blocks[j.1]'hj).length) :
    t ∈ ((dotBarToTwoPowSubOneColorComp d).colors j).1 ↔ (d.blocks[j.1]'hj)[t.1]'ht = true := by
  have hbf : (dotBarToTwoPowSubOneColorComp d).comp.blocksFun j = (d.blocks[j.1]'hj).length := by
    rw [show (dotBarToTwoPowSubOneColorComp d).comp.blocksFun j =
      (d.blocks.map List.length)[j.1]'(by simp [hj]) from rfl, List.getElem_map]
  change t ∈ Finset.univ.filter (fun s : Fin ((dotBarToTwoPowSubOneColorComp d).comp.blocksFun j) ↦
    (d.blocks[j.1]'hj)[s.1]'(Nat.lt_of_lt_of_eq s.isLt hbf) = true) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private def twoPowSubOneColorCompEquivDotBar (n : ℕ) :
    TwoPowSubOneColorComp n ≃ DotBar n where
  toFun := twoPowSubOneColorCompToDotBar
  invFun := dotBarToTwoPowSubOneColorComp
  left_inv x := by
    have hc : (dotBarToTwoPowSubOneColorComp (twoPowSubOneColorCompToDotBar x)).comp = x.comp := by
      ext1
      dsimp only [dotBarToTwoPowSubOneColorComp, twoPowSubOneColorCompToDotBar]
      rw [List.map_ofFn]
      have : (List.length ∘ fun j : Fin x.comp.length ↦
          List.ofFn fun t : Fin (x.comp.blocksFun j) ↦ decide (t ∈ (x.colors j).1)) =
          x.comp.blocksFun := by
        funext j; simp
      rw [this, Composition.ofFn_blocksFun]
    refine twoPowSubOneColorComp_ext hc fun j₁ j₂ hj k hk₁ hk₂ ↦ ?_
    rcases j₁ with ⟨j₁v, hj₁⟩
    rcases j₂ with ⟨j₂v, hj₂⟩
    dsimp only at hj
    subst hj
    have hjlt : j₁v < (twoPowSubOneColorCompToDotBar x).blocks.length := by
      simpa [twoPowSubOneColorCompToDotBar] using hj₂
    have hklt : k < ((twoPowSubOneColorCompToDotBar x).blocks[j₁v]'hjlt).length := by
      have hbf : ((twoPowSubOneColorCompToDotBar x).blocks[j₁v]'hjlt).length =
          x.comp.blocksFun ⟨j₁v, hj₂⟩ := by
        simp [twoPowSubOneColorCompToDotBar]
      exact Nat.lt_of_lt_of_eq hk₂ hbf.symm
    rw [mem_dotBarToTwoPowSubOneColorComp_colors (twoPowSubOneColorCompToDotBar x) ⟨j₁v, hj₁⟩
      ⟨k, hk₁⟩ hjlt hklt]
    simp only [twoPowSubOneColorCompToDotBar, List.getElem_ofFn, decide_eq_true_eq]
  right_inv d := by
    apply dotBar_ext
    apply List.ext_getElem
    · simp [twoPowSubOneColorCompToDotBar, dotBarToTwoPowSubOneColorComp, Composition.length]
    · intro i hi1 hi2
      have hi1' : i < (dotBarToTwoPowSubOneColorComp d).comp.length := by
        simpa [twoPowSubOneColorCompToDotBar] using hi1
      have hget : (twoPowSubOneColorCompToDotBar (dotBarToTwoPowSubOneColorComp d)).blocks[i]'hi1 =
          List.ofFn fun t : Fin ((dotBarToTwoPowSubOneColorComp d).comp.blocksFun ⟨i, hi1'⟩) ↦
            decide (t ∈ ((dotBarToTwoPowSubOneColorComp d).colors ⟨i, hi1'⟩).1) := by
        simp [twoPowSubOneColorCompToDotBar]
      rw [hget]
      apply List.ext_getElem
      · simp [dotBarToTwoPowSubOneColorComp, Composition.blocksFun]
      · intro k hk1 hk2
        rw [List.getElem_ofFn, ← Bool.coe_iff_coe, decide_eq_true_eq]
        exact mem_dotBarToTwoPowSubOneColorComp_colors d ⟨i, hi1'⟩ ⟨k, by simpa using hk1⟩ hi2 hk2

private def modifyLast (f : List Bool → List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [b] => [f b]
  | b :: b' :: bs => b :: modifyLast f (b' :: bs)

private theorem modifyLast_append_singleton (f : List Bool → List Bool)
    (pre : List (List Bool)) (b : List Bool) :
    modifyLast f (pre ++ [b]) = pre ++ [f b] := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, modifyLast] at ih ⊢
      rw [ih]

/-- One step of the paper's four-operation encoding on geometric dot-and-bar states:
`0` (1) adds a vertical bar and circled dot, `1` (2) appends a circled dot,
`2` (3) appends an uncircled dot, and `3` (4) inserts an uncircled dot before the terminal dot. -/
private def applyDotBarOp (s : List (List Bool)) (op : Fin 4) : List (List Bool) :=
  match op with
  | ⟨0, _⟩ => s ++ [[true]]
  | ⟨1, _⟩ => modifyLast (fun b ↦ b ++ [true]) s
  | ⟨2, _⟩ => modifyLast (fun b ↦ b ++ [false]) s
  | ⟨3, _⟩ => modifyLast (fun b ↦ b.dropLast ++ [false, b.getLastD true]) s

/-- Execute a sequence of operations from the single circled dot `[[true]]`. -/
private def decodeDotBar (l : List (Fin 4)) : List (List Bool) :=
  l.foldl applyDotBarOp [[true]]

private def encodeBlock : List Bool → List (Fin 4)
  | [] => []
  | false :: t => (3 : Fin 4) :: encodeBlock t
  | true :: t => t.map fun c ↦ if c then (1 : Fin 4) else (2 : Fin 4)

private def encodeDotBar : List (List Bool) → List (Fin 4)
  | [] => []
  | [b] => encodeBlock b
  | b :: b' :: bs => encodeBlock b ++ (0 : Fin 4) :: encodeDotBar (b' :: bs)

private theorem split_at_first_true (b : List Bool) (hb : true ∈ b) :
    ∃ k rest, b = List.replicate k false ++ true :: rest := by
  induction b with
  | nil => cases hb
  | cons x t ih =>
    cases x with
    | true => exact ⟨0, t, rfl⟩
    | false =>
      have ht : true ∈ t := by simpa using hb
      rcases ih ht with ⟨k, rest, rfl⟩
      exact ⟨k + 1, rest, by simp [List.replicate_succ]⟩

private theorem encodeBlock_replicate_false (k : ℕ) (rest : List Bool) :
    encodeBlock (List.replicate k false ++ true :: rest) =
      List.replicate k (3 : Fin 4) ++
        rest.map (fun c ↦ if c then (1 : Fin 4) else (2 : Fin 4)) := by
  induction k with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, encodeBlock, ih]

private theorem dropLast_append_singleton {α : Type*} (u : List α) (a : α) :
    (u ++ [a]).dropLast = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append] at ih ⊢
      exact congrArg (x :: ·) ih

private theorem getLastD_append_singleton {α : Type*} (u : List α) (a d : α) :
    (u ++ [a]).getLastD d = a := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa [List.getLastD_cons] using ih

private theorem foldl_applyDotBarOp_replicate_three (pre : List (List Bool)) (u : List Bool)
    (k : ℕ) :
    (List.replicate k (3 : Fin 4)).foldl applyDotBarOp (pre ++ [u ++ [true]]) =
      pre ++ [(u ++ List.replicate k false) ++ [true]] := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep :
        applyDotBarOp (pre ++ [u ++ [true]]) (3 : Fin 4) =
          pre ++ [(u ++ [false]) ++ [true]] := by
      simp only [applyDotBarOp, modifyLast_append_singleton, dropLast_append_singleton,
        getLastD_append_singleton, List.append_assoc, List.cons_append, List.nil_append]
    rw [hstep, ih (u ++ [false])]
    simp [List.replicate_succ, List.append_assoc]

private theorem foldl_applyDotBarOp_map_bool (pre : List (List Bool)) (u rest : List Bool) :
    (rest.map fun c ↦ if c then (1 : Fin 4) else (2 : Fin 4)).foldl applyDotBarOp (pre ++ [u]) =
      pre ++ [u ++ rest] := by
  induction rest generalizing u with
  | nil => simp
  | cons c cs ih =>
    cases c <;>
      simp [applyDotBarOp, modifyLast_append_singleton, ih, List.append_assoc]

private theorem foldl_applyDotBarOp_encodeBlock (pre : List (List Bool)) (b : List Bool)
    (hb : true ∈ b) :
    (encodeBlock b).foldl applyDotBarOp (pre ++ [[true]]) = pre ++ [b] := by
  rcases split_at_first_true b hb with ⟨k, rest, rfl⟩
  rw [encodeBlock_replicate_false, List.foldl_append]
  have h1 := foldl_applyDotBarOp_replicate_three pre [] k
  simp only [List.nil_append] at h1
  rw [h1, foldl_applyDotBarOp_map_bool]
  simp [List.append_assoc]

private theorem foldl_applyDotBarOp_encodeDotBar (pre : List (List Bool)) (bs : List (List Bool))
    (hne : bs ≠ []) (ht : ∀ b ∈ bs, true ∈ b) :
    (encodeDotBar bs).foldl applyDotBarOp (pre ++ [[true]]) = pre ++ bs := by
  induction bs generalizing pre with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    cases rest with
    | nil =>
      simpa [encodeDotBar] using foldl_applyDotBarOp_encodeBlock pre b (ht b (by simp))
    | cons b' bs' =>
      simp only [encodeDotBar, List.foldl_append, List.foldl_cons]
      rw [foldl_applyDotBarOp_encodeBlock pre b (ht b (by simp))]
      change (encodeDotBar (b' :: bs')).foldl applyDotBarOp ((pre ++ [b]) ++ [[true]]) = _
      rw [ih (pre ++ [b]) (by simp) (fun x hx ↦ ht x (by simp [hx]))]
      simp [List.append_assoc]

private theorem decodeDotBar_encodeDotBar (bs : List (List Bool)) (hne : bs ≠ [])
    (ht : ∀ b ∈ bs, true ∈ b) :
    decodeDotBar (encodeDotBar bs) = bs := by
  simpa [decodeDotBar] using foldl_applyDotBarOp_encodeDotBar [] bs hne ht

private theorem length_encodeBlock (b : List Bool) (hb : true ∈ b) :
    (encodeBlock b).length + 1 = b.length := by
  rcases split_at_first_true b hb with ⟨k, rest, rfl⟩
  rw [encodeBlock_replicate_false]
  simp
  omega

private theorem length_encodeDotBar (bs : List (List Bool)) (hne : bs ≠ [])
    (ht : ∀ b ∈ bs, true ∈ b) :
    (encodeDotBar bs).length + 1 = (bs.map List.length).sum := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    cases rest with
    | nil =>
      simpa [encodeDotBar] using length_encodeBlock b (ht b (by simp))
    | cons b' bs' =>
      have h1 := length_encodeBlock b (ht b (by simp))
      have h2 := ih (by simp) (fun x hx ↦ ht x (by simp [hx]))
      simp only [encodeDotBar, List.length_append, List.length_cons, List.map_cons,
        List.sum_cons] at h2 ⊢
      omega

private theorem avoids24And34List_append_zero_cons (l₁ l₂ : List (Fin 4))
    (h₁ : avoids24And34List l₁) (h₂ : avoids24And34List l₂) :
    avoids24And34List (l₁ ++ (0 : Fin 4) :: l₂) := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => trivial
    | cons y ys => exact ⟨by rintro ⟨h | h, _⟩ <;> simp at h, h₂⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨by simp, ?_⟩
      cases l₂ with
      | nil => trivial
      | cons y ys => exact ⟨by rintro ⟨h | h, _⟩ <;> simp at h, h₂⟩
    | cons y ys =>
      exact ⟨h₁.1, ih h₁.2⟩

private theorem avoids24And34List_map_one_two (rest : List Bool) :
    avoids24And34List (rest.map fun c ↦ if c then (1 : Fin 4) else (2 : Fin 4)) := by
  induction rest with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b r =>
      refine ⟨?_, ih⟩
      cases a <;> cases b <;> decide

private theorem avoids24And34List_encodeBlock (b : List Bool) (hb : true ∈ b) :
    avoids24And34List (encodeBlock b) := by
  rcases split_at_first_true b hb with ⟨k, rest, rfl⟩
  clear hb
  rw [encodeBlock_replicate_false]
  induction k with
  | zero => exact avoids24And34List_map_one_two rest
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    cases h : List.replicate m (3 : Fin 4) ++
        rest.map (fun c ↦ if c then (1 : Fin 4) else (2 : Fin 4)) with
    | nil => trivial
    | cons y ys =>
      rw [h] at ih
      exact ⟨by rintro ⟨h' | h', _⟩ <;> simp at h', ih⟩

private theorem avoids24And34List_encodeDotBar (bs : List (List Bool))
    (ht : ∀ b ∈ bs, true ∈ b) :
    avoids24And34List (encodeDotBar bs) := by
  induction bs with
  | nil => trivial
  | cons b rest ih =>
    cases rest with
    | nil => exact avoids24And34List_encodeBlock b (ht b (by simp))
    | cons b' bs' =>
      exact avoids24And34List_append_zero_cons _ _
        (avoids24And34List_encodeBlock b (ht b (by simp)))
        (ih (fun x hx ↦ ht x (by simp [hx])))

private theorem avoids24And34List_of_append_left {l₁ l₂ : List (Fin 4)}
    (h : avoids24And34List (l₁ ++ l₂)) : avoids24And34List l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b r => exact ⟨h.1, ih h.2⟩

private theorem avoids24And34List_of_append_right {l₁ l₂ : List (Fin 4)}
    (h : avoids24And34List (l₁ ++ l₂)) : avoids24And34List l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b r => exact h.2
    | cons b r => exact ih h.2

private theorem all_one_or_two_of_avoids24And34 (l : List (Fin 4))
    (h0 : (0 : Fin 4) ∉ l) (hav : avoids24And34List l)
    (hhead : ∀ a ∈ l.head?, a = 1 ∨ a = 2) :
    ∀ x ∈ l, x = 1 ∨ x = 2 := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a t ih =>
    have ha : a = 1 ∨ a = 2 := hhead a rfl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha
    · cases t with
      | nil => cases hxt
      | cons b r =>
        have hb0 : b ≠ 0 := fun h ↦ h0 (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
        have hb3 : b ≠ 3 := fun h ↦ hav.1 ⟨ha, h⟩
        have hb12 : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all
        exact ih (fun hm ↦ h0 (List.mem_cons_of_mem a hm)) hav.2
          (fun c hc ↦ by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
            exact hc ▸ hb12)
          x hxt

private theorem exists_encodeBlock_of_no_zero (l : List (Fin 4))
    (h0 : (0 : Fin 4) ∉ l) (hav : avoids24And34List l) :
    ∃ b : List Bool, true ∈ b ∧ encodeBlock b = l := by
  induction l with
  | nil => exact ⟨[true], by simp, rfl⟩
  | cons a t ih =>
    have ha0 : a ≠ 0 := fun heq ↦ h0 (heq ▸ List.mem_cons_self)
    have ht0 : (0 : Fin 4) ∉ t := fun hm ↦ h0 (List.mem_cons_of_mem a hm)
    have htav : avoids24And34List t := by
      cases t with
      | nil => trivial
      | cons b r => exact hav.2
    by_cases ha3 : a = 3
    · subst ha3
      rcases ih ht0 htav with ⟨b, hb, henc⟩
      exact ⟨false :: b, List.mem_cons_of_mem false hb, by simp [encodeBlock, henc]⟩
    · have ha12 : a = 1 ∨ a = 2 := by fin_cases a <;> simp_all
      have hall : ∀ x ∈ a :: t, x = 1 ∨ x = 2 :=
        all_one_or_two_of_avoids24And34 (a :: t) h0 hav (fun c hc ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          exact hc ▸ ha12)
      refine ⟨true :: (a :: t).map (fun x ↦ decide (x = 1)), List.mem_cons_self, ?_⟩
      simp only [encodeBlock, List.map_map]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, Function.comp_apply]
        rcases hall ((a :: t)[i]'hi2) (List.getElem_mem hi2) with h | h <;>
          simp [h]

private theorem exists_encodeDotBar_of_avoids24And34 (l : List (Fin 4))
    (hav : avoids24And34List l) :
    ∃ bs : List (List Bool), bs ≠ [] ∧ (∀ b ∈ bs, true ∈ b) ∧ encodeDotBar bs = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    by_cases h0 : (0 : Fin 4) ∈ l
    · have hsplit : ∃ l₁ l₂, l = l₁ ++ (0 : Fin 4) :: l₂ ∧ (0 : Fin 4) ∉ l₁ := by
        clear ih hn hav
        induction l with
        | nil => cases h0
        | cons x xs ihx =>
          by_cases hx : x = 0
          · exact ⟨[], xs, by simp [hx], by simp⟩
          · have hmem : (0 : Fin 4) ∈ xs := by simpa [Ne.symm hx] using h0
            rcases ihx hmem with ⟨l₁, l₂, rfl, hl₁⟩
            exact ⟨x :: l₁, l₂, rfl, by simp [Ne.symm hx, hl₁]⟩
      rcases hsplit with ⟨l₁, l₂, rfl, hl₁⟩
      have hav₁ : avoids24And34List l₁ := avoids24And34List_of_append_left hav
      have hav₂ : avoids24And34List l₂ := by
        have h := avoids24And34List_of_append_right hav
        cases l₂ with
        | nil => trivial
        | cons y ys => exact h.2
      rcases exists_encodeBlock_of_no_zero l₁ hl₁ hav₁ with ⟨b₁, hb₁, henc₁⟩
      have hlen₂ : l₂.length < m := by
        rw [← hn, List.length_append, List.length_cons]
        omega
      rcases ih l₂.length hlen₂ l₂ hav₂ rfl with ⟨bs₂, hne₂, ht₂, henc₂⟩
      cases bs₂ with
      | nil => exact absurd rfl hne₂
      | cons b₂ rest =>
        refine ⟨b₁ :: b₂ :: rest, by simp, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hb₁
          · exact ht₂ b hb'
        · simp [encodeDotBar, henc₁, henc₂]
    · rcases exists_encodeBlock_of_no_zero l h0 hav with ⟨b, hb, henc⟩
      exact ⟨[b], by simp, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hb, by simp [encodeDotBar, henc]⟩

private def dotBarEquivAvoids24And34 (n : ℕ) :
    DotBar (n + 1) ≃ { w : Word 4 n // Avoids24And34 w } where
  toFun d :=
    have hne : d.blocks ≠ [] := by
      intro h
      have hs := d.sum_len
      simp [h] at hs
    have hlen : (encodeDotBar d.blocks).length = n := by
      have h1 := length_encodeDotBar d.blocks hne d.has_true
      have h2 := d.sum_len
      omega
    ⟨wordOfList (encodeDotBar d.blocks) hlen, by
      rw [avoids24And34_iff_list, ofFn_wordOfList]
      exact avoids24And34List_encodeDotBar d.blocks d.has_true⟩
  invFun w :=
    have hav : avoids24And34List (List.ofFn w.1) := (avoids24And34_iff_list w.1).mp w.2
    have hex := exists_encodeDotBar_of_avoids24And34 (List.ofFn w.1) hav
    ⟨decodeDotBar (List.ofFn w.1), by
      rcases hex with ⟨bs, hne, ht, henc⟩
      rw [← henc, decodeDotBar_encodeDotBar bs hne ht]
      exact ht, by
      rcases hex with ⟨bs, hne, ht, henc⟩
      rw [← henc, decodeDotBar_encodeDotBar bs hne ht, ← length_encodeDotBar bs hne ht, henc,
        List.length_ofFn]⟩
  left_inv d := by
    apply dotBar_ext
    have hne : d.blocks ≠ [] := by
      intro h
      have hs := d.sum_len
      simp [h] at hs
    simp only [ofFn_wordOfList]
    exact decodeDotBar_encodeDotBar d.blocks hne d.has_true
  right_inv w := by
    apply Subtype.ext
    have hav : avoids24And34List (List.ofFn w.1) := (avoids24And34_iff_list w.1).mp w.2
    rcases exists_encodeDotBar_of_avoids24And34 (List.ofFn w.1) hav with ⟨bs, hne, ht, henc⟩
    have hdec : decodeDotBar (List.ofFn w.1) = bs := by
      rw [← henc, decodeDotBar_encodeDotBar bs hne ht]
    funext i
    simp [wordOfList, hdec, henc]

/-- First explicit bijection of Proposition 3.2: $(2^m - 1)$-color compositions of $n + 1$
biject onto $4$-ary words of length $n$ avoiding 2-4 and 3-4 via the four-operation
dot-and-bar encoding. -/
def twoPowSubOneColorCompEquivAvoids24And34 (n : ℕ) :
    TwoPowSubOneColorComp (n + 1) ≃ { w : Word 4 n // Avoids24And34 w } :=
  (twoPowSubOneColorCompEquivDotBar (n + 1)).trans (dotBarEquivAvoids24And34 n)

/-! ## Second explicit bijection: maximal $1^d 3 \mapsto 3 4^d$ substitution -/

/-- Forward substitution $\pi \mapsto \pi'$ replacing maximal runs $0^d 2$ (1-indexed $1^d 3$)
by $2 3^d$ (1-indexed $3 4^d$), tracking the count `d` of pending leading `0`s. -/
private def phiAux (d : ℕ) : List (Fin 4) → List (Fin 4)
  | [] => List.replicate d 0
  | x :: t =>
    if x = 0 then phiAux (d + 1) t
    else if x = 2 then (2 : Fin 4) :: List.replicate d 3 ++ phiAux 0 t
    else List.replicate d 0 ++ x :: phiAux 0 t

/-- Inverse substitution replacing maximal runs $2 3^d$ (1-indexed $3 4^d$) by $0^d 2$
(1-indexed $1^d 3$). State `none` is outside a $2 3^d$ run; `some d` tracks $d$ trailing `3`s
after a `2`. -/
private def psiAux : Option ℕ → List (Fin 4) → List (Fin 4)
  | none, [] => []
  | none, x :: t =>
    if x = 2 then psiAux (some 0) t else x :: psiAux none t
  | some d, [] => List.replicate d 0 ++ [2]
  | some d, x :: t =>
    if x = 3 then psiAux (some (d + 1)) t
    else if x = 2 then List.replicate d 0 ++ (2 : Fin 4) :: psiAux (some 0) t
    else List.replicate d 0 ++ (2 : Fin 4) :: x :: psiAux none t

private theorem length_phiAux (d : ℕ) (l : List (Fin 4)) :
    (phiAux d l).length = d + l.length := by
  induction l generalizing d with
  | nil => simp [phiAux]
  | cons x t ih =>
    simp only [phiAux]
    split_ifs
    · rw [ih (d + 1)]; simp; omega
    · simp [ih 0]; omega
    · simp [ih 0]

private theorem length_psiAux (s : Option ℕ) (l : List (Fin 4)) :
    (psiAux s l).length = (match s with | none => 0 | some d => d + 1) + l.length := by
  induction l generalizing s with
  | nil =>
    cases s with
    | none => simp [psiAux]
    | some d => simp [psiAux]
  | cons x t ih =>
    cases s with
    | none =>
      simp only [psiAux]
      split_ifs
      · rw [ih (some 0)]; simp; omega
      · simp [ih none]
    | some d =>
      simp only [psiAux]
      split_ifs
      · rw [ih (some (d + 1))]; simp; omega
      · simp [ih (some 0)]; omega
      · simp [ih none]; omega

private theorem phiAux_replicate_zero (d k : ℕ) (l : List (Fin 4)) :
    phiAux d (List.replicate k (0 : Fin 4) ++ l) = phiAux (d + k) l := by
  induction k generalizing d with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [phiAux, ↓reduceIte, ih (d + 1)]
    congr 1; omega

private theorem psiAux_none_replicate_zero (k : ℕ) (l : List (Fin 4)) :
    psiAux none (List.replicate k (0 : Fin 4) ++ l) =
      List.replicate k (0 : Fin 4) ++ psiAux none l := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    simp [psiAux, ih]

private theorem psiAux_some_replicate_three (d k : ℕ) (l : List (Fin 4)) :
    psiAux (some d) (List.replicate k (3 : Fin 4) ++ l) = psiAux (some (d + k)) l := by
  induction k generalizing d with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [psiAux, ↓reduceIte, ih (d + 1)]
    congr 2; omega

private theorem psiAux_some_of_head_ne_three (d : ℕ) (l : List (Fin 4))
    (h3 : l.head? ≠ some 3) :
    psiAux (some d) l = List.replicate d 0 ++ (2 : Fin 4) :: psiAux none l := by
  cases l with
  | nil => simp [psiAux]
  | cons x t =>
    have hx3 : x ≠ 3 := fun h ↦ h3 (by simp [h])
    simp only [psiAux, hx3, ↓reduceIte]
    split_ifs <;> rfl

private theorem head_phiAux_ne_three (d : ℕ) (l : List (Fin 4))
    (h : d ≠ 0 ∨ l.head? ≠ some 3) :
    (phiAux d l).head? ≠ some 3 := by
  induction l generalizing d with
  | nil =>
    cases d with
    | zero => simp [phiAux]
    | succ m => simp [phiAux, List.replicate_succ]
  | cons x t ih =>
    simp only [phiAux]
    split_ifs with hx0 hx2
    · exact ih (d + 1) (Or.inl (Nat.succ_ne_zero d))
    · simp
    · cases d with
      | zero =>
        rcases h with h0 | h3
        · exact absurd rfl h0
        · simp only [List.replicate_zero, List.nil_append, List.head?_cons]
          simpa using h3
      | succ m =>
        simp [List.replicate_succ]

private theorem head_psiAux_none_ne_three (l : List (Fin 4)) (h3 : l.head? ≠ some 3) :
    (psiAux none l).head? ≠ some 3 := by
  cases l with
  | nil => simp [psiAux]
  | cons x t =>
    simp only [psiAux]
    split_ifs with hx2
    · suffices ∀ d u, (psiAux (some d) u).head? ≠ some 3 from this 0 t
      intro d u
      induction u generalizing d with
      | nil =>
        cases d <;> simp [psiAux, List.replicate_succ]
      | cons y ys ihy =>
        simp only [psiAux]
        split_ifs
        · exact ihy (d + 1)
        · cases d <;> simp [List.replicate_succ]
        · cases d <;> simp [List.replicate_succ]
    · simpa using h3

private theorem psiAux_phiAux (d : ℕ) (l : List (Fin 4)) (hav : avoids24And34List l) :
    psiAux none (phiAux d l) = List.replicate d 0 ++ l := by
  induction l generalizing d with
  | nil =>
    simpa [phiAux, psiAux] using psiAux_none_replicate_zero d []
  | cons x t ih =>
    have htav : avoids24And34List t := by
      cases t with
      | nil => trivial
      | cons y ys => exact hav.2
    simp only [phiAux]
    split_ifs with hx0 hx2
    · subst hx0
      rw [ih (d + 1) htav, List.replicate_succ', List.append_assoc]
      rfl
    · subst hx2
      have ht3 : t.head? ≠ some 3 := by
        cases t with
        | nil => simp
        | cons y ys =>
          intro h
          simp only [List.head?_cons, Option.some.injEq] at h
          exact hav.1 ⟨Or.inr rfl, h⟩
      have hphi3 : (phiAux 0 t).head? ≠ some 3 := head_phiAux_ne_three 0 t (Or.inr ht3)
      simp only [List.cons_append, psiAux, ↓reduceIte]
      rw [psiAux_some_replicate_three 0 d (phiAux 0 t), zero_add,
        psiAux_some_of_head_ne_three d (phiAux 0 t) hphi3, ih 0 htav]
      simp
    · rw [psiAux_none_replicate_zero]
      simp only [psiAux, hx2, ↓reduceIte, ih 0 htav, List.replicate_zero, List.nil_append]

private theorem phiAux_psiAux_both (l : List (Fin 4)) (hav : avoids13And24List l) :
    (∀ d, (d = 0 ∨ l.head? ≠ some 2) → phiAux d (psiAux none l) = List.replicate d 0 ++ l) ∧
    (∀ d, phiAux 0 (psiAux (some d) l) = (2 : Fin 4) :: List.replicate d 3 ++ l) := by
  induction l with
  | nil =>
    refine ⟨fun d _ ↦ by simp [psiAux, phiAux], fun d ↦ ?_⟩
    simp only [psiAux, phiAux_replicate_zero, zero_add, phiAux, List.append_nil]
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    simp [h20]
  | cons x t ih =>
    have htav : avoids13And24List t := by
      cases t with
      | nil => trivial
      | cons y ys => exact hav.2
    obtain ⟨ih1, ih2⟩ := ih htav
    constructor
    · intro d hd
      simp only [psiAux]
      split_ifs with hx2
      · subst hx2
        rcases hd with rfl | hne
        · simpa using ih2 0
        · exact absurd rfl hne
      · simp only [phiAux]
        split_ifs with hx0
        · subst hx0
          have ht2 : t.head? ≠ some 2 := by
            cases t with
            | nil => simp
            | cons y ys =>
              intro h
              simp only [List.head?_cons, Option.some.injEq] at h
              exact hav.1 (Or.inl ⟨rfl, h⟩)
          rw [ih1 (d + 1) (Or.inr ht2), List.replicate_succ', List.append_assoc]
          rfl
        · rw [ih1 0 (Or.inl rfl)]
          simp
    · intro d
      simp only [psiAux]
      split_ifs with hx3 hx2
      · subst hx3
        rw [ih2 (d + 1), List.replicate_succ', List.cons_append, List.cons_append,
          List.append_assoc]
        rfl
      · subst hx2
        rw [phiAux_replicate_zero, zero_add]
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        simp only [phiAux, h20, ↓reduceIte, List.cons_append]
        rw [ih2 0]
        simp
      · rw [phiAux_replicate_zero, zero_add]
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        simp only [phiAux, h20, ↓reduceIte, List.cons_append]
        congr 1
        congr 1
        simp only [hx2, ↓reduceIte]
        split_ifs with hx0
        · subst hx0
          have ht2 : t.head? ≠ some 2 := by
            cases t with
            | nil => simp
            | cons y ys =>
              intro h
              simp only [List.head?_cons, Option.some.injEq] at h
              exact hav.1 (Or.inl ⟨rfl, h⟩)
          simpa using ih1 1 (Or.inr ht2)
        · simpa using ih1 0 (Or.inl rfl)

private theorem avoids13And24List_replicate_zero_append (d : ℕ) (l : List (Fin 4))
    (h2 : l.head? ≠ some 2) (hav : avoids13And24List l) :
    avoids13And24List (List.replicate d (0 : Fin 4) ++ l) := by
  induction d with
  | zero => exact hav
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    cases h : List.replicate m (0 : Fin 4) ++ l with
    | nil => trivial
    | cons y ys =>
      rw [h] at ih
      refine ⟨?_, ih⟩
      cases m with
      | zero =>
        simp only [List.replicate_zero, List.nil_append] at h
        have hy2 : y ≠ 2 := fun heq ↦ h2 (by simp [h, heq])
        intro hbad
        rcases hbad with ⟨_, h2'⟩ | ⟨h1, _⟩
        · exact hy2 h2'
        · simp at h1
      | succ r =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        rw [← h.1]
        decide

private theorem avoids13And24List_replicate_three_append (d : ℕ) (l : List (Fin 4))
    (hav : avoids13And24List l) :
    avoids13And24List (List.replicate d (3 : Fin 4) ++ l) := by
  induction d with
  | zero => exact hav
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    cases h : List.replicate m (3 : Fin 4) ++ l with
    | nil => trivial
    | cons y ys =>
      rw [h] at ih
      exact ⟨by rintro (⟨h', _⟩ | ⟨h', _⟩) <;> simp at h', ih⟩

private theorem avoids13And24List_phiAux (d : ℕ) (l : List (Fin 4)) (hav : avoids24And34List l) :
    avoids13And24List (phiAux d l) := by
  induction l generalizing d with
  | nil =>
    simpa [phiAux] using avoids13And24List_replicate_zero_append d [] (by simp) trivial
  | cons x t ih =>
    have htav : avoids24And34List t := by
      cases t with
      | nil => trivial
      | cons y ys => exact hav.2
    simp only [phiAux]
    split_ifs with hx0 hx2
    · exact ih (d + 1) htav
    · have htail := avoids13And24List_replicate_three_append d (phiAux 0 t) (ih 0 htav)
      rw [List.cons_append]
      cases h : List.replicate d (3 : Fin 4) ++ phiAux 0 t with
      | nil => trivial
      | cons y ys =>
        rw [h] at htail
        exact ⟨by rintro (⟨h', _⟩ | ⟨h', _⟩) <;> simp at h', htail⟩
    · have hxt : avoids13And24List (x :: phiAux 0 t) := by
        cases h : phiAux 0 t with
        | nil => trivial
        | cons y ys =>
          have hih := ih 0 htav
          rw [h] at hih
          refine ⟨?_, hih⟩
          intro hbad
          rcases hbad with ⟨h0, _⟩ | ⟨h1, hy3⟩
          · exact hx0 h0
          · subst h1
            have ht3 : t.head? ≠ some 3 := by
              cases t with
              | nil => simp
              | cons z zs =>
                intro hz
                simp only [List.head?_cons, Option.some.injEq] at hz
                exact hav.1 ⟨Or.inl rfl, hz⟩
            have hne := head_phiAux_ne_three 0 t (Or.inr ht3)
            rw [h, List.head?_cons] at hne
            exact hne (congrArg some hy3)
      exact avoids13And24List_replicate_zero_append d (x :: phiAux 0 t)
        (by simp [hx2]) hxt

private theorem avoids24And34List_replicate_zero_append (d : ℕ) (l : List (Fin 4))
    (hav : avoids24And34List l) :
    avoids24And34List (List.replicate d (0 : Fin 4) ++ l) := by
  induction d with
  | zero => exact hav
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    cases h : List.replicate m (0 : Fin 4) ++ l with
    | nil => trivial
    | cons y ys =>
      rw [h] at ih
      exact ⟨by rintro ⟨h' | h', _⟩ <;> simp at h', ih⟩

private theorem avoids24And34List_psiAux_both (l : List (Fin 4)) (hav : avoids13And24List l) :
    avoids24And34List (psiAux none l) ∧ ∀ d, avoids24And34List (psiAux (some d) l) := by
  induction l with
  | nil =>
    refine ⟨trivial, fun d ↦ avoids24And34List_replicate_zero_append d [2] trivial⟩
  | cons x t ih =>
    have htav : avoids13And24List t := by
      cases t with
      | nil => trivial
      | cons y ys => exact hav.2
    obtain ⟨ih1, ih2⟩ := ih htav
    constructor
    · simp only [psiAux]
      split_ifs with hx2
      · exact ih2 0
      · cases h : psiAux none t with
        | nil => trivial
        | cons y ys =>
          rw [h] at ih1
          refine ⟨?_, ih1⟩
          intro hbad
          rcases hbad with ⟨hx1 | hx2', hy3⟩
          · subst hx1
            have ht3 : t.head? ≠ some 3 := by
              cases t with
              | nil => simp
              | cons z zs =>
                intro hz
                simp only [List.head?_cons, Option.some.injEq] at hz
                exact hav.1 (Or.inr ⟨rfl, hz⟩)
            have hne := head_psiAux_none_ne_three t ht3
            rw [h, List.head?_cons] at hne
            exact hne (congrArg some hy3)
          · exact hx2 hx2'
    · intro d
      simp only [psiAux]
      split_ifs with hx3 hx2
      · exact ih2 (d + 1)
      · apply avoids24And34List_replicate_zero_append
        cases h : psiAux (some 0) t with
        | nil => trivial
        | cons y ys =>
          have h20 := ih2 0
          rw [h] at h20
          refine ⟨?_, h20⟩
          intro hbad
          have hne : (psiAux (some 0) t).head? ≠ some 3 := by
            have := head_psiAux_none_ne_three ((2 : Fin 4) :: t) (by simp)
            simpa [psiAux] using this
          rw [h, List.head?_cons] at hne
          exact hne (congrArg some hbad.2)
      · apply avoids24And34List_replicate_zero_append
        have hxt : avoids24And34List (x :: psiAux none t) := by
          cases h : psiAux none t with
          | nil => trivial
          | cons y ys =>
            rw [h] at ih1
            refine ⟨?_, ih1⟩
            intro hbad
            rcases hbad with ⟨hx1 | hx2', hy3⟩
            · subst hx1
              have ht3 : t.head? ≠ some 3 := by
                cases t with
                | nil => simp
                | cons z zs =>
                  intro hz
                  simp only [List.head?_cons, Option.some.injEq] at hz
                  exact hav.1 (Or.inr ⟨rfl, hz⟩)
              have hne := head_psiAux_none_ne_three t ht3
              rw [h, List.head?_cons] at hne
              exact hne (congrArg some hy3)
            · exact hx2 hx2'
        exact ⟨fun hbad ↦ hx3 hbad.2, hxt⟩

/-- Second explicit bijection of Proposition 3.2: replacing each maximal run $1^d 3$
(0-indexed $0^d 2$) by $3 4^d$ (0-indexed $2 3^d$) gives a bijection from $4$-ary words
avoiding 2-4 and 3-4 to $4$-ary words avoiding 1-3 and 2-4. -/
def avoids24And34EquivAvoids13And24 (n : ℕ) :
    { w : Word 4 n // Avoids24And34 w } ≃ { w : Word 4 n // Avoids13And24 w } where
  toFun w :=
    have hlen : (phiAux 0 (List.ofFn w.1)).length = n := by
      rw [length_phiAux, zero_add, List.length_ofFn]
    ⟨wordOfList (phiAux 0 (List.ofFn w.1)) hlen, by
      rw [avoids13And24_iff_list, ofFn_wordOfList]
      exact avoids13And24List_phiAux 0 (List.ofFn w.1) ((avoids24And34_iff_list w.1).mp w.2)⟩
  invFun w :=
    have hlen : (psiAux none (List.ofFn w.1)).length = n := by
      rw [length_psiAux, zero_add, List.length_ofFn]
    ⟨wordOfList (psiAux none (List.ofFn w.1)) hlen, by
      rw [avoids24And34_iff_list, ofFn_wordOfList]
      exact (avoids24And34List_psiAux_both (List.ofFn w.1)
        ((avoids13And24_iff_list w.1).mp w.2)).1⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    have hav : avoids24And34List (List.ofFn w.1) := (avoids24And34_iff_list w.1).mp w.2
    have hinv : psiAux none (phiAux 0 (List.ofFn w.1)) = List.ofFn w.1 := by
      simpa using psiAux_phiAux 0 (List.ofFn w.1) hav
    simp [wordOfList, ofFn_wordOfList, hinv]
  right_inv w := by
    apply Subtype.ext
    funext i
    have hav : avoids13And24List (List.ofFn w.1) := (avoids13And24_iff_list w.1).mp w.2
    have hinv : phiAux 0 (psiAux none (List.ofFn w.1)) = List.ofFn w.1 := by
      simpa using (phiAux_psiAux_both (List.ofFn w.1) hav).1 0 (Or.inl rfl)
    simp [wordOfList, ofFn_wordOfList, hinv]

/-- Proposition 3.2: for every $n \ge 0$, there is an explicit bijection between
$(2^m - 1)$-color compositions of $n + 1$ and $4$-ary words of length $n$ avoiding the strings
1-3 and 2-4. -/
def twoPowSubOneColorCompEquivAvoids13And24 (n : ℕ) :
    TwoPowSubOneColorComp (n + 1) ≃ { w : Word 4 n // Avoids13And24 w } :=
  (twoPowSubOneColorCompEquivAvoids24And34 n).trans (avoids24And34EquivAvoids13And24 n)

end Papers.arxiv_2504_03013
