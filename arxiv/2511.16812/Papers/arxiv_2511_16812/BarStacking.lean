module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Fin.Basic

import Mathlib.Tactic.Linarith

/-!
# Bar Stackings as Order-Preserving Merges

Models a valid stacking of the `a` leftward linked blocks and `b` rightward linked blocks within a
single bar of a linked bar chart (Section 2, `\label{sec:defs}` of arXiv:2511.16812): a merge of
two ordered sequences preserving both internal orders.

## Main definitions

- `Papers.arxiv_2511_16812.BarStacking`: bottom-to-top merge sequences of `a` leftward (`false`)
  and `b` rightward (`true`) blocks, with computable `DecidableEq` and `Fintype` instances.
- `Papers.arxiv_2511_16812.BarStacking.posL`, `posR`: number of blocks from the opposite side
  placed below each block.
- `Papers.arxiv_2511_16812.BarStacking.slotL`, `slotR`, `slot`: total slot index in `Fin (a + b)`.
- `Papers.arxiv_2511_16812.BarStacking.pushL`, `pushR`, `consL`, `consR`, `append`,
  `glueAtLeft`, `glueAtRight`: compositional merge constructors.

## Main results

- `Papers.arxiv_2511_16812.BarStacking.slot_injective`: distinct blocks occupy distinct slots.
- `Papers.arxiv_2511_16812.BarStacking.eq_pushL_or_pushR`: top-block decomposition for DP.
- `Papers.arxiv_2511_16812.BarStacking.exists_split_at_left`, `exists_split_at_right`:
  splitting a stacking at a fixed block (used for forest and NADL-forest tree DPs).
-/

public section

namespace Papers.arxiv_2511_16812

/-- Number of `true` entries occurring strictly before the `p`-th (0-indexed) `false` entry
in a boolean merge sequence. -/
@[expose] def countTrueBeforeFalse : List Bool → ℕ → ℕ
  | [], _ => 0
  | false :: _, 0 => 0
  | false :: t, p + 1 => countTrueBeforeFalse t p
  | true :: t, p => countTrueBeforeFalse t p + 1

/-- Number of `false` entries occurring strictly before the `q`-th (0-indexed) `true` entry
in a boolean merge sequence. -/
@[expose] def countFalseBeforeTrue : List Bool → ℕ → ℕ
  | [], _ => 0
  | true :: _, 0 => 0
  | true :: t, q + 1 => countFalseBeforeTrue t q
  | false :: t, q => countFalseBeforeTrue t q + 1

private lemma count_false_cons_false (t : List Bool) :
    (false :: t).count false = t.count false + 1 := by simp

private lemma count_false_cons_true (t : List Bool) :
    (true :: t).count false = t.count false := by simp

private lemma count_true_cons_false (t : List Bool) :
    (false :: t).count true = t.count true := by simp

private lemma count_true_cons_true (t : List Bool) :
    (true :: t).count true = t.count true + 1 := by simp

lemma list_bool_length_eq_count (l : List Bool) :
    l.length = l.count false + l.count true := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih] <;> omega

lemma countTrueBeforeFalse_le_count_true (l : List Bool) (p : ℕ) :
    countTrueBeforeFalse l p ≤ l.count true := by
  induction l generalizing p with
  | nil => simp [countTrueBeforeFalse]
  | cons b t ih =>
    cases b
    · cases p with
      | zero => simp [countTrueBeforeFalse]
      | succ p' =>
        rw [countTrueBeforeFalse, count_true_cons_false]
        exact ih p'
    · rw [countTrueBeforeFalse, count_true_cons_true]
      exact Nat.add_le_add_right (ih p) 1

lemma countFalseBeforeTrue_le_count_false (l : List Bool) (q : ℕ) :
    countFalseBeforeTrue l q ≤ l.count false := by
  induction l generalizing q with
  | nil => simp [countFalseBeforeTrue]
  | cons b t ih =>
    cases b
    · rw [countFalseBeforeTrue, count_false_cons_false]
      exact Nat.add_le_add_right (ih q) 1
    · cases q with
      | zero => simp [countFalseBeforeTrue]
      | succ q' =>
        rw [countFalseBeforeTrue, count_false_cons_true]
        exact ih q'

lemma countTrueBeforeFalse_append_of_lt (l₁ l₂ : List Bool) {p : ℕ}
    (hp : p < l₁.count false) :
    countTrueBeforeFalse (l₁ ++ l₂) p = countTrueBeforeFalse l₁ p := by
  induction l₁ generalizing p with
  | nil => simp at hp
  | cons b t ih =>
    cases b
    · cases p with
      | zero => simp [countTrueBeforeFalse]
      | succ p' =>
        rw [count_false_cons_false] at hp
        simp only [List.cons_append, countTrueBeforeFalse]
        exact ih (by omega)
    · rw [count_false_cons_true] at hp
      simp only [List.cons_append, countTrueBeforeFalse]
      rw [ih hp]

lemma countTrueBeforeFalse_append_of_le (l₁ l₂ : List Bool) {p : ℕ}
    (hp : l₁.count false ≤ p) :
    countTrueBeforeFalse (l₁ ++ l₂) p =
      l₁.count true + countTrueBeforeFalse l₂ (p - l₁.count false) := by
  induction l₁ generalizing p with
  | nil => simp
  | cons b t ih =>
    cases b
    · rw [count_false_cons_false] at hp ⊢
      rw [count_true_cons_false]
      cases p with
      | zero => omega
      | succ p' =>
        simp only [List.cons_append, countTrueBeforeFalse]
        rw [ih (by omega)]
        have hsub : p' + 1 - (t.count false + 1) = p' - t.count false := by omega
        rw [hsub]
    · rw [count_false_cons_true] at hp ⊢
      rw [count_true_cons_true]
      simp only [List.cons_append, countTrueBeforeFalse]
      rw [ih hp]
      omega

lemma countFalseBeforeTrue_append_of_lt (l₁ l₂ : List Bool) {q : ℕ}
    (hq : q < l₁.count true) :
    countFalseBeforeTrue (l₁ ++ l₂) q = countFalseBeforeTrue l₁ q := by
  induction l₁ generalizing q with
  | nil => simp at hq
  | cons b t ih =>
    cases b
    · rw [count_true_cons_false] at hq
      simp only [List.cons_append, countFalseBeforeTrue]
      rw [ih hq]
    · cases q with
      | zero => simp [countFalseBeforeTrue]
      | succ q' =>
        rw [count_true_cons_true] at hq
        simp only [List.cons_append, countFalseBeforeTrue]
        exact ih (by omega)

lemma countFalseBeforeTrue_append_of_le (l₁ l₂ : List Bool) {q : ℕ}
    (hq : l₁.count true ≤ q) :
    countFalseBeforeTrue (l₁ ++ l₂) q =
      l₁.count false + countFalseBeforeTrue l₂ (q - l₁.count true) := by
  induction l₁ generalizing q with
  | nil => simp
  | cons b t ih =>
    cases b
    · rw [count_true_cons_false] at hq ⊢
      rw [count_false_cons_false]
      simp only [List.cons_append, countFalseBeforeTrue]
      rw [ih hq]
      omega
    · rw [count_true_cons_true] at hq ⊢
      rw [count_false_cons_true]
      cases q with
      | zero => omega
      | succ q' =>
        simp only [List.cons_append, countFalseBeforeTrue]
        rw [ih (by omega)]
        have hsub : q' + 1 - (t.count true + 1) = q' - t.count true := by omega
        rw [hsub]

lemma countTrueBeforeFalse_mono (l : List Bool) {p₁ p₂ : ℕ}
    (h12 : p₁ ≤ p₂) (hp₂ : p₂ < l.count false) :
    countTrueBeforeFalse l p₁ ≤ countTrueBeforeFalse l p₂ := by
  induction l generalizing p₁ p₂ with
  | nil => simp at hp₂
  | cons b t ih =>
    cases b
    · rw [count_false_cons_false] at hp₂
      cases p₁ with
      | zero => simp [countTrueBeforeFalse]
      | succ p₁' =>
        cases p₂ with
        | zero => omega
        | succ p₂' =>
          simp only [countTrueBeforeFalse]
          exact ih (by omega) (by omega)
    · rw [count_false_cons_true] at hp₂
      simp only [countTrueBeforeFalse]
      exact Nat.add_le_add_right (ih h12 hp₂) 1

lemma countFalseBeforeTrue_mono (l : List Bool) {q₁ q₂ : ℕ}
    (h12 : q₁ ≤ q₂) (hq₂ : q₂ < l.count true) :
    countFalseBeforeTrue l q₁ ≤ countFalseBeforeTrue l q₂ := by
  induction l generalizing q₁ q₂ with
  | nil => simp at hq₂
  | cons b t ih =>
    cases b
    · rw [count_true_cons_false] at hq₂
      simp only [countFalseBeforeTrue]
      exact Nat.add_le_add_right (ih h12 hq₂) 1
    · rw [count_true_cons_true] at hq₂
      cases q₁ with
      | zero => simp [countFalseBeforeTrue]
      | succ q₁' =>
        cases q₂ with
        | zero => omega
        | succ q₂' =>
          simp only [countFalseBeforeTrue]
          exact ih (by omega) (by omega)

lemma getElem_slot_false (l : List Bool) {p : ℕ} (hp : p < l.count false) :
    ∃ hlt : p + countTrueBeforeFalse l p < l.length,
      l[p + countTrueBeforeFalse l p]'hlt = false := by
  induction l generalizing p with
  | nil => simp at hp
  | cons b t ih =>
    cases b
    · cases p with
      | zero => refine ⟨by simp [countTrueBeforeFalse], by simp [countTrueBeforeFalse]⟩
      | succ p' =>
        rw [count_false_cons_false] at hp
        obtain ⟨hlt, hget⟩ := ih (p := p') (by omega)
        refine ⟨by simp only [countTrueBeforeFalse, List.length_cons]; omega, ?_⟩
        have hidx : p' + 1 + countTrueBeforeFalse (false :: t) (p' + 1) =
            (p' + countTrueBeforeFalse t p') + 1 := by
          simp only [countTrueBeforeFalse]; omega
        simp only [hidx, List.getElem_cons_succ, hget]
    · rw [count_false_cons_true] at hp
      obtain ⟨hlt, hget⟩ := ih hp
      refine ⟨by simp only [countTrueBeforeFalse, List.length_cons]; omega, ?_⟩
      have hidx : p + countTrueBeforeFalse (true :: t) p =
          (p + countTrueBeforeFalse t p) + 1 := by
        simp only [countTrueBeforeFalse]; omega
      simp only [hidx, List.getElem_cons_succ, hget]

lemma getElem_slot_true (l : List Bool) {q : ℕ} (hq : q < l.count true) :
    ∃ hlt : q + countFalseBeforeTrue l q < l.length,
      l[q + countFalseBeforeTrue l q]'hlt = true := by
  induction l generalizing q with
  | nil => simp at hq
  | cons b t ih =>
    cases b
    · rw [count_true_cons_false] at hq
      obtain ⟨hlt, hget⟩ := ih hq
      refine ⟨by simp only [countFalseBeforeTrue, List.length_cons]; omega, ?_⟩
      have hidx : q + countFalseBeforeTrue (false :: t) q =
          (q + countFalseBeforeTrue t q) + 1 := by
        simp only [countFalseBeforeTrue]; omega
      simp only [hidx, List.getElem_cons_succ, hget]
    · cases q with
      | zero => refine ⟨by simp [countFalseBeforeTrue], by simp [countFalseBeforeTrue]⟩
      | succ q' =>
        rw [count_true_cons_true] at hq
        obtain ⟨hlt, hget⟩ := ih (q := q') (by omega)
        refine ⟨by simp only [countFalseBeforeTrue, List.length_cons]; omega, ?_⟩
        have hidx : q' + 1 + countFalseBeforeTrue (true :: t) (q' + 1) =
            (q' + countFalseBeforeTrue t q') + 1 := by
          simp only [countFalseBeforeTrue]; omega
        simp only [hidx, List.getElem_cons_succ, hget]

/-- A valid merge (stacking order) of `a` leftward linked blocks and `b` rightward linked blocks
within a bar, preserving the relative orders of both subsequences. -/
@[ext]
structure BarStacking (a b : ℕ) where
  /-- Bottom-to-top merge choices (`false` = next leftward block, `true` = next rightward block). -/
  moves : List Bool
  /-- Exactly `a` leftward blocks are placed. -/
  count_false : moves.count false = a
  /-- Exactly `b` rightward blocks are placed. -/
  count_true : moves.count true = b
deriving DecidableEq

namespace BarStacking

/-- Total number of blocks in a `BarStacking a b` is `a + b`. -/
lemma length_moves {a b : ℕ} (s : BarStacking a b) : s.moves.length = a + b := by
  rw [list_bool_length_eq_count, s.count_false, s.count_true]

/-- Canonical stacking placing all `a` leftward blocks below all `b` rightward blocks. -/
def leftFirst (a b : ℕ) : BarStacking a b where
  moves := List.replicate a false ++ List.replicate b true
  count_false := by simp [List.count_append, List.count_replicate]
  count_true := by simp [List.count_append, List.count_replicate]

instance (a b : ℕ) : Inhabited (BarStacking a b) := ⟨leftFirst a b⟩

/-- Empty stacking for a bar with zero incident edges. -/
def empty : BarStacking 0 0 where
  moves := []
  count_false := rfl
  count_true := rfl

/-- Concatenation of two stackings into a larger merge. -/
def append {a₁ b₁ a₂ b₂ : ℕ} (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂) :
    BarStacking (a₁ + a₂) (b₁ + b₂) where
  moves := s₁.moves ++ s₂.moves
  count_false := by rw [List.count_append, s₁.count_false, s₂.count_false]
  count_true := by rw [List.count_append, s₁.count_true, s₂.count_true]

/-- Push a leftward block on top of a stacking. -/
def pushL {a b : ℕ} (s : BarStacking a b) : BarStacking (a + 1) b where
  moves := s.moves ++ [false]
  count_false := by simp [List.count_append, s.count_false]
  count_true := by simp [List.count_append, s.count_true]

/-- Push a rightward block on top of a stacking. -/
def pushR {a b : ℕ} (s : BarStacking a b) : BarStacking a (b + 1) where
  moves := s.moves ++ [true]
  count_false := by simp [List.count_append, s.count_false]
  count_true := by simp [List.count_append, s.count_true]

/-- Prepend a leftward block at the bottom of a stacking. -/
def consL {a b : ℕ} (s : BarStacking a b) : BarStacking (a + 1) b where
  moves := false :: s.moves
  count_false := by simp [s.count_false]
  count_true := by simp [s.count_true]

/-- Prepend a rightward block at the bottom of a stacking. -/
def consR {a b : ℕ} (s : BarStacking a b) : BarStacking a (b + 1) where
  moves := true :: s.moves
  count_false := by simp [s.count_false]
  count_true := by simp [s.count_true]

/-- Number of rightward blocks placed below the `p`-th leftward block (`0 ≤ posL s p ≤ b`). -/
def posL {a b : ℕ} (s : BarStacking a b) (p : Fin a) : Fin (b + 1) :=
  ⟨countTrueBeforeFalse s.moves p.val,
    Nat.lt_succ_of_le ((countTrueBeforeFalse_le_count_true s.moves p.val).trans_eq s.count_true)⟩

/-- Number of leftward blocks placed below the `q`-th rightward block (`0 ≤ posR s q ≤ a`). -/
def posR {a b : ℕ} (s : BarStacking a b) (q : Fin b) : Fin (a + 1) :=
  ⟨countFalseBeforeTrue s.moves q.val,
    Nat.lt_succ_of_le ((countFalseBeforeTrue_le_count_false s.moves q.val).trans_eq s.count_false)⟩

/-- Slot index in `Fin (a + b)` occupied by the `p`-th leftward block in the total stacking. -/
def slotL {a b : ℕ} (s : BarStacking a b) (p : Fin a) : Fin (a + b) :=
  ⟨p.val + (s.posL p).val, by
    have hp : p.val < s.moves.count false := by rw [s.count_false]; exact p.isLt
    obtain ⟨hlt, _⟩ := getElem_slot_false s.moves hp
    simpa [posL, s.length_moves] using hlt⟩

/-- Slot index in `Fin (a + b)` occupied by the `q`-th rightward block in the total stacking. -/
def slotR {a b : ℕ} (s : BarStacking a b) (q : Fin b) : Fin (a + b) :=
  ⟨q.val + (s.posR q).val, by
    have hq : q.val < s.moves.count true := by rw [s.count_true]; exact q.isLt
    obtain ⟨hlt, _⟩ := getElem_slot_true s.moves hq
    simpa [posR, s.length_moves] using hlt⟩

lemma posL_mono {a b : ℕ} (s : BarStacking a b) : Monotone s.posL := by
  intro p₁ p₂ h
  exact countTrueBeforeFalse_mono s.moves h (by rw [s.count_false]; exact p₂.isLt)

lemma posR_mono {a b : ℕ} (s : BarStacking a b) : Monotone s.posR := by
  intro q₁ q₂ h
  exact countFalseBeforeTrue_mono s.moves h (by rw [s.count_true]; exact q₂.isLt)

lemma slotL_strictMono {a b : ℕ} (s : BarStacking a b) : StrictMono s.slotL := by
  intro p₁ p₂ h
  change p₁.val + (s.posL p₁).val < p₂.val + (s.posL p₂).val
  have hmono : (s.posL p₁).val ≤ (s.posL p₂).val := s.posL_mono h.le
  exact Nat.add_lt_add_of_lt_of_le h hmono

lemma slotR_strictMono {a b : ℕ} (s : BarStacking a b) : StrictMono s.slotR := by
  intro q₁ q₂ h
  change q₁.val + (s.posR q₁).val < q₂.val + (s.posR q₂).val
  have hmono : (s.posR q₁).val ≤ (s.posR q₂).val := s.posR_mono h.le
  exact Nat.add_lt_add_of_lt_of_le h hmono

lemma slotL_ne_slotR {a b : ℕ} (s : BarStacking a b) (p : Fin a) (q : Fin b) :
    s.slotL p ≠ s.slotR q := by
  intro h
  have hp : p.val < s.moves.count false := by rw [s.count_false]; exact p.isLt
  have hq : q.val < s.moves.count true := by rw [s.count_true]; exact q.isLt
  obtain ⟨hltL, hgetL⟩ := getElem_slot_false s.moves hp
  obtain ⟨hltR, hgetR⟩ := getElem_slot_true s.moves hq
  have hval : p.val + countTrueBeforeFalse s.moves p.val =
      q.val + countFalseBeforeTrue s.moves q.val := congrArg Fin.val h
  have : false = true := by
    rw [← hgetL, ← hgetR]
    congr 1
  exact Bool.false_ne_true this

/-- Combined slot assignment of all leftward and rightward blocks into `Fin (a + b)`. -/
def slot {a b : ℕ} (s : BarStacking a b) : Fin a ⊕ Fin b → Fin (a + b)
  | .inl p => s.slotL p
  | .inr q => s.slotR q

/-- The slot assignment of a bar stacking is injective. -/
theorem slot_injective {a b : ℕ} (s : BarStacking a b) : Function.Injective s.slot := by
  rintro (p₁ | q₁) (p₂ | q₂) h
  · exact congrArg Sum.inl (s.slotL_strictMono.injective h)
  · exact (s.slotL_ne_slotR p₁ q₂ h).elim
  · exact (s.slotL_ne_slotR p₂ q₁ h.symm).elim
  · exact congrArg Sum.inr (s.slotR_strictMono.injective h)

private lemma count_false_ofFn {m : ℕ} (g : Fin m → Bool) :
    (List.ofFn g).count false = (Finset.univ.filter fun i : Fin m => g i = false).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.univ_succ, Finset.filter_cons]
    have hmap :
        (Finset.filter (fun i : Fin (m + 1) => g i = false)
          (Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩)).card =
        (Finset.filter (fun i : Fin m => g i.succ = false) Finset.univ).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    cases h0 : g 0
    · rw [count_false_cons_false, ite_eq_left rfl, Finset.card_cons, hmap, ih]
    · rw [count_false_cons_true, ite_eq_right (by decide), hmap, ih]

/-- Equivalence between `BarStacking a b` and boolean vectors of length `a + b` with `a` falses. -/
def equivSubtype (a b : ℕ) :
    BarStacking a b ≃
      { f : Fin (a + b) → Bool // (Finset.univ.filter fun i => f i = false).card = a } where
  toFun s :=
    ⟨fun i => s.moves[i.val]'(by rw [s.length_moves]; exact i.isLt), by
      have hof : List.ofFn (fun i : Fin (a + b) =>
          s.moves[i.val]'(by rw [s.length_moves]; exact i.isLt)) = s.moves := by
        apply List.ext_getElem (by simp [s.length_moves])
        intro i hi₁ hi₂
        simp
      rw [← count_false_ofFn, hof, s.count_false]⟩
  invFun f :=
    ⟨List.ofFn f.1, by rw [count_false_ofFn, f.2], by
      have hlen : (List.ofFn f.1).length = a + b := List.length_ofFn
      have htot := list_bool_length_eq_count (List.ofFn f.1)
      have hcf : (List.ofFn f.1).count false = a := by rw [count_false_ofFn, f.2]
      omega⟩
  left_inv s := by
    ext1
    apply List.ext_getElem (by simp [s.length_moves])
    intro i hi₁ hi₂
    simp
  right_inv f := by
    ext i
    simp

instance (a b : ℕ) : Fintype (BarStacking a b) :=
  Fintype.ofEquiv _ (equivSubtype a b).symm

/-- Position lemmas for `pushL`. -/
lemma posL_pushL_castSucc {a b : ℕ} (s : BarStacking a b) (p : Fin a) :
    (s.pushL.posL p.castSucc).val = (s.posL p).val := by
  simp only [posL, pushL, Fin.val_castSucc]
  exact countTrueBeforeFalse_append_of_lt s.moves [false] (by rw [s.count_false]; exact p.isLt)

lemma posL_pushL_last {a b : ℕ} (s : BarStacking a b) :
    (s.pushL.posL (Fin.last a)).val = b := by
  simp only [posL, pushL, Fin.val_last]
  rw [countTrueBeforeFalse_append_of_le s.moves [false] (by rw [s.count_false])]
  simp [s.count_false, s.count_true, countTrueBeforeFalse]

lemma posR_pushL {a b : ℕ} (s : BarStacking a b) (q : Fin b) :
    (s.pushL.posR q).val = (s.posR q).val := by
  simp only [posR, pushL]
  exact countFalseBeforeTrue_append_of_lt s.moves [false] (by rw [s.count_true]; exact q.isLt)

/-- Position lemmas for `pushR`. -/
lemma posL_pushR {a b : ℕ} (s : BarStacking a b) (p : Fin a) :
    (s.pushR.posL p).val = (s.posL p).val := by
  simp only [posL, pushR]
  exact countTrueBeforeFalse_append_of_lt s.moves [true] (by rw [s.count_false]; exact p.isLt)

lemma posR_pushR_castSucc {a b : ℕ} (s : BarStacking a b) (q : Fin b) :
    (s.pushR.posR q.castSucc).val = (s.posR q).val := by
  simp only [posR, pushR, Fin.val_castSucc]
  exact countFalseBeforeTrue_append_of_lt s.moves [true] (by rw [s.count_true]; exact q.isLt)

lemma posR_pushR_last {a b : ℕ} (s : BarStacking a b) :
    (s.pushR.posR (Fin.last b)).val = a := by
  simp only [posR, pushR, Fin.val_last]
  rw [countFalseBeforeTrue_append_of_le s.moves [true] (by rw [s.count_true])]
  simp [s.count_false, s.count_true, countFalseBeforeTrue]

/-- Position lemmas for `consL` and `consR`. -/
lemma posL_consL_zero {a b : ℕ} (s : BarStacking a b) :
    (s.consL.posL 0).val = 0 := by
  simp [posL, consL, countTrueBeforeFalse]

lemma posL_consL_succ {a b : ℕ} (s : BarStacking a b) (p : Fin a) :
    (s.consL.posL p.succ).val = (s.posL p).val := by
  simp [posL, consL, countTrueBeforeFalse]

lemma posR_consL {a b : ℕ} (s : BarStacking a b) (q : Fin b) :
    (s.consL.posR q).val = (s.posR q).val + 1 := by
  simp [posR, consL, countFalseBeforeTrue]

lemma posL_consR {a b : ℕ} (s : BarStacking a b) (p : Fin a) :
    (s.consR.posL p).val = (s.posL p).val + 1 := by
  simp [posL, consR, countTrueBeforeFalse]

lemma posR_consR_zero {a b : ℕ} (s : BarStacking a b) :
    (s.consR.posR 0).val = 0 := by
  simp [posR, consR, countFalseBeforeTrue]

lemma posR_consR_succ {a b : ℕ} (s : BarStacking a b) (q : Fin b) :
    (s.consR.posR q.succ).val = (s.posR q).val := by
  simp [posR, consR, countFalseBeforeTrue]

/-- Position lemmas for `append`. -/
lemma posL_append_of_lt {a₁ b₁ a₂ b₂ : ℕ} (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂)
    (p : Fin (a₁ + a₂)) (hp : p.val < a₁) :
    ((s₁.append s₂).posL p).val = (s₁.posL ⟨p.val, hp⟩).val := by
  simp only [posL, append]
  exact countTrueBeforeFalse_append_of_lt s₁.moves s₂.moves (by rw [s₁.count_false]; exact hp)

lemma posL_append_of_le {a₁ b₁ a₂ b₂ : ℕ} (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂)
    (p : Fin (a₁ + a₂)) (hp : a₁ ≤ p.val) :
    ((s₁.append s₂).posL p).val = b₁ + (s₂.posL ⟨p.val - a₁, by omega⟩).val := by
  simp only [posL, append]
  rw [countTrueBeforeFalse_append_of_le s₁.moves s₂.moves (by rw [s₁.count_false]; exact hp)]
  rw [s₁.count_false, s₁.count_true]

lemma posR_append_of_lt {a₁ b₁ a₂ b₂ : ℕ} (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂)
    (q : Fin (b₁ + b₂)) (hq : q.val < b₁) :
    ((s₁.append s₂).posR q).val = (s₁.posR ⟨q.val, hq⟩).val := by
  simp only [posR, append]
  exact countFalseBeforeTrue_append_of_lt s₁.moves s₂.moves (by rw [s₁.count_true]; exact hq)

lemma posR_append_of_le {a₁ b₁ a₂ b₂ : ℕ} (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂)
    (q : Fin (b₁ + b₂)) (hq : b₁ ≤ q.val) :
    ((s₁.append s₂).posR q).val = a₁ + (s₂.posR ⟨q.val - b₁, by omega⟩).val := by
  simp only [posR, append]
  rw [countFalseBeforeTrue_append_of_le s₁.moves s₂.moves (by rw [s₁.count_true]; exact hq)]
  rw [s₁.count_false, s₁.count_true]

/-- Last-step decomposition: every nonempty stacking ends with either `pushL` or `pushR`. -/
theorem eq_pushL_or_pushR {a b : ℕ} (s : BarStacking a b) (hne : 0 < a + b) :
    (∃ (_ : 0 < a) (s' : BarStacking (a - 1) b), s.moves = s'.moves ++ [false]) ∨
    (∃ (_ : 0 < b) (s' : BarStacking a (b - 1)), s.moves = s'.moves ++ [true]) := by
  have hmne : s.moves ≠ [] := by
    intro h
    have hlen := s.length_moves
    rw [h, List.length_nil] at hlen
    omega
  have hsplit : s.moves = s.moves.dropLast ++ [s.moves.getLast hmne] :=
    (List.dropLast_append_getLast hmne).symm
  cases hlast : s.moves.getLast hmne
  · left
    rw [hlast] at hsplit
    have hcf : s.moves.dropLast.count false + 1 = a := by
      have := s.count_false
      rw [hsplit, List.count_append] at this
      simpa using this
    have hct : s.moves.dropLast.count true = b := by
      have := s.count_true
      rw [hsplit, List.count_append] at this
      simpa using this
    exact ⟨by omega, ⟨s.moves.dropLast, by omega, hct⟩, hsplit⟩
  · right
    rw [hlast] at hsplit
    have hcf : s.moves.dropLast.count false = a := by
      have := s.count_false
      rw [hsplit, List.count_append] at this
      simpa using this
    have hct : s.moves.dropLast.count true + 1 = b := by
      have := s.count_true
      rw [hsplit, List.count_append] at this
      simpa using this
    exact ⟨by omega, ⟨s.moves.dropLast, hcf, by omega⟩, hsplit⟩

/-- Last-step decomposition specialized to `BarStacking (a + 1) (b + 1)`. -/
theorem eq_pushL_or_pushR_succ {a b : ℕ} (s : BarStacking (a + 1) (b + 1)) :
    (∃ s' : BarStacking a (b + 1), s = s'.pushL) ∨
    (∃ s' : BarStacking (a + 1) b, s = s'.pushR) := by
  rcases eq_pushL_or_pushR s (by omega) with ⟨_, s', hm⟩ | ⟨_, s', hm⟩
  · left
    exact ⟨⟨s'.moves, s'.count_false, s'.count_true⟩, BarStacking.ext hm⟩
  · right
    exact ⟨⟨s'.moves, s'.count_false, s'.count_true⟩, BarStacking.ext hm⟩

/-- Last-step decomposition specialized to `BarStacking (a + 1) 0`. -/
theorem eq_pushL_of_right_zero {a : ℕ} (s : BarStacking (a + 1) 0) :
    ∃ s' : BarStacking a 0, s = s'.pushL := by
  rcases eq_pushL_or_pushR s (by omega) with ⟨_, s', hm⟩ | ⟨hb, _, _⟩
  · exact ⟨⟨s'.moves, s'.count_false, s'.count_true⟩, BarStacking.ext hm⟩
  · omega

/-- Last-step decomposition specialized to `BarStacking 0 (b + 1)`. -/
theorem eq_pushR_of_left_zero {b : ℕ} (s : BarStacking 0 (b + 1)) :
    ∃ s' : BarStacking 0 b, s = s'.pushR := by
  rcases eq_pushL_or_pushR s (by omega) with ⟨ha, _, _⟩ | ⟨_, s', hm⟩
  · omega
  · exact ⟨⟨s'.moves, s'.count_false, s'.count_true⟩, BarStacking.ext hm⟩

/-- Split a stacking at the `p`-th leftward block, yielding the lower merge
`BarStacking p.val (s.posL p).val` and upper merge
`BarStacking (a - p.val - 1) (b - (s.posL p).val)`. -/
theorem exists_split_at_left {a b : ℕ} (s : BarStacking a b) (p : Fin a) :
    ∃ (s₁ : BarStacking p.val (s.posL p).val)
      (s₂ : BarStacking (a - p.val - 1) (b - (s.posL p).val)),
      s.moves = s₁.moves ++ false :: s₂.moves := by
  have hp : p.val < s.moves.count false := by rw [s.count_false]; exact p.isLt
  obtain ⟨hlt, hget⟩ := getElem_slot_false s.moves hp
  let idx := p.val + countTrueBeforeFalse s.moves p.val
  have hsplit : s.moves = s.moves.take idx ++ false :: s.moves.drop (idx + 1) := by
    have h1 := List.take_append_drop idx s.moves
    have h2 : s.moves.drop idx = s.moves[idx]'hlt :: s.moves.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [h2, hget] at h1
    exact h1.symm
  have htake_len : (s.moves.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
  have hcf_take : ∀ (l : List Bool) (k : ℕ), k < l.count false →
      (l.take (k + countTrueBeforeFalse l k)).count false = k := by
    intro l k hk
    induction l generalizing k with
    | nil => simp at hk
    | cons x t ih =>
      cases x
      · cases k with
        | zero => simp [countTrueBeforeFalse]
        | succ k' =>
          rw [count_false_cons_false] at hk
          have hidx : k' + 1 + countTrueBeforeFalse (false :: t) (k' + 1) =
              (k' + countTrueBeforeFalse t k') + 1 := by
            simp only [countTrueBeforeFalse]; omega
          rw [hidx, List.take_succ_cons, count_false_cons_false, ih k' (by omega)]
      · rw [count_false_cons_true] at hk
        have hidx : k + countTrueBeforeFalse (true :: t) k =
            (k + countTrueBeforeFalse t k) + 1 := by
          simp only [countTrueBeforeFalse]; omega
        rw [hidx, List.take_succ_cons, count_false_cons_true]
        exact ih k hk
  have h1f : (s.moves.take idx).count false = p.val := hcf_take s.moves p.val hp
  have h1t : (s.moves.take idx).count true = (s.posL p).val := by
    have hsum := list_bool_length_eq_count (s.moves.take idx)
    rw [htake_len, h1f] at hsum
    change (s.moves.take idx).count true = countTrueBeforeFalse s.moves p.val
    omega
  have htotf := s.count_false
  have htott := s.count_true
  rw [hsplit, List.count_append, count_false_cons_false, h1f] at htotf
  rw [hsplit, List.count_append, count_true_cons_false, h1t] at htott
  refine ⟨⟨s.moves.take idx, h1f, h1t⟩,
    ⟨s.moves.drop (idx + 1), by omega, by omega⟩, hsplit⟩

/-- Split a stacking at the `q`-th rightward block, yielding the lower and upper merges. -/
theorem exists_split_at_right {a b : ℕ} (s : BarStacking a b) (q : Fin b) :
    ∃ (s₁ : BarStacking (s.posR q).val q.val)
      (s₂ : BarStacking (a - (s.posR q).val) (b - q.val - 1)),
      s.moves = s₁.moves ++ true :: s₂.moves := by
  have hq : q.val < s.moves.count true := by rw [s.count_true]; exact q.isLt
  obtain ⟨hlt, hget⟩ := getElem_slot_true s.moves hq
  let idx := q.val + countFalseBeforeTrue s.moves q.val
  have hsplit : s.moves = s.moves.take idx ++ true :: s.moves.drop (idx + 1) := by
    have h1 := List.take_append_drop idx s.moves
    have h2 : s.moves.drop idx = s.moves[idx]'hlt :: s.moves.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [h2, hget] at h1
    exact h1.symm
  have htake_len : (s.moves.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
  have hct_take : ∀ (l : List Bool) (k : ℕ), k < l.count true →
      (l.take (k + countFalseBeforeTrue l k)).count true = k := by
    intro l k hk
    induction l generalizing k with
    | nil => simp at hk
    | cons x t ih =>
      cases x
      · rw [count_true_cons_false] at hk
        have hidx : k + countFalseBeforeTrue (false :: t) k =
            (k + countFalseBeforeTrue t k) + 1 := by
          simp only [countFalseBeforeTrue]; omega
        rw [hidx, List.take_succ_cons, count_true_cons_false]
        exact ih k hk
      · cases k with
        | zero => simp [countFalseBeforeTrue]
        | succ k' =>
          rw [count_true_cons_true] at hk
          have hidx : k' + 1 + countFalseBeforeTrue (true :: t) (k' + 1) =
              (k' + countFalseBeforeTrue t k') + 1 := by
            simp only [countFalseBeforeTrue]; omega
          rw [hidx, List.take_succ_cons, count_true_cons_true, ih k' (by omega)]
  have h1t : (s.moves.take idx).count true = q.val := hct_take s.moves q.val hq
  have h1f : (s.moves.take idx).count false = (s.posR q).val := by
    have hsum := list_bool_length_eq_count (s.moves.take idx)
    rw [htake_len, h1t] at hsum
    change (s.moves.take idx).count false = countFalseBeforeTrue s.moves q.val
    omega
  have htotf := s.count_false
  have htott := s.count_true
  rw [hsplit, List.count_append, count_false_cons_true, h1f] at htotf
  rw [hsplit, List.count_append, count_true_cons_true, h1t] at htott
  refine ⟨⟨s.moves.take idx, h1f, h1t⟩,
    ⟨s.moves.drop (idx + 1), by omega, by omega⟩, hsplit⟩

/-- Glue two stackings around a fixed leftward block `p` placed at position `k`. -/
def glueAtLeft {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val)) : BarStacking a b where
  moves := s₁.moves ++ false :: s₂.moves
  count_false := by
    rw [List.count_append, count_false_cons_false, s₁.count_false, s₂.count_false]
    omega
  count_true := by
    rw [List.count_append, count_true_cons_false, s₁.count_true, s₂.count_true]
    omega

/-- Glue two stackings around a fixed rightward block `q` placed at position `k`. -/
def glueAtRight {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1)) : BarStacking a b where
  moves := s₁.moves ++ true :: s₂.moves
  count_false := by
    rw [List.count_append, count_false_cons_true, s₁.count_false, s₂.count_false]
    omega
  count_true := by
    rw [List.count_append, count_true_cons_true, s₁.count_true, s₂.count_true]
    omega

lemma posL_glueAtLeft_self {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val)) :
    (glueAtLeft p k s₁ s₂).posL p = k := by
  ext
  simp only [posL, glueAtLeft]
  rw [countTrueBeforeFalse_append_of_le s₁.moves (false :: s₂.moves) (by rw [s₁.count_false])]
  simp [s₁.count_false, s₁.count_true, countTrueBeforeFalse]

lemma posL_glueAtLeft_lt {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val))
    (i : Fin a) (hi : i.val < p.val) :
    ((glueAtLeft p k s₁ s₂).posL i).val = (s₁.posL ⟨i.val, hi⟩).val := by
  simp only [posL, glueAtLeft]
  exact countTrueBeforeFalse_append_of_lt s₁.moves (false :: s₂.moves)
    (by rw [s₁.count_false]; exact hi)

lemma posL_glueAtLeft_gt {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val))
    (i : Fin a) (hi : p.val < i.val) :
    ((glueAtLeft p k s₁ s₂).posL i).val =
      k.val + (s₂.posL ⟨i.val - p.val - 1, by omega⟩).val := by
  simp only [posL, glueAtLeft]
  rw [countTrueBeforeFalse_append_of_le s₁.moves (false :: s₂.moves)
    (by rw [s₁.count_false]; omega)]
  rw [s₁.count_false, s₁.count_true]
  have hsub : i.val - p.val = (i.val - p.val - 1) + 1 := by omega
  rw [hsub]
  rfl

lemma posR_glueAtLeft_lt {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val))
    (j : Fin b) (hj : j.val < k.val) :
    ((glueAtLeft p k s₁ s₂).posR j).val = (s₁.posR ⟨j.val, hj⟩).val := by
  simp only [posR, glueAtLeft]
  exact countFalseBeforeTrue_append_of_lt s₁.moves (false :: s₂.moves)
    (by rw [s₁.count_true]; exact hj)

lemma posR_glueAtLeft_ge {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val))
    (j : Fin b) (hj : k.val ≤ j.val) :
    ((glueAtLeft p k s₁ s₂).posR j).val =
      p.val + 1 + (s₂.posR ⟨j.val - k.val, by omega⟩).val := by
  simp only [posR, glueAtLeft]
  rw [countFalseBeforeTrue_append_of_le s₁.moves (false :: s₂.moves)
    (by rw [s₁.count_true]; exact hj)]
  rw [s₁.count_false, s₁.count_true]
  simp only [countFalseBeforeTrue]
  omega

lemma posR_glueAtRight_self {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1)) :
    (glueAtRight q k s₁ s₂).posR q = k := by
  ext
  simp only [posR, glueAtRight]
  rw [countFalseBeforeTrue_append_of_le s₁.moves (true :: s₂.moves) (by rw [s₁.count_true])]
  simp [s₁.count_false, s₁.count_true, countFalseBeforeTrue]

lemma posR_glueAtRight_lt {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1))
    (j : Fin b) (hj : j.val < q.val) :
    ((glueAtRight q k s₁ s₂).posR j).val = (s₁.posR ⟨j.val, hj⟩).val := by
  simp only [posR, glueAtRight]
  exact countFalseBeforeTrue_append_of_lt s₁.moves (true :: s₂.moves)
    (by rw [s₁.count_true]; exact hj)

lemma posR_glueAtRight_gt {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1))
    (j : Fin b) (hj : q.val < j.val) :
    ((glueAtRight q k s₁ s₂).posR j).val =
      k.val + (s₂.posR ⟨j.val - q.val - 1, by omega⟩).val := by
  simp only [posR, glueAtRight]
  rw [countFalseBeforeTrue_append_of_le s₁.moves (true :: s₂.moves)
    (by rw [s₁.count_true]; omega)]
  rw [s₁.count_false, s₁.count_true]
  have hsub : j.val - q.val = (j.val - q.val - 1) + 1 := by omega
  rw [hsub]
  rfl

lemma posL_glueAtRight_lt {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1))
    (i : Fin a) (hi : i.val < k.val) :
    ((glueAtRight q k s₁ s₂).posL i).val = (s₁.posL ⟨i.val, hi⟩).val := by
  simp only [posL, glueAtRight]
  exact countTrueBeforeFalse_append_of_lt s₁.moves (true :: s₂.moves)
    (by rw [s₁.count_false]; exact hi)

lemma posL_glueAtRight_ge {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1))
    (i : Fin a) (hi : k.val ≤ i.val) :
    ((glueAtRight q k s₁ s₂).posL i).val =
      q.val + 1 + (s₂.posL ⟨i.val - k.val, by omega⟩).val := by
  simp only [posL, glueAtRight]
  rw [countTrueBeforeFalse_append_of_le s₁.moves (true :: s₂.moves)
    (by rw [s₁.count_false]; exact hi)]
  rw [s₁.count_false, s₁.count_true]
  simp only [countTrueBeforeFalse]
  omega

lemma moves_consL {a b : ℕ} (s : BarStacking a b) :
    s.consL.moves = false :: s.moves := by
  unfold consL; rfl

lemma moves_consR {a b : ℕ} (s : BarStacking a b) :
    s.consR.moves = true :: s.moves := by
  unfold consR; rfl

lemma moves_glueAtLeft {a b : ℕ} (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val)) :
    (glueAtLeft p k s₁ s₂).moves = s₁.moves ++ false :: s₂.moves := by
  unfold glueAtLeft; rfl

lemma moves_glueAtRight {a b : ℕ} (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1)) :
    (glueAtRight q k s₁ s₂).moves = s₁.moves ++ true :: s₂.moves := by
  unfold glueAtRight; rfl

end BarStacking

end Papers.arxiv_2511_16812
