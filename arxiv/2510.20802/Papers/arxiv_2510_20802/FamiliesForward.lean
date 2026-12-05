module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.FamiliesForwardPeel
public import Papers.arxiv_2510_20802.FamiliesSporadic

/-!
# Forward Long-Refinement Proofs for Group-A `{2, 3}` and `{3, 4}` Infinite Families

This module proves `ValidLRString`, `IsLongRefinement`, and `degreeSet` for all Group-A infinite
families (`evenLR23_2`, `evenLR23_3`, `evenLR23_4`, `oddLR23_2`, `oddLR23_3`, `oddLR23_4`, and
Tables 1–3 `table1Col1..table3Col2` via `isInfiniteDeg34Template_spec`) under standard Lean axioms,
and exports explicit `stringTemplate` parameter characterizations reused in Sections 5 and 6.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-! ### String word lookup and `stringTemplate` parameter/degree API -/

private lemma filter_range_eq_nil {n : ℕ} {p : ℕ → Bool} (h : ∀ i < n, p i = false) :
    (List.range n).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro i hi
  rw [List.mem_range] at hi
  simp [h i hi]

private lemma filter_range_eq_pair {n a b : ℕ} {p : ℕ → Bool}
    (hab : a < b) (hb : b < n) (pa : p a = true) (pb : p b = true)
    (po : ∀ i < n, i ≠ a → i ≠ b → p i = false) :
    (List.range n).filter p = [a, b] := by
  have h1 : ∀ m ≤ a, (List.range m).filter p = [] := fun m hm ↦
    filter_range_eq_nil fun i hi ↦ po i (by omega) (by omega) (by omega)
  have h2 : ∀ m, a + 1 ≤ m → m ≤ b → (List.range m).filter p = [a] := by
    intro m hm1; induction m, hm1 using Nat.le_induction with
    | base => rw [List.range_succ, List.filter_append, h1 a le_rfl]; simp [pa]
    | succ k hk ih =>
      intro hkb
      rw [List.range_succ, List.filter_append, ih (by omega)]
      simp [po k (by omega) (by omega) (by omega)]
  have h3 : ∀ m, b + 1 ≤ m → m ≤ n → (List.range m).filter p = [a, b] := by
    intro m hm1; induction m, hm1 using Nat.le_induction with
    | base => rw [List.range_succ, List.filter_append, h2 b (by omega) le_rfl]; simp [pb]
    | succ k hk ih =>
      intro hkn
      rw [List.range_succ, List.filter_append, ih (by omega)]
      simp [po k (by omega) (by omega) (by omega)]
  exact h3 n (by omega) le_rfl

private lemma length_filter_le_one_of_unique {α : Type*} (p : α → Bool) :
    ∀ (l : List α),
      (∀ i j (hi : i < l.length) (hj : j < l.length),
        p (l[i]'hi) = true → p (l[j]'hj) = true → i = j) →
      (l.filter p).length ≤ 1
  | [], _ => by simp
  | x :: xs, hu => by
    simp only [List.filter_cons]
    by_cases hx : p x = true
    · simp only [hx, ↓reduceIte]
      have hnil : xs.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
        intro hk_t
        have := hu 0 (k + 1) (by simp) (by simp; omega) hx (by simpa using hk_t)
        omega
      simp [hnil]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      exact length_filter_le_one_of_unique p xs fun i j hi hj pi pj ↦
        Nat.succ.inj (hu (i + 1) (j + 1) (by simp; omega) (by simp; omega)
          (by simpa using pi) (by simpa using pj))

theorem getElem_append_cases {α : Type*} (l₁ l₂ : List α) (i : ℕ)
    (h : i < (l₁ ++ l₂).length) :
    (l₁ ++ l₂)[i]'h =
      if h₁ : i < l₁.length then l₁[i]'h₁
      else l₂[i - l₁.length]'(by rw [List.length_append] at h; omega) := by
  split_ifs with h₁
  · exact List.getElem_append_left h₁
  · exact List.getElem_append_right (Nat.le_of_not_lt h₁)

theorem toNat_decide (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

theorem getElem?_cons_cases {α : Type*} (x : α) (xs : List α) (i : ℕ) :
    (x :: xs)[i]? = if i = 0 then some x else xs[i - 1]? := by
  cases i <;> rfl

theorem getElem?_replicate_append {α : Type*} (k : ℕ) (x : α) (xs : List α) (i : ℕ) :
    (List.replicate k x ++ xs)[i]? = if i < k then some x else xs[i - k]? := by
  rw [List.getElem?_append]
  simp only [List.length_replicate]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_replicate]
  · rfl

theorem decide_eq_not_decide {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬ q) :
    decide p = !decide q := by
  by_cases hq : q <;> simp [h, hq]

private lemma false_eq_decide {p : Prop} [Decidable p] (h : ¬ p) :
    false = decide p := by
  simp [h]

theorem eq_getElem?_cons {α : Type*} {x : α} {xs : List α} {i : ℕ} {c : α}
    (h0 : i = 0 → x = c) (hs : 0 < i → xs[i - 1]? = some c) :
    (x :: xs)[i]? = some c := by
  cases i with
  | zero => exact congrArg some (h0 rfl)
  | succ j => exact hs (Nat.succ_pos j)

theorem eq_getElem?_replicate_append {α : Type*} {k : ℕ} {x : α} {xs : List α} {i : ℕ} {c : α}
    (h1 : i < k → x = c) (h2 : k ≤ i → xs[i - k]? = some c) :
    (List.replicate k x ++ xs)[i]? = some c := by
  rw [getElem?_replicate_append]
  split_ifs with h
  · exact congrArg some (h1 h)
  · exact h2 (Nat.le_of_not_lt h)

theorem eq_getElem?_singleton {α : Type*} {x : α} {i : ℕ} {c : α}
    (hi : i < 1) (hx : x = c) : ([x])[i]? = some c := by
  have : i = 0 := by omega
  subst this; exact congrArg some hx

/-- Reusable specification of an even-order (`nS = 0`) long-refinement string `w` via an index
lookup function `sym : ℕ → LRSymbol`. -/
structure EvenStringSpec (w : List LRSymbol) (N a b : ℕ) (sym : ℕ → LRSymbol) : Prop where
  len_eq : w.length = N
  getElem?_eq : ∀ i < N, w[i]? = some (sym i)
  ha2 : 2 ≤ a
  hab : a < b
  hb : b < N
  sym_zero : sym 0 = .S
  sym_no_S : ∀ i, 0 < i → i < N → sym i ≠ .S
  sym_a : (sym a).isX = true
  sym_b : (sym b).isX = true
  sym_no_X : ∀ i < N, i ≠ a → i ≠ b → (sym i).isX = false
  sym_no_sing : ∀ i < N, (sym i).hasSing = false

theorem EvenStringSpec.getElem_eq {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (h : EvenStringSpec w N a b sym) (i : ℕ) (hi : i < N) :
    w[i]'(h.len_eq ▸ hi) = sym i :=
  Option.some.inj ((List.getElem?_eq_getElem (h.len_eq ▸ hi)).symm.trans (h.getElem?_eq i hi))

theorem EvenStringSpec.lrStringXPositions_eq {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (h : EvenStringSpec w N a b sym) :
    lrStringXPositions w = [a, b] := by
  simp only [lrStringXPositions_eq_filter]
  rw [h.len_eq]
  have hcongr : List.filter (fun i ↦ match w[i]? with | some c => c.isX | none => false)
      (List.range N) = List.filter (fun i ↦ (sym i).isX) (List.range N) :=
    List.filter_congr fun i hi ↦ by
      rw [List.mem_range] at hi
      rw [List.getElem?_eq_getElem (h.len_eq ▸ hi), h.getElem_eq i hi]
  exact hcongr.trans (filter_range_eq_pair h.hab h.hb h.sym_a h.sym_b h.sym_no_X)

theorem EvenStringSpec.any_hasSing_eq_false {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (h : EvenStringSpec w N a b sym) :
    w.any LRSymbol.hasSing = false := by
  rw [List.any_eq_false]
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hiN : i < N := h.len_eq ▸ hi
  rw [h.getElem_eq i hiN, h.sym_no_sing i hiN]
  decide

theorem EvenStringSpec.valid {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (h : EvenStringSpec w N a b sym) :
    ValidLRString w := by
  refine ⟨by have := h.ha2; have := h.hab; have := h.hb; rw [h.len_eq]; omega, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < N := by have := h.ha2; have := h.hab; have := h.hb; omega
    rw [List.getElem?_eq_getElem (h.len_eq ▸ h0), h.getElem_eq 0 h0, h.sym_zero]
  · intro i hi0 hi
    have hiN : i < N := h.len_eq ▸ hi
    rw [List.getElem?_eq_getElem hi, h.getElem_eq i hiN]
    simpa using h.sym_no_S i hi0 hiN
  · rw [h.lrStringXPositions_eq]; rfl
  · have hnil : w.filter LRSymbol.hasSing = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hiN : i < N := h.len_eq ▸ hi
      simp [h.getElem_eq i hiN, h.sym_no_sing i hiN]
    simp [hnil]

theorem EvenStringSpec.params {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (h : EvenStringSpec w N a b sym) :
    (stringTemplate w).nP = N ∧
    (stringTemplate w).nS = 0 ∧
    (stringTemplate w).a = a ∧
    (stringTemplate w).b = b ∧
    (∀ i < N, (stringTemplate w).intr i = (sym i).internalAt i N) ∧
    (∀ i j, (stringTemplate w).k22 i j = false) := by
  refine ⟨h.len_eq, by simp [stringTemplate_nS, h.any_hasSing_eq_false],
    by simp [stringTemplate_a, h.lrStringXPositions_eq],
    by simp [stringTemplate_b, h.lrStringXPositions_eq], fun i hi ↦ ?_,
    fun i j ↦ by
      simp only [LRTemplate.k22_eq_dite, stringTemplate_pairK22, dite_eq_ite, ite_self]⟩
  have hiP : i < (stringTemplate w).nP := by rw [stringTemplate_nP]; exact h.len_eq ▸ hi
  simp only [LRTemplate.intr_eq_dite, hiP, ↓reduceDIte, stringTemplate_internalEdge]
  change (w[i]'(h.len_eq ▸ hi)).internalAt i w.length = _
  rw [h.getElem_eq i hi, h.len_eq]

theorem EvenStringSpec.degree_pSet {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (h : EvenStringSpec w N a b sym) {i : ℕ} (hi : i < N)
    {x : LRVertex (stringTemplate w)} (hx : x ∈ (stringTemplate w).pSet i) :
    (stringGraph w).degree x =
      ((sym i).internalAt i N).toNat + (if 0 < i then 1 else 0) +
        (if i + 1 < N then 1 else 0) + (if i = 0 then 2 else if i = a ∨ i = b then 1 else 0) := by
  obtain ⟨hP, hS, ha, hb, hintr, _⟩ := h.params
  have hhab := h.hab; have hhb := h.hb
  have hi' : i < (stringTemplate w).nP := hP ▸ hi
  obtain ⟨β, rfl⟩ := ((stringTemplate w).mem_pSet_iff hi').1 hx
  rw [(stringTemplate w).degree_pair (ha ▸ h.ha2) (by omega) (by omega)]
  have hk0 : (univ.filter (fun j : Fin (stringTemplate w).nP ↦
      (stringTemplate w).pairK22 ⟨i, hi'⟩ j = true)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro j _; simp [stringTemplate_pairK22]
  have hs0 : (univ.filter (fun s : Fin (stringTemplate w).nS ↦
      (stringTemplate w).singPair s ⟨i, hi'⟩ = true)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro s; exfalso; have := s.2; omega
  have hint_i : (stringTemplate w).internalEdge ⟨i, hi'⟩ = (sym i).internalAt i N := by
    simpa [LRTemplate.intr_eq_dite, hi'] using hintr i hi
  rw [hk0, hs0, hint_i]
  dsimp only []
  split_ifs <;> omega

/-- Reusable specification of an odd-order (`nS = 1`) long-refinement string `w` with unique
singleton letter at index `i_s < N`. -/
structure OddStringSpec (w : List LRSymbol) (N a b i_s : ℕ) (sym : ℕ → LRSymbol) : Prop where
  len_eq : w.length = N
  getElem?_eq : ∀ i < N, w[i]? = some (sym i)
  ha2 : 2 ≤ a
  hab : a < b
  hb : b < N
  his : i_s < N
  sym_zero : sym 0 = .S
  sym_no_S : ∀ i, 0 < i → i < N → sym i ≠ .S
  sym_a : (sym a).isX = true
  sym_b : (sym b).isX = true
  sym_no_X : ∀ i < N, i ≠ a → i ≠ b → (sym i).isX = false
  sym_sing : (sym i_s).hasSing = true
  sym_no_sing : ∀ i < N, i ≠ i_s → (sym i).hasSing = false

theorem OddStringSpec.getElem_eq {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) (i : ℕ) (hi : i < N) :
    w[i]'(h.len_eq ▸ hi) = sym i :=
  Option.some.inj ((List.getElem?_eq_getElem (h.len_eq ▸ hi)).symm.trans (h.getElem?_eq i hi))

theorem OddStringSpec.lrStringXPositions_eq {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) :
    lrStringXPositions w = [a, b] := by
  simp only [lrStringXPositions_eq_filter]
  rw [h.len_eq]
  have hcongr : List.filter (fun i ↦ match w[i]? with | some c => c.isX | none => false)
      (List.range N) = List.filter (fun i ↦ (sym i).isX) (List.range N) :=
    List.filter_congr fun i hi ↦ by
      rw [List.mem_range] at hi
      rw [List.getElem?_eq_getElem (h.len_eq ▸ hi), h.getElem_eq i hi]
  exact hcongr.trans (filter_range_eq_pair h.hab h.hb h.sym_a h.sym_b h.sym_no_X)

theorem OddStringSpec.any_hasSing_eq_true {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) :
    w.any LRSymbol.hasSing = true :=
  List.any_eq_true.2 ⟨w[i_s]'(h.len_eq ▸ h.his), List.getElem_mem _,
    by rw [h.getElem_eq i_s h.his, h.sym_sing]⟩

theorem OddStringSpec.valid {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) :
    ValidLRString w := by
  refine ⟨by have := h.ha2; have := h.hab; have := h.hb; rw [h.len_eq]; omega, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < N := by have := h.ha2; have := h.hab; have := h.hb; omega
    rw [List.getElem?_eq_getElem (h.len_eq ▸ h0), h.getElem_eq 0 h0, h.sym_zero]
  · intro i hi0 hi
    have hiN : i < N := h.len_eq ▸ hi
    rw [List.getElem?_eq_getElem hi, h.getElem_eq i hiN]
    simpa using h.sym_no_S i hi0 hiN
  · rw [h.lrStringXPositions_eq]; rfl
  · refine length_filter_le_one_of_unique LRSymbol.hasSing w fun i j hi hj pi pj ↦ ?_
    have hiN : i < N := h.len_eq ▸ hi
    have hjN : j < N := h.len_eq ▸ hj
    rw [h.getElem_eq i hiN] at pi
    rw [h.getElem_eq j hjN] at pj
    have ei : i = i_s := by by_contra hne; rw [h.sym_no_sing i hiN hne] at pi; cases pi
    have ej : j = i_s := by by_contra hne; rw [h.sym_no_sing j hjN hne] at pj; cases pj
    exact ei.trans ej.symm

theorem OddStringSpec.params {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) :
    (stringTemplate w).nP = N ∧
    (stringTemplate w).nS = 1 ∧
    (stringTemplate w).a = a ∧
    (stringTemplate w).b = b ∧
    (∀ i < N, (stringTemplate w).intr i = (sym i).internalAt i N) ∧
    (∀ i j, (stringTemplate w).k22 i j = false) ∧
    (∀ s i, i < N → (stringTemplate w).sp s i = decide (i = i_s)) := by
  refine ⟨h.len_eq, by simp [stringTemplate_nS, h.any_hasSing_eq_true],
    by simp [stringTemplate_a, h.lrStringXPositions_eq],
    by simp [stringTemplate_b, h.lrStringXPositions_eq], fun i hi ↦ ?_,
    fun i j ↦ by
      simp only [LRTemplate.k22_eq_dite, stringTemplate_pairK22, dite_eq_ite, ite_self],
    fun s i hi ↦ ?_⟩
  · have hiP : i < (stringTemplate w).nP := by rw [stringTemplate_nP]; exact h.len_eq ▸ hi
    simp only [LRTemplate.intr_eq_dite, hiP, ↓reduceDIte, stringTemplate_internalEdge]
    change (w[i]'(h.len_eq ▸ hi)).internalAt i w.length = _
    rw [h.getElem_eq i hi, h.len_eq]
  · have hiP : i < (stringTemplate w).nP := by rw [stringTemplate_nP]; exact h.len_eq ▸ hi
    simp only [LRTemplate.sp_eq_dite, hiP, ↓reduceDIte, stringTemplate_singPair]
    change (w[i]'(h.len_eq ▸ hi)).hasSing = _
    rw [h.getElem_eq i hi]
    by_cases he : i = i_s
    · subst he; simp [h.sym_sing]
    · simp [h.sym_no_sing i hi he, he]

theorem OddStringSpec.degree_sing {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) (s : Fin (stringTemplate w).nS) :
    (stringGraph w).degree (.inr s) = 2 := by
  obtain ⟨hP, _, ha, hb, _, _, hsp⟩ := h.params
  have hhab := h.hab
  rw [(stringTemplate w).degree_sing (ha ▸ h.ha2) (by omega)]
  have hse0 : (univ.filter (fun s' : Fin (stringTemplate w).nS ↦
      (stringTemplate w).singEdge s s' = true)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro s' _; simp [stringTemplate_singEdge]
  have hsp1 : (univ.filter (fun j : Fin (stringTemplate w).nP ↦
      (stringTemplate w).singPair s j = true)).card = 1 := by
    refine card_eq_one.2 ⟨⟨i_s, hP ▸ h.his⟩, ?_⟩
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hjN : j.1 < N := hP ▸ j.2
    have hspj := hsp s j.1 hjN
    simp only [LRTemplate.sp_eq_dite, j.2, ↓reduceDIte] at hspj
    rw [hspj, decide_eq_true_eq]
    exact ⟨fun e ↦ Fin.ext e, fun e ↦ congrArg Fin.val e⟩
  rw [hsp1, hse0]

theorem OddStringSpec.degree_pSet {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (h : OddStringSpec w N a b i_s sym) {i : ℕ} (hi : i < N)
    {x : LRVertex (stringTemplate w)} (hx : x ∈ (stringTemplate w).pSet i) :
    (stringGraph w).degree x =
      ((sym i).internalAt i N).toNat + (if 0 < i then 1 else 0) +
        (if i + 1 < N then 1 else 0) + (if i = 0 then 2 else if i = a ∨ i = b then 1 else 0) +
        (if i = i_s then 1 else 0) := by
  obtain ⟨hP, hS, ha, hb, hintr, _, hsp⟩ := h.params
  have hhab := h.hab; have hhb := h.hb
  have hi' : i < (stringTemplate w).nP := hP ▸ hi
  obtain ⟨β, rfl⟩ := ((stringTemplate w).mem_pSet_iff hi').1 hx
  rw [(stringTemplate w).degree_pair (ha ▸ h.ha2) (by omega) (by omega)]
  have hk0 : (univ.filter (fun j : Fin (stringTemplate w).nP ↦
      (stringTemplate w).pairK22 ⟨i, hi'⟩ j = true)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro j _; simp [stringTemplate_pairK22]
  let s0 : Fin (stringTemplate w).nS := ⟨0, by omega⟩
  have hs_card : (univ.filter (fun s : Fin (stringTemplate w).nS ↦
      (stringTemplate w).singPair s ⟨i, hi'⟩ = true)).card = if i = i_s then 1 else 0 := by
    have hspi := hsp s0 i hi
    simp only [LRTemplate.sp_eq_dite, hi', ↓reduceDIte] at hspi
    by_cases he : i = i_s
    · subst he
      simp only [↓reduceIte]
      have hspi_t : (stringTemplate w).singPair s0 ⟨i, hi'⟩ = true := by rw [hspi]; simp
      have hf : univ.filter (fun s : Fin (stringTemplate w).nS ↦
          (stringTemplate w).singPair s ⟨i, hi'⟩ = true) = {s0} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hspi_t⟩,
          fun s _ ↦ Fin.ext (by have := s.2; dsimp [s0]; omega)⟩
      rw [hf, card_singleton]
    · simp only [he, ↓reduceIte]
      have hspi_f : (stringTemplate w).singPair s0 ⟨i, hi'⟩ = false := by rw [hspi]; simp [he]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s _
      have hs_eq : s = s0 := Fin.ext (by have := s.2; dsimp [s0]; omega)
      subst hs_eq; simp [hspi_f]
  have hint_i : (stringTemplate w).internalEdge ⟨i, hi'⟩ = (sym i).internalAt i N := by
    simpa [LRTemplate.intr_eq_dite, hi'] using hintr i hi
  rw [hk0, hs_card, hint_i]
  dsimp only []
  split_ifs <;> omega

/-! ### Four Group-A peel-and-init runners (`Even23`, `Odd23`, `Deg34Col1`, `Deg34Col2`) -/

private lemma even23_groupA_peel {w : List LRSymbol} {N a b L : ℕ} {sym : ℕ → LRSymbol}
    (h : EvenStringSpec w N a b sym)
    (hell_gt : L < (stringTemplate w).ell)
    (hc_ge : L + 2 ≤ (stringTemplate w).a - (stringTemplate w).ell)
    (h_sym : ∀ i < N,
      (i = 0 → sym i = .S) ∧
      ((i = a - (N - 1 - b) - 1 ∨ i = a - (N - 1 - b) ∨ i = N - 1) → sym i = .d0) ∧
      ((i = a ∨ i = b) → sym i = .X) ∧
      (i ≠ 0 → i ≠ a - (N - 1 - b) - 1 → i ≠ a - (N - 1 - b) → i ≠ a → i ≠ b →
        i ≠ N - 1 → sym i = .d1)) :
    let T := stringTemplate w
    let c := T.a - T.ell
    degreeSet T.toGraph = {2, 3} ∧
    CRStepState T.toGraph (1 + 0 + L) (T.c6 c c L) (T.remSet 0 (L + 1)) ∧
    colorPartition T.toGraph (1 + 0 + L) = T.peelPart 0 L ∧
    (∀ i < T.nP, T.intr i = decide (i ≠ 0 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ T.a ∧ i ≠ T.b)) := by
  dsimp only []
  obtain ⟨c, hc_def⟩ : ∃ c, c = (stringTemplate w).a - (stringTemplate w).ell := ⟨_, rfl⟩
  rw [← hc_def] at hc_ge ⊢
  obtain ⟨hP, hS, ha, hb, hintr, hk22⟩ := h.params
  have ha2 : 2 ≤ (stringTemplate w).a := ha ▸ h.ha2
  have hhab := h.hab; have hhb := h.hb
  have hab : (stringTemplate w).a < (stringTemplate w).b := by omega
  have hbP : (stringTemplate w).b < (stringTemplate w).nP := by omega
  have hell_eq : (stringTemplate w).ell = N - 1 - b := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_eq : c = a - (N - 1 - b) := by omega
  have hintr_iff : ∀ i < (stringTemplate w).nP,
      (stringTemplate w).intr i =
        decide (i ≠ 0 ∧ i ≠ c - 1 ∧ i ≠ c ∧ i ≠ (stringTemplate w).a ∧
          i ≠ (stringTemplate w).b) := by
    intro i hi; have hiN : i < N := hP ▸ hi; rw [hintr i hiN]
    obtain ⟨s0, sd0, sX, sd1⟩ := h_sym i hiN
    by_cases h0 : i = 0
    · rw [s0 h0]
      simp only [LRSymbol.internalAt_eq_cases]; symm; rw [decide_eq_false_iff_not]; omega
    · by_cases hc1 : i = c - 1
      · rw [sd0 (Or.inl (by omega))]
        simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_decide]; omega
      · by_cases hc0 : i = c
        · rw [sd0 (Or.inr (Or.inl (by omega)))]; simp only [LRSymbol.internalAt_eq_cases]
          rw [decide_eq_decide]; omega
        · by_cases hia : i = (stringTemplate w).a
          · rw [sX (Or.inl (by omega))]; simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_decide]; omega
          · by_cases hib : i = (stringTemplate w).b
            · rw [sX (Or.inr (by omega))]; simp only [LRSymbol.internalAt_eq_cases]
              rw [decide_eq_decide]; omega
            · by_cases hiend : i = N - 1
              · rw [sd0 (Or.inr (Or.inr hiend))]; simp only [LRSymbol.internalAt_eq_cases]
                rw [decide_eq_decide]; omega
              · rw [sd1 h0 (by omega) (by omega) (by omega) (by omega) hiend]
                simp only [LRSymbol.internalAt_eq_cases]; symm; rw [decide_eq_true_eq]; omega
  have hdeg2 : ∀ x ∈ (stringTemplate w).c6 c c 0, (stringGraph w).degree x = 2 := by
    intro x hx
    simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero, mem_union] at hx
    rcases hx with h1 | h2 | h3
    · rw [h.degree_pSet (by omega) h1, (h_sym _ (by omega)).2.1 (Or.inl (by omega))]
      simp only [LRSymbol.internalAt_eq_cases, toNat_decide]; split_ifs <;> omega
    · rw [h.degree_pSet (by omega) h2, (h_sym _ (by omega)).2.1 (Or.inr (Or.inl (by omega)))]
      simp only [LRSymbol.internalAt_eq_cases, toNat_decide]; split_ifs <;> omega
    · rw [h.degree_pSet (by omega) h3, (h_sym _ (by omega)).2.1 (Or.inr (Or.inr (by omega)))]
      simp only [LRSymbol.internalAt_eq_cases, toNat_decide]; split_ifs <;> omega
  have hdeg3 : ∀ x ∈ (stringTemplate w).remSet 0 1, (stringGraph w).degree x = 3 := by
    intro x hx
    simp only [LRTemplate.remSet_eq_biUnion, Nat.sub_zero, mem_biUnion, mem_filter, mem_range,
      ← hc_def] at hx
    obtain ⟨i, ⟨hi, hcond⟩, hxi⟩ := hx
    have hiN : i < N := hP ▸ hi
    rw [h.degree_pSet hiN hxi]
    obtain ⟨s0, _, sX, sd1⟩ := h_sym i hiN
    by_cases h0 : i = 0
    · rw [s0 h0]; simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_false]; split_ifs <;> omega
    · by_cases hia : i = a
      · rw [sX (Or.inl hia)]; simp only [LRSymbol.internalAt_eq_cases,
        toNat_decide]; split_ifs <;> omega
      · by_cases hib : i = b
        · rw [sX (Or.inr hib)]; simp only [LRSymbol.internalAt_eq_cases,
          toNat_decide]; split_ifs <;> omega
        · rw [sd1 h0 (by omega) (by omega) hia hib (by omega)]
          simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_true]; split_ifs <;> omega
  obtain ⟨hd_set, hs1, hπ1⟩ := (stringTemplate w).init_peel_t0 ha2 hab hbP hS (by omega) (by omega)
    (hc_def ▸ hdeg2) hdeg3
  obtain ⟨hsL, hπL⟩ := (stringTemplate w).peel_c6_chain ha2 hab hbP 0 L (Or.inl rfl) (by omega)
    (by omega) hell_gt (fun _ _ i _ j _ _ ↦ hk22 i j)
    (fun m hm ↦ by
      have _ := hell_eq; have _ := hc_eq; have _ := hP; have _ := ha; have _ := hb
      by_cases hm0 : m = 0
      · left; refine ⟨rfl, hm0, ?_, ?_, ?_⟩ <;> rw [hintr_iff _ (by omega)] <;> simp <;> omega
      · right; refine ⟨Or.inr (by omega), ?_, ?_⟩ <;>
          rw [hintr_iff _ (by omega), hintr_iff _ (by omega)] <;>
          simp only [decide_eq_decide] <;> omega)
    (by simp) hs1 hπ1
  exact ⟨hd_set, by simpa only [Nat.sub_zero, ← hc_def] using hsL, hπL, hintr_iff⟩

private lemma odd23_groupA_peel {w : List LRSymbol} {N a b L : ℕ} {sym : ℕ → LRSymbol}
    (h : OddStringSpec w N a b (N - 1) sym)
    (hell_gt : L < (stringTemplate w).ell)
    (hd_ge : L + 2 ≤ (stringTemplate w).a - (stringTemplate w).ell - 1)
    (h_sym : ∀ i < N,
      (i = 0 → sym i = .S) ∧
      (i = a - (N - 1 - b) - 1 → sym i = .d0) ∧
      ((i = a ∨ i = b) → sym i = .X) ∧
      (i = N - 1 → sym i = .d1_2) ∧
      (i ≠ 0 → i ≠ a - (N - 1 - b) - 1 → i ≠ a → i ≠ b → i ≠ N - 1 → sym i = .d1)) :
    let T := stringTemplate w
    let c := T.a - T.ell
    degreeSet T.toGraph = {2, 3} ∧
    CRStepState T.toGraph (1 + 1 + L) (T.c6 (c - 1) c L) (T.remSet 1 (L + 1)) ∧
    colorPartition T.toGraph (1 + 1 + L) = T.peelPart 1 L ∧
    (∀ i < T.nP, T.intr i = decide (i ≠ 0 ∧ i ≠ c - 1 ∧ i ≠ T.a ∧ i ≠ T.b)) := by
  dsimp only []
  obtain ⟨c, hc_def⟩ : ∃ c, c = (stringTemplate w).a - (stringTemplate w).ell := ⟨_, rfl⟩
  rw [← hc_def] at hd_ge ⊢
  obtain ⟨hP, hS, ha, hb, hintr, hk22, hsp⟩ := h.params
  have ha2 : 2 ≤ (stringTemplate w).a := ha ▸ h.ha2
  have hhab := h.hab; have hhb := h.hb
  have hab : (stringTemplate w).a < (stringTemplate w).b := by omega
  have hbP : (stringTemplate w).b < (stringTemplate w).nP := by omega
  have hell_eq : (stringTemplate w).ell = N - 1 - b := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_eq : c = a - (N - 1 - b) := by omega
  let s0 : Fin (stringTemplate w).nS := ⟨0, by omega⟩
  have hintr_iff : ∀ i < (stringTemplate w).nP,
      (stringTemplate w).intr i =
        decide (i ≠ 0 ∧ i ≠ c - 1 ∧ i ≠ (stringTemplate w).a ∧ i ≠ (stringTemplate w).b) := by
    intro i hi; have hiN : i < N := hP ▸ hi; rw [hintr i hiN]
    obtain ⟨fS, fd0, fX, fd12, fd1⟩ := h_sym i hiN
    by_cases h0 : i = 0
    · rw [fS h0]
      simp only [LRSymbol.internalAt_eq_cases]; symm; rw [decide_eq_false_iff_not]; omega
    · by_cases hc1 : i = c - 1
      · rw [fd0 (by omega)]; simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_decide]; omega
      · by_cases hia : i = (stringTemplate w).a
        · rw [fX (Or.inl (by omega))]; simp only [LRSymbol.internalAt_eq_cases]
          rw [decide_eq_decide]; omega
        · by_cases hib : i = (stringTemplate w).b
          · rw [fX (Or.inr (by omega))]; simp only [LRSymbol.internalAt_eq_cases]
            rw [decide_eq_decide]; omega
          · by_cases hiend : i = N - 1
            · rw [fd12 hiend]
              simp only [LRSymbol.internalAt_eq_cases]; rw [decide_eq_decide]; omega
            · rw [fd1 h0 (by omega) (by omega) (by omega) hiend]
              simp only [LRSymbol.internalAt_eq_cases]; symm; rw [decide_eq_true_eq]; omega
  have hdegM : ∀ x ∈ (stringTemplate w).pSet (c - 1) ∪ (stringTemplate w).singSet s0,
      (stringGraph w).degree x = 2 := by
    intro x hx
    rcases mem_union.1 hx with h1 | h2
    · rw [h.degree_pSet (by omega) h1, (h_sym _ (by omega)).2.1 (by omega)]
      simp only [LRSymbol.internalAt_eq_cases, toNat_decide]; split_ifs <;> omega
    · rw [mem_singleton.1 h2]; exact h.degree_sing s0
  have hdegR : ∀ x ∈ (stringTemplate w).remSet 1 0, (stringGraph w).degree x = 3 := by
    intro x hx
    simp only [LRTemplate.remSet_eq_biUnion, Nat.add_zero, mem_biUnion, mem_filter, mem_range,
      ← hc_def] at hx
    obtain ⟨i, ⟨hi, hcond⟩, hxi⟩ := hx
    have hiN : i < N := hP ▸ hi
    rw [h.degree_pSet hiN hxi]
    obtain ⟨fS, _, fX, fd12, fd1⟩ := h_sym i hiN
    by_cases h0 : i = 0
    · rw [fS h0]; simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_false]; split_ifs <;> omega
    · by_cases hia : i = a
      · rw [fX (Or.inl hia)]; simp only [LRSymbol.internalAt_eq_cases,
        toNat_decide]; split_ifs <;> omega
      · by_cases hib : i = b
        · rw [fX (Or.inr hib)]; simp only [LRSymbol.internalAt_eq_cases,
          toNat_decide]; split_ifs <;> omega
        · by_cases hiend : i = N - 1
          · rw [fd12 hiend]; simp only [LRSymbol.internalAt_eq_cases,
            toNat_decide]; split_ifs <;> omega
          · rw [fd1 h0 (by omega) hia hib hiend]
            simp only [LRSymbol.internalAt_eq_cases, Bool.toNat_true]; split_ifs <;> omega
  obtain ⟨hd_set, hs2, hπ2⟩ := (stringTemplate w).init_peel_t1 ha2 hab hbP hS (by omega) (by omega)
    2 3 (by decide) (hc_def ▸ hdegM) hdegR
    (by simp only [← hc_def]; rw [hintr_iff _ (by omega), hsp _ _ (by omega)]
        simp only [decide_eq_decide]; omega)
    (by simp only [← hc_def]; rw [hsp _ _ (by omega), hsp _ _ (by omega)]
        simp only [decide_eq_decide]; omega)
    (by simp only [← hc_def]; rw [hsp _ _ (by omega), hsp _ _ (by omega)]
        apply decide_eq_not_decide; omega)
    (by simp only [← hc_def]; rw [hk22, hsp _ _ (by omega)]
        apply false_eq_decide; omega)
    (fun j _ _ ↦ hk22 _ _)
    (fun j hj _ _ _ hne ↦ by
      rw [hsp _ j (hP ▸ hj), decide_eq_false_iff_not]; omega)
  obtain ⟨hsL, hπL⟩ := (stringTemplate w).peel_c6_chain ha2 hab hbP 1 L (Or.inr rfl) (by omega)
    (by omega) hell_gt (fun _ _ i _ j _ _ ↦ hk22 i j)
    (fun m hm ↦ by
      have _ := hell_eq; have _ := hc_eq; have _ := hP; have _ := ha; have _ := hb
      refine Or.inr ⟨Or.inl rfl, ?_, ?_⟩ <;>
        (rw [hintr_iff _ (by omega), hintr_iff _ (by omega)]; simp only [decide_eq_decide]; omega))
    (fun s _ ↦ by
      have _ := hell_eq; have _ := hc_eq; have _ := hP; have _ := ha; have _ := hb
      refine ⟨by rw [hsp s _ (by omega), hsp s _ (by omega)]; simp only [decide_eq_decide]; omega,
        by rw [hsp s _ (by omega), hsp s _ (by omega)]; apply decide_eq_not_decide; omega,
        by rw [hk22, hsp s _ (by omega)]; apply false_eq_decide; omega,
        fun m hm1 hmL ↦ ⟨?_, ?_, ?_⟩⟩ <;>
        (rw [hsp s _ (by omega), decide_eq_false_iff_not]; omega))
    hs2 hπ2
  exact ⟨hd_set, by simpa only [← hc_def] using hsL, hπL, hintr_iff⟩

/-! ### Concrete Group-A `{2, 3}` string families (`evenLR23_2..4`, `oddLR23_2..4`) -/

/-- Explicit symbol lookup for `evenLR23_2 k`. -/
@[expose] def evenLR23_2_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = k + 1 ∨ i = k + 2 ∨ i = 3 * k + 6 then .d0
  else if i = 2 * k + 3 ∨ i = 2 * k + 5 then .X
  else .d1

theorem evenLR23_2_sym_eq_ite (k i : ℕ) :
    evenLR23_2_sym k i =
      if i = 0 then .S
      else if i = k + 1 ∨ i = k + 2 ∨ i = 3 * k + 6 then .d0
      else if i = 2 * k + 3 ∨ i = 2 * k + 5 then .X
      else .d1 := rfl

theorem evenLR23_2_wordSpec (k : ℕ) :
    EvenStringSpec (evenLR23_2 k) (3 * k + 7) (2 * k + 3) (2 * k + 5) (evenLR23_2_sym k) where
  len_eq := by simp [evenLR23_2_eq_word]; omega
  getElem?_eq i hi := by
    simp only [evenLR23_2_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_replicate_append (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals (dsimp only [evenLR23_2_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  sym_zero := by simp [evenLR23_2_sym]
  sym_no_S i hi0 hi := by
    dsimp [evenLR23_2_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [evenLR23_2_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [evenLR23_2_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [evenLR23_2_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi := by dsimp [evenLR23_2_sym]; split_ifs <;> rfl

theorem evenLR23_2_spec (k : ℕ) :
    ValidLRString (evenLR23_2 k) ∧
    IsLongRefinement (stringGraph (evenLR23_2 k)) ∧
    degreeSet (stringGraph (evenLR23_2 k)) = {2, 3} := by
  have hw := evenLR23_2_wordSpec k
  obtain ⟨hP, hS, ha, hb, _, hk22⟩ := hw.params
  have hell : (stringTemplate (evenLR23_2 k)).ell = k + 1 := by
    simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hd, hsL, hπL, hintr⟩ := even23_groupA_peel (L := k) hw (by omega) (by omega)
    (fun i hi ↦ by
      dsimp [evenLR23_2_sym]
      refine ⟨fun h ↦ by simp [h], fun h ↦ ?_, fun h ↦ ?_, fun h1 h2 h3 h4 h5 h6 ↦ ?_⟩ <;>
        (split_ifs <;> first | rfl | omega))
  refine ⟨hw.valid, (stringTemplate (evenLR23_2 k)).finish_core1 (by omega) (by omega) (by omega)
    0 k (Or.inl rfl) hS (by omega) hell (fun i _ j _ _ ↦ hk22 i j) ?_ (by simp) hsL hπL, hd⟩
  by_cases hk0 : k = 0
  · subst hk0; left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> (rw [hintr _ (by decide)]; decide)
  · right; refine ⟨Or.inr (by omega), ?_, ?_⟩ <;>
      rw [hintr _ (by omega), hintr _ (by omega)] <;> simp only [decide_eq_decide] <;> omega

/-- Explicit symbol lookup for `evenLR23_3 k`. -/
@[expose] def evenLR23_3_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = k + 3 ∨ i = k + 4 ∨ i = 3 * k + 7 then .d0
  else if i = 2 * k + 5 ∨ i = 2 * k + 6 then .X
  else .d1

theorem evenLR23_3_sym_eq_ite (k i : ℕ) :
    evenLR23_3_sym k i =
      if i = 0 then .S
      else if i = k + 3 ∨ i = k + 4 ∨ i = 3 * k + 7 then .d0
      else if i = 2 * k + 5 ∨ i = 2 * k + 6 then .X
      else .d1 := rfl

theorem evenLR23_3_wordSpec (k : ℕ) :
    EvenStringSpec (evenLR23_3 k) (3 * k + 8) (2 * k + 5) (2 * k + 6) (evenLR23_3_sym k) where
  len_eq := by simp [evenLR23_3_eq_word]; omega
  getElem?_eq i hi := by
    simp only [evenLR23_3_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_replicate_append (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals (dsimp only [evenLR23_3_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  sym_zero := by simp [evenLR23_3_sym]
  sym_no_S i hi0 hi := by
    dsimp [evenLR23_3_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [evenLR23_3_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [evenLR23_3_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [evenLR23_3_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi := by dsimp [evenLR23_3_sym]; split_ifs <;> rfl

theorem evenLR23_3_spec (k : ℕ) :
    ValidLRString (evenLR23_3 k) ∧
    IsLongRefinement (stringGraph (evenLR23_3 k)) ∧
    degreeSet (stringGraph (evenLR23_3 k)) = {2, 3} := by
  have hw := evenLR23_3_wordSpec k
  obtain ⟨hP, hS, ha, hb, _, hk22⟩ := hw.params
  have hell : (stringTemplate (evenLR23_3 k)).ell = k + 1 := by
    simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hd, hsL, hπL, hintr⟩ := even23_groupA_peel (L := k) hw (by omega) (by omega)
    (fun i hi ↦ by
      dsimp [evenLR23_3_sym]
      refine ⟨fun h ↦ by simp [h], fun h ↦ ?_, fun h ↦ ?_, fun h1 h2 h3 h4 h5 h6 ↦ ?_⟩ <;>
        (split_ifs <;> first | rfl | omega))
  refine ⟨hw.valid, (stringTemplate (evenLR23_3 k)).finish_core2 (by omega) (by omega) (by omega)
    0 k (Or.inl rfl) hS (by omega) hell
    (by rw [hintr 0 (by omega)]; simp)
    (by rw [hintr 1 (by omega)]; simp only [decide_eq_true_eq]; omega)
    (fun i _ j _ _ ↦ hk22 i j) ?_ (by simp) hsL hπL, hd⟩
  by_cases hk0 : k = 0
  · subst hk0; left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> (rw [hintr _ (by decide)]; decide)
  · right; refine ⟨Or.inr (by omega), ?_, ?_⟩ <;>
      rw [hintr _ (by omega), hintr _ (by omega)] <;> simp only [decide_eq_decide] <;> omega

/-- Explicit symbol lookup for `evenLR23_4 k`. -/
@[expose] def evenLR23_4_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = k + 1 ∨ i = k + 2 ∨ i = 3 * k + 7 then .d0
  else if i = 2 * k + 4 ∨ i = 2 * k + 5 then .X
  else .d1

theorem evenLR23_4_sym_eq_ite (k i : ℕ) :
    evenLR23_4_sym k i =
      if i = 0 then .S
      else if i = k + 1 ∨ i = k + 2 ∨ i = 3 * k + 7 then .d0
      else if i = 2 * k + 4 ∨ i = 2 * k + 5 then .X
      else .d1 := rfl

theorem evenLR23_4_wordSpec (k : ℕ) :
    EvenStringSpec (evenLR23_4 k) (3 * k + 8) (2 * k + 4) (2 * k + 5) (evenLR23_4_sym k) where
  len_eq := by simp [evenLR23_4_eq_word]; omega
  getElem?_eq i hi := by
    simp only [evenLR23_4_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_replicate_append (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals (dsimp only [evenLR23_4_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  sym_zero := by simp [evenLR23_4_sym]
  sym_no_S i hi0 hi := by
    dsimp [evenLR23_4_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [evenLR23_4_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [evenLR23_4_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [evenLR23_4_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi := by dsimp [evenLR23_4_sym]; split_ifs <;> rfl

theorem evenLR23_4_spec (k : ℕ) :
    ValidLRString (evenLR23_4 k) ∧
    IsLongRefinement (stringGraph (evenLR23_4 k)) ∧
    degreeSet (stringGraph (evenLR23_4 k)) = {2, 3} := by
  have hw := evenLR23_4_wordSpec k
  obtain ⟨hP, hS, ha, hb, _, hk22⟩ := hw.params
  have hell : (stringTemplate (evenLR23_4 k)).ell = k + 2 := by
    simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hd, hsL, hπL, hintr⟩ := even23_groupA_peel (L := k) hw (by omega) (by omega)
    (fun i hi ↦ by
      dsimp [evenLR23_4_sym]
      refine ⟨fun h ↦ by simp [h], fun h ↦ ?_, fun h ↦ ?_, fun h1 h2 h3 h4 h5 h6 ↦ ?_⟩ <;>
        (split_ifs <;> first | rfl | omega))
  refine ⟨hw.valid, (stringTemplate (evenLR23_4 k)).finish_core3 (by omega) (by omega) (by omega)
    0 k (Or.inl rfl) hS (by omega) hell
    (by rw [hintr _ (by omega)]; simp only [decide_eq_false_iff_not]; omega)
    (by rw [hintr _ (by omega)]; simp only [decide_eq_false_iff_not]; omega)
    (fun i _ j _ _ ↦ hk22 i j) ?_ (by simp) hsL hπL, hd⟩
  by_cases hk0 : k = 0
  · subst hk0; left; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> (rw [hintr _ (by decide)]; decide)
  · right; refine ⟨Or.inr (by omega), ?_, ?_⟩ <;>
      rw [hintr _ (by omega), hintr _ (by omega)] <;> simp only [decide_eq_decide] <;> omega

/-- Explicit symbol lookup for `oddLR23_2 k`. -/
@[expose] def oddLR23_2_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = k + 2 then .d0
  else if i = 2 * k + 4 ∨ i = 2 * k + 6 then .X
  else if i = 3 * k + 7 then .d1_2
  else .d1

theorem oddLR23_2_sym_eq_ite (k i : ℕ) :
    oddLR23_2_sym k i =
      if i = 0 then .S
      else if i = k + 2 then .d0
      else if i = 2 * k + 4 ∨ i = 2 * k + 6 then .X
      else if i = 3 * k + 7 then .d1_2
      else .d1 := rfl

theorem oddLR23_2_wordSpec (k : ℕ) :
    OddStringSpec (oddLR23_2 k) (3 * k + 8) (2 * k + 4) (2 * k + 6) (3 * k + 7)
      (oddLR23_2_sym k) where
  len_eq := by simp [oddLR23_2_eq_word]; omega
  getElem?_eq i hi := by
    simp only [oddLR23_2_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_replicate_append (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals (dsimp only [oddLR23_2_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  his := by omega
  sym_zero := by simp [oddLR23_2_sym]
  sym_no_S i hi0 hi := by
    dsimp [oddLR23_2_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [oddLR23_2_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [oddLR23_2_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [oddLR23_2_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_sing := by simp only [oddLR23_2_sym,
    LRSymbol.hasSing_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi hne := by
    simp only [oddLR23_2_sym, LRSymbol.hasSing_eq_cases]; simp only [hne,
      ↓reduceIte]; split_ifs <;> rfl

private lemma odd23_groupA_setup {w : List LRSymbol} {N a b L : ℕ} {sym : ℕ → LRSymbol}
    (hw : OddStringSpec w N a b (N - 1) sym)
    (hell_gt : L < (stringTemplate w).ell)
    (hd_ge : L + 2 ≤ (stringTemplate w).a - (stringTemplate w).ell - 1)
    (h_sym : ∀ i, sym i =
      if i = 0 then .S
      else if i = a - (N - 1 - b) - 1 then .d0
      else if i = a ∨ i = b then .X
      else if i = N - 1 then .d1_2
      else .d1) :
    let T := stringTemplate w
    let c := T.a - T.ell
    degreeSet T.toGraph = {2, 3} ∧
    CRStepState T.toGraph (1 + 1 + L) (T.c6 (c - 1) c L) (T.remSet 1 (L + 1)) ∧
    colorPartition T.toGraph (1 + 1 + L) = T.peelPart 1 L ∧
    (∀ i < T.nP, T.intr i = decide (i ≠ 0 ∧ i ≠ c - 1 ∧ i ≠ T.a ∧ i ≠ T.b)) ∧
    (((1 : ℕ) = 0 ∧ L = 0 ∧ T.intr (c - 1) = false ∧
        T.intr c = false ∧ T.intr (T.nP - 1) = true) ∨
      (((1 : ℕ) = 1 ∨ 1 ≤ L) ∧ T.intr (c - 1 - 1 - L) = T.intr (c + L) ∧
        T.intr (T.nP - 1 - L) = T.intr (c + L))) ∧
    (∀ (s0 : Fin T.nS), (1 : ℕ) = 1 →
      T.intr c = T.intr (T.nP - 1) ∧
      T.sp s0 (c - 2) = T.sp s0 c ∧
      T.sp s0 (T.nP - 1) = !T.sp s0 c ∧
      T.k22 (c - 1) (T.nP - 1) = T.sp s0 c ∧
      (∀ i < T.nP, i ≠ c - 2 → i ≠ c - 1 → i ≠ c →
        i ≠ T.nP - 1 → T.sp s0 i = false)) := by
  dsimp only []
  obtain ⟨hP, _, ha, hb, _, hk22, hsp⟩ := hw.params
  have hhab := hw.hab; have hhb := hw.hb
  have hell_eq : (stringTemplate w).ell = N - 1 - b := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hd, hsL, hπL, hintr⟩ := odd23_groupA_peel (L := L) hw hell_gt hd_ge
    (fun i _ ↦ by
      rw [h_sym i]
      refine ⟨fun h ↦ by simp [h], fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
        fun h1 h2 h3 h4 h5 ↦ ?_⟩ <;> (split_ifs <;> first | rfl | omega))
  refine ⟨hd, hsL, hπL, hintr,
    Or.inr ⟨Or.inl rfl,
      by rw [hintr _ (by omega), hintr _ (by omega)]; simp only [decide_eq_decide]; omega,
      by rw [hintr _ (by omega), hintr _ (by omega)]; simp only [decide_eq_decide]; omega⟩,
    fun s _ ↦ ⟨by rw [hintr _ (by omega), hintr _ (by omega)]; simp only [decide_eq_decide]; omega,
      by rw [hsp s _ (by omega), hsp s _ (by omega)]; simp only [decide_eq_decide]; omega,
      by rw [hsp s _ (by omega), hsp s _ (by omega)]; apply decide_eq_not_decide; omega,
      by rw [hk22, hsp s _ (by omega)]; apply false_eq_decide; omega,
      fun i hi _ _ _ hne ↦ by rw [hsp s i (hP ▸ hi), decide_eq_false_iff_not]; omega⟩⟩

theorem oddLR23_2_spec (k : ℕ) :
    ValidLRString (oddLR23_2 k) ∧
    IsLongRefinement (stringGraph (oddLR23_2 k)) ∧
    degreeSet (stringGraph (oddLR23_2 k)) = {2, 3} := by
  have hw := oddLR23_2_wordSpec k
  obtain ⟨hP, hS, ha, hb, _, hk22, _⟩ := hw.params
  have hell : (stringTemplate (oddLR23_2 k)).ell = k + 1 := by
    simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hd, hsL, hπL, _, hL, hE⟩ := odd23_groupA_setup (L := k) hw (by omega) (by omega)
    (fun i ↦ by dsimp [oddLR23_2_sym]; split_ifs <;> first | rfl | omega)
  exact ⟨hw.valid, (stringTemplate (oddLR23_2 k)).finish_core1 (by omega) (by omega) (by omega)
    1 k (Or.inr rfl) hS (by omega) hell (fun i _ j _ _ ↦ hk22 i j) hL hE hsL hπL, hd⟩

/-- Explicit symbol lookup for `oddLR23_3 k`. -/
@[expose] def oddLR23_3_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = k + 4 then .d0
  else if i = 2 * k + 6 ∨ i = 2 * k + 7 then .X
  else if i = 3 * k + 8 then .d1_2
  else .d1

theorem oddLR23_3_sym_eq_ite (k i : ℕ) :
    oddLR23_3_sym k i =
      if i = 0 then .S
      else if i = k + 4 then .d0
      else if i = 2 * k + 6 ∨ i = 2 * k + 7 then .X
      else if i = 3 * k + 8 then .d1_2
      else .d1 := rfl

theorem oddLR23_3_wordSpec (k : ℕ) :
    OddStringSpec (oddLR23_3 k) (3 * k + 9) (2 * k + 6) (2 * k + 7) (3 * k + 8)
      (oddLR23_3_sym k) where
  len_eq := by simp [oddLR23_3_eq_word]; omega
  getElem?_eq i hi := by
    simp only [oddLR23_3_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_replicate_append (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals (dsimp only [oddLR23_3_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  his := by omega
  sym_zero := by simp [oddLR23_3_sym]
  sym_no_S i hi0 hi := by
    dsimp [oddLR23_3_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [oddLR23_3_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [oddLR23_3_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [oddLR23_3_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_sing := by simp only [oddLR23_3_sym,
    LRSymbol.hasSing_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi hne := by
    simp only [oddLR23_3_sym, LRSymbol.hasSing_eq_cases]; simp only [hne,
      ↓reduceIte]; split_ifs <;> rfl

theorem oddLR23_3_spec (k : ℕ) :
    ValidLRString (oddLR23_3 k) ∧
    IsLongRefinement (stringGraph (oddLR23_3 k)) ∧
    degreeSet (stringGraph (oddLR23_3 k)) = {2, 3} := by
  have hw := oddLR23_3_wordSpec k
  obtain ⟨hP, hS, ha, hb, _, hk22, _⟩ := hw.params
  have hell : (stringTemplate (oddLR23_3 k)).ell = k + 1 := by
    simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hd, hsL, hπL, hintr, hL, hE⟩ := odd23_groupA_setup (L := k) hw (by omega) (by omega)
    (fun i ↦ by dsimp [oddLR23_3_sym]; split_ifs <;> first | rfl | omega)
  exact ⟨hw.valid, (stringTemplate (oddLR23_3 k)).finish_core2 (by omega) (by omega) (by omega)
    1 k (Or.inr rfl) hS (by omega) hell
    (by rw [hintr 0 (by omega)]; simp)
    (by rw [hintr 1 (by omega)]; simp only [decide_eq_true_eq]; omega)
    (fun i _ j _ _ ↦ hk22 i j) hL hE hsL hπL, hd⟩

/-- Explicit symbol lookup for `oddLR23_4 k`. -/
@[expose] def oddLR23_4_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = k + 1 then .d0
  else if i = 2 * k + 3 ∨ i = 2 * k + 4 then .X
  else if i = 3 * k + 5 then .d1_2
  else .d1

theorem oddLR23_4_sym_eq_ite (k i : ℕ) :
    oddLR23_4_sym k i =
      if i = 0 then .S
      else if i = k + 1 then .d0
      else if i = 2 * k + 3 ∨ i = 2 * k + 4 then .X
      else if i = 3 * k + 5 then .d1_2
      else .d1 := rfl

theorem oddLR23_4_wordSpec (k : ℕ) :
    OddStringSpec (oddLR23_4 k) (3 * k + 6) (2 * k + 3) (2 * k + 4) (3 * k + 5)
      (oddLR23_4_sym k) where
  len_eq := by simp [oddLR23_4_eq_word]; omega
  getElem?_eq i hi := by
    simp only [oddLR23_4_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_replicate_append (fun _ ↦ ?_) (fun _ ↦ ?_)
    all_goals (dsimp only [oddLR23_4_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  his := by omega
  sym_zero := by simp [oddLR23_4_sym]
  sym_no_S i hi0 hi := by
    dsimp [oddLR23_4_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [oddLR23_4_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [oddLR23_4_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [oddLR23_4_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_sing := by simp only [oddLR23_4_sym,
    LRSymbol.hasSing_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi hne := by
    simp only [oddLR23_4_sym, LRSymbol.hasSing_eq_cases]; simp only [hne,
      ↓reduceIte]; split_ifs <;> rfl

theorem oddLR23_4_spec :
    ∀ k : ℕ, ValidLRString (oddLR23_4 k) ∧
      IsLongRefinement (stringGraph (oddLR23_4 k)) ∧
      degreeSet (stringGraph (oddLR23_4 k)) = {2, 3}
  | 0 => ⟨(oddLR23_4_wordSpec 0).valid, oddLR23_4_0_spec.1, oddLR23_4_0_spec.2⟩
  | k + 1 => by
    have hw := oddLR23_4_wordSpec (k + 1)
    obtain ⟨hP, hS, ha, hb, _, hk22, _⟩ := hw.params
    have hell : (stringTemplate (oddLR23_4 (k + 1))).ell = k + 2 := by
      simp only [LRTemplate.ell_eq_sub]; omega
    obtain ⟨hd, hsL, hπL, hintr, hL, hE⟩ := odd23_groupA_setup (L := k) hw (by omega) (by omega)
      (fun i ↦ by dsimp [oddLR23_4_sym]; split_ifs <;> first | rfl | omega)
    exact ⟨hw.valid, (stringTemplate (oddLR23_4 (k + 1))).finish_core3
      (by omega) (by omega) (by omega) 1 k (Or.inr rfl) hS (by omega) hell
      (by rw [hintr _ (by omega)]; simp only [decide_eq_false_iff_not]; omega)
      (by rw [hintr _ (by omega)]; simp only [decide_eq_false_iff_not]; omega)
      (fun i _ j _ _ ↦ hk22 i j) hL hE hsL hπL, hd⟩

end Papers.arxiv_2510_20802
