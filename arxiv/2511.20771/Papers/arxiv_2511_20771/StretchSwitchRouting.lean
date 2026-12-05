module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20771.StretchGadget
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Bubble-Sort Switch Routing & Path Subdivision in Stretch Gadgets

This module proves the lower-switch bubble-sort routing half of Lemma 11 (`lem:strfdiffoutfd`,
`main.tex:977-989, 1474-1486`):
* `rowIn`, `rowOut`, `bubbleMove`, `rowBubblePath`, `exists_bubbleMove_decomp`, and
  `exists_switch_routing`: for any `d ≥ 3` and permutation `π : Equiv.Perm (Fin d)`, the
  `w_{i, j, k}` switch network admits `d` vertex-disjoint directed paths routing
  `rowIn 1 slot` to `rowOut d (d - 1) (π slot)`.
* `subdiv_arc_by_path`: subdividing a single arc of an out-tree along a list of fresh vertices.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

/-! ### Part 1: Lower Bubble-Sort Switch Routing -/

section SwitchRouting

/-- Input vertex of row `i` (`1 ≤ i ≤ d - 1`) for wire `slot` (`0 ≤ slot < d`):
`w_{i, 1, 1}` for `slot = 0`, and `w_{i, slot, 2}` for `1 ≤ slot ≤ d - 1`. -/
@[expose] def rowIn (i slot : ℕ) : GadgetVert :=
  if slot = 0 then .w i 1 1 else .w i slot 2

/-- Conditional formula for `rowIn`. -/
theorem rowIn_eq_ite (i slot : ℕ) :
    rowIn i slot = if slot = 0 then .w i 1 1 else .w i slot 2 :=
  rfl

/-- `rowIn i 0 = .w i 1 1`. -/
theorem rowIn_zero (i : ℕ) : rowIn i 0 = .w i 1 1 :=
  rfl

/-- For `slot ≠ 0`, `rowIn i slot = .w i slot 2`. -/
theorem rowIn_of_ne_zero {i slot : ℕ} (h : slot ≠ 0) : rowIn i slot = .w i slot 2 :=
  ite_eq_right_iff.mpr fun h0 => absurd h0 h

/-- Output vertex of row `i` (`1 ≤ i ≤ d - 1`) for wire `slot` (`0 ≤ slot < d`):
`w_{i, slot + 1, 3}` for `slot < d - 1`, and `w_{i, d - 1, 4}` for `slot = d - 1`. -/
@[expose] def rowOut (d i slot : ℕ) : GadgetVert :=
  if slot < d - 1 then .w i (slot + 1) 3 else .w i (d - 1) 4

/-- `rowIn i slot` is a valid gadget vertex for `1 ≤ i ≤ d - 1` and `slot < d`. -/
theorem rowIn_valid {d i slot : ℕ} (hd : 3 ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ d - 1) (hs : slot < d) :
    IsGadgetVert d (rowIn i slot) := by
  unfold rowIn; split_ifs <;> (simp only [isGadgetVert_w]; omega)

/-- `rowOut d i slot` is a valid gadget vertex for `1 ≤ i ≤ d - 1` and `slot < d`. -/
theorem rowOut_valid {d i slot : ℕ} (_hd : 3 ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ d - 1)
    (_hs : slot < d) : IsGadgetVert d (rowOut d i slot) := by
  unfold rowOut; split_ifs <;> (simp only [isGadgetVert_w]; omega)

/-- Inter-row arc `(rowOut d i slot, rowIn (i + 1) slot)` exists in `stretchSucc` for
`i < d - 1`. -/
theorem rowOut_to_next_rowIn {d i slot : ℕ} (hd : 3 ≤ d) (hi1 : 1 ≤ i) (hi2 : i < d - 1)
    (hs : slot < d) :
    Sum.inl (rowIn (i + 1) slot) ∈ stretchSucc d hd (.inr (rowOut d i slot)) := by
  unfold rowOut rowIn
  by_cases h0 : slot = 0
  · subst h0
    have hlt : 0 < d - 1 := by omega
    simp only [hlt, ↓reduceIte, stretchSucc_w]
    simp [hi2]
  · by_cases hlt : slot < d - 1
    · simp only [hlt, h0, ↓reduceIte, stretchSucc_w]
      simp [h0, hi2]
    · simp only [hlt, h0, ↓reduceIte, stretchSucc_w]
      have h4 : slot = d - 1 := by omega
      simp [hi2, h4]

/-- Final exit arc `(rowOut d (d - 1) m.1, inr m)` exists in `stretchSucc`. -/
theorem rowOut_to_child {d : ℕ} (hd : 3 ≤ d) (m : Fin d) :
    Sum.inr m ∈ stretchSucc d hd (.inr (rowOut d (d - 1) m.1)) := by
  unfold rowOut
  by_cases hlt : m.1 < d - 1
  · simp only [hlt, ↓reduceIte, stretchSucc_w]
    have h1 : ¬ (3 = 1 ∨ 3 = 2) := by omega
    have h2 : ¬ d - 1 < d - 1 := Nat.lt_irrefl _
    have h3 : m.1 + 1 - 1 < d := by omega
    simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, List.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
    omega
  · simp only [hlt, ↓reduceIte, stretchSucc_w]
    have h1 : ¬ (4 = 1 ∨ 4 = 2) := by omega
    have h2 : ¬ (4 = 3) := by omega
    have h3 : ¬ d - 1 < d - 1 := Nat.lt_irrefl _
    simp only [h1, h2, h3, ↓reduceIte, List.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
    omega

/-- A single bubble-move permutation: moves slot `m` rightwards to slot `t` (`m ≤ t < d`),
shifting slots `m + 1 .. t` left by `1` and fixing all other slots. -/
def bubbleMove {d : ℕ} (m t : ℕ) (hmt : m ≤ t) (ht : t < d) : Equiv.Perm (Fin d) where
  toFun s :=
    if h1 : s.1 < m then s
    else if h2 : s.1 = m then ⟨t, ht⟩
    else if h3 : s.1 ≤ t then ⟨s.1 - 1, by omega⟩
    else s
  invFun s :=
    if h1 : s.1 < m then s
    else if h2 : s.1 < t then ⟨s.1 + 1, by omega⟩
    else if h3 : s.1 = t then ⟨m, by omega⟩
    else s
  left_inv s := by
    ext
    dsimp only
    by_cases h1 : s.1 < m
    · simp [h1]
    · by_cases h2 : s.1 = m
      · have hlt : ¬ t < m := by omega
        simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
        simp [hlt]
      · by_cases h3 : s.1 ≤ t
        · have h1' : ¬ s.1 - 1 < m := by omega
          have h2' : s.1 - 1 < t := by omega
          simp [h1, h2, h3, h1', h2']; omega
        · have h2' : ¬ s.1 < t := by omega
          have h3' : ¬ s.1 = t := by omega
          simp [h1, h2, h3, h2', h3']
  right_inv s := by
    ext
    dsimp only
    by_cases h1 : s.1 < m
    · simp [h1]
    · by_cases h2 : s.1 < t
      · have h1' : ¬ s.1 + 1 < m := by omega
        have h2' : ¬ s.1 + 1 = m := by omega
        have h3' : s.1 + 1 ≤ t := by omega
        simp [h1, h2, h1', h2', h3']
      · by_cases h3 : s.1 = t
        · have h1' : ¬ m < m := Nat.lt_irrefl _
          simp only [h1, h2, ↓reduceDIte]; simp only [h3, ↓reduceDIte]
          simp only [h1', ↓reduceDIte]
        · have h2' : ¬ s.1 = m := by omega
          have h3' : ¬ s.1 ≤ t := by omega
          simp [h1, h2, h3, h2', h3']

/-- Helper: horizontal chain `[w i (a+1) 4, w i (a+2) 1, ..., w i b 4, w i (b+1) 1]`
connecting switch `a + 1` to switch `b + 1` inside row `i`. -/
private def rowChain (i : ℕ) : (j len : ℕ) → List GadgetVert
  | _, 0 => []
  | j, len + 1 => .w i j 4 :: .w i (j + 1) 1 :: rowChain i (j + 1) len

/-- Explicit directed path inside row `i` for wire `s : Fin d` under `bubbleMove m t` (`m ≤ t < d`).
Each path starts at `rowIn i s.1` and ends at `rowOut d i ((bubbleMove m t hmt ht s).1)`. -/
def rowBubblePath (d i m t : ℕ) (s : Fin d) : List GadgetVert :=
  if s.1 < m then
    if s.1 = 0 then [.w i 1 1, .w i 1 3]
    else [.w i s.1 2, .w i s.1 4, .w i (s.1 + 1) 1, .w i (s.1 + 1) 3]
  else if s.1 = m then
    if m = 0 then
      if t = d - 1 then .w i 1 1 :: rowChain i 1 (d - 2) ++ [.w i (d - 1) 4]
      else .w i 1 1 :: rowChain i 1 t ++ [.w i (t + 1) 3]
    else
      if t = d - 1 then .w i m 2 :: rowChain i m (d - 1 - m) ++ [.w i (d - 1) 4]
      else .w i m 2 :: rowChain i m (t + 1 - m) ++ [.w i (t + 1) 3]
  else if s.1 ≤ t then
    [.w i s.1 2, .w i s.1 3]
  else
    if s.1 = d - 1 then [.w i (d - 1) 2, .w i (d - 1) 4]
    else [.w i s.1 2, .w i s.1 4, .w i (s.1 + 1) 1, .w i (s.1 + 1) 3]

/-- Adjacent elements of a gadget vertex list are connected by internal arcs of `stretchSucc`. -/
@[expose] def IsGadgetChain (d : ℕ) (hd : 3 ≤ d) : List GadgetVert → Prop
  | [] | [_] => True
  | a :: b :: t => Sum.inl b ∈ stretchSucc d hd (.inr a) ∧ IsGadgetChain d hd (b :: t)

/-- Append lemma for `IsGadgetChain`. -/
theorem isGadgetChain_append {d : ℕ} {hd : 3 ≤ d} {L₁ L₂ : List GadgetVert}
    (h1 : IsGadgetChain d hd L₁) (h2 : IsGadgetChain d hd L₂)
    (hlink : ∀ a b, L₁.getLast? = some a → L₂.head? = some b →
      Sum.inl b ∈ stretchSucc d hd (.inr a)) :
    IsGadgetChain d hd (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons y ys =>
        exact ⟨hlink x y rfl rfl, h2⟩
    | cons x' xs' =>
      exact ⟨h1.1, ih h1.2 fun a b ha hb => hlink a b (by simpa using ha) hb⟩

/-- Indexed arc extraction from `IsGadgetChain`. -/
theorem isGadgetChain_getElem {d : ℕ} {hd : 3 ≤ d} {L : List GadgetVert}
    (h : IsGadgetChain d hd L) (r : ℕ) (hr : r + 1 < L.length) :
    Sum.inl (L[r + 1]'hr) ∈ stretchSucc d hd (.inr (L[r]'(by omega))) := by
  induction L generalizing r with
  | nil => simp at hr
  | cons a rest ih =>
    cases rest with
    | nil => simp at hr
    | cons b tail =>
      rcases r with _ | r'
      · exact h.1
      · exact ih h.2 r' (by simpa using hr)

/-- A list of gadget vertices is a valid directed path in row `i` of `stretchSucc`. -/
@[expose] def IsRowPath (d i : ℕ) (hd : 3 ≤ d) (P : List GadgetVert) : Prop :=
  P ≠ [] ∧
  (∀ g ∈ P, IsGadgetVert d g ∧ ∃ j k, g = .w i j k) ∧
  IsGadgetChain d hd P

private theorem rowChain_mem {i j len : ℕ} {g : GadgetVert} :
    g ∈ rowChain i j len ↔
      ∃ r < len, g = .w i (j + r) 4 ∨ g = .w i (j + r + 1) 1 := by
  induction len generalizing j with
  | zero => simp [rowChain]
  | succ len ih =>
    simp only [rowChain, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨r, hr, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, Or.inl rfl⟩
      · exact ⟨0, Nat.zero_lt_succ _, Or.inr rfl⟩
      · refine ⟨r + 1, Nat.succ_lt_succ hr, ?_⟩
        rcases h with rfl | rfl
        · left; congr 1; omega
        · right; congr 1; omega
    · rintro ⟨r, hr, h⟩
      rcases r with _ | r'
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨r', Nat.lt_of_succ_lt_succ hr, ?_⟩)
        rcases h with rfl | rfl
        · left; congr 1; omega
        · right; congr 1; omega

private theorem rowChain_chain {d i j len : ℕ} (hd : 3 ≤ d) (_hi1 : 1 ≤ i) (_hi2 : i ≤ d - 1)
    (hj1 : 1 ≤ j) (hlen : j + len ≤ d - 1) (start : GadgetVert)
    (hstart : start = .w i j 1 ∨ start = .w i j 2)
    (finish : GadgetVert)
    (hfin : finish = .w i (j + len) 3 ∨ finish = .w i (j + len) 4) :
    IsGadgetChain d hd (start :: rowChain i j len ++ [finish]) := by
  induction len generalizing j start with
  | zero =>
    simp only [rowChain, List.cons_append, List.nil_append, IsGadgetChain, and_true]
    rcases hstart with rfl | rfl <;> rcases hfin with rfl | rfl <;> simp [stretchSucc_w]
  | succ len ih =>
    simp only [rowChain, List.cons_append, IsGadgetChain]
    refine ⟨?_, ?_, ?_⟩
    · rcases hstart with rfl | rfl <;> simp [stretchSucc_w]
    · simp only [stretchSucc_w]
      have h3 : j < d - 1 := by omega
      simp [h3]
    · have hfin' : finish = .w i ((j + 1) + len) 3 ∨ finish = .w i ((j + 1) + len) 4 := by
        simpa [Nat.add_assoc, Nat.add_comm 1 len] using hfin
      exact ih (by omega) (by omega) (.w i (j + 1) 1) (Or.inl rfl) hfin'

/-- Exact specification of `rowBubblePath`: for any `m ≤ t < d` and row `1 ≤ i ≤ d - 1`,
`rowBubblePath d i m t s` is a valid directed path inside row `i` from `rowIn i s.1` to
`rowOut d i ((bubbleMove m t hmt ht s).1)`, and the `d` paths for distinct `s₁ ≠ s₂` are
pairwise vertex-disjoint! -/
theorem rowBubblePath_spec {d i m t : ℕ} (hd : 3 ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ d - 1)
    (hmt : m ≤ t) (ht : t < d) :
    (∀ s : Fin d,
      let P := rowBubblePath d i m t s
      IsRowPath d i hd P ∧
      P.Nodup ∧
      P.head? = some (rowIn i s.1) ∧
      P.getLast? = some (rowOut d i (bubbleMove m t hmt ht s).1)) ∧
    (∀ s₁ s₂ : Fin d, s₁ ≠ s₂ →
      ∀ g, g ∈ rowBubblePath d i m t s₁ → g ∈ rowBubblePath d i m t s₂ → False) := by
  have hmem_slot : ∀ (s : Fin d) (g : GadgetVert), g ∈ rowBubblePath d i m t s →
      (∃ j k, g = .w i j k ∧
        1 ≤ j ∧ j ≤ d - 1 ∧ 1 ≤ k ∧ k ≤ 4 ∧
        ((s.1 < m ∧ ((s.1 = 0 ∧ j = 1 ∧ (k = 1 ∨ k = 3)) ∨
            (0 < s.1 ∧ ((j = s.1 ∧ (k = 2 ∨ k = 4)) ∨ (j = s.1 + 1 ∧ (k = 1 ∨ k = 3)))))) ∨
         (s.1 = m ∧ ((m = 0 ∧ j = 1 ∧ k = 1) ∨ (0 < m ∧ j = m ∧ k = 2) ∨
            (m ≤ j ∧ j ≤ t ∧ j < d - 1 ∧ k = 4 ∧ (0 < m ∨ 1 ≤ j)) ∨
            (m < j ∧ j ≤ t + 1 ∧ j ≤ d - 1 ∧ k = 1 ∧ (0 < m ∨ 2 ≤ j)) ∨
            (t < d - 1 ∧ j = t + 1 ∧ k = 3) ∨ (t = d - 1 ∧ j = d - 1 ∧ k = 4))) ∨
         (m < s.1 ∧ s.1 ≤ t ∧ j = s.1 ∧ (k = 2 ∨ k = 3)) ∨
         (t < s.1 ∧ ((s.1 = d - 1 ∧ j = d - 1 ∧ (k = 2 ∨ k = 4)) ∨
            (s.1 < d - 1 ∧ ((j = s.1 ∧ (k = 2 ∨ k = 4)) ∨
              (j = s.1 + 1 ∧ (k = 1 ∨ k = 3)))))))) := by
    intro s g hg
    unfold rowBubblePath at hg
    by_cases h1 : s.1 < m
    · simp only [h1, ↓reduceIte] at hg
      by_cases h0 : s.1 = 0
      · simp only [h0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨1, 1, rfl, by omega, by omega, by omega, by omega,
            Or.inl ⟨h1, Or.inl ⟨h0, rfl, Or.inl rfl⟩⟩⟩
        · exact ⟨1, 3, rfl, by omega, by omega, by omega, by omega,
            Or.inl ⟨h1, Or.inl ⟨h0, rfl, Or.inr rfl⟩⟩⟩
      · simp only [h0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact ⟨s.1, 2, rfl, by omega, by omega, by omega, by omega,
            Or.inl ⟨h1, Or.inr ⟨by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩⟩
        · exact ⟨s.1, 4, rfl, by omega, by omega, by omega, by omega,
            Or.inl ⟨h1, Or.inr ⟨by omega, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩⟩
        · exact ⟨s.1 + 1, 1, rfl, by omega, by omega, by omega, by omega,
            Or.inl ⟨h1, Or.inr ⟨by omega, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩⟩
        · exact ⟨s.1 + 1, 3, rfl, by omega, by omega, by omega, by omega,
            Or.inl ⟨h1, Or.inr ⟨by omega, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩⟩
    · by_cases h2 : s.1 = m
      · simp only [h1, ↓reduceIte] at hg; simp only [h2, ↓reduceIte] at hg
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte] at hg
          by_cases htd : t = d - 1
          · simp only [htd, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false, rowChain_mem] at hg
            rcases hg with rfl | ⟨r, hr, rfl | rfl⟩ | rfl
            · exact ⟨1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inl ⟨hm0, rfl, rfl⟩⟩)⟩
            · exact ⟨1 + r, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl,
                  Or.inr (by omega)⟩))⟩)⟩
            · exact ⟨1 + r + 1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega,
                  rfl, Or.inr (by omega)⟩)))⟩)⟩
            · exact ⟨d - 1, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨htd, rfl, rfl⟩))))⟩)⟩
          · simp only [htd, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false, rowChain_mem] at hg
            rcases hg with rfl | ⟨r, hr, rfl | rfl⟩ | rfl
            · exact ⟨1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inl ⟨hm0, rfl, rfl⟩⟩)⟩
            · exact ⟨1 + r, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl,
                  Or.inr (by omega)⟩))⟩)⟩
            · exact ⟨1 + r + 1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega,
                  rfl, Or.inr (by omega)⟩)))⟩)⟩
            · exact ⟨t + 1, 3, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨by omega, rfl, rfl⟩))))⟩)⟩
        · simp only [hm0, ↓reduceIte] at hg
          by_cases htd : t = d - 1
          · simp only [htd, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false, rowChain_mem] at hg
            rcases hg with rfl | ⟨r, hr, rfl | rfl⟩ | rfl
            · exact ⟨m, 2, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)⟩)⟩
            · exact ⟨m + r, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl,
                  Or.inl (by omega)⟩))⟩)⟩
            · exact ⟨m + r + 1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega,
                  rfl, Or.inl (by omega)⟩)))⟩)⟩
            · exact ⟨d - 1, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨htd, rfl, rfl⟩))))⟩)⟩
          · simp only [htd, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false, rowChain_mem] at hg
            rcases hg with rfl | ⟨r, hr, rfl | rfl⟩ | rfl
            · exact ⟨m, 2, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)⟩)⟩
            · exact ⟨m + r, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl,
                  Or.inl (by omega)⟩))⟩)⟩
            · exact ⟨m + r + 1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega,
                  rfl, Or.inl (by omega)⟩)))⟩)⟩
            · exact ⟨t + 1, 3, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨by omega, rfl, rfl⟩))))⟩)⟩
      · by_cases h3 : s.1 ≤ t
        · simp only [h1, ↓reduceIte] at hg; simp only [h2, ↓reduceIte] at hg
          simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact ⟨s.1, 2, rfl, by omega, by omega, by omega, by omega,
              Or.inr (Or.inr (Or.inl ⟨by omega, h3, rfl, Or.inl rfl⟩))⟩
          · exact ⟨s.1, 3, rfl, by omega, by omega, by omega, by omega,
              Or.inr (Or.inr (Or.inl ⟨by omega, h3, rfl, Or.inr rfl⟩))⟩
        · simp only [h1, ↓reduceIte] at hg; simp only [h2, ↓reduceIte] at hg
          simp only [h3, ↓reduceIte] at hg
          by_cases hsd : s.1 = d - 1
          · simp only [hsd, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact ⟨d - 1, 2, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨hsd, rfl, Or.inl rfl⟩⟩))⟩
            · exact ⟨d - 1, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨hsd, rfl, Or.inr rfl⟩⟩))⟩
          · simp only [hsd, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact ⟨s.1, 2, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩))⟩
            · exact ⟨s.1, 4, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩))⟩
            · exact ⟨s.1 + 1, 1, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩))⟩
            · exact ⟨s.1 + 1, 3, rfl, by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩))⟩
  constructor
  · intro s
    have hvalid : ∀ g ∈ rowBubblePath d i m t s, IsGadgetVert d g ∧ ∃ j k, g = .w i j k := by
      intro g hg
      obtain ⟨j, k, rfl, hj1, hj2, hk1, hk2, _⟩ := hmem_slot s g hg
      exact ⟨by simp only [isGadgetVert_w]; omega, j, k, rfl⟩
    have hchain : IsGadgetChain d hd (rowBubblePath d i m t s) := by
      unfold rowBubblePath
      by_cases h1 : s.1 < m
      · simp only [h1, ↓reduceIte]
        by_cases h0 : s.1 = 0
        · simp only [h0, ↓reduceIte]; simp [IsGadgetChain, stretchSucc_w]
        · simp only [h0, ↓reduceIte, IsGadgetChain, and_true]
          refine ⟨by simp [stretchSucc_w], ?_, by simp [stretchSucc_w]⟩
          simp only [stretchSucc_w]
          have hslt : s.1 < d - 1 := by omega
          simp [hslt]
      · by_cases h2 : s.1 = m
        · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte]
            by_cases htd : t = d - 1
            · simp only [htd, ↓reduceIte]
              exact rowChain_chain hd hi1 hi2 le_rfl (by omega) (.w i 1 1) (Or.inl rfl)
                (.w i (d - 1) 4) (Or.inr (by congr 1; omega))
            · simp only [htd, ↓reduceIte]
              exact rowChain_chain hd hi1 hi2 le_rfl (by omega) (.w i 1 1) (Or.inl rfl)
                (.w i (t + 1) 3) (Or.inl (by congr 1; omega))
          · simp only [hm0, ↓reduceIte]
            by_cases htd : t = d - 1
            · simp only [htd, ↓reduceIte]
              exact rowChain_chain hd hi1 hi2 (by omega) (by omega) (.w i m 2) (Or.inr rfl)
                (.w i (d - 1) 4) (Or.inr (by congr 1; omega))
            · simp only [htd, ↓reduceIte]
              exact rowChain_chain hd hi1 hi2 (by omega) (by omega) (.w i m 2) (Or.inr rfl)
                (.w i (t + 1) 3) (Or.inl (by congr 1; omega))
        · by_cases h3 : s.1 ≤ t
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
            simp only [h3, ↓reduceIte]; simp [IsGadgetChain, stretchSucc_w]
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
            by_cases hsd : s.1 = d - 1
            · simp only [hsd, ↓reduceIte]; simp [IsGadgetChain, stretchSucc_w]
            · simp only [hsd, ↓reduceIte, IsGadgetChain, and_true]
              refine ⟨by simp [stretchSucc_w], ?_, by simp [stretchSucc_w]⟩
              simp only [stretchSucc_w]
              have hslt : s.1 < d - 1 := by omega
              simp [hslt]
    have hnodup : (rowBubblePath d i m t s).Nodup := by
      have hpw : (rowBubblePath d i m t s).Pairwise fun a b => gadgetRank d a < gadgetRank d b := by
        have hch_pw : ∀ (L : List GadgetVert),
            (∀ g ∈ L, IsGadgetVert d g) →
            IsGadgetChain d hd L →
            L.Pairwise fun a b => gadgetRank d a < gadgetRank d b := by
          intro L hL hC
          induction L with
          | nil => exact .nil
          | cons a rest ih =>
            cases rest with
            | nil => exact List.pairwise_singleton _ _
            | cons b tail =>
              have hpw_tail := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg)) hC.2
              refine List.pairwise_cons.mpr ⟨?_, hpw_tail⟩
              have hab : gadgetRank d a < gadgetRank d b :=
                gadgetRank_lt_of_arc hd (hL a (List.mem_cons_self ..)) hC.1
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hct
              · exact hab
              · exact hab.trans ((List.pairwise_cons.mp hpw_tail).1 c hct)
        exact hch_pw _ (fun g hg => (hvalid g hg).1) hchain
      exact hpw.imp fun h => by rintro rfl; exact Nat.lt_irrefl _ h
    have hne : rowBubblePath d i m t s ≠ [] := by
      unfold rowBubblePath; split_ifs <;> simp
    have hhead : (rowBubblePath d i m t s).head? = some (rowIn i s.1) := by
      unfold rowBubblePath rowIn
      split_ifs <;>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq, GadgetVert.w.injEq,
          true_and, and_true] <;> omega
    have hlast : (rowBubblePath d i m t s).getLast? =
        some (rowOut d i (bubbleMove m t hmt ht s).1) := by
      have hval : (bubbleMove m t hmt ht s).1 =
          if s.1 < m then s.1 else if s.1 = m then t else if s.1 ≤ t then s.1 - 1 else s.1 := by
        unfold bubbleMove; simp only [Equiv.coe_fn_mk]; split_ifs <;> rfl
      rw [hval]
      unfold rowBubblePath rowOut
      by_cases h1 : s.1 < m
      · have hlt : s.1 < d - 1 := by omega
        simp only [h1, hlt, ↓reduceIte]
        by_cases h0 : s.1 = 0 <;> simp [h0]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s.1 = m
        · simp only [h2, ↓reduceIte]
          by_cases htd : t = d - 1
          · have hnt : ¬ t < d - 1 := by omega
            simp only [hnt, ↓reduceIte]; simp only [htd, ↓reduceIte]
            split_ifs <;> exact List.getLast?_concat
          · have hlt : t < d - 1 := by omega
            simp only [htd, hlt, ↓reduceIte]
            split_ifs <;> exact List.getLast?_concat
        · simp only [h2, ↓reduceIte]
          by_cases h3 : s.1 ≤ t
          · have hlt : s.1 - 1 < d - 1 := by omega
            have hadd : s.1 - 1 + 1 = s.1 := by omega
            simp only [h3, hlt, hadd, ↓reduceIte]; rfl
          · simp only [h3, ↓reduceIte]
            by_cases hsd : s.1 = d - 1
            · have hns : ¬ s.1 < d - 1 := by omega
              simp only [hns, ↓reduceIte]; simp only [hsd, ↓reduceIte]; rfl
            · have hlt : s.1 < d - 1 := by omega
              simp only [hsd, hlt, ↓reduceIte]; rfl
    exact ⟨⟨hne, hvalid, hchain⟩, hnodup, hhead, hlast⟩
  · -- Pairwise vertex-disjointness of the `d` paths in row `i`!
    intro s₁ s₂ hne g hg1 hg2
    obtain ⟨j1, k1, rfl, hj1a, hj1b, hk1a, hk1b, hc1⟩ := hmem_slot s₁ g hg1
    obtain ⟨j2, k2, hEq, hj2a, hj2b, hk2a, hk2b, hc2⟩ := hmem_slot s₂ (.w i j1 k1) hg2
    cases hEq
    have hsne : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
    rcases hc1 with h1 | h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 | h2 <;> omega

/-- Every permutation `π : Equiv.Perm (Fin d)` decomposes as a product of `d - 1` `bubbleMove`s
(from right to left, fixing `t = d - 1, d - 2, ..., 1` one by one). -/
theorem exists_bubbleMove_decomp {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (Fin d)) :
    ∃ (moves : (r : Fin (d - 1)) → { m : ℕ // m ≤ d - 1 - r.1 }),
      let step : Fin (d - 1) → Equiv.Perm (Fin d) := fun r =>
        bubbleMove (moves r).1 (d - 1 - r.1) (moves r).2 (by omega)
      (List.finRange (d - 1)).foldl (fun p r => step r * p) 1 = π := by
  suffices h : ∀ (rem : ℕ) (hrem : rem ≤ d - 1) (σ : Equiv.Perm (Fin d)),
      (∀ s : Fin d, rem < s.1 → σ s = s) →
      ∃ (ms : (r : Fin rem) → { m : ℕ // m ≤ rem - r.1 }),
        let st : (r : Fin rem) → Equiv.Perm (Fin d) := fun r =>
          bubbleMove (ms r).1 (rem - r.1) (ms r).2 (by omega)
        (List.finRange rem).foldl (fun p r => st r * p) 1 = σ by
    exact h (d - 1) le_rfl π (fun s hs => by omega)
  intro rem
  induction rem with
  | zero =>
    intro _ σ hfix
    refine ⟨fun r => Fin.elim0 r, ?_⟩
    ext s
    have h0 : σ s = s := by
      by_cases hs0 : s.1 = 0
      · by_contra hne
        have hpos : 0 < (σ s).1 := by
          have : (σ s).1 ≠ s.1 := fun h => hne (Fin.ext h)
          omega
        exact hne (σ.injective (hfix (σ s) hpos))
      · exact hfix s (by omega)
    simp [h0]
  | succ rem' ih =>
    intro hrem σ hfix
    set t := rem' + 1
    have ht : t < d := by omega
    set target : Fin d := ⟨t, ht⟩
    set mFin : Fin d := σ⁻¹ target
    have hm_le : mFin.1 ≤ t := by
      by_contra hgt
      push Not at hgt
      have hfm := hfix mFin hgt
      have h1 : σ mFin = target := σ.apply_symm_apply target
      rw [hfm] at h1
      have : mFin.1 = t := congrArg Fin.val h1
      omega
    let b := bubbleMove mFin.1 t hm_le ht
    let σ1 := σ * b⁻¹
    have hfix1 : ∀ s : Fin d, rem' < s.1 → σ1 s = s := by
      intro s hs
      by_cases hst : s.1 = t
      · have hsEq : s = target := Fin.ext hst
        subst hsEq
        have hb_inv : b⁻¹ target = mFin := by
          apply b.injective
          change b (b.symm target) = _
          rw [b.apply_symm_apply]
          ext; simp [b, bubbleMove, target]
        simp only [σ1, Equiv.Perm.mul_apply, hb_inv]
        exact σ.apply_symm_apply target
      · have hgt : t < s.1 := by omega
        have hb_fix : b s = s := by
          ext; dsimp [b, bubbleMove]
          have h1 : ¬ s.1 < mFin.1 := by omega
          have h2 : ¬ s.1 = mFin.1 := by omega
          have h3 : ¬ s.1 ≤ t := by omega
          simp [h1, h2, h3]
        have hb_inv : b⁻¹ s = s := (Equiv.symm_apply_eq b).mpr hb_fix.symm
        simp only [σ1, Equiv.Perm.mul_apply, hb_inv]
        exact hfix s hgt
    obtain ⟨ms', hms'⟩ := ih (by omega) σ1 hfix1
    let ms : (r : Fin (rem' + 1)) → { m : ℕ // m ≤ rem' + 1 - r.1 } := fun r =>
      if hr : r.1 = 0 then ⟨mFin.1, by omega⟩
      else ⟨(ms' ⟨r.1 - 1, by omega⟩).1, by
        have h := (ms' ⟨r.1 - 1, by omega⟩).2; dsimp only at h; omega⟩
    refine ⟨ms, ?_⟩
    have hfold_mul : ∀ {α : Type} (L : List α) (f : α → Equiv.Perm (Fin d))
        (p₀ : Equiv.Perm (Fin d)),
        L.foldl (fun p r => f r * p) p₀ = L.foldl (fun p r => f r * p) 1 * p₀ := by
      intro α L f p₀
      induction L generalizing p₀ with
      | nil => simp
      | cons a tail ihL =>
        simp only [List.foldl_cons, mul_one]
        rw [ihL (f a * p₀), ihL (f a), mul_assoc]
    have hfin_eq : List.finRange (rem' + 1) =
        ⟨0, Nat.zero_lt_succ _⟩ :: (List.finRange rem').map fun r => ⟨r.1 + 1, by omega⟩ := by
      apply List.ext_getElem
      · simp
      · intro idx hi1 hi2
        rcases idx with _ | idx' <;> (ext; simp)
    dsimp only
    rw [hfin_eq, List.foldl_cons, mul_one, hfold_mul, List.foldl_map]
    have h0_eq : bubbleMove (ms ⟨0, Nat.zero_lt_succ _⟩).1 (rem' + 1 - 0)
        (ms ⟨0, Nat.zero_lt_succ _⟩).2 (by omega) = b := by
      ext s; simp [ms, b, bubbleMove, t]
    have hrest_eq : (List.finRange rem').foldl
        (fun p r => bubbleMove (ms ⟨r.1 + 1, by omega⟩).1 (rem' + 1 - (r.1 + 1))
          (ms ⟨r.1 + 1, by omega⟩).2 (by omega) * p) 1 = σ1 := by
      rw [← hms']
      congr 1
      funext p r
      congr 1
      ext s
      simp only [ms, Nat.succ_ne_zero, ↓reduceDIte]
      have heq : rem' + 1 - (r.1 + 1) = rem' - r.1 := by omega
      simp [bubbleMove, heq]
    rw [h0_eq, hrest_eq]
    simp [σ1]

/-- **Lower Bubble-Sort Switch Routing**: For any `d ≥ 3` and any permutation
`π : Equiv.Perm (Fin d)`, there exist `d` pairwise vertex-disjoint directed paths `P s`
(`s : Fin d`) in the `w_{i, j, k}` switch network, each starting at `rowIn 1 s.1` and ending at
`rowOut d (d - 1) (π s).1` (hence connecting directly to `child (π s)`). -/
theorem exists_switch_routing {d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin d)) :
    ∃ P : Fin d → List GadgetVert,
      (∀ s : Fin d,
        (P s) ≠ [] ∧
        (P s).Nodup ∧
        (∀ g ∈ P s, IsGadgetVert d g ∧ ∃ i j k, g = .w i j k) ∧
        IsGadgetChain d hd (P s) ∧
        (P s).head? = some (rowIn 1 s.1) ∧
        (P s).getLast? = some (rowOut d (d - 1) (π s).1)) ∧
      (∀ s₁ s₂ : Fin d, s₁ ≠ s₂ → ∀ g, g ∈ P s₁ → g ∈ P s₂ → False) := by
  obtain ⟨moves, hmoves⟩ := exists_bubbleMove_decomp (by omega : 1 ≤ d) π
  let step : Fin (d - 1) → Equiv.Perm (Fin d) := fun r =>
    bubbleMove (moves r).1 (d - 1 - r.1) (moves r).2 (by omega)
  let posAt : ℕ → Equiv.Perm (Fin d) := fun k =>
    ((List.finRange (d - 1)).take k).foldl (fun p r => step r * p) 1
  have hpos0 : posAt 0 = 1 := rfl
  have hpos_last : posAt (d - 1) = π := by
    simp only [posAt]
    have htake : (List.finRange (d - 1)).take (d - 1) = List.finRange (d - 1) := by
      rw [List.take_of_length_le]; simp
    rw [htake]; exact hmoves
  have hpos_succ : ∀ (r : Fin (d - 1)), posAt (r.1 + 1) = step r * posAt r.1 := by
    intro r
    simp only [posAt]
    have htake : (List.finRange (d - 1)).take (r.1 + 1) =
        (List.finRange (d - 1)).take r.1 ++ [r] := by
      have hlt : r.1 < (List.finRange (d - 1)).length := by simp
      rw [List.take_succ_eq_append_getElem hlt]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let P : Fin d → List GadgetVert := fun s =>
    (List.finRange (d - 1)).flatMap fun r =>
      rowBubblePath d (r.1 + 1) (moves r).1 (d - 1 - r.1) (posAt r.1 s)
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1) (s : Fin d),
      let Q := ((List.finRange (d - 1)).take k).flatMap fun r =>
        rowBubblePath d (r.1 + 1) (moves r).1 (d - 1 - r.1) (posAt r.1 s)
      Q ≠ [] ∧ Q.Nodup ∧
      (∀ g ∈ Q, IsGadgetVert d g ∧ ∃ i j k', 1 ≤ i ∧ i ≤ k ∧ g = .w i j k') ∧
      IsGadgetChain d hd Q ∧
      Q.head? = some (rowIn 1 s.1) ∧
      Q.getLast? = some (rowOut d k (posAt k s).1) := by
    intro k hk1 hk2 s
    induction k with
    | zero => omega
    | succ k' ih =>
      rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
      · have htake : (List.finRange (d - 1)).take 1 = [⟨0, by omega⟩] := by
          have hlt : 0 < (List.finRange (d - 1)).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt]; simp
        simp only [htake, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpos0,
          Equiv.Perm.one_apply]
        have hsp := (rowBubblePath_spec hd (i := 1) le_rfl (by omega) (moves ⟨0, by omega⟩).2
          (by omega)).1 s
        refine ⟨hsp.1.1, hsp.2.1, fun g hg => ?_, hsp.1.2.2, hsp.2.2.1, ?_⟩
        · obtain ⟨hv, j, k', rfl⟩ := hsp.1.2.1 g hg
          exact ⟨hv, 1, j, k', le_rfl, le_rfl, rfl⟩
        · rw [hpos_succ ⟨0, by omega⟩, hpos0, mul_one]; exact hsp.2.2.2
      · obtain ⟨hne1, hnd1, hmem1, hch1, hhd1, hlt1⟩ := ih hk'pos (by omega)
        let r : Fin (d - 1) := ⟨k', by omega⟩
        have htake : (List.finRange (d - 1)).take (k' + 1) =
            (List.finRange (d - 1)).take k' ++ [r] := by
          have hlt : k' < (List.finRange (d - 1)).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt]; simp [r]
        have hsp := (rowBubblePath_spec hd (i := k' + 1) (by omega) (by omega) (moves r).2
          (by omega)).1 (posAt k' s)
        rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        set Q₁ := ((List.finRange (d - 1)).take k').flatMap fun r' =>
          rowBubblePath d (r'.1 + 1) (moves r').1 (d - 1 - r'.1) (posAt r'.1 s)
        set Q₂ := rowBubblePath d (r.1 + 1) (moves r).1 (d - 1 - r.1) (posAt r.1 s)
        refine ⟨List.append_ne_nil_of_left_ne_nil hne1 Q₂, ?_, ?_, ?_, ?_, ?_⟩
        · refine List.Nodup.append hnd1 hsp.2.1 fun g hg1 hg2 => ?_
          obtain ⟨_, i1, _, _, _, hi1, rfl⟩ := hmem1 g hg1
          obtain ⟨_, _, _, hEq⟩ := hsp.1.2.1 _ hg2
          cases hEq; omega
        · intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · obtain ⟨hv, i1, j, k'', hia, hib, rfl⟩ := hmem1 g h1
            exact ⟨hv, i1, j, k'', hia, by omega, rfl⟩
          · obtain ⟨hv, j, k'', rfl⟩ := hsp.1.2.1 g h2
            exact ⟨hv, k' + 1, j, k'', by omega, le_rfl, rfl⟩
        · refine isGadgetChain_append hch1 hsp.1.2.2 fun a b ha hb => ?_
          rw [hlt1, Option.some.injEq] at ha
          rw [hsp.2.2.1, Option.some.injEq] at hb
          subst ha; subst hb
          exact rowOut_to_next_rowIn hd hk'pos (by omega) (posAt k' s).2
        · rw [List.head?_append_of_ne_nil _ hne1]; exact hhd1
        · rw [List.getLast?_append_of_ne_nil _ hsp.1.1, hpos_succ r]; exact hsp.2.2.2
  refine ⟨P, fun s => ?_, fun s₁ s₂ hne g hg1 hg2 => ?_⟩
  · have htake : (List.finRange (d - 1)).take (d - 1) = List.finRange (d - 1) := by
      rw [List.take_of_length_le]; simp
    have h := hpref (d - 1) (by omega) le_rfl s
    simp only [htake, hpos_last] at h
    exact ⟨h.1, h.2.1, fun g hg => by
      obtain ⟨hv, i, j, k, _, _, rfl⟩ := h.2.2.1 g hg; exact ⟨hv, i, j, k, rfl⟩,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [P, List.mem_flatMap] at hg1 hg2
    obtain ⟨r₁, _, h1⟩ := hg1
    obtain ⟨r₂, _, h2⟩ := hg2
    have hm1 := (rowBubblePath_spec hd (i := r₁.1 + 1) (by omega) (by omega) (moves r₁).2
      (by omega)).1 (posAt r₁.1 s₁)
    have hm2 := (rowBubblePath_spec hd (i := r₂.1 + 1) (by omega) (by omega) (moves r₂).2
      (by omega)).1 (posAt r₂.1 s₂)
    obtain ⟨_, _, _, rfl⟩ := hm1.1.2.1 g h1
    obtain ⟨_, _, _, hEq⟩ := hm2.1.2.1 _ h2
    have hrEq : r₁ = r₂ := Fin.ext (by
      have hi := congrArg (fun g => match g with | .w i _ _ => i | _ => 0) hEq
      dsimp only at hi; omega)
    subst hrEq
    have hsne : posAt r₁.1 s₁ ≠ posAt r₁.1 s₂ := fun h => hne ((posAt r₁.1).injective h)
    exact (rowBubblePath_spec hd (i := r₁.1 + 1) (by omega) (by omega) (moves r₁).2
      (by omega)).2 _ _ hsne _ h1 h2

end SwitchRouting

section PathSubdivision

variable {V : Type*} [DecidableEq V]

/-- Subdivide a single arc `(p, q)` of an out-tree `B` with a list of fresh vertices `Q`
(`Q.Nodup`, disjoint from `B.verts`), extending an injective mapping `φ` into `V` along `Q`. -/
theorem subdiv_arc_by_path [Infinite V] {B : FinDigraph V} (hB : B.IsOutTree) {p q : V}
    (hpq : (p, q) ∈ B.arcs) {P : List V} (hP_ne : P ≠ []) (hP_nd : P.Nodup) :
    ∃ (B' : FinDigraph V) (Z : List V),
      IsSubdivisionOf B' B ∧
      ∃ (hZlen : Z.length = P.length),
      Z.Nodup ∧
      (∀ z ∈ Z, z ∉ B.verts) ∧
      B'.verts = B.verts ∪ Z.toFinset ∧
      ∀ (φ : V → V),
        let φ' : V → V := fun x =>
          if h : x ∈ Z then P[Z.idxOf x]'(by rw [← hZlen]; exact List.idxOf_lt_length_of_mem h)
          else φ x
        (∀ x ∈ B.verts, φ' x = φ x) ∧
        (∀ (k : Fin P.length), φ' (Z[k.1]'(by omega)) = P[k.1]) ∧
        (∀ e ∈ B'.arcs,
          (e ∈ B.arcs.erase (p, q) ∧ φ' e.1 = φ e.1 ∧ φ' e.2 = φ e.2) ∨
          (e = (p, Z[0]'(by rw [hZlen]; exact List.length_pos_of_ne_nil hP_ne)) ∧
            φ' e.1 = φ p ∧ φ' e.2 = P[0]'(List.length_pos_of_ne_nil hP_ne)) ∨
          (∃ k : ℕ, ∃ hk : k + 1 < P.length,
            e = (Z[k]'(by omega), Z[k + 1]'(by omega)) ∧
            φ' e.1 = P[k] ∧ φ' e.2 = P[k + 1]) ∨
          (e = (Z[P.length - 1]'(by have := List.length_pos_of_ne_nil hP_ne; omega), q) ∧
            φ' e.1 = P[P.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hP_ne)
              Nat.zero_lt_one) ∧
            φ' e.2 = φ q)) := by
  induction P generalizing B p with
  | nil => exact absurd rfl hP_ne
  | cons a rest ih =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset B.verts
    let B₁ := subdivArc B p q z hpq hz
    have hstep1 : IsSubdivStep B B₁ := isSubdivStep_subdivArc hpq hz
    have hB₁_ot : B₁.IsOutTree := (hstep1.isOutTree hB).1
    have hB₁v : B₁.verts = insert z B.verts := subdivArc_verts hpq hz
    have hB₁a : B₁.arcs = insert (p, z) (insert (z, q) (B.arcs.erase (p, q))) :=
      subdivArc_arcs hpq hz
    cases rest with
    | nil =>
      refine ⟨B₁, [z], Relation.ReflTransGen.single hstep1, rfl, List.nodup_singleton z,
        fun x hx => by rw [List.mem_singleton] at hx; exact hx ▸ hz,
        by rw [hB₁v]; ext x; simp, fun φ => ?_⟩
      refine ⟨fun x hx => ?_, fun k => ?_, fun e he => ?_⟩
      · have hxz : x ∉ [z] := fun h => hz (List.mem_singleton.mp h ▸ hx)
        simp [hxz]
      · simp
      · rw [hB₁a] at he
        have hpz : p ∉ [z] := fun h => hz (List.mem_singleton.mp h ▸ B.fst_mem_verts hpq)
        have hqz : q ∉ [z] := fun h => hz (List.mem_singleton.mp h ▸ B.snd_mem_verts hpq)
        rcases Finset.mem_insert.mp he with rfl | h2
        · right; left; simp [hpz]
        · rcases Finset.mem_insert.mp h2 with rfl | h4
          · right; right; right; simp [hqz]
          · left
            have he1 : e.1 ∉ [z] := fun h =>
              hz (List.mem_singleton.mp h ▸ B.fst_mem_verts (Finset.mem_erase.mp h4).2)
            have he2 : e.2 ∉ [z] := fun h =>
              hz (List.mem_singleton.mp h ▸ B.snd_mem_verts (Finset.mem_erase.mp h4).2)
            simp [h4, he1, he2]
    | cons b tail =>
      have hzq : (z, q) ∈ B₁.arcs := hB₁a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      obtain ⟨B', Z', hsub', hlen', hnd', hfresh', hB'v, hspec'⟩ :=
        ih hB₁_ot hzq (List.cons_ne_nil b tail) (List.nodup_cons.mp hP_nd).2
      have hz_not_Z' : z ∉ Z' := fun h => hfresh' z h (hB₁v ▸ Finset.mem_insert_self _ _)
      have hlen_cons : (z :: Z').length = (a :: b :: tail).length := by simp [hlen']
      refine ⟨B', z :: Z', hsub'.trans (Relation.ReflTransGen.single hstep1),
        hlen_cons, List.nodup_cons.mpr ⟨hz_not_Z', hnd'⟩,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hz
          · exact fun h => hfresh' x hx' (hB₁v ▸ Finset.mem_insert_of_mem h),
        by rw [hB'v, hB₁v, List.toFinset_cons]; ext x; simp only [Finset.mem_union,
          Finset.mem_insert]; tauto,
        fun φ => ?_⟩
      let φ₁ : V → V := fun x => if x = z then a else φ x
      obtain ⟨hagree1, hget1, harcs1⟩ := hspec' φ₁
      dsimp only at hagree1 hget1 harcs1
      have hφ_eq : ∀ x,
          (if h : x ∈ z :: Z' then (a :: b :: tail)[(z :: Z').idxOf x]'(by
            rw [← hlen_cons]; exact List.idxOf_lt_length_of_mem h) else φ x) =
          (if h : x ∈ Z' then (b :: tail)[Z'.idxOf x]'(by
            rw [← hlen']; exact List.idxOf_lt_length_of_mem h) else φ₁ x) := by
        intro x
        by_cases hxz : x = z
        · subst hxz; simp [hz_not_Z', φ₁]
        · by_cases hxZ : x ∈ Z'
          · have hmem : x ∈ z :: Z' := List.mem_cons_of_mem _ hxZ
            have hidx : (z :: Z').idxOf x = Z'.idxOf x + 1 := List.idxOf_cons_ne _ (Ne.symm hxz)
            simp only [hmem, hxZ, ↓reduceDIte, hidx, List.getElem_cons_succ]
          · have hnm : x ∉ z :: Z' := by simp [hxz, hxZ]
            simp [hnm, hxZ, φ₁, hxz]
      refine ⟨fun x hx => ?_, fun k => ?_, fun e he => ?_⟩
      · dsimp only; rw [hφ_eq x]
        have hxz : x ≠ z := fun h => hz (h ▸ hx)
        rw [hagree1 x (hB₁v ▸ Finset.mem_insert_of_mem hx)]
        simp [φ₁, hxz]
      · rcases k with ⟨k, hk⟩
        rcases k with _ | k'
        · simp [List.getElem_cons_zero]
        · dsimp only; rw [hφ_eq]
          simp only [List.getElem_cons_succ]
          exact hget1 ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      · dsimp only; rw [hφ_eq e.1, hφ_eq e.2]
        rcases harcs1 e he with ⟨he1, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨k, hk, rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
        · obtain ⟨hne_zq, heB₁⟩ := Finset.mem_erase.mp he1
          rw [hB₁a] at heB₁
          rcases Finset.mem_insert.mp heB₁ with rfl | h3
          · right; left
            have hpz : p ≠ z := fun h => hz (h ▸ B.fst_mem_verts hpq)
            simp only [List.getElem_cons_zero]
            exact ⟨trivial, by rw [h1]; simp [φ₁, hpz], by rw [h2]; simp [φ₁]⟩
          · rcases Finset.mem_insert.mp h3 with rfl | h5
            · exact absurd rfl hne_zq
            · left
              have he1z : e.1 ≠ z := fun h => hz (h ▸ B.fst_mem_verts (Finset.mem_erase.mp h5).2)
              have he2z : e.2 ≠ z := fun h => hz (h ▸ B.snd_mem_verts (Finset.mem_erase.mp h5).2)
              exact ⟨h5, by rw [h1]; simp [φ₁, he1z], by rw [h2]; simp [φ₁, he2z]⟩
        · right; right; left
          refine ⟨0, by simp, rfl, by rw [h1]; simp [φ₁], h2⟩
        · right; right; left
          refine ⟨k + 1, Nat.succ_lt_succ hk, rfl, h1, h2⟩
        · right; right; right
          have hqz : q ≠ z := fun h => hz (h ▸ B.snd_mem_verts hpq)
          have hsub : (a :: b :: tail).length - 1 = (b :: tail).length - 1 + 1 := by simp
          refine ⟨by simp, by simpa [hsub] using h1, by rw [h2]; simp [φ₁, hqz]⟩


end PathSubdivision

end Papers.arxiv_2511_20771
