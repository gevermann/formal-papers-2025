module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Fedoriaka, "Quantum Circuits for
   Elementary Cellular Automata", arXiv:2501.06648, https://arxiv.org/abs/2501.06648. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06648.CoreCircuits
import Mathlib.Tactic.FinCases

/-!
# Quantum Circuit for Core Non-Linear ECA Rule 166 (Section 4.5)

Constructs and verifies the quantum circuit for Rule 166 (periodic BC, odd `N = 2k + 1`) from
Section 4.5 and Figure 1e of Dmytro Fedoriaka, *Quantum Circuits for Elementary Cellular Automata*
(`arXiv:2501.06648`, `main.tex:193-213`).

## Main definitions

* `Papers.arxiv_2501_06648.circuit166`: 3-step circuit using multi-controlled `C̄C…CNOT` gates
  and left circular shift `circuit170`, with the Figure 1e loop bound `0 ≤ i < ⌊N / 2⌋`.

## Main results

* `Papers.arxiv_2501_06648.circuit166_implements`: exact correctness on all computational basis
  states for every odd `N`.
* `Papers.arxiv_2501_06648.length_circuit166_of_odd`, `length_circuit166_le`: exact gate count
  `3 * N - 4` for odd `N ≥ 3` (`O(N)`).
* `Papers.arxiv_2501_06648.allGatesArityLe_circuit166`, `exists_gate_arity_eq_circuit166`:
  exact maximum gate arity `⌊N / 2⌋ + 2` (`main.tex:261-262`).
-/

public section

namespace Papers.arxiv_2501_06648

open Cslib.Quantum

private lemma fin_mk_ne' {N a b : ℕ} (ha : a < N) (hb : b < N) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma fin_mk_eq' {N a b : ℕ} {ha : a < N} {hb : b < N} (h : a = b) :
    (⟨a, ha⟩ : Fin N) = ⟨b, hb⟩ :=
  Fin.ext h

private lemma foldl_xor_init' {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x ↦ xor acc (f x)) init =
      xor init (l.foldl (fun acc x ↦ xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f x)), ih (f x), Bool.xor_assoc]

/-! ### Step 1: Descending 3-qubit `C̄CNOT` gates -/

private def rule166Step1Wires (N k : ℕ) (hk : k + 1 ≤ N - 2) : Fin 3 ↪ Fin N :=
  ⟨fun j ↦ match j with
      | ⟨0, _⟩ => ⟨N - 3 - k, by omega⟩
      | ⟨1, _⟩ => ⟨N - 2 - k, by omega⟩
      | ⟨2, _⟩ => ⟨N - 1 - k, by omega⟩, by
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [Fin.mk.injEq] at hj ⊢ <;> omega⟩

private lemma rule166Step1Wires_zero (N k : ℕ) (hk : k + 1 ≤ N - 2) :
    rule166Step1Wires N k hk ⟨0, by omega⟩ = ⟨N - 3 - k, by omega⟩ := rfl

private lemma rule166Step1Wires_one (N k : ℕ) (hk : k + 1 ≤ N - 2) :
    rule166Step1Wires N k hk ⟨1, by omega⟩ = ⟨N - 2 - k, by omega⟩ := rfl

private lemma rule166Step1Wires_last (N k : ℕ) (hk : k + 1 ≤ N - 2) :
    rule166Step1Wires N k hk (Fin.last 2) = ⟨N - 1 - k, by omega⟩ := rfl

private noncomputable def rule166Step1Aux (N : ℕ) : (k : ℕ) → k ≤ N - 2 → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    rule166Step1Aux N k (by omega) ++ [placeNegCtrlMultiCnot (rule166Step1Wires N k hk)]

private lemma length_rule166Step1Aux (N k : ℕ) (hk : k ≤ N - 2) :
    (rule166Step1Aux N k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rule166Step1Aux, ih]

private lemma allGatesArityLe_rule166Step1Aux (N k : ℕ) (hk : k ≤ N - 2) :
    AllGatesArityLe 3 (rule166Step1Aux N k hk) := by
  induction k with
  | zero => exact allGatesArityLe_nil
  | succ k ih =>
    exact allGatesArityLe_append (ih (by omega))
      (allGatesArityLe_singleton (by rw [arity_placeNegCtrlMultiCnot]))

private lemma rule166Step1Aux_eval (N k : ℕ) (hk : k ≤ N - 2) (a : Fin N → Bool) :
    (rule166Step1Aux N k hk).eval (ket a) =
      ket (fun i : Fin N ↦
        if h : i.val < N - k then a i
        else xor (a i) ((!a ⟨i.val - 2, by omega⟩) && a ⟨i.val - 1, by omega⟩)) := by
  induction k with
  | zero =>
    simp only [rule166Step1Aux, Circuit.eval_nil]
    congr 1; funext i; simp [i.isLt]
  | succ k ih =>
    rw [rule166Step1Aux, Circuit.eval_append, ih (by omega)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeNegCtrlMultiCnot_ket]
    congr 1
    funext i
    rw [rule166Step1Wires_last, rule166Step1Wires_zero]
    by_cases hi : i.val = N - 1 - k
    · have hfin : i = ⟨N - 1 - k, by omega⟩ := Fin.ext hi
      rw [hfin, Function.update_self]
      have hlt1 : N - 1 - k < N - k := by omega
      have hlt2 : N - 2 - k < N - k := by omega
      have hlt3 : N - 3 - k < N - k := by omega
      have hnot : ¬(N - 1 - k < N - (k + 1)) := by omega
      simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.all_cons, List.all_nil,
        Bool.and_true, Fin.val_zero]
      have hw1 : rule166Step1Wires N k hk ⟨0 + 1, by omega⟩ = ⟨N - 2 - k, by omega⟩ :=
        rule166Step1Wires_one N k hk
      simp only [hw1, hlt1, hlt2, hlt3, hnot, ↓reduceDIte]
      have hsub1 : (⟨N - 1 - k - 1, by omega⟩ : Fin N) = ⟨N - 2 - k, by omega⟩ :=
        fin_mk_eq' (by omega)
      have hsub2 : (⟨N - 1 - k - 2, by omega⟩ : Fin N) = ⟨N - 3 - k, by omega⟩ :=
        fin_mk_eq' (by omega)
      rw [hsub1, hsub2]
    · have hne : i ≠ ⟨N - 1 - k, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      by_cases hlt : i.val < N - (k + 1)
      · have hlt' : i.val < N - k := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(i.val < N - k) := by omega
        simp [hlt, hlt']

/-! ### Step 2: Multi-controlled `C̄C…CNOT` fans onto `q_1` and `q_0` -/

/-- Wires for Step 2a gate `i` (`0 ≤ i < k`) of Rule 166 on `N = 2k + 1` qubits:
0-control `q_{2i+2}`, 1-controls `q_{2i+3}, q_{2i+5}, …, q_{2k-1}, q_0`, target `q_1`. -/
private def rule166Step2aWires (k i : ℕ) (hi : i < k) :
    Fin ((k - i) + 2) ↪ Fin (2 * k + 1) :=
  ⟨fun j ↦
      if h0 : j.val = 0 then ⟨2 * i + 2, by omega⟩
      else if h1 : j.val < k - i then ⟨2 * (i + j.val) + 1, by omega⟩
      else if h2 : j.val = k - i then ⟨0, by omega⟩
      else ⟨1, by omega⟩, by
    intro j₁ j₂ hj
    apply Fin.ext
    have hlt1 := j₁.isLt
    have hlt2 := j₂.isLt
    dsimp only at hj
    split_ifs at hj <;> simp only [Fin.mk.injEq] at hj <;> omega⟩

private lemma rule166Step2aWires_zero (k i : ℕ) (hi : i < k) :
    rule166Step2aWires k i hi ⟨0, by omega⟩ = ⟨2 * i + 2, by omega⟩ := rfl

private lemma rule166Step2aWires_mid (k i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k - i - 1) :
    rule166Step2aWires k i hi ⟨j + 1, by omega⟩ = ⟨2 * (i + j) + 3, by omega⟩ := by
  change (if h0 : j + 1 = 0 then (⟨2 * i + 2, by omega⟩ : Fin (2 * k + 1))
    else if h1 : j + 1 < k - i then ⟨2 * (i + (j + 1)) + 1, by omega⟩
    else if h2 : j + 1 = k - i then ⟨0, by omega⟩
    else ⟨1, by omega⟩) = ⟨2 * (i + j) + 3, by omega⟩
  have h0 : ¬(j + 1 = 0) := by omega
  have h1 : j + 1 < k - i := by omega
  simp only [h0, h1, ↓reduceDIte]
  exact fin_mk_eq' (by omega)

private lemma rule166Step2aWires_penult (k i : ℕ) (hi : i < k) :
    rule166Step2aWires k i hi ⟨k - i - 1 + 1, by omega⟩ = ⟨0, by omega⟩ := by
  change (if h0 : k - i - 1 + 1 = 0 then (⟨2 * i + 2, by omega⟩ : Fin (2 * k + 1))
    else if h1 : k - i - 1 + 1 < k - i then ⟨2 * (i + (k - i - 1 + 1)) + 1, by omega⟩
    else if h2 : k - i - 1 + 1 = k - i then ⟨0, by omega⟩
    else ⟨1, by omega⟩) = ⟨0, by omega⟩
  have h0 : ¬(k - i - 1 + 1 = 0) := by omega
  have h1 : ¬(k - i - 1 + 1 < k - i) := by omega
  have h2 : k - i - 1 + 1 = k - i := by omega
  simp only [h0, h1, ↓reduceDIte]
  simp only [h2, ↓reduceDIte]

private lemma rule166Step2aWires_last (k i : ℕ) (hi : i < k) :
    rule166Step2aWires k i hi (Fin.last (k - i + 1)) = ⟨1, by omega⟩ := by
  change (if h0 : k - i + 1 = 0 then (⟨2 * i + 2, by omega⟩ : Fin (2 * k + 1))
    else if h1 : k - i + 1 < k - i then ⟨2 * (i + (k - i + 1)) + 1, by omega⟩
    else if h2 : k - i + 1 = k - i then ⟨0, by omega⟩
    else ⟨1, by omega⟩) = ⟨1, by omega⟩
  have h0 : ¬(k - i + 1 = 0) := by omega
  have h1 : ¬(k - i + 1 < k - i) := by omega
  have h2 : ¬(k - i + 1 = k - i) := by omega
  simp only [h0, h1, h2, ↓reduceDIte]

/-- Wires for Step 2b gate `i` (`0 ≤ i < k`) of Rule 166 on `N = 2k + 1` qubits:
0-control `q_{2i+1}`, 1-controls `q_{2i+2}, q_{2i+4}, …, q_{2k}`, target `q_0`. -/
private def rule166Step2bWires (k i : ℕ) (hi : i < k) :
    Fin ((k - i) + 2) ↪ Fin (2 * k + 1) :=
  ⟨fun j ↦
      if h0 : j.val = 0 then ⟨2 * i + 1, by omega⟩
      else if h1 : j.val ≤ k - i then ⟨2 * (i + j.val), by omega⟩
      else ⟨0, by omega⟩, by
    intro j₁ j₂ hj
    apply Fin.ext
    have hlt1 := j₁.isLt
    have hlt2 := j₂.isLt
    dsimp only at hj
    split_ifs at hj <;> simp only [Fin.mk.injEq] at hj <;> omega⟩

private lemma rule166Step2bWires_zero (k i : ℕ) (hi : i < k) :
    rule166Step2bWires k i hi ⟨0, by omega⟩ = ⟨2 * i + 1, by omega⟩ := rfl

private lemma rule166Step2bWires_mid (k i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k - i) :
    rule166Step2bWires k i hi ⟨j + 1, by omega⟩ = ⟨2 * (i + j) + 2, by omega⟩ := by
  change (if h0 : j + 1 = 0 then (⟨2 * i + 1, by omega⟩ : Fin (2 * k + 1))
    else if h1 : j + 1 ≤ k - i then ⟨2 * (i + (j + 1)), by omega⟩
    else ⟨0, by omega⟩) = ⟨2 * (i + j) + 2, by omega⟩
  have h0 : ¬(j + 1 = 0) := by omega
  have h1 : j + 1 ≤ k - i := by omega
  simp only [h0, h1, ↓reduceDIte]
  exact fin_mk_eq' (by omega)

private lemma rule166Step2bWires_last (k i : ℕ) (hi : i < k) :
    rule166Step2bWires k i hi (Fin.last (k - i + 1)) = ⟨0, by omega⟩ := by
  change (if h0 : k - i + 1 = 0 then (⟨2 * i + 1, by omega⟩ : Fin (2 * k + 1))
    else if h1 : k - i + 1 ≤ k - i then ⟨2 * (i + (k - i + 1)), by omega⟩
    else ⟨0, by omega⟩) = ⟨0, by omega⟩
  have h0 : ¬(k - i + 1 = 0) := by omega
  have h1 : ¬(k - i + 1 ≤ k - i) := by omega
  simp only [h0, h1, ↓reduceDIte]

private noncomputable def rule166Step2a (k : ℕ) : Circuit (2 * k + 1) :=
  (List.finRange k).map fun i ↦ placeNegCtrlMultiCnot (rule166Step2aWires k i.val i.isLt)

private noncomputable def rule166Step2b (k : ℕ) : Circuit (2 * k + 1) :=
  (List.finRange k).map fun i ↦ placeNegCtrlMultiCnot (rule166Step2bWires k i.val i.isLt)

/-- Quantum circuit for Rule 166 (periodic BC, odd `N = 2k + 1`, `main.tex:199-213`, Figure 1e):
- Step 1: `C̄CNOT(q_{i-2}, q_{i-1}, q_i)` for `i = N - 1, …, 2`;
- Step 2a: `C̄C…CNOT(q_{2i+2}; q_{2i+3}, …, q_{N-2}, q_0; q_1)` for `i = 0, …, ⌊N/2⌋ - 1`;
- Step 2b: `C̄C…CNOT(q_{2i+1}; q_{2i+2}, …, q_{N-1}; q_0)` for `i = 0, …, ⌊N/2⌋ - 1`;
- Step 3: left circular shift (`circuit170 N`). -/
noncomputable def circuit166 (N : ℕ) : Circuit N :=
  if h : N % 2 = 1 then
    let k := N / 2
    have hEq : 2 * k + 1 = N := by omega
    let step2a : Circuit N := hEq ▸ rule166Step2a k
    let step2b : Circuit N := hEq ▸ rule166Step2b k
    rule166Step1Aux N (N - 2) le_rfl ++ step2a ++ step2b ++ circuit170 N
  else []

/-- Exact gate count of `circuit166 N` for odd `N ≥ 3` is `3 * N - 4`. -/
theorem length_circuit166_of_odd {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (circuit166 N).length = 3 * N - 4 := by
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
  simp only [circuit166, hmod, ↓reduceDIte, List.length_append, length_rule166Step1Aux,
    length_circuit170]
  have h2a : ∀ {M : ℕ} (heq : 2 * (N / 2) + 1 = M),
      (heq ▸ rule166Step2a (N / 2) : Circuit M).length = N / 2 := by
    rintro _ rfl; simp [rule166Step2a]
  have h2b : ∀ {M : ℕ} (heq : 2 * (N / 2) + 1 = M),
      (heq ▸ rule166Step2b (N / 2) : Circuit M).length = N / 2 := by
    rintro _ rfl; simp [rule166Step2b]
  rw [h2a, h2b]
  omega

/-- Gate count of `circuit166 N` is at most `3 * N` (`O(N)`). -/
theorem length_circuit166_le (N : ℕ) : (circuit166 N).length ≤ 3 * N := by
  by_cases hmod : N % 2 = 1
  · by_cases hN : 3 ≤ N
    · rw [length_circuit166_of_odd (Nat.odd_iff.mpr hmod) hN]; omega
    · obtain rfl : N = 1 := by omega
      simp [circuit166, rule166Step1Aux, rule166Step2a, rule166Step2b, length_circuit170]
  · simp [circuit166, hmod]

/-- **Section 5.2 (`main.tex:261-262`)**: every gate in `circuit166 N` acts on at most
`⌊N / 2⌋ + 2` qubits. -/
theorem allGatesArityLe_circuit166 (N : ℕ) : AllGatesArityLe (N / 2 + 2) (circuit166 N) := by
  by_cases hmod : N % 2 = 1
  · simp only [circuit166, hmod, ↓reduceDIte]
    have hStep1 : AllGatesArityLe (N / 2 + 2) (rule166Step1Aux N (N - 2) le_rfl) := by
      by_cases hN3 : 3 ≤ N
      · exact allGatesArityLe_mono (by omega) (allGatesArityLe_rule166Step1Aux N (N - 2) le_rfl)
      · obtain rfl : N = 1 := by omega
        exact allGatesArityLe_nil
    have h2a : ∀ {M : ℕ} (heq : 2 * (N / 2) + 1 = M),
        AllGatesArityLe (N / 2 + 2) (heq ▸ rule166Step2a (N / 2) : Circuit M) := by
      rintro _ rfl
      rw [allGatesArityLe_iff]
      intro g hg
      simp only [rule166Step2a, List.mem_map] at hg
      obtain ⟨i, _, rfl⟩ := hg
      rw [arity_placeNegCtrlMultiCnot]
      omega
    have h2b : ∀ {M : ℕ} (heq : 2 * (N / 2) + 1 = M),
        AllGatesArityLe (N / 2 + 2) (heq ▸ rule166Step2b (N / 2) : Circuit M) := by
      rintro _ rfl
      rw [allGatesArityLe_iff]
      intro g hg
      simp only [rule166Step2b, List.mem_map] at hg
      obtain ⟨i, _, rfl⟩ := hg
      rw [arity_placeNegCtrlMultiCnot]
      omega
    exact allGatesArityLe_append
      (allGatesArityLe_append
        (allGatesArityLe_append hStep1 (h2a (by omega)))
        (h2b (by omega)))
      (allGatesArityLe_mono (by omega) (allGatesArityLe_circuit170 N))
  · simp only [circuit166, hmod, ↓reduceDIte]
    exact allGatesArityLe_nil

/-- For odd `N ≥ 3`, `circuit166 N` attains the maximum gate arity `⌊N / 2⌋ + 2`
(`main.tex:261-262`). -/
theorem exists_gate_arity_eq_circuit166 {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    ∃ g ∈ circuit166 N, g.arity = N / 2 + 2 := by
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
  have hk : 0 < N / 2 := by omega
  have hmem : ∀ {M : ℕ} (heq : 2 * (N / 2) + 1 = M),
      ∃ g ∈ (heq ▸ rule166Step2a (N / 2) : Circuit M), g.arity = N / 2 + 2 := by
    rintro _ rfl
    refine ⟨placeNegCtrlMultiCnot (rule166Step2aWires (N / 2) 0 hk), ?_,
      by rw [arity_placeNegCtrlMultiCnot]; omega⟩
    exact List.mem_map.mpr ⟨⟨0, hk⟩, List.mem_finRange _, rfl⟩
  obtain ⟨g, hg, har⟩ := hmem (M := N) (by omega)
  refine ⟨g, ?_, har⟩
  simp only [circuit166, hmod, ↓reduceDIte]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))

/-! ### Algebraic correctness lemmas for Rule 166 Step 2 -/

private def rule166Term2a (k : ℕ) (b : Fin (2 * k + 1) → Bool) (i : Fin k) : Bool :=
  (!b ⟨2 * i.val + 2, by omega⟩) &&
    ((List.finRange (k - i.val - 1)).all fun j ↦ b ⟨2 * (i.val + j.val) + 3, by omega⟩) &&
    b ⟨0, by omega⟩

private def rule166Term2b (k : ℕ) (c : Fin (2 * k + 1) → Bool) (i : Fin k) : Bool :=
  (!c ⟨2 * i.val + 1, by omega⟩) &&
    ((List.finRange (k - i.val)).all fun j ↦ c ⟨2 * (i.val + j.val) + 2, by omega⟩)

private lemma list_all_congr_fun {α : Type*} (l : List α) {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private lemma rule166Step2a_eval (k : ℕ) (hk : 1 ≤ k) (b : Fin (2 * k + 1) → Bool) :
    (rule166Step2a k).eval (ket b) =
      ket (Function.update b ⟨1, by omega⟩
        ((List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2a k b i))
          (b ⟨1, by omega⟩))) := by
  have hgen : ∀ (l : List (Fin k)) (s : Fin (2 * k + 1) → Bool),
      (∀ j : Fin (2 * k + 1), j.val ≠ 1 → s j = b j) →
      Circuit.eval (l.map fun i ↦ placeNegCtrlMultiCnot (rule166Step2aWires k i.val i.isLt))
        (ket s) =
        ket (Function.update s ⟨1, by omega⟩
          (l.foldl (fun acc i ↦ xor acc (rule166Term2a k b i)) (s ⟨1, by omega⟩))) := by
    intro l
    induction l with
    | nil =>
      intro s _
      simp only [List.map_nil, Circuit.eval_nil, List.foldl_nil]
      congr 1; funext j; rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj
      · simp
      · simp [hj]
    | cons i l ih =>
      intro s hs
      rw [List.map_cons, Circuit.eval_cons, eval_placeNegCtrlMultiCnot_ket]
      have hall : ((List.finRange (k - i.val)).all fun j ↦
          s (rule166Step2aWires k i.val i.isLt ⟨j.val + 1, by omega⟩)) =
          (((List.finRange (k - i.val - 1)).all fun j ↦ b ⟨2 * (i.val + j.val) + 3, by omega⟩) &&
            b ⟨0, by omega⟩) := by
        have hsplit : List.finRange (k - i.val) =
            ((List.finRange (k - i.val - 1)).map fun j ↦ ⟨j.val, by omega⟩) ++
            [⟨k - i.val - 1, by omega⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 _
            simp only [List.length_finRange] at h1
            by_cases hlt : idx < k - i.val - 1
            · rw [List.getElem_append_left (by simp [hlt])]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              have heq : idx = k - i.val - 1 := by omega
              simp [heq]
        rw [hsplit, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true]
        congr 1
        · refine list_all_congr_fun _ fun j _ ↦ ?_
          change s (rule166Step2aWires k i.val i.isLt ⟨j.val + 1, by omega⟩) = _
          rw [rule166Step2aWires_mid k i.val i.isLt j.val j.isLt, hs _ (by dsimp; omega)]
        · rw [rule166Step2aWires_penult k i.val i.isLt, hs _ (by dsimp; omega)]
      rw [rule166Step2aWires_last, rule166Step2aWires_zero,
        hs ⟨2 * i.val + 2, by omega⟩ (by dsimp; omega), hall]
      have hterm : ((!b ⟨2 * i.val + 2, by omega⟩) &&
          (((List.finRange (k - i.val - 1)).all fun j ↦ b ⟨2 * (i.val + j.val) + 3, by omega⟩) &&
            b ⟨0, by omega⟩)) = rule166Term2a k b i := by
        simp [rule166Term2a, Bool.and_assoc]
      rw [hterm]
      rw [ih _ fun j hj ↦ by
        rw [Function.update_of_ne (by intro h; exact hj (congrArg Fin.val h))]
        exact hs j hj]
      congr 1
      funext j
      rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj
      · simp [List.foldl_cons]
      · simp [Function.update_of_ne hj]
  exact hgen (List.finRange k) b fun _ _ ↦ rfl

private lemma rule166Step2b_eval (k : ℕ) (c : Fin (2 * k + 1) → Bool) :
    (rule166Step2b k).eval (ket c) =
      ket (Function.update c ⟨0, by omega⟩
        ((List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2b k c i))
          (c ⟨0, by omega⟩))) := by
  have hgen : ∀ (l : List (Fin k)) (s : Fin (2 * k + 1) → Bool),
      (∀ j : Fin (2 * k + 1), j.val ≠ 0 → s j = c j) →
      Circuit.eval (l.map fun i ↦ placeNegCtrlMultiCnot (rule166Step2bWires k i.val i.isLt))
        (ket s) =
        ket (Function.update s ⟨0, by omega⟩
          (l.foldl (fun acc i ↦ xor acc (rule166Term2b k c i)) (s ⟨0, by omega⟩))) := by
    intro l
    induction l with
    | nil =>
      intro s _
      simp only [List.map_nil, Circuit.eval_nil, List.foldl_nil]
      congr 1; funext j; rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj
      · simp
      · simp
    | cons i l ih =>
      intro s hs
      rw [List.map_cons, Circuit.eval_cons, eval_placeNegCtrlMultiCnot_ket]
      have hall : ((List.finRange (k - i.val)).all fun j ↦
          s (rule166Step2bWires k i.val i.isLt ⟨j.val + 1, by omega⟩)) =
          ((List.finRange (k - i.val)).all fun j ↦ c ⟨2 * (i.val + j.val) + 2, by omega⟩) := by
        refine list_all_congr_fun _ fun j _ ↦ ?_
        rw [rule166Step2bWires_mid k i.val i.isLt j.val j.isLt, hs _ (by dsimp; omega)]
      rw [rule166Step2bWires_last, rule166Step2bWires_zero,
        hs ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega), hall]
      change Circuit.eval (l.map _) (ket (Function.update s ⟨0, by omega⟩
        (xor (s ⟨0, by omega⟩) (rule166Term2b k c i)))) = _
      rw [ih _ fun j hj ↦ by
        rw [Function.update_of_ne (by intro h; exact hj (congrArg Fin.val h))]
        exact hs j hj]
      congr 1
      funext j
      rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj
      · simp [List.foldl_cons]
      · simp
  exact hgen (List.finRange k) c fun _ _ ↦ rfl

private lemma foldl_xor_and_right {α : Type*} (l : List α) (f : α → Bool) (r : Bool) :
    (l.foldl (fun acc x ↦ xor acc (f x && r)) false) =
      ((l.foldl (fun acc x ↦ xor acc (f x)) false) && r) := by
  have h : ∀ init, l.foldl (fun acc x ↦ xor acc (f x && r)) (init && r) =
      ((l.foldl (fun acc x ↦ xor acc (f x)) init) && r) := by
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro init
      simp only [List.foldl_cons]
      have hdist : xor (init && r) (f x && r) = (xor init (f x) && r) := by
        cases init <;> cases f x <;> cases r <;> rfl
      rw [hdist, ih]
  simpa using h false

private lemma rule166_step2a_sum {k : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 1) → Bool)
    (hb0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩)
    (hbge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < 2 * k + 1),
      b ⟨j, hj2⟩ = xor (a ⟨j, hj2⟩) ((!a ⟨j - 2, by omega⟩) && a ⟨j - 1, by omega⟩)) :
    (List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2a k b i)) false =
      ((!a ⟨2 * k, by omega⟩) && a ⟨0, by omega⟩) := by
  have hfact : (List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2a k b i)) false =
      (((List.finRange k).foldl (fun acc i ↦
        xor acc ((!b ⟨2 * i.val + 2, by omega⟩) &&
          ((List.finRange (k - i.val - 1)).all fun j ↦ b ⟨2 * (i.val + j.val) + 3, by omega⟩)))
        false) && b ⟨0, by omega⟩) :=
    foldl_xor_and_right (List.finRange k) _ (b ⟨0, by omega⟩)
  rw [hfact, hb0]
  cases ha0 : a ⟨0, by omega⟩
  · simp
  · simp only [Bool.and_true]
    let P : (m : ℕ) → m ≤ k → Bool := fun m hm ↦
      (List.finRange m).foldl (fun acc i ↦
        xor acc ((!b ⟨2 * i.val + 2, by omega⟩) &&
          ((List.finRange (m - i.val - 1)).all fun j ↦ b ⟨2 * (i.val + j.val) + 3, by omega⟩)))
        false
    have hP : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ k), P m hm2 = !a ⟨2 * m, by omega⟩ := by
      intro m
      induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro _ hm2
        by_cases hm0 : m = 0
        · subst hm0
          simp only [P, List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
            List.foldl_nil, Bool.false_xor, Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
          rw [hbge 2 (by omega) (by omega), ha0]
          simp
        · have hrec : P (m + 1) hm2 =
              xor (P m (by omega) && b ⟨2 * m + 1, by omega⟩) (!b ⟨2 * m + 2, by omega⟩) := by
            have hfr : List.finRange (m + 1) =
                ((List.finRange m).map fun i ↦ ⟨i.val, by omega⟩) ++ [⟨m, by omega⟩] := by
              apply List.ext_getElem
              · simp
              · intro idx h1 _
                simp only [List.length_finRange] at h1
                by_cases hlt : idx < m
                · rw [List.getElem_append_left (by simp [hlt])]; simp
                · rw [List.getElem_append_right (by simp; omega)]
                  have heq : idx = m := by omega
                  simp [heq]
            simp only [P, hfr, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
            have hlast_term : ((!b ⟨2 * m + 2, by omega⟩) &&
                ((List.finRange (m + 1 - m - 1)).all fun j ↦
                  b ⟨2 * (m + j.val) + 3, by omega⟩)) = !b ⟨2 * m + 2, by omega⟩ := by
              simp
            rw [hlast_term]
            congr 1
            have hstep : ∀ i : Fin m,
                ((!b ⟨2 * i.val + 2, by omega⟩) &&
                  ((List.finRange (m + 1 - i.val - 1)).all fun j ↦
                    b ⟨2 * (i.val + j.val) + 3, by omega⟩)) =
                (((!b ⟨2 * i.val + 2, by omega⟩) &&
                  ((List.finRange (m - i.val - 1)).all fun j ↦
                    b ⟨2 * (i.val + j.val) + 3, by omega⟩)) &&
                  b ⟨2 * m + 1, by omega⟩) := by
              intro i
              have hsplit : List.finRange (m + 1 - i.val - 1) =
                  ((List.finRange (m - i.val - 1)).map fun j ↦ ⟨j.val, by omega⟩) ++
                  [⟨m - i.val - 1, by omega⟩] := by
                apply List.ext_getElem
                · simp; omega
                · intro idx h1 _
                  simp only [List.length_finRange] at h1
                  by_cases hlt : idx < m - i.val - 1
                  · rw [List.getElem_append_left (by simp [hlt])]; simp
                  · rw [List.getElem_append_right (by simp; omega)]
                    have heq : idx = m - i.val - 1 := by omega
                    simp [heq]
              rw [hsplit, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_assoc]
              have hfin : (⟨2 * (i.val + (m - i.val - 1)) + 3, by omega⟩ : Fin (2 * k + 1)) =
                  ⟨2 * m + 1, by omega⟩ := fin_mk_eq' (by omega)
              rw [hfin]
              rfl
            have hfeq : (List.finRange m).foldl (fun acc (i : Fin m) ↦
                xor acc ((!b ⟨2 * i.val + 2, by omega⟩) &&
                  ((List.finRange (m + 1 - i.val - 1)).all fun j ↦
                    b ⟨2 * (i.val + j.val) + 3, by omega⟩))) false =
                (List.finRange m).foldl (fun acc (i : Fin m) ↦
                  xor acc (((!b ⟨2 * i.val + 2, by omega⟩) &&
                    ((List.finRange (m - i.val - 1)).all fun j ↦
                      b ⟨2 * (i.val + j.val) + 3, by omega⟩)) &&
                    b ⟨2 * m + 1, by omega⟩)) false := by
              have hgen : ∀ (l : List (Fin m)) (init : Bool),
                  l.foldl (fun acc (i : Fin m) ↦
                    xor acc ((!b ⟨2 * i.val + 2, by omega⟩) &&
                      ((List.finRange (m + 1 - i.val - 1)).all fun j ↦
                        b ⟨2 * (i.val + j.val) + 3, by omega⟩))) init =
                  l.foldl (fun acc (i : Fin m) ↦
                    xor acc (((!b ⟨2 * i.val + 2, by omega⟩) &&
                      ((List.finRange (m - i.val - 1)).all fun j ↦
                        b ⟨2 * (i.val + j.val) + 3, by omega⟩)) &&
                      b ⟨2 * m + 1, by omega⟩)) init := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons x l ihl => intro init; simp only [List.foldl_cons, hstep x]; exact ihl _
              exact hgen _ false
            rw [hfeq]
            exact foldl_xor_and_right (List.finRange m) _ (b ⟨2 * m + 1, by omega⟩)
          rw [hrec, ih (by omega) (by omega), hbge (2 * m + 1) (by omega) (by omega),
            hbge (2 * m + 2) (by omega) (by omega)]
          have h1 : (⟨2 * m + 1 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m - 1, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h2 : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h3 : (⟨2 * m + 2 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h4 : (⟨2 * m + 2 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 1, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h5 : (⟨2 * (m + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 2, by omega⟩ :=
            fin_mk_eq' (by omega)
          rw [h1, h2, h3, h4, h5]
          cases a ⟨2 * m - 1, by omega⟩ <;> cases a ⟨2 * m, by omega⟩ <;>
            cases a ⟨2 * m + 1, by omega⟩ <;> cases a ⟨2 * m + 2, by omega⟩ <;> rfl
    exact hP k hk le_rfl

private lemma rule166_step2b_sum {k : ℕ} (hk : 1 ≤ k) (a b c : Fin (2 * k + 1) → Bool)
    (hc1 : c ⟨1, by omega⟩ = xor (a ⟨1, by omega⟩) ((!a ⟨2 * k, by omega⟩) && a ⟨0, by omega⟩))
    (hcge : ∀ (j : ℕ) (_hj1 : 2 ≤ j) (hj2 : j < 2 * k + 1), c ⟨j, hj2⟩ = b ⟨j, hj2⟩)
    (hbge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < 2 * k + 1),
      b ⟨j, hj2⟩ = xor (a ⟨j, hj2⟩) ((!a ⟨j - 2, by omega⟩) && a ⟨j - 1, by omega⟩)) :
    (List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2b k c i)) false =
      ((!a ⟨2 * k - 1, by omega⟩) && a ⟨2 * k, by omega⟩) := by
  let Q : (m : ℕ) → m ≤ k → Bool := fun m hm ↦
    (List.finRange m).foldl (fun acc i ↦
      xor acc ((!c ⟨2 * i.val + 1, by omega⟩) &&
        ((List.finRange (m - i.val)).all fun j ↦ c ⟨2 * (i.val + j.val) + 2, by omega⟩)))
      false
  have hQ_rec : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 ≤ k),
      Q (m + 1) hm2 =
        (xor (Q m (by omega)) (!b ⟨2 * m + 1, by omega⟩) && b ⟨2 * m + 2, by omega⟩) := by
    intro m hm1 hm2
    have hfr : List.finRange (m + 1) =
        ((List.finRange m).map fun i ↦ ⟨i.val, by omega⟩) ++ [⟨m, by omega⟩] := by
      apply List.ext_getElem
      · simp
      · intro idx h1 _
        simp only [List.length_finRange] at h1
        by_cases hlt : idx < m
        · rw [List.getElem_append_left (by simp [hlt])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have heq : idx = m := by omega
          simp [heq]
    simp only [Q, hfr, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    have hlast_term : ((!c ⟨2 * m + 1, by omega⟩) &&
        ((List.finRange (m + 1 - m)).all fun j ↦ c ⟨2 * (m + j.val) + 2, by omega⟩)) =
        ((!b ⟨2 * m + 1, by omega⟩) && b ⟨2 * m + 2, by omega⟩) := by
      have h1 : m + 1 - m = 1 := by omega
      have hfin : (List.finRange (m + 1 - m)).all (fun j ↦ c ⟨2 * (m + j.val) + 2, by omega⟩) =
          c ⟨2 * m + 2, by omega⟩ := by
        have hgen : ∀ (n : ℕ) (hn : n = 1) (hn' : ∀ j : Fin n, 2 * (m + j.val) + 2 < 2 * k + 1),
            (List.finRange n).all (fun j ↦ c ⟨2 * (m + j.val) + 2, hn' j⟩) =
              c ⟨2 * m + 2, by omega⟩ := by
          rintro _ rfl _; simp [List.finRange_succ]
        exact hgen (m + 1 - m) h1 (fun j ↦ by omega)
      rw [hfin, hcge (2 * m + 1) (by omega) (by omega), hcge (2 * m + 2) (by omega) (by omega)]
    rw [hlast_term]
    have hstep : ∀ i : Fin m,
        ((!c ⟨2 * i.val + 1, by omega⟩) &&
          ((List.finRange (m + 1 - i.val)).all fun j ↦ c ⟨2 * (i.val + j.val) + 2, by omega⟩)) =
        (((!c ⟨2 * i.val + 1, by omega⟩) &&
          ((List.finRange (m - i.val)).all fun j ↦ c ⟨2 * (i.val + j.val) + 2, by omega⟩)) &&
          b ⟨2 * m + 2, by omega⟩) := by
      intro i
      have hsplit : List.finRange (m + 1 - i.val) =
          ((List.finRange (m - i.val)).map fun j ↦ ⟨j.val, by omega⟩) ++
          [⟨m - i.val, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 _
          simp only [List.length_finRange] at h1
          by_cases hlt : idx < m - i.val
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have heq : idx = m - i.val := by omega
            simp [heq]
      rw [hsplit, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_assoc]
      have hfin : (⟨2 * (i.val + (m - i.val)) + 2, by omega⟩ : Fin (2 * k + 1)) =
          ⟨2 * m + 2, by omega⟩ := fin_mk_eq' (by omega)
      rw [hfin, hcge (2 * m + 2) (by omega) (by omega)]
      rfl
    have hfeq : (List.finRange m).foldl (fun acc (i : Fin m) ↦
        xor acc ((!c ⟨2 * i.val + 1, by omega⟩) &&
          ((List.finRange (m + 1 - i.val)).all fun j ↦
            c ⟨2 * (i.val + j.val) + 2, by omega⟩))) false =
        (List.finRange m).foldl (fun acc (i : Fin m) ↦
          xor acc (((!c ⟨2 * i.val + 1, by omega⟩) &&
            ((List.finRange (m - i.val)).all fun j ↦
              c ⟨2 * (i.val + j.val) + 2, by omega⟩)) &&
            b ⟨2 * m + 2, by omega⟩)) false := by
      have hgen : ∀ (l : List (Fin m)) (init : Bool),
          l.foldl (fun acc (i : Fin m) ↦
            xor acc ((!c ⟨2 * i.val + 1, by omega⟩) &&
              ((List.finRange (m + 1 - i.val)).all fun j ↦
                c ⟨2 * (i.val + j.val) + 2, by omega⟩))) init =
          l.foldl (fun acc (i : Fin m) ↦
            xor acc (((!c ⟨2 * i.val + 1, by omega⟩) &&
              ((List.finRange (m - i.val)).all fun j ↦
                c ⟨2 * (i.val + j.val) + 2, by omega⟩)) &&
              b ⟨2 * m + 2, by omega⟩)) init := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x l ihl => intro init; simp only [List.foldl_cons, hstep x]; exact ihl _
      exact hgen _ false
    rw [hfeq, foldl_xor_and_right]
    generalize List.foldl (fun acc (i : Fin m) ↦
      xor acc ((!c ⟨2 * i.val + 1, by omega⟩) &&
        ((List.finRange (m - i.val)).all fun j ↦ c ⟨2 * (i.val + j.val) + 2, by omega⟩)))
      false (List.finRange m) = q
    cases q <;> cases b ⟨2 * m + 1, by omega⟩ <;> cases b ⟨2 * m + 2, by omega⟩ <;> rfl
  change Q k le_rfl = ((!a ⟨2 * k - 1, by omega⟩) && a ⟨2 * k, by omega⟩)
  by_cases hcase : ((!a ⟨2 * k, by omega⟩) && a ⟨0, by omega⟩) = false
  · have hc1' : c ⟨1, by omega⟩ = a ⟨1, by omega⟩ := by rw [hc1, hcase, Bool.xor_false]
    have hQ1 : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ k),
        Q m hm2 = ((!a ⟨2 * m - 1, by omega⟩) && a ⟨2 * m, by omega⟩) := by
      intro m
      induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro _ hm2
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Q, List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
            List.foldl_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor,
            Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
          rw [hc1', hcge 2 (by omega) (by omega), hbge 2 (by omega) (by omega)]
          cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;> cases a ⟨2, by omega⟩ <;> rfl
        · rw [hQ_rec m (by omega) hm2, ih (by omega) (by omega),
            hbge (2 * m + 1) (by omega) (by omega), hbge (2 * m + 2) (by omega) (by omega)]
          have h1 : (⟨2 * m + 1 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m - 1, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h2 : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h3 : (⟨2 * m + 2 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h4 : (⟨2 * m + 2 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 1, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h5 : (⟨2 * (m + 1) - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 1, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h6 : (⟨2 * (m + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 2, by omega⟩ :=
            fin_mk_eq' (by omega)
          rw [h1, h2, h3, h4, h5, h6]
          cases a ⟨2 * m - 1, by omega⟩ <;> cases a ⟨2 * m, by omega⟩ <;>
            cases a ⟨2 * m + 1, by omega⟩ <;> cases a ⟨2 * m + 2, by omega⟩ <;> rfl
    exact hQ1 k hk le_rfl
  · have ha2k : a ⟨2 * k, by omega⟩ = false := by
      cases h2k : a ⟨2 * k, by omega⟩
      · rfl
      · exfalso; apply hcase; rw [h2k]; rfl
    have ha0 : a ⟨0, by omega⟩ = true := by
      cases h0 : a ⟨0, by omega⟩
      · exfalso; apply hcase; rw [h0, Bool.and_false]
      · rfl
    rw [ha2k, Bool.and_false]
    have hQ0 : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ k),
        a ⟨2 * m, by omega⟩ = false → Q m hm2 = false := by
      intro m
      induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro _ hm2 ha_even
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Q, List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
            List.foldl_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor,
            Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
          rw [hcge 2 (by omega) (by omega), hbge 2 (by omega) (by omega), ha0, ha_even]
          simp
        · rw [hQ_rec m (by omega) hm2, hbge (2 * m + 1) (by omega) (by omega),
            hbge (2 * m + 2) (by omega) (by omega)]
          have h2 : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h3 : (⟨2 * m + 2 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h4 : (⟨2 * m + 2 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 1, by omega⟩ :=
            fin_mk_eq' (by omega)
          have h6 : (⟨2 * (m + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * m + 2, by omega⟩ :=
            fin_mk_eq' (by omega)
          rw [h2, h3, h4]
          rw [h6] at ha_even
          rw [ha_even]
          cases h2m : a ⟨2 * m, by omega⟩
          · rw [ih (by omega) (by omega) h2m]
            cases a ⟨2 * m + 1, by omega⟩ <;> simp
          · simp
    exact hQ0 k hk le_rfl ha2k

/-- **Section 4.5 (`main.tex:193-213`)**: `circuit166 N` implements Rule 166 under periodic
boundary conditions for every odd `N`. -/
theorem circuit166_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit166 N) (ecaStep 166 .periodic N) := by
  obtain ⟨k, rfl⟩ := hOdd
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [circuitImplements_iff]
  by_cases hk0 : k = 0
  · subst hk0
    intro a
    have hcirc1 : circuit166 (2 * 0 + 1) = circuit170 1 := by
      simp [circuit166, rule166Step1Aux, rule166Step2a, rule166Step2b]
    rw [hcirc1, (circuit170_implements 1).eval_ket]
    congr 1
    funext i
    fin_cases i
    simp [ecaStep_apply, rule170_ruleBit, rule166_ruleBit, leftNeighbor_periodic,
      rightNeighbor_periodic]
  · have hk : 1 ≤ k := by omega
    intro a
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hcirc : circuit166 (2 * k + 1) =
        rule166Step1Aux (2 * k + 1) (2 * k + 1 - 2) le_rfl ++
          rule166Step2a k ++ rule166Step2b k ++ circuit170 (2 * k + 1) := by
      simp only [circuit166, hmod, ↓reduceDIte]
      have hsub : ∀ (m : ℕ) (hm : m = k) (heq : 2 * m + 1 = 2 * k + 1),
          (heq ▸ rule166Step2a m : Circuit (2 * k + 1)) = rule166Step2a k ∧
          (heq ▸ rule166Step2b m : Circuit (2 * k + 1)) = rule166Step2b k := by
        rintro _ rfl _; exact ⟨rfl, rfl⟩
      have ⟨h1, h2⟩ := hsub ((2 * k + 1) / 2) hdiv (by omega)
      rw [h1, h2]
    rw [hcirc, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      rule166Step1Aux_eval, rule166Step2a_eval k hk, rule166Step2b_eval k,
      (circuit170_implements (2 * k + 1)).eval_ket]
    set b : Fin (2 * k + 1) → Bool := fun i ↦
      if h : i.val < 2 * k + 1 - (2 * k + 1 - 2) then a i
      else xor (a i) ((!a ⟨i.val - 2, by omega⟩) && a ⟨i.val - 1, by omega⟩)
    have hb0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
      have hlt : 0 < 2 * k + 1 - (2 * k + 1 - 2) := by omega
      simp only [b, hlt, ↓reduceDIte]
    have hb1 : b ⟨1, by omega⟩ = a ⟨1, by omega⟩ := by
      have hlt : 1 < 2 * k + 1 - (2 * k + 1 - 2) := by omega
      simp only [b, hlt, ↓reduceDIte]
    have hbge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < 2 * k + 1),
        b ⟨j, hj2⟩ = xor (a ⟨j, hj2⟩) ((!a ⟨j - 2, by omega⟩) && a ⟨j - 1, by omega⟩) := by
      intro j hj1 hj2
      have hnot : ¬(j < 2 * k + 1 - (2 * k + 1 - 2)) := by omega
      simp only [b, hnot, ↓reduceDIte]
    set c : Fin (2 * k + 1) → Bool := Function.update b ⟨1, by omega⟩
      ((List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2a k b i)) (b ⟨1, by omega⟩))
    have hc1 : c ⟨1, by omega⟩ =
        xor (a ⟨1, by omega⟩) ((!a ⟨2 * k, by omega⟩) && a ⟨0, by omega⟩) := by
      simp only [c, Function.update_self, hb1]
      rw [foldl_xor_init', rule166_step2a_sum hk a b hb0 hbge]
    have hc0 : c ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
      dsimp only [c]
      rw [Function.update_of_ne (fin_mk_ne' (by omega) (by omega) (by omega)), hb0]
    have hcge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < 2 * k + 1), c ⟨j, hj2⟩ = b ⟨j, hj2⟩ := by
      intro j hj1 hj2
      dsimp only [c]
      apply Function.update_of_ne
      exact fin_mk_ne' hj2 (by omega) (by omega)
    have hsum2b : (List.finRange k).foldl (fun acc i ↦ xor acc (rule166Term2b k c i))
        (c ⟨0, by omega⟩) =
        xor (a ⟨0, by omega⟩) ((!a ⟨2 * k - 1, by omega⟩) && a ⟨2 * k, by omega⟩) := by
      rw [foldl_xor_init', hc0, rule166_step2b_sum hk a b c hc1 hcge hbge]
    congr 1
    funext i
    simp only [ecaStep_apply, rule170_ruleBit, rule166_ruleBit, leftNeighbor_periodic,
      rightNeighbor_periodic]
    by_cases h0 : i.val = 0
    · have hmod' : (i.val + 1) % (2 * k + 1) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
          ⟨1, by omega⟩ := fin_mk_eq' hmod'
      rw [hfin, Function.update_of_ne (fin_mk_ne' (by omega) (by omega) (by omega)), hc1]
      have hleft : (⟨(i.val + (2 * k + 1) - 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ := fin_mk_eq' (by
        rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hleft, hi0]
    · by_cases hlast : i.val = 2 * k
      · have hmod' : (i.val + 1) % (2 * k + 1) = 0 := by rw [hlast, Nat.mod_self]
        have hfin : (⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
            ⟨0, by omega⟩ := fin_mk_eq' hmod'
        rw [hfin, Function.update_self, hsum2b]
        have hleft : (⟨(i.val + (2 * k + 1) - 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (2 * k + 1)) = ⟨2 * k - 1, by omega⟩ := fin_mk_eq' (by
          have : i.val + (2 * k + 1) - 1 = (2 * k - 1) + (2 * k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have hiN : i = ⟨2 * k, by omega⟩ := Fin.ext hlast
        rw [hleft, hiN]
      · have hmod' : (i.val + 1) % (2 * k + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
            ⟨i.val + 1, by omega⟩ := fin_mk_eq' hmod'
        rw [hfin, Function.update_of_ne (fin_mk_ne' (by omega) (by omega) (by omega)),
          hcge (i.val + 1) (by omega) (by omega), hbge (i.val + 1) (by omega) (by omega)]
        have hleft : (⟨(i.val + (2 * k + 1) - 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (2 * k + 1)) = ⟨i.val - 1, by omega⟩ := fin_mk_eq' (by
          have : i.val + (2 * k + 1) - 1 = (i.val - 1) + (2 * k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have hsub1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (2 * k + 1)) = i := Fin.ext rfl
        have hsub2 : (⟨i.val + 1 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨i.val - 1, by omega⟩ :=
          fin_mk_eq' (by omega)
        rw [hleft, hsub1, hsub2]

end Papers.arxiv_2501_06648
