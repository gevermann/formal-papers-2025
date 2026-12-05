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

public import Papers.arxiv_2501_06648.Defs
import Mathlib.Tactic.FinCases

/-!
# Quantum Circuits for Core Linear ECA Rules: 170, 60, 90, and 150 (Sections 4.1–4.4)

Constructs and verifies the quantum circuits for the first four core Elementary Cellular Automata
rules of Section 4 of Dmytro Fedoriaka, *Quantum Circuits for Elementary Cellular Automata*
(`arXiv:2501.06648`, `main.tex:128-191`); Rule 166 (§4.5) is formalized in `Rule166Circuit.lean`:

* **Rule 170** (§4.1, `main.tex:128-134`): left circular shift via `N - 1` `SWAP` gates (periodic
  BC, all `N ≥ 1`).
* **Rule 60** (§4.2, `main.tex:136-138`): `N - 1` descending `CNOT` gates (fixed BC, all `N ≥ 1`).
* **Rule 90** (§4.3, `main.tex:140-156`): 3-step circuit using `CNOT` and `SWAP` (fixed BC, even
  `N ≥ 2`), with the Figure 1c index corrections (`i = N - 3, N - 4, ..., 0` in Step 1 and
  `i = N - 2, N - 4, ..., 2` excluding `0` in Step 2).
* **Rule 150** (§4.4, `main.tex:158-191`): 3-step circuit in three cases — periodic BC with
  `N % 3 = 1`, periodic BC with `N % 3 = 2`, and fixed BC with `N % 3 ∈ {0, 1}`.

## Main definitions

* `Papers.arxiv_2501_06648.circuit170`, `circuit60`, `circuit90`, `circuit150`.

## Main results

* `Papers.arxiv_2501_06648.circuit170_implements`, `circuit60_implements`,
  `circuit90_implements`, `circuit150_periodic_implements`, `circuit150_fixed_implements`:
  exact correctness on all computational basis states.
* Gate-count (`O(N)`) and maximum-gate-arity (`≤ 2`) bounds for each of the four linear core
  circuits (`main.tex:259-262`).
-/

public section

namespace Papers.arxiv_2501_06648

open Cslib.Quantum

private lemma fin_mk_ne {N a b : ℕ} (ha : a < N) (hb : b < N) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma fin_mk_eq {N a b : ℕ} {ha : a < N} {hb : b < N} (h : a = b) :
    (⟨a, ha⟩ : Fin N) = ⟨b, hb⟩ :=
  Fin.ext h

/-! ### Compact Boolean formulas for the 5 core rules -/

/-- Rule 170 formula: `a*_i = a_{i+1}` (`main.tex:130`). -/
theorem rule170_ruleBit (l c ri : Bool) : ruleBit 170 l c ri = ri := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 60 formula: `a*_i = a_{i-1} ⊕ a_i` (`main.tex:138`). -/
theorem rule60_ruleBit (l c ri : Bool) : ruleBit 60 l c ri = xor l c := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 90 formula: `a*_i = a_{i-1} ⊕ a_{i+1}` (`main.tex:146`). -/
theorem rule90_ruleBit (l c ri : Bool) : ruleBit 90 l c ri = xor l ri := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 150 formula: `a*_i = a_{i-1} ⊕ a_i ⊕ a_{i+1}` (`main.tex:160`). -/
theorem rule150_ruleBit (l c ri : Bool) : ruleBit 150 l c ri = xor (xor l c) ri := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 166 formula: `a*_i = a_{i+1} ⊕ (¬a_{i-1} ∧ a_i)` (`main.tex:195`). -/
theorem rule166_ruleBit (l c ri : Bool) : ruleBit 166 l c ri = xor ri ((!l) && c) := by
  cases l <;> cases c <;> cases ri <;> decide

/-! ### Shared CNOT-fan helper -/

/-- Apply `CNOT(c, t)` sequentially for each `c` in `cs` (all distinct from target `t`). -/
private noncomputable def cnotOnto {N : ℕ} (t : Fin N) :
    (cs : List (Fin N)) → (∀ c ∈ cs, c ≠ t) → Circuit N
  | [], _ => []
  | c :: cs, h =>
    placeCnot c t (h c List.mem_cons_self) ::
      cnotOnto t cs (fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc'))

private lemma length_cnotOnto {N : ℕ} (t : Fin N) (cs : List (Fin N))
    (h : ∀ c ∈ cs, c ≠ t) : (cnotOnto t cs h).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [cnotOnto, ih]

private lemma allGatesArityLe_cnotOnto {N : ℕ} (t : Fin N) (cs : List (Fin N))
    (h : ∀ c ∈ cs, c ≠ t) : AllGatesArityLe 2 (cnotOnto t cs h) := by
  induction cs with
  | nil => exact allGatesArityLe_nil
  | cons c cs ih =>
    exact allGatesArityLe_cons (by rw [arity_placeCnot]) (ih _)

private lemma circuitImplements_cnotOnto {N : ℕ} (t : Fin N) (cs : List (Fin N))
    (h : ∀ c ∈ cs, c ≠ t) :
    CircuitImplements (cnotOnto t cs h)
      (fun a ↦ Function.update a t (cs.foldl (fun acc c ↦ xor acc (a c)) (a t))) := by
  induction cs with
  | nil =>
    rw [circuitImplements_iff]
    intro a
    simp only [cnotOnto, Circuit.eval_nil, List.foldl_nil]
    congr 1
    funext i
    rcases eq_or_ne i t with rfl | hi
    · simp
    · simp [hi]
  | cons c cs ih =>
    rw [circuitImplements_iff]
    intro a
    have hcs : ∀ c' ∈ cs, c' ≠ t := fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc')
    rw [cnotOnto, Circuit.eval_cons, eval_placeCnot_ket, (ih hcs).eval_ket]
    congr 1
    funext i
    rcases eq_or_ne i t with rfl | hi
    · simp only [Function.update_self, List.foldl_cons]
      have hfold : ∀ (l : List (Fin N)) (hl : ∀ x ∈ l, x ≠ i) (init : Bool),
          l.foldl (fun acc x ↦ xor acc (Function.update a i (xor (a i) (a c)) x)) init =
          l.foldl (fun acc x ↦ xor acc (a x)) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons x l ihl =>
          intro hl init
          simp only [List.foldl_cons, Function.update_of_ne (hl x List.mem_cons_self)]
          exact ihl (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) _
      exact hfold cs hcs (xor (a i) (a c))
    · simp [Function.update_of_ne hi]

/-! ### Section 4.1: Rule 170 (left circular shift) -/

private noncomputable def leftShiftAux (N : ℕ) : (k : ℕ) → k ≤ N - 1 → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    leftShiftAux N k (by omega) ++
      [placeSwap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (fin_mk_ne (by omega) (by omega) (by omega))]

/-- Quantum circuit for Rule 170 (periodic BC, `main.tex:128-134`): `N - 1` adjacent `SWAP` gates
`SWAP(q_0, q_1); SWAP(q_1, q_2); …; SWAP(q_{N-2}, q_{N-1})`. -/
noncomputable def circuit170 (N : ℕ) : Circuit N :=
  leftShiftAux N (N - 1) le_rfl

/-- Gate count of `circuit170 N` is `N - 1` (`main.tex:133`). -/
theorem length_circuit170 (N : ℕ) : (circuit170 N).length = N - 1 := by
  have h : ∀ (k : ℕ) (hk : k ≤ N - 1), (leftShiftAux N k hk).length = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp [leftShiftAux, ih]
  exact h (N - 1) le_rfl

/-- Every gate in `circuit170 N` acts on at most 2 qubits. -/
theorem allGatesArityLe_circuit170 (N : ℕ) : AllGatesArityLe 2 (circuit170 N) := by
  have h : ∀ (k : ℕ) (hk : k ≤ N - 1), AllGatesArityLe 2 (leftShiftAux N k hk) := by
    intro k
    induction k with
    | zero => intro _; exact allGatesArityLe_nil
    | succ k ih =>
      intro hk
      exact allGatesArityLe_append (ih (by omega))
        (allGatesArityLe_singleton (by rw [arity_placeSwap]))
  exact h (N - 1) le_rfl

private lemma leftShiftAux_eval (N : ℕ) (k : ℕ) (hk : k ≤ N - 1) (a : Fin N → Bool) :
    (leftShiftAux N k hk).eval (ket a) =
      ket (fun i : Fin N ↦
        if h1 : i.val < k then a ⟨i.val + 1, by omega⟩
        else if i.val = k then a ⟨0, i.pos⟩
        else a i) := by
  induction k with
  | zero =>
    simp only [leftShiftAux, Circuit.eval_nil]
    congr 1
    funext i
    by_cases h0 : i.val = 0
    · simp only [Nat.not_lt_zero, ↓reduceDIte, h0, ↓reduceIte]
      congr 1; exact Fin.ext h0
    · simp [h0]
  | succ k ih =>
    rw [leftShiftAux, Circuit.eval_append, ih (by omega)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeSwap_ket]
    congr 1
    funext i
    simp only [Function.comp_apply]
    by_cases hik : i.val = k
    · have hi : i = ⟨k, by omega⟩ := Fin.ext hik
      rw [hi, Equiv.swap_apply_left]
      have hk1 : ¬(k + 1 < k) := by omega
      simp [hk1]
    · by_cases hik1 : i.val = k + 1
      · have hi : i = ⟨k + 1, by omega⟩ := Fin.ext hik1
        rw [hi, Equiv.swap_apply_right]
        simp
      · have hne1 : i ≠ ⟨k, by omega⟩ := fun h ↦ hik (congrArg Fin.val h)
        have hne2 : i ≠ ⟨k + 1, by omega⟩ := fun h ↦ hik1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        by_cases hlt : i.val < k
        · have hlt' : i.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(i.val < k + 1) := by omega
          simp [hlt, hlt', hik, hik1]

/-- **Section 4.1 (`main.tex:128-134`)**: `circuit170 N` implements Rule 170 under periodic
boundary conditions for all `N`. -/
theorem circuit170_implements (N : ℕ) :
    CircuitImplements (circuit170 N) (ecaStep 170 .periodic N) := by
  rw [circuitImplements_iff]
  intro a
  rw [circuit170, leftShiftAux_eval]
  congr 1
  funext i
  have hN : 0 < N := i.pos
  simp only [ecaStep_apply, rule170_ruleBit, rightNeighbor_periodic]
  by_cases hlt : i.val < N - 1
  · simp only [hlt, ↓reduceDIte]
    congr 1
    exact fin_mk_eq (Nat.mod_eq_of_lt (by omega)).symm
  · have heq : i.val = N - 1 := by omega
    simp only [hlt, ↓reduceDIte]
    simp only [heq, ↓reduceIte]
    congr 1
    have hmod : (N - 1 + 1) % N = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    exact fin_mk_eq hmod.symm

/-! ### Section 4.2: Rule 60 -/

private noncomputable def circuit60Aux (N : ℕ) : (k : ℕ) → k ≤ N - 1 → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    circuit60Aux N k (by omega) ++
      [placeCnot ⟨N - 2 - k, by omega⟩ ⟨N - 1 - k, by omega⟩
        (fin_mk_ne (by omega) (by omega) (by omega))]

/-- Quantum circuit for Rule 60 (fixed BC, `main.tex:136-138`): `CNOT(q_i, q_{i+1})` for
`i = N - 2, N - 3, …, 0`. -/
noncomputable def circuit60 (N : ℕ) : Circuit N :=
  circuit60Aux N (N - 1) le_rfl

/-- Gate count of `circuit60 N` is `N - 1` (`main.tex:138`). -/
theorem length_circuit60 (N : ℕ) : (circuit60 N).length = N - 1 := by
  have h : ∀ (k : ℕ) (hk : k ≤ N - 1), (circuit60Aux N k hk).length = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp [circuit60Aux, ih]
  exact h (N - 1) le_rfl

/-- Every gate in `circuit60 N` acts on at most 2 qubits. -/
theorem allGatesArityLe_circuit60 (N : ℕ) : AllGatesArityLe 2 (circuit60 N) := by
  have h : ∀ (k : ℕ) (hk : k ≤ N - 1), AllGatesArityLe 2 (circuit60Aux N k hk) := by
    intro k
    induction k with
    | zero => intro _; exact allGatesArityLe_nil
    | succ k ih =>
      intro hk
      exact allGatesArityLe_append (ih (by omega))
        (allGatesArityLe_singleton (by rw [arity_placeCnot]))
  exact h (N - 1) le_rfl

private lemma circuit60Aux_eval (N : ℕ) (k : ℕ) (hk : k ≤ N - 1) (a : Fin N → Bool) :
    (circuit60Aux N k hk).eval (ket a) =
      ket (fun i : Fin N ↦
        if i.val < N - k then a i else xor (a ⟨i.val - 1, by omega⟩) (a i)) := by
  induction k with
  | zero =>
    simp only [circuit60Aux, Circuit.eval_nil]
    congr 1
    funext i
    simp [i.isLt]
  | succ k ih =>
    rw [circuit60Aux, Circuit.eval_append, ih (by omega)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
    congr 1
    funext i
    by_cases hi : i.val = N - 1 - k
    · have hfin : i = ⟨N - 1 - k, by omega⟩ := Fin.ext hi
      rw [hfin, Function.update_self]
      have hlt1 : N - 1 - k < N - k := by omega
      have hlt2 : N - 2 - k < N - k := by omega
      have hnot : ¬(N - 1 - k < N - (k + 1)) := by omega
      simp only [hlt1, hlt2, hnot, ↓reduceIte]
      have hsub : (⟨N - 1 - k - 1, by omega⟩ : Fin N) = ⟨N - 2 - k, by omega⟩ :=
        fin_mk_eq (by omega)
      rw [hsub, Bool.xor_comm]
    · have hne : i ≠ ⟨N - 1 - k, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      by_cases hlt : i.val < N - (k + 1)
      · have hlt' : i.val < N - k := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(i.val < N - k) := by omega
        simp [hlt, hlt']

/-- **Section 4.2 (`main.tex:136-138`)**: `circuit60 N` implements Rule 60 under fixed boundary
conditions for all `N`. -/
theorem circuit60_implements (N : ℕ) :
    CircuitImplements (circuit60 N) (ecaStep 60 .fixed N) := by
  rw [circuitImplements_iff]
  intro a
  rw [circuit60, circuit60Aux_eval]
  congr 1
  funext i
  have hN : 0 < N := i.pos
  simp only [ecaStep_apply, rule60_ruleBit, leftNeighbor_fixed]
  by_cases h0 : i.val = 0
  · have hlt : i.val < N - (N - 1) := by omega
    simp only [hlt, ↓reduceIte]
    simp only [h0, ↓reduceDIte, Bool.false_xor]
  · have hnot : ¬(i.val < N - (N - 1)) := by omega
    simp only [hnot, ↓reduceIte]
    simp only [h0, ↓reduceDIte]

/-! ### Section 4.3: Rule 90 -/

private noncomputable def rule90Step1Aux (N : ℕ) : (k : ℕ) → k ≤ N - 2 → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    rule90Step1Aux N k (by omega) ++
      [placeCnot ⟨N - 3 - k, by omega⟩ ⟨N - 1 - k, by omega⟩
        (fin_mk_ne (by omega) (by omega) (by omega))]

private lemma length_rule90Step1Aux (N k : ℕ) (hk : k ≤ N - 2) :
    (rule90Step1Aux N k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rule90Step1Aux, ih]

private lemma allGatesArityLe_rule90Step1Aux (N k : ℕ) (hk : k ≤ N - 2) :
    AllGatesArityLe 2 (rule90Step1Aux N k hk) := by
  induction k with
  | zero => exact allGatesArityLe_nil
  | succ k ih =>
    exact allGatesArityLe_append (ih (by omega))
      (allGatesArityLe_singleton (by rw [arity_placeCnot]))

private lemma rule90Step1Aux_eval (N k : ℕ) (hk : k ≤ N - 2) (a : Fin N → Bool) :
    (rule90Step1Aux N k hk).eval (ket a) =
      ket (fun i : Fin N ↦
        if h : i.val < N - k then a i else xor (a ⟨i.val - 2, by omega⟩) (a i)) := by
  induction k with
  | zero =>
    simp only [rule90Step1Aux, Circuit.eval_nil]
    congr 1; funext i; simp [i.isLt]
  | succ k ih =>
    rw [rule90Step1Aux, Circuit.eval_append, ih (by omega)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
    congr 1
    funext i
    by_cases hi : i.val = N - 1 - k
    · have hfin : i = ⟨N - 1 - k, by omega⟩ := Fin.ext hi
      rw [hfin, Function.update_self]
      have hlt1 : N - 1 - k < N - k := by omega
      have hlt2 : N - 3 - k < N - k := by omega
      have hnot : ¬(N - 1 - k < N - (k + 1)) := by omega
      simp only [hlt1, hlt2, hnot, ↓reduceDIte]
      have hsub : (⟨N - 1 - k - 2, by omega⟩ : Fin N) = ⟨N - 3 - k, by omega⟩ :=
        fin_mk_eq (by omega)
      rw [hsub, Bool.xor_comm]
    · have hne : i ≠ ⟨N - 1 - k, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      by_cases hlt : i.val < N - (k + 1)
      · have hlt' : i.val < N - k := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(i.val < N - k) := by omega
        simp [hlt, hlt']

private noncomputable def rule90Step2Aux (N : ℕ) : (k : ℕ) → 2 * k + 2 ≤ N → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    rule90Step2Aux N k (by omega) ++
      [placeCnot ⟨N - 2 - 2 * k, by omega⟩ ⟨0, by omega⟩
        (fin_mk_ne (by omega) (by omega) (by omega))]

private lemma length_rule90Step2Aux (N k : ℕ) (hk : 2 * k + 2 ≤ N) :
    (rule90Step2Aux N k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rule90Step2Aux, ih]

private lemma allGatesArityLe_rule90Step2Aux (N k : ℕ) (hk : 2 * k + 2 ≤ N) :
    AllGatesArityLe 2 (rule90Step2Aux N k hk) := by
  induction k with
  | zero => exact allGatesArityLe_nil
  | succ k ih =>
    exact allGatesArityLe_append (ih (by omega))
      (allGatesArityLe_singleton (by rw [arity_placeCnot]))

/-- Quantum circuit for Rule 90 (fixed BC, even `N ≥ 2`, `main.tex:148-156`, Figure 1c):
- Step 1: `CNOT(q_i, q_{i+2})` for `i = N - 3, N - 4, …, 0`;
- Step 2: `CNOT(q_i, q_0)` for `i = N - 2, N - 4, …, 2`;
- Step 3: left circular shift (`circuit170 N`). -/
noncomputable def circuit90 (N : ℕ) : Circuit N :=
  if h : 2 ≤ N then
    rule90Step1Aux N (N - 2) le_rfl ++
      rule90Step2Aux N (N / 2 - 1) (by omega) ++
      circuit170 N
  else []

/-- Gate count of `circuit90 N` is at most `3 * N` (`O(N)`). -/
theorem length_circuit90_le (N : ℕ) : (circuit90 N).length ≤ 3 * N := by
  unfold circuit90
  split_ifs with h
  · simp only [List.length_append, length_rule90Step1Aux, length_rule90Step2Aux, length_circuit170]
    omega
  · simp

/-- Every gate in `circuit90 N` acts on at most 2 qubits. -/
theorem allGatesArityLe_circuit90 (N : ℕ) : AllGatesArityLe 2 (circuit90 N) := by
  unfold circuit90
  split_ifs with h
  · exact allGatesArityLe_append
      (allGatesArityLe_append (allGatesArityLe_rule90Step1Aux N _ _)
        (allGatesArityLe_rule90Step2Aux N _ _))
      (allGatesArityLe_circuit170 N)
  · exact allGatesArityLe_nil

/-- **Section 4.3 (`main.tex:140-156`)**: `circuit90 N` implements Rule 90 under fixed boundary
conditions for every even `N ≥ 2`. -/
theorem circuit90_implements (N : ℕ) (hN : 2 ≤ N) (hEven : Even N) :
    CircuitImplements (circuit90 N) (ecaStep 90 .fixed N) := by
  obtain ⟨m, rfl⟩ := hEven
  have hm : 1 ≤ m := by omega
  rw [circuitImplements_iff]
  intro a
  simp only [circuit90, hN, ↓reduceDIte, Circuit.eval_append, rule90Step1Aux_eval]
  set b : Fin (m + m) → Bool := fun i ↦
    if h : i.val < m + m - (m + m - 2) then a i else xor (a ⟨i.val - 2, by omega⟩) (a i)
  have hb0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
    have hlt : 0 < m + m - (m + m - 2) := by omega
    simp [b, hlt]
  have hb1 : b ⟨1, by omega⟩ = a ⟨1, by omega⟩ := by
    have hlt : 1 < m + m - (m + m - 2) := by omega
    simp [b, hlt]
  have hbge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < m + m),
      b ⟨j, hj2⟩ = xor (a ⟨j - 2, by omega⟩) (a ⟨j, hj2⟩) := by
    intro j hj1 hj2
    have hnot : ¬(j < m + m - (m + m - 2)) := by omega
    simp [b, hnot]
  have hstep2 : ∀ (k : ℕ) (hk : 2 * k + 2 ≤ m + m),
      (rule90Step2Aux (m + m) k hk).eval (ket b) =
        ket (Function.update b ⟨0, by omega⟩
          (xor (a ⟨0, by omega⟩)
            (xor (a ⟨m + m - 2 - 2 * k, by omega⟩) (a ⟨m + m - 2, by omega⟩)))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [rule90Step2Aux, Circuit.eval_nil]
      congr 1
      funext i
      rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi
      · simp [hb0]
      · simp [Function.update_of_ne hi]
    | succ k ih =>
      intro hk
      rw [rule90Step2Aux, Circuit.eval_append, ih (by omega)]
      simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
      congr 1
      funext i
      have hne0 : (⟨m + m - 2 - 2 * k, by omega⟩ : Fin (m + m)) ≠ ⟨0, by omega⟩ :=
        fin_mk_ne (by omega) (by omega) (by omega)
      rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi
      · simp only [Function.update_self, Function.update_of_ne hne0]
        rw [hbge (m + m - 2 - 2 * k) (by omega) (by omega)]
        have hsub : (⟨m + m - 2 - 2 * k - 2, by omega⟩ : Fin (m + m)) =
            ⟨m + m - 2 - 2 * (k + 1), by omega⟩ := fin_mk_eq (by omega)
        rw [hsub]
        cases a ⟨0, by omega⟩ <;> cases a ⟨m + m - 2 - 2 * k, by omega⟩ <;>
          cases a ⟨m + m - 2, by omega⟩ <;> cases a ⟨m + m - 2 - 2 * (k + 1), by omega⟩ <;> rfl
      · simp [Function.update_of_ne hi]
  rw [hstep2 ((m + m) / 2 - 1) (by omega), (circuit170_implements (m + m)).eval_ket]
  congr 1
  funext i
  simp only [ecaStep_apply, rule170_ruleBit, rule90_ruleBit, leftNeighbor_fixed,
    rightNeighbor_periodic, rightNeighbor_fixed]
  by_cases hlast : i.val + 1 < m + m
  · have hmod : (i.val + 1) % (m + m) = i.val + 1 := Nat.mod_eq_of_lt hlast
    have hfin : (⟨(i.val + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)) =
        ⟨i.val + 1, hlast⟩ := fin_mk_eq hmod
    have hne0 : (⟨i.val + 1, hlast⟩ : Fin (m + m)) ≠ ⟨0, by omega⟩ :=
      fin_mk_ne hlast (by omega) (by omega)
    rw [hfin, Function.update_of_ne hne0]
    simp only [hlast, ↓reduceDIte]
    by_cases h0 : i.val = 0
    · have h1 : (⟨i.val + 1, hlast⟩ : Fin (m + m)) = ⟨1, by omega⟩ := fin_mk_eq (by omega)
      rw [h1, hb1]
      simp only [h0, ↓reduceDIte, Bool.false_xor]
    · rw [hbge (i.val + 1) (by omega) hlast]
      simp only [h0, ↓reduceDIte]
      have hsub : (⟨i.val + 1 - 2, by omega⟩ : Fin (m + m)) = ⟨i.val - 1, by omega⟩ :=
        fin_mk_eq (by omega)
      rw [hsub]
  · have hi_last : i.val = m + m - 1 := by omega
    have hne0 : i.val ≠ 0 := by omega
    have hmod : (i.val + 1) % (m + m) = 0 := by
      rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hfin : (⟨(i.val + 1) % (m + m), Nat.mod_lt _ (by omega)⟩ : Fin (m + m)) =
        ⟨0, by omega⟩ := fin_mk_eq hmod
    rw [hfin, Function.update_self]
    simp only [hlast, hne0, ↓reduceDIte, Bool.xor_false]
    have hzero : (⟨m + m - 2 - 2 * ((m + m) / 2 - 1), by omega⟩ : Fin (m + m)) =
        ⟨0, by omega⟩ := fin_mk_eq (by omega)
    have hsub : (⟨i.val - 1, by omega⟩ : Fin (m + m)) = ⟨m + m - 2, by omega⟩ :=
      fin_mk_eq (by omega)
    rw [hzero, hsub]
    simp

/-! ### Section 4.4: Rule 150 (all three cases) -/

private noncomputable def rule150Step1Aux (N : ℕ) : (k : ℕ) → k ≤ N - 2 → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    rule150Step1Aux N k (by omega) ++
      [placeCnot ⟨N - 3 - k, by omega⟩ ⟨N - 1 - k, by omega⟩
          (fin_mk_ne (by omega) (by omega) (by omega)),
       placeCnot ⟨N - 2 - k, by omega⟩ ⟨N - 1 - k, by omega⟩
          (fin_mk_ne (by omega) (by omega) (by omega))]

private lemma length_rule150Step1Aux (N k : ℕ) (hk : k ≤ N - 2) :
    (rule150Step1Aux N k hk).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rule150Step1Aux, ih]; omega

private lemma allGatesArityLe_rule150Step1Aux (N k : ℕ) (hk : k ≤ N - 2) :
    AllGatesArityLe 2 (rule150Step1Aux N k hk) := by
  induction k with
  | zero => exact allGatesArityLe_nil
  | succ k ih =>
    exact allGatesArityLe_append (ih (by omega))
      (allGatesArityLe_cons (by rw [arity_placeCnot])
        (allGatesArityLe_singleton (by rw [arity_placeCnot])))

private lemma rule150Step1Aux_eval (N k : ℕ) (hk : k ≤ N - 2) (a : Fin N → Bool) :
    (rule150Step1Aux N k hk).eval (ket a) =
      ket (fun i : Fin N ↦
        if h : i.val < N - k then a i
        else xor (xor (a ⟨i.val - 2, by omega⟩) (a ⟨i.val - 1, by omega⟩)) (a i)) := by
  induction k with
  | zero =>
    simp only [rule150Step1Aux, Circuit.eval_nil]
    congr 1; funext i; simp [i.isLt]
  | succ k ih =>
    rw [rule150Step1Aux, Circuit.eval_append, ih (by omega)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket]
    congr 1
    funext i
    have hne_prev : (⟨N - 2 - k, by omega⟩ : Fin N) ≠ ⟨N - 1 - k, by omega⟩ :=
      fin_mk_ne (by omega) (by omega) (by omega)
    by_cases hi : i.val = N - 1 - k
    · have hfin : i = ⟨N - 1 - k, by omega⟩ := Fin.ext hi
      rw [hfin, Function.update_self, Function.update_self, Function.update_of_ne hne_prev]
      have hlt1 : N - 1 - k < N - k := by omega
      have hlt2 : N - 2 - k < N - k := by omega
      have hlt3 : N - 3 - k < N - k := by omega
      have hnot : ¬(N - 1 - k < N - (k + 1)) := by omega
      simp only [hlt1, hlt2, hlt3, hnot, ↓reduceDIte]
      have hsub1 : (⟨N - 1 - k - 1, by omega⟩ : Fin N) = ⟨N - 2 - k, by omega⟩ :=
        fin_mk_eq (by omega)
      have hsub2 : (⟨N - 1 - k - 2, by omega⟩ : Fin N) = ⟨N - 3 - k, by omega⟩ :=
        fin_mk_eq (by omega)
      rw [hsub1, hsub2]
      cases a ⟨N - 3 - k, by omega⟩ <;> cases a ⟨N - 2 - k, by omega⟩ <;>
        cases a ⟨N - 1 - k, by omega⟩ <;> rfl
    · have hne : i ≠ ⟨N - 1 - k, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      by_cases hlt : i.val < N - (k + 1)
      · have hlt' : i.val < N - k := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(i.val < N - k) := by omega
        simp [hlt, hlt']

/-- Descending list of control qubits `i = N - 1, N - 2, …, N - d` satisfying
`(N - i) % 3 ≠ badMod`. -/
private def modThreeControlsAux (N badMod : ℕ) : (d : ℕ) → d ≤ N → List (Fin N)
  | 0, _ => []
  | d + 1, hd =>
    modThreeControlsAux N badMod d (by omega) ++
      if (d + 1) % 3 ≠ badMod then [⟨N - 1 - d, by omega⟩] else []

private lemma length_modThreeControlsAux_le (N badMod d : ℕ) (hd : d ≤ N) :
    (modThreeControlsAux N badMod d hd).length ≤ d := by
  induction d with
  | zero => simp [modThreeControlsAux]
  | succ d ih =>
    simp only [modThreeControlsAux, List.length_append]
    have := ih (by omega)
    split_ifs <;> simp <;> omega

private lemma mem_modThreeControlsAux_ge {N badMod d : ℕ} {hd : d ≤ N} {c : Fin N}
    (hc : c ∈ modThreeControlsAux N badMod d hd) : N - d ≤ c.val := by
  induction d with
  | zero => simp [modThreeControlsAux] at hc
  | succ d ih =>
    simp only [modThreeControlsAux, List.mem_append] at hc
    rcases hc with h1 | h2
    · have := ih h1; omega
    · split_ifs at h2 with hm
      · obtain rfl := List.mem_singleton.mp h2; simp; omega
      · simp at h2

private lemma foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x ↦ xor acc (f x)) init =
      xor init (l.foldl (fun acc x ↦ xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f x)), ih (f x), Bool.xor_assoc]

/-- Telescoping XOR sum of `b_i = a_{i-2} ⊕ a_{i-1} ⊕ a_i` over `i = N - 1, …, N - d` with
`(N - i) % 3 ≠ 2` (for `1 ≤ d ≤ N - 2`). -/
private lemma foldl_modThree_ne_two {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → Bool)
    (hb : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < N),
      b ⟨j, hj2⟩ = xor (xor (a ⟨j - 2, by omega⟩) (a ⟨j - 1, by omega⟩)) (a ⟨j, hj2⟩)) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ N - 2),
      ((modThreeControlsAux N 2 d (by omega)).foldl (fun acc c ↦ xor acc (b c)) false) =
        if d % 3 = 0 then
          xor (xor (a ⟨N - d - 2, by omega⟩) (a ⟨N - d - 1, by omega⟩))
            (xor (a ⟨N - 2, by omega⟩) (a ⟨N - 1, by omega⟩))
        else if d % 3 = 1 then
          xor (a ⟨N - d - 2, by omega⟩) (xor (a ⟨N - 2, by omega⟩) (a ⟨N - 1, by omega⟩))
        else
          xor (a ⟨N - d - 1, by omega⟩) (xor (a ⟨N - 2, by omega⟩) (a ⟨N - 1, by omega⟩)) := by
  intro d
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd2
    by_cases hd0 : d = 0
    · subst hd0
      have hmod : (0 + 1) % 3 = 1 := rfl
      simp only [modThreeControlsAux, hmod, ne_eq, show ¬((1 : ℕ) = 2) by omega,
        show ¬((1 : ℕ) = 0) by omega, not_false_eq_true, ↓reduceIte, List.nil_append,
        List.foldl_cons, List.foldl_nil, Bool.false_xor]
      have hfin : (⟨N - 1 - 0, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := fin_mk_eq (by omega)
      rw [hfin, hb (N - 1) (by omega) (by omega)]
      have hsub1 : (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := fin_mk_eq (by omega)
      have hsub2 : (⟨N - 1 - 2, by omega⟩ : Fin N) = ⟨N - (0 + 1) - 2, by omega⟩ :=
        fin_mk_eq (by omega)
      rw [hsub1, hsub2]
      cases a ⟨N - (0 + 1) - 2, by omega⟩ <;> cases a ⟨N - 2, by omega⟩ <;>
        cases a ⟨N - 1, by omega⟩ <;> rfl
    · simp only [modThreeControlsAux, List.foldl_append]
      rw [ih (by omega) (by omega)]
      by_cases hm0 : d % 3 = 0
      · have hm1 : (d + 1) % 3 = 1 := by omega
        simp only [hm0, hm1, ne_eq, show ¬((1 : ℕ) = 2) by omega, show ¬((1 : ℕ) = 0) by omega,
          not_false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        rw [hb (N - 1 - d) (by omega) (by omega)]
        have ha0 : (⟨N - 1 - d - 2, by omega⟩ : Fin N) = ⟨N - (d + 1) - 2, by omega⟩ :=
          fin_mk_eq (by omega)
        have ha1 : (⟨N - 1 - d - 1, by omega⟩ : Fin N) = ⟨N - d - 2, by omega⟩ :=
          fin_mk_eq (by omega)
        have ha2 : (⟨N - 1 - d, by omega⟩ : Fin N) = ⟨N - d - 1, by omega⟩ :=
          fin_mk_eq (by omega)
        rw [ha0, ha1, ha2]
        cases a ⟨N - (d + 1) - 2, by omega⟩ <;> cases a ⟨N - d - 2, by omega⟩ <;>
          cases a ⟨N - d - 1, by omega⟩ <;> cases a ⟨N - 2, by omega⟩ <;>
          cases a ⟨N - 1, by omega⟩ <;> rfl
      · by_cases hm1 : d % 3 = 1
        · have hm2 : (d + 1) % 3 = 2 := by omega
          simp only [hm1, hm2, show ¬((1 : ℕ) = 0) by omega, show ¬((2 : ℕ) ≠ 2) by omega,
            show ¬((2 : ℕ) = 0) by omega, show ¬((2 : ℕ) = 1) by omega, ↓reduceIte,
            List.foldl_nil]
          have ha1 : (⟨N - d - 2, by omega⟩ : Fin N) = ⟨N - (d + 1) - 1, by omega⟩ :=
            fin_mk_eq (by omega)
          rw [ha1]
        · have hm2 : d % 3 = 2 := by omega
          have hm3 : (d + 1) % 3 = 0 := by omega
          simp only [hm2, hm3, ne_eq, show ¬((2 : ℕ) = 0) by omega, show ¬((2 : ℕ) = 1) by omega,
            show ¬((0 : ℕ) = 2) by omega, not_false_eq_true, ↓reduceIte, List.foldl_cons,
            List.foldl_nil]
          rw [hb (N - 1 - d) (by omega) (by omega)]
          have ha0 : (⟨N - 1 - d - 2, by omega⟩ : Fin N) = ⟨N - (d + 1) - 2, by omega⟩ :=
            fin_mk_eq (by omega)
          have ha1 : (⟨N - 1 - d - 1, by omega⟩ : Fin N) = ⟨N - (d + 1) - 1, by omega⟩ :=
            fin_mk_eq (by omega)
          have ha2 : (⟨N - 1 - d, by omega⟩ : Fin N) = ⟨N - d - 1, by omega⟩ :=
            fin_mk_eq (by omega)
          rw [ha0, ha1, ha2]
          cases a ⟨N - (d + 1) - 2, by omega⟩ <;> cases a ⟨N - (d + 1) - 1, by omega⟩ <;>
            cases a ⟨N - d - 1, by omega⟩ <;> cases a ⟨N - 2, by omega⟩ <;>
            cases a ⟨N - 1, by omega⟩ <;> rfl

/-- Telescoping XOR sum of `b_i = a_{i-2} ⊕ a_{i-1} ⊕ a_i` over `i = N - 1, …, N - d` with
`(N - i) % 3 ≠ 0` (for `1 ≤ d ≤ N - 2`). -/
private lemma foldl_modThree_ne_zero {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → Bool)
    (hb : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < N),
      b ⟨j, hj2⟩ = xor (xor (a ⟨j - 2, by omega⟩) (a ⟨j - 1, by omega⟩)) (a ⟨j, hj2⟩)) :
    ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ N - 2),
      ((modThreeControlsAux N 0 d (by omega)).foldl (fun acc c ↦ xor acc (b c)) false) =
        if d % 3 = 0 then
          xor (a ⟨N - d - 1, by omega⟩) (a ⟨N - 1, by omega⟩)
        else if d % 3 = 1 then
          xor (xor (a ⟨N - d - 2, by omega⟩) (a ⟨N - d - 1, by omega⟩)) (a ⟨N - 1, by omega⟩)
        else
          xor (a ⟨N - d - 2, by omega⟩) (a ⟨N - 1, by omega⟩) := by
  intro d
  induction d with
  | zero => intro hd1; omega
  | succ d ih =>
    intro _ hd2
    by_cases hd0 : d = 0
    · subst hd0
      have hmod : (0 + 1) % 3 = 1 := rfl
      simp only [modThreeControlsAux, hmod, ne_eq, show ¬((1 : ℕ) = 0) by omega,
        not_false_eq_true, ↓reduceIte, List.nil_append, List.foldl_cons, List.foldl_nil,
        Bool.false_xor]
      have hfin : (⟨N - 1 - 0, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := fin_mk_eq (by omega)
      rw [hfin, hb (N - 1) (by omega) (by omega)]
    · simp only [modThreeControlsAux, List.foldl_append]
      rw [ih (by omega) (by omega)]
      by_cases hm0 : d % 3 = 0
      · have hm1 : (d + 1) % 3 = 1 := by omega
        simp only [hm0, hm1, ne_eq, show ¬((1 : ℕ) = 0) by omega, not_false_eq_true, ↓reduceIte,
          List.foldl_cons, List.foldl_nil]
        rw [hb (N - 1 - d) (by omega) (by omega)]
        have ha0 : (⟨N - 1 - d - 2, by omega⟩ : Fin N) = ⟨N - (d + 1) - 2, by omega⟩ :=
          fin_mk_eq (by omega)
        have ha1 : (⟨N - 1 - d - 1, by omega⟩ : Fin N) = ⟨N - (d + 1) - 1, by omega⟩ :=
          fin_mk_eq (by omega)
        have ha2 : (⟨N - 1 - d, by omega⟩ : Fin N) = ⟨N - d - 1, by omega⟩ :=
          fin_mk_eq (by omega)
        rw [ha0, ha1, ha2]
        cases a ⟨N - (d + 1) - 2, by omega⟩ <;> cases a ⟨N - (d + 1) - 1, by omega⟩ <;>
          cases a ⟨N - d - 1, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
      · by_cases hm1 : d % 3 = 1
        · have hm2 : (d + 1) % 3 = 2 := by omega
          simp only [hm1, hm2, ne_eq, show ¬((1 : ℕ) = 0) by omega, show ¬((2 : ℕ) = 0) by omega,
            show ¬((2 : ℕ) = 1) by omega, not_false_eq_true, ↓reduceIte, List.foldl_cons,
            List.foldl_nil]
          rw [hb (N - 1 - d) (by omega) (by omega)]
          have ha0 : (⟨N - 1 - d - 2, by omega⟩ : Fin N) = ⟨N - (d + 1) - 2, by omega⟩ :=
            fin_mk_eq (by omega)
          have ha1 : (⟨N - 1 - d - 1, by omega⟩ : Fin N) = ⟨N - d - 2, by omega⟩ :=
            fin_mk_eq (by omega)
          have ha2 : (⟨N - 1 - d, by omega⟩ : Fin N) = ⟨N - d - 1, by omega⟩ :=
            fin_mk_eq (by omega)
          rw [ha0, ha1, ha2]
          cases a ⟨N - (d + 1) - 2, by omega⟩ <;> cases a ⟨N - d - 2, by omega⟩ <;>
            cases a ⟨N - d - 1, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
        · have hm2 : d % 3 = 2 := by omega
          have hm3 : (d + 1) % 3 = 0 := by omega
          simp only [hm2, hm3, show ¬((2 : ℕ) = 0) by omega, show ¬((2 : ℕ) = 1) by omega,
            show ¬((0 : ℕ) ≠ 0) by omega, ↓reduceIte, List.foldl_nil]
          have ha1 : (⟨N - d - 2, by omega⟩ : Fin N) = ⟨N - (d + 1) - 1, by omega⟩ :=
            fin_mk_eq (by omega)
          rw [ha1]

/-- Quantum circuit for Rule 150 (`main.tex:158-191`), handling all three cases:
- periodic BC with `N % 3 = 1` (`N ≥ 1`),
- periodic BC with `N % 3 = 2` (`N ≥ 2`),
- fixed BC with `N % 3 ∈ {0, 1}` (`N ≥ 3`, plus `[]` for `N ≤ 1`). -/
noncomputable def circuit150 (bc : BoundaryCondition) (N : ℕ) : Circuit N :=
  if h : 2 ≤ N then
    let step1 := rule150Step1Aux N (N - 2) le_rfl
    let step2 : Circuit N :=
      match bc with
      | .periodic =>
        if N % 3 = 1 then
          cnotOnto ⟨0, by omega⟩ (modThreeControlsAux N 2 (N - 1) (by omega))
            (fun c hc ↦ by
              have hge := mem_modThreeControlsAux_ge hc
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega) ++
          cnotOnto ⟨1, by omega⟩ (modThreeControlsAux N 0 (N - 2) (by omega))
            (fun c hc ↦ by
              have hge := mem_modThreeControlsAux_ge hc
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        else
          [placeSwap ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega) (by omega) (by omega))] ++
          cnotOnto ⟨0, by omega⟩ (modThreeControlsAux N 2 (N - 2) (by omega))
            (fun c hc ↦ by
              have hge := mem_modThreeControlsAux_ge hc
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega) ++
          cnotOnto ⟨1, by omega⟩ (modThreeControlsAux N 0 (N - 2) (by omega))
            (fun c hc ↦ by
              have hge := mem_modThreeControlsAux_ge hc
              intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      | .fixed =>
        [placeCnot ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_mk_ne (by omega) (by omega) (by omega))] ++
        cnotOnto ⟨0, by omega⟩ (modThreeControlsAux N 2 (N - 1) (by omega))
          (fun c hc ↦ by
            have hge := mem_modThreeControlsAux_ge hc
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    step1 ++ step2 ++ circuit170 N
  else []

/-- Gate count of `circuit150 bc N` is at most `5 * N` (`O(N)`). -/
theorem length_circuit150_le (bc : BoundaryCondition) (N : ℕ) :
    (circuit150 bc N).length ≤ 5 * N := by
  by_cases h : 2 ≤ N
  · simp only [circuit150, h, ↓reduceDIte]
    cases bc with
    | periodic =>
      by_cases h1 : N % 3 = 1
      · simp only [h1, ↓reduceIte, List.length_append, length_rule150Step1Aux, length_cnotOnto,
          length_circuit170]
        have h1' := length_modThreeControlsAux_le N 2 (N - 1) (by omega)
        have h2' := length_modThreeControlsAux_le N 0 (N - 2) (by omega)
        omega
      · simp only [h1, ↓reduceIte, List.length_append, List.length_singleton,
          length_rule150Step1Aux, length_cnotOnto, length_circuit170]
        have h1' := length_modThreeControlsAux_le N 2 (N - 2) (by omega)
        have h2' := length_modThreeControlsAux_le N 0 (N - 2) (by omega)
        omega
    | fixed =>
      simp only [List.length_append, List.length_singleton, length_rule150Step1Aux,
        length_cnotOnto, length_circuit170]
      have h1' := length_modThreeControlsAux_le N 2 (N - 1) (by omega)
      omega
  · simp [circuit150, h]

/-- Every gate in `circuit150 bc N` acts on at most 2 qubits. -/
theorem allGatesArityLe_circuit150 (bc : BoundaryCondition) (N : ℕ) :
    AllGatesArityLe 2 (circuit150 bc N) := by
  by_cases h : 2 ≤ N
  · simp only [circuit150, h, ↓reduceDIte]
    refine allGatesArityLe_append
      (allGatesArityLe_append (allGatesArityLe_rule150Step1Aux N _ _) ?_)
      (allGatesArityLe_circuit170 N)
    cases bc with
    | periodic =>
      by_cases h1 : N % 3 = 1
      · simp only [h1, ↓reduceIte]
        exact allGatesArityLe_append (allGatesArityLe_cnotOnto _ _ _)
          (allGatesArityLe_cnotOnto _ _ _)
      · simp only [h1, ↓reduceIte]
        exact allGatesArityLe_append
          (allGatesArityLe_append
            (allGatesArityLe_singleton (by rw [arity_placeSwap]))
            (allGatesArityLe_cnotOnto _ _ _))
          (allGatesArityLe_cnotOnto _ _ _)
    | fixed =>
      exact allGatesArityLe_append
        (allGatesArityLe_singleton (by rw [arity_placeCnot]))
        (allGatesArityLe_cnotOnto _ _ _)
  · simp only [circuit150, h, ↓reduceDIte]
    exact allGatesArityLe_nil

private lemma modThreeControlsAux_pred_eq {N : ℕ} (hN : 2 ≤ N) :
    modThreeControlsAux N 2 (N - 1) (by omega) =
      modThreeControlsAux N 2 (N - 2) (by omega) ++
        if (N - 1) % 3 ≠ 2 then [⟨1, by omega⟩] else [] := by
  have hEq : N - 1 = (N - 2) + 1 := by omega
  have hgen : ∀ (d : ℕ) (hd : d + 1 ≤ N) (heq : d + 1 = N - 1),
      modThreeControlsAux N 2 (d + 1) hd =
        modThreeControlsAux N 2 d (by omega) ++
          if (N - 1) % 3 ≠ 2 then [⟨1, by omega⟩] else [] := by
    intro d hd heq
    simp only [modThreeControlsAux, heq]
    congr 1
    split_ifs with hm
    · congr 1; exact fin_mk_eq (by omega)
    · rfl
  have h0 := hgen (N - 2) (by omega) hEq.symm
  have hcast : ∀ (m : ℕ) (hm : m = (N - 2) + 1) (h1 : m ≤ N),
      modThreeControlsAux N 2 m h1 = modThreeControlsAux N 2 ((N - 2) + 1) (by omega) := by
    rintro _ rfl _; rfl
  rw [hcast (N - 1) hEq (by omega), h0]

/-- **Section 4.4 (periodic BC, `main.tex:168-181`)**: `circuit150 .periodic N` implements
Rule 150 under periodic boundary conditions whenever `N % 3 ≠ 0`. -/
theorem circuit150_periodic_implements (N : ℕ) (hMod : N % 3 ≠ 0) :
    CircuitImplements (circuit150 .periodic N) (ecaStep 150 .periodic N) := by
  rw [circuitImplements_iff]
  by_cases hN2 : 2 ≤ N
  · by_cases hN3 : 3 ≤ N
    · intro a
      simp only [circuit150, hN2, ↓reduceDIte, Circuit.eval_append, rule150Step1Aux_eval]
      set b : Fin N → Bool := fun i ↦
        if h : i.val < N - (N - 2) then a i
        else xor (xor (a ⟨i.val - 2, by omega⟩) (a ⟨i.val - 1, by omega⟩)) (a i)
      have hb0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
        have hlt : 0 < N - (N - 2) := by omega
        simp [b, hlt]
      have hb1 : b ⟨1, by omega⟩ = a ⟨1, by omega⟩ := by
        have hlt : 1 < N - (N - 2) := by omega
        simp [b, hlt]
      have hbge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < N),
          b ⟨j, hj2⟩ = xor (xor (a ⟨j - 2, by omega⟩) (a ⟨j - 1, by omega⟩)) (a ⟨j, hj2⟩) := by
        intro j hj1 hj2
        have hnot : ¬(j < N - (N - 2)) := by omega
        simp [b, hnot]
      have hT2 := foldl_modThree_ne_two hN3 a b hbge (N - 2) (by omega) le_rfl
      have hT0 := foldl_modThree_ne_zero hN3 a b hbge (N - 2) (by omega) le_rfl
      have hfin0 : (⟨N - (N - 2) - 2, by omega⟩ : Fin N) = ⟨0, by omega⟩ := fin_mk_eq (by omega)
      have hfin1 : (⟨N - (N - 2) - 1, by omega⟩ : Fin N) = ⟨1, by omega⟩ := fin_mk_eq (by omega)
      rw [hfin0, hfin1] at hT2 hT0
      by_cases hmod1 : N % 3 = 1
      · simp only [hmod1, ↓reduceIte, Circuit.eval_append,
          (circuitImplements_cnotOnto _ _ _).eval_ket, (circuit170_implements N).eval_ket]
        congr 1
        funext i
        simp only [ecaStep_apply, rule170_ruleBit, rule150_ruleBit, leftNeighbor_periodic,
          rightNeighbor_periodic]
        set c : Fin N → Bool := Function.update b ⟨0, by omega⟩
          ((modThreeControlsAux N 2 (N - 1) (by omega)).foldl (fun acc x ↦ xor acc (b x))
            (b ⟨0, by omega⟩))
        have hc_ge2 : ∀ x ∈ modThreeControlsAux N 0 (N - 2) (by omega), c x = b x := by
          intro x hx
          have hge := mem_modThreeControlsAux_ge hx
          dsimp only [c]
          apply Function.update_of_ne
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hfold_c : (modThreeControlsAux N 0 (N - 2) (by omega)).foldl
            (fun acc x ↦ xor acc (c x)) (c ⟨1, by omega⟩) =
            xor (a ⟨1, by omega⟩)
              ((modThreeControlsAux N 0 (N - 2) (by omega)).foldl (fun acc x ↦ xor acc (b x))
                false) := by
          have hc1 : c ⟨1, by omega⟩ = a ⟨1, by omega⟩ := by
            dsimp only [c]
            rw [Function.update_of_ne (fin_mk_ne (by omega) (by omega) (by omega)), hb1]
          rw [hc1, foldl_xor_init]
          congr 1
          have hfeq : ∀ (l : List (Fin N)), (∀ x ∈ l, c x = b x) → ∀ init,
              l.foldl (fun acc x ↦ xor acc (c x)) init =
              l.foldl (fun acc x ↦ xor acc (b x)) init := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons x l ihl =>
              intro hl init
              simp only [List.foldl_cons, hl x List.mem_cons_self]
              exact ihl (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) _
          exact hfeq _ hc_ge2 false
        by_cases h0 : i.val = 0
        · have hmod : (i.val + 1) % N = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
            fin_mk_eq hmod
          rw [hfin, Function.update_self, hfold_c, hT0]
          have hd0 : ¬((N - 2) % 3 = 0) := by omega
          have hd1 : ¬((N - 2) % 3 = 1) := by omega
          simp only [hd0, hd1, ↓reduceIte]
          have hleft : (⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
              ⟨N - 1, by omega⟩ := fin_mk_eq (by
            rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hleft, hi0]
          cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
        · by_cases hlast : i.val = N - 1
          · have hmod : (i.val + 1) % N = 0 := by
              rw [hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
            have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
              fin_mk_eq hmod
            rw [hfin, Function.update_of_ne (fin_mk_ne (by omega) (by omega) (by omega))]
            have hne2 : ¬((N - 1) % 3 = 2) := by omega
            simp only [c, Function.update_self, modThreeControlsAux_pred_eq hN2,
              ne_eq, hne2, not_false_eq_true, ↓reduceIte, List.foldl_append, List.foldl_cons,
              List.foldl_nil, hb0, hb1]
            rw [foldl_xor_init (modThreeControlsAux N 2 (N - 2) (by omega)), hT2]
            have hd0 : ¬((N - 2) % 3 = 0) := by omega
            have hd1 : ¬((N - 2) % 3 = 1) := by omega
            simp only [hd0, hd1, ↓reduceIte]
            have hleft : (⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨N - 2, by omega⟩ := fin_mk_eq (by
              have : i.val + N - 1 = (N - 2) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have hiN : i = ⟨N - 1, by omega⟩ := Fin.ext hlast
            rw [hleft, hiN]
            cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;>
              cases a ⟨N - 2, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
          · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨i.val + 1, by omega⟩ := fin_mk_eq hmod
            have hne1 : (⟨i.val + 1, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ :=
              fin_mk_ne (by omega) (by omega) (by omega)
            have hne0 : (⟨i.val + 1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ :=
              fin_mk_ne (by omega) (by omega) (by omega)
            rw [hfin, Function.update_of_ne hne1]
            dsimp only [c]
            rw [Function.update_of_ne hne0, hbge (i.val + 1) (by omega) (by omega)]
            have hleft : (⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨i.val - 1, by omega⟩ := fin_mk_eq (by
              have : i.val + N - 1 = (i.val - 1) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have hsub1 : (⟨i.val + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext rfl
            have hsub2 : (⟨i.val + 1 - 2, by omega⟩ : Fin N) = ⟨i.val - 1, by omega⟩ :=
              fin_mk_eq (by omega)
            rw [hleft, hsub1, hsub2]
      · have hmod2 : N % 3 = 2 := by omega
        simp only [hmod1, ↓reduceIte, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
          eval_placeSwap_ket, (circuitImplements_cnotOnto _ _ _).eval_ket,
          (circuit170_implements N).eval_ket]
        congr 1
        funext i
        simp only [ecaStep_apply, rule170_ruleBit, rule150_ruleBit, leftNeighbor_periodic,
          rightNeighbor_periodic]
        set b' : Fin N → Bool := b ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        have hb'0 : b' ⟨0, by omega⟩ = a ⟨1, by omega⟩ := by
          simp [b', Equiv.swap_apply_left, hb1]
        have hb'1 : b' ⟨1, by omega⟩ = a ⟨0, by omega⟩ := by
          simp [b', Equiv.swap_apply_right, hb0]
        have hb'_ge2 : ∀ x : Fin N, 2 ≤ x.val → b' x = b x := by
          intro x hx
          simp only [b', Function.comp_apply]
          rw [Equiv.swap_apply_of_ne_of_ne
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        set c : Fin N → Bool := Function.update b' ⟨0, by omega⟩
          ((modThreeControlsAux N 2 (N - 2) (by omega)).foldl (fun acc x ↦ xor acc (b' x))
            (b' ⟨0, by omega⟩))
        have hfeq_b' : ∀ (l : List (Fin N)) (hl : ∀ x ∈ l, 2 ≤ x.val) (init : Bool),
            l.foldl (fun acc x ↦ xor acc (b' x)) init =
            l.foldl (fun acc x ↦ xor acc (b x)) init := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons x l ihl =>
            intro hl init
            simp only [List.foldl_cons, hb'_ge2 x (hl x List.mem_cons_self)]
            exact ihl (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) _
        have hfeq_c : ∀ (l : List (Fin N)) (hl : ∀ x ∈ l, 2 ≤ x.val) (init : Bool),
            l.foldl (fun acc x ↦ xor acc (c x)) init =
            l.foldl (fun acc x ↦ xor acc (b x)) init := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons x l ihl =>
            intro hl init
            have hx2 := hl x List.mem_cons_self
            have hcx : c x = b x := by
              dsimp only [c]
              rw [Function.update_of_ne
                (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hb'_ge2 x hx2]
            simp only [List.foldl_cons, hcx]
            exact ihl (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) _
        have hge2_0 : ∀ x ∈ modThreeControlsAux N 0 (N - 2) (by omega), 2 ≤ x.val := by
          intro x hx; have := mem_modThreeControlsAux_ge hx; omega
        have hge2_2 : ∀ x ∈ modThreeControlsAux N 2 (N - 2) (by omega), 2 ≤ x.val := by
          intro x hx; have := mem_modThreeControlsAux_ge hx; omega
        by_cases h0 : i.val = 0
        · have hmod : (i.val + 1) % N = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
            fin_mk_eq hmod
          have hc1 : c ⟨1, by omega⟩ = a ⟨0, by omega⟩ := by
            dsimp only [c]
            rw [Function.update_of_ne (fin_mk_ne (by omega) (by omega) (by omega)), hb'1]
          rw [hfin, Function.update_self, hfeq_c _ hge2_0, hc1, foldl_xor_init, hT0]
          have hd0 : (N - 2) % 3 = 0 := by omega
          simp only [hd0, ↓reduceIte]
          have hleft : (⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
              ⟨N - 1, by omega⟩ := fin_mk_eq (by
            rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hleft, hi0]
          cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
        · by_cases hlast : i.val = N - 1
          · have hmod : (i.val + 1) % N = 0 := by
              rw [hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
            have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
              fin_mk_eq hmod
            rw [hfin, Function.update_of_ne (fin_mk_ne (by omega) (by omega) (by omega))]
            simp only [c, Function.update_self]
            rw [hfeq_b' _ hge2_2, hb'0, foldl_xor_init, hT2]
            have hd0 : (N - 2) % 3 = 0 := by omega
            simp only [hd0, ↓reduceIte]
            have hleft : (⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨N - 2, by omega⟩ := fin_mk_eq (by
              have : i.val + N - 1 = (N - 2) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have hiN : i = ⟨N - 1, by omega⟩ := Fin.ext hlast
            rw [hleft, hiN]
            cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;>
              cases a ⟨N - 2, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
          · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨i.val + 1, by omega⟩ := fin_mk_eq hmod
            have hne1 : (⟨i.val + 1, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ :=
              fin_mk_ne (by omega) (by omega) (by omega)
            have hne0 : (⟨i.val + 1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ :=
              fin_mk_ne (by omega) (by omega) (by omega)
            rw [hfin, Function.update_of_ne hne1]
            dsimp only [c]
            rw [Function.update_of_ne hne0, hb'_ge2 ⟨i.val + 1, by omega⟩ (by dsimp; omega),
              hbge (i.val + 1) (by omega) (by omega)]
            have hleft : (⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                ⟨i.val - 1, by omega⟩ := fin_mk_eq (by
              have : i.val + N - 1 = (i.val - 1) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            have hsub1 : (⟨i.val + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext rfl
            have hsub2 : (⟨i.val + 1 - 2, by omega⟩ : Fin N) = ⟨i.val - 1, by omega⟩ :=
              fin_mk_eq (by omega)
            rw [hleft, hsub1, hsub2]
    · obtain rfl : N = 2 := by omega
      intro a
      simp only [circuit150, le_refl, ↓reduceDIte, show ¬(2 % 3 = 1) by omega, ↓reduceIte,
        Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, Nat.sub_self, rule150Step1Aux,
        modThreeControlsAux, cnotOnto, eval_placeSwap_ket, (circuit170_implements 2).eval_ket]
      congr 1
      funext i
      fin_cases i <;>
        (simp [ecaStep_apply, rule170_ruleBit, rule150_ruleBit, leftNeighbor_periodic,
          rightNeighbor_periodic, Equiv.swap_apply_left, Equiv.swap_apply_right];
          cases a 0 <;> cases a 1 <;> rfl)
  · obtain rfl : N = 1 := by omega
    intro a
    simp only [circuit150, show ¬(2 ≤ 1) by omega, ↓reduceDIte, Circuit.eval_nil]
    congr 1
    funext i
    fin_cases i
    simp [ecaStep_apply, rule150_ruleBit, leftNeighbor_periodic, rightNeighbor_periodic]

/-- **Section 4.4 (fixed BC, `main.tex:183-189`)**: `circuit150 .fixed N` implements Rule 150
under fixed boundary conditions whenever `N % 3 ≠ 2`. -/
theorem circuit150_fixed_implements (N : ℕ) (hMod : N % 3 ≠ 2) :
    CircuitImplements (circuit150 .fixed N) (ecaStep 150 .fixed N) := by
  rw [circuitImplements_iff]
  by_cases hN3 : 3 ≤ N
  · have hN2 : 2 ≤ N := by omega
    intro a
    simp only [circuit150, hN2, ↓reduceDIte, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil, rule150Step1Aux_eval, eval_placeCnot_ket,
      (circuitImplements_cnotOnto _ _ _).eval_ket, (circuit170_implements N).eval_ket]
    set b : Fin N → Bool := fun i ↦
      if h : i.val < N - (N - 2) then a i
      else xor (xor (a ⟨i.val - 2, by omega⟩) (a ⟨i.val - 1, by omega⟩)) (a i)
    have hb0 : b ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
      have hlt : 0 < N - (N - 2) := by omega
      simp [b, hlt]
    have hb1 : b ⟨1, by omega⟩ = a ⟨1, by omega⟩ := by
      have hlt : 1 < N - (N - 2) := by omega
      simp [b, hlt]
    have hbge : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < N),
        b ⟨j, hj2⟩ = xor (xor (a ⟨j - 2, by omega⟩) (a ⟨j - 1, by omega⟩)) (a ⟨j, hj2⟩) := by
      intro j hj1 hj2
      have hnot : ¬(j < N - (N - 2)) := by omega
      simp [b, hnot]
    have hT2 := foldl_modThree_ne_two hN3 a b hbge (N - 2) (by omega) le_rfl
    have hfin0 : (⟨N - (N - 2) - 2, by omega⟩ : Fin N) = ⟨0, by omega⟩ := fin_mk_eq (by omega)
    have hfin1 : (⟨N - (N - 2) - 1, by omega⟩ : Fin N) = ⟨1, by omega⟩ := fin_mk_eq (by omega)
    rw [hfin0, hfin1] at hT2
    set b' : Fin N → Bool :=
      Function.update b ⟨1, by omega⟩ (xor (b ⟨1, by omega⟩) (b ⟨0, by omega⟩))
    have hb'_ge2 : ∀ x : Fin N, 2 ≤ x.val → b' x = b x := by
      intro x hx
      dsimp only [b']
      apply Function.update_of_ne
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hfeq_b' : ∀ (l : List (Fin N)) (hl : ∀ x ∈ l, 2 ≤ x.val) (init : Bool),
        l.foldl (fun acc x ↦ xor acc (b' x)) init =
        l.foldl (fun acc x ↦ xor acc (b x)) init := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x l ihl =>
        intro hl init
        simp only [List.foldl_cons, hb'_ge2 x (hl x List.mem_cons_self)]
        exact ihl (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) _
    have hge2_2 : ∀ x ∈ modThreeControlsAux N 2 (N - 2) (by omega), 2 ≤ x.val := by
      intro x hx; have := mem_modThreeControlsAux_ge hx; omega
    congr 1
    funext i
    simp only [ecaStep_apply, rule170_ruleBit, rule150_ruleBit, leftNeighbor_fixed,
      rightNeighbor_periodic, rightNeighbor_fixed]
    by_cases h0 : i.val = 0
    · rcases i with ⟨iv, hiv⟩
      dsimp only at h0
      subst h0
      have hmod : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(0 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
        fin_mk_eq hmod
      rw [hfin, Function.update_of_ne (fin_mk_ne (by omega) (by omega) (by omega))]
      have hltN : 0 + 1 < N := by omega
      simp only [b', Function.update_self, hb0, hb1, ↓reduceDIte, hltN, Bool.false_xor]
      rw [Bool.xor_comm]
    · by_cases hlast : i.val + 1 < N
      · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
            ⟨i.val + 1, hlast⟩ := fin_mk_eq hmod
        rw [hfin, Function.update_of_ne (fin_mk_ne hlast (by omega) (by omega)),
          hb'_ge2 ⟨i.val + 1, hlast⟩ (by dsimp; omega), hbge (i.val + 1) (by omega) hlast]
        simp only [h0, hlast, ↓reduceDIte]
        have hsub1 : (⟨i.val + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext rfl
        have hsub2 : (⟨i.val + 1 - 2, by omega⟩ : Fin N) = ⟨i.val - 1, by omega⟩ :=
          fin_mk_eq (by omega)
        rw [hsub1, hsub2]
      · have hiN : i.val = N - 1 := by omega
        have hmod : (i.val + 1) % N = 0 := by
          rw [hiN, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hfin : (⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
          fin_mk_eq hmod
        rw [hfin, Function.update_self, modThreeControlsAux_pred_eq hN2, List.foldl_append,
          hfeq_b' _ hge2_2]
        simp only [h0, hlast, ↓reduceDIte]
        have hb'0 : b' ⟨0, by omega⟩ = a ⟨0, by omega⟩ := by
          dsimp only [b']
          rw [Function.update_of_ne (fin_mk_ne (by omega) (by omega) (by omega)), hb0]
        have hb'1 : b' ⟨1, by omega⟩ = xor (a ⟨1, by omega⟩) (a ⟨0, by omega⟩) := by
          simp [b', hb0, hb1]
        rw [hb'0, foldl_xor_init (modThreeControlsAux N 2 (N - 2) (by omega)), hT2]
        have ha_i : a i = a ⟨N - 1, by omega⟩ := congrArg a (Fin.ext hiN)
        have hsub_eq : (⟨i.val - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := fin_mk_eq (by omega)
        rw [hsub_eq, ha_i, Bool.xor_false]
        by_cases hmod0 : N % 3 = 0
        · have hnot : (N - 1) % 3 = 2 := by omega
          have hd1 : (N - 2) % 3 = 1 := by omega
          simp only [ne_eq, hnot, not_true_eq_false, hd1, ↓reduceIte, List.foldl_nil]
          cases a ⟨0, by omega⟩ <;> cases a ⟨N - 2, by omega⟩ <;>
            cases a ⟨N - 1, by omega⟩ <;> rfl
        · have hmod1 : N % 3 = 1 := by omega
          have hne2 : ¬((N - 1) % 3 = 2) := by omega
          have hd0 : ¬((N - 2) % 3 = 0) := by omega
          have hd1 : ¬((N - 2) % 3 = 1) := by omega
          simp only [ne_eq, hne2, not_false_eq_true, hd0, hd1, ↓reduceIte, List.foldl_cons,
            List.foldl_nil, hb'1]
          cases a ⟨0, by omega⟩ <;> cases a ⟨1, by omega⟩ <;>
            cases a ⟨N - 2, by omega⟩ <;> cases a ⟨N - 1, by omega⟩ <;> rfl
  · have hN1 : N = 0 ∨ N = 1 := by omega
    rcases hN1 with rfl | rfl
    · intro a
      simp only [circuit150, show ¬(2 ≤ 0) by omega, ↓reduceDIte, Circuit.eval_nil]
      congr 1; funext i; exact Fin.elim0 i
    · intro a
      simp only [circuit150, show ¬(2 ≤ 1) by omega, ↓reduceDIte, Circuit.eval_nil]
      congr 1; funext i; fin_cases i
      simp [ecaStep_apply, rule150_ruleBit, leftNeighbor_fixed, rightNeighbor_fixed]

end Papers.arxiv_2501_06648
