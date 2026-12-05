module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.Entangling
public import Papers.arxiv_2504_17965.Disentangling
public import Papers.arxiv_2504_17965.OneHotPrep
public import Papers.arxiv_2504_17965.Registers
public import Papers.arxiv_2504_17965.Schedule
public import Papers.arxiv_2504_17965.Permutations
public import Papers.arxiv_2504_17965.Binary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disentangling One-Hot Quantum Fisher-Yates Algorithms (`A_oh`, `B_oh`)

This module constructs and verifies the disentangling one-hot-encoded Quantum Fisher-Yates
variants `B_oh` and `A_oh` described in Section 4.5 (`main.tex:676, 678, 691-697`, Table II) of
Binkowski and Schwiering (`arXiv:2504.17965`):
- `B_oh` (`oneHotDisentanglingShuffleSchedule`) reuses an `(n - 1)`-qubit ancilla register,
  prepares the one-hot superposition via `V_i` on the low `i` ancilla qubits in iteration `i`,
  performs singly-controlled subregister swaps (`2 CX + C²X` per qubit), and uncomputes each
  ancilla qubit `j < i` using a single `C^{|i|_bin} X` controlled on `H_{p : j} = |i⟩`.
- `A_oh` (`oneHotDisentanglingStatePrepSchedule`) is the `m = 0` specialization of `B_oh`.

## Main definitions

- `oneHotDisentanglingShuffleSchedule`: `B_oh` on `qubitCountBOH m n = n ⌈log₂ n⌉ + (n - 1) + m n`.
- `oneHotDisentanglingStatePrepSchedule`: `A_oh` on `qubitCountAOH n = n ⌈log₂ n⌉ + (n - 1)`.

## Main results

- `oneHotDisentanglingShuffle_correct`, `oneHotDisentanglingStatePrep_correct`.
- `oneHotDisentanglingShuffle_gateCount`, `oneHotDisentanglingShuffle_cycleCount`.
- `oneHotDisentanglingStatePrep_gateCount`, `oneHotDisentanglingStatePrep_cycleCount`.
-/

open Cslib.Quantum

namespace Papers.arxiv_2504_17965

public section

/-! ### Shared one-hot control and constant-sum helpers -/

/-- Single-qubit `|1⟩`-control pattern matches `x` iff `x w = true`. -/
theorem singleCtrl_eq_true_iff {N : ℕ} (x : Fin N → Bool) (w : Fin N) :
    x ∘ singleEmb w = (fun _ : Fin 1 ↦ true) ↔ x w = true := by
  constructor
  · intro h
    have := congrFun h 0
    simpa using this
  · intro h
    funext r
    fin_cases r
    simpa using h

private theorem list_sum_const_finRange (k c : ℕ) :
    ((List.finRange k).map fun _ : Fin k ↦ c).sum = k * c := by
  simp [List.map_const', List.sum_replicate]

private theorem glue_oneHotIndexBits_zero {n i : ℕ} (hin : i < n) (j : Fin (i + 1)) :
    glue (subregEmb (n - 1) 0 i (by omega)) (oneHotIndexBits i j) (fun _ ↦ false) =
      fun q : Fin (n - 1) ↦ decide (j.val < i ∧ j.val = q.val) := by
  funext q
  by_cases hqi : q.val < i
  · have hq : q = subregEmb (n - 1) 0 i (by omega) ⟨q.val, hqi⟩ := by apply Fin.ext; simp
    conv_lhs => rw [hq]
    rw [glue_apply_emb]
    by_cases hjeq : j.val = q.val
    · have hcond : j.val < i ∧ j.val = q.val := ⟨by omega, hjeq⟩
      rw [decide_eq_true hcond]
      exact (oneHotIndexBits_apply_iff j ⟨q.val, hqi⟩).mpr hjeq
    · have hcond : ¬(j.val < i ∧ j.val = q.val) := fun h ↦ hjeq h.2
      rw [decide_eq_false hcond]
      exact Bool.eq_false_iff.mpr fun ht ↦ hjeq ((oneHotIndexBits_apply_iff j ⟨q.val, hqi⟩).mp ht)
  · rw [glue_of_not]
    · have hcond : ¬(j.val < i ∧ j.val = q.val) := fun h ↦ by omega
      exact (decide_eq_false hcond).symm
    · intro r hr
      have := congrArg Fin.val hr
      simp only [subregEmb_apply, Nat.zero_add] at this
      have := r.isLt
      omega

/-! ### Disentangling One-Hot Shuffle `B_oh` and State Preparation `A_oh` (`main.tex:691-697`) -/

/-- Embedding of the low `i` qubits of the `(n - 1)`-qubit ancilla `H_a` inside `qubitCountBOH`. -/
def ohDisentAncSliceEmb (m n i : ℕ) (hin : i < n) :
    Fin i ↪ Fin (qubitCountBOH m n) :=
  subregEmb (qubitCountBOH m n) (n * permWidth n) i (by
    rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega)

/-- Single-qubit control wire `H_{a : j}` inside `qubitCountBOH m n`. -/
def ohDisentAncWire (m n : ℕ) (j : ℕ) (hjn : j < n - 1) : Fin (qubitCountBOH m n) :=
  ⟨n * permWidth n + j, by rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega⟩

/-- Embedding of permutation subregister `H_{p : k}` inside `qubitCountBOH m n`. -/
def ohDisentPermEmb (m n : ℕ) (k : Fin n) :
    Fin (permWidth n) ↪ Fin (qubitCountBOH m n) :=
  blockSubregEmb (qubitCountBOH m n) 0 n (permWidth n) (by
    rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega) k

/-- Embedding of the low `|i|_bin` qubits of `H_{p : k}` inside `qubitCountBOH m n`. -/
def ohDisentPermLowEmb (m n i : ℕ) (hin : i < n) (k : Fin n) :
    Fin (numBits i) ↪ Fin (qubitCountBOH m n) :=
  subregEmb (qubitCountBOH m n) (k.val * permWidth n) (numBits i) (by
    have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
    have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.add_mul, one_mul] at hmul
    rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega)

/-- Embedding of data subregister `H_{d : k}` inside `qubitCountBOH m n`. -/
def ohDisentDataEmb (m n : ℕ) (k : Fin n) :
    Fin m ↪ Fin (qubitCountBOH m n) :=
  blockSubregEmb (qubitCountBOH m n) (qubitCountAOH n) n m (by
    rw [qubitCountBOH_eq]) k

private theorem ohDisentAncWire_ne_perm (m n j : ℕ) (hjn : j < n - 1) (k : Fin n)
    (r : Fin 1) (s : Fin (permWidth n)) :
    singleEmb (ohDisentAncWire m n j hjn) r ≠ ohDisentPermEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [singleEmb_apply, ohDisentAncWire, ohDisentPermEmb,
    blockSubregEmb_apply, Nat.zero_add] at hval
  have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem ohDisentAncWire_ne_data (m n j : ℕ) (hjn : j < n - 1) (k : Fin n)
    (r : Fin 1) (s : Fin m) :
    singleEmb (ohDisentAncWire m n j hjn) r ≠ ohDisentDataEmb m n k s := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [singleEmb_apply, ohDisentAncWire, ohDisentDataEmb, blockSubregEmb_apply] at hval
  rw [qubitCountAOH_eq] at hval
  omega

private theorem ohDisentPermLow_ne_ancWire (m n i j : ℕ) (hin : i < n) (hjn : j < n - 1)
    (k : Fin n) (s : Fin (numBits i)) :
    ohDisentPermLowEmb m n i hin k s ≠ ohDisentAncWire m n j hjn := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [ohDisentPermLowEmb, ohDisentAncWire, subregEmb_apply] at hval
  have hle : numBits i ≤ permWidth n := numBits_le_permWidth hin
  have hmul : (k.val + 1) * permWidth n ≤ n * permWidth n := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem ohDisentPermEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (a b : Fin (permWidth n)) :
    ohDisentPermEmb m n k₁ a ≠ ohDisentPermEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega) hne a b

private theorem ohDisentDataEmb_ne (m n : ℕ) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (a b : Fin m) :
    ohDisentDataEmb m n k₁ a ≠ ohDisentDataEmb m n k₂ b :=
  blockSubregEmb_ne (by rw [qubitCountBOH_eq]) hne a b

/-- Singly-controlled swap loop `for j = 0 .. i - 1` of iteration `i` in `B_oh`. -/
def ohDisentSwapLoop (m n i : ℕ) (hin : i < n) : CircuitSchedule (qubitCountBOH m n) :=
  CircuitSchedule.ofList
    ((List.finRange i).map fun j ↦
      let jf : Fin n := ⟨j.val, lt_trans j.isLt hin⟩
      let ifin : Fin n := ⟨i, hin⟩
      have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt j.isLt)
      let ctrl := singleEmb (ohDisentAncWire m n j.val (by omega))
      let dSwap :=
        multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
          (ohDisentDataEmb m n jf) (ohDisentDataEmb m n ifin)
          (ohDisentAncWire_ne_data m n j.val (by omega) jf)
          (ohDisentAncWire_ne_data m n j.val (by omega) ifin)
          (ohDisentDataEmb_ne m n hne)
      let pSwap :=
        multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
          (ohDisentPermEmb m n jf) (ohDisentPermEmb m n ifin)
          (ohDisentAncWire_ne_perm m n j.val (by omega) jf)
          (ohDisentAncWire_ne_perm m n j.val (by omega) ifin)
          (ohDisentPermEmb_ne m n hne)
      .seq dSwap pSwap)

/-- One-hot ancilla uncomputation loop `for j = 0 .. i - 1`: a single `C^{|i|_bin} X` per `j`
controlled on `H_{p : j} = |i⟩` targeting ancilla qubit `j` (`main.tex:695`). -/
def ohDisentUncompLoop (m n i : ℕ) (hin : i < n) : CircuitSchedule (qubitCountBOH m n) :=
  CircuitSchedule.ofList
    ((List.finRange i).map fun j ↦
      let jf : Fin n := ⟨j.val, lt_trans j.isLt hin⟩
      multiCtrlBitFlipSchedule (ohDisentPermLowEmb m n i hin jf) (natToBits (numBits i) i)
        [ohDisentAncWire m n j.val (by omega)]
        (by
          intro t ht s
          rw [List.mem_singleton.mp ht]
          exact ohDisentPermLow_ne_ancWire m n i j.val hin (by omega) jf s))

/-- Single iteration `i` (`1 ≤ i < n`) of `B_oh`. -/
noncomputable def oneHotDisentanglingShuffleIter (m n i : ℕ) (hin : i < n) :
    CircuitSchedule (qubitCountBOH m n) :=
  .seq ((oneHotPrepSchedule i).mapWires (ohDisentAncSliceEmb m n i hin))
    (.seq (ohDisentSwapLoop m n i hin) (ohDisentUncompLoop m n i hin))

/-- **One-hot disentangling shuffle `B_oh` (Table II, `main.tex:678, 691-697`)** on
`qubitCountBOH m n = n ⌈log₂ n⌉ + (n - 1) + m n` qubits. -/
noncomputable def oneHotDisentanglingShuffleSchedule (m n : ℕ) :
    CircuitSchedule (qubitCountBOH m n) :=
  .seq (permInitSchedule (qubitCountBOH m n) n (by
      rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega))
    (CircuitSchedule.ofList
      ((List.finRange (n - 1)).map fun r ↦
        oneHotDisentanglingShuffleIter m n (r.val + 1) (by omega)))

/-- **One-hot disentangling state preparation `A_oh` (Table II, `main.tex:676, 691-697`)** on
`qubitCountAOH n = n ⌈log₂ n⌉ + (n - 1)` qubits (`m = 0` specialization of `B_oh`). -/
noncomputable def oneHotDisentanglingStatePrepSchedule (n : ℕ) :
    CircuitSchedule (qubitCountAOH n) :=
  oneHotDisentanglingShuffleSchedule 0 n

/-- `oneHotDisentanglingShuffleSchedule m n` is a valid parallel schedule. -/
theorem oneHotDisentanglingShuffleSchedule_isValid (m n : ℕ) :
    (oneHotDisentanglingShuffleSchedule m n).IsValid := by
  rw [oneHotDisentanglingShuffleSchedule, CircuitSchedule.isValid_seq_iff]
  refine ⟨permInitSchedule_isValid _ _ _, CircuitSchedule.isValid_ofList fun s hs ↦ ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  rw [oneHotDisentanglingShuffleIter, CircuitSchedule.isValid_seq_iff,
    CircuitSchedule.isValid_seq_iff]
  refine ⟨CircuitSchedule.isValid_mapWires _ (oneHotPrepSchedule_isValid _), ?_, ?_⟩
  · refine CircuitSchedule.isValid_ofList fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    rw [CircuitSchedule.isValid_seq_iff]
    exact ⟨multiCtrlSubregSwapSchedule_isValid .., multiCtrlSubregSwapSchedule_isValid ..⟩
  · refine CircuitSchedule.isValid_ofList fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact multiCtrlBitFlipSchedule_isValid ..

/-- `oneHotDisentanglingStatePrepSchedule n` is a valid parallel schedule. -/
theorem oneHotDisentanglingStatePrepSchedule_isValid (n : ℕ) :
    (oneHotDisentanglingStatePrepSchedule n).IsValid :=
  oneHotDisentanglingShuffleSchedule_isValid 0 n

private theorem eval_ohDisentSwapLoop {m n i : ℕ} (hin : i < n)
    (p : Fin n → Fin (permWidth n) → Bool) (j : Fin (i + 1)) (d : Fin n → Fin m → Bool) :
    let a : Fin (n - 1) → Bool := fun q ↦ decide (j.val < i ∧ j.val = q.val)
    (ohDisentSwapLoop m n i hin).toCircuit.eval
        (ket (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d))) =
      ket (Fin.append
        (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))) a)
        (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)))) := by
  intro a
  rw [ohDisentSwapLoop, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hwire_eq : ∀ (p' : Fin n → Fin (permWidth n) → Bool) (d' : Fin n → Fin m → Bool)
      (t : ℕ) (hti : t < i) (htn : t < n - 1),
      (Fin.append (Fin.append (blocksToBits p') a) (blocksToBits d') ∘
        singleEmb (ohDisentAncWire m n t htn) = fun _ ↦ true) ↔ j.val = t := by
    intro p' d' t hti htn
    rw [singleCtrl_eq_true_iff]
    have hq : ohDisentAncWire m n t htn =
        Fin.castAdd (n * m) (Fin.natAdd (n * permWidth n) ⟨t, htn⟩) := by
      apply Fin.ext; simp [ohDisentAncWire]
    rw [hq, Fin.append_left, Fin.append_right]
    simp only [a, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i),
      Circuit.eval ((List.finRange t).flatMap fun j' : Fin t ↦
        let jf : Fin n := ⟨j'.val, by omega⟩
        let ifin : Fin n := ⟨i, hin⟩
        have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
        let ctrl := singleEmb (ohDisentAncWire m n j'.val (by omega))
        let dSwap :=
          multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
            (ohDisentDataEmb m n jf) (ohDisentDataEmb m n ifin)
            (ohDisentAncWire_ne_data m n j'.val (by omega) jf)
            (ohDisentAncWire_ne_data m n j'.val (by omega) ifin)
            (ohDisentDataEmb_ne m n hne)
        let pSwap :=
          multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
            (ohDisentPermEmb m n jf) (ohDisentPermEmb m n ifin)
            (ohDisentAncWire_ne_perm m n j'.val (by omega) jf)
            (ohDisentAncWire_ne_perm m n j'.val (by omega) ifin)
            (ohDisentPermEmb_ne m n hne)
        (CircuitSchedule.seq dSwap pSwap).toCircuit)
        (ket (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d))) =
      if j.val < t then
        ket (Fin.append
          (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))) a)
          (blocksToBits (fun k ↦ d (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))))
      else
        ket (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun j' : Fin (t + 1) ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
            let ctrl := singleEmb (ohDisentAncWire m n j'.val (by omega))
            let dSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohDisentDataEmb m n jf) (ohDisentDataEmb m n ifin)
                (ohDisentAncWire_ne_data m n j'.val (by omega) jf)
                (ohDisentAncWire_ne_data m n j'.val (by omega) ifin)
                (ohDisentDataEmb_ne m n hne)
            let pSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohDisentPermEmb m n jf) (ohDisentPermEmb m n ifin)
                (ohDisentAncWire_ne_perm m n j'.val (by omega) jf)
                (ohDisentAncWire_ne_perm m n j'.val (by omega) ifin)
                (ohDisentPermEmb_ne m n hne)
            (CircuitSchedule.seq dSwap pSwap).toCircuit) =
          (List.finRange t).flatMap (fun j' : Fin t ↦
            let jf : Fin n := ⟨j'.val, by omega⟩
            let ifin : Fin n := ⟨i, hin⟩
            have hne : jf ≠ ifin := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [jf, ifin]; omega)
            let ctrl := singleEmb (ohDisentAncWire m n j'.val (by omega))
            let dSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohDisentDataEmb m n jf) (ohDisentDataEmb m n ifin)
                (ohDisentAncWire_ne_data m n j'.val (by omega) jf)
                (ohDisentAncWire_ne_data m n j'.val (by omega) ifin)
                (ohDisentDataEmb_ne m n hne)
            let pSwap :=
              multiCtrlSubregSwapSchedule ctrl (fun _ ↦ true)
                (ohDisentPermEmb m n jf) (ohDisentPermEmb m n ifin)
                (ohDisentAncWire_ne_perm m n j'.val (by omega) jf)
                (ohDisentAncWire_ne_perm m n j'.val (by omega) ifin)
                (ohDisentPermEmb_ne m n hne)
            (CircuitSchedule.seq dSwap pSwap).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [CircuitSchedule.toCircuit_seq, Circuit.eval_append, Fin.val_last]
      by_cases hjt : j.val < t
      · rw [ite_eq_left hjt, ite_eq_left (Nat.lt_succ_of_lt hjt)]
        have hne_jt : j.val ≠ t := Nat.ne_of_lt hjt
        rw [eval_multiCtrlSubregSwapSchedule_ket,
          ite_eq_right (mt (hwire_eq _ _ t (by omega) (by omega)).mp hne_jt),
          eval_multiCtrlSubregSwapSchedule_ket,
          ite_eq_right (mt (hwire_eq _ _ t (by omega) (by omega)).mp hne_jt)]
      · rw [ite_eq_right hjt]
        by_cases hjeq : j.val = t
        · rw [ite_eq_left (by omega)]
          have hjeq_fin : (⟨t, by omega⟩ : Fin n) = j.castLE hin := Fin.ext hjeq.symm
          have hne_ti : (⟨t, by omega⟩ : Fin n) ≠ ⟨i, hin⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hswap_d :
              swapSubregBits (ohDisentDataEmb m n ⟨t, by omega⟩) (ohDisentDataEmb m n ⟨i, hin⟩)
                  (Fin.append (Fin.append (blocksToBits p) a) (blocksToBits d)) =
                Fin.append (Fin.append (blocksToBits p) a)
                  (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append3_data (P := n * permWidth n) (A := n - 1) hne_ti _ _ _
          have hswap_p :
              swapSubregBits (ohDisentPermEmb m n ⟨t, by omega⟩) (ohDisentPermEmb m n ⟨i, hin⟩)
                  (Fin.append (Fin.append (blocksToBits p) a)
                    (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k)))) =
                Fin.append
                  (Fin.append (blocksToBits (fun k ↦ p (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) a)
                  (blocksToBits (fun k ↦ d (Equiv.swap ⟨t, by omega⟩ ⟨i, hin⟩ k))) :=
            swapSubregBits_append3_perm (A := n - 1) (D := n * m) hne_ti _ _ _
          rw [eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_left ((hwire_eq _ _ t (by omega) (by omega)).mpr hjeq), hswap_d,
            eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_left ((hwire_eq _ _ t (by omega) (by omega)).mpr hjeq), hswap_p]
          simp only [hjeq_fin]
        · rw [ite_eq_right (by omega)]
          rw [eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_right (mt (hwire_eq _ _ t (by omega) (by omega)).mp hjeq),
            eval_multiCtrlSubregSwapSchedule_ket,
            ite_eq_right (mt (hwire_eq _ _ t (by omega) (by omega)).mp hjeq)]
  rw [hprefix i (le_refl i)]
  by_cases hji : j.val < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji]
    have hjeq : j.castLE hin = ⟨i, hin⟩ := Fin.ext (by have := j.isLt; simp; omega)
    simp [hjeq]

private theorem eval_ohDisentUncompLoop {m n i : ℕ} (hin : i < n)
    (σ : Equiv.Perm (Fin i)) (j : Fin (i + 1)) (d : Fin (n * m) → Bool) :
    let σ' := extendPermPrefix hin (recursivePermEquiv i (j, σ))
    let a : Fin (n - 1) → Bool := fun q ↦ decide (j.val < i ∧ j.val = q.val)
    (ohDisentUncompLoop m n i hin).toCircuit.eval
        (ket (Fin.append (Fin.append (permStateBits n σ') a) d)) =
      ket (Fin.append (Fin.append (permStateBits n σ') (fun _ ↦ false)) d) := by
  intro σ' a
  rw [ohDisentUncompLoop, CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hperm_low : ∀ (k : Fin n) (a' : Fin (n - 1) → Bool),
      Fin.append (Fin.append (permStateBits n σ') a') d ∘ ohDisentPermLowEmb m n i hin k =
        natToBits (numBits i) (σ'⁻¹ k).val := by
    intro k a'
    funext r
    have hr_lt : r.val < permWidth n := lt_of_lt_of_le r.isLt (numBits_le_permWidth hin)
    have heq : ohDisentPermLowEmb m n i hin k r =
        blockSubregEmb (qubitCountBOH m n) 0 n (permWidth n)
          (by rw [qubitCountBOH_eq, qubitCountAOH_eq]; omega) k ⟨r.val, hr_lt⟩ := by
      apply Fin.ext; simp [ohDisentPermLowEmb, subregEmb_apply]
    simp only [Function.comp_apply, heq]
    have hcomp := congrFun (append3_comp_perm (A := n - 1) (D := n * m)
      (fun u ↦ natToBits (permWidth n) (σ'⁻¹ u).val) a' d k) ⟨r.val, hr_lt⟩
    simpa only [permStateBits_eq_blocksToBits, Function.comp_apply, natToBits_testBit] using hcomp
  have hmatch_iff : ∀ (r : ℕ) (hr : r < i),
      natToBits (numBits i) (σ'⁻¹ ⟨r, by omega⟩).val = natToBits (numBits i) i ↔ r = j.val := by
    intro r hr
    have hle_i : (σ'⁻¹ ⟨r, by omega⟩).val ≤ i := by
      rw [extendPermPrefix_inv_of_lt hin _ _ (show (⟨r, by omega⟩ : Fin n).val < i + 1 by
        dsimp; omega)]
      simp only [Fin.val_castLE]
      exact Nat.le_of_lt_succ (Fin.isLt _)
    have hval_i : σ'⁻¹ (j.castLE hin) = ⟨i, hin⟩ := by
      simp only [σ']
      rw [extendPermPrefix_inv_of_lt hin _ _ j.isLt]
      have h1 : (⟨(j.castLE hin).val, j.isLt⟩ : Fin (i + 1)) = j := Fin.ext rfl
      rw [h1, recursivePermEquiv_eq_map, recursivePermMap_inv_apply_eq]
      rfl
    constructor
    · intro hbits
      have heq_val : (σ'⁻¹ ⟨r, by omega⟩).val = i :=
        natToBits_inj (lt_two_pow_numBits_of_le hle_i) (lt_two_pow_numBits_of_le le_rfl) hbits
      have hfin : σ'⁻¹ ⟨r, by omega⟩ = σ'⁻¹ (j.castLE hin) := by rw [hval_i]; exact Fin.ext heq_val
      exact congrArg Fin.val (σ'⁻¹.injective hfin)
    · intro heq
      have hfin : (⟨r, by omega⟩ : Fin n) = j.castLE hin := Fin.ext heq
      rw [hfin, hval_i]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ i),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        (multiCtrlBitFlipSchedule (ohDisentPermLowEmb m n i hin ⟨r.val, by omega⟩)
          (natToBits (numBits i) i)
          [ohDisentAncWire m n r.val (by omega)]
          (fun _ hu s ↦ by
            rw [List.mem_singleton.mp hu]
            exact ohDisentPermLow_ne_ancWire m n i r.val hin (by omega) _ s)).toCircuit)
        (ket (Fin.append (Fin.append (permStateBits n σ') a) d)) =
      ket (Fin.append
        (Fin.append (permStateBits n σ') (if j.val < t then (fun _ ↦ false) else a)) d) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            (multiCtrlBitFlipSchedule (ohDisentPermLowEmb m n i hin ⟨r.val, by omega⟩)
              (natToBits (numBits i) i)
              [ohDisentAncWire m n r.val (by omega)]
              (fun _ hu s ↦ by
                rw [List.mem_singleton.mp hu]
                exact ohDisentPermLow_ne_ancWire m n i r.val hin (by omega) _ s)).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            (multiCtrlBitFlipSchedule (ohDisentPermLowEmb m n i hin ⟨r.val, by omega⟩)
              (natToBits (numBits i) i)
              [ohDisentAncWire m n r.val (by omega)]
              (fun _ hu s ↦ by
                rw [List.mem_singleton.mp hu]
                exact ohDisentPermLow_ne_ancWire m n i r.val hin (by omega) _ s)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      simp only [Fin.val_last]
      rw [eval_multiCtrlBitFlipSchedule_ket _ _ _ _ (List.nodup_singleton _), hperm_low]
      by_cases hjt : j.val < t
      · rw [ite_eq_left hjt, ite_eq_left (Nat.lt_succ_of_lt hjt)]
        have hne : t ≠ j.val := by omega
        rw [ite_eq_right (mt (hmatch_iff t (by omega)).mp hne)]
      · rw [ite_eq_right hjt]
        by_cases hjeq : t = j.val
        · rw [ite_eq_left ((hmatch_iff t (by omega)).mpr hjeq),
            ite_eq_left (show j.val < t + 1 by omega)]
          congr 1
          funext q
          refine Fin.addCases (fun qpa ↦ ?_) (fun qd ↦ ?_) q
          · refine Fin.addCases (fun qp ↦ ?_) (fun qa ↦ ?_) qpa
            · have hne_q : Fin.castAdd (n * m) (Fin.castAdd (n - 1) qp) ≠
                  ohDisentAncWire m n t (by omega) := by
                intro h; have := congrArg Fin.val h; simp [ohDisentAncWire] at this; omega
              rw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left,
                ite_eq_right (by simp [hne_q])]
            · rw [Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right]
              by_cases hqa : qa.val = t
              · have heq_w : Fin.castAdd (n * m) (Fin.natAdd (n * permWidth n) qa) =
                    ohDisentAncWire m n t (by omega) := by
                  apply Fin.ext; simp [ohDisentAncWire, hqa]
                rw [ite_eq_left (by simp [heq_w])]
                simp only [a, Bool.not_eq_false', decide_eq_true_eq]
                exact ⟨by omega, by omega⟩
              · have hne_w : Fin.castAdd (n * m) (Fin.natAdd (n * permWidth n) qa) ≠
                    ohDisentAncWire m n t (by omega) := by
                  intro h; have := congrArg Fin.val h; simp [ohDisentAncWire] at this; omega
                rw [ite_eq_right (by simp [hne_w])]
                simp only [a, decide_eq_false_iff_not]
                intro h; exact hqa (by omega)
          · have hne_q : Fin.natAdd (qubitCountAOH n) qd ≠ ohDisentAncWire m n t (by omega) := by
              intro h; have := congrArg Fin.val h
              simp only [ohDisentAncWire, Fin.val_natAdd] at this
              rw [qubitCountAOH_eq] at this; omega
            rw [Fin.append_right, Fin.append_right, ite_eq_right (by simp [hne_q])]
        · rw [ite_eq_right (mt (hmatch_iff t (by omega)).mp hjeq),
            ite_eq_right (show ¬ j.val < t + 1 by omega)]
  rw [hprefix i (le_refl i)]
  by_cases hji : j.val < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji]
    congr 1; congr 1; congr 1
    funext q
    simp [a, hji]

private theorem eval_oneHotDisentanglingShuffleIter_sum {m n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (b : Fin n → Fin m → Bool) :
    (oneHotDisentanglingShuffleIter m n i hin).toCircuit.eval
        ((((Real.sqrt (i.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ σ : Equiv.Perm (Fin i),
            ket (Fin.append
              (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
              (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))))) =
      (((Real.sqrt ((i + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ' : Equiv.Perm (Fin (i + 1)),
          ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix hin σ')) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix hin σ')⁻¹ k)))) := by
  rw [oneHotDisentanglingShuffleIter, CircuitSchedule.toCircuit_seq, CircuitSchedule.toCircuit_seq,
    CircuitSchedule.toCircuit_mapWires, map_smul, map_sum]
  have hstep_term : ∀ σ : Equiv.Perm (Fin i),
      (Circuit.eval ((Circuit.mapWires (ohDisentAncSliceEmb m n i hin)
          (oneHotPrepSchedule i).toCircuit) ++
          ((ohDisentSwapLoop m n i hin).toCircuit ++ (ohDisentUncompLoop m n i hin).toCircuit)))
        (ket (Fin.append
          (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
          (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))))) =
      (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (i + 1),
          ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix hin (recursivePermEquiv i (j, σ))))
              (fun _ ↦ false))
            (blocksToBits (fun k ↦
              b ((extendPermPrefix hin (recursivePermEquiv i (j, σ)))⁻¹ k)))) := by
    intro σ
    rw [Circuit.eval_append, Circuit.eval_append]
    have hanc0 :
        Fin.append
            (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))) ∘
            ohDisentAncSliceEmb m n i hin = fun _ ↦ false := by
      have h1 := append3_comp_anc (P := n * permWidth n) (A := n - 1) (D := n * m)
        (off := 0) (w := i) (by omega)
        (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false)
        (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k)))
      funext r
      have hr := congrFun h1 r
      simpa only [ohDisentAncSliceEmb, Function.comp_apply, subregEmb_apply, Nat.add_zero] using hr
    have hV :
        (Circuit.mapWires (ohDisentAncSliceEmb m n i hin) (oneHotPrepSchedule i).toCircuit).eval
          (ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k))))) =
        (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin (i + 1),
            ket (Fin.append
              (Fin.append (permStateBits n (extendPermPrefix (le_of_lt hin) σ))
                (fun q : Fin (n - 1) ↦ decide (j.val < i ∧ j.val = q.val)))
              (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k)))) := by
      rw [eval_mapWires_ket_smul_sum _ _ _ _ _ (by rw [hanc0]; exact oneHotPrep_correct_fin hi)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hg := glue_append3_anc (P := n * permWidth n) (A := n - 1) (D := n * m)
        (off := 0) (w := i) (by omega) (oneHotIndexBits i j)
        (permStateBits n (extendPermPrefix (le_of_lt hin) σ)) (fun _ ↦ false)
        (blocksToBits (fun k ↦ b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ k)))
      rw [glue_oneHotIndexBits_zero hin j] at hg
      exact hg
    rw [hV, map_smul, map_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [permStateBits_eq_blocksToBits, eval_ohDisentSwapLoop hin]
    have hperm_eq :
        blocksToBits (fun k ↦
          natToBits (permWidth n)
            ((extendPermPrefix (le_of_lt hin) σ)⁻¹ (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k)).val) =
        permStateBits n (extendPermPrefix hin (recursivePermEquiv i (j, σ))) := by
      rw [permStateBits_eq_blocksToBits]
      congr 1; funext k
      rw [recursivePermEquiv_eq_map, extendPermPrefix_recursive_inv hin j σ k]
    have hdata_eq :
        blocksToBits (fun k ↦
          b ((extendPermPrefix (le_of_lt hin) σ)⁻¹ (Equiv.swap (j.castLE hin) ⟨i, hin⟩ k))) =
        blocksToBits (fun k ↦ b ((extendPermPrefix hin (recursivePermEquiv i (j, σ)))⁻¹ k)) := by
      congr 1; funext k
      rw [recursivePermEquiv_eq_map, extendPermPrefix_recursive_inv hin j σ k]
    rw [hperm_eq, hdata_eq]
    exact eval_ohDisentUncompLoop hin σ j _
  simp_rw [hstep_term, ← Finset.smul_sum, smul_smul]
  have hcoeff :
      (((Real.sqrt (i.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt ((i + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  rw [hcoeff]
  congr 1
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (recursivePermEquiv i) _ _ fun _ ↦ rfl

private theorem oneHotDisentanglingShuffle_eval_basis {m n : ℕ} (hn : 1 ≤ n)
    (b : Fin n → Fin m → Bool) :
    (oneHotDisentanglingShuffleSchedule m n).toCircuit.eval
        (ket (Fin.append (Fin.append (fun _ ↦ false) (fun _ ↦ false)) (blocksToBits b))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ket (Fin.append (Fin.append (permStateBits n σ) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
  rw [oneHotDisentanglingShuffleSchedule, CircuitSchedule.toCircuit_seq, Circuit.eval_append,
    eval_permInitSchedule_3reg (A := n - 1) (D := n * m),
    CircuitSchedule.toCircuit_ofList, List.flatMap_map]
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n - 1),
      Circuit.eval ((List.finRange t).flatMap fun r : Fin t ↦
        (oneHotDisentanglingShuffleIter m n (r.val + 1) (by omega)).toCircuit)
        (ket (Fin.append (Fin.append (permStateBits n 1) (fun _ ↦ false)) (blocksToBits b))) =
      (((Real.sqrt ((t + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (t + 1)),
          ket (Fin.append
            (Fin.append (permStateBits n (extendPermPrefix (by omega) σ)) (fun _ ↦ false))
            (blocksToBits (fun k ↦ b ((extendPermPrefix (by omega) σ)⁻¹ k)))) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, zero_add,
        Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Equiv.ext; intro x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [huniv, Finset.sum_singleton, extendPermPrefix_one hn]
      simp
    | succ t ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.eval_append]
      have hpre :
          ((List.finRange t).map Fin.castSucc).flatMap (fun r : Fin (t + 1) ↦
            (oneHotDisentanglingShuffleIter m n (r.val + 1) (by omega)).toCircuit) =
          (List.finRange t).flatMap (fun r : Fin t ↦
            (oneHotDisentanglingShuffleIter m n (r.val + 1) (by omega)).toCircuit) := by
        rw [List.flatMap_map]; rfl
      rw [hpre, ih (by omega)]
      exact eval_oneHotDisentanglingShuffleIter_sum (i := t + 1) (by omega) (by omega) b
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmain := hprefix k (by simp)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one, extendPermPrefix_refl] using hmain

/-- **Correctness of `B_oh` (`main.tex:691-697`, Table II)**: `oneHotDisentanglingShuffleSchedule`
implements the disentangling shuffle unitary `B` (Eq. (4)) using `n - 1` ancilla qubits. -/
theorem oneHotDisentanglingShuffle_correct {m n : ℕ} (hn : 1 ≤ n) (ψ : Fin n → Qubits m) :
    (oneHotDisentanglingShuffleSchedule m n).toCircuit.eval
        (tensorQubits (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false)))
          (prodBlocksState ψ)) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (tensorQubits (permKet n σ) (ket (fun _ ↦ false)))
            (prodBlocksState (fun k ↦ ψ (σ⁻¹ k))) := by
  rw [prodBlocksState_eq_sum, tensorQubits_sum_right]
  simp_rw [tensorQubits_smul_right, tensorQubits_ket, map_sum, map_smul,
    oneHotDisentanglingShuffle_eval_basis hn, Finset.smul_sum]
  have hcomm :
      ∑ b : Fin n → Fin m → Bool,
        ∑ σ : Equiv.Perm (Fin n),
          (∏ k : Fin n, (ψ k).ofLp (b k)) •
            (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
              ket (Fin.append (Fin.append (permStateBits n σ) (fun _ : Fin (n - 1) ↦ false))
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          ∑ b : Fin n → Fin m → Bool,
            (∏ k : Fin n, (ψ k).ofLp (b k)) •
              ket (Fin.append (Fin.append (permStateBits n σ) (fun _ : Fin (n - 1) ↦ false))
                (blocksToBits (fun k ↦ b (σ⁻¹ k)))) := by
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm]
  rw [hcomm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [prodBlocksState_comp_perm ψ σ, tensorQubits_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [tensorQubits_smul_right, permKet_eq_prodBlocksState, prodBlocksState_ket,
    ← permStateBits_eq_blocksToBits, tensorQubits_ket, tensorQubits_ket]

/-- **Correctness of `A_oh` (`main.tex:691-697`, Table II)**:
`oneHotDisentanglingStatePrepSchedule` implements the disentangling state preparation unitary `A`
(Eq. (2)) using `n - 1` ancilla qubits. -/
theorem oneHotDisentanglingStatePrep_correct {n : ℕ} (hn : 1 ≤ n) :
    (oneHotDisentanglingStatePrepSchedule n).toCircuit.eval
        (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false))) =
      (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin n),
          tensorQubits (permKet n σ) (ket (fun _ ↦ false)) := by
  let ψ0 : Fin n → Qubits 0 := fun _ ↦ ket (fun i : Fin 0 ↦ Fin.elim0 i)
  have hprod0 : ∀ σ : Equiv.Perm (Fin n),
      prodBlocksState (fun k ↦ ψ0 (σ⁻¹ k)) = ket (fun i : Fin 0 ↦ Fin.elim0 i) := by
    intro σ
    rw [prodBlocksState_ket]; congr 1; funext i; exact Fin.elim0 i
  have hthm := oneHotDisentanglingShuffle_correct (m := 0) hn ψ0
  have h1 : prodBlocksState ψ0 = ket (fun i : Fin 0 ↦ Fin.elim0 i) := by simpa using hprod0 1
  rw [h1, tensorQubits_ket_zero_right] at hthm
  simp_rw [hprod0, tensorQubits_ket_zero_right] at hthm
  exact hthm

/-! ### Exact Gate and Cycle Counts for `B_oh` and `A_oh` -/

/-- Exact gate count of `B_oh`. -/
theorem oneHotDisentanglingShuffle_gateCount (m n : ℕ) (gc : GateCosts) :
    (oneHotDisentanglingShuffleSchedule m n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) := by
  rw [oneHotDisentanglingShuffleSchedule, CircuitSchedule.gateCount_seq,
    permInitSchedule_gateCount, CircuitSchedule.gateCount_ofList, List.map_map]
  have hiter : ∀ i (hin : i < n),
      (oneHotDisentanglingShuffleIter m n i hin).gateCount gc =
        (oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i) := by
    intro i hin
    rw [oneHotDisentanglingShuffleIter, CircuitSchedule.gateCount_seq,
      CircuitSchedule.gateCount_seq, CircuitSchedule.gateCount_mapWires,
      ohDisentSwapLoop, CircuitSchedule.gateCount_ofList, List.map_map,
      ohDisentUncompLoop, CircuitSchedule.gateCount_ofList, List.map_map]
    simp only [Function.comp_def, CircuitSchedule.gateCount_seq,
      multiCtrlSubregSwapSchedule_gateCount, multiCtrlBitFlipSchedule_gateCount,
      List.length_singleton, one_mul, list_sum_const_finRange]
    ring
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.gateCount gc) ∘ fun r : Fin (n - 1) ↦
          oneHotDisentanglingShuffleIter m n (r.val + 1) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦
        (oneHotPrepSchedule (r.val + 1)).gateCount gc +
          (r.val + 1) * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) +
          (r.val + 1) * gc.mcx (numBits (r.val + 1)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply]
    exact hiter (r.val + 1) (by omega)
  rw [hmap, list_sum_finRange_eq_sum_Ico n (fun i ↦ (oneHotPrepSchedule i).gateCount gc +
      i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact cycle count of `B_oh`. -/
theorem oneHotDisentanglingShuffle_cycleCount (m n : ℕ) (gc : GateCosts) :
    (oneHotDisentanglingShuffleSchedule m n).cycleCount gc =
      (if 2 ≤ n then gc.x else 0) +
      ∑ i ∈ Finset.Ico 1 n,
        ((oneHotPrepSchedule i).cycleCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) := by
  rw [oneHotDisentanglingShuffleSchedule, CircuitSchedule.cycleCount_seq,
    permInitSchedule_cycleCount, CircuitSchedule.cycleCount_ofList, List.map_map]
  have hiter : ∀ i (hin : i < n),
      (oneHotDisentanglingShuffleIter m n i hin).cycleCount gc =
        (oneHotPrepSchedule i).cycleCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i) := by
    intro i hin
    rw [oneHotDisentanglingShuffleIter, CircuitSchedule.cycleCount_seq,
      CircuitSchedule.cycleCount_seq, CircuitSchedule.cycleCount_mapWires,
      ohDisentSwapLoop, CircuitSchedule.cycleCount_ofList, List.map_map,
      ohDisentUncompLoop, CircuitSchedule.cycleCount_ofList, List.map_map]
    simp only [Function.comp_def, CircuitSchedule.cycleCount_seq,
      multiCtrlSubregSwapSchedule_cycleCount, multiCtrlBitFlipSchedule_cycleCount,
      List.length_singleton, one_mul, list_sum_const_finRange]
    ring
  have hmap :
      ((List.finRange (n - 1)).map
        ((CircuitSchedule.cycleCount gc) ∘ fun r : Fin (n - 1) ↦
          oneHotDisentanglingShuffleIter m n (r.val + 1) (by omega))) =
      (List.finRange (n - 1)).map fun r ↦
        (oneHotPrepSchedule (r.val + 1)).cycleCount gc +
          (r.val + 1) * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) +
          (r.val + 1) * gc.mcx (numBits (r.val + 1)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply]
    exact hiter (r.val + 1) (by omega)
  rw [hmap, list_sum_finRange_eq_sum_Ico n (fun i ↦ (oneHotPrepSchedule i).cycleCount gc +
    i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i))]

/-- Exact gate count of `A_oh`. -/
theorem oneHotDisentanglingStatePrep_gateCount (n : ℕ) (gc : GateCosts) :
    (oneHotDisentanglingStatePrepSchedule n).gateCount gc =
      ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * permWidth n * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) := by
  simpa only [oneHotDisentanglingStatePrepSchedule, add_zero] using
    oneHotDisentanglingShuffle_gateCount 0 n gc

/-- Exact cycle count of `A_oh`. -/
theorem oneHotDisentanglingStatePrep_cycleCount (n : ℕ) (gc : GateCosts) :
    (oneHotDisentanglingStatePrepSchedule n).cycleCount gc =
      (if 2 ≤ n then gc.x else 0) +
      ∑ i ∈ Finset.Ico 1 n,
        ((oneHotPrepSchedule i).cycleCount gc +
          i * permWidth n * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) := by
  simpa only [oneHotDisentanglingStatePrepSchedule, add_zero] using
    oneHotDisentanglingShuffle_cycleCount 0 n gc

end

end Papers.arxiv_2504_17965
