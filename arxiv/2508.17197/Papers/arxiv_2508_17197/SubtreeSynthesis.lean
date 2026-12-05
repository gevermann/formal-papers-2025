module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Lvzhou Li, "Optimal Circuit
   Size for Fixed-Hamming-Weight Quantum States Preparation", arXiv:2508.17197,
   https://arxiv.org/abs/2508.17197. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import Papers.arxiv_2508_17197.Gates
public import Papers.arxiv_2508_17197.HammingTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Register Layout and Recursive Subtree Synthesis (`arXiv:2508.17197`, §3, Algorithm 2)

This module defines the `(n + max(0, n - 3))`-qubit register layout (`n` working qubits
`q₁, …, qₙ` and `n - 3` ancillary qubits `a₃, …, a_{n-1}`), the target node amplitudes `p₀, p₁`
of Eqs. (7)–(8), and the recursive non-root traversal
procedure `statePrepSub` of Algorithm 2 (`\label{alg:hwk_synthesis}`, lines 22–38), proving its
gate-set membership, `≤ 10 * choose p ℓ` size bound, control-off identity invariant, and
control-on exact superposition invariant.

## Main definitions

* `Papers.arxiv_2508_17197.ancillaCount`, `totalQubits`, `workEmb`, `workWire`, `ancWire`,
  `ctrlWire`: qubit register layout with `max(0, n - 3)` ancillas.
* `Papers.arxiv_2508_17197.ancZeroBelow`, `replacePrefix`: register state invariants.
* `Papers.arxiv_2508_17197.nodeAmp`: target amplitudes of Eqs. (7)–(8).
* `Papers.arxiv_2508_17197.statePrepSub`: recursive non-root circuit synthesis.

## Main results

* `Papers.arxiv_2508_17197.isOver_statePrepSub`: every gate lies in `hwkGateSet`.
* `Papers.arxiv_2508_17197.length_statePrepSub_add_le`:
  `(statePrepSub k ψ p ℓ suf).length + 14 ≤ 10 * choose p ℓ`.
* `Papers.arxiv_2508_17197.eval_statePrepSub_off`: control-off identity preservation.
* `Papers.arxiv_2508_17197.eval_statePrepSub_on`: exact control-on superposition synthesis.
-/

public section

namespace Papers.arxiv_2508_17197

open Cslib Cslib.Quantum Finset

/-! ### Register layout on `n + max(0, n - 3)` qubits -/

/-- Number of ancillary qubits `max{0, n - 3}` used by Algorithm 2 (`arXiv:2508.17197`, §3). -/
@[expose] def ancillaCount (n : ℕ) : ℕ := n - 3

/-- `ancillaCount n` agrees with `max 0 ((n : ℤ) - 3)` over `ℤ`. -/
theorem ancillaCount_eq_max_int (n : ℕ) : (ancillaCount n : ℤ) = max 0 ((n : ℤ) - 3) := by
  unfold ancillaCount
  omega

/-- Total number of qubits `n + ancillaCount n` in the circuit register. -/
@[expose] def totalQubits (n : ℕ) : ℕ := n + ancillaCount n

/-- Embedding of the `n` working qubits into the first `n` wires of `Fin (totalQubits n)`. -/
@[expose] def workEmb (n : ℕ) : Fin n ↪ Fin (totalQubits n) :=
  blockEmb 0 (show 0 + n ≤ totalQubits n by unfold totalQubits; omega)

/-- Working qubit `q_{j + 1}` (0-indexed `j < n`) in `Fin (totalQubits n)`. -/
def workWire (n j : ℕ) (hj : j < n) : Fin (totalQubits n) :=
  ⟨j, by unfold totalQubits; omega⟩

/-- Ancillary qubit `a_j` (`3 ≤ j < n`) in `Fin (totalQubits n)`. -/
def ancWire (n j : ℕ) (h3 : 3 ≤ j) (hj : j < n) : Fin (totalQubits n) :=
  ⟨n + (j - 3), by unfold totalQubits ancillaCount; omega⟩

@[simp] theorem workWire_val (n j : ℕ) (hj : j < n) : (workWire n j hj : ℕ) = j := by rfl

@[simp] theorem ancWire_val (n j : ℕ) (h3 : 3 ≤ j) (hj : j < n) :
    (ancWire n j h3 hj : ℕ) = n + (j - 3) := by rfl

@[simp] theorem workEmb_val (n : ℕ) (j : Fin n) : (workEmb n j : ℕ) = j.val := by
  unfold workEmb
  rw [blockEmb_apply_val, add_zero]

/-- `workEmb n j` equals `workWire n j.val j.isLt`. -/
theorem workEmb_apply (n : ℕ) (j : Fin n) : workEmb n j = workWire n j.val j.isLt := by
  apply Fin.ext
  rw [workEmb_val, workWire_val]

/-- Control qubit `c` at remaining prefix length `p` (`2 ≤ p < n`, i.e., depth `i = n - p ≥ 1`):
`q_n` when `i = 1` (`p + 1 = n`), and `a_{p + 1} = a_{n - i + 1}` when `i ≥ 2` (`p + 1 < n`). -/
def ctrlWire (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p < n) : Fin (totalQubits n) :=
  if h : p + 1 = n then
    workWire n (n - 1) (by omega)
  else
    ancWire n (p + 1) (by omega) (by omega)

/-- Distinct indices give distinct working wires. -/
theorem workWire_ne_of_ne {n j₁ j₂ : ℕ} (h₁ : j₁ < n) (h₂ : j₂ < n) (hne : j₁ ≠ j₂) :
    workWire n j₁ h₁ ≠ workWire n j₂ h₂ :=
  fun h => hne (congrArg Fin.val h)

/-- Working wires are disjoint from ancillary wires. -/
theorem workWire_ne_ancWire {n j₁ j₂ : ℕ} (h₁ : j₁ < n) (h3 : 3 ≤ j₂) (h₂ : j₂ < n) :
    workWire n j₁ h₁ ≠ ancWire n j₂ h3 h₂ := by
  intro h
  have hv : j₁ = n + (j₂ - 3) := congrArg Fin.val h
  omega

/-- The control wire at prefix length `p` is distinct from every prefix working wire `j < p`. -/
theorem ctrlWire_ne_workWire {n p j : ℕ} (hp2 : 2 ≤ p) (hpn : p < n) (hj : j < p) :
    ctrlWire n p hp2 hpn ≠ workWire n j (by omega) := by
  unfold ctrlWire
  split_ifs with h
  · exact workWire_ne_of_ne _ _ (by omega)
  · exact (workWire_ne_ancWire _ _ _).symm

/-- The control wire at prefix length `p` is distinct from every ancilla `a_j` (`3 ≤ j ≤ p`). -/
theorem ctrlWire_ne_ancWire {n p j : ℕ} (hp2 : 2 ≤ p) (hpn : p < n)
    (h3 : 3 ≤ j) (hjp : j ≤ p) :
    ctrlWire n p hp2 hpn ≠ ancWire n j h3 (by omega) := by
  unfold ctrlWire
  split_ifs with h
  · exact workWire_ne_ancWire _ _ _
  · intro heq
    have hv : n + (p + 1 - 3) = n + (j - 3) := congrArg Fin.val heq
    omega

/-- At depth `i = 1` (`p = n - 1`), `ctrlWire` is the last working wire `q_n`. -/
theorem ctrlWire_eq_workWire_top {n : ℕ} (hn : 3 ≤ n) :
    ctrlWire n (n - 1) (by omega) (by omega) = workWire n (n - 1) (by omega) := by
  unfold ctrlWire
  rw [dite_eq_left (by omega)]

/-- At depth `i ≥ 2` (`p + 1 < n`), `ctrlWire` is the ancillary wire `a_{p + 1}`. -/
theorem ctrlWire_eq_ancWire_of_lt {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p + 1 < n) :
    ctrlWire n p hp2 (by omega) = ancWire n (p + 1) (by omega) hpn := by
  unfold ctrlWire
  rw [dite_eq_right (by omega)]

/-- Predicate stating that all ancilla qubits `a₃, …, a_p` are `false` in basis state `x`. -/
def ancZeroBelow (n p : ℕ) (x : Fin (totalQubits n) → Bool) : Prop :=
  ∀ j (h3 : 3 ≤ j), j ≤ p → ∀ (hjn : j < n), x (ancWire n j h3 hjn) = false

/-- Characterization of `ancZeroBelow`. -/
theorem ancZeroBelow_iff {n p : ℕ} {x : Fin (totalQubits n) → Bool} :
    ancZeroBelow n p x ↔
      ∀ j (h3 : 3 ≤ j), j ≤ p → ∀ (hjn : j < n), x (ancWire n j h3 hjn) = false := by
  rfl

/-- Monotonicity of `ancZeroBelow` in the prefix bound. -/
theorem ancZeroBelow_mono {n p q : ℕ} {x : Fin (totalQubits n) → Bool}
    (hpq : q ≤ p) (hx : ancZeroBelow n p x) : ancZeroBelow n q x :=
  fun j h3 hjq hjn => hx j h3 (by omega) hjn

/-- Updating a working wire preserves `ancZeroBelow`. -/
theorem ancZeroBelow_update_work {n p j : ℕ} (hj : j < n) (b : Bool)
    {x : Fin (totalQubits n) → Bool} (hx : ancZeroBelow n p x) :
    ancZeroBelow n p (Function.update x (workWire n j hj) b) := by
  intro a h3 hap han
  rw [Function.update_of_ne (workWire_ne_ancWire hj h3 han).symm]
  exact hx a h3 hap han

/-- Updating ancilla `a_p` preserves `ancZeroBelow n (p - 1)`. -/
theorem ancZeroBelow_update_anc_self {n p : ℕ} (h3 : 3 ≤ p) (hpn : p < n) (b : Bool)
    {x : Fin (totalQubits n) → Bool} (hx : ancZeroBelow n (p - 1) x) :
    ancZeroBelow n (p - 1) (Function.update x (ancWire n p h3 hpn) b) := by
  intro a ha3 hap han
  have hne : ancWire n a ha3 han ≠ ancWire n p h3 hpn := by
    intro h
    have hv : n + (a - 3) = n + (p - 3) := congrArg Fin.val h
    omega
  rw [Function.update_of_ne hne]
  exact hx a ha3 hap han

/-! ### Prefix replacement on full register basis strings -/

/-- Replace the first `p` working bits of full register string `x` with those of `y : Fin n → Bool`,
leaving suffix working bits (`p ≤ j < n`) and all ancilla bits unchanged. -/
def replacePrefix {n : ℕ} (x : Fin (totalQubits n) → Bool) (p : ℕ) (y : Fin n → Bool) :
    Fin (totalQubits n) → Bool :=
  fun q => if hq : q.val < min p n then y ⟨q.val, lt_of_lt_of_le hq (min_le_right p n)⟩ else x q

/-- Outside the first `p` wires, `replacePrefix x p y` agrees with `x`. -/
theorem replacePrefix_of_ge {n p : ℕ} (x : Fin (totalQubits n) → Bool) (y : Fin n → Bool)
    {q : Fin (totalQubits n)} (hq : p ≤ q.val) :
    replacePrefix x p y q = x q := by
  unfold replacePrefix
  rw [dite_eq_right (by omega)]

/-- Inside the first `p` working wires (`p ≤ n`), `replacePrefix x p y` agrees with `y`. -/
theorem replacePrefix_work_of_lt {n p : ℕ} (hp : p ≤ n) (x : Fin (totalQubits n) → Bool)
    (y : Fin n → Bool) {j : ℕ} (hj : j < p) :
    replacePrefix x p y (workWire n j (by omega)) = y ⟨j, by omega⟩ := by
  unfold replacePrefix
  rw [dite_eq_left (by rw [workWire_val]; omega)]
  rfl

/-- Extending a replaced prefix by one bit when `x` already matches `y` at position `p`. -/
theorem replacePrefix_eq_succ_of_bit {n p : ℕ} (hp : p < n) (x : Fin (totalQubits n) → Bool)
    (y : Fin n → Bool) (hbit : x (workWire n p hp) = y ⟨p, hp⟩) :
    replacePrefix x p y = replacePrefix x (p + 1) y := by
  funext q
  by_cases hqp : q = workWire n p hp
  · subst hqp
    rw [replacePrefix_of_ge x y (by simp), hbit,
      replacePrefix_work_of_lt (by omega) x y (by omega)]
  · have hqv : q.val ≠ p := fun h => hqp (Fin.ext h)
    unfold replacePrefix
    by_cases hlt : q.val < p
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Restoring an ancilla wire after `replacePrefix` recovers `replacePrefix` on the original
string. -/
theorem replacePrefix_update_anc {n p j : ℕ} (h3 : 3 ≤ j) (hjn : j < n)
    (x : Fin (totalQubits n) → Bool) (y : Fin n → Bool) (b : Bool) :
    Function.update (replacePrefix (Function.update x (ancWire n j h3 hjn) b) p y)
      (ancWire n j h3 hjn) (x (ancWire n j h3 hjn)) = replacePrefix x p y := by
  funext q
  by_cases hq : q = ancWire n j h3 hjn
  · subst hq
    rw [Function.update_self]
    unfold replacePrefix
    rw [dite_eq_right (by rw [ancWire_val]; omega)]
  · rw [Function.update_of_ne hq]
    unfold replacePrefix
    by_cases hlt : q.val < min p n
    · rw [dite_eq_left hlt, dite_eq_left hlt]
    · rw [dite_eq_right hlt, dite_eq_right hlt, Function.update_of_ne hq]

/-- Replacing all `n` working bits of an ancilla-zero string `x` yields `glue (workEmb n) y 0`. -/
theorem replacePrefix_length_eq_glue {n : ℕ} {x : Fin (totalQubits n) → Bool}
    (hanc : ∀ q : Fin (totalQubits n), n ≤ q.val → x q = false) (y : Fin n → Bool) :
    replacePrefix x n y = glue (workEmb n) y (fun _ => false) := by
  funext q
  by_cases hq : q.val < n
  · have hqeq : q = workEmb n ⟨q.val, hq⟩ := Fin.ext (by rw [workEmb_val])
    conv_rhs => rw [hqeq, glue_apply_emb]
    unfold replacePrefix
    rw [dite_eq_left (by omega)]
  · rw [replacePrefix_of_ge x y (by omega), hanc q (by omega)]
    rw [glue_of_not _ _ _ (fun i hi => by
      have hv : i.val = q.val := by
        have h' := congrArg Fin.val hi
        rw [workEmb_val] at h'
        exact h'
      omega)]

/-! ### Target amplitudes `p₀, p₁` (`arXiv:2508.17197`, Eqs. (7)–(8)) -/

/-- Target amplitude assigned to a Hamming-tree node at remaining prefix length `p`, prefix
Hamming weight `ℓ`, and suffix `suf`: `√(∑_{x ∈ ℬ_s} |ψ_x|²)` if internal (`0 < ℓ < p`),
and the exact leaf amplitude `ψ_{s'}` if a leaf (`ℓ = 0` or `ℓ = p`). -/
noncomputable def nodeAmp {n : ℕ} (ψ : Qubits n) (k p ℓ : ℕ) (suf : Fin n → Bool) : ℂ :=
  if 0 < ℓ ∧ ℓ < p then
    ((Real.sqrt (∑ x ∈ suffixStrings k p suf, ‖ψ.ofLp x‖ ^ 2) : ℝ) : ℂ)
  else
    ψ.ofLp (nodeString p ℓ suf)

/-- At an internal node (`0 < ℓ < p`), `nodeAmp` is the nonnegative square root of the
squared-amplitude sum over `suffixStrings k p suf`. -/
theorem nodeAmp_internal {n k p ℓ : ℕ} (ψ : Qubits n) (suf : Fin n → Bool)
    (h0 : 0 < ℓ) (hlt : ℓ < p) :
    nodeAmp ψ k p ℓ suf =
      ((Real.sqrt (∑ x ∈ suffixStrings k p suf, ‖ψ.ofLp x‖ ^ 2) : ℝ) : ℂ) := by
  unfold nodeAmp
  rw [ite_eq_left ⟨h0, hlt⟩]

/-- At a leaf (`ℓ = 0` or `ℓ = p`), `nodeAmp` is the exact amplitude `ψ_{nodeString p ℓ suf}`. -/
theorem nodeAmp_leaf {n k p ℓ : ℕ} (ψ : Qubits n) (suf : Fin n → Bool)
    (hleaf : ¬ (0 < ℓ ∧ ℓ < p)) :
    nodeAmp ψ k p ℓ suf = ψ.ofLp (nodeString p ℓ suf) := by
  unfold nodeAmp
  rw [ite_eq_right hleaf]

/-- The squared modulus of `nodeAmp ψ k p ℓ suf` equals `∑_{x ∈ ℬ_s} |ψ_x|²`. -/
theorem norm_sq_nodeAmp {n k p ℓ : ℕ} {ψ : Qubits n} {suf : Fin n → Bool}
    (hp : p ≤ n) (hℓp : ℓ ≤ p) (hℓ : ℓ + sufWeight p suf = k) :
    ‖nodeAmp ψ k p ℓ suf‖ ^ 2 = ∑ x ∈ suffixStrings k p suf, ‖ψ.ofLp x‖ ^ 2 := by
  unfold nodeAmp
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  · have hor : ℓ = 0 ∨ ℓ = p := by omega
    rcases hor with rfl | rfl
    · rw [zero_add] at hℓ
      rw [suffixStrings_eq_singleton_zero hp hℓ, Finset.sum_singleton]
    · rw [suffixStrings_eq_singleton_self hp hℓ, Finset.sum_singleton]

/-- At an internal node `(p + 1, ℓ)`, `√(|p₀|² + |p₁|²)` equals `nodeAmp ψ k (p + 1) ℓ suf`. -/
theorem sqrt_split_eq_nodeAmp {n k p ℓ : ℕ} {ψ : Qubits n} {suf : Fin n → Bool}
    (hp : p < n) (hℓ0 : 0 < ℓ) (hℓp : ℓ < p + 1) (hℓ : ℓ + sufWeight (p + 1) suf = k) :
    ((Real.sqrt (‖nodeAmp ψ k p ℓ (Function.update suf ⟨p, hp⟩ false)‖ ^ 2 +
        ‖nodeAmp ψ k p (ℓ - 1) (Function.update suf ⟨p, hp⟩ true)‖ ^ 2) : ℝ) : ℂ) =
      nodeAmp ψ k (p + 1) ℓ suf := by
  have h0 : ℓ + sufWeight p (Function.update suf ⟨p, hp⟩ false) = k := by
    rw [sufWeight_update_false hp suf]; exact hℓ
  have h1 : (ℓ - 1) + sufWeight p (Function.update suf ⟨p, hp⟩ true) = k := by
    rw [sufWeight_update_true hp suf]; omega
  rw [norm_sq_nodeAmp (by omega) (by omega) h0, norm_sq_nodeAmp (by omega) (by omega) h1,
    ← Finset.sum_union (disjoint_suffixStrings_split hp suf),
    ← suffixStrings_succ_eq_union hp suf, nodeAmp_internal ψ suf hℓ0 hℓp]

/-! ### Recursive preorder-traversal circuit synthesis (Algorithm 2, lines 22–38) -/

/-- Non-root internal-node circuit `StatePrep(v)` (`arXiv:2508.17197`, Algorithm 2, lines 22–38),
structurally recursive on remaining prefix length `p = n - i`. -/
noncomputable def statePrepSub {n : ℕ} (k : ℕ) (ψ : Qubits n) :
    (p : ℕ) → ℕ → (Fin n → Bool) → Circuit (totalQubits n)
  | 0, _, _ => []
  | p + 1, ℓ, suf =>
    if h : 2 ≤ p + 1 ∧ p + 1 < n ∧ 0 < ℓ ∧ ℓ < p + 1 then
      let c := ctrlWire n (p + 1) h.1 h.2.1
      let qt := workWire n p (by omega)
      let qf := workWire n (p - ℓ) (by omega)
      let hct : c ≠ qt := ctrlWire_ne_workWire h.1 h.2.1 (by omega)
      let hcf : c ≠ qf := ctrlWire_ne_workWire h.1 h.2.1 (by omega)
      let htf : qt ≠ qf := workWire_ne_of_ne _ _ (by omega)
      let suf₀ := Function.update suf ⟨p, by omega⟩ false
      let suf₁ := Function.update suf ⟨p, by omega⟩ true
      let p₀ := nodeAmp ψ k p ℓ suf₀
      let p₁ := nodeAmp ψ k p (ℓ - 1) suf₁
      let ang := splitAngles p₀ p₁
      let step1 : Circuit (totalQubits n) :=
        circuitControlledU3 ang.1 ang.2.1 ang.2.2 c qt hct ++
          [placeX qt, placeToffoli c qt qf hct hcf htf, placeX qt]
      let leftPart : Circuit (totalQubits n) :=
        if hl : ℓ < p then
          let qa := ancWire n (p + 1) (by omega) h.2.1
          let hca : c ≠ qa := ctrlWire_ne_ancWire h.1 h.2.1 (by omega) (le_refl _)
          let hta : qt ≠ qa := workWire_ne_ancWire _ (by omega) h.2.1
          [placeX qt, placeToffoli c qt qa hct hca hta] ++
            statePrepSub k ψ p ℓ suf₀ ++
            [placeToffoli c qt qa hct hca hta, placeX qt]
        else
          []
      let rightPart : Circuit (totalQubits n) :=
        if hr : 1 < ℓ then
          let qa := ancWire n (p + 1) (by omega) h.2.1
          let hca : c ≠ qa := ctrlWire_ne_ancWire h.1 h.2.1 (by omega) (le_refl _)
          let hta : qt ≠ qa := workWire_ne_ancWire _ (by omega) h.2.1
          [placeToffoli c qt qa hct hca hta] ++
            statePrepSub k ψ p (ℓ - 1) suf₁ ++
            [placeToffoli c qt qa hct hca hta]
        else
          []
      step1 ++ leftPart ++ rightPart
    else
      []

/-- Every gate in `statePrepSub` belongs to `hwkGateSet`. -/
theorem isOver_statePrepSub {n : ℕ} (k : ℕ) (ψ : Qubits n) (p ℓ : ℕ) (suf : Fin n → Bool) :
    Circuit.IsOver hwkGateSet (statePrepSub k ψ p ℓ suf) := by
  induction p generalizing ℓ suf with
  | zero => intro g hg; cases hg
  | succ p ih =>
    unfold statePrepSub
    by_cases h : 2 ≤ p + 1 ∧ p + 1 < n ∧ 0 < ℓ ∧ ℓ < p + 1
    · rw [dite_eq_left h]
      refine isOver_append (isOver_append ?_ ?_) ?_
      · refine isOver_append (isOver_circuitControlledU3 _ _ _ _ _ _) ?_
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact placeX_mem_hwkGateSet _
        · exact placeToffoli_mem_hwkGateSet ..
        · exact placeX_mem_hwkGateSet _
      · by_cases hl : ℓ < p
        · rw [dite_eq_left hl]
          refine isOver_append (isOver_append ?_ (ih _ _)) ?_
          · intro g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact placeX_mem_hwkGateSet _
            · exact placeToffoli_mem_hwkGateSet ..
          · intro g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact placeToffoli_mem_hwkGateSet ..
            · exact placeX_mem_hwkGateSet _
        · rw [dite_eq_right hl]
          intro g hg; cases hg
      · by_cases hr : 1 < ℓ
        · rw [dite_eq_left hr]
          refine isOver_append (isOver_append ?_ (ih _ _)) ?_
          · intro g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            subst hg; exact placeToffoli_mem_hwkGateSet ..
          · intro g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            subst hg; exact placeToffoli_mem_hwkGateSet ..
        · rw [dite_eq_right hr]
          intro g hg; cases hg
    · rw [dite_eq_right h]
      intro g hg; cases hg

/-- Gate-count bound for non-root subtrees: `|statePrepSub p ℓ| + 14 ≤ 10 * choose p ℓ`
whenever `2 ≤ p < n` and `0 < ℓ < p`. -/
theorem length_statePrepSub_add_le {n : ℕ} (k : ℕ) (ψ : Qubits n) (p ℓ : ℕ) (suf : Fin n → Bool)
    (hp2 : 2 ≤ p) (hpn : p < n) (hℓ0 : 0 < ℓ) (hℓp : ℓ < p) :
    (statePrepSub k ψ p ℓ suf).length + 14 ≤ 10 * Nat.choose p ℓ := by
  induction p generalizing ℓ suf with
  | zero => omega
  | succ p ih =>
    have hcond : 2 ≤ p + 1 ∧ p + 1 < n ∧ 0 < ℓ ∧ ℓ < p + 1 := ⟨hp2, hpn, hℓ0, hℓp⟩
    unfold statePrepSub
    rw [dite_eq_left hcond]
    dsimp only
    have hchoose : Nat.choose (p + 1) ℓ = Nat.choose p (ℓ - 1) + Nat.choose p ℓ := by
      cases ℓ with
      | zero => omega
      | succ m => exact Nat.choose_succ_succ p m
    rw [hchoose]
    by_cases hl : ℓ < p <;> by_cases hr : 1 < ℓ
    · rw [dite_eq_left hl, dite_eq_left hr]
      simp only [List.length_append, length_circuitControlledU3, List.length_cons, List.length_nil]
      have h1 := ih ℓ (Function.update suf ⟨p, by omega⟩ false) (by omega) (by omega) hℓ0 hl
      have h2 := ih (ℓ - 1) (Function.update suf ⟨p, by omega⟩ true)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · rw [dite_eq_left hl, dite_eq_right hr]
      simp only [List.length_append, length_circuitControlledU3, List.length_cons, List.length_nil]
      have h1 := ih ℓ (Function.update suf ⟨p, by omega⟩ false) (by omega) (by omega) hℓ0 hl
      have hℓ1 : ℓ = 1 := by omega
      have hc0 : Nat.choose p (ℓ - 1) = 1 := by rw [hℓ1]; simp
      omega
    · rw [dite_eq_right hl, dite_eq_left hr]
      simp only [List.length_append, length_circuitControlledU3, List.length_cons, List.length_nil]
      have h2 := ih (ℓ - 1) (Function.update suf ⟨p, by omega⟩ true)
        (by omega) (by omega) (by omega) (by omega)
      have hℓeq : ℓ = p := by omega
      have hcp : Nat.choose p ℓ = 1 := by rw [hℓeq, Nat.choose_self]
      omega
    · rw [dite_eq_right hl, dite_eq_right hr]
      simp only [List.length_append, length_circuitControlledU3, List.length_cons, List.length_nil]
      have hℓ1 : ℓ = 1 := by omega
      have hℓeq : ℓ = p := by omega
      have hc0 : Nat.choose p (ℓ - 1) = 1 := by rw [hℓ1]; simp
      have hcp : Nat.choose p ℓ = 1 := by rw [hℓeq, Nat.choose_self]
      omega

private theorem update_not_twice {α : Type*} [DecidableEq α] (x : α → Bool) (t : α) :
    Function.update (Function.update x t (!x t)) t (!(Function.update x t (!x t) t)) = x := by
  funext j
  by_cases hj : j = t
  · subst hj; simp
  · simp [hj]

/-- Control-off invariant: whenever the control bit `c` is `false` and ancillas `a₃, …, a_p`
are `false`, `statePrepSub k ψ p ℓ suf` acts as the identity on `|x⟩`. -/
theorem eval_statePrepSub_off {n : ℕ} (k : ℕ) (ψ : Qubits n) (p ℓ : ℕ) (suf : Fin n → Bool)
    (hp2 : 2 ≤ p) (hpn : p < n) {x : Fin (totalQubits n) → Bool}
    (hc : x (ctrlWire n p hp2 hpn) = false) (hanc : ancZeroBelow n p x) :
    Circuit.eval (statePrepSub k ψ p ℓ suf) (ket x) = ket x := by
  induction p generalizing ℓ suf x with
  | zero => omega
  | succ p ih =>
    unfold statePrepSub
    by_cases hcond : 2 ≤ p + 1 ∧ p + 1 < n ∧ 0 < ℓ ∧ ℓ < p + 1
    · rw [dite_eq_left hcond]
      set c := ctrlWire n (p + 1) hp2 hpn
      set qt := workWire n p (by omega)
      set qf := workWire n (p - ℓ) (by omega)
      have hct : c ≠ qt := ctrlWire_ne_workWire hp2 hpn (by omega)
      have hcf : c ≠ qf := ctrlWire_ne_workWire hp2 hpn (by omega)
      have htf : qt ≠ qf := workWire_ne_of_ne _ _ (by omega)
      set suf₀ := Function.update suf ⟨p, by omega⟩ false
      set suf₁ := Function.update suf ⟨p, by omega⟩ true
      set ang := splitAngles (nodeAmp ψ k p ℓ suf₀) (nodeAmp ψ k p (ℓ - 1) suf₁)
      rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append]
      -- Step 1 acts as identity when c = false
      have hstep1 : Circuit.eval
          [placeX qt, placeToffoli c qt qf hct hcf htf, placeX qt]
          (Circuit.eval (circuitControlledU3 ang.1 ang.2.1 ang.2.2 c qt hct) (ket x)) = ket x := by
        rw [eval_circuitControlledU3_ket_false _ _ _ c qt hct hc]
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeToffoli_ket]
        have hc' : Function.update x qt (!x qt) c = false := by
          rw [Function.update_of_ne hct]; exact hc
        rw [hc']
        simp only [Bool.false_and, Bool.xor_false, Function.update_eq_self]
        rw [update_not_twice]
      rw [hstep1]
      -- Left child acts as identity when c = false
      have hleft :
          Circuit.eval
            (if hl : ℓ < p then
              [placeX qt, placeToffoli c qt (ancWire n (p + 1) (by omega) hpn) hct
                (ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _))
                (workWire_ne_ancWire _ (by omega) hpn)] ++
              statePrepSub k ψ p ℓ suf₀ ++
              [placeToffoli c qt (ancWire n (p + 1) (by omega) hpn) hct
                (ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _))
                (workWire_ne_ancWire _ (by omega) hpn), placeX qt]
            else []) (ket x) = ket x := by
        split_ifs with hl
        · set qa := ancWire n (p + 1) (by omega) hpn
          have hta : qt ≠ qa := workWire_ne_ancWire _ (by omega) hpn
          rw [Circuit.eval_append, Circuit.eval_append]
          simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeToffoli_ket]
          have hc' : Function.update x qt (!x qt) c = false := by
            rw [Function.update_of_ne hct]; exact hc
          rw [hc']
          simp only [Bool.false_and, Bool.xor_false, Function.update_eq_self]
          have hqa0 : Function.update x qt (!x qt)
              (ctrlWire n p (by omega) (by omega)) = false := by
            rw [ctrlWire_eq_ancWire_of_lt (by omega) hpn, Function.update_of_ne hta.symm]
            exact hanc (p + 1) (by omega) (le_refl _) hpn
          have hanc' : ancZeroBelow n p (Function.update x qt (!x qt)) :=
            ancZeroBelow_update_work _ _ (ancZeroBelow_mono (by omega) hanc)
          rw [ih ℓ suf₀ (by omega) (by omega) hqa0 hanc', eval_placeToffoli_ket, hc']
          simp only [Bool.false_and, Bool.xor_false, Function.update_eq_self, eval_placeX_ket,
            update_not_twice]
        · exact Circuit.eval_nil (ket x)
      rw [hleft]
      -- Right child acts as identity when c = false
      by_cases hr : 1 < ℓ
      · rw [dite_eq_left hr]
        rw [Circuit.eval_append, Circuit.eval_append]
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeToffoli_ket]
        have hc' : x (ctrlWire n (p + 1) hcond.1 hcond.2.1) = false := hc
        rw [hc']
        simp only [Bool.false_and, Bool.xor_false, Function.update_eq_self]
        have hqa0 : x (ctrlWire n p (by omega) (by omega)) = false := by
          rw [ctrlWire_eq_ancWire_of_lt (by omega) hpn]
          exact hanc (p + 1) (by omega) (le_refl _) hpn
        rw [ih (ℓ - 1) suf₁ (by omega) (by omega) hqa0 (ancZeroBelow_mono (by omega) hanc),
          eval_placeToffoli_ket, hc']
        simp
      · rw [dite_eq_right hr, Circuit.eval_nil]
    · rw [dite_eq_right hcond, Circuit.eval_nil]

/-- Control-on invariant: when `x c = true`, ancillas `a₃, …, a_p` are `false`, and the first
`p` working bits of `x` hold `0^{p - ℓ} 1^ℓ`, scaling `eval (statePrepSub k ψ p ℓ suf) |x⟩` by
`nodeAmp ψ k p ℓ suf` yields the exact target superposition over `suffixStrings k p suf`. -/
theorem eval_statePrepSub_on {n : ℕ} (k : ℕ) (ψ : Qubits n) (p ℓ : ℕ) (suf : Fin n → Bool)
    (hp2 : 2 ≤ p) (hpn : p < n) (hℓ0 : 0 < ℓ) (hℓp : ℓ < p)
    (hℓ : ℓ + sufWeight p suf = k) {x : Fin (totalQubits n) → Bool}
    (hc : x (ctrlWire n p hp2 hpn) = true) (hanc : ancZeroBelow n p x)
    (hpref : ∀ j : Fin n, j.val < p → x (workWire n j.val j.isLt) = decide (p - ℓ ≤ j.val)) :
    (nodeAmp ψ k p ℓ suf) • Circuit.eval (statePrepSub k ψ p ℓ suf) (ket x) =
      ∑ y ∈ suffixStrings k p suf, ψ.ofLp y • ket (replacePrefix x p y) := by
  induction p generalizing ℓ suf x with
  | zero => omega
  | succ p ih =>
    have hcond : 2 ≤ p + 1 ∧ p + 1 < n ∧ 0 < ℓ ∧ ℓ < p + 1 := ⟨hp2, hpn, hℓ0, hℓp⟩
    unfold statePrepSub
    rw [dite_eq_left hcond]
    set c := ctrlWire n (p + 1) hp2 hpn
    set qt := workWire n p (by omega)
    set qf := workWire n (p - ℓ) (by omega)
    have hct : c ≠ qt := ctrlWire_ne_workWire hp2 hpn (by omega)
    have hcf : c ≠ qf := ctrlWire_ne_workWire hp2 hpn (by omega)
    have htf : qt ≠ qf := workWire_ne_of_ne _ _ (by omega)
    set suf₀ := Function.update suf ⟨p, by omega⟩ false
    set suf₁ := Function.update suf ⟨p, by omega⟩ true
    set p₀ := nodeAmp ψ k p ℓ suf₀
    set p₁ := nodeAmp ψ k p (ℓ - 1) suf₁
    set ang := splitAngles p₀ p₁
    have h0_wt : ℓ + sufWeight p suf₀ = k := by
      rw [sufWeight_update_false (by omega) suf]; exact hℓ
    have h1_wt : (ℓ - 1) + sufWeight p suf₁ = k := by
      rw [sufWeight_update_true (by omega) suf]; omega
    have hxt : x qt = true := by
      simpa [qt, show p + 1 - ℓ ≤ p by omega] using hpref ⟨p, by omega⟩ (by dsimp; omega)
    have hxf : x qf = false := by
      simpa [qf, show ¬ p + 1 - ℓ ≤ p - ℓ by omega] using
        hpref ⟨p - ℓ, by omega⟩ (by dsimp; omega)
    set xL : Fin (totalQubits n) → Bool :=
      Function.update (Function.update x qt false) qf true
    -- Step 1: controlled-U3 + X-Toffoli-X splits r |x⟩ into p₀ |xL⟩ + p₁ |x⟩
    have hstep1 :
        nodeAmp ψ k (p + 1) ℓ suf •
          Circuit.eval
            (circuitControlledU3 ang.1 ang.2.1 ang.2.2 c qt hct ++
              [placeX qt, placeToffoli c qt qf hct hcf htf, placeX qt]) (ket x) =
          p₀ • ket xL + p₁ • ket x := by
      rw [Circuit.eval_append, eval_circuitControlledU3_ket_true _ _ _ c qt hct hc hxt,
        map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
      have ⟨hs0, hs1⟩ := splitAngles_spec p₀ p₁
      have hr : ((Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) : ℝ) : ℂ) = nodeAmp ψ k (p + 1) ℓ suf :=
        sqrt_split_eq_nodeAmp (by omega) hℓ0 hℓp hℓ
      rw [← hr]
      have hspec0 : ((Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) : ℝ) : ℂ) *
          (-Complex.exp (Complex.I * ang.2.2) * (Real.sin (ang.1 / 2) : ℂ)) = p₀ := hs0
      have hspec1 : ((Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (ang.2.1 + ang.2.2)) * (Real.cos (ang.1 / 2) : ℂ)) = p₁ := hs1
      rw [hspec0, hspec1]
      have hL : Circuit.eval [placeX qt, placeToffoli c qt qf hct hcf htf, placeX qt]
          (ket (Function.update x qt false)) = ket xL := by
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeToffoli_ket,
          Function.update_self, Bool.not_false, Function.update_idem]
        have hc1 : Function.update x qt true c = true := by
          rw [Function.update_of_ne hct]; exact hc
        have hf0 : Function.update x qt true qf = false := by
          rw [Function.update_of_ne htf.symm]; exact hxf
        rw [hc1, hf0]
        simp only [Bool.and_self, Bool.false_xor]
        congr 1
        funext q
        by_cases hqt : q = qt
        · subst hqt; simp [xL, htf]
        · by_cases hqf : q = qf
          · subst hqf; simp [xL, hqt]
          · simp [xL, hqt, hqf]
      have hR : Circuit.eval [placeX qt, placeToffoli c qt qf hct hcf htf, placeX qt]
          (ket x) = ket x := by
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeToffoli_ket, hxt,
          Bool.not_true]
        rw [Function.update_self]
        simp only [Bool.and_false, Bool.xor_false, Function.update_eq_self, Function.update_self,
          Bool.not_false, Function.update_idem]
        congr 1
        funext q
        by_cases hqt : q = qt
        · subst hqt; simp [hxt]
        · simp [hqt]
      rw [hL, hR]
    have hxL_c : xL c = true := by
      simp [xL, Function.update_of_ne hcf, Function.update_of_ne hct, hc]
    have hxL_t : xL qt = false := by
      simp [xL, Function.update_of_ne htf]
    have hxL_anc : ancZeroBelow n (p + 1) xL :=
      ancZeroBelow_update_work _ _ (ancZeroBelow_update_work _ _ hanc)
    have hxL_pref : ∀ j : Fin n, j.val < p →
        xL (workWire n j.val j.isLt) = decide (p - ℓ ≤ j.val) := by
      intro j hj
      by_cases hjp : j.val = p - ℓ
      · have hjeq : workWire n j.val j.isLt = qf := Fin.ext (by simp [qf, hjp])
        rw [hjeq]
        simp [xL, hjp]
      · have hjne_f : workWire n j.val j.isLt ≠ qf := workWire_ne_of_ne _ _ hjp
        have hjne_t : workWire n j.val j.isLt ≠ qt := workWire_ne_of_ne _ _ (by omega)
        simp only [xL, Function.update_of_ne hjne_f, Function.update_of_ne hjne_t]
        rw [hpref j (by omega)]
        simp only [decide_eq_decide]
        omega
    -- Step 2: left child
    rw [Circuit.eval_append, Circuit.eval_append, ← map_smul, ← map_smul, hstep1]
    have hstep2 :
        Circuit.eval
          (if hl : ℓ < p then
            [placeX qt, placeToffoli c qt (ancWire n (p + 1) (by omega) hpn) hct
              (ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _))
              (workWire_ne_ancWire _ (by omega) hpn)] ++
            statePrepSub k ψ p ℓ suf₀ ++
            [placeToffoli c qt (ancWire n (p + 1) (by omega) hpn) hct
              (ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _))
              (workWire_ne_ancWire _ (by omega) hpn), placeX qt]
          else []) (p₀ • ket xL + p₁ • ket x) =
        (∑ y ∈ suffixStrings k p suf₀,
          ψ.ofLp y • ket (replacePrefix x (p + 1) y)) + p₁ • ket x := by
      split_ifs with hl
      · set qa := ancWire n (p + 1) (by omega) hpn
        have hca : c ≠ qa := ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _)
        have hta : qt ≠ qa := workWire_ne_ancWire _ (by omega) hpn
        rw [map_add, map_smul, map_smul]
        congr 1
        · rw [Circuit.eval_append, Circuit.eval_append, ← map_smul]
          simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeToffoli_ket,
            hxL_t, Bool.not_false]
          set xL1 := Function.update xL qt true
          have hxL1_c : xL1 c = true := by
            dsimp only [xL1]; rw [Function.update_of_ne hct]; exact hxL_c
          have hxL1_t : xL1 qt = true := Function.update_self qt true xL
          have hxL1_qa : xL1 qa = false := by
            dsimp only [xL1]; rw [Function.update_of_ne hta.symm]
            exact hxL_anc (p + 1) (by omega) (le_refl _) hpn
          rw [hxL1_c, hxL1_t, hxL1_qa]
          simp only [Bool.and_self, Bool.false_xor]
          set xL2 := Function.update xL1 qa true
          have hxL2_ctrl : xL2 (ctrlWire n p (by omega) (by omega)) = true := by
            rw [ctrlWire_eq_ancWire_of_lt (by omega) hpn]
            exact Function.update_self qa true xL1
          have hxL2_anc : ancZeroBelow n p xL2 :=
            ancZeroBelow_update_anc_self (by omega) hpn true
              (ancZeroBelow_update_work _ _ (ancZeroBelow_mono (by omega) hxL_anc))
          have hxL2_pref : ∀ j : Fin n, j.val < p →
              xL2 (workWire n j.val j.isLt) = decide (p - ℓ ≤ j.val) := by
            intro j hj
            dsimp only [xL2, xL1]
            rw [Function.update_of_ne (workWire_ne_ancWire j.isLt (by omega) hpn),
              Function.update_of_ne (workWire_ne_of_ne _ _ (by omega))]
            exact hxL_pref j hj
          have hih := ih ℓ suf₀ (by omega) (by omega) hℓ0 hl h0_wt hxL2_ctrl hxL2_anc hxL2_pref
          rw [show p₀ = nodeAmp ψ k p ℓ suf₀ from rfl, hih, map_sum, map_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [map_smul, map_smul]
          congr 1
          simp only [eval_placeToffoli_ket, eval_placeX_ket]
          have hrc : replacePrefix xL2 p y c = true := by
            rw [replacePrefix_of_ge xL2 y (by
              unfold c ctrlWire; split_ifs <;> simp <;> omega)]
            dsimp only [xL2]; rw [Function.update_of_ne hca]; exact hxL1_c
          have hrt : replacePrefix xL2 p y qt = true := by
            rw [replacePrefix_of_ge xL2 y (by simp [qt])]
            dsimp only [xL2]; rw [Function.update_of_ne hta]; exact hxL1_t
          have hrqa : replacePrefix xL2 p y qa = true := by
            rw [replacePrefix_of_ge xL2 y (by simp [qa]; omega)]
            exact Function.update_self qa true xL1
          rw [hrc, hrt, hrqa]
          simp only [Bool.and_self, Bool.xor_self]
          rw [Function.update_of_ne hta, hrt, Bool.not_true]
          congr 1
          have hy_p : y ⟨p, by omega⟩ = false := by
            simpa [suf₀] using (mem_suffixStrings.mp hy).2 ⟨p, by omega⟩ (le_refl p)
          funext q
          by_cases hqt' : q = qt
          · subst hqt'
            rw [Function.update_self, replacePrefix_work_of_lt (by omega) x y (by omega), hy_p]
          · rw [Function.update_of_ne hqt']
            by_cases hqa' : q = qa
            · subst hqa'
              rw [Function.update_self, replacePrefix_of_ge x y (by simp [qa]; omega)]
              exact (hanc (p + 1) (by omega) (le_refl _) hpn).symm
            · rw [Function.update_of_ne hqa']
              have hqv_ne : q.val ≠ p := fun h => hqt' (Fin.ext h)
              unfold replacePrefix
              by_cases hlt : q.val < p
              · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
              · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                have hqf' : q ≠ qf := fun h => by
                  have := congrArg Fin.val h; simp [qf] at this; omega
                simp [xL2, xL1, xL, Function.update_of_ne hqa', Function.update_of_ne hqt',
                  Function.update_of_ne hqf']
        · congr 1
          rw [Circuit.eval_append, Circuit.eval_append]
          simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeToffoli_ket,
            hxt, Bool.not_true, Function.update_self, Bool.and_false, Bool.xor_false,
            Function.update_eq_self]
          have hctrl0 : Function.update x qt false
              (ctrlWire n p (by omega) (by omega)) = false := by
            rw [ctrlWire_eq_ancWire_of_lt (by omega) hpn, Function.update_of_ne hta.symm]
            exact hanc (p + 1) (by omega) (le_refl _) hpn
          have hanc' : ancZeroBelow n p (Function.update x qt false) :=
            ancZeroBelow_update_work _ _ (ancZeroBelow_mono (by omega) hanc)
          rw [eval_statePrepSub_off k ψ p ℓ suf₀ (by omega) (by omega) hctrl0 hanc',
            eval_placeToffoli_ket, Function.update_self]
          simp only [Bool.and_false, Bool.xor_false, Function.update_eq_self, eval_placeX_ket,
            Function.update_self, Bool.not_false, Function.update_idem]
          congr 1
          funext q
          by_cases hqt' : q = qt
          · subst hqt'; simp [hxt]
          · simp [hqt']
      · rw [Circuit.eval_nil]
        congr 1
        have hℓeq : ℓ = p := by omega
        have h0_wt' : p + sufWeight p suf₀ = k := by omega
        rw [suffixStrings_eq_singleton_self (by omega) h0_wt', Finset.sum_singleton]
        have hp0_eq : p₀ = ψ.ofLp (nodeString p p suf₀) := by
          unfold p₀
          rw [hℓeq, nodeAmp_leaf ψ suf₀ (by omega)]
        rw [hp0_eq]
        congr 2
        funext q
        by_cases hlt : q.val < p + 1
        · have hqn : q.val < n := by omega
          have hqeq : q = workWire n q.val hqn := Fin.ext rfl
          rw [hqeq, replacePrefix_work_of_lt (by omega) x _ hlt]
          by_cases hqp : q.val = p
          · have hqt' : workWire n q.val hqn = qt := Fin.ext (by simp [qt, hqp])
            rw [hqt', hxL_t]
            have hge : p ≤ (⟨q.val, hqn⟩ : Fin n).val := by simp [hqp]
            rw [nodeString_of_ge suf₀ hge]
            have hfin : (⟨q.val, hqn⟩ : Fin n) = ⟨p, by omega⟩ := Fin.ext hqp
            rw [hfin]
            simp [suf₀]
          · have h1 := hxL_pref ⟨q.val, hqn⟩ (by dsimp; omega)
            rw [hℓeq] at h1
            rw [h1, nodeString_of_lt suf₀ (by dsimp; omega)]
        · rw [replacePrefix_of_ge x _ (by omega)]
          have hqt' : q ≠ qt := fun h => by have := congrArg Fin.val h; simp [qt] at this; omega
          have hqf' : q ≠ qf := fun h => by have := congrArg Fin.val h; simp [qf] at this; omega
          simp [xL, Function.update_of_ne hqf', Function.update_of_ne hqt']
    rw [hstep2]
    -- Step 3: right child
    have hstep3 :
        Circuit.eval
          (if hr : 1 < ℓ then
            [placeToffoli c qt (ancWire n (p + 1) (by omega) hpn) hct
              (ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _))
              (workWire_ne_ancWire _ (by omega) hpn)] ++
            statePrepSub k ψ p (ℓ - 1) suf₁ ++
            [placeToffoli c qt (ancWire n (p + 1) (by omega) hpn) hct
              (ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _))
              (workWire_ne_ancWire _ (by omega) hpn)]
          else [])
          ((∑ y ∈ suffixStrings k p suf₀, ψ.ofLp y • ket (replacePrefix x (p + 1) y)) +
            p₁ • ket x) =
        (∑ y ∈ suffixStrings k p suf₀, ψ.ofLp y • ket (replacePrefix x (p + 1) y)) +
          ∑ y ∈ suffixStrings k p suf₁, ψ.ofLp y • ket (replacePrefix x (p + 1) y) := by
      split_ifs with hr
      · set qa := ancWire n (p + 1) (by omega) hpn
        have hca : c ≠ qa := ctrlWire_ne_ancWire hp2 hpn (by omega) (le_refl _)
        have hta : qt ≠ qa := workWire_ne_ancWire _ (by omega) hpn
        rw [map_add, map_sum, map_smul]
        congr 1
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [map_smul]
          congr 1
          have hy_p : y ⟨p, by omega⟩ = false := by
            simpa [suf₀] using (mem_suffixStrings.mp hy).2 ⟨p, by omega⟩ (le_refl p)
          have hrt : replacePrefix x (p + 1) y qt = false := by
            rw [replacePrefix_work_of_lt (by omega) x y (by omega), hy_p]
          have hrqa : replacePrefix x (p + 1) y (ctrlWire n p (by omega) (by omega)) = false := by
            rw [ctrlWire_eq_ancWire_of_lt (by omega) hpn,
              replacePrefix_of_ge x y (by simp; omega)]
            exact hanc (p + 1) (by omega) (le_refl _) hpn
          have hranc : ancZeroBelow n p (replacePrefix x (p + 1) y) := fun a ha3 hap han => by
            rw [replacePrefix_of_ge x y (by simp; omega)]
            exact hanc a ha3 (by omega) han
          rw [Circuit.eval_append, Circuit.eval_append]
          simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeToffoli_ket, hrt,
            Bool.and_false, Bool.xor_false, Function.update_eq_self]
          rw [eval_statePrepSub_off k ψ p (ℓ - 1) suf₁ (by omega) (by omega) hrqa hranc,
            eval_placeToffoli_ket, hrt]
          simp
        · rw [Circuit.eval_append, Circuit.eval_append, ← map_smul]
          simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeToffoli_ket, hc, hxt,
            Bool.and_self]
          have hxqa : x qa = false := hanc (p + 1) (by omega) (le_refl _) hpn
          rw [hxqa, Bool.false_xor]
          set xR := Function.update x qa true
          have hxR_ctrl : xR (ctrlWire n p (by omega) (by omega)) = true := by
            rw [ctrlWire_eq_ancWire_of_lt (by omega) hpn]
            exact Function.update_self qa true x
          have hxR_anc : ancZeroBelow n p xR :=
            ancZeroBelow_update_anc_self (by omega) hpn true (ancZeroBelow_mono (by omega) hanc)
          have hxR_pref : ∀ j : Fin n, j.val < p →
              xR (workWire n j.val j.isLt) = decide (p - (ℓ - 1) ≤ j.val) := by
            intro j hj
            dsimp only [xR]
            rw [Function.update_of_ne (workWire_ne_ancWire j.isLt (by omega) hpn),
              hpref j (by omega)]
            simp only [decide_eq_decide]
            omega
          have hih := ih (ℓ - 1) suf₁ (by omega) (by omega) (by omega) (by omega) h1_wt
            hxR_ctrl hxR_anc hxR_pref
          rw [show p₁ = nodeAmp ψ k p (ℓ - 1) suf₁ from rfl, hih, map_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [map_smul]
          congr 1
          rw [eval_placeToffoli_ket]
          have hrc : replacePrefix xR p y c = true := by
            rw [replacePrefix_of_ge xR y (by
              unfold c ctrlWire; split_ifs <;> simp <;> omega)]
            dsimp only [xR]; rw [Function.update_of_ne hca]; exact hc
          have hrt : replacePrefix xR p y qt = true := by
            rw [replacePrefix_of_ge xR y (by simp [qt])]
            dsimp only [xR]; rw [Function.update_of_ne hta]; exact hxt
          have hrqa : replacePrefix xR p y qa = true := by
            rw [replacePrefix_of_ge xR y (by simp [qa]; omega)]
            exact Function.update_self qa true x
          rw [hrc, hrt, hrqa]
          simp only [Bool.and_self, Bool.xor_self]
          congr 1
          have hy_p : y ⟨p, by omega⟩ = true := by
            simpa [suf₁] using (mem_suffixStrings.mp hy).2 ⟨p, by omega⟩ (le_refl p)
          rw [show false = x qa from hxqa.symm, replacePrefix_update_anc (by omega) hpn x y true,
            replacePrefix_eq_succ_of_bit (by omega) x y (by rw [hxt, hy_p])]
      · rw [Circuit.eval_nil]
        congr 1
        have hℓeq : ℓ = 1 := by omega
        have h1_wt' : sufWeight p suf₁ = k := by omega
        rw [suffixStrings_eq_singleton_zero (by omega) h1_wt', Finset.sum_singleton]
        have hp1_eq : p₁ = ψ.ofLp (nodeString p 0 suf₁) := by
          unfold p₁
          rw [hℓeq, Nat.sub_self, nodeAmp_leaf ψ suf₁ (by omega)]
        rw [hp1_eq]
        congr 2
        funext q
        by_cases hlt : q.val < p + 1
        · have hqn : q.val < n := by omega
          have hqeq : q = workWire n q.val hqn := Fin.ext rfl
          rw [hqeq, replacePrefix_work_of_lt (by omega) x _ hlt]
          by_cases hqp : q.val = p
          · have hqt' : workWire n q.val hqn = qt := Fin.ext (by simp [qt, hqp])
            rw [hqt', hxt]
            have hge : p ≤ (⟨q.val, hqn⟩ : Fin n).val := by simp [hqp]
            rw [nodeString_of_ge suf₁ hge]
            have hfin : (⟨q.val, hqn⟩ : Fin n) = ⟨p, by omega⟩ := Fin.ext hqp
            rw [hfin]
            simp [suf₁]
          · rw [hpref ⟨q.val, hqn⟩ (by dsimp; omega), nodeString_of_lt suf₁ (by dsimp; omega)]
            simp only [decide_eq_decide]
            dsimp
            omega
        · rw [replacePrefix_of_ge x _ (by omega)]
    rw [hstep3, ← Finset.sum_union (disjoint_suffixStrings_split (by omega) suf),
      ← suffixStrings_succ_eq_union (by omega) suf]

end Papers.arxiv_2508_17197
