module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2504_07497.QDEAlgorithm
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Quantum Circuits, Gate Counts, and Complexity of QDE

This module formalizes the resource analysis and circuit constructions of *Quantum Determinant
Estimation* (`arXiv:2504.07497`, Section 3 `sec:performance`, `main.tex` lines 187–218; Section 5,
line 260; Section 6.1, line 283; and Section 6.3, line 299):

1. **Orthonormalization of Register 2 (`main.tex:147,195,299`)**: for $N = 2^n$, we construct the
   concrete `Cslib.Quantum.Circuit (2 ^ n * n)` (`orthonormCircuit n`) made of single-qubit `NOT`
   gates that transforms $|0, \dots, 0\rangle$ into the binary encoding of $|0, 1, \dots, 2^n -
   1\rangle$,
   prove its exact gate count equals $n \cdot 2^{n - 1} \le N \log_2 N$, prove all its gates act on
   pairwise distinct qubits (giving parallel depth $1 = \mathcal{O}(1)$), and prove the Stirling
   asymptotic $\sum_{j=1}^N \log j = \log(N!) = \mathcal{O}(N \log(N/e)) = \mathcal{O}(N \log^2 N)$.
2. **First QFT on Register 1 (`main.tex:148,199,299`)**: we construct `qftZeroCircuit t` consisting
   of $t$ Hadamard gates acting on pairwise distinct qubits (depth $1 = \mathcal{O}(1)$) and prove
   it prepares the exact uniform superposition `qft (2 ^ t) |0⟩`.
3. **Inverse QFT on Register 1 (`main.tex:153,216`)**: we construct the explicit quantum circuits
   `qftCircuit t` and `qftInvCircuit t` using $t$ Hadamard gates, $\binom{t}{2}$ controlled phase
   gates, and $\lfloor t / 2 \rfloor$ SWAP gates, prove exact functional equivalence with
   `Cslib.Quantum.qft (2 ^ t)` and `(Cslib.Quantum.qft (2 ^ t))⁻¹` under `bitStringEquivZMod t`,
   and prove the gate count $t(t + 1)/2 + \lfloor t/2 \rfloor = \mathcal{O}(t^2)$.
4. **Controlled unitaries and total QDE complexity (`main.tex:190,212,218,260,283,299`)**: we prove
   that combining orthonormalization, first QFT, antisymmetrization of cost $\mathcal{O}(N \log^2
   N)$
   (Berry et al. 2018), inverse QFT, and final measurement gives total operation count
   $\mathcal{O}(N \log^2 N + t^2)$ alongside $tN$ controlled-$U^{2^m}$ applications (reducing to
   $\mathcal{O}(N \log^2 N)$ operations and $N$ controlled-$O$ applications for $t = 1$), compare
   with eigenvalue-by-eigenvalue QPE ($\mathcal{O}(N t^2)$ vs $\mathcal{O}(t^2)$ inverse-QFT gates),
   and establish the Section 6.3 parallel runtime $\mathcal{O}(\log N / \varepsilon + \log N \log
   \log N)$.

## Main definitions

* `Papers.arxiv_2504_07497.orthonormTargetBits`, `orthonormCircuit`: Register 2 preparation
  circuit for $N = 2^n$.
* `Papers.arxiv_2504_07497.qftZeroCircuit`: $t$-qubit Hadamard circuit for `QFT |0⟩`.
* `Papers.arxiv_2504_07497.ctrlPhaseGate`, `swapGate`, `qftCircuit`, `qftInvCircuit`: explicit
  $\mathcal{O}(t^2)$ quantum circuits for `QFT` and `QFT⁻¹`.
* `Papers.arxiv_2504_07497.qdeControlledUCount`: exact controlled-$U^{2^m}$ count $t \cdot N$.
* `Papers.arxiv_2504_07497.HasDisjointWires`: depth-1 parallelizability predicate for circuits.

## Main results

* `Papers.arxiv_2504_07497.orthonormCircuit_run`, `orthonormCircuit_length`,
  `orthonormCircuit_disjointWires`: exactness, gate count, and depth-1 parallelizability.
* `Papers.arxiv_2504_07497.sum_log_eq_log_factorial`,
  `log_factorial_isBigO_mul_log_div_exp`: Stirling asymptotic of $\log(N!)$ (`main.tex:195`).
* `Papers.arxiv_2504_07497.qftZeroCircuit_run`, `qftZeroCircuit_length`,
  `qftZeroCircuit_disjointWires`: exactness, $t$ gates, and depth-1 parallelizability.
* `Papers.arxiv_2504_07497.qftCircuit_run_ket`, `qftInvCircuit_run_ket`,
  `qftInvCircuit_length`, `qftInvCircuit_length_isBigO_sq`: verified $\mathcal{O}(t^2)$ QFT/QFT⁻¹
  circuits (`main.tex:216`).
* `Papers.arxiv_2504_07497.qdeTotalOps_bound`, `orthogonalQDE_ops_bound`,
  `eigenvalueQPE_vs_qde_comparison`, `qdeParallelDepth_bound`: Sections 3, 5, 6.1, 6.3 bounds.
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset Filter
open scoped BigOperators Real Asymptotics

/-! ### Parallelizability predicate and single-qubit helper -/

/-- A circuit has pairwise disjoint wire sets (hence executes in parallel circuit depth `1`). -/
def HasDisjointWires {m : ℕ} (C : Cslib.Quantum.Circuit m) : Prop :=
  C.Pairwise fun g₁ g₂ ↦
    ∀ (i₁ : Fin g₁.arity) (i₂ : Fin g₂.arity), g₁.wires i₁ ≠ g₂.wires i₂

/-- Embed a single wire `w : Fin m` as an injection `Fin 1 ↪ Fin m`. -/
def singleWire {m : ℕ} (w : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Embed an ordered pair of distinct wires `w₁ ≠ w₂` as `Fin 2 ↪ Fin m`. -/
def pairWires {m : ℕ} (w₁ w₂ : Fin m) (hne : w₁ ≠ w₂) : Fin 2 ↪ Fin m :=
  ⟨fun i ↦ if i = 0 then w₁ else w₂, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem pairWires_zero {m : ℕ} (w₁ w₂ : Fin m) (hne : w₁ ≠ w₂) :
    pairWires w₁ w₂ hne 0 = w₁ := rfl

private theorem pairWires_one {m : ℕ} (w₁ w₂ : Fin m) (hne : w₁ ≠ w₂) :
    pairWires w₁ w₂ hne 1 = w₂ := rfl

/-- Placed `NOT` gate on wire `w : Fin m`. -/
noncomputable def placedNot {m : ℕ} (w : Fin m) : Cslib.Quantum.PlacedGate m :=
  ⟨1, Cslib.Quantum.Gate.not, singleWire w⟩

/-- Action of `placedNot w` on a basis ket `|x⟩`: flips bit `w`. -/
theorem placedNot_eval_ket {m : ℕ} (w : Fin m) (x : Fin m → Bool) :
    (placedNot w).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x w (!x w)) := by
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, Cslib.Quantum.PlacedGate.matrix_apply,
    Cslib.Quantum.ket_apply]
  change (if ∀ j, (¬∃ i : Fin 1, w = j) → y j = x j then
      (Cslib.Quantum.Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y w) (fun _ ↦ x w) else 0) = _
  have hnot : (Cslib.Quantum.Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ y w) (fun _ ↦ x w) = if y w = !x w then 1 else 0 := by
    unfold Cslib.Quantum.Gate.not Cslib.Quantum.Gate.ofInvolutive
    rw [Cslib.Quantum.Gate.ofPerm_apply]
    have hiff : ((fun _ : Fin 1 ↦ y w) = fun _ : Fin 1 ↦ !x w) ↔ y w = !x w :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    exact if_congr hiff rfl rfl
  rw [hnot]
  by_cases hoff : ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x j
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
    have hiff : (y w = !x w) ↔ y = Function.update x w (!x w) := by
      constructor
      · intro hw
        funext j
        by_cases hjw : j = w
        · subst hjw; simp [hw]
        · rw [Function.update_of_ne hjw]
          exact hoff j (fun ⟨_, h⟩ ↦ hjw h.symm)
      · intro hy
        simpa using congrFun hy w
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hoff h).elim)]
    have hne : y ≠ Function.update x w (!x w) := by
      intro hy
      apply hoff
      intro j hj
      have hjw : j ≠ w := fun h ↦ hj ⟨0, h.symm⟩
      simpa [Function.update_of_ne hjw] using congrFun hy j
    simp [hne]

/-- Placed Hadamard gate on wire `w : Fin m`. -/
noncomputable def placedHadamard {m : ℕ} (w : Fin m) : Cslib.Quantum.PlacedGate m :=
  ⟨1, Cslib.Quantum.Gate.hadamard, singleWire w⟩

/-- Entrywise action of `placedHadamard w` on any `m`-qubit state `ψ`. -/
theorem placedHadamard_eval_apply {m : ℕ} (w : Fin m) (ψ : Cslib.Quantum.Qubits m)
    (y : Fin m → Bool) :
    ((placedHadamard w).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y w false) +
          (if y w then -1 else 1) * ψ.ofLp (Function.update y w true)) := by
  rw [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct]
  let x₀ : Fin m → Bool := Function.update y w false
  let x₁ : Fin m → Bool := Function.update y w true
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have := congrFun h w
    simp [x₀, x₁] at this
  have hsupp : ∀ x : Fin m → Bool, x ∉ ({x₀, x₁} : Finset (Fin m → Bool)) →
      ((placedHadamard w).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x * ψ.ofLp x = 0 := by
    intro x hx
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hnot : ¬ ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x j := by
      intro hall
      apply hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      cases hxw : x w
      · left
        funext j
        by_cases hjw : j = w
        · subst hjw; simp [x₀, hxw]
        · simp [x₀, Function.update_of_ne hjw, (hall j fun ⟨_, h⟩ ↦ hjw h.symm).symm]
      · right
        funext j
        by_cases hjw : j = w
        · subst hjw; simp [x₁, hxw]
        · simp [x₁, Function.update_of_ne hjw, (hall j fun ⟨_, h⟩ ↦ hjw h.symm).symm]
    change (if ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x j then _ else 0) * ψ.ofLp x = 0
    simp only [hnot, ↓reduceIte, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ {x₀, x₁}) (fun x _ hx ↦ hsupp x hx),
    Finset.sum_pair hne, Cslib.Quantum.PlacedGate.matrix_apply,
    Cslib.Quantum.PlacedGate.matrix_apply]
  have hoff0 : ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x₀ j := fun j hj ↦ by
    have hjw : j ≠ w := fun h ↦ hj ⟨0, h.symm⟩
    simp [x₀, Function.update_of_ne hjw]
  have hoff1 : ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x₁ j := fun j hj ↦ by
    have hjw : j ≠ w := fun h ↦ hj ⟨0, h.symm⟩
    simp [x₁, Function.update_of_ne hjw]
  change (if ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x₀ j then
      (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y w) (fun _ ↦ x₀ w) else 0) * ψ.ofLp x₀ +
      (if ∀ j, (¬∃ _ : Fin 1, w = j) → y j = x₁ j then
        (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ y w) (fun _ ↦ x₁ w) else 0) * ψ.ofLp x₁ = _
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff0).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hoff1).elim)]
  simp only [Cslib.Quantum.Gate.hadamard_apply, x₀, x₁,
    Function.update_self, Bool.and_false, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
  cases y w <;> simp <;> ring

/-! ### Section 3.1: Orthonormalization circuit for Register 2 (`main.tex:147,195,299`) -/

/-- Target computational basis bit string on `2^n * n` qubits encoding the `N = 2^n` orthogonal
basis states `|0, 1, ..., 2^n - 1⟩` (block `j` stores the `n`-bit binary representation of `j`). -/
def orthonormTargetBits (n : ℕ) : Fin (2 ^ n * n) → Bool :=
  fun w ↦ (w.val / n).testBit (w.val % n)

/-- Concrete quantum circuit (`Cslib.Quantum.Circuit (2 ^ n * n)`) preparing
`|0, 1, ..., 2^n - 1⟩` from `|0, ..., 0⟩` using single-qubit `NOT` gates on the `1`-bits of
`orthonormTargetBits n` (`main.tex:147,195`). -/
noncomputable def orthonormCircuit (n : ℕ) : Cslib.Quantum.Circuit (2 ^ n * n) :=
  ((List.finRange (2 ^ n * n)).filter (fun w ↦ orthonormTargetBits n w)).map placedNot

/-- Running a list of `placedNot` gates on distinct wires flips exactly the bits in that list. -/
private theorem eval_map_placedNot_ket {m : ℕ} (l : List (Fin m)) (hnd : l.Nodup)
    (x : Fin m → Bool) :
    Cslib.Quantum.Circuit.eval (l.map placedNot) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (fun w ↦ if w ∈ l then !x w else x w) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Cslib.Quantum.Circuit.eval_cons, placedNot_eval_ket, ih hnd.2]
    congr 1
    funext w
    by_cases hwa : w = a
    · subst hwa
      simp [hnd.1]
    · simp [hwa]

/-- **Section 3 (`main.tex:147,195`)**: `orthonormCircuit n` transforms `|0, ..., 0⟩` into the
exact binary encoding of `|0, 1, ..., 2^n - 1⟩`. -/
theorem orthonormCircuit_run (n : ℕ) :
    Cslib.Quantum.Circuit.run (orthonormCircuit n) (fun _ ↦ false) =
      Cslib.Quantum.ket (orthonormTargetBits n) := by
  rw [Cslib.Quantum.Circuit.run, orthonormCircuit, eval_map_placedNot_ket]
  · congr 1
    funext w
    simp [List.mem_filter, List.mem_finRange]
  · exact (List.nodup_finRange _).filter _

/-- **Section 6.3 (`main.tex:299`)**: all gates in `orthonormCircuit n` act on pairwise distinct
wires, so Register-2 orthonormalization executes in parallel circuit depth `1` (`O(1)`). -/
theorem orthonormCircuit_disjointWires (n : ℕ) : HasDisjointWires (orthonormCircuit n) := by
  rw [HasDisjointWires, orthonormCircuit, List.pairwise_map]
  refine ((List.nodup_finRange (2 ^ n * n)).filter _).imp ?_
  intro w₁ w₂ hne _ _
  exact hne

/-- **Section 3 (`main.tex:195`)**: exact gate count of `orthonormCircuit n` is `n * 2 ^ (n - 1)`
for `n ≥ 1` (and `0` for `n = 0`), in particular at most `2^n * n = N * log₂ N`. -/
theorem orthonormCircuit_length (n : ℕ) :
    (orthonormCircuit n).length = if n = 0 then 0 else n * 2 ^ (n - 1) := by
  by_cases hn : n = 0
  · subst hn
    simp [orthonormCircuit]
  · simp only [hn, ↓reduceIte, orthonormCircuit, List.length_map]
    have hcard : ((List.finRange (2 ^ n * n)).filter (fun w ↦ orthonormTargetBits n w)).length =
        (Finset.univ.filter (fun w : Fin (2 ^ n * n) ↦ orthonormTargetBits n w = true)).card := by
      have h1 : ∀ (l : List (Fin (2 ^ n * n))), l.Nodup →
          (l.filter (fun w ↦ orthonormTargetBits n w)).length =
            (l.toFinset.filter (fun w ↦ orthonormTargetBits n w = true)).card := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
          have ha_not : a ∉ l.toFinset.filter (fun w ↦ orthonormTargetBits n w = true) := by
            simp [hnd.1]
          cases ha : orthonormTargetBits n a
          · simp [ih hnd.2]
          · simp [Finset.card_insert_of_notMem ha_not, ih hnd.2]
      rw [h1 _ (List.nodup_finRange _)]
      congr 2
      ext w
      simp
    rw [hcard]
    -- Reindex `Fin (2^n * n) ≃ Fin (2^n) × Fin n` via `(w / n, w % n)`.
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let e : Fin (2 ^ n * n) ≃ Fin (2 ^ n) × Fin n :=
      { toFun := fun w ↦ (⟨w.val / n, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using w.isLt)⟩,
          ⟨w.val % n, Nat.mod_lt _ hn_pos⟩)
        invFun := fun p ↦ ⟨p.1.val * n + p.2.val, by
          have h1 : p.1.val + 1 ≤ 2 ^ n := p.1.isLt
          have h2 : p.2.val < n := p.2.isLt
          nlinarith⟩
        left_inv := fun w ↦ by
          ext
          simpa [mul_comm] using Nat.div_add_mod w.val n
        right_inv := fun ⟨j, b⟩ ↦ by
          ext
          · simp only
            rw [mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt b.isLt, add_zero]
          · simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt] }
    have hbij : (Finset.univ.filter
          (fun w : Fin (2 ^ n * n) ↦ orthonormTargetBits n w = true)).card =
        (Finset.univ.filter
          (fun p : Fin (2 ^ n) × Fin n ↦ p.1.val.testBit p.2.val = true)).card := by
      refine Finset.card_bij (fun w _ ↦ e w) ?_ ?_ ?_
      · intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hw).2
      · intro w₁ _ w₂ _ h
        exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        have hmem := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hdiv : (e.symm p).val / n = p.1.val :=
          congrArg (fun q ↦ q.1.val) (e.apply_symm_apply p)
        have hmod : (e.symm p).val % n = p.2.val :=
          congrArg (fun q ↦ q.2.val) (e.apply_symm_apply p)
        change ((e.symm p).val / n).testBit ((e.symm p).val % n) = true
        rwa [hdiv, hmod]
    rw [hbij]
    -- For each bit position `b : Fin n`, exactly `2^(n-1)` values of `j < 2^n` have bit `b` set.
    have hsum : (Finset.univ.filter
          (fun p : Fin (2 ^ n) × Fin n ↦ p.1.val.testBit p.2.val = true)).card =
        ∑ b : Fin n, (Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.val.testBit b.val =
          true)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hhalf : ∀ b : Fin n,
        (Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.val.testBit b.val = true)).card =
          2 ^ (n - 1) := by
      intro b
      -- Involution `j ↦ j ^^^ 2^b` swaps bit `b` between `false` and `true`.
      let flip : Fin (2 ^ n) → Fin (2 ^ n) := fun j ↦
        ⟨j.val ^^^ 2 ^ b.val, Nat.xor_lt_two_pow j.isLt (Nat.pow_lt_pow_right (by norm_num) b.isLt)⟩
      have hflip_inv : Function.Involutive flip := fun j ↦ by
        ext
        simp [flip, Nat.xor_assoc]
      have hflip_bit : ∀ j : Fin (2 ^ n),
          (flip j).val.testBit b.val = !(j.val.testBit b.val) := fun j ↦ by
        simp [flip, Nat.testBit_xor, Nat.testBit_two_pow_self]
      set T := Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.val.testBit b.val = true)
      set F := Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.val.testBit b.val = false)
      have hTF : T.card = F.card := by
        refine Finset.card_bij (fun j _ ↦ flip j) ?_ ?_ ?_
        · intro j hj
          simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hflip_bit, hj]
          rfl
        · intro j₁ _ j₂ _ h
          exact hflip_inv.injective h
        · intro j hj
          refine ⟨flip j, ?_, hflip_inv j⟩
          simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hflip_bit, hj]
          rfl
      have htot : T.card + F.card = 2 ^ n := by
        have hunion : T ∪ F = Finset.univ := by
          ext j
          simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases j.val.testBit b.val <;> simp
        have hdisj : Disjoint T F := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [T, F, Finset.mem_filter] at h1 h2
          rw [h1.2] at h2
          exact Bool.noConfusion h2.2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]
      omega
    simp only [hhalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Section 3 (`main.tex:195`)**: `∑_{j = 1}^N log(j) = log(N!)`. -/
theorem sum_log_eq_log_factorial (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ) = Real.log (Nat.factorial N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

/-- **Section 3, Stirling's approximation (`main.tex:195`)**:
`log(N!) = O(N log(N / e))` as `N → ∞`. -/
theorem log_factorial_isBigO_mul_log_div_exp :
    (fun N : ℕ ↦ Real.log (Nat.factorial N : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) * Real.log ((N : ℝ) / Real.exp 1) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨8, fun N hN ↦ ?_⟩⟩
  have hN_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he_lt : Real.exp 1 < 2.8 := by
    have := Real.exp_one_lt_d9
    linarith
  have hdiv_gt : (2 : ℝ) < (N : ℝ) / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hlog_div_pos : 0 < Real.log ((N : ℝ) / Real.exp 1) :=
    Real.log_pos (by linarith)
  have hlog_fact_nonneg : 0 ≤ Real.log (Nat.factorial N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos N)
  -- Use `log(N!) ≤ N * log(N)` and `log(N) = log(N/e) + 1 ≤ 2 * log(N/e)` for `N ≥ 8` (`N/e > e`).
  have hfact_le : (Nat.factorial N : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast Nat.factorial_le_pow N
  have hlog_le : Real.log (Nat.factorial N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    calc Real.log (Nat.factorial N : ℝ)
        ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log (by positivity) hfact_le
      _ = (N : ℝ) * Real.log (N : ℝ) := Real.log_pow _ _
  have hlog_split : Real.log (N : ℝ) = Real.log ((N : ℝ) / Real.exp 1) + 1 := by
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hone_le_log : 1 ≤ Real.log ((N : ℝ) / Real.exp 1) := by
    nth_rewrite 1 [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by
      rw [le_div_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.exp_pos 1])
  rw [Real.norm_of_nonneg hlog_fact_nonneg, Real.norm_of_nonneg (by positivity)]
  nlinarith

/-! ### Section 3.2: First QFT on `|0⟩` via `H^{⊗ t}` (`main.tex:148,199,299`) -/

/-- Concrete `t`-qubit circuit applying `H` to each of the `t` qubits (`main.tex:199`). -/
noncomputable def qftZeroCircuit (t : ℕ) : Cslib.Quantum.Circuit t :=
  (List.finRange t).map placedHadamard

/-- Exact gate count of `qftZeroCircuit t` is `t` (`main.tex:199`). -/
theorem qftZeroCircuit_length (t : ℕ) : (qftZeroCircuit t).length = t := by
  simp [qftZeroCircuit]

/-- **Section 6.3 (`main.tex:299`)**: all `t` Hadamard gates of `qftZeroCircuit t` act on
pairwise distinct qubits (parallel depth `1 = O(1)`). -/
theorem qftZeroCircuit_disjointWires (t : ℕ) : HasDisjointWires (qftZeroCircuit t) := by
  rw [HasDisjointWires, qftZeroCircuit, List.pairwise_map]
  refine (List.nodup_finRange t).imp ?_
  intro w₁ w₂ hne _ _
  exact hne

/-- Running `qftZeroCircuit t` on `|0, ..., 0⟩` prepares the exact uniform superposition
`(1 / √(2^t)) ∑_x |x⟩`, matching `Cslib.Quantum.qft (2 ^ t) |0⟩` (`main.tex:148,199`). -/
theorem qftZeroCircuit_run (t : ℕ) (x : Fin t → Bool) :
    (Cslib.Quantum.Circuit.run (qftZeroCircuit t) (fun _ ↦ false)).ofLp x =
      (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0)).ofLp
        (bitStringEquivZMod t x) := by
  rw [qft_ket_zero_apply, Cslib.Quantum.Circuit.run, qftZeroCircuit]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ t) (y : Fin t → Bool),
      (Cslib.Quantum.Circuit.eval (((List.finRange t).take k).map placedHadamard)
        (Cslib.Quantum.ket (fun _ ↦ false))).ofLp y =
        if ∀ i : Fin t, k ≤ (i : ℕ) →
          y i = false then (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ y
      simp only [List.take_zero, List.map_nil, Cslib.Quantum.Circuit.eval_nil,
        Cslib.Quantum.ket_apply, Nat.zero_le, forall_true_left, pow_zero, Real.sqrt_one, inv_one,
        Complex.ofReal_one]
      have hiff : (y = fun _ ↦ false) ↔ ∀ i : Fin t, y i = false := funext_iff
      exact if_congr hiff rfl rfl
    | succ k ih =>
      intro hk y
      let w : Fin t := ⟨k, hk⟩
      have htake : (List.finRange t).take (k + 1) = (List.finRange t).take k ++ [w] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [w]
      rw [htake, List.map_append, List.map_singleton, Cslib.Quantum.Circuit.eval_append,
        Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil,
        placedHadamard_eval_apply]
      rw [ih (Nat.le_of_lt hk), ih (Nat.le_of_lt hk)]
      have hsqrt_step : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num), pow_succ']
      by_cases htail : ∀ i : Fin t, k + 1 ≤ (i : ℕ) → y i = false
      · have h0 : ∀ i : Fin t, k ≤ (i : ℕ) → Function.update y w false i = false := by
          intro i hi
          by_cases hiw : i = w
          · subst hiw; simp
          · have hi' : k + 1 ≤ (i : ℕ) := by
              have : (i : ℕ) ≠ k := fun h ↦ hiw (Fin.ext h)
              omega
            simp [Function.update_of_ne hiw, htail i hi']
        have h1 : ¬ ∀ i : Fin t, k ≤ (i : ℕ) → Function.update y w true i = false := by
          intro hall
          have hw := hall w (le_refl k)
          simp at hw
        rw [ite_eq_left_iff.mpr (fun h ↦ (h htail).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
        simp only [mul_zero, add_zero, hsqrt_step]
      · have h0 : ¬ ∀ i : Fin t, k ≤ (i : ℕ) → Function.update y w false i = false := by
          intro hall
          apply htail
          intro i hi
          have hiw : i ≠ w := fun h ↦ by
            have : (i : ℕ) = k := congrArg Fin.val h
            omega
          simpa [Function.update_of_ne hiw] using hall i (by omega)
        have h1 : ¬ ∀ i : Fin t, k ≤ (i : ℕ) → Function.update y w true i = false := by
          intro hall
          have hw := hall w (le_refl k)
          simp at hw
        rw [ite_eq_right_iff.mpr (fun h ↦ (htail h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
        simp only [mul_zero, add_zero]
  have hfull := hprefix t (le_refl t) x
  have htake : (List.finRange t).take t = List.finRange t := List.take_of_length_le (by simp)
  rw [htake] at hfull
  rw [hfull]
  have hvac : ∀ i : Fin t, t ≤ (i : ℕ) → x i = false := fun i hi ↦ (Nat.not_lt_of_ge hi i.isLt).elim
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hvac).elim)]

/-! ### Section 3.5: Explicit `O(t²)` circuits for `QFT` and `QFT⁻¹` (`main.tex:153,216`) -/

/-- Two-qubit controlled phase gate `diag(1, 1, 1, exp(i θ))`. -/
noncomputable def ctrlPhaseGate (θ : ℝ) : Cslib.Quantum.Gate 2 :=
  ⟨Matrix.diagonal fun b : Fin 2 → Bool ↦
      if b 0 && b 1 then Complex.exp (Complex.I * θ) else 1, by
    rw [Matrix.diagonal_mem_unitary]
    rw [Unitary.mem_iff]
    constructor <;> funext b <;> cases h0 : b 0 <;> cases h1 : b 1 <;>
      simp [Pi.mul_apply, Pi.star_apply, h0, h1, ← Complex.exp_conj, ← Complex.exp_add]⟩

/-- Two-qubit SWAP gate exchanging the two qubits. -/
noncomputable def swapGate : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.ofInvolutive (fun b i ↦ b (if i = 0 then 1 else 0)) fun b ↦ by
    funext i
    fin_cases i <;> rfl

/-- Placed controlled-phase gate on distinct wires `w₁ ≠ w₂`. -/
noncomputable def placedCtrlPhase {t : ℕ} (w₁ w₂ : Fin t) (hne : w₁ ≠ w₂) (θ : ℝ) :
    Cslib.Quantum.PlacedGate t :=
  ⟨2, ctrlPhaseGate θ, pairWires w₁ w₂ hne⟩

/-- Placed SWAP gate on distinct wires `w₁ ≠ w₂`. -/
noncomputable def placedSwap {t : ℕ} (w₁ w₂ : Fin t) (hne : w₁ ≠ w₂) :
    Cslib.Quantum.PlacedGate t :=
  ⟨2, swapGate, pairWires w₁ w₂ hne⟩

/-- Action of `placedCtrlPhase` on any state `ψ`: multiplies `|y⟩` by `exp(i θ)` iff both
`y w₁` and `y w₂` are `true`. -/
theorem placedCtrlPhase_eval_apply {t : ℕ} (w₁ w₂ : Fin t) (hne : w₁ ≠ w₂) (θ : ℝ)
    (ψ : Cslib.Quantum.Qubits t) (y : Fin t → Bool) :
    ((placedCtrlPhase w₁ w₂ hne θ).eval ψ).ofLp y =
      (if y w₁ && y w₂ then Complex.exp (Complex.I * θ) else 1) * ψ.ofLp y := by
  rw [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hoff : ∀ j, (¬∃ i : Fin 2, pairWires w₁ w₂ hne i = j) → y j = y j := fun _ _ ↦ rfl
    change (if ∀ j, (¬∃ i : Fin 2, pairWires w₁ w₂ hne i = j) → y j = y j then
      (ctrlPhaseGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ pairWires w₁ w₂ hne) (y ∘ pairWires w₁ w₂ hne)
      else 0) * ψ.ofLp y = _
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
    simp only [ctrlPhaseGate, Matrix.diagonal_apply_eq, Function.comp_apply,
      pairWires_zero, pairWires_one]
    rfl
  · intro x _ hxy
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    change (if ∀ j, (¬∃ i : Fin 2, pairWires w₁ w₂ hne i = j) → y j = x j then
      (ctrlPhaseGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ pairWires w₁ w₂ hne) (x ∘ pairWires w₁ w₂ hne)
      else 0) * ψ.ofLp x = 0
    split_ifs with hoff
    · have hne_sub : y ∘ pairWires w₁ w₂ hne ≠ x ∘ pairWires w₁ w₂ hne := by
        intro heq
        apply hxy
        funext j
        by_cases hj : ∃ i : Fin 2, pairWires w₁ w₂ hne i = j
        · obtain ⟨i, rfl⟩ := hj
          exact (congrFun heq i).symm
        · exact (hoff j hj).symm
      simp [ctrlPhaseGate, Matrix.diagonal_apply_ne _ hne_sub]
    · simp
  · intro hnot
    exact (hnot (Finset.mem_univ y)).elim

/-- Action of `placedSwap` on any state `ψ`: swaps the values at wires `w₁` and `w₂`. -/
theorem placedSwap_eval_apply {t : ℕ} (w₁ w₂ : Fin t) (hne : w₁ ≠ w₂)
    (ψ : Cslib.Quantum.Qubits t) (y : Fin t → Bool) :
    ((placedSwap w₁ w₂ hne).eval ψ).ofLp y = ψ.ofLp (y ∘ Equiv.swap w₁ w₂) := by
  let f : (Fin t → Bool) → Fin t → Bool := fun z ↦ z ∘ Equiv.swap w₁ w₂
  have hf : Function.Involutive f := fun z ↦ by
    funext j
    simp [f]
  refine Cslib.Quantum.PlacedGate.eval_apply_of_involutive (placedSwap w₁ w₂ hne) hf ?_ ψ y
  intro x
  ext z
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, Cslib.Quantum.PlacedGate.matrix_apply,
    Cslib.Quantum.ket_apply]
  change (if ∀ j, (¬∃ i : Fin 2, pairWires w₁ w₂ hne i = j) → z j = x j then
      (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (z ∘ pairWires w₁ w₂ hne) (x ∘ pairWires w₁ w₂ hne) else 0) = _
  have hsw : (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (z ∘ pairWires w₁ w₂ hne) (x ∘ pairWires w₁ w₂ hne) =
      if z w₁ = x w₂ ∧ z w₂ = x w₁ then 1 else 0 := by
    unfold swapGate Cslib.Quantum.Gate.ofInvolutive
    rw [Cslib.Quantum.Gate.ofPerm_apply]
    have hiff : (z ∘ pairWires w₁ w₂ hne = fun i : Fin 2 ↦ (x ∘ pairWires w₁ w₂ hne)
        (if i = 0 then 1 else 0)) ↔ z w₁ = x w₂ ∧ z w₂ = x w₁ := by
      simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, pairWires_zero,
        pairWires_one]
      simp [pairWires_zero, pairWires_one]
    exact if_congr hiff rfl rfl
  rw [hsw]
  by_cases hoff : ∀ j, (¬∃ i : Fin 2, pairWires w₁ w₂ hne i = j) → z j = x j
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
    have hiff : (z w₁ = x w₂ ∧ z w₂ = x w₁) ↔ z = f x := by
      constructor
      · intro ⟨h1, h2⟩
        funext j
        simp only [f, Function.comp_apply]
        by_cases hj1 : j = w₁
        · subst hj1; simpa [Equiv.swap_apply_left] using h1
        · by_cases hj2 : j = w₂
          · subst hj2; simpa [Equiv.swap_apply_right] using h2
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
            refine hoff j ?_
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hj1 (by dsimp only at hi; exact hi.symm)
            · exact hj2 (by dsimp only at hi; exact hi.symm)
      · intro hz
        constructor
        · simpa [f, Equiv.swap_apply_left] using congrFun hz w₁
        · simpa [f, Equiv.swap_apply_right] using congrFun hz w₂
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hoff h).elim)]
    have hne_z : z ≠ f x := by
      intro hz
      apply hoff
      intro j hj
      have hj1 : j ≠ w₁ := fun h ↦ hj ⟨0, by rw [pairWires_zero]; exact h.symm⟩
      have hj2 : j ≠ w₂ := fun h ↦ hj ⟨1, by rw [pairWires_one]; exact h.symm⟩
      simpa [f, Equiv.swap_apply_of_ne_of_ne hj1 hj2] using congrFun hz j
    simp [hne_z]

/-- Layer `r` of the `t`-qubit QFT circuit: Hadamard on wire `r` followed by controlled phase
rotations `exp(2π i / 2^{r - s + 1})` between wire `s < r` and wire `r`. -/
noncomputable def qftLayer (t : ℕ) (r : Fin t) : Cslib.Quantum.Circuit t :=
  placedHadamard r ::
    ((List.finRange r.val).map fun s ↦
      let sFin : Fin t := ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩
      have hne : sFin ≠ r := fun h ↦ Nat.ne_of_lt s.isLt (congrArg Fin.val h)
      placedCtrlPhase sFin r hne (2 * π / (2 ^ (r.val - s.val + 1) : ℝ)))

/-- Bit-reversal SWAP layer reversing qubit order `m ↔ t - 1 - m` for `m < t / 2`. -/
noncomputable def bitRevCircuit (t : ℕ) : Cslib.Quantum.Circuit t :=
  (List.finRange (t / 2)).map fun m ↦
    let a : Fin t := ⟨m.val, by omega⟩
    let b : Fin t := ⟨t - 1 - m.val, by omega⟩
    have hne : a ≠ b := fun h ↦ by
      have : m.val = t - 1 - m.val := congrArg Fin.val h
      omega
    placedSwap a b hne

/-- The standard `O(t²)` quantum circuit for `QFT` on `t` qubits (`main.tex:148,153,216`):
layers `r = t - 1, ..., 0` followed by bit-reversal SWAPs. -/
noncomputable def qftCircuit (t : ℕ) : Cslib.Quantum.Circuit t :=
  ((List.finRange t).reverse.flatMap (qftLayer t)) ++ bitRevCircuit t

/-- Adjoint of a placed gate: replaces `g.gate` by `g.gate⁻¹`. -/
noncomputable def placedGateAdjoint {t : ℕ} (g : Cslib.Quantum.PlacedGate t) :
    Cslib.Quantum.PlacedGate t :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- Adjoint (reverse-inverse) of a quantum circuit. -/
noncomputable def circuitAdjoint {t : ℕ} (C : Cslib.Quantum.Circuit t) : Cslib.Quantum.Circuit t :=
  C.reverse.map placedGateAdjoint

/-- `circuitAdjoint C` implements the inverse unitary of `C`. -/
theorem circuitAdjoint_matrix {t : ℕ} (C : Cslib.Quantum.Circuit t) :
    Cslib.Quantum.Circuit.matrix (circuitAdjoint C) = (Cslib.Quantum.Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [circuitAdjoint]
  | cons g C ih =>
    rw [circuitAdjoint, List.reverse_cons, List.map_append, List.map_singleton,
      Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul, Cslib.Quantum.Circuit.matrix_cons,
      _root_.mul_inv_rev]
    have hmat : (placedGateAdjoint g).matrix = g.matrix⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [placedGateAdjoint, Cslib.Quantum.PlacedGate.matrix, Cslib.Quantum.PlacedGate.matrix,
        ← map_mul, inv_mul_cancel, map_one]
    rw [hmat, ← circuitAdjoint, ih]

/-- The standard `O(t²)` quantum circuit for `QFT⁻¹` on `t` qubits (`main.tex:153,216`). -/
noncomputable def qftInvCircuit (t : ℕ) : Cslib.Quantum.Circuit t :=
  circuitAdjoint (qftCircuit t)

/-- Exact gate count of `qftCircuit t` is `t * (t + 1) / 2 + t / 2` (`main.tex:216`). -/
theorem qftCircuit_length (t : ℕ) :
    (qftCircuit t).length = t * (t + 1) / 2 + t / 2 := by
  rw [qftCircuit, List.length_append, bitRevCircuit, List.length_map, List.length_finRange,
    List.length_flatMap]
  congr 1
  have hrev : (((List.finRange t).reverse.map fun r ↦ (qftLayer t r).length).sum) =
      ((List.finRange t).map fun r ↦ r.val + 1).sum := by
    rw [List.map_reverse, List.sum_reverse]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp [qftLayer]
  rw [hrev]
  have hsum : ((List.finRange t).map fun r : Fin t ↦ r.val + 1).sum =
      ∑ r ∈ Finset.range t, (r + 1) := by
    rw [← Fin.sum_univ_def]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ r + 1) t
  rw [hsum]
  have htri : ∀ k : ℕ, ∑ r ∈ Finset.range k, (r + 1) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : k * (k + 1) / 2 + (k + 1) = (k * (k + 1) + 2 * (k + 1)) / 2 := by
        have heven : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 1), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
        omega
      rw [h1]
      congr 1
      ring
  exact htri t

/-- Exact gate count of `qftInvCircuit t` is `t * (t + 1) / 2 + t / 2` (`main.tex:216`). -/
theorem qftInvCircuit_length (t : ℕ) :
    (qftInvCircuit t).length = t * (t + 1) / 2 + t / 2 := by
  rw [qftInvCircuit, circuitAdjoint, List.length_map, List.length_reverse, qftCircuit_length]

/-- **Section 3 (`main.tex:216`)**: the gate count of `qftInvCircuit t` is `O(t²)`. -/
theorem qftInvCircuit_length_isBigO_sq :
    (fun t : ℕ ↦ ((qftInvCircuit t).length : ℝ)) =O[atTop] fun t : ℕ ↦ (t : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  rw [qftInvCircuit_length, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hnat : t * (t + 1) / 2 + t / 2 ≤ 2 * t ^ 2 := by
    have h1 : t * (t + 1) / 2 ≤ t ^ 2 := by
      have : t * (t + 1) ≤ 2 * t ^ 2 := by nlinarith
      omega
    have h2 : t / 2 ≤ t ^ 2 := by
      have : t / 2 ≤ t := Nat.div_le_self t 2
      nlinarith
    omega
  exact_mod_cast hnat

/-- Evaluating `bitRevCircuit t` reverses the bit order `y ↦ (fun m ↦ y ⟨t - 1 - m, _⟩)`. -/
private theorem bitRevCircuit_eval_apply (t : ℕ) (ψ : Cslib.Quantum.Qubits t) (y : Fin t → Bool) :
    (Cslib.Quantum.Circuit.eval (bitRevCircuit t) ψ).ofLp y =
      ψ.ofLp (fun m ↦ y ⟨t - 1 - m.val, by omega⟩) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ t / 2) (y : Fin t → Bool),
      (Cslib.Quantum.Circuit.eval ((bitRevCircuit t).take k) ψ).ofLp y =
        ψ.ofLp (fun m ↦ if m.val < k ∨
          t - k ≤ m.val then y ⟨t - 1 - m.val, by omega⟩ else y m) := by
    intro k
    induction k with
    | zero =>
      intro _ y
      simp only [List.take_zero, Cslib.Quantum.Circuit.eval_nil]
      refine congrArg ψ.ofLp (funext fun m ↦ ?_)
      have h1 : ¬ m.val < 0 := Nat.not_lt_zero _
      have h2 : ¬ t - 0 ≤ m.val := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h.elim h1 h2).elim)]
    | succ k ih =>
      intro hk y
      let a : Fin t := ⟨k, by omega⟩
      let b : Fin t := ⟨t - 1 - k, by omega⟩
      have hne : a ≠ b := fun h ↦ by
        have : k = t - 1 - k := congrArg Fin.val h
        omega
      have hlen : k < (bitRevCircuit t).length := by
        simp [bitRevCircuit]; omega
      have htake : (bitRevCircuit t).take (k + 1) =
          (bitRevCircuit t).take k ++ [placedSwap a b hne] := by
        rw [List.take_succ_eq_append_getElem hlen]
        simp [bitRevCircuit, a, b]
      rw [htake, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_cons,
        Cslib.Quantum.Circuit.eval_nil, placedSwap_eval_apply, ih (Nat.le_of_lt hk)]
      refine congrArg ψ.ofLp (funext fun m ↦ ?_)
      by_cases hmk : m.val = k
      · have hma : m = a := Fin.ext hmk
        subst hma
        have hcond : (a.val < k + 1 ∨ t - (k + 1) ≤ a.val) := Or.inl (by simp [a])
        have hnot : ¬ (a.val < k ∨ t - k ≤ a.val) := by simp [a]; omega
        simp only [hnot, hcond, ↓reduceIte, Function.comp_apply, Equiv.swap_apply_left, a, b]
      · by_cases hmb : m.val = t - 1 - k
        · have hmbeq : m = b := Fin.ext hmb
          subst hmbeq
          have hcond : (b.val < k + 1 ∨ t - (k + 1) ≤ b.val) := Or.inr (by simp [b]; omega)
          have hnot : ¬ (b.val < k ∨ t - k ≤ b.val) := by simp [b]; omega
          simp only [hnot, hcond, ↓reduceIte, Function.comp_apply, Equiv.swap_apply_right, a, b]
          congr 1
          ext
          dsimp only
          omega
        · have hne1 : m ≠ a := fun h ↦ hmk (congrArg Fin.val h)
          have hne2 : m ≠ b := fun h ↦ hmb (congrArg Fin.val h)
          have hiff : (m.val < k ∨ t - k ≤ m.val) ↔ (m.val < k + 1 ∨ t - (k + 1) ≤ m.val) := by
            omega
          by_cases hlt : m.val < k ∨ t - k ≤ m.val
          · have hlt' : m.val < k + 1 ∨ t - (k + 1) ≤ m.val := hiff.mp hlt
            have hne1' : (⟨t - 1 - m.val, by omega⟩ : Fin t) ≠ a := fun h ↦
              hmb (by have := congrArg Fin.val h; simp [a] at this; omega)
            have hne2' : (⟨t - 1 - m.val, by omega⟩ : Fin t) ≠ b := fun h ↦
              hmk (by have := congrArg Fin.val h; simp [b] at this; omega)
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hlt').elim)]
            simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
          · have hlt' : ¬ (m.val < k + 1 ∨ t - (k + 1) ≤ m.val) := mt hiff.mpr hlt
            rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hlt' h).elim)]
            simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hfull := hprefix (t / 2) (le_refl _) y
  have htake : (bitRevCircuit t).take (t / 2) = bitRevCircuit t :=
    List.take_of_length_le (by simp [bitRevCircuit])
  rw [htake] at hfull
  rw [hfull]
  refine congrArg ψ.ofLp (funext fun m ↦ ?_)
  by_cases hcond : m.val < t / 2 ∨ t - t / 2 ≤ m.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    have hmid : t - 1 - m.val = m.val := by omega
    congr 1
    exact Fin.ext hmid.symm

/-- Evaluating `qftLayer t r` on `ψ` multiplies `(placedHadamard r).eval ψ` at `y` by the phase
`exp(2π i · (∑_{s < r} y_s 2^s / 2^{r + 1}) · y_r)`. -/
private theorem qftLayer_eval_apply (t : ℕ) (r : Fin t) (ψ : Cslib.Quantum.Qubits t)
    (y : Fin t → Bool) :
    (Cslib.Quantum.Circuit.eval (qftLayer t r) ψ).ofLp y =
      Complex.exp (2 * π * Complex.I *
        ((∑ s : Fin r.val, if y ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩ then
          (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) * (if y r then 1 else 0)) *
        ((placedHadamard r).eval ψ).ofLp y := by
  rw [qftLayer, Cslib.Quantum.Circuit.eval_cons]
  have hlist : ∀ (l : List (Fin r.val)) (φ : Cslib.Quantum.Qubits t) (y' : Fin t → Bool),
      (Cslib.Quantum.Circuit.eval (l.map fun s ↦
        let sFin : Fin t := ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩
        have hne : sFin ≠ r := fun h ↦ Nat.ne_of_lt s.isLt (congrArg Fin.val h)
        placedCtrlPhase sFin r hne (2 * π / (2 ^ (r.val - s.val + 1) : ℝ))) φ).ofLp y' =
        Complex.exp (2 * π * Complex.I *
          (((l.map fun s ↦ if y' ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩ then
            (2 : ℂ) ^ s.val else 0).sum) / (2 : ℂ) ^ (r.val + 1)) *
          (if y' r then 1 else 0)) * φ.ofLp y' := by
    intro l
    induction l with
    | nil =>
      intro φ y'
      simp
    | cons s l ih =>
      intro φ y'
      simp only [List.map_cons, Cslib.Quantum.Circuit.eval_cons, ih, placedCtrlPhase_eval_apply,
        List.sum_cons, ← mul_assoc]
      congr 1
      have hpow_div : (2 : ℂ) ^ s.val / (2 : ℂ) ^ (r.val + 1) =
          1 / (2 : ℂ) ^ (r.val - s.val + 1) := by
        have hadd : r.val + 1 = s.val + (r.val - s.val + 1) := by omega
        rw [hadd, pow_add]
        have hne0 : (2 : ℂ) ^ s.val ≠ 0 := pow_ne_zero _ two_ne_zero
        have hne1 : (2 : ℂ) ^ (r.val - s.val + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp [hne0, hne1]
      cases hys : y' ⟨s.val, Nat.lt_trans s.isLt r.isLt⟩ <;> cases hyr : y' r
      · simp
      · simp
      · simp
      · simp only [Bool.and_self, ↓reduceIte, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        rw [add_div, hpow_div]
        ring
  rw [hlist, Fin.sum_univ_def]

/-- **Functional correctness of `qftCircuit t` (`main.tex:148,153,216`)**:
running `qftCircuit t` on basis state `|x⟩` produces the exact quantum Fourier transform
`Cslib.Quantum.qft (2 ^ t) |bitStringEquivZMod t x⟩`. -/
theorem qftCircuit_run_ket (t : ℕ) (x y : Fin t → Bool) :
    (Cslib.Quantum.Circuit.run (qftCircuit t) x).ofLp y =
      (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t))
        (Cslib.Quantum.ket (bitStringEquivZMod t x))).ofLp (bitStringEquivZMod t y) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ t) (z : Fin t → Bool),
      (Cslib.Quantum.Circuit.eval (((List.finRange t).reverse.take k).flatMap (qftLayer t))
        (Cslib.Quantum.ket x)).ofLp z =
        if ∀ i : Fin t, i.val < t - k → z i = x i then
          (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I *
              ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val),
                ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                    if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                  (if z r then 1 else 0))
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ z
      simp only [List.take_zero, List.flatMap_nil, Cslib.Quantum.Circuit.eval_nil,
        Cslib.Quantum.ket_apply, Nat.sub_zero, pow_zero, Real.sqrt_one, inv_one,
        Complex.ofReal_one, one_mul]
      have hfilt : Finset.univ.filter (fun r : Fin t ↦ t ≤ r.val) = ∅ := by
        ext r; simp [Nat.not_le_of_lt r.isLt]
      rw [hfilt, Finset.sum_empty, mul_zero, Complex.exp_zero]
      have hiff : z = x ↔ ∀ i : Fin t, i.val < t → z i = x i :=
        ⟨fun h i _ ↦ congrFun h i, fun h ↦ funext fun i ↦ h i i.isLt⟩
      exact if_congr hiff rfl rfl
    | succ k ih =>
      intro hk z
      let r₀ : Fin t := ⟨t - 1 - k, by omega⟩
      have hlen : k < (List.finRange t).reverse.length := by simp; omega
      have hget : (List.finRange t).reverse[k]'hlen = r₀ := by
        rw [List.getElem_reverse]
        simp only [List.length_finRange, List.getElem_finRange]
        ext
        simp [r₀]
      have htake : (List.finRange t).reverse.take (k + 1) =
          (List.finRange t).reverse.take k ++ [r₀] := by
        rw [List.take_succ_eq_append_getElem hlen, hget]
      rw [htake, List.flatMap_append, List.flatMap_singleton, Cslib.Quantum.Circuit.eval_append,
        qftLayer_eval_apply, placedHadamard_eval_apply, ih (Nat.le_of_lt hk), ih (Nat.le_of_lt hk)]
      by_cases hlow : ∀ i : Fin t, i.val < t - (k + 1) → z i = x i
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlow).elim)]
        have hcheck : ∀ b : Bool,
            (∀ i : Fin t, i.val < t - k → Function.update z r₀ b i = x i) ↔ b = x r₀ := by
          intro b
          constructor
          · intro hall
            have hr := hall r₀ (by simp [r₀]; omega)
            simpa using hr
          · intro hb i hi
            by_cases hir : i = r₀
            · subst hir; simp [hb]
            · have hilt : i.val < t - (k + 1) := by
                have : i.val ≠ t - 1 - k := fun h ↦ hir (Fin.ext h)
                omega
              simp [Function.update_of_ne hir, hlow i hilt]
        have hsqrt_step : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num), pow_succ']
        have hsum_upd : ∀ b : Bool,
            ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val),
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if Function.update z r₀ b r then 1 else 0) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val),
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if z r then 1 else 0) := by
          intro b
          refine sum_congr rfl fun r hr ↦ ?_
          have hne : r ≠ r₀ := fun h ↦ by
            have hrle := (Finset.mem_filter.mp hr).2
            have : r.val = t - 1 - k := congrArg Fin.val h
            omega
          simp [Function.update_of_ne hne]
        have hfilt_r : Finset.univ.filter (fun r : Fin t ↦ t - (k + 1) ≤ r.val) =
            insert r₀ (Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            r₀]
          omega
        have hr0_not : r₀ ∉ Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]
          omega
        have hsub_s : (∑ s : Fin r₀.val,
            if z ⟨s.val, Nat.lt_trans s.isLt r₀.isLt⟩ then (2 : ℂ) ^ s.val else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val < r₀.val),
              if x s then (2 : ℂ) ^ s.val else 0 := by
          refine Finset.sum_bij (fun s _ ↦ ⟨s.val, Nat.lt_trans s.isLt r₀.isLt⟩)
            (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩) ?_ ?_ ?_
          · intro s₁ _ s₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
          · intro s hs
            exact ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, by ext; rfl⟩
          · intro s _
            have hlt : s.val < t - (k + 1) := by
              have : s.val < r₀.val := s.isLt
              simp only [r₀] at this
              omega
            rw [hlow ⟨s.val, Nat.lt_trans s.isLt r₀.isLt⟩ hlt]
        have hfilt_s : Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r₀.val) =
            insert r₀ (Finset.univ.filter (fun s : Fin t ↦ s.val < r₀.val)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hr0_not_s : r₀ ∉ Finset.univ.filter (fun s : Fin t ↦ s.val < r₀.val) := by
          simp
        have hhalf_pow : (2 : ℂ) ^ r₀.val / (2 : ℂ) ^ (r₀.val + 1) = 1 / 2 := by
          rw [pow_succ]
          have hne0 : (2 : ℂ) ^ r₀.val ≠ 0 := pow_ne_zero _ two_ne_zero
          field_simp [hne0]
        rw [hfilt_r, Finset.sum_insert hr0_not, hfilt_s, Finset.sum_insert hr0_not_s, hsub_s]
        simp_rw [hcheck, hsum_upd]
        cases hxr : x r₀
        · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero,
            zero_add]
          set A₁ : ℂ := 2 * π * Complex.I *
            ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val < r₀.val),
              if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r₀.val + 1)) *
            (if z r₀ then 1 else 0)
          set A₂ : ℂ := 2 * π * Complex.I *
            ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val),
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if z r then 1 else 0)
          calc Complex.exp A₁ * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) * Complex.exp A₂))
              = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ)) *
                  (Complex.exp A₁ * Complex.exp A₂) := by ring
            _ = (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) * Complex.exp (A₁ + A₂) := by
                rw [hsqrt_step, ← Complex.exp_add]
            _ = _ := by
                congr 2
                dsimp only [A₁, A₂]
                ring
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          have hsign_exp : (if z r₀ then (-1 : ℂ) else 1) =
              Complex.exp (2 * π * Complex.I * ((2 : ℂ) ^ r₀.val / (2 : ℂ) ^ (r₀.val + 1)) *
                (if z r₀ then 1 else 0)) := by
            rw [hhalf_pow]
            cases z r₀
            · simp
            · simp only [↓reduceIte, mul_one]
              have : 2 * (π : ℂ) * Complex.I * (1 / 2) = π * Complex.I := by ring
              rw [this, Complex.exp_pi_mul_I]
          rw [hsign_exp]
          set A₁ : ℂ := 2 * π * Complex.I *
            ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val < r₀.val),
              if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r₀.val + 1)) *
            (if z r₀ then 1 else 0)
          set A₂ : ℂ := 2 * π * Complex.I * ((2 : ℂ) ^ r₀.val / (2 : ℂ) ^ (r₀.val + 1)) *
            (if z r₀ then 1 else 0)
          set A₃ : ℂ := 2 * π * Complex.I *
            ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ t - k ≤ r.val),
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if z r then 1 else 0)
          calc Complex.exp A₁ * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (Complex.exp A₂ * ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) * Complex.exp A₃)))
              = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ)) *
                  (Complex.exp A₁ * Complex.exp A₂ * Complex.exp A₃) := by ring
            _ = (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) * Complex.exp (A₁ + A₂ + A₃) := by
                rw [hsqrt_step, ← Complex.exp_add, ← Complex.exp_add]
            _ = _ := by
                congr 2
                dsimp only [A₁, A₂, A₃]
                rw [add_div]
                ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hlow h).elim)]
        have hfalse : ∀ b : Bool,
            ¬ ∀ i : Fin t, i.val < t - k → Function.update z r₀ b i = x i := by
          intro b hall
          apply hlow
          intro i hi
          have hne : i ≠ r₀ := fun h ↦ by
            have : i.val = t - 1 - k := congrArg Fin.val h
            omega
          simpa [Function.update_of_ne hne] using hall i (by omega)
        simp [hfalse]
  rw [Cslib.Quantum.Circuit.run, qftCircuit, Cslib.Quantum.Circuit.eval_append,
    bitRevCircuit_eval_apply]
  have hfull := hprefix t (le_refl t) (fun m ↦ y ⟨t - 1 - m.val, by omega⟩)
  have htake : (List.finRange t).reverse.take t = (List.finRange t).reverse :=
    List.take_of_length_le (by simp)
  rw [htake] at hfull
  rw [hfull]
  have hvac : ∀ i : Fin t, i.val < t - t → y ⟨t - 1 - i.val, by omega⟩ = x i := by
    intro i hi; omega
  have hall_r : Finset.univ.filter (fun r : Fin t ↦ t - t ≤ r.val) = Finset.univ := by
    ext r; simp
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hvac).elim), hall_r]
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single (bitStringEquivZMod t x)]
  · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, mul_one]
    rw [Cslib.Quantum.qft_apply_eq_exp,
      val_bitStringEquivZMod, val_bitStringEquivZMod, div_eq_mul_inv,
      mul_comm (Complex.exp _)]
    congr 1
    · have h1 : (Real.sqrt (2 ^ t : ℕ) : ℝ) = Real.sqrt (2 ^ t) := by push_cast; rfl
      rw [h1, Complex.ofReal_inv]
    · -- Show the circuit's truncated bit product differs from
      -- `bitStringToNat y * bitStringToNat x / 2^t` by an integer.
      have hdiff : ∃ M : ℤ,
          (bitStringToNat y : ℂ) * (bitStringToNat x : ℂ) / (2 ^ t : ℕ) -
            ∑ r : Fin t,
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if y ⟨t - 1 - r.val, by omega⟩ then 1 else 0) = (M : ℂ) := by
        let rev : Fin t ≃ Fin t :=
          { toFun := fun r ↦ ⟨t - 1 - r.val, by omega⟩
            invFun := fun r ↦ ⟨t - 1 - r.val, by omega⟩
            left_inv := fun r ↦ by ext; dsimp; omega
            right_inv := fun r ↦ by ext; dsimp; omega }
        have hy_rev : (bitStringToNat y : ℂ) =
            ∑ r : Fin t, (if y (rev r) then (2 : ℂ) ^ (t - 1 - r.val) else 0) := by
          rw [bitStringToNat_eq_sum, Nat.cast_sum, ← rev.sum_comp]
          refine sum_congr rfl fun r _ ↦ ?_
          cases y (rev r) <;> simp [rev]
        have hx_cast : (bitStringToNat x : ℂ) =
          ∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0 := by
          rw [bitStringToNat_eq_sum, Nat.cast_sum]
          refine sum_congr rfl fun s _ ↦ ?_
          cases x s <;> simp
        have hfull_prod : (bitStringToNat y : ℂ) * (bitStringToNat x : ℂ) / (2 ^ t : ℕ) =
            ∑ r : Fin t,
              ((∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if y (rev r) then 1 else 0) := by
          rw [hy_rev, hx_cast, Finset.sum_mul, Finset.sum_div]
          refine sum_congr rfl fun r _ ↦ ?_
          have hpow : (2 : ℂ) ^ (t - 1 - r.val) / (2 : ℂ) ^ t = 1 / (2 : ℂ) ^ (r.val + 1) := by
            have hadd : t = (t - 1 - r.val) + (r.val + 1) := by omega
            have hpow2 : (2 : ℂ) ^ t = (2 : ℂ) ^ (t - 1 - r.val) * (2 : ℂ) ^ (r.val + 1) := by
              rw [← pow_add, ← hadd]
            rw [hpow2]
            have hne1 : (2 : ℂ) ^ (t - 1 - r.val) ≠ 0 := pow_ne_zero _ two_ne_zero
            have hne2 : (2 : ℂ) ^ (r.val + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
            field_simp [hne1, hne2]
          cases y (rev r)
          · simp
          · simp only [↓reduceIte, mul_one, Nat.cast_pow, Nat.cast_ofNat]
            calc (2 : ℂ) ^ (t - 1 - r.val) * (∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) /
                  (2 : ℂ) ^ t
                = ((2 : ℂ) ^ (t - 1 - r.val) / (2 : ℂ) ^ t) *
                    (∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) := by ring
              _ = (∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1) := by
                  rw [hpow]; ring
        rw [hfull_prod, ← Finset.sum_sub_distrib]
        refine ⟨∑ r : Fin t, ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ r.val < s.val),
            if x s && y (rev r) then ((2 ^ (s.val - (r.val + 1)) : ℕ) : ℤ) else 0, ?_⟩
        push_cast
        refine sum_congr rfl fun r _ ↦ ?_
        have hsplit_s : (∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) -
            (∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
              if x s then (2 : ℂ) ^ s.val else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ r.val < s.val),
              if x s then (2 : ℂ) ^ s.val else 0 := by
          have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun s : Fin t ↦ s.val ≤ r.val) (fun s : Fin t ↦ if x s then (2 : ℂ) ^ s.val else 0)
          have hnot : Finset.univ.filter (fun s : Fin t ↦ ¬ s.val ≤ r.val) =
              Finset.univ.filter (fun s : Fin t ↦ r.val < s.val) := by
            ext s; simp
          rw [hnot] at hadd
          exact sub_eq_of_eq_add' hadd.symm
        have hsub : ((∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
              (if y (rev r) then 1 else 0) -
            ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
              (if y (rev r) then 1 else 0) =
            ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ r.val < s.val),
                if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
              (if y (rev r) then 1 else 0) := by
          rw [← sub_mul, ← sub_div, hsplit_s]
        change ((∑ s : Fin t, if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
              (if y (rev r) then 1 else 0) -
            ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
              (if y (rev r) then 1 else 0) = _
        rw [hsub, Finset.sum_div, Finset.sum_mul]
        refine sum_congr rfl fun s hs ↦ ?_
        have hrs : r.val + 1 ≤ s.val := (Finset.mem_filter.mp hs).2
        have hpow_int : (2 : ℂ) ^ s.val / (2 : ℂ) ^ (r.val + 1) =
            (2 : ℂ) ^ (s.val - (r.val + 1)) := by
          have hadd : s.val = (r.val + 1) + (s.val - (r.val + 1)) := by omega
          nth_rewrite 1 [hadd]
          rw [pow_add]
          have hne : (2 : ℂ) ^ (r.val + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
          field_simp [hne]
        cases x s <;> cases y (rev r) <;> simp [hpow_int]
      obtain ⟨M, hM⟩ := hdiff
      have harg : 2 * (π : ℂ) * Complex.I * (bitStringToNat y : ℂ) * (bitStringToNat x : ℂ) /
            (2 ^ t : ℕ) =
          2 * (π : ℂ) * Complex.I *
            (∑ r : Fin t,
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if y ⟨t - 1 - r.val, by omega⟩ then 1 else 0)) +
          (M : ℂ) * (2 * π * Complex.I) := by
        have h1 : (bitStringToNat y : ℂ) * (bitStringToNat x : ℂ) / (2 ^ t : ℕ) =
            (∑ r : Fin t,
              ((∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ s.val ≤ r.val),
                  if x s then (2 : ℂ) ^ s.val else 0) / (2 : ℂ) ^ (r.val + 1)) *
                (if y ⟨t - 1 - r.val, by omega⟩ then 1 else 0)) + (M : ℂ) := by
          linear_combination hM
        calc 2 * (π : ℂ) * Complex.I * (bitStringToNat y : ℂ) * (bitStringToNat x : ℂ) /
              (2 ^ t : ℕ)
            = 2 * (π : ℂ) * Complex.I *
                ((bitStringToNat y : ℂ) * (bitStringToNat x : ℂ) / (2 ^ t : ℕ)) := by ring
          _ = _ := by rw [h1]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro j _ hj
    simp [Cslib.Quantum.ket_apply, hj]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- **Functional correctness of `qftInvCircuit t` (`main.tex:153,216`)**:
running `qftInvCircuit t` on basis state `|x⟩` produces the exact inverse quantum Fourier
transform `(Cslib.Quantum.qft (2 ^ t))⁻¹ |bitStringEquivZMod t x⟩`. -/
theorem qftInvCircuit_run_ket (t : ℕ) (x y : Fin t → Bool) :
    (Cslib.Quantum.Circuit.run (qftInvCircuit t) x).ofLp y =
      (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t))⁻¹
        (Cslib.Quantum.ket (bitStringEquivZMod t x))).ofLp (bitStringEquivZMod t y) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hmat_qft : ∀ a b : Fin t → Bool,
      (Cslib.Quantum.Circuit.matrix (qftCircuit t) : Matrix _ _ ℂ) b a =
        (Cslib.Quantum.qft (2 ^ t) : Matrix _ _ ℂ)
          (bitStringEquivZMod t b) (bitStringEquivZMod t a) := by
    intro a b
    have hrun := qftCircuit_run_ket t a b
    simp only [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval,
      Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, Cslib.Quantum.ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrun
    exact hrun
  simp only [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval, qftInvCircuit,
    circuitAdjoint_matrix, Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  change star ((Cslib.Quantum.Circuit.matrix (qftCircuit t) : Matrix _ _ ℂ) x y) =
    star ((Cslib.Quantum.qft (2 ^ t) : Matrix _ _ ℂ)
      (bitStringEquivZMod t x) (bitStringEquivZMod t y))
  rw [hmat_qft]

/-! ### Sections 3, 5, 6.1, 6.3: Total QDE Operation Counts and Asymptotic Bounds -/

/-- Exact number of controlled-`U^{2^m}` applications in the QDE algorithm:
`t` binary exponents × `N` qudits of Register 2 = `t * N` (`main.tex:90,151,190,212`). -/
def qdeControlledUCount (N t : ℕ) : ℕ := t * N

/-- For orthogonal matrices (`t = 1`), QDE uses exactly `N` controlled applications of `O`
(`main.tex:90,260`). -/
theorem orthogonalQDE_controlledOCount (N : ℕ) : qdeControlledUCount N 1 = N := by
  simp [qdeControlledUCount]

/-- **Section 3 Summary (`main.tex:90,190,218`)**:
Combining Register-2 orthonormalization (`O(N log(N/e))`), Register-1 initial QFT (`t`),
Register-2 antisymmetrization (`O(N log² N)`, Berry et al. 2018), Register-1 inverse QFT
(`(qftInvCircuit t).length = O(t²)`), and final measurement (`t`) yields a total non-oracle
operation count bounded by `C * (N * (log N)² + t²)` for all `N ≥ 2` and `t ≥ 1`. -/
theorem qdeTotalOps_bound {orthonormOps asymOps : ℕ → ℝ}
    (h_orth : ∃ C₁ > 0, ∀ N ≥ 2, orthonormOps N ≤ C₁ * ((N : ℝ) * Real.log (N : ℝ)))
    (h_asym : ∃ C₂ > 0, ∀ N ≥ 2, asymOps N ≤ C₂ * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :
    ∃ C > 0, ∀ N ≥ 2, ∀ t ≥ 1,
      orthonormOps N + ((qftZeroCircuit t).length : ℝ) + asymOps N +
        ((qftInvCircuit t).length : ℝ) + (t : ℝ) ≤
        C * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 + (t : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁, hO⟩ := h_orth
  obtain ⟨C₂, hC₂, hA⟩ := h_asym
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  refine ⟨2 * C₁ + C₂ + 4, by positivity, fun N hN t ht ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlogN_ge : (1 / 2 : ℝ) < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hO_bound : orthonormOps N ≤ (2 * C₁) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    calc orthonormOps N ≤ C₁ * ((N : ℝ) * Real.log (N : ℝ)) := hO N hN
      _ ≤ C₁ * ((N : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2)) := by
          have : Real.log (N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
          have : 0 ≤ C₁ * (N : ℝ) := by positivity
          nlinarith
      _ = (2 * C₁) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
  have hA_bound : asymOps N ≤ C₂ * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := hA N hN
  have hqft_bound : ((qftZeroCircuit t).length : ℝ) + ((qftInvCircuit t).length : ℝ) + (t : ℝ) ≤
      4 * (t : ℝ) ^ 2 := by
    rw [qftZeroCircuit_length, qftInvCircuit_length]
    have hnat : t * (t + 1) / 2 + t / 2 ≤ 2 * t ^ 2 := by
      have h1 : t * (t + 1) ≤ 2 * t ^ 2 := by nlinarith
      have h2 : t / 2 ≤ t ^ 2 := by
        have : t / 2 ≤ t := Nat.div_le_self t 2
        nlinarith
      omega
    have hreal : ((t * (t + 1) / 2 + t / 2 : ℕ) : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by
      exact_mod_cast hnat
    have ht_le_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    push_cast at hreal ⊢
    linarith
  have htermN : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  have htermT : 0 ≤ (t : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Section 5 Complexity (`main.tex:90,260`)**: for orthogonal matrices (`t = 1`), the total
non-oracle operation count of QDE is `O(N log² N)` alongside `N` controlled applications of `O`. -/
theorem orthogonalQDE_ops_bound {orthonormOps asymOps : ℕ → ℝ}
    (h_orth : ∃ C₁ > 0, ∀ N ≥ 2, orthonormOps N ≤ C₁ * ((N : ℝ) * Real.log (N : ℝ)))
    (h_asym : ∃ C₂ > 0, ∀ N ≥ 2, asymOps N ≤ C₂ * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :
    ∃ C > 0, ∀ N ≥ 2,
      orthonormOps N + ((qftZeroCircuit 1).length : ℝ) + asymOps N +
        ((qftInvCircuit 1).length : ℝ) + 1 ≤
        C * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  obtain ⟨C₀, hC₀, htot⟩ := qdeTotalOps_bound h_orth h_asym
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  refine ⟨3 * C₀, by positivity, fun N hN ↦ ?_⟩
  have h1 := htot N hN 1 (le_refl 1)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : (1 / 2 : ℝ) < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hhalf : (1 / 2 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
  push_cast at h1
  nlinarith

/-- **Section 6.1 Comparison (`main.tex:283`)**: estimating all `N` eigenvalues individually by QPE
uses the same `N * t` controlled-`U^{2^m}` calls as QDE, while requiring `N` times as many
inverse-QFT operations (`N * (qftInvCircuit t).length`, order `N t²` vs `t²`). -/
theorem eigenvalueQPE_vs_qde_comparison (N t : ℕ) :
    N * t = qdeControlledUCount N t ∧
      N * (qftInvCircuit t).length = N * (t * (t + 1) / 2 + t / 2) := by
  exact ⟨mul_comm N t, by rw [qftInvCircuit_length]⟩

/-- **Section 6.3 Parallel Runtime (`main.tex:299`)**: for sparse Hermitian `H` with `U = exp(iH)`,
combining `O(1)` orthonormalization depth, `O(1)` first-QFT depth, `O(log N · log log N)` parallel
antisymmetrization depth, `O(log N / ε)` sparse controlled-unitary depth, and `O(t log t)`
parallel inverse-QFT depth (with `t = O(log(1/ε))`) yields total parallel depth
`O(log N / ε + log N · log log N)` for `N ≥ 3` and `0 < ε ≤ 1 / 2`. -/
theorem qdeParallelDepth_bound (N : ℕ) (ε : ℝ)
    (hN : 3 ≤ N) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (1 : ℝ) + 1 + Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) +
      Real.log (N : ℝ) / ε + Real.log (1 / ε) * Real.log (Real.log (1 / ε) + 2) ≤
      5 * (Real.log (N : ℝ) / ε + Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he_lt : Real.exp 1 < 2.8 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hinvε_ge2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hlog_inv_bound : Real.log (1 / ε) * Real.log (Real.log (1 / ε) + 2) ≤ 2 * (1 / ε) := by
    set x : ℝ := 1 / ε
    have hx2 : 2 ≤ x := hinvε_ge2
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hsqrt_bound : ∀ u : ℝ, 1 ≤ u → Real.log u ≤ 2 * (Real.sqrt u - 1) := by
      intro u hu
      have hsq : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      have hlog_sq : Real.log u = 2 * Real.log (Real.sqrt u) := by
        rw [Real.log_sqrt (by linarith)]
        ring
      linarith
    have h1 : Real.log x ≤ 2 * Real.sqrt x := by
      have := hsqrt_bound x (by linarith)
      linarith
    have h2 : Real.log (Real.log x + 2) ≤ Real.sqrt x := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hlog_le_sqrt : ∀ u : ℝ, 0 < u → Real.log u ≤ Real.sqrt u := by
        intro u hu
        have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt u / 2)
        rw [Real.log_div hsq_pos.ne' (by norm_num)] at h
        have hlu : Real.log u = 2 * Real.log (Real.sqrt u) := by
          rw [Real.log_sqrt hu.le]; ring
        linarith
      have hu2 : 2 ≤ (Real.sqrt x) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; exact hx2
      have hexp_ge : Real.sqrt x + 2 ≤ Real.exp (Real.sqrt x) := by
        have hq := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg x) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hq
        linarith
      have hlog_x_le : Real.log x ≤ Real.sqrt x := hlog_le_sqrt x (by linarith)
      calc Real.log (Real.log x + 2)
          ≤ Real.log (Real.sqrt x + 2) := Real.log_le_log (by linarith) (by linarith)
        _ ≤ Real.log (Real.exp (Real.sqrt x)) := Real.log_le_log (by positivity) hexp_ge
        _ = Real.sqrt x := Real.log_exp _
    calc Real.log x * Real.log (Real.log x + 2)
        ≤ (2 * Real.sqrt x) * Real.sqrt x :=
          mul_le_mul h1 h2 (Real.log_nonneg (by linarith)) (by positivity)
      _ = 2 * x := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
  have hinv_le : Real.log (1 / ε) * Real.log (Real.log (1 / ε) + 2) ≤
      2 * (Real.log (N : ℝ) / ε) := by
    have : 1 / ε ≤ Real.log (N : ℝ) / ε := div_le_div_of_nonneg_right hlogN_gt1.le hε0.le
    linarith
  have h1_le : (1 : ℝ) ≤ Real.log (N : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have : 2 * ε ≤ 1 := by linarith
    nlinarith
  have hterm1 : 0 ≤ Real.log (N : ℝ) / ε := by positivity
  have hterm2 : 0 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by positivity
  linarith

end Papers.arxiv_2504_07497
