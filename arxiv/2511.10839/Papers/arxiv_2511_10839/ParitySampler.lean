module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.BlellochSuffixXor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Zero-Postselection Parity-Split Sampler and Theorem 3 (1D Ising Loop)

This module formalizes:
1. Exact even/odd Ising parity partition weights `isingParityWeight p m β`, their closed form
   `2^(m - 1) * (cosh^m β ± sinh^m β)` (`main.tex:329, 343`), and split recurrence.
2. The 2-gate parity-split primitive (`ctrlRYGate` + `cxGate`) and parallel layer merging
   (`zipLayers`), yielding:
   - `balancedParitySplitCircuit n β`: strict disjoint-qubit `O(log n)`-depth sampler for the
     coherent even-parity Ising state on `Fin n`;
   - `lineParitySplitCircuit m β`: strict nearest-neighbor depth-`2(m-1)` sampler on `Fin m`.
3. The single-qubit Hadamard + simultaneous measurement theorem producing exact
   `gibbsDensity (parityCheckHam S) β` with zero postselection and zero extra ancillas.
4. **Repaired Theorem 3** (`ising_loop_log_depth_gibbs_sampling`, `main.tex:41, 75-77`): exact
   Gibbs sampling of the `n`-qubit 1D Ising loop in strict disjoint-qubit depth
   `≤ 4 * Nat.clog 2 n + 1` with `n` simultaneous computational-basis measurements.

## Main definitions

* `Papers.arxiv_2511_10839.isingParityWeight`, `parityState`: exact Ising parity partition
  weights and coherent fixed-parity Ising states.
* `Papers.arxiv_2511_10839.zipLayers`: parallel composition of circuits on disjoint qubits.
* `Papers.arxiv_2511_10839.paritySplitStep`, `balancedParitySplitCircuit`,
  `lineParitySplitCircuit`: parity-split state-preparation circuits.
* `Papers.arxiv_2511_10839.isingLoopPreCircuit`: `O(log n)`-depth pre-processing circuit for
  the 1D Ising loop.

## Main results

* `Papers.arxiv_2511_10839.parityState_hadamard_amp_sq`: single-qubit Hadamard on any free
  qubit turns `parityState` into exact `parityCheckEnergy (univ.erase q_free)` Born probabilities.
* `Papers.arxiv_2511_10839.ising_loop_log_depth_gibbs_sampling`: **Repaired Theorem 3**.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section ParityWeights

/-- Total unnormalized Ising Boltzmann weight of all `m`-bit strings with XOR parity `p`:
`W_p(m, β) = ∑_{x : Fin m → Bool, ⊕ x = p} exp(β ∑ signVal (x i))`. -/
noncomputable def isingParityWeight (p : Bool) (m : ℕ) (β : ℝ) : ℝ :=
  ∑ x ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i : Fin m, x i = p),
    Real.exp (β * ∑ i : Fin m, signVal (x i))

theorem isingParityWeight_zero_false (β : ℝ) : isingParityWeight false 0 β = 1 := by
  unfold isingParityWeight
  have hf : (Finset.univ : Finset (Fin 0 → Bool)).filter (fun x ↦ ∑ i : Fin 0, x i = false) =
      {Fin.elim0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  rw [hf, Finset.sum_singleton]
  simp

theorem isingParityWeight_zero_true (β : ℝ) : isingParityWeight true 0 β = 0 := by
  unfold isingParityWeight
  have hf : (Finset.univ : Finset (Fin 0 → Bool)).filter (fun x ↦ ∑ i : Fin 0, x i = true) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.notMem_empty, iff_false]
    decide
  rw [hf, Finset.sum_empty]

theorem isingParityWeight_one (p : Bool) (β : ℝ) :
    isingParityWeight p 1 β = Real.exp (β * signVal p) := by
  unfold isingParityWeight
  have hf : (Finset.univ : Finset (Fin 1 → Bool)).filter (fun x ↦ ∑ i : Fin 1, x i = p) =
      {fun _ ↦ p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
  rw [hf, Finset.sum_singleton, Fin.sum_univ_one]

/-- For every `m ≥ 1`, both even and odd Ising parity weights are strictly positive. -/
theorem isingParityWeight_pos (p : Bool) {m : ℕ} (hm : 1 ≤ m) (β : ℝ) :
    0 < isingParityWeight p m β := by
  unfold isingParityWeight
  let w : Fin m → Bool := if p then Pi.single ⟨0, by omega⟩ true else fun _ ↦ false
  have hw_mem : w ∈
      (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i : Fin m, x i = p) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, w]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    · simp only [↓reduceIte, w]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)
        (fun i _ hi ↦ single_true_eq_of_ne hi) (by simp)]
      exact single_true_eq_same _
  exact Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le) ⟨w, hw_mem, Real.exp_pos _⟩

theorem signVal_xor (a b : Bool) : signVal (a + b) = signVal a * signVal b := by
  change signVal (a ^^ b) = signVal a * signVal b
  cases a <;> cases b <;> simp [signVal_false, signVal_true]

theorem signVal_sum_bool {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    signVal (∑ i ∈ s, f i) = ∏ i ∈ s, signVal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact signVal_false
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signVal_xor, ih]

theorem isingParityWeight_add_odd (m : ℕ) (β : ℝ) :
    isingParityWeight false m β + isingParityWeight true m β =
      (Real.exp β + Real.exp (-β)) ^ m := by
  unfold isingParityWeight
  have hpart :
      (∑ x ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i, x i = false),
          Real.exp (β * ∑ i, signVal (x i))) +
        (∑ x ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i, x i = true),
          Real.exp (β * ∑ i, signVal (x i))) =
      ∑ x : Fin m → Bool, Real.exp (β * ∑ i, signVal (x i)) := by
    have heq : (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i, x i = true) =
        (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ¬ ∑ i, x i = false) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases ∑ i : Fin m, x i <;> decide
    rw [heq, Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  have hprod : ∀ x : Fin m → Bool,
      Real.exp (β * ∑ i : Fin m, signVal (x i)) = ∏ i : Fin m, Real.exp (β * signVal (x i)) := by
    intro x; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) b ↦ Real.exp (β * signVal b))]
  have hbool : ∑ b : Bool, Real.exp (β * signVal b) = Real.exp β + Real.exp (-β) := by
    rw [Fintype.sum_bool, add_comm, signVal_false, signVal_true, mul_one, mul_neg, mul_one]
  simp_rw [hbool]
  simp

theorem isingParityWeight_sub_odd (m : ℕ) (β : ℝ) :
    isingParityWeight false m β - isingParityWeight true m β =
      (Real.exp β - Real.exp (-β)) ^ m := by
  unfold isingParityWeight
  have hpart :
      (∑ x ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i, x i = false),
          Real.exp (β * ∑ i, signVal (x i))) -
        (∑ x ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i, x i = true),
          Real.exp (β * ∑ i, signVal (x i))) =
      ∑ x : Fin m → Bool, signVal (∑ i, x i) * Real.exp (β * ∑ i, signVal (x i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin m → Bool ↦ ∑ i, x i = false)]
    have heq : (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ¬ ∑ i, x i = false) =
        (Finset.univ : Finset (Fin m → Bool)).filter (fun x ↦ ∑ i, x i = true) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases ∑ i : Fin m, x i <;> decide
    rw [heq, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxf := (Finset.mem_filter.mp hx).2
      rw [hxf, signVal_false, one_mul]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxt := (Finset.mem_filter.mp hx).2
      rw [hxt, signVal_true, neg_one_mul]
  rw [hpart]
  have hprod : ∀ x : Fin m → Bool,
      signVal (∑ i : Fin m, x i) * Real.exp (β * ∑ i : Fin m, signVal (x i)) =
        ∏ i : Fin m, (signVal (x i) * Real.exp (β * signVal (x i))) := by
    intro x
    rw [signVal_sum_bool, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) b ↦ signVal b * Real.exp (β * signVal b))]
  have hbool : ∑ b : Bool, signVal b * Real.exp (β * signVal b) = Real.exp β - Real.exp (-β) := by
    rw [Fintype.sum_bool, add_comm, signVal_false, signVal_true, one_mul, neg_one_mul, mul_one,
      mul_neg, mul_one, ← sub_eq_add_neg]
  simp_rw [hbool]
  simp

/-- Closed form of the even Ising parity weight (`main.tex:343`). -/
theorem isingParityWeight_false_eq (m : ℕ) (β : ℝ) :
    isingParityWeight false m β =
      ((Real.exp β + Real.exp (-β)) ^ m + (Real.exp β - Real.exp (-β)) ^ m) / 2 := by
  have h1 := isingParityWeight_add_odd m β
  have h2 := isingParityWeight_sub_odd m β
  linarith

/-- Closed form of the odd Ising parity weight. -/
theorem isingParityWeight_true_eq (m : ℕ) (β : ℝ) :
    isingParityWeight true m β =
      ((Real.exp β + Real.exp (-β)) ^ m - (Real.exp β - Real.exp (-β)) ^ m) / 2 := by
  have h1 := isingParityWeight_add_odd m β
  have h2 := isingParityWeight_sub_odd m β
  linarith

/-- Hyperbolic closed form of `isingParityWeight false m β` (`main.tex:343`). -/
theorem isingParityWeight_false_cosh_sinh {m : ℕ} (hm : 1 ≤ m) (β : ℝ) :
    isingParityWeight false m β = 2 ^ (m - 1) * (Real.cosh β ^ m + Real.sinh β ^ m) := by
  rw [isingParityWeight_false_eq]
  have hc : Real.exp β + Real.exp (-β) = 2 * Real.cosh β := by
    rw [Real.cosh_eq]; ring
  have hs : Real.exp β - Real.exp (-β) = 2 * Real.sinh β := by
    rw [Real.sinh_eq]; ring
  rw [hc, hs, mul_pow, mul_pow]
  have h2 : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  rw [h2]; ring

/-- Section 5 (`main.tex:329`): probability of obtaining even/odd parity when sampling the uniform
magnetic field Hamiltonian on `m` qubits equals `(1 ± tanh^m β) / 2`. -/
theorem even_parity_prob_magnetic_field (m : ℕ) (β : ℝ) :
    isingParityWeight false m β / (Real.exp β + Real.exp (-β)) ^ m =
      (1 + Real.tanh β ^ m) / 2 := by
  rw [isingParityWeight_false_eq]
  have hpos : 0 < Real.exp β + Real.exp (-β) := by positivity
  have hpow : (Real.exp β + Real.exp (-β)) ^ m ≠ 0 := pow_ne_zero m hpos.ne'
  have htanh : Real.tanh β = (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
  rw [htanh, div_pow]
  field_simp [hpow]

/-- Exact split recurrence for Ising parity weights:
`W_p(m₁ + m₂, β) = W_false(m₁, β) * W_p(m₂, β) + W_true(m₁, β) * W_(!p)(m₂, β)`. -/
theorem isingParityWeight_add (p : Bool) (m₁ m₂ : ℕ) (β : ℝ) :
    isingParityWeight p (m₁ + m₂) β =
      isingParityWeight false m₁ β * isingParityWeight p m₂ β +
      isingParityWeight true m₁ β * isingParityWeight (!p) m₂ β := by
  cases p
  · rw [isingParityWeight_false_eq, isingParityWeight_false_eq, isingParityWeight_false_eq,
      isingParityWeight_true_eq, Bool.not_false, isingParityWeight_true_eq, pow_add, pow_add]
    ring
  · rw [isingParityWeight_true_eq, isingParityWeight_false_eq, isingParityWeight_true_eq,
      isingParityWeight_true_eq, Bool.not_true, isingParityWeight_false_eq, pow_add, pow_add]
    ring

/-- The coherent fixed-parity Ising state `|Φ_p(m, β)⟩` on `Fin m`. -/
noncomputable def parityState (m : ℕ) (p : Bool) (β : ℝ) : EuclideanSpace ℂ (Fin m → Bool) :=
  WithLp.toLp 2 fun x ↦
    if ∑ i : Fin m, x i = p then
      (Real.sqrt (Real.exp (β * ∑ i : Fin m, signVal (x i)) / isingParityWeight p m β) : ℂ)
    else 0

theorem parityState_apply (m : ℕ) (p : Bool) (β : ℝ) (x : Fin m → Bool) :
    (parityState m p β).ofLp x =
      if ∑ i : Fin m, x i = p then
        (Real.sqrt (Real.exp (β * ∑ i : Fin m, signVal (x i)) / isingParityWeight p m β) : ℂ)
      else 0 := by
  rfl

theorem parityState_one_eq_ket (p : Bool) (β : ℝ) :
    parityState 1 p β = ket (fun _ ↦ p) := by
  ext x
  rw [parityState_apply, ket_apply, Fin.sum_univ_one, Fin.sum_univ_one, isingParityWeight_one]
  have hiff : (x 0 = p) ↔ (x = fun _ ↦ p) :=
    ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
  by_cases hx : x 0 = p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx),
      ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hx)), hx,
      div_self (Real.exp_pos _).ne', Real.sqrt_one, Complex.ofReal_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
      ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr hx))]

end ParityWeights

section ParallelZipAndSplit

variable {Q : Type*}

/-- Merge two layered circuits layer-by-layer in parallel (`depth = max C₁.depth C₂.depth`). -/
def zipLayers : LayeredCircuit Q → LayeredCircuit Q → LayeredCircuit Q
  | [], C₂ => C₂
  | C₁, [] => C₁
  | L₁ :: C₁, L₂ :: C₂ => (L₁ ++ L₂) :: zipLayers C₁ C₂

@[simp]
theorem zipLayers_nil_left (C : LayeredCircuit Q) : zipLayers [] C = C := by rfl

@[simp]
theorem zipLayers_nil_right (C : LayeredCircuit Q) : zipLayers C [] = C := by
  cases C <;> rfl

theorem mem_zipLayers_support [DecidableEq Q] (C₁ C₂ : LayeredCircuit Q)
    {L : GateLayer Q} (hL : L ∈ zipLayers C₁ C₂) {g : LocalGate Q} (hg : g ∈ L)
    {q : Q} (hq : q ∈ g.support) :
    (∃ L₁ ∈ C₁, ∃ g₁ ∈ L₁, q ∈ g₁.support) ∨ (∃ L₂ ∈ C₂, ∃ g₂ ∈ L₂, q ∈ g₂.support) := by
  induction C₁ generalizing C₂ L with
  | nil => exact Or.inr ⟨L, hL, g, hg, hq⟩
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => exact Or.inl ⟨L, hL, g, hg, hq⟩
    | cons L₂ C₂ =>
      rw [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | htail
      · rcases List.mem_append.mp hg with hg1 | hg2
        · exact Or.inl ⟨L₁, List.mem_cons_self .., g, hg1, hq⟩
        · exact Or.inr ⟨L₂, List.mem_cons_self .., g, hg2, hq⟩
      · rcases ih C₂ htail hg with ⟨A₁, h1, g₁, hg1, hq1⟩ | ⟨A₂, h2, g₂, hg2, hq2⟩
        · exact Or.inl ⟨A₁, List.mem_cons_of_mem _ h1, g₁, hg1, hq1⟩
        · exact Or.inr ⟨A₂, List.mem_cons_of_mem _ h2, g₂, hg2, hq2⟩

@[simp]
theorem depth_zipLayers (C₁ C₂ : LayeredCircuit Q) :
    LayeredCircuit.depth (zipLayers C₁ C₂) =
      max (LayeredCircuit.depth C₁) (LayeredCircuit.depth C₂) := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipLayers]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipLayers]
    | cons L₂ C₂ =>
      simp only [zipLayers, LayeredCircuit.depth_cons, ih]
      omega

private theorem isDisjointLayer_append [DecidableEq Q] {L₁ L₂ : GateLayer Q}
    (h₁ : IsDisjointLayer L₁) (h₂ : IsDisjointLayer L₂)
    (hdisj : ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    IsDisjointLayer (L₁ ++ L₂) := by
  rw [isDisjointLayer_iff] at h₁ h₂ ⊢
  exact List.pairwise_append.mpr ⟨h₁, h₂, hdisj⟩

theorem isValidLayeredCircuit_zipLayers [DecidableEq Q] {C₁ C₂ : LayeredCircuit Q}
    (h₁ : IsValidLayeredCircuit C₁) (h₂ : IsValidLayeredCircuit C₂)
    (hdisj : ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    IsValidLayeredCircuit (zipLayers C₁ C₂) := by
  induction C₁ generalizing C₂ with
  | nil => simpa [zipLayers] using h₂
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simpa [zipLayers] using h₁
    | cons L₂ C₂ =>
      rw [isValidLayeredCircuit_iff]
      intro L hL
      rw [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | hmem
      · exact isDisjointLayer_append
          ((isValidLayeredCircuit_iff _).mp h₁ L₁ (List.mem_cons_self ..))
          ((isValidLayeredCircuit_iff _).mp h₂ L₂ (List.mem_cons_self ..))
          (hdisj L₁ (List.mem_cons_self ..) L₂ (List.mem_cons_self ..))
      · have h1' : IsValidLayeredCircuit C₁ :=
          (isValidLayeredCircuit_iff _).mpr fun L' hL' ↦
            (isValidLayeredCircuit_iff _).mp h₁ L' (List.mem_cons_of_mem _ hL')
        have h2' : IsValidLayeredCircuit C₂ :=
          (isValidLayeredCircuit_iff _).mpr fun L' hL' ↦
            (isValidLayeredCircuit_iff _).mp h₂ L' (List.mem_cons_of_mem _ hL')
        exact (isValidLayeredCircuit_iff _).mp (ih h1' h2' fun A hA B hB ↦
          hdisj A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB)) L hmem

theorem isLocalLayeredCircuit_zipLayers {dist : Q → Q → ℕ} {r : ℕ} {C₁ C₂ : LayeredCircuit Q}
    (h₁ : IsLocalLayeredCircuit dist r C₁) (h₂ : IsLocalLayeredCircuit dist r C₂) :
    IsLocalLayeredCircuit dist r (zipLayers C₁ C₂) := by
  induction C₁ generalizing C₂ with
  | nil => simpa [zipLayers] using h₂
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simpa [zipLayers] using h₁
    | cons L₂ C₂ =>
      rw [isLocalLayeredCircuit_iff]
      intro L hL g hg q₁ q₂ hne U hEq
      rw [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | hmem
      · rcases List.mem_append.mp hg with hg1 | hg2
        · exact (isLocalLayeredCircuit_iff ..).mp h₁ L₁ (List.mem_cons_self ..) g hg1
            q₁ q₂ hne U hEq
        · exact (isLocalLayeredCircuit_iff ..).mp h₂ L₂ (List.mem_cons_self ..) g hg2
            q₁ q₂ hne U hEq
      · have h1' : IsLocalLayeredCircuit dist r C₁ :=
          (isLocalLayeredCircuit_iff ..).mpr fun L' hL' ↦
            (isLocalLayeredCircuit_iff ..).mp h₁ L' (List.mem_cons_of_mem _ hL')
        have h2' : IsLocalLayeredCircuit dist r C₂ :=
          (isLocalLayeredCircuit_iff ..).mpr fun L' hL' ↦
            (isLocalLayeredCircuit_iff ..).mp h₂ L' (List.mem_cons_of_mem _ hL')
        exact (isLocalLayeredCircuit_iff ..).mp (ih h1' h2') L hmem g hg q₁ q₂ hne U hEq

private theorem commute_gateLayer_of_disjoint [Fintype Q] [DecidableEq Q] {L₁ L₂ : GateLayer Q}
    (hdisj : ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    Commute L₁.matrix L₂.matrix := by
  induction L₁ with
  | nil => simp [Commute, SemiconjBy]
  | cons g₁ gs₁ ih₁ =>
    rw [GateLayer.matrix_cons]
    have hg : Commute g₁.matrix L₂.matrix := by
      have hmem : ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support :=
        fun g₂ hg₂ ↦ hdisj g₁ (List.mem_cons_self ..) g₂ hg₂
      clear ih₁ hdisj
      induction L₂ with
      | nil => simp [Commute, SemiconjBy]
      | cons g₂ gs₂ ih₂ =>
        rw [GateLayer.matrix_cons]
        exact (ih₂ fun g hg ↦ hmem g (List.mem_cons_of_mem _ hg)).mul_right
          (LocalGate.commute_of_disjoint (hmem g₂ (List.mem_cons_self ..)))
    exact (ih₁ fun g hg ↦ hdisj g (List.mem_cons_of_mem _ hg)).mul_left hg

private theorem commute_circuit_layer_of_disjoint [Fintype Q] [DecidableEq Q]
    {C : LayeredCircuit Q} {L : GateLayer Q}
    (hdisj : ∀ L' ∈ C, ∀ g₁ ∈ L', ∀ g₂ ∈ L, Disjoint g₁.support g₂.support) :
    Commute C.matrix L.matrix := by
  induction C with
  | nil => simp [Commute, SemiconjBy]
  | cons L' Ls ih =>
    rw [LayeredCircuit.matrix_cons]
    exact (ih fun A hA ↦ hdisj A (List.mem_cons_of_mem _ hA)).mul_left
      (commute_gateLayer_of_disjoint (hdisj L' (List.mem_cons_self ..)))

/-- When two circuits act on disjoint sets of qubits, `zipLayers C₁ C₂` implements the exact
product `C₂.matrix * C₁.matrix`. -/
theorem matrix_zipLayers_of_disjoint [Fintype Q] [DecidableEq Q] {C₁ C₂ : LayeredCircuit Q}
    (hdisj : ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support) :
    (zipLayers C₁ C₂).matrix = C₂.matrix * C₁.matrix := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipLayers]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipLayers]
    | cons L₂ C₂ =>
      rw [zipLayers, LayeredCircuit.matrix_cons, GateLayer.matrix_append,
        ih fun A hA B hB ↦ hdisj A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB),
        LayeredCircuit.matrix_cons, LayeredCircuit.matrix_cons]
      have hcomm : Commute (LayeredCircuit.matrix C₁) L₂.matrix :=
        commute_circuit_layer_of_disjoint fun A hA ↦
          hdisj A (List.mem_cons_of_mem _ hA) L₂ (List.mem_cons_self ..)
      calc LayeredCircuit.matrix C₂ * LayeredCircuit.matrix C₁ * (L₂.matrix * L₁.matrix)
          = LayeredCircuit.matrix C₂ * (LayeredCircuit.matrix C₁ * L₂.matrix) * L₁.matrix := by
            simp [Matrix.mul_assoc]
        _ = LayeredCircuit.matrix C₂ * (L₂.matrix * LayeredCircuit.matrix C₁) * L₁.matrix := by
            rw [hcomm.eq]
        _ = LayeredCircuit.matrix C₂ * L₂.matrix * (LayeredCircuit.matrix C₁ * L₁.matrix) := by
            simp [Matrix.mul_assoc]

/-- Cosine amplitude for splitting block size `m₁ + m₂` with target parity `p`. -/
noncomputable def splitCos (p : Bool) (m₁ m₂ : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (isingParityWeight p m₁ β * isingParityWeight false m₂ β /
    isingParityWeight p (m₁ + m₂) β)

/-- Sine amplitude for splitting block size `m₁ + m₂` with target parity `p`. -/
noncomputable def splitSin (p : Bool) (m₁ m₂ : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (isingParityWeight (!p) m₁ β * isingParityWeight true m₂ β /
    isingParityWeight p (m₁ + m₂) β)

/-- Rotation angle for the controlled `R_Y` gate in the 2-gate parity-split primitive. -/
noncomputable def splitAngle (p : Bool) (m₁ m₂ : ℕ) (β : ℝ) : ℝ :=
  Real.arctan (splitSin p m₁ m₂ β / splitCos p m₁ m₂ β)

private theorem splitCos_pos (p : Bool) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (β : ℝ) :
    0 < splitCos p m₁ m₂ β := by
  unfold splitCos
  refine Real.sqrt_pos.mpr (div_pos (mul_pos (isingParityWeight_pos p h₁ β)
    (isingParityWeight_pos false h₂ β)) (isingParityWeight_pos p (m := m₁ + m₂) (by omega) β))

private theorem splitSin_pos (p : Bool) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (β : ℝ) :
    0 < splitSin p m₁ m₂ β := by
  unfold splitSin
  refine Real.sqrt_pos.mpr (div_pos (mul_pos (isingParityWeight_pos (!p) h₁ β)
    (isingParityWeight_pos true h₂ β)) (isingParityWeight_pos p (m := m₁ + m₂) (by omega) β))

private theorem splitCos_sq_add_splitSin_sq (p : Bool) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂)
    (β : ℝ) :
    splitCos p m₁ m₂ β ^ 2 + splitSin p m₁ m₂ β ^ 2 = 1 := by
  have h1 := isingParityWeight_pos p h₁ β
  have h1' := isingParityWeight_pos (!p) h₁ β
  have h2f := isingParityWeight_pos false h₂ β
  have h2t := isingParityWeight_pos true h₂ β
  have hden := isingParityWeight_pos p (m := m₁ + m₂) (by omega) β
  rw [splitCos, splitSin, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
  have hrec := isingParityWeight_add p m₁ m₂ β
  have hnum : isingParityWeight p m₁ β * isingParityWeight false m₂ β +
      isingParityWeight (!p) m₁ β * isingParityWeight true m₂ β =
      isingParityWeight p (m₁ + m₂) β := by
    cases p
    · simpa using hrec.symm
    · rw [Bool.not_true] at hrec ⊢
      linarith
  rw [hnum, div_self hden.ne']

theorem cos_splitAngle (p : Bool) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (β : ℝ) :
    Real.cos (splitAngle p m₁ m₂ β) = splitCos p m₁ m₂ β := by
  have hc := splitCos_pos p h₁ h₂ β
  have hcs := splitCos_sq_add_splitSin_sq p h₁ h₂ β
  rw [splitAngle, Real.cos_arctan]
  have h1 : 1 + (splitSin p m₁ m₂ β / splitCos p m₁ m₂ β) ^ 2 = (splitCos p m₁ m₂ β ^ 2)⁻¹ := by
    field_simp [hc.ne']
    linarith
  rw [h1, Real.sqrt_inv, Real.sqrt_sq hc.le, one_div, inv_inv]

theorem sin_splitAngle (p : Bool) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (β : ℝ) :
    Real.sin (splitAngle p m₁ m₂ β) = splitSin p m₁ m₂ β := by
  have hc := splitCos_pos p h₁ h₂ β
  have hcs := splitCos_sq_add_splitSin_sq p h₁ h₂ β
  rw [splitAngle, Real.sin_arctan]
  have h1 : 1 + (splitSin p m₁ m₂ β / splitCos p m₁ m₂ β) ^ 2 = (splitCos p m₁ m₂ β ^ 2)⁻¹ := by
    field_simp [hc.ne']
    linarith
  rw [h1, Real.sqrt_inv, Real.sqrt_sq hc.le]
  field_simp [hc.ne']

/-- The 2-layer, 2-qubit parity-split primitive on distinct qubits `a ≠ b`:
Layer 1 applies `ctrlRYGate θ₀ θ₁` (control `a`, target `b`), Layer 2 applies `CX(b, a)`. -/
noncomputable def paritySplitStep (a b : Q) (hne : a ≠ b) (m₁ m₂ : ℕ) (β : ℝ) :
    LayeredCircuit Q :=
  [[LocalGate.two a b hne (ctrlRYGate (splitAngle false m₁ m₂ β) (splitAngle true m₁ m₂ β))],
   [cxGate b a hne.symm]]

theorem isValidLayeredCircuit_paritySplitStep [DecidableEq Q] (a b : Q) (hne : a ≠ b)
    (m₁ m₂ : ℕ) (β : ℝ) : IsValidLayeredCircuit (paritySplitStep a b hne m₁ m₂ β) := by
  rw [isValidLayeredCircuit_iff]
  intro L hL
  simp only [paritySplitStep, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> simp [isDisjointLayer_iff]

@[simp]
theorem depth_paritySplitStep (a b : Q) (hne : a ≠ b) (m₁ m₂ : ℕ) (β : ℝ) :
    LayeredCircuit.depth (paritySplitStep a b hne m₁ m₂ β) = 2 := by
  simp [paritySplitStep]

theorem isLocalLayeredCircuit_paritySplitStep {dist : Q → Q → ℕ} {r : ℕ}
    (hsym : ∀ x y, dist x y = dist y x) {a b : Q} (hne : a ≠ b) (hab : dist a b ≤ r)
    (m₁ m₂ : ℕ) (β : ℝ) :
    IsLocalLayeredCircuit dist r (paritySplitStep a b hne m₁ m₂ β) := by
  rw [isLocalLayeredCircuit_iff]
  intro L hL g hg q₁ q₂ _ U hEq
  simp only [paritySplitStep, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · rw [List.mem_singleton] at hg; subst hg; cases hEq; exact hab
  · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq
    rw [hsym]; exact hab

/-- Exact matrix entry of `paritySplitStep a b hne m₁ m₂ β` when input qubit `b` is `false`. -/
theorem paritySplitStep_matrix_apply_of_false [Fintype Q] [DecidableEq Q]
    (a b : Q) (hne : a ≠ b) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (β : ℝ)
    {y x : Q → Bool} (hxb : x b = false) :
    (paritySplitStep a b hne m₁ m₂ β).matrix y x =
      if (∀ j, j ≠ a → j ≠ b → y j = x j) ∧ y a + y b = x a then
        (Real.sqrt (isingParityWeight (y a) m₁ β * isingParityWeight (y b) m₂ β /
          isingParityWeight (x a) (m₁ + m₂) β) : ℂ)
      else 0 := by
  let g1 : LocalGate Q :=
    LocalGate.two a b hne (ctrlRYGate (splitAngle false m₁ m₂ β) (splitAngle true m₁ m₂ β))
  let g2 : LocalGate Q := cxGate b a hne.symm
  have hmat : (paritySplitStep a b hne m₁ m₂ β).matrix = g2.matrix * g1.matrix := by
    simp [paritySplitStep, g1, g2]
  rw [hmat, Matrix.mul_apply]
  let w₀ : Q → Bool := cxPerm b a hne.symm y
  rw [Finset.sum_eq_single w₀
    (fun w _ hw ↦ by
      have hne' : y ≠ cxPerm b a hne.symm w := fun heq ↦ hw (by
        rw [← cxPerm_involutive hne.symm w, ← heq])
      rw [cxGate_matrix_apply b a hne.symm y w,
        ite_eq_right_of_eq_false _ _ (eq_false hne'), zero_mul])
    (by simp)]
  rw [cxGate_matrix_apply b a hne.symm y w₀,
    ite_eq_left_of_eq_true _ _ (eq_true (cxPerm_involutive hne.symm y).symm), one_mul]
  rw [LocalGate.matrix_two_apply]
  have hw₀_out : ∀ j, j ≠ a → j ≠ b → w₀ j = y j := fun j hja _ ↦ by
    simp [w₀, cxPerm_apply, Function.update_of_ne hja]
  have hw₀_a : w₀ a = y a + y b := by
    simp only [w₀, cxPerm_apply, Function.update_self]; rfl
  have hw₀_b : w₀ b = y b := by
    simp [w₀, cxPerm_apply, Function.update_of_ne hne.symm]
  have hout_iff : (∀ j, j ≠ a → j ≠ b → w₀ j = x j) ↔ (∀ j, j ≠ a → j ≠ b → y j = x j) :=
    forall_congr' fun j ↦ imp_congr_right fun hja ↦ imp_congr_right fun hjb ↦ by
      rw [hw₀_out j hja hjb]
  by_cases hout : ∀ j, j ≠ a → j ≠ b → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hout_iff.mpr hout)), ctrlRYGate_apply]
    simp only [↓reduceIte, hw₀_a, hw₀_b, hxb, show (1 : Fin 2) ≠ 0 by decide]
    by_cases hpar : y a + y b = x a
    · have hcond : (∀ j, j ≠ a → j ≠ b → y j = x j) ∧ y a + y b = x a := ⟨hout, hpar⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpar),
        ite_eq_left_of_eq_true _ _ (eq_true hcond), ryGate_apply]
      cases hyb : y b
      · have hya : y a = x a := by rw [← hpar, hyb]; cases y a <;> decide
        simp only [↓reduceIte, hya]
        cases hxa : x a
        · simp only [Bool.false_eq_true, ↓reduceIte, cos_splitAngle false h₁ h₂ β, splitCos]
        · simp only [↓reduceIte, cos_splitAngle true h₁ h₂ β, splitCos]
      · have hya : y a = !(x a) := by rw [← hpar, hyb]; cases y a <;> decide
        simp only [Bool.true_eq_false, ↓reduceIte, hya]
        cases hxa : x a
        · simp only [Bool.false_eq_true, ↓reduceIte, sin_splitAngle false h₁ h₂ β, splitSin]
        · simp only [↓reduceIte, sin_splitAngle true h₁ h₂ β, splitSin]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpar),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hpar h.2))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hout_iff.mp hout)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hout h.1))]

/-- Master composition lemma for recursive parity-splitting: if `C₁` prepares `parityState m₁ p β`
from `|p⟩_0 |0⟩_{>0}` and `C₂` prepares `parityState m₂ p β` from `|p⟩_0 |0⟩_{>0}`, then splitting
`(f₁ 0, f₂ 0)` followed by running `C₁` on `f₁` and `C₂` on `f₂` in parallel prepares
`parityState (m₁ + m₂) p β` on `Fin (m₁ + m₂)`. -/
theorem paritySplit_compose {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (β : ℝ)
    {C₁ : LayeredCircuit (Fin m₁)} {C₂ : LayeredCircuit (Fin m₂)}
    (hC₁ : ∀ (p : Bool) (u : Fin m₁ → Bool),
      C₁.matrix u (Pi.single ⟨0, by omega⟩ p) = (parityState m₁ p β).ofLp u)
    (hC₂ : ∀ (p : Bool) (v : Fin m₂ → Bool),
      C₂.matrix v (Pi.single ⟨0, by omega⟩ p) = (parityState m₂ p β).ofLp v) :
    let f₁ : Fin m₁ ↪ Fin (m₁ + m₂) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩
    let f₂ : Fin m₂ ↪ Fin (m₁ + m₂) :=
      ⟨fun j ↦ ⟨m₁ + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have := congr_arg Fin.val h; dsimp at this; omega)⟩
    let hne : (⟨0, by omega⟩ : Fin (m₁ + m₂)) ≠ ⟨m₁, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    let C : LayeredCircuit (Fin (m₁ + m₂)) :=
      paritySplitStep ⟨0, by omega⟩ ⟨m₁, by omega⟩ hne m₁ m₂ β ++
        zipLayers (LayeredCircuit.embed f₁ C₁) (LayeredCircuit.embed f₂ C₂)
    ∀ (p : Bool) (y : Fin (m₁ + m₂) → Bool),
      C.matrix y (Pi.single ⟨0, by omega⟩ p) = (parityState (m₁ + m₂) p β).ofLp y := by
  intro f₁ f₂ hne C p y
  have hf₁ : ∀ i : Fin m₁, (f₁ i).1 = i.1 := fun _ ↦ rfl
  have hf₂ : ∀ j : Fin m₂, (f₂ j).1 = m₁ + j.1 := fun _ ↦ rfl
  have hdisj := disjoint_support_embed f₁ f₂
    (fun a b hab ↦ by
      have hval := congr_arg Fin.val hab; rw [hf₁, hf₂] at hval; omega)
    C₁ C₂
  have hmat : C.matrix =
      (LayeredCircuit.embed f₂ C₂).matrix * (LayeredCircuit.embed f₁ C₁).matrix *
        (paritySplitStep ⟨0, by omega⟩ ⟨m₁, by omega⟩ hne m₁ m₂ β).matrix := by
    rw [LayeredCircuit.matrix_append, matrix_zipLayers_of_disjoint hdisj]
  let e₀ : Fin (m₁ + m₂) → Bool := Pi.single ⟨0, by omega⟩ p
  have he₀_a : e₀ ⟨0, by omega⟩ = p := Pi.single_eq_same (M := fun _ ↦ Bool) _ p
  have he₀_b : e₀ ⟨m₁, by omega⟩ = false :=
    Pi.single_eq_of_ne (M := fun _ ↦ Bool) hne.symm p
  have he₀_out : ∀ j : Fin (m₁ + m₂), j ≠ ⟨0, by omega⟩ → j ≠ ⟨m₁, by omega⟩ → e₀ j = false :=
    fun j hj _ ↦ Pi.single_eq_of_ne (M := fun _ ↦ Bool) hj p
  let p₁ : Bool := ∑ i : Fin m₁, y (f₁ i)
  let p₂ : Bool := ∑ j : Fin m₂, y (f₂ j)
  let w₀ : Fin (m₁ + m₂) → Bool := fun q ↦
    if q = ⟨0, by omega⟩ then p₁ else if q = ⟨m₁, by omega⟩ then p₂ else false
  have hpar_split : ∑ q : Fin (m₁ + m₂), y q = p₁ + p₂ := by
    rw [Fin.sum_univ_add]
    exact congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ congr_arg y (Fin.ext (by simp [Fin.castAdd, hf₁])))
      (Finset.sum_congr rfl fun j _ ↦ congr_arg y (Fin.ext (by simp [Fin.natAdd, hf₂])))
  have hsign_split : ∑ q : Fin (m₁ + m₂), signVal (y q) =
      (∑ i : Fin m₁, signVal (y (f₁ i))) + (∑ j : Fin m₂, signVal (y (f₂ j))) := by
    rw [Fin.sum_univ_add]
    exact congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦
        congr_arg (fun q ↦ signVal (y q)) (Fin.ext (by simp [Fin.castAdd, hf₁])))
      (Finset.sum_congr rfl fun j _ ↦
        congr_arg (fun q ↦ signVal (y q)) (Fin.ext (by simp [Fin.natAdd, hf₂])))
  have hpar_prod : ∀ w : Fin (m₁ + m₂) → Bool,
      ((LayeredCircuit.embed f₂ C₂).matrix * (LayeredCircuit.embed f₁ C₁).matrix) y w =
        C₁.matrix (y ∘ f₁) (w ∘ f₁) * C₂.matrix (y ∘ f₂) (w ∘ f₂) := by
    intro w
    let u₀ : Fin (m₁ + m₂) → Bool := fun q ↦ if q.1 < m₁ then y q else w q
    rw [Matrix.mul_apply, Finset.sum_eq_single u₀
      (fun u _ hu ↦ by
        rw [LayeredCircuit.embed_matrix_apply f₂, LayeredCircuit.embed_matrix_apply f₁]
        by_cases hA : ∀ q : Fin (m₁ + m₂), (∀ j, f₂ j ≠ q) → y q = u q
        · have hB : ¬ ∀ q : Fin (m₁ + m₂), (∀ i, f₁ i ≠ q) → u q = w q := by
            intro hB; apply hu; funext q
            by_cases hlt : q.1 < m₁
            · simp only [u₀, hlt, ↓reduceIte]
              exact (hA q (fun j hj ↦ by
                have := congr_arg Fin.val hj; rw [hf₂] at this; omega)).symm
            · simp only [u₀, hlt, ↓reduceIte]
              exact hB q (fun i hi ↦ by
                have := congr_arg Fin.val hi; rw [hf₁] at this; omega)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hB), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), zero_mul])
      (by simp)]
    rw [LayeredCircuit.embed_matrix_apply f₂, LayeredCircuit.embed_matrix_apply f₁]
    have hA : ∀ q : Fin (m₁ + m₂), (∀ j, f₂ j ≠ q) → y q = u₀ q := fun q hq ↦ by
      have hlt : q.1 < m₁ := by
        by_contra hge
        exact hq ⟨q.1 - m₁, by omega⟩ (Fin.ext (by rw [hf₂]; dsimp; omega))
      simp [u₀, hlt]
    have hB : ∀ q : Fin (m₁ + m₂), (∀ i, f₁ i ≠ q) → u₀ q = w q := fun q hq ↦ by
      have hge : ¬ q.1 < m₁ := fun hlt ↦ hq ⟨q.1, hlt⟩ (Fin.ext (by rw [hf₁]))
      simp [u₀, hge]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB), mul_comm]
    have hu₁ : u₀ ∘ f₁ = y ∘ f₁ := funext fun i ↦ by
      change u₀ (f₁ i) = y (f₁ i); simp [u₀, hf₁]
    have hu₂ : u₀ ∘ f₂ = w ∘ f₂ := funext fun j ↦ by
      change u₀ (f₂ j) = w (f₂ j); simp [u₀, hf₂]
    rw [hu₁, hu₂]
  rw [hmat, Matrix.mul_apply]
  have hf1_0 : f₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (hf₁ _)
  have hf2_0 : f₂ ⟨0, by omega⟩ = ⟨m₁, by omega⟩ := Fin.ext (by rw [hf₂]; simp)
  have hzero : ∀ w : Fin (m₁ + m₂) → Bool, w ≠ w₀ →
      ((LayeredCircuit.embed f₂ C₂).matrix * (LayeredCircuit.embed f₁ C₁).matrix) y w *
        (paritySplitStep ⟨0, by omega⟩ ⟨m₁, by omega⟩ hne m₁ m₂ β).matrix w e₀ = 0 := by
    intro w hww₀
    rw [hpar_prod w, paritySplitStep_matrix_apply_of_false _ _ hne h₁ h₂ β he₀_b]
    by_cases hcond : (∀ j, j ≠ ⟨0, by omega⟩ → j ≠ ⟨m₁, by omega⟩ → w j = e₀ j) ∧
        w ⟨0, by omega⟩ + w ⟨m₁, by omega⟩ = e₀ ⟨0, by omega⟩
    · have hw1 : w ∘ f₁ = Pi.single ⟨0, by omega⟩ (w ⟨0, by omega⟩) := by
        funext i; by_cases hi : i = ⟨0, by omega⟩
        · subst hi
          rw [Function.comp_apply, hf1_0, Pi.single_eq_same (M := fun _ ↦ Bool)]
        · have hj1 : f₁ i ≠ ⟨0, by omega⟩ := fun h ↦
            hi (Fin.ext (by have := congr_arg Fin.val h; rw [hf₁] at this; exact this))
          have hj2 : f₁ i ≠ ⟨m₁, by omega⟩ := fun h ↦ by
            have := congr_arg Fin.val h; rw [hf₁] at this; dsimp at this; omega
          rw [Function.comp_apply, hcond.1 (f₁ i) hj1 hj2, he₀_out (f₁ i) hj1 hj2,
            Pi.single_eq_of_ne (M := fun _ ↦ Bool) hi]
          rfl
      have hw2 : w ∘ f₂ = Pi.single ⟨0, by omega⟩ (w ⟨m₁, by omega⟩) := by
        funext j; by_cases hj : j = ⟨0, by omega⟩
        · subst hj
          rw [Function.comp_apply, hf2_0, Pi.single_eq_same (M := fun _ ↦ Bool)]
        · have hj1 : f₂ j ≠ ⟨0, by omega⟩ := fun h ↦ by
            have := congr_arg Fin.val h; rw [hf₂] at this; change m₁ + j.1 = 0 at this; omega
          have hj2 : f₂ j ≠ ⟨m₁, by omega⟩ := fun h ↦
            hj (Fin.ext (by
              have hval : m₁ + j.1 = m₁ := congr_arg Fin.val h
              change j.1 = 0; omega))
          rw [Function.comp_apply, hcond.1 (f₂ j) hj1 hj2, he₀_out (f₂ j) hj1 hj2,
            Pi.single_eq_of_ne (M := fun _ ↦ Bool) hj]
          rfl
      rw [hw1, hw2, hC₁, hC₂, parityState_apply, parityState_apply]
      have hdiff : w ⟨0, by omega⟩ ≠ p₁ ∨ w ⟨m₁, by omega⟩ ≠ p₂ := by
        by_contra hboth; push Not at hboth
        apply hww₀; funext q
        by_cases hq1 : q = ⟨0, by omega⟩
        · subst hq1; simp [w₀, hboth.1]
        · by_cases hq2 : q = ⟨m₁, by omega⟩
          · subst hq2; simp [w₀, hq1, hboth.2]
          · simp [w₀, hq1, hq2, hcond.1 q hq1 hq2, he₀_out q hq1 hq2]
      rcases hdiff with h1ne | h2ne
      · have : p₁ ≠ w ⟨0, by omega⟩ := h1ne.symm
        change (if p₁ = w ⟨0, by omega⟩ then _ else 0) * _ * _ = 0
        rw [ite_eq_right_of_eq_false _ _ (eq_false this), zero_mul, zero_mul]
      · have : p₂ ≠ w ⟨m₁, by omega⟩ := h2ne.symm
        change _ * (if p₂ = w ⟨m₁, by omega⟩ then _ else 0) * _ = 0
        rw [ite_eq_right_of_eq_false _ _ (eq_false this), mul_zero, zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), mul_zero]
  rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ hzero w hw) (by simp)]
  rw [hpar_prod w₀, paritySplitStep_matrix_apply_of_false _ _ hne h₁ h₂ β he₀_b]
  have hw₀_out : ∀ j, j ≠ ⟨0, by omega⟩ → j ≠ ⟨m₁, by omega⟩ → w₀ j = e₀ j := fun j h1 h2 ↦ by
    simp [w₀, h1, h2, he₀_out j h1 h2]
  have hw₀_a : w₀ ⟨0, by omega⟩ = p₁ := by simp [w₀]
  have hw₀_b : w₀ ⟨m₁, by omega⟩ = p₂ := by simp [w₀, hne.symm]
  have hw₀_f1 : w₀ ∘ f₁ = Pi.single ⟨0, by omega⟩ p₁ := by
    funext i; by_cases hi : i = ⟨0, by omega⟩
    · subst hi; rw [Function.comp_apply, hf1_0, hw₀_a, Pi.single_eq_same (M := fun _ ↦ Bool)]
    · have hj1 : f₁ i ≠ ⟨0, by omega⟩ := fun h ↦
        hi (Fin.ext (by have := congr_arg Fin.val h; rw [hf₁] at this; exact this))
      have hj2 : f₁ i ≠ ⟨m₁, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; rw [hf₁] at this; dsimp at this; omega
      simp [w₀, hj1, hj2, Pi.single_eq_of_ne (M := fun _ ↦ Bool) hi]; rfl
  have hw₀_f2 : w₀ ∘ f₂ = Pi.single ⟨0, by omega⟩ p₂ := by
    funext j; by_cases hj : j = ⟨0, by omega⟩
    · subst hj; rw [Function.comp_apply, hf2_0, hw₀_b, Pi.single_eq_same (M := fun _ ↦ Bool)]
    · have hj1 : f₂ j ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; rw [hf₂] at this; change m₁ + j.1 = 0 at this; omega
      have hj2 : f₂ j ≠ ⟨m₁, by omega⟩ := fun h ↦
        hj (Fin.ext (by
          have hval : m₁ + j.1 = m₁ := congr_arg Fin.val h
          change j.1 = 0; omega))
      simp [w₀, hj1, hj2, Pi.single_eq_of_ne (M := fun _ ↦ Bool) hj]; rfl
  rw [hw₀_f1, hw₀_f2, hC₁, hC₂, parityState_apply, parityState_apply, parityState_apply,
    hpar_split, hw₀_a, hw₀_b, he₀_a]
  have hp1 : ∑ i : Fin m₁, (y ∘ f₁) i = p₁ := rfl
  have hp2 : ∑ j : Fin m₂, (y ∘ f₂) j = p₂ := rfl
  by_cases hpar : p₁ + p₂ = p
  · simp only [hp1, hp2, hpar, and_true, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw₀_out)]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hW1 := isingParityWeight_pos p₁ h₁ β
    have hW2 := isingParityWeight_pos p₂ h₂ β
    have hWp := isingParityWeight_pos p (m := m₁ + m₂) (by omega) β
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hsign_split, mul_add, Real.exp_add]
    field_simp [hW1.ne', hW2.ne', hWp.ne']
    rfl
  · simp only [hpar, and_false, ↓reduceIte, mul_zero]

end ParallelZipAndSplit

section BalancedAndLineSamplers

/-- Logarithmic-depth balanced binary-tree parity-split circuit on `Fin n` preparing
`parityState n p β` from `|p⟩_0 |0⟩_{>0}` (`depth ≤ 2 * Nat.clog 2 n`). -/
noncomputable def balancedParitySplitCircuit : (n : ℕ) → ℝ → LayeredCircuit (Fin n)
  | n, β =>
    if h : n < 2 then []
    else
      let m₁ := n / 2
      let m₂ := n - m₁
      let f₁ : Fin m₁ ↪ Fin n :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab)⟩
      let f₂ : Fin m₂ ↪ Fin n :=
        ⟨fun j ↦ ⟨m₁ + j.1, by omega⟩, fun a b hab ↦ Fin.ext (by
          have := congr_arg Fin.val hab; dsimp at this; omega)⟩
      let hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨m₁, by omega⟩ := fun heq ↦ by
        have := congr_arg Fin.val heq; dsimp at this; omega
      paritySplitStep ⟨0, by omega⟩ ⟨m₁, by omega⟩ hne m₁ m₂ β ++
        zipLayers (LayeredCircuit.embed f₁ (balancedParitySplitCircuit m₁ β))
          (LayeredCircuit.embed f₂ (balancedParitySplitCircuit m₂ β))
termination_by n _ => n

theorem isValidLayeredCircuit_balancedParitySplitCircuit (n : ℕ) (β : ℝ) :
    IsValidLayeredCircuit (balancedParitySplitCircuit n β) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [balancedParitySplitCircuit]
    split_ifs with h
    · rw [isValidLayeredCircuit_iff]; intro _ hL; cases hL
    · refine IsValidLayeredCircuit.append (isValidLayeredCircuit_paritySplitStep ..)
        (isValidLayeredCircuit_zipLayers ((ih (n / 2) (by omega)).embed _)
          ((ih (n - n / 2) (by omega)).embed _) ?_)
      exact disjoint_support_embed _ _
        (fun a b hab ↦ by
          have hval : a.1 = n / 2 + b.1 := congr_arg Fin.val hab
          omega) _ _

theorem depth_balancedParitySplitCircuit_le (n : ℕ) (β : ℝ) :
    (balancedParitySplitCircuit n β).depth ≤ 2 * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [balancedParitySplitCircuit]
    split_ifs with h
    · simp
    · simp only [LayeredCircuit.depth_append, depth_paritySplitStep, depth_zipLayers,
        LayeredCircuit.depth_embed]
      have h1 := ih (n / 2) (by omega)
      have h2 := ih (n - n / 2) (by omega)
      have hclog1 : Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n := by
        conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      have hclog2 : Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
        conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      omega

theorem balancedParitySplitCircuit_matrix_single {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (p : Bool)
    (y : Fin n → Bool) :
    (balancedParitySplitCircuit n β).matrix y (Pi.single ⟨0, by omega⟩ p) =
      (parityState n p β).ofLp y := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rw [balancedParitySplitCircuit]
    split_ifs with h
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [LayeredCircuit.matrix_nil, Matrix.one_apply, parityState_one_eq_ket, ket_apply]
      have hsingle : (Pi.single (⟨0, by omega⟩ : Fin 1) p : Fin 1 → Bool) = fun _ ↦ p := by
        funext i; fin_cases i; exact Pi.single_eq_same (M := fun _ ↦ Bool) _ p
      rw [hsingle]
    · let m₁ := n / 2
      let m₂ := n - m₁
      have hm : m₁ + m₂ = n := by omega
      have hcomp := paritySplit_compose (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) β
        (fun q u ↦ ih m₁ (by omega) (by omega) q u)
        (fun q v ↦ ih m₂ (by omega) (by omega) q v)
      have hcast : ∀ (n' : ℕ) (heq : m₁ + m₂ = n') (y' : Fin n' → Bool),
          let f₁ : Fin m₁ ↪ Fin n' :=
            ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩
          let f₂ : Fin m₂ ↪ Fin n' :=
            ⟨fun j ↦ ⟨m₁ + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
              have := congr_arg Fin.val h; dsimp at this; omega)⟩
          let hne : (⟨0, by omega⟩ : Fin n') ≠ ⟨m₁, by omega⟩ := fun h ↦ by
            have := congr_arg Fin.val h; dsimp at this; omega
          (paritySplitStep (⟨0, by omega⟩ : Fin n') (⟨m₁, by omega⟩ : Fin n') hne m₁ m₂ β ++
            zipLayers (LayeredCircuit.embed f₁ (balancedParitySplitCircuit m₁ β))
              (LayeredCircuit.embed f₂ (balancedParitySplitCircuit m₂ β))).matrix
            y' (Pi.single ⟨0, by omega⟩ p) = (parityState n' p β).ofLp y' := by
        intro n' heq
        subst heq
        exact hcomp p
      exact hcast n hm y

/-- Applying `balancedParitySplitCircuit n β` to `zeroState (Fin n)` prepares the exact
even-parity coherent Ising state `parityState n false β`. -/
theorem balancedParitySplitCircuit_apply_zeroState {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    unitaryEquiv (balancedParitySplitCircuit n β).unitary (zeroState (Fin n)) =
      parityState n false β := by
  ext y
  rw [unitaryEquiv_apply_ofLp, LayeredCircuit.coe_unitary]
  rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)
    (fun x _ hx ↦ by rw [zeroState_apply, ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero])
    (by simp)]
  rw [zeroState_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have h0 : (fun _ : Fin n ↦ false) = Pi.single (⟨0, by omega⟩ : Fin n) false := by
    funext i; by_cases hi : i = ⟨0, by omega⟩
    · subst hi; exact (Pi.single_eq_same (M := fun _ ↦ Bool) _ false).symm
    · exact (Pi.single_eq_of_ne (M := fun _ ↦ Bool) hi false).symm
  rw [h0]
  exact balancedParitySplitCircuit_matrix_single hn β false y

/-- Nearest-neighbor 1D chain parity-split circuit on `Fin m` (depth `2 * (m - 1)`, all 2-qubit
gates act on adjacent indices `(i, i + 1)`). -/
noncomputable def lineParitySplitCircuit : (m : ℕ) → ℝ → LayeredCircuit (Fin m)
  | 0, _ => []
  | 1, _ => []
  | k + 2, β =>
    let f₂ : Fin (k + 1) ↪ Fin (k + 2) :=
      ⟨Fin.succ, Fin.succ_injective _⟩
    let hne : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := fun h ↦ by
      simp only [Fin.ext_iff] at h; omega
    paritySplitStep ⟨0, by omega⟩ ⟨1, by omega⟩ hne 1 (k + 1) β ++
      LayeredCircuit.embed f₂ (lineParitySplitCircuit (k + 1) β)

theorem isValidLayeredCircuit_lineParitySplitCircuit (m : ℕ) (β : ℝ) :
    IsValidLayeredCircuit (lineParitySplitCircuit m β) := by
  induction m with
  | zero => rw [lineParitySplitCircuit, isValidLayeredCircuit_iff]; intro _ h; cases h
  | succ m ih =>
    cases m with
    | zero => rw [lineParitySplitCircuit, isValidLayeredCircuit_iff]; intro _ h; cases h
    | succ k =>
      exact IsValidLayeredCircuit.append (isValidLayeredCircuit_paritySplitStep ..)
        (ih.embed _)

theorem depth_lineParitySplitCircuit (m : ℕ) (β : ℝ) :
    (lineParitySplitCircuit m β).depth = 2 * (m - 1) := by
  induction m with
  | zero => simp [lineParitySplitCircuit]
  | succ m ih =>
    cases m with
    | zero => simp [lineParitySplitCircuit]
    | succ k =>
      rw [lineParitySplitCircuit, LayeredCircuit.depth_append, depth_paritySplitStep,
        LayeredCircuit.depth_embed, ih]
      omega

theorem isLocalLayeredCircuit_lineParitySplitCircuit (m : ℕ) (β : ℝ) :
    IsLocalLayeredCircuit (fun a b : Fin m ↦ Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ))) 1
      (lineParitySplitCircuit m β) := by
  induction m with
  | zero => rw [lineParitySplitCircuit, isLocalLayeredCircuit_iff]; intro _ h; cases h
  | succ m ih =>
    cases m with
    | zero => rw [lineParitySplitCircuit, isLocalLayeredCircuit_iff]; intro _ h; cases h
    | succ k =>
      refine IsLocalLayeredCircuit.append
        (isLocalLayeredCircuit_paritySplitStep (fun a b ↦ by
          rw [← Int.natAbs_neg]; congr 1; ring) _
          (by change Int.natAbs ((0 : ℤ) - (1 : ℤ)) ≤ 1; decide) _ _ _)
        (ih.embed _ fun a b hab ↦ by simpa [Fin.val_succ] using hab)

theorem lineParitySplitCircuit_matrix_single {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (p : Bool)
    (y : Fin m → Bool) :
    (lineParitySplitCircuit m β).matrix y (Pi.single ⟨0, by omega⟩ p) =
      (parityState m p β).ofLp y := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [lineParitySplitCircuit, LayeredCircuit.matrix_nil, Matrix.one_apply,
        parityState_one_eq_ket, ket_apply]
      have hsingle : (Pi.single (⟨0, by omega⟩ : Fin 1) p : Fin 1 → Bool) = fun _ ↦ p := by
        funext i; fin_cases i; exact Pi.single_eq_same (M := fun _ ↦ Bool) _ p
      rw [hsingle]
    | succ k =>
      have hcomp := paritySplit_compose (m₁ := 1) (m₂ := k + 1) le_rfl (by omega) β
        (C₁ := []) (C₂ := lineParitySplitCircuit (k + 1) β)
        (fun q u ↦ by
          rw [LayeredCircuit.matrix_nil, Matrix.one_apply, parityState_one_eq_ket, ket_apply]
          have hs : (Pi.single (⟨0, by omega⟩ : Fin 1) q : Fin 1 → Bool) = fun _ ↦ q := by
            funext i; fin_cases i; exact Pi.single_eq_same (M := fun _ ↦ Bool) _ q
          rw [hs])
        (fun q v ↦ ih (by omega) q v)
      have hcast : ∀ (n' : ℕ) (heq : 1 + (k + 1) = n') (y' : Fin n' → Bool),
          let f₂ : Fin (k + 1) ↪ Fin n' :=
            ⟨fun j ↦ ⟨1 + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
              have := congr_arg Fin.val h; dsimp at this; omega)⟩
          let hne : (⟨0, by omega⟩ : Fin n') ≠ ⟨1, by omega⟩ := fun h ↦ by
            simp only [Fin.ext_iff] at h; omega
          (paritySplitStep (⟨0, by omega⟩ : Fin n') (⟨1, by omega⟩ : Fin n') hne 1 (k + 1) β ++
            LayeredCircuit.embed f₂ (lineParitySplitCircuit (k + 1) β)).matrix
            y' (Pi.single ⟨0, by omega⟩ p) = (parityState n' p β).ofLp y' := by
        intro n' heq
        subst heq
        simpa [zipLayers_nil_left, LayeredCircuit.embed_nil] using hcomp p
      have heq_emb : (⟨Fin.succ, Fin.succ_injective _⟩ : Fin (k + 1) ↪ Fin (k + 2)) =
          ⟨fun j ↦ ⟨1 + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
            have := congr_arg Fin.val h; dsimp at this; omega)⟩ := by
        ext j; change j.1 + 1 = 1 + j.1; omega
      rw [lineParitySplitCircuit, heq_emb]
      exact hcast (k + 2) (by omega) y

/-- Manhattan distance on the `L × L` grid `Fin L × Fin L`. -/
def gridManhattanDist {L : ℕ} (a b : Fin L × Fin L) : ℕ :=
  Int.natAbs ((a.1.1 : ℤ) - (b.1.1 : ℤ)) + Int.natAbs ((a.2.1 : ℤ) - (b.2.1 : ℤ))

theorem gridManhattanDist_eq {L : ℕ} (a b : Fin L × Fin L) :
    gridManhattanDist a b =
      Int.natAbs ((a.1.1 : ℤ) - (b.1.1 : ℤ)) + Int.natAbs ((a.2.1 : ℤ) - (b.2.1 : ℤ)) := by
  rfl

theorem gridManhattanDist_symm {L : ℕ} (a b : Fin L × Fin L) :
    gridManhattanDist a b = gridManhattanDist b a := by
  simp only [gridManhattanDist]
  rw [← Int.natAbs_neg ((a.1.1 : ℤ) - b.1.1), ← Int.natAbs_neg ((a.2.1 : ℤ) - b.2.1)]
  congr 1 <;> congr 1 <;> ring

end BalancedAndLineSamplers

section HadamardSamplingAndTheorem3

/-- Sum of `exp(-β * parityCheckEnergy S y)` over all bitstrings `y : Q → Bool`, where
`S = Finset.univ.erase q_free`, equals `2 * isingParityWeight false (Fintype.card Q) β`. -/
theorem sum_exp_parityCheckEnergy_erase {Q : Type*} [Fintype Q] [DecidableEq Q]
    (q_free : Q) (β : ℝ) :
    let S : Finset Q := Finset.univ.erase q_free
    ∑ y : Q → Bool, Real.exp (-β * parityCheckEnergy S y) =
      2 * isingParityWeight false (Fintype.card Q) β := by
  intro S
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have hW : isingParityWeight false (Fintype.card Q) β =
      ∑ z ∈ (Finset.univ : Finset (Q → Bool)).filter (fun z ↦ ∑ q : Q, z q = false),
        Real.exp (β * ∑ q : Q, signVal (z q)) := by
    unfold isingParityWeight
    refine (Finset.sum_nbij (fun z : Q → Bool ↦ z ∘ e.symm) ?_ ?_ ?_ ?_).symm
    · intro z hz
      have hzf := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.sum_comp e.symm] using hzf
    · intro z₁ _ z₂ _ h
      funext q
      have := congr_fun h (e q)
      simpa using this
    · intro x hx
      have hxf := (Finset.mem_filter.mp hx).2
      refine ⟨x ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change ∑ q : Q, x (e q) = false
        rw [Equiv.sum_comp e x]
        exact hxf
      · funext i; simp
    · intro z _
      congr 2
      exact (Equiv.sum_comp e.symm (fun q ↦ signVal (z q))).symm
  rw [hW]
  have hsplit : ∑ y : Q → Bool, Real.exp (-β * parityCheckEnergy S y) =
      (∑ y ∈ (Finset.univ : Finset (Q → Bool)).filter (fun y ↦ y q_free = false),
          Real.exp (-β * parityCheckEnergy S y)) +
        (∑ y ∈ (Finset.univ : Finset (Q → Bool)).filter (fun y ↦ y q_free = true),
          Real.exp (-β * parityCheckEnergy S y)) := by
    have heq : (Finset.univ : Finset (Q → Bool)).filter (fun y ↦ y q_free = true) =
        (Finset.univ : Finset (Q → Bool)).filter (fun y ↦ ¬ y q_free = false) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases y q_free <;> decide
    rw [heq, Finset.sum_filter_add_sum_filter_not]
  have hbranch : ∀ b : Bool,
      ∑ y ∈ (Finset.univ : Finset (Q → Bool)).filter (fun y ↦ y q_free = b),
          Real.exp (-β * parityCheckEnergy S y) =
        ∑ z ∈ (Finset.univ : Finset (Q → Bool)).filter (fun z ↦ ∑ q : Q, z q = false),
          Real.exp (β * ∑ q : Q, signVal (z q)) := by
    intro b
    refine Finset.sum_nbij'
      (fun y ↦ Function.update y q_free (∑ q ∈ S, y q))
      (fun z ↦ Function.update z q_free b)
      ?_ ?_ ?_ ?_ ?_
    · intro y _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q_free)]
      simp only [Function.update_self]
      have hS : ∑ q ∈ S, Function.update y q_free (∑ r ∈ S, y r) q = ∑ q ∈ S, y q :=
        Finset.sum_congr rfl fun q hq ↦ Function.update_of_ne (Finset.mem_erase.mp hq).1 _ _
      change (∑ q ∈ S, y q) + ∑ q ∈ S, Function.update y q_free (∑ r ∈ S, y r) q = false
      rw [hS]; cases (∑ q ∈ S, y q) <;> decide
    · intro z _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro y hy
      have hyb := (Finset.mem_filter.mp hy).2
      funext q; by_cases hq : q = q_free
      · rw [hq]; simp [hyb]
      · simp [Function.update_of_ne hq]
    · intro z hz
      have hzf := (Finset.mem_filter.mp hz).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q_free)] at hzf
      have hz_eq : z q_free = ∑ q ∈ S, z q := by
        cases h1 : z q_free <;> cases h2 : ∑ q ∈ S, z q <;> simp_all [S]
      funext q; by_cases hq : q = q_free
      · rw [hq]
        simp only [Function.update_self]
        have hS : ∑ r ∈ S, Function.update z q_free b r = ∑ r ∈ S, z r :=
          Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
        rw [hS, ← hz_eq]
      · simp [Function.update_of_ne hq]
    · intro y _
      rw [parityCheckEnergy_eq, maskOfFinset_dotProduct]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q_free)]
      have hS : ∑ q ∈ S, signVal (Function.update y q_free (∑ r ∈ S, y r) q) =
          ∑ q ∈ S, signVal (y q) :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
      change -β * (-(∑ q ∈ S, signVal (y q)) - signVal (∑ q ∈ S, y q)) =
        β * (signVal (Function.update y q_free (∑ r ∈ S, y r) q_free) +
          ∑ q ∈ S, signVal (Function.update y q_free (∑ r ∈ S, y r) q))
      rw [Function.update_self, hS]; ring
  rw [hsplit, hbranch false, hbranch true, two_mul]

/-- Universal Hadamard-on-free-qubit sampling lemma: if a circuit `C_prep` prepares the coherent
even-parity Ising state on `Q` from `zeroState Q`, then appending a single Hadamard gate on ANY
free qubit `q_free : Q` gives Born probabilities matching `parityCheckEnergy (univ.erase q_free)`
at inverse temperature `β` in a single simultaneous measurement round. -/
theorem parityState_hadamard_amp_sq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C_prep : LayeredCircuit Q) (q_free : Q) (β : ℝ)
    (hprep : ∀ z : Q → Bool,
      (unitaryEquiv C_prep.unitary (zeroState Q)).ofLp z =
        if ∑ q : Q, z q = false then
          (Real.sqrt (Real.exp (β * ∑ q : Q, signVal (z q)) /
            isingParityWeight false (Fintype.card Q) β) : ℂ)
        else 0) :
    let S : Finset Q := Finset.univ.erase q_free
    ∀ x : Q → Bool,
      ‖(unitaryEquiv (C_prep ++ [[hadamardGate q_free]]).unitary (zeroState Q)).ofLp x‖ ^ 2 =
        Real.exp (-β * parityCheckEnergy S x) /
          ∑ y : Q → Bool, Real.exp (-β * parityCheckEnergy S y) := by
  intro S x
  have hcard : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q_free⟩
  have hWpos := isingParityWeight_pos false hcard β
  have hunit : (C_prep ++ [[hadamardGate q_free]]).unitary =
      (hadamardGate q_free).unitary * C_prep.unitary := by
    apply Subtype.ext
    simp [LayeredCircuit.unitary_append]
  rw [hunit, unitaryEquiv_mul_apply, unitaryEquiv_apply_ofLp, LocalGate.coe_unitary]
  let z₀ : Q → Bool := Function.update x q_free (∑ q ∈ S, x q)
  have hz₀_par : ∑ q : Q, z₀ q = false := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q_free)]
    have hS : ∑ q ∈ S, z₀ q = ∑ q ∈ S, x q :=
      Finset.sum_congr rfl fun q hq ↦ Function.update_of_ne (Finset.mem_erase.mp hq).1 _ _
    change z₀ q_free + ∑ q ∈ S, z₀ q = false
    rw [hS]; simp only [z₀, Function.update_self]; cases (∑ q ∈ S, x q) <;> decide
  have hzero : ∀ w : Q → Bool, w ≠ z₀ →
      (hadamardGate q_free).matrix x w *
        (unitaryEquiv C_prep.unitary (zeroState Q)).ofLp w = 0 := by
    intro w hwz₀
    rw [hadamardGate_eq, LocalGate.matrix_one_apply, hprep w]
    by_cases hout : ∀ j : Q, j ≠ q_free → x j = w j
    · have hpar_ne : ∑ q : Q, w q ≠ false := by
        intro hwf; apply hwz₀; funext q
        by_cases hq : q = q_free
        · rw [hq]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q_free)] at hwf
          have hSw : ∑ r ∈ S, w r = ∑ r ∈ S, x r :=
            Finset.sum_congr rfl fun r hr ↦ (hout r (Finset.mem_erase.mp hr).1).symm
          change w q_free + ∑ r ∈ S, w r = false at hwf
          rw [hSw] at hwf
          change (w q_free ^^ ∑ r ∈ S, x r) = false at hwf
          simp only [z₀, Function.update_self]
          revert hwf; cases w q_free <;> cases (∑ r ∈ S, x r) <;> decide
        · simp [z₀, Function.update_of_ne hq, (hout q hq).symm]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpar_ne), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout), zero_mul]
  rw [Finset.sum_eq_single z₀ (fun w _ hw ↦ hzero w hw) (by simp)]
  have hout : ∀ j : Q, j ≠ q_free → x j = z₀ j :=
    fun j hj ↦ by simp [z₀, Function.update_of_ne hj]
  rw [hadamardGate_eq, LocalGate.matrix_one_apply, ite_eq_left_of_eq_true _ _ (eq_true hout),
    Gate.hadamard_apply, hprep z₀, ite_eq_left_of_eq_true _ _ (eq_true hz₀_par)]
  rw [norm_mul, mul_pow, norm_mul, mul_pow]
  have hsign_norm : ‖(if ((fun _ : Fin 1 ↦ x q_free) 0 && (fun _ : Fin 1 ↦ z₀ q_free) 0) = true
      then (-1 : ℂ) else 1)‖ ^ 2 = 1 := by
    split_ifs <;> simp
  rw [hsign_norm, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), sum_exp_parityCheckEnergy_erase q_free β]
  have henergy : β * ∑ q : Q, signVal (z₀ q) = -β * parityCheckEnergy S x := by
    rw [parityCheckEnergy_eq, maskOfFinset_dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q_free)]
    have hS : ∑ q ∈ S, signVal (z₀ q) = ∑ q ∈ S, signVal (x q) :=
      Finset.sum_congr rfl fun q hq ↦ by
        simp only [z₀, Function.update_of_ne (Finset.mem_erase.mp hq).1]
    change β * (signVal (z₀ q_free) + ∑ q ∈ S, signVal (z₀ q)) = _
    rw [hS]; simp only [z₀, Function.update_self]; ring
  rw [henergy]
  field_simp [hWpos.ne']

/-- Pre-processing circuit for **Repaired Theorem 3** on `Fin n` (`n ≥ 2`):
balanced binary-tree parity-split circuit followed by a single Hadamard on the free qubit `n - 1`.
-/
noncomputable def isingLoopPreCircuit (n : ℕ) (hn : 2 ≤ n) (β : ℝ) : LayeredCircuit (Fin n) :=
  balancedParitySplitCircuit n β ++ [[hadamardGate ⟨n - 1, by omega⟩]]

theorem isValidLayeredCircuit_isingLoopPreCircuit (n : ℕ) (hn : 2 ≤ n) (β : ℝ) :
    IsValidLayeredCircuit (isingLoopPreCircuit n hn β) := by
  refine IsValidLayeredCircuit.append (isValidLayeredCircuit_balancedParitySplitCircuit n β) ?_
  rw [isValidLayeredCircuit_iff]; intro L hL
  rw [List.mem_singleton] at hL; subst hL
  simp [isDisjointLayer_iff]

theorem depth_isingLoopPreCircuit_le (n : ℕ) (hn : 2 ≤ n) (β : ℝ) :
    (isingLoopPreCircuit n hn β).depth ≤ 2 * Nat.clog 2 n + 1 := by
  rw [isingLoopPreCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_cons,
    LayeredCircuit.depth_nil]
  have h := depth_balancedParitySplitCircuit_le n β
  omega

/-- **Repaired Theorem 3** (`arXiv:2511.10839`, Abstract `main.tex:41` & Theorem 3
`main.tex:75-77`): for every `n ≥ 2` and every inverse temperature `β : ℝ`, the hybrid quantum
Gibbs sampling protocol with pre-processing `isingLoopPreCircuit n hn β` (strict disjoint-qubit
depth `≤ 2 * Nat.clog 2 n + 1`), one simultaneous computational-basis measurement of all `n`
qubits, and post-processing `blellochSuffixXor n` (strict disjoint-qubit depth `≤ 2 * Nat.clog 2 n`)
prepares the exact Gibbs state `gibbsDensity (isingLoop n) β` with zero postselection and zero
ancilla qubits. -/
theorem ising_loop_log_depth_gibbs_sampling (n : ℕ) (hn : 2 ≤ n) (β : ℝ) :
    IsValidLayeredCircuit (isingLoopPreCircuit n hn β) ∧
    IsValidLayeredCircuit (blellochSuffixXor n) ∧
    (isingLoopPreCircuit n hn β).depth ≤ 2 * Nat.clog 2 n + 1 ∧
    (blellochSuffixXor n).depth ≤ 2 * Nat.clog 2 n ∧
    gibbsSampleState (isingLoopPreCircuit n hn β) (blellochSuffixXor n) =
      gibbsDensity (isingLoop n) β := by
  refine ⟨isValidLayeredCircuit_isingLoopPreCircuit n hn β,
    isValidLayeredCircuit_blellochSuffixXor n,
    depth_isingLoopPreCircuit_le n hn β,
    depth_blellochSuffixXor_le n, ?_⟩
  let qf : Fin n := ⟨n - 1, by omega⟩
  have hS : (Finset.univ : Finset (Fin n)).erase qf =
      Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      ne_eq, Fin.ext_iff, qf]
    omega
  refine gibbsSampleState_eq_gibbsDensity (isingLoopPreCircuit n hn β) (blellochSuffixXor n)
    (parityCheckEnergy ((Finset.univ : Finset (Fin n)).erase qf)) (isingLoop n) β ?_ ?_
  · exact parityState_hadamard_amp_sq (balancedParitySplitCircuit n β) qf β (fun z ↦ by
      rw [balancedParitySplitCircuit_apply_zeroState (by omega) β, parityState_apply,
        Fintype.card_fin])
  · rw [← parityCheckHam_eq_diagonal, hS, ← parityCheckHamFin_eq]
    exact blellochSuffixXor_conj_parityCheckHamFin n hn

end HadamardSamplingAndTheorem3

end Papers.arxiv_2511_10839
