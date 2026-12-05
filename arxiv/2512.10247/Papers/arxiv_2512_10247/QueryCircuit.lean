module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs

/-!
# Query-Circuit Model for Catalytic Tomography (`arXiv:2512.10247`)

This module defines the black-box query-circuit AST and combinators underlying Algorithms 1 and 2
(`alg:main` and `alg:local`) of Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`).

## Main definitions

* `CatalyticStep`, `CatalyticStep.eval`, `evalCircuit`, `circuitBlockEncodingCalls`,
  `circuitEvolutionTime`: black-box query circuit with exact call counting to `V_A / V_Aᴴ` and
  exact controlled Hamiltonian evolution time accounting, independent of the Hamiltonian `H`.
* `adjCircuit`, `ctrlLiftCircuit`, `reindexCircuit`: exact adjoint (uncomputation), controlled
  lifting onto auxiliary registers, and wire reindexing combinators.

## Main results

* `evalCircuit_mem_unitaryGroup`, `evalCircuit_adjCircuit`, `evalCircuit_ctrlLiftCircuit`,
  `evalCircuit_reindexCircuit`: structural soundness and cost accounting for all circuit
  combinators.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker NNReal
open Matrix

section QueryCircuitModel

/-- Elementary query-circuit step acting on `((α × β) × ι)`, where `ι` is the system register,
`β` is the dedicated ancilla wire of the oracle block-encoding `V_A`, and `α` holds all remaining
ancilla wires. The circuit syntax is independent of the Hamiltonian `H` and oracle `V_A`, enabling
direct substitution of truncated Hamiltonians `H_r` in Algorithm 2 (`alg:local`). -/
inductive CatalyticStep (β α ι : Type*)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] where
  /-- Pure ancilla unitary `U ⊗ I_ι` acting on `α × β` (0 oracle calls, 0 evolution time). -/
  | ancillaGate (U : Matrix (α × β) (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ)
  /-- Controlled call to `V_A` conditioned on `P : α → Bool` (1 call, 0 evolution time). -/
  | ctrlBlockEncoding (P : α → Bool)
  /-- Controlled call to `V_Aᴴ` conditioned on `P : α → Bool` (1 call, 0 evolution time). -/
  | ctrlBlockEncodingAdj (P : α → Bool)
  /-- Controlled Hamiltonian evolution `∑_g |g⟩⟨g| ⊗ e^{i H τ(g)}` (0 calls, time `max_g |τ g|`). -/
  | ctrlTimeEvol (τ : α × β → ℝ)

/-- Number of black-box calls to `V_A` or `V_Aᴴ` in a single circuit step. -/
def CatalyticStep.blockEncodingCalls {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] : CatalyticStep β α ι → ℕ
  | .ancillaGate _ _ => 0
  | .ctrlBlockEncoding _ => 1
  | .ctrlBlockEncodingAdj _ => 1
  | .ctrlTimeEvol _ => 0

/-- Controlled Hamiltonian evolution time `max_{g : α × β} |τ g|` of a single circuit step. -/
noncomputable def CatalyticStep.evolutionTime {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    CatalyticStep β α ι → ℝ
  | .ancillaGate _ _ => 0
  | .ctrlBlockEncoding _ => 0
  | .ctrlBlockEncodingAdj _ => 0
  | .ctrlTimeEvol τ =>
      ((Finset.univ.sup fun g : α × β ↦ Real.toNNReal |τ g| : ℝ≥0) : ℝ)

/-- Nonnegativity of `CatalyticStep.evolutionTime`. -/
theorem CatalyticStep.evolutionTime_nonneg {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : CatalyticStep β α ι) : 0 ≤ s.evolutionTime := by
  cases s <;> simp [CatalyticStep.evolutionTime]

/-- Upper bound criterion for `CatalyticStep.evolutionTime` on a controlled time evolution step. -/
theorem CatalyticStep.evolutionTime_ctrlTimeEvol_le {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {τ : α × β → ℝ} {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ g : α × β, |τ g| ≤ B) :
    (CatalyticStep.ctrlTimeEvol (ι := ι) τ).evolutionTime ≤ B := by
  simp only [CatalyticStep.evolutionTime]
  have hle : (Finset.univ.sup fun g : α × β ↦ Real.toNNReal |τ g|) ≤ Real.toNNReal B := by
    refine Finset.sup_le fun g _ ↦ ?_
    exact Real.toNNReal_le_toNNReal (hτ g)
  exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal B hB)

/-- Unitary matrix semantics of a single `CatalyticStep` on `((α × β) × ι)`. -/
noncomputable def CatalyticStep.eval {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ) :
    CatalyticStep β α ι → Matrix ((α × β) × ι) ((α × β) × ι) ℂ
  | .ancillaGate U _ => U ⊗ₖ (1 : Matrix ι ι ℂ)
  | .ctrlBlockEncoding P =>
      Matrix.of fun p q ↦
        if p.1.1 = q.1.1 then
          if P p.1.1 then V_A (p.1.2, p.2) (q.1.2, q.2)
          else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
        else 0
  | .ctrlBlockEncodingAdj P =>
      Matrix.of fun p q ↦
        if p.1.1 = q.1.1 then
          if P p.1.1 then V_Aᴴ (p.1.2, p.2) (q.1.2, q.2)
          else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
        else 0
  | .ctrlTimeEvol τ =>
      Matrix.of fun p q ↦
        if p.1 = q.1 then timeEvolution H (τ p.1) p.2 q.2 else 0

/-- Helper: block-diagonal controlled unitary `∑_a |a⟩⟨a| ⊗ (if P a then V else I)` is unitary. -/
private theorem ctrlBlock_mem_unitaryGroup {α β ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (P : α → Bool) {V : Matrix (β × ι) (β × ι) ℂ} (hV : V ∈ Matrix.unitaryGroup (β × ι) ℂ) :
    (Matrix.of fun p q : (α × β) × ι ↦
      if p.1.1 = q.1.1 then
        if P p.1.1 then V (p.1.2, p.2) (q.1.2, q.2)
        else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
      else 0) ∈ Matrix.unitaryGroup ((α × β) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases hpq : p.1.1 = q.1.1
  · have hsum : ∑ ab : α × β, ∑ i : ι,
        (if p.1.1 = ab.1 then
          if P p.1.1 then V (p.1.2, p.2) (ab.2, i)
          else if p.1.2 = ab.2 ∧ p.2 = i then 1 else 0
        else 0) *
        star (if q.1.1 = ab.1 then
          if P q.1.1 then V (q.1.2, q.2) (ab.2, i)
          else if q.1.2 = ab.2 ∧ q.2 = i then 1 else 0
        else 0) =
        ∑ r : β × ι,
          (if P p.1.1 then V (p.1.2, p.2) r else if (p.1.2, p.2) = r then 1 else 0) *
          star (if P p.1.1 then V (q.1.2, q.2) r else if (q.1.2, q.2) = r then 1 else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1.1]
      · simp only [↓reduceIte, hpq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Prod.ext_iff]
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ p.1.1) h
    rw [hsum]
    cases hP : P p.1.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single (p.1.2, p.2)]
      · simp only [↓reduceIte, one_mul]
        by_cases h2 : (p.1.2, p.2) = (q.1.2, q.2)
        · have hpq' : p = q := by
            rcases p with ⟨⟨p11, p12⟩, p2⟩; rcases q with ⟨⟨q11, q12⟩, q2⟩
            simp at hpq h2; simp [hpq, h2]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2.symm hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hpq' hn), star_one]
        · have hpq' : p ≠ q := fun h ↦ h2 (by cases h; rfl)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hpq'), star_zero]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [↓reduceIte]
      have hunit := Matrix.mem_unitaryGroup_iff.mp hV
      have hent := congrFun (congrFun hunit (p.1.2, p.2)) (q.1.2, q.2)
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hent
      rw [hent]
      by_cases h2 : (p.1.2, p.2) = (q.1.2, q.2)
      · have hpq' : p = q := by
          rcases p with ⟨⟨p11, p12⟩, p2⟩; rcases q with ⟨⟨q11, q12⟩, q2⟩
          simp at hpq h2; simp [hpq, h2]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hpq' hn)]
      · have hpq' : p ≠ q := fun h ↦ h2 (by cases h; rfl)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpq')]
  · have hne : p ≠ q := fun h ↦ hpq (by cases h; rfl)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    refine Finset.sum_eq_zero fun ab _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : p.1.1 = ab.1
    · have h2 : q.1.1 ≠ ab.1 := fun h ↦ hpq (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- Every `CatalyticStep` evaluates to a unitary matrix whenever `H` is Hermitian and `V_A` is
unitary. -/
theorem CatalyticStep.eval_mem_unitaryGroup {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (s : CatalyticStep β α ι) :
    s.eval H V_A ∈ Matrix.unitaryGroup ((α × β) × ι) ℂ := by
  cases s with
  | ancillaGate U hU =>
    simp only [CatalyticStep.eval]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    have hU' := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at hU'
    rw [hU', Matrix.one_kronecker_one]
  | ctrlBlockEncoding P =>
    exact ctrlBlock_mem_unitaryGroup P hV
  | ctrlBlockEncodingAdj P =>
    have hVstar : V_Aᴴ ∈ Matrix.unitaryGroup (β × ι) ℂ := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hV
    exact ctrlBlock_mem_unitaryGroup P hVstar
  | ctrlTimeEvol τ =>
    simp only [CatalyticStep.eval]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases hpq : p.1 = q.1
    · have hsum : ∑ g : α × β, ∑ i : ι,
          (if p.1 = g then timeEvolution H (τ p.1) p.2 i else 0) *
          star (if q.1 = g then timeEvolution H (τ q.1) q.2 i else 0) =
          ∑ i : ι, timeEvolution H (τ p.1) p.2 i * star (timeEvolution H (τ p.1) q.2 i) := by
        rw [Finset.sum_eq_single p.1]
        · simp [hpq]
        · intro g _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ p.1) h
      rw [hsum]
      have hunit := Matrix.mem_unitaryGroup_iff.mp (timeEvolution_mem_unitaryGroup hH (τ p.1))
      have hent := congrFun (congrFun hunit p.2) q.2
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hent
      rw [hent]
      by_cases hp2 : p.2 = q.2 <;> simp [Prod.ext_iff, hpq, hp2]
    · have hne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : p.1 = g
      · have h2 : q.1 ≠ g := fun h ↦ hpq (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]

/-- Adjoint of a single `CatalyticStep`. -/
def CatalyticStep.adj {β α ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    CatalyticStep β α ι → CatalyticStep β α ι
  | .ancillaGate U hU =>
      .ancillaGate Uᴴ (by simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU)
  | .ctrlBlockEncoding P => .ctrlBlockEncodingAdj P
  | .ctrlBlockEncodingAdj P => .ctrlBlockEncoding P
  | .ctrlTimeEvol τ => .ctrlTimeEvol (fun g ↦ -τ g)

/-- `s.adj` evaluates to `(s.eval H V_A)ᴴ`. -/
theorem CatalyticStep.eval_adj {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (s : CatalyticStep β α ι) :
    s.adj.eval H V_A = (s.eval H V_A)ᴴ := by
  cases s with
  | ancillaGate U hU =>
    simp only [CatalyticStep.adj, CatalyticStep.eval, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  | ctrlBlockEncoding P =>
    ext p q
    simp only [CatalyticStep.adj, CatalyticStep.eval, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : p.1.1 = q.1.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h.symm hn), h]
      cases P q.1.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : p.1.2 = q.1.2 ∧ p.2 = q.2
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h2.1.symm, h2.2.symm⟩ hn), star_one]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
            ite_eq_right_iff.mpr (fun hp ↦ absurd ⟨hp.1.symm, hp.2.symm⟩ h2), star_zero]
      · simp
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm h), star_zero]
  | ctrlBlockEncodingAdj P =>
    ext p q
    simp only [CatalyticStep.adj, CatalyticStep.eval, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : p.1.1 = q.1.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h.symm hn), h]
      cases P q.1.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : p.1.2 = q.1.2 ∧ p.2 = q.2
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h2.1.symm, h2.2.symm⟩ hn), star_one]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
            ite_eq_right_iff.mpr (fun hp ↦ absurd ⟨hp.1.symm, hp.2.symm⟩ h2), star_zero]
      · simp
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm h), star_zero]
  | ctrlTimeEvol τ =>
    ext p q
    simp only [CatalyticStep.adj, CatalyticStep.eval, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : p.1 = q.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h.symm hn), h]
      have ht := congrFun (congrFun (timeEvolution_conjTranspose hH (τ q.1)) p.2) q.2
      simpa [Matrix.conjTranspose_apply] using ht.symm
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm h), star_zero]

/-- `s.adj` preserves `blockEncodingCalls`. -/
theorem CatalyticStep.blockEncodingCalls_adj {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (s : CatalyticStep β α ι) :
    s.adj.blockEncodingCalls = s.blockEncodingCalls := by
  cases s <;> rfl

/-- `s.adj` preserves `evolutionTime`. -/
theorem CatalyticStep.evolutionTime_adj {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (s : CatalyticStep β α ι) :
    s.adj.evolutionTime = s.evolutionTime := by
  cases s <;> simp [CatalyticStep.adj, CatalyticStep.evolutionTime]

/-- Total unitary semantics of a sequential circuit `c : List (CatalyticStep β α ι)` (steps applied
left-to-right). -/
noncomputable def evalCircuit {β α ι : Type*}
    [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ) :
    List (CatalyticStep β α ι) → Matrix ((α × β) × ι) ((α × β) × ι) ℂ
  | [] => 1
  | s :: rest => evalCircuit H V_A rest * s.eval H V_A

/-- Total number of `V_A / V_Aᴴ` calls in a circuit. -/
def circuitBlockEncodingCalls {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    List (CatalyticStep β α ι) → ℕ
  | [] => 0
  | s :: rest => s.blockEncodingCalls + circuitBlockEncodingCalls rest

/-- Total controlled Hamiltonian evolution time of a circuit. -/
noncomputable def circuitEvolutionTime {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    List (CatalyticStep β α ι) → ℝ
  | [] => 0
  | s :: rest => s.evolutionTime + circuitEvolutionTime rest

/-- `evalCircuit` on `c₁ ++ c₂` multiplies in reverse order `eval c₂ * eval c₁`. -/
theorem evalCircuit_append {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (c₁ c₂ : List (CatalyticStep β α ι)) :
    evalCircuit H V_A (c₁ ++ c₂) = evalCircuit H V_A c₂ * evalCircuit H V_A c₁ := by
  induction c₁ with
  | nil => simp [evalCircuit]
  | cons s rest ih =>
    simp only [List.cons_append, evalCircuit, ih, Matrix.mul_assoc]

/-- `circuitBlockEncodingCalls` is additive under `++`. -/
theorem circuitBlockEncodingCalls_append {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c₁ c₂ : List (CatalyticStep β α ι)) :
    circuitBlockEncodingCalls (c₁ ++ c₂) =
      circuitBlockEncodingCalls c₁ + circuitBlockEncodingCalls c₂ := by
  induction c₁ with
  | nil => simp [circuitBlockEncodingCalls]
  | cons s rest ih => simp [circuitBlockEncodingCalls, ih, Nat.add_assoc]

/-- `circuitEvolutionTime` is additive under `++`. -/
theorem circuitEvolutionTime_append {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c₁ c₂ : List (CatalyticStep β α ι)) :
    circuitEvolutionTime (c₁ ++ c₂) = circuitEvolutionTime c₁ + circuitEvolutionTime c₂ := by
  induction c₁ with
  | nil => simp [circuitEvolutionTime]
  | cons s rest ih => simp [circuitEvolutionTime, ih, add_assoc]

/-- Nonnegativity of `circuitEvolutionTime`. -/
theorem circuitEvolutionTime_nonneg {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : List (CatalyticStep β α ι)) : 0 ≤ circuitEvolutionTime c := by
  induction c with
  | nil => simp [circuitEvolutionTime]
  | cons s rest ih =>
    simp only [circuitEvolutionTime]
    exact add_nonneg s.evolutionTime_nonneg ih

/-- Every circuit evaluates to a unitary matrix whenever `H` is Hermitian and `V_A` is unitary. -/
theorem evalCircuit_mem_unitaryGroup {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (c : List (CatalyticStep β α ι)) :
    evalCircuit H V_A c ∈ Matrix.unitaryGroup ((α × β) × ι) ℂ := by
  induction c with
  | nil => exact Submonoid.one_mem _
  | cons s rest ih =>
    exact Submonoid.mul_mem _ ih (s.eval_mem_unitaryGroup hH hV)

/-- Exact adjoint (uncomputation) circuit reversing and adjointing every step. -/
def adjCircuit {β α ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : List (CatalyticStep β α ι)) : List (CatalyticStep β α ι) :=
  (c.map CatalyticStep.adj).reverse

/-- `adjCircuit c` evaluates to `(evalCircuit H V_A c)ᴴ`. -/
theorem evalCircuit_adjCircuit {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (c : List (CatalyticStep β α ι)) :
    evalCircuit H V_A (adjCircuit c) = (evalCircuit H V_A c)ᴴ := by
  induction c with
  | nil => simp [adjCircuit, evalCircuit]
  | cons s rest ih =>
    simp only [adjCircuit, List.map_cons, List.reverse_cons, evalCircuit_append, evalCircuit,
      Matrix.one_mul, Matrix.conjTranspose_mul, CatalyticStep.eval_adj hH]
    rw [← ih]
    rfl

/-- `adjCircuit` preserves `circuitBlockEncodingCalls`. -/
theorem circuitBlockEncodingCalls_adjCircuit {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (c : List (CatalyticStep β α ι)) :
    circuitBlockEncodingCalls (adjCircuit c) = circuitBlockEncodingCalls c := by
  induction c with
  | nil => rfl
  | cons s rest ih =>
    simp only [adjCircuit, List.map_cons, List.reverse_cons, circuitBlockEncodingCalls_append,
      circuitBlockEncodingCalls, Nat.add_zero, CatalyticStep.blockEncodingCalls_adj]
    rw [← ih]
    simp [adjCircuit, Nat.add_comm]

/-- `adjCircuit` preserves `circuitEvolutionTime`. -/
theorem circuitEvolutionTime_adjCircuit {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (c : List (CatalyticStep β α ι)) :
    circuitEvolutionTime (adjCircuit c) = circuitEvolutionTime c := by
  induction c with
  | nil => rfl
  | cons s rest ih =>
    simp only [adjCircuit, List.map_cons, List.reverse_cons, circuitEvolutionTime_append,
      circuitEvolutionTime, add_zero, CatalyticStep.evolutionTime_adj]
    rw [← ih]
    simp [adjCircuit, add_comm]

/-- Controlled ancilla unitary on `(α₀ × α₁) × β` applying `U` conditioned on `Q : α₀ → Bool`. -/
def ctrlAncillaMatrix {α₀ α₁ β : Type*} [DecidableEq α₀] [DecidableEq α₁] [DecidableEq β]
    (Q : α₀ → Bool) (U : Matrix (α₁ × β) (α₁ × β) ℂ) :
    Matrix ((α₀ × α₁) × β) ((α₀ × α₁) × β) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1 = q.1.1 then
      if Q p.1.1 then U (p.1.2, p.2) (q.1.2, q.2)
      else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
    else 0

/-- `ctrlAncillaMatrix Q U` is unitary whenever `U` is unitary. -/
theorem ctrlAncillaMatrix_mem_unitaryGroup {α₀ α₁ β : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
    (Q : α₀ → Bool) {U : Matrix (α₁ × β) (α₁ × β) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α₁ × β) ℂ) :
    ctrlAncillaMatrix Q U ∈ Matrix.unitaryGroup ((α₀ × α₁) × β) ℂ :=
  ctrlBlock_mem_unitaryGroup Q hU

/-- Controlled lift of a single `CatalyticStep` onto an extra control wire `α₀` with predicate
`Q : α₀ → Bool`. Setting `Q := fun _ ↦ true` gives an uncontrolled lift onto `α₀ × α₁`. -/
def CatalyticStep.ctrlLift {β α₀ α₁ ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
    (Q : α₀ → Bool) : CatalyticStep β α₁ ι → CatalyticStep β (α₀ × α₁) ι
  | .ancillaGate U hU =>
      .ancillaGate (ctrlAncillaMatrix Q U) (ctrlAncillaMatrix_mem_unitaryGroup Q hU)
  | .ctrlBlockEncoding P => .ctrlBlockEncoding fun p ↦ Q p.1 && P p.2
  | .ctrlBlockEncodingAdj P => .ctrlBlockEncodingAdj fun p ↦ Q p.1 && P p.2
  | .ctrlTimeEvol τ => .ctrlTimeEvol fun p ↦ if Q p.1.1 then τ (p.1.2, p.2) else 0

/-- Controlled lift of an entire circuit onto an extra wire `α₀`. -/
def ctrlLiftCircuit {β α₀ α₁ ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
    (Q : α₀ → Bool) (c : List (CatalyticStep β α₁ ι)) : List (CatalyticStep β (α₀ × α₁) ι) :=
  c.map (CatalyticStep.ctrlLift Q)

/-- Block-controlled matrix `∑_a |a⟩⟨a| ⊗ (if Q a then M else I)` on `((α₀ × α₁) × β) × ι`. -/
def blockCtrlMatrix {α₀ α₁ β ι : Type*}
    [DecidableEq α₀] [DecidableEq α₁] [DecidableEq β] [DecidableEq ι]
    (Q : α₀ → Bool) (M : Matrix ((α₁ × β) × ι) ((α₁ × β) × ι) ℂ) :
    Matrix (((α₀ × α₁) × β) × ι) (((α₀ × α₁) × β) × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1.1 = q.1.1.1 then
      if Q p.1.1.1 then M ((p.1.1.2, p.1.2), p.2) ((q.1.1.2, q.1.2), q.2)
      else if p.1.1.2 = q.1.1.2 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
    else 0

/-- `blockCtrlMatrix Q 1 = 1`. -/
theorem blockCtrlMatrix_one {α₀ α₁ β ι : Type*}
    [DecidableEq α₀] [DecidableEq α₁] [DecidableEq β] [DecidableEq ι] (Q : α₀ → Bool) :
    blockCtrlMatrix (α₁ := α₁) (β := β) (ι := ι) Q 1 = 1 := by
  ext p q
  simp only [blockCtrlMatrix, Matrix.of_apply, Matrix.one_apply]
  rcases p with ⟨⟨⟨p0, p1⟩, pb⟩, pi⟩
  rcases q with ⟨⟨⟨q0, q1⟩, qb⟩, qi⟩
  by_cases h0 : p0 = q0
  · subst h0
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    cases Q p0 <;> simp [and_assoc]
  · simp [h0]

/-- `blockCtrlMatrix Q` preserves matrix multiplication. -/
theorem blockCtrlMatrix_mul {α₀ α₁ β ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁]
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (Q : α₀ → Bool) (M₁ M₂ : Matrix ((α₁ × β) × ι) ((α₁ × β) × ι) ℂ) :
    blockCtrlMatrix Q (M₁ * M₂) = blockCtrlMatrix Q M₁ * blockCtrlMatrix Q M₂ := by
  ext p q
  simp only [blockCtrlMatrix, Matrix.of_apply, Matrix.mul_apply]
  conv_rhs => rw [Fintype.sum_prod_type]
  by_cases h0 : p.1.1.1 = q.1.1.1
  · have hsum : ∑ g : (α₀ × α₁) × β, ∑ i : ι,
        (if p.1.1.1 = g.1.1 then
          if Q p.1.1.1 then M₁ ((p.1.1.2, p.1.2), p.2) ((g.1.2, g.2), i)
          else if p.1.1.2 = g.1.2 ∧ p.1.2 = g.2 ∧ p.2 = i then 1 else 0
        else 0) *
        (if g.1.1 = q.1.1.1 then
          if Q g.1.1 then M₂ ((g.1.2, g.2), i) ((q.1.1.2, q.1.2), q.2)
          else if g.1.2 = q.1.1.2 ∧ g.2 = q.1.2 ∧ i = q.2 then 1 else 0
        else 0) =
        ∑ r : (α₁ × β) × ι,
          (if Q p.1.1.1 then M₁ ((p.1.1.2, p.1.2), p.2) r
           else if ((p.1.1.2, p.1.2), p.2) = r then 1 else 0) *
          (if Q p.1.1.1 then M₂ r ((q.1.1.2, q.1.2), q.2)
           else if r = ((q.1.1.2, q.1.2), q.2) then 1 else 0) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single p.1.1.1]
      · simp only [↓reduceIte, h0, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Prod.ext_iff, and_assoc]
      · intro a₀ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), hsum]
    cases Q p.1.1.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single ((p.1.1.2, p.1.2), p.2)]
      · simp only [↓reduceIte, one_mul, Prod.mk.injEq, and_assoc]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0)]
    symm
    refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : p.1.1.1 = g.1.1
    · have h2 : g.1.1 ≠ q.1.1.1 := fun h ↦ h0 (h1.trans h)
      simp [h1, h2]
    · simp [h1]

/-- Evaluation of a controlled-lifted step equals `blockCtrlMatrix Q (s.eval H V_A)`. -/
theorem CatalyticStep.eval_ctrlLift {β α₀ α₁ ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁]
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (Q : α₀ → Bool) (s : CatalyticStep β α₁ ι) :
    (s.ctrlLift Q).eval H V_A = blockCtrlMatrix Q (s.eval H V_A) := by
  cases s with
  | ancillaGate U hU =>
    ext p q
    rcases p with ⟨⟨⟨p0, p1⟩, pb⟩, pi⟩
    rcases q with ⟨⟨⟨q0, q1⟩, qb⟩, qi⟩
    simp only [CatalyticStep.ctrlLift, CatalyticStep.eval, blockCtrlMatrix, ctrlAncillaMatrix,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h0 : p0 = q0
    · subst h0
      simp only [↓reduceIte]
      cases Q p0
      · by_cases h1 : p1 = q1 ∧ pb = qb <;> by_cases h2 : pi = qi <;> simp [h1, h2]
      · simp
    · simp [h0]
  | ctrlBlockEncoding P =>
    ext p q
    rcases p with ⟨⟨⟨p0, p1⟩, pb⟩, pi⟩
    rcases q with ⟨⟨⟨q0, q1⟩, qb⟩, qi⟩
    simp only [CatalyticStep.ctrlLift, CatalyticStep.eval, blockCtrlMatrix, Matrix.of_apply]
    by_cases h0 : p0 = q0
    · subst h0
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      by_cases h1 : p1 = q1
      · subst h1
        cases Q p0 <;> simp
      · cases Q p0
        · split_ifs <;> tauto
        · simp [h1]
    · simp [h0]
  | ctrlBlockEncodingAdj P =>
    ext p q
    rcases p with ⟨⟨⟨p0, p1⟩, pb⟩, pi⟩
    rcases q with ⟨⟨⟨q0, q1⟩, qb⟩, qi⟩
    simp only [CatalyticStep.ctrlLift, CatalyticStep.eval, blockCtrlMatrix, Matrix.of_apply]
    by_cases h0 : p0 = q0
    · subst h0
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      by_cases h1 : p1 = q1
      · subst h1
        cases Q p0 <;> simp
      · cases Q p0
        · split_ifs <;> tauto
        · simp [h1]
    · simp [h0]
  | ctrlTimeEvol τ =>
    ext p q
    rcases p with ⟨⟨⟨p0, p1⟩, pb⟩, pi⟩
    rcases q with ⟨⟨⟨q0, q1⟩, qb⟩, qi⟩
    simp only [CatalyticStep.ctrlLift, CatalyticStep.eval, blockCtrlMatrix, Matrix.of_apply]
    by_cases h0 : p0 = q0
    · subst h0
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      by_cases h1 : p1 = q1 ∧ pb = qb
      · rcases h1 with ⟨rfl, rfl⟩
        cases Q p0
        · simp [timeEvolution_zero, Matrix.one_apply]
        · simp
      · cases Q p0
        · split_ifs <;> tauto
        · simp [h1]
    · simp [h0]

/-- Evaluation of a controlled-lifted circuit equals `blockCtrlMatrix Q (evalCircuit H V_A c)`. -/
theorem evalCircuit_ctrlLiftCircuit {β α₀ α₁ ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁]
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (Q : α₀ → Bool) (c : List (CatalyticStep β α₁ ι)) :
    evalCircuit H V_A (ctrlLiftCircuit Q c) = blockCtrlMatrix Q (evalCircuit H V_A c) := by
  induction c with
  | nil => simp [ctrlLiftCircuit, evalCircuit, blockCtrlMatrix_one]
  | cons s rest ih =>
    rw [ctrlLiftCircuit, List.map_cons, evalCircuit, ← ctrlLiftCircuit, ih,
      CatalyticStep.eval_ctrlLift, ← blockCtrlMatrix_mul, evalCircuit]

/-- Controlled lifting preserves `circuitBlockEncodingCalls`. -/
theorem circuitBlockEncodingCalls_ctrlLiftCircuit {β α₀ α₁ ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
    (Q : α₀ → Bool) (c : List (CatalyticStep β α₁ ι)) :
    circuitBlockEncodingCalls (ctrlLiftCircuit Q c) = circuitBlockEncodingCalls c := by
  induction c with
  | nil => rfl
  | cons s rest ih =>
    rw [ctrlLiftCircuit, List.map_cons, circuitBlockEncodingCalls, ← ctrlLiftCircuit, ih,
      circuitBlockEncodingCalls]
    cases s <;> rfl

/-- Controlled lifting does not increase `circuitEvolutionTime`. -/
theorem circuitEvolutionTime_ctrlLiftCircuit_le {β α₀ α₁ ι : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁] [Fintype β] [DecidableEq β]
    (Q : α₀ → Bool) (c : List (CatalyticStep β α₁ ι)) :
    circuitEvolutionTime (ctrlLiftCircuit Q c) ≤ circuitEvolutionTime c := by
  induction c with
  | nil => simp [ctrlLiftCircuit, circuitEvolutionTime]
  | cons s rest ih =>
    rw [ctrlLiftCircuit, List.map_cons, circuitEvolutionTime, ← ctrlLiftCircuit,
      circuitEvolutionTime]
    refine add_le_add ?_ ih
    cases s with
    | ancillaGate U hU => simp [CatalyticStep.ctrlLift, CatalyticStep.evolutionTime]
    | ctrlBlockEncoding P => simp [CatalyticStep.ctrlLift, CatalyticStep.evolutionTime]
    | ctrlBlockEncodingAdj P => simp [CatalyticStep.ctrlLift, CatalyticStep.evolutionTime]
    | ctrlTimeEvol τ =>
      refine CatalyticStep.evolutionTime_ctrlTimeEvol_le
        (CatalyticStep.evolutionTime_nonneg (.ctrlTimeEvol (ι := ι) τ)) fun p ↦ ?_
      cases Q p.1.1
      · simp [CatalyticStep.evolutionTime]
      · simp only [↓reduceIte, CatalyticStep.evolutionTime]
        have hle : Real.toNNReal |τ (p.1.2, p.2)| ≤
            Finset.univ.sup (fun g : α₁ × β ↦ Real.toNNReal |τ g|) :=
          Finset.le_sup (f := fun g : α₁ × β ↦ Real.toNNReal |τ g|) (Finset.mem_univ (p.1.2, p.2))
        simpa [Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hle

/-- Reindexing an ancilla matrix along an equivalence `e : α₁ ≃ α₂` preserves unitarity. -/
theorem reindex_ancilla_mem_unitaryGroup {α₁ α₂ β : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β]
    (e : α₁ ≃ α₂) {U : Matrix (α₁ × β) (α₁ × β) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α₁ × β) ℂ) :
    Matrix.reindex (e.prodCongr (Equiv.refl β)) (e.prodCongr (Equiv.refl β)) U ∈
      Matrix.unitaryGroup (α₂ × β) ℂ := by
  let e' := e.prodCongr (Equiv.refl β)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.one_apply]
  have hsum : ∑ r : α₂ × β, U (e'.symm p) (e'.symm r) * star (U (e'.symm q) (e'.symm r)) =
      ∑ r : α₁ × β, U (e'.symm p) r * star (U (e'.symm q) r) :=
    Fintype.sum_equiv e'.symm _ _ (fun _ ↦ rfl)
  change (∑ r : α₂ × β, U (e'.symm p) (e'.symm r) * star (U (e'.symm q) (e'.symm r))) = _
  rw [hsum]
  have hunit := Matrix.mem_unitaryGroup_iff.mp hU
  have hent := congrFun (congrFun hunit (e'.symm p)) (e'.symm q)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] at hent
  rw [hent]
  simp [e'.symm.injective.eq_iff]

/-- Reindex the `α` ancilla wire of a single `CatalyticStep` along an equivalence `e : α₁ ≃ α₂`. -/
def CatalyticStep.reindex {β α₁ α₂ ι : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β]
    (e : α₁ ≃ α₂) : CatalyticStep β α₁ ι → CatalyticStep β α₂ ι
  | .ancillaGate U hU =>
      .ancillaGate (Matrix.reindex (e.prodCongr (Equiv.refl β)) (e.prodCongr (Equiv.refl β)) U)
        (reindex_ancilla_mem_unitaryGroup e hU)
  | .ctrlBlockEncoding P => .ctrlBlockEncoding (P ∘ e.symm)
  | .ctrlBlockEncodingAdj P => .ctrlBlockEncodingAdj (P ∘ e.symm)
  | .ctrlTimeEvol τ => .ctrlTimeEvol fun p ↦ τ (e.symm p.1, p.2)

/-- Reindex an entire circuit along `e : α₁ ≃ α₂`. -/
def reindexCircuit {β α₁ α₂ ι : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β]
    (e : α₁ ≃ α₂) (c : List (CatalyticStep β α₁ ι)) : List (CatalyticStep β α₂ ι) :=
  c.map (CatalyticStep.reindex e)

/-- Induced equivalence `((α₁ × β) × ι) ≃ ((α₂ × β) × ι)` from `e : α₁ ≃ α₂`. -/
def ancillaWireEquiv {α₁ α₂ β ι : Type*} (e : α₁ ≃ α₂) :
    ((α₁ × β) × ι) ≃ ((α₂ × β) × ι) :=
  (e.prodCongr (Equiv.refl β)).prodCongr (Equiv.refl ι)

/-- Evaluation of a reindexed step equals `Matrix.reindex` of the original step. -/
theorem CatalyticStep.eval_reindex {β α₁ α₂ ι : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (e : α₁ ≃ α₂) (s : CatalyticStep β α₁ ι) :
    (s.reindex e).eval H V_A =
      Matrix.reindex (ancillaWireEquiv e) (ancillaWireEquiv e) (s.eval H V_A) := by
  cases s with
  | ancillaGate U hU =>
    ext p q
    rcases p with ⟨⟨pa, pb⟩, pi⟩; rcases q with ⟨⟨qa, qb⟩, qi⟩
    simp [CatalyticStep.reindex, CatalyticStep.eval, ancillaWireEquiv, Matrix.reindex_apply]
  | ctrlBlockEncoding P =>
    ext p q
    rcases p with ⟨⟨pa, pb⟩, pi⟩; rcases q with ⟨⟨qa, qb⟩, qi⟩
    simp [CatalyticStep.reindex, CatalyticStep.eval, ancillaWireEquiv, Matrix.reindex_apply,
      e.symm.injective.eq_iff]
  | ctrlBlockEncodingAdj P =>
    ext p q
    rcases p with ⟨⟨pa, pb⟩, pi⟩; rcases q with ⟨⟨qa, qb⟩, qi⟩
    simp [CatalyticStep.reindex, CatalyticStep.eval, ancillaWireEquiv, Matrix.reindex_apply,
      e.symm.injective.eq_iff]
  | ctrlTimeEvol τ =>
    ext p q
    rcases p with ⟨⟨pa, pb⟩, pi⟩; rcases q with ⟨⟨qa, qb⟩, qi⟩
    simp [CatalyticStep.reindex, CatalyticStep.eval, ancillaWireEquiv, Matrix.reindex_apply,
      e.symm.injective.eq_iff]

/-- Evaluation of a reindexed circuit equals `Matrix.reindex` of the original circuit. -/
theorem evalCircuit_reindexCircuit {β α₁ α₂ ι : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (e : α₁ ≃ α₂) (c : List (CatalyticStep β α₁ ι)) :
    evalCircuit H V_A (reindexCircuit e c) =
      Matrix.reindex (ancillaWireEquiv e) (ancillaWireEquiv e) (evalCircuit H V_A c) := by
  induction c with
  | nil =>
    ext p q
    simp [reindexCircuit, evalCircuit, Matrix.reindex_apply, Matrix.one_apply,
      (ancillaWireEquiv e).symm.injective.eq_iff]
  | cons s rest ih =>
    rw [reindexCircuit, List.map_cons, evalCircuit, ← reindexCircuit, ih,
      CatalyticStep.eval_reindex, evalCircuit]
    ext p q
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (ancillaWireEquiv e).symm _ _ fun _ ↦ rfl

/-- Reindexing preserves `circuitBlockEncodingCalls`. -/
theorem circuitBlockEncodingCalls_reindexCircuit {β α₁ α₂ ι : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β]
    (e : α₁ ≃ α₂) (c : List (CatalyticStep β α₁ ι)) :
    circuitBlockEncodingCalls (reindexCircuit e c) = circuitBlockEncodingCalls c := by
  induction c with
  | nil => rfl
  | cons s rest ih =>
    rw [reindexCircuit, List.map_cons, circuitBlockEncodingCalls, ← reindexCircuit, ih,
      circuitBlockEncodingCalls]
    cases s <;> rfl

/-- Reindexing preserves `circuitEvolutionTime`. -/
theorem circuitEvolutionTime_reindexCircuit {β α₁ α₂ ι : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β] [DecidableEq β]
    (e : α₁ ≃ α₂) (c : List (CatalyticStep β α₁ ι)) :
    circuitEvolutionTime (reindexCircuit e c) = circuitEvolutionTime c := by
  induction c with
  | nil => rfl
  | cons s rest ih =>
    rw [reindexCircuit, List.map_cons, circuitEvolutionTime, ← reindexCircuit, ih,
      circuitEvolutionTime]
    congr 1
    cases s with
    | ancillaGate U hU => rfl
    | ctrlBlockEncoding P => rfl
    | ctrlBlockEncodingAdj P => rfl
    | ctrlTimeEvol τ =>
      simp only [CatalyticStep.reindex, CatalyticStep.evolutionTime]
      congr 1
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun g _ ↦ ?_
        exact Finset.le_sup (f := fun p : α₁ × β ↦ Real.toNNReal |τ p|)
          (Finset.mem_univ (e.symm g.1, g.2))
      · refine Finset.sup_le fun g _ ↦ ?_
        have h := Finset.le_sup (f := fun p : α₂ × β ↦ Real.toNNReal |τ (e.symm p.1, p.2)|)
          (Finset.mem_univ (e g.1, g.2))
        simpa using h

/-- Call count of an ancilla gate step is `0`. -/
@[simp] theorem CatalyticStep.blockEncodingCalls_ancillaGate {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ) :
    (CatalyticStep.ancillaGate (ι := ι) U hU).blockEncodingCalls = 0 := by rfl

/-- Call count of a controlled block-encoding step is `1`. -/
@[simp] theorem CatalyticStep.blockEncodingCalls_ctrlBlockEncoding {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (P : α → Bool) :
    (CatalyticStep.ctrlBlockEncoding (β := β) (ι := ι) P).blockEncodingCalls = 1 := by rfl

/-- Call count of a controlled adjoint block-encoding step is `1`. -/
@[simp] theorem CatalyticStep.blockEncodingCalls_ctrlBlockEncodingAdj {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (P : α → Bool) :
    (CatalyticStep.ctrlBlockEncodingAdj (β := β) (ι := ι) P).blockEncodingCalls = 1 := by rfl

/-- Call count of a controlled time-evolution step is `0`. -/
@[simp] theorem CatalyticStep.blockEncodingCalls_ctrlTimeEvol {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (τ : α × β → ℝ) :
    (CatalyticStep.ctrlTimeEvol (ι := ι) τ).blockEncodingCalls = 0 := by rfl

/-- Evolution time of an ancilla gate step is `0`. -/
@[simp] theorem CatalyticStep.evolutionTime_ancillaGate {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ) :
    (CatalyticStep.ancillaGate (ι := ι) U hU).evolutionTime = 0 := by rfl

/-- Evolution time of a controlled block-encoding step is `0`. -/
@[simp] theorem CatalyticStep.evolutionTime_ctrlBlockEncoding {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (P : α → Bool) :
    (CatalyticStep.ctrlBlockEncoding (β := β) (ι := ι) P).evolutionTime = 0 := by rfl

/-- Evolution time of a controlled adjoint block-encoding step is `0`. -/
@[simp] theorem CatalyticStep.evolutionTime_ctrlBlockEncodingAdj {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (P : α → Bool) :
    (CatalyticStep.ctrlBlockEncodingAdj (β := β) (ι := ι) P).evolutionTime = 0 := by rfl

/-- Evaluation of an ancilla gate step is `U ⊗ₖ 1`. -/
theorem CatalyticStep.eval_ancillaGate {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (U : Matrix (α × β) (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ) :
    (CatalyticStep.ancillaGate (ι := ι) U hU).eval H V_A = U ⊗ₖ (1 : Matrix ι ι ℂ) := by rfl

/-- Entry formula for `eval` on a controlled block-encoding step. -/
theorem CatalyticStep.eval_ctrlBlockEncoding_apply {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (P : α → Bool) (p q : (α × β) × ι) :
    (CatalyticStep.ctrlBlockEncoding (β := β) (ι := ι) P).eval H V_A p q =
      if p.1.1 = q.1.1 then
        if P p.1.1 then V_A (p.1.2, p.2) (q.1.2, q.2)
        else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
      else 0 := by rfl

/-- Entry formula for `eval` on a controlled adjoint block-encoding step. -/
theorem CatalyticStep.eval_ctrlBlockEncodingAdj_apply {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (P : α → Bool) (p q : (α × β) × ι) :
    (CatalyticStep.ctrlBlockEncodingAdj (β := β) (ι := ι) P).eval H V_A p q =
      if p.1.1 = q.1.1 then
        if P p.1.1 then V_Aᴴ (p.1.2, p.2) (q.1.2, q.2)
        else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
      else 0 := by rfl

/-- Entry formula for `eval` on a controlled time-evolution step. -/
theorem CatalyticStep.eval_ctrlTimeEvol_apply {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (τ : α × β → ℝ) (p q : (α × β) × ι) :
    (CatalyticStep.ctrlTimeEvol (ι := ι) τ).eval H V_A p q =
      if p.1 = q.1 then timeEvolution H (τ p.1) p.2 q.2 else 0 := by rfl

/-- Evaluation of the empty circuit is `1`. -/
@[simp] theorem evalCircuit_nil {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ) :
    evalCircuit H V_A ([] : List (CatalyticStep β α ι)) = 1 := by rfl

/-- Evaluation of `s :: rest` is `evalCircuit rest * s.eval`. -/
@[simp] theorem evalCircuit_cons {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (s : CatalyticStep β α ι) (rest : List (CatalyticStep β α ι)) :
    evalCircuit H V_A (s :: rest) = evalCircuit H V_A rest * s.eval H V_A := by rfl

/-- Call count of the empty circuit is `0`. -/
@[simp] theorem circuitBlockEncodingCalls_nil {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    circuitBlockEncodingCalls ([] : List (CatalyticStep β α ι)) = 0 := by rfl

/-- Call count of `s :: rest` is `s.blockEncodingCalls + circuitBlockEncodingCalls rest`. -/
@[simp] theorem circuitBlockEncodingCalls_cons {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : CatalyticStep β α ι) (rest : List (CatalyticStep β α ι)) :
    circuitBlockEncodingCalls (s :: rest) =
      s.blockEncodingCalls + circuitBlockEncodingCalls rest := by rfl

/-- Evolution time of the empty circuit is `0`. -/
@[simp] theorem circuitEvolutionTime_nil {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    circuitEvolutionTime ([] : List (CatalyticStep β α ι)) = 0 := by rfl

/-- Evolution time of `s :: rest` is `s.evolutionTime + circuitEvolutionTime rest`. -/
@[simp] theorem circuitEvolutionTime_cons {β α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : CatalyticStep β α ι) (rest : List (CatalyticStep β α ι)) :
    circuitEvolutionTime (s :: rest) = s.evolutionTime + circuitEvolutionTime rest := by rfl

/-- Entry formula for `blockCtrlMatrix`. -/
theorem blockCtrlMatrix_apply {α₀ α₁ β ι : Type*}
    [DecidableEq α₀] [DecidableEq α₁] [DecidableEq β] [DecidableEq ι]
    (Q : α₀ → Bool) (M : Matrix ((α₁ × β) × ι) ((α₁ × β) × ι) ℂ)
    (p q : ((α₀ × α₁) × β) × ι) :
    blockCtrlMatrix Q M p q =
      if p.1.1.1 = q.1.1.1 then
        if Q p.1.1.1 then M ((p.1.1.2, p.1.2), p.2) ((q.1.1.2, q.1.2), q.2)
        else if p.1.1.2 = q.1.1.2 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
      else 0 := by rfl

/-- Action of `ancillaWireEquiv e` on `((a, b), i)`. -/
@[simp] theorem ancillaWireEquiv_apply {α₁ α₂ β ι : Type*} (e : α₁ ≃ α₂)
    (p : (α₁ × β) × ι) :
    ancillaWireEquiv e p = ((e p.1.1, p.1.2), p.2) := by rfl

/-- Action of `(ancillaWireEquiv e).symm` on `((a, b), i)`. -/
@[simp] theorem ancillaWireEquiv_symm_apply {α₁ α₂ β ι : Type*} (e : α₁ ≃ α₂)
    (p : (α₂ × β) × ι) :
    (ancillaWireEquiv e).symm p = ((e.symm p.1.1, p.1.2), p.2) := by rfl

end QueryCircuitModel

end Papers.arxiv_2512_10247
