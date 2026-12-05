module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Duan, Ehab Al-Shaer, "Outsourcing
   SAT-based Verification Computations in Network Security", arXiv:2505.16137,
   https://arxiv.org/abs/2505.16137. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.16137/README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2505_16137.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Outsourcing Security, Variable Permutations, and Matrix Multiplication Randomization

This module formalizes Sections 2.3, 3.1, and 3.2 of Qi Duan and Ehab Al-Shaer,
*"Outsourcing SAT-based Verification Computations in Network Security"* (`arXiv:2505.16137`):

- **Section 2.3 (`main.tex:365-401`)**: Non-vacuity and structural sufficiency lemmas for
  `OutsourcingProtocol.IsFullOutsourceSecure` and `OutsourcingProtocol.IsInstancePrivate`.
- **Section 3.1 (`main.tex:417-427`)**: Variable permutation and negation flipping
  (`permuteFlipCNF`), proving satisfiability and model-count preservation together with
  invariance of occurrence counts, clause lengths, and solution Hamming distances.
- **Section 3.2 (`main.tex:430-566`)**:
  - Verification of the paper's worked 3SAT-to-0/1-linear-system example (`main.tex:488-492`).
  - **Theorem 1 (`main.tex:512-534`)**: Complete soundness, completeness, and equisatisfiability
    between a 3SAT instance `φ` and its randomized 0/1 linear system `R A X = R B` for any
    full-rank `m × m` matrix `R` over a characteristic-zero integral domain.
  - **Theorem 2, Part 1 (`main.tex:537-553`)**: Full row rank `rank A = m`, exact column-kernel
    characterization `(∃ R ∈ GL_m(F), R A = M) ↔ ker M = ker A`, the basis-replacement construction
    `R = A₂ A₁⁻¹`, and the sharp characterization + counterexample under the Step-2 0/1 restriction
    on `R` (`main.tex:478`).
  - **Theorem 2, Part 2 (`main.tex:539-540`, instance-privacy refutation)**: Direct recovery of
    `(R, A, B)`
    from `(R A, R B)` via the dummy columns, and a concrete PPT distinguisher refuting
    `IsInstancePrivate` (`Cslib.Crypto.ComputationallyIndistinguishable`) on an explicit pair of
    equivalent 4-variable 3-clause 3SAT formulas—even under arbitrary full-rank `R` and arbitrary
    column permutations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_16137

open Cslib.Logic.PL Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Matrix

/-! ## Section 2.3: Structural Lemmas & Non-Vacuity of Security Definitions -/

/-- Any correct outsourcing protocol whose query distribution depends only on the solution set of
the input satisfies Definition 2 (`IsInstancePrivate`). -/
theorem OutsourcingProtocol.isInstancePrivate_of_queryView_eq {In Out State : Type}
    {P : OutsourcingProtocol In Out State} {alg : In → Out → Prop}
    (himp : P.Implements alg)
    (hview : ∀ x x' : In, (∀ y : Out, alg x y ↔ alg x' y) → P.queryView x = P.queryView x') :
    P.IsInstancePrivate alg :=
  (P.isInstancePrivate_iff alg).2
    ⟨himp, fun x x' hsol ↦ hview x x' hsol ▸ ComputationallyIndistinguishable.refl _⟩

/-- Non-vacuity of Definitions 1 and 2 (`main.tex:365-401`): a trivial protocol on `Bool` inputs
and `Bool` outputs implementing the constant-true specification with constant outsourced queries
satisfies both `IsFullOutsourceSecure` and `IsInstancePrivate`. -/
theorem outsourcing_security_nonvacuity :
    ∃ (P : OutsourcingProtocol Bool Bool Bool),
      P.IsFullOutsourceSecure encBool encBool (fun _ y ↦ y = true) ∧
      P.IsInstancePrivate (fun _ y ↦ y = true) := by
  let P : OutsourcingProtocol Bool Bool Bool :=
    { randomize := fun _ _ ↦ pure ([], false)
      solve := fun _ _ ↦ pure []
      derandomize := fun _ _ ↦ true }
  have himp : P.Implements (fun _ y ↦ y = true) := by
    rw [OutsourcingProtocol.implements_iff]
    intro n x y hy
    rw [OutsourcingProtocol.exec_eq] at hy
    simpa [P] using hy
  refine ⟨P, ?_, ?_⟩
  · rw [OutsourcingProtocol.isFullOutsourceSecure_iff]
    refine ⟨himp, ?_⟩
    intro env malServer henv _hmal
    let sim₁ : ℕ → List Bool → Cslib.ProbComp (List Bool) :=
      fun n input ↦ Prod.snd <$> env n input
    let sim₂ : ℕ → List Bool → Cslib.ProbComp (List Bool) :=
      fun _ _ ↦ pure (encPair encBits encBits ([], encBool true))
    have hsim₁ : IsPPT encBits sim₁ := by
      have hproj : ComputableInPolyTime (fun p : Bool × List Bool ↦ p.2)
          (encPair encBool encBits) encBits := ComputableInPolyTime.snd encBool encBits
      exact IsPPTOn.isPPT (IsPPTOn.map henv.on hproj)
    have hsim₂ : IsPPT encBits sim₂ :=
      (ComputableInPolyTime.const (encPair encBits encBits ([], encBool true))).isPPT
    refine ⟨sim₁, sim₂, hsim₁, hsim₂, ?_⟩
    have heq : P.realAdversarialView encBool env malServer =
        simulatedOutsourcingView sim₁ sim₂ := by
      funext n
      rw [OutsourcingProtocol.realAdversarialView_eq, simulatedOutsourcingView_eq]
      simp only [P, sim₁, sim₂]
      simp [Cslib.ProbComp.eval_bind, PMF.map, Function.comp_def, PMF.bind_const]
    rw [heq]
    exact ComputationallyIndistinguishable.refl _
  · refine P.isInstancePrivate_of_queryView_eq himp ?_
    intro x x' _
    funext n
    rw [OutsourcingProtocol.queryView_eq, OutsourcingProtocol.queryView_eq]

/-! ## Section 3.1: Permutation of Variables and Negation Flipping (`main.tex:417-427`) -/

/-- Apply variable permutation `π` and polarity flip mask `flip` to a single literal. -/
def permuteFlipLiteral {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (l : Literal V) : Literal V :=
  (π l.1, xor l.2 (flip l.1))

/-- Apply variable permutation `π` and polarity flip mask `flip` to a clause. -/
def permuteFlipClause {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (c : Clause V) : Clause V :=
  c.map (permuteFlipLiteral π flip)

/-- Apply variable permutation `π` and polarity flip mask `flip` to a CNF formula
(`main.tex:418-426`). -/
def permuteFlipCNF {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (φ : CNF V) : CNF V :=
  φ.map (permuteFlipClause π flip)

/-- Pullback of an assignment `τ` along variable permutation `π` and polarity flip `flip`. -/
def unpermuteFlipAssignment {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (τ : V → Bool) : V → Bool :=
  fun v ↦ xor (τ (π v)) (flip v)

/-- Pushforward of an assignment `σ` along variable permutation `π` and polarity flip `flip`. -/
def permuteFlipAssignment {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (σ : V → Bool) : V → Bool :=
  fun w ↦ xor (σ (π.symm w)) (flip (π.symm w))

/-- Pointwise evaluation of `unpermuteFlipAssignment`. -/
theorem unpermuteFlipAssignment_apply {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (τ : V → Bool) (v : V) :
    unpermuteFlipAssignment π flip τ v = xor (τ (π v)) (flip v) := by rfl

/-- Pointwise evaluation of `permuteFlipAssignment`. -/
theorem permuteFlipAssignment_apply {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (σ : V → Bool) (w : V) :
    permuteFlipAssignment π flip σ w = xor (σ (π.symm w)) (flip (π.symm w)) := by rfl

@[simp]
theorem unpermuteFlipAssignment_permuteFlipAssignment {V : Type*}
    (π : Equiv.Perm V) (flip : V → Bool) (σ : V → Bool) :
    unpermuteFlipAssignment π flip (permuteFlipAssignment π flip σ) = σ := by
  funext v
  simp only [unpermuteFlipAssignment, permuteFlipAssignment, Equiv.symm_apply_apply]
  cases σ v <;> cases flip v <;> rfl

@[simp]
theorem permuteFlipAssignment_unpermuteFlipAssignment {V : Type*}
    (π : Equiv.Perm V) (flip : V → Bool) (τ : V → Bool) :
    permuteFlipAssignment π flip (unpermuteFlipAssignment π flip τ) = τ := by
  funext w
  simp only [permuteFlipAssignment, unpermuteFlipAssignment, Equiv.apply_symm_apply]
  cases τ w <;> cases flip (π.symm w) <;> rfl

theorem eval_permuteFlipLiteral {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (τ : V → Bool) (l : Literal V) :
    Literal.eval τ (permuteFlipLiteral π flip l) =
      Literal.eval (unpermuteFlipAssignment π flip τ) l := by
  rcases l with ⟨v, b⟩
  simp only [permuteFlipLiteral, Literal.eval_mk, unpermuteFlipAssignment]
  cases τ (π v) <;> cases b <;> cases flip v <;> rfl

theorem eval_permuteFlipClause {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (τ : V → Bool) (c : Clause V) :
    (permuteFlipClause π flip c).eval τ = c.eval (unpermuteFlipAssignment π flip τ) := by
  induction c with
  | nil => simp [permuteFlipClause, Clause.eval_nil]
  | cons l rest ih =>
    simp only [permuteFlipClause, List.map_cons, Clause.eval_cons, eval_permuteFlipLiteral]
    rw [← permuteFlipClause, ih]

theorem eval_permuteFlipCNF {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (τ : V → Bool) (φ : CNF V) :
    (permuteFlipCNF π flip φ).eval τ = φ.eval (unpermuteFlipAssignment π flip τ) := by
  induction φ with
  | nil => simp [permuteFlipCNF, CNF.eval_nil]
  | cons c rest ih =>
    simp only [permuteFlipCNF, List.map_cons, CNF.eval_cons, eval_permuteFlipClause]
    rw [← permuteFlipCNF, ih]

/-- Variable permutation and negation flipping preserve CNF satisfiability (`main.tex:418-426`). -/
theorem satisfiable_permuteFlipCNF_iff {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (φ : CNF V) :
    (permuteFlipCNF π flip φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨unpermuteFlipAssignment π flip τ, by rwa [← eval_permuteFlipCNF]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨permuteFlipAssignment π flip σ, ?_⟩
    rw [eval_permuteFlipCNF, unpermuteFlipAssignment_permuteFlipAssignment]
    exact hσ

theorem vars_permuteFlipCNF {V : Type*} (π : Equiv.Perm V) (flip : V → Bool) (φ : CNF V) :
    (permuteFlipCNF π flip φ).vars = φ.vars.map π := by
  induction φ with
  | nil => simp [CNF.vars, permuteFlipCNF]
  | cons c rest ih =>
    simp only [CNF.vars, permuteFlipCNF, permuteFlipClause,
      List.map_cons, List.flatten_cons, List.map_append, List.map_map] at ih ⊢
    rw [ih]
    rfl

/-- Variable permutation and negation flipping preserve exact variable occurrence counts modulo
`π` (`main.tex:423-426`: statistical properties are unchanged). -/
theorem occurrences_permuteFlipCNF {V : Type*} [DecidableEq V]
    (π : Equiv.Perm V) (flip : V → Bool) (φ : CNF V) (v : V) :
    (permuteFlipCNF π flip φ).occurrences (π v) = φ.occurrences v := by
  simp only [CNF.occurrences, permuteFlipCNF, List.countP_map]
  refine List.countP_congr fun c _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [decide_eq_true_iff, decide_eq_true_iff]
  simp only [permuteFlipClause, permuteFlipLiteral, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, heq⟩
    exact ⟨l, hl, π.injective heq⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨(π l.1, xor l.2 (flip l.1)), ⟨l, hl, rfl⟩, rfl⟩

/-- Variable permutation and negation flipping preserve the multiset of clause lengths. -/
theorem clause_lengths_permuteFlipCNF {V : Type*} (π : Equiv.Perm V) (flip : V → Bool)
    (φ : CNF V) :
    (permuteFlipCNF π flip φ).map List.length = φ.map List.length := by
  simp [permuteFlipCNF, permuteFlipClause]

/-- Variable permutation and negation flipping preserve the exact `CNF.modelCount`. -/
theorem modelCount_permuteFlipCNF {V : Type*} [DecidableEq V]
    (π : Equiv.Perm V) (flip : V → Bool) (φ : CNF V) :
    (permuteFlipCNF π flip φ).modelCount = φ.modelCount := by
  classical
  have h1 := CNF.modelCount_eq_card_filter (φ := permuteFlipCNF π flip φ)
    (ι := φ.vars.toFinset → Bool)
    (f := fun τ v ↦ unpermuteFlipAssignment π flip τ v.1)
    (P := fun a ↦ φ.eval (φ.extendAssignment a) = true)
    (by
      intro τ₁ τ₂ _ _
      constructor
      · intro h w hw
        rw [vars_permuteFlipCNF, List.mem_map] at hw
        rcases hw with ⟨v, hv, rfl⟩
        have hvv := congrFun h ⟨v, List.mem_toFinset.2 hv⟩
        simp only [unpermuteFlipAssignment] at hvv
        cases h1 : τ₁ (π v) <;> cases h2 : τ₂ (π v) <;> cases h3 : flip v <;>
          simp [h1, h2, h3] at hvv ⊢
      · intro h
        funext ⟨v, hv⟩
        have hv' : π v ∈ (permuteFlipCNF π flip φ).vars := by
          rw [vars_permuteFlipCNF]
          exact List.mem_map_of_mem (List.mem_toFinset.1 hv)
        simp only [unpermuteFlipAssignment, h (π v) hv'])
    (by
      intro a
      constructor
      · intro ha
        refine ⟨permuteFlipAssignment π flip (φ.extendAssignment a), ?_, ?_⟩
        · rw [eval_permuteFlipCNF, unpermuteFlipAssignment_permuteFlipAssignment]
          exact ha
        · funext ⟨v, hv⟩
          rw [unpermuteFlipAssignment_permuteFlipAssignment,
            CNF.extendAssignment_of_mem _ (List.mem_toFinset.1 hv)]
      · rintro ⟨τ, hτ, hEq⟩
        rw [eval_permuteFlipCNF] at hτ
        have hcongr : ∀ v ∈ φ.vars,
            φ.extendAssignment a v = unpermuteFlipAssignment π flip τ v := by
          intro v hv
          rw [CNF.extendAssignment_of_mem _ hv]
          exact (congrFun hEq ⟨v, List.mem_toFinset.2 hv⟩).symm
        rw [CNF.eval_congr hcongr]
        exact hτ)
  have h2 := CNF.modelCount_eq_card_filter (φ := φ)
    (ι := φ.vars.toFinset → Bool)
    (f := fun σ v ↦ σ v.1)
    (P := fun a ↦ φ.eval (φ.extendAssignment a) = true)
    (by
      intro σ₁ σ₂ _ _
      constructor
      · intro h v hv
        exact congrFun h ⟨v, List.mem_toFinset.2 hv⟩
      · intro h
        funext ⟨v, hv⟩
        exact h v (List.mem_toFinset.1 hv))
    (by
      intro a
      constructor
      · intro ha
        refine ⟨φ.extendAssignment a, ha, ?_⟩
        funext ⟨v, hv⟩
        exact CNF.extendAssignment_of_mem _ (List.mem_toFinset.1 hv)
      · rintro ⟨σ, hσ, hEq⟩
        have hcongr : ∀ v ∈ φ.vars, φ.extendAssignment a v = σ v := by
          intro v hv
          rw [CNF.extendAssignment_of_mem _ hv]
          exact (congrFun hEq ⟨v, List.mem_toFinset.2 hv⟩).symm
        rw [CNF.eval_congr hcongr]
        exact hσ)
  rw [h1, h2]

/-- Variable permutation and negation flipping preserve Hamming distance between solutions
(`main.tex:423-426`: relationships among solutions such as complementarity remain unchanged). -/
theorem hammingDist_permuteFlipAssignment {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (flip : V → Bool) (σ₁ σ₂ : V → Bool) :
    hammingDist (permuteFlipAssignment π flip σ₁) (permuteFlipAssignment π flip σ₂) =
      hammingDist σ₁ σ₂ := by
  classical
  simp only [hammingDist]
  refine Finset.card_bij (fun w _ ↦ π.symm w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, fun heq ↦ hw.2 ?_⟩
    simp only [permuteFlipAssignment, heq]
  · intro w₁ _ w₂ _ h
    exact π.symm.injective h
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨π v, ?_, Equiv.symm_apply_apply π v⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun heq ↦ hv.2 ?_⟩
    simp only [permuteFlipAssignment, Equiv.symm_apply_apply] at heq
    cases h1 : σ₁ v <;> cases h2 : σ₂ v <;> cases h3 : flip v <;> simp [h1, h2, h3] at heq ⊢

/-! ## Section 3.2: Worked Example & Theorem 1 (`main.tex:488-534`) -/

/-- Worked 3SAT example from `main.tex:488-492`: `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ x₂ ∨ ¬x₃)`. -/
def workedExample3SAT : ThreeSAT 3 2
  | ⟨0, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, true)
      | ⟨2, _⟩ => (⟨2, by omega⟩, true)
  | ⟨1, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, false)
      | ⟨1, _⟩ => (⟨1, by omega⟩, true)
      | ⟨2, _⟩ => (⟨2, by omega⟩, false)

/-- Verification of the first linear equation `x₁ + x₂ + x₃ + x₄ + x₅ = 3` in the worked example
(`main.tex:491`). -/
theorem workedExample_eq0 (X : Fin 7 → ℤ) :
    (clauseMatrix ℤ workedExample3SAT *ᵥ X) 0 = clauseRHS ℤ workedExample3SAT 0 ↔
      X 0 + X 1 + X 2 + X 3 + X 4 = 3 := by
  rw [clauseMatrix_mulVec_eq_rhs_iff]
  simp only [Fin.sum_univ_three, workedExample3SAT, literalLinearValue_pos, varCol_eq_mk,
    dummyCol1_eq_mk, dummyCol2_eq_mk]
  rfl

/-- Verification of the second linear equation `-x₁ + x₂ - x₃ + x₆ + x₇ = 1` in the worked
example (`main.tex:492`). -/
theorem workedExample_eq1 (X : Fin 7 → ℤ) :
    (clauseMatrix ℤ workedExample3SAT *ᵥ X) 1 = clauseRHS ℤ workedExample3SAT 1 ↔
      -X 0 + X 1 - X 2 + X 5 + X 6 = 1 := by
  rw [clauseMatrix_mulVec_eq_rhs_iff]
  simp only [Fin.sum_univ_three, workedExample3SAT, literalLinearValue_pos, literalLinearValue_neg,
    varCol_eq_mk, dummyCol1_eq_mk, dummyCol2_eq_mk]
  have h1 : (⟨0, by omega⟩ : Fin 7) = 0 := rfl
  have h2 : (⟨1, by omega⟩ : Fin 7) = 1 := rfl
  have h3 : (⟨2, by omega⟩ : Fin 7) = 2 := rfl
  have h5 : (⟨5, by omega⟩ : Fin 7) = 5 := rfl
  have h6 : (⟨6, by omega⟩ : Fin 7) = 6 := rfl
  change (1 - X 0 + X 1 + (1 - X 2)) + X 5 + X 6 = 3 ↔ _
  constructor <;> intro h <;> linarith

/-- Left-multiplication by a full-rank square matrix (`R.det ≠ 0`) over an integral domain is
injective on column vectors. -/
theorem mulVec_eq_iff_of_det_ne_zero {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    {R : Matrix (Fin m) (Fin m) K} (hR : R.det ≠ 0) (u v : Fin m → K) :
    R *ᵥ u = R *ᵥ v ↔ u = v := by
  constructor
  · intro h
    have hadj : R.adjugate *ᵥ (R *ᵥ u) = R.adjugate *ᵥ (R *ᵥ v) := congrArg (R.adjugate *ᵥ ·) h
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, smul_mulVec,
      one_mulVec, one_mulVec] at hadj
    funext i
    have hi : R.det * u i = R.det * v i := congrFun hadj i
    exact mul_left_cancel₀ hR hi
  · intro h
    rw [h]

/-- Construct the dummy-variable completion `X ∈ {0, 1}^{n + 2m}` of a Boolean assignment `σ`
following the exact rule in `main.tex:496-505`: if clause `i` has `k ∈ {1, 2, 3}` satisfied
literals, set `3 - k` of its two dummy variables to `1` and the remaining to `0`. -/
def extendToLinearSol (K : Type*) [Zero K] [One K] {n m : ℕ}
    (φ : ThreeSAT n m) (σ : Fin n → Bool) : Fin (n + 2 * m) → K :=
  fun col ↦
    match (colEquiv n m).symm col with
    | Sum.inl j => boolToZeroOne K (σ j)
    | Sum.inr (i, ⟨0, _⟩) => if (φ i).satLiteralCount σ ≤ 2 then 1 else 0
    | Sum.inr (i, ⟨1, _⟩) => if (φ i).satLiteralCount σ ≤ 1 then 1 else 0

@[simp]
theorem extendToLinearSol_varCol (K : Type*) [Zero K] [One K] {n m : ℕ}
    (φ : ThreeSAT n m) (σ : Fin n → Bool) (j : Fin n) :
    extendToLinearSol K φ σ (varCol j) = boolToZeroOne K (σ j) := by
  simp [extendToLinearSol]

@[simp]
theorem extendToLinearSol_dummyCol1 (K : Type*) [Zero K] [One K] {n m : ℕ}
    (φ : ThreeSAT n m) (σ : Fin n → Bool) (i : Fin m) :
    extendToLinearSol K φ σ (dummyCol1 i) = if (φ i).satLiteralCount σ ≤ 2 then 1 else 0 := by
  simp [extendToLinearSol]

@[simp]
theorem extendToLinearSol_dummyCol2 (K : Type*) [Zero K] [One K] {n m : ℕ}
    (φ : ThreeSAT n m) (σ : Fin n → Bool) (i : Fin m) :
    extendToLinearSol K φ σ (dummyCol2 i) = if (φ i).satLiteralCount σ ≤ 1 then 1 else 0 := by
  simp [extendToLinearSol]

theorem isZeroOneVec_extendToLinearSol (K : Type*) [Zero K] [One K] {n m : ℕ}
    (φ : ThreeSAT n m) (σ : Fin n → Bool) :
    IsZeroOneVec (extendToLinearSol K φ σ) := by
  rw [isZeroOneVec_iff]
  intro col
  unfold extendToLinearSol
  rcases (colEquiv n m).symm col with j | ⟨i, ⟨k, hk⟩⟩
  · cases h : σ j <;> simp [h]
  · interval_cases k
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      split_ifs <;> simp

theorem extractAssignment_extendToLinearSol {K : Type*} [Semiring K] [Nontrivial K]
    [DecidableEq K] {n m : ℕ} (φ : ThreeSAT n m) (σ : Fin n → Bool) :
    extractAssignment (extendToLinearSol K φ σ) = σ := by
  funext j
  simp [zeroOneToBool_boolToZeroOne]

/-- **Theorem 1, Soundness (`main.tex:512-515, 529-532`)**: Any 0/1 solution `X` to the randomized
linear system `R A X = R B` (for any full-rank `R` over a characteristic-zero integral domain)
restricts via `1 ↦ true`, `0 ↦ false` to a satisfying assignment of the original 3SAT instance. -/
theorem theorem_1_soundness {K : Type*} [CommRing K] [IsDomain K] [CharZero K] [DecidableEq K]
    {n m : ℕ} (φ : ThreeSAT n m) {R : Matrix (Fin m) (Fin m) K} (hR : R.det ≠ 0)
    {X : Fin (n + 2 * m) → K} (h01 : IsZeroOneVec X)
    (hsol : (R * clauseMatrix K φ) *ᵥ X = R *ᵥ clauseRHS K φ) :
    φ.toCNF.eval (extractAssignment X) = true := by
  rw [isZeroOneVec_iff] at h01
  rw [← mulVec_mulVec] at hsol
  have hAB : clauseMatrix K φ *ᵥ X = clauseRHS K φ :=
    (mulVec_eq_iff_of_det_ne_zero hR _ _).1 hsol
  rw [ThreeSAT.eval_toCNF_eq_true_iff]
  intro i
  have hi := (clauseMatrix_mulVec_eq_rhs_iff φ X i).1 (congrFun hAB i)
  have hvarEq : (fun j : Fin n ↦ X (varCol j)) =
      (fun j : Fin n ↦ boolToZeroOne K (extractAssignment X j)) := by
    funext j
    rw [extractAssignment_apply]
    exact (boolToZeroOne_zeroOneToBool (h01 (varCol j))).symm
  rw [hvarEq, sum_literalLinearValue_boolToZeroOne] at hi
  rw [ThreeClause.eval_toClause_iff_satLiteralCount_pos]
  by_contra hzero
  have hcnt : (φ i).satLiteralCount (extractAssignment X) = 0 := Nat.eq_zero_of_not_pos hzero
  rw [hcnt, Nat.cast_zero, zero_add] at hi
  rcases h01 (dummyCol1 i) with hd1 | hd1 <;> rcases h01 (dummyCol2 i) with hd2 | hd2 <;>
    rw [hd1, hd2] at hi
  · norm_num at hi
  · norm_num at hi
  · norm_num at hi
  · have h23 : ((2 : ℕ) : K) = ((3 : ℕ) : K) := by
      push_cast
      rw [← one_add_one_eq_two]
      exact hi
    have hnat : (2 : ℕ) = 3 := Nat.cast_injective h23
    omega

/-- **Theorem 1, Completeness (`main.tex:516-528`)**: Every satisfying assignment `σ` of the
original 3SAT instance extends via `extendToLinearSol` to a 0/1 solution of `R A X = R B`
whose first `n` coordinates recover `σ`. -/
theorem theorem_1_completeness {K : Type*} [CommRing K] {n m : ℕ}
    (φ : ThreeSAT n m) (R : Matrix (Fin m) (Fin m) K)
    {σ : Fin n → Bool} (hσ : φ.toCNF.eval σ = true) :
    IsZeroOneVec (extendToLinearSol K φ σ) ∧
      (R * clauseMatrix K φ) *ᵥ extendToLinearSol K φ σ = R *ᵥ clauseRHS K φ := by
  refine ⟨isZeroOneVec_extendToLinearSol K φ σ, ?_⟩
  rw [← mulVec_mulVec]
  congr 1
  funext i
  rw [clauseMatrix_mulVec_eq_rhs_iff]
  have hvar : (fun j : Fin n ↦ extendToLinearSol K φ σ (varCol j)) =
      (fun j : Fin n ↦ boolToZeroOne K (σ j)) := by
    funext j
    exact extendToLinearSol_varCol K φ σ j
  rw [hvar, sum_literalLinearValue_boolToZeroOne,
    extendToLinearSol_dummyCol1, extendToLinearSol_dummyCol2]
  have hci : (φ i).toClause.eval σ = true := (ThreeSAT.eval_toCNF_eq_true_iff φ σ).1 hσ i
  have hpos : 0 < (φ i).satLiteralCount σ :=
    (ThreeClause.eval_toClause_iff_satLiteralCount_pos (φ i) σ).1 hci
  have hle : (φ i).satLiteralCount σ ≤ 3 := (φ i).satLiteralCount_le_three σ
  have hcases : (φ i).satLiteralCount σ = 1 ∨
      (φ i).satLiteralCount σ = 2 ∨ (φ i).satLiteralCount σ = 3 := by omega
  rcases hcases with hk | hk | hk <;> rw [hk] <;> norm_num

/-- **Theorem 1, Equisatisfiability (`main.tex:512-518`)**: For any full-rank matrix `R` over a
characteristic-zero integral domain, a 3SAT instance `φ` is satisfiable if and only if the
randomized 0/1 linear system `R A X = R B` admits a 0/1 solution. -/
theorem theorem_1_satisfiable_iff {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {n m : ℕ} (φ : ThreeSAT n m)
    {R : Matrix (Fin m) (Fin m) K} (hR : R.det ≠ 0) :
    φ.toCNF.Satisfiable ↔
      ∃ X : Fin (n + 2 * m) → K,
        IsZeroOneVec X ∧ (R * clauseMatrix K φ) *ᵥ X = R *ᵥ clauseRHS K φ := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨extendToLinearSol K φ σ, theorem_1_completeness φ R hσ⟩
  · rintro ⟨X, h01, hsol⟩
    exact ⟨extractAssignment X, theorem_1_soundness φ hR h01 hsol⟩

/-- Non-vacuity witness for Theorem 1: on `workedExample3SAT` with a non-identity full-rank 0/1
matrix `R = [[1, 1], [0, 1]]`, both the 3SAT formula and randomized 0/1 system are jointly
satisfied by concrete non-degenerate witnesses. -/
theorem theorem_1_nonvacuity :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℤ) (X : Fin (3 + 2 * 2) → ℤ),
      IsZeroOneMatrix R ∧ R.det ≠ 0 ∧ R ≠ 1 ∧
      IsZeroOneVec X ∧
      (R * clauseMatrix ℤ workedExample3SAT) *ᵥ X = R *ᵥ clauseRHS ℤ workedExample3SAT ∧
      workedExample3SAT.toCNF.eval (extractAssignment (n := 3) (m := 2) X) = true := by
  let R : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
  have hR01 : IsZeroOneMatrix R := by
    rw [isZeroOneMatrix_iff]
    intro i j
    simp only [R, Matrix.of_apply]
    split_ifs <;> simp
  have hRdet : R.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [R]
  have hRne1 : R ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [R] at h01
  let σ : Fin 3 → Bool := fun j ↦ j.1 = 1
  have hσ : workedExample3SAT.toCNF.eval σ = true := by
    rw [ThreeSAT.eval_toCNF_eq_true_iff]
    intro i
    fin_cases i
    · rw [ThreeClause.eval_toClause_eq_true_iff]
      exact ⟨1, by simp [workedExample3SAT, σ, Literal.eval_mk]⟩
    · rw [ThreeClause.eval_toClause_eq_true_iff]
      exact ⟨1, by simp [workedExample3SAT, σ, Literal.eval_mk]⟩
  have ⟨hX01, hXsol⟩ := theorem_1_completeness workedExample3SAT R hσ
  exact ⟨R, extendToLinearSol ℤ workedExample3SAT σ, hR01, hRdet, hRne1, hX01, hXsol,
    theorem_1_soundness workedExample3SAT hRdet hX01 hXsol⟩

/-! ## Section 3.2: Theorem 2, Part 1 — Rank & Column-Relation Characterization -/

/-- The 3SAT constraint matrix `A` always has full row rank `m` over any field `F`
(`main.tex:544`: "After adding the dummy variables, `A` will have rank `m`"). -/
theorem clauseMatrix_rank (F : Type*) [Field F] {n m : ℕ} (φ : ThreeSAT n m) :
    (clauseMatrix F φ).rank = m := by
  apply le_antisymm
  · exact Matrix.rank_le_height (clauseMatrix F φ)
  · have hle : (dummyFirstSubmatrix (clauseMatrix F φ)).cRank ≤ (clauseMatrix F φ).cRank := by
      rw [dummyFirstSubmatrix_eq_submatrix]
      exact Matrix.cRank_submatrix_le (clauseMatrix F φ) id dummyCol1
    have h1 : (dummyFirstSubmatrix (clauseMatrix F φ)).rank = m := by
      rw [dummyFirstSubmatrix_clauseMatrix, Matrix.rank_one, Fintype.card_fin]
    have hfin : (clauseMatrix F φ).cRank < Cardinal.aleph0 :=
      lt_of_le_of_lt (Matrix.cRank_le_card_height (clauseMatrix F φ)) (by simp)
    calc m = (dummyFirstSubmatrix (clauseMatrix F φ)).rank := h1.symm
      _ = (dummyFirstSubmatrix (clauseMatrix F φ)).cRank.toNat :=
          (Matrix.cRank_toNat_eq_rank _).symm
      _ ≤ (clauseMatrix F φ).cRank.toNat := Cardinal.toNat_le_toNat hle hfin
      _ = (clauseMatrix F φ).rank := Matrix.cRank_toNat_eq_rank _

/-- **Theorem 2, Part 1 (`main.tex:537-553`)**: Over any field `F`, a matrix `M` has the form
`R * A` for an invertible `m × m` matrix `R ∈ GL_m(F)` if and only if `M` satisfies the exact
same column-vector linear relationships as `A` (`ker M.mulVecLin = ker A.mulVecLin`). -/
theorem theorem_2_column_relation_iff {F : Type*} [Field F] {n m : ℕ}
    (φ : ThreeSAT n m) (M : Matrix (Fin m) (Fin (n + 2 * m)) F) :
    (∃ R : Matrix.GeneralLinearGroup (Fin m) F,
      (R : Matrix (Fin m) (Fin m) F) * clauseMatrix F φ = M) ↔
      LinearMap.ker M.mulVecLin = LinearMap.ker (clauseMatrix F φ).mulVecLin := by
  constructor
  · rintro ⟨R, rfl⟩
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have hdet : ((R : Matrix (Fin m) (Fin m) F)).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).1 R.isUnit |>.ne_zero
    simpa [Matrix.mulVec_zero] using mulVec_eq_iff_of_det_ne_zero hdet
      (clauseMatrix F φ *ᵥ v) 0
  · intro hker
    let A := clauseMatrix F φ
    let R₀ : Matrix (Fin m) (Fin m) F := dummyFirstSubmatrix M
    have hmul : R₀ * A = M := by
      ext r col
      let v : Fin (n + 2 * m) → F :=
        Pi.single col (1 : F) - ∑ i : Fin m, A i col • Pi.single (dummyCol1 i) (1 : F)
      have hvA : A *ᵥ v = 0 := by
        funext i
        dsimp only [v]
        rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_sum, Finset.sum_apply]
        have hsingle : (A *ᵥ Pi.single col (1 : F)) i = A i col := by
          simp [Matrix.mulVec_single]
        have hsum : (∑ k : Fin m, (A *ᵥ (A k col • Pi.single (dummyCol1 k) (1 : F))) i) =
            A i col := by
          rw [Finset.sum_eq_single i]
          · simp [Matrix.mulVec_smul, Matrix.mulVec_single, A]
          · intro k _ hki
            have hik : i ≠ k := hki.symm
            simp [Matrix.mulVec_smul, Matrix.mulVec_single, A, hik]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hsingle, hsum, sub_self]
        rfl
      have hvM : M *ᵥ v = 0 := by
        have hmem : v ∈ LinearMap.ker A.mulVecLin := hvA
        rw [← hker] at hmem
        exact hmem
      have hMr : (M *ᵥ v) r = 0 := congrFun hvM r
      dsimp only [v] at hMr
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_sum, Finset.sum_apply, sub_eq_zero] at hMr
      have hsingleM : (M *ᵥ Pi.single col (1 : F)) r = M r col := by
        simp [Matrix.mulVec_single]
      rw [hsingleM] at hMr
      symm
      rw [hMr, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.mulVec_smul, Matrix.mulVec_single, R₀, mul_comm]
    have hinj : Function.Injective R₀.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      let u : Fin (n + 2 * m) → F := ∑ k : Fin m, w k • Pi.single (dummyCol1 k) (1 : F)
      have huM : M *ᵥ u = 0 := by
        funext r
        dsimp only [u]
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        have heq : (∑ k : Fin m, (M *ᵥ (w k • Pi.single (dummyCol1 k) (1 : F))) r) =
            (R₀ *ᵥ w) r := by
          change _ = ∑ k : Fin m, R₀ r k * w k
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Matrix.mulVec_smul, Matrix.mulVec_single, R₀, mul_comm]
        rw [heq]
        exact congrFun hw r
      have huA : A *ᵥ u = 0 := by
        have hmem : u ∈ LinearMap.ker M.mulVecLin := huM
        rw [hker] at hmem
        exact hmem
      funext i
      have hAi : (A *ᵥ u) i = 0 := congrFun huA i
      dsimp only [u] at hAi
      rw [Matrix.mulVec_sum, Finset.sum_apply] at hAi
      have hsum : (∑ k : Fin m, (A *ᵥ (w k • Pi.single (dummyCol1 k) (1 : F))) i) = w i := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.mulVec_smul, Matrix.mulVec_single, A]
        · intro k _ hki
          have hik : i ≠ k := hki.symm
          simp [Matrix.mulVec_smul, Matrix.mulVec_single, A, hik]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rwa [hsum] at hAi
    have hdet : R₀.det ≠ 0 := by
      have hsurj : Function.Surjective R₀.mulVecLin :=
        LinearMap.injective_iff_surjective.1 hinj
      let e : (Fin m → F) ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective R₀.mulVecLin ⟨hinj, hsurj⟩
      let S : Matrix (Fin m) (Fin m) F := Matrix.of fun k j ↦ e.symm (Pi.single j (1 : F)) k
      have hmul1 : R₀ * S = 1 := by
        ext i j
        have hcomp : R₀.mulVecLin (e.symm (Pi.single j (1 : F))) = Pi.single j (1 : F) :=
          e.apply_symm_apply (Pi.single j (1 : F))
        have hi := congrFun hcomp i
        change (∑ k : Fin m, R₀ i k * S k j) = (1 : Matrix (Fin m) (Fin m) F) i j
        rw [show (∑ k : Fin m, R₀ i k * S k j) =
            (R₀.mulVecLin (e.symm (Pi.single j (1 : F)))) i from rfl, hi]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hdetmul : R₀.det * S.det = 1 := by
        rw [← Matrix.det_mul, hmul1, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one hdetmul
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero R₀ hdet, hmul⟩

/-- Explicit basis-replacement construction from the proof of Theorem 2 (`main.tex:545-552`):
given any `m` column indices `S` where `A₁ = A.submatrix id S` is invertible and any invertible
`m × m` matrix `A₂`, setting `R = A₂ * A₁⁻¹` maps the columns `S` of `A` onto `A₂` while
preserving all column-vector linear relationships. -/
theorem theorem_2_basis_replacement {F : Type*} [Field F] {n m : ℕ}
    (φ : ThreeSAT n m) (S : Fin m → Fin (n + 2 * m))
    (A₁ : Matrix.GeneralLinearGroup (Fin m) F)
    (hA₁ : (A₁ : Matrix (Fin m) (Fin m) F) = (clauseMatrix F φ).submatrix id S)
    (A₂ : Matrix.GeneralLinearGroup (Fin m) F) :
    let R : Matrix.GeneralLinearGroup (Fin m) F := A₂ * A₁⁻¹
    ((R : Matrix (Fin m) (Fin m) F) * clauseMatrix F φ).submatrix id S =
        (A₂ : Matrix (Fin m) (Fin m) F) ∧
      LinearMap.ker ((R : Matrix (Fin m) (Fin m) F) * clauseMatrix F φ).mulVecLin =
        LinearMap.ker (clauseMatrix F φ).mulVecLin := by
  intro R
  refine ⟨?_, ?_⟩
  · have hsub : ((R : Matrix (Fin m) (Fin m) F) * clauseMatrix F φ).submatrix id S =
        (R : Matrix (Fin m) (Fin m) F) * ((clauseMatrix F φ).submatrix id S) := by
      ext a b
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hsub, ← hA₁]
    have hgrp : (R * A₁ : Matrix.GeneralLinearGroup (Fin m) F) = A₂ := by
      simp [R]
    simpa [Units.val_mul] using congrArg Units.val hgrp
  · exact (theorem_2_column_relation_iff φ _).1 ⟨R, rfl⟩

/-! ### Formalization Note on the 0/1 Restriction on `R` (`main.tex:478` vs `538-552`) -/

/-- Direct recovery of the randomization matrix `R` from the first dummy-variable columns of
`R * A`. -/
theorem recover_R_from_randomized {K : Type*} [CommRing K] {n m : ℕ}
    (φ : ThreeSAT n m) (R : Matrix (Fin m) (Fin m) K) :
    dummyFirstSubmatrix (R * clauseMatrix K φ) = R := by
  ext i j
  simp only [dummyFirstSubmatrix_apply, Matrix.mul_apply, clauseMatrix_dummyCol1]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Sharp characterization of `R * A` when `R` is restricted to full-rank 0/1 matrices (as stated
in Step 2, `main.tex:478`): `M = R * A` for an invertible 0/1 matrix `R` iff `ker M = ker A` AND
the first-dummy submatrix of `M` is a 0/1 matrix. -/
theorem theorem_2_zeroOne_R_iff {F : Type*} [Field F] {n m : ℕ}
    (φ : ThreeSAT n m) (M : Matrix (Fin m) (Fin (n + 2 * m)) F) :
    (∃ R : Matrix (Fin m) (Fin m) F,
      IsZeroOneMatrix R ∧ IsUnit R.det ∧ R * clauseMatrix F φ = M) ↔
      LinearMap.ker M.mulVecLin = LinearMap.ker (clauseMatrix F φ).mulVecLin ∧
        IsZeroOneMatrix (dummyFirstSubmatrix M) := by
  constructor
  · rintro ⟨R, h01, hunit, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (theorem_2_column_relation_iff φ _).1
        ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero R hunit.ne_zero, rfl⟩
    · rwa [recover_R_from_randomized]
  · rintro ⟨hker, h01⟩
    obtain ⟨R, hRA⟩ := (theorem_2_column_relation_iff φ M).2 hker
    have hReq : (R : Matrix (Fin m) (Fin m) F) = dummyFirstSubmatrix M := by
      rw [← hRA, recover_R_from_randomized]
    refine ⟨R, hReq ▸ h01, (Matrix.isUnit_iff_isUnit_det _).1 R.isUnit, hRA⟩

/-- Counterexample showing that under Step 2's 0/1 constraint on `R` (`main.tex:478`), `R * A`
cannot achieve every matrix satisfying the same column-vector linear relationships as `A`:
`M = 2 • A` has the exact same column kernel as `A` on `workedExample3SAT`, yet admits no 0/1
matrix `R` with `R * A = M`. -/
theorem counterexample_theorem_2_zeroOne_R :
    let A := clauseMatrix ℚ workedExample3SAT
    let M := (2 : ℚ) • A
    LinearMap.ker M.mulVecLin = LinearMap.ker A.mulVecLin ∧
      ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℚ, IsZeroOneMatrix R ∧ R * A = M := by
  intro A M
  refine ⟨?_, ?_⟩
  · have h2 : (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) * A = M := by
      simp [M]
    have hdet : ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num
    exact (theorem_2_column_relation_iff workedExample3SAT M).1
      ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, h2⟩
  · rintro ⟨R, h01, hRA⟩
    rw [isZeroOneMatrix_iff] at h01
    have hR : R = dummyFirstSubmatrix M := by
      rw [← hRA, recover_R_from_randomized]
    have h00 : R 0 0 = 2 := by
      rw [hR, dummyFirstSubmatrix_apply]
      simp [M, A]
    rcases h01 0 0 with h | h <;> rw [h00] at h <;> norm_num at h

/-! ## Section 3.2: Refutation of Theorem 2's Instance-Privacy Claim (`main.tex:539-540`) -/

/-- Direct recovery of the original system `(A, B)` from the outsourced randomized system
`(R * A, R *ᵥ B)` over any field `F`: the adversary reads `R` directly from the dummy columns of
`R * A` and multiplies on the left by `R⁻¹`. -/
theorem recover_original_system_from_randomized {F : Type*} [Field F] {n m : ℕ}
    (φ : ThreeSAT n m) (R : Matrix.GeneralLinearGroup (Fin m) F) :
    let M := (R : Matrix (Fin m) (Fin m) F) * clauseMatrix F φ
    let b := (R : Matrix (Fin m) (Fin m) F) *ᵥ clauseRHS F φ
    let Rrec := dummyFirstSubmatrix M
    Rrec⁻¹ * M = clauseMatrix F φ ∧ Rrec⁻¹ *ᵥ b = clauseRHS F φ := by
  intro M b Rrec
  have hRrec : Rrec = (R : Matrix (Fin m) (Fin m) F) :=
    recover_R_from_randomized φ (R : Matrix (Fin m) (Fin m) F)
  have hunit : IsUnit (R : Matrix (Fin m) (Fin m) F).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 R.isUnit
  have hinv : Rrec⁻¹ * (R : Matrix (Fin m) (Fin m) F) = 1 := by
    rw [hRrec]
    exact Matrix.nonsing_inv_mul _ hunit
  refine ⟨?_, ?_⟩
  · calc Rrec⁻¹ * M = (Rrec⁻¹ * (R : Matrix (Fin m) (Fin m) F)) * clauseMatrix F φ := by
            rw [Matrix.mul_assoc]
      _ = clauseMatrix F φ := by rw [hinv, Matrix.one_mul]
  · calc Rrec⁻¹ *ᵥ b = (Rrec⁻¹ * (R : Matrix (Fin m) (Fin m) F)) *ᵥ clauseRHS F φ := by
            rw [Matrix.mulVec_mulVec]
      _ = clauseRHS F φ := by rw [hinv, Matrix.one_mulVec]

/-- First 4-variable, 3-clause 3SAT instance for refuting instance privacy of matrix
multiplication randomization:
`(x₀ ∨ x₁ ∨ x₂) ∧ (x₀ ∨ x₁ ∨ ¬x₂) ∧ (x₀ ∨ ¬x₁ ∨ x₂)`.
Every clause is distinct, non-tautological, and uses 3 distinct variables. -/
def privacyCounterexample1 : ThreeSAT 4 3
  | ⟨0, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, true)
      | ⟨2, _⟩ => (⟨2, by omega⟩, true)
  | ⟨1, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, true)
      | ⟨2, _⟩ => (⟨2, by omega⟩, false)
  | ⟨2, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, false)
      | ⟨2, _⟩ => (⟨2, by omega⟩, true)

/-- Second 4-variable, 3-clause 3SAT instance with the exact same solution set as
`privacyCounterexample1`:
`(x₀ ∨ x₁ ∨ x₃) ∧ (x₀ ∨ x₁ ∨ ¬x₃) ∧ (x₀ ∨ ¬x₁ ∨ x₂)`.
Every clause is distinct, non-tautological, and uses 3 distinct variables. -/
def privacyCounterexample2 : ThreeSAT 4 3
  | ⟨0, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, true)
      | ⟨2, _⟩ => (⟨3, by omega⟩, true)
  | ⟨1, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, true)
      | ⟨2, _⟩ => (⟨3, by omega⟩, false)
  | ⟨2, _⟩ => fun k ↦
      match k with
      | ⟨0, _⟩ => (⟨0, by omega⟩, true)
      | ⟨1, _⟩ => (⟨1, by omega⟩, false)
      | ⟨2, _⟩ => (⟨2, by omega⟩, true)

/-- Standing-hypothesis non-vacuity witness for the instance-privacy refutation: both
`privacyCounterexample1` and `privacyCounterexample2` are satisfiable and falsifiable (nontrivial),
have 3 distinct variables in every clause, and admit a non-identity full-rank 0/1 matrix `R` of
size `3 × 3`. -/
theorem privacyCounterexample_nonvacuity :
    privacyCounterexample1.toCNF.Satisfiable ∧
      (∃ σ, privacyCounterexample1.toCNF.eval σ = false) ∧
      (∀ i : Fin 3, Function.Injective fun k : Fin 3 ↦ (privacyCounterexample1 i k).1) ∧
      (∀ i : Fin 3, Function.Injective fun k : Fin 3 ↦ (privacyCounterexample2 i k).1) ∧
      (∃ R : Matrix (Fin 3) (Fin 3) ℤ, IsZeroOneMatrix R ∧ R.det ≠ 0 ∧ R ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ true, ?_⟩
    rw [ThreeSAT.eval_toCNF_eq_true_iff]
    intro i
    fin_cases i <;>
      · rw [ThreeClause.eval_toClause_eq_true_iff]
        exact ⟨0, by simp [privacyCounterexample1, Literal.eval_mk]⟩
  · refine ⟨fun _ ↦ false, ?_⟩
    by_contra h
    have htrue : privacyCounterexample1.toCNF.eval (fun _ ↦ false) = true := by
      cases hval : privacyCounterexample1.toCNF.eval (fun _ ↦ false)
      · exact absurd hval h
      · rfl
    have hc0 := (ThreeSAT.eval_toCNF_eq_true_iff _ _).1 htrue 0
    rw [ThreeClause.eval_toClause_eq_true_iff] at hc0
    rcases hc0 with ⟨k, hk⟩
    fin_cases k <;> simp [privacyCounterexample1, Literal.eval_mk] at hk
  · intro i k₁ k₂ h
    fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp [privacyCounterexample1] at h ⊢
  · intro i k₁ k₂ h
    fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp [privacyCounterexample2] at h ⊢
  · let R : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
    refine ⟨R, ?_, ?_, ?_⟩
    · rw [isZeroOneMatrix_iff]
      intro i j
      simp only [R, Matrix.of_apply]
      split_ifs <;> simp
    · rw [Matrix.det_fin_three]
      simp [R]
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp [R] at h01

/-- `privacyCounterexample1` and `privacyCounterexample2` have the exact same Boolean solution
set on `{0, 1}⁴` (both are satisfied iff `x₀ = true ∨ (x₁ = true ∧ x₂ = true)`). -/
theorem privacyCounterexample_same_solutions (σ : Fin 4 → Bool) :
    privacyCounterexample1.toCNF.eval σ = privacyCounterexample2.toCNF.eval σ := by
  have h1 : privacyCounterexample1.toCNF.eval σ = true ↔
      (σ 0 = true ∨ (σ 1 = true ∧ σ 2 = true)) := by
    rw [ThreeSAT.eval_toCNF_eq_true_iff]
    constructor
    · intro h
      have hc0 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (h 0)
      have hc1 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (h 1)
      have hc2 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (h 2)
      by_cases h0 : σ 0 = true
      · exact Or.inl h0
      · right
        have h0f : σ 0 = false := Bool.eq_false_iff.2 h0
        have h1t : σ 1 = true := by
          by_contra h1f
          have h1f' : σ 1 = false := Bool.eq_false_iff.2 h1f
          rcases hc0 with ⟨k0, hk0⟩
          rcases hc1 with ⟨k1, hk1⟩
          fin_cases k0 <;> simp [privacyCounterexample1, Literal.eval_mk, h0f, h1f'] at hk0
          fin_cases k1 <;> simp [privacyCounterexample1, Literal.eval_mk, h0f, h1f', hk0] at hk1
        have h2t : σ 2 = true := by
          rcases hc2 with ⟨k2, hk2⟩
          fin_cases k2
          · simp [privacyCounterexample1, Literal.eval_mk, h0f] at hk2
          · simp [privacyCounterexample1, Literal.eval_mk, h1t] at hk2
          · simpa [privacyCounterexample1, Literal.eval_mk] using hk2
        exact ⟨h1t, h2t⟩
    · rintro (h0 | ⟨h1, h2⟩)
      · intro i
        fin_cases i <;>
          · rw [ThreeClause.eval_toClause_eq_true_iff]
            exact ⟨0, by simp [privacyCounterexample1, Literal.eval_mk, h0]⟩
      · intro i
        fin_cases i
        · rw [ThreeClause.eval_toClause_eq_true_iff]
          exact ⟨1, by simp [privacyCounterexample1, Literal.eval_mk, h1]⟩
        · rw [ThreeClause.eval_toClause_eq_true_iff]
          exact ⟨1, by simp [privacyCounterexample1, Literal.eval_mk, h1]⟩
        · rw [ThreeClause.eval_toClause_eq_true_iff]
          exact ⟨2, by simp [privacyCounterexample1, Literal.eval_mk, h2]⟩
  have h2 : privacyCounterexample2.toCNF.eval σ = true ↔
      (σ 0 = true ∨ (σ 1 = true ∧ σ 2 = true)) := by
    rw [ThreeSAT.eval_toCNF_eq_true_iff]
    constructor
    · intro h
      have hc0 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (h 0)
      have hc1 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (h 1)
      have hc2 := (ThreeClause.eval_toClause_eq_true_iff _ _).1 (h 2)
      by_cases h0 : σ 0 = true
      · exact Or.inl h0
      · right
        have h0f : σ 0 = false := Bool.eq_false_iff.2 h0
        have h1t : σ 1 = true := by
          by_contra h1f
          have h1f' : σ 1 = false := Bool.eq_false_iff.2 h1f
          rcases hc0 with ⟨k0, hk0⟩
          rcases hc1 with ⟨k1, hk1⟩
          fin_cases k0 <;> simp [privacyCounterexample2, Literal.eval_mk, h0f, h1f'] at hk0
          fin_cases k1 <;> simp [privacyCounterexample2, Literal.eval_mk, h0f, h1f', hk0] at hk1
        have h2t : σ 2 = true := by
          rcases hc2 with ⟨k2, hk2⟩
          fin_cases k2
          · simp [privacyCounterexample2, Literal.eval_mk, h0f] at hk2
          · simp [privacyCounterexample2, Literal.eval_mk, h1t] at hk2
          · simpa [privacyCounterexample2, Literal.eval_mk] using hk2
        exact ⟨h1t, h2t⟩
    · rintro (h0 | ⟨h1, h2⟩)
      · intro i
        fin_cases i <;>
          · rw [ThreeClause.eval_toClause_eq_true_iff]
            exact ⟨0, by simp [privacyCounterexample2, Literal.eval_mk, h0]⟩
      · intro i
        fin_cases i
        · rw [ThreeClause.eval_toClause_eq_true_iff]
          exact ⟨1, by simp [privacyCounterexample2, Literal.eval_mk, h1]⟩
        · rw [ThreeClause.eval_toClause_eq_true_iff]
          exact ⟨1, by simp [privacyCounterexample2, Literal.eval_mk, h1]⟩
        · rw [ThreeClause.eval_toClause_eq_true_iff]
          exact ⟨2, by simp [privacyCounterexample2, Literal.eval_mk, h2]⟩
  exact Bool.eq_iff_iff.2 (h1.trans h2.symm)

/-- For EVERY `3 × 3` matrix `R` and EVERY column permutation `π`, the matrix
`(R * A(privacyCounterexample1)).submatrix id π` has an all-zero column (corresponding to the
unused variable `x₃`). -/
theorem privacyCounterexample1_has_zero_col (R : Matrix (Fin 3) (Fin 3) ℤ)
    (π : Equiv.Perm (Fin 10)) :
    ∃ j : Fin 10, ∀ i : Fin 3,
      ((R * clauseMatrix ℤ privacyCounterexample1).submatrix id π) i j = 0 := by
  refine ⟨π.symm (varCol (m := 3) ⟨3, by omega⟩), fun i ↦ ?_⟩
  simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcol : clauseMatrix ℤ privacyCounterexample1 k (varCol (m := 3) ⟨3, by omega⟩) = 0 := by
    rw [clauseMatrix_varCol]
    fin_cases k <;> decide
  rw [hcol, mul_zero]

/-- For EVERY full-rank `3 × 3` matrix `R` (`R.det ≠ 0`) and EVERY column permutation `π`, the
matrix `(R * A(privacyCounterexample2)).submatrix id π` has NO all-zero column. -/
theorem privacyCounterexample2_no_zero_col {R : Matrix (Fin 3) (Fin 3) ℤ} (hR : R.det ≠ 0)
    (π : Equiv.Perm (Fin 10)) :
    ∀ j : Fin 10, ∃ i : Fin 3,
      ((R * clauseMatrix ℤ privacyCounterexample2).submatrix id π) i j ≠ 0 := by
  intro j
  by_contra hall
  push Not at hall
  have hmul0 : R *ᵥ (fun k : Fin 3 ↦ clauseMatrix ℤ privacyCounterexample2 k (π j)) = 0 := by
    funext i
    simpa [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hall i
  have hcol0 : (fun k : Fin 3 ↦ clauseMatrix ℤ privacyCounterexample2 k (π j)) = 0 :=
    (mulVec_eq_iff_of_det_ne_zero hR _ 0).1 (by simpa [Matrix.mulVec_zero] using hmul0)
  have hcol : ∃ c : Fin 4 ⊕ (Fin 3 × Fin 2), colEquiv 4 3 c = π j :=
    ⟨(colEquiv 4 3).symm (π j), (colEquiv 4 3).apply_symm_apply _⟩
  rcases hcol with ⟨c, hc⟩
  rw [← hc] at hcol0
  rcases c with v | ⟨r, ⟨b, hb⟩⟩
  · fin_cases v
    · have h0 := congrFun hcol0 0
      rw [colEquiv_inl, clauseMatrix_varCol] at h0
      simp [privacyCounterexample2, Fin.sum_univ_three] at h0
    · have h0 := congrFun hcol0 0
      rw [colEquiv_inl, clauseMatrix_varCol] at h0
      simp [privacyCounterexample2, Fin.sum_univ_three] at h0
    · have h2 := congrFun hcol0 2
      rw [colEquiv_inl, clauseMatrix_varCol] at h2
      simp [privacyCounterexample2, Fin.sum_univ_three] at h2
    · have h0 := congrFun hcol0 0
      rw [colEquiv_inl, clauseMatrix_varCol] at h0
      simp [privacyCounterexample2, Fin.sum_univ_three] at h0
  · interval_cases b
    · have hr := congrFun hcol0 r
      simp only [Fin.zero_eta, colEquiv_inr_zero, clauseMatrix_dummyCol1] at hr
      simp at hr
    · have hr := congrFun hcol0 r
      simp only [Fin.mk_one, colEquiv_inr_one, clauseMatrix_dummyCol2] at hr
      simp at hr

/-- Canonical binary encoding of a linear constraint system `(M, b)` as a bitstring, listing the
columns of `M` and the entries of `b` using `Turing.MultiTapeTM.encIntBin`. -/
def encMatrixSystem {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℤ) (b : Fin m → ℤ) : List Bool :=
  encPair (encList (encList encIntBin)) (encList encIntBin)
    (List.ofFn fun j : Fin N ↦ List.ofFn fun i : Fin m ↦ M i j, List.ofFn b)

/-- Polynomial-time distinguisher that decodes a column-encoded integer matrix system and outputs
`true` iff at least one column is identically zero (`encIntBin 0 = [false]`). -/
def zeroColDistinguisher (w : List Bool) : Bool :=
  let cols :=
    (Decoder.pair (Decoder.list (Decoder.list Decoder.bits)) (Decoder.list Decoder.bits)).decode w
  cols.1.any fun col ↦ col.all fun entryBits ↦ entryBits == [false]

private theorem encList_encList_encIntBin_eq (L : List (List ℤ)) :
    encList (encList encIntBin) L =
      encList (encList encBits) (L.map (List.map encIntBin)) := by
  rw [encList_eq_encList_bits_map (encList encIntBin),
    encList_eq_encList_bits_map (encList encBits), List.map_map]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  exact encList_eq_encList_bits_map encIntBin l

theorem zeroColDistinguisher_encMatrixSystem_eq_true_iff {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) ℤ) (b : Fin m → ℤ) :
    zeroColDistinguisher (encMatrixSystem M b) = true ↔
      ∃ j : Fin N, ∀ i : Fin m, M i j = 0 := by
  let D := Decoder.pair (Decoder.list (Decoder.list Decoder.bits)) (Decoder.list Decoder.bits)
  have henc : encMatrixSystem M b =
      encPair (encList (encList encBits)) (encList encBits)
        ((List.ofFn fun j : Fin N ↦ List.ofFn fun i : Fin m ↦ M i j).map (List.map encIntBin),
         (List.ofFn b).map encIntBin) := by
    rw [encMatrixSystem, encPair_apply, encPair_apply]
    dsimp only
    rw [encList_encList_encIntBin_eq]
    congr 1
    exact encList_eq_encList_bits_map encIntBin (List.ofFn b)
  have hdec : D.decode (encMatrixSystem M b) =
      ((List.ofFn fun j : Fin N ↦ List.ofFn fun i : Fin m ↦ M i j).map (List.map encIntBin),
       (List.ofFn b).map encIntBin) := by
    rw [henc]
    exact D.decode_enc _
  change (D.decode (encMatrixSystem M b)).1.any
      (fun col ↦ col.all fun entryBits ↦ entryBits == [false]) = true ↔ _
  rw [hdec]
  simp only [List.any_eq_true, List.mem_map, List.mem_ofFn, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨col, ⟨rawCol, ⟨j, rfl⟩, rfl⟩, hall⟩
    refine ⟨j, fun i ↦ ?_⟩
    have hmem : encIntBin (M i j) ∈ (List.ofFn fun i : Fin m ↦ M i j).map encIntBin :=
      List.mem_map_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    have h0 : encIntBin (M i j) = encIntBin 0 := by
      rw [encIntBin_zero]
      exact hall _ hmem
    exact encIntBin.injective h0
  · rintro ⟨j, hj⟩
    refine ⟨(List.ofFn fun i : Fin m ↦ M i j).map encIntBin,
      ⟨List.ofFn fun i : Fin m ↦ M i j, ⟨j, rfl⟩, rfl⟩, ?_⟩
    intro entryBits hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨z, hz, rfl⟩
    rw [List.mem_ofFn] at hz
    rcases hz with ⟨i, rfl⟩
    rw [hj i, encIntBin_zero]

/-- `zeroColDistinguisher` runs in deterministic polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_zeroColDistinguisher :
    ComputableInPolyTime zeroColDistinguisher encBits encBool := by
  let D := Decoder.pair (Decoder.list (Decoder.list Decoder.bits)) (Decoder.list Decoder.bits)
  have hcols : ComputableInPolyTime (fun w : List Bool ↦ (D.decode w).1)
      encBits (encList (encList encBits)) :=
    D.computableInPolyTime.fst'
  have hcolZero : ComputableInPolyTime
      (fun col : List (List Bool) ↦ col.all fun entryBits ↦ entryBits == [false])
      (encList encBits) encBool := by
    have htest : ComputableInPolyTime (fun p : Bool × List Bool ↦ p.2 == [false])
        (encPair encBool encBits) encBool :=
      ComputableInPolyTime.beq
        (ComputableInPolyTime.snd encBool encBits)
        (ComputableInPolyTime.const [false])
    exact ComputableInPolyTime.allWith htest
      (ComputableInPolyTime.const false)
      ComputableInPolyTime.id'
  have hhasZero : ComputableInPolyTime
      (fun cols : List (List (List Bool)) ↦
        cols.any fun col ↦ col.all fun entryBits ↦ entryBits == [false])
      (encList (encList encBits)) encBool := by
    have htest : ComputableInPolyTime
        (fun p : Bool × List (List Bool) ↦ p.2.all fun entryBits ↦ entryBits == [false])
        (encPair encBool (encList encBits)) encBool :=
      hcolZero.comp' (ComputableInPolyTime.snd encBool (encList encBits))
    exact ComputableInPolyTime.anyWith htest
      (ComputableInPolyTime.const false)
      ComputableInPolyTime.id'
  exact hhasZero.comp' hcols

/-- `zeroColDistinguisher` defines an admissible PPT distinguishing test (`Cslib.Crypto.IsPPTTest`).
-/
theorem isPPTTest_zeroColDistinguisher :
    IsPPTTest (fun (_ : ℕ) (w : List Bool) ↦ PMF.pure (zeroColDistinguisher w)) := by
  have hppt : IsPPT encBool (fun (_ : ℕ) (w : List Bool) ↦ pure (zeroColDistinguisher w)) :=
    computableInPolyTime_zeroColDistinguisher.isPPT
  have htest := (isPPTTest_eval (adversary := fun _ w ↦ pure (zeroColDistinguisher w))).2 hppt
  simpa [Cslib.ProbComp.eval_pure] using htest

/-- **Refutation of Theorem 2's Instance-Privacy Claim (`main.tex:539-540`)**:
For ANY family of distributions over full-rank `3 × 3` integer matrices `R` (and even with ANY
family of distributions over column permutations `π ∈ S₁₀`), the randomized linear systems
produced for the two equivalent 3SAT instances `privacyCounterexample1` and
`privacyCounterexample2` are **not** `Cslib.Crypto.ComputationallyIndistinguishable` (the PPT
test `zeroColDistinguisher` achieves advantage `1`). -/
theorem refute_theorem_2_instance_privacy
    (distR : ℕ → PMF {R : Matrix (Fin 3) (Fin 3) ℤ // R.det ≠ 0})
    (distPerm : ℕ → PMF (Equiv.Perm (Fin 10))) :
    let view (φ : ThreeSAT 4 3) (n : ℕ) : PMF (List Bool) :=
      (distR n).bind fun R ↦
        (distPerm n).map fun (π : Equiv.Perm (Fin 10)) ↦
          encMatrixSystem
            ((R.1 * clauseMatrix ℤ φ).submatrix id (π : Fin 10 → Fin 10))
            (R.1 *ᵥ clauseRHS ℤ φ)
    ¬ ComputationallyIndistinguishable
        (view privacyCounterexample1) (view privacyCounterexample2) := by
  intro view hind
  rw [computationallyIndistinguishable_iff_tests] at hind
  have hneg : Negligible (fun n ↦
      Game.advantage
        ((view privacyCounterexample1 n).bind fun w ↦ PMF.pure (zeroColDistinguisher w))
        ((view privacyCounterexample2 n).bind fun w ↦ PMF.pure (zeroColDistinguisher w))) :=
    hind (fun _ w ↦ PMF.pure (zeroColDistinguisher w)) isPPTTest_zeroColDistinguisher
  have h1 : ∀ n,
      ((view privacyCounterexample1 n).bind fun w ↦ PMF.pure (zeroColDistinguisher w)) =
        PMF.pure true := by
    intro n
    simp only [view, PMF.bind_bind]
    have hinner : ∀ (R : {R : Matrix (Fin 3) (Fin 3) ℤ // R.det ≠ 0}) (π : Equiv.Perm (Fin 10)),
        zeroColDistinguisher
          (encMatrixSystem
            ((R.1 * clauseMatrix ℤ privacyCounterexample1).submatrix id (π : Fin 10 → Fin 10))
            (R.1 *ᵥ clauseRHS ℤ privacyCounterexample1)) = true := by
      intro R π
      exact (zeroColDistinguisher_encMatrixSystem_eq_true_iff _ _).2
        (privacyCounterexample1_has_zero_col R.1 π)
    simp [Function.comp_def, hinner, PMF.bind_const]
  have h2 : ∀ n,
      ((view privacyCounterexample2 n).bind fun w ↦ PMF.pure (zeroColDistinguisher w)) =
        PMF.pure false := by
    intro n
    simp only [view, PMF.bind_bind]
    have hinner : ∀ (R : {R : Matrix (Fin 3) (Fin 3) ℤ // R.det ≠ 0}) (π : Equiv.Perm (Fin 10)),
        zeroColDistinguisher
          (encMatrixSystem
            ((R.1 * clauseMatrix ℤ privacyCounterexample2).submatrix id (π : Fin 10 → Fin 10))
            (R.1 *ᵥ clauseRHS ℤ privacyCounterexample2)) = false := by
      intro R π
      rw [Bool.eq_false_iff]
      intro ht
      obtain ⟨j, hj⟩ := (zeroColDistinguisher_encMatrixSystem_eq_true_iff _ _).1 ht
      obtain ⟨i, hi⟩ := privacyCounterexample2_no_zero_col R.2 π j
      exact hi (hj i)
    simp [Function.comp_def, hinner, PMF.bind_const]
  have hadv : (fun n ↦
      Game.advantage
        ((view privacyCounterexample1 n).bind fun w ↦ PMF.pure (zeroColDistinguisher w))
        ((view privacyCounterexample2 n).bind fun w ↦ PMF.pure (zeroColDistinguisher w))) =
      fun _ ↦ (1 : NNReal) := by
    funext n
    rw [h1 n, h2 n]
    apply NNReal.coe_injective
    rw [Game.coe_advantage]
    simp [Game.succProbability]
  rw [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Corollary: no `OutsourcingProtocol` for 3SAT whose query view applies full-rank integer matrix
multiplication randomization (even with arbitrary column permutations) satisfies Definition 2
(`OutsourcingProtocol.IsInstancePrivate`, `main.tex:395-401, 539-540`). -/
theorem refute_matrix_outsourcing_instance_privacy {State : Type}
    (P : OutsourcingProtocol (ThreeSAT 4 3) (Fin 4 → Bool) State)
    (distR : ℕ → PMF {R : Matrix (Fin 3) (Fin 3) ℤ // R.det ≠ 0})
    (distPerm : ℕ → PMF (Equiv.Perm (Fin 10)))
    (hview : ∀ φ n, P.queryView φ n =
      (distR n).bind fun R ↦
        (distPerm n).map fun (π : Equiv.Perm (Fin 10)) ↦
          encMatrixSystem
            ((R.1 * clauseMatrix ℤ φ).submatrix id (π : Fin 10 → Fin 10))
            (R.1 *ᵥ clauseRHS ℤ φ)) :
    ¬ P.IsInstancePrivate (fun φ σ ↦ φ.toCNF.eval σ = true) := by
  intro hpriv
  rw [OutsourcingProtocol.isInstancePrivate_iff] at hpriv
  have hsame : ∀ σ : Fin 4 → Bool,
      (privacyCounterexample1.toCNF.eval σ = true) ↔
        (privacyCounterexample2.toCNF.eval σ = true) := fun σ ↦ by
    rw [privacyCounterexample_same_solutions σ]
  have hind := hpriv.2 privacyCounterexample1 privacyCounterexample2 hsame
  have heq1 : P.queryView privacyCounterexample1 = fun n ↦
      (distR n).bind fun R ↦
        (distPerm n).map fun (π : Equiv.Perm (Fin 10)) ↦
          encMatrixSystem
            ((R.1 * clauseMatrix ℤ privacyCounterexample1).submatrix id (π : Fin 10 → Fin 10))
            (R.1 *ᵥ clauseRHS ℤ privacyCounterexample1) := funext (hview privacyCounterexample1)
  have heq2 : P.queryView privacyCounterexample2 = fun n ↦
      (distR n).bind fun R ↦
        (distPerm n).map fun (π : Equiv.Perm (Fin 10)) ↦
          encMatrixSystem
            ((R.1 * clauseMatrix ℤ privacyCounterexample2).submatrix id (π : Fin 10 → Fin 10))
            (R.1 *ᵥ clauseRHS ℤ privacyCounterexample2) := funext (hview privacyCounterexample2)
  rw [heq1, heq2] at hind
  exact refute_theorem_2_instance_privacy distR distPerm hind

end Papers.arxiv_2505_16137

end
