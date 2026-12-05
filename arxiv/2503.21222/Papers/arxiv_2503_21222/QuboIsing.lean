module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Czégel, Boglárka G. -Tóth, "A
   Quantum Constraint Generation Framework for Binary Linear Programs", arXiv:2503.21222,
   https://arxiv.org/abs/2503.21222, DOI: https://doi.org/10.1140/epjqt/s40507-025-00364-z.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2503_21222.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Penalty QUBO, Ising Hamiltonian Equivalence, and Weighted Exact Set Cover

This module formalizes Sections 2.2.1, 2.2.2, 3.2, and Appendix A (`\label{app:QUBOtoHAM}`) of
Czégel and G.-Tóth (`arXiv:2503.21222`):

* the quadratic penalty identity `(A x - b)ᵀ (A x - b) = xᵀ (Aᵀ A) x - 2 (bᵀ A) x + bᵀ b`
  and symmetry of `M Aᵀ A` (`main.tex:110-124`);
* the Relaxed Quadratic Program `(RQP)` evaluation formula, monotonicity in active constraints,
  and initial trivial problem `\eqref{eq:trivi}` (`main.tex:134-144`);
* the exact affine conversion `RQP((σ + 1) / 2) = H(σ) + const` between `(RQP)` and the Ising
  Hamiltonian `(RPH)` (`main.tex:151-170`, `main.tex:457-516`), together with a concrete
  counterexample to the `+ M b̂ᵀ Â 1` sign typo printed in `main.tex:476, 483`;
* the exact binary linear program equivalence for Weighted Exact Set Cover (`main.tex:369-378`).

## Main results

* `Papers.arxiv_2503_21222.BLP.penaltySq_eq_quadratic`,
  `Papers.arxiv_2503_21222.BLP.toQUBO_eval_eq`: QUBO penalty equivalence (`main.tex:114-124`).
* `Papers.arxiv_2503_21222.BLP.rqpEval_eq_rph_energy_add_const`,
  `Papers.arxiv_2503_21222.BLP.isMinimizer_rqp_iff_isGroundState_rph`: Appendix A equivalence
  between `(RQP)` and `(RPH)`.
* `Papers.arxiv_2503_21222.rphConstPaper_discrepancy`: counterexample to the printed `+` sign
  in `main.tex:476, 483`.
* `Papers.arxiv_2503_21222.WeightedExactCover.isExactCover_iff_isFeasible`,
  `Papers.arxiv_2503_21222.WeightedExactCover.isOptimal_iff_toBLP_isOptimal`: exact equivalence
  of Weighted Exact Set Cover with its BLP formulation (`main.tex:369-378`).
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

/-! ### Quadratic penalty expansion and `(RQP)` properties (Section 2.2.1) -/

namespace BLP

variable {m n : ℕ}

/-- Bilinear symmetry of the Gram matrix `Aᵀ A`: `uᵀ (Aᵀ A) v = vᵀ (Aᵀ A) u`. -/
private theorem dotProduct_transpose_mul_self_comm (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    dotProduct u ((Aᵀ * A) *ᵥ v) = dotProduct v ((Aᵀ * A) *ᵥ u) := by
  have h (a b : Fin n → ℝ) : dotProduct a ((Aᵀ * A) *ᵥ b) = dotProduct (A *ᵥ a) (A *ᵥ b) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h u v, h v u, dotProduct_comm]

/-- Quadratic expansion `(A x - b)ᵀ (A x - b) = xᵀ (Aᵀ A) x - 2 (bᵀ A) x + bᵀ b`
(`main.tex:114-118`). -/
theorem penaltySq_eq_quadratic (P : BLP m n) (x : Fin n → Bool) :
    P.penaltySq x =
      dotProduct (toBinary x) ((P.Aᵀ * P.A) *ᵥ toBinary x) -
        2 * dotProduct (P.b ᵥ* P.A) (toBinary x) + dotProduct P.b P.b := by
  rw [penaltySq_eq_dotProduct]
  have h1 : dotProduct (P.A *ᵥ toBinary x) (P.A *ᵥ toBinary x) =
      dotProduct (toBinary x) ((P.Aᵀ * P.A) *ᵥ toBinary x) := by
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : dotProduct (P.A *ᵥ toBinary x) P.b = dotProduct (P.b ᵥ* P.A) (toBinary x) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  have h3 : dotProduct P.b (P.A *ᵥ toBinary x) = dotProduct (P.b ᵥ* P.A) (toBinary x) := by
    rw [Matrix.dotProduct_mulVec]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
  ring

/-- The quadratic matrix `M Aᵀ A` of `P.toQUBO M` is symmetric (`Q_{ij} = Q_{ji}`,
`main.tex:110`). -/
theorem toQUBO_Q_isSymm (P : BLP m n) (M : ℝ) : (P.toQUBO M).Q.IsSymm := by
  rw [toQUBO_Q, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The penalized QUBO equals `cᵀ x + M (A x - b)ᵀ (A x - b)` (`main.tex:120-124`). -/
theorem toQUBO_eval_eq (P : BLP m n) (M : ℝ) (x : Fin n → Bool) :
    (P.toQUBO M).eval x = P.objective x + M * P.penaltySq x := by
  rw [QUBO.eval_eq, toQUBO_Q, toQUBO_c, toQUBO_d, penaltySq_eq_quadratic, objective_eq_dotProduct]
  rw [Matrix.smul_mulVec, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `(RQP)` evaluates to `cᵀ x + M (Â x - b̂)ᵀ (Â x - b̂)` (`main.tex:134-137`). -/
theorem rqpEval_eq (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) (x : Fin n → Bool) :
    P.rqpEval M I x = P.objective x + M * (P.relaxed I).penaltySq x := by
  rw [rqpEval_eq_eval, rqp_eq_relaxed_toQUBO, toQUBO_eval_eq, relaxed_objective]

/-- Adding constraints monotonically increases `(RQP)` when `M ≥ 0`. -/
theorem rqpEval_mono (P : BLP m n) {M : ℝ} (hM : 0 ≤ M) {I I' : Finset (Fin m)} (hI : I ⊆ I')
    (x : Fin n → Bool) :
    P.rqpEval M I x ≤ P.rqpEval M I' x := by
  rw [rqpEval_eq, rqpEval_eq]
  have hpen := P.penaltySq_relaxed_mono hI x
  linarith [mul_le_mul_of_nonneg_left hpen hM]

/-- For every BLP-feasible `x`, `(RQP)` equals `cᵀ x` regardless of the active set `I`. -/
theorem rqpEval_of_isFeasible (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) {x : Fin n → Bool}
    (hx : P.IsFeasible x) :
    P.rqpEval M I x = P.objective x := by
  have hrel : (P.relaxed I).IsFeasible x :=
    (mem_feasibleSet).mp (P.feasibleSet_subset_relaxed I (mem_feasibleSet.mpr hx))
  rw [rqpEval_eq, penaltySq_eq_zero_of_feasible _ hrel, mul_zero, add_zero]

/-- Initial `(RQP)` with `I = ∅` (`Â⁽⁰⁾ = 0, b̂⁽⁰⁾ = 0`) reduces to `cᵀ x` (`\eqref{eq:trivi}`,
`main.tex:139-142`). -/
theorem rqpEval_empty (P : BLP m n) (M : ℝ) (x : Fin n → Bool) :
    P.rqpEval M ∅ x = P.objective x := by
  rw [rqpEval_eq, penaltySq_relaxed_eq_sum, Finset.sum_empty, mul_zero, add_zero]

/-- Explicit minimizer of the initial trivial problem `\eqref{eq:trivi}`
(`x_i = 1` iff `c_i < 0`). -/
theorem rqp_empty_isMinimizer (P : BLP m n) (M : ℝ) :
    (P.rqp M ∅).IsMinimizer (fun i ↦ decide (P.c i < 0)) := by
  rw [QUBO.isMinimizer_iff]
  intro y
  rw [← rqpEval_eq_eval, ← rqpEval_eq_eval, rqpEval_empty, rqpEval_empty, objective_eq_sum,
    objective_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hc : P.c i < 0
  · cases hy : y i <;> simp [hc, hy]
    linarith
  · cases hy : y i <;> simp [hc, hy]
    linarith

/-- Optimal value of the initial trivial problem `\eqref{eq:trivi}` is `∑ i, min (c_i) 0`. -/
theorem rqpEval_empty_min_value (P : BLP m n) (M : ℝ) :
    P.rqpEval M ∅ (fun i ↦ decide (P.c i < 0)) = ∑ i : Fin n, min (P.c i) 0 := by
  rw [rqpEval_empty, objective_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hc : P.c i < 0
  · simp [hc, min_eq_left (le_of_lt hc)]
  · push Not at hc
    simp [not_lt.mpr hc, min_eq_right hc]

/-! ### Equivalence of `(RQP)` and Ising Hamiltonian `(RPH)` (Section 2.2.2 & Appendix A) -/

/-- Exact affine conversion `RQP((σ + 1) / 2) = H(σ) + const` (`main.tex:156-168`, Appendix A
`main.tex:466-516` with the corrected minus sign on `- M b̂ᵀ Â 1`). -/
theorem rqpEval_eq_rph_energy_add_const (P : BLP m n) (M : ℝ) (I : Finset (Fin m))
    (x : Fin n → Bool) :
    P.rqpEval M I x = (P.toRPH M I).energy x + P.rphConst M I := by
  set A := P.selectA I
  set b := P.selectB I
  set G := Aᵀ * A
  set s := toSpin x
  set ones : Fin n → ℝ := fun _ ↦ 1
  have hx : toBinary x = (1 / 2 : ℝ) • (s + ones) := toBinary_vec_eq x
  have hGsym : dotProduct s (G *ᵥ ones) = dotProduct ones (G *ᵥ s) :=
    dotProduct_transpose_mul_self_comm A s ones
  have h1G : dotProduct (ones ᵥ* G) s = dotProduct ones (G *ᵥ s) :=
    (Matrix.dotProduct_mulVec ones G s).symm
  have hbA : dotProduct (b ᵥ* A) ones = dotProduct b (A *ᵥ ones) :=
    (Matrix.dotProduct_mulVec b A ones).symm
  have hc1 : dotProduct P.c ones = dotProduct ones P.c := dotProduct_comm P.c ones
  rw [rqpEval_eq_eval, rqp_eq_relaxed_toQUBO, QUBO.eval_eq, toQUBO_Q, toQUBO_c, toQUBO_d,
    relaxed_c, relaxed_A, relaxed_b, IsingHamiltonian.energy_eq, toRPH_J, toRPH_h, toRPH_μ,
    rphConst_eq]
  change dotProduct (toBinary x) ((M • G) *ᵥ toBinary x) +
      dotProduct (P.c - (2 * M) • (b ᵥ* A)) (toBinary x) + M * dotProduct b b =
    -(dotProduct s (((-(1 / 4 : ℝ) * M) • G) *ᵥ s)) -
        -(1 / 2 : ℝ) * dotProduct (P.c - (2 * M) • (b ᵥ* A) + M • (ones ᵥ* G)) s +
      ((1 / 4 : ℝ) * M * dotProduct ones (G *ᵥ ones) + (1 / 2 : ℝ) * dotProduct ones P.c -
        M * dotProduct b (A *ᵥ ones) + M * dotProduct b b)
  rw [hx]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
    dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
    sub_dotProduct, smul_eq_mul]
  rw [hGsym, h1G, hbA, hc1]
  ring

/-- Minimizers of `(RQP)` are in exact 1:1 correspondence with ground states of `(RPH)`
(`main.tex:155, 517`). -/
theorem isMinimizer_rqp_iff_isGroundState_rph (P : BLP m n) (M : ℝ) (I : Finset (Fin m))
    (x : Fin n → Bool) :
    (P.rqp M I).IsMinimizer x ↔ (P.toRPH M I).IsGroundState x := by
  rw [QUBO.isMinimizer_iff, IsingHamiltonian.isGroundState_iff]
  constructor
  · intro hx y
    have h := hx y
    rw [← rqpEval_eq_eval, ← rqpEval_eq_eval, rqpEval_eq_rph_energy_add_const,
      rqpEval_eq_rph_energy_add_const] at h
    linarith
  · intro hx y
    rw [← rqpEval_eq_eval, ← rqpEval_eq_eval, rqpEval_eq_rph_energy_add_const,
      rqpEval_eq_rph_energy_add_const]
    linarith [hx y]

/-- The initial `(RPH)` (`I = ∅`) has zero coupling matrix `J⁽⁰⁾ = 0` (`main.tex:144, 172`). -/
theorem rph_empty_J (P : BLP m n) (M : ℝ) : (P.toRPH M ∅).J = 0 := by
  simp [toRPH_J]

/-- The initial `(RPH)` energy is `H⁽⁰⁾(σ) = (1 / 2) cᵀ σ`. -/
theorem rph_empty_energy (P : BLP m n) (M : ℝ) (x : Fin n → Bool) :
    (P.toRPH M ∅).energy x = (1 / 2 : ℝ) * dotProduct P.c (toSpin x) := by
  rw [IsingHamiltonian.energy_eq, toRPH_J, toRPH_h, toRPH_μ]
  simp only [selectA_empty, selectB_empty, Matrix.transpose_zero, Matrix.zero_mul, smul_zero,
    Matrix.zero_mulVec, dotProduct_zero, Matrix.vecMul_zero, sub_zero, add_zero, neg_zero]
  ring

/-- The ground state energy of the initial `(RPH)` is `OPT(H⁽⁰⁾) = -(1 / 2) ∑ i |c_i|`. -/
theorem rph_empty_groundEnergy (P : BLP m n) (M : ℝ) :
    (P.toRPH M ∅).groundEnergy = -(1 / 2 : ℝ) * ∑ i : Fin n, |P.c i| := by
  set x₀ : Fin n → Bool := fun i ↦ decide (P.c i < 0)
  have hval : (P.toRPH M ∅).energy x₀ = -(1 / 2 : ℝ) * ∑ i : Fin n, |P.c i| := by
    rw [rph_empty_energy, dotProduct]
    have hsum : ∑ i : Fin n, P.c i * toSpin x₀ i = -(∑ i : Fin n, |P.c i|) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hc : P.c i < 0
      · simp [x₀, hc, abs_of_neg hc]
      · push Not at hc
        simp [x₀, not_lt.mpr hc, abs_of_nonneg hc]
    rw [hsum]
    ring
  have hgs : (P.toRPH M ∅).IsGroundState x₀ :=
    (P.isMinimizer_rqp_iff_isGroundState_rph M ∅ x₀).mp (P.rqp_empty_isMinimizer M)
  rw [← (IsingHamiltonian.isGroundState_iff_energy_eq _ x₀).mp hgs, hval]

end BLP

/-- **Appendix A sign-discrepancy counterexample** (`main.tex:476, 483`): with `m = n = 1`,
`c = 0`, `A = [[1]]`, `b = [1]`, `M = 1`, `I = {0}`, and `x = (1)`, the true identity gives
`RQP(x) = H(σ) + rphConst = 0`, whereas the printed `+ M b̂ᵀ Â 1` formula (`rphConstPaper`)
yields `H(σ) + rphConstPaper = 2 ≠ 0`. -/
theorem rphConstPaper_discrepancy :
    ∃ (P : BLP 1 1) (M : ℝ) (I : Finset (Fin 1)) (x : Fin 1 → Bool),
      P.rqpEval M I x = 0 ∧
      (P.toRPH M I).energy x + P.rphConst M I = 0 ∧
      (P.toRPH M I).energy x + P.rphConstPaper M I = 2 ∧
      P.rqpEval M I x ≠ (P.toRPH M I).energy x + P.rphConstPaper M I := by
  let P : BLP 1 1 := ⟨fun _ ↦ 0, Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
  let x : Fin 1 → Bool := fun _ ↦ true
  refine ⟨P, 1, Finset.univ, x, ?_, ?_, ?_, ?_⟩
  · have hfeas : P.IsFeasible x := by
      rw [BLP.isFeasible_iff]
      funext j
      fin_cases j
      simp [P, x, Matrix.mulVec, dotProduct]
    rw [P.rqpEval_of_isFeasible 1 Finset.univ hfeas, BLP.objective_eq_sum]
    simp [P]
  · rw [← P.rqpEval_eq_rph_energy_add_const 1 Finset.univ x]
    have hfeas : P.IsFeasible x := by
      rw [BLP.isFeasible_iff]
      funext j
      fin_cases j
      simp [P, x, Matrix.mulVec, dotProduct]
    rw [P.rqpEval_of_isFeasible 1 Finset.univ hfeas, BLP.objective_eq_sum]
    simp [P]
  · have hdiff := P.rphConstPaper_sub_rphConst 1 Finset.univ
    have hdot : dotProduct (P.selectB Finset.univ) (P.selectA Finset.univ *ᵥ fun _ ↦ 1) = 1 := by
      simp [P, Matrix.mulVec, dotProduct]
    have htrue : (P.toRPH 1 Finset.univ).energy x + P.rphConst 1 Finset.univ = 0 := by
      rw [← P.rqpEval_eq_rph_energy_add_const 1 Finset.univ x]
      have hfeas : P.IsFeasible x := by
        rw [BLP.isFeasible_iff]
        funext j
        fin_cases j
        simp [P, x, Matrix.mulVec, dotProduct]
      rw [P.rqpEval_of_isFeasible 1 Finset.univ hfeas, BLP.objective_eq_sum]
      simp [P]
    linarith
  · have hdiff := P.rphConstPaper_sub_rphConst 1 Finset.univ
    have hdot : dotProduct (P.selectB Finset.univ) (P.selectA Finset.univ *ᵥ fun _ ↦ 1) = 1 := by
      simp [P, Matrix.mulVec, dotProduct]
    rw [P.rqpEval_eq_rph_energy_add_const 1 Finset.univ x]
    linarith

/-! ### Weighted Exact Set Cover as a Binary Linear Program (Section 3.2) -/

/-- A Weighted Exact Set Covering (WEC) instance over universe `Fin m` with `n` weighted subsets
(`main.tex:369-378`). -/
@[ext] structure WeightedExactCover (m n : ℕ) where
  /-- Collection of subsets `S_1, …, S_n ⊆ {1, …, m}`. -/
  subsets : Fin n → Finset (Fin m)
  /-- Weights `w_1, …, w_n ∈ ℝ`. -/
  weights : Fin n → ℝ

namespace WeightedExactCover

variable {m n : ℕ}

/-- A subset collection `Q ⊆ {1, …, n}` is an exact cover of `Fin m` iff its union is all of
`Fin m` and its members are pairwise disjoint (`main.tex:369`). -/
def IsExactCover (W : WeightedExactCover m n) (Q : Finset (Fin n)) : Prop :=
  Q.biUnion W.subsets = Finset.univ ∧ (Q : Set (Fin n)).PairwiseDisjoint W.subsets

/-- Total weight `∑_{i ∈ Q} w_i` of a selected subcollection `Q` (`main.tex:369`). -/
def totalWeight (W : WeightedExactCover m n) (Q : Finset (Fin n)) : ℝ :=
  ∑ i ∈ Q, W.weights i

/-- Optimality of an exact cover `Q` for a Weighted Exact Set Cover instance. -/
def IsOptimal (W : WeightedExactCover m n) (Q : Finset (Fin n)) : Prop :=
  W.IsExactCover Q ∧ ∀ Q' : Finset (Fin n), W.IsExactCover Q' → W.totalWeight Q ≤ W.totalWeight Q'

/-- Indicator bit vector `x_i = 1` iff `i ∈ Q`. -/
def indicatorVec (Q : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ Q)

/-- Support subset `{i | x_i = true}` inverse to `indicatorVec`. -/
def supportSet (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i = true)

@[simp] theorem supportSet_indicatorVec (Q : Finset (Fin n)) :
    supportSet (indicatorVec Q) = Q := by
  ext i
  simp [supportSet, indicatorVec]

@[simp] theorem indicatorVec_supportSet (x : Fin n → Bool) :
    indicatorVec (supportSet x) = x := by
  funext i
  cases hx : x i <;> simp [indicatorVec, supportSet, hx]

/-- Binary Linear Program encoding of Weighted Exact Set Cover (`main.tex:373-377`). -/
def toBLP (W : WeightedExactCover m n) : BLP m n where
  c := W.weights
  A := fun j i ↦ if j ∈ W.subsets i then 1 else 0
  b := fun _ ↦ 1

/-- The incidence matrix of `W.toBLP` is entrywise nonnegative. -/
theorem toBLP_A_nonneg (W : WeightedExactCover m n) (j : Fin m) (i : Fin n) :
    0 ≤ W.toBLP.A j i := by
  change 0 ≤ if j ∈ W.subsets i then (1 : ℝ) else 0
  split_ifs <;> norm_num

/-- Every entry of the incidence matrix of `W.toBLP` lies in `{0, 1}`. -/
theorem toBLP_A_zero_or_one (W : WeightedExactCover m n) (j : Fin m) (i : Fin n) :
    W.toBLP.A j i = 0 ∨ W.toBLP.A j i = 1 := by
  change (if j ∈ W.subsets i then (1 : ℝ) else 0) = 0 ∨
    (if j ∈ W.subsets i then (1 : ℝ) else 0) = 1
  split_ifs <;> simp

/-- For any subcollection `Q`, `(A x)_e` counts how many subsets in `Q` contain `e`. -/
theorem toBLP_mulVec_indicatorVec (W : WeightedExactCover m n) (Q : Finset (Fin n)) (e : Fin m) :
    (W.toBLP.A *ᵥ toBinary (indicatorVec Q)) e =
      ((Q.filter (fun i ↦ e ∈ W.subsets i)).card : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, toBLP, indicatorVec, toBinary_apply]
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ Q)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases he : e ∈ W.subsets i <;> simp [hi, he]
  · intro i _ hi
    simp [hi]

/-- Exact cover feasibility is equivalent to BLP feasibility (`main.tex:369-377`). -/
theorem isExactCover_iff_isFeasible (W : WeightedExactCover m n) (Q : Finset (Fin n)) :
    W.IsExactCover Q ↔ W.toBLP.IsFeasible (indicatorVec Q) := by
  rw [BLP.isFeasible_iff_forall]
  constructor
  · rintro ⟨hcover, hdisj⟩ e
    rw [toBLP_mulVec_indicatorVec]
    change ((Q.filter (fun i ↦ e ∈ W.subsets i)).card : ℝ) = 1
    have he : e ∈ Q.biUnion W.subsets := by rw [hcover]; exact Finset.mem_univ e
    rw [Finset.mem_biUnion] at he
    obtain ⟨i₀, hi₀Q, heS⟩ := he
    have hfilt : Q.filter (fun i ↦ e ∈ W.subsets i) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hiQ, hei⟩
        by_contra hne
        have hdis := hdisj hiQ hi₀Q hne
        exact Finset.disjoint_left.mp hdis hei heS
      · rintro rfl
        exact ⟨hi₀Q, heS⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · intro hfeas
    have hcard : ∀ e : Fin m, (Q.filter (fun i ↦ e ∈ W.subsets i)).card = 1 := by
      intro e
      have h := hfeas e
      rw [toBLP_mulVec_indicatorVec] at h
      exact Nat.cast_injective (R := ℝ) (by simpa [toBLP] using h)
    constructor
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      have hpos : 0 < (Q.filter (fun i ↦ e ∈ W.subsets i)).card := by rw [hcard e]; norm_num
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hi
      exact ⟨i, hi.1, hi.2⟩
    · intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro e hei hej
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Q.filter (fun k ↦ e ∈ W.subsets k) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hi, hei⟩
        · exact Finset.mem_filter.mpr ⟨hj, hej⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hij, hcard e] at hle
      omega

/-- The total weight of `Q` equals the BLP objective of its indicator vector (`main.tex:374`). -/
theorem totalWeight_eq_objective (W : WeightedExactCover m n) (Q : Finset (Fin n)) :
    W.totalWeight Q = W.toBLP.objective (indicatorVec Q) := by
  rw [totalWeight, BLP.objective_eq_sum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ Q)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [toBLP, indicatorVec, hi]
  · intro i _ hi
    simp [indicatorVec, hi]

/-- Optimal exact covers correspond 1:1 to optimal solutions of `W.toBLP` (`main.tex:369-378`). -/
theorem isOptimal_iff_toBLP_isOptimal (W : WeightedExactCover m n) (Q : Finset (Fin n)) :
    W.IsOptimal Q ↔ W.toBLP.IsOptimal (indicatorVec Q) := by
  rw [IsOptimal, BLP.isOptimal_iff, isExactCover_iff_isFeasible, totalWeight_eq_objective]
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun y hy ↦ ?_⟩
    have hQ' : W.IsExactCover (supportSet y) := by
      rw [isExactCover_iff_isFeasible, indicatorVec_supportSet]
      exact hy
    have hle := hmin (supportSet y) hQ'
    rw [totalWeight_eq_objective, indicatorVec_supportSet] at hle
    exact hle
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun Q' hQ' ↦ ?_⟩
    rw [totalWeight_eq_objective]
    exact hmin (indicatorVec Q') ((W.isExactCover_iff_isFeasible Q').mp hQ')

end WeightedExactCover

end Papers.arxiv_2503_21222
