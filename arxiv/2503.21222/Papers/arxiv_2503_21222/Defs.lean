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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Constraint Generation on Binary Linear Programs

This module formalizes the core mathematical objects of Section 2 of Czégel and G.-Tóth,
*A Quantum Constraint Generation Framework for Binary Linear Programs* (`arXiv:2503.21222`):
binary linear programs `(BLP)`, row-selected relaxed problems, quadratic unconstrained binary
optimization `(QUBO)` and relaxed quadratic programs `(RQP)`, and Ising Hamiltonians `(RPH)`.

## Main definitions

* `Papers.arxiv_2503_21222.toBinary`, `Papers.arxiv_2503_21222.toSpin`: encodings of bit
  strings `Fin n → Bool` in `{0, 1}^n` and `{-1, 1}^n` satisfying `x = (σ + 1) / 2`.
* `Papers.arxiv_2503_21222.BLP`: a binary linear program `min {cᵀ x | A x = b, x ∈ {0, 1}ⁿ}`
  (`main.tex:91-95`).
* `Papers.arxiv_2503_21222.QUBO`: a quadratic unconstrained binary program
  `min {xᵀ Q x + cᵀ x + d | x ∈ {0, 1}ⁿ}` (`main.tex:106-110`).
* `Papers.arxiv_2503_21222.IsingHamiltonian`: an Ising spin Hamiltonian
  `H(σ) = -∑_{i,j} J_{ij} σ_i σ_j - μ ∑_i h_i σ_i` (`main.tex:151-153`).
* `Papers.arxiv_2503_21222.BLP.toQUBO`, `Papers.arxiv_2503_21222.BLP.rqp`,
  `Papers.arxiv_2503_21222.BLP.toRPH`: the penalized QUBO, relaxed quadratic program `(RQP)`,
  and relaxed problem Ising Hamiltonian `(RPH)` (`main.tex:122-170`, `main.tex:457-516`).
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

/-! ### Binary and spin vector encodings -/

/-- The `{0, 1}`-valued real vector corresponding to a bit string `x : Fin n → Bool`. -/
def toBinary {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if x i then 1 else 0

/-- The `{-1, 1}`-valued real spin vector corresponding to a bit string `x : Fin n → Bool`. -/
def toSpin {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if x i then 1 else -1

/-- Coordinate formula for `toBinary`. -/
theorem toBinary_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    toBinary x i = if x i then 1 else 0 := by
  rfl

/-- Coordinate formula for `toSpin`. -/
theorem toSpin_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    toSpin x i = if x i then 1 else -1 := by
  rfl

@[simp] theorem toBinary_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n} (h : x i = true) :
    toBinary x i = 1 := by
  simp [toBinary, h]

@[simp] theorem toBinary_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n} (h : x i = false) :
    toBinary x i = 0 := by
  simp [toBinary, h]

@[simp] theorem toSpin_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n} (h : x i = true) :
    toSpin x i = 1 := by
  simp [toSpin, h]

@[simp] theorem toSpin_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n} (h : x i = false) :
    toSpin x i = -1 := by
  simp [toSpin, h]

/-- Every coordinate of `toBinary x` lies in `{0, 1}`. -/
theorem toBinary_zero_or_one {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    toBinary x i = 0 ∨ toBinary x i = 1 := by
  cases hx : x i <;> simp [hx]

/-- Every coordinate of `toBinary x` lies in `[0, 1]`. -/
theorem toBinary_nonneg {n : ℕ} (x : Fin n → Bool) (i : Fin n) : 0 ≤ toBinary x i := by
  cases hx : x i <;> simp [hx]

/-- Every coordinate of `toBinary x` is at most `1`. -/
theorem toBinary_le_one {n : ℕ} (x : Fin n → Bool) (i : Fin n) : toBinary x i ≤ 1 := by
  cases hx : x i <;> simp [hx]

/-- The spin-to-binary affine bijection `x_i = (σ_i + 1) / 2` (`main.tex:463`). -/
theorem toBinary_eq_toSpin_add_one_div_two {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    toBinary x i = (toSpin x i + 1) / 2 := by
  cases hx : x i <;> simp [hx]

/-- Vector form of `x = (1 / 2) • (σ + 1)` (`main.tex:463`). -/
theorem toBinary_vec_eq {n : ℕ} (x : Fin n → Bool) :
    toBinary x = (1 / 2 : ℝ) • (toSpin x + fun _ ↦ (1 : ℝ)) := by
  ext i
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, toBinary_eq_toSpin_add_one_div_two]
  ring

/-- The inverse binary-to-spin map `σ_i = 2 x_i - 1`. -/
theorem toSpin_eq_two_mul_toBinary_sub_one {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    toSpin x i = 2 * toBinary x i - 1 := by
  cases hx : x i
  · simp [hx]
  · simp [hx]; norm_num

/-- Every spin coordinate squares to `1`. -/
@[simp] theorem toSpin_sq {n : ℕ} (x : Fin n → Bool) (i : Fin n) : toSpin x i ^ 2 = 1 := by
  cases hx : x i <;> simp [hx]

/-- The absolute difference of two binary coordinates is at most `1`. -/
theorem abs_toBinary_sub_le_one {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    |toBinary x i - toBinary y i| ≤ 1 := by
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- `toBinary` is injective on `Fin n → Bool`. -/
theorem toBinary_injective {n : ℕ} : Function.Injective (toBinary (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- `toSpin` is injective on `Fin n → Bool`. -/
theorem toSpin_injective {n : ℕ} : Function.Injective (toSpin (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  all_goals linarith

/-! ### Binary Linear Programs (`BLP`) -/

/-- A binary linear program `min {cᵀ x | A x = b, x ∈ {0, 1}ⁿ}` (`main.tex:91-95`). -/
@[ext] structure BLP (m n : ℕ) where
  /-- Objective cost vector `c ∈ ℝⁿ`. -/
  c : Fin n → ℝ
  /-- Linear equality constraint matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side constraint vector `b ∈ ℝᵐ`. -/
  b : Fin m → ℝ

namespace BLP

variable {m n : ℕ}

/-- Linear objective `cᵀ x` of `P` at binary assignment `x`. -/
def objective (P : BLP m n) (x : Fin n → Bool) : ℝ :=
  dotProduct P.c (toBinary x)

/-- Formula `P.objective x = cᵀ x`. -/
theorem objective_eq_dotProduct (P : BLP m n) (x : Fin n → Bool) :
    P.objective x = dotProduct P.c (toBinary x) := by
  rfl

/-- Sum formula `P.objective x = ∑ i, c_i x_i`. -/
theorem objective_eq_sum (P : BLP m n) (x : Fin n → Bool) :
    P.objective x = ∑ i : Fin n, P.c i * toBinary x i := by
  rfl

/-- Feasibility predicate `A x = b` for `(BLP)` (`main.tex:92`). -/
def IsFeasible (P : BLP m n) (x : Fin n → Bool) : Prop :=
  P.A *ᵥ toBinary x = P.b

/-- Characterization of feasibility as `A x = b`. -/
theorem isFeasible_iff (P : BLP m n) (x : Fin n → Bool) :
    P.IsFeasible x ↔ P.A *ᵥ toBinary x = P.b := by
  rfl

/-- Coordinatewise characterization of feasibility. -/
theorem isFeasible_iff_forall (P : BLP m n) (x : Fin n → Bool) :
    P.IsFeasible x ↔ ∀ j : Fin m, (P.A *ᵥ toBinary x) j = P.b j :=
  funext_iff

/-- The finite set `S_BLP` of feasible binary solutions of `P`. -/
noncomputable def feasibleSet (P : BLP m n) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter P.IsFeasible

/-- The finite set of infeasible binary assignments of `P`. -/
noncomputable def infeasibleSet (P : BLP m n) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun x ↦ ¬ P.IsFeasible x)

/-- Optimality of a binary assignment `x` for `(BLP)`. -/
def IsOptimal (P : BLP m n) (x : Fin n → Bool) : Prop :=
  P.IsFeasible x ∧ ∀ y : Fin n → Bool, P.IsFeasible y → P.objective x ≤ P.objective y

/-- Characterization of BLP optimality. -/
theorem isOptimal_iff (P : BLP m n) (x : Fin n → Bool) :
    P.IsOptimal x ↔
      P.IsFeasible x ∧ ∀ y : Fin n → Bool, P.IsFeasible y → P.objective x ≤ P.objective y := by
  rfl

/-- Squared residual `(A x - b)ᵀ (A x - b)` penalizing constraint violation (`main.tex:115`). -/
def penaltySq (P : BLP m n) (x : Fin n → Bool) : ℝ :=
  dotProduct (P.A *ᵥ toBinary x - P.b) (P.A *ᵥ toBinary x - P.b)

/-- Formula `P.penaltySq x = (A x - b)ᵀ (A x - b)`. -/
theorem penaltySq_eq_dotProduct (P : BLP m n) (x : Fin n → Bool) :
    P.penaltySq x = dotProduct (P.A *ᵥ toBinary x - P.b) (P.A *ᵥ toBinary x - P.b) := by
  rfl

/-- Membership in `feasibleSet` characterizes `IsFeasible`. -/
@[simp] theorem mem_feasibleSet {P : BLP m n} {x : Fin n → Bool} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := by
  classical
  simp [feasibleSet]

/-- Membership in `infeasibleSet` characterizes `¬ IsFeasible`. -/
@[simp] theorem mem_infeasibleSet {P : BLP m n} {x : Fin n → Bool} :
    x ∈ P.infeasibleSet ↔ ¬ P.IsFeasible x := by
  classical
  simp [infeasibleSet]

/-- `penaltySq` equals the sum of squared row residuals `∑ j, ((A x)_j - b_j)²`. -/
theorem penaltySq_eq_sum_sq (P : BLP m n) (x : Fin n → Bool) :
    P.penaltySq x = ∑ j : Fin m, ((P.A *ᵥ toBinary x) j - P.b j) ^ 2 := by
  simp only [penaltySq, dotProduct, Pi.sub_apply, sq]

/-- The squared constraint residual is always nonnegative. -/
theorem penaltySq_nonneg (P : BLP m n) (x : Fin n → Bool) : 0 ≤ P.penaltySq x := by
  rw [penaltySq_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- The squared constraint residual vanishes if and only if `x` is feasible (`main.tex:534`). -/
theorem penaltySq_eq_zero_iff (P : BLP m n) (x : Fin n → Bool) :
    P.penaltySq x = 0 ↔ P.IsFeasible x := by
  rw [penaltySq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext j
    have hj := h j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h j _
    rw [h, sub_self, sq, mul_zero]

/-- For every infeasible `x`, `(A x - b)ᵀ (A x - b) > 0` (`main.tex:534`). -/
theorem penaltySq_pos_of_not_feasible (P : BLP m n) {x : Fin n → Bool} (hx : ¬ P.IsFeasible x) :
    0 < P.penaltySq x :=
  lt_of_le_of_ne (P.penaltySq_nonneg x) (Ne.symm (mt (P.penaltySq_eq_zero_iff x).mp hx))

/-- If `x` is feasible, its squared penalty is zero. -/
theorem penaltySq_eq_zero_of_feasible (P : BLP m n) {x : Fin n → Bool} (hx : P.IsFeasible x) :
    P.penaltySq x = 0 :=
  (P.penaltySq_eq_zero_iff x).mpr hx

/-! ### Row-selected relaxed constraint systems -/

/-- Penalty matrix `Â ∈ ℝ^{m × n}` retaining rows of `A` in `I` and zeroing all other rows
(`main.tex:130`). -/
def selectA (P : BLP m n) (I : Finset (Fin m)) : Matrix (Fin m) (Fin n) ℝ :=
  fun j i ↦ if j ∈ I then P.A j i else 0

/-- Penalty right-hand side `b̂ ∈ ℝᵐ` retaining entries of `b` in `I` and zeroing all other
entries (`main.tex:130`). -/
def selectB (P : BLP m n) (I : Finset (Fin m)) : Fin m → ℝ :=
  fun j ↦ if j ∈ I then P.b j else 0

/-- Relaxed binary linear program keeping only the constraints indexed by `I`. -/
def relaxed (P : BLP m n) (I : Finset (Fin m)) : BLP m n :=
  ⟨P.c, P.selectA I, P.selectB I⟩

@[simp] theorem relaxed_c (P : BLP m n) (I : Finset (Fin m)) : (P.relaxed I).c = P.c := by
  rfl

@[simp] theorem relaxed_A (P : BLP m n) (I : Finset (Fin m)) :
    (P.relaxed I).A = P.selectA I := by
  rfl

@[simp] theorem relaxed_b (P : BLP m n) (I : Finset (Fin m)) :
    (P.relaxed I).b = P.selectB I := by
  rfl

/-- Entrywise formula for `selectA`. -/
theorem selectA_apply (P : BLP m n) (I : Finset (Fin m)) (j : Fin m) (i : Fin n) :
    P.selectA I j i = if j ∈ I then P.A j i else 0 := by
  rfl

/-- Entrywise formula for `selectB`. -/
theorem selectB_apply (P : BLP m n) (I : Finset (Fin m)) (j : Fin m) :
    P.selectB I j = if j ∈ I then P.b j else 0 := by
  rfl

@[simp] theorem selectA_of_mem (P : BLP m n) {I : Finset (Fin m)} {j : Fin m} (hj : j ∈ I)
    (i : Fin n) : P.selectA I j i = P.A j i := by
  simp [selectA, hj]

@[simp] theorem selectA_of_notMem (P : BLP m n) {I : Finset (Fin m)} {j : Fin m} (hj : j ∉ I)
    (i : Fin n) : P.selectA I j i = 0 := by
  simp [selectA, hj]

@[simp] theorem selectB_of_mem (P : BLP m n) {I : Finset (Fin m)} {j : Fin m} (hj : j ∈ I) :
    P.selectB I j = P.b j := by
  simp [selectB, hj]

@[simp] theorem selectB_of_notMem (P : BLP m n) {I : Finset (Fin m)} {j : Fin m} (hj : j ∉ I) :
    P.selectB I j = 0 := by
  simp [selectB, hj]

@[simp] theorem selectA_empty (P : BLP m n) : P.selectA ∅ = 0 := by
  ext j i
  simp [selectA]

@[simp] theorem selectB_empty (P : BLP m n) : P.selectB ∅ = 0 := by
  ext j
  simp [selectB]

@[simp] theorem selectA_univ (P : BLP m n) : P.selectA Finset.univ = P.A := by
  ext j i
  simp [selectA]

@[simp] theorem selectB_univ (P : BLP m n) : P.selectB Finset.univ = P.b := by
  ext j
  simp [selectB]

@[simp] theorem relaxed_univ (P : BLP m n) : P.relaxed Finset.univ = P := by
  ext <;> simp [relaxed]

@[simp] theorem relaxed_objective (P : BLP m n) (I : Finset (Fin m)) (x : Fin n → Bool) :
    (P.relaxed I).objective x = P.objective x := by
  rfl

/-- `selectA P I` acts on a vector by masking each row by `j ∈ I`. -/
theorem selectA_mulVec_apply (P : BLP m n) (I : Finset (Fin m)) (v : Fin n → ℝ) (j : Fin m) :
    (P.selectA I *ᵥ v) j = if j ∈ I then (P.A *ᵥ v) j else 0 := by
  by_cases hj : j ∈ I <;> simp [Matrix.mulVec, dotProduct, selectA, hj]

/-- `selectA P I` equals left-multiplication of `A` by the indicator diagonal matrix. -/
theorem selectA_eq_diagonal_mul (P : BLP m n) (I : Finset (Fin m)) :
    P.selectA I = Matrix.diagonal (fun j : Fin m ↦ if j ∈ I then (1 : ℝ) else 0) * P.A := by
  ext j i
  by_cases hj : j ∈ I <;> simp [selectA, Matrix.diagonal_mul, hj]

/-- `selectB P I` equals multiplication of `b` by the indicator diagonal matrix. -/
theorem selectB_eq_diagonal_mulVec (P : BLP m n) (I : Finset (Fin m)) :
    P.selectB I = Matrix.diagonal (fun j : Fin m ↦ if j ∈ I then (1 : ℝ) else 0) *ᵥ P.b := by
  ext j
  by_cases hj : j ∈ I <;> simp [selectB, Matrix.mulVec_diagonal, hj]

/-- `x` is feasible for `P.relaxed I` iff it satisfies every constraint `j ∈ I`. -/
theorem isFeasible_relaxed_iff (P : BLP m n) (I : Finset (Fin m)) (x : Fin n → Bool) :
    (P.relaxed I).IsFeasible x ↔ ∀ j ∈ I, (P.A *ᵥ toBinary x) j = P.b j := by
  constructor
  · intro h j hj
    have h' := congrFun h j
    simpa [relaxed, selectA_mulVec_apply, selectB, hj] using h'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simpa [relaxed, selectA_mulVec_apply, selectB, hj] using h j hj
    · simp [relaxed, selectA_mulVec_apply, selectB, hj]

/-- The squared penalty of `P.relaxed I` sums squared residuals over `j ∈ I`. -/
theorem penaltySq_relaxed_eq_sum (P : BLP m n) (I : Finset (Fin m)) (x : Fin n → Bool) :
    (P.relaxed I).penaltySq x = ∑ j ∈ I, ((P.A *ᵥ toBinary x) j - P.b j) ^ 2 := by
  rw [penaltySq_eq_sum_sq, ← Finset.sum_subset (Finset.subset_univ I)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [relaxed, selectA_mulVec_apply, selectB, hj]
  · intro j _ hj
    simp [relaxed, selectA_mulVec_apply, selectB, hj]

/-- Adding constraints cannot decrease the relaxed squared penalty. -/
theorem penaltySq_relaxed_mono (P : BLP m n) {I I' : Finset (Fin m)} (h : I ⊆ I')
    (x : Fin n → Bool) :
    (P.relaxed I).penaltySq x ≤ (P.relaxed I').penaltySq x := by
  rw [penaltySq_relaxed_eq_sum, penaltySq_relaxed_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun j _ _ ↦ sq_nonneg _

/-- Adding constraints shrinks (monotonically) the relaxed feasible region. -/
theorem feasibleSet_relaxed_antitone (P : BLP m n) {I I' : Finset (Fin m)} (h : I ⊆ I') :
    (P.relaxed I').feasibleSet ⊆ (P.relaxed I).feasibleSet := by
  intro x hx
  rw [mem_feasibleSet, isFeasible_relaxed_iff] at hx ⊢
  exact fun j hj ↦ hx j (h hj)

/-- Every feasible solution of `(BLP)` is feasible for every relaxation `P.relaxed I`. -/
theorem feasibleSet_subset_relaxed (P : BLP m n) (I : Finset (Fin m)) :
    P.feasibleSet ⊆ (P.relaxed I).feasibleSet := by
  simpa [relaxed_univ] using P.feasibleSet_relaxed_antitone (Finset.subset_univ I)

end BLP

/-! ### Quadratic Unconstrained Binary Optimization (`QUBO`) and `(RQP)` -/

/-- A quadratic unconstrained binary optimization problem
`min {xᵀ Q x + cᵀ x + d | x ∈ {0, 1}ⁿ}` (`main.tex:106-110`). -/
@[ext] structure QUBO (n : ℕ) where
  /-- Quadratic interaction matrix `Q ∈ ℝ^{n × n}`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Linear cost vector `c ∈ ℝⁿ`. -/
  c : Fin n → ℝ
  /-- Constant offset `d ∈ ℝ`. -/
  d : ℝ

namespace QUBO

variable {n : ℕ}

/-- Evaluation `xᵀ Q x + cᵀ x + d` of a QUBO on a binary vector `x` (`main.tex:107`). -/
def eval (q : QUBO n) (x : Fin n → Bool) : ℝ :=
  dotProduct (toBinary x) (q.Q *ᵥ toBinary x) + dotProduct q.c (toBinary x) + q.d

/-- Formula for `QUBO.eval`. -/
theorem eval_eq (q : QUBO n) (x : Fin n → Bool) :
    q.eval x = dotProduct (toBinary x) (q.Q *ᵥ toBinary x) + dotProduct q.c (toBinary x) + q.d := by
  rfl

/-- Optimality of a binary vector `x` for a QUBO. -/
def IsMinimizer (q : QUBO n) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, q.eval x ≤ q.eval y

/-- Characterization of QUBO minimality. -/
theorem isMinimizer_iff (q : QUBO n) (x : Fin n → Bool) :
    q.IsMinimizer x ↔ ∀ y : Fin n → Bool, q.eval x ≤ q.eval y := by
  rfl

end QUBO

namespace BLP

variable {m n : ℕ}

/-- Penalized QUBO associated with `(BLP)` and penalty weight `M` (`main.tex:122-124`). -/
def toQUBO (P : BLP m n) (M : ℝ) : QUBO n where
  Q := M • (P.Aᵀ * P.A)
  c := P.c - (2 * M) • (P.b ᵥ* P.A)
  d := M * dotProduct P.b P.b

@[simp] theorem toQUBO_Q (P : BLP m n) (M : ℝ) : (P.toQUBO M).Q = M • (P.Aᵀ * P.A) := by
  rfl

@[simp] theorem toQUBO_c (P : BLP m n) (M : ℝ) :
    (P.toQUBO M).c = P.c - (2 * M) • (P.b ᵥ* P.A) := by
  rfl

@[simp] theorem toQUBO_d (P : BLP m n) (M : ℝ) :
    (P.toQUBO M).d = M * dotProduct P.b P.b := by
  rfl

/-- Relaxed Quadratic Program `(RQP)` for active constraint set `I` and penalty weight `M`
(`main.tex:134-137`). -/
def rqp (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) : QUBO n :=
  (P.relaxed I).toQUBO M

/-- `(RQP)` equals the penalized QUBO of the relaxed BLP. -/
theorem rqp_eq_relaxed_toQUBO (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    P.rqp M I = (P.relaxed I).toQUBO M := by
  rfl

/-- Objective value of `(RQP)` at binary vector `x`. -/
def rqpEval (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) (x : Fin n → Bool) : ℝ :=
  (P.rqp M I).eval x

/-- Evaluation formula for `rqpEval`. -/
theorem rqpEval_eq_eval (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) (x : Fin n → Bool) :
    P.rqpEval M I x = (P.rqp M I).eval x := by
  rfl

end BLP

/-! ### Ising Hamiltonians and Relaxed Problem Hamiltonian (`RPH`) -/

/-- An Ising spin Hamiltonian `H(σ) = -∑_{i,j} J_{ij} σ_i σ_j - μ ∑_i h_i σ_i` on `n` spins
(`main.tex:151-153`, `main.tex:496`). -/
@[ext] structure IsingHamiltonian (n : ℕ) where
  /-- Coupling matrix `J ∈ ℝ^{n × n}`. -/
  J : Matrix (Fin n) (Fin n) ℝ
  /-- External field vector `h ∈ ℝⁿ`. -/
  h : Fin n → ℝ
  /-- Field scaling coefficient `μ ∈ ℝ`. -/
  μ : ℝ

namespace IsingHamiltonian

variable {n : ℕ}

/-- Energy `H(σ) = -∑_{i,j} J_{ij} σ_i σ_j - μ ∑_i h_i σ_i` at spin configuration `toSpin x`
(`main.tex:152`). -/
def energy (H : IsingHamiltonian n) (x : Fin n → Bool) : ℝ :=
  -(dotProduct (toSpin x) (H.J *ᵥ toSpin x)) - H.μ * dotProduct H.h (toSpin x)

/-- Formula for `IsingHamiltonian.energy`. -/
theorem energy_eq (H : IsingHamiltonian n) (x : Fin n → Bool) :
    H.energy x =
      -(dotProduct (toSpin x) (H.J *ᵥ toSpin x)) - H.μ * dotProduct H.h (toSpin x) := by
  rfl

/-- Explicit double-sum expansion of `IsingHamiltonian.energy` matching `main.tex:152`. -/
theorem energy_eq_sum (H : IsingHamiltonian n) (x : Fin n → Bool) :
    H.energy x =
      -(∑ i : Fin n, ∑ j : Fin n, H.J i j * toSpin x i * toSpin x j) -
        H.μ * ∑ i : Fin n, H.h i * toSpin x i := by
  simp only [energy, dotProduct, Matrix.mulVec]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Ground state energy `OPT(H) = min_{σ ∈ {-1, 1}ⁿ} H(σ)` (`main.tex:166`, `main.tex:591`). -/
noncomputable def groundEnergy (H : IsingHamiltonian n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty H.energy

/-- Ground state predicate `∀ y, H.energy x ≤ H.energy y`. -/
def IsGroundState (H : IsingHamiltonian n) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, H.energy x ≤ H.energy y

/-- Characterization of Ising ground states. -/
theorem isGroundState_iff (H : IsingHamiltonian n) (x : Fin n → Bool) :
    H.IsGroundState x ↔ ∀ y : Fin n → Bool, H.energy x ≤ H.energy y := by
  rfl

/-- Every spin configuration has energy at least `H.groundEnergy`. -/
theorem groundEnergy_le (H : IsingHamiltonian n) (x : Fin n → Bool) :
    H.groundEnergy ≤ H.energy x :=
  Finset.inf'_le H.energy (Finset.mem_univ x)

/-- There exists a spin configuration achieving `H.groundEnergy`. -/
theorem exists_groundState (H : IsingHamiltonian n) :
    ∃ x : Fin n → Bool, H.energy x = H.groundEnergy :=
  Finset.exists_mem_eq_inf' Finset.univ_nonempty H.energy |>.imp fun _ h ↦ h.2.symm

/-- `x` is a ground state iff its energy equals `H.groundEnergy`. -/
theorem isGroundState_iff_energy_eq (H : IsingHamiltonian n) (x : Fin n → Bool) :
    H.IsGroundState x ↔ H.energy x = H.groundEnergy := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := H.exists_groundState
    exact le_antisymm (hy ▸ hx y) (H.groundEnergy_le x)
  · intro hx y
    rw [hx]
    exact H.groundEnergy_le y

end IsingHamiltonian

namespace BLP

variable {m n : ℕ}

/-- Relaxed Problem Hamiltonian `(RPH)` obtained from `(RQP)` (`main.tex:156-168`,
`main.tex:501-515`). -/
noncomputable def toRPH (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    IsingHamiltonian n where
  J := (-(1 / 4 : ℝ) * M) • ((P.selectA I)ᵀ * P.selectA I)
  h :=
    P.c - (2 * M) • (P.selectB I ᵥ* P.selectA I) +
      M • ((fun _ ↦ (1 : ℝ)) ᵥ* ((P.selectA I)ᵀ * P.selectA I))
  μ := -(1 / 2 : ℝ)

@[simp] theorem toRPH_J (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    (P.toRPH M I).J = (-(1 / 4 : ℝ) * M) • ((P.selectA I)ᵀ * P.selectA I) := by
  rfl

@[simp] theorem toRPH_h (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    (P.toRPH M I).h =
      P.c - (2 * M) • (P.selectB I ᵥ* P.selectA I) +
        M • ((fun _ ↦ (1 : ℝ)) ᵥ* ((P.selectA I)ᵀ * P.selectA I)) := by
  rfl

@[simp] theorem toRPH_μ (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    (P.toRPH M I).μ = -(1 / 2 : ℝ) := by
  rfl

/-- Exact additive constant `RQP((σ + 1) / 2) - H(σ)` with the corrected minus sign on
`- M b̂ᵀ Â 1` (compare `main.tex:473` with the sign typo in `main.tex:476, 483`). -/
noncomputable def rphConst (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) : ℝ :=
  (1 / 4 : ℝ) * M * dotProduct (fun _ ↦ (1 : ℝ)) (((P.selectA I)ᵀ * P.selectA I) *ᵥ fun _ ↦ 1) +
    (1 / 2 : ℝ) * dotProduct (fun _ ↦ (1 : ℝ)) P.c -
    M * dotProduct (P.selectB I) (P.selectA I *ᵥ fun _ ↦ 1) +
    M * dotProduct (P.selectB I) (P.selectB I)

/-- Formula for `rphConst`. -/
theorem rphConst_eq (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    P.rphConst M I =
      (1 / 4 : ℝ) * M *
          dotProduct (fun _ ↦ (1 : ℝ)) (((P.selectA I)ᵀ * P.selectA I) *ᵥ fun _ ↦ 1) +
        (1 / 2 : ℝ) * dotProduct (fun _ ↦ (1 : ℝ)) P.c -
        M * dotProduct (P.selectB I) (P.selectA I *ᵥ fun _ ↦ 1) +
        M * dotProduct (P.selectB I) (P.selectB I) := by
  rfl

/-- Literal constant printed in `main.tex:483` (containing `+ M b̂ᵀ Â 1` instead of
`- M b̂ᵀ Â 1`), kept solely to formalize the sign-discrepancy counterexample. -/
noncomputable def rphConstPaper (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) : ℝ :=
  (1 / 4 : ℝ) * M * dotProduct (fun _ ↦ (1 : ℝ)) (((P.selectA I)ᵀ * P.selectA I) *ᵥ fun _ ↦ 1) +
    (1 / 2 : ℝ) * dotProduct (fun _ ↦ (1 : ℝ)) P.c +
    M * dotProduct (P.selectB I) (P.selectA I *ᵥ fun _ ↦ 1) +
    M * dotProduct (P.selectB I) (P.selectB I)

/-- Exact difference between the printed constant (`main.tex:483`) and the true constant. -/
theorem rphConstPaper_sub_rphConst (P : BLP m n) (M : ℝ) (I : Finset (Fin m)) :
    P.rphConstPaper M I - P.rphConst M I =
      2 * M * dotProduct (P.selectB I) (P.selectA I *ᵥ fun _ ↦ 1) := by
  simp only [rphConstPaper, rphConst]
  ring

end BLP

end Papers.arxiv_2503_21222
