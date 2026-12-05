module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2507_13776.Relaxations

/-!
# Strengthened Equality-Constrained MBQP and $\ell_0$-Norm Reformulations

Formalization of Section 2.3 (Examples 1–2) of Di Hou, Tianyun Tang, and Kim-Chuan Toh,
"RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs"
(`arXiv:2507.13776v1`, `main.tex`), under standard Lean axioms.

## Main declarations

- **Strengthened equality-constrained MBQP (`(SMBQP-E)` & `(COMP)`)**: `EqualityMBQPProblem`,
  `EqualityMBQPProblem.HasStandardAssumptions`, `equalityMbqpObj`, `equalityMbqpFeasible`,
  `equalityMbqpOptVal`, `equalityMbqpRealOptVal`, `smbqpToMBQP`, `smbqpFeasible`, `smbqpOptVal`,
  `smbqpRealOptVal`, `smbqpOptVal_eq_equalityMbqpOptVal`, `smbqpSlackFeasible`,
  `smbqpSlackOptVal`, `smbqpSlackRealOptVal`, `compPrimalFeasible`, `compPrimalOptVal`,
  `compPrimalRealOptVal`, `compPrimalToQCQP`, `compEqSet`, `compFeasible`, `compOptVal`,
  `compRealOptVal`, `compFeasible_eq_dnnFeasible`, `compLiteralFeasible`, `compLiteralOptVal`,
  `compLiteralRealOptVal`, `thm_tightness_SMBQP`, `thm_tightness_SMBQP_real`,
  `sampleEqualityMBQPProblem`, `sampleEqualityMBQPProblem_hasStandardAssumptions`,
  `sampleEqualityMBQPProblem_feasible_nonempty`.
- **$\ell_0$-norm constraint reformulations**: `l0Norm`, `projX`, `l0ScaledNormSet₁`,
  `l0ScaledBigMSet₂`, `l0ScaledCompSet₃`, `l0ScaledBigMSet₂_eq_l0ScaledCompSet₃`,
  `example_L0_scaled_eq`, `l0NormSet₁`, `l0BigMSet₂`, `l0CompSet₃`, `example_L0_eq`.

## Source correspondence

From `main.tex` (`arXiv:2507.13776v1`):
- `Example~\ref{example-SMBQP}`, `\eqref{prob-MBQP-eq}`–`\eqref{COMP}`: `EqualityMBQPProblem`,
  `smbqpToMBQP`, `smbqpFeasible`, `smbqpSlackFeasible`, `compPrimalFeasible`, `compPrimalToQCQP`,
  `compEqSet`, `compFeasible`, `compOptVal`, `compFeasible_eq_dnnFeasible`.
- `Theorem~\ref{thm-tightness-SMBQP}`: `thm_tightness_SMBQP`, `thm_tightness_SMBQP_real`.
- `Example~\ref{example-L0}`, `\eqref{L0-comp}`: `l0Norm`, `projX`, `l0ScaledNormSet₁`,
  `l0ScaledBigMSet₂`, `l0ScaledCompSet₃`, `example_L0_scaled_eq`, `l0NormSet₁`, `l0BigMSet₂`,
  `l0CompSet₃`, `example_L0_eq`.

## Formalization notes

- `(COMP)` (`arXiv:2507.13776v1`, `main.tex`): $\mathcal{E}_C$ writes $X'_{ij} = 0$ on
  $B \times \{n+1,\dots,n+p\}$ instead of matched pairs $(i_k, n+k)$ for $x_B \circ s = 0$
  (`compLiteralFeasible` vs `compFeasible`).
-/

namespace Papers.arxiv_2507_13776

@[expose] public section

open Matrix

section PrivateHelpers

private lemma image_coe_ereal {α : Type*} (f : α → ℝ) (S : Set α) :
    ((fun x ↦ (f x : EReal)) '' S) = ((fun r : ℝ ↦ (r : EReal)) '' (f '' S)) := by
  ext z; simp [Set.mem_image]

private lemma dotProduct_single_pair {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (x : n → ℝ) :
    (∑ a : n, x a * ∑ b : n, (if i = a ∧ j = b then (1 : ℝ) else 0) * x b) = x i * x j := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [Ne.symm ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

private lemma dotProduct_half_symmSingle_of_ne {n : Type*} [Fintype n]
    {i j : n} (hij : i ≠ j) (x : n → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle i j).toMatrix *ᵥ x) = x i * x j := by
  classical
  rw [map_smul, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_of_ne hij, dotProduct]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.single_apply, add_mul,
    Finset.sum_add_distrib, mul_add]
  rw [dotProduct_single_pair i j x, dotProduct_single_pair j i x]; ring

private lemma sum_finSumFinEquiv_eq {a b : ℕ} (f : Fin (a + b) → ℝ) :
    (∑ u, f u) = (∑ i, f (Fin.castAdd b i)) + ∑ k, f (Fin.natAdd a k) := by
  refine (finSumFinEquiv.sum_comp f).symm.trans ?_; rw [Fintype.sum_sum_type]; rfl

end PrivateHelpers

/-! ### Strengthened equality-constrained MBQP (`(SMBQP-E)` and `(COMP)`) -/

section ExampleSMBQP

/-- Data of an equality-constrained mixed-binary quadratic program `(MBQP-E)` over `Fin n → ℝ`
with `m` linear equality constraints and binary variable index set `B`. -/
@[ext]
structure EqualityMBQPProblem (m n : ℕ) where
  /-- Symmetric quadratic cost matrix $Q \in \mathbb{S}^n$. -/
  Q : Matrix.SymmFrobenius (Fin n)
  /-- Linear cost vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Equality constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Equality right-hand side vector $b \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Index set $B \subseteq \mathrm{Fin}\,n$ of binary variables $x_i \in \{0, 1\}$. -/
  B : Finset (Fin n)

/-- Standing regularity assumptions for an `EqualityMBQPProblem`: full row rank `A.rank = m`
and componentwise nonnegativity `∀ i, 0 ≤ b i`. -/
def EqualityMBQPProblem.HasStandardAssumptions {m n : ℕ}
    (prob : EqualityMBQPProblem m n) : Prop :=
  prob.A.rank = m ∧ ∀ i, 0 ≤ prob.b i

/-- Equivalence unfolding `EqualityMBQPProblem.HasStandardAssumptions`. -/
@[simp, grind =] lemma EqualityMBQPProblem.hasStandardAssumptions_iff {m n : ℕ}
    (prob : EqualityMBQPProblem m n) :
    prob.HasStandardAssumptions ↔ prob.A.rank = m ∧ ∀ i, 0 ≤ prob.b i := .rfl

/-- Quadratic objective function $x^\top Q x + 2 c^\top x$ of an `EqualityMBQPProblem`. -/
def equalityMbqpObj {m n : ℕ} (prob : EqualityMBQPProblem m n) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x)

/-- Pointwise evaluation formula for `equalityMbqpObj`. -/
@[simp, grind =] lemma equalityMbqpObj_apply {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (x : Fin n → ℝ) :
    equalityMbqpObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x) := rfl

/-- Feasible set of `(MBQP-E)`: `A x = b`, binary on `B`, and `0 ≤ x`. -/
def equalityMbqpFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) : Set (Fin n → ℝ) :=
  {x | prob.A *ᵥ x = prob.b ∧ (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i}

/-- Membership characterization for `equalityMbqpFeasible`. -/
@[simp, grind =] lemma mem_equalityMbqpFeasible_iff {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (x : Fin n → ℝ) :
    x ∈ equalityMbqpFeasible prob ↔
      prob.A *ᵥ x = prob.b ∧ (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i := .rfl

/-- Extended-real optimal value of `(MBQP-E)`. -/
noncomputable def equalityMbqpOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : EReal :=
  sInf ((fun x ↦ (equalityMbqpObj prob x : EReal)) '' equalityMbqpFeasible prob)

/-- Definitional formula for `equalityMbqpOptVal`. -/
lemma equalityMbqpOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    equalityMbqpOptVal prob =
      sInf ((fun x ↦ (equalityMbqpObj prob x : EReal)) '' equalityMbqpFeasible prob) := rfl

/-- Real-valued optimal value of `(MBQP-E)`. -/
noncomputable def equalityMbqpRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : ℝ :=
  sInf (equalityMbqpObj prob '' equalityMbqpFeasible prob)

/-- Definitional formula for `equalityMbqpRealOptVal`. -/
lemma equalityMbqpRealOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    equalityMbqpRealOptVal prob = sInf (equalityMbqpObj prob '' equalityMbqpFeasible prob) := rfl

/-- Strengthened equality-constrained problem `(SMBQP-E)` obtained by appending the redundant
bound constraints $x_B \le e$ to an `EqualityMBQPProblem`. -/
def smbqpToMBQP {m n : ℕ} (prob : EqualityMBQPProblem m n) : MBQPProblem m prob.B.card n where
  Q := prob.Q; c := prob.c; A := prob.A
  G := Matrix.of fun k j ↦ if j = prob.B.orderEmbOfFin rfl k then 1 else 0
  b := prob.b; d := 1; B := prob.B

/-- Quadratic cost matrix of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_Q {m n : ℕ} (p : EqualityMBQPProblem m n) :
    (smbqpToMBQP p).Q = p.Q := rfl

/-- Linear cost vector of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_c {m n : ℕ} (p : EqualityMBQPProblem m n) :
    (smbqpToMBQP p).c = p.c := rfl

/-- Equality constraint matrix of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_A {m n : ℕ} (p : EqualityMBQPProblem m n) :
    (smbqpToMBQP p).A = p.A := rfl

/-- Entry formula for the inequality constraint matrix of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_G_apply {m n : ℕ} (p : EqualityMBQPProblem m n)
    (k : Fin p.B.card) (j : Fin n) :
    (smbqpToMBQP p).G k j = if j = p.B.orderEmbOfFin rfl k then 1 else 0 := rfl

/-- Equality right-hand side vector of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_b {m n : ℕ} (p : EqualityMBQPProblem m n) :
    (smbqpToMBQP p).b = p.b := rfl

/-- Inequality right-hand side vector of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_d {m n : ℕ} (p : EqualityMBQPProblem m n) :
    (smbqpToMBQP p).d = 1 := rfl

/-- Binary variable index set of `smbqpToMBQP p`. -/
@[simp, grind =] lemma smbqpToMBQP_B {m n : ℕ} (p : EqualityMBQPProblem m n) :
    (smbqpToMBQP p).B = p.B := rfl

/-- `smbqpToMBQP prob` satisfies the standing assumptions of `MBQPProblem` if and only if
`prob` satisfies those of `EqualityMBQPProblem`. -/
theorem smbqpToMBQP_hasStandardAssumptions {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    (smbqpToMBQP prob).HasStandardAssumptions ↔ prob.HasStandardAssumptions := by
  rw [MBQPProblem.hasStandardAssumptions_iff, EqualityMBQPProblem.hasStandardAssumptions_iff,
    smbqpToMBQP_A, smbqpToMBQP_b]

/-- The objective of `smbqpToMBQP prob` agrees with `equalityMbqpObj prob`. -/
theorem mbqpObj_smbqpToMBQP {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (x : Fin n → ℝ) : mbqpObj (smbqpToMBQP prob) x = equalityMbqpObj prob x := rfl

/-- Feasible set of `(SMBQP-E)`: `A x = b`, `x_B ≤ 1`, binary on `B`, and `0 ≤ x`. -/
def smbqpFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) : Set (Fin n → ℝ) :=
  {x | prob.A *ᵥ x = prob.b ∧ (∀ i ∈ prob.B, x i ≤ 1) ∧
    (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i}

/-- Membership characterization for `smbqpFeasible`. -/
@[simp, grind =] lemma mem_smbqpFeasible_iff {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (x : Fin n → ℝ) :
    x ∈ smbqpFeasible prob ↔ prob.A *ᵥ x = prob.b ∧ (∀ i ∈ prob.B, x i ≤ 1) ∧
      (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i := .rfl

private lemma smbqp_mulVec_G_apply {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (x : Fin n → ℝ) (k : Fin prob.B.card) :
    ((smbqpToMBQP prob).G *ᵥ x) k = x (prob.B.orderEmbOfFin rfl k) := by
  simp [Matrix.mulVec, dotProduct]

/-- `smbqpFeasible prob` coincides with `mbqpFeasible (smbqpToMBQP prob)`. -/
theorem smbqpFeasible_eq_mbqpFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpFeasible prob = mbqpFeasible (smbqpToMBQP prob) := by
  ext x; rw [mem_smbqpFeasible_iff, mem_mbqpFeasible_iff, smbqpToMBQP_A, smbqpToMBQP_b,
    smbqpToMBQP_B]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [Pi.le_def]; refine ⟨fun h k ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa [smbqp_mulVec_G_apply] using h _ (Finset.orderEmbOfFin_mem prob.B rfl k)
  · rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin prob.B rfl] at hi
    obtain ⟨k, rfl⟩ := hi; simpa [smbqp_mulVec_G_apply] using h k

/-- Appending the redundant upper-bound constraints $x_B \le e$ leaves the feasible set
unchanged. -/
theorem smbqpFeasible_eq_equalityMbqpFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpFeasible prob = equalityMbqpFeasible prob := by
  ext x; rw [mem_smbqpFeasible_iff, mem_equalityMbqpFeasible_iff]
  refine ⟨fun ⟨hAx, _, hB, hx⟩ ↦ ⟨hAx, hB, hx⟩, fun ⟨hAx, hB, hx⟩ ↦ ⟨hAx, fun i hi ↦ ?_, hB, hx⟩⟩
  rcases hB i hi with h0 | h1 <;> linarith

/-- Extended-real optimal value $v^{P_1}$ of `(SMBQP-E)`. -/
noncomputable def smbqpOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : EReal :=
  sInf ((fun x ↦ (equalityMbqpObj prob x : EReal)) '' smbqpFeasible prob)

/-- Definitional formula for `smbqpOptVal`. -/
lemma smbqpOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpOptVal prob =
      sInf ((fun x ↦ (equalityMbqpObj prob x : EReal)) '' smbqpFeasible prob) := rfl

/-- Real-valued optimal value of `(SMBQP-E)`. -/
noncomputable def smbqpRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : ℝ :=
  sInf (equalityMbqpObj prob '' smbqpFeasible prob)

/-- Definitional formula for `smbqpRealOptVal`. -/
lemma smbqpRealOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpRealOptVal prob = sInf (equalityMbqpObj prob '' smbqpFeasible prob) := rfl

/-- `smbqpOptVal prob` equals `mbqpOptVal (smbqpToMBQP prob)`. -/
theorem smbqpOptVal_eq_mbqpOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpOptVal prob = mbqpOptVal (smbqpToMBQP prob) := by
  rw [smbqpOptVal, mbqpOptVal_def, smbqpFeasible_eq_mbqpFeasible]; simp_rw [mbqpObj_smbqpToMBQP]

/-- `smbqpRealOptVal prob` equals `mbqpRealOptVal (smbqpToMBQP prob)`. -/
theorem smbqpRealOptVal_eq_mbqpRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpRealOptVal prob = mbqpRealOptVal (smbqpToMBQP prob) := by
  rw [smbqpRealOptVal, mbqpRealOptVal_def, smbqpFeasible_eq_mbqpFeasible,
    show mbqpObj (smbqpToMBQP prob) = equalityMbqpObj prob from funext (mbqpObj_smbqpToMBQP prob)]

/-- Extended-real optimal values of `(SMBQP-E)` and `(MBQP-E)` coincide. -/
theorem smbqpOptVal_eq_equalityMbqpOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpOptVal prob = equalityMbqpOptVal prob := by
  rw [smbqpOptVal, equalityMbqpOptVal, smbqpFeasible_eq_equalityMbqpFeasible]

/-- Real-valued optimal values of `(SMBQP-E)` and `(MBQP-E)` coincide. -/
theorem smbqpRealOptVal_eq_equalityMbqpRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpRealOptVal prob = equalityMbqpRealOptVal prob := by
  rw [smbqpRealOptVal, equalityMbqpRealOptVal, smbqpFeasible_eq_equalityMbqpFeasible]

/-- Feasible set of the slack reformulation `(P_2)` of `(SMBQP-E)`: `(x, s)` with `A x = b`,
`x_B + s = 1`, binary `x` on `B`, `0 ≤ x`, and `0 ≤ s`. -/
def smbqpSlackFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    Set ((Fin n → ℝ) × (Fin prob.B.card → ℝ)) :=
  {xs | prob.A *ᵥ xs.1 = prob.b ∧
    (∀ k : Fin prob.B.card, xs.1 (prob.B.orderEmbOfFin rfl k) + xs.2 k = 1) ∧
    (∀ i ∈ prob.B, xs.1 i = 0 ∨ xs.1 i = 1) ∧ (∀ i, 0 ≤ xs.1 i) ∧ ∀ k, 0 ≤ xs.2 k}

/-- Membership characterization for `smbqpSlackFeasible`. -/
@[simp, grind =] lemma mem_smbqpSlackFeasible_iff {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ)) :
    xs ∈ smbqpSlackFeasible prob ↔ prob.A *ᵥ xs.1 = prob.b ∧
      (∀ k : Fin prob.B.card, xs.1 (prob.B.orderEmbOfFin rfl k) + xs.2 k = 1) ∧
      (∀ i ∈ prob.B, xs.1 i = 0 ∨ xs.1 i = 1) ∧ (∀ i, 0 ≤ xs.1 i) ∧ ∀ k, 0 ≤ xs.2 k := .rfl

/-- `smbqpSlackFeasible prob` coincides with `mbqpSlackFeasible (smbqpToMBQP prob)`. -/
theorem smbqpSlackFeasible_eq_mbqpSlackFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpSlackFeasible prob = mbqpSlackFeasible (smbqpToMBQP prob) := by
  ext ⟨x, s⟩; rw [mem_smbqpSlackFeasible_iff, mem_mbqpSlackFeasible_iff, smbqpToMBQP_A,
    smbqpToMBQP_b, smbqpToMBQP_B]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp only [funext_iff, Pi.add_apply, smbqp_mulVec_G_apply, smbqpToMBQP_d, Pi.one_apply]

/-- Extended-real optimal value $v^{P_2}$ of the slack reformulation of `(SMBQP-E)`. -/
noncomputable def smbqpSlackOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : EReal :=
  sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦
    (equalityMbqpObj prob xs.1 : EReal)) '' smbqpSlackFeasible prob)

/-- Definitional formula for `smbqpSlackOptVal`. -/
lemma smbqpSlackOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpSlackOptVal prob =
      sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦
        (equalityMbqpObj prob xs.1 : EReal)) '' smbqpSlackFeasible prob) := rfl

/-- Real-valued optimal value of the slack reformulation of `(SMBQP-E)`. -/
noncomputable def smbqpSlackRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : ℝ :=
  sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦ equalityMbqpObj prob xs.1) ''
    smbqpSlackFeasible prob)

/-- Definitional formula for `smbqpSlackRealOptVal`. -/
lemma smbqpSlackRealOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpSlackRealOptVal prob =
      sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦ equalityMbqpObj prob xs.1) ''
        smbqpSlackFeasible prob) := rfl

/-- `smbqpSlackOptVal prob` equals `mbqpSlackOptVal (smbqpToMBQP prob)`. -/
theorem smbqpSlackOptVal_eq_mbqpSlackOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    smbqpSlackOptVal prob = mbqpSlackOptVal (smbqpToMBQP prob) := by
  rw [smbqpSlackOptVal, mbqpSlackOptVal_def, smbqpSlackFeasible_eq_mbqpSlackFeasible]
  simp_rw [mbqpObj_smbqpToMBQP]

/-- `smbqpSlackRealOptVal prob` equals `mbqpSlackRealOptVal (smbqpToMBQP prob)`. -/
theorem smbqpSlackRealOptVal_eq_mbqpSlackRealOptVal {m n : ℕ}
    (prob : EqualityMBQPProblem m n) :
    smbqpSlackRealOptVal prob = mbqpSlackRealOptVal (smbqpToMBQP prob) := by
  rw [smbqpSlackRealOptVal, mbqpSlackRealOptVal_def, smbqpSlackFeasible_eq_mbqpSlackFeasible]
  simp_rw [mbqpObj_smbqpToMBQP]

/-- Feasible set of the complementarity reformulation `(P_3)`: `(x, s)` with `A x = b`,
`x_B + s = 1`, componentwise complementarity `x_B ∘ s = 0`, `0 ≤ x`, and `0 ≤ s`. -/
def compPrimalFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    Set ((Fin n → ℝ) × (Fin prob.B.card → ℝ)) :=
  {xs | prob.A *ᵥ xs.1 = prob.b ∧
    (∀ k : Fin prob.B.card, xs.1 (prob.B.orderEmbOfFin rfl k) + xs.2 k = 1) ∧
    (∀ k : Fin prob.B.card, xs.1 (prob.B.orderEmbOfFin rfl k) * xs.2 k = 0) ∧
    (∀ i, 0 ≤ xs.1 i) ∧ ∀ k, 0 ≤ xs.2 k}

/-- Membership characterization for `compPrimalFeasible`. -/
@[simp, grind =] lemma mem_compPrimalFeasible_iff {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ)) :
    xs ∈ compPrimalFeasible prob ↔ prob.A *ᵥ xs.1 = prob.b ∧
      (∀ k : Fin prob.B.card, xs.1 (prob.B.orderEmbOfFin rfl k) + xs.2 k = 1) ∧
      (∀ k : Fin prob.B.card, xs.1 (prob.B.orderEmbOfFin rfl k) * xs.2 k = 0) ∧
      (∀ i, 0 ≤ xs.1 i) ∧ ∀ k, 0 ≤ xs.2 k := .rfl

/-- Under $x_B + s = e$, complementarity $x_B \circ s = 0$ is equivalent to binarity
$x_B \in \{0, 1\}^p$, so the feasible sets of `(P_3)` and `(P_2)` coincide. -/
theorem compPrimalFeasible_eq_smbqpSlackFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compPrimalFeasible prob = smbqpSlackFeasible prob := by
  ext ⟨x, s⟩; rw [mem_compPrimalFeasible_iff, mem_smbqpSlackFeasible_iff]; dsimp only
  refine and_congr_right fun _ ↦ and_congr_right fun hsum ↦ and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · intro hcomp i hi
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin prob.B rfl] at hi
    obtain ⟨k, rfl⟩ := hi
    rcases mul_eq_zero.mp (hcomp k) with hx | hs
    · exact .inl hx
    · exact .inr (by linarith [hsum k])
  · intro hB k; rcases hB _ (Finset.orderEmbOfFin_mem prob.B rfl k) with hx | hx
    · simp [hx]
    · simp [show s k = 0 by linarith [hsum k]]

/-- Extended-real optimal value $v^{P_3}$ of the complementarity reformulation `(P_3)`. -/
noncomputable def compPrimalOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : EReal :=
  sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦
    (equalityMbqpObj prob xs.1 : EReal)) '' compPrimalFeasible prob)

/-- Definitional formula for `compPrimalOptVal`. -/
lemma compPrimalOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compPrimalOptVal prob =
      sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦
        (equalityMbqpObj prob xs.1 : EReal)) '' compPrimalFeasible prob) := rfl

/-- Real-valued optimal value of the complementarity reformulation `(P_3)`. -/
noncomputable def compPrimalRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : ℝ :=
  sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦ equalityMbqpObj prob xs.1) ''
    compPrimalFeasible prob)

/-- Definitional formula for `compPrimalRealOptVal`. -/
lemma compPrimalRealOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compPrimalRealOptVal prob =
      sInf ((fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦ equalityMbqpObj prob xs.1) ''
        compPrimalFeasible prob) := rfl

/-- Extended-real optimal values of `(P_3)` and `(P_2)` coincide. -/
theorem compPrimalOptVal_eq_smbqpSlackOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compPrimalOptVal prob = smbqpSlackOptVal prob := by
  rw [compPrimalOptVal, smbqpSlackOptVal, compPrimalFeasible_eq_smbqpSlackFeasible]

/-- Real-valued optimal values of `(P_3)` and `(P_2)` coincide. -/
theorem compPrimalRealOptVal_eq_smbqpSlackRealOptVal {m n : ℕ}
    (prob : EqualityMBQPProblem m n) :
    compPrimalRealOptVal prob = smbqpSlackRealOptVal prob := by
  rw [compPrimalRealOptVal, smbqpSlackRealOptVal, compPrimalFeasible_eq_smbqpSlackFeasible]

/-- Zero-padded symmetric quadratic cost matrix of `(P_3)` over the joint variable `(x, s)`. -/
noncomputable def compPrimalQCQPQuad {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    Matrix.SymmFrobenius (Fin (n + prob.B.card)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun u v ↦ match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
      | .inl i, .inl j => prob.Q.toMatrix i j
      | _, _ => 0)
    (by
      ext u v; cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
        simp [Matrix.transpose_apply, hu, hv, prob.Q.toMatrix_apply_comm])

/-- Index equivalence packing the `m` linear equalities, `|B|` slack equalities, and `|B|`
complementarity equalities of `(P_3)` into `Fin (m + prob.B.card + prob.B.card)`. -/
noncomputable def compPrimalEqIdx {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    (Fin m ⊕ Fin prob.B.card) ⊕ Fin prob.B.card ≃ Fin (m + prob.B.card + prob.B.card) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- Expresses `(P_3)` as a `QCQPProblem` over `Fin (n + prob.B.card)`. -/
noncomputable def compPrimalToQCQP {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    QCQPProblem (n + prob.B.card) (m + prob.B.card + prob.B.card) (n + prob.B.card) where
  Q := compPrimalQCQPQuad prob
  c := fun u ↦ match finSumFinEquiv.symm u with | .inl i => prob.c i | .inr _ => 0
  ineqQuad := fun _ ↦ 0
  ineqLin := fun u v ↦ if v = u then -1 else 0
  ineqConst := fun _ ↦ 0
  eqQuad := fun r ↦ match (compPrimalEqIdx prob).symm r with
    | .inl (.inl _) => 0
    | .inl (.inr _) => 0
    | .inr k => (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle
        (finSumFinEquiv (.inl (prob.B.orderEmbOfFin rfl k))) (finSumFinEquiv (.inr k))
  eqLin := fun r v ↦ match (compPrimalEqIdx prob).symm r with
    | .inl (.inl i) => match finSumFinEquiv.symm v with | .inl j => prob.A i j | .inr _ => 0
    | .inl (.inr k) =>
        (if v = finSumFinEquiv (.inl (prob.B.orderEmbOfFin rfl k)) then 1 else 0) +
        (if v = finSumFinEquiv (.inr k) then 1 else 0)
    | .inr _ => 0
  eqConst := fun r ↦ match (compPrimalEqIdx prob).symm r with
    | .inl (.inl i) => -prob.b i
    | .inl (.inr _) => -1
    | .inr _ => 0

private lemma compQCQP_Q_castAdd_castAdd {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (i j : Fin n) :
    (compPrimalToQCQP prob).Q.toMatrix
      (Fin.castAdd prob.B.card i) (Fin.castAdd prob.B.card j) = prob.Q.toMatrix i j := by
  dsimp only [compPrimalToQCQP, compPrimalQCQPQuad]
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]

private lemma compQCQP_Q_natAdd {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (k : Fin prob.B.card) (v : Fin (n + prob.B.card)) :
    (compPrimalToQCQP prob).Q.toMatrix (Fin.natAdd n k) v = 0 := by
  dsimp only [compPrimalToQCQP, compPrimalQCQPQuad]
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    finSumFinEquiv_symm_apply_natAdd]

private lemma compQCQP_Q_castAdd_natAdd {m n : ℕ}
    (prob : EqualityMBQPProblem m n) (i : Fin n) (k : Fin prob.B.card) :
    (compPrimalToQCQP prob).Q.toMatrix (Fin.castAdd prob.B.card i) (Fin.natAdd n k) = 0 := by
  dsimp only [compPrimalToQCQP, compPrimalQCQPQuad]
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

private lemma compQCQP_c_castAdd {m n : ℕ} (prob : EqualityMBQPProblem m n) (i : Fin n) :
    (compPrimalToQCQP prob).c (Fin.castAdd prob.B.card i) = prob.c i := by
  dsimp only [compPrimalToQCQP]; rw [finSumFinEquiv_symm_apply_castAdd]

private lemma compQCQP_c_natAdd {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (k : Fin prob.B.card) :
    (compPrimalToQCQP prob).c (Fin.natAdd n k) = 0 := by
  dsimp only [compPrimalToQCQP]; rw [finSumFinEquiv_symm_apply_natAdd]

private lemma compQCQP_eq_inl_inl_val {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (z : Fin (n + prob.B.card) → ℝ) (i : Fin m) :
    z ⬝ᵥ (((compPrimalToQCQP prob).eqQuad (compPrimalEqIdx prob (.inl (.inl i)))).toMatrix *ᵥ z) +
      (compPrimalToQCQP prob).eqLin (compPrimalEqIdx prob (.inl (.inl i))) ⬝ᵥ z +
      (compPrimalToQCQP prob).eqConst (compPrimalEqIdx prob (.inl (.inl i))) =
      (prob.A *ᵥ (fun j ↦ z (Fin.castAdd prob.B.card j))) i - prob.b i := by
  dsimp only [compPrimalToQCQP]; rw [(compPrimalEqIdx prob).symm_apply_apply]; dsimp only
  rw [map_zero, Matrix.zero_mulVec, dotProduct_zero, zero_add, dotProduct,
    sum_finSumFinEquiv_eq (a := n) (b := prob.B.card)]
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

private lemma compQCQP_eq_inl_inr_val {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (z : Fin (n + prob.B.card) → ℝ) (k : Fin prob.B.card) :
    z ⬝ᵥ (((compPrimalToQCQP prob).eqQuad (compPrimalEqIdx prob (.inl (.inr k)))).toMatrix *ᵥ z) +
      (compPrimalToQCQP prob).eqLin (compPrimalEqIdx prob (.inl (.inr k))) ⬝ᵥ z +
      (compPrimalToQCQP prob).eqConst (compPrimalEqIdx prob (.inl (.inr k))) =
      z (Fin.castAdd prob.B.card (prob.B.orderEmbOfFin rfl k)) + z (Fin.natAdd n k) - 1 := by
  dsimp only [compPrimalToQCQP]; rw [(compPrimalEqIdx prob).symm_apply_apply]; dsimp only
  rw [map_zero, Matrix.zero_mulVec, dotProduct_zero, zero_add]
  simp only [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  change z (Fin.castAdd prob.B.card (prob.B.orderEmbOfFin rfl k)) + z (Fin.natAdd n k) + -1 = _
  ring

private lemma compQCQP_eq_inr_val {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (z : Fin (n + prob.B.card) → ℝ) (k : Fin prob.B.card) :
    z ⬝ᵥ (((compPrimalToQCQP prob).eqQuad (compPrimalEqIdx prob (.inr k))).toMatrix *ᵥ z) +
      (compPrimalToQCQP prob).eqLin (compPrimalEqIdx prob (.inr k)) ⬝ᵥ z +
      (compPrimalToQCQP prob).eqConst (compPrimalEqIdx prob (.inr k)) =
      z (Fin.castAdd prob.B.card (prob.B.orderEmbOfFin rfl k)) * z (Fin.natAdd n k) := by
  dsimp only [compPrimalToQCQP]; rw [(compPrimalEqIdx prob).symm_apply_apply]; dsimp only
  simp only [dotProduct, zero_mul, Finset.sum_const_zero, add_zero]
  exact dotProduct_half_symmSingle_of_ne (finSumFinEquiv.injective.ne Sum.inl_ne_inr) z

private lemma qcqpObj_compPrimalToQCQP_eq {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (z : Fin (n + prob.B.card) → ℝ) :
    qcqpObj (compPrimalToQCQP prob) z =
      equalityMbqpObj prob (fun i ↦ z (Fin.castAdd prob.B.card i)) := by
  rw [qcqpObj_apply, equalityMbqpObj_apply]
  have hQ : z ⬝ᵥ ((compPrimalToQCQP prob).Q.toMatrix *ᵥ z) =
      (fun i ↦ z (Fin.castAdd prob.B.card i)) ⬝ᵥ
        (prob.Q.toMatrix *ᵥ fun i ↦ z (Fin.castAdd prob.B.card i)) := by
    simp only [dotProduct, Matrix.mulVec]; rw [sum_finSumFinEquiv_eq (a := n) (b := prob.B.card)]
    simp only [compQCQP_Q_natAdd, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_finSumFinEquiv_eq (a := n) (b := prob.B.card)]
    simp only [compQCQP_Q_castAdd_castAdd, compQCQP_Q_castAdd_natAdd, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hc : (compPrimalToQCQP prob).c ⬝ᵥ z =
      prob.c ⬝ᵥ fun i ↦ z (Fin.castAdd prob.B.card i) := by
    simp only [dotProduct]; rw [sum_finSumFinEquiv_eq (a := n) (b := prob.B.card)]
    simp only [compQCQP_c_castAdd, compQCQP_c_natAdd, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hQ, hc]

/-- Feasibility in the QCQP encoding `compPrimalToQCQP prob` is equivalent to membership of the
split pair `(x, s)` in `compPrimalFeasible prob`. -/
theorem qcqpFeasible_compPrimalToQCQP_iff {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (z : Fin (n + prob.B.card) → ℝ) :
    z ∈ qcqpFeasible (compPrimalToQCQP prob) ↔
      (fun i ↦ z (Fin.castAdd prob.B.card i), fun k ↦ z (Fin.natAdd n k)) ∈
        compPrimalFeasible prob := by
  rw [mem_qcqpFeasible_iff, mem_compPrimalFeasible_iff]
  have hineq : (∀ u, z ⬝ᵥ (((compPrimalToQCQP prob).ineqQuad u).toMatrix *ᵥ z) +
      (compPrimalToQCQP prob).ineqLin u ⬝ᵥ z + (compPrimalToQCQP prob).ineqConst u ≤ 0) ↔
      (∀ i, 0 ≤ z (Fin.castAdd prob.B.card i)) ∧ ∀ k, 0 ≤ z (Fin.natAdd n k) := by
    simp_rw [show ∀ u, z ⬝ᵥ (((compPrimalToQCQP prob).ineqQuad u).toMatrix *ᵥ z) +
        (compPrimalToQCQP prob).ineqLin u ⬝ᵥ z + (compPrimalToQCQP prob).ineqConst u = -z u from
      fun u ↦ by simp [compPrimalToQCQP, dotProduct], neg_nonpos]
    refine ⟨fun h ↦ ⟨fun i ↦ h _, fun k ↦ h _⟩, fun ⟨h1, h2⟩ u ↦ ?_⟩
    rw [← finSumFinEquiv.apply_symm_apply u]
    rcases finSumFinEquiv.symm u with i | k
    · exact h1 i
    · exact h2 k
  have heq : (∀ r, z ⬝ᵥ (((compPrimalToQCQP prob).eqQuad r).toMatrix *ᵥ z) +
      (compPrimalToQCQP prob).eqLin r ⬝ᵥ z + (compPrimalToQCQP prob).eqConst r = 0) ↔
      prob.A *ᵥ (fun i ↦ z (Fin.castAdd prob.B.card i)) = prob.b ∧
      (∀ k : Fin prob.B.card, z (Fin.castAdd prob.B.card (prob.B.orderEmbOfFin rfl k)) +
        z (Fin.natAdd n k) = 1) ∧
      (∀ k : Fin prob.B.card, z (Fin.castAdd prob.B.card (prob.B.orderEmbOfFin rfl k)) *
        z (Fin.natAdd n k) = 0) := by
    refine ⟨fun h ↦ ⟨funext fun i ↦ sub_eq_zero.mp (by
        have hi := h (compPrimalEqIdx prob (.inl (.inl i))); rwa [compQCQP_eq_inl_inl_val] at hi),
      fun k ↦ sub_eq_zero.mp (by
        have hk := h (compPrimalEqIdx prob (.inl (.inr k))); rwa [compQCQP_eq_inl_inr_val] at hk),
      fun k ↦ by have hk := h (compPrimalEqIdx prob (.inr k)); rwa [compQCQP_eq_inr_val] at hk⟩,
      fun ⟨hAx, hsum1, hcomp⟩ r ↦ ?_⟩
    rw [← (compPrimalEqIdx prob).apply_symm_apply r]
    rcases (compPrimalEqIdx prob).symm r with (i | k) | k
    · rw [compQCQP_eq_inl_inl_val, hAx, sub_self]
    · rw [compQCQP_eq_inl_inr_val, hsum1 k, sub_self]
    · rw [compQCQP_eq_inr_val, hcomp k]
  rw [hineq, heq]
  exact ⟨fun ⟨⟨hx0, hs0⟩, hAx, hsum1, hcomp⟩ ↦ ⟨hAx, hsum1, hcomp, hx0, hs0⟩,
    fun ⟨hAx, hsum1, hcomp, hx0, hs0⟩ ↦ ⟨⟨hx0, hs0⟩, hAx, hsum1, hcomp⟩⟩

private lemma image_qcqpFeasible_compPrimalToQCQP {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    qcqpObj (compPrimalToQCQP prob) '' qcqpFeasible (compPrimalToQCQP prob) =
      (fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦ equalityMbqpObj prob xs.1) ''
        compPrimalFeasible prob := by
  ext r; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (qcqpFeasible_compPrimalToQCQP_iff prob z).mp hz,
      (qcqpObj_compPrimalToQCQP_eq prob z).symm⟩
  · rintro ⟨xs, hxs, rfl⟩
    let z : Fin (n + prob.B.card) → ℝ := fun u ↦ Sum.elim xs.1 xs.2 (finSumFinEquiv.symm u)
    have hzx : (fun i ↦ z (Fin.castAdd prob.B.card i)) = xs.1 := by
      ext i; exact congrArg (Sum.elim xs.1 xs.2) (finSumFinEquiv_symm_apply_castAdd i)
    have hzs : (fun k ↦ z (Fin.natAdd n k)) = xs.2 := by
      ext k; exact congrArg (Sum.elim xs.1 xs.2) (finSumFinEquiv_symm_apply_natAdd k)
    refine ⟨z, (qcqpFeasible_compPrimalToQCQP_iff prob z).mpr (by simpa [hzx, hzs] using hxs), ?_⟩
    rw [qcqpObj_compPrimalToQCQP_eq prob z, hzx]

/-- The extended-real QCQP optimal value of `compPrimalToQCQP prob` equals
`compPrimalOptVal prob`. -/
theorem qcqpOptVal_compPrimalToQCQP {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    qcqpOptVal (compPrimalToQCQP prob) = compPrimalOptVal prob := by
  rw [qcqpOptVal_def, compPrimalOptVal, image_coe_ereal (qcqpObj (compPrimalToQCQP prob)),
    image_coe_ereal (fun xs : (Fin n → ℝ) × (Fin prob.B.card → ℝ) ↦ equalityMbqpObj prob xs.1),
    image_qcqpFeasible_compPrimalToQCQP]

/-- The real-valued QCQP optimal value of `compPrimalToQCQP prob` equals
`compPrimalRealOptVal prob`. -/
theorem qcqpRealOptVal_compPrimalToQCQP {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    qcqpRealOptVal (compPrimalToQCQP prob) = compPrimalRealOptVal prob := by
  rw [qcqpRealOptVal_def, compPrimalRealOptVal, image_qcqpFeasible_compPrimalToQCQP]

/-- Affine equality constraint set $\mathcal{F}_C \cap \mathcal{E}_C$ of the complementarity
relaxation `(COMP)`, enforcing matched-pair complementarity $X'_{i_k, n+k} = 0$ for each
$k \in \mathrm{Fin}\,|B|$. -/
def compEqSet {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))) :=
  let P := smbqpToMBQP prob
  {Y' | dnnEqMatrix P *ᵥ blockVec Y' = dnnRhsVec P ∧
    dnnEqMatrix P * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec P) (blockVec Y') ∧
    (∀ k : Fin prob.B.card,
      (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl k)) (.inr k) = 0) ∧
    blockZ Y' = 1}

/-- Membership characterization for `compEqSet`. -/
@[simp, grind =] lemma mem_compEqSet_iff {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))) :
    Y' ∈ compEqSet prob ↔
      let P := smbqpToMBQP prob
      dnnEqMatrix P *ᵥ blockVec Y' = dnnRhsVec P ∧
      dnnEqMatrix P * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec P) (blockVec Y') ∧
      (∀ k : Fin prob.B.card,
        (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl k)) (.inr k) = 0) ∧
      blockZ Y' = 1 := .rfl

/-- Feasible set of the doubly nonnegative complementarity relaxation `(COMP)`. -/
def compFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))) :=
  {Y' | Y' ∈ compEqSet prob ∧
    Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin prob.B.card)) ∧ IsNonnegMat Y'}

/-- Membership characterization for `compFeasible`. -/
@[simp, grind =] lemma mem_compFeasible_iff {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))) :
    Y' ∈ compFeasible prob ↔ Y' ∈ compEqSet prob ∧
      Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin prob.B.card)) ∧ IsNonnegMat Y' := .rfl

/-- Extended-real optimal value $v^{\mathrm{COMP}}$ of the complementarity relaxation `(COMP)`. -/
noncomputable def compOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : EReal :=
  sInf ((fun Y' ↦ (inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y' : EReal)) ''
    compFeasible prob)

/-- Definitional formula for `compOptVal`. -/
lemma compOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compOptVal prob =
      sInf ((fun Y' ↦ (inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y' : EReal)) ''
        compFeasible prob) := rfl

/-- Real-valued optimal value of the complementarity relaxation `(COMP)`. -/
noncomputable def compRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : ℝ :=
  sInf ((fun Y' ↦ inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y') '' compFeasible prob)

/-- Definitional formula for `compRealOptVal`. -/
lemma compRealOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compRealOptVal prob =
      sInf ((fun Y' ↦ inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y') '' compFeasible prob) := rfl

private lemma comp_diag_add_offdiag_eq {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card)))
    (hAX : dnnEqMatrix (smbqpToMBQP prob) * (blockMat Y').toMatrix =
      Matrix.vecMulVec (dnnRhsVec (smbqpToMBQP prob)) (blockVec Y'))
    (k : Fin prob.B.card) :
    (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl k))
        (.inl (prob.B.orderEmbOfFin rfl k)) +
      (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl k)) (.inr k) =
      blockVec Y' (.inl (prob.B.orderEmbOfFin rfl k)) := by
  have h := congrFun (congrFun hAX (.inr k)) (.inl (prob.B.orderEmbOfFin rfl k))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, dnnEqMatrix_inr_inl, smbqpToMBQP_G_apply,
    ite_mul, one_mul, zero_mul, dnnEqMatrix_inr_inr, Matrix.vecMulVec_apply, dnnRhsVec_inr,
    smbqpToMBQP_d, Pi.one_apply] at h
  rw [Finset.sum_eq_single (prob.B.orderEmbOfFin rfl k) (fun a _ ha ↦ by simp [ha])
    (fun hk ↦ False.elim (hk (Finset.mem_univ _))),
    Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))] at h
  simp only [↓reduceIte] at h
  rw [Matrix.SymmFrobenius.toMatrix_apply_comm (blockMat Y') (.inr k)
    (.inl (prob.B.orderEmbOfFin rfl k))] at h
  exact h

/-- The affine equality constraint set of `(COMP)` equals `dnnEqSet (smbqpToMBQP prob)`. -/
theorem compEqSet_eq_dnnEqSet {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compEqSet prob = dnnEqSet (smbqpToMBQP prob) := by
  ext Y'; rw [mem_compEqSet_iff, mem_dnnEqSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hAX ↦ and_congr_left fun _ ↦ ?_
  have hrel := comp_diag_add_offdiag_eq prob Y' hAX
  refine ⟨fun h i hi ↦ ?_, fun h k ↦ ?_⟩
  · rw [smbqpToMBQP_B, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin prob.B rfl] at hi
    obtain ⟨k, rfl⟩ := hi; linarith [hrel k, h k]
  · linarith [hrel k, h _ (Finset.orderEmbOfFin_mem prob.B rfl k)]

/-- The feasible sets of `(COMP)` and `(DNN)` for `smbqpToMBQP prob` coincide identically. -/
theorem compFeasible_eq_dnnFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compFeasible prob = dnnFeasible (smbqpToMBQP prob) := by
  ext Y'; rw [mem_compFeasible_iff, mem_dnnFeasible_iff, compEqSet_eq_dnnEqSet]

/-- The extended-real optimal values of `(COMP)` and `(DNN)` coincide. -/
theorem compOptVal_eq_dnnOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compOptVal prob = dnnOptVal (smbqpToMBQP prob) := by
  rw [compOptVal, dnnOptVal_def, compFeasible_eq_dnnFeasible]

/-- The real-valued optimal values of `(COMP)` and `(DNN)` coincide. -/
theorem compRealOptVal_eq_dnnRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compRealOptVal prob = dnnRealOptVal (smbqpToMBQP prob) := by
  rw [compRealOptVal, dnnRealOptVal_def, compFeasible_eq_dnnFeasible]

/-- Literal Cartesian-product complementarity feasible set enforcing $X'_{i, n+j} = 0$ for all
pairs $(i, j) \in B \times \mathrm{Fin}\,|B|$. -/
def compLiteralFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))) :=
  let P := smbqpToMBQP prob
  {Y' | (dnnEqMatrix P *ᵥ blockVec Y' = dnnRhsVec P ∧
      dnnEqMatrix P * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec P) (blockVec Y') ∧
      (∀ (i j : Fin prob.B.card),
        (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl i)) (.inr j) = 0) ∧
      blockZ Y' = 1) ∧
    Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin prob.B.card)) ∧ IsNonnegMat Y'}

/-- Membership characterization for `compLiteralFeasible`. -/
@[simp, grind =] lemma mem_compLiteralFeasible_iff {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))) :
    Y' ∈ compLiteralFeasible prob ↔
      let P := smbqpToMBQP prob
      (dnnEqMatrix P *ᵥ blockVec Y' = dnnRhsVec P ∧
        dnnEqMatrix P * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec P) (blockVec Y') ∧
        (∀ (i j : Fin prob.B.card),
          (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl i)) (.inr j) = 0) ∧
        blockZ Y' = 1) ∧
      Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin prob.B.card)) ∧ IsNonnegMat Y' := .rfl

/-- Extended-real optimal value over the literal Cartesian-product complementarity set
`compLiteralFeasible`. -/
noncomputable def compLiteralOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : EReal :=
  sInf ((fun Y' ↦ (inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y' : EReal)) ''
    compLiteralFeasible prob)

/-- Definitional formula for `compLiteralOptVal`. -/
lemma compLiteralOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compLiteralOptVal prob =
      sInf ((fun Y' ↦ (inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y' : EReal)) ''
        compLiteralFeasible prob) := rfl

/-- Real-valued optimal value over the literal Cartesian-product complementarity set
`compLiteralFeasible`. -/
noncomputable def compLiteralRealOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) : ℝ :=
  sInf ((fun Y' ↦ inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y') '' compLiteralFeasible prob)

/-- Definitional formula for `compLiteralRealOptVal`. -/
lemma compLiteralRealOptVal_def {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compLiteralRealOptVal prob =
      sInf ((fun Y' ↦ inner ℝ (dnnCostMatrix (smbqpToMBQP prob)) Y') ''
        compLiteralFeasible prob) := rfl

/-- Every feasible point of `compLiteralFeasible prob` belongs to `compFeasible prob`. -/
theorem compLiteralFeasible_subset_compFeasible {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compLiteralFeasible prob ⊆ compFeasible prob :=
  fun _ ⟨⟨h1, h2, h3, h4⟩, hPsd, hNN⟩ ↦ ⟨⟨h1, h2, fun k ↦ h3 k k, h4⟩, hPsd, hNN⟩

/-- The matched-pair relaxation `(COMP)` is a lower bound on `compLiteralOptVal`. -/
theorem compOptVal_le_compLiteralOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    compOptVal prob ≤ compLiteralOptVal prob :=
  sInf_le_sInf (Set.image_mono (compLiteralFeasible_subset_compFeasible prob))

/-- The `(DNN)` optimal value is bounded above by `compLiteralOptVal`. -/
theorem dnnOptVal_le_compLiteralOptVal {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    dnnOptVal (smbqpToMBQP prob) ≤ compLiteralOptVal prob :=
  (compOptVal_eq_dnnOptVal prob).symm.trans_le (compOptVal_le_compLiteralOptVal prob)

/-- Main tightness hierarchy for `(SMBQP-E)` in `EReal`:
$v^{\mathrm{SHOR}} \le v^{\mathrm{SDP{-}RLT}} = v^{\mathrm{DNN}} = v^{\mathrm{COMP}}
\le v^{P_1} = v^{P_2} = v^{P_3}$. -/
theorem thm_tightness_SMBQP {m n : ℕ} (prob : EqualityMBQPProblem m n) :
    shorOptVal (smbqpToMBQP prob) ≤ sdpRltOptVal (smbqpToMBQP prob) ∧
    sdpRltOptVal (smbqpToMBQP prob) = dnnOptVal (smbqpToMBQP prob) ∧
    dnnOptVal (smbqpToMBQP prob) = compOptVal prob ∧
    compOptVal prob ≤ smbqpOptVal prob ∧
    smbqpOptVal prob = smbqpSlackOptVal prob ∧
    smbqpSlackOptVal prob = compPrimalOptVal prob := by
  obtain ⟨hShorDnn, hDnnSdp, hSdpMbqp, hMbqpSlack⟩ := thm_1 (smbqpToMBQP prob)
  refine ⟨hShorDnn.trans_eq hDnnSdp, hDnnSdp.symm, (compOptVal_eq_dnnOptVal prob).symm, ?_, ?_,
    (compPrimalOptVal_eq_smbqpSlackOptVal prob).symm⟩
  · rw [compOptVal_eq_dnnOptVal, hDnnSdp, smbqpOptVal_eq_mbqpOptVal]; exact hSdpMbqp
  · rw [smbqpOptVal_eq_mbqpOptVal, smbqpSlackOptVal_eq_mbqpSlackOptVal]; exact hMbqpSlack

/-- Real-valued tightness hierarchy for `(SMBQP-E)` under primal feasibility and Shor
boundedness below. -/
theorem thm_tightness_SMBQP_real {m n : ℕ} (prob : EqualityMBQPProblem m n)
    (hFeas : (smbqpFeasible prob).Nonempty)
    (hBdd : BddBelow ((fun Y ↦ inner ℝ (mbqpCostMatrix (smbqpToMBQP prob)) Y) ''
      shorFeasible (smbqpToMBQP prob))) :
    shorRealOptVal (smbqpToMBQP prob) ≤ sdpRltRealOptVal (smbqpToMBQP prob) ∧
    sdpRltRealOptVal (smbqpToMBQP prob) = dnnRealOptVal (smbqpToMBQP prob) ∧
    dnnRealOptVal (smbqpToMBQP prob) = compRealOptVal prob ∧
    compRealOptVal prob ≤ smbqpRealOptVal prob ∧
    smbqpRealOptVal prob = smbqpSlackRealOptVal prob ∧
    smbqpSlackRealOptVal prob = compPrimalRealOptVal prob := by
  obtain ⟨hShorDnn, hDnnSdp, hSdpMbqp, hMbqpSlack⟩ :=
    thm_1_real (smbqpToMBQP prob) (smbqpFeasible_eq_mbqpFeasible prob ▸ hFeas) hBdd
  refine ⟨hShorDnn.trans_eq hDnnSdp, hDnnSdp.symm, (compRealOptVal_eq_dnnRealOptVal prob).symm,
    ?_, ?_, (compPrimalRealOptVal_eq_smbqpSlackRealOptVal prob).symm⟩
  · rw [compRealOptVal_eq_dnnRealOptVal, hDnnSdp, smbqpRealOptVal_eq_mbqpRealOptVal]
    exact hSdpMbqp
  · rw [smbqpRealOptVal_eq_mbqpRealOptVal, smbqpSlackRealOptVal_eq_mbqpSlackRealOptVal]
    exact hMbqpSlack

/-- Concrete non-degenerate `EqualityMBQPProblem` witness with `m = 1`, `n = 3`, two binary
variables `B = {0, 1}`, and one continuous variable. -/
noncomputable def sampleEqualityMBQPProblem : EqualityMBQPProblem 1 3 :=
  { Q := Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 +
      Matrix.SymmFrobenius.symmSingle 2 2
    c := ![1, -2, 3], A := Matrix.of fun _ j ↦ ![1, 1, 1] j
    b := fun _ ↦ 2, B := insert 0 {1} }

/-- `sampleEqualityMBQPProblem` satisfies `EqualityMBQPProblem.HasStandardAssumptions`. -/
theorem sampleEqualityMBQPProblem_hasStandardAssumptions :
    sampleEqualityMBQPProblem.HasStandardAssumptions := by
  rw [EqualityMBQPProblem.hasStandardAssumptions_iff]
  refine ⟨le_antisymm (by simpa using sampleEqualityMBQPProblem.A.rank_le_card_height) ?_,
    fun i ↦ by fin_cases i; norm_num [sampleEqualityMBQPProblem]⟩
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 1), ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, by
    simp only [Fin.isValue, Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply,
      Function.Embedding.refl_apply, ne_eq]; exact one_ne_zero⟩

/-- All primal and complementarity relaxation feasible sets of `sampleEqualityMBQPProblem` are
nonempty. -/
theorem sampleEqualityMBQPProblem_feasible_nonempty :
    (equalityMbqpFeasible sampleEqualityMBQPProblem).Nonempty ∧
    (smbqpFeasible sampleEqualityMBQPProblem).Nonempty ∧
    (compPrimalFeasible sampleEqualityMBQPProblem).Nonempty ∧
    (compFeasible sampleEqualityMBQPProblem).Nonempty := by
  have hx : ![1, 0, 1] ∈ smbqpFeasible sampleEqualityMBQPProblem := by
    rw [mem_smbqpFeasible_iff]
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ by fin_cases i <;> norm_num⟩
    · ext i; fin_cases i
      simp [sampleEqualityMBQPProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · simp only [sampleEqualityMBQPProblem, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num
    · simp only [sampleEqualityMBQPProblem, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp
  have hY := outerSelf_mem_sdpRltFeasible (smbqpToMBQP sampleEqualityMBQPProblem)
    (smbqpFeasible_eq_mbqpFeasible sampleEqualityMBQPProblem ▸ hx)
  refine ⟨⟨_, smbqpFeasible_eq_equalityMbqpFeasible sampleEqualityMBQPProblem ▸ hx⟩, ⟨_, hx⟩,
    ?_, ⟨_, (compFeasible_eq_dnnFeasible sampleEqualityMBQPProblem).symm ▸
      (lemma_F1_F2 (smbqpToMBQP sampleEqualityMBQPProblem)).1 hY⟩⟩
  let s : Fin sampleEqualityMBQPProblem.B.card → ℝ :=
    fun k ↦ 1 - ![1, 0, 1] (sampleEqualityMBQPProblem.B.orderEmbOfFin rfl k)
  refine ⟨(![1, 0, 1], s), (compPrimalFeasible_eq_smbqpSlackFeasible _).symm ▸ ?_⟩
  rw [mem_smbqpSlackFeasible_iff]
  exact ⟨hx.1, fun k ↦ by simp [s], hx.2.2.1, hx.2.2.2, fun k ↦ sub_nonneg.mpr
    (hx.2.1 _ (Finset.orderEmbOfFin_mem _ rfl k))⟩

end ExampleSMBQP

/-! ### $\ell_0$-norm constraint and Big-M / complementarity sets -/

section ExampleL0

/-- The $\ell_0$ pseudo-norm $\|x\|_0$, counting the number of nonzero entries of `x`. -/
noncomputable def l0Norm {n : ℕ} (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- The $\ell_0$ pseudo-norm of the zero vector is `0`. -/
@[simp] lemma l0Norm_zero {n : ℕ} : l0Norm (0 : Fin n → ℝ) = 0 := by
  classical
  change (Finset.univ.filter fun i : Fin n ↦ (0 : ℝ) ≠ 0).card = 0
  simp

/-- The $\ell_0$ pseudo-norm is nonnegative. -/
lemma l0Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l0Norm x := Nat.zero_le _

/-- `l0Norm x = 0` if and only if `x = 0`. -/
@[simp] lemma l0Norm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : l0Norm x = 0 ↔ x = 0 := by
  classical
  change (Finset.univ.filter fun i ↦ x i ≠ 0).card = 0 ↔ x = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [funext_iff]

/-- The $\ell_0$ pseudo-norm of a vector in `Fin n → ℝ` is at most `n`. -/
lemma l0Norm_le_card {n : ℕ} (x : Fin n → ℝ) : l0Norm x ≤ n := by
  classical
  change (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ n
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0)

/-- Projection $\Pi_x(S)$ of a product set `S : Set (α × β)` onto its first coordinate. -/
def projX {α β : Type*} (S : Set (α × β)) : Set α := {x | ∃ u, (x, u) ∈ S}

/-- Membership characterization for `projX`. -/
@[simp, grind =] lemma mem_projX_iff {α β : Type*} (S : Set (α × β)) (x : α) :
    x ∈ projX S ↔ ∃ u, (x, u) ∈ S := .rfl

/-- `projX S` equals the image of `S` under `Prod.fst`. -/
lemma projX_eq_image_fst {α β : Type*} (S : Set (α × β)) : projX S = Prod.fst '' S := by
  ext x; simp [Set.mem_image]

/-- Bounded $\ell_0$-norm set $S_1(d) = \{x \in \mathbb{R}_+^n : x \le d,\ \|x\|_0 \le \rho\}$. -/
def l0ScaledNormSet₁ {n : ℕ} (d : Fin n → ℝ) (ρ : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ d i) ∧ l0Norm x ≤ ρ}

/-- Membership characterization for `l0ScaledNormSet₁`. -/
@[simp, grind =] lemma mem_l0ScaledNormSet₁_iff {n : ℕ} (d : Fin n → ℝ) (ρ : ℕ)
    (x : Fin n → ℝ) :
    x ∈ l0ScaledNormSet₁ d ρ ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ d i) ∧ l0Norm x ≤ ρ := .rfl

/-- Scaled Big-M lifted set $S_2(d)$ with binary indicator $u \in \{0, 1\}^n$,
$x_i \le d_i u_i$, and $e^\top u = \rho$. -/
def l0ScaledBigMSet₂ {n : ℕ} (d : Fin n → ℝ) (ρ : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {xu | (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
    (∀ i, xu.1 i ≤ d i * xu.2 i) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
    ∀ i, xu.2 i = 0 ∨ xu.2 i = 1}

/-- Membership characterization for `l0ScaledBigMSet₂`. -/
@[simp, grind =] lemma mem_l0ScaledBigMSet₂_iff {n : ℕ} (d : Fin n → ℝ) (ρ : ℕ)
    (xu : (Fin n → ℝ) × (Fin n → ℝ)) :
    xu ∈ l0ScaledBigMSet₂ d ρ ↔ (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
      (∀ i, xu.1 i ≤ d i * xu.2 i) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
      ∀ i, xu.2 i = 0 ∨ xu.2 i = 1 := .rfl

/-- Scaled complementarity lifted set $S_3(d)$ replacing $x_i \le d_i u_i$ with $x \le d$ and
$x^\top (u - e) = 0$. -/
def l0ScaledCompSet₃ {n : ℕ} (d : Fin n → ℝ) (ρ : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {xu | (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
    (∀ i, xu.1 i ≤ d i) ∧ (xu.1 ⬝ᵥ (xu.2 - 1) = 0) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
    ∀ i, xu.2 i = 0 ∨ xu.2 i = 1}

/-- Membership characterization for `l0ScaledCompSet₃`. -/
@[simp, grind =] lemma mem_l0ScaledCompSet₃_iff {n : ℕ} (d : Fin n → ℝ) (ρ : ℕ)
    (xu : (Fin n → ℝ) × (Fin n → ℝ)) :
    xu ∈ l0ScaledCompSet₃ d ρ ↔ (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
      (∀ i, xu.1 i ≤ d i) ∧ (xu.1 ⬝ᵥ (xu.2 - 1) = 0) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
      ∀ i, xu.2 i = 0 ∨ xu.2 i = 1 := .rfl

/-- For nonnegative upper bounds `d`, the lifted Big-M set `l0ScaledBigMSet₂ d ρ` and
complementarity set `l0ScaledCompSet₃ d ρ` coincide identically. -/
theorem l0ScaledBigMSet₂_eq_l0ScaledCompSet₃ {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ρ : ℕ) : l0ScaledBigMSet₂ d ρ = l0ScaledCompSet₃ d ρ := by
  ext ⟨x, u⟩; rw [mem_l0ScaledBigMSet₂_iff, mem_l0ScaledCompSet₃_iff]; dsimp only
  refine ⟨fun ⟨hx0, hu0, hu1, hxu, hsum, huB⟩ ↦ ⟨hx0, hu0, hu1,
    fun i ↦ (hxu i).trans (mul_le_of_le_one_right (hd i) (hu1 i)), ?_, hsum, huB⟩,
    fun ⟨hx0, hu0, hu1, hxd, hcomp, hsum, huB⟩ ↦ ⟨hx0, hu0, hu1, fun i ↦ ?_, hsum, huB⟩⟩
  · simp only [dotProduct, Pi.sub_apply, Pi.one_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases huB i with h0 | h1
    · simp [le_antisymm (by simpa [h0] using hxu i) (hx0 i)]
    · simp [h1]
  · have hsum0 : ∑ i : Fin n, x i * (1 - u i) = 0 := by
      have : (∑ i : Fin n, x i * (1 - u i)) = -(x ⬝ᵥ (u - 1)) := by
        simp only [dotProduct, Pi.sub_apply, Pi.one_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, hcomp, neg_zero]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hx0 i) (sub_nonneg.mpr (hu1 i))).mp hsum0 i (Finset.mem_univ i)
    rcases huB i with h0 | h1
    · simp [show x i = 0 by simpa [h0] using hi0, h0]
    · simp [h1, hxd i]

/-- Exact equivalence $S_1(d) = \Pi_x(S_2(d)) = \Pi_x(S_3(d))$ for positive bounds
`∀ i, 0 < d i` and all `ρ ≤ n` (including `ρ = 0`). -/
theorem example_L0_scaled_eq {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (ρ : ℕ) (hρ : ρ ≤ n) :
    l0ScaledNormSet₁ d ρ = projX (l0ScaledBigMSet₂ d ρ) ∧
    projX (l0ScaledBigMSet₂ d ρ) = projX (l0ScaledCompSet₃ d ρ) := by
  classical
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ (hd i).le
  refine ⟨?_, congrArg projX (l0ScaledBigMSet₂_eq_l0ScaledCompSet₃ d hd0 ρ)⟩
  ext x; rw [mem_l0ScaledNormSet₁_iff, mem_projX_iff]
  have hl0_eq : l0Norm x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨hx0, hxd, hl0⟩
    set S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hS_card : S.card ≤ ρ := hl0_eq ▸ hl0
    obtain ⟨V, hVS, hVcard⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega : ρ - S.card ≤ (Finset.univ \ S).card)
    let U : Finset (Fin n) := S ∪ V
    have hUcard : U.card = ρ := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hiS hiV ↦
        (Finset.mem_sdiff.mp (hVS hiV)).2 hiS), hVcard, Nat.add_sub_cancel' hS_card]
    let u : Fin n → ℝ := fun i ↦ if i ∈ U then 1 else 0
    refine ⟨u, hx0, fun i ↦ by by_cases hiU : i ∈ U <;> simp [u, hiU],
      fun i ↦ by by_cases hiU : i ∈ U <;> simp [u, hiU], fun i ↦ ?_,
      by simp [u, Finset.sum_ite_mem, hUcard],
      fun i ↦ by by_cases hiU : i ∈ U <;> simp [u, hiU]⟩
    by_cases hiU : i ∈ U
    · simpa [u, hiU] using hxd i
    · have hxi : x i = 0 := by simpa [S] using fun hiS ↦ hiU (Finset.mem_union_left V hiS)
      simp [u, hiU, hxi]
  · rintro ⟨u, hx0, _, hu1, hxu, hsum, huB⟩; dsimp only at hx0 hu1 hxu hsum huB
    refine ⟨hx0, fun i ↦ (hxu i).trans (mul_le_of_le_one_right (hd0 i) (hu1 i)), ?_⟩
    set S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    set U : Finset (Fin n) := Finset.univ.filter fun i ↦ u i = 1
    have hSU : S ⊆ U := by
      intro i hi; simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases huB i with h0 | h1
      · exact False.elim (hi (le_antisymm (by simpa [h0] using hxu i) (hx0 i)))
      · exact h1
    have hUcard : (U.card : ℝ) = (ρ : ℝ) := by
      have hu_ite : ∀ i : Fin n, u i = if i ∈ U then 1 else 0 := by
        intro i; by_cases hiU : i ∈ U
        · simp [hiU, (Finset.mem_filter.mp hiU).2]
        · simp [hiU, (huB i).resolve_right fun h1 ↦
            hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)]
      rw [← hsum]; simp [hu_ite, Finset.sum_ite_mem]
    rw [hl0_eq]; exact (Finset.card_le_card hSU).trans_eq (Nat.cast_injective hUcard)

/-- Unit-bounded $\ell_0$-norm set $S_1 = \{x \in [0, 1]^n : \|x\|_0 \le \rho\}$. -/
def l0NormSet₁ (n ρ : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ l0Norm x ≤ ρ}

/-- Membership characterization for `l0NormSet₁`. -/
@[simp, grind =] lemma mem_l0NormSet₁_iff (n ρ : ℕ) (x : Fin n → ℝ) :
    x ∈ l0NormSet₁ n ρ ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ l0Norm x ≤ ρ := .rfl

/-- Unit-bounded Big-M lifted set $S_2$ with binary indicator $u \in \{0, 1\}^n$, $x \le u$,
and $e^\top u = \rho$. -/
def l0BigMSet₂ (n ρ : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {xu | (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
    (∀ i, xu.1 i ≤ xu.2 i) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧ ∀ i, xu.2 i = 0 ∨ xu.2 i = 1}

/-- Membership characterization for `l0BigMSet₂`. -/
@[simp, grind =] lemma mem_l0BigMSet₂_iff (n ρ : ℕ) (xu : (Fin n → ℝ) × (Fin n → ℝ)) :
    xu ∈ l0BigMSet₂ n ρ ↔ (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
      (∀ i, xu.1 i ≤ xu.2 i) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧ ∀ i, xu.2 i = 0 ∨ xu.2 i = 1 := .rfl

/-- Unit-bounded complementarity lifted set $S_3$ replacing $x \le u$ with $x \le e$ and
$x^\top (u - e) = 0$. -/
def l0CompSet₃ (n ρ : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {xu | (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
    (∀ i, xu.1 i ≤ 1) ∧ (xu.1 ⬝ᵥ (xu.2 - 1) = 0) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
    ∀ i, xu.2 i = 0 ∨ xu.2 i = 1}

/-- Membership characterization for `l0CompSet₃`. -/
@[simp, grind =] lemma mem_l0CompSet₃_iff (n ρ : ℕ) (xu : (Fin n → ℝ) × (Fin n → ℝ)) :
    xu ∈ l0CompSet₃ n ρ ↔ (∀ i, 0 ≤ xu.1 i) ∧ (∀ i, 0 ≤ xu.2 i) ∧ (∀ i, xu.2 i ≤ 1) ∧
      (∀ i, xu.1 i ≤ 1) ∧ (xu.1 ⬝ᵥ (xu.2 - 1) = 0) ∧ (∑ i, xu.2 i = (ρ : ℝ)) ∧
      ∀ i, xu.2 i = 0 ∨ xu.2 i = 1 := .rfl

/-- Exact equivalence $S_1 = \Pi_x(S_2) = \Pi_x(S_3)$ for all `ρ ≤ n` (including `ρ = 0`). -/
theorem example_L0_eq (n ρ : ℕ) (hρ : ρ ≤ n) :
    l0NormSet₁ n ρ = projX (l0BigMSet₂ n ρ) ∧
    projX (l0BigMSet₂ n ρ) = projX (l0CompSet₃ n ρ) := by
  have h2 : l0BigMSet₂ n ρ = l0ScaledBigMSet₂ (fun _ : Fin n ↦ (1 : ℝ)) ρ := by
    ext ⟨x, u⟩; simp
  rw [show l0NormSet₁ n ρ = l0ScaledNormSet₁ (fun _ : Fin n ↦ (1 : ℝ)) ρ from rfl, h2,
    show l0CompSet₃ n ρ = l0ScaledCompSet₃ (fun _ : Fin n ↦ (1 : ℝ)) ρ from rfl]
  exact example_L0_scaled_eq (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ρ hρ

end ExampleL0

end

end Papers.arxiv_2507_13776
