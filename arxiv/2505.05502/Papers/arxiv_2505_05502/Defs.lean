module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Bounds.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Affine Constraint Feasibility and Selection (`arXiv:2505.05502`)

Foundational definitions for the affine input-constraint feasibility and configuration-selection
framework of Panagiotis Rousseas, Haejoon Lee, Dimos V. Dimarogonas, and Dimitra Panagou,
*Feasibility Analysis and Constraint Selection in Optimization-Based Controllers*,
`arXiv:2505.05502` (`main.tex`, Sections 2–4).

## Main declarations

- `Papers.«arxiv-2505.05502».admissibleSet`: the full affine admissible input set
  $\mathcal{U} = \{u \in \mathbb{R}^m \mid A^\top u \le B\}$.
- `Papers.«arxiv-2505.05502».IsConfig`, `Papers.«arxiv-2505.05502».enforcedIndices`,
  `Papers.«arxiv-2505.05502».configAdmissibleSet`,
  `Papers.«arxiv-2505.05502».IsFeasibleConfig`: binary configuration vectors
  $P \in \{0, 1\}^c$, enforced constraint index sets $\mathcal{C}_P$, configuration-masked
  admissible input sets $\mathcal{U}'(P)$, and feasible configurations $\mathcal{P}_f$.
- `Papers.«arxiv-2505.05502».hardConfig`,
  `Papers.«arxiv-2505.05502».HardConstraintsCompatible`: hard/soft constraint partition and
  compatibility of the hard constraints (`\label{assum:hard_const_compatible}`).
- `Papers.«arxiv-2505.05502».IsNullspaceBasis`, `Papers.«arxiv-2505.05502».reducedB`: nullspace
  basis matrix $N_A \in \mathbb{R}^{c \times k}$ of $A$ and projected right-hand side
  $B_A = N_A^\top B \in \mathbb{R}^k$.
- `Papers.«arxiv-2505.05502».lp1Set`, `Papers.«arxiv-2505.05502».lp1Obj`,
  `Papers.«arxiv-2505.05502».IsBoundedLP1`, `Papers.«arxiv-2505.05502».lp2Set`,
  `Papers.«arxiv-2505.05502».lp2Obj`, `Papers.«arxiv-2505.05502».IsBoundedLP2`,
  `Papers.«arxiv-2505.05502».lpNullSet`, `Papers.«arxiv-2505.05502».lpNullObj`,
  `Papers.«arxiv-2505.05502».IsBoundedLPNull`, `Papers.«arxiv-2505.05502».lp3Set`,
  `Papers.«arxiv-2505.05502».lp3Obj`, `Papers.«arxiv-2505.05502».lp3Feasible`,
  `Papers.«arxiv-2505.05502».lpStarSet`, `Papers.«arxiv-2505.05502».lpStarObj`,
  `Papers.«arxiv-2505.05502».lpStarFeasible`: the primal, nullspace, polar-cone, and
  configuration-masked linear programs of Sections 3–4.

## Source correspondence

- `\label{eq:affine_cnstr}`, `\label{assum:hard_const_compatible}`:
  `admissibleSet`, `hardConfig`, `HardConstraintsCompatible`.
- `\label{eq:input_set:config}`, `\label{eq:feas_conf_set_def}`:
  `IsConfig`, `enforcedIndices`, `configAdmissibleSet`, `IsFeasibleConfig`.
- `\label{eq:feas_lp:1}`, `\label{eq:feas_lp:2}`:
  `lp1Set`, `lp1Obj`, `IsBoundedLP1`, `lp2Set`, `lp2Obj`, `IsBoundedLP2`.
- `\label{eq:feas_lp:star}`, `\label{eq:polar_cone_B}`, `\label{eq:polar_cone_B:star}`:
  `IsNullspaceBasis`, `reducedB`, `lpNullSet`, `lpNullObj`, `IsBoundedLPNull`,
  `lp3Set`, `lp3Obj`, `lp3Feasible`, `lpStarSet`, `lpStarObj`, `lpStarFeasible`.

## Formalization notes

- In Eq. (9) (`\label{eq:feas_lp:2}`), the paper writes $\mathrm{null}(\mathrm{diag}(P) A)$, which
  is dimensionally ill-typed for $A \in \mathbb{R}^{m \times c}$ and $\mathrm{diag}(P) \in
  \mathbb{R}^{c \times c}$ when $m \ne c$; `lp2Set` uses the transpose-consistent product
  $A\,\mathrm{diag}(P) \in \mathbb{R}^{m \times c}$ of $\mathrm{diag}(P) A^\top$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2505_05502

/-! ### Admissible input sets and binary constraint configurations -/

section Configs

variable {m c : ℕ}

/-- The full affine admissible input set $\mathcal{U} = \{u \in \mathbb{R}^m \mid A^\top u \le B\}$
when all $c$ constraints are enforced. -/
def admissibleSet (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) : Set (Fin m → ℝ) :=
  {u | Aᵀ *ᵥ u ≤ B}

/-- Definitional unfolding of `admissibleSet`. -/
lemma admissibleSet_def (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) :
    admissibleSet A B = {u | Aᵀ *ᵥ u ≤ B} :=
  rfl

/-- Membership in `admissibleSet A B`. -/
@[simp, grind =]
lemma mem_admissibleSet_iff {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} {u : Fin m → ℝ} :
    u ∈ admissibleSet A B ↔ Aᵀ *ᵥ u ≤ B :=
  Iff.rfl

/-- A vector $P \in \mathbb{R}^c$ is a valid binary configuration ($P \in \{0, 1\}^c$) if every
entry equals either $0$ (disregarded) or $1$ (enforced). -/
def IsConfig (P : Fin c → ℝ) : Prop :=
  ∀ i, P i = 0 ∨ P i = 1

/-- Definitional unfolding of `IsConfig`. -/
lemma isConfig_def (P : Fin c → ℝ) :
    IsConfig P = (∀ i, P i = 0 ∨ P i = 1) :=
  rfl

/-- Characterization of `IsConfig`. -/
@[simp, grind =]
lemma isConfig_iff {P : Fin c → ℝ} :
    IsConfig P ↔ ∀ i, P i = 0 ∨ P i = 1 :=
  Iff.rfl

/-- Every binary configuration takes values in $[0, 1]$. -/
lemma IsConfig.nonneg {P : Fin c → ℝ} (hP : IsConfig P) (i : Fin c) : 0 ≤ P i := by
  rcases hP i with h0 | h1 <;> linarith

/-- Every binary configuration entry is bounded above by $1$. -/
lemma IsConfig.le_one {P : Fin c → ℝ} (hP : IsConfig P) (i : Fin c) : P i ≤ 1 := by
  rcases hP i with h0 | h1 <;> linarith

/-- The all-ones vector is a valid configuration enforcing every constraint. -/
lemma isConfig_ones : IsConfig (fun _ : Fin c ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inr rfl

/-- The all-zeros vector is a valid configuration disregarding every constraint. -/
lemma isConfig_zeros : IsConfig (fun _ : Fin c ↦ (0 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- The index set $\mathcal{C}_P = \{i \in \mathcal{C} \mid P_i = 1\}$ of constraints enforced by
configuration $P$. -/
def enforcedIndices (P : Fin c → ℝ) : Set (Fin c) :=
  {i | P i = 1}

/-- Definitional unfolding of `enforcedIndices`. -/
lemma enforcedIndices_def (P : Fin c → ℝ) :
    enforcedIndices P = {i | P i = 1} :=
  rfl

/-- Membership in `enforcedIndices P`. -/
@[simp, grind =]
lemma mem_enforcedIndices_iff {P : Fin c → ℝ} {i : Fin c} :
    i ∈ enforcedIndices P ↔ P i = 1 :=
  Iff.rfl

/-- The configuration-masked admissible input set
$\mathcal{U}'(P) = \{u \in \mathbb{R}^m \mid \mathrm{diag}(P) A^\top u \le \mathrm{diag}(P) B\}$. -/
def configAdmissibleSet (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) : Set (Fin m → ℝ) :=
  {u | Matrix.diagonal P *ᵥ (Aᵀ *ᵥ u) ≤ Matrix.diagonal P *ᵥ B}

/-- Definitional unfolding of `configAdmissibleSet`. -/
lemma configAdmissibleSet_def (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    configAdmissibleSet A B P =
      {u | Matrix.diagonal P *ᵥ (Aᵀ *ᵥ u) ≤ Matrix.diagonal P *ᵥ B} :=
  rfl

/-- Membership in `configAdmissibleSet A B P`. -/
@[simp, grind =]
lemma mem_configAdmissibleSet_iff {A : Matrix (Fin m) (Fin c) ℝ} {B P : Fin c → ℝ}
    {u : Fin m → ℝ} :
    u ∈ configAdmissibleSet A B P ↔
      Matrix.diagonal P *ᵥ (Aᵀ *ᵥ u) ≤ Matrix.diagonal P *ᵥ B :=
  Iff.rfl

/-- For a binary configuration $P \in \{0, 1\}^c$, $u \in \mathcal{U}'(P)$ holds if and only if
$(A^\top u)_i \le B_i$ for every enforced index $i$ with $P_i = 1$. -/
theorem mem_configAdmissibleSet_iff_of_isConfig {A : Matrix (Fin m) (Fin c) ℝ} {B P : Fin c → ℝ}
    (hP : IsConfig P) {u : Fin m → ℝ} :
    u ∈ configAdmissibleSet A B P ↔ ∀ i, P i = 1 → (Aᵀ *ᵥ u) i ≤ B i := by
  simp only [mem_configAdmissibleSet_iff, Pi.le_def, Matrix.mulVec_diagonal]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    rcases hP i with h0 | h1
    · simp [h0]
    · simpa [h1] using h i h1

/-- Enforcing all constraints ($P = \mathbf{1}_c$) recovers the full admissible set
$\mathcal{U}$. -/
@[simp]
theorem configAdmissibleSet_ones (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) :
    configAdmissibleSet A B (fun _ ↦ 1) = admissibleSet A B := by
  ext u
  rw [mem_configAdmissibleSet_iff_of_isConfig isConfig_ones]
  simp [Pi.le_def]

/-- Enforcing a superset of constraints shrinks `configAdmissibleSet`. -/
theorem configAdmissibleSet_anti {A : Matrix (Fin m) (Fin c) ℝ} {B P Q : Fin c → ℝ}
    (hP : IsConfig P) (hQ : IsConfig Q) (hPQ : P ≤ Q) :
    configAdmissibleSet A B Q ⊆ configAdmissibleSet A B P := by
  intro u hu
  rw [mem_configAdmissibleSet_iff_of_isConfig hP]
  rw [mem_configAdmissibleSet_iff_of_isConfig hQ] at hu
  intro i hPi
  apply hu i
  have hle : (1 : ℝ) ≤ Q i := hPi ▸ hPQ i
  exact le_antisymm (hQ.le_one i) hle

/-- A configuration $P \in \{0, 1\}^c$ is feasible ($P \in \mathcal{P}_f$) if
$\mathcal{U}'(P) \ne \emptyset$. -/
def IsFeasibleConfig (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) : Prop :=
  IsConfig P ∧ (configAdmissibleSet A B P).Nonempty

/-- Definitional unfolding of `IsFeasibleConfig`. -/
lemma isFeasibleConfig_def (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    IsFeasibleConfig A B P = (IsConfig P ∧ (configAdmissibleSet A B P).Nonempty) :=
  rfl

/-- Characterization of `IsFeasibleConfig`. -/
@[simp, grind =]
lemma isFeasibleConfig_iff {A : Matrix (Fin m) (Fin c) ℝ} {B P : Fin c → ℝ} :
    IsFeasibleConfig A B P ↔ IsConfig P ∧ (configAdmissibleSet A B P).Nonempty :=
  Iff.rfl

/-- Monotonicity of configuration feasibility: relaxing enforced constraints preserves
feasibility. -/
theorem IsFeasibleConfig.of_le {A : Matrix (Fin m) (Fin c) ℝ} {B P Q : Fin c → ℝ}
    (hQ : IsFeasibleConfig A B Q) (hP : IsConfig P) (hPQ : P ≤ Q) :
    IsFeasibleConfig A B P :=
  ⟨hP, hQ.2.mono (configAdmissibleSet_anti hP hQ.1 hPQ)⟩

/-- The baseline hard-constraint configuration $\overline{P} \in \{0, 1\}^c$ enforcing the first
$n_h$ constraints $\mathcal{C}_h = \{0, \dots, n_h - 1\}$ and disregarding the remaining soft
constraints. -/
def hardConfig (c n_h : ℕ) : Fin c → ℝ :=
  fun i ↦ if (i : ℕ) < n_h then 1 else 0

/-- Definitional unfolding of `hardConfig`. -/
lemma hardConfig_def (c n_h : ℕ) :
    hardConfig c n_h = fun i : Fin c ↦ if (i : ℕ) < n_h then 1 else 0 :=
  rfl

/-- Evaluation of `hardConfig` at a hard constraint index. -/
@[simp]
lemma hardConfig_apply_of_lt {c n_h : ℕ} {i : Fin c} (hi : (i : ℕ) < n_h) :
    hardConfig c n_h i = 1 := by
  simp [hardConfig, hi]

/-- Evaluation of `hardConfig` at a soft constraint index. -/
@[simp]
lemma hardConfig_apply_of_ge {c n_h : ℕ} {i : Fin c} (hi : n_h ≤ (i : ℕ)) :
    hardConfig c n_h i = 0 := by
  simp [hardConfig, not_lt.mpr hi]

/-- `hardConfig c n_h` is a valid binary configuration. -/
lemma isConfig_hardConfig (c n_h : ℕ) : IsConfig (hardConfig c n_h) := by
  intro i
  by_cases hi : (i : ℕ) < n_h
  · exact Or.inr (hardConfig_apply_of_lt hi)
  · exact Or.inl (hardConfig_apply_of_ge (not_lt.mp hi))

/-- Assumption 1 (`\label{assum:hard_const_compatible}`): the hard constraints indexed by
$i < n_h$ are mutually compatible, i.e., $\overline{P} \in \mathcal{P}_f$. -/
def HardConstraintsCompatible (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) (n_h : ℕ) : Prop :=
  IsFeasibleConfig A B (hardConfig c n_h)

/-- Definitional unfolding of `HardConstraintsCompatible`. -/
lemma hardConstraintsCompatible_def (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) (n_h : ℕ) :
    HardConstraintsCompatible A B n_h = IsFeasibleConfig A B (hardConfig c n_h) :=
  rfl

/-- Characterization of `HardConstraintsCompatible`. -/
@[simp, grind =]
lemma hardConstraintsCompatible_iff {A : Matrix (Fin m) (Fin c) ℝ} {B : Fin c → ℝ} {n_h : ℕ} :
    HardConstraintsCompatible A B n_h ↔ IsFeasibleConfig A B (hardConfig c n_h) :=
  Iff.rfl

end Configs

/-! ### Nullspace basis and linear programs of Sections 3–4 -/

section LinearPrograms

variable {m c k : ℕ}

/-- A matrix $N_A \in \mathbb{R}^{c \times k}$ is a **nullspace basis** of
$A \in \mathbb{R}^{m \times c}$ if its columns are linearly independent (`Function.Injective
N_A.mulVec`) and span $\ker(A)$ (`LinearMap.range N_A.mulVecLin = LinearMap.ker A.mulVecLin`). -/
def IsNullspaceBasis (A : Matrix (Fin m) (Fin c) ℝ) (N_A : Matrix (Fin c) (Fin k) ℝ) : Prop :=
  LinearMap.range N_A.mulVecLin = LinearMap.ker A.mulVecLin ∧ Function.Injective N_A.mulVec

/-- Definitional unfolding of `IsNullspaceBasis`. -/
lemma isNullspaceBasis_def (A : Matrix (Fin m) (Fin c) ℝ) (N_A : Matrix (Fin c) (Fin k) ℝ) :
    IsNullspaceBasis A N_A =
      (LinearMap.range N_A.mulVecLin = LinearMap.ker A.mulVecLin ∧ Function.Injective N_A.mulVec) :=
  rfl

/-- Characterization of `IsNullspaceBasis`. -/
@[simp, grind =]
lemma isNullspaceBasis_iff {A : Matrix (Fin m) (Fin c) ℝ} {N_A : Matrix (Fin c) (Fin k) ℝ} :
    IsNullspaceBasis A N_A ↔
      LinearMap.range N_A.mulVecLin = LinearMap.ker A.mulVecLin ∧ Function.Injective N_A.mulVec :=
  Iff.rfl

/-- Every vector in the image of a nullspace basis $N_A$ lies in $\ker(A)$. -/
theorem IsNullspaceBasis.mulVec_mulVec_eq_zero {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} (hN : IsNullspaceBasis A N_A) (mu : Fin k → ℝ) :
    A *ᵥ (N_A *ᵥ mu) = 0 := by
  have hmem : N_A *ᵥ mu ∈ LinearMap.ker A.mulVecLin := by
    rw [← hN.1]
    exact LinearMap.mem_range_self N_A.mulVecLin mu
  simpa using hmem

/-- Matrix product $A N_A = 0$ for any nullspace basis $N_A$ of $A$. -/
theorem IsNullspaceBasis.mul_eq_zero {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} (hN : IsNullspaceBasis A N_A) :
    A * N_A = 0 := by
  ext i j
  have h := congrFun (hN.mulVec_mulVec_eq_zero (Pi.single j 1)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Transposed matrix product $N_A^\top A^\top = 0$ for any nullspace basis $N_A$ of $A$. -/
theorem IsNullspaceBasis.transpose_mul_eq_zero {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} (hN : IsNullspaceBasis A N_A) :
    N_Aᵀ * Aᵀ = 0 := by
  rw [← Matrix.transpose_mul, hN.mul_eq_zero, Matrix.transpose_zero]

/-- Kernel membership characterization $A \lambda = 0 \iff \exists \mu \in \mathbb{R}^k,\,
N_A \mu = \lambda$. -/
theorem IsNullspaceBasis.mulVec_eq_zero_iff {A : Matrix (Fin m) (Fin c) ℝ}
    {N_A : Matrix (Fin c) (Fin k) ℝ} (hN : IsNullspaceBasis A N_A) {lam : Fin c → ℝ} :
    A *ᵥ lam = 0 ↔ ∃ mu : Fin k → ℝ, N_A *ᵥ mu = lam := by
  have hker : A *ᵥ lam = 0 ↔ lam ∈ LinearMap.ker A.mulVecLin := by simp
  rw [hker, ← hN.1]
  rfl

/-- Projected right-hand side vector $B_A = N_A^\top B \in \mathbb{R}^k$. -/
def reducedB (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) : Fin k → ℝ :=
  N_Aᵀ *ᵥ B

/-- Definitional unfolding of `reducedB`. -/
lemma reducedB_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) :
    reducedB N_A B = N_Aᵀ *ᵥ B :=
  rfl

/-- Feasible set $\Lambda = \{\lambda \in \mathbb{R}^c \mid A \lambda = 0,\; \lambda \ge 0\}$ of
the full-constraint feasibility LP (`\label{eq:feas_lp:1}`). -/
def lp1Set (A : Matrix (Fin m) (Fin c) ℝ) : Set (Fin c → ℝ) :=
  {lam | A *ᵥ lam = 0 ∧ ∀ i, 0 ≤ lam i}

/-- Definitional unfolding of `lp1Set`. -/
lemma lp1Set_def (A : Matrix (Fin m) (Fin c) ℝ) :
    lp1Set A = {lam | A *ᵥ lam = 0 ∧ ∀ i, 0 ≤ lam i} :=
  rfl

/-- Membership in `lp1Set A`. -/
@[simp, grind =]
lemma mem_lp1Set_iff {A : Matrix (Fin m) (Fin c) ℝ} {lam : Fin c → ℝ} :
    lam ∈ lp1Set A ↔ A *ᵥ lam = 0 ∧ ∀ i, 0 ≤ lam i :=
  Iff.rfl

/-- The zero vector always lies in `lp1Set A`. -/
lemma zero_mem_lp1Set (A : Matrix (Fin m) (Fin c) ℝ) : (0 : Fin c → ℝ) ∈ lp1Set A :=
  ⟨Matrix.mulVec_zero A, fun _ ↦ le_rfl⟩

/-- `lp1Set A` is closed under nonnegative scalar multiplication. -/
lemma smul_mem_lp1Set {A : Matrix (Fin m) (Fin c) ℝ} {lam : Fin c → ℝ} (hlam : lam ∈ lp1Set A)
    {s : ℝ} (hs : 0 ≤ s) : s • lam ∈ lp1Set A :=
  ⟨by rw [Matrix.mulVec_smul, hlam.1, smul_zero], fun i ↦ mul_nonneg hs (hlam.2 i)⟩

/-- Objective function $-B^\top \lambda$ of the feasibility LP (`\label{eq:feas_lp:1}`). -/
def lp1Obj (B lam : Fin c → ℝ) : ℝ :=
  -(B ⬝ᵥ lam)

/-- Definitional unfolding of `lp1Obj`. -/
lemma lp1Obj_def (B lam : Fin c → ℝ) :
    lp1Obj B lam = -(B ⬝ᵥ lam) :=
  rfl

/-- Boundedness from above of the feasibility LP (`\label{eq:feas_lp:1}`). -/
def IsBoundedLP1 (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) : Prop :=
  BddAbove (lp1Obj B '' lp1Set A)

/-- Definitional unfolding of `IsBoundedLP1`. -/
lemma isBoundedLP1_def (A : Matrix (Fin m) (Fin c) ℝ) (B : Fin c → ℝ) :
    IsBoundedLP1 A B = BddAbove (lp1Obj B '' lp1Set A) :=
  rfl

/-- Feasible set
$\{\lambda \in \mathbb{R}^c \mid (A\,\mathrm{diag}(P))\lambda = 0,\; \lambda \ge 0\}$
of the configuration-masked feasibility LP (`\label{eq:feas_lp:2}`). -/
def lp2Set (A : Matrix (Fin m) (Fin c) ℝ) (P : Fin c → ℝ) : Set (Fin c → ℝ) :=
  {lam | (A * Matrix.diagonal P) *ᵥ lam = 0 ∧ ∀ i, 0 ≤ lam i}

/-- Definitional unfolding of `lp2Set`. -/
lemma lp2Set_def (A : Matrix (Fin m) (Fin c) ℝ) (P : Fin c → ℝ) :
    lp2Set A P = {lam | (A * Matrix.diagonal P) *ᵥ lam = 0 ∧ ∀ i, 0 ≤ lam i} :=
  rfl

/-- Membership in `lp2Set A P`. -/
@[simp, grind =]
lemma mem_lp2Set_iff {A : Matrix (Fin m) (Fin c) ℝ} {P lam : Fin c → ℝ} :
    lam ∈ lp2Set A P ↔ (A * Matrix.diagonal P) *ᵥ lam = 0 ∧ ∀ i, 0 ≤ lam i :=
  Iff.rfl

/-- Objective function $-B^\top \mathrm{diag}(P) \lambda$ of LP (`\label{eq:feas_lp:2}`). -/
def lp2Obj (B P lam : Fin c → ℝ) : ℝ :=
  -(B ⬝ᵥ (Matrix.diagonal P *ᵥ lam))

/-- Definitional unfolding of `lp2Obj`. -/
lemma lp2Obj_def (B P lam : Fin c → ℝ) :
    lp2Obj B P lam = -(B ⬝ᵥ (Matrix.diagonal P *ᵥ lam)) :=
  rfl

/-- Boundedness from above of the configuration-masked LP (`\label{eq:feas_lp:2}`). -/
def IsBoundedLP2 (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) : Prop :=
  BddAbove (lp2Obj B P '' lp2Set A P)

/-- Definitional unfolding of `IsBoundedLP2`. -/
lemma isBoundedLP2_def (A : Matrix (Fin m) (Fin c) ℝ) (B P : Fin c → ℝ) :
    IsBoundedLP2 A B P = BddAbove (lp2Obj B P '' lp2Set A P) :=
  rfl

/-- Nullspace-parameterized feasible cone
$\mathcal{N} = \{\mu \in \mathbb{R}^k \mid N_A \mu \ge 0\}$ of LP (`\label{eq:feas_lp:star}`). -/
def lpNullSet (N_A : Matrix (Fin c) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  {mu | ∀ i, 0 ≤ (N_A *ᵥ mu) i}

/-- Definitional unfolding of `lpNullSet`. -/
lemma lpNullSet_def (N_A : Matrix (Fin c) (Fin k) ℝ) :
    lpNullSet N_A = {mu | ∀ i, 0 ≤ (N_A *ᵥ mu) i} :=
  rfl

/-- Membership in `lpNullSet N_A`. -/
@[simp, grind =]
lemma mem_lpNullSet_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {mu : Fin k → ℝ} :
    mu ∈ lpNullSet N_A ↔ ∀ i, 0 ≤ (N_A *ᵥ mu) i :=
  Iff.rfl

/-- Objective function $-B^\top N_A \mu$ of LP (`\label{eq:feas_lp:star}`). -/
def lpNullObj (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) (mu : Fin k → ℝ) : ℝ :=
  -(B ⬝ᵥ (N_A *ᵥ mu))

/-- Definitional unfolding of `lpNullObj`. -/
lemma lpNullObj_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) (mu : Fin k → ℝ) :
    lpNullObj N_A B mu = -(B ⬝ᵥ (N_A *ᵥ mu)) :=
  rfl

/-- Boundedness from above of the nullspace LP (`\label{eq:feas_lp:star}`). -/
def IsBoundedLPNull (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) : Prop :=
  BddAbove (lpNullObj N_A B '' lpNullSet N_A)

/-- Definitional unfolding of `IsBoundedLPNull`. -/
lemma isBoundedLPNull_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B : Fin c → ℝ) :
    IsBoundedLPNull N_A B = BddAbove (lpNullObj N_A B '' lpNullSet N_A) :=
  rfl

/-- Feasible set $\{\nu \in \mathbb{R}^c \mid N_A^\top \nu = B_A,\; \nu \ge 0\}$ of the polar-cone
criterion LP (`\label{eq:polar_cone_B}`). -/
def lp3Set (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) : Set (Fin c → ℝ) :=
  {nu | N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ nu i}

/-- Definitional unfolding of `lp3Set`. -/
lemma lp3Set_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    lp3Set N_A B_A = {nu | N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ nu i} :=
  rfl

/-- Membership in `lp3Set N_A B_A`. -/
@[simp, grind =]
lemma mem_lp3Set_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ} {nu : Fin c → ℝ} :
    nu ∈ lp3Set N_A B_A ↔ N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ nu i :=
  Iff.rfl

/-- Linear objective $\mathbf{1}_c^\top \nu = \sum_{i=1}^c \nu_i$ of LP
(`\label{eq:polar_cone_B}`). -/
def lp3Obj (nu : Fin c → ℝ) : ℝ :=
  ∑ i, nu i

/-- Definitional unfolding of `lp3Obj`. -/
lemma lp3Obj_def (nu : Fin c → ℝ) :
    lp3Obj nu = ∑ i, nu i :=
  rfl

/-- Feasibility of the polar-cone criterion LP (`\label{eq:polar_cone_B}`). -/
def lp3Feasible (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) : Prop :=
  (lp3Set N_A B_A).Nonempty

/-- Definitional unfolding of `lp3Feasible`. -/
lemma lp3Feasible_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) :
    lp3Feasible N_A B_A = (lp3Set N_A B_A).Nonempty :=
  rfl

/-- Characterization of `lp3Feasible`. -/
@[simp, grind =]
lemma lp3Feasible_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ} :
    lp3Feasible N_A B_A ↔ ∃ nu : Fin c → ℝ, N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ nu i :=
  Iff.rfl

/-- Feasible set $\{\nu \in \mathbb{R}^c \mid N_A^\top \nu = B_A,\; \mathrm{diag}(P)\nu \ge 0\}$
of the configuration-masked LP (`\label{eq:polar_cone_B:star}`). -/
def lpStarSet (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (P : Fin c → ℝ) :
    Set (Fin c → ℝ) :=
  {nu | N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ (Matrix.diagonal P *ᵥ nu) i}

/-- Definitional unfolding of `lpStarSet`. -/
lemma lpStarSet_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (P : Fin c → ℝ) :
    lpStarSet N_A B_A P = {nu | N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ (Matrix.diagonal P *ᵥ nu) i} :=
  rfl

/-- Membership in `lpStarSet N_A B_A P`. -/
@[simp, grind =]
lemma mem_lpStarSet_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ} {P nu : Fin c → ℝ} :
    nu ∈ lpStarSet N_A B_A P ↔ N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ (Matrix.diagonal P *ᵥ nu) i :=
  Iff.rfl

/-- For a binary configuration $P \in \{0, 1\}^c$, membership in `lpStarSet N_A B_A P` means
$N_A^\top \nu = B_A$ and $\nu_i \ge 0$ for every enforced index $i$ with $P_i = 1$. -/
theorem mem_lpStarSet_iff_of_isConfig {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ}
    {P nu : Fin c → ℝ} (hP : IsConfig P) :
    nu ∈ lpStarSet N_A B_A P ↔ N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, P i = 1 → 0 ≤ nu i := by
  simp only [mem_lpStarSet_iff, Matrix.mulVec_diagonal, and_congr_right_iff]
  intro _
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    rcases hP i with h0 | h1
    · simp [h0]
    · simpa [h1] using h i h1

/-- Objective function $(P - \frac{1}{2}\mathbf{1}_c)^\top \nu$ of LP
(`\label{eq:polar_cone_B:star}`). -/
noncomputable def lpStarObj (P nu : Fin c → ℝ) : ℝ :=
  (fun i ↦ P i - (1 / 2 : ℝ)) ⬝ᵥ nu

/-- Definitional unfolding of `lpStarObj`. -/
lemma lpStarObj_def (P nu : Fin c → ℝ) :
    lpStarObj P nu = (fun i ↦ P i - (1 / 2 : ℝ)) ⬝ᵥ nu :=
  rfl

/-- Feasibility of the configuration-masked LP (`\label{eq:polar_cone_B:star}`). -/
def lpStarFeasible (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (P : Fin c → ℝ) : Prop :=
  (lpStarSet N_A B_A P).Nonempty

/-- Definitional unfolding of `lpStarFeasible`. -/
lemma lpStarFeasible_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ) (P : Fin c → ℝ) :
    lpStarFeasible N_A B_A P = (lpStarSet N_A B_A P).Nonempty :=
  rfl

/-- Characterization of `lpStarFeasible`. -/
@[simp, grind =]
lemma lpStarFeasible_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ} {P : Fin c → ℝ} :
    lpStarFeasible N_A B_A P ↔
      ∃ nu : Fin c → ℝ, N_Aᵀ *ᵥ nu = B_A ∧ ∀ i, 0 ≤ (Matrix.diagonal P *ᵥ nu) i :=
  Iff.rfl

end LinearPrograms

end Papers.arxiv_2505_05502
