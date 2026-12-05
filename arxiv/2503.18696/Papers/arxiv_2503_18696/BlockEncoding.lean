module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Encoding Primitives and Appendix A Preliminaries (`arXiv:2503.18696`)

This module formalizes Definition 1 (`def: blockencode`, `main.tex:247-270`), the action formula
(`eqn: action`, `main.tex:258-260`), its three corollaries (`main.tex:264-269`), and Appendix A
block-encoding constructions (Lemmas 6–8, 10–11, 13–14) of Nhat A. Nghiem,
*Quantum Advantage in Testing (Local) Convexity and Monotonicity of Function* (`arXiv:2503.18696`),
proved unconditionally under standard Lean axioms. Lemma 9 (`lemma: As`) is formalized in
`Papers.«arxiv-2503.18696».SparseBlockEncoding`.

## Main definitions

* `Papers.«arxiv-2503.18696».blockTopLeft`: top-left ancilla-projected block
  `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of a bipartite matrix `U`.
* `Papers.«arxiv-2503.18696».matOpNorm`: Euclidean `L²` operator norm of a complex square matrix.
* `Papers.«arxiv-2503.18696».IsExactBlockEncoding`: exact unitary block encoding
  (`def: blockencode`).
* `Papers.«arxiv-2503.18696».IsBlockEncoding`: `(α, ε)`-approximate unitary block encoding.
* `Papers.«arxiv-2503.18696».ryGate`: single-qubit `R_Y(θ)` rotation matrix (`main.tex:316-319`).

## Main results

* `isExactBlockEncoding_action_orthogonal`: `U (|a₀⟩ ⊗ |φ⟩) = |a₀⟩ ⊗ A|φ⟩ + |Garbage⟩` with
  orthogonality (`eqn: action`, `main.tex:258-260`).
* `isExactBlockEncoding_self`, `isExactBlockEncoding_pad_ancilla`,
  `isExactBlockEncoding_pauliZ_kronecker_one`: the three corollaries of Definition 1
  (`main.tex:264-269`).
* `exists_blockEncoding_densityMatrix`: exact block encoding of `ρ = Tr_A |Φ⟩⟨Φ|`
  (`lemma: improveddme`, `main.tex:272-275`, GSLW19 Lemma 45).
* `exists_blockEncoding_mul`, `exists_blockEncoding_mul_approx`: block encoding of matrix products
  (`lemma: product`, `main.tex:287-290`, GSLW19 Lemma 53).
* `exists_blockEncoding_kronecker`, `exists_blockEncoding_piKronecker`: block encoding of binary
  and `m`-fold tensor products (`lemma: tensorproduct`, `main.tex:292-297`).
* `exists_blockEncoding_lcu_signs`, `exists_blockEncoding_lcu_weighted`: linear combinations of
  block-encoded matrices (`lemma: sumencoding`, `main.tex:305-308`, GSLW19 Lemma 52).
* `exists_blockEncoding_scale`: scaling a block encoding by `1 / p` for `p ≥ 1`
  (`lemma: scale`, `main.tex:310-321`).
* `exists_blockEncoding_projector`: exact block encoding of `|j⟩⟨j|`
  (`lemma: projector`, `main.tex:342-347`).
* `exists_blockEncoding_diagonal_of_statePrep` and
  `exists_blockEncoding_diagonal_of_statePrep_padded`: exact block encoding of `diag(ψ)` from an
  `n`-qubit state-preparation unitary (`lemma: diagonal`, `main.tex:348-351`, Rattew–Rebentrost
  Theorem 2), together with an explicit depth-1 CNOT layer in `Cslib.Quantum.Circuit`.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Finset Complex
open scoped Kronecker

/-! ### Top-left block extraction and operator norm -/

/-- The top-left system block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` extracted from a bipartite matrix
`U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ` at ancilla basis index `a₀`. -/
def blockTopLeft {ι_a ι_s : Type*} (a₀ : ι_a) (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) :
    Matrix ι_s ι_s ℂ :=
  Matrix.of fun i j ↦ U (a₀, i) (a₀, j)

@[simp]
theorem blockTopLeft_apply {ι_a ι_s : Type*} (a₀ : ι_a)
    (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) (i j : ι_s) :
    blockTopLeft a₀ U i j = U (a₀, i) (a₀, j) := by
  rfl

/-- The Euclidean `L²` operator norm of a complex square matrix, defined via
`Matrix.toEuclideanCLM` so it is independent of any scoped norm instance on `Matrix`. -/
noncomputable def matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

theorem matOpNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ matOpNorm A :=
  norm_nonneg _

@[simp]
theorem matOpNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matOpNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [matOpNorm]

theorem matOpNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  simpa [matOpNorm, map_add] using
    norm_add_le (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B)

theorem matOpNorm_sub_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matOpNorm (A - B) = matOpNorm (B - A) := by
  simpa [matOpNorm, map_sub] using
    norm_sub_rev (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B)

theorem matOpNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    matOpNorm (A - C) ≤ matOpNorm (A - B) + matOpNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact matOpNorm_add_le _ _

theorem matOpNorm_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    matOpNorm (c • A) = ‖c‖ * matOpNorm A := by
  simp [matOpNorm, map_smul, norm_smul]

theorem matOpNorm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  rw [matOpNorm, matOpNorm, matOpNorm, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem matOpNorm_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    matOpNorm Aᴴ = matOpNorm A := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [matOpNorm, matOpNorm, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.l2_opNorm_conjTranspose]

private theorem toEuclideanCLM_apply_eq_toLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM]

theorem matOpNorm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ matOpNorm A * ‖v‖ := by
  rw [← toEuclideanCLM_apply_eq_toLp]
  exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm v

theorem matOpNorm_le_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ ι, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ C * ‖v‖) :
    matOpNorm A ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  rw [toEuclideanCLM_apply_eq_toLp]
  exact h v

theorem matOpNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    matOpNorm U.1 ≤ 1 := by
  refine matOpNorm_le_of_mulVec zero_le_one fun v ↦ ?_
  rw [← toEuclideanCLM_apply_eq_toLp]
  have hnorm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U.1 v‖ = ‖v‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.1).mp U.2 v
  linarith

theorem matOpNorm_blockTopLeft_le {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) :
    matOpNorm (blockTopLeft a₀ U) ≤ matOpNorm U := by
  refine matOpNorm_le_of_mulVec (matOpNorm_nonneg U) fun v ↦ ?_
  let w : EuclideanSpace ℂ (ι_a × ι_s) :=
    WithLp.toLp 2 fun p : ι_a × ι_s ↦ if p.1 = a₀ then v.ofLp p.2 else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · simp [w]
      · intro a _ ha
        exact Finset.sum_eq_zero fun j _ ↦ by simp [w, ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hsub : ‖WithLp.toLp 2 (blockTopLeft a₀ U *ᵥ v.ofLp)‖ ≤
      ‖WithLp.toLp 2 (U *ᵥ w.ofLp)‖ := by
    have hsq : ‖WithLp.toLp 2 (blockTopLeft a₀ U *ᵥ v.ofLp)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (U *ᵥ w.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum (f := fun a ↦ ∑ j : ι_s,
        ‖(WithLp.toLp 2 (U *ᵥ w.ofLp)).ofLp (a, j)‖ ^ 2)
        (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ a₀))
      refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      congr 1
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w, blockTopLeft_apply]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun j _ ↦ by simp [ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    nlinarith [norm_nonneg (WithLp.toLp 2 (blockTopLeft a₀ U *ᵥ v.ofLp)),
      norm_nonneg (WithLp.toLp 2 (U *ᵥ w.ofLp))]
  calc
    ‖WithLp.toLp 2 (blockTopLeft a₀ U *ᵥ v.ofLp)‖ ≤ ‖WithLp.toLp 2 (U *ᵥ w.ofLp)‖ := hsub
    _ ≤ matOpNorm U * ‖w‖ := matOpNorm_mulVec_le U w
    _ = matOpNorm U * ‖v‖ := by rw [hw_norm]

theorem matOpNorm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    matOpNorm (Matrix.diagonal d) = ‖d‖ := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [matOpNorm, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]

theorem norm_diag_le_matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (i : ι) : ‖d i‖ ≤ matOpNorm (Matrix.diagonal d) := by
  rw [matOpNorm_diagonal]
  exact norm_le_pi_norm d i

theorem matOpNorm_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} :
    matOpNorm A = 0 ↔ A = 0 := by
  rw [matOpNorm, norm_eq_zero]
  exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).map_eq_zero_iff

/-! ### Definition 1 (`def: blockencode`): exact and approximate block encodings -/

/-- Exact unitary block encoding (Definition 1, `def: blockencode`, `main.tex:247-270`):
the top-left block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of unitary `U` equals `A`. -/
def IsExactBlockEncoding {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ) (A : Matrix ι_s ι_s ℂ) : Prop :=
  blockTopLeft a₀ U.1 = A

/-- `(α, ε)`-approximate unitary block encoding (Definition 1, `main.tex:256`, and GSLW19
Definition 43 referenced in `lemma: theorem56`, `main.tex:146`): `α > 0`, `ε ≥ 0`, and
`‖A - α (⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)‖ ≤ ε`. -/
def IsBlockEncoding {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s]
    (α ε : ℝ) (a₀ : ι_a) (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (A : Matrix ι_s ι_s ℂ) : Prop :=
  0 < α ∧ 0 ≤ ε ∧ matOpNorm (A - (α : ℂ) • blockTopLeft a₀ U.1) ≤ ε

theorem IsExactBlockEncoding.entry_eq {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] {a₀ : ι_a}
    {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (h : IsExactBlockEncoding a₀ U A) (i j : ι_s) :
    U.1 (a₀, i) (a₀, j) = A i j := by
  simpa [IsExactBlockEncoding, blockTopLeft_apply] using congr_fun (congr_fun h i) j

theorem isExactBlockEncoding_of_entry_eq {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] {a₀ : ι_a}
    {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (h : ∀ i j, U.1 (a₀, i) (a₀, j) = A i j) :
    IsExactBlockEncoding a₀ U A := by
  ext i j
  exact h i j

theorem isBlockEncoding_iff {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s]
    (α ε : ℝ) (a₀ : ι_a) (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (A : Matrix ι_s ι_s ℂ) :
    IsBlockEncoding α ε a₀ U A ↔
      0 < α ∧ 0 ≤ ε ∧ matOpNorm (A - (α : ℂ) • blockTopLeft a₀ U.1) ≤ ε :=
  Iff.rfl

theorem IsExactBlockEncoding.to_isBlockEncoding {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s]
    {a₀ : ι_a} {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (h : IsExactBlockEncoding a₀ U A) : IsBlockEncoding 1 0 a₀ U A := by
  refine ⟨zero_lt_one, le_rfl, ?_⟩
  rw [IsExactBlockEncoding] at h
  simp [h]

theorem IsExactBlockEncoding.to_isBlockEncoding_eps {ι_a ι_s : Type*} [Fintype ι_a]
    [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s] {a₀ : ι_a}
    {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ}
    {A : Matrix ι_s ι_s ℂ} (h : IsExactBlockEncoding a₀ U A) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBlockEncoding 1 ε a₀ U A := by
  refine ⟨zero_lt_one, hε, ?_⟩
  rw [IsExactBlockEncoding] at h
  simpa [h] using hε

/-- Any matrix admitting an exact unitary block encoding has Euclidean operator norm at most `1`.
This fundamental obstruction is used in `UnivariateConvexity` to refute Lemma 3 and Appendix B's
unscaled circulant `L`. -/
theorem IsExactBlockEncoding.opNorm_le_one {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] {a₀ : ι_a}
    {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (h : IsExactBlockEncoding a₀ U A) :
    matOpNorm A ≤ 1 := by
  rw [IsExactBlockEncoding] at h
  rw [← h]
  exact (matOpNorm_blockTopLeft_le a₀ U.1).trans (matOpNorm_unitary_le_one U)

theorem IsBlockEncoding.norm_div_sub_le {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s]
    {α ε : ℝ} {a₀ : ι_a} {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (h : IsBlockEncoding α ε a₀ U A) :
    matOpNorm ((α⁻¹ : ℂ) • A - blockTopLeft a₀ U.1) ≤ ε / α := by
  rcases h with ⟨hα, _, hnorm⟩
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hEq : (α⁻¹ : ℂ) • A - blockTopLeft a₀ U.1 =
      (α⁻¹ : ℂ) • (A - (α : ℂ) • blockTopLeft a₀ U.1) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hαc, one_smul]
  rw [hEq, matOpNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hnorm hα.le

/-- Equation (`eqn: action`, `main.tex:258-260`): for an exact block encoding `U` of `A` and any
state `φ`, the action `U (|a₀⟩ ⊗ |φ⟩)` decomposes as `|a₀⟩ ⊗ A|φ⟩ + |Garbage⟩` where `|Garbage⟩`
is supported strictly off `a₀` and hence orthogonal to `|a₀⟩ ⊗ A|φ⟩`. -/
theorem isExactBlockEncoding_action_orthogonal {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] {a₀ : ι_a}
    {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (hU : IsExactBlockEncoding a₀ U A) (φ : EuclideanSpace ℂ ι_s) :
    let init : EuclideanSpace ℂ (ι_a × ι_s) :=
      WithLp.toLp 2 fun p ↦ if p.1 = a₀ then φ.ofLp p.2 else 0
    let signal : EuclideanSpace ℂ (ι_a × ι_s) :=
      WithLp.toLp 2 fun p ↦ if p.1 = a₀ then (A *ᵥ φ.ofLp) p.2 else 0
    ∃ garbage : EuclideanSpace ℂ (ι_a × ι_s),
      (∀ i, garbage.ofLp (a₀, i) = 0) ∧
      Matrix.toEuclideanCLM (n := ι_a × ι_s) (𝕜 := ℂ) U.1 init = signal + garbage ∧
      inner ℂ signal garbage = 0 := by
  intro init signal
  let out : EuclideanSpace ℂ (ι_a × ι_s) :=
    Matrix.toEuclideanCLM (n := ι_a × ι_s) (𝕜 := ℂ) U.1 init
  have hout_eq : ∀ i, out.ofLp (a₀, i) = (A *ᵥ φ.ofLp) i := by
    intro i
    simp only [out, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      init]
    rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hU.entry_eq i j]
    · intro a _ ha
      exact Finset.sum_eq_zero fun j _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  refine ⟨out - signal, ?_, by abel, ?_⟩
  · intro i
    simp [signal, hout_eq i]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases ha : a = a₀
    · subst ha
      simp [signal, hout_eq i]
    · simp [signal, ha]

/-! ### Unitary building blocks and Corollaries of Definition 1 (`main.tex:264-269`) -/

/-- Reindexing a unitary matrix along a bijection `e : κ ≃ ι` preserves membership in the unitary
group. -/
def unitaryReindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup κ ℂ :=
  ⟨Matrix.submatrix U.1 e e,
    Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩

@[simp]
theorem unitaryReindex_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (U : Matrix.unitaryGroup ι ℂ) (i j : κ) :
    (unitaryReindex e U).1 i j = U.1 (e i) (e j) := by
  rfl

theorem unitaryReindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (U V : Matrix.unitaryGroup ι ℂ) :
    unitaryReindex e U * unitaryReindex e V = unitaryReindex e (U * V) := by
  apply Subtype.ext
  ext i j
  simp only [Submonoid.coe_mul, Matrix.mul_apply, unitaryReindex_apply]
  exact Equiv.sum_comp e fun k ↦ U.1 (e i) k * V.1 k (e j)

/-- Kronecker product of two unitary matrices is unitary. -/
def unitaryKronecker {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ι × κ) ℂ :=
  ⟨U.1 ⊗ₖ V.1, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    have hU := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hV := Matrix.mem_unitaryGroup_iff'.mp V.2
    rw [Matrix.star_eq_conjTranspose] at hU hV
    rw [hU, hV, Matrix.one_kronecker_one]⟩

@[simp]
theorem unitaryKronecker_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ)
    (p q : ι × κ) :
    (unitaryKronecker U V).1 p q = U.1 p.1 q.1 * V.1 p.2 q.2 := by
  rfl

/-- Permutation unitary mapping `|j⟩ ↦ |σ j⟩`, with `(i, j)`-entry `1` iff `σ j = i`. -/
def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun i j ↦ if σ j = i then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h.symm)
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h⟩

@[simp]
theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (i j : ι) :
    (permUnitary σ).1 i j = if σ j = i then 1 else 0 := by
  rfl

/-- Corollary 1 of Definition 1 (`main.tex:266`): an arbitrary unitary `U` block-encodes itself
(with trivial 1-dimensional ancilla `Unit`). -/
theorem isExactBlockEncoding_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    IsExactBlockEncoding () (unitaryReindex (Equiv.punitProd ι) U) U.1 := by
  ext i j
  rfl

/-- Corollary 2 of Definition 1 (`main.tex:267`): if `U` block-encodes `A`, then `I_γ ⊗ U`
(reassociated to ancilla `γ × ι_a`) block-encodes `A`. -/
theorem isExactBlockEncoding_pad_ancilla {γ ι_a ι_s : Type*} [Fintype γ] [Fintype ι_a]
    [Fintype ι_s] [DecidableEq γ] [DecidableEq ι_a] [DecidableEq ι_s]
    (g₀ : γ) {a₀ : ι_a} {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (hU : IsExactBlockEncoding a₀ U A) :
    IsExactBlockEncoding (g₀, a₀)
      (unitaryReindex (Equiv.prodAssoc γ ι_a ι_s)
        (unitaryKronecker (1 : Matrix.unitaryGroup γ ℂ) U))
      A := by
  ext i j
  simp only [blockTopLeft_apply, unitaryReindex_apply, Equiv.prodAssoc_apply,
    unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply_eq, one_mul]
  exact hU.entry_eq i j

/-- Corollary 3 of Definition 1 (`main.tex:268`): `σ_z ⊗ I_ι` is an exact block encoding of the
identity matrix `I_ι` with ancilla basis state `false` (`|0⟩`). -/
theorem isExactBlockEncoding_pauliZ_kronecker_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsExactBlockEncoding false
      (unitaryKronecker ⟨Cslib.Quantum.pauliZ, Cslib.Quantum.pauliZ_mem_unitaryGroup⟩
        (1 : Matrix.unitaryGroup ι ℂ))
      (1 : Matrix ι ι ℂ) := by
  ext i j
  simp [blockTopLeft_apply, unitaryKronecker_apply, Cslib.Quantum.pauliZ_apply]

/-! ### Lemma 6 (`lemma: improveddme`): Block Encoding of a Density Matrix (GSLW19 Lemma 45) -/

/-- The SWAP unitary on `ι × ι`. -/
def swapUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix.unitaryGroup (ι × ι) ℂ :=
  permUnitary (Equiv.prodComm ι ι)

@[simp]
theorem swapUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι × ι) :
    (swapUnitary ι).1 p q = if q.2 = p.1 ∧ q.1 = p.2 then 1 else 0 := by
  change (permUnitary (Equiv.prodComm ι ι)).1 p q = _
  rw [permUnitary_apply]
  cases p; cases q
  simp [Prod.ext_iff]

/-- Lemma 6 (`lemma: improveddme`, `main.tex:272-275`, GSLW19 Lemma 45): given a unitary `U` on
`ι_A × ι_B` preparing `|Φ⟩ = U(|a₀, b₀⟩)` and `ρ = Tr_A |Φ⟩⟨Φ|`, the explicit unitary
`(Uᴴ ⊗ I_B) (I_A ⊗ SWAP_{B,B'}) (U ⊗ I_B)` (using `U` and `Uᴴ` once each) is an exact unitary
block encoding of `ρ` with ancilla index `(a₀, b₀)`. -/
theorem exists_blockEncoding_densityMatrix {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    [DecidableEq ι_A] [DecidableEq ι_B]
    (a₀ : ι_A) (b₀ : ι_B) (U : Matrix.unitaryGroup (ι_A × ι_B) ℂ) :
    let Φ : EuclideanSpace ℂ (ι_A × ι_B) :=
      Matrix.toEuclideanCLM (n := ι_A × ι_B) (𝕜 := ℂ) U.1 (Cslib.Quantum.ket (a₀, b₀))
    let ρ : Matrix ι_B ι_B ℂ := Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ)
    let U_left : Matrix.unitaryGroup ((ι_A × ι_B) × ι_B) ℂ :=
      unitaryKronecker U (1 : Matrix.unitaryGroup ι_B ℂ)
    let U_swap : Matrix.unitaryGroup ((ι_A × ι_B) × ι_B) ℂ :=
      unitaryReindex (Equiv.prodAssoc ι_A ι_B ι_B)
        (unitaryKronecker (1 : Matrix.unitaryGroup ι_A ℂ) (swapUnitary ι_B))
    IsExactBlockEncoding (a₀, b₀) (star U_left * U_swap * U_left) ρ := by
  intro Φ ρ U_left U_swap
  ext j k
  simp only [blockTopLeft_apply, Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have hΦ : ∀ a b, Φ.ofLp (a, b) = U.1 (a, b) (a₀, b₀) := by
    intro a b
    simp [Φ, Cslib.Quantum.toEuclideanCLM_ket]
  have hρ : ρ j k = ∑ a : ι_A, U.1 (a, j) (a₀, b₀) * star (U.1 (a, k) (a₀, b₀)) := by
    simp [ρ, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply, hΦ]
  rw [hρ]
  have h1 : ∀ a b b',
      (star U_left.1 * U_swap.1) ((a₀, b₀), j) ((a, b), b') =
        star (U.1 (a, b') (a₀, b₀)) * if b = j then 1 else 0 := by
    intro a b b'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.star_apply, U_left, U_swap,
      unitaryKronecker_apply, unitaryReindex_apply, Equiv.prodAssoc_apply, Submonoid.coe_one,
      Matrix.one_apply, swapUnitary_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single j]
        · by_cases hbj : b = j
          · subst hbj; simp
          · simp [hbj]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ b') h
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  trans (∑ a : ι_A, ∑ b : ι_B, ∑ b' : ι_B,
      (star (U.1 (a, b') (a₀, b₀)) * if b = j then 1 else 0) *
        (U.1 (a, b) (a₀, b₀) * if b' = k then 1 else 0))
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun b' _ ↦ ?_
    have hL : U_left.1 ((a, b), b') ((a₀, b₀), k) =
        U.1 (a, b) (a₀, b₀) * if b' = k then 1 else 0 := by
      simp [U_left, unitaryKronecker_apply, Matrix.one_apply]
    have hM : (∑ x : ι_A, ∑ y : ι_B, ∑ z : ι_B,
        (star U_left.1) ((a₀, b₀), j) ((x, y), z) * U_swap.1 ((x, y), z) ((a, b), b')) =
        (star U_left.1 * U_swap.1) ((a₀, b₀), j) ((a, b), b') := by
      simp [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hM, h1 a b b', hL]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun b' _ ↦ by simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h

/-! ### Lemma 7 (`lemma: product`): Block Encoding of Product of Two Matrices (GSLW19 Lemma 53) -/

/-- Explicit product unitary on `(ι_a1 × ι_a2) × ι_s` combining two block encodings `U₁` (ancilla
`ι_a1`) and `U₂` (ancilla `ι_a2`), using each unitary exactly once. -/
def blockProductUnitary {ι_a1 ι_a2 ι_s : Type*} [Fintype ι_a1] [Fintype ι_a2] [Fintype ι_s]
    [DecidableEq ι_a1] [DecidableEq ι_a2] [DecidableEq ι_s]
    (U₁ : Matrix.unitaryGroup (ι_a1 × ι_s) ℂ)
    (U₂ : Matrix.unitaryGroup (ι_a2 × ι_s) ℂ) :
    Matrix.unitaryGroup ((ι_a1 × ι_a2) × ι_s) ℂ :=
  let e1 : (ι_a1 × ι_a2) × ι_s ≃ ι_a2 × (ι_a1 × ι_s) :=
    { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
      invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let V₁ : Matrix.unitaryGroup ((ι_a1 × ι_a2) × ι_s) ℂ :=
    unitaryReindex e1 (unitaryKronecker (1 : Matrix.unitaryGroup ι_a2 ℂ) U₁)
  let V₂ : Matrix.unitaryGroup ((ι_a1 × ι_a2) × ι_s) ℂ :=
    unitaryReindex (Equiv.prodAssoc ι_a1 ι_a2 ι_s)
      (unitaryKronecker (1 : Matrix.unitaryGroup ι_a1 ℂ) U₂)
  V₁ * V₂

theorem blockTopLeft_blockProductUnitary {ι_a1 ι_a2 ι_s : Type*}
    [Fintype ι_a1] [Fintype ι_a2] [Fintype ι_s]
    [DecidableEq ι_a1] [DecidableEq ι_a2] [DecidableEq ι_s]
    (a₁ : ι_a1) (a₂ : ι_a2)
    (U₁ : Matrix.unitaryGroup (ι_a1 × ι_s) ℂ)
    (U₂ : Matrix.unitaryGroup (ι_a2 × ι_s) ℂ) :
    blockTopLeft (a₁, a₂) (blockProductUnitary U₁ U₂).1 =
      blockTopLeft a₁ U₁.1 * blockTopLeft a₂ U₂.1 := by
  ext i j
  simp only [blockTopLeft_apply, blockProductUnitary, Submonoid.coe_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, unitaryReindex_apply, Equiv.prodAssoc_apply, unitaryKronecker_apply,
    Submonoid.coe_one, Matrix.one_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a₂) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [ha]
  · intro h; exact absurd (Finset.mem_univ a₁) h

/-- Lemma 7 (`lemma: product`, `main.tex:287-290`, GSLW19 Lemma 53): exact block encoding of
`A₁ * A₂` using block encodings of `A₁` and `A₂` once each. -/
theorem exists_blockEncoding_mul {ι_a1 ι_a2 ι_s : Type*}
    [Fintype ι_a1] [Fintype ι_a2] [Fintype ι_s]
    [DecidableEq ι_a1] [DecidableEq ι_a2] [DecidableEq ι_s]
    {a₁ : ι_a1} {a₂ : ι_a2}
    {U₁ : Matrix.unitaryGroup (ι_a1 × ι_s) ℂ} {U₂ : Matrix.unitaryGroup (ι_a2 × ι_s) ℂ}
    {A₁ A₂ : Matrix ι_s ι_s ℂ}
    (h₁ : IsExactBlockEncoding a₁ U₁ A₁) (h₂ : IsExactBlockEncoding a₂ U₂ A₂) :
    IsExactBlockEncoding (a₁, a₂) (blockProductUnitary U₁ U₂) (A₁ * A₂) := by
  rw [IsExactBlockEncoding, blockTopLeft_blockProductUnitary, h₁, h₂]

/-- Approximate product block encoding (GSLW19 Lemma 53): an `(α₁, ε₁)`-encoding of `A₁` and
`(α₂, ε₂)`-encoding of `A₂` yield an `(α₁ α₂, α₁ ε₂ + α₂ ε₁)`-encoding of `A₁ * A₂` whenever
`‖A₁‖ ≤ α₁`. -/
theorem exists_blockEncoding_mul_approx {ι_a1 ι_a2 ι_s : Type*}
    [Fintype ι_a1] [Fintype ι_a2] [Fintype ι_s]
    [DecidableEq ι_a1] [DecidableEq ι_a2] [DecidableEq ι_s]
    {α₁ α₂ ε₁ ε₂ : ℝ} {a₁ : ι_a1} {a₂ : ι_a2}
    {U₁ : Matrix.unitaryGroup (ι_a1 × ι_s) ℂ} {U₂ : Matrix.unitaryGroup (ι_a2 × ι_s) ℂ}
    {A₁ A₂ : Matrix ι_s ι_s ℂ}
    (h₁ : IsBlockEncoding α₁ ε₁ a₁ U₁ A₁) (h₂ : IsBlockEncoding α₂ ε₂ a₂ U₂ A₂)
    (hA₁ : matOpNorm A₁ ≤ α₁) :
    IsBlockEncoding (α₁ * α₂) (α₁ * ε₂ + α₂ * ε₁) (a₁, a₂)
      (blockProductUnitary U₁ U₂) (A₁ * A₂) := by
  rcases h₁ with ⟨hα₁, hε₁, hnorm₁⟩
  rcases h₂ with ⟨hα₂, hε₂, hnorm₂⟩
  refine ⟨mul_pos hα₁ hα₂, by positivity, ?_⟩
  rw [blockTopLeft_blockProductUnitary]
  set B₁ := blockTopLeft a₁ U₁.1
  set B₂ := blockTopLeft a₂ U₂.1
  have hB₂ : matOpNorm B₂ ≤ 1 :=
    (matOpNorm_blockTopLeft_le a₂ U₂.1).trans (matOpNorm_unitary_le_one U₂)
  have hdecomp : A₁ * A₂ - ((α₁ * α₂ : ℝ) : ℂ) • (B₁ * B₂) =
      A₁ * (A₂ - (α₂ : ℂ) • B₂) + (A₁ - (α₁ : ℂ) • B₁) * ((α₂ : ℂ) • B₂) := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
    rw [mul_comm (α₂ : ℂ) (α₁ : ℂ)]
    abel
  rw [hdecomp]
  calc
    matOpNorm (A₁ * (A₂ - (α₂ : ℂ) • B₂) + (A₁ - (α₁ : ℂ) • B₁) * ((α₂ : ℂ) • B₂))
        ≤ matOpNorm (A₁ * (A₂ - (α₂ : ℂ) • B₂)) +
          matOpNorm ((A₁ - (α₁ : ℂ) • B₁) * ((α₂ : ℂ) • B₂)) := matOpNorm_add_le _ _
    _ ≤ matOpNorm A₁ * matOpNorm (A₂ - (α₂ : ℂ) • B₂) +
          matOpNorm (A₁ - (α₁ : ℂ) • B₁) * matOpNorm ((α₂ : ℂ) • B₂) :=
        add_le_add (matOpNorm_mul_le _ _) (matOpNorm_mul_le _ _)
    _ ≤ α₁ * ε₂ + ε₁ * (α₂ * 1) := by
        refine add_le_add
          (mul_le_mul hA₁ hnorm₂ (matOpNorm_nonneg _) hα₁.le) ?_
        rw [matOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg hα₂.le]
        exact mul_le_mul hnorm₁
          (mul_le_mul_of_nonneg_left hB₂ hα₂.le) (mul_nonneg hα₂.le (matOpNorm_nonneg _)) hε₁
    _ = α₁ * ε₂ + α₂ * ε₁ := by ring

/-! ### Lemma 8 (`lemma: tensorproduct`): Block Encoding of a Tensor Product -/

/-- Binary tensor-product block encoding: interleaves ancilla and system registers of `U₁ ⊗ₖ U₂`. -/
def blockKroneckerUnitary {ι_a1 ι_s1 ι_a2 ι_s2 : Type*}
    [Fintype ι_a1] [Fintype ι_s1] [Fintype ι_a2] [Fintype ι_s2]
    [DecidableEq ι_a1] [DecidableEq ι_s1] [DecidableEq ι_a2] [DecidableEq ι_s2]
    (U₁ : Matrix.unitaryGroup (ι_a1 × ι_s1) ℂ)
    (U₂ : Matrix.unitaryGroup (ι_a2 × ι_s2) ℂ) :
    Matrix.unitaryGroup ((ι_a1 × ι_a2) × (ι_s1 × ι_s2)) ℂ :=
  let e : (ι_a1 × ι_a2) × (ι_s1 × ι_s2) ≃ (ι_a1 × ι_s1) × (ι_a2 × ι_s2) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  unitaryReindex e (unitaryKronecker U₁ U₂)

/-- Lemma 8 (`lemma: tensorproduct`, `main.tex:292-297`, binary form): exact block encoding of
`M₁ ⊗ₖ M₂` using parallel single uses of `U₁` and `U₂`. -/
theorem exists_blockEncoding_kronecker {ι_a1 ι_s1 ι_a2 ι_s2 : Type*}
    [Fintype ι_a1] [Fintype ι_s1] [Fintype ι_a2] [Fintype ι_s2]
    [DecidableEq ι_a1] [DecidableEq ι_s1] [DecidableEq ι_a2] [DecidableEq ι_s2]
    {a₁ : ι_a1} {a₂ : ι_a2}
    {U₁ : Matrix.unitaryGroup (ι_a1 × ι_s1) ℂ} {U₂ : Matrix.unitaryGroup (ι_a2 × ι_s2) ℂ}
    {M₁ : Matrix ι_s1 ι_s1 ℂ} {M₂ : Matrix ι_s2 ι_s2 ℂ}
    (h₁ : IsExactBlockEncoding a₁ U₁ M₁) (h₂ : IsExactBlockEncoding a₂ U₂ M₂) :
    IsExactBlockEncoding (a₁, a₂) (blockKroneckerUnitary U₁ U₂) (M₁ ⊗ₖ M₂) := by
  ext p q
  simp only [blockTopLeft_apply, blockKroneckerUnitary, unitaryReindex_apply,
    unitaryKronecker_apply, kroneckerMap_apply, Equiv.coe_fn_mk]
  rw [h₁.entry_eq p.1 q.1, h₂.entry_eq p.2 q.2]

/-- `m`-fold tensor product of square matrices indexed by `Fin m`. -/
def piKronecker {m : ℕ} {ι : Fin m → Type*} (M : ∀ k : Fin m, Matrix (ι k) (ι k) ℂ) :
    Matrix (∀ k, ι k) (∀ k, ι k) ℂ :=
  Matrix.of fun f g ↦ ∏ k : Fin m, M k (f k) (g k)

/-- Lemma 8 (`lemma: tensorproduct`, `main.tex:292-297`, `m`-fold form): given exact unitary block
encodings `{U_k}_{k=1}^m` of `{M_k}_{k=1}^m`, their parallel tensor product (after grouping ancilla
and system registers) is an exact unitary block encoding of `⨂_{k=1}^m M_k`. -/
theorem exists_blockEncoding_piKronecker {m : ℕ} {ι_a ι_s : Fin m → Type*}
    [∀ k, Fintype (ι_a k)] [∀ k, Fintype (ι_s k)]
    [∀ k, DecidableEq (ι_a k)] [∀ k, DecidableEq (ι_s k)]
    (a₀ : ∀ k, ι_a k)
    (U : ∀ k, Matrix.unitaryGroup (ι_a k × ι_s k) ℂ)
    (M : ∀ k, Matrix (ι_s k) (ι_s k) ℂ)
    (hU : ∀ k, IsExactBlockEncoding (a₀ k) (U k) (M k)) :
    ∃ W : Matrix.unitaryGroup ((∀ k, ι_a k) × (∀ k, ι_s k)) ℂ,
      IsExactBlockEncoding a₀ W (piKronecker M) := by
  let Wmat : Matrix ((∀ k, ι_a k) × (∀ k, ι_s k)) ((∀ k, ι_a k) × (∀ k, ι_s k)) ℂ :=
    Matrix.of fun p q ↦ ∏ k : Fin m, (U k).1 (p.1 k, p.2 k) (q.1 k, q.2 k)
  have hW : Wmat ∈ Matrix.unitaryGroup ((∀ k, ι_a k) × (∀ k, ι_s k)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_apply, Wmat, Matrix.of_apply, Matrix.one_apply]
    have hpair : ∀ x : (∀ k, ι_a k) × (∀ k, ι_s k),
        star (∏ k : Fin m, (U k).1 (x.1 k, x.2 k) (p.1 k, p.2 k)) *
          ∏ k : Fin m, (U k).1 (x.1 k, x.2 k) (q.1 k, q.2 k) =
        ∏ k : Fin m, (star ((U k).1 (x.1 k, x.2 k) (p.1 k, p.2 k)) *
          (U k).1 (x.1 k, x.2 k) (q.1 k, q.2 k)) := by
      intro x
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hpair]
    let e : (∀ k : Fin m, ι_a k × ι_s k) ≃ ((∀ k, ι_a k) × (∀ k, ι_s k)) :=
      { toFun := fun r ↦ (fun k ↦ (r k).1, fun k ↦ (r k).2)
        invFun := fun p k ↦ (p.1 k, p.2 k)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e]
    change (∑ r : ∀ k : Fin m, ι_a k × ι_s k,
      ∏ k : Fin m, star ((U k).1 (r k) (p.1 k, p.2 k)) * (U k).1 (r k) (q.1 k, q.2 k)) = _
    rw [← Fintype.prod_sum (fun k (rk : ι_a k × ι_s k) ↦
      star ((U k).1 rk (p.1 k, p.2 k)) * (U k).1 rk (q.1 k, q.2 k))]
    have hfactor : ∀ k : Fin m,
        ∑ rk : ι_a k × ι_s k,
          star ((U k).1 rk (p.1 k, p.2 k)) * (U k).1 rk (q.1 k, q.2 k) =
        if (p.1 k, p.2 k) = (q.1 k, q.2 k) then 1 else 0 := by
      intro k
      have hk := Matrix.mem_unitaryGroup_iff'.mp (U k).2
      have hke := congr_fun (congr_fun hk (p.1 k, p.2 k)) (q.1 k, q.2 k)
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hke
    simp_rw [hfactor]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      have hex : ∃ k : Fin m, (p.1 k, p.2 k) ≠ (q.1 k, q.2 k) := by
        by_contra hall
        push Not at hall
        apply hpq
        ext k
        · exact congr_arg Prod.fst (hall k)
        · exact congr_arg Prod.snd (hall k)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  refine ⟨⟨Wmat, hW⟩, ?_⟩
  ext f g
  simp only [blockTopLeft_apply, piKronecker, Wmat, Matrix.of_apply]
  exact Finset.prod_congr rfl fun k _ ↦ (hU k).entry_eq (f k) (g k)

/-! ### Householder unitary state preparation and Lemma 10 (`lemma: sumencoding`, LCU) -/

/-- Explicit unitary matrix on `ι` mapping basis vector `ket a₀` to any given unit vector `u`
(`‖u‖ = 1`), constructed via a phase-aligned Householder reflection. -/
noncomputable def statePrepUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : ι) (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) : Matrix.unitaryGroup ι ℂ := by
  classical
  let c : ℂ := u.ofLp a₀
  let ζ : ℂ := if c = 0 then 1 else -(star c / (‖c‖ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    by_cases hc : c = 0
    · simp [ζ, hc]
    · simp only [ζ, hc, ↓reduceIte, norm_neg, norm_div, norm_star, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr hc)
  have hζc_val : ζ * c = -((‖c‖ : ℝ) : ℂ) := by
    by_cases hc : c = 0
    · simp [hc]
    · simp only [ζ, hc, ↓reduceIte]
      have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      have hmul : star c * c = (‖c‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      rw [neg_mul, div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hnc]
  have hζc_re : (ζ * c).re ≤ 0 := by
    rw [hζc_val]; simp [norm_nonneg]
  let w : EuclideanSpace ℂ ι := Cslib.Quantum.ket a₀ - ζ • u
  have hw_sq : ‖w‖ ^ 2 = 2 - 2 * (ζ * c).re := by
    have hinner : inner ℂ (Cslib.Quantum.ket a₀) (ζ • u) = ζ * c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single a₀]
      · simp [Cslib.Quantum.ket_apply, c]
      · intro i _ hi; simp [Cslib.Quantum.ket_apply, hi]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hnorm_sub := @norm_sub_sq ℂ (EuclideanSpace ℂ ι) _ _ _ (Cslib.Quantum.ket a₀) (ζ • u)
    rw [Cslib.Quantum.norm_ket, norm_smul, hζ_norm, hu, mul_one, RCLike.re_to_complex, hinner]
      at hnorm_sub
    linarith
  have hw_pos : 0 < ‖w‖ ^ 2 := by linarith
  have hw_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  let H : Matrix ι ι ℂ :=
    (1 : Matrix ι ι ℂ) - ((2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ)) • Cslib.Quantum.pureState w
  let U : Matrix ι ι ℂ := star ζ • H
  have hH_herm : Hᴴ = H := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Cslib.Quantum.pureState_apply, smul_eq_mul, star_sub, star_mul',
      star_div₀, star_ofNat, star_star, eq_comm (a := j)]
    have h1 : star (if i = j then (1 : ℂ) else 0) = if i = j then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    have h2 : star ((‖w‖ ^ 2 : ℝ) : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by simp
    rw [h1, h2]
    ring
  have hP_sq : Cslib.Quantum.pureState w * Cslib.Quantum.pureState w =
      ((‖w‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState w := by
    ext i j
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ k : ι, w.ofLp i * star (w.ofLp k) * (w.ofLp k * star (w.ofLp j)) =
        (∑ k : ι, star (w.ofLp k) * w.ofLp k) * (w.ofLp i * star (w.ofLp j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hH_sq : H * H = 1 := by
    simp only [H, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hP_sq, smul_smul]
    have hcoeff : (2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) *
        ((2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) =
        (2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) + (2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      field_simp [hw_ne]
      ring
    rw [hcoeff, add_smul]
    abel
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [U, Matrix.conjTranspose_smul, hH_herm, Matrix.smul_mul, Matrix.mul_smul, hH_sq,
      smul_smul]
    have hζs : star ζ * star (star ζ) = 1 := by
      rw [star_star, Complex.star_def, Complex.conj_mul', hζ_norm]
      norm_num
    rw [hζs, one_smul]
  exact ⟨U, hU_mem⟩

theorem statePrepUnitary_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : ι) (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (i : ι) :
    (statePrepUnitary a₀ u hu).1 i a₀ = u.ofLp i := by
  classical
  dsimp only [statePrepUnitary]
  set c : ℂ := u.ofLp a₀
  set ζ : ℂ := if c = 0 then 1 else -(star c / (‖c‖ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    by_cases hc : c = 0
    · simp [ζ, hc]
    · simp only [ζ, hc, ↓reduceIte, norm_neg, norm_div, norm_star, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr hc)
  have hζc_val : ζ * c = -((‖c‖ : ℝ) : ℂ) := by
    by_cases hc : c = 0
    · simp [hc]
    · simp only [ζ, hc, ↓reduceIte]
      have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      have hmul : star c * c = (‖c‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      rw [neg_mul, div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hnc]
  have hζc_re : (ζ * c).re ≤ 0 := by
    rw [hζc_val]; simp [norm_nonneg]
  set w : EuclideanSpace ℂ ι := Cslib.Quantum.ket a₀ - ζ • u
  have hw_sq : ‖w‖ ^ 2 = 2 - 2 * (ζ * c).re := by
    have hinner : inner ℂ (Cslib.Quantum.ket a₀) (ζ • u) = ζ * c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single a₀]
      · simp [Cslib.Quantum.ket_apply, c]
      · intro k _ hk; simp [Cslib.Quantum.ket_apply, hk]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hnorm_sub := @norm_sub_sq ℂ (EuclideanSpace ℂ ι) _ _ _ (Cslib.Quantum.ket a₀) (ζ • u)
    rw [Cslib.Quantum.norm_ket, norm_smul, hζ_norm, hu, mul_one, RCLike.re_to_complex, hinner]
      at hnorm_sub
    linarith
  have hw_pos : 0 < ‖w‖ ^ 2 := by linarith
  have hw_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hζc_real : ζ * c = ((ζ * c).re : ℂ) := by
    rw [hζc_val]; simp
  have hw_a0 : star (w.ofLp a₀) = (1 - (ζ * c).re : ℂ) := by
    have hwa : w.ofLp a₀ = 1 - ζ * c := by simp [w, Cslib.Quantum.ket_apply, c]
    rw [hwa, hζc_real]
    simp
  have htwo_wa0 : (2 : ℂ) * star (w.ofLp a₀) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw_a0, hw_sq]
    push_cast
    ring
  have hζ_mul : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ_norm]
    norm_num
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Cslib.Quantum.pureState_apply,
    smul_eq_mul]
  have hfrac : (2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) * (w.ofLp i * star (w.ofLp a₀)) = w.ofLp i := by
    calc
      (2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) * (w.ofLp i * star (w.ofLp a₀))
          = ((2 : ℂ) * star (w.ofLp a₀)) / ((‖w‖ ^ 2 : ℝ) : ℂ) * w.ofLp i := by ring
      _ = ((‖w‖ ^ 2 : ℝ) : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) * w.ofLp i := by rw [htwo_wa0]
      _ = w.ofLp i := by rw [div_self hw_ne, one_mul]
  rw [hfrac]
  have hsub : (if i = a₀ then (1 : ℂ) else 0) - w.ofLp i = ζ * u.ofLp i := by
    simp [w, Cslib.Quantum.ket_apply]
  rw [hsub, ← mul_assoc, hζ_mul, one_mul]

/-- Multiplexed SELECT unitary `∑ k |k⟩⟨k| ⊗ U_k` for a family of unitaries `U_k`. -/
def selectUnitary {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (U : κ → Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (κ × ι) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = q.1 then (U p.1).1 p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    by_cases hpq : p.1 = q.1
    · rw [Finset.sum_eq_single p.1]
      · simp only [↓reduceIte, hpq]
        have hk := Matrix.mem_unitaryGroup_iff'.mp (U q.1).2
        have hke := congr_fun (congr_fun hk p.2) q.2
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hke
        rw [hke]
        by_cases h2 : p.2 = q.2
        · have hEq : p = q := Prod.ext hpq h2
          simp [hEq]
        · have hNe : p ≠ q := fun h ↦ h2 (congr_arg Prod.snd h)
          simp [h2, hNe]
      · intro k _ hk
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hk' : k ≠ q.1 := by rwa [← hpq]
          simp [hk, hk']
      · intro h; exact absurd (Finset.mem_univ p.1) h
    · have hNe : p ≠ q := fun h ↦ hpq (congr_arg Prod.fst h)
      simp only [hNe, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hk : k = p.1
      · subst hk; simp [hpq]
      · simp [hk]⟩

@[simp]
theorem selectUnitary_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (U : κ → Matrix.unitaryGroup ι ℂ) (p q : κ × ι) :
    (selectUnitary U).1 p q = if p.1 = q.1 then (U p.1).1 p.2 q.2 else 0 := by
  rfl

theorem selectUnitary_mul {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (U V : κ → Matrix.unitaryGroup ι ℂ) :
    selectUnitary U * selectUnitary V = selectUnitary fun k ↦ U k * V k := by
  apply Subtype.ext
  ext p q
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, selectUnitary_apply]
  by_cases hpq : p.1 = q.1
  · rw [Finset.sum_eq_single p.1]
    · simp [hpq]
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hk : p.1 = k
    · subst hk; simp [hpq]
    · simp [hk]

/-- General weighted LCU (GSLW19 Lemma 52, `lemma: sumencoding`, `main.tex:305-308`): given exact
block encodings `U_k` of matrices `M_k` (sharing ancilla type `ι_a`) and real weights `w : κ → ℝ`
with `W = ∑ k, |w k| > 0`, there is a unitary block encoding of `(1 / W) ∑ k, w k • M k` using
each `U_k` once (via `SELECT`). -/
theorem exists_blockEncoding_lcu_weighted {κ ι_a ι_s : Type*} [Fintype κ] [Fintype ι_a]
    [Fintype ι_s] [DecidableEq κ] [DecidableEq ι_a] [DecidableEq ι_s]
    (k₀ : κ) (a₀ : ι_a)
    (U : κ → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (M : κ → Matrix ι_s ι_s ℂ)
    (hU : ∀ k, IsExactBlockEncoding a₀ (U k) (M k))
    (w : κ → ℝ) (hw : 0 < ∑ k : κ, |w k|) :
    ∃ V : Matrix.unitaryGroup ((κ × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (k₀, a₀) V
        (((∑ k : κ, |w k| : ℝ) : ℂ)⁻¹ • ∑ k : κ, (w k : ℂ) • M k) := by
  let W : ℝ := ∑ k : κ, |w k|
  let uV : EuclideanSpace ℂ κ :=
    WithLp.toLp 2 fun k ↦ (Real.sqrt (|w k| / W) : ℂ)
  let uW : EuclideanSpace ℂ κ :=
    WithLp.toLp 2 fun k ↦ (if 0 ≤ w k then (1 : ℂ) else -1) * (Real.sqrt (|w k| / W) : ℂ)
  have huV : ‖uV‖ = 1 := by
    have hsq : ‖uV‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      trans (∑ k : κ, |w k| / W)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnn : 0 ≤ |w k| / W := div_nonneg (abs_nonneg _) hw.le
        simp only [uV, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sq_sqrt hnn
      · rw [← Finset.sum_div, div_self hw.ne']
    nlinarith [norm_nonneg uV]
  have huW : ‖uW‖ = 1 := by
    have hsq : ‖uW‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      trans (∑ k : κ, |w k| / W)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnn : 0 ≤ |w k| / W := div_nonneg (abs_nonneg _) hw.le
        simp only [uW, norm_mul]
        have hsign : ‖if 0 ≤ w k then (1 : ℂ) else -1‖ = 1 := by
          split_ifs <;> simp
        rw [hsign, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sq_sqrt hnn
      · rw [← Finset.sum_div, div_self hw.ne']
    nlinarith [norm_nonneg uW]
  let prepV := statePrepUnitary k₀ uV huV
  let prepW := statePrepUnitary k₀ uW huW
  let L : Matrix.unitaryGroup (κ × (ι_a × ι_s)) ℂ :=
    unitaryKronecker (star prepW) (1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ) *
      selectUnitary U *
      unitaryKronecker prepV (1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
  refine ⟨unitaryReindex (Equiv.prodAssoc κ ι_a ι_s) L, ?_⟩
  ext i j
  simp only [blockTopLeft_apply, unitaryReindex_apply, Equiv.prodAssoc_apply, L,
    Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hmid : ∀ k a b,
      ∑ k' : κ, ∑ a' : ι_a, ∑ b' : ι_s,
        ((star prepW.1) k₀ k' * if (a₀, i) = (a', b') then 1 else 0) *
          (if k' = k then (U k').1 (a', b') (a, b) else 0) =
      star (prepW.1 k k₀) * (U k).1 (a₀, i) (a, b) := by
    intro k a b
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp [Matrix.star_apply]
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  trans (∑ k : κ, ∑ a : ι_a, ∑ b : ι_s,
      (star (prepW.1 k k₀) * (U k).1 (a₀, i) (a, b)) *
        (prepV.1 k k₀ * if (a, b) = (a₀, j) then 1 else 0))
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hmid k a b]
    simp [unitaryKronecker_apply, Matrix.one_apply, selectUnitary_apply]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
        rw [statePrepUnitary_col k₀ uW huW k, statePrepUnitary_col k₀ uV huV k,
          (hU k).entry_eq i j]
        have hcoeff : star (uW.ofLp k) * uV.ofLp k = ((W : ℂ)⁻¹ * (w k : ℂ)) := by
          have hsq : ((Real.sqrt (|w k| / W) : ℝ) : ℂ) * ((Real.sqrt (|w k| / W) : ℝ) : ℂ) =
              ((|w k| / W : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hw.le)]
          simp only [uW, uV, star_mul', Complex.star_def, Complex.conj_ofReal]
          by_cases hwk : 0 ≤ w k
          · simp only [hwk, ↓reduceIte, map_one, one_mul]
            rw [hsq, abs_of_nonneg hwk]
            push_cast
            ring
          · simp only [hwk, ↓reduceIte, map_neg, map_one]
            rw [mul_assoc, hsq, abs_of_neg (lt_of_not_ge hwk)]
            push_cast
            ring
        calc
          star (uW.ofLp k) * M k i j * uV.ofLp k
              = (star (uW.ofLp k) * uV.ofLp k) * M k i j := by ring
          _ = (W : ℂ)⁻¹ * ((w k : ℂ) * M k i j) := by rw [hcoeff]; ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h

/-- Lemma 10 (`lemma: sumencoding`, `main.tex:305-308`, GSLW19 Lemma 52): linear combination
`∑_{i=1}^m (±M_i) / m` of `m ≥ 1` block-encoded matrices. -/
theorem exists_blockEncoding_lcu_signs {m : ℕ} (hm : 0 < m) {ι_a ι_s : Type*}
    [Fintype ι_a] [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s]
    (a₀ : ι_a)
    (U : Fin m → Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (M : Fin m → Matrix ι_s ι_s ℂ)
    (hU : ∀ k, IsExactBlockEncoding a₀ (U k) (M k))
    (signs : Fin m → Bool) :
    ∃ V : Matrix.unitaryGroup ((Fin m × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, hm⟩, a₀) V
        (((m : ℝ) : ℂ)⁻¹ • ∑ k : Fin m, (if signs k then (1 : ℂ) else -1) • M k) := by
  let w : Fin m → ℝ := fun k ↦ if signs k then 1 else -1
  have hw_abs : ∀ k, |w k| = 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_sum : ∑ k : Fin m, |w k| = (m : ℝ) := by
    simp [hw_abs]
  have hw_pos : 0 < ∑ k : Fin m, |w k| := by
    rw [hw_sum]; exact Nat.cast_pos.mpr hm
  obtain ⟨V, hV⟩ := exists_blockEncoding_lcu_weighted ⟨0, hm⟩ a₀ U M hU w hw_pos
  refine ⟨V, ?_⟩
  rw [hw_sum] at hV
  have hM : (∑ k : Fin m, (w k : ℂ) • M k) =
      ∑ k : Fin m, (if signs k then (1 : ℂ) else -1) • M k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [w]; split_ifs <;> simp
  rwa [hM] at hV

/-! ### Lemma 11 (`lemma: scale`): Scaling a Block Encoding via `R_Y(θ)` -/

/-- The single-qubit `R_Y(θ)` rotation matrix (`main.tex:316-319`):
`[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryGate (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun b c ↦ match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext b c
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_bool,
        Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal]
    · have h := Real.cos_sq_add_sin_sq (θ / 2)
      have hc : (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
          (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = 1 := by
        exact_mod_cast (by linarith [sq (Real.cos (θ / 2)), sq (Real.sin (θ / 2))] :
          Real.sin (θ / 2) * Real.sin (θ / 2) + Real.cos (θ / 2) * Real.cos (θ / 2) = 1)
      simpa using hc
    · simp; ring
    · simp; ring
    · have h := Real.cos_sq_add_sin_sq (θ / 2)
      have hc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
        exact_mod_cast (by linarith [sq (Real.cos (θ / 2)), sq (Real.sin (θ / 2))] :
          Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)
      simpa using hc⟩

@[simp]
theorem ryGate_false_false (θ : ℝ) :
    (ryGate θ).1 false false = (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- Lemma 11 (`lemma: scale`, `main.tex:310-321`): given an exact block encoding `U` of `A` and
a scaling factor `p ≥ 1` (in particular `p > 1`), `R_Y(2 arccos(1/p)) ⊗ U` is an exact block
encoding of `(1/p) A`. -/
theorem exists_blockEncoding_scale {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s]
    {a₀ : ι_a} {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (hU : IsExactBlockEncoding a₀ U A) {p : ℝ} (hp : 1 ≤ p) :
    let θ : ℝ := 2 * Real.arccos (1 / p)
    IsExactBlockEncoding (false, a₀)
      (unitaryReindex (Equiv.prodAssoc Bool ι_a ι_s) (unitaryKronecker (ryGate θ) U))
      (((p : ℝ) : ℂ)⁻¹ • A) := by
  intro θ
  ext i j
  simp only [blockTopLeft_apply, unitaryReindex_apply, Equiv.prodAssoc_apply,
    unitaryKronecker_apply, ryGate_false_false, Matrix.smul_apply, smul_eq_mul]
  have hθ : θ / 2 = Real.arccos (1 / p) := by simp [θ]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hnn : (0 : ℝ) ≤ 1 / p := by positivity
  have hcos : Real.cos (θ / 2) = 1 / p := by
    rw [hθ]
    exact Real.cos_arccos (by linarith) ((div_le_one hp_pos).mpr hp)
  rw [hcos, one_div, Complex.ofReal_inv, hU.entry_eq i j]

/-- Scaling an exact block encoding by any real scalar `c` with `|c| ≤ 1` (including negative
scalars, via `R_Y(2 arccos c)`). -/
theorem exists_blockEncoding_scale_real {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s]
    {a₀ : ι_a} {U : Matrix.unitaryGroup (ι_a × ι_s) ℂ} {A : Matrix ι_s ι_s ℂ}
    (hU : IsExactBlockEncoding a₀ U A) {c : ℝ} (hc : |c| ≤ 1) :
    let θ : ℝ := 2 * Real.arccos c
    IsExactBlockEncoding (false, a₀)
      (unitaryReindex (Equiv.prodAssoc Bool ι_a ι_s) (unitaryKronecker (ryGate θ) U))
      ((c : ℂ) • A) := by
  intro θ
  ext i j
  simp only [blockTopLeft_apply, unitaryReindex_apply, Equiv.prodAssoc_apply,
    unitaryKronecker_apply, ryGate_false_false, Matrix.smul_apply, smul_eq_mul]
  have hθ : θ / 2 = Real.arccos c := by simp [θ]
  have hc_bounds := abs_le.mp hc
  rw [hθ, Real.cos_arccos hc_bounds.1 hc_bounds.2, hU.entry_eq i j]

/-! ### Lemma 13 (`lemma: projector`): Block Encoding of a Rank-1 Basis Projector `|j⟩⟨j|` -/

/-- Lemma 13 (`lemma: projector`, `main.tex:342-347`): exact unitary block encoding of the
computational-basis projector `|j⟩⟨j|`, constructed via state preparation of `|j⟩` followed by
Lemma 6 (`exists_blockEncoding_densityMatrix`) as in the paper's proof. -/
theorem exists_blockEncoding_projector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₀ j : ι) :
    ∃ U : Matrix.unitaryGroup ((Unit × ι) × ι) ℂ,
      IsExactBlockEncoding ((), b₀) U (Cslib.Quantum.pureState (Cslib.Quantum.ket j)) := by
  let Uprep : Matrix.unitaryGroup (Unit × ι) ℂ :=
    unitaryReindex (Equiv.punitProd ι)
      (statePrepUnitary b₀ (Cslib.Quantum.ket j) (Cslib.Quantum.norm_ket j))
  let U_left : Matrix.unitaryGroup ((Unit × ι) × ι) ℂ :=
    unitaryKronecker Uprep (1 : Matrix.unitaryGroup ι ℂ)
  let U_swap : Matrix.unitaryGroup ((Unit × ι) × ι) ℂ :=
    unitaryReindex (Equiv.prodAssoc Unit ι ι)
      (unitaryKronecker (1 : Matrix.unitaryGroup Unit ℂ) (swapUnitary ι))
  have hdm := exists_blockEncoding_densityMatrix () b₀ Uprep
  refine ⟨star U_left * U_swap * U_left, ?_⟩
  convert hdm using 1
  ext x y
  simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply,
    Fintype.sum_unique, Cslib.Quantum.toEuclideanCLM_ket, Uprep,
    unitaryReindex_apply, Equiv.punitProd_apply, statePrepUnitary_col]

/-! ### Lemma 14 (`lemma: diagonal`): Diagonal Matrix Block Encoding (Rattew–Rebentrost Thm 2) -/

/-- Bitwise CNOT unitary `|c, s⟩ ↦ |c ⊕ s, s⟩` on two `n`-qubit registers
`(Fin n → Bool) × (Fin n → Bool)`. -/
def bitwiseCnotUnitary (n : ℕ) :
    Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  permUnitary
    { toFun := fun p ↦ (fun i ↦ p.1 i ^^ p.2 i, p.2)
      invFun := fun p ↦ (fun i ↦ p.1 i ^^ p.2 i, p.2)
      left_inv := fun ⟨c, s⟩ ↦ by ext i <;> simp
      right_inv := fun ⟨c, s⟩ ↦ by ext i <;> simp }

@[simp]
theorem bitwiseCnotUnitary_apply (n : ℕ) (p q : (Fin n → Bool) × (Fin n → Bool)) :
    (bitwiseCnotUnitary n).1 p q =
      if (fun i ↦ q.1 i ^^ q.2 i) = p.1 ∧ q.2 = p.2 then 1 else 0 := by
  change (permUnitary _).1 p q = _
  rw [permUnitary_apply]
  cases p; cases q
  simp [Prod.ext_iff]

/-- Lemma 14 (`lemma: diagonal`, `main.tex:348-351`, Theorem 2 of Rattew–Rebentrost 2023):
given an `n`-qubit state-preparation unitary `U` preparing `|ψ⟩ = U|0⟩_n`, the unitary
`CNOT_{S→C} (U_C ⊗ I_S)` using `U` once and `n` CNOT gates is an exact block encoding of
`diag(ψ_0, ..., ψ_{2^n - 1})`. -/
theorem exists_blockEncoding_diagonal_of_statePrep (n : ℕ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    let zeroBit : Fin n → Bool := fun _ ↦ false
    let ψ : (Fin n → Bool) → ℂ := fun k ↦ U.1 k zeroBit
    IsExactBlockEncoding zeroBit
      (bitwiseCnotUnitary n * unitaryKronecker U (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ))
      (Matrix.diagonal ψ) := by
  intro zeroBit ψ
  ext k l
  simp only [blockTopLeft_apply, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    bitwiseCnotUnitary_apply, unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [zeroBit, ψ]
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro c _ hc
      exact Finset.sum_eq_zero fun s _ ↦ by
        by_cases hsk : s = k
        · subst hsk
          have hne : (fun i ↦ c i ^^ s i) ≠ zeroBit := by
            intro heq
            apply hc
            funext i
            have hi := congr_fun heq i
            cases hc' : c i <;> cases hs' : s i <;> simp_all [zeroBit]
          simp [hne]
        · simp [hsk]
    · intro h; exact absurd (Finset.mem_univ k) h
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsk : s = k
    · subst hsk; simp [hkl]
    · simp [hsk]

/-- Padded `(n + 3)`-ancilla form of Lemma 14 (`lemma: diagonal`, `main.tex:350`) matching the
stated `n + 3` ancillary qubits directly via Corollary 2 of Definition 1. -/
theorem exists_blockEncoding_diagonal_of_statePrep_padded (n : ℕ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    let zeroBit : Fin n → Bool := fun _ ↦ false
    let zeroThree : Fin 3 → Bool := fun _ ↦ false
    let ψ : (Fin n → Bool) → ℂ := fun k ↦ U.1 k zeroBit
    ∃ U_A : Matrix.unitaryGroup (((Fin 3 → Bool) × (Fin n → Bool)) × (Fin n → Bool)) ℂ,
      IsExactBlockEncoding (zeroThree, zeroBit) U_A (Matrix.diagonal ψ) :=
  ⟨_, isExactBlockEncoding_pad_ancilla (fun _ : Fin 3 ↦ false)
    (exists_blockEncoding_diagonal_of_statePrep n U)⟩

/-- Explicit `Cslib.Quantum.Circuit` realizing the `n` parallel bitwise CNOT gates used in
Lemma 14 (`lemma: diagonal`) on `n + n` qubits (wires `0..n-1` as ancilla, `n..2n-1` as system).
The circuit has length `n` and acts on pairwise disjoint wire pairs. -/
noncomputable def bitwiseCnotCircuit (n : ℕ) : Cslib.Quantum.Circuit (n + n) :=
  List.ofFn fun i : Fin n ↦
    { arity := 2
      gate := Cslib.Quantum.Gate.cnot
      wires :=
        ⟨fun b ↦ match b with
          | ⟨0, _⟩ => Fin.natAdd n i
          | ⟨1, _⟩ => Fin.castAdd n i, by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exfalso
            have hval := congr_arg Fin.val hab
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          · exfalso
            have hval := congr_arg Fin.val hab
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          · rfl⟩ }

theorem bitwiseCnotCircuit_length (n : ℕ) : (bitwiseCnotCircuit n).length = n := by
  simp [bitwiseCnotCircuit]

end Papers.arxiv_2503_18696
