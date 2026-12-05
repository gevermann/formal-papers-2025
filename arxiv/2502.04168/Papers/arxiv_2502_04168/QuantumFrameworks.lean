module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_04168.CyclicProb
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumChannel.Instrument
import Mathlib.Data.Finset.NoncommProd
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Links to Other Quantum Causality Frameworks (BLO-QCM and Process Matrices)

Formalizes Section 5 (`\label{sec:quantum aspects}`, `gencyclic.tex:1958-2278`) of
`arXiv:2502.04168v1` under standard Lean axioms: flattened Choi–Jamiołkowski isomorphism variants
and inverse reconstructions, process matrices and the Born probability rule,
Barrett–Lorenz–Oreshkov quantum causal models, faithful mappings between quantum causal
descriptions, tensor-restricted BLO models and
their faithful mapping to cyclic quantum causal models, and the generic `(2N + 1)`-vertex
process-matrix mapping with an explicit `Fin 2` unfaithfulness
witness. Source discrepancies: none.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker Matrix MatrixOrder
open QuantumInformation
open CStarMatrix (ofMatrix stdBasis trace partialTraceLeftLinearMap partialTraceRightLinearMap
  partialTraceRightCP transposeLinearMap ofMatrix_apply ofMatrix_symm_apply stdBasis_apply
  trace_def trace_stdBasis trace_mul_stdBasis trace_sum trace_smul star_apply
  partialTraceLeftLinearMap_apply partialTraceRightLinearMap_apply partialTraceRightCP_apply
  matrix_eq_sum_stdBasis one_eq_sum_stdBasis stdBasis_diag_nonneg isDensityMatrix_pure_stdBasis)
open Finset (sum_congr sum_eq_zero sum_comm mul_sum sum_mul prod_congr prod_eq_one prod_eq_zero
  mem_univ)

/-! ### 1. Choi–Jamiołkowski Isomorphism Variants and Inverse Reconstruction -/
section ChoiVariants
/-- Kronecker tensor product $X \otimes Y$ of two complex matrix C⋆-algebra elements. -/
def kroneckerOp {m n : Type*} (X : CStarMatrix m m ℂ) (Y : CStarMatrix n n ℂ) :
    CStarMatrix (m × n) (m × n) ℂ :=
  ofMatrix (ofMatrix.symm X ⊗ₖ ofMatrix.symm Y)
theorem kroneckerOp_def {m n : Type*} (X : CStarMatrix m m ℂ) (Y : CStarMatrix n n ℂ) :
    kroneckerOp X Y = ofMatrix (ofMatrix.symm X ⊗ₖ ofMatrix.symm Y) := rfl
@[simp, grind =] theorem kroneckerOp_apply {m n : Type*} (X : CStarMatrix m m ℂ)
    (Y : CStarMatrix n n ℂ) (p q : m × n) : kroneckerOp X Y p q = X p.1 q.1 * Y p.2 q.2 := rfl
private lemma piKronecker_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] {A : ∀ i, CStarMatrix (n i) (n i) ℂ} (hA : ∀ i, 0 ≤ A i) :
    0 ≤ (ofMatrix (Matrix.of fun x y ↦ ∏ i : ι, A i (x i) (y i)) :
      CStarMatrix (∀ i, n i) (∀ i, n i) ℂ) := by
  choose R hR using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i)
  let S : CStarMatrix (∀ i, n i) (∀ i, n i) ℂ :=
    ofMatrix (Matrix.of fun k x ↦ ∏ i, R i (k i) (x i))
  have hS : ofMatrix (Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)) = star S * S := by
    ext x y
    have hprod : ∏ i, A i (x i) (y i) =
        ∏ i, ∑ k_i : n i, star (R i k_i (x i)) * R i k_i (y i) :=
      prod_congr rfl fun i _ ↦ by
        simpa [CStarMatrix.mul_apply, star_apply] using congrArg (· (x i) (y i)) (hR i)
    change (∏ i : ι, A i (x i) (y i)) = ∑ k : ∀ i, n i, (star S) x k * S k y
    rw [hprod, Fintype.prod_sum]
    exact sum_congr rfl fun _ _ ↦ by
      simp [S, star_apply, Finset.prod_mul_distrib, star_prod]
  exact hS ▸ star_mul_self_nonneg S
/-- Flattened basis-dependent Choi–Jamiołkowski operator $\rho^{(1)}_{B|A} =
\sum_{i,j} \Phi(|i\rangle\langle j|_A) \otimes |i\rangle\langle j|_A$. -/
def choiOp1 {A B : Type*} [DecidableEq A] (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    CStarMatrix (B × A) (B × A) ℂ :=
  ofMatrix (Matrix.of fun ba ba' ↦ Φ (stdBasis ba.2 ba'.2) ba.1 ba'.1)
theorem choiOp1_def {A B : Type*} [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    choiOp1 Φ = ofMatrix (Matrix.of fun ba ba' ↦ Φ (stdBasis ba.2 ba'.2) ba.1 ba'.1) := rfl
@[simp, grind =] theorem choiOp1_apply {A B : Type*} [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) (ba ba' : B × A) :
    choiOp1 Φ ba ba' = Φ (stdBasis ba.2 ba'.2) ba.1 ba'.1 := rfl
/-- Tensor-sum expansion $\rho^{(1)}_{B|A} = \sum_{i,j} \Phi(E_{ij}) \otimes E_{ij}$
(`gencyclic.tex:1977`). -/
theorem choiOp1_eq_sum {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    choiOp1 Φ = ∑ i : A, ∑ j : A, kroneckerOp (Φ (stdBasis i j)) (stdBasis i j) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp only [choiOp1_apply, CStarMatrix.sum_apply, kroneckerOp_apply, stdBasis_apply]
  symm; rw [Fintype.sum_eq_single a fun _ hi ↦ sum_eq_zero fun _ _ ↦ by simp [hi],
    Fintype.sum_eq_single a' fun _ hj ↦ by simp [hj]]; simp
/-- `choiOp1 Φ` is obtained from `CStarMatrix.choiMatrix Φ` by block flattening and `Prod.swap`. -/
theorem choiOp1_eq_reindexOp_choiMatrix {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) : choiOp1 Φ = reindexOp (Equiv.prodComm A B)
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) := rfl
theorem choiOp1_nonneg_iff_choiMatrix_nonneg {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    0 ≤ choiOp1 Φ ↔ 0 ≤ CStarMatrix.choiMatrix Φ := by
  rw [choiOp1_eq_reindexOp_choiMatrix, reindexOp_nonneg_iff,
    CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
theorem choiOp1_nonneg {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (Φ : CStarMatrix A A ℂ →CP CStarMatrix B B ℂ) : 0 ≤ choiOp1 Φ.toLinearMap :=
  (choiOp1_nonneg_iff_choiMatrix_nonneg Φ.toLinearMap).mpr Φ.choiMatrix_nonneg
/-- Choi's theorem for `choiOp1`: `0 ≤ choiOp1 Φ` iff `Φ` lifts to a `CompletelyPositiveMap`. -/
theorem choiOp1_nonneg_iff_exists_cp {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    0 ≤ choiOp1 Φ ↔ ∃ Ψ : CStarMatrix A A ℂ →CP CStarMatrix B B ℂ, Ψ.toLinearMap = Φ :=
  (choiOp1_nonneg_iff_choiMatrix_nonneg Φ).trans
    (CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg Φ).symm
/-- Trace-preservation characterization (`gencyclic.tex:1972`): $\Phi$ is trace-preserving iff
$\mathrm{Tr}_B(\rho^{(1)}_{B|A}) = I_A$. -/
theorem isTracePreserving_iff_partialTraceLeft_choiOp1 {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    IsTracePreserving Φ ↔ partialTraceLeftLinearMap B A (choiOp1 Φ) = 1 := by
  rw [isTracePreserving_iff]; refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · ext i j; rw [partialTraceLeftLinearMap_apply]
    have htr := h (stdBasis i j); rw [trace_stdBasis] at htr
    exact htr.trans (by simp [CStarMatrix.one_apply])
  · conv_lhs => rw [matrix_eq_sum_stdBasis X]
    conv_rhs => rw [matrix_eq_sum_stdBasis X]
    simp only [map_sum, map_smul, trace_sum, trace_smul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ congrArg _ ?_
    have hij := congrArg (fun M ↦ M i j) h; rw [partialTraceLeftLinearMap_apply] at hij
    exact hij.trans (by simp [CStarMatrix.one_apply, trace_stdBasis])
/-- Flattened basis-independent Choi–Jamiołkowski operator $\rho^{(2)}_{B|A} =
\sum_{i,j} \Phi(|i\rangle\langle j|_A) \otimes |j\rangle\langle i|_A$ (`gencyclic.tex:1981`). -/
def choiOp2 {A B : Type*} [DecidableEq A] (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    CStarMatrix (B × A) (B × A) ℂ :=
  ofMatrix (Matrix.of fun ba ba' ↦ Φ (stdBasis ba'.2 ba.2) ba.1 ba'.1)
theorem choiOp2_def {A B : Type*} [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    choiOp2 Φ = ofMatrix (Matrix.of fun ba ba' ↦ Φ (stdBasis ba'.2 ba.2) ba.1 ba'.1) := rfl
@[simp, grind =] theorem choiOp2_apply {A B : Type*} [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) (ba ba' : B × A) :
    choiOp2 Φ ba ba' = Φ (stdBasis ba'.2 ba.2) ba.1 ba'.1 := rfl
/-- Tensor-sum expansion $\rho^{(2)}_{B|A} = \sum_{i,j} \Phi(E_{ij}) \otimes E_{ji}$. -/
theorem choiOp2_eq_sum {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) :
    choiOp2 Φ = ∑ i : A, ∑ j : A, kroneckerOp (Φ (stdBasis i j)) (stdBasis j i) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp only [choiOp2_apply, CStarMatrix.sum_apply, kroneckerOp_apply, stdBasis_apply]
  symm; rw [Fintype.sum_eq_single a' fun _ hi ↦ sum_eq_zero fun _ _ ↦ by simp [hi],
    Fintype.sum_eq_single a fun _ hj ↦ by simp [hj]]; simp
private lemma mul_stdBasis_mul_star_apply {A : Type*} [Fintype A] [DecidableEq A]
    (U : CStarMatrix A A ℂ) (i j k l : A) :
    (U * stdBasis i j * star U) k l = U k i * star (U l j) := by
  rw [CStarMatrix.mul_apply, Fintype.sum_eq_single j fun _ hr ↦ by
    rw [CStarMatrix.mul_apply, sum_eq_zero fun _ _ ↦ by
      simp [stdBasis_apply, Ne.symm hr], zero_mul],
    CStarMatrix.mul_apply, Fintype.sum_eq_single i fun _ hs ↦ by simp [stdBasis_apply, Ne.symm hs]]
  simp [star_apply]
/-- Unitary basis-independence of `choiOp2` (`gencyclic.tex:1983`). -/
theorem sum_unitary_conj_choiOp2 {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ) {U : CStarMatrix A A ℂ}
    (hU : U ∈ unitary (CStarMatrix A A ℂ)) :
    (∑ i : A, ∑ j : A, kroneckerOp (Φ (U * stdBasis i j * star U))
      (U * stdBasis j i * star U)) = choiOp2 Φ := by
  have horth (k n : A) : ∑ i : A, U k i * star (U n i) = if k = n then 1 else 0 := by
    simpa [CStarMatrix.mul_apply, star_apply, CStarMatrix.one_apply] using
      congrArg (fun M ↦ M k n) (Unitary.mem_iff.mp hU).2
  ext ⟨b, m⟩ ⟨b', n⟩; simp only [CStarMatrix.sum_apply, kroneckerOp_apply, choiOp2_apply]
  have hexp (i j : A) : Φ (U * stdBasis i j * star U) b b' =
      ∑ k : A, ∑ l : A, (U k i * star (U l j)) * Φ (stdBasis k l) b b' := by
    conv_lhs => rw [matrix_eq_sum_stdBasis (U * stdBasis i j * star U)]
    simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      mul_stdBasis_mul_star_apply]
  simp_rw [hexp, mul_stdBasis_mul_star_apply, sum_mul]
  have hswap : (∑ i : A, ∑ j : A, ∑ k : A, ∑ l : A,
      U k i * star (U l j) * Φ (stdBasis k l) b b' * (U m j * star (U n i))) =
      ∑ k : A, ∑ l : A, Φ (stdBasis k l) b b' *
        (∑ i : A, U k i * star (U n i)) * (∑ j : A, U m j * star (U l j)) := by
    simp_rw [sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ ∑ l, U k _ * star (U l j) * Φ (stdBasis k l) b b' * (U m j * star (U n _)))]
    rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j l ↦ U k _ * star (U l j) * Φ (stdBasis k l) b b' * (U m j * star (U n _)))]
    rw [sum_comm]; refine sum_congr rfl fun l _ ↦ ?_
    calc _ = ∑ i : A, ∑ j : A,
          (Φ (stdBasis k l) b b' * (U k i * star (U n i))) * (U m j * star (U l j)) :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  rw [hswap]; simp_rw [horth]
  rw [Fintype.sum_eq_single n fun _ hk ↦ sum_eq_zero fun _ _ ↦ by simp [hk],
    Fintype.sum_eq_single m fun _ hl ↦ by simp [Ne.symm hl]]; simp
/-- Inverse reconstruction formula for `choiOp1` (`gencyclic.tex:1983`). -/
theorem apply_eq_partialTraceRight_choiOp1 {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ)
    (M : CStarMatrix A A ℂ) :
    Φ M = partialTraceRightLinearMap B A (choiOp1 Φ * kroneckerOp 1 (transposeLinearMap A M)) := by
  ext b b'; rw [partialTraceRightLinearMap_apply]
  conv_lhs => rw [matrix_eq_sum_stdBasis M]
  simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single b' fun _ hb'' ↦
    sum_eq_zero fun _ _ ↦ by simp [kroneckerOp_apply, hb'']]
  refine sum_congr rfl fun _ _ ↦ ?_; simp [kroneckerOp_apply, mul_comm]
/-- Inverse reconstruction formula for `choiOp2` (`gencyclic.tex:1983`). -/
theorem apply_eq_partialTraceRight_choiOp2 {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (Φ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ)
    (M : CStarMatrix A A ℂ) :
    Φ M = partialTraceRightLinearMap B A (choiOp2 Φ * kroneckerOp 1 M) := by
  ext b b'; rw [partialTraceRightLinearMap_apply]
  conv_lhs => rw [matrix_eq_sum_stdBasis M]
  simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
  rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single b' fun _ hb'' ↦
    sum_eq_zero fun _ _ ↦ by simp [kroneckerOp_apply, hb'']]
  refine sum_congr rfl fun _ _ ↦ ?_; simp [kroneckerOp_apply, mul_comm]
end ChoiVariants
/-! ### 2. Process Operators, Born Rule, BLO-QCM, Faithful Mappings, and `BLOQCMTensor` -/
section ProcessAndBLO
/-- Joint process-matrix basis index type $(\prod_i A_i^{\mathrm{in}}) \times
(\prod_i A_i^{\mathrm{out}})$. -/
abbrev ProcIdx {Pty : Type*} (InB OutB : Pty → Type*) : Type _ :=
  (∀ i : Pty, InB i) × (∀ i : Pty, OutB i)
section ProcessDefs
variable {Pty : Type*} [Fintype Pty] {InB OutB OutX : Pty → Type*}
  [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)] [∀ i, Fintype (OutB i)]
/-- Joint transposed CJ operator $(\bigotimes_i \rho^{(1)}_{A_i^{\mathrm{out}} \mid
A_i^{\mathrm{in}}})^{\mathsf{T}}$. -/
def jointChoiTranspose
    (M : ∀ i : Pty, CStarMatrix (InB i) (InB i) ℂ →CP CStarMatrix (OutB i) (OutB i) ℂ) :
    CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ :=
  ofMatrix (Matrix.of fun p p' ↦ ∏ i : Pty, M i (stdBasis (p'.1 i) (p.1 i)) (p'.2 i) (p.2 i))
theorem jointChoiTranspose_def
    (M : ∀ i : Pty, CStarMatrix (InB i) (InB i) ℂ →CP CStarMatrix (OutB i) (OutB i) ℂ) :
    jointChoiTranspose M =
      ofMatrix (Matrix.of fun p p' ↦ ∏ i : Pty, M i (stdBasis (p'.1 i) (p.1 i)) (p'.2 i) (p.2 i)) :=
  rfl
@[simp, grind =] theorem jointChoiTranspose_apply
    (M : ∀ i : Pty, CStarMatrix (InB i) (InB i) ℂ →CP CStarMatrix (OutB i) (OutB i) ℂ)
    (p p' : ProcIdx InB OutB) : jointChoiTranspose M p p' =
      ∏ i : Pty, M i (stdBasis (p'.1 i) (p.1 i)) (p'.2 i) (p.2 i) := rfl
/-- Positivity of `jointChoiTranspose M` for any family of local CP maps `M`. -/
theorem jointChoiTranspose_nonneg [DecidableEq Pty]
    (M : ∀ i : Pty, CStarMatrix (InB i) (InB i) ℂ →CP CStarMatrix (OutB i) (OutB i) ℂ) :
    0 ≤ jointChoiTranspose M := by
  let A : ∀ i : Pty, CStarMatrix (InB i × OutB i) (InB i × OutB i) ℂ := fun i ↦
    reindexOp (Equiv.prodComm (OutB i) (InB i)) (choiOp1 (M i).toLinearMap).transpose
  let σ : (∀ i : Pty, InB i × OutB i) ≃ ProcIdx InB OutB :=
    ⟨fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2), fun p i ↦ (p.1 i, p.2 i), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hEq : jointChoiTranspose M = reindexOp σ
      (ofMatrix (Matrix.of fun q q' ↦ ∏ i : Pty, A i (q i) (q' i))) := rfl
  rw [hEq, reindexOp_nonneg_iff]
  exact piKronecker_nonneg fun i ↦
    (reindexOp_nonneg_iff _ _).mpr ((CStarMatrix.transpose_nonneg_iff _).mpr (choiOp1_nonneg (M i)))
/-- Process-matrix Born probability rule (`\label{eq: BLO_probability}`, `gencyclic.tex:1990`). -/
def bloProb [DecidableEq Pty] [∀ i, Fintype (OutX i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) (x : ∀ i : Pty, OutX i) : ℝ :=
  (trace (W * jointChoiTranspose fun i ↦ inst i (x i))).re
theorem bloProb_def [DecidableEq Pty] [∀ i, Fintype (OutX i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) (x : ∀ i : Pty, OutX i) :
    bloProb W inst x = (trace (W * jointChoiTranspose fun i ↦ inst i (x i))).re := rfl
/-- Validity predicate for a process matrix $W$ (`gencyclic.tex:1994`). -/
def IsValidProcessMatrix [DecidableEq Pty]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) : Prop :=
  0 ≤ W ∧ ∀ Φ : ∀ i : Pty, QuantumChannel (InB i) (OutB i),
    trace (W * jointChoiTranspose fun i ↦ (Φ i).toCP) = 1
theorem isValidProcessMatrix_def [DecidableEq Pty]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) :
    IsValidProcessMatrix W = (0 ≤ W ∧ ∀ Φ : ∀ i : Pty, QuantumChannel (InB i) (OutB i),
      trace (W * jointChoiTranspose fun i ↦ (Φ i).toCP) = 1) := rfl
@[simp, grind =] theorem isValidProcessMatrix_iff [DecidableEq Pty]
    {W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ} :
    IsValidProcessMatrix W ↔ 0 ≤ W ∧ ∀ Φ : ∀ i : Pty, QuantumChannel (InB i) (OutB i),
      trace (W * jointChoiTranspose fun i ↦ (Φ i).toCP) = 1 := .rfl
theorem sum_jointChoiTranspose_instrument [DecidableEq Pty] [∀ i, Fintype (OutX i)]
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    (∑ x : (∀ i : Pty, OutX i), jointChoiTranspose fun i ↦ inst i (x i)) =
      jointChoiTranspose fun i ↦ ((inst i).totalChannel).toCP := by
  ext p p'; simp only [CStarMatrix.sum_apply, jointChoiTranspose_apply, QuantumChannel.toCP_apply,
    QuantumInstrument.totalChannel_apply]
  exact (Fintype.prod_sum fun i xi ↦
    (inst i xi (stdBasis (p'.1 i) (p.1 i))) (p'.2 i) (p.2 i)).symm
theorem IsValidProcessMatrix.trace_eq_ofReal_bloProb [DecidableEq Pty] [∀ i, Fintype (OutX i)]
    {W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ} (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) (x : ∀ i : Pty, OutX i) :
    trace (W * jointChoiTranspose fun i ↦ inst i (x i)) = (bloProb W inst x : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp
    (CStarMatrix.trace_mul_nonneg hW.1 (jointChoiTranspose_nonneg _))).2.symm
/-- Every valid process matrix induces a normalized probability distribution `bloProb W inst`
(`gencyclic.tex:1994`). -/
theorem IsValidProcessMatrix.isProbDist_bloProb [DecidableEq Pty] [∀ i, Fintype (OutX i)]
    {W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ} (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    ProbabilityTheory.IsProbDist (bloProb W inst) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ (Complex.nonneg_iff.mp
    (CStarMatrix.trace_mul_nonneg hW.1 (jointChoiTranspose_nonneg _))).1, ?_⟩
  have hsum : (∑ x : (∀ i, OutX i), (bloProb W inst x : ℂ)) = 1 := by
    simp_rw [← hW.trace_eq_ofReal_bloProb inst]
    rw [← trace_sum, ← mul_sum, sum_jointChoiTranspose_instrument]
    exact hW.2 fun i ↦ (inst i).totalChannel
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hsum)
/-- Any state-replacement environment channel `QuantumChannel.replace ρ hρ` defines a valid
process matrix via `choiOp1`. -/
theorem isValidProcessMatrix_choiOp1_replace [DecidableEq Pty] [∀ i, DecidableEq (OutB i)]
    {ρ : CStarMatrix (∀ i, InB i) (∀ i, InB i) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    IsValidProcessMatrix
      (choiOp1 (QuantumChannel.replace (n := ∀ i, OutB i) ρ hρ).toCP.toLinearMap) := by
  refine ⟨choiOp1_nonneg _, fun Φ ↦ ?_⟩
  have hchoi (aIn aIn' : ∀ i, InB i) (aOut aOut' : ∀ i, OutB i) :
      choiOp1 (QuantumChannel.replace (n := ∀ i, OutB i) ρ hρ).toCP.toLinearMap
        (aIn, aOut) (aIn', aOut') = (if aOut = aOut' then (1 : ℂ) else 0) * ρ aIn aIn' := by
    rw [choiOp1_apply]; change QuantumChannel.replace (n := ∀ i, OutB i) ρ hρ _ aIn aIn' = _
    rw [QuantumChannel.replace_apply, trace_stdBasis, CStarMatrix.smul_apply, smul_eq_mul]
  change (∑ p : ProcIdx InB OutB, ∑ p' : ProcIdx InB OutB,
    choiOp1 (QuantumChannel.replace (n := ∀ i, OutB i) ρ hρ).toCP.toLinearMap p p' *
      jointChoiTranspose (fun i ↦ (Φ i).toCP) p' p) = 1
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hchoi, jointChoiTranspose_apply]
  have h1 (aIn : ∀ i, InB i) :
      (∑ aOut : ∀ i, OutB i, ∑ aIn' : ∀ i, InB i, ∑ aOut' : ∀ i, OutB i,
        ((if aOut = aOut' then (1 : ℂ) else 0) * ρ aIn aIn') *
          ∏ i, (Φ i).toCP (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i)) =
      ∑ aIn' : ∀ i, InB i, ρ aIn aIn' * ∑ aOut : ∀ i, OutB i,
        ∏ i, Φ i (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut i) := by
    trans ∑ aOut : ∀ i, OutB i, ∑ aIn' : ∀ i, InB i, ρ aIn aIn' *
        ∏ i, Φ i (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut i)
    · refine sum_congr rfl fun aOut _ ↦ sum_congr rfl fun aIn' _ ↦ ?_
      rw [Fintype.sum_eq_single aOut fun _ hne ↦ by rw [ite_eq_right (Ne.symm hne)]; ring,
        ite_eq_left rfl, one_mul]; rfl
    · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  have hprod (aIn aIn' : ∀ i, InB i) :
      (∑ aOut : ∀ i, OutB i, ∏ i, Φ i (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut i)) =
        if aIn = aIn' then 1 else 0 := by
    rw [← Fintype.prod_sum fun i b ↦ Φ i (stdBasis (aIn i) (aIn' i)) b b]
    have htr (i : Pty) : (∑ b : OutB i, Φ i (stdBasis (aIn i) (aIn' i)) b b) =
        if aIn i = aIn' i then 1 else 0 := by
      change trace (Φ i (stdBasis (aIn i) (aIn' i))) = _
      rw [(Φ i).trace_map, trace_stdBasis]
    simp_rw [htr]; by_cases hEq : aIn = aIn'
    · subst hEq; simp
    · rw [ite_eq_right hEq]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hEq
      exact prod_eq_zero (mem_univ i₀) (by simp [hi₀])
  simp_rw [h1, hprod]
  have hdiag : (∑ aIn, ∑ aIn', ρ aIn aIn' * if aIn = aIn' then (1 : ℂ) else 0) = trace ρ := by
    rw [trace_def]; refine sum_congr rfl fun aIn _ ↦ ?_
    rw [Fintype.sum_eq_single aIn fun _ hne ↦ by rw [ite_eq_right (Ne.symm hne), mul_zero],
      ite_eq_left rfl, mul_one]; rfl
  exact hdiag.trans hρ.trace_eq_one
end ProcessDefs
lemma pairwise_commute {α β : Type*} [Mul β] (s : Finset α) (f : α → β)
    (h : ∀ i j, Commute (f i) (f j)) : (↑s : Set α).Pairwise (Function.onFun Commute f) :=
  fun i _ j _ _ ↦ h i j
/-- Parent index carrier $\{k \in \mathrm{Pty} \mid G.\mathrm{Adj}\;k\;i\}$. -/
@[ext] structure ParentOf {Pty : Type*} (G : Digraph Pty) (i : Pty) where
  /-- Underlying parent party index. -/ party : Pty
  /-- Directed edge witness `G.Adj party i`. -/ adj : G.Adj party i
instance instFintypeParentOf {Pty : Type*} [Finite Pty] (G : Digraph Pty) (i : Pty) :
    Fintype (ParentOf G i) :=
  have : Finite {k : Pty // G.Adj k i} := Subtype.finite
  have : Finite (ParentOf G i) := Finite.of_equiv {k : Pty // G.Adj k i}
    ⟨fun k ↦ ⟨k.1, k.2⟩, fun k ↦ ⟨k.1, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  Fintype.ofFinite _
instance instDecidableEqParentOf {Pty : Type*} (G : Digraph Pty) (i : Pty) :
    DecidableEq (ParentOf G i) := Classical.decEq _
/-- Embedded factor $\sigma_{A_i \mid \mathrm{Pa}(A_i)} \otimes I$. -/
def bloFactor {Pty : Type*} [Fintype Pty] (G : Digraph Pty)
    {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)] (i : Pty)
    (σ : QuantumChannel (∀ k : ParentOf G i, OutB k.party) (InB i)) :
    CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ :=
  ofMatrix (Matrix.of fun p p' ↦
    @ite _ ((∀ j, j ≠ i → p.1 j = p'.1 j) ∧ (∀ k, ¬ G.Adj k i → p.2 k = p'.2 k))
      (Classical.propDecidable _)
      (σ (stdBasis (fun k ↦ p.2 k.party) (fun k ↦ p'.2 k.party)) (p.1 i) (p'.1 i)) 0)
theorem bloFactor_apply {Pty : Type*} [Fintype Pty] (G : Digraph Pty)
    {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)] (i : Pty)
    (σ : QuantumChannel (∀ k : ParentOf G i, OutB k.party) (InB i))
    (p p' : ProcIdx InB OutB) : bloFactor G i σ p p' =
      @ite _ ((∀ j, j ≠ i → p.1 j = p'.1 j) ∧ (∀ k, ¬ G.Adj k i → p.2 k = p'.2 k))
        (Classical.propDecidable _)
        (σ (stdBasis (fun k ↦ p.2 k.party) (fun k ↦ p'.2 k.party)) (p.1 i) (p'.1 i)) 0 := rfl
/-- **Definition 19**: a Barrett–Lorenz–Oreshkov quantum causal model. -/
structure BLOQCM {Pty : Type*} [Fintype Pty] [DecidableEq Pty] (G : Digraph Pty)
    (InB OutB : Pty → Type*) [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)] where
  /-- Internal quantum channel $\sigma_{A_i \mid \mathrm{Pa}(A_i)}$ for each party `i`. -/
  chan : ∀ i : Pty, QuantumChannel (∀ k : ParentOf G i, OutB k.party) (InB i)
  /-- Pairwise commutativity $[\sigma_{A_i|\mathrm{Pa}(A_i)}, \sigma_{A_j|\mathrm{Pa}(A_j)}] = 0$.
  -/
  comm : ∀ i j : Pty, Commute (bloFactor G i (chan i)) (bloFactor G j (chan j))
  /-- Validity of the full process operator $\prod_{i=1}^N \sigma_{A_i|\mathrm{Pa}(A_i)}$. -/
  valid : IsValidProcessMatrix (Finset.univ.noncommProd (fun i ↦ bloFactor G i (chan i))
    (pairwise_commute Finset.univ (fun i ↦ bloFactor G i (chan i)) comm))
/-- Process matrix $\sigma^{A_1,\dots,A_N} = \prod_i \sigma_{A_i|\mathrm{Pa}(A_i)}$ of a `BLOQCM`.
-/
def BLOQCM.processMatrix {Pty : Type*} [Fintype Pty] [DecidableEq Pty] {G : Digraph Pty}
    {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)] (M : BLOQCM G InB OutB) :
    CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ :=
  Finset.univ.noncommProd (fun i ↦ bloFactor G i (M.chan i))
    (pairwise_commute Finset.univ (fun i ↦ bloFactor G i (M.chan i)) M.comm)
/-- A *quantum causal description* (`gencyclic.tex:2036`) consists of a directed graph, local
quantum-channel mechanisms at its vertices, and an observed outcome probability rule. -/
structure QuantumCausalDescription where
  /-- Vertex carrier of the causal structure. -/ V : Type*
  /-- Underlying directed causal graph. -/ graph : Digraph V
  /-- Input basis type of the causal mechanism at each vertex `v`. -/ MechIn : V → Type*
  /-- Output basis type of the causal mechanism at each vertex `v`. -/ MechOut : V → Type*
  /-- Fintype instance for `MechIn v`. -/
  [mechInFintype : ∀ v, Fintype (MechIn v)]
  /-- Fintype instance for `MechOut v`. -/
  [mechOutFintype : ∀ v, Fintype (MechOut v)]
  /-- Quantum channel assigned to each vertex `v`. -/
  mechanism : ∀ v : V, QuantumChannel (MechIn v) (MechOut v)
  /-- Observed joint outcome alphabet. -/ Outcome : Type*
  /-- Probability rule assigning observed outcome probabilities. -/ prob : Outcome → ℝ
scoped[Papers.arxiv_2502_04168] attribute [instance] QuantumCausalDescription.mechInFintype
  QuantumCausalDescription.mechOutFintype
/-- **Definition 20**: faithfulness of a mapping from `D₁` to
`D₂` along vertex embedding `ι` and observed-outcome identification `eObs`. -/
def IsFaithfulMapping (D₁ D₂ : QuantumCausalDescription) (ι : D₁.V → D₂.V)
    (eObs : D₂.Outcome ≃ D₁.Outcome) : Prop :=
  (Function.Injective ι ∧ ∀ v : D₁.V, ∃ (eIn : D₁.MechIn v ≃ D₂.MechIn (ι v))
    (eOut : D₁.MechOut v ≃ D₂.MechOut (ι v)),
    reindexCP eIn eOut (D₁.mechanism v).toCP = (D₂.mechanism (ι v)).toCP) ∧
  (∀ u v : D₁.V, ¬ Relation.TransGen D₁.graph.Adj u v →
    ¬ Relation.TransGen D₂.graph.Adj (ι u) (ι v)) ∧
  (∀ y : D₂.Outcome, D₂.prob y = D₁.prob (eObs y))
theorem isFaithfulMapping_def (D₁ D₂ : QuantumCausalDescription) (ι : D₁.V → D₂.V)
    (eObs : D₂.Outcome ≃ D₁.Outcome) : IsFaithfulMapping D₁ D₂ ι eObs =
      ((Function.Injective ι ∧ ∀ v : D₁.V, ∃ (eIn : D₁.MechIn v ≃ D₂.MechIn (ι v))
        (eOut : D₁.MechOut v ≃ D₂.MechOut (ι v)),
        reindexCP eIn eOut (D₁.mechanism v).toCP = (D₂.mechanism (ι v)).toCP) ∧
      (∀ u v : D₁.V, ¬ Relation.TransGen D₁.graph.Adj u v →
        ¬ Relation.TransGen D₂.graph.Adj (ι u) (ι v)) ∧
      (∀ y : D₂.Outcome, D₂.prob y = D₁.prob (eObs y))) := rfl
/-- Package any `CausalModel CG` as a `QuantumCausalDescription` (`gencyclic.tex:2036`). -/
def CausalModel.toQuantumCausalDescription {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed] :
    QuantumCausalDescription where
  V := V; graph := CG.graph
  MechIn v := EdgeConfig CM.EdgeBasis (inEdges CG.graph v)
  MechOut v := EdgeConfig CM.EdgeBasis (outEdges CG.graph v)
  mechanism := CM.totalVertexChannel; Outcome := CM.JointOutcome; prob := CM.cyclicProb
theorem CausalModel.toQuantumCausalDescription_def {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed] :
    CM.toQuantumCausalDescription =
      { V := V, graph := CG.graph,
        MechIn := fun v ↦ EdgeConfig CM.EdgeBasis (inEdges CG.graph v),
        MechOut := fun v ↦ EdgeConfig CM.EdgeBasis (outEdges CG.graph v),
        mechanism := CM.totalVertexChannel, Outcome := CM.JointOutcome,
        prob := CM.cyclicProb } := rfl
/-- Outcome branch CP map $X \mapsto \mathcal{M}_x(X) \otimes |x\rangle\langle x|$ of an
instrument. -/
def dilatedInstrumentBranch {InB OutB Ω : Type*} [Fintype InB] [Fintype OutB]
    [Fintype Ω] [DecidableEq Ω] (I : QuantumInstrument InB OutB Ω) (x : Ω) :
    CStarMatrix InB InB ℂ →CP CStarMatrix (OutB × Ω) (OutB × Ω) ℂ :=
  ((I x).kronecker (QuantumChannel.replace (n := Unit) (stdBasis x x)
    (isDensityMatrix_pure_stdBasis x)).toCP).comp (reindexOpCP (Equiv.prodPUnit InB).symm)
private lemma dilatedInstrumentBranch_eq {InB OutB Ω : Type*} [Fintype InB] [Fintype OutB]
    [Fintype Ω] [DecidableEq Ω] (I : QuantumInstrument InB OutB Ω) (x : Ω)
    (ρ : CStarMatrix InB InB ℂ) :
    dilatedInstrumentBranch I x ρ = kroneckerOp (I x ρ) (stdBasis x x) := by
  have h1 : reindexOpCP (Equiv.prodPUnit InB).symm ρ =
      ofMatrix (ofMatrix.symm ρ ⊗ₖ (1 : Matrix PUnit PUnit ℂ)) := by
    ext ⟨a, u⟩ ⟨a', u'⟩
    rw [reindexOpCP_apply, reindexOp_apply, Equiv.symm_symm, ofMatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ofMatrix_symm_apply]; simp
  change ((I x).kronecker _) (reindexOpCP (Equiv.prodPUnit InB).symm ρ) = _
  rw [h1, CompletelyPositiveMap.kronecker_ofMatrix_kronecker, ofMatrix.apply_symm_apply]
  ext ⟨b, y⟩ ⟨b', y'⟩
  change ofMatrix ((ofMatrix.symm (I x ρ)) ⊗ₖ
    (ofMatrix.symm (QuantumChannel.replace (stdBasis x x) _ 1))) (b, y) (b', y') = _
  rw [QuantumChannel.replace_apply, CStarMatrix.trace_one, Fintype.card_unique, Nat.cast_one,
    one_smul]; rfl
/-- Dilated CPTP channel $\tilde{\mathcal{M}}(\rho) = \sum_x \mathcal{M}_x(\rho) \otimes
|x\rangle\langle x|$ of a quantum instrument (`gencyclic.tex:2076`). -/
def dilatedInstrumentChannel {InB OutB Ω : Type*} [Fintype InB] [Fintype OutB] [Fintype Ω]
    [DecidableEq Ω] (I : QuantumInstrument InB OutB Ω) : QuantumChannel InB (OutB × Ω) :=
  ⟨CompletelyPositiveMap.sumCP Finset.univ (fun x ↦ dilatedInstrumentBranch I x), fun ρ ↦ by
    change trace (CompletelyPositiveMap.sumCP Finset.univ
      (fun x ↦ dilatedInstrumentBranch I x) ρ) = _
    rw [CompletelyPositiveMap.sumCP_apply, trace_sum]
    have htr (x : Ω) : trace (dilatedInstrumentBranch I x ρ) = trace (I x ρ) := by
      rw [dilatedInstrumentBranch_eq, trace_def, Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag_apply, ofMatrix_symm_apply, kroneckerOp_apply, stdBasis_apply]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_eq_single x fun _ hy ↦ by simp [Ne.symm hy]]; simp
    simp_rw [htr, ← trace_sum, ← I.totalChannel_apply, I.totalChannel.trace_map]⟩
@[simp, grind =] theorem dilatedInstrumentChannel_apply {InB OutB Ω : Type*} [Fintype InB]
    [Fintype OutB] [Fintype Ω] [DecidableEq Ω] (I : QuantumInstrument InB OutB Ω)
    (ρ : CStarMatrix InB InB ℂ) (bx bx' : OutB × Ω) :
    dilatedInstrumentChannel I ρ bx bx' =
      if bx.2 = bx'.2 then I bx.2 ρ bx.1 bx'.1 else 0 := by
  change CompletelyPositiveMap.sumCP Finset.univ (fun x ↦ dilatedInstrumentBranch I x) ρ bx bx' = _
  rw [CompletelyPositiveMap.sumCP_apply, CStarMatrix.sum_apply]
  simp_rw [dilatedInstrumentBranch_eq, kroneckerOp_apply, stdBasis_apply]
  by_cases hEq : bx.2 = bx'.2
  · rw [ite_eq_left hEq, Fintype.sum_eq_single bx.2 fun _ hx ↦ by simp [hx]]; simp [hEq]
  · rw [ite_eq_right hEq]; exact sum_eq_zero fun x _ ↦ by
      by_cases hx : x = bx.2
      · subst hx; simp [hEq]
      · simp [hx]
/-- Collect outgoing wire coordinates into the incoming configuration at party `i`. -/
def bloInCfg {Pty : Type*} {G : Digraph Pty} {EdgeBasis : G.arcSet → Type*}
    (aOut : ∀ k : Pty, EdgeConfig EdgeBasis (outEdges G k)) (i : Pty) :
    EdgeConfig EdgeBasis (inEdges G i) :=
  ⟨fun e ↦ (aOut e.1.1.1).coord ⟨e.1, mem_outEdges_iff.mpr rfl⟩⟩
@[simp] theorem bloInCfg_coord {Pty : Type*} {G : Digraph Pty} {EdgeBasis : G.arcSet → Type*}
    (aOut : ∀ k : Pty, EdgeConfig EdgeBasis (outEdges G k)) (i : Pty) (e : inEdges G i) :
    (bloInCfg aOut i).coord e = (aOut e.1.1.1).coord ⟨e.1, mem_outEdges_iff.mpr rfl⟩ := rfl
/-- Partial support preservation condition across `Sᶜ` on joint process basis indices. -/
def bloSubCond {Pty : Type*} {G : Digraph Pty} {EdgeBasis : G.arcSet → Type*}
    {InB : Pty → Type*} (S : Finset Pty)
    (p p' : ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) : Prop :=
  (∀ j, j ∉ S → p.1 j = p'.1 j) ∧ ∀ e : G.arcSet, e.1.2 ∉ S →
    (p.2 e.1.1).coord ⟨e, mem_outEdges_iff.mpr rfl⟩ =
      (p'.2 e.1.1).coord ⟨e, mem_outEdges_iff.mpr rfl⟩
section BLOTensorFactors
variable {Pty : Type*} [Fintype Pty] {G : Digraph Pty}
  {EdgeBasis : G.arcSet → Type*} [∀ e, Fintype (EdgeBasis e)] {InB : Pty → Type*}
  [∀ i, Fintype (InB i)]
/-- Partial product of embedded tensor-restricted BLO factors over `S : Finset Pty`. -/
def bloTensorSubProd (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i))
    (S : Finset Pty) : CStarMatrix (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k))
      (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) ℂ :=
  ofMatrix (Matrix.of fun p p' ↦ @ite _ (bloSubCond S p p') (Classical.propDecidable _)
    (∏ i ∈ S, chan i (stdBasis (bloInCfg p.2 i) (bloInCfg p'.2 i)) (p.1 i) (p'.1 i)) 0)
theorem bloTensorSubProd_apply
    (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i))
    (S : Finset Pty) (p p' : ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) :
    bloTensorSubProd chan S p p' = @ite _ (bloSubCond S p p') (Classical.propDecidable _)
      (∏ i ∈ S, chan i (stdBasis (bloInCfg p.2 i) (bloInCfg p'.2 i)) (p.1 i) (p'.1 i)) 0 := rfl
/-- Embedded single-party factor $\sigma_{A_i \mid \mathrm{Pa}(A_i)} \otimes I$ of a
tensor-restricted BLO model. -/
def bloTensorFactor (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i))
    (i : Pty) : CStarMatrix (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k))
      (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) ℂ :=
  bloTensorSubProd chan {i}
private lemma bloTensorSubProd_empty [∀ i, DecidableEq (InB i)]
    (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i)) :
    bloTensorSubProd chan ∅ = 1 := by
  classical
  ext ⟨aIn, aOut⟩ ⟨aIn', aOut'⟩; rw [bloTensorSubProd_apply, CStarMatrix.one_apply]
  have hiff : bloSubCond (∅ : Finset Pty) (aIn, aOut) (aIn', aOut') ↔
      (aIn, aOut) = (aIn', aOut') := by
    refine ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (funext fun j ↦ h1 j (Finset.notMem_empty j))
      (funext fun k ↦ ?_), fun h ↦ by cases h; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
    ext ⟨e, he⟩; cases mem_outEdges_iff.mp he; exact h2 e (Finset.notMem_empty _)
  by_cases hEq : (aIn, aOut) = (aIn', aOut')
  · rw [@ite_eq_left _ (Classical.propDecidable _) (hiff.mpr hEq), ite_eq_left hEq,
      Finset.prod_empty]
  · rw [@ite_eq_right _ (Classical.propDecidable _) (mt hiff.mp hEq), ite_eq_right hEq]
/-- Disjoint subsets of tensor-restricted BLO factors multiply by set union. -/
theorem bloTensorSubProd_mul_of_disjoint [DecidableEq Pty]
    (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i))
    {S T : Finset Pty} (hdj : Disjoint S T) :
    bloTensorSubProd chan S * bloTensorSubProd chan T = bloTensorSubProd chan (S ∪ T) := by
  classical
  ext ⟨aIn, aOut⟩ ⟨aIn', aOut'⟩
  rw [CStarMatrix.mul_apply, bloTensorSubProd_apply]; simp_rw [bloTensorSubProd_apply]
  by_cases hST : bloSubCond (S ∪ T) (aIn, aOut) (aIn', aOut')
  · rw [@ite_eq_left _ (Classical.propDecidable _) hST]
    let mIn : ∀ j : Pty, InB j := fun j ↦ if j ∈ S then aIn' j else aIn j
    let mOut : ∀ k : Pty, EdgeConfig EdgeBasis (outEdges G k) := fun k ↦
      ⟨fun e ↦ if e.1.1.2 ∈ S then (aOut' k).coord e else (aOut k).coord e⟩
    rw [Fintype.sum_eq_single (mIn, mOut)]
    · have hL : bloSubCond S (aIn, aOut) (mIn, mOut) :=
        ⟨fun j hj ↦ by simp [mIn, hj], fun e he ↦ by simp [mOut, he]⟩
      have hR : bloSubCond T (mIn, mOut) (aIn', aOut') := by
        refine ⟨fun j hj ↦ ?_, fun e he ↦ ?_⟩
        · dsimp only [mIn]; split_ifs with hjS
          · rfl
          · exact hST.1 j (Finset.notMem_union.mpr ⟨hjS, hj⟩)
        · dsimp only [mOut, EdgeConfig.coord]; split_ifs with heS
          · rfl
          · exact hST.2 e (Finset.notMem_union.mpr ⟨heS, he⟩)
      rw [@ite_eq_left _ (Classical.propDecidable _) hL,
        @ite_eq_left _ (Classical.propDecidable _) hR]
      let f : Pty → ℂ := fun i ↦
        chan i (stdBasis (bloInCfg aOut i) (bloInCfg aOut' i)) (aIn i) (aIn' i)
      trans (∏ i ∈ S, f i) * ∏ i ∈ T, f i
      · congr 1 <;> refine prod_congr rfl fun i hi ↦ ?_
        · have hmCfg : bloInCfg mOut i = bloInCfg aOut' i := by
            ext ⟨e, he⟩; simp [bloInCfg, mOut, mem_inEdges_iff.mp he, hi]
          have hmIn : mIn i = aIn' i := ite_eq_left hi
          change chan i (stdBasis (bloInCfg aOut i) (bloInCfg mOut i)) (aIn i) (mIn i) = f i
          rw [hmIn, hmCfg]
        · have hniS : i ∉ S := Finset.disjoint_right.mp hdj hi
          have hmCfg : bloInCfg mOut i = bloInCfg aOut i := by
            ext ⟨e, he⟩; simp [bloInCfg, mOut, mem_inEdges_iff.mp he, hniS]
          have hmIn : mIn i = aIn i := ite_eq_right hniS
          change chan i (stdBasis (bloInCfg mOut i) (bloInCfg aOut' i)) (mIn i) (aIn' i) = f i
          rw [hmIn, hmCfg]
      · exact (Finset.prod_union hdj).symm
    · rintro ⟨xIn, xOut⟩ hne; by_cases hL : bloSubCond S (aIn, aOut) (xIn, xOut)
      · have hR : ¬ bloSubCond T (xIn, xOut) (aIn', aOut') := fun hR ↦ by
          apply hne; refine Prod.ext (funext fun j ↦ ?_) (funext fun k ↦ ?_)
          · by_cases hjS : j ∈ S
            · exact (hR.1 j (Finset.disjoint_left.mp hdj hjS)).trans (ite_eq_left hjS).symm
            · exact (hL.1 j hjS).symm.trans (ite_eq_right hjS).symm
          · ext ⟨e, he⟩; cases mem_outEdges_iff.mp he; dsimp only [mOut]
            by_cases heS : e.1.2 ∈ S
            · exact (hR.2 e (Finset.disjoint_left.mp hdj heS)).trans (ite_eq_left heS).symm
            · exact (hL.2 e heS).symm.trans (ite_eq_right heS).symm
        rw [@ite_eq_right _ (Classical.propDecidable _) hR, mul_zero]
      · rw [@ite_eq_right _ (Classical.propDecidable _) hL, zero_mul]
  · rw [@ite_eq_right _ (Classical.propDecidable _) hST]
    refine sum_eq_zero fun ⟨xIn, xOut⟩ _ ↦ ?_
    by_cases hL : bloSubCond S (aIn, aOut) (xIn, xOut)
    · have hR : ¬ bloSubCond T (xIn, xOut) (aIn', aOut') := fun hR ↦ hST
        ⟨fun j hj ↦ (hL.1 j (Finset.notMem_union.mp hj).1).trans
          (hR.1 j (Finset.notMem_union.mp hj).2),
         fun e he ↦ (hL.2 e (Finset.notMem_union.mp he).1).trans
          (hR.2 e (Finset.notMem_union.mp he).2)⟩
      rw [@ite_eq_right _ (Classical.propDecidable _) hR, mul_zero]
    · rw [@ite_eq_right _ (Classical.propDecidable _) hL, zero_mul]
/-- Automatic pairwise commutativity of embedded factors in any tensor-restricted BLO model
(`gencyclic.tex:2061`). -/
theorem commute_bloTensorFactor [DecidableEq Pty]
    (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i)) (i j : Pty) :
    Commute (bloTensorFactor chan i) (bloTensorFactor chan j) := by
  by_cases hij : i = j
  · subst hij; rfl
  · change bloTensorSubProd chan {i} * bloTensorSubProd chan {j} =
      bloTensorSubProd chan {j} * bloTensorSubProd chan {i}
    rw [bloTensorSubProd_mul_of_disjoint chan (Finset.disjoint_singleton.mpr hij),
      bloTensorSubProd_mul_of_disjoint chan (Finset.disjoint_singleton.mpr (Ne.symm hij)),
      Finset.union_comm]
theorem noncommProd_bloTensorFactor [DecidableEq Pty] [∀ i, DecidableEq (InB i)]
    (chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i))
    (S : Finset Pty) : S.noncommProd (bloTensorFactor chan)
      (pairwise_commute S (bloTensorFactor chan) (commute_bloTensorFactor chan)) =
      bloTensorSubProd chan S := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact (bloTensorSubProd_empty chan).symm
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons, ih]
    change bloTensorSubProd chan {a} * bloTensorSubProd chan s =
      bloTensorSubProd chan (Finset.cons a s ha)
    rw [bloTensorSubProd_mul_of_disjoint chan (Finset.disjoint_singleton_left.mpr ha),
      Finset.cons_eq_insert, Finset.singleton_union]
end BLOTensorFactors
/-- **Definition 21**: a tensor-restricted BLO quantum causal model. -/
structure BLOQCMTensor {Pty : Type*} [Fintype Pty] [DecidableEq Pty] (G : Digraph Pty)
    (EdgeBasis : G.arcSet → Type*) [∀ e, Fintype (EdgeBasis e)] [∀ e, DecidableEq (EdgeBasis e)]
    [∀ e, Nonempty (EdgeBasis e)] (InB : Pty → Type*) [∀ i, Fintype (InB i)]
    [∀ i, DecidableEq (InB i)] [∀ i, Nonempty (InB i)] where
  /-- Internal quantum channel $\sigma_{A_i \mid \mathrm{Pa}(A_i)}$ for each party `i`. -/
  chan : ∀ i : Pty, QuantumChannel (EdgeConfig EdgeBasis (inEdges G i)) (InB i)
  /-- Validity of the product process operator $\prod_i \sigma_{A_i \mid \mathrm{Pa}(A_i)}$. -/
  valid : IsValidProcessMatrix (Finset.univ.noncommProd (bloTensorFactor chan)
    (pairwise_commute Finset.univ (bloTensorFactor chan) (commute_bloTensorFactor chan)))
section BLOQCMTensorAPI
variable {Pty : Type*} [Fintype Pty] [DecidableEq Pty] {G : Digraph Pty}
  {EdgeBasis : G.arcSet → Type*} [∀ e, Fintype (EdgeBasis e)] [∀ e, DecidableEq (EdgeBasis e)]
  [∀ e, Nonempty (EdgeBasis e)] {InB : Pty → Type*} [∀ i, Fintype (InB i)]
  [∀ i, DecidableEq (InB i)] [∀ i, Nonempty (InB i)] (M : BLOQCMTensor G EdgeBasis InB)
/-- Embedded single-party operator of `M`. -/
def BLOQCMTensor.embedFactor (i : Pty) :
    CStarMatrix (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k))
      (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) ℂ := bloTensorFactor M.chan i
/-- Pairwise commutation of `M.embedFactor` (`gencyclic.tex:2061`). -/
theorem BLOQCMTensor.commute_embedFactor (i j : Pty) :
    Commute (M.embedFactor i) (M.embedFactor j) := commute_bloTensorFactor M.chan i j
/-- Full process operator $\sigma^{A_1,\dots,A_N} = \prod_i \sigma_{A_i|\mathrm{Pa}(A_i)}$ of `M`.
-/
def BLOQCMTensor.processMatrix :
    CStarMatrix (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k))
      (ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) ℂ :=
  Finset.univ.noncommProd (bloTensorFactor M.chan)
    (pairwise_commute Finset.univ (bloTensorFactor M.chan) (commute_bloTensorFactor M.chan))
@[simp] theorem BLOQCMTensor.processMatrix_apply
    (p p' : ProcIdx InB fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) : M.processMatrix p p' =
      ∏ i : Pty, M.chan i (stdBasis (bloInCfg p.2 i) (bloInCfg p'.2 i)) (p.1 i) (p'.1 i) := by
  change (Finset.univ.noncommProd (bloTensorFactor M.chan) _) p p' = _
  rw [noncommProd_bloTensorFactor, bloTensorSubProd_apply,
    @ite_eq_left _ (Classical.propDecidable _)
      ⟨fun _ h ↦ absurd (mem_univ _) h, fun _ h ↦ absurd (mem_univ _) h⟩]
/-- Canonical arc `(k.party, i)` corresponding to `k : ParentOf G i`. -/
abbrev bloParentArc (i : Pty) (k : ParentOf G i) : G.arcSet := ⟨(k.party, i), k.adj⟩
/-- Equivalence splitting parent outgoing wire configurations into incoming wires at `i` and
sibling outgoing wires. -/
def bloParentEquiv (EdgeBasis : G.arcSet → Type*) (i : Pty) :
    (∀ k : ParentOf G i, EdgeConfig EdgeBasis (outEdges G k.party)) ≃
      EdgeConfig EdgeBasis (inEdges G i) ×
        (∀ k : ParentOf G i, EdgeConfig EdgeBasis (outEdges G k.party \ {bloParentArc i k})) where
  toFun f :=
    (⟨fun ⟨⟨⟨u, v⟩, huv⟩, he⟩ ↦ (f ⟨u, (mem_inEdges_iff.mp he) ▸ huv⟩).coord
      ⟨⟨(u, v), huv⟩, mem_outEdges_iff.mpr rfl⟩⟩, fun k ↦ (f k).restrict Set.sdiff_subset)
  invFun q k :=
    ⟨fun e ↦ @dite _ (e.1 = bloParentArc i k) (Classical.propDecidable _)
      (fun hEq ↦ cast (congrArg EdgeBasis hEq.symm)
        (q.1.coord ⟨bloParentArc i k, mem_inEdges_iff.mpr rfl⟩))
      (fun hNe ↦ (q.2 k).coord ⟨e.1, e.2, hNe⟩)⟩
  left_inv f := by
    funext ⟨k, hk⟩; ext ⟨⟨⟨u, v⟩, huv⟩, he⟩
    have hku : u = k := mem_outEdges_iff.mp he; subst hku; dsimp only
    by_cases hEq : (⟨(u, v), huv⟩ : G.arcSet) = bloParentArc i ⟨u, hk⟩
    · rw [@dite_eq_left _ (Classical.propDecidable _) hEq]; cases Subtype.ext_iff.mp hEq; rfl
    · rw [@dite_eq_right _ (Classical.propDecidable _) hEq]; rfl
  right_inv q := Prod.ext
    (by ext ⟨⟨⟨u, v⟩, huv⟩, he⟩; have hvi : v = i := mem_inEdges_iff.mp he; subst hvi
        dsimp only; rw [@dite_eq_left _ (Classical.propDecidable _) rfl]; rfl)
    (by funext k; ext ⟨e, he1, he2⟩; dsimp only [EdgeConfig.restrict_coord]
        rw [@dite_eq_right _ (Classical.propDecidable _) (Set.notMem_singleton_iff.mp he2)])
/-- Projection channel from $\bigotimes_{k \in \mathrm{Pa}(i)} \mathcal{H}_{A_k^{\mathrm{out}}}$
onto $\bigotimes_{k \in \mathrm{Pa}(i)} \mathcal{H}_{A_{ki}^{\mathrm{out}}}$ tracing out
remaining outgoing wires. -/
def bloParentProjChannel (i : Pty) :
    QuantumChannel (∀ k : ParentOf G i, EdgeConfig EdgeBasis (outEdges G k.party))
      (EdgeConfig EdgeBasis (inEdges G i)) :=
  QuantumChannel.mk
    ((QuantumChannel.partialTraceRight (EdgeConfig EdgeBasis (inEdges G i)) _).toCP.comp
      (reindexOpCP (bloParentEquiv EdgeBasis i)))
    ((QuantumChannel.partialTraceRight _ _).isTracePreserving.comp
      (isTracePreserving_reindexOpCP _))
omit [∀ e, DecidableEq (EdgeBasis e)] [∀ e, Nonempty (EdgeBasis e)] in
@[simp] theorem bloParentProjChannel_apply (i : Pty)
    (X : CStarMatrix (∀ k : ParentOf G i, EdgeConfig EdgeBasis (outEdges G k.party))
      (∀ k : ParentOf G i, EdgeConfig EdgeBasis (outEdges G k.party)) ℂ) :
    bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) i X =
      partialTraceRightCP (EdgeConfig EdgeBasis (inEdges G i)) _
        (reindexOp (bloParentEquiv EdgeBasis i) X) := rfl
private lemma bloFactor_comp_bloParentProjChannel_eq (l : Pty) :
    bloFactor G l ((M.chan l).comp (bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) l)) =
      bloTensorFactor M.chan l := by
  classical
  ext ⟨aIn, aOut⟩ ⟨aIn', aOut'⟩; rw [bloFactor_apply]
  change _ = bloTensorSubProd M.chan {l} (aIn, aOut) (aIn', aOut'); rw [bloTensorSubProd_apply]
  let cond1 : Prop := (∀ q, q ≠ l → aIn q = aIn' q) ∧ ∀ k, ¬ G.Adj k l → aOut k = aOut' k
  by_cases h2 : bloSubCond {l} (aIn, aOut) (aIn', aOut')
  · have h1 : cond1 := ⟨fun q hq ↦ h2.1 q (Finset.notMem_singleton.mpr hq), fun k hnk ↦ by
      ext ⟨e, he⟩; cases mem_outEdges_iff.mp he
      exact h2.2 e (Finset.notMem_singleton.mpr fun hEq ↦ hnk (hEq ▸ e.2))⟩
    rw [@ite_eq_left _ (Classical.propDecidable _) h1,
      @ite_eq_left _ (Classical.propDecidable _) h2, Finset.prod_singleton]
    have hproj : bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) l
        (stdBasis (fun k ↦ aOut k.party) (fun k ↦ aOut' k.party)) =
        stdBasis (bloInCfg aOut l) (bloInCfg aOut' l) := by
      ext b b'; rw [bloParentProjChannel_apply, partialTraceRightCP_apply, reindexOp_stdBasis]
      let r0 : ∀ k : ParentOf G l,
          EdgeConfig EdgeBasis (outEdges G k.party \ {bloParentArc l k}) :=
        fun k ↦ (aOut k.party).restrict Set.sdiff_subset
      have hr0 : (fun k : ParentOf G l ↦ (aOut' k.party).restrict
          (E₁ := outEdges G k.party \ {bloParentArc l k}) Set.sdiff_subset) = r0 := by
        funext k; ext ⟨e, he1, he2⟩
        have hne : e.1.2 ∉ ({l} : Finset Pty) := Finset.notMem_singleton.mpr fun hEq ↦
          (Set.notMem_singleton_iff.mp he2) (Subtype.ext (Prod.ext (mem_outEdges_iff.mp he1) hEq))
        exact (show ∀ u (hu : e.1.1 = u), (aOut' u).coord ⟨e, mem_outEdges_iff.mpr hu⟩ =
            (aOut u).coord ⟨e, mem_outEdges_iff.mpr hu⟩ from by
          rintro u rfl; exact (h2.2 e hne).symm) k.party (mem_outEdges_iff.mp he1)
      have hsnd1 : (bloParentEquiv EdgeBasis l (fun k ↦ aOut k.party)).2 = r0 := rfl
      have hsnd2 : (bloParentEquiv EdgeBasis l (fun k ↦ aOut' k.party)).2 = r0 := hr0
      rw [Fintype.sum_eq_single r0 fun r hr ↦ by
        rw [stdBasis_apply, ite_eq_right]
        exact fun ⟨hL, _⟩ ↦ hr ((congrArg Prod.snd hL).symm.trans hsnd1)]
      have hfst1 : (bloParentEquiv EdgeBasis l (fun k ↦ aOut k.party)).1 = bloInCfg aOut l := rfl
      have hfst2 : (bloParentEquiv EdgeBasis l (fun k ↦ aOut' k.party)).1 = bloInCfg aOut' l := rfl
      simp only [stdBasis_apply, Prod.ext_iff, hfst1, hfst2, hsnd1, hsnd2, and_true]
    change M.chan l (bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) l
      (stdBasis _ _)) (aIn l) (aIn' l) = _; rw [hproj]
  · rw [@ite_eq_right _ (Classical.propDecidable _) h2]; by_cases h1 : cond1
    · rw [@ite_eq_left _ (Classical.propDecidable _) h1]
      change M.chan l (bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) l
        (stdBasis _ _)) (aIn l) (aIn' l) = 0
      have hproj0 : bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) l
          (stdBasis (fun k ↦ aOut k.party) (fun k ↦ aOut' k.party)) = 0 := by
        ext b b'; rw [bloParentProjChannel_apply, partialTraceRightCP_apply, reindexOp_stdBasis]
        refine sum_eq_zero fun r _ ↦ ?_; rw [stdBasis_apply, ite_eq_right]
        rintro ⟨hL, hR⟩; apply h2
        refine ⟨fun q hq ↦ h1.1 q (Finset.notMem_singleton.mp hq), fun e he ↦ ?_⟩
        by_cases hadj : G.Adj e.1.1 l
        · let k : ParentOf G l := ⟨e.1.1, hadj⟩
          have he_diff : e ∈ outEdges G k.party \ {bloParentArc l k} :=
            ⟨mem_outEdges_iff.mpr rfl, Set.notMem_singleton_iff.mpr fun hEq ↦
              (Finset.notMem_singleton.mp he) (congrArg (·.1.2) hEq)⟩
          exact (congrArg (fun p ↦ (p.2 k).coord ⟨e, he_diff⟩) hL).trans
            (congrArg (fun p ↦ (p.2 k).coord ⟨e, he_diff⟩) hR).symm
        · exact congrArg (·.coord ⟨e, mem_outEdges_iff.mpr rfl⟩) (h1.2 e.1.1 hadj)
      rw [hproj0, map_zero, CStarMatrix.zero_apply]
    · rw [@ite_eq_right _ (Classical.propDecidable _) h1]
/-- Every `BLOQCMTensor` induces a general `BLOQCM` (`gencyclic.tex:2062`). -/
def BLOQCMTensor.toBLOQCM : BLOQCM G InB (fun k ↦ EdgeConfig EdgeBasis (outEdges G k)) where
  chan i := (M.chan i).comp (bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) i)
  comm i j := by
    rw [bloFactor_comp_bloParentProjChannel_eq M i, bloFactor_comp_bloParentProjChannel_eq M j]
    exact commute_bloTensorFactor M.chan i j
  valid := by
    let OutB' : Pty → Type _ := fun k ↦ EdgeConfig EdgeBasis (outEdges G k)
    let f : ∀ l : Pty, CStarMatrix (ProcIdx InB OutB') (ProcIdx InB OutB') ℂ := fun l ↦
      bloFactor (OutB := OutB') G l
        ((M.chan l).comp (bloParentProjChannel (G := G) (EdgeBasis := EdgeBasis) l))
    have hcomm : (↑(Finset.univ : Finset Pty) : Set Pty).Pairwise (Function.onFun Commute f) :=
      pairwise_commute Finset.univ f fun i j ↦ by
        simp only [f]
        rw [bloFactor_comp_bloParentProjChannel_eq M i, bloFactor_comp_bloParentProjChannel_eq M j]
        exact commute_bloTensorFactor M.chan i j
    have hprod : Finset.univ.noncommProd f hcomm = M.processMatrix :=
      Finset.noncommProd_congr rfl (fun l _ ↦ bloFactor_comp_bloParentProjChannel_eq M l) hcomm
    exact hprod ▸ M.valid
end BLOQCMTensorAPI
end ProcessAndBLO
/-! ### 3. Faithful Mapping of `BLOQCMTensor` and Generic `(2N + 1)`-Vertex Process Mapping -/
section FaithfulBLOMapping
/-- Extended causal graph vertices (`2N + |nonTriv|`) for mapping `BLOQCMTensor`
(`gencyclic.tex:2071`). -/
inductive BLOMappedVertex (Pty : Type*) (nonTriv : Set Pty) : Type _
  | /-- Laboratory party vertex $A_i$. -/ lab (i : Pty)
  | /-- Internal process-channel vertex $\sigma_j$ for nontrivial-input $j$. -/ sigma (j : nonTriv)
  | /-- Observed classical outcome vertex $X_i$. -/ obs (i : Pty)
section BLOMappedGraph
variable {Pty : Type*} (G : Digraph Pty) (nonTriv : Set Pty)
instance instFiniteBLOMappedVertex [Finite Pty] : Finite (BLOMappedVertex Pty nonTriv) := by
  have : Finite nonTriv := Subtype.finite
  exact Finite.of_equiv (Pty ⊕ nonTriv ⊕ Pty)
    ⟨fun | .inl i => .lab i | .inr (.inl j) => .sigma j | .inr (.inr i) => .obs i,
     fun | .lab i => .inl i | .sigma j => .inr (.inl j) | .obs i => .inr (.inr i),
     fun x ↦ by rcases x with _ | _ | _ <;> rfl, fun x ↦ by cases x <;> rfl⟩
noncomputable instance instFintypeBLOMappedVertex [Finite Pty] :
    Fintype (BLOMappedVertex Pty nonTriv) := Fintype.ofFinite _
noncomputable instance instDecidableEqBLOMappedVertex :
    DecidableEq (BLOMappedVertex Pty nonTriv) := Classical.decEq _
/-- Directed graph $G'$ of the mapped `BLOQCMTensor` (`gencyclic.tex:2071`). -/
def bloMappedDigraph : Digraph (BLOMappedVertex Pty nonTriv) where
  Adj | .lab i, .sigma j => G.Adj i j.1 | .sigma j, .lab i => j.1 = i
      | .lab i, .obs j => i = j | _, _ => False
/-- Condition (b) of Definition 20: path preservation between `G` and `bloMappedDigraph`. -/
theorem bloMappedDigraph_transGen_lab_iff (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv) (i j : Pty) :
    Relation.TransGen (bloMappedDigraph G nonTriv).Adj (.lab i) (.lab j) ↔
      Relation.TransGen G.Adj i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have haux : ∀ {x y : BLOMappedVertex Pty nonTriv},
        Relation.TransGen (bloMappedDigraph G nonTriv).Adj x y →
        (∀ u v, x = .lab u → y = .lab v → Relation.TransGen G.Adj u v) ∧
        (∀ u (q : nonTriv), x = .lab u → y = .sigma q → Relation.TransGen G.Adj u q.1) := by
      intro x y hxy; induction hxy with
      | single ha =>
        refine ⟨fun _ _ hx hy ↦ by subst hx hy; exact ha.elim,
          fun _ _ hx hy ↦ by subst hx hy; exact .single ha⟩
      | @tail z _ _ hzy ih =>
        refine ⟨fun u v hx hy ↦ ?_, fun u q hx hy ↦ ?_⟩
        · subst hy; cases z with
          | lab _ | obs _ => exact hzy.elim
          | sigma r => cases (hzy : r.1 = v); exact ih.2 u r hx rfl
        · subst hy; cases z with
          | sigma _ | obs _ => exact hzy.elim
          | lab w => exact (ih.1 u w hx rfl).tail hzy
    exact (haux h).1 i j rfl rfl
  · induction h with
    | single hij =>
      exact .tail (.single (show (bloMappedDigraph G nonTriv).Adj (.lab _)
        (.sigma ⟨_, hAdj _ _ hij⟩) from hij)) rfl
    | tail _ hkj ih =>
      exact ih.tail (show (bloMappedDigraph G nonTriv).Adj (.lab _) (.sigma ⟨_, hAdj _ _ hkj⟩)
        from hkj) |>.tail rfl
/-- Mapped causal graph $G'$ with observed outcome nodes $\{X_i\}$ and classical arcs $(A_i, X_i)$.
-/
abbrev bloMappedCausalGraph : CausalGraph (BLOMappedVertex Pty nonTriv) :=
  CausalGraph.ofSubsets (bloMappedDigraph G nonTriv) (Set.range .obs)
    {a | ∃ i : Pty, a.1 = (.lab i, .obs i)} (by
      rintro _ ⟨i, rfl⟩ ⟨⟨x, y⟩, h⟩ hx
      rw [mem_outEdges_iff] at hx; dsimp only at hx; subst hx; exact h.elim)
end BLOMappedGraph
section FaithfulProof
universe u₁ u₂ u₃ u₄
variable {Pty : Type u₁} [Fintype Pty] [DecidableEq Pty] {G : Digraph Pty}
  {EdgeBasis : G.arcSet → Type u₂} [∀ e, Fintype (EdgeBasis e)] [∀ e, DecidableEq (EdgeBasis e)]
  [∀ e, Nonempty (EdgeBasis e)] {InB : Pty → Type u₃} [∀ i, Fintype (InB i)]
  [∀ i, DecidableEq (InB i)] [∀ i, Nonempty (InB i)] {OutX : Pty → Type u₄}
  [∀ i, Fintype (OutX i)] [∀ i, DecidableEq (OutX i)]
/-- Package `(M : BLOQCMTensor)` and local instruments `inst` as a `QuantumCausalDescription`
(`gencyclic.tex:2036`). -/
def BLOQCMTensor.toQuantumCausalDescription (M : BLOQCMTensor G EdgeBasis InB)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    QuantumCausalDescription where
  V := Pty; graph := G; MechIn i := InB i
  MechOut i := EdgeConfig EdgeBasis (outEdges G i) × OutX i
  mechanism i := dilatedInstrumentChannel (inst i); Outcome := ∀ i : Pty, OutX i
  prob := bloProb M.processMatrix inst
theorem BLOQCMTensor.toQuantumCausalDescription_def (M : BLOQCMTensor G EdgeBasis InB)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    M.toQuantumCausalDescription inst =
      { V := Pty, graph := G, MechIn := InB,
        MechOut := fun i ↦ EdgeConfig EdgeBasis (outEdges G i) × OutX i,
        mechanism := fun i ↦ dilatedInstrumentChannel (inst i),
        Outcome := ∀ i : Pty, OutX i, prob := bloProb M.processMatrix inst } := rfl
/-- Edge Hilbert-space basis assignment on `(bloMappedDigraph G nonTriv).arcSet`. -/
abbrev bloEdgeBasisFn (EdgeBasis : G.arcSet → Type u₂) (InB : Pty → Type u₃)
    (OutX : Pty → Type u₄) (nonTriv : Set Pty) :
    (bloMappedDigraph G nonTriv).arcSet → Type (max u₂ u₃ u₄)
  | ⟨(.lab u, .sigma j), h⟩ => ULift.{max u₃ u₄} (EdgeBasis ⟨(u, j.1), h⟩)
  | ⟨(.sigma j, .lab _), _⟩ => ULift.{max u₂ u₄} (InB j.1)
  | ⟨(.lab k, .obs _), _⟩ => ULift.{max u₂ u₃} (OutX k)
  | ⟨(.lab _, .lab _), h⟩ | ⟨(.sigma _, .sigma _), h⟩ | ⟨(.sigma _, .obs _), h⟩
  | ⟨(.obs _, _), h⟩ => False.elim h
instance instFintypeBLOEdgeBasisFn (nonTriv : Set Pty)
    (a : (bloMappedDigraph G nonTriv).arcSet) :
    Fintype (bloEdgeBasisFn EdgeBasis InB OutX nonTriv a) :=
  match a with
  | ⟨(.lab _, .sigma _), _⟩ | ⟨(.sigma _, .lab _), _⟩ | ⟨(.lab _, .obs _), _⟩ => inferInstance
  | ⟨(.lab _, .lab _), h⟩ | ⟨(.sigma _, .sigma _), h⟩ | ⟨(.sigma _, .obs _), h⟩
  | ⟨(.obs _, _), h⟩ => False.elim h
instance instDecidableEqBLOEdgeBasisFn (nonTriv : Set Pty)
    (a : (bloMappedDigraph G nonTriv).arcSet) :
    DecidableEq (bloEdgeBasisFn EdgeBasis InB OutX nonTriv a) := Classical.decEq _
instance instNonemptyBLOEdgeBasisFn (nonTriv : Set Pty) [∀ i, Nonempty (OutX i)]
    (a : (bloMappedDigraph G nonTriv).arcSet) :
    Nonempty (bloEdgeBasisFn EdgeBasis InB OutX nonTriv a) :=
  match a with
  | ⟨(.lab _, .sigma _), _⟩ | ⟨(.sigma _, .lab _), _⟩ | ⟨(.lab _, .obs _), _⟩ => inferInstance
  | ⟨(.lab _, .lab _), h⟩ | ⟨(.sigma _, .sigma _), h⟩ | ⟨(.sigma _, .obs _), h⟩
  | ⟨(.obs _, _), h⟩ => False.elim h
end FaithfulProof
section BLOEquivs
universe u₁ u₂ u₃ u₄
variable {Pty : Type u₁} {G : Digraph Pty} {EdgeBasis : G.arcSet → Type u₂}
  {InB : Pty → Type u₃} {OutX : Pty → Type u₄}
/-- Input wire equivalence at laboratory vertex `.lab i` of `bloMappedDigraph`. -/
def bloLabInEquiv [∀ i, Nonempty (InB i)] {nonTriv : Set Pty}
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅) (i : Pty) :
    EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (inEdges (bloMappedDigraph G nonTriv) (.lab i)) ≃ InB i :=
  @dite _ (i ∈ nonTriv) (Classical.propDecidable _)
    (fun hi ↦
      { toFun := fun b ↦ (b.coord ⟨⟨(.sigma ⟨i, hi⟩, .lab i), rfl⟩, rfl⟩).down
        invFun := fun y ↦ ⟨fun ⟨⟨⟨x, z⟩, h⟩, hz⟩ ↦ by
          cases x with
          | sigma j => cases z with
            | lab k =>
              have hk : k = i := BLOMappedVertex.lab.inj hz
              have hj : j.1 = k := h
              exact ULift.up ((hj.trans hk).symm ▸ y)
            | sigma _ | obs _ => exact False.elim h
          | lab _ | obs _ => cases z <;> first
              | exact False.elim h | exact nomatch (mem_inEdges_iff.mp hz)⟩
        left_inv := fun b ↦ by
          ext ⟨⟨⟨x, z⟩, h⟩, hz⟩; rw [mem_inEdges_iff] at hz
          cases x with
          | sigma j => cases z with
            | lab k =>
              obtain rfl : k = i := BLOMappedVertex.lab.inj hz
              obtain rfl : j.1 = k := h
              rfl
            | sigma _ | obs _ => exact False.elim h
          | lab _ | obs _ => cases z <;> first | exact False.elim h | exact nomatch hz
        right_inv := fun _ ↦ rfl })
    (fun hi ↦
      let _ : Unique (InB i) := ⟨⟨Classical.arbitrary _⟩, fun a ↦ (hTriv i hi).1.elim a _⟩
      have hE : inEdges (bloMappedDigraph G nonTriv) (.lab i) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟨x, z⟩, h⟩ hz ↦ by
          rw [mem_inEdges_iff] at hz
          cases x with
          | sigma j => cases z with
            | lab k =>
              obtain rfl : k = i := BLOMappedVertex.lab.inj hz
              exact hi ((h : j.1 = k) ▸ j.2)
            | sigma _ | obs _ => exact False.elim h
          | lab _ | obs _ => cases z <;> first | exact False.elim h | exact nomatch hz
      (edgeConfigEqEquiv _ hE).trans ⟨fun _ ↦ default, fun _ ↦ default,
        fun b ↦ Subsingleton.elim _ b, fun y ↦ Subsingleton.elim _ y⟩)
theorem bloLabInEquiv_apply_of_mem [∀ i, Nonempty (InB i)] {nonTriv : Set Pty}
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    {i : Pty} (hi : i ∈ nonTriv)
    (b : EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (inEdges (bloMappedDigraph G nonTriv) (.lab i))) :
    bloLabInEquiv hTriv i b = (b.coord ⟨⟨(.sigma ⟨i, hi⟩, .lab i), rfl⟩, rfl⟩).down := by
  dsimp only [bloLabInEquiv]; rw [@dite_eq_left _ (Classical.propDecidable _) hi]; rfl
/-- Output wire equivalence at laboratory vertex `.lab i` of `bloMappedDigraph`. -/
def bloLabOutEquiv {nonTriv : Set Pty} (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv) (i : Pty) :
    EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (outEdges (bloMappedDigraph G nonTriv) (.lab i)) ≃
      EdgeConfig EdgeBasis (outEdges G i) × OutX i where
  toFun b := (⟨fun ⟨⟨⟨u, v⟩, huv⟩, hu⟩ ↦ by
      obtain rfl : u = i := mem_outEdges_iff.mp hu
      exact (b.coord ⟨⟨(.lab u, .sigma ⟨v, hAdj u v huv⟩), huv⟩, rfl⟩).down⟩,
    (b.coord ⟨⟨(.lab i, .obs i), rfl⟩, rfl⟩).down)
  invFun p := ⟨fun ⟨⟨⟨x, y⟩, h⟩, hx⟩ ↦ by
    cases x with
    | lab u =>
      obtain rfl : u = i := BLOMappedVertex.lab.inj hx
      cases y with
      | sigma j => exact ULift.up (p.1.coord ⟨⟨(u, j.1), h⟩, rfl⟩)
      | obs k => exact ULift.up ((h : u = k) ▸ p.2)
      | lab _ => exact False.elim h
    | sigma _ | obs _ => cases y <;> first
        | exact False.elim h | exact nomatch (mem_outEdges_iff.mp hx)⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hx⟩; rw [mem_outEdges_iff] at hx
    cases x with
    | lab u => obtain rfl : u = i := BLOMappedVertex.lab.inj hx; cases y with
      | sigma j => rfl
      | obs k => obtain rfl : u = k := h; rfl
      | lab _ => exact False.elim h
    | sigma _ | obs _ => cases y <;> first | exact False.elim h | exact nomatch hx
  right_inv p := Prod.ext (by ext ⟨⟨⟨u, v⟩, huv⟩, hu⟩; cases mem_outEdges_iff.mp hu; rfl) rfl
/-- Input wire equivalence at internal channel vertex `.sigma j` of `bloMappedDigraph`. -/
def bloSigmaInEquiv (nonTriv : Set Pty) (j : nonTriv) :
    EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (inEdges (bloMappedDigraph G nonTriv) (.sigma j)) ≃ EdgeConfig EdgeBasis (inEdges G j.1) where
  toFun b := ⟨fun ⟨⟨⟨u, v⟩, huv⟩, hv⟩ ↦ by
    obtain rfl : v = j.1 := mem_inEdges_iff.mp hv
    exact (b.coord ⟨⟨(.lab u, .sigma j), huv⟩, rfl⟩).down⟩
  invFun b := ⟨fun ⟨⟨⟨x, y⟩, h⟩, hy⟩ ↦ by
    cases x with
    | lab u => cases y with
      | sigma k =>
        obtain rfl : k = j := BLOMappedVertex.sigma.inj hy
        exact ULift.up (b.coord ⟨⟨(u, k.1), h⟩, rfl⟩)
      | lab _ | obs _ => exact nomatch (mem_inEdges_iff.mp hy)
    | sigma _ | obs _ => cases y <;> first
        | exact False.elim h | exact nomatch (mem_inEdges_iff.mp hy)⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hy⟩; rw [mem_inEdges_iff] at hy
    cases x with
    | lab u => cases y with
      | sigma k => obtain rfl : k = j := BLOMappedVertex.sigma.inj hy; rfl
      | lab _ | obs _ => exact nomatch hy
    | sigma _ | obs _ => cases y <;> first | exact False.elim h | exact nomatch hy
  right_inv b := by ext ⟨⟨⟨u, v⟩, huv⟩, hv⟩; cases mem_inEdges_iff.mp hv; rfl
/-- Output wire equivalence at internal channel vertex `.sigma j` of `bloMappedDigraph`. -/
def bloSigmaOutEquiv (nonTriv : Set Pty) (j : nonTriv) :
    EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (outEdges (bloMappedDigraph G nonTriv) (.sigma j)) ≃ InB j.1 where
  toFun b := (b.coord ⟨⟨(.sigma j, .lab j.1), rfl⟩, rfl⟩).down
  invFun y := ⟨fun ⟨⟨⟨x, z⟩, h⟩, hx⟩ ↦ by
    cases x with
    | sigma k => cases z with
      | lab _ => obtain rfl : k = j := BLOMappedVertex.sigma.inj hx; exact ULift.up y
      | sigma _ | obs _ => exact False.elim h
    | lab _ | obs _ => cases z <;> first
        | exact False.elim h | exact nomatch (mem_outEdges_iff.mp hx)⟩
  left_inv b := by
    ext ⟨⟨⟨x, z⟩, h⟩, hx⟩; rw [mem_outEdges_iff] at hx
    cases x with
    | sigma k => cases z with
      | lab w => obtain rfl : k = j := BLOMappedVertex.sigma.inj hx; cases (h : k.1 = w); rfl
      | sigma _ | obs _ => exact False.elim h
    | lab _ | obs _ => cases z <;> first | exact False.elim h | exact nomatch hx
  right_inv _ := rfl
/-- Input wire equivalence at observed vertex `.obs i` of `bloMappedDigraph`. -/
def bloObsInEquiv (nonTriv : Set Pty) (i : Pty) :
    EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (inEdges (bloMappedDigraph G nonTriv) (.obs i)) ≃ OutX i where
  toFun b := (b.coord ⟨⟨(.lab i, .obs i), rfl⟩, rfl⟩).down
  invFun x := ⟨fun ⟨⟨⟨u, z⟩, h⟩, hz⟩ ↦ by
    cases u with
    | lab k => cases z with
      | obs l =>
        obtain rfl : l = i := BLOMappedVertex.obs.inj hz
        exact ULift.up ((h : k = l) ▸ x)
      | lab _ | sigma _ => exact nomatch (mem_inEdges_iff.mp hz)
    | sigma _ | obs _ => cases z <;> first
        | exact False.elim h | exact nomatch (mem_inEdges_iff.mp hz)⟩
  left_inv b := by
    ext ⟨⟨⟨u, z⟩, h⟩, hz⟩; rw [mem_inEdges_iff] at hz
    cases u with
    | lab k => cases z with
      | obs l => obtain rfl : l = i := BLOMappedVertex.obs.inj hz; cases (h : k = l); rfl
      | lab _ | sigma _ => exact nomatch hz
    | sigma _ | obs _ => cases z <;> first | exact False.elim h | exact nomatch hz
  right_inv _ := rfl
end BLOEquivs
end FaithfulBLOMapping
end Papers.arxiv_2502_04168
end
