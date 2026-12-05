module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumChannel.Channel

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Section 2: Kraus Dephasing Model and Continuous-Time Limit

Formalization of Section 2 of Duttatreya, Mohanty, and Dey (`arXiv:2511.09990v1`,
`NH_open.tex`, lines 80–115): partial trace and Kraus decomposition from composite unitary
evolution (Eq. (1)), photon–dust phase-damping Kraus operators and qubit channel (Eqs. (2)–(3)),
iterated phase damping and its continuous-time exponential limit (Eq. (4)), and concrete qubit
state witnesses. All proofs use only the standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open scoped CStarAlgebra ComplexOrder MatrixOrder
open CStarMatrix QuantumInformation

/-! ### 1. Partial trace and Kraus operators from unitary evolution (Eq. (1)) -/

section PartialTraceKraus

/-- Partial trace over the environment factor `e` on `CStarMatrix (m × e) (m × e) ℂ`. -/
def partialTraceEnv {m e : Type*} [Fintype e]
    (ρ : CStarMatrix (m × e) (m × e) ℂ) : CStarMatrix m m ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ∑ k : e, ρ (i, k) (j, k))

/-- Explicit matrix formula for `partialTraceEnv`. -/
theorem partialTraceEnv_def {m e : Type*} [Fintype e] (ρ : CStarMatrix (m × e) (m × e) ℂ) :
    partialTraceEnv ρ =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ∑ k : e, ρ (i, k) (j, k)) := by rfl

/-- Entrywise evaluation of `partialTraceEnv`. -/
@[simp] theorem partialTraceEnv_apply {m e : Type*} [Fintype e]
    (ρ : CStarMatrix (m × e) (m × e) ℂ) (i j : m) :
    partialTraceEnv ρ i j = ∑ k : e, ρ (i, k) (j, k) := by rfl

/-- Tracing out the environment preserves the total matrix trace. -/
@[simp] theorem trace_partialTraceEnv {m e : Type*} [Fintype m] [Fintype e]
    (ρ : CStarMatrix (m × e) (m × e) ℂ) :
    CStarMatrix.trace (partialTraceEnv ρ) = CStarMatrix.trace ρ := by
  change ∑ i : m, ∑ k : e, ρ (i, k) (i, k) = ∑ p : m × e, ρ p p
  exact (Fintype.sum_prod_type fun p : m × e ↦ ρ p p).symm

/-- Kraus operator $\mathcal{K}_k = \langle k | U | e_0 \rangle_E$ from composite unitary `U`. -/
def krausFromUnitary {m e : Type*} (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ k : e) :
    CStarMatrix m m ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ U (i, k) (j, e₀))

/-- Explicit matrix formula for `krausFromUnitary`. -/
theorem krausFromUnitary_def {m e : Type*} (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ k : e) :
    krausFromUnitary U e₀ k =
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ U (i, k) (j, e₀)) := by rfl

/-- Entrywise evaluation of `krausFromUnitary U e₀ k`. -/
@[simp] theorem krausFromUnitary_apply {m e : Type*}
    (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ k : e) (i j : m) :
    krausFromUnitary U e₀ k i j = U (i, k) (j, e₀) := by rfl

/-- Initial uncorrelated product state $\rho_S \otimes |e_0\rangle_E\langle e_0|$ on `m × e`. -/
def productVacuumState {m e : Type*} [DecidableEq e]
    (ρS : CStarMatrix m m ℂ) (e₀ : e) : CStarMatrix (m × e) (m × e) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦ if p.2 = e₀ ∧ q.2 = e₀ then ρS p.1 q.1 else 0)

/-- Explicit matrix formula for `productVacuumState`. -/
theorem productVacuumState_def {m e : Type*} [DecidableEq e]
    (ρS : CStarMatrix m m ℂ) (e₀ : e) :
    productVacuumState ρS e₀ = CStarMatrix.ofMatrix
      (Matrix.of fun p q ↦ if p.2 = e₀ ∧ q.2 = e₀ then ρS p.1 q.1 else 0) := by rfl

/-- Entrywise evaluation of `productVacuumState ρS e₀`. -/
@[simp] theorem productVacuumState_apply {m e : Type*} [DecidableEq e]
    (ρS : CStarMatrix m m ℂ) (e₀ : e) (p q : m × e) :
    productVacuumState ρS e₀ p q = if p.2 = e₀ ∧ q.2 = e₀ then ρS p.1 q.1 else 0 := by rfl

/-- The trace of `productVacuumState ρS e₀` equals `trace ρS`. -/
@[simp] theorem trace_productVacuumState {m e : Type*} [Fintype m] [Fintype e] [DecidableEq e]
    (ρS : CStarMatrix m m ℂ) (e₀ : e) :
    CStarMatrix.trace (productVacuumState ρS e₀) = CStarMatrix.trace ρS := by
  change ∑ p : m × e, (if p.2 = e₀ ∧ p.2 = e₀ then ρS p.1 p.1 else 0) = ∑ i : m, ρS i i
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single e₀ fun k hk ↦ by simp [hk]]
  simp

/-- `productVacuumState ρS e₀` is a density matrix whenever `ρS` is a density matrix. -/
theorem isDensityMatrix_productVacuumState {m e : Type*} [Fintype m] [Fintype e] [DecidableEq e]
    {ρS : CStarMatrix m m ℂ} (hρS : CStarMatrix.IsDensityMatrix ρS) (e₀ : e) :
    CStarMatrix.IsDensityMatrix (productVacuumState ρS e₀) := by
  refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨?_, ?_⟩
  · rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    let y : m → ℂ := fun i ↦ x (i, e₀)
    have hsum : ∑ p : m × e, ∑ q : m × e, star (x p) * productVacuumState ρS e₀ p q * x q =
        ∑ i : m, ∑ j : m, star (y i) * ρS i j * y j := by
      simp_rw [Fintype.sum_prod_type, productVacuumState_apply]
      calc
        ∑ i : m, ∑ k : e, ∑ j : m, ∑ l : e,
            star (x (i, k)) * (if k = e₀ ∧ l = e₀ then ρS i j else 0) * x (j, l)
            = ∑ i : m, ∑ j : m, ∑ l : e,
                star (x (i, e₀)) * (if e₀ = e₀ ∧ l = e₀ then ρS i j else 0) * x (j, l) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Fintype.sum_eq_single e₀ fun k hk ↦
                Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hk]]
        _ = ∑ i : m, ∑ j : m, star (y i) * ρS i j * y j := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Fintype.sum_eq_single e₀ fun l hl ↦ by simp [hl]]
              simp [y]
    rw [hsum]
    exact (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hρS.nonneg) y
  · rw [trace_productVacuumState, hρS.trace_eq_one]

/-- Kraus completeness $\sum_k \mathcal{K}_k^\dagger \mathcal{K}_k = I$ when $U^\dagger U = I$. -/
theorem krausFromUnitary_sum_conjTranspose_mul {m e : Type*} [Fintype m] [DecidableEq m]
    [Fintype e] [DecidableEq e] (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ : e)
    (hU : U.conjTranspose * U = 1) :
    ∑ k : e, (krausFromUnitary U e₀ k).conjTranspose * krausFromUnitary U e₀ k = 1 := by
  ext i j
  rw [CStarMatrix.sum_apply]
  have hUij := congrArg (fun M : CStarMatrix (m × e) (m × e) ℂ ↦ M (i, e₀) (j, e₀)) hU
  simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.one_apply,
    Prod.mk.injEq, and_true, Fintype.sum_prod_type] at hUij
  calc
    ∑ k : e, ((krausFromUnitary U e₀ k).conjTranspose * krausFromUnitary U e₀ k) i j
        = ∑ k : e, ∑ a : m, star (U (a, k) (i, e₀)) * U (a, k) (j, e₀) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply]
    _ = ∑ a : m, ∑ k : e, star (U (a, k) (i, e₀)) * U (a, k) (j, e₀) := Finset.sum_comm
    _ = if i = j then 1 else 0 := hUij
    _ = (1 : CStarMatrix m m ℂ) i j := (CStarMatrix.one_apply).symm

/-- Quantum channel induced by a composite unitary `U` and initial environment state `e₀`. -/
def krausChannelFromUnitary {m e : Type*} [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ : e) (hU : U.conjTranspose * U = 1) :
    QuantumChannel m m :=
  QuantumChannel.ofSchrodingerKraus (krausFromUnitary U e₀)
    (krausFromUnitary_sum_conjTranspose_mul U e₀ hU)

/-- Underlying definition of `krausChannelFromUnitary`. -/
theorem krausChannelFromUnitary_def {m e : Type*} [Fintype m] [DecidableEq m] [Fintype e]
    [DecidableEq e] (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ : e)
    (hU : U.conjTranspose * U = 1) :
    krausChannelFromUnitary U e₀ hU = QuantumChannel.ofSchrodingerKraus (krausFromUnitary U e₀)
      (krausFromUnitary_sum_conjTranspose_mul U e₀ hU) := by rfl

/-- Pointwise evaluation of `krausChannelFromUnitary`. -/
@[simp] theorem krausChannelFromUnitary_apply {m e : Type*} [Fintype m] [DecidableEq m] [Fintype e]
    [DecidableEq e] (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ : e)
    (hU : U.conjTranspose * U = 1) (ρS : CStarMatrix m m ℂ) :
    krausChannelFromUnitary U e₀ hU ρS =
      ∑ k : e, krausFromUnitary U e₀ k * ρS * (krausFromUnitary U e₀ k).conjTranspose := by rfl

/-- **Eq. (1)** of Section 2: partial trace of unitarily evolved product state equals the
Schrödinger-picture Kraus sum. -/
theorem partialTraceEnv_unitary_productVacuum_eq {m e : Type*} [Fintype m] [Fintype e]
    [DecidableEq e] (U : CStarMatrix (m × e) (m × e) ℂ) (ρS : CStarMatrix m m ℂ) (e₀ : e) :
    partialTraceEnv (U * productVacuumState ρS e₀ * U.conjTranspose) =
      CStarMatrix.schrodingerKrausMap (krausFromUnitary U e₀) ρS := by
  ext i j
  rw [partialTraceEnv_apply, CStarMatrix.schrodingerKrausMap_apply, CStarMatrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (U * productVacuumState ρS e₀ * U.conjTranspose) (i, k) (j, k) =
      ∑ b : m, ∑ l : e,
        (∑ a : m, ∑ r : e, U (i, k) (a, r) * productVacuumState ρS e₀ (a, r) (b, l)) *
          star (U (j, k) (b, l)) := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [hmul, Finset.sum_comm, Fintype.sum_eq_single e₀]
  · simp only [productVacuumState_apply, and_true]
    have hinner (b : m) :
        ∑ a : m, ∑ r : e, U (i, k) (a, r) * (if r = e₀ then ρS a b else 0) =
          ∑ a : m, U (i, k) (a, e₀) * ρS a b := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_eq_single e₀ fun r hr ↦ by simp [hr]]
      simp
    simp_rw [hinner]
    simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply]
  · intro l hl
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hzero :
        ∑ a : m, ∑ r : e, U (i, k) (a, r) * productVacuumState ρS e₀ (a, r) (b, l) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hl]
    rw [hzero, zero_mul]

/-- Channel form of **Eq. (1)** when $U^\dagger U = I$. -/
theorem partialTraceEnv_unitary_productVacuum_eq_channel {m e : Type*} [Fintype m] [DecidableEq m]
    [Fintype e] [DecidableEq e] (U : CStarMatrix (m × e) (m × e) ℂ) (e₀ : e)
    (hU : U.conjTranspose * U = 1) (ρS : CStarMatrix m m ℂ) :
    partialTraceEnv (U * productVacuumState ρS e₀ * U.conjTranspose) =
      krausChannelFromUnitary U e₀ hU ρS := by
  rw [partialTraceEnv_unitary_productVacuum_eq, CStarMatrix.schrodingerKrausMap_apply,
    krausChannelFromUnitary_apply]

end PartialTraceKraus

/-! ### 2. Phase-damping Kraus operators and qubit channel (Eqs. (2)–(3)) -/

section PhaseDampingChannel

/-- Matrix entry function for the photon–dust unitary `phaseDampingUnitary`. -/
def phaseDampingUnitaryEntry (p : ℝ) (a b : Fin 2 × Fin 3) : ℂ :=
  if a.1 ≠ b.1 then 0 else
    match a.1, a.2, b.2 with
    | 0, 0, 0 | 0, 1, 1 | 1, 0, 0 | 1, 2, 2 => (Real.sqrt (1 - p) : ℂ)
    | 0, 1, 0 | 1, 2, 0 => (Real.sqrt p : ℂ)
    | 0, 0, 1 | 1, 0, 2 => -(Real.sqrt p : ℂ)
    | 0, 2, 2 | 1, 1, 1 => 1
    | _, _, _ => 0

/-- Explicit formula for `phaseDampingUnitaryEntry`. -/
theorem phaseDampingUnitaryEntry_def (p : ℝ) (a b : Fin 2 × Fin 3) :
    phaseDampingUnitaryEntry p a b = if a.1 ≠ b.1 then 0 else
      match a.1, a.2, b.2 with
      | 0, 0, 0 | 0, 1, 1 | 1, 0, 0 | 1, 2, 2 => (Real.sqrt (1 - p) : ℂ)
      | 0, 1, 0 | 1, 2, 0 => (Real.sqrt p : ℂ)
      | 0, 0, 1 | 1, 0, 2 => -(Real.sqrt p : ℂ)
      | 0, 2, 2 | 1, 1, 1 => 1
      | _, _, _ => 0 := by rfl

/-- Entrywise evaluation of `phaseDampingUnitaryEntry` when system indices differ. -/
@[simp] theorem phaseDampingUnitaryEntry_of_ne (p : ℝ) {a b : Fin 2 × Fin 3} (h : a.1 ≠ b.1) :
    phaseDampingUnitaryEntry p a b = 0 := by simp [phaseDampingUnitaryEntry_def, h]

/-- Unitary interaction on `Fin 2 × Fin 3` realizing the photon–dust model (`NH_open.tex:87-88`).
-/
def phaseDampingUnitary (p : ℝ) : CStarMatrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of (phaseDampingUnitaryEntry p))

/-- Explicit matrix formula for `phaseDampingUnitary`. -/
theorem phaseDampingUnitary_def (p : ℝ) :
    phaseDampingUnitary p =
      CStarMatrix.ofMatrix (Matrix.of (phaseDampingUnitaryEntry p)) := by rfl

/-- Entrywise evaluation of `phaseDampingUnitary p`. -/
@[simp] theorem phaseDampingUnitary_apply (p : ℝ) (a b : Fin 2 × Fin 3) :
    phaseDampingUnitary p a b = phaseDampingUnitaryEntry p a b := by rfl

/-- `phaseDampingUnitary p` is unitary ($U^\dagger U = I$) for `0 ≤ p ≤ 1`. -/
theorem phaseDampingUnitary_isUnitary (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (phaseDampingUnitary p).conjTranspose * phaseDampingUnitary p = 1 := by
  have hs_sq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt hp0
  have hc_sq : (Real.sqrt (1 - p) : ℂ) ^ 2 = 1 - (p : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]; simp
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.one_apply,
    Prod.mk.injEq, phaseDampingUnitary_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [Fintype.sum_eq_single i fun x hx ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [phaseDampingUnitaryEntry_of_ne p (a := (x, r)) (b := (i, k)) hx, star_zero, zero_mul]]
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;> fin_cases l <;>
      simp [phaseDampingUnitaryEntry_def, ← sq, hs_sq, hc_sq, mul_neg, neg_mul,
        mul_comm (Real.sqrt p : ℂ) (Real.sqrt (1 - p) : ℂ)]
  · simp only [hij, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hxi : x = i
    · subst hxi; rw [phaseDampingUnitaryEntry_of_ne p (a := (x, r)) (b := (j, l)) hij, mul_zero]
    · rw [phaseDampingUnitaryEntry_of_ne p (a := (x, r)) (b := (i, k)) hxi, star_zero, zero_mul]

/-- **Eq. (2)** of Section 2: phase-damping Kraus operators on a qubit (`Fin 2`). -/
def phaseDampingKraus (p : ℝ) : Fin 3 → CStarMatrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
  | 1 => ((Real.sqrt p : ℝ) : ℂ) • CStarMatrix.stdBasis 0 0
  | 2 => ((Real.sqrt p : ℝ) : ℂ) • CStarMatrix.stdBasis 1 1

/-- Explicit definition of `phaseDampingKraus`. -/
theorem phaseDampingKraus_def (p : ℝ) :
    phaseDampingKraus p = fun
      | 0 => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
      | 1 => ((Real.sqrt p : ℝ) : ℂ) • CStarMatrix.stdBasis 0 0
      | 2 => ((Real.sqrt p : ℝ) : ℂ) • CStarMatrix.stdBasis 1 1 := by rfl

/-- Zeroth phase-damping Kraus operator $\mathcal{K}_0 = \sqrt{1-p}\,I$. -/
@[simp] theorem phaseDampingKraus_zero (p : ℝ) :
    phaseDampingKraus p 0 =
      ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- First phase-damping Kraus operator $\mathcal{K}_1 = \sqrt{p}\,E_{00}$. -/
@[simp] theorem phaseDampingKraus_one (p : ℝ) :
    phaseDampingKraus p 1 = ((Real.sqrt p : ℝ) : ℂ) • CStarMatrix.stdBasis 0 0 := by rfl

/-- Second phase-damping Kraus operator $\mathcal{K}_2 = \sqrt{p}\,E_{11}$. -/
@[simp] theorem phaseDampingKraus_two (p : ℝ) :
    phaseDampingKraus p 2 = ((Real.sqrt p : ℝ) : ℂ) • CStarMatrix.stdBasis 1 1 := by rfl

/-- Extracting Kraus operators from `phaseDampingUnitary p` gives `phaseDampingKraus p`. -/
theorem krausFromUnitary_phaseDampingUnitary (p : ℝ) :
    krausFromUnitary (phaseDampingUnitary p) 0 = phaseDampingKraus p := by
  funext s; ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [phaseDampingUnitaryEntry_def, -Complex.coe_smul]

private lemma stdBasis_diag_mul_mul_stdBasis_diag (a : Fin 2)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.stdBasis a a * ρ * CStarMatrix.stdBasis a a =
      ρ a a • CStarMatrix.stdBasis a a := by
  ext i j
  simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single a fun x hx ↦ by simp [Ne.symm hx],
    Fintype.sum_eq_single a fun y hy ↦ by simp [Ne.symm hy]]
  by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]

/-- Completeness $\sum_{s=0}^{2} \mathcal{K}_s^\dagger \mathcal{K}_s = I$ for `0 ≤ p ≤ 1`. -/
theorem phaseDampingKraus_isTracePreserving (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ s : Fin 3, (phaseDampingKraus p s).conjTranspose * phaseDampingKraus p s = 1 := by
  have hs : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hc : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hdiag (a : Fin 2) :
      ((Real.sqrt p : ℂ) • CStarMatrix.stdBasis a a).conjTranspose *
          ((Real.sqrt p : ℂ) • CStarMatrix.stdBasis a a) =
        (p : ℂ) • CStarMatrix.stdBasis a a := by
    rw [← CStarMatrix.star_eq_conjTranspose, star_smul, CStarMatrix.star_stdBasis,
      Complex.star_def, Complex.conj_ofReal, CStarMatrix.smul_mul, CStarMatrix.mul_smul,
      CStarMatrix.stdBasis_mul, smul_smul, hs]
    simp
  have h0 : (phaseDampingKraus p 0).conjTranspose * phaseDampingKraus p 0 =
      ((1 - p : ℝ) : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [phaseDampingKraus_zero, ← CStarMatrix.star_eq_conjTranspose, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal, CStarMatrix.smul_mul, CStarMatrix.mul_smul,
      one_mul, smul_smul, hc]
  rw [Fin.sum_univ_three, h0, phaseDampingKraus_one, phaseDampingKraus_two, hdiag 0, hdiag 1,
    add_assoc, ← smul_add]
  have hone : CStarMatrix.stdBasis (0 : Fin 2) 0 + CStarMatrix.stdBasis 1 1 = 1 := by
    rw [CStarMatrix.one_eq_sum_stdBasis, Fin.sum_univ_two]
  rw [hone, ← add_smul]
  simp

/-- The qubit phase-damping quantum channel for damping probability `0 ≤ p ≤ 1`. -/
def phaseDampingChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QuantumChannel (Fin 2) (Fin 2) :=
  QuantumChannel.ofSchrodingerKraus (phaseDampingKraus p)
    (phaseDampingKraus_isTracePreserving p hp0 hp1)

/-- Explicit definition of `phaseDampingChannel`. -/
theorem phaseDampingChannel_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    phaseDampingChannel p hp0 hp1 = QuantumChannel.ofSchrodingerKraus (phaseDampingKraus p)
      (phaseDampingKraus_isTracePreserving p hp0 hp1) := by rfl

/-- Evaluation of `phaseDampingChannel` as its three-term Kraus sum. -/
@[simp] theorem phaseDampingChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    phaseDampingChannel p hp0 hp1 ρ =
      ∑ s : Fin 3, phaseDampingKraus p s * ρ * (phaseDampingKraus p s).conjTranspose := by rfl

/-- **Eq. (3)** of Section 2 (matrix form):
$\rho_S(t) = \begin{pmatrix} \rho_{00} & (1-p)\rho_{01} \\ (1-p)\rho_{10} & \rho_{11}
\end{pmatrix}$. -/
theorem phaseDampingChannel_eq_ofMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    phaseDampingChannel p hp0 hp1 ρ = CStarMatrix.ofMatrix
      !![ρ 0 0, ((1 - p : ℝ) : ℂ) * ρ 0 1; ((1 - p : ℝ) : ℂ) * ρ 1 0, ρ 1 1] := by
  have hs : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hc : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have h0 : phaseDampingKraus p 0 * ρ * (phaseDampingKraus p 0).conjTranspose =
      ((1 - p : ℝ) : ℂ) • ρ := by
    rw [phaseDampingKraus_zero, ← CStarMatrix.star_eq_conjTranspose, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal, CStarMatrix.smul_mul, one_mul,
      CStarMatrix.mul_smul, mul_one, smul_smul, hc]
  have hdiag (a : Fin 2) :
      ((Real.sqrt p : ℂ) • CStarMatrix.stdBasis a a) * ρ *
          ((Real.sqrt p : ℂ) • CStarMatrix.stdBasis a a).conjTranspose =
        ((p : ℂ) * ρ a a) • CStarMatrix.stdBasis a a := by
    rw [← CStarMatrix.star_eq_conjTranspose, star_smul, CStarMatrix.star_stdBasis,
      Complex.star_def, Complex.conj_ofReal, CStarMatrix.smul_mul, CStarMatrix.mul_smul,
      CStarMatrix.smul_mul, smul_smul, hs, stdBasis_diag_mul_mul_stdBasis_diag, smul_smul]
  rw [phaseDampingChannel_apply, Fin.sum_univ_three, h0, phaseDampingKraus_one,
    phaseDampingKraus_two, hdiag 0, hdiag 1]
  ext i j
  fin_cases i <;> fin_cases j
  · change ((1 - p : ℝ) : ℂ) * ρ 0 0 + (p : ℂ) * ρ 0 0 * 1 + (p : ℂ) * ρ 1 1 * 0 = ρ 0 0
    push_cast; ring
  · change ((1 - p : ℝ) : ℂ) * ρ 0 1 + (p : ℂ) * ρ 0 0 * 0 + (p : ℂ) * ρ 1 1 * 0 =
      ((1 - p : ℝ) : ℂ) * ρ 0 1
    ring
  · change ((1 - p : ℝ) : ℂ) * ρ 1 0 + (p : ℂ) * ρ 0 0 * 0 + (p : ℂ) * ρ 1 1 * 0 =
      ((1 - p : ℝ) : ℂ) * ρ 1 0
    ring
  · change ((1 - p : ℝ) : ℂ) * ρ 1 1 + (p : ℂ) * ρ 0 0 * 0 + (p : ℂ) * ρ 1 1 * 1 = ρ 1 1
    push_cast; ring

/-- Diagonal entries (system populations) are preserved by `phaseDampingChannel` (Eq. (3)). -/
theorem phaseDampingChannel_apply_diag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    phaseDampingChannel p hp0 hp1 ρ i i = ρ i i := by
  rw [phaseDampingChannel_eq_ofMatrix]; fin_cases i <;> rfl

/-- Off-diagonal entries (phase coherences) are damped by `1 - p` (Eq. (3)). -/
theorem phaseDampingChannel_apply_offDiag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) {i j : Fin 2} (hij : i ≠ j) :
    phaseDampingChannel p hp0 hp1 ρ i j = ((1 - p : ℝ) : ℂ) * ρ i j := by
  rw [phaseDampingChannel_eq_ofMatrix]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- Entry `(0, 0)` of `phaseDampingChannel p hp0 hp1 ρ` (Eq. (3)). -/
theorem phaseDampingChannel_apply_zero_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) : phaseDampingChannel p hp0 hp1 ρ 0 0 = ρ 0 0 :=
  phaseDampingChannel_apply_diag p hp0 hp1 ρ 0

/-- Entry `(1, 1)` of `phaseDampingChannel p hp0 hp1 ρ` (Eq. (3)). -/
theorem phaseDampingChannel_apply_one_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) : phaseDampingChannel p hp0 hp1 ρ 1 1 = ρ 1 1 :=
  phaseDampingChannel_apply_diag p hp0 hp1 ρ 1

/-- Entry `(0, 1)` of `phaseDampingChannel p hp0 hp1 ρ` (Eq. (3)). -/
theorem phaseDampingChannel_apply_zero_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    phaseDampingChannel p hp0 hp1 ρ 0 1 = ((1 - p : ℝ) : ℂ) * ρ 0 1 :=
  phaseDampingChannel_apply_offDiag p hp0 hp1 ρ (by decide)

/-- Entry `(1, 0)` of `phaseDampingChannel p hp0 hp1 ρ` (Eq. (3)). -/
theorem phaseDampingChannel_apply_one_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    phaseDampingChannel p hp0 hp1 ρ 1 0 = ((1 - p : ℝ) : ℂ) * ρ 1 0 :=
  phaseDampingChannel_apply_offDiag p hp0 hp1 ρ (by decide)

end PhaseDampingChannel

/-! ### 3. Iterated phase damping and continuous-time limit (Eq. (4)) -/

section IteratedContinuousTime

/-- `n`-fold composition of `phaseDampingChannel p hp0 hp1`. -/
def iterPhaseDampingChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ℕ → QuantumChannel (Fin 2) (Fin 2)
  | 0 => QuantumChannel.id (Fin 2)
  | n + 1 => (phaseDampingChannel p hp0 hp1).comp (iterPhaseDampingChannel p hp0 hp1 n)

/-- Explicit recursive definition of `iterPhaseDampingChannel`. -/
theorem iterPhaseDampingChannel_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    iterPhaseDampingChannel p hp0 hp1 n = Nat.rec (QuantumChannel.id (Fin 2))
      (fun _ Φ ↦ (phaseDampingChannel p hp0 hp1).comp Φ) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((phaseDampingChannel p hp0 hp1).comp) ih

/-- Zero-step iterated phase-damping channel is the identity channel. -/
@[simp] theorem iterPhaseDampingChannel_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iterPhaseDampingChannel p hp0 hp1 0 = QuantumChannel.id (Fin 2) := by rfl

/-- Successor step of `iterPhaseDampingChannel`. -/
@[simp] theorem iterPhaseDampingChannel_succ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    iterPhaseDampingChannel p hp0 hp1 (n + 1) =
      (phaseDampingChannel p hp0 hp1).comp (iterPhaseDampingChannel p hp0 hp1 n) := by rfl

/-- `iterPhaseDampingChannel p hp0 hp1 n` agrees with `n`-fold function iteration. -/
theorem iterPhaseDampingChannel_apply_eq_iterate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    iterPhaseDampingChannel p hp0 hp1 n ρ = (phaseDampingChannel p hp0 hp1)^[n] ρ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterPhaseDampingChannel_succ, QuantumChannel.comp_apply, ih,
      Function.iterate_succ_apply']

/-- Diagonal entries are invariant under `iterPhaseDampingChannel p hp0 hp1 n`. -/
theorem iterPhaseDampingChannel_apply_diag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    iterPhaseDampingChannel p hp0 hp1 n ρ i i = ρ i i := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterPhaseDampingChannel_succ, QuantumChannel.comp_apply,
      phaseDampingChannel_apply_diag, ih]

/-- Off-diagonal entries decay by `(1 - p) ^ n` under `iterPhaseDampingChannel`. -/
theorem iterPhaseDampingChannel_apply_offDiag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) {i j : Fin 2} (hij : i ≠ j) :
    iterPhaseDampingChannel p hp0 hp1 n ρ i j = ((1 - p : ℝ) : ℂ) ^ n * ρ i j := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterPhaseDampingChannel_succ, QuantumChannel.comp_apply,
      phaseDampingChannel_apply_offDiag p hp0 hp1 _ hij, ih, pow_succ', mul_assoc]

/-- Exact $2 \times 2$ matrix form of `iterPhaseDampingChannel p hp0 hp1 n ρ`. -/
theorem iterPhaseDampingChannel_eq_ofMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    iterPhaseDampingChannel p hp0 hp1 n ρ = CStarMatrix.ofMatrix
      !![ρ 0 0, ((1 - p : ℝ) : ℂ) ^ n * ρ 0 1; ((1 - p : ℝ) : ℂ) ^ n * ρ 1 0, ρ 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact iterPhaseDampingChannel_apply_diag p hp0 hp1 n ρ 0
  · exact iterPhaseDampingChannel_apply_offDiag p hp0 hp1 n ρ (by decide)
  · exact iterPhaseDampingChannel_apply_offDiag p hp0 hp1 n ρ (by decide)
  · exact iterPhaseDampingChannel_apply_diag p hp0 hp1 n ρ 1

/-- Continuous-time pure-dephasing matrix evolution of Eq. (4) (`NH_open.tex:107-112`). -/
def pureDephasingEvolution (Λ t : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    if i = j then ρ i j else (Real.exp (-(Λ * t)) : ℂ) * ρ i j)

/-- Explicit matrix formula for `pureDephasingEvolution`. -/
theorem pureDephasingEvolution_def (Λ t : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    pureDephasingEvolution Λ t ρ = CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      if i = j then ρ i j else (Real.exp (-(Λ * t)) : ℂ) * ρ i j) := by rfl

/-- Entrywise evaluation of `pureDephasingEvolution`. -/
@[simp] theorem pureDephasingEvolution_apply (Λ t : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    pureDephasingEvolution Λ t ρ i j =
      if i = j then ρ i j else (Real.exp (-(Λ * t)) : ℂ) * ρ i j := by rfl

/-- Explicit $2 \times 2$ block form of `pureDephasingEvolution` (Eq. (4)). -/
theorem pureDephasingEvolution_eq_ofMatrix (Λ t : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    pureDephasingEvolution Λ t ρ = CStarMatrix.ofMatrix !![ρ 0 0,
      (Real.exp (-(Λ * t)) : ℂ) * ρ 0 1; (Real.exp (-(Λ * t)) : ℂ) * ρ 1 0, ρ 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- For `0 ≤ Λ * t`, `pureDephasingEvolution Λ t` defines a `QuantumChannel (Fin 2) (Fin 2)`. -/
def pureDephasingChannel (Λ t : ℝ) (hΛt : 0 ≤ Λ * t) : QuantumChannel (Fin 2) (Fin 2) :=
  phaseDampingChannel (1 - Real.exp (-(Λ * t)))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛt)))
    (sub_le_self 1 (Real.exp_nonneg _))

/-- Explicit definition of `pureDephasingChannel`. -/
theorem pureDephasingChannel_def (Λ t : ℝ) (hΛt : 0 ≤ Λ * t) :
    pureDephasingChannel Λ t hΛt = phaseDampingChannel (1 - Real.exp (-(Λ * t)))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛt)))
      (sub_le_self 1 (Real.exp_nonneg _)) := by rfl

/-- Evaluating `pureDephasingChannel Λ t hΛt` agrees with `pureDephasingEvolution Λ t`. -/
@[simp] theorem pureDephasingChannel_apply (Λ t : ℝ) (hΛt : 0 ≤ Λ * t)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    pureDephasingChannel Λ t hΛt ρ = pureDephasingEvolution Λ t ρ := by
  rw [pureDephasingChannel_def, phaseDampingChannel_eq_ofMatrix,
    pureDephasingEvolution_eq_ofMatrix]
  have hsub : 1 - (1 - Real.exp (-(Λ * t))) = Real.exp (-(Λ * t)) := by ring
  rw [hsub]

private lemma tendsto_one_sub_div_pow_complex (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((1 - x / (n : ℝ) : ℝ) : ℂ) ^ n)
      Filter.atTop (nhds (Real.exp (-x) : ℂ)) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (1 - x / (n : ℝ)) ^ n)
      Filter.atTop (nhds (Real.exp (-x))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-x)
  simp_rw [← Complex.ofReal_pow]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal

/-- **Eq. (4)** (off-diagonal convergence):
$((1 - \Lambda t / n)^n)\,\rho_{01} \to e^{-\Lambda t}\,\rho_{01}$ as $n \to \infty$. -/
theorem tendsto_iter_phaseDamping_offDiag (Λ t : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ ((1 - (Λ * t) / (n : ℝ) : ℝ) : ℂ) ^ n * ρ 0 1)
      Filter.atTop (nhds ((Real.exp (-(Λ * t)) : ℂ) * ρ 0 1)) :=
  (tendsto_one_sub_div_pow_complex (Λ * t)).mul_const (ρ 0 1)

/-- Symmetric off-diagonal convergence `(1, 0)` for Eq. (4). -/
theorem tendsto_iter_phaseDamping_offDiag_symm (Λ t : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ ((1 - (Λ * t) / (n : ℝ) : ℝ) : ℂ) ^ n * ρ 1 0)
      Filter.atTop (nhds ((Real.exp (-(Λ * t)) : ℂ) * ρ 1 0)) :=
  (tendsto_one_sub_div_pow_complex (Λ * t)).mul_const (ρ 1 0)

/-- Full matrix convergence (**Eq. (4)**) in `CStarMatrix (Fin 2) (Fin 2) ℂ` to
`pureDephasingEvolution Λ t ρ`. -/
theorem tendsto_iterPhaseDampingChannel (Λ t : ℝ)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) (Φ : ℕ → CStarMatrix (Fin 2) (Fin 2) ℂ)
    (hΦ : ∃ N : ℕ, ∀ n, N ≤ n → ∃ (hp0 : 0 ≤ Λ * t / (n : ℝ)) (hp1 : Λ * t / (n : ℝ) ≤ 1),
      Φ n = iterPhaseDampingChannel (Λ * t / (n : ℝ)) hp0 hp1 n ρ) :
    Filter.Tendsto Φ Filter.atTop (nhds (pureDephasingEvolution Λ t ρ)) := by
  obtain ⟨N, hN⟩ := hΦ
  have hpi : Filter.Tendsto (fun n (i j : Fin 2) ↦ Φ n i j) Filter.atTop
      (nhds fun i j ↦ pureDephasingEvolution Λ t ρ i j) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    have hcoeff : ∀ᶠ n in Filter.atTop,
        Φ n i j = if i = j then ρ i j else ((1 - (Λ * t) / (n : ℝ) : ℝ) : ℂ) ^ n * ρ i j := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hp0, hp1, hEq⟩ := hN n hn
      rw [hEq, iterPhaseDampingChannel_eq_ofMatrix]
      fin_cases i <;> fin_cases j <;> rfl
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hcoeff) ?_
    fin_cases i <;> fin_cases j
    · exact tendsto_const_nhds
    · exact tendsto_iter_phaseDamping_offDiag Λ t ρ
    · exact tendsto_iter_phaseDamping_offDiag_symm Λ t ρ
    · exact tendsto_const_nhds
  exact hpi

/-- Existence of genuinely instantiated `n`-step channels `phaseDampingChannel (Λ * t / n)`
converging to `pureDephasingChannel Λ t hΛt ρ`. -/
theorem exists_iterPhaseDampingChannel_tendsto (Λ t : ℝ) (hΛt : 0 ≤ Λ * t)
    (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ∃ (N : ℕ) (Φ : ∀ n ≥ N, QuantumChannel (Fin 2) (Fin 2)),
      (∀ n (hn : N ≤ n), ∃ (hp0 : 0 ≤ Λ * t / (n : ℝ)) (hp1 : Λ * t / (n : ℝ) ≤ 1),
        Φ n hn = iterPhaseDampingChannel (Λ * t / (n : ℝ)) hp0 hp1 n) ∧
      Filter.Tendsto (fun n : ℕ ↦ if hn : N ≤ n then Φ n hn ρ else ρ)
        Filter.atTop (nhds (pureDephasingChannel Λ t hΛt ρ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Λ * t)
  have hp0 (n : ℕ) : 0 ≤ Λ * t / (n : ℝ) := div_nonneg hΛt (Nat.cast_nonneg n)
  have hp1 {n : ℕ} (hn : N ≤ n) : Λ * t / (n : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (hN.trans (Nat.cast_le.mpr hn)) (Nat.cast_nonneg n)
  refine ⟨N, fun n hn ↦ iterPhaseDampingChannel (Λ * t / (n : ℝ)) (hp0 n) (hp1 hn) n,
    fun n hn ↦ ⟨hp0 n, hp1 hn, rfl⟩, ?_⟩
  rw [pureDephasingChannel_apply]
  refine tendsto_iterPhaseDampingChannel Λ t ρ _ ⟨N, fun n hn ↦ ⟨hp0 n, hp1 hn, ?_⟩⟩
  split_ifs
  rfl

end IteratedContinuousTime

/-! ### 4. Concrete qubit state witnesses -/

section Witnesses

/-- Coherent qubit superposition $|+\rangle\langle +|$ built from `![1 / √2, 1 / √2]`. -/
def plusState : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.pureState ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

/-- Explicit definition of `plusState`. -/
theorem plusState_def :
    plusState = CStarMatrix.pureState ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)] := by rfl

private lemma inv_sqrt_two_mul_star_self :
    (1 / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
  have hstar : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by simp
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [hstar, one_div_mul_one_div, hsq]

/-- Every entry of `plusState` equals `1 / 2`. -/
@[simp] theorem plusState_apply (i j : Fin 2) : plusState i j = (1 / 2 : ℂ) := by
  rw [plusState_def, CStarMatrix.pureState_apply]
  fin_cases i <;> fin_cases j <;> exact inv_sqrt_two_mul_star_self

/-- `plusState` is a genuine qubit density matrix (`IsDensityMatrix`). -/
theorem isDensityMatrix_plusState : CStarMatrix.IsDensityMatrix plusState := by
  rw [plusState_def]
  refine CStarMatrix.isDensityMatrix_pureState ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [inv_sqrt_two_mul_star_self]
  norm_num

/-- Applying `phaseDampingChannel p hp0 hp1` to `plusState` preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_phaseDamping_plusState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    CStarMatrix.IsDensityMatrix (phaseDampingChannel p hp0 hp1 plusState) :=
  (phaseDampingChannel p hp0 hp1).map_isDensityMatrix isDensityMatrix_plusState

/-- Exact damped density matrix obtained by applying `phaseDampingChannel` to `plusState`. -/
theorem phaseDampingChannel_plusState_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    phaseDampingChannel p hp0 hp1 plusState = CStarMatrix.ofMatrix
      !![(1 / 2 : ℂ), ((1 - p : ℝ) : ℂ) / 2; ((1 - p : ℝ) : ℂ) / 2, (1 / 2 : ℂ)] := by
  rw [phaseDampingChannel_eq_ofMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv]

/-- Non-triviality witness: for `0 < p ≤ 1`, `phaseDampingChannel p hp0 hp1 ≠ QuantumChannel.id`.
-/
theorem phaseDampingChannel_ne_id_of_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    phaseDampingChannel p hp0.le hp1 ≠ QuantumChannel.id (Fin 2) := by
  intro h
  have h01 := congrArg (fun Φ : QuantumChannel (Fin 2) (Fin 2) ↦ Φ plusState 0 1) h
  rw [phaseDampingChannel_plusState_eq, QuantumChannel.id_apply, plusState_apply] at h01
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  have hre := congrArg Complex.re h01
  simp at hre
  linarith

/-- At `p = 1`, `phaseDampingChannel` maps `plusState` to the maximally mixed state `(1/2) • 1`.
-/
theorem phaseDampingChannel_one_plusState :
    phaseDampingChannel 1 zero_le_one le_rfl plusState =
      (1 / 2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [phaseDampingChannel_plusState_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CStarMatrix.smul_apply, Complex.real_smul]

end Witnesses

end Papers.arxiv_2511_09990
end
end
