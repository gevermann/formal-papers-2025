module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and
   Mixing", arXiv:2503.06546 (v1), https://arxiv.org/abs/2503.06546. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06546.Defs
public import Papers.arxiv_2503_06546.MarkovDobrushin

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Ergodic and Mixing Translation-Invariant MPS and Infinite-Volume Convergence

This module formalizes the translation-invariant Matrix Product State (MPS) channel, ergodicity
and mixing predicates (`IsErgodicMPS`, `IsMixingMPS`), the projective limiting infinite-volume
state `tiMPSLimitState`, and Theorem 5.6 from
Section 5 of Abdessatar Souissi and Amenallah Andolsi, *Dynamics of
Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and Mixing*,
`arXiv:2503.06546v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_06546.tiSiteCPMap`,
  `Papers.arxiv_2503_06546.tiSiteCPMap_eq_markovOperator`,
  `Papers.arxiv_2503_06546.isQuantumChannel_tiSiteCPMap_iff_satisfiesMPSGauge`,
  `Papers.arxiv_2503_06546.siteMapRegion_const`,
  `Papers.arxiv_2503_06546.obsTransferOp_const_one`,
  `Papers.arxiv_2503_06546.exists_satisfiesMPSGauge_tiSiteCPMap_ne_krausChannel`:
  translation-invariant site channel $\Phi(M) = \sum_i A_i^\dagger M A_i$ (the Markov operator
  dual to `Matrix.krausChannel A`), equivalence between channel trace-preservation and the
  right-canonical gauge $\sum_i A_i A_i^\dagger = I_D$, power formulas, and `\eqref{eq_M_nonTI}`
  discrepancy witness.
- `Papers.arxiv_2503_06546.IsErgodicMPS`, `Papers.arxiv_2503_06546.IsMixingMPS`:
  ergodicity and mixing of translation-invariant MPS tensors (Definition 5.2).
- `Papers.arxiv_2503_06546.tiMPSLimitLocalFunctional`,
  `Papers.arxiv_2503_06546.tiMPSLimitState`,
  `Papers.arxiv_2503_06546.tiMPSLimitState_mem_stateSpace`,
  `Papers.arxiv_2503_06546.tiMPSLimitState_embed`,
  `Papers.arxiv_2503_06546.tiMPSLimitState_embed_eq_sum`: projective limiting state
  `\label{lim-phi-hilbert}` on `spinChainAlgebra S`.
- `Papers.arxiv_2503_06546.tendsto_mpsNormConst_one_of_isMixingMPS`,
  `Papers.arxiv_2503_06546.eventually_pos_mpsNormConst_of_isMixingMPS`,
  `Papers.arxiv_2503_06546.isInfiniteVolumeMPS_tiMPSLimitState_of_isMixingMPS`,
  `Papers.arxiv_2503_06546.existsUnique_infiniteVolumeMPS_of_isMixingMPS`,
  `Papers.arxiv_2503_06546.existsUnique_infiniteVolumeMPS_of_markovDobrushinTrace_pos`:
  Theorem 5.6, establishing normalization convergence
  $\mathcal{N}(n) \to 1$, unique infinite-volume weak-* limit state, and the Hilbert-basis formula
  `\label{lim-phi-hilbert}`.
- `Papers.arxiv_2503_06546.exists_satisfiesMPSGauge_normConst_one_eq_zero`:
  Pauli-tensor mixing MPS witness with $\mathcal{N}(1) = 0$ and $\mathcal{N}(n) \to 1$, showing
  only eventual positivity of $\mathcal{N}(n)$ holds in general.

## Source correspondence

- Section 5, Definition 5.2 (`main.tex` lines 491–497) and eqs. (19)–(20)
  (lines 562–577): `tiSiteCPMap`, `tiSiteCPMap_eq_markovOperator`, `IsErgodicMPS`,
  `IsMixingMPS`, `obsTransferOp_const_one`.
- Section 5, Theorem 5.6 (`\label{thm_ergMPS}`, eq. `\label{lim-phi-hilbert}`, `main.tex`
  lines 591–621): `tiMPSLimitState`, `tiMPSLimitState_embed_eq_sum`,
  `tendsto_mpsNormConst_one_of_isMixingMPS`, `existsUnique_infiniteVolumeMPS_of_isMixingMPS`,
  `existsUnique_infiniteVolumeMPS_of_markovDobrushinTrace_pos`.

## Formalization Notes

1. **Kraus adjoint order and dimension in `\eqref{eq_M_nonTI}` (`arXiv:2503.06546v1` Section 5,
   `main.tex` lines 553–557 vs. `\eqref{eq-Phi}` lines 562–565)**: line 555 writes
   $\Phi(M) = \sum_{i \in I} A_i M A_i^\dagger$ on $\mathbb{M}_d(\mathbb{C})$ instead of
   $\Phi(M) = \sum_i A_i^\dagger M A_i$ on $\mathbb{M}_D(\mathbb{C})$. Under the gauge condition
   `\eqref{eq_sumAkAkd1}`, `tiSiteCPMap A` is CPTP whereas `Matrix.krausChannel A` can differ and
   fail trace preservation (`exists_satisfiesMPSGauge_tiSiteCPMap_ne_krausChannel`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06546

open Filter Matrix CStarAlgebra
open scoped BigOperators ComplexOrder Kronecker Matrix Topology

/-! ### 1. Translation-Invariant MPS Channel and Gauge Characterization -/

section TranslationInvariantChannel

/-- Translation-invariant site completely positive map `\label{eq-Phi}`:
$\Phi(M) = \sum_{i \in S} A_i^\dagger M A_i$. -/
def tiSiteCPMap {S D : Type*} [Fintype S] [Fintype D]
    (A : S → Matrix D D ℂ) : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ :=
  siteCPMap (fun _ ↦ A) 0

theorem tiSiteCPMap_def {S D : Type*} [Fintype S] [Fintype D]
    (A : S → Matrix D D ℂ) :
    tiSiteCPMap A = siteCPMap (fun _ ↦ A) 0 := by rfl

@[simp]
theorem tiSiteCPMap_apply {S D : Type*} [Fintype S] [Fintype D]
    (A : S → Matrix D D ℂ) (M : Matrix D D ℂ) :
    tiSiteCPMap A M = ∑ i : S, (A i)ᴴ * M * A i := by
  rw [tiSiteCPMap_def, siteCPMap_apply]

theorem siteCPMap_const {S D : Type*} [Fintype S] [Fintype D]
    (A : S → Matrix D D ℂ) (k : ℕ) :
    siteCPMap (fun _ ↦ A) k = tiSiteCPMap A := by
  ext M r s
  simp only [siteCPMap_apply, tiSiteCPMap_apply]

theorem siteMapRegion_const {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : S → Matrix D D ℂ) (m len : ℕ) :
    siteMapRegion (fun _ ↦ A) m len = (tiSiteCPMap A) ^ len := by
  induction len generalizing m with
  | zero =>
    rw [siteMapRegion_zero, pow_zero]
    rfl
  | succ len ih =>
    rw [siteMapRegion_succ, ih (m + 1), siteCPMap_const, pow_succ]
    rfl

theorem isCompletelyPositiveMap_tiSiteCPMap {S D : Type*} [Fintype S] [Fintype D]
    (A : S → Matrix D D ℂ) :
    Matrix.IsCompletelyPositiveMap (tiSiteCPMap A) :=
  isCompletelyPositiveMap_siteCPMap (fun _ ↦ A) 0

/-- `tiSiteCPMap A` is the Markov operator dual to `Matrix.krausChannel A`. -/
theorem tiSiteCPMap_eq_markovOperator {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : S → Matrix D D ℂ) :
    tiSiteCPMap A = markovOperator (Matrix.krausChannel A) := by
  rw [tiSiteCPMap_def, siteCPMap_eq_markovOperator]

/-- `tiSiteCPMap A` equals `Matrix.adjointMap (Matrix.krausChannel A)`. -/
theorem tiSiteCPMap_eq_adjointMap {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : S → Matrix D D ℂ) :
    tiSiteCPMap A = Matrix.adjointMap (Matrix.krausChannel A) := by
  rw [tiSiteCPMap_eq_markovOperator, markovOperator_def]

theorem satisfiesMPSGauge_const_iff {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : S → Matrix D D ℂ} :
    SatisfiesMPSGauge (fun _ ↦ A) ↔ (∑ i : S, A i * (A i)ᴴ) = 1 := by
  rw [satisfiesMPSGauge_iff]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

theorem isQuantumChannel_tiSiteCPMap {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : S → Matrix D D ℂ} (hA : SatisfiesMPSGauge (fun _ ↦ A)) :
    Matrix.IsQuantumChannel (tiSiteCPMap A) :=
  isQuantumChannel_siteCPMap hA 0

private theorem trace_tiSiteCPMap_eq {S D : Type*} [Fintype S] [Fintype D]
    (A : S → Matrix D D ℂ) (M : Matrix D D ℂ) :
    (tiSiteCPMap A M).trace = ((∑ i : S, A i * (A i)ᴴ) * M).trace := by
  rw [tiSiteCPMap_apply, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

private theorem trace_mul_single {D : Type*} [Fintype D] [DecidableEq D]
    (B : Matrix D D ℂ) (i j : D) :
    (B * Matrix.single j i (1 : ℂ)).trace = B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [Ne.symm hki]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- `tiSiteCPMap A` is a quantum channel if and only if $\sum_i A_i A_i^\dagger = I_D$. -/
theorem isQuantumChannel_tiSiteCPMap_iff {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : S → Matrix D D ℂ} :
    Matrix.IsQuantumChannel (tiSiteCPMap A) ↔ (∑ i : S, A i * (A i)ᴴ) = 1 := by
  refine ⟨fun hqc ↦ ?_, fun hsum ↦ ?_⟩
  · have htp := (Matrix.isTracePreservingMap_iff).mp hqc.isTracePreservingMap
    ext i j
    have hM := htp (Matrix.single j i (1 : ℂ))
    rw [trace_tiSiteCPMap_eq, trace_mul_single] at hM
    exact hM.trans (by simpa using trace_mul_single (1 : Matrix D D ℂ) i j)
  · exact isQuantumChannel_tiSiteCPMap (satisfiesMPSGauge_const_iff.mpr hsum)

/-- `tiSiteCPMap A` is a quantum channel if and only if `SatisfiesMPSGauge (fun _ ↦ A)`. -/
theorem isQuantumChannel_tiSiteCPMap_iff_satisfiesMPSGauge {S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq D] {A : S → Matrix D D ℂ} :
    Matrix.IsQuantumChannel (tiSiteCPMap A) ↔ SatisfiesMPSGauge (fun _ ↦ A) :=
  isQuantumChannel_tiSiteCPMap_iff.trans satisfiesMPSGauge_const_iff.symm

/-- Discrepancy witness for `\eqref{eq_M_nonTI}` (`main.tex` lines 553–557 vs. `\eqref{eq-Phi}`):
under `SatisfiesMPSGauge (fun _ ↦ A)`, `tiSiteCPMap A` ($\sum_i A_i^\dagger M A_i$) is a quantum
channel whereas `Matrix.krausChannel A` ($\sum_i A_i M A_i^\dagger$) can differ and fail trace
preservation. -/
theorem exists_satisfiesMPSGauge_tiSiteCPMap_ne_krausChannel :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      SatisfiesMPSGauge (fun _ ↦ A) ∧ Matrix.IsQuantumChannel (tiSiteCPMap A) ∧
      tiSiteCPMap A ≠ Matrix.krausChannel A ∧
      ¬ Matrix.IsTracePreservingMap (Matrix.krausChannel A) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.single 0 0 1, Matrix.single 1 0 1]
  have hgauge : SatisfiesMPSGauge (fun _ ↦ A) := by
    rw [satisfiesMPSGauge_const_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Fin.sum_univ_two]
  have hqc : Matrix.IsQuantumChannel (tiSiteCPMap A) := isQuantumChannel_tiSiteCPMap hgauge
  have hne : tiSiteCPMap A ≠ Matrix.krausChannel A := by
    intro heq
    have h00 := congr_arg (fun T ↦ T (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
    simp [tiSiteCPMap_apply, Matrix.krausChannel_apply, A, Fin.sum_univ_two] at h00
  have hnotp : ¬ Matrix.IsTracePreservingMap (Matrix.krausChannel A) := by
    intro htp
    have htr := htp (Matrix.single 1 1 (1 : ℂ))
    simp [Matrix.krausChannel_apply, A, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply] at htr
  exact ⟨A, hgauge, hqc, hne, hnotp⟩

/-- Identity observable transfer operator identity (`main.tex` line 576):
$\widehat{\mathrm{id}_{[0,N)}} = \Phi^N$. -/
theorem obsTransferOp_const_one {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (N : ℕ) :
    obsTransferOp (fun _ ↦ A) 0 N 1 = (tiSiteCPMap A) ^ N := by
  rw [obsTransferOp_one, siteMapRegion_const]

end TranslationInvariantChannel

/-! ### 2. Ergodic and Mixing Translation-Invariant MPS -/

section ErgodicMixingMPS

variable {S D : Type*} [Fintype S] [Fintype D]

/-- A translation-invariant MPS `A` is *ergodic* (Definition 5.2) if its site channel
`tiSiteCPMap A` is ergodic. -/
def IsErgodicMPS (A : S → Matrix D D ℂ) : Prop :=
  IsErgodicChannel (tiSiteCPMap A)

theorem isErgodicMPS_def (A : S → Matrix D D ℂ) :
    IsErgodicMPS A = IsErgodicChannel (tiSiteCPMap A) := by rfl

@[simp]
theorem isErgodicMPS_iff {A : S → Matrix D D ℂ} :
    IsErgodicMPS A ↔ IsErgodicChannel (tiSiteCPMap A) := by rfl

/-- A translation-invariant MPS `A` is *mixing* (Definition 5.2) if its site channel
`tiSiteCPMap A` is mixing. -/
def IsMixingMPS (A : S → Matrix D D ℂ) : Prop :=
  IsMixingChannel (tiSiteCPMap A)

theorem isMixingMPS_def (A : S → Matrix D D ℂ) :
    IsMixingMPS A = IsMixingChannel (tiSiteCPMap A) := by rfl

@[simp]
theorem isMixingMPS_iff {A : S → Matrix D D ℂ} :
    IsMixingMPS A ↔ IsMixingChannel (tiSiteCPMap A) := by rfl

theorem IsErgodicMPS.isQuantumChannel {A : S → Matrix D D ℂ} (hA : IsErgodicMPS A) :
    Matrix.IsQuantumChannel (tiSiteCPMap A) :=
  (isErgodicChannel_iff.mp (isErgodicMPS_iff.mp hA)).1

theorem IsMixingMPS.isQuantumChannel {A : S → Matrix D D ℂ} (hA : IsMixingMPS A) :
    Matrix.IsQuantumChannel (tiSiteCPMap A) :=
  (isMixingChannel_iff.mp (isMixingMPS_iff.mp hA)).1

theorem IsMixingMPS.isErgodicMPS {A : S → Matrix D D ℂ} (hA : IsMixingMPS A) :
    IsErgodicMPS A :=
  (isMixingMPS_iff.mp hA).isErgodicChannel

theorem IsErgodicMPS.existsUnique_invariant_densityMatrix {A : S → Matrix D D ℂ}
    (hA : IsErgodicMPS A) :
    ∃! ρ : Matrix D D ℂ, ρ.IsDensityMatrix ∧ tiSiteCPMap A ρ = ρ :=
  (isErgodicChannel_iff.mp (isErgodicMPS_iff.mp hA)).2

theorem IsMixingMPS.existsUnique_invariant_densityMatrix {A : S → Matrix D D ℂ}
    (hA : IsMixingMPS A) :
    ∃! ρ : Matrix D D ℂ, ρ.IsDensityMatrix ∧ tiSiteCPMap A ρ = ρ :=
  hA.isErgodicMPS.existsUnique_invariant_densityMatrix

theorem IsMixingMPS.nonempty_bond {A : S → Matrix D D ℂ} (hA : IsMixingMPS A) : Nonempty D := by
  rcases (isMixingChannel_iff.mp (isMixingMPS_iff.mp hA)).2 with ⟨_, hρ, _⟩
  exact hρ.nonempty

end ErgodicMixingMPS

/-! ### 3. Projective Limiting Infinite-Volume MPS State -/

section LimitingState

private theorem superopTrace_stationaryChannel_comp {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Matrix D D ℂ) (T : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace ((stationaryChannel ρ).comp T) =
      ∑ α : D, ∑ β : D, ρ α β * (T (Matrix.single α β (1 : ℂ))).trace := by
  rw [superopTrace_def]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [LinearMap.comp_apply, stationaryChannel_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem superopTrace_stationaryChannel_comp_eq_trace {D : Type*} [Fintype D]
    [DecidableEq D] (ρ : Matrix D D ℂ) (T : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace ((stationaryChannel ρ).comp T) = (T ρ).trace := by
  rw [superopTrace_stationaryChannel_comp]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show Matrix.single α β (ρ α β) = ρ α β • Matrix.single α β (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.trace_smul, smul_eq_mul]

private theorem superopTrace_stationaryChannel {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Matrix D D ℂ) :
    superopTrace (stationaryChannel ρ) = ρ.trace := by
  simpa using superopTrace_stationaryChannel_comp_eq_trace ρ LinearMap.id

private theorem finToPrefixStarAlgEquiv_symm_cstarSpinInclusion_succ {S : Type*} [Fintype S]
    [DecidableEq S] (N : ℕ) (X : prefixLocalAlgebra S N) :
    (finToPrefixStarAlgEquiv S (N + 1)).symm
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ N)) X) =
      CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm ((finToPrefixStarAlgEquiv S N).symm X) ⊗ₖ
            CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 1 → S) (Fin 1 → S) ℂ)).submatrix
          (finAddFunEquiv S N 1) (finAddFunEquiv S N 1)) := by
  ext f g
  rw [finToPrefixStarAlgEquiv_symm_apply, cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
    TauCeti.QuantumSpin.inclusion_apply]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    finAddFunEquiv_apply, CStarMatrix.ofMatrix_symm_apply]
  have hagree : (∀ i : prefixRegion (N + 1), (i : ℕ) ∉ prefixRegion N →
      (prefixConfigEquiv S (N + 1)).symm f i = (prefixConfigEquiv S (N + 1)).symm g i) ↔
      (fun j : Fin 1 ↦ f (Fin.natAdd N j)) = fun j : Fin 1 ↦ g (Fin.natAdd N j) := by
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun heq i hi ↦ ?_⟩
    · have hjmem : N ∈ prefixRegion (N + 1) := mem_prefixRegion.mpr (by omega)
      have hjnot : N ∉ prefixRegion N := by rw [mem_prefixRegion]; omega
      have hj := h ⟨N, hjmem⟩ hjnot
      simp only [prefixConfigEquiv_symm_apply] at hj
      have hidx : Fin.natAdd N j = ⟨N, Nat.lt_succ_self N⟩ :=
        Fin.ext (by simp [Fin.eq_zero j])
      rw [hidx]
      exact hj
    · have himem : i.1 < N + 1 := mem_prefixRegion.mp i.2
      have hin : ¬ i.1 < N := fun hlt ↦ hi (mem_prefixRegion.mpr hlt)
      have hiN : i.1 = N := by omega
      have h0 : f ⟨N, Nat.lt_succ_self N⟩ = g ⟨N, Nat.lt_succ_self N⟩ := congr_fun heq 0
      simp only [prefixConfigEquiv_symm_apply]
      have hif : (⟨i.1, himem⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hiN
      rw [hif, h0]
  by_cases htail : (fun j : Fin 1 ↦ f (Fin.natAdd N j)) = fun j : Fin 1 ↦ g (Fin.natAdd N j)
  · have hcond : ∀ i : prefixRegion (N + 1), (i : ℕ) ∉ prefixRegion N →
        (prefixConfigEquiv S (N + 1)).symm f i = (prefixConfigEquiv S (N + 1)).symm g i :=
      hagree.mpr htail
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), htail, CStarMatrix.one_apply_eq _,
      mul_one, finToPrefixStarAlgEquiv_symm_apply]
    congr 1 <;> ext ⟨k, hk⟩ <;> simp [Finset.restrict₂]
  · have hcond : ¬ ∀ i : prefixRegion (N + 1), (i : ℕ) ∉ prefixRegion N →
        (prefixConfigEquiv S (N + 1)).symm f i = (prefixConfigEquiv S (N + 1)).symm g i :=
      fun h ↦ htail (hagree.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), CStarMatrix.one_apply_ne htail, mul_zero]

private theorem obsTransferOp_const_cstarSpinInclusion_succ {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (N : ℕ)
    (X : prefixLocalAlgebra S N) :
    obsTransferOp (fun _ ↦ A) 0 (N + 1)
        ((finToPrefixStarAlgEquiv S (N + 1)).symm
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ N)) X)) =
      (tiSiteCPMap A).comp
        (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)) := by
  rw [finToPrefixStarAlgEquiv_symm_cstarSpinInclusion_succ, obsTransferOp_kron_eq_comp,
    obsTransferOp_one, siteMapRegion_succ, siteMapRegion_zero, LinearMap.id_comp, siteCPMap_const]

private theorem posSemidef_obsTransferOp_apply {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (N : ℕ)
    {Xfin : CStarMatrix (Fin N → S) (Fin N → S) ℂ} (hX : 0 ≤ Xfin)
    {ρ : Matrix D D ℂ} (hρ : ρ.PosSemidef) :
    (obsTransferOp (fun _ ↦ A) 0 N Xfin ρ).PosSemidef := by
  classical
  have hX_psd : (CStarMatrix.ofMatrix.symm Xfin).PosSemidef := by
    rw [← cstarMatrix_nonneg_iff_posSemidef]; exact hX
  rcases Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hX_psd with ⟨B, hB⟩
  let W : (Fin N → S) → Matrix D D ℂ :=
    fun f ↦ mpsWord (fun _ ↦ A) 0 N (fun k ↦ extendFin f (k - 0))
  let C : (Fin N → S) → Matrix D D ℂ := fun r ↦ ∑ g : Fin N → S, B r g • W g
  have hC_conj : ∀ r : Fin N → S, (C r)ᴴ = ∑ f : Fin N → S, star (B r f) • (W f)ᴴ := fun r ↦ by
    simp [C, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  have heq : obsTransferOp (fun _ ↦ A) 0 N Xfin ρ = ∑ r : Fin N → S, (C r)ᴴ * ρ * C r := by
    have hXentry : ∀ f g : Fin N → S, Xfin f g = ∑ r : Fin N → S, star (B r f) * B r g := by
      intro f g
      have hfg := congr_fun (congr_fun hB f) g
      simpa [CStarMatrix.ofMatrix_symm_apply, Matrix.mul_apply, conjTranspose_apply] using hfg
    symm
    calc
      ∑ r : Fin N → S, (C r)ᴴ * ρ * C r
          = ∑ r : Fin N → S, ∑ f : Fin N → S, ∑ g : Fin N → S,
              (star (B r f) * B r g) • ((W f)ᴴ * ρ * W g) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hC_conj r, Matrix.sum_mul, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            simp only [C, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            exact Finset.sum_congr rfl fun g _ ↦ by rw [mul_comm]
      _ = ∑ f : Fin N → S, ∑ g : Fin N → S, ∑ r : Fin N → S,
              (star (B r f) * B r g) • ((W f)ᴴ * ρ * W g) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm
      _ = obsTransferOp (fun _ ↦ A) 0 N Xfin ρ := by
            rw [obsTransferOp_apply]
            refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
            rw [hXentry f g, Finset.sum_smul]
  rw [heq]
  have pos_sum : ∀ (s : Finset (Fin N → S)) (f : (Fin N → S) → Matrix D D ℂ),
      (∀ r ∈ s, (f r).PosSemidef) → (∑ r ∈ s, f r).PosSemidef := fun s f hf ↦ by
    induction s using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  exact pos_sum Finset.univ _ fun r _ ↦ by
    simpa only [Matrix.conjTranspose_conjTranspose] using hρ.mul_mul_conjTranspose_same (C r)ᴴ

/-- Local limiting functional on `prefixLocalAlgebra S N` for a translation-invariant MPS `A`
and `ρ_star`: $X \mapsto \mathrm{Tr}(\Phi_* \circ \hat{X}) = \mathrm{Tr}(\hat{X}(\rho_*))$. -/
def tiMPSLimitLocalFunctional {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D]
    (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ) (N : ℕ) :
    WeakDual ℂ (prefixLocalAlgebra S N) :=
  let fLin : prefixLocalAlgebra S N →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦
        superopTrace ((stationaryChannel ρ_star).comp
          (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)))
      map_add' := fun X Y ↦ by
        rw [map_add, obsTransferOp_add, LinearMap.comp_add, superopTrace_add]
      map_smul' := fun c X ↦ by
        rw [map_smul, obsTransferOp_smul, LinearMap.comp_smul, superopTrace_smul, smul_eq_mul,
          RingHom.id_apply] }
  let toMat : prefixLocalAlgebra S N →L[ℂ] Matrix (prefixRegion N → S) (prefixRegion N → S) ℂ :=
    CStarMatrix.ofMatrixL.symm.toContinuousLinearMap
  let fMat : Matrix (prefixRegion N → S) (prefixRegion N → S) ℂ →L[ℂ] ℂ :=
    (fLin.comp CStarMatrix.ofMatrixₗ.toLinearMap).toContinuousLinearMap
  StrongDual.toWeakDual (fMat.comp toMat)

@[simp]
theorem tiMPSLimitLocalFunctional_apply {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ) (N : ℕ)
    (X : prefixLocalAlgebra S N) :
    tiMPSLimitLocalFunctional A ρ_star N X =
      superopTrace ((stationaryChannel ρ_star).comp
        (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X))) := by
  change ((CStarMatrix.ofMatrixₗ.toLinearMap) (CStarMatrix.ofMatrixL.symm X) |> fun M ↦
    superopTrace ((stationaryChannel ρ_star).comp
      (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm M)))) = _
  rw [LinearEquiv.coe_coe, show CStarMatrix.ofMatrixₗ (CStarMatrix.ofMatrixL.symm X) = X from
    CStarMatrix.ofMatrix.apply_symm_apply X]

theorem tiMPSLimitLocalFunctional_eq_trace {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ) (N : ℕ)
    (X : prefixLocalAlgebra S N) :
    tiMPSLimitLocalFunctional A ρ_star N X =
      (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X) ρ_star).trace := by
  rw [tiMPSLimitLocalFunctional_apply, superopTrace_stationaryChannel_comp_eq_trace]

theorem tiMPSLimitLocalFunctional_eq_sum {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ) (N : ℕ)
    (X : prefixLocalAlgebra S N) :
    tiMPSLimitLocalFunctional A ρ_star N X =
      ∑ α : D, ∑ β : D, ρ_star α β *
        (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)
          (Matrix.single α β (1 : ℂ))).trace := by
  rw [tiMPSLimitLocalFunctional_apply, superopTrace_stationaryChannel_comp]

private theorem isQuantumChannel_pow_ti {S D : Type*} [Fintype S] [Fintype D]
    {A : S → Matrix D D ℂ} (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (n : ℕ) :
    Matrix.IsQuantumChannel ((tiSiteCPMap A) ^ n) := by
  induction n with
  | zero => exact Matrix.IsQuantumChannel.id
  | succ n ih =>
    rw [pow_succ']
    exact hA.comp ih

/-- For any quantum channel `tiSiteCPMap A` and density matrix `ρ_star`, the limiting local
functionals form a projective sequence of quantum states. -/
theorem isProjectiveStateSeq_tiMPSLimitLocalFunctional {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ}
    {ρ_star : Matrix D D ℂ} (hA : Matrix.IsQuantumChannel (tiSiteCPMap A))
    (hρ : ρ_star.IsDensityMatrix) :
    IsProjectiveStateSeq (tiMPSLimitLocalFunctional A ρ_star) := by
  rw [isProjectiveStateSeq_iff]
  refine ⟨fun N ↦ ?_, fun N X ↦ ?_⟩
  · rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun X hX ↦ ?_, ?_⟩
    · rw [tiMPSLimitLocalFunctional_eq_trace]
      have hXfin : 0 ≤ (finToPrefixStarAlgEquiv S N).symm X :=
        map_nonneg (finToPrefixStarAlgEquiv S N).symm hX
      have hpsd := posSemidef_obsTransferOp_apply A N hXfin hρ.posSemidef
      exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg
    · rw [tiMPSLimitLocalFunctional_eq_trace, map_one, obsTransferOp_const_one,
        (isQuantumChannel_pow_ti hA N).isTracePreservingMap, hρ.trace]
  · rw [tiMPSLimitLocalFunctional_eq_trace, tiMPSLimitLocalFunctional_eq_trace,
      obsTransferOp_const_cstarSpinInclusion_succ, LinearMap.comp_apply,
      hA.isTracePreservingMap]

/-- Unique global state on `spinChainAlgebra S` extending `tiMPSLimitLocalFunctional A ρ_star`. -/
def tiMPSLimitState {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ)
    (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (hρ : ρ_star.IsDensityMatrix) :
    WeakDual ℂ (spinChainAlgebra S) :=
  (isProjectiveStateSeq_tiMPSLimitLocalFunctional hA hρ).projectiveState

theorem tiMPSLimitState_mem_stateSpace {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ)
    (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (hρ : ρ_star.IsDensityMatrix) :
    tiMPSLimitState A ρ_star hA hρ ∈ TauCeti.stateSpace (spinChainAlgebra S) :=
  (isProjectiveStateSeq_tiMPSLimitLocalFunctional hA hρ).projectiveState_mem_stateSpace

@[simp]
theorem tiMPSLimitState_embed {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ)
    (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (hρ : ρ_star.IsDensityMatrix)
    (N : ℕ) (X : prefixLocalAlgebra S N) :
    tiMPSLimitState A ρ_star hA hρ (quasiLocalSpinEmbed (prefixRegion N) X) =
      tiMPSLimitLocalFunctional A ρ_star N X :=
  (isProjectiveStateSeq_tiMPSLimitLocalFunctional hA hρ).projectiveState_embed N X

theorem tiMPSLimitState_embed_eq_trace {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ)
    (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (hρ : ρ_star.IsDensityMatrix)
    (N : ℕ) (X : prefixLocalAlgebra S N) :
    tiMPSLimitState A ρ_star hA hρ (quasiLocalSpinEmbed (prefixRegion N) X) =
      (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X) ρ_star).trace := by
  rw [tiMPSLimitState_embed, tiMPSLimitLocalFunctional_eq_trace]

/-- Hilbert-basis trace representation `\label{lim-phi-hilbert}` of the limiting state
`tiMPSLimitState`. -/
theorem tiMPSLimitState_embed_eq_sum {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : S → Matrix D D ℂ) (ρ_star : Matrix D D ℂ)
    (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (hρ : ρ_star.IsDensityMatrix)
    (N : ℕ) (X : prefixLocalAlgebra S N) :
    tiMPSLimitState A ρ_star hA hρ (quasiLocalSpinEmbed (prefixRegion N) X) =
      ∑ α : D, ∑ β : D, ρ_star α β *
        (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)
          (Matrix.single α β (1 : ℂ))).trace := by
  rw [tiMPSLimitState_embed, tiMPSLimitLocalFunctional_eq_sum]

theorem eq_tiMPSLimitState_of_forall_embed {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ} {ρ_star : Matrix D D ℂ}
    (hA : Matrix.IsQuantumChannel (tiSiteCPMap A)) (hρ : ρ_star.IsDensityMatrix)
    {φ : WeakDual ℂ (spinChainAlgebra S)}
    (hφ : ∀ (N : ℕ) (X : prefixLocalAlgebra S N),
      φ (quasiLocalSpinEmbed (prefixRegion N) X) = tiMPSLimitLocalFunctional A ρ_star N X) :
    φ = tiMPSLimitState A ρ_star hA hρ := by
  have hseq := isProjectiveStateSeq_tiMPSLimitLocalFunctional (A := A) hA hρ
  rw [isProjectiveStateSeq_def] at hseq
  refine (eq_projectiveSpinState_of_forall_embed prefixRegion_mono prefixRegion_covering
      hseq hφ).trans ?_
  exact (eq_projectiveSpinState_of_forall_embed prefixRegion_mono prefixRegion_covering hseq
    fun N X ↦ tiMPSLimitState_embed A ρ_star hA hρ N X).symm

end LimitingState

/-! ### 4. Theorem 5.6: Convergence and Uniqueness -/

section Theorem56

private theorem tendsto_sum_atTop {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem tendsto_superopTrace_pow_comp {D : Type*} [Fintype D] [DecidableEq D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} {ρ_star : Matrix D D ℂ}
    (hlim : ∀ M : Matrix D D ℂ,
      Tendsto (fun n : ℕ ↦ (Φ ^ n) M) atTop (𝓝 (stationaryChannel ρ_star M)))
    (T : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    Tendsto (fun n : ℕ ↦ superopTrace ((Φ ^ n).comp T)) atTop
      (𝓝 (superopTrace ((stationaryChannel ρ_star).comp T))) := by
  simp_rw [superopTrace_def, LinearMap.comp_apply]
  refine tendsto_sum_atTop Finset.univ fun α _ ↦ tendsto_sum_atTop Finset.univ fun β _ ↦ ?_
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hlim (T (Matrix.single α β 1))) α) β

/-- For any mixing translation-invariant MPS `A`, the normalization constant $\mathcal{N}(n)$
converges to `1` as `n → ∞` (`main.tex` line 614). -/
theorem tendsto_mpsNormConst_one_of_isMixingMPS {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ} (hmix : IsMixingMPS A) :
    Tendsto (fun n : ℕ ↦ mpsNormConst (fun _ ↦ A) n) atTop (𝓝 (1 : ℝ)) := by
  rcases existsUnique_stationary_and_tendsto_pow_of_isMixingChannel (isMixingMPS_iff.mp hmix) with
    ⟨ρ_star, ⟨⟨hρ, _⟩, hlim⟩, _⟩
  have hC : Tendsto (fun n : ℕ ↦ ((mpsNormConst (fun _ ↦ A) n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have heq : (fun n : ℕ ↦ ((mpsNormConst (fun _ ↦ A) n : ℝ) : ℂ)) =
        fun n : ℕ ↦ superopTrace (((tiSiteCPMap A) ^ n).comp LinearMap.id) := by
      ext n; rw [mpsNormConst_eq_superopTrace, siteMapRegion_const, LinearMap.comp_id]
    rw [heq, ← hρ.trace, ← superopTrace_stationaryChannel ρ_star]
    simpa only [LinearMap.comp_id] using tendsto_superopTrace_pow_comp hlim LinearMap.id
  exact ((Complex.continuous_re.tendsto (1 : ℂ)).comp hC).congr fun n ↦ by simp

/-- Normalization constants $\mathcal{N}(n + 1)$ of a mixing MPS are eventually strictly
positive. -/
theorem eventually_pos_mpsNormConst_of_isMixingMPS {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ} (hmix : IsMixingMPS A) :
    ∃ n₀ : ℕ, ∀ k : ℕ, 0 < mpsNormConst (fun _ ↦ A) (n₀ + k + 1) := by
  have hev : ∀ᶠ n in atTop, (0 : ℝ) < mpsNormConst (fun _ ↦ A) n :=
    (tendsto_mpsNormConst_one_of_isMixingMPS hmix).eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  exact ⟨n₀, fun k ↦ hn₀ (n₀ + k + 1) (by omega)⟩

/-- Under `IsMixingMPS A`, `tiMPSLimitState A ρ_star hA hρ` is an infinite-volume MPS state for
`fun _ ↦ A` when `ρ_star` is the invariant density matrix of `tiSiteCPMap A`. -/
theorem isInfiniteVolumeMPS_tiMPSLimitState_of_isMixingMPS {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ} (hmix : IsMixingMPS A)
    {ρ_star : Matrix D D ℂ} (hρ : ρ_star.IsDensityMatrix)
    (hfix : tiSiteCPMap A ρ_star = ρ_star) :
    IsInfiniteVolumeMPS (fun _ ↦ A) (tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ) := by
  rw [isInfiniteVolumeMPS_def]
  refine ⟨tiMPSLimitState_mem_stateSpace A ρ_star hmix.isQuantumChannel hρ, fun N X ↦ ?_⟩
  rcases existsUnique_stationary_and_tendsto_pow_of_isMixingChannel (isMixingMPS_iff.mp hmix) with
    ⟨ρ₀, ⟨⟨hρ₀, hfix₀⟩, hlim₀⟩, _⟩
  rcases hmix.existsUnique_invariant_densityMatrix with ⟨ρ₁, _, huniq⟩
  have hρ_eq : ρ_star = ρ₀ := (huniq ρ_star ⟨hρ, hfix⟩).trans (huniq ρ₀ ⟨hρ₀, hfix₀⟩).symm
  subst hρ_eq
  let T := obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)
  have hnum : Tendsto
      (fun n : ℕ ↦ mpsLocalExpectationNum (fun _ ↦ A) (N + n)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X))
      atTop (𝓝 (tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ
        (quasiLocalSpinEmbed (prefixRegion N) X))) := by
    have heq : (fun n : ℕ ↦ mpsLocalExpectationNum (fun _ ↦ A) (N + n)
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X)) =
        fun n : ℕ ↦ superopTrace (((tiSiteCPMap A) ^ (n + 1)).comp T) := by
      ext n; rw [mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace, siteMapRegion_const]
    rw [heq, tiMPSLimitState_embed, tiMPSLimitLocalFunctional_apply]
    exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_superopTrace_pow_comp hlim₀ T)
  have hden : Tendsto (fun n : ℕ ↦ ((mpsNormConst (fun _ ↦ A) (N + n + 1) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    have hR : Tendsto (fun n : ℕ ↦ mpsNormConst (fun _ ↦ A) (N + n + 1)) atTop (𝓝 (1 : ℝ)) :=
      ((tendsto_mpsNormConst_one_of_isMixingMPS hmix).comp
        (tendsto_add_atTop_nat (N + 1))).congr fun n ↦
          congrArg (mpsNormConst (fun _ ↦ A)) (by omega)
    have hC := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hR
    rw [Complex.ofReal_one] at hC
    exact hC.congr fun _ ↦ rfl
  have hdiv : Tendsto
      (fun n : ℕ ↦ mpsLocalExpectationNum (fun _ ↦ A) (N + n)
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X) /
        ((mpsNormConst (fun _ ↦ A) (N + n + 1) : ℝ) : ℂ))
      atTop (𝓝 (tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ
        (quasiLocalSpinEmbed (prefixRegion N) X))) := by
    have hd := hnum.div hden one_ne_zero
    rw [div_one] at hd
    exact hd.congr fun _ ↦ rfl
  refine hdiv.congr fun n ↦ ?_
  rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply]

/-- Uniqueness of the infinite-volume MPS state for a mixing translation-invariant MPS. -/
theorem eq_tiMPSLimitState_of_isInfiniteVolumeMPS {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ} (hmix : IsMixingMPS A)
    {ρ_star : Matrix D D ℂ} (hρ : ρ_star.IsDensityMatrix)
    (hfix : tiSiteCPMap A ρ_star = ρ_star)
    {φ_inf : WeakDual ℂ (spinChainAlgebra S)}
    (hφ : IsInfiniteVolumeMPS (fun _ ↦ A) φ_inf) :
    φ_inf = tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ := by
  have hlim_state := isInfiniteVolumeMPS_tiMPSLimitState_of_isMixingMPS hmix hρ hfix
  rw [isInfiniteVolumeMPS_def] at hφ hlim_state
  refine eq_tiMPSLimitState_of_forall_embed hmix.isQuantumChannel hρ fun N X ↦ ?_
  rw [← tiMPSLimitState_embed A ρ_star hmix.isQuantumChannel hρ N X]
  exact tendsto_nhds_unique (hφ.2 N X) (hlim_state.2 N X)

/-- Weak-* convergence in `TauCeti.stateSpace (spinChainAlgebra S)` of the eventually well-defined
canonical extensions `localSpinStateExtend (prefixRegion (n₀ + k)) ...`. -/
theorem tendsto_weakStar_localSpinStateExtend_of_isInfiniteVolumeMPS {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ}
    {φ_inf : WeakDual ℂ (spinChainAlgebra S)} (hφ : IsInfiniteVolumeMPS (fun _ ↦ A) φ_inf)
    {n₀ : ℕ} (hpos : ∀ k : ℕ, 0 < mpsNormConst (fun _ ↦ A) (n₀ + k + 1)) :
    Tendsto (fun k : ℕ ↦
        localSpinStateExtend (prefixRegion (n₀ + k)) (mpsHeisenbergState (fun _ ↦ A) (n₀ + k))
          (mpsHeisenbergState_mem_stateSpace (hpos k)))
      atTop (𝓝 φ_inf) := by
  have hφ_mem : φ_inf ∈ TauCeti.stateSpace (spinChainAlgebra S) :=
    (isInfiniteVolumeMPS_def (fun _ ↦ A) φ_inf ▸ hφ).1
  rw [tendsto_stateSpace_quasiLocalSpin_iff prefixRegion_mono prefixRegion_covering
    (fun k ↦ localSpinStateExtend_mem_stateSpace _ _ _) hφ_mem]
  intro N X
  have hconv : Tendsto (fun m : ℕ ↦
      mpsHeisenbergState (fun _ ↦ A) (N + m)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N m)) X))
      atTop (𝓝 (φ_inf (quasiLocalSpinEmbed (prefixRegion N) X))) :=
    (isInfiniteVolumeMPS_def (fun _ ↦ A) φ_inf ▸ hφ).2 N X
  have hidx : Tendsto (fun k : ℕ ↦ n₀ + k - N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨N + b, fun k hk ↦ by omega⟩
  refine Tendsto.congr' ?_ (hconv.comp hidx)
  refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have hNk : N ≤ n₀ + k := by omega
  have heq_idx : N + (n₀ + k - N) = n₀ + k := by omega
  have hst : ∀ {m n : ℕ} (hmn : m = n) (hm : N ≤ m) (hn : N ≤ n),
      mpsHeisenbergState (fun _ ↦ A) m (cstarSpinInclusion (prefixRegion_mono hm) X) =
        mpsHeisenbergState (fun _ ↦ A) n (cstarSpinInclusion (prefixRegion_mono hn) X) := by
    rintro m n rfl _ _; rfl
  rw [Function.comp_apply, hst heq_idx (Nat.le_add_right N _) hNk,
    ← localSpinStateExtend_embed_of_subset (prefixRegion_mono hNk)]

/-- **Theorem 5.6 (`\label{thm_ergMPS}`, mixing formulation)**: every mixing translation-invariant
MPS `{A_i}` has a unique invariant density matrix `ρ_star`, a unique infinite-volume MPS state
`φ_inf` satisfying `\label{lim-phi-hilbert}`, and weak-* convergence of eventually normalized
local MPS state extensions. -/
theorem existsUnique_infiniteVolumeMPS_of_isMixingMPS {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] {A : S → Matrix D D ℂ}
    (hmix : IsMixingMPS A) :
    ∃ ρ_star : Matrix D D ℂ, ∃ (hρ : ρ_star.IsDensityMatrix),
      tiSiteCPMap A ρ_star = ρ_star ∧
      (∀ σ : Matrix D D ℂ, σ.IsDensityMatrix → tiSiteCPMap A σ = σ → σ = ρ_star) ∧
      IsInfiniteVolumeMPS (fun _ ↦ A) (tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ) ∧
      (∀ φ_inf : WeakDual ℂ (spinChainAlgebra S),
        IsInfiniteVolumeMPS (fun _ ↦ A) φ_inf →
          φ_inf = tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ) ∧
      (∀ (N : ℕ) (X : prefixLocalAlgebra S N),
        tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ
            (quasiLocalSpinEmbed (prefixRegion N) X) =
          ∑ α : D, ∑ β : D, ρ_star α β *
            (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)
              (Matrix.single α β (1 : ℂ))).trace) ∧
      (∃ (n₀ : ℕ) (hpos : ∀ k : ℕ, 0 < mpsNormConst (fun _ ↦ A) (n₀ + k + 1)),
        Tendsto (fun k : ℕ ↦
            localSpinStateExtend (prefixRegion (n₀ + k))
              (mpsHeisenbergState (fun _ ↦ A) (n₀ + k))
              (mpsHeisenbergState_mem_stateSpace (hpos k)))
          atTop (𝓝 (tiMPSLimitState A ρ_star hmix.isQuantumChannel hρ))) := by
  rcases hmix.existsUnique_invariant_densityMatrix with ⟨ρ_star, ⟨hρ, hfix⟩, huniq⟩
  have hinf := isInfiniteVolumeMPS_tiMPSLimitState_of_isMixingMPS hmix hρ hfix
  obtain ⟨n₀, hpos⟩ := eventually_pos_mpsNormConst_of_isMixingMPS hmix
  exact ⟨ρ_star, hρ, hfix, fun σ hσ hs ↦ huniq σ ⟨hσ, hs⟩, hinf,
    fun φ hφ ↦ eq_tiMPSLimitState_of_isInfiniteVolumeMPS hmix hρ hfix hφ,
    fun N X ↦ tiMPSLimitState_embed_eq_sum A ρ_star hmix.isQuantumChannel hρ N X,
    ⟨n₀, hpos, tendsto_weakStar_localSpinStateExtend_of_isInfiniteVolumeMPS hinf hpos⟩⟩

/-- **Theorem 5.6**: if `tiSiteCPMap A` is a quantum channel with
`0 < markovDobrushinTrace (tiSiteCPMap A)`, then `A` is mixing and the Heisenberg MPS states
converge to a unique infinite-volume MPS state given by `\label{lim-phi-hilbert}`. -/
theorem existsUnique_infiniteVolumeMPS_of_markovDobrushinTrace_pos {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [Nonempty D] [DecidableEq D]
    {A : S → Matrix D D ℂ} (hA : Matrix.IsQuantumChannel (tiSiteCPMap A))
    (hκ : 0 < markovDobrushinTrace (tiSiteCPMap A)) :
    IsMixingMPS A ∧
      ∃ ρ_star : Matrix D D ℂ, ∃ (hρ : ρ_star.IsDensityMatrix),
        tiSiteCPMap A ρ_star = ρ_star ∧
        (∀ σ : Matrix D D ℂ, σ.IsDensityMatrix → tiSiteCPMap A σ = σ → σ = ρ_star) ∧
        IsInfiniteVolumeMPS (fun _ ↦ A) (tiMPSLimitState A ρ_star hA hρ) ∧
        (∀ φ_inf : WeakDual ℂ (spinChainAlgebra S),
          IsInfiniteVolumeMPS (fun _ ↦ A) φ_inf →
            φ_inf = tiMPSLimitState A ρ_star hA hρ) ∧
        (∀ (N : ℕ) (X : prefixLocalAlgebra S N),
          tiMPSLimitState A ρ_star hA hρ (quasiLocalSpinEmbed (prefixRegion N) X) =
            ∑ α : D, ∑ β : D, ρ_star α β *
              (obsTransferOp (fun _ ↦ A) 0 N ((finToPrefixStarAlgEquiv S N).symm X)
                (Matrix.single α β (1 : ℂ))).trace) ∧
        (∃ (n₀ : ℕ) (hpos : ∀ k : ℕ, 0 < mpsNormConst (fun _ ↦ A) (n₀ + k + 1)),
          Tendsto (fun k : ℕ ↦
              localSpinStateExtend (prefixRegion (n₀ + k))
                (mpsHeisenbergState (fun _ ↦ A) (n₀ + k))
                (mpsHeisenbergState_mem_stateSpace (hpos k)))
            atTop (𝓝 (tiMPSLimitState A ρ_star hA hρ))) := by
  have hmix : IsMixingMPS A := isMixingChannel_of_markovDobrushinTrace_pos hA hκ
  exact ⟨hmix, existsUnique_infiniteVolumeMPS_of_isMixingMPS hmix⟩

/-- Corollary of Theorem 5.6 when `tiSiteCPMap A` admits a positive definite Markov–Dobrushin
lower bound `K` (including the case of a positive definite operator infimum $\kappa_\Phi > 0$). -/
theorem existsUnique_infiniteVolumeMPS_of_posDef_lowerBound {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [Nonempty D] [DecidableEq D]
    {A : S → Matrix D D ℂ} (hA : Matrix.IsQuantumChannel (tiSiteCPMap A))
    {K : Matrix D D ℂ} (hK : IsMarkovDobrushinLowerBound (tiSiteCPMap A) K) (hKpd : K.PosDef) :
    IsMixingMPS A ∧ ∃ ρ_star : Matrix D D ℂ, ∃ (hρ : ρ_star.IsDensityMatrix),
      tiSiteCPMap A ρ_star = ρ_star ∧
      (∀ σ : Matrix D D ℂ, σ.IsDensityMatrix → tiSiteCPMap A σ = σ → σ = ρ_star) ∧
      IsInfiniteVolumeMPS (fun _ ↦ A) (tiMPSLimitState A ρ_star hA hρ) ∧
      ∀ φ_inf : WeakDual ℂ (spinChainAlgebra S),
        IsInfiniteVolumeMPS (fun _ ↦ A) φ_inf → φ_inf = tiMPSLimitState A ρ_star hA hρ := by
  rcases existsUnique_infiniteVolumeMPS_of_markovDobrushinTrace_pos hA
      (markovDobrushinTrace_pos_of_posDef_lowerBound hA hK hKpd) with
    ⟨hmix, ρ_star, hρ, hfix, huniq, hinf, hφ_uniq, _⟩
  exact ⟨hmix, ρ_star, hρ, hfix, huniq, hinf, hφ_uniq⟩

/-- Boundary witness justifying why Theorem 5.6 requires only eventual positivity of
$\mathcal{N}(n)$: the scaled Pauli tensors $\frac{1}{\sqrt{3}}(\sigma_x, \sigma_y, \sigma_z)$
satisfy `SatisfiesMPSGauge` and `0 < markovDobrushinTrace (tiSiteCPMap A)` (hence
`IsMixingMPS A`), yet $\mathcal{N}(1) = 0$ while $\mathcal{N}(n) \to 1$. -/
theorem exists_satisfiesMPSGauge_normConst_one_eq_zero :
    ∃ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
      SatisfiesMPSGauge (fun _ ↦ A) ∧ Matrix.IsQuantumChannel (tiSiteCPMap A) ∧
      0 < markovDobrushinTrace (tiSiteCPMap A) ∧ IsMixingMPS A ∧
      mpsNormConst (fun _ ↦ A) 1 = 0 ∧
      Tendsto (fun n : ℕ ↦ mpsNormConst (fun _ ↦ A) n) atTop (𝓝 (1 : ℝ)) := by
  have hc2 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (3⁻¹ : ℂ) := by
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [inv_pow, h3]
  have hc_conj : (starRingEnd ℂ) ((Real.sqrt 3 : ℂ)⁻¹) = (Real.sqrt 3 : ℂ)⁻¹ := by
    simp [Complex.conj_ofReal]
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![((Real.sqrt 3 : ℂ)⁻¹) • Matrix.of ![![0, 1], ![1, 0]],
      ((Real.sqrt 3 : ℂ)⁻¹) • Matrix.of ![![0, -Complex.I], ![Complex.I, 0]],
      ((Real.sqrt 3 : ℂ)⁻¹) • Matrix.of ![![1, 0], ![0, -1]]]
  have hgauge : SatisfiesMPSGauge (fun _ ↦ A) := by
    rw [satisfiesMPSGauge_const_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Fin.sum_univ_three, Matrix.vecMul, dotProduct, hc_conj] <;>
      ring_nf <;> simp only [hc2, Complex.I_sq] <;> norm_num
  have hqc : Matrix.IsQuantumChannel (tiSiteCPMap A) := isQuantumChannel_tiSiteCPMap hgauge
  have hΦ_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      tiSiteCPMap A M = (3⁻¹ : ℂ) •
        Matrix.of ![![M 0 0 + 2 * M 1 1, -M 0 1], ![-M 1 0, 2 * M 0 0 + M 1 1]] := fun M ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Fin.sum_univ_three, Matrix.mul_apply, hc_conj] <;>
      ring_nf <;> simp only [hc2, Complex.I_sq] <;> ring
  let K : Matrix (Fin 2) (Fin 2) ℂ := (3⁻¹ : ℝ) • 1
  have hKpd : K.PosDef := by
    simpa [K] using Matrix.PosDef.one.smul (show (0 : ℝ) < 3⁻¹ by positivity)
  have hK : IsMarkovDobrushinLowerBound (tiSiteCPMap A) K := by
    rw [isMarkovDobrushinLowerBound_iff]
    refine ⟨hKpd.posSemidef, fun ξ hξ ↦ ?_⟩
    let η : EuclideanSpace ℂ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![-star (ξ.ofLp 1), star (ξ.ofLp 0)]
    have hnorm : (starRingEnd ℂ) (ξ.ofLp 0) * ξ.ofLp 0 +
        (starRingEnd ℂ) (ξ.ofLp 1) * ξ.ofLp 1 = 1 := by
      have ht := trace_unitVecProj ξ; rw [hξ] at ht
      simpa [Matrix.trace, Fin.sum_univ_two, unitVecProj_apply, mul_comm] using ht
    have hdiff : tiSiteCPMap A (unitVecProj ξ) - K = (3⁻¹ : ℝ) • unitVecProj η := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hΦ_eq, K, η, unitVecProj_apply, Complex.real_smul]
      · linear_combination (3⁻¹ : ℂ) * hnorm
      · ring
      · ring
      · linear_combination (3⁻¹ : ℂ) * hnorm
    rw [hdiff]; exact (posSemidef_unitVecProj η).smul (by positivity)
  have hκ := markovDobrushinTrace_pos_of_posDef_lowerBound hqc hK hKpd
  have hmix : IsMixingMPS A := isMixingChannel_of_markovDobrushinTrace_pos hqc hκ
  have hN1 : mpsNormConst (fun _ ↦ A) 1 = 0 := by
    rw [mpsNormConst_def]; refine Finset.sum_eq_zero fun f _ ↦ ?_
    have htr : ∀ r : Fin 3, (A r).trace = 0 := fun r ↦ by
      fin_cases r <;> simp [A, Matrix.trace, Fin.sum_univ_two]
    simp [mpsAmplitude_def, htr (f 0)]
  exact ⟨A, hgauge, hqc, hκ, hmix, hN1, tendsto_mpsNormConst_one_of_isMixingMPS hmix⟩

end Theorem56

end Papers.arxiv_2503_06546
