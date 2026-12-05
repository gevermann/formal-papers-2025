module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayan S Iyer, Shraddha Sharma,
   "Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds",
   arXiv:2510.07241 (v1), https://arxiv.org/abs/2510.07241v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07241.Defs
public import PaperLib.InformationTheory.QuantumEntropy.AccessibleInformation
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section 2.5: Bell Local Hidden Variable Models, $k$-Copy Nonlocality, and POVM Normalization

This module formalizes Section 2.5.1 (`sn-article.tex:294-305`, Equations (18)–(19)) and records
the POVM normalization print-typo witness (`sn-article.tex:295, 307`) of Narayan S Iyer and
Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit
bounds*, `arXiv:2510.07241v1` (`sn-article.tex`).

## Main declarations

- `bipartiteBornProb`: joint Born probability $\mathrm{Re}\,\mathrm{Tr}((A \otimes B)\rho)$
  (eq. 18), delegating to `Matrix.bornProb`.
- `HasBellLHV`, `IsBellNonlocal`, and `IsKCopyBellNonlocal`: measure-theoretic local hidden
  variable models (eq. 19), Bell nonlocality, and $k$-copy Bell nonlocality.
- `IsSeparableDensity.hasBellLHV`: every separable bipartite density matrix admits a Bell LHV
  model.
- `IsBellNonlocal.isEntangledDensity`: every Bell-nonlocal state is an entangled density matrix.
- `isBellNonlocal_maxEntangledProj_fin_two`: CHSH proof that `Matrix.maxEntangledProj (Fin 2)` is
  Bell nonlocal.
- `exists_povm_family_sum_ne_one`: counterexample illustrating why a multi-setting measurement
  family $\{A_{a \mid x}\}$ sums to $|X| \cdot I \neq I$ when summed jointly over both outcomes and
  settings (`sn-article.tex:295, 307`).

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder Kronecker Matrix
open MeasureTheory

universe u v

/-- Bipartite Born-rule outcome expectation $\mathrm{Re}\,\mathrm{Tr}((A \otimes B)\rho)$ for
local measurement operators $A$ and $B$ (Equation (18)), via `Matrix.bornProb`. -/
def bipartiteBornProb {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  Matrix.bornProb ρ (A ⊗ₖ B)

/-- Definitional expansion of `bipartiteBornProb`. -/
theorem bipartiteBornProb_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    bipartiteBornProb A B ρ = RCLike.re (((A ⊗ₖ B) * ρ).trace) := by
  rw [bipartiteBornProb, Matrix.bornProb_def, Matrix.trace_mul_comm]

/-- A bipartite matrix `ρ : Matrix (m × n) (m × n) ℂ` admits a Bell local hidden variable (LHV)
model (Equation (19)) if there exists a probability space `(Λ, μ)` and non-signaling local response
probability distributions `pA` (depending only on Alice's POVM and `ω ∈ Λ`) and `pB` (depending
only on Bob's POVM and `ω ∈ Λ`) reproducing all joint POVM Born probabilities via
$\mathrm{Tr}((A_a \otimes B_b)\rho) = \int_\Lambda p_A(a \mid A, \omega)\,p_B(b \mid B, \omega)\,
d\mu(\omega)$. -/
def HasBellLHV {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (Λ : Type (max u v)) (_ : MeasurableSpace Λ) (μ : Measure Λ)
    (_ : IsProbabilityMeasure μ)
    (pA : ∀ (OA : Type u) [Fintype OA], (OA → Matrix m m ℂ) → OA → Λ → ℝ)
    (pB : ∀ (OB : Type v) [Fintype OB], (OB → Matrix n n ℂ) → OB → Λ → ℝ),
    (∀ (OA : Type u) [Fintype OA] (A : OA → Matrix m m ℂ),
      Matrix.IsPOVM A →
      (∀ a ω, 0 ≤ pA OA A a ω) ∧ (∀ ω, ∑ a, pA OA A a ω = 1)) ∧
    (∀ (OB : Type v) [Fintype OB] (B : OB → Matrix n n ℂ),
      Matrix.IsPOVM B →
      (∀ b ω, 0 ≤ pB OB B b ω) ∧ (∀ ω, ∑ b, pB OB B b ω = 1)) ∧
    ∀ (OA : Type u) [Fintype OA] (A : OA → Matrix m m ℂ)
      (OB : Type v) [Fintype OB] (B : OB → Matrix n n ℂ),
      Matrix.IsPOVM A → Matrix.IsPOVM B →
      ∀ a b,
        Integrable (fun ω ↦ pA OA A a ω * pB OB B b ω) μ ∧
        bipartiteBornProb (A a) (B b) ρ = ∫ ω, pA OA A a ω * pB OB B b ω ∂μ

/-- Definitional expansion of `HasBellLHV`. -/
theorem hasBellLHV_def {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    HasBellLHV ρ =
      ∃ (Λ : Type (max u v)) (_ : MeasurableSpace Λ) (μ : Measure Λ)
        (_ : IsProbabilityMeasure μ)
        (pA : ∀ (OA : Type u) [Fintype OA], (OA → Matrix m m ℂ) → OA → Λ → ℝ)
        (pB : ∀ (OB : Type v) [Fintype OB], (OB → Matrix n n ℂ) → OB → Λ → ℝ),
        (∀ (OA : Type u) [Fintype OA] (A : OA → Matrix m m ℂ),
          Matrix.IsPOVM A →
          (∀ a ω, 0 ≤ pA OA A a ω) ∧ (∀ ω, ∑ a, pA OA A a ω = 1)) ∧
        (∀ (OB : Type v) [Fintype OB] (B : OB → Matrix n n ℂ),
          Matrix.IsPOVM B →
          (∀ b ω, 0 ≤ pB OB B b ω) ∧ (∀ ω, ∑ b, pB OB B b ω = 1)) ∧
        ∀ (OA : Type u) [Fintype OA] (A : OA → Matrix m m ℂ)
          (OB : Type v) [Fintype OB] (B : OB → Matrix n n ℂ),
          Matrix.IsPOVM A → Matrix.IsPOVM B →
          ∀ a b,
            Integrable (fun ω ↦ pA OA A a ω * pB OB B b ω) μ ∧
            bipartiteBornProb (A a) (B b) ρ = ∫ ω, pA OA A a ω * pB OB B b ω ∂μ := by rfl

/-- A bipartite quantum state $\rho$ is Bell nonlocal if it is a density matrix admitting no Bell
local hidden variable model. -/
def IsBellNonlocal {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ¬ HasBellLHV ρ

/-- Definitional expansion of `IsBellNonlocal`. -/
theorem isBellNonlocal_def {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    IsBellNonlocal ρ = (ρ.IsDensityMatrix ∧ ¬ HasBellLHV ρ) := by rfl

/-- Equivalence form of `IsBellNonlocal`. -/
@[simp, grind =]
theorem isBellNonlocal_iff {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ} :
    IsBellNonlocal ρ ↔ ρ.IsDensityMatrix ∧ ¬ HasBellLHV ρ := by rfl

/-- A bipartite density matrix $\rho$ exhibits $k$-copy Bell nonlocality (superactivation of Bell
nonlocality at $k$ copies) if $\rho$ itself admits a Bell LHV model while its $k$-fold bipartite
tensor power $\rho^{\otimes k}$ is Bell nonlocal. -/
def IsKCopyBellNonlocal {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ HasBellLHV ρ ∧ IsBellNonlocal (Matrix.bipartiteTensorPower k ρ)

/-- Definitional expansion of `IsKCopyBellNonlocal`. -/
theorem isKCopyBellNonlocal_def {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) :
    IsKCopyBellNonlocal k ρ =
      (ρ.IsDensityMatrix ∧ HasBellLHV ρ ∧
        IsBellNonlocal (Matrix.bipartiteTensorPower k ρ)) := by rfl

/-- Equivalence form of `IsKCopyBellNonlocal`. -/
@[simp, grind =]
theorem isKCopyBellNonlocal_iff {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {k : ℕ} {ρ : Matrix (m × n) (m × n) ℂ} :
    IsKCopyBellNonlocal k ρ ↔
      ρ.IsDensityMatrix ∧ HasBellLHV ρ ∧
        IsBellNonlocal (Matrix.bipartiteTensorPower k ρ) := by rfl

private lemma trace_mul_posSemidef_nonneg {m : Type*} [Fintype m]
    {M σ : Matrix m m ℂ} (hM : M.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ RCLike.re (M * σ).trace ∧ ((RCLike.re (M * σ).trace : ℝ) : ℂ) = (M * σ).trace := by
  classical
  let U : Matrix m m ℂ := (hσ.1.eigenvectorUnitary : Matrix m m ℂ)
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.1.eigenvectorUnitary.2
  let d : m → ℂ := fun i ↦ (Real.sqrt (hσ.1.eigenvalues i) : ℂ)
  let S : Matrix m m ℂ := U * Matrix.diagonal d * Uᴴ
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hd : star d = d := by ext i; simp [d]
    rw [hd, ← Matrix.mul_assoc]
  have hSS : S * S = σ := by
    have hmid : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ) =
        U * (Matrix.diagonal d * ((Uᴴ * U) * Matrix.diagonal d)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hU_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    have hd2 : (fun i ↦ d i * d i) = RCLike.ofReal ∘ hσ.1.eigenvalues := by
      ext i
      simp only [d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hσ.eigenvalues_nonneg i)]
    rw [hd2]; exact hσ.1.spectral_theorem.symm
  have htr : (M * σ).trace = (S * M * Sᴴ).trace := by
    rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hS_herm.eq]
  have hpsd : (S * M * Sᴴ).PosSemidef := hM.mul_mul_conjTranspose_same S
  rw [htr]
  rcases Complex.nonneg_iff.mp hpsd.trace_nonneg with ⟨hre, him⟩
  exact ⟨hre, Complex.ext rfl him⟩

private lemma measure_finset_sum_univ_bell {Λ ι : Type*} [MeasurableSpace Λ] (s : Finset ι)
    (ν : ι → Measure Λ) : (∑ i ∈ s, ν i) Set.univ = ∑ i ∈ s, ν i Set.univ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => simp [Finset.sum_cons, ih]

private lemma integrable_and_integral_finset_measure_sum_bell {Λ ι : Type*} [MeasurableSpace Λ]
    (s : Finset ι) (ν : ι → Measure Λ) (f : Λ → ℝ)
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) ∧
      ∫ ω, f ω ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ ω, f ω ∂(ν i) := by
  induction s using Finset.cons_induction with
  | empty => simp [integrable_zero_measure]
  | cons i s _ ih =>
    have hi : Integrable f (ν i) := hf i (Finset.mem_cons_self i s)
    have hs := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ⟨hi.add_measure hs.1, by rw [integral_add_measure hi hs.1, hs.2]⟩

private lemma povm_response_ok {k O α : Type*} [Fintype k] [DecidableEq k] [Fintype O]
    {M : O → Matrix k k ℂ} (hM : Matrix.IsPOVM M) (σ : α → Matrix k k ℂ)
    (hσ : ∀ x, (σ x).IsDensityMatrix) :
    (∀ a x, 0 ≤ RCLike.re (M a * σ x).trace) ∧
      (∀ x, ∑ a : O, RCLike.re (M a * σ x).trace = 1) := by
  obtain ⟨hM_psd, hM_sum⟩ := Matrix.isPOVM_iff.mp hM
  refine ⟨fun a x ↦ (trace_mul_posSemidef_nonneg (hM_psd a) (hσ x).posSemidef).1, fun x ↦ ?_⟩
  rw [← map_sum RCLike.re, ← Matrix.trace_sum, ← Finset.sum_mul, hM_sum, Matrix.one_mul,
    (hσ x).re_trace]

/-- **Separable States Admit Bell LHV Models**: every separable bipartite density matrix admits a
Bell local hidden variable model. -/
theorem IsSeparableDensity.hasBellLHV {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ} (hsep : ρ.IsSeparableDensity) :
    HasBellLHV ρ := by
  obtain ⟨r, w, ρA, ρB, hw0, hw1, hA, hB, rfl⟩ := Matrix.isSeparableDensity_iff.mp hsep
  let Λ : Type (max u v) := ULift.{max u v} (Fin r)
  let mΛ : MeasurableSpace Λ := ⊤
  let _ : MeasurableSpace Λ := mΛ
  have _ : MeasurableSingletonClass Λ := ⟨fun _ ↦ trivial⟩
  let ν : Fin r → Measure Λ := fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (ULift.up i)
  let μ : Measure Λ := ∑ i : Fin r, ν i
  have hprob : IsProbabilityMeasure μ := by
    refine isProbabilityMeasure_iff.mpr ?_
    rw [measure_finset_sum_univ_bell]
    have hterm (i : Fin r) : ν i Set.univ = ENNReal.ofReal (w i) := by
      simp [ν, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i), hw1, ENNReal.ofReal_one]
  let pA : ∀ (OA : Type u) [Fintype OA], (OA → Matrix m m ℂ) → OA → Λ → ℝ :=
    fun _ _ A a ω ↦ RCLike.re (A a * ρA ω.down).trace
  let pB : ∀ (OB : Type v) [Fintype OB], (OB → Matrix n n ℂ) → OB → Λ → ℝ :=
    fun _ _ B b ω ↦ RCLike.re (B b * ρB ω.down).trace
  refine ⟨Λ, mΛ, μ, hprob, pA, pB,
    fun _ _ _ hPA ↦ povm_response_ok hPA (fun ω : Λ ↦ ρA ω.down) (fun ω ↦ hA ω.down),
    fun _ _ _ hPB ↦ povm_response_ok hPB (fun ω : Λ ↦ ρB ω.down) (fun ω ↦ hB ω.down), ?_⟩
  intro OA _ A OB _ B hPA hPB a b
  obtain ⟨hPA_psd, _⟩ := Matrix.isPOVM_iff.mp hPA
  obtain ⟨hPB_psd, _⟩ := Matrix.isPOVM_iff.mp hPB
  have hint_all := integrable_and_integral_finset_measure_sum_bell Finset.univ ν
    (fun ω : Λ ↦ pA OA A a ω * pB OB B b ω) fun i _ ↦
      (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_all.1, ?_⟩
  rw [bipartiteBornProb_def, Matrix.mul_sum, Matrix.trace_sum, map_sum, hint_all.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    ← (trace_mul_posSemidef_nonneg (hPA_psd a) (hA i).posSemidef).2,
    ← (trace_mul_posSemidef_nonneg (hPB_psd b) (hB i).posSemidef).2]
  simp [ν, pA, pB, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 i)]

/-- Every Bell-nonlocal bipartite state is an entangled density matrix. -/
theorem IsBellNonlocal.isEntangledDensity {m : Type u} {n : Type v} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ} (h : IsBellNonlocal ρ) :
    ρ.IsEntangledDensity :=
  Matrix.isEntangledDensity_iff.mpr ⟨h.1, fun hsep ↦ h.2 (IsSeparableDensity.hasBellLHV hsep)⟩

private def pauliDichotomicPOVM (v : Fin 3 → ℝ) (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (if a = 0 then (1 : ℂ) else -1) • TauCeti.pauli v)

private lemma isHermitian_real_coe_smul_bell {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : ℝ) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma isPOVM_pauliDichotomicPOVM {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    Matrix.IsPOVM (pauliDichotomicPOVM v) := by
  rw [Matrix.isPOVM_iff]
  refine ⟨fun a ↦ ?_, by ext r s; simp [pauliDichotomicPOVM, Fin.sum_univ_two]; ring⟩
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (if a = 0 then (1 : ℂ) else -1) • TauCeti.pauli v
  have hQH : Q.IsHermitian := by
    fin_cases a
    · simpa [Q] using TauCeti.isHermitian_pauli v
    · simpa [Q] using (TauCeti.isHermitian_pauli v).neg
  have hQQ : Q * Q = 1 := by
    have hPv : TauCeti.pauli v * TauCeti.pauli v = 1 := by rw [TauCeti.pauli_mul_self, hv]; simp
    fin_cases a <;> simpa [Q] using hPv
  have hH : (pauliDichotomicPOVM v a).IsHermitian := by
    rw [pauliDichotomicPOVM, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]
    exact isHermitian_real_coe_smul_bell (Matrix.isHermitian_one.add hQH) _
  have hsq : (pauliDichotomicPOVM v a)ᴴ * pauliDichotomicPOVM v a = pauliDichotomicPOVM v a := by
    rw [hH.eq]
    change ((2 : ℂ)⁻¹ • (1 + Q)) * ((2 : ℂ)⁻¹ • (1 + Q)) = (2 : ℂ)⁻¹ • (1 + Q)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hQQ]
    ext r s; simp; ring
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (pauliDichotomicPOVM v a)

/-- **POVM Normalization Witness (`sn-article.tex:295, 307`)**: for any two-setting family of
valid qubit POVMs `A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ` (`pauliDichotomicPOVM u0` and
`pauliDichotomicPOVM u1`), each setting sums to $I_2$, whereas summing jointly over both
outcomes and settings gives $2 I_2 \neq I_2$. -/
theorem exists_povm_family_sum_ne_one :
    ∃ A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x, Matrix.IsPOVM (A x)) ∧
      (∑ x : Fin 2, ∑ a : Fin 2, A x a) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∑ x : Fin 2, ∑ a : Fin 2, A x a) ≠ 1 := by
  let u0 : Fin 3 → ℝ := ![1, 0, 0]
  let u1 : Fin 3 → ℝ := ![0, 0, 1]
  let A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    if x = 0 then pauliDichotomicPOVM u0 else pauliDichotomicPOVM u1
  have hu0 : Matrix.IsPOVM (pauliDichotomicPOVM u0) :=
    isPOVM_pauliDichotomicPOVM (by simp [u0, dotProduct, Fin.sum_univ_three])
  have hu1 : Matrix.IsPOVM (pauliDichotomicPOVM u1) :=
    isPOVM_pauliDichotomicPOVM (by simp [u1, dotProduct, Fin.sum_univ_three])
  have hPOVM : ∀ x, Matrix.IsPOVM (A x) := fun x ↦ by
    fin_cases x
    · simpa [A] using hu0
    · simpa [A] using hu1
  have hsum : (∑ x : Fin 2, ∑ a : Fin 2, A x a) = (2 : ℂ) • 1 := by
    rw [Fin.sum_univ_two]
    simp only [A, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      (Matrix.isPOVM_iff.mp hu0).2, (Matrix.isPOVM_iff.mp hu1).2, two_smul]
  have hne : (∑ x : Fin 2, ∑ a : Fin 2, A x a) ≠ 1 := by
    rw [hsum]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    norm_num at h00
  exact ⟨A, hPOVM, hsum, hne⟩

private lemma chsh_born_corr (u v : Fin 3 → ℝ) :
    let sgn : Fin 2 → ℝ := ![1, -1]
    (∑ a : Fin 2, ∑ b : Fin 2,
      sgn a * sgn b *
        bipartiteBornProb (pauliDichotomicPOVM u a) (pauliDichotomicPOVM v b)
          (Matrix.maxEntangledProj (Fin 2))) =
      u 0 * v 0 - u 1 * v 1 + u 2 * v 2 := by
  intro sgn
  have hkron :
      (TauCeti.pauli u ⊗ₖ TauCeti.pauli v) =
        pauliDichotomicPOVM u 0 ⊗ₖ pauliDichotomicPOVM v 0 -
        pauliDichotomicPOVM u 0 ⊗ₖ pauliDichotomicPOVM v 1 -
        pauliDichotomicPOVM u 1 ⊗ₖ pauliDichotomicPOVM v 0 +
        pauliDichotomicPOVM u 1 ⊗ₖ pauliDichotomicPOVM v 1 := by
    ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩; simp [pauliDichotomicPOVM, Matrix.kroneckerMap_apply]; ring
  have hlhs :
      (∑ a : Fin 2, ∑ b : Fin 2,
        sgn a * sgn b *
          bipartiteBornProb (pauliDichotomicPOVM u a) (pauliDichotomicPOVM v b)
            (Matrix.maxEntangledProj (Fin 2))) =
        RCLike.re (((TauCeti.pauli u ⊗ₖ TauCeti.pauli v) *
          Matrix.maxEntangledProj (Fin 2)).trace) := by
    rw [hkron]
    simp only [Fin.sum_univ_two, sgn, bipartiteBornProb_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
      map_sub, map_add]; ring
  rw [hlhs]
  simp [Matrix.maxEntangledProj_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, TauCeti.pauli_apply]
  ring

/-- **Bell Nonlocality of the Two-Qubit Maximally Entangled State**: via the CHSH inequality,
`Matrix.maxEntangledProj (Fin 2)` is a genuine density matrix that admits no Bell LHV model. -/
theorem isBellNonlocal_maxEntangledProj_fin_two :
    IsBellNonlocal (Matrix.maxEntangledProj (Fin 2)) := by
  refine ⟨Matrix.isDensityMatrix_maxEntangledProj, fun hLHV ↦ ?_⟩
  obtain ⟨Λ, mΛ, μ, hprob, pA, pB, hpA, hpB, hborn⟩ := hLHV
  let _ : MeasurableSpace Λ := mΛ
  let u0 : Fin 3 → ℝ := ![1, 0, 0]
  let u1 : Fin 3 → ℝ := ![0, 0, 1]
  let r2 : ℝ := (Real.sqrt 2)⁻¹
  have hr2_sq : r2 ^ 2 = 2⁻¹ := by simp [r2, inv_pow, Real.sq_sqrt zero_le_two]
  let v0 : Fin 3 → ℝ := ![r2, 0, r2]
  let v1 : Fin 3 → ℝ := ![r2, 0, -r2]
  have hu0 : Matrix.IsPOVM (pauliDichotomicPOVM u0) :=
    isPOVM_pauliDichotomicPOVM (by simp [u0, dotProduct, Fin.sum_univ_three])
  have hu1 : Matrix.IsPOVM (pauliDichotomicPOVM u1) :=
    isPOVM_pauliDichotomicPOVM (by simp [u1, dotProduct, Fin.sum_univ_three])
  have hv0 : Matrix.IsPOVM (pauliDichotomicPOVM v0) :=
    isPOVM_pauliDichotomicPOVM (by
      simp only [v0, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
        Matrix.head_cons]; linarith [hr2_sq])
  have hv1 : Matrix.IsPOVM (pauliDichotomicPOVM v1) :=
    isPOVM_pauliDichotomicPOVM (by
      simp only [v1, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
        Matrix.head_cons]; linarith [hr2_sq])
  have hint4 {f₁ f₂ f₃ f₄ : Λ → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
      (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (s₂ s₃ s₄ : ℝ) :
      Integrable (fun ω ↦ f₁ ω + s₂ * f₂ ω + s₃ * f₃ ω + s₄ * f₄ ω) μ ∧
      (∫ ω, f₁ ω + s₂ * f₂ ω + s₃ * f₃ ω + s₄ * f₄ ω ∂μ) =
        (∫ ω, f₁ ω ∂μ) + s₂ * (∫ ω, f₂ ω ∂μ) + s₃ * (∫ ω, f₃ ω ∂μ) + s₄ * (∫ ω, f₄ ω ∂μ) := by
    have h12 : Integrable (fun ω ↦ f₁ ω + s₂ * f₂ ω) μ := h₁.add (h₂.const_mul s₂)
    have h123 : Integrable (fun ω ↦ f₁ ω + s₂ * f₂ ω + s₃ * f₃ ω) μ :=
      h12.add (h₃.const_mul s₃)
    refine ⟨h123.add (h₄.const_mul s₄), ?_⟩
    rw [integral_add h123 (h₄.const_mul s₄), integral_add h12 (h₃.const_mul s₃),
      integral_add h₁ (h₂.const_mul s₂), integral_const_mul, integral_const_mul,
      integral_const_mul]
  let sgn : Fin 2 → ℝ := ![1, -1]
  let E (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
    ∑ a : Fin 2, ∑ b : Fin 2,
      sgn a * sgn b * bipartiteBornProb (A a) (B b) (Matrix.maxEntangledProj (Fin 2))
  let eLoc (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ω : Λ) : ℝ :=
    pA (Fin 2) A 0 ω * pB (Fin 2) B 0 ω + (-1) * (pA (Fin 2) A 0 ω * pB (Fin 2) B 1 ω) +
    (-1) * (pA (Fin 2) A 1 ω * pB (Fin 2) B 0 ω) + 1 * (pA (Fin 2) A 1 ω * pB (Fin 2) B 1 ω)
  have hE_int (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (hA : Matrix.IsPOVM A) (hB : Matrix.IsPOVM B) :
      Integrable (eLoc A B) μ ∧ E A B = ∫ ω, eLoc A B ω ∂μ := by
    obtain ⟨h00i, h00e⟩ := hborn (Fin 2) A (Fin 2) B hA hB 0 0
    obtain ⟨h01i, h01e⟩ := hborn (Fin 2) A (Fin 2) B hA hB 0 1
    obtain ⟨h10i, h10e⟩ := hborn (Fin 2) A (Fin 2) B hA hB 1 0
    obtain ⟨h11i, h11e⟩ := hborn (Fin 2) A (Fin 2) B hA hB 1 1
    obtain ⟨hi, he⟩ := hint4 h00i h01i h10i h11i (-1) (-1) 1
    refine ⟨hi, ?_⟩
    simp only [eLoc, he, ← h00e, ← h01e, ← h10e, ← h11e, E, sgn, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hbnd {q : Fin 2 → Λ → ℝ} (hq0 : ∀ a ω, 0 ≤ q a ω) (hq1 : ∀ ω, ∑ a, q a ω = 1) (ω : Λ) :
      -1 ≤ q 0 ω - q 1 ω ∧ q 0 ω - q 1 ω ≤ 1 := by
    have := hq1 ω; simp only [Fin.sum_univ_two] at this
    exact ⟨by linarith [hq0 0 ω], by linarith [hq0 1 ω]⟩
  have hptwise (ω : Λ) :
      eLoc (pauliDichotomicPOVM u0) (pauliDichotomicPOVM v0) ω +
      1 * eLoc (pauliDichotomicPOVM u0) (pauliDichotomicPOVM v1) ω +
      1 * eLoc (pauliDichotomicPOVM u1) (pauliDichotomicPOVM v0) ω +
      (-1) * eLoc (pauliDichotomicPOVM u1) (pauliDichotomicPOVM v1) ω ≤ 2 := by
    have hα0 := hbnd (hpA _ _ hu0).1 (hpA _ _ hu0).2 ω
    have hα1 := hbnd (hpA _ _ hu1).1 (hpA _ _ hu1).2 ω
    have hβ0 := hbnd (hpB _ _ hv0).1 (hpB _ _ hv0).2 ω
    have hβ1 := hbnd (hpB _ _ hv1).1 (hpB _ _ hv1).2 ω
    let α0 := pA (Fin 2) (pauliDichotomicPOVM u0) 0 ω - pA (Fin 2) (pauliDichotomicPOVM u0) 1 ω
    let α1 := pA (Fin 2) (pauliDichotomicPOVM u1) 0 ω - pA (Fin 2) (pauliDichotomicPOVM u1) 1 ω
    let β0 := pB (Fin 2) (pauliDichotomicPOVM v0) 0 ω - pB (Fin 2) (pauliDichotomicPOVM v0) 1 ω
    let β1 := pB (Fin 2) (pauliDichotomicPOVM v1) 0 ω - pB (Fin 2) (pauliDichotomicPOVM v1) 1 ω
    have hrew :
        eLoc (pauliDichotomicPOVM u0) (pauliDichotomicPOVM v0) ω +
        1 * eLoc (pauliDichotomicPOVM u0) (pauliDichotomicPOVM v1) ω +
        1 * eLoc (pauliDichotomicPOVM u1) (pauliDichotomicPOVM v0) ω +
        (-1) * eLoc (pauliDichotomicPOVM u1) (pauliDichotomicPOVM v1) ω =
          α0 * (β0 + β1) + α1 * (β0 - β1) := by
      simp only [eLoc, α0, α1, β0, β1]; ring
    rw [hrew]
    rcases le_total 0 (β0 + β1) with _ | _ <;> rcases le_total 0 (β0 - β1) with _ | _ <;>
      nlinarith
  obtain ⟨hi00, hE00⟩ := hE_int _ _ hu0 hv0; obtain ⟨hi01, hE01⟩ := hE_int _ _ hu0 hv1
  obtain ⟨hi10, hE10⟩ := hE_int _ _ hu1 hv0; obtain ⟨hi11, hE11⟩ := hE_int _ _ hu1 hv1
  obtain ⟨hf_int, hf_eq⟩ := hint4 hi00 hi01 hi10 hi11 1 1 (-1)
  have hle := integral_mono hf_int (integrable_const (2 : ℝ)) hptwise
  rw [hf_eq, ← hE00, ← hE01, ← hE10, ← hE11, integral_const, probReal_univ, one_smul] at hle
  have hqm :
      E (pauliDichotomicPOVM u0) (pauliDichotomicPOVM v0) +
      1 * E (pauliDichotomicPOVM u0) (pauliDichotomicPOVM v1) +
      1 * E (pauliDichotomicPOVM u1) (pauliDichotomicPOVM v0) +
      (-1) * E (pauliDichotomicPOVM u1) (pauliDichotomicPOVM v1) = 4 * r2 := by
    simp only [E, sgn, chsh_born_corr, u0, u1, v0, v1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
      Matrix.head_cons]; ring
  rw [hqm] at hle
  have hr2_pos : 0 < r2 := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  nlinarith [hr2_sq]

end Papers.arxiv_2510_07241

end

end
