module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Papers.arxiv_2506_11741.Geometry

/-!
# Quantum Channel Superoperators and Resource Monotonicity

This module formalizes finite-dimensional completely positive trace-preserving (CPTP) quantum
channel superoperators on `Module.End ℂ (Matrix d d ℂ)`, their Hilbert--Schmidt adjoints and
Kadison--Schwarz operator inequalities, tripartite local channel extensions `localSuperopA`,
generator-covariant data processing for quantum Fisher information and `q₃`, and resource-norm
monotonicity under covariant local mixed-unitary channels from Justin K. Edmondson's *Quantum
Resource Complementarity in Finite-Dimensional Systems* (`arXiv:2506.11741v1`) under standard Lean
axioms.

## Main declarations

- **Kraus superoperators and canonical `Matrix.IsCPTP` bridge**: `krausSuperop`,
  `isCompletelyPositive_krausSuperop`, `isTracePreserving_krausSuperop_iff`,
  `isCPTP_krausSuperop_iff`, `exists_kraus_sum_eq_one_of_isCPTP`, and
  `isDensityMatrix_apply_of_isCPTP`.
- **Hilbert--Schmidt adjoint and Kadison--Schwarz inequality**: `superopAdjoint`,
  `trace_superopAdjoint_mul`, `isTracePreserving_iff_superopAdjoint_one`,
  `superopAdjoint_krausSuperop_apply`, `isHermitian_superopAdjoint_of_isCompletelyPositive`, and
  `kadison_schwarz_of_isCPTP`.
- **Tripartite local superoperator extension**: `localSuperopA`, `localSuperopA_comp`,
  `localSuperopA_krausSuperop`, `isCompletelyPositive_localSuperopA`,
  `isTracePreserving_localSuperopA`, `isCPTP_localSuperopA`, `marginalA_localSuperopA`,
  `marginalAB_localSuperopA_krausSuperop`, `marginalAC_localSuperopA_krausSuperop`,
  `marginalBC_localSuperopA_of_isTracePreserving`, `marginalB_localSuperopA_of_isTracePreserving`,
  and `marginalC_localSuperopA_of_isTracePreserving`.
- **Generator covariance and Fisher/coherence data processing**: `IsGeneratorCovariant`,
  `isGeneratorCovariant_krausSuperop_of_commute`, `quantumFisherInfo_apply_le_of_isCPTP`,
  `q3Coherence_apply_le_of_isCPTP`, and `q3Coherence_marginalA_localSuperopA_le_of_isCPTP`.
- **Mixed-unitary superoperators and resource-norm monotonicity**: `mixedUnitarySuperop`,
  `mixedUnitarySuperop_apply_of_nonneg`, `isCPTP_mixedUnitarySuperop`, `mixedUnitarySuperop_one`,
  `isGeneratorCovariant_mixedUnitarySuperop`, `q1TeleAdvantage_marginalAB_mixedUnitary_le`,
  `q2CloneAdvantage_marginalAC_mixedUnitary_le`, `q3Coherence_marginalA_mixedUnitary_le`,
  `resourceNorm_localSuperopA_mixedUnitary_le`, and
  `exists_mixedUnitarySuperop_strict_resourceNorm_contraction`.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Appendix A.3: general CPTP quantum operations (`Matrix.IsCPTP`, `krausSuperop`,
  `exists_kraus_sum_eq_one_of_isCPTP`, `isDensityMatrix_apply_of_isCPTP`).
- Section 4 (`\label{S4}`, Corollary `\ref{C3}`) and Section 5 (`\label{S5}`, Principle `\ref{P1}`,
  item 3): monotonicity of quantum Fisher information and `q₃` under `H`-covariant CPTP
  superoperators (`quantumFisherInfo_apply_le_of_isCPTP`, `q3Coherence_apply_le_of_isCPTP`,
  `q3Coherence_marginalA_localSuperopA_le_of_isCPTP`), componentwise and Euclidean monotonicity of
  `(q₁, q₂, q₃)` and `resourceNorm` under `H`-covariant local mixed-unitary CPTP channels on
  subsystem `A` (`q1TeleAdvantage_marginalAB_mixedUnitary_le`,
  `q2CloneAdvantage_marginalAC_mixedUnitary_le`, `q3Coherence_marginalA_mixedUnitary_le`,
  `resourceNorm_localSuperopA_mixedUnitary_le`), and strict resource depletion from `1` to `0` under
  local dephasing (`exists_mixedUnitarySuperop_strict_resourceNorm_contraction`).

## Formalization Notes

See `README.md#formalization-notes` for the exact scope of Corollary `\ref{C3}` and Principle
`\ref{P1}` item 3 (requiring `H`-covariance for `q₃` monotonicity and unital/mixed-unitary local
channels rather than arbitrary state-preparation or amplitude-damping CPTP maps; counterexamples in
`ErrataDynamics.lean`).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open Matrix

namespace Papers.arxiv_2506_11741

/-! ### Section 1: Kraus Superoperators and Canonical `Matrix.IsCPTP` Bridge -/

section KrausSuperop

private lemma trace_mul_single_one {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (i j : d) : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  have hrow (x : d) :
      (∑ y : d, M x y * Matrix.of (fun r c ↦ if j = r ∧ i = c then (1 : ℂ) else 0) y x) =
        if i = x then M x j else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases hix : i = x <;> simp [hix]
    · intro y _ hyj; simp [hyj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp_rw [hrow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hxi; simp [hxi.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma trace_single_one {d : Type*} [Fintype d] [DecidableEq d] (i j : d) :
    (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix d d ℂ) i j := by
  simpa only [Matrix.one_mul] using trace_mul_single_one (1 : Matrix d d ℂ) i j

private lemma matrix_eq_sum_single_one {d : Type*} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) :
    ρ = ∑ j : d, ∑ i : d, ρ j i • Matrix.single j i (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hib; simp [hib]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro j _ hja; exact Finset.sum_eq_zero fun i _ ↦ by simp [hja]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma trace_kraus_sum_eq {d r : Type*} [Fintype d] [Fintype r]
    (K : r → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    (∑ k : r, K k * ρ * (K k)ᴴ).trace = ((∑ k : r, (K k)ᴴ * K k) * ρ).trace := by
  rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.trace_mul_comm (K k * ρ) ((K k)ᴴ), ← Matrix.mul_assoc]

/-- Finite Kraus superoperator mapping `ρ ↦ ∑ k : r, K k * ρ * (K k)ᴴ` as a complex-linear
endomorphism of `Matrix d d ℂ`. -/
def krausSuperop {d r : Type*} [Fintype d] [Fintype r] (K : r → Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) where
  toFun ρ := ∑ k : r, K k * ρ * (K k)ᴴ
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem krausSuperop_def {d r : Type*} [Fintype d] [Fintype r] (K : r → Matrix d d ℂ) :
    ⇑(krausSuperop K) = fun ρ ↦ ∑ k : r, K k * ρ * (K k)ᴴ := by rfl

@[simp, grind =]
theorem krausSuperop_apply {d r : Type*} [Fintype d] [Fintype r]
    (K : r → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    krausSuperop K ρ = ∑ k : r, K k * ρ * (K k)ᴴ := by rfl

/-- Every Kraus superoperator `krausSuperop K` is completely positive. -/
theorem isCompletelyPositive_krausSuperop {d r : Type*} [Fintype d] [Fintype r]
    (K : r → Matrix d d ℂ) : Matrix.IsCompletelyPositive (krausSuperop K) := by
  exact Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose K (krausSuperop_apply K)

/-- A Kraus superoperator `krausSuperop K` is trace-preserving if and only if its Kraus operators
satisfy the completeness relation `∑ k : r, (K k)ᴴ * K k = 1`. -/
theorem isTracePreserving_krausSuperop_iff {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (K : r → Matrix d d ℂ) :
    Matrix.IsTracePreserving (krausSuperop K) ↔ (∑ k : r, (K k)ᴴ * K k) = 1 := by
  rw [Matrix.isTracePreserving_def]
  refine ⟨fun htp ↦ Matrix.ext fun i j ↦ ?_, fun hsum ρ ↦ ?_⟩
  · rw [← trace_mul_single_one (∑ k : r, (K k)ᴴ * K k) i j,
      ← trace_kraus_sum_eq K (Matrix.single j i (1 : ℂ)), ← krausSuperop_apply,
      htp (Matrix.single j i (1 : ℂ)), trace_single_one]
  · rw [krausSuperop_apply, trace_kraus_sum_eq, hsum, Matrix.one_mul]

/-- A Kraus superoperator `krausSuperop K` is CPTP if and only if
`∑ k : r, (K k)ᴴ * K k = 1`. -/
theorem isCPTP_krausSuperop_iff {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (K : r → Matrix d d ℂ) :
    Matrix.IsCPTP (krausSuperop K) ↔ (∑ k : r, (K k)ᴴ * K k) = 1 := by
  rw [Matrix.isCPTP_def, ← isTracePreserving_krausSuperop_iff]
  exact and_iff_right (isCompletelyPositive_krausSuperop K)

/-- Every CPTP superoperator `Φ` on `Matrix d d ℂ` admits a Kraus representation
`K : (d × d) → Matrix d d ℂ` satisfying `∑ s : d × d, (K s)ᴴ * K s = 1` and
`Φ = krausSuperop K`. -/
theorem exists_kraus_sum_eq_one_of_isCPTP {d : Type*} [Fintype d] [DecidableEq d]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCPTP Φ) :
    ∃ K : (d × d) → Matrix d d ℂ,
      (∑ s : d × d, (K s)ᴴ * K s) = 1 ∧ Φ = krausSuperop K := by
  obtain ⟨K, hK⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus Φ).mp hΦ.1
  have hΦK : Φ = krausSuperop K := LinearMap.ext hK
  exact ⟨K, (isTracePreserving_krausSuperop_iff K).mp (hΦK ▸ hΦ.2), hΦK⟩

/-- Every CPTP superoperator maps density matrices to density matrices. -/
theorem isDensityMatrix_apply_of_isCPTP {d : Type*} [Fintype d]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCPTP Φ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hΦ.1.posSemidef hρ.posSemidef, (hΦ.2 ρ).trans hρ.trace⟩

end KrausSuperop

/-! ### Section 2: Hilbert--Schmidt Adjoint and Kadison--Schwarz Inequality -/

section SuperopAdjoint

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Hilbert--Schmidt dual (Heisenberg-picture adjoint) `Φ†` of a matrix superoperator `Φ`,
defined entrywise by `(superopAdjoint Φ X) i j = Tr(X * Φ(E_{j,i}))`. -/
def superopAdjoint (Φ : Module.End ℂ (Matrix d d ℂ)) : Module.End ℂ (Matrix d d ℂ) where
  toFun X := Matrix.of fun i j ↦ (X * Φ (Matrix.single j i (1 : ℂ))).trace
  map_add' _ _ := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.add_mul, trace_add]
  map_smul' _ _ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul, trace_smul, RingHom.id_apply]

theorem superopAdjoint_def (Φ : Module.End ℂ (Matrix d d ℂ)) :
    ⇑(superopAdjoint Φ) =
      fun X ↦ Matrix.of fun i j ↦ (X * Φ (Matrix.single j i (1 : ℂ))).trace := by rfl

@[simp, grind =]
theorem superopAdjoint_apply (Φ : Module.End ℂ (Matrix d d ℂ)) (X : Matrix d d ℂ) (i j : d) :
    superopAdjoint Φ X i j = (X * Φ (Matrix.single j i (1 : ℂ))).trace := by rfl

@[simp]
theorem superopAdjoint_id :
    superopAdjoint (LinearMap.id : Module.End ℂ (Matrix d d ℂ)) = LinearMap.id := by
  ext X i j; simp [trace_mul_single_one]

/-- Hilbert--Schmidt duality `Tr(Φ†(X) * ρ) = Tr(X * Φ(ρ))` for any matrix superoperator `Φ`. -/
theorem trace_superopAdjoint_mul (Φ : Module.End ℂ (Matrix d d ℂ)) (X ρ : Matrix d d ℂ) :
    (superopAdjoint Φ X * ρ).trace = (X * Φ ρ).trace := by
  conv_rhs => rw [matrix_eq_sum_single_one ρ]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, superopAdjoint_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A matrix superoperator `Φ` is trace-preserving if and only if its Hilbert--Schmidt adjoint is
unital (`superopAdjoint Φ 1 = 1`). -/
theorem isTracePreserving_iff_superopAdjoint_one (Φ : Module.End ℂ (Matrix d d ℂ)) :
    Matrix.IsTracePreserving Φ ↔ superopAdjoint Φ 1 = 1 := by
  rw [Matrix.isTracePreserving_def]
  refine ⟨fun htp ↦ Matrix.ext fun i j ↦ ?_, fun h1 ρ ↦ ?_⟩
  · rw [superopAdjoint_apply, Matrix.one_mul, htp, trace_single_one]
  · rw [← Matrix.one_mul (Φ ρ), ← trace_superopAdjoint_mul, h1, Matrix.one_mul]

/-- Explicit Kraus formula `superopAdjoint (krausSuperop K) X = ∑ k : r, (K k)ᴴ * X * K k` for the
Hilbert--Schmidt adjoint of a Kraus superoperator. -/
theorem superopAdjoint_krausSuperop_apply {r : Type*} [Fintype r]
    (K : r → Matrix d d ℂ) (X : Matrix d d ℂ) :
    superopAdjoint (krausSuperop K) X = ∑ k : r, (K k)ᴴ * X * K k := by
  ext i j
  rw [← trace_mul_single_one (superopAdjoint (krausSuperop K) X) i j,
    ← trace_mul_single_one (∑ k : r, (K k)ᴴ * X * K k) i j,
    trace_superopAdjoint_mul, krausSuperop_apply, Matrix.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (X * (K k * Matrix.single j i (1 : ℂ) * (K k)ᴴ)).trace
      = ((X * (K k * Matrix.single j i (1 : ℂ))) * (K k)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((K k)ᴴ * (X * (K k * Matrix.single j i (1 : ℂ)))).trace := Matrix.trace_mul_comm _ _
    _ = ((K k)ᴴ * X * K k * Matrix.single j i (1 : ℂ)).trace := by simp only [Matrix.mul_assoc]

/-- The Hilbert--Schmidt adjoint of any completely positive superoperator preserves Hermiticity. -/
theorem isHermitian_superopAdjoint_of_isCompletelyPositive
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCompletelyPositive Φ)
    {L : Matrix d d ℂ} (hL : L.IsHermitian) : (superopAdjoint Φ L).IsHermitian := by
  obtain ⟨K, hK⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  rw [show Φ = krausSuperop K from LinearMap.ext hK, superopAdjoint_krausSuperop_apply,
    Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL.eq,
      Matrix.mul_assoc]

private lemma posSemidef_superopAdjoint_mul_self_sub_of_isCPTP
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCPTP Φ)
    {L : Matrix d d ℂ} (hL : L.IsHermitian) :
    (superopAdjoint Φ (L * L) - superopAdjoint Φ L * superopAdjoint Φ L).PosSemidef := by
  obtain ⟨K, hsum, rfl⟩ := exists_kraus_sum_eq_one_of_isCPTP hΦ
  set A : Matrix d d ℂ := superopAdjoint (krausSuperop K) L
  have hA : A.IsHermitian :=
    isHermitian_superopAdjoint_of_isCompletelyPositive (isCompletelyPositive_krausSuperop K) hL
  let M : (d × d) → Matrix d d ℂ := fun s ↦ L * K s - K s * A
  have hid : superopAdjoint (krausSuperop K) (L * L) - A * A = ∑ s : d × d, (M s)ᴴ * M s := by
    have hterm (s : d × d) : (M s)ᴴ * M s = (K s)ᴴ * (L * L) * K s -
        ((K s)ᴴ * L * K s) * A - A * ((K s)ᴴ * L * K s) + A * ((K s)ᴴ * K s) * A := by
      have hMs : (M s)ᴴ = (K s)ᴴ * L - A * (K s)ᴴ := by
        simp only [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hL.eq, hA.eq]
      rw [hMs]; simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel_nf
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have hadjL : (∑ s : d × d, (K s)ᴴ * L * K s) = A :=
      (superopAdjoint_krausSuperop_apply K L).symm
    rw [← superopAdjoint_krausSuperop_apply K (L * L), hadjL, hsum, Matrix.mul_one]
    abel_nf
  rw [hid]
  exact Matrix.posSemidef_sum _ fun s _ ↦ by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_one] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same (M s)ᴴ

/-- **Kadison--Schwarz inequality** for CPTP superoperators: for every CPTP superoperator `Φ`,
positive semidefinite state `ρ`, and Hermitian operator `L`,
`0 ≤ Re Tr(ρ * (Φ†(L²) - Φ†(L)²))`. -/
theorem kadison_schwarz_of_isCPTP
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCPTP Φ)
    {ρ L : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hL : L.IsHermitian) :
    0 ≤ RCLike.re
      (ρ * (superopAdjoint Φ (L * L) - superopAdjoint Φ L * superopAdjoint Φ L)).trace := by
  exact re_trace_mul_nonneg_of_posSemidef hρ
    (posSemidef_superopAdjoint_mul_self_sub_of_isCPTP hΦ hL)

end SuperopAdjoint

/-! ### Section 3: Tripartite Local Superoperator Extension `localSuperopA` -/

section LocalSuperopA

private lemma marginalAB_sum {dA dB dC ι : Type*} [Fintype dC] (s : Finset ι)
    (f : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (∑ i ∈ s, f i) = ∑ i ∈ s, marginalAB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

private lemma marginalAC_sum {dA dB dC ι : Type*} [Fintype dB] (s : Finset ι)
    (f : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (∑ i ∈ s, f i) = ∑ i ∈ s, marginalAC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

private lemma localUnitA_conj_apply {dA dB dC : Type*} [Fintype dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] (U : Matrix dA dA ℂ)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (i j : (dA × dB) × dC) :
    (localUnitA (dB := dB) (dC := dC) U * ρ *
        (localUnitA (dB := dB) (dC := dC) U)ᴴ) i j =
      (U * (Matrix.of fun x y ↦ ρ ((x, i.1.2), i.2) ((y, j.1.2), j.2)) * Uᴴ) i.1.1 j.1.1 := by
  rcases i with ⟨⟨a₁, b₁⟩, c₁⟩; rcases j with ⟨⟨a₂, b₂⟩, c₂⟩
  let LU : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ := localUnitA U
  have hL (k : (dA × dB) × dC) :
      (∑ m : (dA × dB) × dC, LU ((a₁, b₁), c₁) m * ρ m k) =
        ∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) k := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hb := Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _)
      (f := fun b' ↦ ∑ c' : dC, LU ((a₁, b₁), c₁) ((x, b'), c') * ρ ((x, b'), c') k)
      fun b' _ hb' ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [LU, hb'.symm]
    have hc := Finset.sum_eq_single_of_mem c₁ (Finset.mem_univ _)
      (f := fun c' ↦ LU ((a₁, b₁), c₁) ((x, b₁), c') * ρ ((x, b₁), c') k)
      fun c' _ hc' ↦ by simp [LU, hc'.symm]
    rw [hb, hc]; simp [LU]
  change (LU * ρ * LUᴴ) ((a₁, b₁), c₁) ((a₂, b₂), c₂) = _
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, hL]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hb := Finset.sum_eq_single_of_mem b₂ (Finset.mem_univ _)
    (f := fun b' ↦ ∑ c' : dC,
      (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b'), c')) * LUᴴ ((z, b'), c') ((a₂, b₂), c₂))
    fun b' _ hb' ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [LU, hb'.symm]
  have hc := Finset.sum_eq_single_of_mem c₂ (Finset.mem_univ _)
    (f := fun c' ↦
      (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b₂), c')) * LUᴴ ((z, b₂), c') ((a₂, b₂), c₂))
    fun c' _ hc' ↦ by simp [LU, hc'.symm]
  rw [hb, hc]; simp [LU]

/-- Tripartite local amplification `(Φ ⊗ id_B) ⊗ id_C` of a matrix superoperator `Φ` acting on
subsystem `A` of `(dA × dB) × dC`. -/
def localSuperopA {dA : Type*} (dB dC : Type*) (Φ : Module.End ℂ (Matrix dA dA ℂ)) :
    Module.End ℂ (Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) where
  toFun ρ :=
    Matrix.of fun i j ↦ Φ (Matrix.of fun x y ↦ ρ ((x, i.1.2), i.2) ((y, j.1.2), j.2)) i.1.1 j.1.1
  map_add' ρ σ := by
    ext i j
    have hsl : (Matrix.of fun x y ↦ (ρ + σ) ((x, i.1.2), i.2) ((y, j.1.2), j.2)) =
        (Matrix.of fun x y ↦ ρ ((x, i.1.2), i.2) ((y, j.1.2), j.2)) +
          Matrix.of fun x y ↦ σ ((x, i.1.2), i.2) ((y, j.1.2), j.2) := by ext x y; rfl
    rw [Matrix.of_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, hsl, map_add,
      Matrix.add_apply]
  map_smul' c ρ := by
    ext i j
    have hsl : (Matrix.of fun x y ↦ (c • ρ) ((x, i.1.2), i.2) ((y, j.1.2), j.2)) =
        c • Matrix.of fun x y ↦ ρ ((x, i.1.2), i.2) ((y, j.1.2), j.2) := by ext x y; rfl
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, hsl, map_smul, Matrix.smul_apply,
      RingHom.id_apply]

theorem localSuperopA_def {dA : Type*} (dB dC : Type*) (Φ : Module.End ℂ (Matrix dA dA ℂ)) :
    ⇑(localSuperopA dB dC Φ) = fun ρ ↦
      Matrix.of fun i j ↦
        Φ (Matrix.of fun x y ↦ ρ ((x, i.1.2), i.2) ((y, j.1.2), j.2)) i.1.1 j.1.1 := by rfl

@[simp, grind =]
theorem localSuperopA_apply {dA : Type*} (dB dC : Type*) (Φ : Module.End ℂ (Matrix dA dA ℂ))
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (i j : (dA × dB) × dC) :
    localSuperopA dB dC Φ ρ i j =
      Φ (Matrix.of fun x y ↦ ρ ((x, i.1.2), i.2) ((y, j.1.2), j.2)) i.1.1 j.1.1 := by rfl

@[simp]
theorem localSuperopA_id (dA dB dC : Type*) :
    localSuperopA dB dC (LinearMap.id : Module.End ℂ (Matrix dA dA ℂ)) = LinearMap.id := by
  ext ρ i j; rfl

/-- Functoriality of `localSuperopA` under composition of superoperators on subsystem `A`. -/
theorem localSuperopA_comp {dA : Type*} (dB dC : Type*) (Φ Ψ : Module.End ℂ (Matrix dA dA ℂ)) :
    localSuperopA dB dC (Φ ∘ₗ Ψ) = localSuperopA dB dC Φ ∘ₗ localSuperopA dB dC Ψ := by
  ext ρ i j; simp only [LinearMap.comp_apply, localSuperopA_apply]; rfl

/-- On Kraus superoperators, `localSuperopA dB dC (krausSuperop K)` coincides with the Kraus
superoperator whose Kraus operators are `localUnitA (K k) = (K k ⊗ I_B) ⊗ I_C`. -/
theorem localSuperopA_krausSuperop {dA dB dC r : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dB] [Fintype dC] [DecidableEq dC] [Fintype r] (K : r → Matrix dA dA ℂ) :
    localSuperopA dB dC (krausSuperop K) =
      krausSuperop (fun k ↦ localUnitA (dB := dB) (dC := dC) (K k)) := by
  ext ρ i j
  rw [localSuperopA_apply, krausSuperop_apply, krausSuperop_apply, Matrix.sum_apply,
    Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (localUnitA_conj_apply (K k) ρ i j).symm

/-- Complete positivity is preserved by the tripartite local amplification `localSuperopA`. -/
theorem isCompletelyPositive_localSuperopA {dA dB dC : Type*} [Fintype dA] [Fintype dB]
    [Fintype dC] {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsCompletelyPositive Φ) :
    Matrix.IsCompletelyPositive (localSuperopA dB dC Φ) := by
  classical
  obtain ⟨K, hK⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  rw [show Φ = krausSuperop K from LinearMap.ext hK, localSuperopA_krausSuperop]
  exact isCompletelyPositive_krausSuperop _

/-- Trace preservation is preserved by the tripartite local amplification `localSuperopA`. -/
theorem isTracePreserving_localSuperopA {dA dB dC : Type*} [Fintype dA] [Fintype dB]
    [Fintype dC] {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsTracePreserving Φ) :
    Matrix.IsTracePreserving (localSuperopA dB dC Φ) := by
  intro ρ
  simp only [Matrix.trace, Matrix.diag_apply, localSuperopA_apply, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
  have hslice (c : dC) (b : dB) :
      (∑ a : dA, Φ (Matrix.of fun x y ↦ ρ ((x, b), c) ((y, b), c)) a a) =
        ∑ a : dA, ρ ((a, b), c) ((a, b), c) :=
    hΦ (Matrix.of fun x y ↦ ρ ((x, b), c) ((y, b), c))
  simp_rw [hslice]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]

/-- CPTP membership is preserved by the tripartite local amplification `localSuperopA`. -/
theorem isCPTP_localSuperopA {dA dB dC : Type*} [Fintype dA] [Fintype dB] [Fintype dC]
    {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsCPTP Φ) :
    Matrix.IsCPTP (localSuperopA dB dC Φ) := by
  exact ⟨isCompletelyPositive_localSuperopA hΦ.1, isTracePreserving_localSuperopA hΦ.2⟩

/-- Commutation of `marginalA` with `localSuperopA` for any linear superoperator `Φ` on `A`. -/
theorem marginalA_localSuperopA {dA dB dC : Type*} [Fintype dB] [Fintype dC]
    (Φ : Module.End ℂ (Matrix dA dA ℂ)) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (localSuperopA dB dC Φ ρ) = Φ (marginalA ρ) := by
  ext a₁ a₂
  rw [marginalA_apply]; simp only [localSuperopA_apply]
  have hsum : (∑ b : dB, ∑ c : dC, Φ (Matrix.of fun x y ↦ ρ ((x, b), c) ((y, b), c)) a₁ a₂) =
      Φ (∑ b : dB, ∑ c : dC, Matrix.of fun x y ↦ ρ ((x, b), c) ((y, b), c)) a₁ a₂ := by
    simp only [map_sum, Matrix.sum_apply]
  have hmat : (∑ b : dB, ∑ c : dC, Matrix.of fun x y ↦ ρ ((x, b), c) ((y, b), c)) = marginalA ρ :=
    Matrix.ext fun x y ↦ by simp only [Matrix.sum_apply, Matrix.of_apply, marginalA_apply]
  rw [hsum, hmat]

/-- Action of `localSuperopA dB dC (krausSuperop K)` on the `AB` marginal state. -/
theorem marginalAB_localSuperopA_krausSuperop {dA dB dC r : Type*} [Fintype dA] [Fintype dB]
    [DecidableEq dB] [Fintype dC] [Fintype r] (K : r → Matrix dA dA ℂ)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (localSuperopA dB dC (krausSuperop K) ρ) =
      ∑ k : r, (K k ⊗ₖ (1 : Matrix dB dB ℂ)) * marginalAB ρ *
        (K k ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ := by
  classical
  rw [localSuperopA_krausSuperop, krausSuperop_apply, marginalAB_sum]
  exact Finset.sum_congr rfl fun k _ ↦ marginalAB_conj_localUnitA (K k) ρ

/-- Action of `localSuperopA dB dC (krausSuperop K)` on the `AC` marginal state. -/
theorem marginalAC_localSuperopA_krausSuperop {dA dB dC r : Type*} [Fintype dA] [Fintype dB]
    [Fintype dC] [DecidableEq dC] [Fintype r] (K : r → Matrix dA dA ℂ)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (localSuperopA dB dC (krausSuperop K) ρ) =
      ∑ k : r, (K k ⊗ₖ (1 : Matrix dC dC ℂ)) * marginalAC ρ *
        (K k ⊗ₖ (1 : Matrix dC dC ℂ))ᴴ := by
  classical
  rw [localSuperopA_krausSuperop, krausSuperop_apply, marginalAC_sum]
  exact Finset.sum_congr rfl fun k _ ↦ marginalAC_conj_localUnitA (K k) ρ

/-- Any trace-preserving local superoperator on `A` leaves the joint reduced state `marginalBC ρ`
invariant (no-signaling from `A` to `BC`). -/
theorem marginalBC_localSuperopA_of_isTracePreserving {dA dB dC : Type*} [Fintype dA]
    {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsTracePreserving Φ)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalBC (localSuperopA dB dC Φ ρ) = marginalBC ρ := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  rw [marginalBC_apply, marginalBC_apply]
  simpa only [localSuperopA_apply, Matrix.trace, Matrix.diag_apply, Matrix.of_apply] using
    hΦ (Matrix.of fun x y ↦ ρ ((x, b₁), c₁) ((y, b₂), c₂))

/-- Any trace-preserving local superoperator on `A` leaves `marginalB ρ` invariant. -/
theorem marginalB_localSuperopA_of_isTracePreserving {dA dB dC : Type*} [Fintype dA] [Fintype dC]
    {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsTracePreserving Φ)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalB (localSuperopA dB dC Φ ρ) = marginalB ρ := by
  rw [← partialTraceRight_marginalBC (localSuperopA dB dC Φ ρ),
    marginalBC_localSuperopA_of_isTracePreserving hΦ ρ, partialTraceRight_marginalBC]

/-- Any trace-preserving local superoperator on `A` leaves `marginalC ρ` invariant. -/
theorem marginalC_localSuperopA_of_isTracePreserving {dA dB dC : Type*} [Fintype dA] [Fintype dB]
    {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsTracePreserving Φ)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalC (localSuperopA dB dC Φ ρ) = marginalC ρ := by
  rw [← partialTraceLeft_marginalBC (localSuperopA dB dC Φ ρ),
    marginalBC_localSuperopA_of_isTracePreserving hΦ ρ, partialTraceLeft_marginalBC]

end LocalSuperopA

/-! ### Section 4: Generator Covariance and CPTP Data Processing for Fisher Information -/

section GeneratorCovariance

/-- Covariance of a matrix superoperator `Φ` with respect to a generator `H`, requiring
`Φ(H * X - X * H) = H * Φ X - Φ X * H` for every matrix `X`. -/
def IsGeneratorCovariant {d : Type*} [Fintype d]
    (Φ : Module.End ℂ (Matrix d d ℂ)) (H : Matrix d d ℂ) : Prop :=
  ∀ X : Matrix d d ℂ, Φ (H * X - X * H) = H * Φ X - Φ X * H

theorem isGeneratorCovariant_def {d : Type*} [Fintype d]
    (Φ : Module.End ℂ (Matrix d d ℂ)) (H : Matrix d d ℂ) :
    IsGeneratorCovariant Φ H ↔
      ∀ X : Matrix d d ℂ, Φ (H * X - X * H) = H * Φ X - Φ X * H := by rfl

@[simp]
theorem isGeneratorCovariant_id {d : Type*} [Fintype d] (H : Matrix d d ℂ) :
    IsGeneratorCovariant (LinearMap.id : Module.End ℂ (Matrix d d ℂ)) H := by
  intro _; rfl

/-- Composition of `H`-covariant superoperators is `H`-covariant. -/
theorem IsGeneratorCovariant.comp {d : Type*} [Fintype d]
    {Φ Ψ : Module.End ℂ (Matrix d d ℂ)} {H : Matrix d d ℂ}
    (hΦ : IsGeneratorCovariant Φ H) (hΨ : IsGeneratorCovariant Ψ H) :
    IsGeneratorCovariant (Φ ∘ₗ Ψ) H := by
  intro X; simp only [LinearMap.comp_apply, hΨ X, hΦ (Ψ X)]

/-- If `H` is Hermitian and every Kraus operator `K k` commutes with `H`, then `krausSuperop K` is
generator-covariant with respect to `H`. -/
theorem isGeneratorCovariant_krausSuperop_of_commute {d r : Type*} [Fintype d] [Fintype r]
    {K : r → Matrix d d ℂ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hcomm : ∀ k : r, Commute (K k) H) :
    IsGeneratorCovariant (krausSuperop K) H := by
  rw [isGeneratorCovariant_def]
  intro X
  have hcomm_adj : ∀ k : r, H * (K k)ᴴ = (K k)ᴴ * H := fun k ↦ by
    simpa only [Matrix.conjTranspose_mul, hH.eq] using congrArg Matrix.conjTranspose (hcomm k).eq
  rw [krausSuperop_apply, krausSuperop_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : K k * (H * X) * (K k)ᴴ = H * (K k * X * (K k)ᴴ) := by
    rw [← Matrix.mul_assoc (K k) H X, (hcomm k).eq]; simp only [Matrix.mul_assoc]
  have h2 : K k * (X * H) * (K k)ᴴ = (K k * X * (K k)ᴴ) * H := by
    rw [Matrix.mul_assoc (K k * X) ((K k)ᴴ) H, ← hcomm_adj k]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub (K k), Matrix.sub_mul, h1, h2]

/-- **CPTP data-processing inequality for quantum Fisher information**: for any CPTP superoperator
`Φ` that is generator-covariant with respect to a Hermitian observable `H`,
`quantumFisherInfo (Φ ρ) H ≤ quantumFisherInfo ρ H` for every positive semidefinite `ρ`. -/
theorem quantumFisherInfo_apply_le_of_isCPTP {d : Type*} [Fintype d] [DecidableEq d]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCPTP Φ)
    {ρ H : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hH : H.IsHermitian)
    (hcov : IsGeneratorCovariant Φ H) :
    quantumFisherInfo (Φ ρ) H ≤ quantumFisherInfo ρ H := by
  set σ : Matrix d d ℂ := Φ ρ
  have hσ : σ.PosSemidef := hΦ.1.posSemidef hρ
  set L : Matrix d d ℂ := sldOperator σ H
  have hL : L.IsHermitian := isHermitian_sldOperator hH
  set K : Matrix d d ℂ := superopAdjoint Φ L
  have hK : K.IsHermitian := isHermitian_superopAdjoint_of_isCompletelyPositive hΦ.1 hL
  have hΦ_comm : Φ (ρ * H - H * ρ) = σ * H - H * σ := by
    rw [show ρ * H - H * ρ = -(H * ρ - ρ * H) by abel, map_neg, hcov ρ, neg_sub]
  have htr_comm :
      (Complex.I • (σ * H - H * σ) * L).trace = (Complex.I • (ρ * H - H * ρ) * K).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (σ * H - H * σ) L,
      ← hΦ_comm, ← trace_superopAdjoint_mul Φ L (ρ * H - H * ρ),
      Matrix.trace_mul_comm K (ρ * H - H * ρ), ← smul_eq_mul, ← Matrix.trace_smul,
      ← Matrix.smul_mul]
  have htr_sq : RCLike.re (ρ * K * K).trace ≤ RCLike.re (σ * L * L).trace := by
    have hks := kadison_schwarz_of_isCPTP hΦ hρ hL
    have heq1 : (σ * L * L).trace = (ρ * superopAdjoint Φ (L * L)).trace := by
      rw [Matrix.mul_assoc σ L L, Matrix.trace_mul_comm σ (L * L),
        ← trace_superopAdjoint_mul Φ (L * L) ρ, Matrix.trace_mul_comm]
    rwa [Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_nonneg, ← Matrix.mul_assoc ρ K K,
      ← heq1] at hks
  calc quantumFisherInfo σ H
      = 2 * RCLike.re (Complex.I • (σ * H - H * σ) * L).trace - RCLike.re (σ * L * L).trace :=
        (sld_variational_eq hσ hH).symm
    _ = 2 * RCLike.re (Complex.I • (ρ * H - H * ρ) * K).trace - RCLike.re (σ * L * L).trace := by
        rw [htr_comm]
    _ ≤ 2 * RCLike.re (Complex.I • (ρ * H - H * ρ) * K).trace - RCLike.re (ρ * K * K).trace :=
        sub_le_sub_left htr_sq _
    _ ≤ quantumFisherInfo ρ H := sld_variational_le hρ hK

/-- Monotonicity of the normalized coherence resource coordinate `q₃` under any `H`-covariant CPTP
superoperator `Φ`. -/
theorem q3Coherence_apply_le_of_isCPTP {d : Type*} [Fintype d] [DecidableEq d]
    {Φ : Module.End ℂ (Matrix d d ℂ)} (hΦ : Matrix.IsCPTP Φ)
    {ρ H : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hH : H.IsHermitian)
    (hcov : IsGeneratorCovariant Φ H) :
    q3Coherence (Φ ρ) H ≤ q3Coherence ρ H := by
  rw [q3Coherence_def, q3Coherence_def]
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (quantumFisherInfo_apply_le_of_isCPTP hΦ hρ hH hcov)
      (maxQuantumFisherInfo_nonneg hH)

/-- Monotonicity of `q₃(marginalA ρ, H)` under any `H`-covariant local CPTP superoperator acting on
subsystem `A`. -/
theorem q3Coherence_marginalA_localSuperopA_le_of_isCPTP {dA dB dC : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [Fintype dC]
    {Φ : Module.End ℂ (Matrix dA dA ℂ)} (hΦ : Matrix.IsCPTP Φ) {H : Matrix dA dA ℂ}
    (hH : H.IsHermitian) (hcov : IsGeneratorCovariant Φ H)
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.PosSemidef) :
    q3Coherence (marginalA (localSuperopA dB dC Φ ρ)) H ≤ q3Coherence (marginalA ρ) H := by
  rw [marginalA_localSuperopA]
  exact q3Coherence_apply_le_of_isCPTP hΦ hρ.partialTraceRight.partialTraceRight hH hcov

end GeneratorCovariance

/-! ### Section 5: Mixed-Unitary Superoperators and Resource Norm Monotonicity -/

section MixedUnitary

private lemma ofReal_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    ((r : ℝ) : ℂ) • M = r • M := by
  ext i j; simp [Complex.real_smul]

/-- Random-unitary (mixed-unitary) superoperator with Kraus operators `√(p k) • U k`. -/
def mixedUnitarySuperop {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ) : Module.End ℂ (Matrix d d ℂ) :=
  krausSuperop (fun k ↦ ((Real.sqrt (p k) : ℝ) : ℂ) • (U k : Matrix d d ℂ))

theorem mixedUnitarySuperop_def {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ) :
    mixedUnitarySuperop U p =
      krausSuperop (fun k ↦ ((Real.sqrt (p k) : ℝ) : ℂ) • (U k : Matrix d d ℂ)) := by rfl

/-- When all weights satisfy `0 ≤ p k`, `mixedUnitarySuperop U p ρ` expands as the convex
combination `∑ k : r, p k • (U k * ρ * (U k)ᴴ)`. -/
theorem mixedUnitarySuperop_apply_of_nonneg {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ) (hp : ∀ k : r, 0 ≤ p k) (ρ : Matrix d d ℂ) :
    mixedUnitarySuperop U p ρ =
      ∑ k : r, p k • ((U k : Matrix d d ℂ) * ρ * (U k : Matrix d d ℂ)ᴴ) := by
  rw [mixedUnitarySuperop_def, krausSuperop_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [ofReal_smul_matrix, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_trivial, Real.mul_self_sqrt (hp k)]

/-- Any mixed-unitary superoperator with probability weights (`0 ≤ p k` and `∑ k, p k = 1`) is
CPTP. -/
theorem isCPTP_mixedUnitarySuperop {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ)
    (hp0 : ∀ k : r, 0 ≤ p k) (hp1 : ∑ k : r, p k = 1) :
    Matrix.IsCPTP (mixedUnitarySuperop U p) := by
  rw [mixedUnitarySuperop_def, isCPTP_krausSuperop_iff]
  have hterm (k : r) :
      (((Real.sqrt (p k) : ℝ) : ℂ) • (U k : Matrix d d ℂ))ᴴ *
        (((Real.sqrt (p k) : ℝ) : ℂ) • (U k : Matrix d d ℂ)) =
        ((p k : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    have hUU : (U k : Matrix d d ℂ)ᴴ * (U k : Matrix d d ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U k).2
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 k), hUU]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul]

/-- Unitality `mixedUnitarySuperop U p 1 = 1` for probability weights (`0 ≤ p k`, `∑ k, p k = 1`).
-/
theorem mixedUnitarySuperop_one {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ)
    (hp0 : ∀ k : r, 0 ≤ p k) (hp1 : ∑ k : r, p k = 1) :
    mixedUnitarySuperop U p 1 = 1 := by
  rw [mixedUnitarySuperop_apply_of_nonneg U p hp0 (1 : Matrix d d ℂ)]
  have hterm (k : r) :
      p k • ((U k : Matrix d d ℂ) * (1 : Matrix d d ℂ) * (U k : Matrix d d ℂ)ᴴ) =
        ((p k : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    have hUU : (U k : Matrix d d ℂ) * (U k : Matrix d d ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U k).2
    rw [Matrix.mul_one, hUU, ofReal_smul_matrix]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul]

/-- If every unitary `U k` commutes with `H`, then `mixedUnitarySuperop U p` is generator-covariant
with respect to `H`. -/
theorem isGeneratorCovariant_mixedUnitarySuperop {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ) {H : Matrix d d ℂ}
    (hcomm : ∀ k : r, Commute (U k : Matrix d d ℂ) H) :
    IsGeneratorCovariant (mixedUnitarySuperop U p) H := by
  rw [isGeneratorCovariant_def]; intro X
  rw [mixedUnitarySuperop_def, krausSuperop_apply, krausSuperop_apply, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set Kk : Matrix d d ℂ := ((Real.sqrt (p k) : ℝ) : ℂ) • (U k : Matrix d d ℂ)
  have hU1 : (U k : Matrix d d ℂ)ᴴ * (U k : Matrix d d ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U k).2
  have hU2 : (U k : Matrix d d ℂ) * (U k : Matrix d d ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U k).2
  have hUHadj : H * (U k : Matrix d d ℂ)ᴴ = (U k : Matrix d d ℂ)ᴴ * H := by
    calc H * (U k : Matrix d d ℂ)ᴴ
        = ((U k : Matrix d d ℂ)ᴴ * (U k : Matrix d d ℂ)) * H * (U k : Matrix d d ℂ)ᴴ := by
            rw [hU1, Matrix.one_mul]
      _ = (U k : Matrix d d ℂ)ᴴ * ((U k : Matrix d d ℂ) * H) * (U k : Matrix d d ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U k : Matrix d d ℂ)ᴴ * H * ((U k : Matrix d d ℂ) * (U k : Matrix d d ℂ)ᴴ) := by
            rw [(hcomm k).eq]; simp only [Matrix.mul_assoc]
      _ = (U k : Matrix d d ℂ)ᴴ * H := by rw [hU2, Matrix.mul_one]
  have hK1 : Kk * H = H * Kk := ((hcomm k).smul_left _).eq
  have hK2 : H * Kkᴴ = Kkᴴ * H := by
    simp only [Kk, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, hUHadj]
  have h1 : Kk * (H * X) * Kkᴴ = H * (Kk * X * Kkᴴ) := by
    rw [← Matrix.mul_assoc Kk H X, hK1]; simp only [Matrix.mul_assoc]
  have h2 : Kk * (X * H) * Kkᴴ = (Kk * X * Kkᴴ) * H := by
    rw [Matrix.mul_assoc (Kk * X) Kkᴴ H, ← hK2]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub Kk, Matrix.sub_mul, h1, h2]

/-- Monotonicity of teleportation advantage `q₁(marginalAB ρ)` under local mixed-unitary CPTP
superoperators acting on subsystem `A`. -/
theorem q1TeleAdvantage_marginalAB_mixedUnitary_le {d dC r : Type*} [Fintype d] [DecidableEq d]
    [Fintype dC] [Fintype r] (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ)
    (hp0 : ∀ k : r, 0 ≤ p k) (hp1 : ∑ k : r, p k = 1)
    {ρ : Matrix ((d × d) × dC) ((d × d) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    q1TeleAdvantage (marginalAB (localSuperopA d dC (mixedUnitarySuperop U p) ρ)) ≤
      q1TeleAdvantage (marginalAB ρ) := by
  let V : r → Matrix.unitaryGroup (d × d) ℂ := fun k ↦
    ⟨(U k : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ),
      kronecker_mem_unitaryGroup (U k) (1 : Matrix.unitaryGroup d ℂ)⟩
  have hmarg : marginalAB (localSuperopA d dC (mixedUnitarySuperop U p) ρ) =
      ∑ k : r, p k • ((V k : Matrix (d × d) (d × d) ℂ) * marginalAB ρ *
        (V k : Matrix (d × d) (d × d) ℂ)ᴴ) := by
    rw [mixedUnitarySuperop_def, marginalAB_localSuperopA_krausSuperop]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [V, Matrix.smul_kronecker, ofReal_smul_matrix, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial, Real.mul_self_sqrt (hp0 k)]
  rw [hmarg]
  have hconv := q1TeleAdvantage_sum_smul_le (fun k _ ↦ hp0 k) hp1
    fun k _ ↦ isDensityMatrix_conj_unitary (V k) (IsDensityMatrix.marginalAB hρ)
  have hinv (k : r) : q1TeleAdvantage ((V k : Matrix (d × d) (d × d) ℂ) * marginalAB ρ *
      (V k : Matrix (d × d) (d × d) ℂ)ᴴ) = q1TeleAdvantage (marginalAB ρ) :=
    q1TeleAdvantage_conj_unitary (U k) (1 : Matrix.unitaryGroup d ℂ) (marginalAB ρ)
  simp_rw [hinv, ← Finset.sum_mul, hp1, one_mul] at hconv
  exact hconv

/-- Monotonicity of cloning advantage `q₂(marginalAC ρ)` under local mixed-unitary CPTP
superoperators acting on subsystem `A`. -/
theorem q2CloneAdvantage_marginalAC_mixedUnitary_le {d dB r : Type*} [Fintype d] [DecidableEq d]
    [Fintype dB] [Fintype r] (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ)
    (hp0 : ∀ k : r, 0 ≤ p k) (hp1 : ∑ k : r, p k = 1)
    {ρ : Matrix ((d × dB) × d) ((d × dB) × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    q2CloneAdvantage (marginalAC (localSuperopA dB d (mixedUnitarySuperop U p) ρ)) ≤
      q2CloneAdvantage (marginalAC ρ) := by
  let V : r → Matrix.unitaryGroup (d × d) ℂ := fun k ↦
    ⟨(U k : Matrix d d ℂ) ⊗ₖ (1 : Matrix d d ℂ),
      kronecker_mem_unitaryGroup (U k) (1 : Matrix.unitaryGroup d ℂ)⟩
  have hmarg : marginalAC (localSuperopA dB d (mixedUnitarySuperop U p) ρ) =
      ∑ k : r, p k • ((V k : Matrix (d × d) (d × d) ℂ) * marginalAC ρ *
        (V k : Matrix (d × d) (d × d) ℂ)ᴴ) := by
    rw [mixedUnitarySuperop_def, marginalAC_localSuperopA_krausSuperop]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [V, Matrix.smul_kronecker, ofReal_smul_matrix, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial, Real.mul_self_sqrt (hp0 k)]
  rw [hmarg]
  have hconv := q2CloneAdvantage_sum_smul_le (fun k _ ↦ hp0 k) hp1
    fun k _ ↦ isDensityMatrix_conj_unitary (V k) (IsDensityMatrix.marginalAC hρ)
  have hinv (k : r) : q2CloneAdvantage ((V k : Matrix (d × d) (d × d) ℂ) * marginalAC ρ *
      (V k : Matrix (d × d) (d × d) ℂ)ᴴ) = q2CloneAdvantage (marginalAC ρ) :=
    q2CloneAdvantage_conj_unitary (U k) (1 : Matrix.unitaryGroup d ℂ) (marginalAC ρ)
  simp_rw [hinv, ← Finset.sum_mul, hp1, one_mul] at hconv
  exact hconv

/-- Monotonicity of coherence coordinate `q₃(marginalA ρ, H)` under `H`-covariant local
mixed-unitary CPTP superoperators acting on subsystem `A` of a tripartite density matrix `ρ`. -/
theorem q3Coherence_marginalA_mixedUnitary_le {dA dB dC r : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [Fintype dC] [Fintype r] (U : r → Matrix.unitaryGroup dA ℂ) (p : r → ℝ)
    (hp0 : ∀ k : r, 0 ≤ p k) (hp1 : ∑ k : r, p k = 1)
    {H : Matrix dA dA ℂ} (hH : H.IsHermitian)
    (hcomm : ∀ k : r, Commute (U k : Matrix dA dA ℂ) H)
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    q3Coherence (marginalA (localSuperopA dB dC (mixedUnitarySuperop U p) ρ)) H ≤
      q3Coherence (marginalA ρ) H := by
  exact q3Coherence_marginalA_localSuperopA_le_of_isCPTP
    (isCPTP_mixedUnitarySuperop U p hp0 hp1) hH
    (isGeneratorCovariant_mixedUnitarySuperop U p hcomm) hρ.posSemidef

/-- **Monotonicity of the resource norm under covariant local mixed-unitary channels**: for any
Hermitian generator `H` and any `H`-covariant mixed-unitary CPTP superoperator
`mixedUnitarySuperop U p` acting locally on subsystem `A`, every tripartite density matrix `ρ`
satisfies `resourceNorm H (localSuperopA d d (mixedUnitarySuperop U p) ρ) ≤ resourceNorm H ρ`. -/
theorem resourceNorm_localSuperopA_mixedUnitary_le {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] (U : r → Matrix.unitaryGroup d ℂ) (p : r → ℝ)
    (hp0 : ∀ k : r, 0 ≤ p k) (hp1 : ∑ k : r, p k = 1)
    {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hcomm : ∀ k : r, Commute (U k : Matrix d d ℂ) H)
    {ρ : Matrix ((d × d) × d) ((d × d) × d) ℂ} (hρ : ρ.IsDensityMatrix) :
    resourceNorm H (localSuperopA d d (mixedUnitarySuperop U p) ρ) ≤ resourceNorm H ρ := by
  set ρ' := localSuperopA d d (mixedUnitarySuperop U p) ρ
  have hρ' : ρ'.IsDensityMatrix :=
    isDensityMatrix_apply_of_isCPTP
      (isCPTP_localSuperopA (isCPTP_mixedUnitarySuperop U p hp0 hp1)) hρ
  have h1 : q1TeleAdvantage (marginalAB ρ') ^ 2 ≤ q1TeleAdvantage (marginalAB ρ) ^ 2 :=
    pow_le_pow_left₀ (q1TeleAdvantage_nonneg _)
      (q1TeleAdvantage_marginalAB_mixedUnitary_le U p hp0 hp1 hρ) 2
  have h2 : q2CloneAdvantage (marginalAC ρ') ^ 2 ≤ q2CloneAdvantage (marginalAC ρ) ^ 2 :=
    pow_le_pow_left₀ (q2CloneAdvantage_nonneg _)
      (q2CloneAdvantage_marginalAC_mixedUnitary_le U p hp0 hp1 hρ) 2
  have h3 : q3Coherence (marginalA ρ') H ^ 2 ≤ q3Coherence (marginalA ρ) H ^ 2 :=
    pow_le_pow_left₀ (q3Coherence_nonneg (IsDensityMatrix.marginalA hρ').posSemidef hH)
      (q3Coherence_marginalA_mixedUnitary_le U p hp0 hp1 hH hcomm hρ) 2
  rw [resourceNorm_def, resourceNorm_def]
  linarith

/-- Strict inward contraction witness on three qubits: there exist a Hermitian Pauli-X generator
`H`, a three-qubit product density matrix `ρ`, and an `H`-covariant mixed-unitary CPTP channel
`mixedUnitarySuperop U p` (`50%` identity, `50%` Pauli-X) that strictly contracts `resourceNorm H`
from `1` down to `0`. -/
theorem exists_mixedUnitarySuperop_strict_resourceNorm_contraction :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ)
      (U : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ) (p : Fin 2 → ℝ)
      (ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ),
      H.IsHermitian ∧ (∀ k : Fin 2, 0 ≤ p k) ∧ (∑ k : Fin 2, p k = 1) ∧
        (∀ k : Fin 2, Commute (U k : Matrix (Fin 2) (Fin 2) ℂ) H) ∧ ρ.IsDensityMatrix ∧
        resourceNorm H ρ = 1 ∧
        resourceNorm H (localSuperopA (Fin 2) (Fin 2) (mixedUnitarySuperop U p) ρ) = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  have hH : H.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]
  have hHH : H * H = 1 := by
    rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  have hHU : H ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH.eq]; exact hHH
  let U : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ := ![1, ⟨H, hHU⟩]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ψ0 : Matrix (Fin 2) (Fin 2) ℂ := ketVec ![1, 0]
  let ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := (ψ0 ⊗ₖ ψ0) ⊗ₖ ψ0
  have htight := qirc_tight_coherence
  have hp0 : ∀ k : Fin 2, 0 ≤ p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hp1 : ∑ k : Fin 2, p k = 1 := by norm_num [p, Fin.sum_univ_two]
  have hcomm : ∀ k : Fin 2, Commute (U k : Matrix (Fin 2) (Fin 2) ℂ) H := fun k ↦ by
    fin_cases k
    · exact Commute.one_left H
    · exact Commute.refl H
  have hψ0_dm : ψ0.IsDensityMatrix := isDensityMatrix_ketVec (by simp [Fin.sum_univ_two])
  have hmix_eq : mixedUnitarySuperop U p ψ0 = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hU0 : (U 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have hU1 : (U 1 : Matrix (Fin 2) (Fin 2) ℂ) = H := rfl
    rw [mixedUnitarySuperop_apply_of_nonneg U p hp0, Fin.sum_univ_two, hU0, hU1,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hH.eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [p, ψ0, H, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.mul_apply, ketVec_apply, TauCeti.pauli_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul] <;>
      norm_num
  have hloc_eq : localSuperopA (Fin 2) (Fin 2) (mixedUnitarySuperop U p) ρ =
      (((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ψ0) ⊗ₖ ψ0 := by
    ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    simp only [localSuperopA_apply, ρ]
    have hsl :
        (Matrix.of fun x y : Fin 2 ↦ ((ψ0 ⊗ₖ ψ0) ⊗ₖ ψ0) ((x, b₁), c₁) ((y, b₂), c₂)) =
          (ψ0 b₁ b₂ * ψ0 c₁ c₂) • ψ0 := by
      ext x y
      simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsl, map_smul, hmix_eq]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  have hmix_dm : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    simpa using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hmAB :
      marginalAB ((((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ψ0) ⊗ₖ ψ0) =
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ψ0 := by
    ext i j
    rw [marginalAB_apply]
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    change _ * ψ0.trace = _
    rw [hψ0_dm.trace, mul_one]
  have hmAC :
      marginalAC ((((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ψ0) ⊗ₖ ψ0) =
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ψ0 := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    rw [marginalAC_apply]
    simp only [Matrix.kroneckerMap_apply]
    have hsum : (∑ b : Fin 2, (((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a₁ a₂ * ψ0 b b) *
        ψ0 c₁ c₂) =
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a₁ a₂ * ψ0.trace * ψ0 c₁ c₂ := by
      rw [Matrix.trace]; simp only [Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hsum, hψ0_dm.trace, mul_one]
  have hmA :
      marginalA ((((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ψ0) ⊗ₖ ψ0) =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [marginalA_def, hmAB]
    ext a₁ a₂
    simp only [Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    change _ * ψ0.trace = _
    rw [hψ0_dm.trace, mul_one]
  refine ⟨H, U, p, ρ, hH, hp0, hp1, hcomm, htight.1, htight.2.2.2.2.2.2, ?_⟩
  rw [hloc_eq, resourceNorm_def, hmAB, hmAC, hmA,
    q1TeleAdvantage_product_zero hmix_dm hψ0_dm,
    q2CloneAdvantage_product_zero hmix_dm hψ0_dm]
  have hq3 : q3Coherence ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) H = 0 := by
    simpa using q3Coherence_inv_card_smul_one H
  rw [hq3]
  norm_num

end MixedUnitary

end Papers.arxiv_2506_11741
