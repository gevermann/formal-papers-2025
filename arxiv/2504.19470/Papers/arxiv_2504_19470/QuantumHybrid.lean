module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.Prelims

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reflection Oracles, Hybrid Method, and Good-Witness Lower Bound (Theorem 4.3)

This module formalizes the reflection oracle family `U_ψ = I - 2 |ψ⟩⟨ψ|`, the BBBV/AK07 hybrid
method (supporting `U`, `U†`, `Uᵀ`, `conj(U)` and controlled calls), and **Theorem 4.3**
(modification of Aaronson–Kuperberg 2007 Theorem 3.3) of Agarwal and Kundu,
*Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.reflectionGate`: the reflection unitary `U_ψ = I - 2 |ψ⟩⟨ψ|`.
* `Papers.arxiv_2504_19470.overrideOracle`: replacing width `n` of a background quantum oracle.
* `Papers.arxiv_2504_19470.goodWitnessSet`: good-witness partition `S(w)` of pure states.

## Main results

* `Papers.arxiv_2504_19470.hybrid_expectation_bound`: expected state disturbance bound via
  Lemma 2.13 (`geometric_lemma`).
* `Papers.arxiv_2504_19470.ak07_good_witness_lower_bound`: Theorem 4.3.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Matrix Finset MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace ProbabilityTheory ComplexOrder

/-! ### Reflection Oracles `U_ψ = I - 2 |ψ⟩⟨ψ|` -/

/-- Canonical equivalence between `n`-bit strings and `Fin (2 ^ n)`. -/
@[expose] noncomputable def bitsEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Reindex a pure state `ψ : ComplexSphere (2 ^ n)` onto `n`-qubit basis states `Fin n → Bool`. -/
@[expose] noncomputable def bitsVecOfSphere {n : ℕ} (ψ : ComplexSphere (2 ^ n)) : Qubits n :=
  WithLp.toLp 2 fun x => ψ.1.ofLp (bitsEquivFin n x)

theorem norm_bitsVecOfSphere {n : ℕ} (ψ : ComplexSphere (2 ^ n)) :
    ‖bitsVecOfSphere ψ‖ = 1 := by
  have hsq : ‖bitsVecOfSphere ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum := Fintype.sum_equiv (bitsEquivFin n)
      (fun x => ‖(bitsVecOfSphere ψ).ofLp x‖ ^ 2)
      (fun i => ‖ψ.1.ofLp i‖ ^ 2) (fun _ => rfl)
    rw [hsum, ← EuclideanSpace.norm_sq_eq]
    have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
    rw [h1, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)

/-- The Householder reflection matrix `I - 2 |v⟩⟨v|` on a finite index type `ι`. -/
@[expose] noncomputable def reflectionMatrix {ι : Type*} [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  1 - (2 : ℂ) • Matrix.of fun y x => v.ofLp y * star (v.ofLp x)

theorem reflectionMatrix_apply {ι : Type*} [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (y x : ι) :
    reflectionMatrix v y x = (if y = x then 1 else 0) - 2 * (v.ofLp y * star (v.ofLp x)) := by
  simp [reflectionMatrix, Matrix.one_apply]

private theorem reflectionMatrix_hermitian {ι : Type*} [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : (reflectionMatrix v)ᴴ = reflectionMatrix v := by
  ext y x
  by_cases h : y = x
  · subst h; simp [reflectionMatrix, Matrix.conjTranspose_apply, mul_comm]
  · simp [reflectionMatrix, Matrix.conjTranspose_apply, h, Ne.symm h, mul_comm]

private theorem reflectionMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    reflectionMatrix v * reflectionMatrix v = 1 := by
  have hvv : ∑ z : ι, star (v.ofLp z) * v.ofLp z = 1 := by
    have hsq : ∑ z : ι, star (v.ofLp z) * v.ofLp z = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    rw [hsq, hv]; norm_num
  ext y x
  simp only [reflectionMatrix, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ z : ι, (if y = z then (1 : ℂ) else 0) * (if z = x then 1 else 0) =
      if y = x then 1 else 0 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [Ne.symm hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have h2 : ∑ z : ι, (if y = z then (1 : ℂ) else 0) * (2 * (v.ofLp z * star (v.ofLp x))) =
      2 * (v.ofLp y * star (v.ofLp x)) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [Ne.symm hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have h3 : ∑ z : ι, 2 * (v.ofLp y * star (v.ofLp z)) * (if z = x then (1 : ℂ) else 0) =
      2 * (v.ofLp y * star (v.ofLp x)) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx; simp [hzx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have h4 : ∑ z : ι, 2 * (v.ofLp y * star (v.ofLp z)) * (2 * (v.ofLp z * star (v.ofLp x))) =
      4 * (v.ofLp y * star (v.ofLp x)) := by
    calc ∑ z : ι, 2 * (v.ofLp y * star (v.ofLp z)) * (2 * (v.ofLp z * star (v.ofLp x)))
        = 4 * (v.ofLp y * star (v.ofLp x)) * ∑ z : ι, star (v.ofLp z) * v.ofLp z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = 4 * (v.ofLp y * star (v.ofLp x)) := by rw [hvv, mul_one]
  rw [h1, h2, h3, h4]
  ring

/-- The `n`-qubit reflection unitary `U_ψ = I - 2 |ψ⟩⟨ψ|`. -/
noncomputable def reflectionGate {n : ℕ} (ψ : ComplexSphere (2 ^ n)) : Gate n :=
  ⟨reflectionMatrix (bitsVecOfSphere ψ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reflectionMatrix_hermitian]
    exact reflectionMatrix_mul_self (norm_bitsVecOfSphere ψ)⟩

theorem reflectionGate_val {n : ℕ} (ψ : ComplexSphere (2 ^ n)) :
    (reflectionGate ψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      reflectionMatrix (bitsVecOfSphere ψ) := by
  unfold reflectionGate; rfl

/-- Complex-conjugate pure state `conj(ψ)` on `ComplexSphere N`. -/
noncomputable def conjSphere {N : ℕ} (ψ : ComplexSphere N) : ComplexSphere N :=
  ⟨WithLp.toLp 2 fun i => star (ψ.1.ofLp i), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 fun i => star (ψ.1.ofLp i) : EuclideanSpace ℂ (Fin N))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [norm_star]
      rw [← EuclideanSpace.norm_sq_eq]
      have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
      rw [h1, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)⟩

theorem apply_reflectionGate {n : ℕ} (kind : OracleOpKind) (ψ : ComplexSphere (2 ^ n)) :
    kind.apply (reflectionGate ψ) =
      match kind with
      | .fwd | .dag => reflectionGate ψ
      | .trans | .conj => reflectionGate (conjSphere ψ) := by
  cases kind with
  | fwd => exact OracleOpKind.apply_fwd _
  | dag =>
    apply Subtype.ext
    rw [OracleOpKind.apply_dag]
    change (reflectionGate ψ).1ᴴ = (reflectionGate ψ).1
    rw [reflectionGate_val, reflectionMatrix_hermitian]
  | trans =>
    apply Subtype.ext
    rw [OracleOpKind.apply_trans_val]
    ext y x
    simp only [transpose_apply, reflectionGate_val, reflectionMatrix, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, bitsVecOfSphere,
      conjSphere, WithLp.ofLp_toLp, star_star]
    by_cases h : y = x
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]
  | conj =>
    apply Subtype.ext
    rw [OracleOpKind.apply_conj_val]
    ext y x
    simp only [map_apply, reflectionGate_val, reflectionMatrix, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, bitsVecOfSphere,
      conjSphere, WithLp.ofLp_toLp]
    by_cases h : y = x <;> simp [h]

/-- Replace width `n` of a background quantum oracle `U₀` by a specific `n`-qubit gate `G`. -/
@[expose] noncomputable def overrideOracle (U₀ : QuantumOracle) (n : ℕ) (G : Gate n) :
    QuantumOracle :=
  fun k => if h : k = n then h ▸ G else U₀ k

theorem overrideOracle_self (U₀ : QuantumOracle) (n : ℕ) (G : Gate n) :
    overrideOracle U₀ n G n = G := by
  simp [overrideOracle]

theorem overrideOracle_of_ne (U₀ : QuantumOracle) {n k : ℕ} (h : k ≠ n) (G : Gate n) :
    overrideOracle U₀ n G k = U₀ k := by
  simp [overrideOracle, h]

/-! ### Hybrid Method and Reduced Density Matrix Bound -/

/-- For any two states `Φ₁, Φ₂` of norm `1` and any subset `A` of outcomes,
`|measureProb Φ₁ A - measureProb Φ₂ A| ≤ 2 ‖Φ₁ - Φ₂‖`. -/
theorem abs_measureProb_sub_le {m : ℕ} {Φ₁ Φ₂ : Qubits m}
    (h₁ : ‖Φ₁‖ = 1) (h₂ : ‖Φ₂‖ = 1) (A : Finset (Fin m → Bool)) :
    |measureProb Φ₁ A - measureProb Φ₂ A| ≤ 2 * ‖Φ₁ - Φ₂‖ := by
  have hsub : measureProb Φ₁ A - measureProb Φ₂ A =
      ∑ y ∈ A, (‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2) := by
    rw [measureProb, measureProb, Finset.sum_sub_distrib]
  rw [hsub]
  have h1 : |∑ y ∈ A, (‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2)| ≤
      ∑ y : Fin m → Bool, ‖(Φ₁ - Φ₂).ofLp y‖ * (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) := by
    calc |∑ y ∈ A, (‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2)|
        ≤ ∑ y ∈ A, |‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin m → Bool, |‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      _ ≤ ∑ y : Fin m → Bool, ‖(Φ₁ - Φ₂).ofLp y‖ * (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hfac : ‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2 =
              (‖Φ₁.ofLp y‖ - ‖Φ₂.ofLp y‖) * (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
    (f := fun y : Fin m → Bool => ‖(Φ₁ - Φ₂).ofLp y‖)
    (g := fun y : Fin m → Bool => ‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖)
  have hsq1 : Real.sqrt (∑ y : Fin m → Bool, ‖(Φ₁ - Φ₂).ofLp y‖ ^ 2) = ‖Φ₁ - Φ₂‖ := by
    rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have hsq2 : ∑ y : Fin m → Bool, (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2 ≤ 4 := by
    have hpt (y : Fin m → Bool) :
        (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2 ≤ 2 * (‖Φ₁.ofLp y‖ ^ 2 + ‖Φ₂.ofLp y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖Φ₁.ofLp y‖ - ‖Φ₂.ofLp y‖)]
    calc ∑ y : Fin m → Bool, (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2
        ≤ ∑ y : Fin m → Bool, 2 * (‖Φ₁.ofLp y‖ ^ 2 + ‖Φ₂.ofLp y‖ ^ 2) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = 2 * (∑ y : Fin m → Bool, ‖Φ₁.ofLp y‖ ^ 2 + ∑ y : Fin m → Bool, ‖Φ₂.ofLp y‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (‖Φ₁‖ ^ 2 + ‖Φ₂‖ ^ 2) := by
          rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
      _ = 4 := by rw [h₁, h₂]; norm_num
  have hrt2 : Real.sqrt (∑ y : Fin m → Bool, (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2) ≤ 2 := by
    calc Real.sqrt (∑ y : Fin m → Bool, (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq2
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc |∑ y ∈ A, (‖Φ₁.ofLp y‖ ^ 2 - ‖Φ₂.ofLp y‖ ^ 2)|
      ≤ Real.sqrt (∑ y, ‖(Φ₁ - Φ₂).ofLp y‖ ^ 2) *
          Real.sqrt (∑ y, (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2) := h1.trans hcs
    _ = ‖Φ₁ - Φ₂‖ * Real.sqrt (∑ y, (‖Φ₁.ofLp y‖ + ‖Φ₂.ofLp y‖) ^ 2) := by rw [hsq1]
    _ ≤ ‖Φ₁ - Φ₂‖ * 2 := mul_le_mul_of_nonneg_left hrt2 (norm_nonneg _)
    _ = 2 * ‖Φ₁ - Φ₂‖ := mul_comm _ _

/-- Pad any PSD matrix of trace `≤ 1` on `ℂ^N` (`N ≥ 1`) to a density matrix of trace `1` that
dominates it pointwise in quadratic form. -/
private theorem exists_densityMatrix_ge_of_posSemidef_trace_le {N : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef) (htr : M.trace.re ≤ 1) :
    ∃ ρ : Matrix (Fin N) (Fin N) ℂ, IsDensityMatrix ρ ∧
      ∀ ψ : ComplexSphere N,
        (star ψ.1.ofLp ⬝ᵥ M *ᵥ ψ.1.ofLp).re ≤ (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re := by
  let δ : ℝ := (1 - M.trace.re) / N
  have hδ : 0 ≤ δ := div_nonneg (by linarith) (Nat.cast_nonneg N)
  let ρ : Matrix (Fin N) (Fin N) ℂ := M + (δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hMtr_im : M.trace.im = 0 := by
    have hH := hM.isHermitian
    rw [hH.trace_eq_sum_eigenvalues]
    simp
  have hρ_psd : ρ.PosSemidef := by
    refine hM.add ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    · have h1 : star x ⬝ᵥ ((δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ x =
          (δ : ℂ) * ∑ i : Fin N, star (x i) * x i := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        rfl
      have hsum : (∑ i : Fin N, star (x i) * x i) = ((∑ i : Fin N, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj']
      rw [h1, hsum, ← Complex.ofReal_mul, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg hδ (Finset.sum_nonneg fun _ _ => sq_nonneg _), rfl⟩
  have hρ_tr : ρ.trace = 1 := by
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMtr : M.trace = (M.trace.re : ℂ) := Complex.ext rfl (by simp [hMtr_im])
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hMtr]
    simp only [smul_eq_mul, δ]
    push_cast
    field_simp [hNne]
    ring
  refine ⟨ρ, ⟨hρ_psd, hρ_tr⟩, fun ψ => ?_⟩
  have hadd : star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp =
      star ψ.1.ofLp ⬝ᵥ M *ᵥ ψ.1.ofLp + (δ : ℂ) * (star ψ.1.ofLp ⬝ᵥ ψ.1.ofLp) := by
    simp [ρ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [hadd, Complex.add_re]
  have hnorm : star ψ.1.ofLp ⬝ᵥ ψ.1.ofLp = 1 := by
    have hsq : star ψ.1.ofLp ⬝ᵥ ψ.1.ofLp = ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj']
    have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
    rw [hsq, h1]; norm_num
  rw [hnorm, mul_one, Complex.ofReal_re]
  linarith

/-- Single-query disturbance bound for an oracle instruction of width `n`:
for any unit state `Φ : Qubits W`, there exists a density matrix `ρ` (independent of `ψ`) such that
for every `ψ : ComplexSphere (2^n)`,
`‖p(U_ψ) Φ - p(I) Φ‖ ≤ 2 √(Re ⟨ψ | ρ | ψ⟩)`. -/
private theorem single_query_disturbance {W n : ℕ} (U₀ : QuantumOracle)
    (g : UnitaryOracleGateCode) (Φ : Qubits W) (hΦ : ‖Φ‖ = 1) :
    ∃ ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, IsDensityMatrix ρ ∧
      ∀ ψ : ComplexSphere (2 ^ n),
        ‖OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ -
          OracleQTM.evalGate (overrideOracle U₀ n 1) g Φ‖ ≤
          2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) := by
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  -- Trivial helper when both gates coincide (0 ≤ RHS).
  have htriv : ∃ ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, IsDensityMatrix ρ ∧
      ∀ ψ : ComplexSphere (2 ^ n),
        (0 : ℝ) ≤ 2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) := by
    obtain ⟨ρ, hρ, _⟩ := exists_densityMatrix_ge_of_posSemidef_trace_le hN1
      (M := (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) Matrix.PosSemidef.zero (by simp)
    exact ⟨ρ, hρ, fun _ => by positivity⟩
  cases g with
  | gate c =>
    obtain ⟨ρ, hρ, h0⟩ := htriv
    refine ⟨ρ, hρ, fun ψ => ?_⟩
    simp only [OracleQTM.evalGate_eq, UnitaryOracleGateCode.toPlacedGate?_gate,
        sub_self, norm_zero]
    exact h0 ψ
  | oracle kind ctrl targets =>
    by_cases hlen : targets.length = n
    · subst hlen
      -- Reduce any `OracleOpKind` to either `ψ` or `conjSphere ψ`, and define the reduced
      -- density matrix `M` on the target wires `targets`.
      have hsub_of_vec (A : Fin targets.length ↪ Fin W) (active : (Fin W → Bool) → Bool)
          (hactive : ∀ y x, (∀ j, (¬∃ i, A i = j) → y j = x j) → active y = active x)
          (hgate_diff : ∀ (ψ : ComplexSphere (2 ^ targets.length)) (y : Fin W → Bool),
            (OracleQTM.evalGate (overrideOracle U₀ targets.length (reflectionGate ψ))
              (.oracle kind ctrl targets) Φ -
            OracleQTM.evalGate (overrideOracle U₀ targets.length 1)
              (.oracle kind ctrl targets) Φ).ofLp y =
            if active y then
              let v := match kind with
                | .fwd | .dag => bitsVecOfSphere ψ
                | .trans | .conj => bitsVecOfSphere (conjSphere ψ)
              (-2 : ℂ) * v.ofLp (y ∘ A) *
                ∑ z : Fin targets.length → Bool,
                  star (v.ofLp z) * Φ.ofLp ((splitEquiv A).symm (z, (splitEquiv A y).2))
            else 0) :
          ∃ ρ : Matrix (Fin (2 ^ targets.length)) (Fin (2 ^ targets.length)) ℂ,
            IsDensityMatrix ρ ∧
            ∀ ψ : ComplexSphere (2 ^ targets.length),
              ‖OracleQTM.evalGate (overrideOracle U₀ targets.length (reflectionGate ψ))
                (.oracle kind ctrl targets) Φ -
              OracleQTM.evalGate (overrideOracle U₀ targets.length 1)
                (.oracle kind ctrl targets) Φ‖ ≤
                2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) := by
        -- Build the reduced Gram matrix `M₀` on `Fin (2 ^ n)` (conjugating for `.trans`/`.conj`).
        let Rest := {j : Fin W // ¬∃ i, A i = j} → Bool
        let Φsplit (b : Fin targets.length → Bool) (r : Rest) : ℂ :=
          if active ((splitEquiv A).symm (b, r)) then
            Φ.ofLp ((splitEquiv A).symm (b, r))
          else 0
        let Mraw : Matrix (Fin (2 ^ targets.length)) (Fin (2 ^ targets.length)) ℂ :=
          Matrix.of fun i j =>
            ∑ r : Rest,
              Φsplit ((bitsEquivFin targets.length).symm i) r *
                star (Φsplit ((bitsEquivFin targets.length).symm j) r)
        let M : Matrix (Fin (2 ^ targets.length)) (Fin (2 ^ targets.length)) ℂ :=
          match kind with
          | .fwd | .dag => Mraw
          | .trans | .conj => Mraw.map star
        have hMraw_quad (u : Fin (2 ^ targets.length) → ℂ) :
            star u ⬝ᵥ Mraw *ᵥ u =
              ((∑ r : Rest, ‖∑ i : Fin (2 ^ targets.length),
                star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r‖ ^ 2 : ℝ) : ℂ) := by
          trans ∑ r : Rest,
            (∑ i : Fin (2 ^ targets.length),
              star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r) *
            star (∑ i : Fin (2 ^ targets.length),
              star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r)
          · simp only [dotProduct, Matrix.mulVec, Mraw, Matrix.of_apply, Pi.star_apply,
              star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          · push_cast
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Complex.star_def, Complex.mul_conj']
        have hM_psd : M.PosSemidef := by
          have hraw_psd : Mraw.PosSemidef := by
            rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun u => ?_⟩
            · ext i j
              simp only [Mraw, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul',
                star_star]
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            · rw [hMraw_quad, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
              exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, rfl⟩
          cases kind with
          | fwd | dag => exact hraw_psd
          | trans | conj =>
            rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun u => ?_⟩
            · ext i j
              simp only [M, Mraw, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
                star_sum, star_mul', star_star]
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            · have hconj : star u ⬝ᵥ Mraw.map star *ᵥ u =
                  star (star (star u) ⬝ᵥ Mraw *ᵥ star u) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum,
                  star_mul', star_star]
              rw [show M = Mraw.map star from rfl, hconj, Complex.star_def, Complex.nonneg_iff,
                Complex.conj_re, Complex.conj_im]
              obtain ⟨hre, him⟩ :=
                Complex.nonneg_iff.mp (hraw_psd.dotProduct_mulVec_nonneg (star u))
              exact ⟨hre, by linarith⟩
        have hM_tr : M.trace.re ≤ 1 := by
          have hraw_tr : Mraw.trace.re ≤ 1 := by
            have htr_eq : Mraw.trace =
                ((∑ b : Fin targets.length → Bool, ∑ r : Rest, ‖Φsplit b r‖ ^ 2 : ℝ) : ℂ) := by
              simp only [Matrix.trace, Matrix.diag_apply, Mraw, Matrix.of_apply]
              rw [Fintype.sum_equiv (bitsEquivFin targets.length).symm
                (fun i => ∑ r : Rest, Φsplit ((bitsEquivFin targets.length).symm i) r *
                  star (Φsplit ((bitsEquivFin targets.length).symm i) r))
                (fun b => ∑ r : Rest, Φsplit b r * star (Φsplit b r)) (fun _ => rfl)]
              push_cast
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
              rw [Complex.star_def, Complex.mul_conj']
            rw [htr_eq, Complex.ofReal_re]
            have hle : ∑ b : Fin targets.length → Bool, ∑ r : Rest, ‖Φsplit b r‖ ^ 2 ≤
                ∑ y : Fin W → Bool, ‖Φ.ofLp y‖ ^ 2 := by
              rw [← Fintype.sum_prod_type
                (fun p : (Fin targets.length → Bool) × Rest => ‖Φsplit p.1 p.2‖ ^ 2)]
              rw [← Fintype.sum_equiv (splitEquiv A).symm
                (fun p : (Fin targets.length → Bool) × Rest => ‖Φ.ofLp ((splitEquiv A).symm p)‖ ^ 2)
                (fun y => ‖Φ.ofLp y‖ ^ 2) (fun _ => rfl)]
              refine Finset.sum_le_sum fun p _ => ?_
              dsimp only [Φsplit]
              split_ifs <;> simp
            rw [← EuclideanSpace.norm_sq_eq, hΦ, one_pow] at hle
            exact hle
          cases kind with
          | fwd | dag => exact hraw_tr
          | trans | conj =>
            have hct : (Mraw.map star).trace = star Mraw.trace := by
              simp [Matrix.trace, Matrix.diag_apply, star_sum]
            rw [show M = Mraw.map star from rfl, hct, Complex.star_def, Complex.conj_re]
            exact hraw_tr
        obtain ⟨ρ, hρ, hρ_ge⟩ := exists_densityMatrix_ge_of_posSemidef_trace_le hN1 hM_psd hM_tr
        refine ⟨ρ, hρ, fun ψ => ?_⟩
        -- Compute `‖ΔΦ‖² = 4 * (star ψ ⬝ᵥ M *ᵥ ψ).re`.
        let u : Fin (2 ^ targets.length) → ℂ :=
          match kind with
          | .fwd | .dag => ψ.1.ofLp
          | .trans | .conj => star ψ.1.ofLp
        have hu_norm :
            ∑ b : Fin targets.length → Bool, ‖u (bitsEquivFin targets.length b)‖ ^ 2 = 1 := by
          have hsum := Fintype.sum_equiv (bitsEquivFin targets.length)
            (fun b => ‖u (bitsEquivFin targets.length b)‖ ^ 2)
            (fun i => ‖u i‖ ^ 2) (fun _ => rfl)
          rw [hsum]
          have h1 : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
          cases kind <;> simp only [u, Pi.star_apply, norm_star] <;>
            rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
        have hnorm_sq :
            ‖OracleQTM.evalGate (overrideOracle U₀ targets.length (reflectionGate ψ))
              (.oracle kind ctrl targets) Φ -
            OracleQTM.evalGate (overrideOracle U₀ targets.length 1)
              (.oracle kind ctrl targets) Φ‖ ^ 2 =
            4 * (star ψ.1.ofLp ⬝ᵥ M *ᵥ ψ.1.ofLp).re := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [← Fintype.sum_equiv (splitEquiv A).symm
            (fun p => ‖(OracleQTM.evalGate (overrideOracle U₀ targets.length (reflectionGate ψ))
                (.oracle kind ctrl targets) Φ -
              OracleQTM.evalGate (overrideOracle U₀ targets.length 1)
                (.oracle kind ctrl targets) Φ).ofLp ((splitEquiv A).symm p)‖ ^ 2)
            _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
          have hterm (r : Rest) (b : Fin targets.length → Bool) :
              ‖(OracleQTM.evalGate (overrideOracle U₀ targets.length (reflectionGate ψ))
                  (.oracle kind ctrl targets) Φ -
                OracleQTM.evalGate (overrideOracle U₀ targets.length 1)
                  (.oracle kind ctrl targets) Φ).ofLp ((splitEquiv A).symm (b, r))‖ ^ 2 =
              4 * ‖u (bitsEquivFin targets.length b)‖ ^ 2 *
                ‖∑ i : Fin (2 ^ targets.length),
                  star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r‖ ^ 2 := by
            rw [hgate_diff ψ ((splitEquiv A).symm (b, r))]
            have hv_eq (z : Fin targets.length → Bool) :
                (match kind with
                  | .fwd | .dag => bitsVecOfSphere ψ
                  | .trans | .conj => bitsVecOfSphere (conjSphere ψ)).ofLp z =
                  u (bitsEquivFin targets.length z) := by
              cases kind <;> rfl
            have hcomp : ((splitEquiv A).symm (b, r)) ∘ A = b := by
              funext i; exact splitEquiv_symm_apply_wire A b r i
            have hsnd : (splitEquiv A ((splitEquiv A).symm (b, r))).2 = r := by
              rw [Equiv.apply_symm_apply]
            have hact_eq (z : Fin targets.length → Bool) :
                active ((splitEquiv A).symm (z, r)) = active ((splitEquiv A).symm (b, r)) := by
              refine hactive _ _ fun j hj => ?_
              rw [splitEquiv_symm_apply_of_not A z r j hj,
                splitEquiv_symm_apply_of_not A b r j hj]
            by_cases hact : active ((splitEquiv A).symm (b, r)) = true
            · simp only [hact, ↓reduceIte, hcomp, hsnd, hv_eq, norm_mul, norm_neg,
                Complex.norm_ofNat, mul_pow]
              have hsum_eq : ∑ z : Fin targets.length → Bool,
                  star (u (bitsEquivFin targets.length z)) *
                    Φ.ofLp ((splitEquiv A).symm (z, r)) =
                  ∑ i : Fin (2 ^ targets.length),
                    star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r := by
                refine Fintype.sum_equiv (bitsEquivFin targets.length) _ _ fun z => ?_
                simp only [Equiv.symm_apply_apply, Φsplit, hact_eq z, hact, ↓reduceIte]
              rw [hsum_eq]; ring
            · simp only [hact, Bool.false_eq_true, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
              have hsum0 : ∑ i : Fin (2 ^ targets.length),
                  star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                simp [Φsplit, hact_eq ((bitsEquivFin targets.length).symm i), hact]
              rw [hsum0]; simp
          simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hu_norm, mul_one]
          have hquad_M : (star ψ.1.ofLp ⬝ᵥ M *ᵥ ψ.1.ofLp).re =
              ∑ r : Rest, ‖∑ i : Fin (2 ^ targets.length),
                star (u i) * Φsplit ((bitsEquivFin targets.length).symm i) r‖ ^ 2 := by
            cases kind with
            | fwd | dag =>
              have hre := congrArg Complex.re (hMraw_quad ψ.1.ofLp)
              rw [Complex.ofReal_re] at hre
              exact hre
            | trans | conj =>
              have hconj : star ψ.1.ofLp ⬝ᵥ Mraw.map star *ᵥ ψ.1.ofLp =
                  star (star (star ψ.1.ofLp) ⬝ᵥ Mraw *ᵥ star ψ.1.ofLp) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum,
                  star_mul', star_star]
              have hre := congrArg Complex.re (hMraw_quad (star ψ.1.ofLp))
              rw [Complex.ofReal_re] at hre
              rw [show M = Mraw.map star from rfl, hconj, Complex.star_def, Complex.conj_re]
              exact hre
          rw [hquad_M, Finset.mul_sum]
        have hle_sq :
            ‖OracleQTM.evalGate (overrideOracle U₀ targets.length (reflectionGate ψ))
              (.oracle kind ctrl targets) Φ -
            OracleQTM.evalGate (overrideOracle U₀ targets.length 1)
              (.oracle kind ctrl targets) Φ‖ ^ 2 ≤
            (2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re)) ^ 2 := by
          have hnn : 0 ≤ (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re :=
            RCLike.re_to_complex (x := _) ▸ hρ.1.re_dotProduct_nonneg ψ.1.ofLp
          rw [hnorm_sq, mul_pow, Real.sq_sqrt hnn]
          linarith [hρ_ge ψ]
        exact le_of_sq_le_sq hle_sq (by positivity)
      -- Now instantiate `hsub_of_vec` for `ctrl = none` and `ctrl = some c`.
      cases ctrl with
      | none =>
        by_cases hwf : targets.Nodup ∧ ∀ i ∈ targets, i < W
        · let A := UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2
          refine hsub_of_vec A (fun _ => true) (fun _ _ _ => rfl) fun ψ y => ?_
          simp only [OracleQTM.evalGate_eq,
            UnitaryOracleGateCode.toPlacedGate?_oracle_none,
            dite_eq_left_of_eq_true (eq_true hwf), overrideOracle_self, OracleOpKind.apply_one,
            PlacedGate.eval, PlacedGate.matrix, WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply,
            mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, place_apply, ↓reduceIte]
          have hsum_split :
              ∑ z : Fin W → Bool,
                ((if ∀ j, (¬∃ i, A i = j) → y j = z j then
                    (kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) (z ∘ A) else 0) -
                  (if ∀ j, (¬∃ i, A i = j) → y j = z j then
                    ((1 : Gate targets.length) : Matrix _ _ ℂ) (y ∘ A) (z ∘ A) else 0)) *
                  Φ.ofLp z =
              ∑ p : (Fin targets.length → Bool) × ({j : Fin W // ¬∃ i, A i = j} → Bool),
                (if (splitEquiv A y).2 = p.2 then
                  ((kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) p.1 -
                    (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) p.1) else 0) *
                  Φ.ofLp ((splitEquiv A).symm p) :=
            Fintype.sum_equiv (splitEquiv A) _ _ fun z => by
              rw [Equiv.symm_apply_apply]
              have hagree : (∀ j, (¬∃ i, A i = j) → y j = z j) ↔
                  (splitEquiv A y).2 = (splitEquiv A z).2 := by
                simp [splitEquiv_apply_snd, funext_iff]
              by_cases ha : ∀ j, (¬∃ i, A i = j) → y j = z j
              · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left (hagree.mp ha),
                  splitEquiv_apply_fst]
                rfl
              · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right (mt hagree.mpr ha), sub_self]
          refine hsum_split.trans ?_
          rw [Fintype.sum_prod_type]
          have hcol (z : Fin targets.length → Bool) :
              ∑ r : {j : Fin W // ¬∃ i, A i = j} → Bool,
                (if (splitEquiv A y).2 = r then
                  ((kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) z -
                    (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) z) else 0) *
                  Φ.ofLp ((splitEquiv A).symm (z, r)) =
              ((kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) z -
                (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) z) *
                Φ.ofLp ((splitEquiv A).symm (z, (splitEquiv A y).2)) := by
            rw [Finset.sum_eq_single (splitEquiv A y).2]
            · rw [ite_eq_left rfl]
            · intro r _ hr; rw [ite_eq_right (Ne.symm hr), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hdiff (z : Fin targets.length → Bool) :
              (kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) z -
                (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) z =
              (-2 : ℂ) *
                (match kind with
                  | .fwd | .dag => bitsVecOfSphere ψ
                  | .trans | .conj => bitsVecOfSphere (conjSphere ψ)).ofLp (y ∘ A) *
                star ((match kind with
                  | .fwd | .dag => bitsVecOfSphere ψ
                  | .trans | .conj => bitsVecOfSphere (conjSphere ψ)).ofLp z) := by
            rw [apply_reflectionGate]
            cases kind <;> simp [reflectionGate_val, reflectionMatrix] <;> ring
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hcol z, hdiff z, mul_assoc]
        · obtain ⟨ρ, hρ, h0⟩ := htriv
          refine ⟨ρ, hρ, fun ψ => ?_⟩
          simp only [OracleQTM.evalGate_eq,
            UnitaryOracleGateCode.toPlacedGate?_oracle_none,
            dite_eq_right_of_eq_false (eq_false hwf), sub_self, norm_zero]
          exact h0 ψ
      | some c =>
        by_cases hwf : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < W
        · have hc_lt : c < W := hwf.2 c List.mem_cons_self
          have ht_nd : targets.Nodup := (List.nodup_cons.mp hwf.1).2
          have ht_lt : ∀ i ∈ targets, i < W := fun i hi => hwf.2 i (List.mem_cons_of_mem _ hi)
          have hc_notmem : c ∉ targets := (List.nodup_cons.mp hwf.1).1
          let A := UnitaryOracleGateCode.wireEmb targets ht_nd ht_lt
          let A' := UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2
          have hc_not_A : ¬∃ i, A i = ⟨c, hc_lt⟩ := by
            rintro ⟨i, hi⟩
            have hval : targets[i.1] = c := congrArg Fin.val hi
            exact hc_notmem (hval ▸ List.getElem_mem i.2)
          refine hsub_of_vec A (fun y => y ⟨c, hc_lt⟩) (fun y x h => h ⟨c, hc_lt⟩ hc_not_A)
            fun ψ y => ?_
          simp only [OracleQTM.evalGate_eq,
              UnitaryOracleGateCode.toPlacedGate?_oracle_some,
            dite_eq_left_of_eq_true (eq_true hwf), overrideOracle_self, OracleOpKind.apply_one,
            controlledGate_one, PlacedGate.eval, PlacedGate.matrix, WithLp.ofLp_sub, Pi.sub_apply,
            unitaryEquiv_apply, mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul,
            place_apply]
          have hsum_split :
              ∑ z : Fin W → Bool,
                ((if ∀ j, (¬∃ i, A' i = j) → y j = z j then
                    (controlledGate (kind.apply (reflectionGate ψ)) : Matrix _ _ ℂ)
                      (y ∘ A') (z ∘ A')
                  else 0) -
                  (if ∀ j, (¬∃ i, A' i = j) → y j = z j then
                    ((1 : Gate (targets.length + 1)) : Matrix _ _ ℂ) (y ∘ A') (z ∘ A')
                  else 0)) * Φ.ofLp z =
              ∑ p : (Fin targets.length → Bool) × ({j : Fin W // ¬∃ i, A i = j} → Bool),
                (if (splitEquiv A y).2 = p.2 ∧ y ⟨c, hc_lt⟩ = true then
                  ((kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) p.1 -
                    (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) p.1) else 0) *
                  Φ.ofLp ((splitEquiv A).symm p) :=
            Fintype.sum_equiv (splitEquiv A) _ _ fun z => by
              rw [Equiv.symm_apply_apply]
              congr 1
              have hA'0 (w : Fin W → Bool) : (w ∘ A') 0 = w ⟨c, hc_lt⟩ := rfl
              have hA'tail (w : Fin W → Bool) : Fin.tail (w ∘ A') = w ∘ A := rfl
              have hagree_iff : (∀ j, (¬∃ i, A i = j) → y j = z j) ↔
                  ((∀ j, (¬∃ i, A' i = j) → y j = z j) ∧ y ⟨c, hc_lt⟩ = z ⟨c, hc_lt⟩) := by
                constructor
                · intro h
                  refine ⟨fun j hj => h j ?_, h ⟨c, hc_lt⟩ hc_not_A⟩
                  rintro ⟨i, rfl⟩
                  exact hj ⟨i.succ, rfl⟩
                · rintro ⟨h, hc⟩ j hj
                  by_cases hjc : j = ⟨c, hc_lt⟩
                  · exact hjc ▸ hc
                  · refine h j ?_
                    rintro ⟨i, rfl⟩
                    cases i using Fin.cases with
                    | zero => exact hjc rfl
                    | succ i' => exact hj ⟨i', rfl⟩
              have hrest_iff : (splitEquiv A y).2 = (splitEquiv A z).2 ↔
                  ∀ j, (¬∃ i, A i = j) → y j = z j := by
                simp [splitEquiv_apply_snd, funext_iff]
              by_cases ha' : ∀ j, (¬∃ i, A' i = j) → y j = z j
              · rw [ite_eq_left ha', ite_eq_left ha', controlledGate_apply, hA'0, hA'0,
                  hA'tail, hA'tail]
                by_cases hcyz : y ⟨c, hc_lt⟩ = z ⟨c, hc_lt⟩
                · have hrest : (splitEquiv A y).2 = (splitEquiv A z).2 :=
                    hrest_iff.mpr (hagree_iff.mpr ⟨ha', hcyz⟩)
                  rw [ite_eq_left hcyz, ← hcyz]
                  cases hyc : y ⟨c, hc_lt⟩
                  · simp [hrest, Matrix.one_apply, show (y ∘ A' = z ∘ A') ↔ (y ∘ A = z ∘ A) from by
                      constructor
                      · intro h; funext i; exact congrFun h i.succ
                      · intro h; funext i; cases i using Fin.cases with
                        | zero => exact hcyz
                        | succ j => exact congrFun h j]
                  · simp only [hrest, ↓reduceIte, true_and, splitEquiv_apply_fst]
                    congr 1
                    change (1 : Matrix (Fin (targets.length + 1) → Bool) _ ℂ) (y ∘ A') (z ∘ A') =
                      (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) (z ∘ A)
                    simp only [Matrix.one_apply]
                    refine if_congr ?_ rfl rfl
                    constructor
                    · intro h; funext i; exact congrFun h i.succ
                    · intro h; funext i; cases i using Fin.cases with
                      | zero => exact hcyz
                      | succ j => exact congrFun h j
                · have hne1 : y ∘ A' ≠ z ∘ A' := fun h => hcyz (congrFun h 0)
                  have hne2 : ¬((splitEquiv A y).2 = (splitEquiv A z).2) :=
                    fun h => hcyz (hagree_iff.mp (hrest_iff.mp h)).2
                  rw [ite_eq_right hcyz,
                    show ((1 : Gate (targets.length + 1)) : Matrix _ _ ℂ) (y ∘ A') (z ∘ A') = 0
                      from Matrix.one_apply_ne hne1,
                    sub_self, ite_eq_right (fun h : _ ∧ _ => hne2 h.1)]
              · have hne2 : ¬((splitEquiv A y).2 = (splitEquiv A z).2) :=
                  fun h => ha' (hagree_iff.mp (hrest_iff.mp h)).1
                rw [ite_eq_right ha', ite_eq_right ha', sub_self,
                  ite_eq_right (fun h : _ ∧ _ => hne2 h.1)]
          refine hsum_split.trans ?_
          rw [Fintype.sum_prod_type]
          by_cases hyc : y ⟨c, hc_lt⟩ = true
          · simp only [hyc, and_true, ↓reduceIte]
            have hcol (z : Fin targets.length → Bool) :
                ∑ r : {j : Fin W // ¬∃ i, A i = j} → Bool,
                  (if (splitEquiv A y).2 = r then
                    ((kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) z -
                      (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) z) else 0) *
                    Φ.ofLp ((splitEquiv A).symm (z, r)) =
                ((kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) z -
                  (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) z) *
                  Φ.ofLp ((splitEquiv A).symm (z, (splitEquiv A y).2)) := by
              rw [Finset.sum_eq_single (splitEquiv A y).2]
              · rw [ite_eq_left rfl]
              · intro r _ hr; rw [ite_eq_right (Ne.symm hr), zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hdiff (z : Fin targets.length → Bool) :
                (kind.apply (reflectionGate ψ) : Matrix _ _ ℂ) (y ∘ A) z -
                  (1 : Matrix (Fin targets.length → Bool) _ ℂ) (y ∘ A) z =
                (-2 : ℂ) *
                  (match kind with
                    | .fwd | .dag => bitsVecOfSphere ψ
                    | .trans | .conj => bitsVecOfSphere (conjSphere ψ)).ofLp (y ∘ A) *
                  star ((match kind with
                    | .fwd | .dag => bitsVecOfSphere ψ
                    | .trans | .conj => bitsVecOfSphere (conjSphere ψ)).ofLp z) := by
              rw [apply_reflectionGate]
              cases kind <;> simp [reflectionGate_val, reflectionMatrix] <;> ring
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hcol z, hdiff z, mul_assoc]
          · simp [hyc]
        · obtain ⟨ρ, hρ, h0⟩ := htriv
          refine ⟨ρ, hρ, fun ψ => ?_⟩
          simp only [OracleQTM.evalGate_eq,
              UnitaryOracleGateCode.toPlacedGate?_oracle_some,
            dite_eq_right_of_eq_false (eq_false hwf), sub_self, norm_zero]
          exact h0 ψ
    · obtain ⟨ρ, hρ, h0⟩ := htriv
      refine ⟨ρ, hρ, fun ψ => ?_⟩
      have hne : targets.length ≠ n := hlen
      cases ctrl <;>
        simp only [OracleQTM.evalGate_eq,
          UnitaryOracleGateCode.toPlacedGate?_oracle_none,
            UnitaryOracleGateCode.toPlacedGate?_oracle_some,
          overrideOracle_of_ne U₀ hne, sub_self, norm_zero] <;>
        exact h0 ψ

/-- Number of width-`n` oracle queries in a gate code list `gs`. -/
@[expose] def widthOracleQueryCount (n : ℕ) (gs : List UnitaryOracleGateCode) : ℕ :=
  gs.countP fun g => match g with | .oracle _ _ ts => decide (ts.length = n) | .gate _ => false

theorem widthOracleQueryCount_le_oracleQueryCount (n : ℕ) (gs : List UnitaryOracleGateCode) :
    widthOracleQueryCount n gs ≤ oracleQueryCount gs := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    cases g with
    | gate _ => simpa [widthOracleQueryCount, oracleQueryCount_eq_countP,
      UnitaryOracleGateCode.isOracle_gate, UnitaryOracleGateCode.isOracle_oracle]
    | oracle _ _ ts =>
      simp only [widthOracleQueryCount, oracleQueryCount_eq_countP, List.countP_cons,
        UnitaryOracleGateCode.isOracle_oracle] at ih ⊢
      by_cases h : ts.length = n <;> simp [h] <;> omega

theorem oracleQueryCount_le_length (gs : List UnitaryOracleGateCode) :
    oracleQueryCount gs ≤ gs.length :=
  List.countP_le_length

/-- **Hybrid Method**: For any circuit `gs` and unit initial state `Φ₀`, there is a list of
`T_n = widthOracleQueryCount n gs` density matrices `ρ_t` (independent of `ψ`) such that for every
`ψ : ComplexSphere (2^n)`,
`‖C(U_ψ) Φ₀ - C(I) Φ₀‖ ≤ 2 ∑_t √(Re ⟨ψ | ρ_t | ψ⟩)`. -/
private theorem hybrid_method_bound {W n : ℕ} (U₀ : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (hΦ₀ : ‖Φ₀‖ = 1) :
    ∃ (ρs : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
      ρs.length = widthOracleQueryCount n gs ∧
      (∀ ρ ∈ ρs, IsDensityMatrix ρ) ∧
      ∀ ψ : ComplexSphere (2 ^ n),
        ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
          (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖ ≤
          ∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ) *
            (2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re)) := by
  suffices h : ∃ (ρs : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
      ρs.length = widthOracleQueryCount n gs ∧
      (∀ ρ ∈ ρs, IsDensityMatrix ρ) ∧
      ∀ ψ : ComplexSphere (2 ^ n),
        ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
          (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖ ≤
          (ρs.map fun ρ => 2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re)).sum by
    obtain ⟨ρs, hlen, hdens, hbound⟩ := h
    refine ⟨ρs, hlen, hdens, fun ψ => (hbound ψ).trans_eq ?_⟩
    clear hbound hlen hdens
    induction ρs with
    | nil => simp
    | cons ρ rs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hmem : ρ ∈ rs.toFinset
      · rw [List.toFinset_cons, Finset.insert_eq_of_mem hmem]
        rw [← Finset.add_sum_erase _ _ hmem]
        conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
        have hcnt : ((ρ :: rs).count ρ : ℝ) = (rs.count ρ : ℝ) + 1 := by
          simp [List.count_cons_self]
        rw [hcnt, add_mul, one_mul]
        have hrest : ∑ x ∈ rs.toFinset.erase ρ,
            ((ρ :: rs).count x : ℝ) * (2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ x *ᵥ ψ.1.ofLp).re)) =
            ∑ x ∈ rs.toFinset.erase ρ,
              (rs.count x : ℝ) * (2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ x *ᵥ ψ.1.ofLp).re)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm]
        rw [hrest]; ring
      · rw [List.toFinset_cons, Finset.sum_insert hmem]
        have hcnt0 : rs.count ρ = 0 := List.count_eq_zero.mpr (by simpa using hmem)
        have hcnt1 : ((ρ :: rs).count ρ : ℝ) = 1 := by simp [List.count_cons_self, hcnt0]
        rw [hcnt1, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ ρ := fun h => hmem (h ▸ hx)
        rw [List.count_cons_of_ne hne.symm]
  induction gs generalizing Φ₀ with
  | nil =>
    exact ⟨[], rfl, (fun _ h => by cases h), fun _ => by simp [ofOracleCodes_eq_filterMap]⟩
  | cons g gs ih =>
    have hstep_eval (U : QuantumOracle) (Φ : Qubits W) :
        (ofOracleCodes W U (g :: gs)).eval Φ =
          (ofOracleCodes W U gs).eval (OracleQTM.evalGate U g Φ) := by
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, OracleQTM.evalGate_eq]
      cases g.toPlacedGate? W U <;> simp
    set Φ₁ := OracleQTM.evalGate (overrideOracle U₀ n 1) g Φ₀
    have hΦ₁ : ‖Φ₁‖ = 1 := by rw [OracleQTM.norm_evalGate, hΦ₀]
    obtain ⟨ρs, hlen, hdens, hbound⟩ := ih Φ₁ hΦ₁
    have htri (ψ : ComplexSphere (2 ^ n)) :
        ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) (g :: gs)).eval Φ₀ -
          (ofOracleCodes W (overrideOracle U₀ n 1) (g :: gs)).eval Φ₀‖ ≤
        ‖OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ₀ - Φ₁‖ +
          ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₁ -
            (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₁‖ := by
      rw [hstep_eval, hstep_eval]
      set Cψ := ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs
      set CI := ofOracleCodes W (overrideOracle U₀ n 1) gs
      calc ‖Cψ.eval (OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ₀) -
              CI.eval Φ₁‖
          = ‖(Cψ.eval (OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ₀) -
              Cψ.eval Φ₁) + (Cψ.eval Φ₁ - CI.eval Φ₁)‖ := by abel_nf
        _ ≤ ‖Cψ.eval (OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ₀) -
              Cψ.eval Φ₁‖ + ‖Cψ.eval Φ₁ - CI.eval Φ₁‖ := norm_add_le _ _
        _ = ‖OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ₀ - Φ₁‖ +
              ‖Cψ.eval Φ₁ - CI.eval Φ₁‖ := by
            rw [← map_sub, Cψ.norm_eval]
    let isW : UnitaryOracleGateCode → Bool := fun g =>
      match g with | .oracle _ _ ts => decide (ts.length = n) | .gate _ => false
    by_cases hq : isW g = true
    · obtain ⟨ρ, hρ, hstep⟩ := single_query_disturbance (n := n) U₀ g Φ₀ hΦ₀
      refine ⟨ρ :: ρs, ?_, ?_, fun ψ => ?_⟩
      · change (ρ :: ρs).length = (g :: gs).countP isW
        rw [List.countP_cons, ite_eq_left hq]
        exact congrArg (· + 1) hlen
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hρ
        · exact hdens r hr
      · simp only [List.map_cons, List.sum_cons]
        exact (htri ψ).trans (add_le_add (hstep ψ) (hbound ψ))
    · have hsame (ψ : ComplexSphere (2 ^ n)) :
          OracleQTM.evalGate (overrideOracle U₀ n (reflectionGate ψ)) g Φ₀ = Φ₁ := by
        cases g with
        | gate _ => rfl
        | oracle kind ctrl ts =>
          have hne : ts.length ≠ n := by simpa [isW] using hq
          cases ctrl <;>
            simp [Φ₁, OracleQTM.evalGate_eq,
              UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                UnitaryOracleGateCode.toPlacedGate?_oracle_some,
              overrideOracle_of_ne U₀ hne]
      refine ⟨ρs, ?_, hdens, fun ψ => ?_⟩
      · change ρs.length = (g :: gs).countP isW
        rw [List.countP_cons, ite_eq_right hq]
        exact hlen
      · simpa [hsame ψ] using (htri ψ).trans (add_le_add le_rfl (hbound ψ))

/-- Cauchy–Schwarz for `√f` on a probability space: `∫ √f ∂σ ≤ √(∫ f ∂σ)`. -/
private theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [IsProbabilityMeasure σ] {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f σ) (hsqrt_int : Integrable (fun ω => √(f ω)) σ) :
    ∫ ω, √(f ω) ∂σ ≤ √(∫ ω, f ω ∂σ) := by
  let c : ℝ := ∫ ω, √(f ω) ∂σ
  have hc0 : 0 ≤ c := integral_nonneg fun ω => Real.sqrt_nonneg _
  have hsq_nonneg : 0 ≤ ∫ ω, (√(f ω) - c) ^ 2 ∂σ :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp (ω : Ω) : (√(f ω) - c) ^ 2 = f ω - 2 * c * √(f ω) + c ^ 2 := by
    rw [sub_sq, Real.sq_sqrt (hf0 ω)]; ring
  simp_rw [hexp] at hsq_nonneg
  have hlin : ∫ ω, (f ω - 2 * c * √(f ω) + c ^ 2) ∂σ =
      (∫ ω, f ω ∂σ) - 2 * c * (∫ ω, √(f ω) ∂σ) + c ^ 2 := by
    have h1 := integral_add (μ := σ) (hf_int.sub (hsqrt_int.const_mul (2 * c)))
      (integrable_const (c ^ 2))
    simp only [Pi.sub_apply] at h1
    have h2 := integral_sub (μ := σ) hf_int (hsqrt_int.const_mul (2 * c))
    rw [h1, h2, integral_const_mul, integral_const]
    simp
  rw [hlin] at hsq_nonneg
  have hcsq : c ^ 2 ≤ ∫ ω, f ω ∂σ := by
    change 0 ≤ (∫ ω, f ω ∂σ) - 2 * c * c + c ^ 2 at hsq_nonneg
    linarith
  exact Real.le_sqrt_of_sq_le hcsq

/-- Continuity of `ψ ↦ (ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀`. -/
private theorem continuous_eval_override_reflection {W n : ℕ} (U₀ : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) :
    Continuous fun ψ : ComplexSphere (2 ^ n) =>
      (ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ := by
  have hcont_refl : Continuous fun ψ : ComplexSphere (2 ^ n) =>
      ((reflectionGate ψ).1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    refine continuous_matrix fun y x => ?_
    have h1 : Continuous fun ψ : ComplexSphere (2 ^ n) => ψ.1.ofLp (bitsEquivFin n y) :=
      (PiLp.continuous_apply 2 _ (bitsEquivFin n y)).comp continuous_subtype_val
    have h2 : Continuous fun ψ : ComplexSphere (2 ^ n) => ψ.1.ofLp (bitsEquivFin n x) :=
      (PiLp.continuous_apply 2 _ (bitsEquivFin n x)).comp continuous_subtype_val
    simp only [reflectionGate_val, reflectionMatrix, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, bitsVecOfSphere, WithLp.ofLp_toLp]
    fun_prop
  have hcont_mat (g : UnitaryOracleGateCode) :
      Continuous fun ψ : ComplexSphere (2 ^ n) =>
        ((ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) [g]).matrix.1 :
          Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
    cases g with
    | gate c =>
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
        UnitaryOracleGateCode.toPlacedGate?_gate]
      exact continuous_const
    | oracle kind ctrl ts =>
      by_cases hts : ts.length = n
      · subst hts
        have hcont_app : Continuous fun ψ : ComplexSphere (2 ^ ts.length) =>
            ((kind.apply (reflectionGate ψ)).1 : Matrix (Fin ts.length → Bool) _ ℂ) := by
          refine continuous_matrix fun y x => ?_
          have hxy : Continuous fun ψ : ComplexSphere (2 ^ ts.length) =>
              (reflectionGate ψ).1 y x :=
            (continuous_apply x).comp ((continuous_apply y).comp hcont_refl)
          have hyx : Continuous fun ψ : ComplexSphere (2 ^ ts.length) =>
              (reflectionGate ψ).1 x y :=
            (continuous_apply y).comp ((continuous_apply x).comp hcont_refl)
          cases kind with
          | fwd => simpa [OracleOpKind.apply_fwd] using hxy
          | dag =>
            simp_rw [OracleOpKind.apply_dag]
            exact continuous_star.comp hyx
          | trans => simpa [OracleOpKind.apply_trans_val] using hyx
          | conj =>
            simp_rw [OracleOpKind.apply_conj_val, Matrix.map_apply]
            exact continuous_star.comp hxy
        cases ctrl with
        | none =>
          by_cases hwf : ts.Nodup ∧ ∀ i ∈ ts, i < W
          · refine continuous_matrix fun y x => ?_
            simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                    dite_eq_left_of_eq_true (eq_true hwf),
              overrideOracle_self, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
              PlacedGate.matrix, place_apply]
            split_ifs
            · exact (continuous_apply _).comp ((continuous_apply _).comp hcont_app)
            · exact continuous_const
          · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                    dite_eq_right_of_eq_false (eq_false hwf)]
            exact continuous_const
        | some c =>
          by_cases hwf : (c :: ts).Nodup ∧ ∀ i ∈ c :: ts, i < W
          · refine continuous_matrix fun y x => ?_
            simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                  UnitaryOracleGateCode.toPlacedGate?_oracle_some,
                    dite_eq_left_of_eq_true (eq_true hwf),
              overrideOracle_self, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
              PlacedGate.matrix, place_apply, controlledGate_apply]
            split_ifs
            · exact (continuous_apply _).comp ((continuous_apply _).comp hcont_app)
            · exact continuous_const
            · exact continuous_const
            · exact continuous_const
            · exact continuous_const
          · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                  UnitaryOracleGateCode.toPlacedGate?_oracle_some,
                    dite_eq_right_of_eq_false (eq_false hwf)]
            exact continuous_const
      · cases ctrl <;>
          simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
              UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                UnitaryOracleGateCode.toPlacedGate?_oracle_some, overrideOracle_of_ne U₀ hts] <;>
          exact continuous_const
  have hcont_circ : Continuous fun ψ : ComplexSphere (2 ^ n) =>
      ((ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).matrix.1 :
        Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
    induction gs with
    | nil => exact continuous_const
    | cons g gs ih =>
      have hcons (ψ : ComplexSphere (2 ^ n)) :
          ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) (g :: gs) =
            ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) [g] ++
              ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs :=
        List.filterMap_append (l := [g])
      simp_rw [hcons, Circuit.matrix_append, Submonoid.coe_mul]
      exact ih.mul (hcont_mat g)
  have hlp : Continuous fun ψ : ComplexSphere (2 ^ n) =>
      ((ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).matrix.1 : Matrix _ _ ℂ) *ᵥ
        Φ₀.ofLp := by
    rw [continuous_pi_iff]; intro y
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun x _ => ?_
    exact ((continuous_apply x).comp ((continuous_apply y).comp hcont_circ)).mul continuous_const
  exact (PiLp.continuous_toLp 2 _).comp hlp

/-- Expectation bound (Equation 1 of Theorem 4.3): over any `p`-uniform measure `σ`,
`E_{ψ ~ σ}[‖Φ^ψ - Φ^I‖] ≤ 2 T √((1 + ln(1 / p)) / 2^n)`. -/
theorem hybrid_expectation_bound {W n : ℕ} (U₀ : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (hΦ₀ : ‖Φ₀‖ = 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {σ : Measure (ComplexSphere (2 ^ n))} (hσ : IsPUniformMeasure (2 ^ n) p σ) :
    ∫ ψ : ComplexSphere (2 ^ n),
        ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
          (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖ ∂σ ≤
      2 * (widthOracleQueryCount n gs : ℝ) * Real.sqrt ((1 + Real.log (1 / p)) / (2 ^ n : ℕ)) := by
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨S, hSm, hSp, rfl⟩ := hσ
  have : IsProbabilityMeasure (uniformPureStateMeasure (2 ^ n)) :=
    isProbabilityMeasure_uniformPureStateMeasure (by omega)
  have hSne0 : uniformPureStateMeasure (2 ^ n) S ≠ 0 := by
    intro h0
    rw [h0, nonpos_iff_eq_zero] at hSp
    exact (ENNReal.ofReal_pos.mpr hp0).ne' hSp
  have : IsProbabilityMeasure ((uniformPureStateMeasure (2 ^ n))[|S]) :=
    cond_isProbabilityMeasure hSne0
  set σ' := (uniformPureStateMeasure (2 ^ n))[|S]
  have hσ' : IsPUniformMeasure (2 ^ n) p σ' := ⟨S, hSm, hSp, rfl⟩
  obtain ⟨ρs, hlen, hdens, hbound⟩ := hybrid_method_bound (n := n) U₀ gs Φ₀ hΦ₀
  have hcont_lhs : Continuous fun ψ : ComplexSphere (2 ^ n) =>
      ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
        (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖ :=
    ((continuous_eval_override_reflection U₀ gs Φ₀).sub continuous_const).norm
  have hint_lhs : Integrable (fun ψ : ComplexSphere (2 ^ n) =>
      ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
        (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖) σ' := by
    refine Integrable.of_bound hcont_lhs.aestronglyMeasurable 2 (ae_of_all _ fun ψ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
            (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖
        ≤ ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀‖ +
            ‖(ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖ := norm_sub_le _ _
      _ = 2 := by rw [Circuit.norm_eval, Circuit.norm_eval, hΦ₀]; norm_num
  have hcont_quad (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
      Continuous fun ψ : ComplexSphere (2 ^ n) => (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re := by
    have hdot : Continuous fun ψ : ComplexSphere (2 ^ n) => star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ => ?_
      have hi : Continuous fun ψ : ComplexSphere (2 ^ n) => ψ.1.ofLp i :=
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
      refine (continuous_star.comp hi).mul (continuous_finsetSum _ fun j _ => ?_)
      have hj : Continuous fun ψ : ComplexSphere (2 ^ n) => ψ.1.ofLp j :=
        (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
      exact continuous_const.mul hj
    exact Complex.continuous_re.comp hdot
  have hint_term (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensityMatrix ρ) :
      Integrable (fun ψ : ComplexSphere (2 ^ n) =>
        Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re)) σ' := by
    have hcont : Continuous fun ψ : ComplexSphere (2 ^ n) =>
        Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) :=
      Real.continuous_sqrt.comp (hcont_quad ρ)
    have hcomp : IsCompact (Set.univ : Set (ComplexSphere (2 ^ n))) := isCompact_univ
    exact hcont.continuousOn.integrableOn_compact hcomp |> fun h => by
      simpa using h
  have hint_quad (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
      Integrable (fun ψ : ComplexSphere (2 ^ n) => (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) σ' := by
    have hcomp : IsCompact (Set.univ : Set (ComplexSphere (2 ^ n))) := isCompact_univ
    simpa using (hcont_quad ρ).continuousOn.integrableOn_compact hcomp
  have hterm_bound (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensityMatrix ρ) :
      ∫ ψ : ComplexSphere (2 ^ n), Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) ∂σ' ≤
        Real.sqrt ((1 + Real.log (1 / p)) / (2 ^ n : ℕ)) := by
    have hcs := integral_sqrt_le_sqrt_integral
      (fun ψ => RCLike.re_to_complex (x := _) ▸ hρ.1.re_dotProduct_nonneg ψ.1.ofLp)
      (hint_quad ρ) (hint_term ρ hρ)
    exact hcs.trans (Real.sqrt_le_sqrt (geometric_lemma hN1 hp0 hp1 hσ' hρ))
  have hint_rhs : Integrable (fun ψ : ComplexSphere (2 ^ n) =>
      ∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ) *
        (2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re))) σ' := by
    refine integrable_finsetSum _ fun ρ hρ => ?_
    exact ((hint_term ρ (hdens ρ (List.mem_toFinset.mp hρ))).const_mul 2).const_mul _
  calc ∫ ψ : ComplexSphere (2 ^ n),
          ‖(ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs).eval Φ₀ -
            (ofOracleCodes W (overrideOracle U₀ n 1) gs).eval Φ₀‖ ∂σ'
      ≤ ∫ ψ : ComplexSphere (2 ^ n),
          ∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ) *
            (2 * Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re)) ∂σ' :=
        integral_mono hint_lhs hint_rhs hbound
    _ = ∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ) *
          (2 * ∫ ψ : ComplexSphere (2 ^ n),
            Real.sqrt ((star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re) ∂σ') := by
        rw [MeasureTheory.integral_finsetSum _ fun ρ hρ =>
          ((hint_term ρ (hdens ρ (List.mem_toFinset.mp hρ))).const_mul 2).const_mul _]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [integral_const_mul, integral_const_mul]
    _ ≤ ∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ) *
          (2 * Real.sqrt ((1 + Real.log (1 / p)) / (2 ^ n : ℕ))) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hterm_bound ρ (hdens ρ (List.mem_toFinset.mp hρ)))
            (by norm_num))
          (Nat.cast_nonneg _)
    _ = (∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ)) *
          (2 * Real.sqrt ((1 + Real.log (1 / p)) / (2 ^ n : ℕ))) := (Finset.sum_mul ..).symm
    _ = 2 * (widthOracleQueryCount n gs : ℝ) *
          Real.sqrt ((1 + Real.log (1 / p)) / (2 ^ n : ℕ)) := by
        have hsum_cnt : ∑ ρ ∈ ρs.toFinset, ρs.count ρ = ρs.length := by
          clear hbound hdens hlen hint_rhs
          induction ρs with
          | nil => simp
          | cons ρ rs ih =>
            by_cases hmem : ρ ∈ rs.toFinset
            · rw [List.toFinset_cons, Finset.insert_eq_of_mem hmem, ← Finset.add_sum_erase _ _ hmem,
                List.count_cons_self]
              have hrest : ∑ x ∈ rs.toFinset.erase ρ, (ρ :: rs).count x =
                  ∑ x ∈ rs.toFinset.erase ρ, rs.count x :=
                Finset.sum_congr rfl fun x hx =>
                  List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm
              have herase := Finset.add_sum_erase rs.toFinset (fun x => rs.count x) hmem
              rw [hrest, List.length_cons]
              omega
            · rw [List.toFinset_cons, Finset.sum_insert hmem, List.count_cons_self,
                List.count_eq_zero.mpr (by simpa using hmem)]
              have hrest : ∑ x ∈ rs.toFinset, (ρ :: rs).count x =
                  ∑ x ∈ rs.toFinset, rs.count x :=
                Finset.sum_congr rfl fun x hx =>
                  List.count_cons_of_ne (fun h : ρ = x => hmem (h ▸ hx))
              rw [hrest, ih, List.length_cons]; omega
        have hsum_cast : (∑ ρ ∈ ρs.toFinset, (ρs.count ρ : ℝ)) = widthOracleQueryCount n gs := by
          exact_mod_cast (hsum_cnt.trans hlen)
        rw [hsum_cast]; ring

/-! ### Theorem 4.3: Good-Witness Lower Bound (Modification of [AK07] Theorem 3.3) -/

/-- Lexicographically first good witness partition `S(w)` for a query algorithm `A` taking an
`m`-bit witness `w : Fin m → Bool`. -/
@[expose] noncomputable def goodWitnessSet {n m : ℕ}
    (gap : ComplexSphere (2 ^ n) → (Fin m → Bool) → ℝ)
    (w : Fin m → Bool) : Set (ComplexSphere (2 ^ n)) :=
  let idx := Fintype.equivFin (Fin m → Bool)
  {ψ | (∀ w', gap ψ w' ≤ gap ψ w) ∧ (∀ w', idx w' < idx w → gap ψ w' < gap ψ w)}

private theorem goodWitnessSet_measurable {n m : ℕ}
    {gap : ComplexSphere (2 ^ n) → (Fin m → Bool) → ℝ}
    (hcont : ∀ w, Continuous fun ψ => gap ψ w) (w : Fin m → Bool) :
    MeasurableSet (goodWitnessSet gap w) := by
  let idx := Fintype.equivFin (Fin m → Bool)
  have h1 : MeasurableSet {ψ : ComplexSphere (2 ^ n) | ∀ w', gap ψ w' ≤ gap ψ w} := by
    have heq : {ψ : ComplexSphere (2 ^ n) | ∀ w', gap ψ w' ≤ gap ψ w} =
        ⋂ w', {ψ | gap ψ w' ≤ gap ψ w} := by ext ψ; simp
    rw [heq]
    exact MeasurableSet.iInter fun w' => (isClosed_le (hcont w') (hcont w)).measurableSet
  have h2 : MeasurableSet
      {ψ : ComplexSphere (2 ^ n) | ∀ w', idx w' < idx w → gap ψ w' < gap ψ w} := by
    have heq : {ψ : ComplexSphere (2 ^ n) | ∀ w', idx w' < idx w → gap ψ w' < gap ψ w} =
        ⋂ w', ⋂ (_ : idx w' < idx w), {ψ | gap ψ w' < gap ψ w} := by ext ψ; simp
    rw [heq]
    exact MeasurableSet.iInter fun w' => MeasurableSet.iInter fun _ =>
      (isOpen_lt (hcont w') (hcont w)).measurableSet
  exact h1.inter h2

private theorem goodWitnessSet_iUnion {n m : ℕ}
    (gap : ComplexSphere (2 ^ n) → (Fin m → Bool) → ℝ) :
    ⋃ w : Fin m → Bool, goodWitnessSet gap w = Set.univ := by
  let idx := Fintype.equivFin (Fin m → Bool)
  ext ψ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨w0, _, hw0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → Bool))
    (fun w => gap ψ w) Finset.univ_nonempty
  let M : Finset (Fin m → Bool) := Finset.univ.filter fun w => gap ψ w = gap ψ w0
  have hM : M.Nonempty := ⟨w0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨w, hwM, hwmin⟩ := Finset.exists_min_image M idx hM
  have hweq : gap ψ w = gap ψ w0 := (Finset.mem_filter.mp hwM).2
  refine ⟨w, fun w' => hweq.symm ▸ hw0 w' (Finset.mem_univ _), fun w' hlt => ?_⟩
  have hle : gap ψ w' ≤ gap ψ w := hweq.symm ▸ hw0 w' (Finset.mem_univ _)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hw'M : w' ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hweq⟩
  exact not_le_of_gt hlt (hwmin w' hw'M)

private theorem exists_goodWitness_large_measure {n m : ℕ}
    {gap : ComplexSphere (2 ^ n) → (Fin m → Bool) → ℝ}
    (_hcont : ∀ w, Continuous fun ψ => gap ψ w) :
    ∃ wStar : Fin m → Bool,
      ENNReal.ofReal ((1 : ℝ) / (2 ^ m : ℕ)) ≤
        uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap wStar) := by
  have : IsProbabilityMeasure (uniformPureStateMeasure (2 ^ n)) :=
    isProbabilityMeasure_uniformPureStateMeasure (Nat.pos_of_ne_zero (by positivity))
  by_contra hlt
  push Not at hlt
  have hlt_real : ∀ w : Fin m → Bool,
      (uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap w)).toReal <
        (1 : ℝ) / (2 ^ m : ℕ) := by
    intro w
    have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hlt w)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hle_sum : (1 : ℝ) ≤
      ∑ w : Fin m → Bool, (uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap w)).toReal := by
    have h1 : (1 : ℝ≥0∞) ≤
        ∑ w : Fin m → Bool, uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap w) := by
      calc (1 : ℝ≥0∞)
          = uniformPureStateMeasure (2 ^ n) Set.univ := measure_univ.symm
        _ = uniformPureStateMeasure (2 ^ n) (⋃ w : Fin m → Bool, goodWitnessSet gap w) := by
            rw [goodWitnessSet_iUnion]
        _ ≤ ∑ w : Fin m → Bool, uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap w) :=
            measure_iUnion_fintype_le _ _
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at h2
  have hlt_sum :
      ∑ w : Fin m → Bool, (uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap w)).toReal < 1 := by
    calc ∑ w : Fin m → Bool, (uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap w)).toReal
        < ∑ _w : Fin m → Bool, ((1 : ℝ) / (2 ^ m : ℕ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => hlt_real w
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, mul_one_div_cancel (by positivity)]
  linarith

/-- **Theorem 4.3 (Modification of Theorem 3.3 of [AK07])**: Given any quantum oracle circuit `gs`
on `W` qubits taking an `m`-bit classical witness `w` (embedded on wires `n .. n + m - 1` after
input `x` of length `n`), with `T = widthOracleQueryCount n gs` queries to width `n`, there exists
a witness `w*` with `μ(S(w*)) ≥ 2^{-m}` such that:
1. `E_{ψ ~ μ[|S(w*)]}[‖Φ^ψ(w*) - Φ^I(w*)‖] ≤ 2 T √((m + 1) / 2^n)`, and
2. With probability at least `2 / 3` over `ψ ~ μ[|S(w*)]`, for **every** witness `w : Fin m → Bool`,
   `|Pr[A^{U_ψ}(x, w) = 1] - Pr[A^{U_I}(x, w) = 1]| ≤ 12 T √((m + 1) / 2^n)`. -/
theorem ak07_good_witness_lower_bound {W n m : ℕ} (U₀ : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (x : List Bool) :
    let gap : ComplexSphere (2 ^ n) → (Fin m → Bool) → ℝ := fun ψ w =>
      |oracleAcceptProb W (overrideOracle U₀ n (reflectionGate ψ)) gs (x ++ List.ofFn w) -
        oracleAcceptProb W (overrideOracle U₀ n 1) gs (x ++ List.ofFn w)|
    ∃ wStar : Fin m → Bool,
      ENNReal.ofReal ((1 : ℝ) / (2 ^ m : ℕ)) ≤
        uniformPureStateMeasure (2 ^ n) (goodWitnessSet gap wStar) ∧
      let σ := (uniformPureStateMeasure (2 ^ n))[|goodWitnessSet gap wStar]
      let T : ℝ := widthOracleQueryCount n gs
      (∫ ψ : ComplexSphere (2 ^ n),
          ‖Circuit.run (ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs)
              (inputState W (x ++ List.ofFn wStar)) -
            Circuit.run (ofOracleCodes W (overrideOracle U₀ n 1) gs)
              (inputState W (x ++ List.ofFn wStar))‖ ∂σ ≤
        2 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))) ∧
      ((2 : ℝ) / 3 ≤ σ.real {ψ : ComplexSphere (2 ^ n) |
        ∀ w : Fin m → Bool, gap ψ w ≤ 12 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))}) := by
  intro gap
  have hcont_eval (w : Fin m → Bool) : Continuous fun ψ : ComplexSphere (2 ^ n) =>
      Circuit.run (ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs)
        (inputState W (x ++ List.ofFn w)) :=
    continuous_eval_override_reflection U₀ gs (ket (inputState W (x ++ List.ofFn w)))
  have hcont_gap (w : Fin m → Bool) : Continuous fun ψ : ComplexSphere (2 ^ n) => gap ψ w := by
    have hprob : Continuous fun ψ : ComplexSphere (2 ^ n) =>
        oracleAcceptProb W (overrideOracle U₀ n (reflectionGate ψ)) gs (x ++ List.ofFn w) := by
      simp only [oracleAcceptProb_eq]
      unfold measureProb
      refine continuous_finsetSum _ fun y _ => ?_
      exact (((PiLp.continuous_apply 2 _ y).comp (hcont_eval w)).norm).pow 2
    exact (hprob.sub continuous_const).abs
  obtain ⟨wStar, hwStar⟩ := exists_goodWitness_large_measure hcont_gap
  let S := goodWitnessSet gap wStar
  have hSm : MeasurableSet S := goodWitnessSet_measurable hcont_gap wStar
  let p : ℝ := (1 : ℝ) / (2 ^ m : ℕ)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
  have : IsProbabilityMeasure (uniformPureStateMeasure (2 ^ n)) :=
    isProbabilityMeasure_uniformPureStateMeasure (Nat.pos_of_ne_zero (by positivity))
  have hSne0 : uniformPureStateMeasure (2 ^ n) S ≠ 0 := by
    intro h0
    rw [h0, nonpos_iff_eq_zero] at hwStar
    exact (ENNReal.ofReal_pos.mpr hp0).ne' hwStar
  let σ := (uniformPureStateMeasure (2 ^ n))[|S]
  have : IsProbabilityMeasure σ := cond_isProbabilityMeasure hSne0
  have hσ : IsPUniformMeasure (2 ^ n) p σ := ⟨S, hSm, hwStar, rfl⟩
  let T : ℝ := widthOracleQueryCount n gs
  -- Bound `1 + log(1 / p) = 1 + m log 2 ≤ m + 1`.
  have hlog_le : 1 + Real.log (1 / p) ≤ (m : ℝ) + 1 := by
    have h1p : 1 / p = (2 : ℝ) ^ m := by simp [p]
    rw [h1p, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hexp_raw := hybrid_expectation_bound (n := n) U₀ gs
    (ket (inputState W (x ++ List.ofFn wStar))) (norm_ket _) hp0 hp1 hσ
  have hexp : ∫ ψ : ComplexSphere (2 ^ n),
      ‖Circuit.run (ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs)
          (inputState W (x ++ List.ofFn wStar)) -
        Circuit.run (ofOracleCodes W (overrideOracle U₀ n 1) gs)
          (inputState W (x ++ List.ofFn wStar))‖ ∂σ ≤
      2 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ)) := by
    refine hexp_raw.trans ?_
    gcongr
  refine ⟨wStar, hwStar, hexp, ?_⟩
  -- Markov's inequality at `6 * T * √((m + 1) / 2^n)`.
  let D : ComplexSphere (2 ^ n) → ℝ := fun ψ =>
    ‖Circuit.run (ofOracleCodes W (overrideOracle U₀ n (reflectionGate ψ)) gs)
        (inputState W (x ++ List.ofFn wStar)) -
      Circuit.run (ofOracleCodes W (overrideOracle U₀ n 1) gs)
        (inputState W (x ++ List.ofFn wStar))‖
  let B : ℝ := 6 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))
  have hGood_eq : {ψ : ComplexSphere (2 ^ n) |
      ∀ w : Fin m → Bool, gap ψ w ≤ 12 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))} ⊇
      S ∩ {ψ | D ψ ≤ B} := by
    intro ψ ⟨hψS, hψD⟩ w
    have hmax : gap ψ w ≤ gap ψ wStar := hψS.1 w
    have hprob : gap ψ wStar ≤ 2 * D ψ :=
      abs_measureProb_sub_le (Circuit.norm_run _ _) (Circuit.norm_run _ _) (accepting W)
    have hDle : D ψ ≤ B := hψD
    dsimp only [B] at hDle
    linarith
  have hS_full : σ S = 1 := by
    rw [ProbabilityTheory.cond_apply hSm, Set.inter_self,
      ENNReal.inv_mul_cancel hSne0 (measure_ne_top _ _)]
  by_cases hT0 : T = 0
  · have hD0 : ∀ ψ, D ψ = 0 := fun ψ => by
      have hcnt0 : widthOracleQueryCount n gs = 0 := by
        dsimp only [T] at hT0
        exact_mod_cast hT0
      obtain ⟨ρs, hlen, _, hbd⟩ := hybrid_method_bound (n := n) U₀ gs
        (ket (inputState W (x ++ List.ofFn wStar))) (norm_ket _)
      have hnil : ρs = [] := List.eq_nil_of_length_eq_zero (hlen.trans hcnt0)
      have hle0 := hbd ψ
      rw [hnil] at hle0
      simp only [List.toFinset_nil, Finset.sum_empty] at hle0
      exact le_antisymm hle0 (norm_nonneg _)
    have hsub : S ⊆ {ψ : ComplexSphere (2 ^ n) |
        ∀ w : Fin m → Bool, gap ψ w ≤ 12 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))} := by
      intro ψ hψ
      exact hGood_eq ⟨hψ, by change D ψ ≤ B; rw [hD0 ψ]; simp [B, hT0]⟩
    have h1 : σ {ψ : ComplexSphere (2 ^ n) |
        ∀ w : Fin m → Bool, gap ψ w ≤ 12 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))} = 1 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        (hS_full ▸ measure_mono hsub)
    rw [measureReal_def, h1, ENNReal.toReal_one]
    norm_num
  · have hTpos : 0 < T := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hT0)
    have hBpos : 0 < B := by positivity
    have hDcont : Continuous D := ((hcont_eval wStar).sub continuous_const).norm
    have hDint : Integrable D σ := by
      refine Integrable.of_bound hDcont.aestronglyMeasurable 2 (ae_of_all _ fun ψ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      calc D ψ ≤ ‖Circuit.run _ _‖ + ‖Circuit.run _ _‖ := norm_sub_le _ _
        _ = 2 := by rw [Circuit.norm_run, Circuit.norm_run]; norm_num
    -- Markov: `B * σ.real {ψ | B < D ψ} ≤ ∫ D ∂σ ≤ B / 3`.
    have hmarkov : B * σ.real {ψ | B < D ψ} ≤ ∫ ψ, D ψ ∂σ := by
      have hle := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hDint B
      have hsub : {ψ | B < D ψ} ⊆ {ψ | B ≤ D ψ} := fun _ (h : B < D _) => le_of_lt h
      exact (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) hBpos.le).trans hle
    have hbad : σ.real {ψ | B < D ψ} ≤ 1 / 3 := by
      have h1 : B * σ.real {ψ | B < D ψ} ≤ B / 3 := by
        have hB3 : 2 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ)) = B / 3 := by
          dsimp only [B]; ring
        exact hmarkov.trans (hexp.trans_eq hB3)
      nlinarith
    have hcompl : σ.real {ψ | D ψ ≤ B} = 1 - σ.real {ψ | B < D ψ} := by
      have hset : {ψ | D ψ ≤ B} = {ψ | B < D ψ}ᶜ := by ext ψ; simp
      rw [hset, probReal_compl_eq_one_sub (isOpen_lt continuous_const hDcont).measurableSet]
    have hgood_ge : σ.real {ψ | D ψ ≤ B} ≤ σ.real (S ∩ {ψ | D ψ ≤ B}) := by
      have hEq : σ (S ∩ {ψ | D ψ ≤ B}) = σ {ψ | D ψ ≤ B} := by
        rw [ProbabilityTheory.cond_apply hSm, ProbabilityTheory.cond_apply hSm,
          ← Set.inter_assoc, Set.inter_self]
      rw [measureReal_def, measureReal_def, hEq]
    have hmono : σ.real (S ∩ {ψ | D ψ ≤ B}) ≤ σ.real {ψ : ComplexSphere (2 ^ n) |
        ∀ w : Fin m → Bool, gap ψ w ≤ 12 * T * Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ))} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hGood_eq)
    linarith


end Papers.arxiv_2504_19470
