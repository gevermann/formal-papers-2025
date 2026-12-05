module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Defs
public import Papers.arxiv_2504_15276.MatchingState
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Partially Entangled Matching States for Quantum MaxCut

This module proves **Lemma 1 (`lem:qmc_energy_by_edge`)**, King (2023) Lemma 10 for product-state
QMC energies, the exact energy formula for `MATCH` (§2.3),
**Lemma 5 (`lem:qmc_energy_by_edge_all`)** for `PMATCH` (Algorithm 2, `alg:matching_algo_qmc`), and
the total energy decomposition Eq. (451) (`eq:algp_pre_matching_sub`) of `arXiv:2504.15276`.

## Main definitions

* `partialEntangledKet`, `partialEntangledState`: constructive 2-qubit pure state realizing Lemma 1
  for arbitrary unit Bloch vectors `b₁, b₂ ∈ S²` and entanglement angle `θ`.
* `matchState`: the `MATCH` algorithm state (§2.3) placing singlets on `M` and `I / 2` elsewhere.
* `pmatchState`: the `PMATCH(θ)` algorithm state (Algorithm 2) placing partially entangled 2-qubit
  states on `M` and 1-qubit states `blochDensity (b v)` elsewhere.
* `unmatchedEdgesS0`, `unmatchedEdgesS1`, `unmatchedEdgesS2`: edge partition `S̃₀, S̃₁, S̃₂`.
* `pmatchRescaledWeight`: rescaled matching weights `w̃_{ij}` (`eq:qmc_algo_rescaled_weights`).

## Main results

* `re_trace_hQMC_kronecker`: **King (2023) Lemma 10** (`Re Tr(h^{QMC} (σ₁ ⊗ σ₂)) = (1 - b₁·b₂)/2`).
* `lem_qmc_energy_by_edge`: **Lemma 1 (`lem:qmc_energy_by_edge`)**.
* `matchState_energy`, `exists_matchState_optimal`: exact energy `(3 M_G + W_G) / 2` of `MATCH`.
* `lem_qmc_energy_by_edge_all`: **Lemma 5 (`lem:qmc_energy_by_edge_all`)**.
* `pmatch_energy_eq`: exact total energy decomposition Eq. (`eq:algp_pre_matching_sub`).
-/

public section

open Matrix Finset Complex
open scoped Kronecker

namespace Papers.arxiv_2504_15276

/-! ### Section 1: Pauli Trace Identities and King (2023) Lemma 10 -/

section PauliTraces

private theorem trace_hQMC_mul_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (hQMC * (A ⊗ₖ B)).trace =
      (2 : ℂ)⁻¹ * (A.trace * B.trace -
        (pauliX * A).trace * (pauliX * B).trace -
        (pauliY * A).trace * (pauliY * B).trace -
        (pauliZ * A).trace * (pauliZ * B).trace) := by
  rw [hQMC_eq_pauli_kronecker, smul_mul_assoc, sub_mul, sub_mul, sub_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul, one_mul, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.trace_kronecker, smul_eq_mul]

private theorem trace_pauliX_mul_pauli (a : Fin 3 → ℝ) :
    (pauliX * TauCeti.pauli a).trace = (2 * a 0 : ℂ) := by
  rw [pauliX_eq_tauCeti, TauCeti.trace_pauli_mul_pauli]
  simp [dotProduct, Fin.sum_univ_three]

private theorem trace_pauliY_mul_pauli (a : Fin 3 → ℝ) :
    (pauliY * TauCeti.pauli a).trace = (2 * a 1 : ℂ) := by
  rw [pauliY_eq_tauCeti, TauCeti.trace_pauli_mul_pauli]
  simp [dotProduct, Fin.sum_univ_three]

private theorem trace_pauliZ_mul_pauli (a : Fin 3 → ℝ) :
    (pauliZ * TauCeti.pauli a).trace = (2 * a 2 : ℂ) := by
  rw [pauliZ_eq_tauCeti, TauCeti.trace_pauli_mul_pauli]
  simp [dotProduct, Fin.sum_univ_three]

private theorem trace_hQMC_one_kronecker_one :
    (hQMC * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = 2 := by
  rw [trace_hQMC_mul_kronecker]
  simp only [mul_one, pauliX_eq_tauCeti, pauliY_eq_tauCeti, pauliZ_eq_tauCeti,
    TauCeti.trace_pauli, Matrix.trace_one, Fintype.card_fin]
  norm_num

private theorem trace_hQMC_pauli_kronecker_one (a : Fin 3 → ℝ) :
    (hQMC * (TauCeti.pauli a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = 0 := by
  rw [trace_hQMC_mul_kronecker]
  simp only [mul_one, pauliX_eq_tauCeti, pauliY_eq_tauCeti, pauliZ_eq_tauCeti,
    TauCeti.trace_pauli, mul_zero, zero_mul, sub_zero]

private theorem trace_hQMC_one_kronecker_pauli (b : Fin 3 → ℝ) :
    (hQMC * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli b)).trace = 0 := by
  rw [trace_hQMC_mul_kronecker]
  simp only [mul_one, pauliX_eq_tauCeti, pauliY_eq_tauCeti, pauliZ_eq_tauCeti,
    TauCeti.trace_pauli, mul_zero, zero_mul, sub_zero]

private theorem trace_hQMC_pauli_kronecker_pauli (a b : Fin 3 → ℝ) :
    (hQMC * (TauCeti.pauli a ⊗ₖ TauCeti.pauli b)).trace = ((-2 * (a ⬝ᵥ b) : ℝ) : ℂ) := by
  rw [trace_hQMC_mul_kronecker, TauCeti.trace_pauli, TauCeti.trace_pauli,
    trace_pauliX_mul_pauli, trace_pauliX_mul_pauli, trace_pauliY_mul_pauli,
    trace_pauliY_mul_pauli, trace_pauliZ_mul_pauli, trace_pauliZ_mul_pauli]
  simp only [dotProduct, Fin.sum_univ_three]
  push_cast
  ring

/-- **King (2023) Lemma 10** (complex trace form): for any two 1-qubit density matrices `σ₁, σ₂`,
`Tr(h^{QMC} (σ₁ ⊗ σ₂)) = (1 - B(σ₁) · B(σ₂)) / 2`. -/
theorem trace_hQMC_kronecker {σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Cslib.Quantum.IsDensityMatrix σ₁) (h₂ : Cslib.Quantum.IsDensityMatrix σ₂) :
    (hQMC * (σ₁ ⊗ₖ σ₂)).trace = (((1 - blochVector σ₁ ⬝ᵥ blochVector σ₂) / 2 : ℝ) : ℂ) := by
  set b₁ := blochVector σ₁
  set b₂ := blochVector σ₂
  have hσ₁ : σ₁ = blochDensity b₁ := eq_bloch_of_isDensityMatrix h₁
  have hσ₂ : σ₂ = blochDensity b₂ := eq_bloch_of_isDensityMatrix h₂
  rw [hσ₁, hσ₂, blochDensity_eq_pauli, blochDensity_eq_pauli]
  have hkron : ((2 : ℂ)⁻¹ • (1 + TauCeti.pauli b₁)) ⊗ₖ ((2 : ℂ)⁻¹ • (1 + TauCeti.pauli b₂)) =
      (4 : ℂ)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli b₂ +
        TauCeti.pauli b₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        TauCeti.pauli b₁ ⊗ₖ TauCeti.pauli b₂) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hkron, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  simp only [mul_add, Matrix.trace_add, trace_hQMC_one_kronecker_one,
    trace_hQMC_one_kronecker_pauli, trace_hQMC_pauli_kronecker_one,
    trace_hQMC_pauli_kronecker_pauli]
  push_cast
  ring

/-- **King (2023) Lemma 10** (`main.tex` line 408):
`Re Tr(h^{QMC} (σ₁ ⊗ σ₂)) = (1 - B(σ₁) · B(σ₂)) / 2`. -/
theorem re_trace_hQMC_kronecker {σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Cslib.Quantum.IsDensityMatrix σ₁) (h₂ : Cslib.Quantum.IsDensityMatrix σ₂) :
    ((hQMC * (σ₁ ⊗ₖ σ₂)).trace).re = (1 - blochVector σ₁ ⬝ᵥ blochVector σ₂) / 2 := by
  rw [trace_hQMC_kronecker h₁ h₂, Complex.ofReal_re]

end PauliTraces

/-! ### Section 2: Constructive Proof of Lemma 1 (`lem:qmc_energy_by_edge`) -/

section Lemma1

/-- Antipodal (spin-flipped) 1-qubit ket `(-a₁*, a₀*)`, orthogonal to `ψ = (a₀, a₁)` with opposite
Bloch vector. -/
private noncomputable def antiKet (ψ : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-(star (ψ.ofLp 1)), star (ψ.ofLp 0)]

private theorem antiKet_norm_sq (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1) :
    ∑ a : Fin 2, (antiKet ψ).ofLp a * star ((antiKet ψ).ofLp a) = 1 := by
  have h1 : ∑ a : Fin 2, ψ.ofLp a * star (ψ.ofLp a) = 1 := by
    have hsq : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hψ]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    push_cast at hsq
    rw [← hsq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, mul_comm, Complex.conj_mul']
  simp only [Fin.sum_univ_two, antiKet, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_neg, star_star, neg_mul, mul_neg, neg_neg] at h1 ⊢
  linear_combination h1

private theorem ket_norm_sq_complex (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1) :
    ∑ a : Fin 2, ψ.ofLp a * star (ψ.ofLp a) = 1 := by
  have hsq : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hψ]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  push_cast at hsq
  rw [← hsq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, mul_comm, Complex.conj_mul']

private theorem ket_orth_antiKet (ψ : EuclideanSpace ℂ (Fin 2)) :
    ∑ a : Fin 2, ψ.ofLp a * star ((antiKet ψ).ofLp a) = 0 := by
  simp only [Fin.sum_univ_two, antiKet, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_neg, star_star]
  ring

private theorem antiKet_orth_ket (ψ : EuclideanSpace ℂ (Fin 2)) :
    ∑ a : Fin 2, (antiKet ψ).ofLp a * star (ψ.ofLp a) = 0 := by
  simp only [Fin.sum_univ_two, antiKet, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem pureState_antiKet_add (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.pureState (antiKet ψ) + Cslib.Quantum.pureState ψ = 1 := by
  have h1 := ket_norm_sq_complex ψ hψ
  simp only [Fin.sum_univ_two] at h1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Cslib.Quantum.pureState_apply, antiKet,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
  · linear_combination h1
  · ring
  · ring
  · linear_combination h1

private theorem pureState_antiKet_eq_blochDensity_neg {ψ : EuclideanSpace ℂ (Fin 2)}
    {b : Fin 3 → ℝ} (hψ : ‖ψ‖ = 1) (hb : Cslib.Quantum.pureState ψ = blochDensity b) :
    Cslib.Quantum.pureState (antiKet ψ) = blochDensity (-b) := by
  have hsum := pureState_antiKet_add ψ hψ
  have hpauli : TauCeti.pauli (-b) = -TauCeti.pauli b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, sub_eq_add_neg, add_comm]
  have hbloch : blochDensity (-b) + blochDensity b = 1 := by
    rw [blochDensity_eq_pauli, blochDensity_eq_pauli, hpauli]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  rw [hb] at hsum
  ext i j
  have h1 := congrFun₂ hsum i j
  have h2 := congrFun₂ hbloch i j
  simp only [Matrix.add_apply] at h1 h2
  linear_combination h1 - h2

/-- Singlet overlap `⟨ψ₋ | φ₁ ⊗ φ₂⟩ = (φ₁(0) φ₂(1) - φ₁(1) φ₂(0)) / √2`. -/
private noncomputable def singletOverlap (φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ * (φ₁.ofLp 0 * φ₂.ofLp 1 - φ₁.ofLp 1 * φ₂.ofLp 0)

/-- Constructive 2-qubit pure state from two 1-qubit unit kets `φ₁, φ₂` and angle `θ`:
`|ψ₁₂⟩ = cos(θ/2) |φ₁⟩⊗|φ₂⟩ + ω sin(θ/2) |φ₁⊥⟩⊗|φ₂⊥⟩`, where `ω = z / z*` aligns the singlet
overlap phases. -/
private noncomputable def partialEntangledKetOfKets
    (φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)) (θ : ℝ) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  let z := singletOverlap φ₁ φ₂
  let ω : ℂ := if z = 0 then 1 else z / star z
  WithLp.toLp 2 fun p =>
    (Real.cos (θ / 2) : ℂ) * (φ₁.ofLp p.1 * φ₂.ofLp p.2) +
    ω * (Real.sin (θ / 2) : ℂ) * ((antiKet φ₁).ofLp p.1 * (antiKet φ₂).ofLp p.2)

private theorem phase_mul_star (z : ℂ) :
    (if z = 0 then (1 : ℂ) else z / star z) *
      star (if z = 0 then (1 : ℂ) else z / star z) = 1 := by
  split_ifs with hz
  · simp
  · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    rw [star_div₀, star_star]
    field_simp [hz, hsz]

private theorem phase_align (z : ℂ) :
    (if z = 0 then (1 : ℂ) else z / star z) * star z = z := by
  split_ifs with hz
  · simp [hz]
  · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    exact div_mul_cancel₀ z hsz

private theorem norm_partialEntangledKetOfKets {φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)}
    (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) (θ : ℝ) :
    ‖partialEntangledKetOfKets φ₁ φ₂ θ‖ = 1 := by
  set z := singletOverlap φ₁ φ₂
  set ω : ℂ := if z = 0 then 1 else z / star z
  have hω : ω * star ω = 1 := phase_mul_star z
  have hsq : ((‖partialEntangledKetOfKets φ₁ φ₂ θ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    have hsum : ∑ p : Fin 2 × Fin 2, ((‖(partialEntangledKetOfKets φ₁ φ₂ θ).ofLp p‖ : ℂ) ^ 2) =
        ∑ a : Fin 2, ∑ b : Fin 2,
          (partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, b) *
            star ((partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, b)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, mul_comm, Complex.conj_mul']
    rw [hsum]
    have hexp : ∀ a b : Fin 2,
        (partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, b) *
          star ((partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, b)) =
        ((Real.cos (θ / 2) : ℂ) ^ 2) * (φ₁.ofLp a * star (φ₁.ofLp a)) *
          (φ₂.ofLp b * star (φ₂.ofLp b)) +
        ((Real.cos (θ / 2) : ℂ) * star ω * (Real.sin (θ / 2) : ℂ)) *
          (φ₁.ofLp a * star ((antiKet φ₁).ofLp a)) * (φ₂.ofLp b * star ((antiKet φ₂).ofLp b)) +
        (ω * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) *
          ((antiKet φ₁).ofLp a * star (φ₁.ofLp a)) * ((antiKet φ₂).ofLp b * star (φ₂.ofLp b)) +
        (ω * star ω * (Real.sin (θ / 2) : ℂ) ^ 2) *
          ((antiKet φ₁).ofLp a * star ((antiKet φ₁).ofLp a)) *
          ((antiKet φ₂).ofLp b * star ((antiKet φ₂).ofLp b)) := fun a b => by
      simp only [partialEntangledKetOfKets, WithLp.ofLp_toLp, z, ω, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ket_norm_sq_complex φ₂ h₂,
      ket_orth_antiKet φ₂, antiKet_orth_ket φ₂, antiKet_norm_sq φ₂ h₂, mul_one, mul_zero,
      add_zero]
    simp only [ket_norm_sq_complex φ₁ h₁, antiKet_norm_sq φ₁ h₁, mul_one, hω, one_mul]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hsqR : ‖partialEntangledKetOfKets φ₁ φ₂ θ‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (partialEntangledKetOfKets φ₁ φ₂ θ)]

private theorem partialTraceRight_partialEntangledKetOfKets {φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)}
    {b₁ : Fin 3 → ℝ} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1)
    (hb₁ : Cslib.Quantum.pureState φ₁ = blochDensity b₁) (θ : ℝ) :
    Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (partialEntangledKetOfKets φ₁ φ₂ θ)) =
      blochDensity (Real.cos θ • b₁) := by
  set z := singletOverlap φ₁ φ₂
  set ω : ℂ := if z = 0 then 1 else z / star z
  have hω : ω * star ω = 1 := phase_mul_star z
  have htr : Cslib.Quantum.partialTraceRight
      (Cslib.Quantum.pureState (partialEntangledKetOfKets φ₁ φ₂ θ)) =
      ((Real.cos (θ / 2) : ℂ) ^ 2) • Cslib.Quantum.pureState φ₁ +
      ((Real.sin (θ / 2) : ℂ) ^ 2) • Cslib.Quantum.pureState (antiKet φ₁) := by
    ext a c
    simp only [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.pureState_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ b : Fin 2,
        (partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, b) *
          star ((partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (c, b)) =
        ((Real.cos (θ / 2) : ℂ) ^ 2 * (φ₁.ofLp a * star (φ₁.ofLp c))) *
          (φ₂.ofLp b * star (φ₂.ofLp b)) +
        ((Real.cos (θ / 2) : ℂ) * star ω * (Real.sin (θ / 2) : ℂ) *
          (φ₁.ofLp a * star ((antiKet φ₁).ofLp c))) * (φ₂.ofLp b * star ((antiKet φ₂).ofLp b)) +
        (ω * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) *
          ((antiKet φ₁).ofLp a * star (φ₁.ofLp c))) * ((antiKet φ₂).ofLp b * star (φ₂.ofLp b)) +
        (ω * star ω * (Real.sin (θ / 2) : ℂ) ^ 2 *
          ((antiKet φ₁).ofLp a * star ((antiKet φ₁).ofLp c))) *
          ((antiKet φ₂).ofLp b * star ((antiKet φ₂).ofLp b)) := fun b => by
      simp only [partialEntangledKetOfKets, WithLp.ofLp_toLp, z, ω, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ket_norm_sq_complex φ₂ h₂,
      ket_orth_antiKet φ₂, antiKet_orth_ket φ₂, antiKet_norm_sq φ₂ h₂, mul_one, mul_zero,
      add_zero, hω, one_mul]
  rw [htr, pureState_antiKet_eq_blochDensity_neg h₁ hb₁, hb₁]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hadd : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hcosC : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast hcos
  have haddC : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hadd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, blochDensity_eq_pauli, TauCeti.pauli_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, ↓reduceIte,
      zero_ne_one, one_ne_zero]
  · rw [hcosC]; linear_combination (1 / 2 : ℂ) * haddC
  · rw [hcosC]; ring
  · rw [hcosC]; ring
  · rw [hcosC]; linear_combination (1 / 2 : ℂ) * haddC

private theorem partialTraceLeft_partialEntangledKetOfKets {φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)}
    {b₂ : Fin 3 → ℝ} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1)
    (hb₂ : Cslib.Quantum.pureState φ₂ = blochDensity b₂) (θ : ℝ) :
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (partialEntangledKetOfKets φ₁ φ₂ θ)) =
      blochDensity (Real.cos θ • b₂) := by
  set z := singletOverlap φ₁ φ₂
  set ω : ℂ := if z = 0 then 1 else z / star z
  have hω : ω * star ω = 1 := phase_mul_star z
  have htr : Cslib.Quantum.partialTraceLeft
      (Cslib.Quantum.pureState (partialEntangledKetOfKets φ₁ φ₂ θ)) =
      ((Real.cos (θ / 2) : ℂ) ^ 2) • Cslib.Quantum.pureState φ₂ +
      ((Real.sin (θ / 2) : ℂ) ^ 2) • Cslib.Quantum.pureState (antiKet φ₂) := by
    ext b d
    simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ a : Fin 2,
        (partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, b) *
          star ((partialEntangledKetOfKets φ₁ φ₂ θ).ofLp (a, d)) =
        ((Real.cos (θ / 2) : ℂ) ^ 2 * (φ₂.ofLp b * star (φ₂.ofLp d))) *
          (φ₁.ofLp a * star (φ₁.ofLp a)) +
        ((Real.cos (θ / 2) : ℂ) * star ω * (Real.sin (θ / 2) : ℂ) *
          (φ₂.ofLp b * star ((antiKet φ₂).ofLp d))) * (φ₁.ofLp a * star ((antiKet φ₁).ofLp a)) +
        (ω * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) *
          ((antiKet φ₂).ofLp b * star (φ₂.ofLp d))) * ((antiKet φ₁).ofLp a * star (φ₁.ofLp a)) +
        (ω * star ω * (Real.sin (θ / 2) : ℂ) ^ 2 *
          ((antiKet φ₂).ofLp b * star ((antiKet φ₂).ofLp d))) *
          ((antiKet φ₁).ofLp a * star ((antiKet φ₁).ofLp a)) := fun a => by
      simp only [partialEntangledKetOfKets, WithLp.ofLp_toLp, z, ω, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ket_norm_sq_complex φ₁ h₁,
      ket_orth_antiKet φ₁, antiKet_orth_ket φ₁, antiKet_norm_sq φ₁ h₁, mul_one, mul_zero,
      add_zero, hω, one_mul]
  rw [htr, pureState_antiKet_eq_blochDensity_neg h₂ hb₂, hb₂]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hadd : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hcosC : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast hcos
  have haddC : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hadd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, blochDensity_eq_pauli, TauCeti.pauli_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, ↓reduceIte,
      zero_ne_one, one_ne_zero]
  · rw [hcosC]; linear_combination (1 / 2 : ℂ) * haddC
  · rw [hcosC]; ring
  · rw [hcosC]; ring
  · rw [hcosC]; linear_combination (1 / 2 : ℂ) * haddC

/-- Local copy of the singlet ket with exposed body for overlap algebra. -/
private noncomputable def sKet : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ)
    | (1, 0) => -((Real.sqrt 2)⁻¹ : ℝ)
    | _ => 0

private theorem hQMC_eq_two_smul_pureState_sKet :
    hQMC = (2 : ℂ) • Cslib.Quantum.pureState sKet := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hQMC_eq_pauli_kronecker, Cslib.Quantum.pureState_apply, sKet, pauliX_eq_tauCeti,
      pauliY_eq_tauCeti, pauliZ_eq_tauCeti, TauCeti.pauli_apply, ← sq, h2] <;> ring

private theorem trace_hQMC_pureState_eq_two_mul_overlap (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (hQMC * Cslib.Quantum.pureState ψ).trace =
      2 * ((∑ p : Fin 2 × Fin 2, star (sKet.ofLp p) * ψ.ofLp p) *
        star (∑ p : Fin 2 × Fin 2, star (sKet.ofLp p) * ψ.ofLp p)) := by
  rw [hQMC_eq_two_smul_pureState_sKet, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    star_sum, star_mul', star_star]
  rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

private theorem trace_hQMC_partialEntangledKetOfKets {φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)}
    {b₁ b₂ : Fin 3 → ℝ} (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1)
    (hb₁ : Cslib.Quantum.pureState φ₁ = blochDensity b₁)
    (hb₂ : Cslib.Quantum.pureState φ₂ = blochDensity b₂) (θ : ℝ) :
    (hQMC * Cslib.Quantum.pureState (partialEntangledKetOfKets φ₁ φ₂ θ)).trace =
      ((((1 + Real.sin θ) * (1 - b₁ ⬝ᵥ b₂)) / 2 : ℝ) : ℂ) := by
  set z := singletOverlap φ₁ φ₂
  set ω : ℂ := if z = 0 then 1 else z / star z
  have hover : ∑ p : Fin 2 × Fin 2,
      star (sKet.ofLp p) * (partialEntangledKetOfKets φ₁ φ₂ θ).ofLp p =
      ((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ)) * z := by
    have hprod_ov : ∑ p : Fin 2 × Fin 2,
        star (sKet.ofLp p) * (φ₁.ofLp p.1 * φ₂.ofLp p.2) = z := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, sKet, WithLp.ofLp_toLp, z, singletOverlap,
        Complex.ofReal_inv, Complex.star_def, map_zero, map_neg, map_inv₀, Complex.conj_ofReal]
      ring
    have hanti_ov : ∑ p : Fin 2 × Fin 2,
        star (sKet.ofLp p) * ((antiKet φ₁).ofLp p.1 * (antiKet φ₂).ofLp p.2) = star z := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, sKet, WithLp.ofLp_toLp, antiKet, Matrix.cons_val_zero,
        Matrix.cons_val_one, z, singletOverlap, Complex.ofReal_inv, star_mul', star_sub, star_inv₀,
        Complex.star_def, map_zero, map_neg, map_inv₀, Complex.conj_ofReal]
      ring
    have hsplit : ∑ p : Fin 2 × Fin 2,
        star (sKet.ofLp p) * (partialEntangledKetOfKets φ₁ φ₂ θ).ofLp p =
        (Real.cos (θ / 2) : ℂ) * (∑ p : Fin 2 × Fin 2,
          star (sKet.ofLp p) * (φ₁.ofLp p.1 * φ₂.ofLp p.2)) +
        ω * (Real.sin (θ / 2) : ℂ) * (∑ p : Fin 2 × Fin 2,
          star (sKet.ofLp p) * ((antiKet φ₁).ofLp p.1 * (antiKet φ₂).ofLp p.2)) := by
      simp only [partialEntangledKetOfKets, WithLp.ofLp_toLp, z, ω, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit, hprod_ov, hanti_ov]
    have halign : ω * (Real.sin (θ / 2) : ℂ) * star z = (Real.sin (θ / 2) : ℂ) * z := by
      calc ω * (Real.sin (θ / 2) : ℂ) * star z
          = (Real.sin (θ / 2) : ℂ) * (ω * star z) := by ring
        _ = (Real.sin (θ / 2) : ℂ) * z := by rw [phase_align z]
    rw [halign]; ring
  have hprod_tr : 2 * (z * star z) = (((1 - b₁ ⬝ᵥ b₂) / 2 : ℝ) : ℂ) := by
    let φ₁₂ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun p => φ₁.ofLp p.1 * φ₂.ofLp p.2
    have hps : Cslib.Quantum.pureState φ₁₂ =
        Cslib.Quantum.pureState φ₁ ⊗ₖ Cslib.Quantum.pureState φ₂ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Cslib.Quantum.pureState_apply, φ₁₂, kroneckerMap_apply, star_mul']
      ring
    have hov : ∑ p : Fin 2 × Fin 2, star (sKet.ofLp p) * φ₁₂.ofLp p = z := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, sKet, φ₁₂, WithLp.ofLp_toLp, z, singletOverlap,
        Complex.ofReal_inv, Complex.star_def, map_zero, map_neg, map_inv₀, Complex.conj_ofReal]
      ring
    have htr := trace_hQMC_pureState_eq_two_mul_overlap φ₁₂
    rw [hov, hps] at htr
    rw [← htr, trace_hQMC_kronecker (Cslib.Quantum.isDensityMatrix_pureState h₁)
      (Cslib.Quantum.isDensityMatrix_pureState h₂), hb₁, hb₂, blochVector_blochDensity,
      blochVector_blochDensity]
  have htrig : (Real.cos (θ / 2) + Real.sin (θ / 2)) ^ 2 = 1 + Real.sin θ := by
    have h1 := Real.cos_sq_add_sin_sq (θ / 2)
    have h2 := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith
  have htrigC : ((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ)) ^ 2 = 1 + (Real.sin θ : ℂ) := by
    exact_mod_cast htrig
  rw [trace_hQMC_pureState_eq_two_mul_overlap, hover, star_mul', star_add, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  calc 2 * (((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ)) * z *
        (((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ)) * star z))
      = ((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ)) ^ 2 * (2 * (z * star z)) := by ring
    _ = (1 + (Real.sin θ : ℂ)) * (((1 - b₁ ⬝ᵥ b₂) / 2 : ℝ) : ℂ) := by rw [htrigC, hprod_tr]
    _ = ((((1 + Real.sin θ) * (1 - b₁ ⬝ᵥ b₂)) / 2 : ℝ) : ℂ) := by push_cast; ring

/-- Constructive 2-qubit pure state realizing Lemma 1 for arbitrary unit Bloch vectors `b₁, b₂`
and angle `θ` (defaults to `singletKet` if `b₁, b₂` are not unit). -/
noncomputable def partialEntangledKet (b₁ b₂ : Fin 3 → ℝ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  if h : b₁ ⬝ᵥ b₁ = 1 ∧ b₂ ⬝ᵥ b₂ = 1 then
    partialEntangledKetOfKets
      (Classical.choose (exists_pureState_of_blochVector h.1))
      (Classical.choose (exists_pureState_of_blochVector h.2)) θ
  else
    singletKet

/-- Constructive 2-qubit density matrix `|ψ₁₂⟩⟨ψ₁₂|` realizing Lemma 1. -/
noncomputable def partialEntangledState (b₁ b₂ : Fin 3 → ℝ) (θ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Cslib.Quantum.pureState (partialEntangledKet b₁ b₂ θ)

/-- `partialEntangledKet b₁ b₂ θ` always has unit norm. -/
theorem norm_partialEntangledKet (b₁ b₂ : Fin 3 → ℝ) (θ : ℝ) :
    ‖partialEntangledKet b₁ b₂ θ‖ = 1 := by
  unfold partialEntangledKet
  split_ifs with h
  · exact norm_partialEntangledKetOfKets
      (Classical.choose_spec (exists_pureState_of_blochVector h.1)).1
      (Classical.choose_spec (exists_pureState_of_blochVector h.2)).1 θ
  · exact norm_singletKet

/-- `partialEntangledState b₁ b₂ θ` is always a valid 2-qubit density matrix. -/
theorem isDensityMatrix_partialEntangledState (b₁ b₂ : Fin 3 → ℝ) (θ : ℝ) :
    Cslib.Quantum.IsDensityMatrix (partialEntangledState b₁ b₂ θ) :=
  Cslib.Quantum.isDensityMatrix_pureState (norm_partialEntangledKet b₁ b₂ θ)

/-- Exact QMC energy of `partialEntangledState b₁ b₂ θ`: `(1 + sin θ)(1 - b₁ · b₂) / 2`. -/
theorem trace_hQMC_partialEntangledState {b₁ b₂ : Fin 3 → ℝ}
    (h₁ : b₁ ⬝ᵥ b₁ = 1) (h₂ : b₂ ⬝ᵥ b₂ = 1) (θ : ℝ) :
    (hQMC * partialEntangledState b₁ b₂ θ).trace =
      ((((1 + Real.sin θ) * (1 - b₁ ⬝ᵥ b₂)) / 2 : ℝ) : ℂ) := by
  unfold partialEntangledState partialEntangledKet
  rw [dite_eq_left ⟨h₁, h₂⟩]
  exact trace_hQMC_partialEntangledKetOfKets
    (Classical.choose_spec (exists_pureState_of_blochVector h₁)).1
    (Classical.choose_spec (exists_pureState_of_blochVector h₂)).1
    (Classical.choose_spec (exists_pureState_of_blochVector h₁)).2
    (Classical.choose_spec (exists_pureState_of_blochVector h₂)).2 θ

/-- First-qubit reduced density matrix of `partialEntangledState b₁ b₂ θ` is
`blochDensity (cos θ • b₁)`. -/
theorem partialTraceRight_partialEntangledState {b₁ b₂ : Fin 3 → ℝ}
    (h₁ : b₁ ⬝ᵥ b₁ = 1) (h₂ : b₂ ⬝ᵥ b₂ = 1) (θ : ℝ) :
    Cslib.Quantum.partialTraceRight (partialEntangledState b₁ b₂ θ) =
      blochDensity (Real.cos θ • b₁) := by
  unfold partialEntangledState partialEntangledKet
  rw [dite_eq_left ⟨h₁, h₂⟩]
  exact partialTraceRight_partialEntangledKetOfKets
    (Classical.choose_spec (exists_pureState_of_blochVector h₁)).1
    (Classical.choose_spec (exists_pureState_of_blochVector h₂)).1
    (Classical.choose_spec (exists_pureState_of_blochVector h₁)).2 θ

/-- Second-qubit reduced density matrix of `partialEntangledState b₁ b₂ θ` is
`blochDensity (cos θ • b₂)`. -/
theorem partialTraceLeft_partialEntangledState {b₁ b₂ : Fin 3 → ℝ}
    (h₁ : b₁ ⬝ᵥ b₁ = 1) (h₂ : b₂ ⬝ᵥ b₂ = 1) (θ : ℝ) :
    Cslib.Quantum.partialTraceLeft (partialEntangledState b₁ b₂ θ) =
      blochDensity (Real.cos θ • b₂) := by
  unfold partialEntangledState partialEntangledKet
  rw [dite_eq_left ⟨h₁, h₂⟩]
  exact partialTraceLeft_partialEntangledKetOfKets
    (Classical.choose_spec (exists_pureState_of_blochVector h₁)).1
    (Classical.choose_spec (exists_pureState_of_blochVector h₂)).1
    (Classical.choose_spec (exists_pureState_of_blochVector h₂)).2 θ

/-- **Lemma 1 (`lem:qmc_energy_by_edge`)**: given two 1-qubit pure states `ρᵢ = |ψᵢ⟩⟨ψᵢ|`,
`ρⱼ = |ψⱼ⟩⟨ψⱼ|` and `θ ∈ [0, π/2]`, there exists a 2-qubit pure state `ρᵢⱼ = |ψᵢⱼ⟩⟨ψᵢⱼ|` with
QMC energy `(1 + sin θ)(1 - B(ρᵢ) · B(ρⱼ)) / 2` and rescaled marginal Bloch vectors
`cos θ • B(ρᵢ)` and `cos θ • B(ρⱼ)`. -/
theorem lem_qmc_energy_by_edge (ψᵢ ψⱼ : EuclideanSpace ℂ (Fin 2))
    (hψᵢ : ‖ψᵢ‖ = 1) (hψⱼ : ‖ψⱼ‖ = 1) {θ : ℝ} (_hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    let ρᵢ := Cslib.Quantum.pureState ψᵢ
    let ρⱼ := Cslib.Quantum.pureState ψⱼ
    ∃ ψᵢⱼ : EuclideanSpace ℂ (Fin 2 × Fin 2), ‖ψᵢⱼ‖ = 1 ∧
      let ρᵢⱼ := Cslib.Quantum.pureState ψᵢⱼ
      (hQMC * ρᵢⱼ).trace =
        ((((1 + Real.sin θ) * (1 - blochVector ρᵢ ⬝ᵥ blochVector ρⱼ)) / 2 : ℝ) : ℂ) ∧
      blochVector (Cslib.Quantum.partialTraceRight ρᵢⱼ) = Real.cos θ • blochVector ρᵢ ∧
      blochVector (Cslib.Quantum.partialTraceLeft ρᵢⱼ) = Real.cos θ • blochVector ρⱼ := by
  dsimp only
  set ρᵢ := Cslib.Quantum.pureState ψᵢ
  set ρⱼ := Cslib.Quantum.pureState ψⱼ
  have hb₁ : blochVector ρᵢ ⬝ᵥ blochVector ρᵢ = 1 :=
    blochVector_dotProduct_eq_one_of_pureState hψᵢ
  have hb₂ : blochVector ρⱼ ⬝ᵥ blochVector ρⱼ = 1 :=
    blochVector_dotProduct_eq_one_of_pureState hψⱼ
  refine ⟨partialEntangledKet (blochVector ρᵢ) (blochVector ρⱼ) θ,
    norm_partialEntangledKet _ _ _, ?_, ?_, ?_⟩
  · exact trace_hQMC_partialEntangledState hb₁ hb₂ θ
  · rw [show Cslib.Quantum.pureState (partialEntangledKet (blochVector ρᵢ) (blochVector ρⱼ) θ) =
        partialEntangledState (blochVector ρᵢ) (blochVector ρⱼ) θ from rfl,
      partialTraceRight_partialEntangledState hb₁ hb₂ θ, blochVector_blochDensity]
  · rw [show Cslib.Quantum.pureState (partialEntangledKet (blochVector ρᵢ) (blochVector ρⱼ) θ) =
        partialEntangledState (blochVector ρᵢ) (blochVector ρⱼ) θ from rfl,
      partialTraceLeft_partialEntangledState hb₁ hb₂ θ, blochVector_blochDensity]

end Lemma1

/-! ### Section 3: The `MATCH` Algorithm (§2.3) -/

section MatchAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `MATCH` state (§2.3): singlet `|ψ₋⟩⟨ψ₋|` on every matched edge `e ∈ M` and maximally mixed
state `I / 2 = blochDensity 0` on every unmatched vertex. -/
noncomputable def matchState (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  matchingState M hM (fun _ => blochDensity 0) (fun _ _ => Cslib.Quantum.pureState singletKet)

/-- `matchState G M hM` is a valid `n`-qubit density matrix. -/
theorem matchState_isDensityMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) :
    Cslib.Quantum.IsDensityMatrix (matchState G M hM) :=
  matchingState_isDensityMatrix M hM _ _
    (fun _ _ => isDensityMatrix_of_blochVector (by simp))
    (fun _ _ => Cslib.Quantum.isDensityMatrix_pureState norm_singletKet)

private theorem pureState_singletKet_eq_half_hQMC :
    Cslib.Quantum.pureState singletKet = (2 : ℂ)⁻¹ • hQMC := by
  rw [hQMC_eq_two_smul_pureState_singlet, smul_smul]
  norm_num

private theorem partialTraceRight_singlet :
    Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState singletKet) = blochDensity 0 := by
  rw [pureState_singletKet_eq_half_hQMC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Cslib.Quantum.partialTraceRight_apply, hQMC_eq_pauli_kronecker, pauliX_eq_tauCeti,
      pauliY_eq_tauCeti, pauliZ_eq_tauCeti, blochDensity_eq_pauli, TauCeti.pauli_apply,
      Fin.sum_univ_two] <;> ring

private theorem partialTraceLeft_singlet :
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState singletKet) = blochDensity 0 := by
  rw [pureState_singletKet_eq_half_hQMC]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Cslib.Quantum.partialTraceLeft_apply, hQMC_eq_pauli_kronecker, pauliX_eq_tauCeti,
      pauliY_eq_tauCeti, pauliZ_eq_tauCeti, blochDensity_eq_pauli, TauCeti.pauli_apply,
      Fin.sum_univ_two] <;> ring

private theorem trace_hQMC_singlet :
    (hQMC * Cslib.Quantum.pureState singletKet).trace = 2 := by
  rw [hQMC_eq_two_smul_pureState_singlet, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  have hproj : Cslib.Quantum.pureState singletKet * Cslib.Quantum.pureState singletKet =
      Cslib.Quantum.pureState singletKet := by
    ext a b
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
    have hnorm : ∑ x : Fin 2 × Fin 2, star (singletKet.ofLp x) * singletKet.ofLp x = 1 := by
      have h1 : (‖singletKet‖ ^ 2 : ℝ) = 1 := by rw [norm_singletKet]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      have h2 : ∑ x : Fin 2 × Fin 2, star (singletKet.ofLp x) * singletKet.ofLp x =
          ((∑ x : Fin 2 × Fin 2, ‖singletKet.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h2, h1, Complex.ofReal_one]
    calc ∑ x, (singletKet.ofLp a * star (singletKet.ofLp x)) *
          (singletKet.ofLp x * star (singletKet.ofLp b))
        = singletKet.ofLp a * (∑ x, star (singletKet.ofLp x) * singletKet.ofLp x) *
          star (singletKet.ofLp b) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = singletKet.ofLp a * star (singletKet.ofLp b) := by rw [hnorm, mul_one]
  rw [hproj, (Cslib.Quantum.isDensityMatrix_pureState norm_singletKet).trace_eq_one, mul_one]

/-- Exact energy of `MATCH` on a matched edge: `Re Tr(h^{QMC}_e ρ_{MATCH}) = 2` (§2.3). -/
theorem re_trace_embedQMC_matchState_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) {e : Sym2 V} (he : e ∈ M) :
    ((embedQMC e (G.not_isDiag_of_mem_edgeFinset (hM.1 he)) * matchState G M hM).trace).re = 2 := by
  have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hnd
    rw [embedQMC_mk hij, matchState, trace_embed2_matchingState_mem M hM _ _
      (fun _ _ => trace_blochDensity 0)
      (fun _ _ => (Cslib.Quantum.isDensityMatrix_pureState norm_singletKet).trace_eq_one)
      hij he hQMC hQMC_swap, trace_hQMC_singlet]
    simp

/-- Exact energy of `MATCH` on an unmatched edge: `Re Tr(h^{QMC}_e ρ_{MATCH}) = 1 / 2` (§2.3). -/
theorem re_trace_embedQMC_matchState_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    {e : Sym2 V} (heG : e ∈ G.edgeFinset) (hnot : e ∉ M) :
    ((embedQMC e (G.not_isDiag_of_mem_edgeFinset heG) * matchState G M hM).trace).re = 1 / 2 := by
  have hnd := G.not_isDiag_of_mem_edgeFinset heG
  have hmarg : ∀ v : V,
      matchingMarginal M hM (fun _ => blochDensity 0)
        (fun _ _ => Cslib.Quantum.pureState singletKet) v = blochDensity 0 := fun v => by
    by_cases hv : ∃ e' ∈ M, v ∈ e'
    · obtain ⟨e', he', hve'⟩ := hv
      have hnd' := G.not_isDiag_of_mem_edgeFinset (hM.1 he')
      rw [← mk_edgeFst_edgeSnd e' hnd', Sym2.mem_iff] at hve'
      rcases hve' with rfl | rfl
      · rw [matchingMarginal_eq_partialTraceRight M hM _ _ he', partialTraceRight_singlet]
      · rw [matchingMarginal_eq_partialTraceLeft M hM _ _ he', partialTraceLeft_singlet]
    · push Not at hv
      exact matchingMarginal_eq_single M hM _ _ hv
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hnd
    rw [embedQMC_mk hij, matchState, trace_embed2_matchingState_notMem M hM _ _
      (fun _ _ => trace_blochDensity 0)
      (fun _ _ => (Cslib.Quantum.isDensityMatrix_pureState norm_singletKet).trace_eq_one)
      hij hnot hQMC, hmarg i, hmarg j]
    rw [re_trace_hQMC_kronecker (isDensityMatrix_of_blochVector (by simp))
      (isDensityMatrix_of_blochVector (by simp)), blochVector_blochDensity]
    simp

/-- Exact total QMC energy of `matchState G M hM`: `(3 * ∑ e ∈ M, w e + W_G) / 2` (§2.3). -/
theorem matchState_energy (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M) :
    ((qmcHamiltonian G w * matchState G M hM).trace).re =
      (3 * ∑ e ∈ M, w e + totalWeight G w) / 2 := by
  rw [qmcHamiltonian_eq_sum, totalWeight_eq_sum, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum]
  have hterm : ∀ x : {e // e ∈ G.edgeFinset},
      (((w x.1 : ℂ) • embedQMC x.1 (G.not_isDiag_of_mem_edgeFinset x.2) *
          matchState G M hM).trace).re =
      if x.1 ∈ M then 2 * w x.1 else (1 / 2 : ℝ) * w x.1 := fun x => by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    split_ifs with hx
    · rw [re_trace_embedQMC_matchState_mem G M hM hx]; ring
    · rw [re_trace_embedQMC_matchState_notMem G M hM x.2 hx]; ring
  simp_rw [hterm]
  rw [Finset.sum_attach G.edgeFinset (fun e => if e ∈ M then 2 * w e else (1 / 2 : ℝ) * w e)]
  have hsum : ∑ e ∈ G.edgeFinset, (if e ∈ M then 2 * w e else (1 / 2 : ℝ) * w e) =
      ∑ e ∈ G.edgeFinset, ((1 / 2 : ℝ) * w e + if e ∈ M then (3 / 2 : ℝ) * w e else 0) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hM.1, ← Finset.mul_sum]
  ring

/-- **Optimal `MATCH` state (§2.3)**: there exists a valid density matrix `ρ_{MATCH}` achieving QMC
energy `(3 * M_G + W_G) / 2`. -/
theorem exists_matchState_optimal (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ, Cslib.Quantum.IsDensityMatrix ρ ∧
      ((qmcHamiltonian G w * ρ).trace).re =
        (3 * maxIntegralMatching G w + totalWeight G w) / 2 := by
  obtain ⟨M, hM, hMeq⟩ := exists_maxIntegralMatching G w
  exact ⟨matchState G M hM, matchState_isDensityMatrix G M hM, by
    rw [matchState_energy G w M hM, hMeq]⟩

end MatchAlgorithm

/-! ### Section 4: `PMATCH` (Algorithm 2), Lemma 5, and Eq. (451) -/

section PMatchAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Symmetric Bloch-vector dot product `t_{ij} = b_i · b_j` on unordered pairs `e : Sym2 V`. -/
@[expose] noncomputable def blochDotSym2 (b : V → Fin 3 → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j => b i ⬝ᵥ b j, fun i j => dotProduct_comm (b i) (b j)⟩ e

omit [Fintype V] [DecidableEq V] in
@[simp] theorem blochDotSym2_mk (b : V → Fin 3 → ℝ) (i j : V) :
    blochDotSym2 b s(i, j) = b i ⬝ᵥ b j := rfl

/-- The `PMATCH(θ)` state (Algorithm 2, `alg:matching_algo_qmc`): places
`partialEntangledState (b i) (b j) θ` on matched edges `{i, j} ∈ M` and `blochDensity (b v)` on
unmatched vertices `v`. -/
noncomputable def pmatchState (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    (b : V → Fin 3 → ℝ) (θ : ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  matchingState M hM
    (fun v => blochDensity (b v))
    (fun e he =>
      partialEntangledState
        (b (edgeFst e (G.not_isDiag_of_mem_edgeFinset (hM.1 he))))
        (b (edgeSnd e (G.not_isDiag_of_mem_edgeFinset (hM.1 he)))) θ)

/-- `pmatchState G M hM b θ` is a valid `n`-qubit density matrix whenever `b v ∈ S²` for all `v`. -/
theorem pmatchState_isDensityMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    {b : V → Fin 3 → ℝ} (hb : ∀ v, b v ⬝ᵥ b v = 1) (θ : ℝ) :
    Cslib.Quantum.IsDensityMatrix (pmatchState G M hM b θ) :=
  matchingState_isDensityMatrix M hM _ _
    (fun v _ => isDensityMatrix_of_blochVector (le_of_eq (hb v)))
    (fun _ _ => isDensityMatrix_partialEntangledState _ _ _)

omit [Fintype V] [DecidableEq V] in
/-- Predicate: vertex `v` is covered by some edge of matching `M`. -/
@[expose] def isMatchedVertex (M : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

omit [Fintype V] [DecidableEq V] in
/-- Non-`@[simp]` characterization of `isMatchedVertex`. -/
theorem isMatchedVertex_iff (M : Finset (Sym2 V)) (v : V) :
    isMatchedVertex M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

omit [Fintype V] in
instance instDecidablePredIsMatchedVertex (M : Finset (Sym2 V)) :
    DecidablePred (isMatchedVertex M) :=
  fun v => by
    unfold isMatchedVertex
    exact inferInstanceAs (Decidable (∃ e ∈ M, v ∈ e))

/-- Subset `S̃₀ ⊆ E \ M` of unmatched edges with `0` matched endpoints (Lemma 5). -/
@[expose] def unmatchedEdgesS0 (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  (G.edgeFinset \ M).filter fun e => ∀ v, v ∈ e → ¬isMatchedVertex M v

/-- Filter representation of `unmatchedEdgesS0`. -/
theorem unmatchedEdgesS0_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    unmatchedEdgesS0 G M =
      (G.edgeFinset \ M).filter fun e => ∀ v, v ∈ e → ¬isMatchedVertex M v := rfl

/-- Subset `S̃₁ ⊆ E \ M` of unmatched edges with exactly `1` matched endpoint (Lemma 5). -/
@[expose] def unmatchedEdgesS1 (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  (G.edgeFinset \ M).filter fun e =>
    (∃ v, v ∈ e ∧ isMatchedVertex M v) ∧ (∃ v, v ∈ e ∧ ¬isMatchedVertex M v)

/-- Filter representation of `unmatchedEdgesS1`. -/
theorem unmatchedEdgesS1_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    unmatchedEdgesS1 G M =
      (G.edgeFinset \ M).filter fun e =>
        (∃ v, v ∈ e ∧ isMatchedVertex M v) ∧ (∃ v, v ∈ e ∧ ¬isMatchedVertex M v) := rfl

/-- Subset `S̃₂ ⊆ E \ M` of unmatched edges with `2` matched endpoints (Lemma 5). -/
@[expose] def unmatchedEdgesS2 (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  (G.edgeFinset \ M).filter fun e => ∀ v, v ∈ e → isMatchedVertex M v

/-- Rescaled matching weights `w̃_{ij} = w_{ij} (sin θ (1 - t_{ij}(1 + sin θ)) / 2)^+`
(`eq:qmc_algo_rescaled_weights`, Algorithm 2 Step 3). -/
@[expose] noncomputable def pmatchRescaledWeight (w : Sym2 V → ℝ) (t : Sym2 V → ℝ) (θ : ℝ)
    (e : Sym2 V) : ℝ :=
  w e * max (Real.sin θ * (1 - t e * (1 + Real.sin θ)) / 2) 0

omit [Fintype V] [DecidableEq V] in
/-- Product-and-max formula for `pmatchRescaledWeight`. -/
theorem pmatchRescaledWeight_eq_mul_max (w t : Sym2 V → ℝ) (θ : ℝ) (e : Sym2 V) :
    pmatchRescaledWeight w t θ e =
      w e * max (Real.sin θ * (1 - t e * (1 + Real.sin θ)) / 2) 0 := rfl

private theorem pmatch_marginal (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    {b : V → Fin 3 → ℝ} (hb : ∀ v, b v ⬝ᵥ b v = 1) (θ : ℝ) (v : V) :
    matchingMarginal M hM
      (fun u => blochDensity (b u))
      (fun e he =>
        partialEntangledState
          (b (edgeFst e (G.not_isDiag_of_mem_edgeFinset (hM.1 he))))
          (b (edgeSnd e (G.not_isDiag_of_mem_edgeFinset (hM.1 he)))) θ) v =
    if isMatchedVertex M v then blochDensity (Real.cos θ • b v) else blochDensity (b v) := by
  by_cases hv : isMatchedVertex M v
  · rw [ite_eq_left hv]
    obtain ⟨e, he, hve⟩ := hv
    have hnd := G.not_isDiag_of_mem_edgeFinset (hM.1 he)
    rw [← mk_edgeFst_edgeSnd e hnd, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · rw [matchingMarginal_eq_partialTraceRight M hM _ _ he,
        partialTraceRight_partialEntangledState (hb _) (hb _) θ]
    · rw [matchingMarginal_eq_partialTraceLeft M hM _ _ he,
        partialTraceLeft_partialEntangledState (hb _) (hb _) θ]
  · rw [ite_eq_right hv]
    have hnot : ∀ e ∈ M, v ∉ e := fun e he hve => hv ⟨e, he, hve⟩
    exact matchingMarginal_eq_single M hM _ _ hnot

/-- **Lemma 5 (`lem:qmc_energy_by_edge_all`)**: exact QMC energy of `pmatchState G M hM b θ`
on every edge `e = {i, j}` in each of the four cases `M`, `S̃₀`, `S̃₁`, `S̃₂`. -/
theorem lem_qmc_energy_by_edge_all (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    {b : V → Fin 3 → ℝ} (hb : ∀ v, b v ⬝ᵥ b v = 1) (θ : ℝ)
    {e : Sym2 V} (heG : e ∈ G.edgeFinset) :
    let E_e := ((embedQMC e (G.not_isDiag_of_mem_edgeFinset heG) *
      pmatchState G M hM b θ).trace).re
    let t_e := blochDotSym2 b e
    (e ∈ M → E_e = (1 + Real.sin θ) * (1 - t_e) / 2) ∧
    (e ∈ unmatchedEdgesS0 G M → E_e = (1 - t_e) / 2) ∧
    (e ∈ unmatchedEdgesS1 G M → E_e = (1 - t_e * Real.cos θ) / 2) ∧
    (e ∈ unmatchedEdgesS2 G M → E_e = (1 - t_e * Real.cos θ ^ 2) / 2) := by
  have hnd := G.not_isDiag_of_mem_edgeFinset heG
  dsimp only
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hnd
    have hsingle_tr : ∀ v ∈ unmatchedVertices M, (blochDensity (b v)).trace = 1 :=
      fun v _ => trace_blochDensity (b v)
    have hpair_tr : ∀ e' (he' : e' ∈ M),
        (partialEntangledState
          (b (edgeFst e' (G.not_isDiag_of_mem_edgeFinset (hM.1 he'))))
          (b (edgeSnd e' (G.not_isDiag_of_mem_edgeFinset (hM.1 he')))) θ).trace = 1 :=
      fun e' he' => (isDensityMatrix_partialEntangledState _ _ _).trace_eq_one
    have hunm_eval : s(i, j) ∉ M →
        ((embedQMC s(i, j) hnd * pmatchState G M hM b θ).trace).re =
          (1 - (if isMatchedVertex M i then Real.cos θ • b i else b i) ⬝ᵥ
            (if isMatchedVertex M j then Real.cos θ • b j else b j)) / 2 := fun hnot => by
      rw [embedQMC_mk hij, pmatchState, trace_embed2_matchingState_notMem M hM _ _
        hsingle_tr hpair_tr hij hnot hQMC,
        pmatch_marginal G M hM hb θ i, pmatch_marginal G M hM hb θ j]
      have hdm : ∀ v, Cslib.Quantum.IsDensityMatrix
          (if isMatchedVertex M v then blochDensity (Real.cos θ • b v)
            else blochDensity (b v)) := fun v => by
        split_ifs
        · refine isDensityMatrix_of_blochVector ?_
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hb v, mul_one, ← sq]
          exact Real.cos_sq_le_one θ
        · exact isDensityMatrix_of_blochVector (le_of_eq (hb v))
      rw [re_trace_hQMC_kronecker (hdm i) (hdm j)]
      have hbv : ∀ v, blochVector
          (if isMatchedVertex M v then blochDensity (Real.cos θ • b v)
            else blochDensity (b v)) =
          if isMatchedVertex M v then Real.cos θ • b v else b v := fun v => by
        split_ifs <;> exact blochVector_blochDensity _
      rw [hbv i, hbv j]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hmem
      rw [embedQMC_mk hij, pmatchState, trace_embed2_matchingState_mem M hM _ _
        hsingle_tr hpair_tr hij hmem hQMC hQMC_swap,
        trace_hQMC_partialEntangledState (hb _) (hb _) θ, Complex.ofReal_re]
      have hpair_eq := Sym2.eq_iff.mp
        (mk_edgeFst_edgeSnd s(i, j) (G.not_isDiag_of_mem_edgeFinset (hM.1 hmem)))
      rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, blochDotSym2_mk]
      · rw [h1, h2, dotProduct_comm, blochDotSym2_mk]
    · intro hS0
      obtain ⟨hdiff, hcond⟩ := Finset.mem_filter.mp hS0
      have hnot : s(i, j) ∉ M := (Finset.mem_sdiff.mp hdiff).2
      rw [hunm_eval hnot, ite_eq_right (hcond i (Sym2.mem_mk_left i j)),
        ite_eq_right (hcond j (Sym2.mem_mk_right i j)), blochDotSym2_mk]
    · intro hS1
      obtain ⟨hdiff, ⟨v₁, hv₁, hm₁⟩, ⟨v₂, hv₂, hm₂⟩⟩ := Finset.mem_filter.mp hS1
      have hnot : s(i, j) ∉ M := (Finset.mem_sdiff.mp hdiff).2
      rw [hunm_eval hnot, blochDotSym2_mk]
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · exact absurd hm₁ hm₂
      · rw [ite_eq_left hm₁, ite_eq_right hm₂, smul_dotProduct, smul_eq_mul]; ring
      · rw [ite_eq_right hm₂, ite_eq_left hm₁, dotProduct_smul, smul_eq_mul]; ring
      · exact absurd hm₁ hm₂
    · intro hS2
      obtain ⟨hdiff, hcond⟩ := Finset.mem_filter.mp hS2
      have hnot : s(i, j) ∉ M := (Finset.mem_sdiff.mp hdiff).2
      rw [hunm_eval hnot, ite_eq_left (hcond i (Sym2.mem_mk_left i j)),
        ite_eq_left (hcond j (Sym2.mem_mk_right i j)), blochDotSym2_mk,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring

/-- **Eq. (451) (`eq:algp_pre_matching_sub`)**: exact total QMC energy decomposition of `PMATCH(θ)`
across `E`, `M`, `S̃₀`, and `S̃₁`. -/
theorem pmatch_energy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (M : Finset (Sym2 V)) (hM : IsMatchingSet G M)
    {b : V → Fin 3 → ℝ} (hb : ∀ v, b v ⬝ᵥ b v = 1) (θ : ℝ) :
    ((qmcHamiltonian G w * pmatchState G M hM b θ).trace).re =
      (∑ e ∈ G.edgeFinset, w e / 2 * (1 - blochDotSym2 b e * Real.cos θ ^ 2)) +
      (∑ e ∈ M, w e / 2 * (Real.sin θ * (1 - blochDotSym2 b e * (1 + Real.sin θ)))) -
      (∑ e ∈ unmatchedEdgesS0 G M, w e * blochDotSym2 b e / 2 * Real.sin θ ^ 2) +
      (∑ e ∈ unmatchedEdgesS1 G M,
        w e * blochDotSym2 b e / 2 * (Real.cos θ ^ 2 - Real.cos θ)) := by
  have hS0_sub : unmatchedEdgesS0 G M ⊆ G.edgeFinset :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hS1_sub : unmatchedEdgesS1 G M ⊆ G.edgeFinset :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpart : ∀ e ∈ G.edgeFinset,
      e ∈ M ∨ e ∈ unmatchedEdgesS0 G M ∨ e ∈ unmatchedEdgesS1 G M ∨
      e ∈ unmatchedEdgesS2 G M := fun e he => by
    by_cases hm : e ∈ M
    · exact Or.inl hm
    · right
      have hdiff : e ∈ G.edgeFinset \ M := Finset.mem_sdiff.mpr ⟨he, hm⟩
      by_cases h0 : ∀ v, v ∈ e → ¬isMatchedVertex M v
      · exact Or.inl (Finset.mem_filter.mpr ⟨hdiff, h0⟩)
      · right
        push Not at h0
        by_cases h2 : ∀ v, v ∈ e → isMatchedVertex M v
        · exact Or.inr (Finset.mem_filter.mpr ⟨hdiff, h2⟩)
        · push Not at h2
          exact Or.inl (Finset.mem_filter.mpr ⟨hdiff, h0, h2⟩)
  have hdisj_M_S0 : ∀ e, e ∈ M → e ∉ unmatchedEdgesS0 G M := fun e hm h0 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).2 hm
  have hdisj_M_S1 : ∀ e, e ∈ M → e ∉ unmatchedEdgesS1 G M := fun e hm h1 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 hm
  have hdisj_S0_S1 : ∀ e, e ∈ unmatchedEdgesS0 G M → e ∉ unmatchedEdgesS1 G M := fun e h0 h1 => by
    obtain ⟨_, ⟨v, hv, hmv⟩, _⟩ := Finset.mem_filter.mp h1
    exact (Finset.mem_filter.mp h0).2 v hv hmv
  have hdisj_S2_M : ∀ e, e ∈ unmatchedEdgesS2 G M → e ∉ M := fun e h2 hm =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 hm
  have hdisj_S2_S0 : ∀ e, e ∈ unmatchedEdgesS2 G M → e ∉ unmatchedEdgesS0 G M := fun e h2 h0 => by
    induction e using Sym2.ind with
    | _ i j =>
      exact (Finset.mem_filter.mp h0).2 i (Sym2.mem_mk_left i j)
        ((Finset.mem_filter.mp h2).2 i (Sym2.mem_mk_left i j))
  have hdisj_S2_S1 : ∀ e, e ∈ unmatchedEdgesS2 G M → e ∉ unmatchedEdgesS1 G M := fun e h2 h1 => by
    obtain ⟨_, _, ⟨v, hv, hnv⟩⟩ := Finset.mem_filter.mp h1
    exact hnv ((Finset.mem_filter.mp h2).2 v hv)
  rw [qmcHamiltonian_eq_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hterm : ∀ x : {e // e ∈ G.edgeFinset},
      (((w x.1 : ℂ) • embedQMC x.1 (G.not_isDiag_of_mem_edgeFinset x.2) *
          pmatchState G M hM b θ).trace).re =
      w x.1 / 2 * (1 - blochDotSym2 b x.1 * Real.cos θ ^ 2) +
      (if x.1 ∈ M then w x.1 / 2 * (Real.sin θ * (1 - blochDotSym2 b x.1 * (1 + Real.sin θ)))
        else 0) -
      (if x.1 ∈ unmatchedEdgesS0 G M then w x.1 * blochDotSym2 b x.1 / 2 * Real.sin θ ^ 2 else 0) +
      (if x.1 ∈ unmatchedEdgesS1 G M then
        w x.1 * blochDotSym2 b x.1 / 2 * (Real.cos θ ^ 2 - Real.cos θ) else 0) := fun x => by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hlem := lem_qmc_energy_by_edge_all G M hM hb θ x.2
    have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rcases hpart x.1 x.2 with hm | h0 | h1 | h2
    · rw [hlem.1 hm, ite_eq_left hm, ite_eq_right (hdisj_M_S0 x.1 hm),
        ite_eq_right (hdisj_M_S1 x.1 hm), hsc]; ring
    · rw [hlem.2.1 h0, ite_eq_right (fun hm => hdisj_M_S0 x.1 hm h0), ite_eq_left h0,
        ite_eq_right (hdisj_S0_S1 x.1 h0), hsc]; ring
    · rw [hlem.2.2.1 h1, ite_eq_right (fun hm => hdisj_M_S1 x.1 hm h1),
        ite_eq_right (fun h0 => hdisj_S0_S1 x.1 h0 h1), ite_eq_left h1]; ring
    · rw [hlem.2.2.2 h2, ite_eq_right (hdisj_S2_M x.1 h2), ite_eq_right (hdisj_S2_S0 x.1 h2),
        ite_eq_right (hdisj_S2_S1 x.1 h2)]; ring
  simp_rw [hterm]
  rw [Finset.sum_attach G.edgeFinset fun e =>
    w e / 2 * (1 - blochDotSym2 b e * Real.cos θ ^ 2) +
    (if e ∈ M then w e / 2 * (Real.sin θ * (1 - blochDotSym2 b e * (1 + Real.sin θ))) else 0) -
    (if e ∈ unmatchedEdgesS0 G M then w e * blochDotSym2 b e / 2 * Real.sin θ ^ 2 else 0) +
    (if e ∈ unmatchedEdgesS1 G M then
      w e * blochDotSym2 b e / 2 * (Real.cos θ ^ 2 - Real.cos θ) else 0)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hM.1,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS0_sub,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS1_sub]

end PMatchAlgorithm

end Papers.arxiv_2504_15276
