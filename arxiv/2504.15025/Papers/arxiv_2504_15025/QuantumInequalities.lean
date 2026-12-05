module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.QuantumInfo

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Auxiliary Quantum Information Inequalities (`arXiv:2504.15025`, Section 2.5)

This module formalizes Theorems `th:HolHel` (Holevo–Helstrom and `n`-copy trace-distance
amplification), Theorem `the:Uhlman` (Uhlmann's theorem), and Lemma `lem:Fannes` (sharp
Fannes–Audenaert continuity of von Neumann entropy) from Section 2.5 of `arXiv:2504.15025`,
together with explicit counterexamples to the literal source discrepancies in Eq. (1)
(`main.tex:364`) and Eq. (2) (`main.tex:376`). All proofs use standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `holevo_helstrom_upper`, `holevo_helstrom_attained`: optimal two-state discrimination
  (Theorem `th:HolHel`).
* `traceDistance_kroneckerPower_ge`: repaired `n`-copy bound
  `Δ(ρ^{⊗n}, σ^{⊗n}) ≥ 1 - exp(-n * Δ(ρ, σ)² / 2)` (repair of Eq. (1)).
* `holevoHelstrom_literal_counterexample`: explicit disproof of literal Eq. (1) without the
  square on `Δ(ρ, σ)`.
* `uhlmann_rootFidelity_le`, `uhlmann_rootFidelity_attained`, `uhlmann_fidelity_attained`,
  `exists_purification_of_card_le`: Uhlmann's theorem (Theorem `the:Uhlman`).
* `fannes_audenaert_nats`, `fannes_audenaert_bits`, `fannes_audenaert_bits_le_logb`: sharp
  Fannes–Audenaert inequality (repair of Lemma `lem:Fannes`).
* `fannes_literal_counterexample_bits`, `fannes_literal_counterexample_nats`: explicit disproofs
  of literal Eq. (2) with the `1 / (2e)` cap in both base 2 and base `e`.
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Helper for diagonal qubit states -/

private noncomputable def diagBool (a b : ℝ) : Matrix Bool Bool ℂ :=
  diagonal fun x : Bool => if x then (a : ℂ) else (b : ℂ)

private theorem isDensityMatrix_diagBool {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsDensityMatrix (diagBool a b) := by
  refine ⟨posSemidef_diagonal_iff.mpr fun x => ?_, ?_⟩
  · cases x <;> simp [ha, hb]
  · simp only [diagBool, trace_diagonal, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    exact_mod_cast hab

private theorem traceNorm_diagBool (a b : ℝ) :
    (diagBool a b).traceNorm = |a| + |b| := by
  have hH : (diagBool a b).IsHermitian := by
    rw [IsHermitian, diagBool, diagonal_conjTranspose]
    ext i j; cases i <;> cases j <;> simp
  have hsq : (diagBool a b)ᴴ * diagBool a b = diagBool (a ^ 2) (b ^ 2) := by
    rw [hH.eq]
    ext i j; cases i <;> cases j <;> simp [diagBool, Matrix.mul_apply, sq]
  have hsqrt : CFC.sqrt (diagBool (a ^ 2) (b ^ 2)) = diagBool |a| |b| := by
    apply CFC.sqrt_unique
    · ext i j; cases i <;> cases j <;>
        simp [diagBool, Matrix.mul_apply, ← Complex.ofReal_mul, sq]
    · exact (posSemidef_diagonal_iff.mpr fun x => by cases x <;> simp [abs_nonneg]).nonneg
  unfold Matrix.traceNorm
  rw [hsq, hsqrt]
  simp [diagBool, trace_diagonal]

private theorem traceDistance_diagBool (a₁ b₁ a₂ b₂ : ℝ) :
    traceDistance (diagBool a₁ b₁) (diagBool a₂ b₂) = (|a₁ - a₂| + |b₁ - b₂|) / 2 := by
  have hsub : diagBool a₁ b₁ - diagBool a₂ b₂ = diagBool (a₁ - a₂) (b₁ - b₂) := by
    ext i j; cases i <;> cases j <;> simp [diagBool]
  rw [traceDistance, hsub, traceNorm_diagBool]

private theorem rootFidelity_diagBool {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    rootFidelity (diagBool a₁ b₁) (diagBool a₂ b₂) =
      Real.sqrt a₁ * Real.sqrt a₂ + Real.sqrt b₁ * Real.sqrt b₂ := by
  have hsqrt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      CFC.sqrt (diagBool x y) = diagBool (Real.sqrt x) (Real.sqrt y) := by
    intro x y hx hy
    apply CFC.sqrt_unique
    · ext i j; cases i <;> cases j <;>
        simp [diagBool, Matrix.mul_apply, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hx, Real.mul_self_sqrt hy]
    · exact (posSemidef_diagonal_iff.mpr fun b => by cases b <;> simp [Real.sqrt_nonneg]).nonneg
  unfold rootFidelity
  rw [hsqrt a₁ b₁ ha₁ hb₁, hsqrt a₂ b₂ ha₂ hb₂]
  have hmul : diagBool (Real.sqrt a₁) (Real.sqrt b₁) * diagBool (Real.sqrt a₂) (Real.sqrt b₂) =
      diagBool (Real.sqrt a₁ * Real.sqrt a₂) (Real.sqrt b₁ * Real.sqrt b₂) := by
    ext i j; cases i <;> cases j <;> simp [diagBool, Matrix.mul_apply]
  rw [hmul, traceNorm_diagBool,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

/-! ### Theorem `th:HolHel`: Holevo–Helstrom and `n`-copy amplification -/

section HolevoHelstrom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem `th:HolHel` (Holevo–Helstrom upper bound, `main.tex:361–366`)**: no two-outcome POVM
distinguishes `ρ` from `σ` with equal-prior probability exceeding `(1 + Δ(ρ, σ)) / 2`. -/
theorem holevo_helstrom_upper (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 / 2 : ℝ) * (M.densityProb ρ false + M.densityProb σ true) ≤
      (1 / 2 : ℝ) * (1 + traceDistance ρ σ) := by
  linarith [helstrom_success_le M hρ hσ]

/-- **Theorem `th:HolHel` (Holevo–Helstrom attainment, `main.tex:361–366`)**: the Helstrom POVM
achieves equal-prior distinguishing probability `(1 + Δ(ρ, σ)) / 2`. -/
theorem holevo_helstrom_attained {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    (1 / 2 : ℝ) * ((helstromPOVM hΔ).densityProb ρ false +
        (helstromPOVM hΔ).densityProb σ true) =
      (1 / 2 : ℝ) * (1 + traceDistance ρ σ) := by
  linarith [helstromPOVM_success hρ hσ]

/-- **Repaired Eq. (1) of Theorem `th:HolHel` (`main.tex:364`)**: for any density matrices `ρ, σ`
and `n : ℕ`, `Δ(ρ^{⊗n}, σ^{⊗n}) ≥ 1 - exp(-n * Δ(ρ, σ)² / 2)`. -/
theorem traceDistance_kroneckerPower_ge {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (n : ℕ) :
    1 - Real.exp (-(n : ℝ) * (traceDistance ρ σ) ^ 2 / 2) ≤
      traceDistance (ρ.kroneckerPower (Fin n)) (σ.kroneckerPower (Fin n)) := by
  have hF_le : rootFidelity ρ σ ≤ Real.exp (-(traceDistance ρ σ) ^ 2 / 2) := by
    have h1 := rootFidelity_le_sqrt_one_sub_traceDistance_sq hρ hσ
    have h2 : 1 - traceDistance ρ σ ^ 2 ≤ Real.exp (-(traceDistance ρ σ) ^ 2) := by
      linarith [Real.add_one_le_exp (-(traceDistance ρ σ) ^ 2)]
    calc
      rootFidelity ρ σ ≤ Real.sqrt (1 - traceDistance ρ σ ^ 2) := h1
      _ ≤ Real.sqrt (Real.exp (-(traceDistance ρ σ) ^ 2)) := Real.sqrt_le_sqrt h2
      _ = Real.exp (-(traceDistance ρ σ) ^ 2 / 2) := by
        rw [← Real.exp_half]
  have hFn : rootFidelity (ρ.kroneckerPower (Fin n)) (σ.kroneckerPower (Fin n)) ≤
      Real.exp (-(n : ℝ) * (traceDistance ρ σ) ^ 2 / 2) := by
    rw [rootFidelity_kroneckerPower hρ.posSemidef hσ.posSemidef, Fintype.card_fin]
    calc
      rootFidelity ρ σ ^ n ≤ (Real.exp (-(traceDistance ρ σ) ^ 2 / 2)) ^ n :=
        pow_le_pow_left₀ (rootFidelity_nonneg ρ σ) hF_le n
      _ = Real.exp (-(n : ℝ) * (traceDistance ρ σ) ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hlow := one_sub_rootFidelity_le_traceDistance
    (isDensityMatrix_kroneckerPower (μ := Fin n) hρ)
    (isDensityMatrix_kroneckerPower (μ := Fin n) hσ)
  linarith

/-- **Counterexample to literal Eq. (1) of Theorem `th:HolHel` (`main.tex:364`)**:
there exist single-qubit density matrices `ρ, σ` and `n = 20` such that
`Δ(ρ^{⊗20}, σ^{⊗20}) < 1 - exp(-20 * Δ(ρ, σ) / 2)`. -/
theorem holevoHelstrom_literal_counterexample :
    ∃ (ρ σ : Matrix Bool Bool ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      traceDistance (ρ.kroneckerPower (Fin 20)) (σ.kroneckerPower (Fin 20)) <
        1 - Real.exp (-(20 : ℝ) * traceDistance ρ σ / 2) := by
  let ρ := diagBool (1 / 2) (1 / 2)
  let σ := diagBool (3 / 4) (1 / 4)
  have hρ : IsDensityMatrix ρ := isDensityMatrix_diagBool (by norm_num) (by norm_num) (by norm_num)
  have hσ : IsDensityMatrix σ := isDensityMatrix_diagBool (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  have hΔ : traceDistance ρ σ = 1 / 4 := by
    rw [traceDistance_diagBool]; norm_num
  have hF_ge : (93 / 100 : ℝ) ≤ rootFidelity ρ σ ^ 2 := by
    rw [rootFidelity_diagBool (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hsq3 : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have h14 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : (86 / 100 : ℝ) ≤ Real.sqrt (3 / 4) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [h14]
    have hfact :
        (Real.sqrt (1 / 2) * Real.sqrt (3 / 4) + Real.sqrt (1 / 2) * (1 / 2)) ^ 2 =
          Real.sqrt (1 / 2) ^ 2 * (Real.sqrt (3 / 4) ^ 2 + Real.sqrt (3 / 4) + 1 / 4) := by ring
    rw [hfact, hsq2, hsq3]
    linarith
  have hup := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_kroneckerPower (μ := Fin 20) hρ)
    (isDensityMatrix_kroneckerPower (μ := Fin 20) hσ)
  rw [rootFidelity_kroneckerPower hρ.posSemidef hσ.posSemidef, Fintype.card_fin,
    ← pow_mul, mul_comm 20 2, pow_mul] at hup
  have hpow : (93 / 100 : ℝ) ^ 20 ≤ (rootFidelity ρ σ ^ 2) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) hF_ge 20
  have hsqrt_lt : Real.sqrt (1 - (rootFidelity ρ σ ^ 2) ^ 20) < 88 / 100 := by
    have hsub_le : 1 - (rootFidelity ρ σ ^ 2) ^ 20 ≤ 1 - (93 / 100 : ℝ) ^ 20 := by linarith
    have hnum : 1 - (93 / 100 : ℝ) ^ 20 < (88 / 100 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr (hsub_le.trans_lt hnum)
  have hexp_lt : Real.exp (-(20 : ℝ) * traceDistance ρ σ / 2) < 12 / 100 := by
    rw [hΔ]
    have harg : -(20 : ℝ) * (1 / 4) / 2 = -(5 / 2 : ℝ) := by norm_num
    rw [harg, Real.exp_neg]
    have he25 : (100 / 12 : ℝ) < Real.exp (5 / 2) := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hsq : Real.exp (5 / 2) ^ 2 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h5 : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      nlinarith [Real.exp_pos (5 / 2)]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

end HolevoHelstrom

/-! ### Theorem `the:Uhlman`: Uhlmann's theorem -/

section Uhlmann

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Theorem `the:Uhlman` (upper bound, `main.tex:368–370`)**: for any two purifications `ψ` and
`η` on `ι × κ`, `‖inner ℂ ψ η‖ ≤ rootFidelity (Tr₂ |ψ⟩⟨ψ|) (Tr₂ |η⟩⟨η|)`. -/
theorem uhlmann_rootFidelity_le [DecidableEq ι] (ψ η : EuclideanSpace ℂ (ι × κ)) :
    ‖inner ℂ ψ η‖ ≤
      rootFidelity (Cslib.Quantum.partialTraceRight (pureState ψ))
        (Cslib.Quantum.partialTraceRight (pureState η)) := by
  classical
  by_cases hz : inner ℂ ψ η = 0
  · rw [hz, norm_zero]; exact rootFidelity_nonneg _ _
  · let z : ℂ := inner ℂ ψ η / (‖inner ℂ ψ η‖ : ℂ)
    have hz_norm : ‖z‖ = 1 := by simp [z, hz]
    have hz_mul : star z * z = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm,
        one_pow, Complex.ofReal_one]
    let U : Matrix κ κ ℂ := z • (1 : Matrix κ κ ℂ)
    have hU : U ∈ unitaryGroup κ ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm z, hz_mul, one_smul]
    have hact : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) = z • ψ := by
      ext ⟨i, k⟩
      change (((1 : Matrix ι ι ℂ) ⊗ₖ (z • (1 : Matrix κ κ ℂ))) *ᵥ ψ.ofLp) (i, k) =
        z * ψ.ofLp (i, k)
      rw [kronecker_smul, one_kronecker_one, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul]
    have hbound := inner_localUnitary_re_le_rootFidelity ψ η U hU
    rw [hact, inner_smul_left] at hbound
    have hval : (starRingEnd ℂ z * inner ℂ ψ η).re = ‖inner ℂ ψ η‖ := by
      dsimp only [z]
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz), Complex.ofReal_re]
    rwa [hval] at hbound

/-- **Theorem `the:Uhlman` (attainment, `main.tex:368–370`)**: if `ψ` purifies `ρ` and `σ` admits
at least one purification on `ι × κ`, then there exists a purification `η` of `σ` attaining
`‖inner ℂ ψ η‖ = rootFidelity ρ σ`. -/
theorem uhlmann_rootFidelity_attained [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    {ψ : EuclideanSpace ℂ (ι × κ)} (hψρ : Cslib.Quantum.partialTraceRight (pureState ψ) = ρ)
    (hσ : ∃ φ : EuclideanSpace ℂ (ι × κ),
      ‖φ‖ = 1 ∧ Cslib.Quantum.partialTraceRight (pureState φ) = σ) :
    ∃ η : EuclideanSpace ℂ (ι × κ),
      ‖η‖ = 1 ∧ Cslib.Quantum.partialTraceRight (pureState η) = σ ∧
        ‖inner ℂ ψ η‖ = rootFidelity ρ σ := by
  classical
  obtain ⟨φ, hφ_norm, hφσ⟩ := hσ
  obtain ⟨U, hU, hinner⟩ := exists_localUnitary_inner_eq_rootFidelity φ ψ
  let η : EuclideanSpace ℂ (ι × κ) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ φ.ofLp)
  have hU_star : Uᴴ * U = 1 := by
    simpa only [← star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have h1U : (1 : Matrix ι ι ℂ) ⊗ₖ U ∈ unitaryGroup (ι × κ) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hU_star, one_kronecker_one]
  have hη_norm : ‖η‖ = 1 := by
    have hnorm_eq := (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp h1U φ
    exact hnorm_eq.trans hφ_norm
  have hησ : Cslib.Quantum.partialTraceRight (pureState η) = σ := by
    rw [← hφσ, partialTraceRight_pureState_eq_coefficients,
      partialTraceRight_pureState_eq_coefficients, coefficients_one_kronecker, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ]
    have hUU : Uᵀ * Uᵀᴴ = 1 := by
      ext i j
      have h := congrFun (congrFun hU_star j) i
      simpa [Matrix.mul_apply, mul_comm, Matrix.one_apply, eq_comm] using h
    rw [hUU, Matrix.one_mul]
  refine ⟨η, hη_norm, hησ, ?_⟩
  rw [← norm_inner_symm]
  change ‖inner ℂ η ψ‖ = rootFidelity ρ σ
  rw [hinner, hφσ, hψρ, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg σ ρ)]
  exact rootFidelity_comm σ ρ

/-- Squared-fidelity form of Uhlmann's theorem (`main.tex:218, 368–370`). -/
theorem uhlmann_fidelity_attained [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    {ψ : EuclideanSpace ℂ (ι × κ)} (hψρ : Cslib.Quantum.partialTraceRight (pureState ψ) = ρ)
    (hσ : ∃ φ : EuclideanSpace ℂ (ι × κ),
      ‖φ‖ = 1 ∧ Cslib.Quantum.partialTraceRight (pureState φ) = σ) :
    ∃ η : EuclideanSpace ℂ (ι × κ),
      ‖η‖ = 1 ∧ Cslib.Quantum.partialTraceRight (pureState η) = σ ∧
        ‖inner ℂ ψ η‖ ^ 2 = fidelity ρ σ := by
  obtain ⟨η, h1, h2, h3⟩ := uhlmann_rootFidelity_attained hψρ hσ
  exact ⟨η, h1, h2, by rw [h3, fidelity_eq_rootFidelity_sq]⟩

/-- Every density matrix `σ` on `ℂ^ι` admits a purification on `ℂ^{ι × κ}` whenever
`Fintype.card ι ≤ Fintype.card κ`. -/
theorem exists_purification_of_card_le (hcard : Fintype.card ι ≤ Fintype.card κ)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    ∃ φ : EuclideanSpace ℂ (ι × κ),
      ‖φ‖ = 1 ∧ Cslib.Quantum.partialTraceRight (pureState φ) = σ := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let hH := hσ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  let φ : EuclideanSpace ℂ (ι × κ) := WithLp.toLp 2 fun p : ι × κ =>
    ∑ i : ι, if p.2 = f i then (Real.sqrt (lam i) : ℂ) * U p.1 i else 0
  have htr : Cslib.Quantum.partialTraceRight (pureState φ) = σ := by
    ext a b
    rw [Cslib.Quantum.partialTraceRight_apply]
    have hcoeff : ∀ (x : ι) (k : κ),
        φ.ofLp (x, k) = ∑ i : ι, if k = f i then (Real.sqrt (lam i) : ℂ) * U x i else 0 :=
      fun _ _ => rfl
    have hsum : ∑ k : κ, φ.ofLp (a, k) * star (φ.ofLp (b, k)) =
        ∑ i : ι, (lam i : ℂ) * (U a i * star (U b i)) := by
      simp_rw [hcoeff]
      calc
        ∑ k : κ, (∑ i : ι, if k = f i then (Real.sqrt (lam i) : ℂ) * U a i else 0) *
            star (∑ j : ι, if k = f j then (Real.sqrt (lam j) : ℂ) * U b j else 0)
          = ∑ i : ι, ∑ j : ι, ∑ k : κ,
              (if k = f i then (Real.sqrt (lam i) : ℂ) * U a i else 0) *
                (if k = f j then (Real.sqrt (lam j) : ℂ) * star (U b j) else 0) := by
            simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            by_cases hkj : k = f j <;> simp [hkj, mul_comm]
        _ = ∑ i : ι, (lam i : ℂ) * (U a i * star (U b i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single (f i)]
              · simp only [↓reduceIte]
                have hsq : (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.posSemidef.eigenvalues_nonneg i)]
                calc
                  (Real.sqrt (lam i) : ℂ) * U a i * ((Real.sqrt (lam i) : ℂ) * star (U b i))
                    = ((Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ)) * (U a i * star (U b i))
                      :=
                      by ring
                  _ = (lam i : ℂ) * (U a i * star (U b i)) := by rw [hsq]
              · intro k _ hki; simp [hki]
              · intro hk; exact absurd (Finset.mem_univ (f i)) hk
            · intro j _ hji
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hki : k = f i
              · simp [hki, hji.symm]
              · simp [hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [pureState_apply]
    rw [hsum]
    conv_rhs => rw [hH.spectral_theorem]
    change _ = (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) a b
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnorm : ‖φ‖ = 1 := by
    have htr1 : (pureState φ).trace = 1 := by
      rw [← Cslib.Quantum.trace_partialTraceRight, htr, hσ.trace_eq_one]
    rw [trace_pureState] at htr1
    have hsq : ‖φ‖ ^ 2 = 1 := by exact_mod_cast htr1
    nlinarith [norm_nonneg φ]
  exact ⟨φ, hnorm, htr⟩

end Uhlmann

/-! ### Lemma `lem:Fannes`: Sharp Fannes–Audenaert inequality and literal Eq. (2) counterexample -/

section FannesAudenaert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Classical Fannes–Audenaert inequality in nats for discrete probability vectors `p, q` on
`Fin d` (`2 ≤ d`). -/
theorem classical_fannes_audenaert {d : ℕ} (hd : 2 ≤ d) (p q : Fin d → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    |(∑ i, Real.negMulLog (p i)) - ∑ i, Real.negMulLog (q i)| ≤
      ((1 / 2 : ℝ) * ∑ i, |p i - q i|) * Real.log (d - 1 : ℕ) +
        Real.binEntropy ((1 / 2 : ℝ) * ∑ i, |p i - q i|) := by
  have hone : ∀ (p q : Fin d → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      (∑ i, Real.negMulLog (p i)) - ∑ i, Real.negMulLog (q i) ≤
        ((1 / 2 : ℝ) * ∑ i, |p i - q i|) * Real.log (d - 1 : ℕ) +
          Real.binEntropy ((1 / 2 : ℝ) * ∑ i, |p i - q i|) := by
    intro p q hp0 hp1 hq0 hq1
    let m : Fin d → ℝ := fun i => min (p i) (q i)
    let a : Fin d → ℝ := fun i => p i - m i
    let b : Fin d → ℝ := fun i => q i - m i
    let T : ℝ := (1 / 2 : ℝ) * ∑ i, |p i - q i|
    have hm0 : ∀ i, 0 ≤ m i := fun i => le_min (hp0 i) (hq0 i)
    have ha0 : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (min_le_left _ _)
    have hb0 : ∀ i, 0 ≤ b i := fun i => sub_nonneg.mpr (min_le_right _ _)
    have hq_le1 : ∀ i, q i ≤ 1 := fun i => by
      rw [← hq1]; exact Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i)
    have hab_abs : ∀ i, a i + b i = |p i - q i| := fun i => by
      dsimp only [a, b, m]
      rcases le_total (p i) (q i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have ha_sub_b : ∑ i, a i = ∑ i, b i := by
      have h1 : ∑ i, (a i - b i) = 0 := by
        calc
          ∑ i, (a i - b i) = ∑ i, (p i - q i) := Finset.sum_congr rfl fun i _ => by
            dsimp only [a, b]; ring
          _ = (∑ i, p i) - ∑ i, q i := Finset.sum_sub_distrib _ _
          _ = 0 := by rw [hp1, hq1, sub_self]
      rwa [Finset.sum_sub_distrib, sub_eq_zero] at h1
    have hsum_a : ∑ i, a i = T := by
      have hsum_ab : ∑ i, a i + ∑ i, b i = ∑ i, |p i - q i| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hab_abs i
      dsimp only [T]; linarith
    have hsum_m : ∑ i, m i = 1 - T := by
      have hmp : ∑ i, m i + ∑ i, a i = ∑ i, p i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring
      linarith
    have hT0 : 0 ≤ T := by rw [← hsum_a]; exact Finset.sum_nonneg fun i _ => ha0 i
    have hT1 : T ≤ 1 := by
      have hm_nn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm0 i
      linarith
    have hpart1 : (∑ i, Real.negMulLog (p i)) - ∑ i, Real.negMulLog (m i) ≤
        T * Real.log (d - 1 : ℕ) + Real.negMulLog T := by
      have hsubadd : ∀ i, Real.negMulLog (p i) - Real.negMulLog (m i) ≤ Real.negMulLog (a i) := by
        intro i
        have hp_eq : p i = m i + a i := by dsimp only [a]; ring
        rw [hp_eq]
        rcases (hm0 i).eq_or_lt with hmi | hmi
        · rw [← hmi, zero_add, Real.negMulLog_zero, sub_zero]
        · rcases (ha0 i).eq_or_lt with hai | hai
          · rw [← hai, add_zero, Real.negMulLog_zero, sub_self]
          · simp only [Real.negMulLog]
            have h1 : Real.log (m i) ≤ Real.log (m i + a i) :=
              Real.log_le_log hmi (by linarith)
            have h2 : Real.log (a i) ≤ Real.log (m i + a i) :=
              Real.log_le_log hai (by linarith)
            nlinarith
      have hstep1 : (∑ i, Real.negMulLog (p i)) - ∑ i, Real.negMulLog (m i) ≤
          ∑ i, Real.negMulLog (a i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => hsubadd i
      refine hstep1.trans ?_
      rcases hT0.eq_or_lt with hT | hT
      · have ha_zero : ∀ i, a i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha0 j)).mp (hsum_a.trans hT.symm)
            i (Finset.mem_univ i)
        simp [ha_zero, ← hT]
      · let S : Finset (Fin d) := Finset.univ.filter fun i => 0 < a i
        have hS_lt : S.card ≤ d - 1 := by
          have hnot_all : ∃ j : Fin d, ¬(0 < a j) := by
            by_contra hall; push Not at hall
            have hlt : ∀ i : Fin d, q i < p i := fun i => by
              have hi := hall i
              dsimp only [a, m] at hi
              rcases le_total (p i) (q i) with h | h
              · rw [min_eq_left h] at hi; linarith
              · rw [min_eq_right h] at hi; linarith
            have hsum_lt : ∑ i : Fin d, q i < ∑ i : Fin d, p i :=
              Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
                fun i _ => hlt i
            linarith
          obtain ⟨j, hj⟩ := hnot_all
          have hsub : S ⊆ Finset.univ.erase j := by
            intro i hi
            rw [Finset.mem_erase]
            refine ⟨fun hij => hj (hij ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩
          have hcard := Finset.card_le_card hsub
          simpa [Finset.card_erase_of_mem] using hcard
        have hsum_S : ∑ i ∈ S, a i = T := by
          rw [← hsum_a]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact le_antisymm hi (ha0 i)
        have hsum_nml_S : ∑ i, Real.negMulLog (a i) = ∑ i ∈ S, Real.negMulLog (a i) := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            rw [le_antisymm hi (ha0 i), Real.negMulLog_zero]
        rw [hsum_nml_S]
        have hS_pos : 0 < S.card := by
          by_contra h0
          rw [not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
          rw [h0, Finset.sum_empty] at hsum_S
          linarith
        have hgibbs : ∑ i ∈ S, a i * Real.log (T / a i) ≤ T * Real.log S.card := by
          have hS_posR : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
          have hterm : ∀ i ∈ S,
              a i * Real.log (T / (a i * S.card)) ≤ T / S.card - a i := by
            intro i hi
            have hai : 0 < a i := (Finset.mem_filter.mp hi).2
            have hlog := Real.log_le_sub_one_of_pos (div_pos hT (mul_pos hai hS_posR))
            have hmul := mul_le_mul_of_nonneg_left hlog hai.le
            have hsimp : a i * (T / (a i * S.card) - 1) = T / S.card - a i := by
              field_simp [hai.ne', hS_posR.ne']
            linarith
          have hsum_le := Finset.sum_le_sum hterm
          have hrhs : ∑ _i ∈ S, (T / (S.card : ℝ)) - ∑ i ∈ S, a i = 0 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_posR.ne', hsum_S, sub_self]
          rw [Finset.sum_sub_distrib] at hsum_le
          have hsplit : ∑ i ∈ S, a i * Real.log (T / (a i * S.card)) =
              (∑ i ∈ S, a i * Real.log (T / a i)) - T * Real.log S.card := by
            have h1 : ∀ i ∈ S, a i * Real.log (T / (a i * S.card)) =
                a i * Real.log (T / a i) - a i * Real.log S.card := by
              intro i hi
              have hai : 0 < a i := (Finset.mem_filter.mp hi).2
              rw [div_mul_eq_div_div,
                Real.log_div (div_pos hT hai).ne' hS_posR.ne']
              ring
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_S]
          linarith
        have hrew : ∑ i ∈ S, Real.negMulLog (a i) =
            (∑ i ∈ S, a i * Real.log (T / a i)) + Real.negMulLog T := by
          have h1 : ∀ i ∈ S, Real.negMulLog (a i) =
              a i * Real.log (T / a i) - a i * Real.log T := by
            intro i hi
            have hai : 0 < a i := (Finset.mem_filter.mp hi).2
            simp only [Real.negMulLog]
            rw [Real.log_div hT.ne' hai.ne']; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_S]
          simp only [Real.negMulLog]; ring
        have hlog_card : Real.log S.card ≤ Real.log (d - 1 : ℕ) :=
          Real.log_le_log (Nat.cast_pos.mpr hS_pos) (Nat.cast_le.mpr hS_lt)
        nlinarith
    have hpart2 : (∑ i, Real.negMulLog (m i)) - ∑ i, Real.negMulLog (q i) ≤
        Real.negMulLog (1 - T) := by
      rcases (sub_nonneg.mpr hT1).eq_or_lt with h1T | h1T
      · have hm_zero : ∀ i, m i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm0 j)).mp (hsum_m.trans h1T.symm)
            i (Finset.mem_univ i)
        have hq_nml : 0 ≤ ∑ i, Real.negMulLog (q i) :=
          Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hq0 i) (hq_le1 i)
        simp [hm_zero, ← h1T]
        linarith
      · let M : Finset (Fin d) := Finset.univ.filter fun i => 0 < m i
        have hsum_M : ∑ i ∈ M, m i = 1 - T := by
          rw [← hsum_m]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact le_antisymm hi (hm0 i)
        have hstep : ∀ i : Fin d, Real.negMulLog (m i) - Real.negMulLog (q i) ≤
            if 0 < m i then m i * Real.log (q i / m i) else 0 := by
          intro i
          by_cases hmi : 0 < m i
          · simp only [hmi, ↓reduceIte]
            have hqi : 0 < q i := hmi.trans_le (min_le_right _ _)
            have hqlog : Real.log (q i) ≤ 0 := Real.log_nonpos (hq0 i) (hq_le1 i)
            have hmi_le : m i ≤ q i := min_le_right _ _
            simp only [Real.negMulLog]
            rw [Real.log_div hqi.ne' hmi.ne']
            nlinarith
          · simp only [hmi, ↓reduceIte]
            have hm0i : m i = 0 := le_antisymm (not_lt.mp hmi) (hm0 i)
            rw [hm0i, Real.negMulLog_zero, zero_sub, neg_nonpos]
            exact Real.negMulLog_nonneg (hq0 i) (hq_le1 i)
        have hsum1 : (∑ i, Real.negMulLog (m i)) - ∑ i, Real.negMulLog (q i) ≤
            ∑ i ∈ M, m i * Real.log (q i / m i) := by
          rw [← Finset.sum_sub_distrib]
          calc
            ∑ i, (Real.negMulLog (m i) - Real.negMulLog (q i))
              ≤ ∑ i, (if 0 < m i then m i * Real.log (q i / m i) else 0) :=
                Finset.sum_le_sum fun i _ => hstep i
            _ = ∑ i ∈ M, m i * Real.log (q i / m i) := by rw [Finset.sum_filter]
        refine hsum1.trans ?_
        have hterm : ∀ i ∈ M,
            m i * Real.log ((1 - T) * (q i / m i)) ≤ (1 - T) * q i - m i := by
          intro i hi
          have hmi : 0 < m i := (Finset.mem_filter.mp hi).2
          have hqi : 0 < q i := hmi.trans_le (min_le_right _ _)
          have hlog := Real.log_le_sub_one_of_pos (mul_pos h1T (div_pos hqi hmi))
          have hmul := mul_le_mul_of_nonneg_left hlog hmi.le
          have hsimp : m i * ((1 - T) * (q i / m i) - 1) = (1 - T) * q i - m i := by
            field_simp [hmi.ne']
          linarith
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_M] at hsum_le
        have hqM : ∑ i ∈ M, q i ≤ 1 := by
          rw [← hq1]
          exact Finset.sum_le_univ_sum_of_nonneg hq0
        have hsplit : ∑ i ∈ M, m i * Real.log ((1 - T) * (q i / m i)) =
            (1 - T) * Real.log (1 - T) + ∑ i ∈ M, m i * Real.log (q i / m i) := by
          have h1 : ∀ i ∈ M, m i * Real.log ((1 - T) * (q i / m i)) =
              m i * Real.log (1 - T) + m i * Real.log (q i / m i) := by
            intro i hi
            have hmi : 0 < m i := (Finset.mem_filter.mp hi).2
            have hqi : 0 < q i := hmi.trans_le (min_le_right _ _)
            rw [Real.log_mul h1T.ne' (div_pos hqi hmi).ne']; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_M]
        simp only [Real.negMulLog]
        nlinarith
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    dsimp only [T] at hpart1 hpart2
    linarith
  rw [abs_le]
  refine ⟨?_, hone p q hp0 hp1 hq0 hq1⟩
  have hsym := hone q p hq0 hq1 hp0 hp1
  have habs : (∑ i, |q i - p i|) = ∑ i, |p i - q i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm (q i) (p i)
  rw [habs] at hsym
  linarith

private theorem eigenvalues_apply_equivOfCardEq
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i) =
      hA.eigenvalues₀ i := by
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

private theorem posSemidef_eigenvalues₀_nonneg
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    0 ≤ hA.isHermitian.eigenvalues₀ i := by
  simpa only [eigenvalues_apply_equivOfCardEq hA.isHermitian] using
    hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i)

/-- Sorted eigenvalue `ℓ₁`-distance is at most the trace distance:
`(1 / 2) * ∑ k, |λ_k(ρ) - λ_k(σ)| ≤ traceDistance ρ σ`. -/
theorem half_sum_abs_eigenvalues₀_sub_le_traceDistance {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 / 2 : ℝ) * ∑ k : Fin (Fintype.card ι),
        |hρ.posSemidef.isHermitian.eigenvalues₀ k -
          hσ.posSemidef.isHermitian.eigenvalues₀ k| ≤
      traceDistance ρ σ := by
  let Δ := ρ - σ
  have hΔ : Δ.IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hΔ.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  let e := hΔ.eigenvalues
  let P : Matrix ι ι ℂ := U * diagonal (fun i => ((max (e i) 0 : ℝ) : ℂ)) * Uᴴ
  let Q : Matrix ι ι ℂ := U * diagonal (fun i => ((max (-e i) 0 : ℝ) : ℂ)) * Uᴴ
  have hP : P.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i =>
      by exact_mod_cast le_max_right (e i) 0).mul_mul_conjTranspose_same U
  have hQ : Q.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i =>
      by exact_mod_cast le_max_right (-e i) 0).mul_mul_conjTranspose_same U
  have hPQ_sub : P - Q = Δ := by
    dsimp only [P, Q]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hdiag : (diagonal fun i => ((max (e i) 0 : ℝ) : ℂ)) -
        (diagonal fun i => ((max (-e i) 0 : ℝ) : ℂ)) =
        diagonal fun i => (e i : ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.sub_apply, diagonal_apply_eq, ← Complex.ofReal_sub]
        congr 1
        rcases le_total (e i) 0 with hi | hi
        · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
      · simp [h]
    rw [hdiag]
    exact hΔ.spectral_theorem.symm
  have htrQ : Q.trace.re = traceDistance ρ σ := by
    have htr_sub : P.trace.re - Q.trace.re = 0 := by
      have h1 := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) hPQ_sub
      simp only [Δ, trace_sub, Complex.sub_re, hρ.trace_eq_one, hσ.trace_eq_one, sub_self] at h1
      exact h1
    have htr_add : P.trace.re + Q.trace.re = Δ.traceNorm := by
      have hPQ_add : P + Q = U * diagonal (fun i => ((|e i| : ℝ) : ℂ)) * Uᴴ := by
        dsimp only [P, Q]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.add_apply, diagonal_apply_eq, ← Complex.ofReal_add]
          congr 1
          rcases le_total (e i) 0 with hi | hi
          · rw [max_eq_right hi, max_eq_left (by linarith), abs_of_nonpos hi]; ring
          · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi]; ring
        · simp [h]
      have h1 := congrArg (fun M : Matrix ι ι ℂ => M.trace.re) hPQ_add
      rw [trace_add, Complex.add_re] at h1
      have h2 : (U * diagonal (fun i => ((|e i| : ℝ) : ℂ)) * Uᴴ).trace.re =
          ∑ i : ι, |e i| := by
        rw [trace_mul_cycle, hU_star, Matrix.one_mul, trace_diagonal, Complex.re_sum]
        simp only [Complex.ofReal_re]
      rw [h1, h2, hΔ.traceNorm_eq_sum_abs_eigenvalues]
    rw [traceDistance]
    linarith
  let X := ρ + Q
  have hX : X.PosSemidef := hρ.posSemidef.add hQ
  have hX_eq : X = σ + P := by
    dsimp only [X]
    have hPQ_sub' : P - Q = ρ - σ := hPQ_sub
    calc ρ + Q = σ + (ρ - σ) + Q := by abel
      _ = σ + (P - Q) + Q := by rw [← hPQ_sub']
      _ = σ + P := by abel
  have hmono : ∀ {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      (B - A).PosSemidef → ∀ k : Fin (Fintype.card ι), hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
    intro A B hA hB hBA k
    simp only [Matrix.IsHermitian.eigenvalues₀]
    refine LinearMap.IsSymmetric.eigenvalue_mono (isSymmetric_toEuclideanLin_iff.mpr hA)
      (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x => ?_) k
    have hnn := (Complex.nonneg_iff.mp (hBA.dotProduct_mulVec_nonneg x.ofLp)).1
    have hinner : ∀ M : Matrix ι ι ℂ,
        RCLike.re (inner ℂ (toEuclideanLin M x) x) = (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re := by
      intro M
      rw [← inner_conj_symm, RCLike.conj_re]
      change ((M *ᵥ x.ofLp) ⬝ᵥ star x.ofLp).re = (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re
      rw [dotProduct_comm]
    rw [hinner A, hinner B]
    have hsub : (star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp)).re =
        (star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)).re - (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  have hle_max : ∀ k : Fin (Fintype.card ι),
      max (hρ.posSemidef.isHermitian.eigenvalues₀ k) (hσ.posSemidef.isHermitian.eigenvalues₀ k) ≤
        hX.isHermitian.eigenvalues₀ k := fun k =>
    max_le
      (hmono hρ.posSemidef.isHermitian hX.isHermitian (by simpa [X] using hQ) k)
      (hmono hσ.posSemidef.isHermitian hX.isHermitian (by simpa [hX_eq] using hP) k)
  have hsum_eig : ∀ {A : Matrix ι ι ℂ} (hA : A.IsHermitian),
      ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k = A.trace.re := by
    intro A hA
    have hre := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
    rw [hre]
    let ecard := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    rw [← ecard.sum_comp]
    exact Finset.sum_congr rfl fun k _ => (eigenvalues_apply_equivOfCardEq hA k).symm
  have hsum_X : ∑ k : Fin (Fintype.card ι), hX.isHermitian.eigenvalues₀ k =
      1 + traceDistance ρ σ := by
    rw [hsum_eig hX.isHermitian]
    simp only [X, trace_add, Complex.add_re, hρ.trace_eq_one, Complex.one_re, htrQ]
  have hsum_ρ : ∑ k : Fin (Fintype.card ι), hρ.posSemidef.isHermitian.eigenvalues₀ k = 1 := by
    rw [hsum_eig, hρ.trace_eq_one, Complex.one_re]
  have hsum_σ : ∑ k : Fin (Fintype.card ι), hσ.posSemidef.isHermitian.eigenvalues₀ k = 1 := by
    rw [hsum_eig, hσ.trace_eq_one, Complex.one_re]
  have habs_eq : ∀ a b : ℝ, |a - b| = 2 * max a b - a - b := fun a b => by
    rcases le_total a b with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  calc
    (1 / 2 : ℝ) * ∑ k, |hρ.posSemidef.isHermitian.eigenvalues₀ k -
        hσ.posSemidef.isHermitian.eigenvalues₀ k|
      = (∑ k, max (hρ.posSemidef.isHermitian.eigenvalues₀ k)
          (hσ.posSemidef.isHermitian.eigenvalues₀ k)) - 1 := by
        simp_rw [habs_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ρ, hsum_σ]; ring
    _ ≤ (∑ k, hX.isHermitian.eigenvalues₀ k) - 1 :=
        sub_le_sub_right (Finset.sum_le_sum fun k _ => hle_max k) 1
    _ = traceDistance ρ σ := by rw [hsum_X]; ring

private theorem exists_eigenvalue₀_le_one_sub_traceDistance [Nonempty ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ∃ k : Fin (Fintype.card ι),
      hρ.posSemidef.isHermitian.eigenvalues₀ k ≤ 1 - traceDistance ρ σ := by
  let Δ := σ - ρ
  have hΔ : Δ.IsHermitian := hσ.posSemidef.isHermitian.sub hρ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hΔ.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hΔ.eigenvectorUnitary
  let e := hΔ.eigenvalues
  let P : Matrix ι ι ℂ := U * diagonal (fun i => if 0 < e i then (1 : ℂ) else 0) * Uᴴ
  have hP_le : (1 - P).PosSemidef := by
    have hD : (diagonal fun i : ι => if 0 < e i then (0 : ℂ) else 1).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> norm_num
    have hEq : 1 - P = U * diagonal (fun i : ι => if 0 < e i then (0 : ℂ) else 1) * Uᴴ := by
      dsimp only [P]
      have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
        rw [Matrix.mul_one, hU_mul]
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases h : i = j
      · subst h; by_cases he : 0 < e i <;> simp [he]
      · simp [h]
    rw [hEq]
    exact hD.mul_mul_conjTranspose_same U
  have htrP_Δ : (P * Δ).trace.re = traceDistance ρ σ := by
    have hΔ_eq : Δ = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
      simpa only [U, e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hΔ.spectral_theorem
    have hPΔ : (P * Δ).trace.re = ∑ i : ι, max (e i) 0 := by
      rw [hΔ_eq]
      dsimp only [P]
      have hmul : (U * diagonal (fun i => if 0 < e i then (1 : ℂ) else 0) * Uᴴ) *
          (U * diagonal (fun i => (e i : ℂ)) * Uᴴ) =
          U * (diagonal (fun i => if 0 < e i then (1 : ℂ) else 0) *
            diagonal (fun i => (e i : ℂ))) * Uᴴ := by
        calc
          U * diagonal (fun i => if 0 < e i then (1 : ℂ) else 0) * Uᴴ *
              (U * diagonal (fun i => (e i : ℂ)) * Uᴴ)
            = U * diagonal (fun i => if 0 < e i then (1 : ℂ) else 0) * (Uᴴ * U) *
                diagonal (fun i => (e i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun i => if 0 < e i then (1 : ℂ) else 0) *
                diagonal (fun i => (e i : ℂ))) * Uᴴ := by
                rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmul, trace_mul_cycle, hU_star, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases he : 0 < e i
      · simp [he, max_eq_left he.le]
      · simp [he, max_eq_right (not_lt.mp he)]
    have hsum_e : ∑ i : ι, e i = 0 := by
      have h1 := congrArg Complex.re hΔ.trace_eq_sum_eigenvalues
      simp only [Δ, trace_sub, hσ.trace_eq_one, hρ.trace_eq_one, sub_self, Complex.zero_re,
        Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
      exact h1.symm
    have hsum_abs : ∑ i : ι, |e i| = (σ - ρ).traceNorm := hΔ.traceNorm_eq_sum_abs_eigenvalues.symm
    have hmax : ∀ x : ℝ, 2 * max x 0 = |x| + x := fun x => by
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, abs_of_nonpos hx]; ring
      · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    have h2 : 2 * (P * Δ).trace.re = (σ - ρ).traceNorm := by
      rw [hPΔ, Finset.mul_sum]
      simp_rw [hmax, Finset.sum_add_distrib, hsum_abs, hsum_e, add_zero]
    rw [traceDistance_comm, traceDistance]
    linarith
  rcases (traceDistance_nonneg ρ σ).eq_or_lt with hδ0 | hδpos
  · refine ⟨⟨0, Fintype.card_pos⟩, ?_⟩
    rw [← hδ0, sub_zero]
    have htr : ∑ k : Fin (Fintype.card ι), hρ.posSemidef.isHermitian.eigenvalues₀ k = 1 := by
      have h1 := congrArg Complex.re hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      simp only [hρ.trace_eq_one, Complex.one_re, Complex.re_sum,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
      let ecard := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      rw [← h1.symm, ← ecard.sum_comp]
      exact Finset.sum_congr rfl fun k _ =>
        (eigenvalues_apply_equivOfCardEq hρ.posSemidef.isHermitian k).symm
    rw [← htr]
    exact Finset.single_le_sum (fun j _ => posSemidef_eigenvalues₀_nonneg hρ.posSemidef j)
      (Finset.mem_univ _)
  · have hex : ∃ i₀ : ι, 0 < e i₀ := by
      by_contra hall; push Not at hall
      have hP0 : P = 0 := by
        dsimp only [P]
        have hD0 : (diagonal fun i : ι => if 0 < e i then (1 : ℂ) else 0) = 0 := by
          ext i j; by_cases h : i = j
          · subst h; simp [not_lt.mpr (hall i)]
          · simp [h]
        rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hP0, Matrix.zero_mul, trace_zero, Complex.zero_re] at htrP_Δ
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hPσ_le : (P * σ).trace.re ≤ 1 := by
      have hnn := (Complex.nonneg_iff.mp (hP_le.trace_mul_nonneg hσ.posSemidef)).1
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσ.trace_eq_one,
        Complex.one_re] at hnn
      linarith
    have hPρ_le : (P * ρ).trace.re ≤ 1 - traceDistance ρ σ := by
      rw [← htrP_Δ]
      simp only [Δ, Matrix.mul_sub, trace_sub, Complex.sub_re]
      linarith
    let v : ι → ℂ := fun a => U a i₀
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have hU1 : (Uᴴ * U) i₀ i₀ = 1 := by rw [hU_star]; simp
      simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, v] using hU1
    have hv_le_Pρ : (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ (P * ρ).trace.re := by
      have hPρ_sum : (P * ρ).trace.re =
          ∑ i : ι, if 0 < e i then (star (fun a => U a i) ⬝ᵥ (ρ *ᵥ (fun a => U a i))).re
            else 0 := by
        have hcyc : (P * ρ).trace =
            (diagonal (fun i : ι => if 0 < e i then (1 : ℂ) else 0) * (Uᴴ * ρ * U)).trace := by
          dsimp only [P]
          rw [Matrix.mul_assoc (U * _), trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            Matrix.mul_assoc Uᴴ ρ U]
          rw [trace_mul_cycle]
          simp only [Matrix.mul_assoc]
        rw [hcyc, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.diag_apply, diagonal_mul]
        split_ifs
        · simp only [one_mul]
          congr 1
          simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · simp
      rw [hPρ_sum]
      have hle_s := Finset.single_le_sum
        (f := fun i : ι =>
          if 0 < e i then (star (fun a => U a i) ⬝ᵥ (ρ *ᵥ (fun a => U a i))).re else 0)
        (fun i _ => by
          split_ifs
          · exact (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg _)).1
          · exact le_rfl)
        (Finset.mem_univ i₀)
      simpa [hi₀, v] using hle_s
    let kmin : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    refine ⟨kmin, ?_⟩
    have hmin_le : hρ.posSemidef.isHermitian.eigenvalues₀ kmin ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re := by
      let hH := hρ.posSemidef.isHermitian
      let V : Matrix ι ι ℂ := hH.eigenvectorUnitary
      have hV_mul : V * Vᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      let w : ι → ℂ := Vᴴ *ᵥ v
      have hw_sum : ∑ j : ι, ‖w j‖ ^ 2 = 1 := by
        have h1 : star w ⬝ᵥ w = 1 := by
          dsimp only [w]
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose,
            hV_mul, vecMul_one, hv_norm]
        have h2 := congrArg Complex.re h1
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h2
        exact h2
      have hray : (star v ⬝ᵥ (ρ *ᵥ v)).re = ∑ j : ι, hH.eigenvalues j * ‖w j‖ ^ 2 := by
        have hρ_eq : ρ = V * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Vᴴ := by
          simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
            Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
        have hEq : star v ⬝ᵥ (ρ *ᵥ v) =
            star w ⬝ᵥ (diagonal (fun j => (hH.eigenvalues j : ℂ)) *ᵥ w) := by
          conv_lhs => rw [hρ_eq]
          dsimp only [w]
          rw [Matrix.mul_assoc V, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            star_mulVec, conjTranspose_conjTranspose]
        rw [hEq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.star_apply, mulVec_diagonal]
        rw [show star (w j) * ((hH.eigenvalues j : ℂ) * w j) =
            (hH.eigenvalues j : ℂ) * (star (w j) * w j) by ring,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hray]
      have hle_j : ∀ j : ι, hH.eigenvalues₀ kmin ≤ hH.eigenvalues j := by
        intro j
        let ecard := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
        have hj : hH.eigenvalues j = hH.eigenvalues₀ (ecard.symm j) := by
          simpa [ecard] using eigenvalues_apply_equivOfCardEq hH (ecard.symm j)
        rw [hj]
        have hklt : (ecard.symm j : ℕ) < Fintype.card ι := (ecard.symm j).isLt
        exact hH.eigenvalues₀_antitone (show (ecard.symm j : ℕ) ≤ kmin.val by
          dsimp only [kmin]; omega)
      calc
        hH.eigenvalues₀ kmin = hH.eigenvalues₀ kmin * ∑ j : ι, ‖w j‖ ^ 2 := by rw [hw_sum, mul_one]
        _ = ∑ j : ι, hH.eigenvalues₀ kmin * ‖w j‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j : ι, hH.eigenvalues j * ‖w j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle_j j) (sq_nonneg _)
    linarith

/-- **Sharp Fannes–Audenaert inequality in nats** (Audenaert 2007; sharp repair of Lemma
`lem:Fannes`, `main.tex:372–379`): for density matrices `ρ, σ` on `ℂ^ι` with `2 ≤ |ι|`,
`|S_nat(ρ) - S_nat(σ)| ≤ Δ(ρ, σ) * log (|ι| - 1) + Real.binEntropy (Δ(ρ, σ))`. -/
theorem fannes_audenaert_nats (hcard : 2 ≤ Fintype.card ι) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      traceDistance ρ σ * Real.log (Fintype.card ι - 1 : ℕ) +
        Real.binEntropy (traceDistance ρ σ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let d := Fintype.card ι
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hqary : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.qaryEntropy d t =
      t * Real.log (d - 1 : ℕ) + Real.binEntropy t := by
    let g : ℝ → ℝ := fun t => Real.qaryEntropy d t - (t * Real.log (d - 1 : ℕ) + Real.binEntropy t)
    have hg0 : g 0 = 0 := by
      simp [g]
    have hg_cont : Continuous g :=
      Real.qaryEntropy_continuous.sub
        ((continuous_id.mul continuous_const).add Real.binEntropy_continuous)
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
      intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hx1 : x ≠ 1 := hx.2.ne
      have h1 := Real.hasDerivAt_qaryEntropy (q := d) hx0 hx1
      have h2 : HasDerivAt (fun t : ℝ => t * Real.log (d - 1 : ℕ)) (Real.log (d - 1 : ℕ)) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.log (d - 1 : ℕ))
      have h3 := Real.hasDerivAt_binEntropy hx0 hx1
      have hsub := h1.sub (h2.add h3)
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      convert hsub using 1
      rw [hd_cast]; ring
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · linarith [hg0]
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ht_pos hg_cont.continuousOn
        (fun x hx =>
          (hg_deriv x ⟨hx.1, hx.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
      have hc0 : deriv g c = 0 := (hg_deriv c ⟨hc.1, hc.2.trans_le ht.2⟩).deriv
      rw [hc0, hg0, sub_zero, sub_zero] at hslope
      have hgt : g t = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne'
      dsimp only [g] at hgt
      linarith
  let δ := traceDistance ρ σ
  have hδ0 : 0 ≤ δ := traceDistance_nonneg ρ σ
  have hδ1 : δ ≤ 1 := traceDistance_le_one hρ hσ
  rw [← hqary δ ⟨hδ0, hδ1⟩]
  have heig_sum : ∀ {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A),
      ∑ k : Fin d, hA.posSemidef.isHermitian.eigenvalues₀ k = 1 := by
    intro A hA
    have h1 := congrArg Complex.re hA.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    simp only [hA.trace_eq_one, Complex.one_re, Complex.re_sum,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
    let ecard := Fintype.equivOfCardEq (Fintype.card_fin d)
    rw [← h1.symm, ← ecard.sum_comp]
    exact Finset.sum_congr rfl fun k _ =>
      (eigenvalues_apply_equivOfCardEq hA.posSemidef.isHermitian k).symm
  have hent_eq : ∀ {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A),
      A.vonNeumannEntropy =
        ∑ k : Fin d, Real.negMulLog (hA.posSemidef.isHermitian.eigenvalues₀ k) := by
    intro A hA
    rw [hA.posSemidef.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
    let ecard := Fintype.equivOfCardEq (Fintype.card_fin d)
    rw [← ecard.sum_comp]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg Real.negMulLog (eigenvalues_apply_equivOfCardEq hA.posSemidef.isHermitian k)
  by_cases hreg : δ ≤ 1 - 1 / (d : ℝ)
  · let T := (1 / 2 : ℝ) * ∑ k : Fin d,
      |hρ.posSemidef.isHermitian.eigenvalues₀ k - hσ.posSemidef.isHermitian.eigenvalues₀ k|
    have hT0 : 0 ≤ T := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hT_le_δ : T ≤ δ := half_sum_abs_eigenvalues₀_sub_le_traceDistance hρ hσ
    have hcl := classical_fannes_audenaert hcard
      hρ.posSemidef.isHermitian.eigenvalues₀ hσ.posSemidef.isHermitian.eigenvalues₀
      (fun k => posSemidef_eigenvalues₀_nonneg hρ.posSemidef k) (heig_sum hρ)
      (fun k => posSemidef_eigenvalues₀_nonneg hσ.posSemidef k) (heig_sum hσ)
    rw [← hent_eq hρ, ← hent_eq hσ, ← hqary T ⟨hT0, hT_le_δ.trans hδ1⟩] at hcl
    exact hcl.trans ((Real.qaryEntropy_strictMonoOn hcard).monotoneOn
      ⟨hT0, hT_le_δ.trans hreg⟩ ⟨hδ0, hreg⟩ hT_le_δ)
  · have hδ_ge : 1 - 1 / (d : ℝ) ≤ δ := le_of_not_ge hreg
    have hbound : ∀ {A B : Matrix ι ι ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B),
        traceDistance A B = δ → A.vonNeumannEntropy ≤ Real.qaryEntropy d δ := by
      intro A B hA hB hAB
      obtain ⟨k₀, hk₀⟩ := exists_eigenvalue₀_le_one_sub_traceDistance hA hB
      rw [hAB] at hk₀
      let p := hA.posSemidef.isHermitian.eigenvalues₀
      have hp0 : ∀ k, 0 ≤ p k := fun k => posSemidef_eigenvalues₀_nonneg hA.posSemidef k
      have hp1 : ∑ k, p k = 1 := heig_sum hA
      let t := 1 - p k₀
      have ht_ge : δ ≤ t := by linarith
      have ht_le1 : t ≤ 1 := by linarith [hp0 k₀]
      have ht_pos : 0 < t := by
        have h1 : (0 : ℝ) < 1 - 1 / (d : ℝ) := by
          have : (1 : ℝ) / (d : ℝ) < 1 := by
            rw [div_lt_one hd_pos]; exact_mod_cast (by omega : 1 < d)
          linarith
        linarith
      have hS_le_t : A.vonNeumannEntropy ≤ Real.qaryEntropy d t := by
        rw [hent_eq hA, hqary t ⟨ht_pos.le, ht_le1⟩,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          show 1 - t = p k₀ by ring, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hsum_rest : ∑ k ∈ Finset.univ.erase k₀, p k = t := by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k₀)
          linarith
        have hcard_rest : (Finset.univ.erase k₀).card = d - 1 := by simp [d]
        have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hrest : ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (p k) ≤
            t * Real.log (d - 1 : ℕ) + Real.negMulLog t := by
          have hterm : ∀ k ∈ Finset.univ.erase k₀,
              Real.negMulLog (p k) - p k * Real.log (d - 1 : ℕ) + p k * Real.log t ≤
                t / (d - 1 : ℕ) - p k := by
            intro k _
            rcases (hp0 k).eq_or_lt with hpk | hpk
            · rw [← hpk]
              simp only [Real.negMulLog_zero, zero_mul, sub_self, add_zero, sub_zero]
              positivity
            · have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos (mul_pos hpk hd1_pos))
              have hmul := mul_le_mul_of_nonneg_left hlog hpk.le
              have hsimp : p k * (t / (p k * (d - 1 : ℕ)) - 1) = t / (d - 1 : ℕ) - p k := by
                field_simp [hpk.ne', hd1_pos.ne']
              have hrew : p k * Real.log (t / (p k * (d - 1 : ℕ))) =
                  Real.negMulLog (p k) - p k * Real.log (d - 1 : ℕ) + p k * Real.log t := by
                rw [Real.log_div ht_pos.ne' (mul_pos hpk hd1_pos).ne',
                  Real.log_mul hpk.ne' hd1_pos.ne']
                simp only [Real.negMulLog]; ring
              linarith
          have hsum_le := Finset.sum_le_sum hterm
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Finset.sum_const, hcard_rest, nsmul_eq_mul, hsum_rest] at hsum_le
          rw [mul_div_cancel₀ _ hd1_pos.ne', sub_self] at hsum_le
          have hnt : Real.negMulLog t = -t * Real.log t := by simp [Real.negMulLog]
          rw [hnt]
          linarith
        linarith
      exact hS_le_t.trans ((Real.qaryEntropy_strictAntiOn hcard).antitoneOn
        ⟨hδ_ge, hδ1⟩ ⟨hδ_ge.trans ht_ge, ht_le1⟩ ht_ge)
    have hSρ_nn : 0 ≤ ρ.vonNeumannEntropy :=
      hρ.posSemidef.vonNeumannEntropy_nonneg (by rw [hρ.trace_eq_one]; simp)
    have hSσ_nn : 0 ≤ σ.vonNeumannEntropy :=
      hσ.posSemidef.vonNeumannEntropy_nonneg (by rw [hσ.trace_eq_one]; simp)
    have h1 := hbound hρ hσ rfl
    have h2 := hbound hσ hρ (traceDistance_comm σ ρ)
    rw [abs_le]
    constructor <;> linarith

/-- **Sharp Fannes–Audenaert inequality in bits** (sharp repair of Lemma `lem:Fannes`,
`main.tex:372–379`): for `2 ≤ |ι|`,
`|S(ρ) - S(σ)| ≤ Δ(ρ, σ) * log₂ (|ι| - 1) + binEntropyBits (Δ(ρ, σ))`. -/
theorem fannes_audenaert_bits (hcard : 2 ≤ Fintype.card ι) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| ≤
      traceDistance ρ σ * Real.logb 2 (Fintype.card ι - 1 : ℕ) +
        binEntropyBits (traceDistance ρ σ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [vonNeumannEntropy_eq_matrix_div_log_two hρ.posSemidef.isHermitian,
    vonNeumannEntropy_eq_matrix_div_log_two hσ.posSemidef.isHermitian, ← sub_div, abs_div,
    abs_of_pos hlog2, Real.logb, binEntropyBits_eq_div_log_two, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (fannes_audenaert_nats hcard hρ hσ) hlog2.le

/-- Dimension-monotone Fannes–Audenaert bound in bits, valid for every finite nonempty type `ι`:
`|S(ρ) - S(σ)| ≤ Δ(ρ, σ) * log₂ |ι| + binEntropyBits (Δ(ρ, σ))`. -/
theorem fannes_audenaert_bits_le_logb [Nonempty ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| ≤
      traceDistance ρ σ * Real.logb 2 (Fintype.card ι) +
        binEntropyBits (traceDistance ρ σ) := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · refine (fannes_audenaert_bits hcard hρ hσ).trans ?_
    have hlog : Real.logb 2 (Fintype.card ι - 1 : ℕ) ≤ Real.logb 2 (Fintype.card ι) :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr (Nat.sub_le _ _))
    gcongr
    exact traceDistance_nonneg ρ σ
  · have hcard1 : Fintype.card ι = 1 := by
      have := Fintype.card_pos (α := ι); omega
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hEq : ρ = σ := by
      ext i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      have htrρ := hρ.trace_eq_one
      have htrσ := hσ.trace_eq_one
      rw [Matrix.trace, Fintype.sum_subsingleton _ i] at htrρ htrσ
      exact htrρ.trans htrσ.symm
    rw [hEq, sub_self, abs_zero, traceDistance_self, zero_mul, binEntropyBits_zero, add_zero]

/-- **Counterexample to literal Eq. (2) of Lemma `lem:Fannes` (`main.tex:376`) in bits**:
for single-qubit states (`d = 2`) with `Δ(ρ, σ) = 1 / 8`,
`2 Δ log₂ 2 + min (-Δ log₂ Δ) (1 / (2e)) < |S(ρ) - S(σ)|`. -/
theorem fannes_literal_counterexample_bits :
    ∃ (ρ σ : Matrix Bool Bool ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      2 * traceDistance ρ σ * Real.logb 2 (Fintype.card Bool) +
          min (-traceDistance ρ σ * Real.logb 2 (traceDistance ρ σ)) (1 / (2 * Real.exp 1)) <
        |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| := by
  let ρ := diagBool 1 0
  let σ := diagBool (7 / 8) (1 / 8)
  have hρ : IsDensityMatrix ρ := isDensityMatrix_diagBool (by norm_num) (by norm_num) (by norm_num)
  have hσ : IsDensityMatrix σ := isDensityMatrix_diagBool (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  have hΔ : traceDistance ρ σ = 1 / 8 := by rw [traceDistance_diagBool]; norm_num
  have hSρ : Cslib.Quantum.vonNeumannEntropy ρ = 0 := by
    let d : Bool → ℝ := fun x => if x then 1 else 0
    have hEq : ρ = diagonal fun x : Bool => (d x : ℂ) := by
      ext i j; cases i <;> cases j <;> simp [ρ, d, diagBool]
    rw [hEq, vonNeumannEntropy_diagonal, Fintype.sum_bool]
    simp [d]
  have hSσ : Cslib.Quantum.vonNeumannEntropy σ = binEntropyBits (1 / 8) := by
    let d : Bool → ℝ := fun x => if x then 7 / 8 else 1 / 8
    have hEq : σ = diagonal fun x : Bool => (d x : ℂ) := by
      ext i j; cases i <;> cases j <;> simp [σ, d, diagBool]
    rw [hEq, vonNeumannEntropy_diagonal, Fintype.sum_bool, binEntropyBits_eq_div_log_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [d, ↓reduceIte, Bool.false_eq_true, Real.negMulLog]
    norm_num; ring
  have hmin_le : min (-traceDistance ρ σ * Real.logb 2 (traceDistance ρ σ))
      (1 / (2 * Real.exp 1)) ≤ 1 / (2 * Real.exp 1) := min_le_right _ _
  have he_inv : 1 / (2 * Real.exp 1) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hbin_gt : (1 / 2 : ℝ) < binEntropyBits (1 / 8) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [binEntropyBits_eq_div_log_two, lt_div_iff₀ hlog2,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have hlog18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = (2 ^ 3 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    have hlog78 : Real.log (1 - 1 / 8 : ℝ) ≤ -1 / 8 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8); linarith
    have hlog2_le : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith
  rw [hSρ, hSσ, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have hcard : Real.logb 2 (Fintype.card Bool) = 1 := by simp
  rw [hΔ] at hmin_le
  rw [hcard, hΔ]
  linarith

/-- **Counterexample to literal Eq. (2) of Lemma `lem:Fannes` (`main.tex:376`) in nats**:
the same single-qubit states (`d = 2`, `Δ(ρ, σ) = 1 / 8`) also violate Eq. (2) with natural
logarithms. -/
theorem fannes_literal_counterexample_nats :
    ∃ (ρ σ : Matrix Bool Bool ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      2 * traceDistance ρ σ * Real.log (Fintype.card Bool) +
          min (-traceDistance ρ σ * Real.log (traceDistance ρ σ)) (1 / (2 * Real.exp 1)) <
        |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| := by
  let ρ := diagBool 1 0
  let σ := diagBool (7 / 8) (1 / 8)
  have hρ : IsDensityMatrix ρ := isDensityMatrix_diagBool (by norm_num) (by norm_num) (by norm_num)
  have hσ : IsDensityMatrix σ := isDensityMatrix_diagBool (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ : traceDistance ρ σ = 1 / 8 := by rw [traceDistance_diagBool]; norm_num
  have hSρ : ρ.vonNeumannEntropy = 0 := by
    have h1 := vonNeumannEntropy_eq_matrix_div_log_two hρ.posSemidef.isHermitian
    have h2 : Cslib.Quantum.vonNeumannEntropy ρ = 0 := by
      let d : Bool → ℝ := fun x => if x then 1 else 0
      have hEq : ρ = diagonal fun x : Bool => (d x : ℂ) := by
        ext i j; cases i <;> cases j <;> simp [ρ, d, diagBool]
      rw [hEq, vonNeumannEntropy_diagonal, Fintype.sum_bool]
      simp [d]
    rw [h2] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hlog2.ne'
  have hSσ : σ.vonNeumannEntropy = Real.binEntropy (1 / 8) := by
    have h1 := vonNeumannEntropy_eq_matrix_div_log_two hσ.posSemidef.isHermitian
    have h2 : Cslib.Quantum.vonNeumannEntropy σ = binEntropyBits (1 / 8) := by
      let d : Bool → ℝ := fun x => if x then 7 / 8 else 1 / 8
      have hEq : σ = diagonal fun x : Bool => (d x : ℂ) := by
        ext i j; cases i <;> cases j <;> simp [σ, d, diagBool]
      rw [hEq, vonNeumannEntropy_diagonal, Fintype.sum_bool, binEntropyBits_eq_div_log_two,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [d, ↓reduceIte, Bool.false_eq_true, Real.negMulLog]
      norm_num; ring
    rw [h2, binEntropyBits_eq_div_log_two] at h1
    exact (div_left_inj₀ hlog2.ne').mp h1.symm
  have hmin_le : min (-traceDistance ρ σ * Real.log (traceDistance ρ σ))
      (1 / (2 * Real.exp 1)) ≤ 1 / (2 * Real.exp 1) := min_le_right _ _
  have he_inv : 1 / (2 * Real.exp 1) < 185 / 1000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hbin_gt : (368 / 1000 : ℝ) < Real.binEntropy (1 / 8) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have hlog18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = (2 ^ 3 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    have hlog78 : Real.log (1 - 1 / 8 : ℝ) ≤ -1 / 8 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8); linarith
    have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hlog2_lt : Real.log (Fintype.card Bool) < 694 / 1000 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  rw [hΔ] at hmin_le
  rw [hSρ, hSσ, zero_sub, abs_neg, abs_of_pos (by linarith), hΔ]
  nlinarith

end FannesAudenaert

end Papers.arxiv_2504_15025
