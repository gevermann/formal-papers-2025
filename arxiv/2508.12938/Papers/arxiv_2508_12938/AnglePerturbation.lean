module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12938.FrobeniusCalculus

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Angle Perturbations: CHSH Stability, `Q'(θ)`, Trace Bounds, and Repaired `ε₀`-Net SDP

Appendix Sections 6 (`lines 1651–2435`, `eqn5.61n`–`eqn5.70n`, `eqnF.83`–`eqnF.145`, `eqn2425`) of
`arXiv:2508.12938v1`: exact CHSH spectral-norm perturbation bounds (plus joint counterexample),
projector derivative `Q'(θ)`, trace bounds, unconditional `(1 - λ)|ε|` Alice-angle Lipschitzness,
and repaired `ε₀`-net lower bound on `n*(S)`.
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix
namespace Papers.arxiv_2508_12938

private lemma traceless_symm_fin_two_sq {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (a : 𝕜) | 0, 1 => (b : 𝕜) | 1, 0 => (b : 𝕜) | 1, 1 => ((-a : ℝ) : 𝕜)
    M * M = (a ^ 2 + b ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  intro M; ext i j; fin_cases i <;> fin_cases j <;> simp only [M, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, ↓reduceIte] <;> push_cast <;> ring

private lemma two_abs_sin_half_le (ε : ℝ) : 2 * |Real.sin (ε / 2)| ≤ |ε| := by
  have h : |Real.sin (ε / 2)| ≤ |ε| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := ε / 2)
  linarith

private lemma four_sin_half_sq_le (ε : ℝ) : 4 * Real.sin (ε / 2) ^ 2 ≤ ε ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (two_abs_sin_half_le ε) 2
  rw [mul_pow, sq_abs, sq_abs] at h; linarith

/-! ### 1. CHSH spectral-norm perturbation bounds (`eqn5.61n`–`eqn5.70n` + repair) -/
section CHSHPerturbation
open scoped Matrix.Norms.L2Operator
/-- Single-angle relaxed CHSH feasibility set (`lines 1657–1663`). -/
def chshSingleAngleSet (𝕜 : Type*) [RCLike 𝕜] (φA φB S : ℝ) :
    Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
  { σ | σ.IsDensityMatrix ∧ ((∃ φA' : ℝ, S ≤ RCLike.re (σ * twoQubitCHSH 𝕜 φA' φB).trace) ∨
    (∃ φB' : ℝ, S ≤ RCLike.re (σ * twoQubitCHSH 𝕜 φA φB').trace)) }
theorem chshSingleAngleSet_def (𝕜 : Type*) [RCLike 𝕜] (φA φB S : ℝ) :
    chshSingleAngleSet 𝕜 φA φB S = { σ | σ.IsDensityMatrix ∧
      ((∃ φA' : ℝ, S ≤ RCLike.re (σ * twoQubitCHSH 𝕜 φA' φB).trace) ∨
       (∃ φB' : ℝ, S ≤ RCLike.re (σ * twoQubitCHSH 𝕜 φA φB').trace)) } := by rfl
/-- Union of perturbed CHSH feasibility sets within angle radius `ε₀` (`lines 1669–1678`). -/
def chshEpsUnionSet (𝕜 : Type*) [RCLike 𝕜] (φA φB ε₀ S : ℝ) :
    Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
  (⋃ (δA : ℝ) (_ : |δA| ≤ ε₀), chshSingleAngleSet 𝕜 (φA + δA) φB S) ∪
  (⋃ (δB : ℝ) (_ : |δB| ≤ ε₀), chshSingleAngleSet 𝕜 φA (φB + δB) S) ∪
  (⋃ (δA : ℝ) (_ : |δA| ≤ ε₀) (δB : ℝ) (_ : |δB| ≤ ε₀),
    chshSingleAngleSet 𝕜 (φA + δA) (φB + δB) S)
theorem chshEpsUnionSet_def (𝕜 : Type*) [RCLike 𝕜] (φA φB ε₀ S : ℝ) :
    chshEpsUnionSet 𝕜 φA φB ε₀ S = (⋃ (δA : ℝ) (_ : |δA| ≤ ε₀),
        chshSingleAngleSet 𝕜 (φA + δA) φB S) ∪ (⋃ (δB : ℝ) (_ : |δB| ≤ ε₀),
      chshSingleAngleSet 𝕜 φA (φB + δB) S) ∪ (⋃ (δA : ℝ) (_ : |δA| ≤ ε₀) (δB : ℝ)
        (_ : |δB| ≤ ε₀), chshSingleAngleSet 𝕜 (φA + δA) (φB + δB) S) := by rfl
/-- Operator norm identity when `Mᴴ * M = r² • 1` for `r ≥ 0` on nonempty finite spaces. -/
theorem l2_opNorm_eq_of_conjTranspose_mul_self_smul_one {𝕜 d : Type*} [RCLike 𝕜]
    [Fintype d] [DecidableEq d] [Nonempty d] {M : Matrix d d 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (hM : Mᴴ * M = (r ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) : ‖M‖ = r := by
  have hm := (Matrix.isGreatest_spectrum_conjTranspose_mul_self M).1
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hM, ← sub_smul] at hm
  have hsq : ‖M‖ ^ 2 = r ^ 2 := by
    by_contra hne; exact hm (isUnit_iff_exists_inv.mpr ⟨((‖M‖ ^ 2 - r ^ 2)⁻¹ : ℝ) • 1, by
      rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul]⟩)
  nlinarith [norm_nonneg M]
/-- Dual bound `|Re Tr(σ M)| ≤ ‖M‖_op` for any density matrix `σ`. -/
theorem abs_re_trace_mul_le_l2_opNorm {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {σ M : Matrix d d 𝕜} (hσ : σ.IsDensityMatrix) : |RCLike.re (σ * M).trace| ≤ ‖M‖ := by
  have htr : σ.traceNorm = 1 := by rw [hσ.posSemidef.traceNorm_eq_re_trace, hσ.re_trace]
  have h1 := re_trace_mul_le_l2_opNorm_mul_traceNorm M σ
  have h2 := re_trace_mul_le_l2_opNorm_mul_traceNorm (-M) σ
  rw [Matrix.trace_mul_comm, htr, mul_one] at h1
  rw [Matrix.trace_mul_comm, Matrix.mul_neg, Matrix.trace_neg, map_neg, norm_neg, htr,
    mul_one] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩
private lemma l2_opNorm_kron_of_sq_smul_one {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix (Fin 2) (Fin 2) 𝕜} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hAh : A.IsHermitian) (hBh : B.IsHermitian) (hA : A * A = r₁ • 1) (hB : B * B = r₂ • 1) :
    ‖A ⊗ₖ B‖ = Real.sqrt r₁ * Real.sqrt r₂ := by
  refine l2_opNorm_eq_of_conjTranspose_mul_self_smul_one (by positivity) ?_
  rw [Matrix.conjTranspose_kronecker, hAh.eq, hBh.eq, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, mul_pow,
    Real.sq_sqrt hr₁, Real.sq_sqrt hr₂]
private lemma sqrt_four_mul_sq (x : ℝ) : Real.sqrt (4 * x ^ 2) = 2 * |x| := by
  rw [show 4 * x ^ 2 = (2 * x) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos zero_lt_two]
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Exact square of the difference of two `angleObs` observables (`eqn5.63n`–`eqn5.64n`). -/
theorem angleObs_sub_angleObs_sq (θ₁ θ₂ : ℝ) :
    (angleObs 𝕜 θ₁ - angleObs 𝕜 θ₂) * (angleObs 𝕜 θ₁ - angleObs 𝕜 θ₂) =
      (4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hmat : angleObs 𝕜 θ₁ - angleObs 𝕜 θ₂ = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ((Real.cos θ₁ - Real.cos θ₂ : ℝ) : 𝕜)
      | 0, 1 => ((Real.sin θ₁ - Real.sin θ₂ : ℝ) : 𝕜)
      | 1, 0 => ((Real.sin θ₁ - Real.sin θ₂ : ℝ) : 𝕜)
      | 1, 1 => ((-(Real.cos θ₁ - Real.cos θ₂) : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [angleObs_eq_cos_sin, Matrix.sub_apply]; ring
  have h := Real.cos_two_mul ((θ₁ - θ₂) / 2); rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at h
  have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
  rw [Real.cos_sub] at hcos; rw [hmat, traceless_symm_fin_two_sq, show (Real.cos θ₁ - Real.cos θ₂)
    ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 by
      nlinarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂]]
private lemma angleObs_add_angleObs_sq (θ : ℝ) :
    (angleObs 𝕜 0 + angleObs 𝕜 θ) * (angleObs 𝕜 0 + angleObs 𝕜 θ) =
      (4 * Real.cos (θ / 2) ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hmat : angleObs 𝕜 0 + angleObs 𝕜 θ = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ((1 + Real.cos θ : ℝ) : 𝕜) | 0, 1 => ((Real.sin θ : ℝ) : 𝕜)
      | 1, 0 => ((Real.sin θ : ℝ) : 𝕜) | 1, 1 => ((-(1 + Real.cos θ) : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [angleObs_eq_cos_sin, Matrix.add_apply]; ring
  have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  rw [hmat, traceless_symm_fin_two_sq, show (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 =
    4 * Real.cos (θ / 2) ^ 2 by nlinarith [Real.cos_sq_add_sin_sq θ]]
/-- Exact spectral norm of a single-angle Alice perturbation (`eqn5.64n`). -/
theorem l2_opNorm_twoQubitCHSH_sub_alice (φA φB ε : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + ε) φB‖ =
      4 * |Real.sin (ε / 2)| * |Real.sin (φB / 2)| := by
  have hk : twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + ε) φB =
      (angleObs 𝕜 φA - angleObs 𝕜 (φA + ε)) ⊗ₖ (angleObs 𝕜 0 - angleObs 𝕜 φB) := by
    rw [twoQubitCHSH_def, twoQubitCHSH_def, generalCHSH_def, generalCHSH_def]
    ext ⟨a, b⟩ ⟨a', b'⟩; simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
  rw [hk, l2_opNorm_kron_of_sq_smul_one (by positivity) (by positivity)
    ((isHermitian_angleObs φA).sub (isHermitian_angleObs _))
    ((isHermitian_angleObs 0).sub (isHermitian_angleObs φB))
    (angleObs_sub_angleObs_sq _ _) (angleObs_sub_angleObs_sq _ _),
    sqrt_four_mul_sq, sqrt_four_mul_sq, show (φA - (φA + ε)) / 2 = -(ε / 2) by ring,
    show (0 - φB) / 2 = -(φB / 2) by ring, Real.sin_neg, Real.sin_neg, abs_neg, abs_neg]; ring
/-- Global single-angle Alice perturbation bound `≤ 2 |ε| |sin(φ_B/2)| ≤ 2 |ε|`. -/
theorem l2_opNorm_twoQubitCHSH_sub_alice_le (φA φB ε : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + ε) φB‖ ≤ 2 * |ε| * |Real.sin (φB / 2)| ∧
      ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + ε) φB‖ ≤ 2 * |ε| := by
  rw [l2_opNorm_twoQubitCHSH_sub_alice]
  have h1 : 4 * |Real.sin (ε / 2)| * |Real.sin (φB / 2)| ≤ 2 * |ε| * |Real.sin (φB / 2)| := by
    nlinarith [two_abs_sin_half_le ε, abs_nonneg (Real.sin (φB / 2))]
  exact ⟨h1, h1.trans (by nlinarith [Real.abs_sin_le_one (φB / 2), abs_nonneg ε])⟩
/-- Sharp first-quadrant Alice perturbation bound `≤ √2 |ε|` when `φ_B ∈ [0, π/2]` (`eqn5.70n`). -/
theorem l2_opNorm_twoQubitCHSH_sub_alice_le_of_mem_Icc (φA : ℝ)
    {φB : ℝ} (hB : φB ∈ Set.Icc 0 (Real.pi / 2)) (ε : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + ε) φB‖ ≤ Real.sqrt 2 * |ε| := by
  have hpi := Real.pi_pos
  have hnn : 0 ≤ Real.sin (φB / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hB.1]) (by linarith [hB.2])
  have hmono : Real.sin (φB / 2) ≤ Real.sin (Real.pi / 4) := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [hB.1], by linarith [hB.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [hB.2])
  have hsin : |Real.sin (φB / 2)| ≤ Real.sqrt 2 / 2 := by
    rw [abs_of_nonneg hnn]; simpa [Real.sin_pi_div_four] using hmono
  have h1 := (l2_opNorm_twoQubitCHSH_sub_alice_le (𝕜 := 𝕜) φA φB ε).1; nlinarith [abs_nonneg ε]
/-- Exact spectral norm of a single-angle Bob perturbation (`eqn5.67n`). -/
theorem l2_opNorm_twoQubitCHSH_sub_bob (φA φB ε : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 φA (φB + ε)‖ =
      4 * |Real.cos (φA / 2)| * |Real.sin (ε / 2)| := by
  have hk : twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 φA (φB + ε) =
      (angleObs 𝕜 0 + angleObs 𝕜 φA) ⊗ₖ (angleObs 𝕜 (φB + ε) - angleObs 𝕜 φB) := by
    rw [twoQubitCHSH_def, twoQubitCHSH_def, generalCHSH_def, generalCHSH_def]
    ext ⟨a, b⟩ ⟨a', b'⟩; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [hk, l2_opNorm_kron_of_sq_smul_one (by positivity) (by positivity)
    ((isHermitian_angleObs 0).add (isHermitian_angleObs φA))
    ((isHermitian_angleObs _).sub (isHermitian_angleObs φB))
    (angleObs_add_angleObs_sq _) (angleObs_sub_angleObs_sq _ _),
    sqrt_four_mul_sq, sqrt_four_mul_sq, show (φB + ε - φB) / 2 = ε / 2 by ring]; ring
/-- Single-angle Bob perturbation bound `≤ 2 |cos(φ_A/2)| |ε| ≤ 2 |ε|`. -/
theorem l2_opNorm_twoQubitCHSH_sub_bob_le (φA φB ε : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 φA (φB + ε)‖ ≤ 2 * |Real.cos (φA / 2)| * |ε| ∧
      ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 φA (φB + ε)‖ ≤ 2 * |ε| := by
  rw [l2_opNorm_twoQubitCHSH_sub_bob]
  have h1 : 4 * |Real.cos (φA / 2)| * |Real.sin (ε / 2)| ≤ 2 * |Real.cos (φA / 2)| * |ε| := by
    nlinarith [two_abs_sin_half_le ε, abs_nonneg (Real.cos (φA / 2))]
  exact ⟨h1, h1.trans (by nlinarith [Real.abs_cos_le_one (φA / 2), abs_nonneg ε])⟩
/-- Containment of the single-angle `ε₀`-union feasibility set inside `S - 2 ε₀`. -/
theorem chshEpsUnionSet_subset_chshSingleAngleSet (φA φB ε₀ S : ℝ) :
    chshEpsUnionSet 𝕜 φA φB ε₀ S ⊆ chshSingleAngleSet 𝕜 φA φB (S - 2 * ε₀) := by
  have step {σ M₁ M₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hσd : σ.IsDensityMatrix)
      (hM : ‖M₁ - M₂‖ ≤ 2 * ε₀) (hS : S ≤ RCLike.re (σ * M₂).trace) :
      S - 2 * ε₀ ≤ RCLike.re (σ * M₁).trace := by
    have hd := abs_re_trace_mul_le_l2_opNorm hσd (M := M₁ - M₂)
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub] at hd; linarith [(abs_le.mp hd).1]
  intro σ hσ; rcases hσ with (h | h) | h
  · rcases Set.mem_iUnion₂.mp h with ⟨δA, hδA, hdm, hbr⟩
    have _ := (abs_nonneg δA).trans hδA
    exact ⟨hdm, hbr.imp (fun ⟨φA', hS⟩ ↦ ⟨φA', by linarith⟩) (fun ⟨φB', hS⟩ ↦ ⟨φB',
      step hdm ((l2_opNorm_twoQubitCHSH_sub_alice_le φA φB' δA).2.trans (by linarith)) hS⟩)⟩
  · rcases Set.mem_iUnion₂.mp h with ⟨δB, hδB, hdm, hbr⟩
    have _ := (abs_nonneg δB).trans hδB
    exact ⟨hdm, hbr.imp (fun ⟨φA', hS⟩ ↦ ⟨φA',
      step hdm ((l2_opNorm_twoQubitCHSH_sub_bob_le φA' φB δB).2.trans (by linarith)) hS⟩)
      (fun ⟨φB', hS⟩ ↦ ⟨φB', by linarith⟩)⟩
  · simp only [Set.mem_iUnion] at h; rcases h with ⟨δA, hδA, δB, hδB, hdm, hbr⟩
    exact ⟨hdm, hbr.imp (fun ⟨φA', hS⟩ ↦ ⟨φA',
      step hdm ((l2_opNorm_twoQubitCHSH_sub_bob_le φA' φB δB).2.trans (by linarith)) hS⟩)
      (fun ⟨φB', hS⟩ ↦ ⟨φB',
      step hdm ((l2_opNorm_twoQubitCHSH_sub_alice_le φA φB' δA).2.trans (by linarith)) hS⟩)⟩
/-- **Repaired joint-angle CHSH perturbation bound (`eqn5.68n`–`eqn5.70n` repair)**:
`2 |ε_A| + 2 |ε_B| ≤ 4 ε₀` globally and `√2 |ε_A| + 2 |ε_B| ≤ (2 + √2) ε₀` on `[0, π/2]²`. -/
theorem l2_opNorm_twoQubitCHSH_sub_joint (φA φB εA εB : ℝ) :
    ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + εA) (φB + εB)‖ ≤ 2 * |εA| + 2 * |εB| ∧
      (φB ∈ Set.Icc 0 (Real.pi / 2) →
        ‖twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + εA) (φB + εB)‖ ≤
          Real.sqrt 2 * |εA| + 2 * |εB|) := by
  have htri := norm_add_le (twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 (φA + εA) φB)
    (twoQubitCHSH 𝕜 (φA + εA) φB - twoQubitCHSH 𝕜 (φA + εA) (φB + εB))
  rw [sub_add_sub_cancel] at htri
  have hB := (l2_opNorm_twoQubitCHSH_sub_bob_le (𝕜 := 𝕜) (φA + εA) φB εB).2
  exact ⟨htri.trans (add_le_add (l2_opNorm_twoQubitCHSH_sub_alice_le φA φB εA).2 hB),
    fun hBm ↦ htri.trans (add_le_add (l2_opNorm_twoQubitCHSH_sub_alice_le_of_mem_Icc φA hBm εA) hB)⟩
/-- **Pointwise counterexample to `eqn5.68n`–`eqn5.70n`**: on `[0, π/2]²`, perturbing both
angles by `t ∈ (0, 1/2]` gives spectral norm difference strictly exceeding `2 t`. -/
theorem l2_opNorm_twoQubitCHSH_joint_counterexample {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (Real.pi / 2 - t ∈ Set.Icc 0 (Real.pi / 2) ∧ t ∈ Set.Icc 0 (Real.pi / 2)) ∧
      2 * t < ‖twoQubitCHSH 𝕜 0 (Real.pi / 2 - t) - twoQubitCHSH 𝕜 t (Real.pi / 2)‖ := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  refine ⟨⟨⟨by linarith [ht.2, hpi], by linarith [ht.1]⟩, ⟨ht.1.le, by linarith [ht.2, hpi]⟩⟩, ?_⟩
  let D := twoQubitCHSH 𝕜 0 (Real.pi / 2 - t) - twoQubitCHSH 𝕜 t (Real.pi / 2)
  let x : EuclideanSpace 𝕜 (Fin 2 × Fin 2) := WithLp.toLp 2 (Pi.single (0, 0) (1 : 𝕜))
  have hmul : ‖(EuclideanSpace.equiv (Fin 2 × Fin 2) 𝕜).symm (D *ᵥ x.ofLp)‖ ≤ ‖D‖ := by
    simpa [show ‖x‖ = 1 by simp [x, PiLp.norm_single]] using D.l2_opNorm_mulVec x
  have hsq_eq : ‖(EuclideanSpace.equiv (Fin 2 × Fin 2) 𝕜).symm (D *ᵥ x.ofLp)‖ ^ 2 =
      2 * (1 - Real.cos t) ^ 2 - 4 * Real.sin t * (1 - Real.cos t) + 6 * Real.sin t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; change ∑ p : Fin 2 × Fin 2, ‖(D *ᵥ x.ofLp) p‖ ^ 2 = _
    simp only [show ∀ p, (D *ᵥ x.ofLp) p = D p (0, 0) from fun p ↦ by
      simp [x, Matrix.mulVec, dotProduct, Pi.single_apply], Fintype.sum_prod_type, Fin.sum_univ_two,
      D, Matrix.sub_apply, twoQubitCHSH_apply, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs]; ring
  have h1c : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have h1c_ub : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hsin_sq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
    have htlb : 0 ≤ t - t ^ 3 / 6 := by nlinarith [ht.1, ht.2]
    nlinarith [Real.sin_ge_sub_cube ht.1.le,
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.two_le_pi])]
  have hcross := mul_le_mul (Real.sin_le ht.1.le) h1c_ub h1c ht.1.le
  have hpoly : 0 < t ^ 2 * (2 - 2 * t - 2 * t ^ 2 + t ^ 4 / 6) :=
    mul_pos (sq_pos_of_pos ht.1) (by nlinarith [ht.1, ht.2, sq_nonneg (t ^ 2)])
  have hnorm_sq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
  have hlt_sq : (2 * t) ^ 2 < ‖D‖ ^ 2 := by nlinarith [sq_nonneg (1 - Real.cos t)]
  nlinarith [norm_nonneg D, ht.1]
/-- Density-matrix CHSH score stability (`2 |Δφ_A| + 2 |Δφ_B|`, `(2 + √2) ε₀` on `[0, π/2]²`). -/
theorem re_trace_twoQubitCHSH_perturbation_le {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    (hρ : ρ.IsDensityMatrix) (φA φB φA' φB' : ℝ) :
    |RCLike.re (ρ * twoQubitCHSH 𝕜 φA' φB').trace -
        RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace| ≤ 2 * |φA' - φA| + 2 * |φB' - φB| ∧
      (∀ {ε₀ : ℝ}, φB ∈ Set.Icc 0 (Real.pi / 2) → |φA' - φA| ≤ ε₀ → |φB' - φB| ≤ ε₀ →
        |RCLike.re (ρ * twoQubitCHSH 𝕜 φA' φB').trace -
          RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace| ≤ (2 + Real.sqrt 2) * ε₀) := by
  have hm := abs_re_trace_mul_le_l2_opNorm hρ (M := twoQubitCHSH 𝕜 φA φB - twoQubitCHSH 𝕜 φA' φB')
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, abs_sub_comm] at hm
  have h := l2_opNorm_twoQubitCHSH_sub_joint (𝕜 := 𝕜) φA φB (φA' - φA) (φB' - φB)
  rw [add_sub_cancel, add_sub_cancel] at h
  exact ⟨hm.trans h.1, fun {ε₀} hB _ _ ↦
    hm.trans ((h.2 hB).trans (by nlinarith [Real.sqrt_nonneg 2]))⟩
end CHSHPerturbation

/-! ### 2. Projector derivative `Q'(θ)`, trace bounds, and unconditional Lipschitz bound -/
section AngleProjDeriv
/-- First derivative `Q'(θ) = (1/2) [[-sin θ, cos θ], [cos θ, sin θ]]` (`eqnF.89`). -/
def angleProjDeriv (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((-Real.sin θ / 2 : ℝ) : 𝕜) | 0, 1 => ((Real.cos θ / 2 : ℝ) : 𝕜)
    | 1, 0 => ((Real.cos θ / 2 : ℝ) : 𝕜) | 1, 1 => ((Real.sin θ / 2 : ℝ) : 𝕜)
private lemma angleProj_eq_half_one_add_angleObs {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) :
    angleProj 𝕜 θ = (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) 𝕜) + angleObs 𝕜 θ) := by
  rw [angleObs_def, dichotomicObs_eq_two_mul_sub_one (by simp), add_sub_cancel, smul_smul]; norm_num
theorem isHermitian_angleProjDeriv {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) :
    (angleProjDeriv 𝕜 θ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [angleProjDeriv, RCLike.star_def]
/-- Entrywise derivative of `θ ↦ angleProj ℝ θ i j` equals `angleProjDeriv ℝ θ i j` (`eqnF.89`). -/
theorem hasDerivAt_angleProj_apply (θ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun x ↦ angleProj ℝ x i j) (angleProjDeriv ℝ θ i j) θ := by
  have hh : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := by simpa using (hasDerivAt_id θ).div_const 2
  have hsin2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    simpa [mul_assoc, show 2 * (θ / 2) = θ by ring] using (Real.sin_two_mul (θ / 2)).symm
  have hcos2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    simpa [show 2 * (θ / 2) = θ by ring] using (Real.cos_two_mul' (θ / 2)).symm
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
  · rw [show (fun x ↦ angleProj ℝ x 0 0) = _ from funext (angleProj_apply_00 (𝕜 := ℝ))]
    exact (hh.cos.pow 2).congr_deriv (by simp [angleProjDeriv]; linarith [hsin2])
  · rw [show (fun x ↦ angleProj ℝ x 0 1) = _ from funext (angleProj_apply_01 (𝕜 := ℝ))]
    exact (hh.cos.mul hh.sin).congr_deriv (by simp [angleProjDeriv]; linarith [hcos2])
  · rw [show (fun x ↦ angleProj ℝ x 1 0) = _ from funext (angleProj_apply_10 (𝕜 := ℝ))]
    exact (hh.cos.mul hh.sin).congr_deriv (by simp [angleProjDeriv]; linarith [hcos2])
  · rw [show (fun x ↦ angleProj ℝ x 1 1) = _ from funext (angleProj_apply_11 (𝕜 := ℝ))]
    exact (hh.sin.pow 2).congr_deriv (by simp [angleProjDeriv]; linarith [hsin2])
/-- `Q'(θ)² = (1/4) • 1` (`line 2236`: eigenvalues `±1/2`). -/
theorem angleProjDeriv_mul_self {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) :
    angleProjDeriv 𝕜 θ * angleProjDeriv 𝕜 θ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have hc : ((Real.cos θ : ℝ) : 𝕜) ^ 2 + ((Real.sin θ : ℝ) : 𝕜) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
    angleProjDeriv, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, ↓reduceIte] <;> push_cast <;>
    [linear_combination (1 / 4 : 𝕜) * hc; ring; ring; linear_combination (1 / 4 : 𝕜) * hc]
section DerivOpNorm
open scoped Matrix.Norms.L2Operator
/-- `‖Q'(θ)‖_op = 1/2`. -/
theorem l2_opNorm_angleProjDeriv {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) : ‖angleProjDeriv 𝕜 θ‖ = 1 / 2 := by
  refine l2_opNorm_eq_of_conjTranspose_mul_self_smul_one (by positivity) ?_
  rw [(isHermitian_angleProjDeriv θ).eq, angleProjDeriv_mul_self]; norm_num
end DerivOpNorm
/-- Orthogonality `Q(θ) Q'(θ) Q(θ) = 0` (`eqn2370`). -/
theorem angleProj_mul_angleProjDeriv_mul_angleProj {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) :
    angleProj 𝕜 θ * angleProjDeriv 𝕜 θ * angleProj 𝕜 θ = 0 := by
  have hanti : angleObs 𝕜 θ * angleProjDeriv 𝕜 θ + angleProjDeriv 𝕜 θ * angleObs 𝕜 θ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, angleObs_eq_cos_sin, angleProjDeriv, Matrix.of_apply,
      Matrix.zero_apply] <;> push_cast <;> ring
  have hconj : angleObs 𝕜 θ * angleProjDeriv 𝕜 θ * angleObs 𝕜 θ = -angleProjDeriv 𝕜 θ := by
    rw [eq_neg_of_add_eq_zero_left hanti, neg_mul, Matrix.mul_assoc, angleObs_sq_eq_one,
      Matrix.mul_one]
  rw [angleProj_eq_half_one_add_angleObs]; simp only [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, ← smul_add]
  rw [show angleProjDeriv 𝕜 θ + angleObs 𝕜 θ * angleProjDeriv 𝕜 θ + (angleProjDeriv 𝕜 θ *
    angleObs 𝕜 θ + angleObs 𝕜 θ * angleProjDeriv 𝕜 θ * angleObs 𝕜 θ) = (angleObs 𝕜 θ *
      angleProjDeriv 𝕜 θ + angleProjDeriv 𝕜 θ * angleObs 𝕜 θ) + (angleProjDeriv 𝕜 θ +
        angleObs 𝕜 θ * angleProjDeriv 𝕜 θ * angleObs 𝕜 θ) by abel,
    hanti, hconj, add_neg_cancel, zero_add, smul_zero, smul_zero]
section DerivFrobenius
open scoped Matrix.Norms.Frobenius
/-- First-order Taylor remainder `‖Q(θ + ε) - (Q(θ) + ε • Q'(θ))‖_F ≤ ε² / 2` (`eqnF.83`). -/
theorem angleProj_taylor_remainder_frobenius {𝕜 : Type*} [RCLike 𝕜] (θ ε : ℝ) :
    ‖angleProj 𝕜 (θ + ε) - (angleProj 𝕜 θ + ε • angleProjDeriv 𝕜 θ)‖ ≤ ε ^ 2 / 2 := by
  let R := angleProj 𝕜 (θ + ε) - (angleProj 𝕜 θ + ε • angleProjDeriv 𝕜 θ)
  let dc := Real.cos (θ + ε) - Real.cos θ + ε * Real.sin θ
  let ds := Real.sin (θ + ε) - Real.sin θ - ε * Real.cos θ
  have hR_ent : R = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ((dc / 2 : ℝ) : 𝕜) | 0, 1 => ((ds / 2 : ℝ) : 𝕜)
      | 1, 0 => ((ds / 2 : ℝ) : 𝕜) | 1, 1 => ((-dc / 2 : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [R, angleProj_eq_half_one_add_angleObs,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, angleObs_eq_cos_sin,
      angleProjDeriv, Matrix.of_apply, RCLike.real_smul_eq_coe_mul] <;>
      dsimp only [dc, ds] <;> push_cast <;> ring
  have hnorm_sq : ‖R‖ ^ 2 = (1 / 2 : ℝ) * ((1 - Real.cos ε) ^ 2 + (ε - Real.sin ε) ^ 2) := by
    rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hR_ent]
    have hdc_ds : dc ^ 2 + ds ^ 2 = (1 - Real.cos ε) ^ 2 + (ε - Real.sin ε) ^ 2 := by
      dsimp only [dc, ds]; rw [Real.cos_add, Real.sin_add]; nlinarith [Real.cos_sq_add_sin_sq θ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, RCLike.star_def, RCLike.conj_ofReal, ← map_mul,
      ← map_add, RCLike.ofReal_re]; linarith
  have hcos_sq : (1 - Real.cos ε) ^ 2 ≤ ε ^ 4 / 4 := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one ε))
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := ε)] : 1 - Real.cos ε ≤ ε ^ 2 / 2) 2
    linarith
  have hrem : (1 - Real.cos ε) ^ 2 + (ε - Real.sin ε) ^ 2 ≤ ε ^ 4 / 2 := by
    rcases le_or_gt |ε| 3 with hle3 | hgt3
    · have h2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sub_sin_le ε) 2
      rw [sq_abs, div_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs] at h2
      have h9 : ε ^ 2 ≤ 9 := by rw [← sq_abs ε]; nlinarith [abs_nonneg ε]
      have hpow : (ε ^ 2) ^ 3 ≤ 9 * ε ^ 4 := by nlinarith [sq_nonneg (ε ^ 2)]
      linarith
    · have hcos2 : (1 - Real.cos ε) ^ 2 ≤ 4 := by
        nlinarith [Real.neg_one_le_cos ε, Real.cos_le_one ε]
      have hsin2 : (ε - Real.sin ε) ^ 2 ≤ (|ε| + 1) ^ 2 := by
        have h2 := (abs_sub ε (Real.sin ε)).trans (add_le_add le_rfl (Real.abs_sin_le_one ε))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h9 : 9 ≤ ε ^ 2 := by rw [← sq_abs ε]; nlinarith
      have hlin : (|ε| + 1) ^ 2 ≤ 16 / 9 * ε ^ 2 := by rw [← sq_abs ε]; nlinarith [abs_nonneg ε]
      have hpoly : 4 + 16 / 9 * ε ^ 2 ≤ ε ^ 4 / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h9) (sq_nonneg ε), h9]
      linarith
  exact (sq_le_sq₀ (norm_nonneg R) (by positivity)).mp (by linarith)
end DerivFrobenius
end AngleProjDeriv

section TraceBoundsAndLipschitz
open scoped Matrix.Norms.Frobenius
private lemma abs_re_trace_mul_le_frob {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    (A B : Matrix d d 𝕜) : |RCLike.re (A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  rw [show (A * B).trace = ⟪Aᴴ, B⟫_𝕜 by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]]
  exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (by rw [Matrix.frobenius_norm_conjTranspose]))
section TraceBounds
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
/-- Off-diagonal projector trace bounds `Tr(A₀) ≤ 1` and `Tr(A₁) ≤ 1` (`lines 2131–2171`). -/
theorem re_trace_offdiag_proj_le_one [DecidableEq d] {P0 : Matrix d d 𝕜} (hP0h : P0.IsHermitian)
    (hP02 : P0 * P0 = P0) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    RCLike.re ((1 - P0) * ρ * P0 * ρ * (1 - P0)).trace ≤ 1 ∧
      RCLike.re (P0 * ρ * (1 - P0) * ρ * P0).trace ≤ 1 := by
  have hP := isBinaryProjMeas_pair hP0h hP02; let Δ := ρ - pinchingChannel ![P0, 1 - P0] ρ
  have hΔh := hρ.isHermitian.sub (isHermitian_pinchingChannel hP.isHermitian hρ.isHermitian)
  have hP01 : P0 * (1 - P0) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP02, sub_self]
  have hP10 : (1 - P0) * P0 = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP02, sub_self]
  have h1P2 : (1 - P0) * (1 - P0) = 1 - P0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP10, sub_zero]
  let A := (1 - P0) * ρ * P0
  have hAh : Aᴴ = P0 * ρ * (1 - P0) := by
    simp only [A, Matrix.conjTranspose_mul, hP0h.eq, hρ.isHermitian.eq, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.mul_assoc]
  have hAAh : A * Aᴴ = (1 - P0) * ρ * P0 * ρ * (1 - P0) := by
    rw [hAh]; simp only [A, Matrix.mul_assoc]; rw [← Matrix.mul_assoc P0 P0, hP02]
  have hAhA : Aᴴ * A = P0 * ρ * (1 - P0) * ρ * P0 := by
    rw [hAh]; simp only [A, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (1 - P0) (1 - P0), h1P2]
  have hΔsq : Δ * Δ = A * Aᴴ + Aᴴ * A := by
    rw [show Δ = A + Aᴴ by rw [hAh]; exact sub_pinchingChannel_two_offdiag hP.sum_eq_one ρ]
    have hAA : A * A = 0 := by
      simp only [A, Matrix.mul_assoc, ← Matrix.mul_assoc P0 (1 - P0), hP01, Matrix.zero_mul,
        Matrix.mul_zero]
    have hAhAh : Aᴴ * Aᴴ = 0 := by
      simp only [hAh, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P0) P0, hP10, Matrix.zero_mul,
        Matrix.mul_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, hAA, hAhAh, zero_add, add_zero]; abel
  have hnn (X : Matrix d d 𝕜) : 0 ≤ RCLike.re (X * Xᴴ).trace := by
    rw [← (Matrix.posSemidef_self_mul_conjTranspose X).traceNorm_eq_re_trace]
    exact Matrix.traceNorm_nonneg _
  let Λ := pinchingChannel ![P0, 1 - P0] ρ
  have hΛh := isHermitian_pinchingChannel hP.isHermitian hρ.isHermitian
  have hpyth : ‖ρ‖ ^ 2 = ‖Δ‖ ^ 2 + ‖Λ‖ ^ 2 := by
    have htr_cross : (ρ * Λ).trace = (Λ * Λ).trace := by
      calc (ρ * Λ).trace = (ρ * pinchingChannel ![P0, 1 - P0] Λ).trace := by
            dsimp only [Λ]; rw [pinchingChannel_pinchingChannel hP.orth ρ]
        _ = (Λ * Λ).trace := trace_mul_pinchingChannel_eq ![P0, 1 - P0] ρ Λ
    have htr_Δ : (Δ * Δ).trace = (ρ * ρ).trace - (Λ * Λ).trace := by
      rw [show Δ * Δ = ρ * ρ - ρ * Λ - Λ * ρ + Λ * Λ by
        simp only [Δ, Matrix.sub_mul, Matrix.mul_sub]; abel, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_mul_comm Λ ρ, htr_cross]; ring
    rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hρ.isHermitian.eq,
      Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hΔh.eq,
      Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hΛh.eq, htr_Δ, map_sub]; ring
  have hsum : ‖Δ‖ ^ 2 = RCLike.re (A * Aᴴ).trace + RCLike.re (Aᴴ * A).trace := by
    rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hΔh.eq, hΔsq, Matrix.trace_add,
      map_add]
  have hnorm1 : ‖ρ‖ ^ 2 ≤ 1 := by
    have := frobenius_norm_le_one_of_isDensityMatrix hρ; nlinarith [norm_nonneg ρ]
  have hnn_adj : 0 ≤ RCLike.re (Aᴴ * A).trace := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hnn Aᴴ
  rw [← hAAh, ← hAhA]
  exact ⟨by linarith [hnn_adj, sq_nonneg ‖Λ‖], by linarith [hnn A, sq_nonneg ‖Λ‖]⟩
/-- Trace bound `Tr(B₀) = 2 (Re Tr(P₀ ρ²) - Re Tr((P₀ ρ)²)) ≤ 2` (`lines 2175–2208`). -/
theorem re_trace_B0_le_two {P0 : Matrix d d 𝕜} (hP0h : P0.IsHermitian) (hP02 : P0 * P0 = P0)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    2 * (RCLike.re (P0 * (ρ * ρ)).trace - RCLike.re ((P0 * ρ) * (P0 * ρ)).trace) ≤ 2 := by
  classical
  have htr : (P0 * (ρ * ρ)).trace - ((P0 * ρ) * (P0 * ρ)).trace =
      (P0 * ρ * (1 - P0) * ρ * P0).trace := by
    calc (P0 * (ρ * ρ)).trace - ((P0 * ρ) * (P0 * ρ)).trace
        = (P0 * ρ * (1 - P0) * ρ).trace := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub]
          simp only [Matrix.mul_assoc]
      _ = ((P0 * P0) * ρ * (1 - P0) * ρ).trace := by rw [hP02]
      _ = (P0 * ρ * (1 - P0) * ρ * P0).trace := by
          rw [show P0 * P0 * ρ * (1 - P0) * ρ = P0 * (P0 * ρ * (1 - P0) * ρ) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm P0]
  rw [← map_sub, htr]; linarith [(re_trace_offdiag_proj_le_one hP0h hP02 hρ).2]
/-- First-order `P₁` trace bounds `≤ 1/2` (`lines 2261–2304`). -/
theorem abs_re_trace_B1_terms_le_half [DecidableEq d] {P0 P1 : Matrix d d 𝕜}
    (hP0h : P0.IsHermitian) (hP02 : P0 * P0 = P0) (hP1h : P1.IsHermitian)
    (hP1sq : P1 * P1 = (1 / 4 : ℝ) • (1 : Matrix d d 𝕜)) {ρ : Matrix d d 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    |RCLike.re (ρ * ρ * P0 * P1).trace| ≤ 1 / 2 ∧ |RCLike.re (P0 * ρ * ρ * P1).trace| ≤ 1 / 2 ∧
      |RCLike.re (ρ * P0 * ρ * P0 * P1).trace| ≤ 1 / 2 ∧
      |RCLike.re (P0 * ρ * P0 * ρ * P1).trace| ≤ 1 / 2 := by
  have hρn : ‖ρ‖ ≤ 1 := frobenius_norm_le_one_of_isDensityMatrix hρ
  have hP0_mul (X : Matrix d d 𝕜) : ‖P0 * X‖ ≤ ‖X‖ := by
    have h0 : ⟪P0 * X, (1 - P0) * X⟫_𝕜 = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, hP0h.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc P0 (1 - P0) X,
        show P0 * (1 - P0) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, hP02, sub_self],
        Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    have hpy : ‖X‖ ^ 2 = ‖P0 * X‖ ^ 2 + ‖(1 - P0) * X‖ ^ 2 := by
      conv_lhs => rw [show X = P0 * X + (1 - P0) * X by
        rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]]
      rw [@norm_add_sq 𝕜, h0, map_zero]; ring
    nlinarith [sq_nonneg ‖(1 - P0) * X‖, norm_nonneg (P0 * X), norm_nonneg X]
  have hP1_mul (X : Matrix d d 𝕜) : ‖P1 * X‖ = (1 / 2 : ℝ) * ‖X‖ := by
    have hsq : ‖P1 * X‖ ^ 2 = ((1 / 2 : ℝ) * ‖X‖) ^ 2 := by
      rw [mul_pow, Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
        Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul,
        hP1h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc P1 P1 X, hP1sq, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re]; ring
    nlinarith [norm_nonneg (P1 * X), norm_nonneg X]
  have hP0r (X : Matrix d d 𝕜) : ‖X * P0‖ ≤ ‖X‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul, hP0h.eq]
    exact (hP0_mul Xᴴ).trans_eq (Matrix.frobenius_norm_conjTranspose X)
  have hP1r (X : Matrix d d 𝕜) : ‖X * P1‖ = (1 / 2 : ℝ) * ‖X‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul, hP1h.eq, hP1_mul,
      Matrix.frobenius_norm_conjTranspose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (ρ * ρ * P0 * P1).trace = (ρ * (ρ * P0 * P1)).trace by simp only [Matrix.mul_assoc]]
    exact (abs_re_trace_mul_le_frob _ _).trans (by rw [hP1r]; nlinarith [hP0r ρ, norm_nonneg ρ])
  · rw [show (P0 * ρ * ρ * P1).trace = ((P0 * ρ) * (ρ * P1)).trace by simp only [Matrix.mul_assoc]]
    exact (abs_re_trace_mul_le_frob _ _).trans
      (by rw [hP1r]; nlinarith [hP0_mul ρ, norm_nonneg (P0 * ρ), norm_nonneg ρ])
  · rw [show (ρ * P0 * ρ * P0 * P1).trace = ((ρ * P0) * (ρ * P0 * P1)).trace by
      simp only [Matrix.mul_assoc]]
    exact (abs_re_trace_mul_le_frob _ _).trans
      (by rw [hP1r]; nlinarith [hP0r ρ, norm_nonneg (ρ * P0)])
  · rw [show (P0 * ρ * P0 * ρ * P1).trace = ((P0 * ρ * P0) * (ρ * P1)).trace by
      simp only [Matrix.mul_assoc]]
    exact (abs_re_trace_mul_le_frob _ _).trans (by
      rw [hP1r]; nlinarith [(hP0r (P0 * ρ)).trans (hP0_mul ρ), norm_nonneg (P0 * ρ * P0),
        norm_nonneg ρ])
/-- Under `supp(ρ) ⊆ ran(P₀)` (`P₀ * ρ = ρ`), `Tr(A₀) = 0`, `Tr(B₀) = 0`, and if
`P₀ P₁ P₀ = 0` then `Tr(ρ P₀ ρ P₀ P₁) = 0` (`lines 2338–2410`). -/
theorem support_subset_proj_eq_zero [DecidableEq d] {P0 P1 ρ : Matrix d d 𝕜}
    (hP0h : P0.IsHermitian) (hρh : ρ.IsHermitian) (hsupp : P0 * ρ = ρ) :
    ρ * P0 = ρ ∧ P0 * ρ * P0 = ρ ∧ ((1 - P0) * ρ * P0 * ρ * (1 - P0)).trace = 0 ∧
      RCLike.re (P0 * (ρ * ρ)).trace - RCLike.re ((P0 * ρ) * (P0 * ρ)).trace = 0 ∧
      (P0 * P1 * P0 = 0 → (ρ * P0 * ρ * P0 * P1).trace = 0) := by
  have h1 : ρ * P0 = ρ := by
    calc ρ * P0 = ρᴴ * P0ᴴ := by rw [hρh.eq, hP0h.eq]
      _ = (P0 * ρ)ᴴ := (Matrix.conjTranspose_mul P0 ρ).symm
      _ = ρ := by rw [hsupp, hρh.eq]
  have h3 : (1 - P0) * ρ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hsupp, sub_self]
  refine ⟨h1, by rw [hsupp, h1], by simp [h3], by rw [hsupp, ← Matrix.mul_assoc, hsupp, sub_self],
    fun h010 ↦ ?_⟩
  rw [show ρ * P0 * ρ * P0 * P1 = (ρ * P0 * ρ) * (P0 * P1) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, h1, show P0 * P1 * (ρ * ρ) = (P0 * P1 * P0) * (ρ * ρ) by
      rw [Matrix.mul_assoc (P0 * P1) P0, ← Matrix.mul_assoc P0 ρ ρ, hsupp],
    h010, Matrix.zero_mul, Matrix.trace_zero]
end TraceBounds
/-- Alice-angle pinching term `(1 - λ) ‖ρ - Λ_φA[ρ]‖_F²` (`lines 2039–2041`). -/
def aliceAnglePinchingTerm {𝕜 : Type*} [RCLike 𝕜] (lam φA : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) : ℝ :=
  (1 - lam) * ‖ρ - pinchingChannel
    (bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ‖ ^ 2
theorem aliceAnglePinchingTerm_def {𝕜 : Type*} [RCLike 𝕜] (lam φA : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    aliceAnglePinchingTerm lam φA ρ = (1 - lam) * ‖ρ - pinchingChannel
      (bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ‖ ^ 2 := by rfl
/-- **Unconditional sharp Alice-angle Lipschitz bound**: `|h(λ,φ_A,ρ) - h(λ,φ_A+ε,ρ)| ≤ (1-λ)|ε|`
(repairs `eqnF.145` without `supp(ρ) ⊆ ran(P₀)` or `O(ε²)` error). -/
theorem abs_aliceAnglePinchingTerm_sub_le {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ}
    (h1 : lam ≤ 1) (φA ε : ℝ) {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    |aliceAnglePinchingTerm lam φA ρ - aliceAnglePinchingTerm lam (φA + ε) ρ| ≤
      (1 - lam) * |ε| := by
  let U (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
    angleObs 𝕜 θ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hUh (θ : ℝ) : (U θ).IsHermitian :=
    Matrix.IsHermitian.kronecker (isHermitian_angleObs θ) Matrix.isHermitian_one
  have hU2 (θ : ℝ) : U θ * U θ = 1 := by simp [U, ← Matrix.mul_kronecker_mul, angleObs_sq_eq_one]
  have hUmem (θ : ℝ) : U θ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜 :=
    Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, (hUh θ).eq, hU2 θ])
  have hnorm_sq (θ : ℝ) : ‖ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ]) ρ‖ ^ 2 =
      (1 / 2 : ℝ) * (‖ρ‖ ^ 2 - RCLike.re (ρ * U θ * ρ * U θ).trace) := by
    let Q := angleProj 𝕜 θ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    have hUQ : U θ = (2 : ℝ) • Q - 1 := by
      dsimp only [U, Q]; rw [angleObs_def, dichotomicObs_eq_two_mul_sub_one (by simp)]
      ext ⟨a, b⟩ ⟨a', b'⟩; by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
    have hsub : ρ - pinchingChannel (bipartitePinchingProj (dB := Fin 2)
          ![angleProj 𝕜 θ, 1 - angleProj 𝕜 θ]) ρ = (1 / 2 : ℝ) • (ρ - U θ * ρ * U θ) := by
      rw [sub_bipartitePinchingChannel_eq (by simp) ρ]
      change (Q * ρ + ρ * Q) - (2 : ℝ) • (Q * ρ * Q) = (1 / 2 : ℝ) • (ρ - U θ * ρ * U θ)
      rw [hUQ]; ext ⟨a, b⟩ ⟨a', b'⟩; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]; push_cast; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
      show (ρ - U θ * ρ * U θ)ᴴ = ρ - U θ * ρ * U θ by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (hUh θ).eq, hρ.isHermitian.eq, Matrix.mul_assoc]]
    have hc1 : (U θ * ρ * U θ * ρ).trace = (ρ * U θ * ρ * U θ).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have hc2 : (U θ * ρ * U θ * (U θ * ρ * U θ)).trace = (ρ * ρ).trace := by
      rw [show U θ * ρ * U θ * (U θ * ρ * U θ) = U θ * (ρ * (U θ * U θ) * ρ) * U θ by
        simp only [Matrix.mul_assoc], hU2 θ, Matrix.mul_one, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hU2 θ, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, show ρ * (U θ * ρ * U θ) = ρ * U θ * ρ * U θ by
        simp only [Matrix.mul_assoc], hc1, hc2, map_sub, map_sub, map_sub,
      show RCLike.re (ρ * ρ).trace = ‖ρ‖ ^ 2 by
        rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hρ.isHermitian.eq]]; ring
  let ΔU := U (φA + ε) - U φA
  have hdiff_eq : aliceAnglePinchingTerm lam φA ρ - aliceAnglePinchingTerm lam (φA + ε) ρ =
      ((1 - lam) / 2) * RCLike.re ((ρ * ΔU) * (ρ * U (φA + ε)) + (ρ * U φA) * (ρ * ΔU)).trace := by
    have hmat : ρ * U (φA + ε) * ρ * U (φA + ε) - ρ * U φA * ρ * U φA =
        (ρ * ΔU) * (ρ * U (φA + ε)) + (ρ * U φA) * (ρ * ΔU) := by
      dsimp only [ΔU]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [aliceAnglePinchingTerm_def, aliceAnglePinchingTerm_def, hnorm_sq φA, hnorm_sq (φA + ε),
      ← hmat, Matrix.trace_sub, map_sub]; ring
  have hρn : ‖ρ‖ ≤ 1 := frobenius_norm_le_one_of_isDensityMatrix hρ
  have hρU (θ : ℝ) : ‖ρ * U θ‖ = ‖ρ‖ := Matrix.frobenius_norm_mul_unitary ρ ⟨U θ, hUmem θ⟩
  have hρΔ : ‖ρ * ΔU‖ ≤ |ε| := by
    have hΔsq : ΔU * ΔUᴴ = (4 * Real.sin (ε / 2) ^ 2 : ℝ) •
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) := by
      rw [show ΔUᴴ = ΔU by rw [Matrix.conjTranspose_sub, (hUh _).eq, (hUh _).eq],
        show ΔU = (angleObs 𝕜 (φA + ε) - angleObs 𝕜 φA) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) by
          ext ⟨a, b⟩ ⟨a', b'⟩; simp [ΔU, U, Matrix.kroneckerMap_apply, sub_mul],
        ← Matrix.mul_kronecker_mul, angleObs_sub_angleObs_sq, Matrix.mul_one,
        Matrix.smul_kronecker, Matrix.one_kronecker_one]
      congr 1; rw [show (φA + ε - φA) / 2 = ε / 2 by ring]
    have hsq : ‖ρ * ΔU‖ ^ 2 ≤ |ε| ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, Matrix.trace_mul_comm ΔUᴴ, Matrix.mul_assoc ρᴴ, Matrix.mul_assoc ρ, hΔsq,
        Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re,
        ← Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
      calc (4 * Real.sin (ε / 2) ^ 2) * ‖ρ‖ ^ 2
          ≤ ε ^ 2 * 1 := mul_le_mul (four_sin_half_sq_le ε)
            (by nlinarith [norm_nonneg ρ]) (sq_nonneg _) (sq_nonneg _)
        _ = |ε| ^ 2 := by rw [mul_one, sq_abs]
    nlinarith [norm_nonneg (ρ * ΔU), abs_nonneg ε]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 - lam) / 2), Matrix.trace_add, map_add]
  have htri := (abs_add_le _ _).trans (add_le_add
    (abs_re_trace_mul_le_frob (ρ * ΔU) (ρ * U (φA + ε)))
    (abs_re_trace_mul_le_frob (ρ * U φA) (ρ * ΔU)))
  rw [hρU, hρU] at htri
  have h2 : ‖ρ * ΔU‖ * ‖ρ‖ + ‖ρ‖ * ‖ρ * ΔU‖ ≤ 2 * |ε| := by
    nlinarith [norm_nonneg (ρ * ΔU), norm_nonneg ρ]
  nlinarith [htri, h2, show 0 ≤ (1 - lam) / 2 by linarith]
/-- Pointwise repaired `ε₀`-net correspondence (`eqn2425` repair). -/
theorem repaired_epsNet_pointwise {𝕜 : Type*} [RCLike 𝕜] {GA GB : Finset ℝ} {ε₀ : ℝ}
    (hGA : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), ∃ c ∈ GA, |φ - c| ≤ ε₀)
    (hGB : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), ∃ c ∈ GB, |φ - c| ≤ ε₀)
    {lam mu φA φB S : ℝ} (h1 : lam ≤ 1) (hA : φA ∈ Set.Icc 0 (Real.pi / 2))
    (hB : φB ∈ Set.Icc 0 (Real.pi / 2)) {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    (hρ : ρ.IsDensityMatrix) (hS : RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) :
    ∃ cA ∈ GA, ∃ cB ∈ GB, RCLike.re (ρ * twoQubitCHSH 𝕜 cA cB).trace ∈
        Set.Icc (S - (2 + Real.sqrt 2) * ε₀) (S + (2 + Real.sqrt 2) * ε₀) ∧
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 cA, 1 - angleProj 𝕜 cA] ρ - (1 - lam) * ε₀ ≤
        frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ := by
  obtain ⟨cA, hcA, hcAd⟩ := hGA φA hA; obtain ⟨cB, hcB, hcBd⟩ := hGB φB hB
  rw [abs_sub_comm] at hcAd hcBd; refine ⟨cA, hcA, cB, hcB, ?_, ?_⟩
  · have hchsh := (re_trace_twoQubitCHSH_perturbation_le hρ φA φB cA cB).2 hB hcAd hcBd
    rw [hS] at hchsh; exact abs_le.mp hchsh |>.imp (by intro; linarith) (by intro; linarith)
  · have hlip := abs_aliceAnglePinchingTerm_sub_le h1 φA (cA - φA) hρ; rw [add_sub_cancel] at hlip
    have hobj : frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 cA, 1 - angleProj 𝕜 cA] ρ -
        frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ =
        aliceAnglePinchingTerm lam cA ρ - aliceAnglePinchingTerm lam φA ρ := by
      simp only [frobPinchingObj_def, aliceAnglePinchingTerm_def]; ring
    have hmul := mul_le_mul_of_nonneg_left hcAd (sub_nonneg.mpr h1); linarith [(abs_le.mp hlip).1]
/-- Repaired `ε₀`-net SDP lower bound on `nStarFrob` (`eqn2425` repaired). -/
theorem repaired_epsNet_nStarFrob_ge {𝕜 : Type*} [RCLike 𝕜] {GA GB : Finset ℝ} {ε₀ : ℝ}
    (hGA : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), ∃ c ∈ GA, |φ - c| ≤ ε₀)
    (hGB : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), ∃ c ∈ GB, |φ - c| ≤ ε₀)
    {lam mu S : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 ≤ mu)
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    sInf { frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 cA, 1 - angleProj 𝕜 cA] ρ - (1 - lam) * ε₀ |
      (cA : ℝ) (cB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
      (_ : cA ∈ GA ∧ cB ∈ GB ∧ ρ.IsDensityMatrix ∧
        RCLike.re (ρ * twoQubitCHSH 𝕜 cA cB).trace ∈
          Set.Icc (S - (2 + Real.sqrt 2) * ε₀) (S + (2 + Real.sqrt 2) * ε₀)) } ≤
      nStarFrob 𝕜 lam mu S := by
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := 𝕜) hS
  have hbdd : BddBelow { frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 cA, 1 - angleProj 𝕜 cA] ρ - (1 - lam) * ε₀ |
    (cA : ℝ) (cB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (_ : cA ∈ GA ∧ cB ∈ GB ∧ ρ.IsDensityMatrix ∧
      RCLike.re (ρ * twoQubitCHSH 𝕜 cA cB).trace ∈
        Set.Icc (S - (2 + Real.sqrt 2) * ε₀) (S + (2 + Real.sqrt 2) * ε₀)) } := by
    refine ⟨-(1 - lam) * ε₀, ?_⟩; rintro _ ⟨cA, cB, ρ, _, rfl⟩
    linarith [frobPinchingObj_nonneg h0 h1 hmu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 cA, 1 - angleProj 𝕜 cA] ρ]
  rw [nStarFrob_def]; refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀,
    ⟨⟨by positivity, le_rfl⟩, ⟨by positivity, le_rfl⟩, hρ₀, hS₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
  obtain ⟨cA, hcA, cB, hcB, hSc, hle⟩ := repaired_epsNet_pointwise hGA hGB h1 hA hB hρ hS'
  exact (csInf_le hbdd ⟨cA, cB, ρ, ⟨hcA, hcB, hρ, hSc⟩, rfl⟩).trans hle
end TraceBoundsAndLipschitz

end Papers.arxiv_2508_12938
end
