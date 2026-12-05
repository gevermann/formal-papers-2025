module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07571.RenyiEntropy

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Von Neumann Entropy Estimation (Section 4 of arXiv:2502.07571)

This module formalizes both von Neumann entropy estimation frameworks of Section 4 of
arXiv:2502.07571 unconditionally under standard Lean axioms:

1. **QSVT-based approach (Section 4.1, `main.tex:506-549`)**:
   - `vonNeumann_log_operator_spec`: spectral bounds for `A_log = γ log(4 ρ⁻¹ / π)` with
     `γ = (2 log(4 / (π ρ_min)))⁻¹` and condition number
     `κ_log = 2 log(4 / (π ρ_min)) / log(4 / (π ρ_max))`.
   - `vonNeumann_qsvt_exact_ancillaProb_unscaled` & `vonNeumann_qsvt_exact_ancillaProb`: exact
     ancilla measurement identities `p_0 = γ log(4 / π) + γ S_v(ρ)` (`main.tex:531`, also
     resolving the missing `log` in Eq. `main.tex:214`) and `(1 / 4) (γ log(4 / π) + γ S_v(ρ))`.
   - `vonNeumann_qsvt_protocol`: end-to-end constructive theorem chaining `lemma_logU`,
     `logInvEvenPoly_exists`, `hermitian_qsvt_approx`, `norm_cfc_poly_sub_le`, `lemma_positive`
     (`c = 1 / 2`), `abs_ancillaZeroProb_sub_le`, and `hoeffding_ancillaZeroProb`.
2. **Polynomial approximation approach (Section 4.2, `main.tex:550-583`)**:
   - `vonNeumannEntropy_poly_approx` and `vonNeumannEntropy_logTaylorRawPoly_approx`.
   - `re_trace_mul_cfc_poly_eq_monomial_sum` and `vonNeumannEntropy_monomial_error_bound` (sharp
     `ℓ₁`-norm propagation in the monomial basis).
   - **Shifted-basis repair**: `re_trace_mul_cfc_logTaylorRawPoly_eq_shifted_sum`,
     `harmonic_sum_le_one_add_log`, and `vonNeumannEntropy_shifted_basis_error`, avoiding the
     exponential monomial `ℓ₁`-norm blow-up (refuted in `Notes.lean`) by evaluating in the shifted
     basis `Tr(ρ (1 - ρ)^k)` with `ℓ₁`-norm `H_K ≤ 1 + log K`.

## Main results

- `Papers.«arxiv-2502.07571».vonNeumann_log_operator_spec`
- `Papers.«arxiv-2502.07571».vonNeumann_qsvt_exact_ancillaProb_unscaled`
- `Papers.«arxiv-2502.07571».vonNeumann_qsvt_exact_ancillaProb`
- `Papers.«arxiv-2502.07571».vonNeumann_qsvt_protocol`
- `Papers.«arxiv-2502.07571».vonNeumannEntropy_poly_approx`
- `Papers.«arxiv-2502.07571».vonNeumannEntropy_logTaylorRawPoly_approx`
- `Papers.«arxiv-2502.07571».re_trace_mul_cfc_poly_eq_monomial_sum`
- `Papers.«arxiv-2502.07571».vonNeumannEntropy_monomial_error_bound`
- `Papers.«arxiv-2502.07571».harmonic_sum_le_one_add_log`
- `Papers.«arxiv-2502.07571».vonNeumannEntropy_shifted_basis_error`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 1: Section 4.1 — QSVT-Based Von Neumann Entropy Estimation (`main.tex:506-549`) -/

/-- Ancilla index type for the Section 4.1 QSVT von Neumann entropy estimation unitary (7 ancilla
qubits: 3 from `lemma_logU`, 2 from `lemma_logx_qsvt`, and 2 from `lemma_positive`). -/
abbrev VonNeumannQsvtAncilla : Type := Fin 7 → Bool

/-- Distinguished all-zero ancilla index in `VonNeumannQsvtAncilla`. -/
abbrev vonNeumannQsvtZero : VonNeumannQsvtAncilla := fun _ ↦ false

private def qsvt5Equiv :
    (Bool × (Bool × (Bool × (Bool × Bool)))) ≃ (Fin 5 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  invFun f := (f 0, (f 1, (f 2, (f 3, f 4))))
  left_inv p := by rcases p with ⟨b0, b1, b2, b3, b4⟩; rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private def qsvt25Equiv :
    (Bool × (Bool × (Fin 5 → Bool))) ≃ (Fin 7 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2 0, p.2.2 1, p.2.2 2, p.2.2 3, p.2.2 4]
  invFun f := (f 0, (f 1, ![f 2, f 3, f 4, f 5, f 6]))
  left_inv p := by
    rcases p with ⟨b0, b1, g⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i; fin_cases i <;> rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- **Spectral specification of the rescaled inverse-logarithm operator (`main.tex:517-522`)**:
for a density matrix `ρ` with eigenvalues in `[ρ_min, ρ_max] ⊆ (0, 1]`, letting
`A = (π / 4) • ρ`, `β = (π / 4) ρ_min`, `γ = (2 log(1 / β))⁻¹`,
`A_log = γ • cfc (fun x ↦ log (1 / x)) A`, and
`κ_log = 2 log(4 / (π ρ_min)) / log(4 / (π ρ_max))`:
`β ∈ (0, 1)`, `γ > 0`, `κ_log ≥ 1`, `A_log` is Hermitian and positive semidefinite,
`κ_log⁻¹ • 1 ≤ A_log ≤ 1`, and `A_log = cfc (fun x ↦ γ * log(4 / (π x))) ρ`. -/
theorem vonNeumann_log_operator_spec {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min ρ_max : ℝ} (hmin0 : 0 < ρ_min) (hmax1 : ρ_max ≤ 1)
    (hspec : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i ∧
      hρ.posSemidef.isHermitian.eigenvalues i ≤ ρ_max) :
    let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
    let β : ℝ := (Real.pi / 4) * ρ_min
    let γ : ℝ := (2 * Real.log (1 / β))⁻¹
    let A_log : Matrix n n ℂ := (γ : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A
    let κ_log : ℝ := 2 * Real.log (4 / (Real.pi * ρ_min)) / Real.log (4 / (Real.pi * ρ_max))
    (0 < β ∧ β < 1) ∧ 0 < γ ∧ 1 ≤ κ_log ∧ A_log.IsHermitian ∧ A_log.PosSemidef ∧
      (((κ_log⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A_log ∧ A_log ≤ 1) ∧
      A_log = cfc (fun x : ℝ ↦ γ * Real.log (4 / (Real.pi * x))) ρ := by
  intro A β γ A_log κ_log
  have hpi4_pos : 0 < Real.pi / 4 := by positivity
  have hpi4_lt1 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_d2]
  have hex : ∃ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i,
      isDensityMatrix_sum_eigenvalues_eq_one hρ]
  obtain ⟨i₀, _⟩ := hex
  have hmin_le_max : ρ_min ≤ ρ_max := (hspec i₀).1.trans (hspec i₀).2
  have hmin_le1 : ρ_min ≤ 1 := hmin_le_max.trans hmax1
  have hmax0 : 0 < ρ_max := hmin0.trans_le hmin_le_max
  have hβ0 : 0 < β := mul_pos hpi4_pos hmin0
  have hβ1 : β < 1 := by dsimp only [β]; nlinarith
  have hinvβ_eq : 1 / β = 4 / (Real.pi * ρ_min) := by
    dsimp only [β]; field_simp [Real.pi_ne_zero, hmin0.ne']
  have h1_lt_invβ : 1 < 1 / β := (one_lt_div hβ0).mpr hβ1
  have hlog_min_pos : 0 < Real.log (4 / (Real.pi * ρ_min)) := by
    rw [← hinvβ_eq]; exact Real.log_pos h1_lt_invβ
  have h1_lt_max : 1 < 4 / (Real.pi * ρ_max) := by
    rw [one_lt_div (by positivity)]; nlinarith [Real.pi_lt_d2]
  have hlog_max_pos : 0 < Real.log (4 / (Real.pi * ρ_max)) := Real.log_pos h1_lt_max
  have hlog_le : Real.log (4 / (Real.pi * ρ_max)) ≤ Real.log (4 / (Real.pi * ρ_min)) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hmin_le_max Real.pi_pos.le))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; rw [hinvβ_eq]; positivity
  have hκ_ge1 : 1 ≤ κ_log := by
    dsimp only [κ_log]; rw [one_le_div hlog_max_pos]; linarith
  have hA_log_cfc : A_log = cfc (fun x : ℝ ↦ γ * Real.log (4 / (Real.pi * x))) ρ := by
    dsimp only [A_log, A]
    rw [cfc_smul_eq hρ.posSemidef.isHermitian (Real.pi / 4)]
    refine eq_of_mulVec_eigenvectorBasis_eq hρ.posSemidef.isHermitian fun i ↦ ?_
    rw [Matrix.smul_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
    congr 1
    have hhi : 0 < hρ.posSemidef.isHermitian.eigenvalues i := hmin0.trans_le (hspec i).1
    have heq : 1 / ((Real.pi / 4) * hρ.posSemidef.isHermitian.eigenvalues i) =
        4 / (Real.pi * hρ.posSemidef.isHermitian.eigenvalues i) := by
      field_simp [Real.pi_ne_zero, hhi.ne']
    rw [heq]; push_cast; rfl
  have hA_log_herm : A_log.IsHermitian := by
    rw [hA_log_cfc]
    exact (IsSelfAdjoint.cfc (R := ℝ) (a := ρ)).isHermitian
  have hκ_inv : κ_log⁻¹ = γ * Real.log (4 / (Real.pi * ρ_max)) := by
    dsimp only [κ_log, γ]; rw [hinvβ_eq]
    field_simp [hlog_min_pos.ne', hlog_max_pos.ne']
  have hlo : (((κ_log⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) ≤ A_log := by
    rw [hκ_inv, Matrix.le_iff]
    have hdiff : A_log - (((γ * Real.log (4 / (Real.pi * ρ_max)) : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)) =
        cfc (fun x : ℝ ↦ γ * (Real.log (4 / (Real.pi * x)) -
          Real.log (4 / (Real.pi * ρ_max)))) ρ := by
      rw [hA_log_cfc]
      refine eq_of_mulVec_eigenvectorBasis_eq hρ.posSemidef.isHermitian fun i ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cfc_mulVec_eigenvector,
        cfc_mulVec_eigenvector, ← sub_smul]
      congr 1; push_cast; ring
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
    rw [hρ.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi_pos : 0 < hρ.posSemidef.isHermitian.eigenvalues i := hmin0.trans_le (hspec i).1
    have hle := Real.log_le_log (by positivity : 0 < 4 / (Real.pi * ρ_max))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hspec i).2 Real.pi_pos.le))
    exact mul_nonneg hγ_pos.le (sub_nonneg.mpr hle)
  have hhi : A_log ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 : Matrix n n ℂ) - A_log =
        cfc (fun x : ℝ ↦ 1 - γ * Real.log (4 / (Real.pi * x))) ρ := by
      rw [hA_log_cfc]
      refine eq_of_mulVec_eigenvectorBasis_eq hρ.posSemidef.isHermitian fun i ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector,
        show (hρ.posSemidef.isHermitian.eigenvectorBasis i).ofLp -
            ((γ * Real.log (4 / (Real.pi * hρ.posSemidef.isHermitian.eigenvalues i)) : ℝ) : ℂ) •
              (hρ.posSemidef.isHermitian.eigenvectorBasis i).ofLp =
          ((1 : ℂ) -
            ((γ * Real.log (4 / (Real.pi * hρ.posSemidef.isHermitian.eigenvalues i)) : ℝ) : ℂ)) •
            (hρ.posSemidef.isHermitian.eigenvectorBasis i).ofLp by rw [sub_smul, one_smul]]
      congr 1; push_cast; ring
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
    rw [hρ.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi_pos : 0 < hρ.posSemidef.isHermitian.eigenvalues i := hmin0.trans_le (hspec i).1
    have hle := Real.log_le_log (by positivity : 0 < 4 / (Real.pi *
        hρ.posSemidef.isHermitian.eigenvalues i))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hspec i).1 Real.pi_pos.le))
    have hhalf : γ * Real.log (4 / (Real.pi * hρ.posSemidef.isHermitian.eigenvalues i)) ≤
        1 / 2 := by
      calc
        γ * Real.log (4 / (Real.pi * hρ.posSemidef.isHermitian.eigenvalues i))
            ≤ γ * Real.log (4 / (Real.pi * ρ_min)) := mul_le_mul_of_nonneg_left hle hγ_pos.le
        _ = 1 / 2 := by dsimp only [γ]; rw [hinvβ_eq]; field_simp [hlog_min_pos.ne']
    linarith
  have hA_log_psd : A_log.PosSemidef := by
    rw [hA_log_cfc]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
    rw [hρ.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi_pos : 0 < hρ.posSemidef.isHermitian.eigenvalues i := hmin0.trans_le (hspec i).1
    have hle := Real.log_le_log (by positivity : 0 < 4 / (Real.pi * ρ_max))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hspec i).2 Real.pi_pos.le))
    exact mul_nonneg hγ_pos.le (hlog_max_pos.le.trans hle)
  exact ⟨⟨hβ0, hβ1⟩, hγ_pos, hκ_ge1, hA_log_herm, hA_log_psd, ⟨hlo, hhi⟩, hA_log_cfc⟩

private theorem vonNeumann_sqrt_trace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i) :
    let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
    let β : ℝ := (Real.pi / 4) * ρ_min
    let γ : ℝ := (2 * Real.log (1 / β))⁻¹
    let A_log : Matrix n n ℂ := (γ : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A
    (A_log ^ (1 / 2 : ℝ) * ρ * (A_log ^ (1 / 2 : ℝ))ᴴ).trace.re =
      γ * Real.log (4 / Real.pi) + γ * vonNeumannEntropy ρ := by
  intro A β γ A_log
  have hspec : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i ∧
      hρ.posSemidef.isHermitian.eigenvalues i ≤ 1 :=
    fun i ↦ ⟨hmin i, isDensityMatrix_eigenvalues_le_one hρ i⟩
  obtain ⟨_, hγ_pos, _, hA_log_herm, hA_log_psd, _, hA_log_cfc⟩ :=
    vonNeumann_log_operator_spec hρ hmin0 le_rfl hspec
  have hH := hρ.posSemidef.isHermitian
  have hsqrt_herm : (A_log ^ (1 / 2 : ℝ)).IsHermitian := rpow_isHermitian hA_log_psd (1 / 2)
  rw [hsqrt_herm.eq]
  have hprod : A_log ^ (1 / 2 : ℝ) * ρ * A_log ^ (1 / 2 : ℝ) =
      cfc (fun x : ℝ ↦ x * (γ * Real.log (4 / (Real.pi * x)))) ρ := by
    rw [CFC.rpow_eq_cfc_real hA_log_psd.nonneg]
    refine eq_of_mulVec_eigenvectorBasis_eq hH fun i ↦ ?_
    have heig_Alog : A_log.toEuclideanLin (hH.eigenvectorBasis i) =
        ((γ * Real.log (4 / (Real.pi * hH.eigenvalues i)) : ℝ) : ℂ) • hH.eigenvectorBasis i := by
      ext k
      change (A_log *ᵥ (hH.eigenvectorBasis i).ofLp) k = _
      dsimp only [A_log, γ, β, A]
      rw [hA_log_cfc, cfc_mulVec_eigenvector]
      rfl
    have hsqrt_mv : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) A_log *ᵥ (hH.eigenvectorBasis i).ofLp =
        (((γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          (hH.eigenvectorBasis i).ofLp :=
      congrArg WithLp.ofLp
        (hA_log_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ (1 / 2 : ℝ))
          heig_Alog)
    have hre_vec : hH.eigenvalues i • (hH.eigenvectorBasis i).ofLp =
        (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
      ext k; simp [Complex.real_smul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsqrt_mv, Matrix.mulVec_smul,
      hH.mulVec_eigenvectorBasis, hre_vec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hsqrt_mv, cfc_mulVec_eigenvector, smul_smul, smul_smul]
    congr 1
    have hi_pos : 0 < hH.eigenvalues i := hmin0.trans_le (hmin i)
    have hi_le1 : hH.eigenvalues i ≤ 1 := isDensityMatrix_eigenvalues_le_one hρ i
    have hval_nonneg : 0 ≤ γ * Real.log (4 / (Real.pi * hH.eigenvalues i)) := by
      have h1 : 1 < 4 / (Real.pi * hH.eigenvalues i) := by
        rw [one_lt_div (by positivity)]; nlinarith [Real.pi_lt_d2]
      exact mul_nonneg hγ_pos.le (Real.log_pos h1).le
    have hsq : (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) *
        (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) =
        γ * Real.log (4 / (Real.pi * hH.eigenvalues i)) := by
      rw [← Real.rpow_add' hval_nonneg (by norm_num), add_halves, Real.rpow_one]
    have hreal : (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) *
        (hH.eigenvalues i * (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ)) =
        hH.eigenvalues i * (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) := by
      calc
        _ = hH.eigenvalues i *
              ((γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) *
                (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ)) := by ring
        _ = hH.eigenvalues i * (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) := by rw [hsq]
    have hC : (((γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((hH.eigenvalues i : ℂ) *
          (((γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
        ((hH.eigenvalues i * (γ * Real.log (4 / (Real.pi * hH.eigenvalues i))) : ℝ) : ℂ) := by
      exact_mod_cast hreal
    rw [← hC]; ring
  change RCLike.re (A_log ^ (1 / 2 : ℝ) * ρ * A_log ^ (1 / 2 : ℝ)).trace = _
  rw [hprod, hH.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]
  rw [vonNeumannEntropy_eq_sum_negMulLog hH, Finset.mul_sum]
  have h1 : γ * Real.log (4 / Real.pi) =
      ∑ i : n, hH.eigenvalues i * (γ * Real.log (4 / Real.pi)) := by
    rw [← Finset.sum_mul, isDensityMatrix_sum_eigenvalues_eq_one hρ, one_mul]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_pos : 0 < hH.eigenvalues i := hmin0.trans_le (hmin i)
  have hlog_split : Real.log (4 / (Real.pi * hH.eigenvalues i)) =
      Real.log (4 / Real.pi) - Real.log (hH.eigenvalues i) := by
    rw [show 4 / (Real.pi * hH.eigenvalues i) = (4 / Real.pi) / hH.eigenvalues i by ring,
      Real.log_div (by positivity) hi_pos.ne']
  rw [hlog_split, Real.negMulLog]; ring

/-- **Section 4.1 literal exact ancilla probability (Eq. `main.tex:531`)**: for an exact block
encoding `U` of `(γ log(4 ρ⁻¹ / π)) ^ (1 / 2)` (without the `1 / 2` subnormalization), measuring
the ancilla on `|a₀⟩⟨a₀| ⊗ ρ` yields `p_0 = γ log(4 / π) + γ S_v(ρ)`. -/
theorem vonNeumann_qsvt_exact_ancillaProb_unscaled {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ}
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (hU : IsExactBlockEncoding a₀ U
      (((((2 * Real.log (1 / ((Real.pi / 4) * ρ_min)))⁻¹ : ℝ) : ℂ) •
        cfc (fun x : ℝ ↦ Real.log (1 / x)) (((Real.pi / 4 : ℝ) : ℂ) • ρ)) ^ (1 / 2 : ℝ))) :
    let γ : ℝ := (2 * Real.log (1 / ((Real.pi / 4) * ρ_min)))⁻¹
    ancillaZeroProb a₀ U ρ = γ * Real.log (4 / Real.pi) + γ * vonNeumannEntropy ρ := by
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose hU ρ]
  exact vonNeumann_sqrt_trace_eq hρ hmin0 hmin

/-- **Section 4.1 exact ancilla probability with the `1 / 2` factor from `lemma_positive`**:
for an exact block encoding `U` of `(1 / 2) • (γ log(4 ρ⁻¹ / π)) ^ (1 / 2)`, measuring the ancilla
on `|a₀⟩⟨a₀| ⊗ ρ` yields `p_0 = (1 / 4) * (γ log(4 / π) + γ S_v(ρ))`. -/
theorem vonNeumann_qsvt_exact_ancillaProb {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ}
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (hU : IsExactBlockEncoding a₀ U
      (((2 : ℝ)⁻¹ : ℂ) •
        (((((2 * Real.log (1 / ((Real.pi / 4) * ρ_min)))⁻¹ : ℝ) : ℂ) •
          cfc (fun x : ℝ ↦ Real.log (1 / x)) (((Real.pi / 4 : ℝ) : ℂ) • ρ)) ^ (1 / 2 : ℝ)))) :
    let γ : ℝ := (2 * Real.log (1 / ((Real.pi / 4) * ρ_min)))⁻¹
    ancillaZeroProb a₀ U ρ =
      (1 / 4 : ℝ) * (γ * Real.log (4 / Real.pi) + γ * vonNeumannEntropy ρ) := by
  intro γ
  let A_log : Matrix n n ℂ := (γ : ℂ) •
    cfc (fun x : ℝ ↦ Real.log (1 / x)) (((Real.pi / 4 : ℝ) : ℂ) • ρ)
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose hU ρ]
  change ((((2 : ℝ)⁻¹ : ℂ) • A_log ^ (1 / 2 : ℝ)) * ρ *
      (((2 : ℝ)⁻¹ : ℂ) • A_log ^ (1 / 2 : ℝ))ᴴ).trace.re = _
  have hstar2 : star ((2 : ℝ)⁻¹ : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by simp
  rw [Matrix.conjTranspose_smul, hstar2, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have h14 : (((2 : ℝ)⁻¹ : ℂ) * ((2 : ℝ)⁻¹ : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h14, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  exact vonNeumann_sqrt_trace_eq hρ hmin0 hmin

/-- **Section 4.1 End-to-End QSVT Von Neumann Entropy Protocol (`main.tex:517-548`)**:
chaining `lemma_logU`, `logInvEvenPoly_exists` + `hermitian_qsvt_approx` + `norm_cfc_poly_sub_le`
(the GSLW Lemma 22 logarithm transformation), and `lemma_positive` (`c = 1 / 2`) produces a
`δ`-approximated unitary block encoding `U` of `(1 / 2) • A_log ^ (1 / 2)` whose ancilla
measurement probability on `|0⟩⟨0| ⊗ ρ` lies within `2 δ` of
`target = (1 / 4) * (γ log(4 / π) + γ S_v(ρ))`, with Hoeffding concentration `≤ 2 exp(-2 m δ²)`
and post-processed entropy estimate `4 pHat / γ - log(4 / π)` within `12 δ / γ` of `S_v(ρ)`. -/
theorem vonNeumann_qsvt_protocol {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min ρ_max δ : ℝ} (hmin0 : 0 < ρ_min) (hmax1 : ρ_max ≤ 1)
    (hspec : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i ∧
      hρ.posSemidef.isHermitian.eigenvalues i ≤ ρ_max)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
    let β : ℝ := (Real.pi / 4) * ρ_min
    let γ : ℝ := (2 * Real.log (1 / β))⁻¹
    let A_log : Matrix n n ℂ := (γ : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A
    let target : ℝ := (1 / 4 : ℝ) * (γ * Real.log (4 / Real.pi) + γ * vonNeumannEntropy ρ)
    ∃ (U : Matrix (VonNeumannQsvtAncilla × n) (VonNeumannQsvtAncilla × n) ℂ)
      (hU : IsApproxBlockEncoding vonNeumannQsvtZero δ U
        (((2 : ℝ)⁻¹ : ℂ) • A_log ^ (1 / 2 : ℝ))),
      |ancillaZeroProb vonNeumannQsvtZero U ρ - target| ≤ 2 * δ ∧
      (∀ (m : ℕ), 0 < m →
        ((Cslib.Probability.PMF.pi fun _ : Fin m ↦
            ancillaOutcomePMF vonNeumannQsvtZero hU.mem_unitaryGroup hρ).toOuterMeasure
          {ω | δ ≤ |(∑ j : Fin m, if ω j = vonNeumannQsvtZero then (1 : ℝ) else 0) / (m : ℝ) -
            ancillaZeroProb vonNeumannQsvtZero U ρ|}).toReal ≤
          2 * Real.exp (-2 * (m : ℝ) * δ ^ 2)) ∧
      (∀ pHat : ℝ, |pHat - ancillaZeroProb vonNeumannQsvtZero U ρ| ≤ δ →
        |(4 * pHat / γ - Real.log (4 / Real.pi)) - vonNeumannEntropy ρ| ≤ 12 * δ / γ) := by
  intro A β γ A_log target
  have hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i := fun i ↦ (hspec i).1
  obtain ⟨⟨hβ0, hβ1⟩, hγ_pos, hκlog_ge1, hAlog_herm, hAlog_psd, hAlog_spec, _⟩ :=
    vonNeumann_log_operator_spec hρ hmin0 hmax1 hspec
  obtain ⟨hA_herm, _, hA_norm, _, hA_spec⟩ := pi_div_four_smul_spec hρ hmin0 hmin
  let κ_log : ℝ := 2 * Real.log (4 / (Real.pi * ρ_min)) / Real.log (4 / (Real.pi * ρ_max))
  have hκlog_pos : 0 < κ_log := by linarith
  -- Step 1: Build even polynomial `P` approximating `log(1/x) / (2 log(1/β))` to error `ε₁`
  let ε₁ : ℝ := δ / (4 * κ_log)
  have hε₁_0 : 0 < ε₁ := by positivity
  have hε₁_1 : ε₁ ≤ 1 / 2 :=
    (div_le_self hδ0.le (by linarith : (1 : ℝ) ≤ 4 * κ_log)).trans hδ1
  obtain ⟨d, P, hP_deg, hP_even, hP_bdd, hP_app⟩ := logInvEvenPoly_exists hβ0 hβ1 hε₁_0 hε₁_1
  -- Step 2: Choose `Δ` so `4 * (2 d) * √Δ ≤ ε₁`, then build `U₁ ≈ (π / 4) ρ` via `lemma_logU`
  let C : ℝ := max 1 (4 * ((2 * d : ℕ) : ℝ))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  let Δ : ℝ := min (1 / 2) ((ε₁ / C) ^ 2)
  have hΔ0 : 0 < Δ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hε₁_0 hC_pos))
  have hΔ1 : Δ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨φ₁, hU₁⟩ := lemma_logU hρ hΔ0 hΔ1
  -- Step 3: Apply QSVT with `P` to `U₁`, getting `(δ / (2 κ_log))`-approx block encoding of `A_log`
  have hP_par : P.comp (-X) = (-1 : ℝ[X]) ^ (2 * d) * P := by
    rw [Even.neg_one_pow ⟨d, by ring⟩, one_mul]; exact hP_even
  obtain ⟨φ_log, hĤ_herm, hĤ_norm, hĤ_dist, hqsvt_log⟩ :=
    hermitian_qsvt_approx hU₁ hA_herm P hP_deg hP_par hP_bdd
  let U_log1 := qsvtRealUnitary false
    (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ) ^ 3)) φ₁
  let U_log2 := qsvtRealUnitary (false, (false, false)) U_log1 φ_log
  have hU_log : IsApproxBlockEncoding (false, (false, (false, (false, false))))
      (δ / (2 * κ_log)) U_log2 A_log := by
    refine ⟨hqsvt_log.mem_unitaryGroup, ?_⟩
    rw [hqsvt_log.blockExtract_eq]
    let Ĥ : Matrix n n ℂ := ((2 : ℂ)⁻¹) •
      (blockExtract (false, (false, false)) U_log1 +
        (blockExtract (false, (false, false)) U_log1)ᴴ)
    have hrob : ‖cfc (fun x : ℝ ↦ P.eval x) Ĥ - cfc (fun x : ℝ ↦ P.eval x) A‖ ≤ ε₁ := by
      have h1 := norm_cfc_poly_sub_le P hP_deg hP_par hP_bdd hĤ_herm hA_herm hĤ_norm hA_norm
        hĤ_dist (hΔ1.trans (by norm_num))
      have hsqrt : Real.sqrt Δ ≤ ε₁ / C := by
        calc
          Real.sqrt Δ ≤ Real.sqrt ((ε₁ / C) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
          _ = ε₁ / C := Real.sqrt_sq (div_nonneg hε₁_0.le hC_pos.le)
      have h4d : 4 * ((2 * d : ℕ) : ℝ) ≤ C := le_max_right _ _
      calc
        ‖cfc (fun x : ℝ ↦ P.eval x) Ĥ - cfc (fun x : ℝ ↦ P.eval x) A‖
            ≤ 4 * ((2 * d : ℕ) : ℝ) * Real.sqrt Δ := h1
        _ ≤ C * (ε₁ / C) := mul_le_mul h4d hsqrt (Real.sqrt_nonneg _) hC_pos.le
        _ = ε₁ := mul_div_cancel₀ ε₁ hC_pos.ne'
    have hAeig : ∀ i : n, β ≤ hA_herm.eigenvalues i ∧ hA_herm.eigenvalues i ≤ 1 := by
      have hinv : (4 / (Real.pi * ρ_min))⁻¹ = β := by
        dsimp only [β]; field_simp [Real.pi_ne_zero, hmin0.ne']
      rw [hinv] at hA_spec
      exact (loewner_Icc_iff_eigenvalues hA_herm (a := β) (b := 1)).mp
        ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩
    have hpoly_err : ‖cfc (fun x : ℝ ↦ P.eval x) A - A_log‖ ≤ ε₁ := by
      have htarget : A_log = cfc (fun x : ℝ ↦ Real.log (1 / x) / (2 * Real.log (1 / β))) A := by
        dsimp only [A_log, γ]
        refine eq_of_mulVec_eigenvectorBasis_eq hA_herm fun i ↦ ?_
        rw [Matrix.smul_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
        congr 1; push_cast; ring
      rw [htarget]
      refine norm_cfc_sub_cfc_le hA_herm _ _ hε₁_0.le fun i ↦ hP_app _ (hAeig i)
    have htri : cfc (fun x : ℝ ↦ P.eval x) Ĥ - A_log =
        (cfc (fun x : ℝ ↦ P.eval x) Ĥ - cfc (fun x : ℝ ↦ P.eval x) A) +
        (cfc (fun x : ℝ ↦ P.eval x) A - A_log) := by abel
    rw [htri]
    have h2ε₁ : ε₁ + ε₁ = δ / (2 * κ_log) := by dsimp only [ε₁]; ring
    exact (norm_add_le _ _).trans (by linarith)
  -- Step 4: Reindex 5 ancilla bits to `Fin 5 → Bool`, apply `lemma_positive`, then `Fin 7 → Bool`
  let e5 : (Bool × (Bool × (Bool × (Bool × Bool)))) × n ≃ (Fin 5 → Bool) × n :=
    Equiv.prodCongrLeft fun _ ↦ qsvt5Equiv
  let U_log5 : Matrix ((Fin 5 → Bool) × n) ((Fin 5 → Bool) × n) ℂ :=
    Matrix.reindex e5 e5 U_log2
  have hU_log5 : IsApproxBlockEncoding (fun _ : Fin 5 ↦ false) (δ / (2 * κ_log)) U_log5 A_log := by
    refine ⟨reindex_mem_unitaryGroup e5 hU_log.mem_unitaryGroup, ?_⟩
    have hblk : blockExtract (fun _ : Fin 5 ↦ false) U_log5 =
        blockExtract (false, (false, (false, (false, false)))) U_log2 := by
      ext i j
      have hsymm : qsvt5Equiv.symm (fun _ : Fin 5 ↦ false) =
          (false, (false, (false, (false, false)))) := rfl
      simp [U_log5, e5, blockExtract_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hsymm]
    rw [hblk]
    exact hU_log.norm_sub_le
  obtain ⟨φ_sq, hU_sq_raw⟩ := lemma_positive (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hκlog_ge1 hδ0 hδ1 le_rfl hU_log5 hAlog_herm hAlog_spec
  let U_raw := qsvtRealUnitary (fun _ : Fin 5 ↦ false) U_log5 φ_sq
  let e7 : (Bool × (Bool × (Fin 5 → Bool))) × n ≃ VonNeumannQsvtAncilla × n :=
    Equiv.prodCongrLeft fun _ ↦ qsvt25Equiv
  let U : Matrix (VonNeumannQsvtAncilla × n) (VonNeumannQsvtAncilla × n) ℂ :=
    Matrix.reindex e7 e7 U_raw
  have hU_sq : IsApproxBlockEncoding vonNeumannQsvtZero δ U
      (((2 : ℝ)⁻¹ : ℂ) • A_log ^ (1 / 2 : ℝ)) := by
    refine ⟨reindex_mem_unitaryGroup e7 hU_sq_raw.mem_unitaryGroup, ?_⟩
    have hblk : blockExtract vonNeumannQsvtZero U =
        blockExtract (false, (false, fun _ : Fin 5 ↦ false)) U_raw := by
      ext i j
      have hsymm : qsvt25Equiv.symm vonNeumannQsvtZero =
          (false, (false, fun _ : Fin 5 ↦ false)) := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext k; fin_cases k <;> rfl
      simp [U, e7, blockExtract_apply, Matrix.reindex_apply, Matrix.submatrix_apply, hsymm]
    rw [hblk]
    exact hU_sq_raw.norm_sub_le
  let B := ((2 : ℝ)⁻¹ : ℂ) • A_log ^ (1 / 2 : ℝ)
  have hB_norm : ‖B‖ ≤ 1 := by
    dsimp only [B]
    have hnorm2 : ‖((2 : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by simp
    rw [norm_smul, hnorm2, CFC.rpow_eq_cfc_real hAlog_psd.nonneg]
    have hc_le : ‖cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) A_log‖ ≤ 1 := by
      refine norm_cfc_le hAlog_herm _ zero_le_one fun i ↦ ?_
      have hlo := (loewner_Icc_iff_eigenvalues hAlog_herm (a := κ_log⁻¹) (b := 1)).mp
        ⟨hAlog_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hAlog_spec.2⟩ i
      rw [abs_of_nonneg (Real.rpow_nonneg ((inv_pos.mpr hκlog_pos).le.trans hlo.1) _)]
      exact Real.rpow_le_one ((inv_pos.mpr hκlog_pos).le.trans hlo.1) hlo.2 (by norm_num)
    linarith
  have hpert : |ancillaZeroProb vonNeumannQsvtZero U ρ - target| ≤ 2 * δ := by
    have h1 := abs_ancillaZeroProb_sub_le hU_sq hB_norm hρ
    have htr : (B * ρ * Bᴴ).trace.re = target := by
      dsimp only [B, target]
      have hstar2 : star ((2 : ℝ)⁻¹ : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by simp
      rw [Matrix.conjTranspose_smul, hstar2, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      have h14 : (((2 : ℝ)⁻¹ : ℂ) * ((2 : ℝ)⁻¹ : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [h14, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      exact vonNeumann_sqrt_trace_eq hρ hmin0 hmin
    rwa [htr] at h1
  refine ⟨U, hU_sq, hpert, ?_, ?_⟩
  · intro m hm
    exact hoeffding_ancillaOutcomePMF vonNeumannQsvtZero hU_sq.mem_unitaryGroup hρ hm hδ0.le
  · intro pHat hpHat
    have htot : |pHat - target| ≤ 3 * δ := by
      have htri : pHat - target =
          (pHat - ancillaZeroProb vonNeumannQsvtZero U ρ) +
            (ancillaZeroProb vonNeumannQsvtZero U ρ - target) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans (by linarith)
    have hdiff : (4 * pHat / γ - Real.log (4 / Real.pi)) - vonNeumannEntropy ρ =
        (4 / γ) * (pHat - target) := by
      dsimp only [target]
      have hγne : γ ≠ 0 := hγ_pos.ne'
      field_simp [hγne]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 4 / γ)]
    calc
      (4 / γ) * |pHat - target| ≤ (4 / γ) * (3 * δ) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
      _ = 12 * δ / γ := by ring

/-! ### Part 2: Section 4.2 — Polynomial Approximation Approach & Shifted-Basis Repair -/

/-- **General polynomial approximation error bound for von Neumann entropy (`main.tex:554-563`)**:
if `Q : ℝ[X]` approximates `log(1 / x)` within `ε ≥ 0` uniformly on `[ρ_min, 1]`, then for any
density matrix `ρ` with eigenvalues `≥ ρ_min > 0`, `|S_v(ρ) - Re Tr(ρ Q(ρ))| ≤ ε`. -/
theorem vonNeumannEntropy_poly_approx {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min ε : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (Q : ℝ[X]) (hQ : ∀ x ∈ Set.Icc ρ_min 1, |Q.eval x - Real.log (1 / x)| ≤ ε) :
    |vonNeumannEntropy ρ - RCLike.re (ρ * cfc (fun x : ℝ ↦ Q.eval x) ρ).trace| ≤ ε := by
  have hH := hρ.posSemidef.isHermitian
  rw [vonNeumannEntropy_eq_sum_negMulLog hH, hH.mul_cfc, hH.trace_cfc,
    map_sum]
  simp only [RCLike.ofReal_re]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : n, (Real.negMulLog (hH.eigenvalues i) - hH.eigenvalues i * Q.eval (hH.eigenvalues i))|
        ≤ ∑ i : n, |Real.negMulLog (hH.eigenvalues i) -
            hH.eigenvalues i * Q.eval (hH.eigenvalues i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : n, hH.eigenvalues i * ε := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_pos : 0 < hH.eigenvalues i := hmin0.trans_le (hmin i)
      have hi_mem : hH.eigenvalues i ∈ Set.Icc ρ_min 1 :=
        ⟨hmin i, isDensityMatrix_eigenvalues_le_one hρ i⟩
      have heq : Real.negMulLog (hH.eigenvalues i) -
            hH.eigenvalues i * Q.eval (hH.eigenvalues i) =
          -(hH.eigenvalues i * (Q.eval (hH.eigenvalues i) - Real.log (1 / hH.eigenvalues i))) := by
        rw [Real.negMulLog, one_div, Real.log_inv]; ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hi_pos]
      exact mul_le_mul_of_nonneg_left (hQ _ hi_mem) hi_pos.le
    _ = ε := by rw [← Finset.sum_mul, isDensityMatrix_sum_eigenvalues_eq_one hρ, one_mul]

/-- **Explicit Taylor polynomial approximation of von Neumann entropy (`main.tex:558-563`)**:
for `ρ_min ∈ (0, 1)` and `ε ∈ (0, log(1 / ρ_min)]`, the degree-`K` Taylor polynomial
`logTaylorRawPoly K = ∑_{k=1}^K k⁻¹ (1 - X)^k` with `K = ⌈ρ_min⁻¹ log(log(1 / ρ_min) / ε)⌉`
approximates `S_v(ρ)` to additive error `≤ ε`. -/
theorem vonNeumannEntropy_logTaylorRawPoly_approx {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min ε : ℝ} (hmin0 : 0 < ρ_min) (hmin1 : ρ_min < 1) (hε0 : 0 < ε)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i) :
    let K : ℕ := Nat.ceil (ρ_min⁻¹ * Real.log (Real.log (1 / ρ_min) / ε))
    |vonNeumannEntropy ρ -
        RCLike.re (ρ * cfc (fun x : ℝ ↦ (logTaylorRawPoly K).eval x) ρ).trace| ≤ ε := by
  intro K
  refine vonNeumannEntropy_poly_approx hρ hmin0 hmin (logTaylorRawPoly K) fun x hx ↦ ?_
  have hx0 : 0 < x := hmin0.trans_le hx.1
  have hu0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hu1 : 1 - x < 1 := by linarith [hmin0, hx.1]
  have heval : (logTaylorRawPoly K).eval x =
      ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ) := by
    rw [logTaylorRawPoly_eq, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  have htail := logTaylorRawPoly_tail (K := K) hu0 hu1
  have hlog_eq : -Real.log (1 - (1 - x)) = Real.log (1 / x) := by
    rw [sub_sub_cancel, one_div, Real.log_inv]
  rw [hlog_eq] at htail
  rw [heval, abs_sub_comm, abs_of_nonneg htail.1]
  have hlog_pos : 0 < Real.log (1 / ρ_min) := Real.log_pos ((one_lt_div hmin0).mpr hmin1)
  have hlog_x : Real.log (1 / x) ≤ Real.log (1 / ρ_min) :=
    Real.log_le_log (by positivity : 0 < 1 / x)
      (div_le_div_of_nonneg_left zero_le_one hmin0 hx.1)
  have h1mx : 1 - x ≤ Real.exp (-ρ_min) := by
    have h1 : 1 - x ≤ 1 - ρ_min := by linarith [hx.1]
    have h2 : 1 - ρ_min ≤ Real.exp (-ρ_min) := by linarith [Real.add_one_le_exp (-ρ_min)]
    exact h1.trans h2
  have hpow : (1 - x) ^ K ≤ Real.exp (-(K : ℝ) * ρ_min) := by
    calc
      (1 - x) ^ K ≤ (Real.exp (-ρ_min)) ^ K := pow_le_pow_left₀ hu0 h1mx K
      _ = Real.exp ((K : ℝ) * (-ρ_min)) := (Real.exp_nat_mul (-ρ_min) K).symm
      _ = Real.exp (-(K : ℝ) * ρ_min) := by ring_nf
  have hK_ge : ρ_min⁻¹ * Real.log (Real.log (1 / ρ_min) / ε) ≤ (K : ℝ) := Nat.le_ceil _
  have hKρ : Real.log (Real.log (1 / ρ_min) / ε) ≤ (K : ℝ) * ρ_min := by
    have h := mul_le_mul_of_nonneg_right hK_ge hmin0.le
    rw [mul_comm (ρ_min⁻¹), mul_assoc, inv_mul_cancel₀ hmin0.ne', mul_one] at h
    exact h
  have hexp_le : Real.exp (-(K : ℝ) * ρ_min) ≤ ε / Real.log (1 / ρ_min) := by
    have hneg : -(K : ℝ) * ρ_min ≤ -Real.log (Real.log (1 / ρ_min) / ε) := by linarith
    calc
      Real.exp (-(K : ℝ) * ρ_min) ≤ Real.exp (-Real.log (Real.log (1 / ρ_min) / ε)) :=
        Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (Real.log (1 / ρ_min) / ε)))⁻¹ := Real.exp_neg _
      _ = (Real.log (1 / ρ_min) / ε)⁻¹ := by rw [Real.exp_log (div_pos hlog_pos hε0)]
      _ = ε / Real.log (1 / ρ_min) := inv_div _ _
  calc
    Real.log (1 / x) - ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)
        ≤ (1 - x) ^ K * Real.log (1 / x) := htail.2
    _ ≤ Real.exp (-(K : ℝ) * ρ_min) * Real.log (1 / ρ_min) :=
      mul_le_mul hpow hlog_x (Real.log_nonneg ((one_le_div (hmin0.trans_le hx.1)).mpr hx.2))
        (Real.exp_pos _).le
    _ ≤ (ε / Real.log (1 / ρ_min)) * Real.log (1 / ρ_min) :=
      mul_le_mul_of_nonneg_right hexp_le hlog_pos.le
    _ = ε := div_mul_cancel₀ ε hlog_pos.ne'

/-- **Exact monomial trace expansion (`main.tex:564-577`)**: for any Hermitian matrix `ρ` and any
real polynomial `Q`, `Re Tr(ρ Q(ρ)) = ∑_{i=0}^{deg Q} Q.coeff i · Re Tr(ρ^{i + 1})`. -/
theorem re_trace_mul_cfc_poly_eq_monomial_sum {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (Q : ℝ[X]) :
    RCLike.re (ρ * cfc (fun x : ℝ ↦ Q.eval x) ρ).trace =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * RCLike.re (ρ ^ (i + 1)).trace := by
  have hpow_tr : ∀ m : ℕ, RCLike.re (ρ ^ m).trace = ∑ j : n, (hρ.eigenvalues j) ^ m := by
    intro m
    have hcfc : ρ ^ m = cfc (fun x : ℝ ↦ x ^ m) ρ := (cfc_pow_id (R := ℝ) ρ m hρ.isSelfAdjoint).symm
    rw [hcfc, hρ.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]
  rw [hρ.mul_cfc, hρ.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re, hpow_tr]
  have heval : ∀ x : ℝ, x * Q.eval x =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * x ^ (i + 1) := by
    intro x
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
  simp_rw [heval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Sharp `ℓ₁`-norm error propagation in the monomial basis (`main.tex:578`)**: if `Q`
approximates `log(1 / x)` to error `ε` on `[ρ_min, 1]` and each `tHat i` estimates
`Re Tr(ρ^{i + 1})` to accuracy `δ ≥ 0`, then the monomial estimator approximates `S_v(ρ)` to error
`≤ ε + (∑_{i=0}^{deg Q} |Q.coeff i|) * δ`. (In `Notes.lean` we prove this `ℓ₁` factor grows
exponentially `≥ 2 ^ K / K` for `logTaylorRawPoly K` and super-logarithmically `Ω_m(ρ_min^{-m})`
for every approximating polynomial `Q`.) -/
theorem vonNeumannEntropy_monomial_error_bound {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min ε δ : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (Q : ℝ[X]) (hQ : ∀ x ∈ Set.Icc ρ_min 1, |Q.eval x - Real.log (1 / x)| ≤ ε)
    (tHat : ℕ → ℝ)
    (htHat : ∀ i ∈ Finset.range (Q.natDegree + 1), |tHat i - RCLike.re (ρ ^ (i + 1)).trace| ≤ δ) :
    |vonNeumannEntropy ρ - ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * tHat i| ≤
      ε + (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) * δ := by
  have h1 := vonNeumannEntropy_poly_approx hρ hmin0 hmin Q hQ
  rw [re_trace_mul_cfc_poly_eq_monomial_sum hρ.posSemidef.isHermitian Q] at h1
  have h2 : |∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * RCLike.re (ρ ^ (i + 1)).trace -
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * tHat i| ≤
      (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) * δ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    calc
      |∑ i ∈ Finset.range (Q.natDegree + 1),
          (Q.coeff i * RCLike.re (ρ ^ (i + 1)).trace - Q.coeff i * tHat i)|
          ≤ ∑ i ∈ Finset.range (Q.natDegree + 1),
              |Q.coeff i * RCLike.re (ρ ^ (i + 1)).trace - Q.coeff i * tHat i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * δ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [← mul_sub, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (htHat i hi) (abs_nonneg _)
  have htri : vonNeumannEntropy ρ - ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * tHat i =
      (vonNeumannEntropy ρ -
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * RCLike.re (ρ ^ (i + 1)).trace) +
      (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * RCLike.re (ρ ^ (i + 1)).trace -
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * tHat i) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Shifted-basis trace expansion for `logTaylorRawPoly K` (Section 4.2 repair)**:
evaluating `logTaylorRawPoly K = ∑_{k=1}^K k⁻¹ (1 - X)^k` directly in the shifted basis avoids
binomial coefficient blow-up: `Re Tr(ρ · logTaylorRawPoly K (ρ)) = ∑_{k=1}^K k⁻¹ Re Tr(ρ (1-ρ)^k)`.
-/
theorem re_trace_mul_cfc_logTaylorRawPoly_eq_shifted_sum {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (K : ℕ) :
    RCLike.re (ρ * cfc (fun x : ℝ ↦ (logTaylorRawPoly K).eval x) ρ).trace =
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * RCLike.re (ρ * (1 - ρ) ^ k).trace := by
  have hterm : ∀ k : ℕ, RCLike.re (ρ * (1 - ρ) ^ k).trace =
      ∑ j : n, hρ.eigenvalues j * (1 - hρ.eigenvalues j) ^ k := by
    intro k
    have h1m : (1 - ρ) ^ k = cfc (fun x : ℝ ↦ (1 - x) ^ k) ρ := by
      refine eq_of_mulVec_eigenvectorBasis_eq hρ fun j ↦ ?_
      have hstep : (1 - ρ) *ᵥ (hρ.eigenvectorBasis j).ofLp =
          ((1 - hρ.eigenvalues j : ℝ) : ℂ) • (hρ.eigenvectorBasis j).ofLp := by
        have hre : hρ.eigenvalues j • (hρ.eigenvectorBasis j).ofLp =
            (hρ.eigenvalues j : ℂ) • (hρ.eigenvectorBasis j).ofLp := by
          ext r; simp [Complex.real_smul]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hρ.mulVec_eigenvectorBasis, hre,
          show (hρ.eigenvectorBasis j).ofLp -
              (hρ.eigenvalues j : ℂ) • (hρ.eigenvectorBasis j).ofLp =
            ((1 : ℂ) - (hρ.eigenvalues j : ℂ)) • (hρ.eigenvectorBasis j).ofLp by
              rw [sub_smul, one_smul]]
        congr 1; push_cast; rfl
      have hpow : ∀ m : ℕ, (1 - ρ) ^ m *ᵥ (hρ.eigenvectorBasis j).ofLp =
          (((1 - hρ.eigenvalues j) ^ m : ℝ) : ℂ) • (hρ.eigenvectorBasis j).ofLp := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, ih, smul_smul]
          congr 1; push_cast; ring
      rw [hpow k, cfc_mulVec_eigenvector]
    rw [h1m, hρ.mul_cfc, hρ.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]
  rw [hρ.mul_cfc, hρ.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re, hterm]
  have heval : ∀ x : ℝ, x * (logTaylorRawPoly K).eval x =
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * (x * (1 - x) ^ k) := by
    intro x
    rw [logTaylorRawPoly_eq, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp; ring
  simp_rw [heval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Harmonic sum logarithmic bound**: for every `K ≥ 1`, `∑_{k=1}^K 1 / k ≤ 1 + log K`. -/
theorem harmonic_sum_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ 1 + Real.log K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos (by positivity : (0 : ℝ) < m + 1))
      have hinv : Real.log ((m : ℝ) / ((m : ℝ) + 1)) =
          -(Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)) := by
        rw [Real.log_div hm_pos.ne' (by positivity), Nat.cast_add, Nat.cast_one]; ring
      rw [hinv] at hlog
      have hdiff : 1 - (m : ℝ) / ((m : ℝ) + 1) = (((m + 1 : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hm_pos.ne']; ring
      linarith
    linarith

/-- **Shifted-basis repair for Section 4.2 (`main.tex:550-583`)**: estimating the `K` shifted
expectations `sHat k ≈ Re Tr(ρ (1 - ρ)^k)` (with `0 ≤ 1 - ρ ≤ 1`) to accuracy `δ` yields total
von Neumann entropy error `≤ ε + (1 + log K) * δ`, replacing the exponentially divergent monomial
`ℓ₁`-norm `≥ 2 ^ K / K` with the logarithmic harmonic factor `H_K ≤ 1 + log K`. -/
theorem vonNeumannEntropy_shifted_basis_error {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min ε δ : ℝ} (hmin0 : 0 < ρ_min) (hmin1 : ρ_min < 1) (hε0 : 0 < ε)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (K : ℕ) (hK1 : 1 ≤ K) (hK_ge : ρ_min⁻¹ * Real.log (Real.log (1 / ρ_min) / ε) ≤ (K : ℝ))
    (sHat : ℕ → ℝ)
    (hsHat : ∀ k ∈ Finset.Icc 1 K, |sHat k - RCLike.re (ρ * (1 - ρ) ^ k).trace| ≤ δ) :
    |vonNeumannEntropy ρ - ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * sHat k| ≤
      ε + (1 + Real.log K) * δ := by
  have hδ0 : 0 ≤ δ := by
    have h1 := hsHat 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩)
    exact (abs_nonneg _).trans h1
  have htrunc : |vonNeumannEntropy ρ -
      RCLike.re (ρ * cfc (fun x : ℝ ↦ (logTaylorRawPoly K).eval x) ρ).trace| ≤ ε := by
    refine vonNeumannEntropy_poly_approx hρ hmin0 hmin (logTaylorRawPoly K) fun x hx ↦ ?_
    have hx0 : 0 < x := hmin0.trans_le hx.1
    have hu0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hu1 : 1 - x < 1 := by linarith [hmin0, hx.1]
    have heval : (logTaylorRawPoly K).eval x =
        ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ) := by
      rw [logTaylorRawPoly_eq, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [div_eq_mul_inv, mul_comm]
    have htail := logTaylorRawPoly_tail (K := K) hu0 hu1
    have hlog_eq : -Real.log (1 - (1 - x)) = Real.log (1 / x) := by
      rw [sub_sub_cancel, one_div, Real.log_inv]
    rw [hlog_eq] at htail
    rw [heval, abs_sub_comm, abs_of_nonneg htail.1]
    have hlog_pos : 0 < Real.log (1 / ρ_min) := Real.log_pos ((one_lt_div hmin0).mpr hmin1)
    have hlog_x : Real.log (1 / x) ≤ Real.log (1 / ρ_min) :=
      Real.log_le_log (by positivity : 0 < 1 / x)
        (div_le_div_of_nonneg_left zero_le_one hmin0 hx.1)
    have h1mx : 1 - x ≤ Real.exp (-ρ_min) := by
      have h1 : 1 - x ≤ 1 - ρ_min := by linarith [hx.1]
      exact h1.trans (by linarith [Real.add_one_le_exp (-ρ_min)])
    have hpow : (1 - x) ^ K ≤ Real.exp (-(K : ℝ) * ρ_min) := by
      calc
        (1 - x) ^ K ≤ (Real.exp (-ρ_min)) ^ K := pow_le_pow_left₀ hu0 h1mx K
        _ = Real.exp ((K : ℝ) * (-ρ_min)) := (Real.exp_nat_mul (-ρ_min) K).symm
        _ = Real.exp (-(K : ℝ) * ρ_min) := by ring_nf
    have hKρ : Real.log (Real.log (1 / ρ_min) / ε) ≤ (K : ℝ) * ρ_min := by
      have h := mul_le_mul_of_nonneg_right hK_ge hmin0.le
      rw [mul_comm (ρ_min⁻¹), mul_assoc, inv_mul_cancel₀ hmin0.ne', mul_one] at h
      exact h
    have hexp_le : Real.exp (-(K : ℝ) * ρ_min) ≤ ε / Real.log (1 / ρ_min) := by
      calc
        Real.exp (-(K : ℝ) * ρ_min) ≤ Real.exp (-Real.log (Real.log (1 / ρ_min) / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (Real.log (1 / ρ_min) / ε)))⁻¹ := Real.exp_neg _
        _ = (Real.log (1 / ρ_min) / ε)⁻¹ := by rw [Real.exp_log (div_pos hlog_pos hε0)]
        _ = ε / Real.log (1 / ρ_min) := inv_div _ _
    calc
      Real.log (1 / x) - ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)
          ≤ (1 - x) ^ K * Real.log (1 / x) := htail.2
      _ ≤ Real.exp (-(K : ℝ) * ρ_min) * Real.log (1 / ρ_min) :=
        mul_le_mul hpow hlog_x (Real.log_nonneg ((one_le_div (hmin0.trans_le hx.1)).mpr hx.2))
          (Real.exp_pos _).le
      _ ≤ (ε / Real.log (1 / ρ_min)) * Real.log (1 / ρ_min) :=
        mul_le_mul_of_nonneg_right hexp_le hlog_pos.le
      _ = ε := div_mul_cancel₀ ε hlog_pos.ne'
  rw [re_trace_mul_cfc_logTaylorRawPoly_eq_shifted_sum hρ.posSemidef.isHermitian K] at htrunc
  have hstat : |∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * RCLike.re (ρ * (1 - ρ) ^ k).trace -
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * sHat k| ≤ (1 + Real.log K) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.Icc 1 K, ((k : ℝ)⁻¹ * RCLike.re (ρ * (1 - ρ) ^ k).trace - (k : ℝ)⁻¹ * sHat k)|
          ≤ ∑ k ∈ Finset.Icc 1 K,
              |(k : ℝ)⁻¹ * RCLike.re (ρ * (1 - ρ) ^ k).trace - (k : ℝ)⁻¹ * sHat k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * δ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hsHat k hk) (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log K) * δ := mul_le_mul_of_nonneg_right (harmonic_sum_le_one_add_log hK1) hδ0
  have htri : vonNeumannEntropy ρ - ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * sHat k =
      (vonNeumannEntropy ρ - ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * RCLike.re (ρ * (1 - ρ) ^ k).trace) +
      (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * RCLike.re (ρ * (1 - ρ) ^ k).trace -
        ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * sHat k) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans (add_le_add htrunc hstat)

end Papers.arxiv_2502_07571
