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

public import Papers.arxiv_2502_07571.DME

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Power Exponent and Logarithm QSVT Transformations

This module proves the positive power, negative power, and logarithm block-encoding
transformations used in Sections 3 and 4 and Appendix A of arXiv:2502.07571 unconditionally under
standard Lean axioms:

1. **Positive Power Exponent** (`lemma: positive`, `main.tex:283-287, 668-673`): `lemma_positive`
   and `lemma_positive_paper_delta`.
2. **Negative Power Exponent** (`lemma: negative`, `main.tex:363-367, 676-681`): `lemma_negative`
   and `lemma_negative_paper_delta`.
3. **Logarithm Approximation & QSVT Transformation** (`lemma: logx`, `main.tex:509-517`):
   `lemma_logx` and `lemma_logx_qsvt` (with GSLW Lemma 22 `4 deg(P) √Δ` robustness).

## Main results

- `Papers.«arxiv-2502.07571».lemma_positive`
- `Papers.«arxiv-2502.07571».lemma_positive_paper_delta`
- `Papers.«arxiv-2502.07571».lemma_negative`
- `Papers.«arxiv-2502.07571».lemma_negative_paper_delta`
- `Papers.«arxiv-2502.07571».lemma_logx`
- `Papers.«arxiv-2502.07571».lemma_logx_qsvt`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Positive Power Exponent (`lemma: positive`, `main.tex:283-287, 668-673`) -/

/-- **Positive Power Exponent (`lemma: positive`, `main.tex:283-287, 668-673`)**: given a
`Δ`-approximated unitary block encoding `U` of a Hermitian matrix `A` with `κ⁻¹ • 1 ≤ A ≤ 1`
(`κ ≥ 1`), `c ∈ (0, 1)`, `ε ∈ (0, 1 / 2]`, and `Δ ≤ ε / (2 κ)`, Hermitian QSVT with
`posPowerPoly_exists` (even degree `≤ 2 D = O(κ log(1 / ε))`) implements an `ε`-approximated
unitary block encoding of `(1 / 2) • A ^ c`. -/
theorem lemma_positive {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {c κ ε Δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hΔ : Δ ≤ ε / (2 * κ))
    {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀ Δ U A) (hA : A.IsHermitian)
    (hA_spec : ((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) :
    let K : ℕ := max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (16 / ε)))
    let D : ℕ := Nat.ceil (Real.sqrt ((K : ℝ) * Real.log (32 / ε)))
    ∃ φ : Fin (2 * D + 1) → ℝ,
      IsApproxBlockEncoding (false, (false, a₀)) ε
        (qsvtRealUnitary a₀ U φ) (((2 : ℝ)⁻¹ : ℂ) • A ^ c) := by
  intro K D
  have hε2_0 : 0 < ε / 2 := by linarith
  have hε2_1 : ε / 2 ≤ 1 / 2 := by linarith
  obtain ⟨P, hP_deg, hP_even, hP_bdd, hP_app⟩ := posPowerPoly_exists hc0 hc1 hκ hε2_0 hε2_1
  have hP_par : P.comp (-X) = (-1 : ℝ[X]) ^ (2 * D) * P := by
    rw [Even.neg_one_pow ⟨D, by ring⟩, one_mul]; exact hP_even
  have hK_eq : max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (8 / (ε / 2)))) = K := by
    dsimp only [K]; rw [show (8 : ℝ) / (ε / 2) = 16 / ε by ring]
  have hD_eq : Nat.ceil (Real.sqrt (((max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (8 / (ε / 2)))) : ℕ) :
      ℝ) * Real.log (16 / (ε / 2)))) = D := by
    dsimp only [D]; rw [hK_eq, show (16 : ℝ) / (ε / 2) = 32 / ε by ring]
  rw [hD_eq] at hP_deg
  obtain ⟨φ, hĤ_herm, hĤ_norm, hĤ_dist, hqsvt⟩ :=
    hermitian_qsvt_approx hU hA P hP_deg hP_par hP_bdd
  refine ⟨φ, hqsvt.mem_unitaryGroup, ?_⟩
  rw [hqsvt.blockExtract_eq]
  let Ĥ : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (blockExtract a₀ U + (blockExtract a₀ U)ᴴ)
  have hκ_pos : 0 < κ := by linarith
  have hAeig : ∀ i : n, κ⁻¹ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 :=
    (loewner_Icc_iff_eigenvalues hA (a := κ⁻¹) (b := 1)).mp
      ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩
  have hΔ_le : Δ ≤ 1 / (2 * κ) :=
    hΔ.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hĤ_eig : ∀ i : n, 1 / (2 * κ) ≤ hĤ_herm.eigenvalues i ∧ hĤ_herm.eigenvalues i ≤ 1 := by
    intro i
    have hlo := eigenvalues_ge_of_norm_sub_le hA hĤ_herm (fun k ↦ (hAeig k).1) hĤ_dist i
    have hhi : hĤ_herm.eigenvalues i ≤ 1 := by
      rw [hĤ_herm.l2_opNorm_eq_norm_eigenvalues] at hĤ_norm
      have h1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hĤ_norm i
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h1)
    have hlo' : 1 / (2 * κ) ≤ κ⁻¹ - Δ := by
      have : κ⁻¹ - 1 / (2 * κ) = 1 / (2 * κ) := by field_simp [hκ_pos.ne']; ring
      linarith
    exact ⟨by linarith, hhi⟩
  have hĤ_spec : ((1 / (2 * κ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ Ĥ ∧ Ĥ ≤ 1 := by
    have h := (loewner_Icc_iff_eigenvalues hĤ_herm (a := 1 / (2 * κ)) (b := 1)).mpr hĤ_eig
    exact ⟨h.1, by simpa only [Complex.ofReal_one, one_smul] using h.2⟩
  have hA_spec' : ((1 / (2 * κ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1 := by
    have h := (loewner_Icc_iff_eigenvalues hA (a := 1 / (2 * κ)) (b := 1)).mpr fun i ↦ by
      have hle : 1 / (2 * κ) ≤ κ⁻¹ := by
        rw [one_div]; exact (inv_le_inv₀ (by positivity) hκ_pos).mpr (by linarith)
      exact ⟨hle.trans (hAeig i).1, (hAeig i).2⟩
    exact ⟨h.1, by simpa only [Complex.ofReal_one, one_smul] using h.2⟩
  have hĤ_psd : Ĥ.PosSemidef := hĤ_herm.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    le_trans (by positivity) (hĤ_eig i).1
  have hpoly_err : ‖cfc (fun x : ℝ ↦ P.eval x) Ĥ - (((2 : ℝ)⁻¹ : ℂ) • Ĥ ^ c)‖ ≤ ε / 2 := by
    have htarget : (((2 : ℝ)⁻¹ : ℂ) • Ĥ ^ c) = cfc (fun x : ℝ ↦ x ^ c / 2) Ĥ := by
      rw [CFC.rpow_eq_cfc_real hĤ_psd.nonneg]
      refine eq_of_mulVec_eigenvectorBasis_eq hĤ_herm fun i ↦ ?_
      rw [Matrix.smul_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
      congr 1; push_cast; ring
    rw [htarget]
    refine norm_cfc_sub_cfc_le hĤ_herm _ _ hε2_0.le fun i ↦ hP_app _ (hĤ_eig i)
  have hpert_err : ‖(((2 : ℝ)⁻¹ : ℂ) • Ĥ ^ c) - (((2 : ℝ)⁻¹ : ℂ) • A ^ c)‖ ≤ ε / 2 := by
    have hnorm2 : ‖((2 : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by simp
    rw [← smul_sub, norm_smul, hnorm2]
    have h1 := norm_rpow_sub_rpow_le hc0 hc1 (by positivity : (0 : ℝ) < 1 / (2 * κ))
      (by rw [div_le_one (by positivity)]; linarith) hĤ_herm hA hĤ_spec hA_spec'
    have h2' : (2 : ℝ)⁻¹ * (c / (1 / (2 * κ))) = c * κ := by field_simp [hκ_pos.ne']
    calc
      (2 : ℝ)⁻¹ * ‖Ĥ ^ c - A ^ c‖
          ≤ (2 : ℝ)⁻¹ * ((c / (1 / (2 * κ))) * ‖Ĥ - A‖) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = c * κ * ‖Ĥ - A‖ := by rw [← mul_assoc, h2']
      _ ≤ 1 * κ * (ε / (2 * κ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc1.le hκ_pos.le) (hĤ_dist.trans hΔ)
          (norm_nonneg _) (by linarith)
      _ = ε / 2 := by field_simp [hκ_pos.ne']
  have htri : cfc (fun x : ℝ ↦ P.eval x) Ĥ - (((2 : ℝ)⁻¹ : ℂ) • A ^ c) =
      (cfc (fun x : ℝ ↦ P.eval x) Ĥ - (((2 : ℝ)⁻¹ : ℂ) • Ĥ ^ c)) +
      ((((2 : ℝ)⁻¹ : ℂ) • Ĥ ^ c) - (((2 : ℝ)⁻¹ : ℂ) • A ^ c)) := by abel
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith)

/-- Literal `Δ`-regime corollary of `lemma_positive` matching `main.tex:672`:
`Δ = ε / (κ * (log (κ / ε)) ^ 3)` satisfies `Δ ≤ ε / (2 κ)` whenever `e ^ 2 ≤ κ / ε`. -/
theorem lemma_positive_paper_delta {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {c κ ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hlog : Real.exp 2 ≤ κ / ε)
    {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀ (ε / (κ * Real.log (κ / ε) ^ 3)) U A)
    (hA : A.IsHermitian) (hA_spec : ((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) :
    let K : ℕ := max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (16 / ε)))
    let D : ℕ := Nat.ceil (Real.sqrt ((K : ℝ) * Real.log (32 / ε)))
    ∃ φ : Fin (2 * D + 1) → ℝ,
      IsApproxBlockEncoding (false, (false, a₀)) ε
        (qsvtRealUnitary a₀ U φ) (((2 : ℝ)⁻¹ : ℂ) • A ^ c) := by
  have hlog_ge : 2 ≤ Real.log (κ / ε) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlog
  have hlog3 : 8 ≤ Real.log (κ / ε) ^ 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.log (κ / ε) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
  have hΔ : ε / (κ * Real.log (κ / ε) ^ 3) ≤ ε / (2 * κ) :=
    div_le_div_of_nonneg_left hε0.le (by positivity) (by nlinarith)
  exact lemma_positive hc0 hc1 hκ hε0 hε1 hΔ hU hA hA_spec

/-! ### Negative Power Exponent (`lemma: negative`, `main.tex:363-367, 676-681`) -/

/-- **Negative Power Exponent (`lemma: negative`, `main.tex:363-367, 676-681`)**: given a
`Δ`-approximated unitary block encoding `U` of a Hermitian matrix `A` with `κ⁻¹ • 1 ≤ A ≤ 1`
(`κ ≥ 1`), `c ∈ (0, 1)`, `ε ∈ (0, 1 / 2]`, and `Δ ≤ ε / (5 κ)`, Hermitian QSVT with
`negPowerPoly_exists` (even degree `≤ 2 d` with `d = O(κ log(κ / ε))`) implements an
`ε`-approximated unitary block encoding of `(2 κ^c)⁻¹ • A ^ (-c)`. -/
theorem lemma_negative {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {c κ ε Δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hΔ : Δ ≤ ε / (5 * κ))
    {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀ Δ U A) (hA : A.IsHermitian)
    (hA_spec : ((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) :
    ∃ (d : ℕ) (φ : Fin (2 * d + 1) → ℝ),
      (d : ℝ) ≤ 10 ^ 6 * κ * (Real.log (2 * κ / ε) + 10) ∧
      IsApproxBlockEncoding (false, (false, a₀)) ε
        (qsvtRealUnitary a₀ U φ) ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • A ^ (-c)) := by
  have hε2_0 : 0 < ε / 2 := by linarith
  have hε2_1 : ε / 2 ≤ 1 / 2 := by linarith
  obtain ⟨d, P, hd_bd, hP_deg, hP_even, hP_bdd, hP_app⟩ :=
    negPowerPoly_exists hc0 hc1 hκ hε2_0 hε2_1
  have hP_par : P.comp (-X) = (-1 : ℝ[X]) ^ (2 * d) * P := by
    rw [Even.neg_one_pow ⟨d, by ring⟩, one_mul]; exact hP_even
  obtain ⟨φ, hĤ_herm, hĤ_norm, hĤ_dist, hqsvt⟩ :=
    hermitian_qsvt_approx hU hA P hP_deg hP_par hP_bdd
  refine ⟨d, φ, ?_, hqsvt.mem_unitaryGroup, ?_⟩
  · have hrew : κ / (ε / 2) = 2 * κ / ε := by ring
    rwa [hrew] at hd_bd
  · rw [hqsvt.blockExtract_eq]
    let Ĥ : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (blockExtract a₀ U + (blockExtract a₀ U)ᴴ)
    have hκ_pos : 0 < κ := by linarith
    have hAeig : ∀ i : n, κ⁻¹ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 :=
      (loewner_Icc_iff_eigenvalues hA (a := κ⁻¹) (b := 1)).mp
        ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩
    have hΔ_le : Δ ≤ 1 / (5 * κ) :=
      hΔ.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hĤ_eig : ∀ i : n, 4 / (5 * κ) ≤ hĤ_herm.eigenvalues i ∧ hĤ_herm.eigenvalues i ≤ 1 := by
      intro i
      have hlo := eigenvalues_ge_of_norm_sub_le hA hĤ_herm (fun k ↦ (hAeig k).1) hĤ_dist i
      have hhi : hĤ_herm.eigenvalues i ≤ 1 := by
        rw [hĤ_herm.l2_opNorm_eq_norm_eigenvalues] at hĤ_norm
        have h1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hĤ_norm i
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h1)
      have hlo' : 4 / (5 * κ) ≤ κ⁻¹ - Δ := by
        have : κ⁻¹ - 1 / (5 * κ) = 4 / (5 * κ) := by field_simp [hκ_pos.ne']; ring
        linarith
      exact ⟨by linarith, hhi⟩
    have hĤ_spec : ((4 / (5 * κ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ Ĥ ∧ Ĥ ≤ 1 := by
      have h := (loewner_Icc_iff_eigenvalues hĤ_herm (a := 4 / (5 * κ)) (b := 1)).mpr hĤ_eig
      exact ⟨h.1, by simpa only [Complex.ofReal_one, one_smul] using h.2⟩
    have hA_spec' : ((4 / (5 * κ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1 := by
      have h := (loewner_Icc_iff_eigenvalues hA (a := 4 / (5 * κ)) (b := 1)).mpr fun i ↦ by
        have hle : 4 / (5 * κ) ≤ κ⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div]
          have h5 : 5 * κ / κ = 5 := mul_div_cancel_right₀ 5 hκ_pos.ne'
          linarith
        exact ⟨hle.trans (hAeig i).1, (hAeig i).2⟩
      exact ⟨h.1, by simpa only [Complex.ofReal_one, one_smul] using h.2⟩
    have hĤ_psd : Ĥ.PosSemidef := hĤ_herm.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
      le_trans (by positivity) (hĤ_eig i).1
    have hpoly_err : ‖cfc (fun x : ℝ ↦ P.eval x) Ĥ -
        ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • Ĥ ^ (-c))‖ ≤ ε / 2 := by
      have htarget : ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • Ĥ ^ (-c)) =
          cfc (fun x : ℝ ↦ x ^ (-c) / (2 * κ ^ c)) Ĥ := by
        rw [CFC.rpow_eq_cfc_real hĤ_psd.nonneg]
        refine eq_of_mulVec_eigenvectorBasis_eq hĤ_herm fun i ↦ ?_
        rw [Matrix.smul_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
        congr 1; push_cast; ring
      rw [htarget]
      refine norm_cfc_sub_cfc_le hĤ_herm _ _ hε2_0.le fun i ↦ hP_app _ (hĤ_eig i)
    have hpert_err : ‖((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • Ĥ ^ (-c)) -
        ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • A ^ (-c))‖ ≤ ε / 2 := by
      rw [← smul_sub, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have h1 := norm_neg_rpow_sub_neg_rpow_le hc0 hc1 (by positivity : (0 : ℝ) < 4 / (5 * κ))
        (by rw [div_le_one (by positivity)]; linarith) hĤ_herm hA hĤ_spec hA_spec'
      have hcoeff : (2 * κ ^ c)⁻¹ * (c * (4 / (5 * κ)) ^ (-c - 1)) ≤ 2 * κ := by
        have hpow_eq : (4 / (5 * κ)) ^ (-c - 1) = (5 / 4 : ℝ) ^ (c + 1) * κ ^ (c + 1) := by
          rw [show -c - 1 = -(c + 1) by ring, Real.rpow_neg (by positivity),
            Real.div_rpow (by norm_num) (by positivity),
            Real.mul_rpow (by norm_num) hκ_pos.le,
            Real.div_rpow (by norm_num) (by norm_num)]
          field_simp
        rw [hpow_eq]
        have h54 : (5 / 4 : ℝ) ^ (c + 1) ≤ (5 / 4 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h54' : (5 / 4 : ℝ) ^ (2 : ℝ) = 25 / 16 := by norm_num
        have hκ_split : κ ^ (c + 1) = κ ^ c * κ := by
          rw [Real.rpow_add hκ_pos, Real.rpow_one]
        rw [hκ_split]
        have hsimp : (2 * κ ^ c)⁻¹ * (c * ((5 / 4 : ℝ) ^ (c + 1) * (κ ^ c * κ))) =
            (c / 2) * (5 / 4 : ℝ) ^ (c + 1) * κ := by
          field_simp [(Real.rpow_pos_of_pos hκ_pos c).ne']
        rw [hsimp]
        have hprod : (c / 2) * (5 / 4 : ℝ) ^ (c + 1) ≤ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hprod hκ_pos.le
      calc
        (2 * κ ^ c)⁻¹ * ‖Ĥ ^ (-c) - A ^ (-c)‖
            ≤ (2 * κ ^ c)⁻¹ * ((c * (4 / (5 * κ)) ^ (-c - 1)) * ‖Ĥ - A‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity))
        _ = ((2 * κ ^ c)⁻¹ * (c * (4 / (5 * κ)) ^ (-c - 1))) * ‖Ĥ - A‖ := by ring
        _ ≤ (2 * κ) * (ε / (5 * κ)) :=
          mul_le_mul hcoeff (hĤ_dist.trans hΔ) (norm_nonneg _) (by positivity)
        _ = (2 / 5 : ℝ) * ε := by field_simp [hκ_pos.ne']
        _ ≤ ε / 2 := by linarith
    have htri : cfc (fun x : ℝ ↦ P.eval x) Ĥ - ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • A ^ (-c)) =
        (cfc (fun x : ℝ ↦ P.eval x) Ĥ - ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • Ĥ ^ (-c))) +
        (((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • Ĥ ^ (-c)) - ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • A ^ (-c))) := by
      abel
    rw [htri]
    exact (norm_add_le _ _).trans (by linarith)

/-- Literal `Δ`-regime corollary of `lemma_negative` matching `main.tex:680`:
`Δ = ε / (κ ^ (1 + c) * (1 + c) * (log (κ ^ (1 + c) / ε)) ^ 3)` satisfies `Δ ≤ ε / (5 κ)`
whenever `e ^ 2 ≤ κ ^ (1 + c) / ε`. -/
theorem lemma_negative_paper_delta {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {c κ ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hlog : Real.exp 2 ≤ κ ^ (1 + c) / ε)
    {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀
      (ε / (κ ^ (1 + c) * (1 + c) * Real.log (κ ^ (1 + c) / ε) ^ 3)) U A)
    (hA : A.IsHermitian) (hA_spec : ((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) :
    ∃ (d : ℕ) (φ : Fin (2 * d + 1) → ℝ),
      (d : ℝ) ≤ 10 ^ 6 * κ * (Real.log (2 * κ / ε) + 10) ∧
      IsApproxBlockEncoding (false, (false, a₀)) ε
        (qsvtRealUnitary a₀ U φ) ((((2 * κ ^ c)⁻¹ : ℝ) : ℂ) • A ^ (-c)) := by
  have hlog_ge : 2 ≤ Real.log (κ ^ (1 + c) / ε) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlog
  have hlog3 : 8 ≤ Real.log (κ ^ (1 + c) / ε) ^ 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.log (κ ^ (1 + c) / ε) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
  have hκc : κ ≤ κ ^ (1 + c) := by
    calc
      κ = κ ^ (1 : ℝ) := (Real.rpow_one κ).symm
      _ ≤ κ ^ (1 + c) := Real.rpow_le_rpow_of_exponent_le hκ (by linarith)
  have hden : 5 * κ ≤ κ ^ (1 + c) * (1 + c) * Real.log (κ ^ (1 + c) / ε) ^ 3 := by
    calc
      5 * κ ≤ κ * 1 * 8 := by linarith
      _ ≤ κ ^ (1 + c) * (1 + c) * Real.log (κ ^ (1 + c) / ε) ^ 3 :=
        mul_le_mul (mul_le_mul hκc (by linarith) zero_le_one (by positivity)) hlog3
          (by norm_num) (by positivity)
  have hΔ : ε / (κ ^ (1 + c) * (1 + c) * Real.log (κ ^ (1 + c) / ε) ^ 3) ≤ ε / (5 * κ) :=
    div_le_div_of_nonneg_left hε0.le (by positivity) hden
  exact lemma_negative hc0 hc1 hκ hε0 hε1 hΔ hU hA hA_spec

/-! ### Logarithm Approximation & QSVT Transformation (`lemma: logx`, `main.tex:509-517`) -/

/-- **Logarithm Polynomial Approximation (`lemma: logx`, `main.tex:509-516`)**:
on `[β, 1]` with `β ∈ (0, 1)` and `ε ∈ (0, 1 / 2]`, `logTaylorPoly β K` of degree
`≤ K = ⌈β⁻¹ log(1 / ε)⌉` satisfies `|P(x)| ≤ 1` and `|P(x) - log(1/x) / (2 log(1/β))| ≤ ε`. -/
theorem lemma_logx {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let K : ℕ := Nat.ceil (β⁻¹ * Real.log (1 / ε))
    let P : ℝ[X] := logTaylorPoly β K
    P.natDegree ≤ K ∧
    (∀ x ∈ Set.Icc β 1, |P.eval x| ≤ 1) ∧
    (∀ x ∈ Set.Icc β 1, |P.eval x - Real.log (1 / x) / (2 * Real.log (1 / β))| ≤ ε) := by
  intro K P
  obtain ⟨hdeg, hIcc, happ⟩ := lemma_logx_poly hβ0 hβ1 hε0 hε1
  refine ⟨hdeg, fun x hx ↦ ?_, happ⟩
  rw [abs_of_nonneg (hIcc x hx).1]; linarith [(hIcc x hx).2]

/-- **QSVT Inverse-Logarithm Block-Encoding Transformation (Section 4.1, `main.tex:517`)**:
given a `Δ`-approximated unitary block encoding `U` of Hermitian `A` with `β • 1 ≤ A ≤ 1`
(`β ∈ (0, 1)`, `0 ≤ Δ ≤ 1`) and `ε ∈ (0, 1 / 2]`, Hermitian QSVT with `logInvEvenPoly_exists`
(even degree `≤ 2 d`) implements an `(ε + 4 · (2 d) · √Δ)`-approximated unitary block encoding of
`(2 log(1/β))⁻¹ • cfc (fun x ↦ Real.log (1 / x)) A`. -/
theorem lemma_logx_qsvt {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {β ε Δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hΔ1 : Δ ≤ 1) {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀ Δ U A) (hA : A.IsHermitian)
    (hA_spec : ((β : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) :
    ∃ (d : ℕ) (φ : Fin (2 * d + 1) → ℝ),
      IsApproxBlockEncoding (false, (false, a₀)) (ε + 4 * ((2 * d : ℕ) : ℝ) * Real.sqrt Δ)
        (qsvtRealUnitary a₀ U φ)
        ((((2 * Real.log (1 / β))⁻¹ : ℝ) : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A) := by
  obtain ⟨d, P, hP_deg, hP_even, hP_bdd, hP_app⟩ := logInvEvenPoly_exists hβ0 hβ1 hε0 hε1
  have hP_par : P.comp (-X) = (-1 : ℝ[X]) ^ (2 * d) * P := by
    rw [Even.neg_one_pow ⟨d, by ring⟩, one_mul]; exact hP_even
  obtain ⟨φ, hĤ_herm, hĤ_norm, hĤ_dist, hqsvt⟩ :=
    hermitian_qsvt_approx hU hA P hP_deg hP_par hP_bdd
  refine ⟨d, φ, hqsvt.mem_unitaryGroup, ?_⟩
  rw [hqsvt.blockExtract_eq]
  let Ĥ : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (blockExtract a₀ U + (blockExtract a₀ U)ᴴ)
  have hAeig : ∀ i : n, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 :=
    (loewner_Icc_iff_eigenvalues hA (a := β) (b := 1)).mp
      ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩
  have hAn : ‖A‖ ≤ 1 := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hβ0.le.trans (hAeig i).1)]
    exact (hAeig i).2
  have hrob : ‖cfc (fun x : ℝ ↦ P.eval x) Ĥ - cfc (fun x : ℝ ↦ P.eval x) A‖ ≤
      4 * ((2 * d : ℕ) : ℝ) * Real.sqrt Δ :=
    norm_cfc_poly_sub_le P hP_deg hP_par hP_bdd hĤ_herm hA hĤ_norm hAn hĤ_dist hΔ1
  have hpoly_err : ‖cfc (fun x : ℝ ↦ P.eval x) A -
      ((((2 * Real.log (1 / β))⁻¹ : ℝ) : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A)‖ ≤ ε := by
    have htarget : ((((2 * Real.log (1 / β))⁻¹ : ℝ) : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A) =
        cfc (fun x : ℝ ↦ Real.log (1 / x) / (2 * Real.log (1 / β))) A := by
      refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
      rw [Matrix.smul_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
      congr 1; push_cast; ring
    rw [htarget]
    refine norm_cfc_sub_cfc_le hA _ _ hε0.le fun i ↦ hP_app _ (hAeig i)
  have htri : cfc (fun x : ℝ ↦ P.eval x) Ĥ -
      ((((2 * Real.log (1 / β))⁻¹ : ℝ) : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A) =
      (cfc (fun x : ℝ ↦ P.eval x) Ĥ - cfc (fun x : ℝ ↦ P.eval x) A) +
      (cfc (fun x : ℝ ↦ P.eval x) A -
        ((((2 * Real.log (1 / β))⁻¹ : ℝ) : ℂ) • cfc (fun x : ℝ ↦ Real.log (1 / x)) A)) := by abel
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith)

end Papers.arxiv_2502_07571
