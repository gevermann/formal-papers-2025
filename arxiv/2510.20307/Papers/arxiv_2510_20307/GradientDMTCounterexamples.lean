module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris, "Ergodic Mutual Information and Outage
   Probability for SIM-Assisted Holographic MIMO Communications", arXiv:2510.20307 (v1),
   https://arxiv.org/abs/2510.20307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20307.OutageGradients
public import Papers.arxiv_2510_20307.FiniteSNRDMT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.CDF

/-!
# Gradient and Finite-SNR DMT Counterexamples for `arXiv:2510.20307v1`

Formalizes compiling, canonical-carrier counterexamples under standard Lean axioms backing
`README.md#formalization-notes` for Sections 7–9 (Lemmas 1–2, Appendices C–D, Theorem 4,
and Appendix E):

1. Lemma 1 (`\label{lemmaGradient1}`, eqs. `(467)–(492)`, Appendix C `(741)`): singular auxiliary
   inverses `K` and `B`, wrong resolvent factor in `dQ_t = -Q_r d(Q_t⁻¹) Q_t`, and mismatch of
   literal `(467)–(482)` against `conjWirtingerGrad_simMeanMI_tx`.
2. Lemma 2 (`\label{lemmaGradient2}`, eqs. `(505)–(527)`, Appendix D): homogeneous fixed-point
   gradient system forcing `0` vs. strictly nonzero true gradients, vanishing `(512)–(518)`
   `γ̃` gradients, and missing `ρ ^ 2` factor causing 5x scaling error and sign reversal in
   `(505)`.
3. Theorem 4 (`\label{Theorem3}`, eq. `(552)`) and Appendix E (`(910)–(927)`): opposite-sign
   threshold `(d - w) G / w → +∞` causing collapse to `0` as `w → 0⁺`, pointwise strict
   disagreement on `1 × 1` isotropic channels, strictly negative fixed-point SNR derivatives
   refuting `(922)` `"unique positive solution"`, and opposite-sign variance derivative `(910)`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexOrder MatrixOrder

/-! ### Private 1 × 1 Dual-SIM and Fixed-Point Helpers -/

private abbrev M1C := Matrix (Fin 1) (Fin 1) ℂ

private noncomputable def arch11 : SIMArchitecture 1 1 1 1 1 1 :=
  ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩

private def phi11 : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
private def psi11 : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1

private lemma one_fin1_ne_zero' : (1 : M1C) ≠ 0 := by
  intro h0; have h00 := congrFun (congrFun h0 0) 0; simp at h00

private lemma posSemidef_smul_one_fin1' {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (1 : M1C)).PosSemidef := by
  have h : (r : ℂ) • (1 : M1C) = r • (1 : M1C) := by ext i j; simp [Complex.real_smul]
  rw [h]; exact Matrix.PosSemidef.one.smul hr

private lemma smul_one_fin1_ne_zero' {r : ℝ} (hr : r ≠ 0) : ((r : ℂ) • (1 : M1C)) ≠ 0 := by
  intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [hr] at h00

private lemma kroneckerResolventR_smul_one_fin1' {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    kroneckerResolventR ((r : ℂ) • (1 : M1C)) c = (((1 + c * r)⁻¹ : ℝ) : ℂ) • (1 : M1C) := by
  rw [kroneckerResolventR_def]; refine Matrix.inv_eq_right_inv ?_
  have hne : (1 : ℂ) + (c : ℂ) * (r : ℂ) ≠ 0 := by
    exact_mod_cast (by nlinarith : 0 < 1 + c * r).ne'
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hne]

private lemma trace_smul_one_mul_resolvent_fin1' {a r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (((a : ℂ) • (1 : M1C)) * kroneckerResolventR ((r : ℂ) • (1 : M1C)) c).trace.re =
      a / (1 + c * r) := by
  rw [kroneckerResolventR_smul_one_fin1' hr hc]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, mul_one, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  ring

private lemma trace_smul_one_mul_resolvent_sq_fin1' {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ((((r : ℂ) • (1 : M1C)) * kroneckerResolventR ((r : ℂ) • (1 : M1C)) c) ^ 2).trace.re =
      (r / (1 + c * r)) ^ 2 := by
  rw [kroneckerResolventR_smul_one_fin1' hr hc, sq]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_one, mul_one, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  ring

private lemma kroneckerFixedPoint_fin1_eqs' {a b α ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hρ : 0 < ρ) :
    let R1 : M1C := (a : ℂ) • 1
    let R2 : M1C := (b : ℂ) • 1
    let p := kroneckerFixedPoint R1 R2 α ρ
    0 < p.1 ∧ 0 < p.2 ∧
      p.1 = α * a / (1 + ρ * p.2 * a) ∧
      p.2 = α * b / (1 + ρ * p.1 * b) ∧
      kroneckerGammaR R1 R2 α ρ = p.1 ^ 2 / α ∧
      kroneckerGammaT R1 R2 α ρ = p.2 ^ 2 / α := by
  dsimp only
  set R1 : M1C := (a : ℂ) • 1; set R2 : M1C := (b : ℂ) • 1
  have hR1 := posSemidef_smul_one_fin1' ha.le
  have hR2 := posSemidef_smul_one_fin1' hb.le
  have hR1_ne := smul_one_fin1_ne_zero' ha.ne'
  have hR2_ne := smul_one_fin1_ne_zero' hb.ne'
  have hp1_pos := kroneckerFixedPoint_fst_pos hR1 hR1_ne hR2 hR2_ne hα hρ
  have hp2_pos := kroneckerFixedPoint_snd_pos hR1 hR1_ne hR2 hR2_ne hα hρ
  have hp1_eq := kroneckerFixedPoint_fst_eq hR1 hR1_ne hR2 hR2_ne hα hρ
  have hp2_eq := kroneckerFixedPoint_snd_eq hR1 hR1_ne hR2 hR2_ne hα hρ
  rw [trace_smul_one_mul_resolvent_fin1' ha.le (mul_pos hρ hp2_pos).le, ← mul_div_assoc] at hp1_eq
  rw [trace_smul_one_mul_resolvent_fin1' hb.le (mul_pos hρ hp1_pos).le, ← mul_div_assoc] at hp2_eq
  have hγR : kroneckerGammaR R1 R2 α ρ = (kroneckerFixedPoint R1 R2 α ρ).1 ^ 2 / α := by
    rw [kroneckerGammaR_def,
      trace_smul_one_mul_resolvent_sq_fin1' ha.le (mul_pos hρ hp2_pos).le, hp1_eq]
    field_simp [hα.ne']
  have hγT : kroneckerGammaT R1 R2 α ρ = (kroneckerFixedPoint R1 R2 α ρ).2 ^ 2 / α := by
    rw [kroneckerGammaT_def,
      trace_smul_one_mul_resolvent_sq_fin1' hb.le (mul_pos hρ hp1_pos).le, hp2_eq]
    field_simp [hα.ne']
  exact ⟨hp1_pos, hp2_pos, hp1_eq, hp2_eq, hγR, hγT⟩

private lemma equivRxCorr_arch11_smul (r : ℝ) :
    equivRxCorr ((r : ℂ) • (1 : M1C)) (arch11.rxMatrix psi11) = (r : ℂ) • (1 : M1C) := by
  have hD : arch11.rxMatrix psi11 = (1 : M1C) := by
    rw [SIMArchitecture.rxMatrix_def, rxSIMMatrix_one_layer,
      show arch11.U₁ = (1 : M1C) from rfl,
      show psi11 0 = (1 : Fin 1 → ℂ) from rfl, layerPhaseMatrix_one, Matrix.mul_one]
  rw [equivRxCorr_def, hD, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private lemma equivTxCorr_arch11_smul (r : ℝ) :
    equivTxCorr ((r : ℂ) • (1 : M1C)) (arch11.txMatrix phi11) = (r : ℂ) • (1 : M1C) := by
  have hP : arch11.txMatrix phi11 = (1 : M1C) := by
    rw [SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer,
      show arch11.W₁ = (1 : M1C) from rfl,
      show phi11 0 = (1 : Fin 1 → ℂ) from rfl, layerPhaseMatrix_one, Matrix.mul_one]
  rw [equivTxCorr_def, hP, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private lemma txSandwich_arch11 (Z : M1C) :
    txSandwich arch11 phi11 0 Z = Z := by
  have h1 : txLeftFactor arch11.W phi11 0 * txRightFactor arch11.W₁ arch11.W phi11 0 =
      (1 : M1C) := by
    have hu := txSIMMatrix_update arch11.W₁ arch11.W phi11 0 (1 : Fin 1 → ℂ)
    rw [show Function.update phi11 0 (1 : Fin 1 → ℂ) = phi11 from by
      ext l m; fin_cases l; rfl] at hu
    rw [txSIMMatrix_one_layer, show phi11 0 = (1 : Fin 1 → ℂ) from rfl,
      show arch11.W₁ = (1 : M1C) from rfl, layerPhaseMatrix_one, Matrix.mul_one,
      Matrix.mul_one] at hu
    exact hu.symm
  have h00 : (txLeftFactor arch11.W phi11 0 0 0) *
      (txRightFactor arch11.W₁ arch11.W phi11 0 0 0) = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h1 0) 0
  ext i j; fin_cases i; fin_cases j
  rw [txSandwich_def]
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  calc
    txRightFactor arch11.W₁ arch11.W phi11 0 0 0 * Z 0 0 *
        txLeftFactor arch11.W phi11 0 0 0
        = (txLeftFactor arch11.W phi11 0 0 0 *
            txRightFactor arch11.W₁ arch11.W phi11 0 0 0) * Z 0 0 := by ring
    _ = Z 0 0 := by rw [h00, one_mul]

private lemma rxSandwich_arch11 (Z : M1C) :
    rxSandwich arch11 psi11 0 Z = Z := by
  have h1 : rxLeftFactor arch11.U₁ arch11.U psi11 0 *
      rxRightFactor arch11.U psi11 0 = (1 : M1C) := by
    have hu := rxSIMMatrix_update arch11.U₁ arch11.U psi11 0 (1 : Fin 1 → ℂ)
    rw [show Function.update psi11 0 (1 : Fin 1 → ℂ) = psi11 from by
      ext k m; fin_cases k; rfl] at hu
    rw [rxSIMMatrix_one_layer, show psi11 0 = (1 : Fin 1 → ℂ) from rfl,
      show arch11.U₁ = (1 : M1C) from rfl, layerPhaseMatrix_one, Matrix.mul_one,
      Matrix.mul_one] at hu
    exact hu.symm
  have h00 : (rxLeftFactor arch11.U₁ arch11.U psi11 0 0 0) *
      (rxRightFactor arch11.U psi11 0 0 0) = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h1 0) 0
  ext i j; fin_cases i; fin_cases j
  rw [rxSandwich_def]
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  calc
    rxRightFactor arch11.U psi11 0 0 0 * Z 0 0 *
        rxLeftFactor arch11.U₁ arch11.U psi11 0 0 0
        = (rxLeftFactor arch11.U₁ arch11.U psi11 0 0 0 *
            rxRightFactor arch11.U psi11 0 0 0) * Z 0 0 := by ring
    _ = Z 0 0 := by rw [h00, one_mul]

private lemma smul_one_fin1_mul (a b : ℝ) :
    ((a : ℂ) • (1 : M1C)) * ((b : ℂ) • (1 : M1C)) = ((a * b : ℝ) : ℂ) • (1 : M1C) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.ofReal_mul]

private lemma smul_one_fin1_pow (a : ℝ) (k : ℕ) :
    ((a : ℂ) • (1 : M1C)) ^ k = ((a ^ k : ℝ) : ℂ) • (1 : M1C) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, smul_one_fin1_mul, pow_succ]

private lemma arch11_txMatrix_eq : arch11.txMatrix phi11 = (1 : M1C) := by
  rw [SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer,
    show phi11 0 = (1 : Fin 1 → ℂ) from rfl, show arch11.W₁ = (1 : M1C) from rfl,
    layerPhaseMatrix_one, Matrix.mul_one]

private lemma arch11_rxMatrix_eq : arch11.rxMatrix psi11 = (1 : M1C) := by
  rw [SIMArchitecture.rxMatrix_def, rxSIMMatrix_one_layer,
    show psi11 0 = (1 : Fin 1 → ℂ) from rfl, show arch11.U₁ = (1 : M1C) from rfl,
    layerPhaseMatrix_one, Matrix.mul_one]

private lemma arch11_rxCorr_one : equivRxCorr (1 : M1C) (arch11.rxMatrix psi11) = 1 := by
  rw [equivRxCorr_def, arch11_rxMatrix_eq, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one]

private lemma arch11_txCorr_one : equivTxCorr (1 : M1C) (arch11.txMatrix phi11) = 1 := by
  rw [equivTxCorr_def, arch11_txMatrix_eq, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]

private lemma isotropicKroneckerFactor_one_inv :
    (1 + isotropicKroneckerFactor 1)⁻¹ = isotropicKroneckerFactor 1 := by
  have h := isotropicKroneckerFactor_eq_one_div zero_lt_one
  rw [one_mul, one_div] at h
  exact h.symm

private lemma isotropicKroneckerFactor_one_sq :
    isotropicKroneckerFactor 1 ^ 2 = 1 - isotropicKroneckerFactor 1 := by
  have h := isotropicKroneckerFactor_quadratic zero_lt_one
  linarith

private lemma fin1_fp_one :
    kroneckerFixedPoint (1 : M1C) (1 : M1C) 1 1 =
      (isotropicKroneckerFactor 1, isotropicKroneckerFactor 1) := by
  have h := kroneckerFixedPoint_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
    zero_lt_one
  rwa [Nat.cast_one, div_one] at h

private lemma fin1_gammaR_one :
    kroneckerGammaR (1 : M1C) (1 : M1C) 1 1 = isotropicKroneckerFactor 1 ^ 2 := by
  have h := kroneckerGammaR_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl zero_lt_one
  rwa [Nat.cast_one, div_one] at h

private lemma fin1_gammaT_one :
    kroneckerGammaT (1 : M1C) (1 : M1C) 1 1 = isotropicKroneckerFactor 1 ^ 2 := by
  have h := kroneckerGammaT_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl zero_lt_one
  rwa [Nat.cast_one, div_one] at h

private lemma arch11_resolvent_one :
    kroneckerResolventR (1 : M1C) (1 * isotropicKroneckerFactor 1) =
      (isotropicKroneckerFactor 1 : ℂ) • (1 : M1C) := by
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  have h' := kroneckerResolventR_smul_one_fin1' (r := 1) (c := 1 * isotropicKroneckerFactor 1)
    zero_le_one (by positivity)
  have hden : (1 + (1 * isotropicKroneckerFactor 1) * 1)⁻¹ = isotropicKroneckerFactor 1 := by
    rw [one_mul, mul_one, isotropicKroneckerFactor_one_inv]
  rw [Complex.ofReal_one, one_smul, hden] at h'
  exact h'

private lemma arch11_delta_one :
    1 - 1 ^ 2 * isotropicKroneckerFactor 1 ^ 2 * isotropicKroneckerFactor 1 ^ 2 =
      isotropicKroneckerFactor 1 * (1 + isotropicKroneckerFactor 1 ^ 2) := by
  set f₀ := isotropicKroneckerFactor 1
  have hsq : f₀ ^ 2 = 1 - f₀ := isotropicKroneckerFactor_one_sq
  calc 1 - 1 ^ 2 * f₀ ^ 2 * f₀ ^ 2 = (1 - f₀ ^ 2) * (1 + f₀ ^ 2) := by ring
    _ = f₀ * (1 + f₀ ^ 2) := by linear_combination -(1 + f₀ ^ 2) * hsq

private lemma arch11_tx_diag_res_sq :
    Matrix.diag ((txSandwich arch11 phi11 0
      (kroneckerResolventR (equivTxCorr (1 : M1C) (arch11.txMatrix phi11))
        (1 * (kroneckerFixedPoint (equivRxCorr (1 : M1C) (arch11.rxMatrix psi11))
          (equivTxCorr (1 : M1C) (arch11.txMatrix phi11)) 1 1).1) ^ 2 *
        (arch11.txMatrix phi11)ᴴ * 1))ᴴ) 0 =
      ((isotropicKroneckerFactor 1 ^ 2 : ℝ) : ℂ) := by
  rw [arch11_rxCorr_one, arch11_txCorr_one, fin1_fp_one, arch11_resolvent_one,
    arch11_txMatrix_eq, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one,
    smul_one_fin1_pow, txSandwich_arch11, Matrix.diag_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]

private lemma arch11_rx_diag_res_sq :
    Matrix.diag ((rxSandwich arch11 psi11 0
      (1 * (arch11.rxMatrix psi11)ᴴ *
        kroneckerResolventR (equivRxCorr (1 : M1C) (arch11.rxMatrix psi11))
          (1 * (kroneckerFixedPoint (equivRxCorr (1 : M1C) (arch11.rxMatrix psi11))
            (equivTxCorr (1 : M1C) (arch11.txMatrix phi11)) 1 1).2) ^ 2))ᴴ) 0 =
      ((isotropicKroneckerFactor 1 ^ 2 : ℝ) : ℂ) := by
  rw [arch11_rxCorr_one, arch11_txCorr_one, fin1_fp_one, arch11_resolvent_one,
    arch11_rxMatrix_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul,
    smul_one_fin1_pow, rxSandwich_arch11, Matrix.diag_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]

private lemma arch11_tx_diag_res_mul_sq :
    let RbarT := equivTxCorr (1 : M1C) (arch11.txMatrix phi11)
    let RbarR := equivRxCorr (1 : M1C) (arch11.rxMatrix psi11)
    let St := kroneckerResolventR RbarT (1 * (kroneckerFixedPoint RbarR RbarT 1 1).1)
    Matrix.diag ((txSandwich arch11 phi11 0
      ((St * RbarT * St ^ 2) * (arch11.txMatrix phi11)ᴴ * 1))ᴴ) 0 =
      ((isotropicKroneckerFactor 1 ^ 3 : ℝ) : ℂ) := by
  dsimp only
  rw [arch11_rxCorr_one, arch11_txCorr_one, fin1_fp_one, arch11_resolvent_one,
    arch11_txMatrix_eq, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
    smul_one_fin1_pow, smul_one_fin1_mul, txSandwich_arch11, Matrix.diag_apply,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    show isotropicKroneckerFactor 1 * isotropicKroneckerFactor 1 ^ 2 =
      isotropicKroneckerFactor 1 ^ 3 by ring]

private lemma arch11_trace_cube :
    let RbarT := equivTxCorr (1 : M1C) (arch11.txMatrix phi11)
    let RbarR := equivRxCorr (1 : M1C) (arch11.rxMatrix psi11)
    let St := kroneckerResolventR RbarT (1 * (kroneckerFixedPoint RbarR RbarT 1 1).1)
    ((RbarT * St) ^ 3).trace.re = isotropicKroneckerFactor 1 ^ 3 := by
  dsimp only
  rw [arch11_rxCorr_one, arch11_txCorr_one, fin1_fp_one, arch11_resolvent_one, Matrix.one_mul,
    smul_one_fin1_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
    smul_eq_mul, mul_one, Complex.ofReal_re]

private lemma arch11_grad_simMeanMI_tx :
    Matrix.conjWirtingerGrad
      (fun v ↦ simMeanMI arch11 1 1 1 1 (Function.update phi11 0 v) psi11)
      (phi11 0) 0 = (isotropicKroneckerFactor 1 : ℂ) ^ 2 := by
  rw [conjWirtingerGrad_simMeanMI_tx arch11 Matrix.PosSemidef.one Matrix.PosSemidef.one
    phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [arch11_rxCorr_one, arch11_txCorr_one, Pi.smul_apply, smul_eq_mul, Matrix.diag_apply,
    txSandwich_arch11, fin1_fp_one]
  dsimp only
  rw [arch11_resolvent_one, one_mul, arch11_txMatrix_eq, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, sq]

private lemma arch11_grad_fp_fst_tx :
    let f₀ := isotropicKroneckerFactor 1
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
      (equivRxCorr 1 (arch11.rxMatrix psi11))
      (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 1).1) (phi11 0) 0 =
      ((-(f₀ ^ 3 / (1 + f₀ ^ 2)) : ℝ) : ℂ) := by
  rw [conjWirtingerGrad_kroneckerFixedPoint_fst_tx arch11 Matrix.PosSemidef.one
    Matrix.PosSemidef.one phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, arch11_tx_diag_res_sq, arch11_rxCorr_one, arch11_txCorr_one,
    fin1_gammaR_one, fin1_gammaT_one, ← Complex.ofReal_mul, Complex.ofReal_inj, arch11_delta_one]
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  field_simp [hf₀_pos.ne', (by positivity : 1 + isotropicKroneckerFactor 1 ^ 2 ≠ 0)]

private lemma arch11_grad_fp_snd_tx :
    let f₀ := isotropicKroneckerFactor 1
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
      (equivRxCorr 1 (arch11.rxMatrix psi11))
      (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 1).2) (phi11 0) 0 =
      ((f₀ / (1 + f₀ ^ 2) : ℝ) : ℂ) := by
  rw [conjWirtingerGrad_kroneckerFixedPoint_snd_tx arch11 Matrix.PosSemidef.one
    Matrix.PosSemidef.one phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, arch11_tx_diag_res_sq, arch11_rxCorr_one, arch11_txCorr_one,
    fin1_gammaR_one, fin1_gammaT_one, ← Complex.ofReal_mul, Complex.ofReal_inj, arch11_delta_one]
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  field_simp [hf₀_pos.ne', (by positivity : 1 + isotropicKroneckerFactor 1 ^ 2 ≠ 0)]

private lemma arch11_grad_fp_fst_rx :
    let f₀ := isotropicKroneckerFactor 1
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
      (equivRxCorr 1 (arch11.rxMatrix (Function.update psi11 0 v)))
      (equivTxCorr 1 (arch11.txMatrix phi11)) 1 1).1) (psi11 0) 0 =
      ((f₀ / (1 + f₀ ^ 2) : ℝ) : ℂ) := by
  rw [conjWirtingerGrad_kroneckerFixedPoint_fst_rx arch11 Matrix.PosSemidef.one
    Matrix.PosSemidef.one phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, arch11_rx_diag_res_sq, arch11_rxCorr_one, arch11_txCorr_one,
    fin1_gammaR_one, fin1_gammaT_one, ← Complex.ofReal_mul, Complex.ofReal_inj, arch11_delta_one]
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  field_simp [hf₀_pos.ne', (by positivity : 1 + isotropicKroneckerFactor 1 ^ 2 ≠ 0)]

private lemma arch11_grad_fp_snd_rx :
    let f₀ := isotropicKroneckerFactor 1
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
      (equivRxCorr 1 (arch11.rxMatrix (Function.update psi11 0 v)))
      (equivTxCorr 1 (arch11.txMatrix phi11)) 1 1).2) (psi11 0) 0 =
      ((-(f₀ ^ 3 / (1 + f₀ ^ 2)) : ℝ) : ℂ) := by
  rw [conjWirtingerGrad_kroneckerFixedPoint_snd_rx arch11 Matrix.PosSemidef.one
    Matrix.PosSemidef.one phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, arch11_rx_diag_res_sq, arch11_rxCorr_one, arch11_txCorr_one,
    fin1_gammaR_one, fin1_gammaT_one, ← Complex.ofReal_mul, Complex.ofReal_inj, arch11_delta_one]
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  field_simp [hf₀_pos.ne', (by positivity : 1 + isotropicKroneckerFactor 1 ^ 2 ≠ 0)]

private lemma arch11_grad_gammaT_tx :
    let f₀ := isotropicKroneckerFactor 1
    Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT (equivRxCorr 1 (arch11.rxMatrix psi11))
      (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 1) (phi11 0) 0 =
      ((2 * f₀ ^ 3 + 2 * f₀ ^ 6 / (1 + f₀ ^ 2) : ℝ) : ℂ) := by
  rw [conjWirtingerGrad_kroneckerGammaT_tx arch11 Matrix.PosSemidef.one Matrix.PosSemidef.one
    phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    arch11_tx_diag_res_mul_sq, arch11_tx_diag_res_sq, arch11_trace_cube, arch11_rxCorr_one,
    arch11_txCorr_one, fin1_gammaR_one, fin1_gammaT_one, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj, arch11_delta_one]
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  field_simp [hf₀_pos.ne', (by positivity : 1 + isotropicKroneckerFactor 1 ^ 2 ≠ 0)]

private lemma arch11_grad_gammaT_rx :
    let f₀ := isotropicKroneckerFactor 1
    Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
      (equivRxCorr 1 (arch11.rxMatrix (Function.update psi11 0 v)))
      (equivTxCorr 1 (arch11.txMatrix phi11)) 1 1) (psi11 0) 0 =
      ((-(2 * f₀ ^ 4 / (1 + f₀ ^ 2)) : ℝ) : ℂ) := by
  rw [conjWirtingerGrad_kroneckerGammaT_rx arch11 Matrix.PosSemidef.one Matrix.PosSemidef.one
    phi11 psi11 0 (by rw [arch11_rxCorr_one]; exact one_fin1_ne_zero')
    (by rw [arch11_txCorr_one]; exact one_fin1_ne_zero') one_pos one_pos]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, arch11_rx_diag_res_sq, arch11_trace_cube, arch11_rxCorr_one,
    arch11_txCorr_one, fin1_gammaR_one, fin1_gammaT_one, ← Complex.ofReal_mul, Complex.ofReal_inj,
    arch11_delta_one]
  have hf₀_pos := isotropicKroneckerFactor_pos zero_lt_one
  field_simp [hf₀_pos.ne', (by positivity : 1 + isotropicKroneckerFactor 1 ^ 2 ≠ 0)]

/-! ### 1. Lemma 1 (`\label{lemmaGradient1}`, App. C) Counterexamples -/

/-- At `Nr = Nt = M = N = 1`, `RR = RT = D = P = 1`, and `ρ = 2` (with positive fixed-point
parameter `e = δ = isotropicKroneckerFactor 2 = 1 / 2`), the matrices `I + (Nr/Nt) e (-ρ) R̄_T`
and `I + δ (-ρ) R̄_R` inverted to form `K` and `B` in `(490)–(492)` vanish identically (`det = 0`),
whereas the true resolvent matrix `I + ρ e R̄_T = 2 • 1` is positive definite. -/
theorem lemma1_singular_resolvent_K_B :
    let e := isotropicKroneckerFactor 2
    let invK : Matrix (Fin 1) (Fin 1) ℂ :=
      1 + (((1 / 1 : ℝ) * e * (-2) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let invB : Matrix (Fin 1) (Fin 1) ℂ :=
      1 + ((e * (-2) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let trueMat : Matrix (Fin 1) (Fin 1) ℂ :=
      1 + ((2 * e : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    invK = 0 ∧ invB = 0 ∧ invK.det = 0 ∧ trueMat.PosDef ∧ trueMat.det = 2 := by
  dsimp only
  have hf2 : isotropicKroneckerFactor 2 = 1 / 2 := by
    rw [isotropicKroneckerFactor_def]
    have h9 : Real.sqrt (1 + 4 * 2) = 3 := by
      rw [show (1 + 4 * (2 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]; norm_num
  have h2e : ((2 * isotropicKroneckerFactor 2 : ℝ) : ℂ) = 1 := by
    rw [hf2]; norm_num
  have hneg : (((1 / 1 : ℝ) * isotropicKroneckerFactor 2 * (-2) : ℝ) : ℂ) = -1 := by
    rw [hf2]; norm_num
  have hneg' : ((isotropicKroneckerFactor 2 * (-2) : ℝ) : ℂ) = -1 := by
    rw [hf2]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hneg]; simp
  · rw [hneg']; simp
  · rw [hneg]; simp
  · rw [h2e, one_smul]; exact Matrix.PosDef.one.add_posSemidef Matrix.PosSemidef.one
  · rw [h2e, one_smul, show (1 : M1C) + 1 = (2 : ℂ) • (1 : M1C) from by ext i j; simp; ring]
    simp

/-- On `Nr = Nt = 2` with `RR = !![1, 0; 0, 0]`, `RT = 1`, `α = 1`, and `ρ = 1`, the paper's
`(296)–(299)` resolvents `Q_r = (-ρ (I + f̃ R̄_R))⁻¹` and `Q_t = (-ρ (I + f R̄_T))⁻¹` satisfy
`Q_r ≠ Q_t` (specifically `Q_r 1 1 = -1 ≠ -(1 + f)⁻¹ = Q_t 1 1`), so the Appendix C `(741)`
differential identity `dQ_t = -Q_r d(Q_t⁻¹) Q_t` fails even when `Nr = Nt` (while for `Nr ≠ Nt`
the matrix product `Q_r * d(Q_t⁻¹) * Q_t` is not conformable). -/
theorem lemma1_appC_dQt_wrong_matrix :
    let RR : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let RT : Matrix (Fin 2) (Fin 2) ℂ := 1
    let p := kroneckerFixedPoint RR RT 1 1
    let Qr : Matrix (Fin 2) (Fin 2) ℂ := (-((1 : ℂ) • (1 + (p.2 : ℂ) • RR)))⁻¹
    let Qt : Matrix (Fin 2) (Fin 2) ℂ := (-((1 : ℂ) • (1 + (p.1 : ℂ) • RT)))⁻¹
    Qr ≠ Qt ∧ -Qr * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Qt ≠
      -Qt * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Qt := by
  dsimp only
  set RR : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  set RT : Matrix (Fin 2) (Fin 2) ℂ := 1
  set p := kroneckerFixedPoint RR RT 1 1
  set Qr : Matrix (Fin 2) (Fin 2) ℂ := (-((1 : ℂ) • (1 + (p.2 : ℂ) • RR)))⁻¹
  set Qt : Matrix (Fin 2) (Fin 2) ℂ := (-((1 : ℂ) • (1 + (p.1 : ℂ) • RT)))⁻¹
  have hRR_psd : RR.PosSemidef := by
    let u : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    have hu : RR = u * uᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [RR, u, Matrix.mul_apply]
    rw [hu]; exact Matrix.posSemidef_self_mul_conjTranspose u
  have hRR_ne : RR ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [RR] at h00
  have hRT_ne : RT ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [RT] at h00
  have hp1_pos : 0 < p.1 :=
    kroneckerFixedPoint_fst_pos hRR_psd hRR_ne Matrix.PosSemidef.one hRT_ne one_pos one_pos
  have hp2_pos : 0 < p.2 :=
    kroneckerFixedPoint_snd_pos hRR_psd hRR_ne Matrix.PosSemidef.one hRT_ne one_pos one_pos
  have h1p2_ne : 1 + p.2 ≠ 0 := by linarith
  have h1p1_ne : 1 + p.1 ≠ 0 := by linarith
  have hA : -((1 : ℂ) • (1 + (p.2 : ℂ) • RR)) =
      Matrix.diagonal ![(-((1 + p.2 : ℝ) : ℂ)), (-1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [RR]
  have hQr_val : Qr = Matrix.diagonal ![(-((1 + p.2)⁻¹ : ℝ) : ℂ), (-1 : ℂ)] := by
    have hprod00 : (-((1 + p.2 : ℝ) : ℂ)) * (-((1 + p.2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [neg_mul_neg, ← Complex.ofReal_mul, mul_inv_cancel₀ h1p2_ne, Complex.ofReal_one]
    dsimp only [Qr]; rw [hA]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply] using hprod00
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply]
  have hB : -((1 : ℂ) • (1 + (p.1 : ℂ) • RT)) =
      (-((1 + p.1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [RT]
  have hQt_val : Qt = (-((1 + p.1)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [Qt]; rw [hB]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, neg_mul_neg,
      ← Complex.ofReal_mul, mul_inv_cancel₀ h1p1_ne, Complex.ofReal_one, one_smul]
  have hQr11 : Qr 1 1 = -1 := by rw [hQr_val]; simp
  have hQr10 : Qr 1 0 = 0 := by rw [hQr_val]; simp
  have hQt10 : Qt 1 0 = 0 := by rw [hQt_val]; simp
  have hQt01 : Qt 0 1 = 0 := by rw [hQt_val]; simp
  have hQt11 : Qt 1 1 = (-((1 + p.1)⁻¹ : ℝ) : ℂ) := by rw [hQt_val]; simp
  have hinv_lt : (1 + p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_pos : 0 < (1 + p.1)⁻¹ := inv_pos.mpr (by linarith)
  have hQr_ne_Qt : Qr ≠ Qt := by
    intro h0
    have h11 := congrFun (congrFun h0 1) 1
    rw [hQr11, hQt11] at h11
    have hre := congrArg Complex.re h11
    simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  refine ⟨hQr_ne_Qt, fun heq ↦ ?_⟩
  dsimp only [RT] at heq
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.neg_mul, Matrix.neg_mul, neg_inj] at heq
  have h11 := congrFun (congrFun heq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hQr10, hQt10, hQr11, hQt11, hQt01,
    zero_mul, zero_add, neg_mul_neg, one_mul] at h11
  rw [← Complex.ofReal_mul] at h11
  have hre := congrArg Complex.re h11
  rw [Complex.ofReal_re, Complex.ofReal_re] at hre
  nlinarith

/-- Literal evaluation of the `1 × 1` `(479)–(482)` auxiliary fixed-point equation for `de` in
Lemma 1 (`Nr = Nt = M = N = 1`, `RR = RT = D = P = 1`, `ρ = 1`, `e = δ = f₀`). -/
noncomputable def paperLemma1Eq (de : ℝ) : Prop :=
  let f₀ := isotropicKroneckerFactor 1
  let Qr := -(1 + f₀)⁻¹
  let Qt := -(1 + f₀)⁻¹
  de = -Qr ^ 2 * (Qt - Qt ^ 2 * de - f₀ * Qt ^ 2)

/-- Literal evaluation of the `1 × 1` Lemma 1 eqs. `(467)–(471)` gradient expression as a function
of `de = ∂e / ∂(φ^{l*})`. -/
noncomputable def paperLemma1Grad (de : ℝ) : ℝ :=
  let f₀ := isotropicKroneckerFactor 1
  let Qt := -(1 + f₀)⁻¹
  let K := (1 + f₀ * (-1))⁻¹
  f₀ * K + (1 + f₀) * Qt + (K - (1 + f₀) * Qt ^ 2 - f₀) * de - f₀ * (1 + f₀) * Qt ^ 2

/-- Explicit formula for `paperLemma1Grad`. -/
theorem paperLemma1Grad_def (de : ℝ) :
    paperLemma1Grad de =
      let f₀ := isotropicKroneckerFactor 1
      let Qt := -(1 + f₀)⁻¹
      let K := (1 + f₀ * (-1))⁻¹
      f₀ * K + (1 + f₀) * Qt + (K - (1 + f₀) * Qt ^ 2 - f₀) * de - f₀ * (1 + f₀) * Qt ^ 2 := by
  rfl

private lemma paperLemma1Eq_iff (de : ℝ) :
    paperLemma1Eq de ↔ de = isotropicKroneckerFactor 1 ^ 2 := by
  set f₀ := isotropicKroneckerFactor 1
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos zero_lt_one
  have h1f : (1 + f₀)⁻¹ = f₀ := isotropicKroneckerFactor_one_inv
  have hsq : f₀ ^ 2 = 1 - f₀ := isotropicKroneckerFactor_one_sq
  have hdef : paperLemma1Eq de ↔
      de = -(-(1 + f₀)⁻¹) ^ 2 * (-(1 + f₀)⁻¹ - (-(1 + f₀)⁻¹) ^ 2 * de - f₀ * (-(1 + f₀)⁻¹) ^ 2) :=
    Iff.rfl
  rw [hdef, h1f]
  have hΔ_eq : 1 - f₀ ^ 4 = f₀ * (1 + f₀ ^ 2) := by
    calc 1 - f₀ ^ 4 = (1 - f₀ ^ 2) * (1 + f₀ ^ 2) := by ring
      _ = f₀ * (1 + f₀ ^ 2) := by linear_combination -(1 + f₀ ^ 2) * hsq
  have h1f2_pos : 0 < 1 + f₀ ^ 2 := by positivity
  constructor
  · intro heq
    have hlin : (1 - f₀ ^ 4) * de = f₀ ^ 3 * (1 + f₀ ^ 2) := by linarith
    rw [hΔ_eq] at hlin
    exact mul_left_cancel₀ (mul_ne_zero hf₀_pos.ne' h1f2_pos.ne') (by linarith :
      (f₀ * (1 + f₀ ^ 2)) * de = (f₀ * (1 + f₀ ^ 2)) * f₀ ^ 2)
  · intro hde; rw [hde]
    have hq1 : f₀ ^ 2 + f₀ = 1 := by linarith
    calc f₀ ^ 2 = f₀ ^ 2 * (f₀ + f₀ ^ 2) := by rw [add_comm, hq1, mul_one]
      _ = f₀ ^ 3 + f₀ ^ 4 * (f₀ ^ 2 + f₀) := by rw [hq1]; ring
      _ = -(-f₀) ^ 2 * (-f₀ - (-f₀) ^ 2 * f₀ ^ 2 - f₀ * (-f₀) ^ 2) := by ring

private lemma paperLemma1Grad_simp (de : ℝ) :
    let f₀ := isotropicKroneckerFactor 1
    paperLemma1Grad de = f₀ + (1 + f₀ ^ 2) * de - f₀ ^ 2 := by
  set f₀ := isotropicKroneckerFactor 1
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos zero_lt_one
  have h1f : (1 + f₀)⁻¹ = f₀ := isotropicKroneckerFactor_one_inv
  have hsq : f₀ ^ 2 = 1 - f₀ := isotropicKroneckerFactor_one_sq
  have hq : f₀ ^ 2 + f₀ - 1 = 0 := by linarith
  have hdef : paperLemma1Grad de = f₀ * (1 + f₀ * (-1))⁻¹ + (1 + f₀) * (-(1 + f₀)⁻¹) +
      ((1 + f₀ * (-1))⁻¹ - (1 + f₀) * (-(1 + f₀)⁻¹) ^ 2 - f₀) * de -
      f₀ * (1 + f₀) * (-(1 + f₀)⁻¹) ^ 2 := rfl
  rw [hdef, h1f]
  have hinv : (1 + f₀ * (-1))⁻¹ = (f₀ ^ 2)⁻¹ := by congr 1; linarith
  have hmul1 : f₀ * (1 + f₀) = 1 := by
    have := mul_inv_cancel₀ (by positivity : 1 + f₀ ≠ 0); rw [h1f] at this; linarith
  have hcoeff : (f₀ ^ 2)⁻¹ - (1 + f₀) * (-f₀) ^ 2 - f₀ = 1 + f₀ ^ 2 := by
    field_simp [(sq_pos_of_pos hf₀_pos).ne']
    linear_combination (-f₀ ^ 3 - f₀ ^ 2 - f₀ - 1) * hq
  have hf0_inv : f₀ * (f₀ ^ 2)⁻¹ = 1 + f₀ := by
    rw [show f₀ * (f₀ ^ 2)⁻¹ = f₀⁻¹ by field_simp [hf₀_pos.ne']]
    conv_lhs => rw [← h1f]
    rw [inv_inv]
  rw [hinv, hcoeff, hf0_inv]
  have heq_neg : (-f₀) ^ 2 = f₀ ^ 2 := by ring
  rw [heq_neg, show f₀ * (1 + f₀) * f₀ ^ 2 = (f₀ * (1 + f₀)) * f₀ ^ 2 by ring, hmul1]
  linarith [hsq]

/-- On the `1 × 1` dual-SIM configuration (`arch11`, `RR = RT = 1`, `φ = ψ = 1`, `α = ρ = 1`),
the true gradient `conjWirtingerGrad_simMeanMI_tx` equals `(f₀ ^ 2 : ℂ)`, whereas:
1. Solving Lemma 1's `(479)–(482)` yields `de = f₀ ^ 2 > 0` (opposite sign to the true
   `∂f / ∂(φ*) = -f₀ ^ 3 / (1 + f₀ ^ 2) < 0`) and evaluates `(467)–(471)` to `2 * f₀ ^ 2 ≠ f₀ ^ 2`;
2. Evaluating `(467)–(471)` at the true `∂f / ∂(φ*)` yields `0 ≠ f₀ ^ 2`. -/
theorem lemma1_literal_gradient_counterexample :
    let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let f₀ := isotropicKroneckerFactor 1
    let trueGrad := Matrix.conjWirtingerGrad
      (fun v ↦ simMeanMI arch 1 1 1 1 (Function.update φ 0 v) ψ) (φ 0) 0
    let trueDf := (Matrix.conjWirtingerGrad
      (fun v ↦ (kroneckerFixedPoint (equivRxCorr 1 (arch.rxMatrix ψ))
        (equivTxCorr 1 (arch.txMatrix (Function.update φ 0 v))) 1 1).1) (φ 0) 0).re
    trueGrad = (f₀ ^ 2 : ℂ) ∧
    trueDf = -(f₀ ^ 3 / (1 + f₀ ^ 2)) ∧
    ¬ paperLemma1Eq trueDf ∧
    (∀ de, paperLemma1Eq de ↔ de = f₀ ^ 2) ∧
    paperLemma1Grad (f₀ ^ 2) = 2 * f₀ ^ 2 ∧
    paperLemma1Grad trueDf = 0 ∧
    (paperLemma1Grad (f₀ ^ 2) : ℂ) ≠ trueGrad ∧
    (paperLemma1Grad trueDf : ℂ) ≠ trueGrad := by
  dsimp only
  set f₀ := isotropicKroneckerFactor 1
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos zero_lt_one
  have hsq : f₀ ^ 2 = 1 - f₀ := isotropicKroneckerFactor_one_sq
  have hTrueGrad : Matrix.conjWirtingerGrad
      (fun v ↦ simMeanMI arch11 1 1 1 1 (Function.update phi11 0 v) psi11) (phi11 0) 0 =
      (f₀ ^ 2 : ℂ) := arch11_grad_simMeanMI_tx
  have hTrueDf : (Matrix.conjWirtingerGrad
      (fun v ↦ (kroneckerFixedPoint (equivRxCorr 1 (arch11.rxMatrix psi11))
        (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 1).1)
      (phi11 0) 0).re = -(f₀ ^ 3 / (1 + f₀ ^ 2)) := by
    rw [arch11_grad_fp_fst_tx, Complex.ofReal_re]
  have hG1 : paperLemma1Grad (f₀ ^ 2) = 2 * f₀ ^ 2 := by
    rw [paperLemma1Grad_simp]
    calc f₀ + (1 + f₀ ^ 2) * f₀ ^ 2 - f₀ ^ 2 = f₀ + f₀ ^ 2 * f₀ ^ 2 := by ring
      _ = f₀ + (1 - f₀) * f₀ ^ 2 := by rw [← hsq]
      _ = f₀ + f₀ ^ 2 - f₀ * (1 - f₀) := by rw [hsq]; ring
      _ = 2 * f₀ ^ 2 := by linarith
  have hG2 : paperLemma1Grad (-(f₀ ^ 3 / (1 + f₀ ^ 2))) = 0 := by
    rw [paperLemma1Grad_simp]
    change f₀ + (1 + f₀ ^ 2) * (-(f₀ ^ 3 / (1 + f₀ ^ 2))) - f₀ ^ 2 = 0
    have h1f2 : 1 + f₀ ^ 2 ≠ 0 := by positivity
    rw [mul_neg, mul_div_cancel₀ _ h1f2]
    calc f₀ + -f₀ ^ 3 - f₀ ^ 2 = f₀ * (1 - f₀ - f₀ ^ 2) := by ring
      _ = 0 := by rw [show 1 - f₀ - f₀ ^ 2 = 0 by linarith, mul_zero]
  have hG2_true : paperLemma1Grad
      ((Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
        (equivRxCorr 1 (arch11.rxMatrix psi11))
        (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 1).1)
        (phi11 0) 0).re) = 0 := by
    rw [hTrueDf, hG2]
  refine ⟨hTrueGrad, hTrueDf, fun heq ↦ ?_, paperLemma1Eq_iff, hG1, hG2_true, ?_, ?_⟩
  · have h0 : -(f₀ ^ 3 / (1 + f₀ ^ 2)) = f₀ ^ 2 :=
      (paperLemma1Eq_iff _).mp ((congrArg paperLemma1Eq hTrueDf).mp heq)
    have hpos : 0 < f₀ ^ 3 / (1 + f₀ ^ 2) := by positivity
    linarith [sq_pos_of_pos hf₀_pos]
  · intro heq
    have heq' : ((2 * f₀ ^ 2 : ℝ) : ℂ) = ((f₀ ^ 2 : ℝ) : ℂ) := by
      rw [← hG1]; exact (heq.trans hTrueGrad).trans (by push_cast; rfl)
    have hre := congrArg Complex.re heq'
    simp only [Complex.ofReal_re] at hre
    linarith [sq_pos_of_pos hf₀_pos]
  · intro heq
    have heq' : (0 : ℂ) = ((f₀ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_zero, ← hG2_true]
      exact (heq.trans hTrueGrad).trans (by push_cast; rfl)
    have hre := congrArg Complex.re heq'
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    linarith [sq_pos_of_pos hf₀_pos]

/-! ### 2. Lemma 2 (`\label{lemmaGradient2}`, App. D) Counterexamples -/

/-- The homogeneous fixed-point differential system `(523)–(526)` in Lemma 2
(`df = -(ρ γ) dft` and `dft = -(ρ γ̃) df`) admits only the trivial solution `(0, 0)` whenever the
canonical hypotheses hold (`ρ ^ 2 * γ * γ̃ < 1`). Meanwhile, on `arch11`, `RR = RT = 1`,
`φ = ψ = 1`, `α = ρ = 1`, all four true fixed-point Wirtinger gradients are strictly nonzero. -/
theorem lemma2_homogeneous_system_forces_zero :
    (∀ {ιR : Type*} {ιT : Type*} [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
        (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ),
        RbarR.PosSemidef → RbarR ≠ 0 → RbarT.PosSemidef → RbarT ≠ 0 → 0 < α → 0 < ρ →
        ∀ df dft : ℂ,
          df = -((ρ * kroneckerGammaR RbarR RbarT α ρ : ℝ) : ℂ) * dft →
          dft = -((ρ * kroneckerGammaT RbarR RbarT α ρ : ℝ) : ℂ) * df →
          df = 0 ∧ dft = 0) ∧
    (let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
     let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
     let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
     let f₀ := isotropicKroneckerFactor 1
     Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint (equivRxCorr 1 (arch.rxMatrix ψ))
       (equivTxCorr 1 (arch.txMatrix (Function.update φ 0 v))) 1 1).1) (φ 0) 0 =
       ((-(f₀ ^ 3 / (1 + f₀ ^ 2)) : ℝ) : ℂ) ∧
     Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint (equivRxCorr 1 (arch.rxMatrix ψ))
       (equivTxCorr 1 (arch.txMatrix (Function.update φ 0 v))) 1 1).2) (φ 0) 0 =
       ((f₀ / (1 + f₀ ^ 2) : ℝ) : ℂ) ∧
     Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
       (equivRxCorr 1 (arch.rxMatrix (Function.update ψ 0 v)))
       (equivTxCorr 1 (arch.txMatrix φ)) 1 1).1) (ψ 0) 0 =
       ((f₀ / (1 + f₀ ^ 2) : ℝ) : ℂ) ∧
     Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
       (equivRxCorr 1 (arch.rxMatrix (Function.update ψ 0 v)))
       (equivTxCorr 1 (arch.txMatrix φ)) 1 1).2) (ψ 0) 0 =
       ((-(f₀ ^ 3 / (1 + f₀ ^ 2)) : ℝ) : ℂ)) := by
  constructor
  · intro ιR ιT _ _ _ _ RbarR RbarT α ρ hRR hRR_ne hRT hRT_ne hα hρ df dft h1 h2
    have hlt := sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα hρ
    have hΔ_ne : (1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ *
        kroneckerGammaT RbarR RbarT α ρ : ℂ) ≠ 0 := by
      exact_mod_cast (sub_pos.mpr hlt).ne'
    have hmul : (1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ *
        kroneckerGammaT RbarR RbarT α ρ : ℂ) * df = 0 := by
      calc (1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ *
            kroneckerGammaT RbarR RbarT α ρ : ℂ) * df
          = df - ((ρ * kroneckerGammaR RbarR RbarT α ρ : ℝ) : ℂ) *
              (((ρ * kroneckerGammaT RbarR RbarT α ρ : ℝ) : ℂ) * df) := by
            push_cast; ring
        _ = df - (-((ρ * kroneckerGammaR RbarR RbarT α ρ : ℝ) : ℂ) *
              (-((ρ * kroneckerGammaT RbarR RbarT α ρ : ℝ) : ℂ) * df)) := by ring
        _ = 0 := by rw [← h2, ← h1, sub_self]
    have hdf0 : df = 0 := (mul_eq_zero.mp hmul).resolve_left hΔ_ne
    exact ⟨hdf0, by rw [h2, hdf0, mul_zero]⟩
  · exact ⟨arch11_grad_fp_fst_tx, arch11_grad_fp_snd_tx,
      arch11_grad_fp_fst_rx, arch11_grad_fp_snd_rx⟩

/-- On `arch11`, `RR = RT = 1`, `φ = ψ = 1`, `α = ρ = 1`:
1. In `(512)–(514)`, the direct terms `(2 / Nt - 2 ρ / Nt)` cancel identically to `0`, and `(523)`
   forces `∇f = 0`, giving `0`, whereas `conjWirtingerGrad_kroneckerGammaT_tx ≠ 0`.
2. In `(518)`, `(525)` forces `∇f = 0`, giving `0`, whereas
   `conjWirtingerGrad_kroneckerGammaT_rx ≠ 0`.
-/
theorem lemma2_gammaT_tx_rx_nonzero :
    let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let f₀ := isotropicKroneckerFactor 1
    let gT_tx := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
      (equivRxCorr 1 (arch.rxMatrix ψ))
      (equivTxCorr 1 (arch.txMatrix (Function.update φ 0 v))) 1 1) (φ 0) 0
    let gT_rx := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
      (equivRxCorr 1 (arch.rxMatrix (Function.update ψ 0 v)))
      (equivTxCorr 1 (arch.txMatrix φ)) 1 1) (ψ 0) 0
    gT_tx = ((2 * f₀ ^ 3 + 2 * f₀ ^ 6 / (1 + f₀ ^ 2) : ℝ) : ℂ) ∧ gT_tx ≠ 0 ∧
    gT_rx = ((-(2 * f₀ ^ 4 / (1 + f₀ ^ 2)) : ℝ) : ℂ) ∧ gT_rx ≠ 0 := by
  dsimp only
  have hf₀_pos : 0 < isotropicKroneckerFactor 1 := isotropicKroneckerFactor_pos zero_lt_one
  refine ⟨arch11_grad_gammaT_tx, ?_, arch11_grad_gammaT_rx, ?_⟩
  · intro h0
    have h1 : ((2 * isotropicKroneckerFactor 1 ^ 3 +
        2 * isotropicKroneckerFactor 1 ^ 6 / (1 + isotropicKroneckerFactor 1 ^ 2) : ℝ) : ℂ) = 0 :=
      arch11_grad_gammaT_tx.symm.trans h0
    exact (Complex.ofReal_ne_zero.mpr (by positivity)) h1
  · intro h0
    have h1 : ((-(2 * isotropicKroneckerFactor 1 ^ 4 /
        (1 + isotropicKroneckerFactor 1 ^ 2)) : ℝ) : ℂ) = 0 :=
      arch11_grad_gammaT_rx.symm.trans h0
    exact (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))) h1

/-- Counterexample to Lemma 2 eq. `(505)` `∇_i V = (γ̃ ∇_i γ + γ ∇_i γ̃) / (1 - γ γ̃)`:
1. At `RR = RT = 1, α = 1, ρ = 2`, even with the exact nonhomogeneous `∇γ` and `∇γ̃`, `(505)`
   disagrees with `conjWirtingerGrad_simVarMI_tx` by a factor of `1 / 5`.
2. At `RR = RT = 100 • 1, α = 1, ρ = 1 / 10`, `1 - γ * γ̃ < 0`, true `(∇_{φ_0} V).re > 0`, and
   `(505)` evaluates with strictly negative real part `< 0`. -/
theorem lemma2_variance_grad_missing_rho_sq :
    (let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
     let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
     let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
     let gradγ := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR
      (equivRxCorr 1 (arch.rxMatrix ψ))
      (equivTxCorr 1 (arch.txMatrix (Function.update φ 0 v))) 1 2) (φ 0) 0
     let gradγt := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
      (equivRxCorr 1 (arch.rxMatrix ψ))
      (equivTxCorr 1 (arch.txMatrix (Function.update φ 0 v))) 1 2) (φ 0) 0
     let gradV := Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch 1 1 1 2
      (Function.update φ 0 v) ψ) (φ 0) 0
     let γ := kroneckerGammaR (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2
     let γt := kroneckerGammaT (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 2
     let paper505 := ((γt : ℂ) * gradγ + (γ : ℂ) * gradγt) / ((1 - γ * γt : ℝ) : ℂ)
     gradV ≠ 0 ∧ paper505 = (1 / 5 : ℂ) * gradV ∧ paper505 ≠ gradV) ∧
    (let arch : SIMArchitecture 1 1 1 1 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
     let φ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
     let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
     let R100 : Matrix (Fin 1) (Fin 1) ℂ := ((100 : ℝ) : ℂ) • 1
     let gradγ := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR
      (equivRxCorr R100 (arch.rxMatrix ψ))
      (equivTxCorr R100 (arch.txMatrix (Function.update φ 0 v))) 1 (1 / 10)) (φ 0) 0
     let gradγt := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
      (equivRxCorr R100 (arch.rxMatrix ψ))
      (equivTxCorr R100 (arch.txMatrix (Function.update φ 0 v))) 1 (1 / 10)) (φ 0) 0
     let gradV := Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch R100 R100 1 (1 / 10)
      (Function.update φ 0 v) ψ) (φ 0) 0
     let γ := kroneckerGammaR R100 R100 1 (1 / 10)
     let γt := kroneckerGammaT R100 R100 1 (1 / 10)
     let paper505 := ((γt : ℂ) * gradγ + (γ : ℂ) * gradγt) / ((1 - γ * γt : ℝ) : ℂ)
     1 - γ * γt < 0 ∧ 0 < gradV.re ∧ paper505.re < 0 ∧ paper505 ≠ gradV) := by
  have hP1 : (arch11.txMatrix phi11)ᴴ = 1 := by
    rw [SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer,
      show phi11 0 = (1 : Fin 1 → ℂ) from rfl, show arch11.W₁ = (1 : M1C) from rfl,
      layerPhaseMatrix_one, Matrix.mul_one, Matrix.conjTranspose_one]
  have hdiag_smul : ∀ (a c : ℝ),
      Matrix.diag ((txSandwich arch11 phi11 0 ((c : ℂ) • (1 : M1C) *
        (arch11.txMatrix phi11)ᴴ * ((a : ℂ) • (1 : M1C))))ᴴ) 0 = ((a * c : ℝ) : ℂ) := by
    intro a c
    rw [hP1, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      txSandwich_arch11, Matrix.diag_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def, ← Complex.ofReal_mul,
      Complex.conj_ofReal, mul_comm]
  have hrel : ∀ (a ρ : ℝ) (ha : 0 < a) (hρ : 0 < ρ),
      let Ra : M1C := (a : ℂ) • 1
      let p := kroneckerFixedPoint Ra Ra 1 ρ
      let γ := kroneckerGammaR Ra Ra 1 ρ
      let γt := kroneckerGammaT Ra Ra 1 ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      let gradγ := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR
        (equivRxCorr Ra (arch11.rxMatrix psi11))
        (equivTxCorr Ra (arch11.txMatrix (Function.update phi11 0 v))) 1 ρ) (phi11 0) 0
      let gradγt := Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
        (equivRxCorr Ra (arch11.rxMatrix psi11))
        (equivTxCorr Ra (arch11.txMatrix (Function.update phi11 0 v))) 1 ρ) (phi11 0) 0
      let gradV := Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 Ra Ra 1 ρ
        (Function.update phi11 0 v) psi11) (phi11 0) 0
      p.1 = p.2 ∧ γ = p.1 ^ 2 ∧ γt = p.1 ^ 2 ∧ 0 < Δ ∧
      gradV = ((2 * ρ ^ 2 * γ * p.1 ^ 3 / (a * Δ ^ 2) * (1 - ρ * γ) : ℝ) : ℂ) ∧
      ((γt : ℂ) * gradγ + (γ : ℂ) * gradγt) = ((Δ / ρ ^ 2 : ℝ) : ℂ) * gradV := by
    intro a ρ ha hρ
    dsimp only
    set Ra : M1C := (a : ℂ) • (1 : M1C)
    have hRa_psd : Ra.PosSemidef := posSemidef_smul_one_fin1' ha.le
    have hRa_ne : Ra ≠ 0 := smul_one_fin1_ne_zero' ha.ne'
    have hRx : equivRxCorr Ra (arch11.rxMatrix psi11) = Ra := equivRxCorr_arch11_smul a
    have hTx : equivTxCorr Ra (arch11.txMatrix phi11) = Ra := equivTxCorr_arch11_smul a
    obtain ⟨hp1_pos, hp2_pos, hp1_eq, hp2_eq, hγR, hγT⟩ :=
      kroneckerFixedPoint_fin1_eqs' ha ha one_pos hρ
    set p := kroneckerFixedPoint Ra Ra 1 ρ
    have hmul1 : p.1 * (1 + ρ * p.2 * a) = a :=
      (eq_div_iff (by positivity)).mp (by simpa using hp1_eq)
    have hmul2 : p.2 * (1 + ρ * p.1 * a) = a :=
      (eq_div_iff (by positivity)).mp (by simpa using hp2_eq)
    have hp_eq : p.1 = p.2 := calc
      p.1 = p.1 * (1 + ρ * p.2 * a) - ρ * a * (p.1 * p.2) := by ring
      _ = p.2 * (1 + ρ * p.1 * a) - ρ * a * (p.1 * p.2) := by rw [hmul1, hmul2]
      _ = p.2 := by ring
    have hγ_eq : kroneckerGammaR Ra Ra 1 ρ = p.1 ^ 2 := hγR.trans (div_one _)
    have hγt_eq : kroneckerGammaT Ra Ra 1 ρ = p.1 ^ 2 := by rw [hγT, div_one, ← hp_eq]
    have hΔ_pos : 0 < 1 - ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * kroneckerGammaT Ra Ra 1 ρ :=
      sub_pos.mpr (sq_mul_kroneckerGamma_lt_one hRa_psd hRa_ne hRa_psd hRa_ne one_pos hρ)
    have hinv_eq : (1 + ρ * p.1 * a)⁻¹ = p.1 / a := by
      rw [← hp_eq] at hmul1; field_simp [ha.ne']; linarith
    have hS_eq : kroneckerResolventR Ra (ρ * p.1) = ((p.1 / a : ℝ) : ℂ) • (1 : M1C) := by
      rw [kroneckerResolventR_smul_one_fin1' ha.le (mul_pos hρ hp1_pos).le, hinv_eq]
    have hS2_eq : kroneckerResolventR Ra (ρ * p.2) = ((p.1 / a : ℝ) : ℂ) • (1 : M1C) := by
      rw [← hp_eq]; exact hS_eq
    have hSsq_diag : Matrix.diag ((txSandwich arch11 phi11 0
        (kroneckerResolventR Ra (ρ * p.1) ^ 2 * (arch11.txMatrix phi11)ᴴ * Ra))ᴴ) 0 =
        ((a * (p.1 / a) ^ 2 : ℝ) : ℂ) := by
      have hsq : kroneckerResolventR Ra (ρ * p.1) ^ 2 =
          (((p.1 / a) ^ 2 : ℝ) : ℂ) • (1 : M1C) := by
        rw [hS_eq, smul_one_fin1_pow]
      rw [hsq]
      exact hdiag_smul a ((p.1 / a) ^ 2)
    have hSmul_diag : Matrix.diag ((txSandwich arch11 phi11 0
        ((kroneckerResolventR Ra (ρ * p.1) * Ra * kroneckerResolventR Ra (ρ * p.1) ^ 2) *
          (arch11.txMatrix phi11)ᴴ * Ra))ᴴ) 0 = ((a * (p.1 ^ 3 / a ^ 2) : ℝ) : ℂ) := by
      rw [hS_eq, sq]
      have hmat : ((p.1 / a : ℝ) : ℂ) • (1 : M1C) * ((a : ℂ) • (1 : M1C)) *
          (((p.1 / a : ℝ) : ℂ) • (1 : M1C) * ((p.1 / a : ℝ) : ℂ) • (1 : M1C)) =
          ((p.1 ^ 3 / a ^ 2 : ℝ) : ℂ) • (1 : M1C) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          ← Complex.ofReal_mul]
        congr 1; field_simp [ha.ne']
      rw [hmat]
      exact hdiag_smul a (p.1 ^ 3 / a ^ 2)
    have hRS : Ra * kroneckerResolventR Ra (ρ * p.2) = (p.1 : ℂ) • (1 : M1C) := by
      rw [hS2_eq]; dsimp only [Ra]
      rw [smul_one_fin1_mul, mul_div_cancel₀ _ ha.ne']
    have hcubeR : ((Ra * kroneckerResolventR Ra (ρ * p.2)) ^ 3).trace.re = p.1 ^ 3 := by
      rw [hRS, smul_one_fin1_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_one, smul_eq_mul, mul_one, Complex.ofReal_re]
    have hcubeT : ((Ra * kroneckerResolventR Ra (ρ * p.1)) ^ 3).trace.re = p.1 ^ 3 := by
      conv_lhs => rw [hp_eq]
      exact hcubeR
    have hgradγ : Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR
        (equivRxCorr Ra (arch11.rxMatrix psi11))
        (equivTxCorr Ra (arch11.txMatrix (Function.update phi11 0 v))) 1 ρ) (phi11 0) 0 =
        ((-(2 * ρ * p.1 ^ 3 * (p.1 ^ 2 / a) /
          (1 - ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * kroneckerGammaT Ra Ra 1 ρ)) : ℝ) : ℂ) := by
      rw [conjWirtingerGrad_kroneckerGammaR_tx arch11 hRa_psd hRa_psd phi11 psi11 0
        (by rw [hRx]; exact hRa_ne) (by rw [hTx]; exact hRa_ne) one_pos hρ]
      dsimp only; rw [hRx, hTx, Pi.smul_apply, smul_eq_mul, hSsq_diag, hcubeR]
      rw [← Complex.ofReal_mul, Complex.ofReal_inj]; field_simp
    have hgradγt : Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
        (equivRxCorr Ra (arch11.rxMatrix psi11))
        (equivTxCorr Ra (arch11.txMatrix (Function.update phi11 0 v))) 1 ρ) (phi11 0) 0 =
        ((2 * (p.1 ^ 3 / a) + 2 * ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * p.1 ^ 3 * (p.1 ^ 2 / a) /
          (1 - ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * kroneckerGammaT Ra Ra 1 ρ) : ℝ) : ℂ) := by
      rw [conjWirtingerGrad_kroneckerGammaT_tx arch11 hRa_psd hRa_psd phi11 psi11 0
        (by rw [hRx]; exact hRa_ne) (by rw [hTx]; exact hRa_ne) one_pos hρ]
      dsimp only; rw [hRx, hTx, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, hSmul_diag, hSsq_diag, hcubeT]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
      field_simp [ha.ne']
    have hgradV : Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 Ra Ra 1 ρ
        (Function.update phi11 0 v) psi11) (phi11 0) 0 =
        ((2 * ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * p.1 ^ 3 /
          (a * (1 - ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * kroneckerGammaT Ra Ra 1 ρ) ^ 2) *
          (1 - ρ * kroneckerGammaR Ra Ra 1 ρ) : ℝ) : ℂ) := by
      rw [conjWirtingerGrad_simVarMI_tx arch11 hRa_psd hRa_psd phi11 psi11 0
        (by rw [hRx]; exact hRa_ne) (by rw [hTx]; exact hRa_ne) one_pos hρ]
      dsimp only; rw [hRx, hTx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hSmul_diag, hSsq_diag, hcubeR, hcubeT]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
      have hΔ_ne : 1 - ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * kroneckerGammaT Ra Ra 1 ρ ≠ 0 :=
        hΔ_pos.ne'
      rw [hγ_eq, hγt_eq] at hΔ_ne ⊢
      field_simp [ha.ne', hΔ_ne]; ring
    refine ⟨hp_eq, hγ_eq, hγt_eq, hΔ_pos, hgradV, ?_⟩
    rw [hgradγ, hgradγt, hgradV]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
    have hΔ_ne : 1 - ρ ^ 2 * kroneckerGammaR Ra Ra 1 ρ * kroneckerGammaT Ra Ra 1 ρ ≠ 0 :=
      hΔ_pos.ne'
    rw [hγ_eq, hγt_eq] at hΔ_ne ⊢
    set Δ₀ := 1 - ρ ^ 2 * p.1 ^ 4
    have hΔ_rew : 1 - ρ ^ 2 * p.1 ^ 2 * p.1 ^ 2 = Δ₀ := by dsimp only [Δ₀]; ring
    have hΔ₀_ne : Δ₀ ≠ 0 := by rwa [← hΔ_rew]
    rw [hΔ_rew]
    field_simp [ha.ne', hρ.ne', hΔ₀_ne]
    dsimp only [Δ₀]; ring
  constructor
  · obtain ⟨hp_eq, hγ, hγt, hΔ, hgradV, hsum⟩ := hrel 1 2 one_pos (by norm_num)
    simp only [Complex.ofReal_one, one_smul] at hp_eq hγ hγt hΔ hgradV hsum
    have hp_val : (kroneckerFixedPoint (1 : M1C) (1 : M1C) 1 2).1 = 1 / 2 := by
      have h := kroneckerFixedPoint_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
        (by norm_num : (0 : ℝ) < 2)
      have h9 : isotropicKroneckerFactor 2 = 1 / 2 := by
        rw [isotropicKroneckerFactor_def]
        rw [show (1 + 4 * (2 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      simp only [Nat.cast_one, div_one, h9] at h; rw [h]
    have hγ_val : kroneckerGammaR (1 : M1C) (1 : M1C) 1 2 = 1 / 4 := by
      rw [hγ, hp_val]; norm_num
    have hγt_val : kroneckerGammaT (1 : M1C) (1 : M1C) 1 2 = 1 / 4 := by
      rw [hγt, hp_val]; norm_num
    have hΔ_val : 1 - 2 ^ 2 * kroneckerGammaR (1 : M1C) (1 : M1C) 1 2 *
        kroneckerGammaT (1 : M1C) (1 : M1C) 1 2 = 3 / 4 := by
      rw [hγ_val, hγt_val]; norm_num
    have hden_val : 1 - kroneckerGammaR (1 : M1C) (1 : M1C) 1 2 *
        kroneckerGammaT (1 : M1C) (1 : M1C) 1 2 = 15 / 16 := by
      rw [hγ_val, hγt_val]; norm_num
    have hgradV_ne : Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 1 1 1 2
        (Function.update phi11 0 v) psi11) (phi11 0) 0 ≠ 0 := by
      rw [hgradV, hp_val, hγ_val, hγt_val]
      norm_num
    dsimp only
    have hratio : (((kroneckerGammaT (1 : M1C) (1 : M1C) 1 2 : ℂ) *
        Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR
          (equivRxCorr 1 (arch11.rxMatrix psi11))
          (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 2) (phi11 0) 0 +
        (kroneckerGammaR (1 : M1C) (1 : M1C) 1 2 : ℂ) *
        Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
          (equivRxCorr 1 (arch11.rxMatrix psi11))
          (equivTxCorr 1 (arch11.txMatrix (Function.update phi11 0 v))) 1 2) (phi11 0) 0) /
        ((1 - kroneckerGammaR (1 : M1C) (1 : M1C) 1 2 *
          kroneckerGammaT (1 : M1C) (1 : M1C) 1 2 : ℝ) : ℂ)) =
        (1 / 5 : ℂ) * Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 1 1 1 2
          (Function.update phi11 0 v) psi11) (phi11 0) 0 := by
      rw [hsum, hΔ_val, hden_val]; push_cast; ring
    refine ⟨hgradV_ne, hratio, fun heq ↦ ?_⟩
    have heq' : (1 / 5 : ℂ) * Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 1 1 1 2
        (Function.update phi11 0 v) psi11) (phi11 0) 0 =
        Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 1 1 1 2
        (Function.update phi11 0 v) psi11) (phi11 0) 0 :=
      hratio.symm.trans heq
    have h0 : ((1 / 5 : ℂ) - 1) * Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 1 1 1 2
        (Function.update phi11 0 v) psi11) (phi11 0) 0 = 0 := by
      linear_combination heq'
    rcases mul_eq_zero.mp h0 with hc | hg
    · norm_num at hc
    · exact hgradV_ne hg
  · obtain ⟨hp_eq, hγ, hγt, hΔ, hgradV, hsum⟩ := hrel 100 (1 / 10) (by norm_num) (by norm_num)
    set R100 : M1C := ((100 : ℝ) : ℂ) • (1 : M1C)
    set p := kroneckerFixedPoint R100 R100 1 (1 / 10)
    have hp_pos : 0 < p.1 :=
      (kroneckerFixedPoint_fin1_eqs' (a := 100) (b := 100) (α := 1) (ρ := 1 / 10)
        (by norm_num) (by norm_num) one_pos (by norm_num)).1
    have hp_eq_quad : p.1 * (1 + 10 * p.1) = 100 := by
      have hp1 := (kroneckerFixedPoint_fin1_eqs' (a := 100) (b := 100) (α := 1) (ρ := 1 / 10)
        (by norm_num) (by norm_num) one_pos (by norm_num)).2.2.1
      change p.1 = 1 * 100 / (1 + (1 / 10) * p.2 * 100) at hp1
      have hp1' : p.1 = 100 / (1 + 10 * p.1) := by
        calc p.1 = 1 * 100 / (1 + (1 / 10) * p.2 * 100) := hp1
          _ = 100 / (1 + 10 * p.1) := by rw [← hp_eq]; ring
      exact (eq_div_iff (by positivity)).mp hp1'
    have hp_gt2 : 2 < p.1 := by
      by_contra hle
      have : p.1 * (1 + 10 * p.1) ≤ 2 * (1 + 10 * 2) := by nlinarith [not_lt.mp hle]
      linarith
    have hden_neg : 1 - kroneckerGammaR R100 R100 1 (1 / 10) *
        kroneckerGammaT R100 R100 1 (1 / 10) < 0 := by
      rw [hγ, hγt]; nlinarith [sq_nonneg p.1]
    have h1rγ : 0 < 1 - (1 / 10 : ℝ) * kroneckerGammaR R100 R100 1 (1 / 10) := by
      have hsq_lt : ((1 / 10 : ℝ) * kroneckerGammaR R100 R100 1 (1 / 10)) ^ 2 < 1 := by
        rw [hγ]; rw [hγ, hγt] at hΔ
        linarith [show ((1 / 10 : ℝ) * p.1 ^ 2) ^ 2 = (1 / 10) ^ 2 * p.1 ^ 2 * p.1 ^ 2 by ring]
      have hnn : 0 ≤ (1 / 10 : ℝ) * kroneckerGammaR R100 R100 1 (1 / 10) := by
        rw [hγ]; positivity
      nlinarith
    have hγ_pos : 0 < kroneckerGammaR R100 R100 1 (1 / 10) := by
      rw [hγ]; positivity
    have hV_re : 0 < (Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch11 R100 R100 1 (1 / 10)
        (Function.update phi11 0 v) psi11) (phi11 0) 0).re := by
      rw [hgradV, Complex.ofReal_re]
      positivity
    have h505_re : (((kroneckerGammaT R100 R100 1 (1 / 10) : ℂ) *
        Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR (equivRxCorr R100 (arch11.rxMatrix psi11))
          (equivTxCorr R100 (arch11.txMatrix (Function.update phi11 0 v))) 1 (1 / 10))
          (phi11 0) 0 +
        (kroneckerGammaR R100 R100 1 (1 / 10) : ℂ) *
        Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT (equivRxCorr R100 (arch11.rxMatrix psi11))
          (equivTxCorr R100 (arch11.txMatrix (Function.update phi11 0 v))) 1 (1 / 10))
          (phi11 0) 0) /
        ((1 - kroneckerGammaR R100 R100 1 (1 / 10) *
          kroneckerGammaT R100 R100 1 (1 / 10) : ℝ) : ℂ)).re < 0 := by
      rw [hsum, hgradV, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_neg_of_pos_of_neg
        (mul_pos (div_pos hΔ (by norm_num)) (by positivity)) hden_neg
    refine ⟨hden_neg, hV_re, h505_re, fun heq ↦ ?_⟩
    exact (h505_re.trans hV_re).ne (congrArg Complex.re heq)

/-! ### 3. Theorem 4 and Appendix E Counterexamples -/

/-- Literal finite-SNR DMT expression from Theorem 4 (`\label{Theorem3}`, eq. `(552)`):
`d(w, z) = (z * (d - w) / (w * √(2π))) *`
`  (exp(-((d - w)^2 * G^2) / (2 * w^2)) * G' / Ξ((d - w) * G / w))`. -/
noncomputable def paperThm4DMT (d w z G G' : ℝ) : ℝ :=
  (z * (d - w) / (w * Real.sqrt (2 * Real.pi))) *
    (Real.exp (-((d - w) ^ 2 * G ^ 2) / (2 * w ^ 2)) * G' /
      cdf (gaussianReal 0 1) ((d - w) * G / w))

/-- Explicit formula for `paperThm4DMT`. -/
theorem paperThm4DMT_def (d w z G G' : ℝ) :
    paperThm4DMT d w z G G' =
      (z * (d - w) / (w * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-((d - w) ^ 2 * G ^ 2) / (2 * w ^ 2)) * G' /
          cdf (gaussianReal 0 1) ((d - w) * G / w)) := by rfl

/-- On the `1 × 1` isotropic channel (`M = N = 1, RR = RT = 1, α = 1, ρ = 1`), as `w → 0⁺`:
1. The paper's threshold `(1 - w) * G / w → +∞`, whereas the true standardized outage threshold
   `(R(w) - C̄) / √V = -(1 - w) * G → -G < 0`.
2. `paperThm4DMT 1 w 1 G G' → 0`, whereas `finiteSNRDiversityGain 1 1 1 1 1 w 1` converges to a
   strictly positive zero-multiplexing limit `d₀ > 0`. -/
theorem thm4_threshold_sign_and_zero_limit_counterexample :
    let Cbar := kroneckerDetEquiv
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
    let V := kroneckerVariance
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
    let G := snrRatioG (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
    let G' := snrRatioGDeriv
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
    Tendsto (fun w : ℝ ↦ (1 - w) * G / w) (𝓝[>] 0) atTop ∧
    Tendsto (fun w : ℝ ↦ (rateOfMultiplexingGain 1 1 Cbar w - Cbar) / Real.sqrt V)
      (𝓝[>] 0) (𝓝 (-G)) ∧
    -G < 0 ∧
    Tendsto (fun w : ℝ ↦ paperThm4DMT 1 w 1 G G') (𝓝[>] 0) (𝓝 0) ∧
    ∃ d₀ : ℝ, 0 < d₀ ∧
      Tendsto (fun w : ℝ ↦ finiteSNRDiversityGain 1 1
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 w 1)
        (𝓝[>] 0) (𝓝 d₀) := by
  dsimp only
  set Cbar := kroneckerDetEquiv (1 : M1C) (1 : M1C) 1 1
  set V := kroneckerVariance (1 : M1C) (1 : M1C) 1 1
  set G := snrRatioG (1 : M1C) (1 : M1C) 1 1
  set G' := snrRatioGDeriv (1 : M1C) (1 : M1C) 1 1
  have hG_pos : 0 < G := snrRatioG_pos Matrix.PosSemidef.one one_fin1_ne_zero'
    Matrix.PosSemidef.one one_fin1_ne_zero' one_pos one_pos
  have hG'_pos : 0 < G' := by
    simpa using snrRatioGDeriv_one_one_pos (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      zero_lt_one
  have hThresh : Tendsto (fun w : ℝ ↦ (1 - w) * G / w) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun w : ℝ ↦ G * w⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hG_pos
    have hadd : Tendsto (fun w : ℝ ↦ G * w⁻¹ + (-G)) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ (-G) hinv
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    field_simp [hw.ne']; ring
  have hTrueThresh : Tendsto
      (fun w : ℝ ↦ (rateOfMultiplexingGain 1 1 Cbar w - Cbar) / Real.sqrt V)
      (𝓝[>] 0) (𝓝 (-G)) := by
    have hcont : ContinuousAt (fun w : ℝ ↦ -(1 - w) * G) 0 :=
      ((continuousAt_const.sub continuousAt_id).neg.mul continuousAt_const)
    have ht : Tendsto (fun w : ℝ ↦ -(1 - w) * G) (𝓝[>] 0) (𝓝 (-G)) := by
      have h0 : -(1 - (0 : ℝ)) * G = -G := by ring
      exact h0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr fun w ↦ ?_
    dsimp only [Cbar, V, G]
    rw [rateOfMultiplexingGain_sub_div_eq le_rfl le_rfl, snrRatioG_def]
    simp
  have hPaperLim : Tendsto (fun w : ℝ ↦ paperThm4DMT 1 w 1 G G') (𝓝[>] 0) (𝓝 0) := by
    have hfac1 : Tendsto (fun w : ℝ ↦ (1 - w) * G' / Real.sqrt (2 * Real.pi))
        (𝓝[>] 0) (𝓝 (G' / Real.sqrt (2 * Real.pi))) := by
      have hc : ContinuousAt (fun w : ℝ ↦ (1 - w) * G' / Real.sqrt (2 * Real.pi)) 0 :=
        ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div_const _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcdf_lim : Tendsto (fun w : ℝ ↦ cdf (gaussianReal 0 1) ((1 - w) * G / w))
        (𝓝[>] 0) (𝓝 1) :=
      (ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).comp hThresh
    have hexp_lim : Tendsto
        (fun w : ℝ ↦ w⁻¹ * Real.exp (-((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      let c : ℝ := G ^ 2 / 8
      have hc_pos : 0 < c := by positivity
      have hbound : Tendsto (fun w : ℝ ↦ w / c) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℝ ↦ w / c) 0 := continuousAt_id.div_const c
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hbound
      · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        exact mul_nonneg (inv_pos.mpr hw).le (Real.exp_pos _).le
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
        have hw0 : 0 < w := hw.1
        have h1w : (1 / 2 : ℝ) ≤ 1 - w := by linarith [hw.2]
        have hsq_le : c / w ^ 2 ≤ ((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h14 : (1 / 4 : ℝ) ≤ (1 - w) ^ 2 := by nlinarith
          have hGw : 0 ≤ G ^ 2 * w ^ 2 := by positivity
          dsimp only [c]
          calc (G ^ 2 / 8) * (2 * w ^ 2) = (1 / 4 : ℝ) * (G ^ 2 * w ^ 2) := by ring
            _ ≤ (1 - w) ^ 2 * (G ^ 2 * w ^ 2) := mul_le_mul_of_nonneg_right h14 hGw
            _ = (1 - w) ^ 2 * G ^ 2 * w ^ 2 := by ring
        have hexp_le : Real.exp (-((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2)) ≤
            (Real.exp (c / w ^ 2))⁻¹ := by
          rw [← Real.exp_neg, Real.exp_le_exp]
          have hneg : -(((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2)) ≤ -(c / w ^ 2) :=
            neg_le_neg hsq_le
          linarith [show -((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2) =
            -(((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2)) from by ring]
        have hlin : 1 + c / w ^ 2 ≤ Real.exp (c / w ^ 2) := by
          linarith [Real.add_one_le_exp (c / w ^ 2)]
        have hden_pos : 0 < c / w ^ 2 := by positivity
        have hinv_le : (Real.exp (c / w ^ 2))⁻¹ ≤ w ^ 2 / c := by
          calc (Real.exp (c / w ^ 2))⁻¹ ≤ (1 + c / w ^ 2)⁻¹ :=
                inv_anti₀ (by positivity) hlin
            _ ≤ (c / w ^ 2)⁻¹ := inv_anti₀ hden_pos (by linarith)
            _ = w ^ 2 / c := by field_simp [hw0.ne', hc_pos.ne']
        calc w⁻¹ * Real.exp (-((1 - w) ^ 2 * G ^ 2) / (2 * w ^ 2))
            ≤ w⁻¹ * (Real.exp (c / w ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_le (inv_pos.mpr hw0).le
          _ ≤ w⁻¹ * (w ^ 2 / c) :=
              mul_le_mul_of_nonneg_left hinv_le (inv_pos.mpr hw0).le
          _ = w / c := by field_simp [hw0.ne', hc_pos.ne']
    have hcomb : Tendsto (fun w : ℝ ↦ paperThm4DMT 1 w 1 G G') (𝓝[>] 0)
        (𝓝 ((G' / Real.sqrt (2 * Real.pi)) * (0 / 1))) :=
      (hfac1.mul (hexp_lim.div hcdf_lim one_ne_zero)).congr fun w ↦ by
        simp only [Pi.div_apply, paperThm4DMT_def]; ring
    simpa using hcomb
  let d₀ : ℝ := (1 * ((1 - 0) / (1 * Real.sqrt (2 * Real.pi)))) *
    (Real.exp (-((1 - 0) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) * G') /
    cdf (gaussianReal 0 1) (-((1 - 0) / 1) * G)
  have hd₀_pos : 0 < d₀ := by
    have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-((1 - 0) / 1) * G)
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp : 0 < Real.exp (-((1 - 0) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) := Real.exp_pos _
    dsimp only [d₀]; positivity
  have hTrueLim : Tendsto
      (fun w : ℝ ↦ finiteSNRDiversityGain 1 1 (1 : M1C) (1 : M1C) 1 w 1)
      (𝓝[>] 0) (𝓝 d₀) := by
    have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have hc : ContinuousAt (fun w : ℝ ↦
        (1 * ((1 - w) / (1 * Real.sqrt (2 * Real.pi)))) *
          (Real.exp (-((1 - w) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) * G') /
          cdf (gaussianReal 0 1) (-((1 - w) / 1) * G)) 0 := by
      refine ContinuousAt.div ?_ ?_ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
      · refine ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div_const _))).mul
          (((Real.continuous_exp.continuousAt.comp (f := fun w : ℝ ↦
            -((1 - w) ^ 2 * G ^ 2) / (2 * 1 ^ 2))
            ((((continuousAt_const.sub continuousAt_id).pow 2).mul continuousAt_const).neg.div_const
              _))).mul continuousAt_const)
      · exact hcdf_cont.continuousAt.comp (f := fun w : ℝ ↦ -((1 - w) / 1) * G)
          (((continuousAt_const.sub continuousAt_id).div_const 1).neg.mul continuousAt_const)
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr fun w ↦ ?_
    symm
    simpa [G, G'] using finiteSNRDiversityGain_eq (M := 1) (N := 1) le_rfl le_rfl
      Matrix.PosSemidef.one one_fin1_ne_zero' Matrix.PosSemidef.one one_fin1_ne_zero'
      one_pos one_pos
  exact ⟨hThresh, hTrueThresh, neg_lt_zero.mpr hG_pos, hPaperLim, d₀, hd₀_pos, hTrueLim⟩

/-- On the `1 × 1` isotropic channel (`M = N = 1, RR = RT = 1, α = 1, ρ = 1`) at multiplexing gain
`w = 1 / 10`, Theorem 4 eq. `(552)` (`paperThm4DMT`) is strictly smaller than (and hence unequal
to) the true `finiteSNRDiversityGain`. -/
theorem thm4_pointwise_mismatch :
    let G := snrRatioG (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
    let G' := snrRatioGDeriv
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1
    paperThm4DMT 1 (1 / 10) 1 G G' <
      finiteSNRDiversityGain 1 1
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 (1 / 10) 1 ∧
    paperThm4DMT 1 (1 / 10) 1 G G' ≠
      finiteSNRDiversityGain 1 1
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 (1 / 10) 1 := by
  dsimp only
  set Cbar := kroneckerDetEquiv (1 : M1C) (1 : M1C) 1 1
  set V := kroneckerVariance (1 : M1C) (1 : M1C) 1 1
  set G := snrRatioG (1 : M1C) (1 : M1C) 1 1
  set G' := snrRatioGDeriv (1 : M1C) (1 : M1C) 1 1
  have hG'_pos : 0 < G' := by
    simpa using snrRatioGDeriv_one_one_pos (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      zero_lt_one
  set f₀ := isotropicKroneckerFactor 1
  have hf₀_eq : f₀ = (-1 + Real.sqrt 5) / 2 := by
    dsimp only [f₀]; rw [isotropicKroneckerFactor_def]; norm_num
  have hsqrt5_gt : (223 / 100 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_lt : Real.sqrt 5 < (224 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hf₀_gt : (615 / 1000 : ℝ) < f₀ := by rw [hf₀_eq]; linarith
  have hf₀_lt : f₀ < (62 / 100 : ℝ) := by rw [hf₀_eq]; linarith
  have hC_eq : Cbar = 2 * Real.log (1 + f₀) - f₀ ^ 2 := by
    simpa [Cbar] using kroneckerDetEquiv_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      zero_lt_one
  have hV_eq : V = -Real.log (1 - f₀ ^ 4) := by
    simpa [V] using kroneckerVariance_one_one (Fintype.card_fin 1) (Fintype.card_fin 1) le_rfl
      zero_lt_one
  have hlog_ge : Real.log (8 / 5) < Real.log (1 + f₀) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have h85 : Real.log (8 / 5) = 3 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hC_gt : (1 / 2 : ℝ) < Cbar := by
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_lt_d9
    have hsq : f₀ ^ 2 < (62 / 100 : ℝ) ^ 2 := by nlinarith
    rw [hC_eq]; linarith
  have hf4_lt : f₀ ^ 4 < (15 / 100 : ℝ) := by
    have h1 : f₀ ^ 2 < (62 / 100 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h1f4_gt : (17 / 20 : ℝ) < 1 - f₀ ^ 4 := by linarith
  have hV_lt : V < 1 / 4 := by
    rw [hV_eq, ← Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - f₀ ^ 4))
    have hinv : (1 - f₀ ^ 4)⁻¹ < 20 / 17 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hV_pos : 0 < V := kroneckerVariance_pos Matrix.PosSemidef.one one_fin1_ne_zero'
    Matrix.PosSemidef.one one_fin1_ne_zero' one_pos one_pos
  have hsqrtV_lt : Real.sqrt V < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hV_pos.le hV_lt
  have hG_gt : 1 < G := by
    have hG_eq : G = Cbar / Real.sqrt V := snrRatioG_def _ _ _ _
    rw [hG_eq, one_lt_div (Real.sqrt_pos.mpr hV_pos)]; linarith
  have hcdf_lt : cdf (gaussianReal 0 1) (-((1 - (1 / 10 : ℝ)) / 1) * G) <
      cdf (gaussianReal 0 1) ((1 - (1 / 10 : ℝ)) * G / (1 / 10)) := by
    refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero ?_
    nlinarith
  have hcdf1_pos : 0 < cdf (gaussianReal 0 1) (-((1 - (1 / 10 : ℝ)) / 1) * G) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hexp_lt : 10 * Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2)) <
      Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) := by
    have hdiff : (40 : ℝ) <
        ((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2) -
          ((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2) := by
      have hG2 : 1 < G ^ 2 := by nlinarith
      have hrew : ((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2) -
          ((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2) = (8019 / 200 : ℝ) * G ^ 2 := by ring
      rw [hrew]; nlinarith
    have hexp_gt : (10 : ℝ) < Real.exp
        (((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2) -
          ((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) := by
      linarith [Real.add_one_le_exp
        (((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2) -
          ((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2))]
    have hpos_e := Real.exp_pos (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2))
    rw [← lt_div_iff₀ hpos_e, ← Real.exp_sub]
    convert hexp_gt using 2; ring
  have hnum_lt :
      ((1 * (1 - (1 / 10 : ℝ)) / ((1 / 10) * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2)) * G')) <
      ((1 * ((1 - (1 / 10 : ℝ)) / (1 * Real.sqrt (2 * Real.pi)))) *
        (Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) * G')) := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hlhs :
        (1 * (1 - (1 / 10 : ℝ)) / ((1 / 10) * Real.sqrt (2 * Real.pi))) *
          (Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2)) * G') =
          ((9 / 10 : ℝ) * G' / Real.sqrt (2 * Real.pi)) *
            (10 * Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2))) := by ring
    have hrhs :
        (1 * ((1 - (1 / 10 : ℝ)) / (1 * Real.sqrt (2 * Real.pi)))) *
          (Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) * G') =
          ((9 / 10 : ℝ) * G' / Real.sqrt (2 * Real.pi)) *
            Real.exp (-((1 - (1 / 10 : ℝ)) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) := by ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left hexp_lt (by positivity)
  have hlt : paperThm4DMT 1 (1 / 10) 1 G G' <
      finiteSNRDiversityGain 1 1 (1 : M1C) (1 : M1C) 1 (1 / 10) 1 := by
    have hdiv := div_lt_div₀ hnum_lt hcdf_lt.le (by positivity) hcdf1_pos
    rw [paperThm4DMT_def, finiteSNRDiversityGain_eq (M := 1) (N := 1) le_rfl le_rfl
      Matrix.PosSemidef.one one_fin1_ne_zero' Matrix.PosSemidef.one one_fin1_ne_zero'
      one_pos one_pos]
    simp only [Nat.cast_one, min_self]
    calc
      (1 * (1 - 1 / 10) / (1 / 10 * Real.sqrt (2 * Real.pi))) *
          (Real.exp (-((1 - 1 / 10) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2)) * G' /
            cdf (gaussianReal 0 1) ((1 - 1 / 10) * G / (1 / 10)))
          = ((1 * (1 - 1 / 10) / (1 / 10 * Real.sqrt (2 * Real.pi))) *
              (Real.exp (-((1 - 1 / 10) ^ 2 * G ^ 2) / (2 * (1 / 10) ^ 2)) * G')) /
              cdf (gaussianReal 0 1) ((1 - 1 / 10) * G / (1 / 10)) := by ring
      _ < (1 * ((1 - 1 / 10) / (1 * Real.sqrt (2 * Real.pi))) *
            (Real.exp (-((1 - 1 / 10) ^ 2 * G ^ 2) / (2 * 1 ^ 2)) * G')) /
            cdf (gaussianReal 0 1) (-((1 - 1 / 10) / 1) * G) := hdiv
  exact ⟨hlt, hlt.ne⟩

/-- Unconditional Appendix E counterexample for every `n ≥ 1` and `ρ > 0` on
`RbarR = RbarT = (1 : Matrix (Fin n) (Fin n) ℂ), α = 1 / n`:
1. Both `kroneckerFixedPointDerivFst < 0` and `kroneckerFixedPointDerivSnd < 0`, refuting the
   claim at `(922)` that `(f', f̃')` is the `"unique positive solution"` of `(925)–(926)`.
2. The Appendix E `(910)` variance derivative formula `(γ' * γ̃ + γ * γ̃') / (1 - γ * γ̃)` is
   strictly negative (`< 0`), whereas the true `kroneckerVarianceDeriv` is strictly positive
   (`> 0`). -/
theorem thm4_appE_fixedPointDeriv_and_varianceDeriv_counterexample {n : ℕ} {ρ : ℝ}
    (hn : 1 ≤ n) (hρ : 0 < ρ) :
    let R1 : Matrix (Fin n) (Fin n) ℂ := 1
    let γ := kroneckerGammaR R1 R1 (1 / (n : ℝ)) ρ
    let γt := kroneckerGammaT R1 R1 (1 / (n : ℝ)) ρ
    let γ' := kroneckerGammaRDeriv R1 R1 (1 / (n : ℝ)) ρ
    let γt' := kroneckerGammaTDeriv R1 R1 (1 / (n : ℝ)) ρ
    let V' := kroneckerVarianceDeriv R1 R1 (1 / (n : ℝ)) ρ
    kroneckerFixedPointDerivFst R1 R1 (1 / (n : ℝ)) ρ < 0 ∧
    kroneckerFixedPointDerivSnd R1 R1 (1 / (n : ℝ)) ρ < 0 ∧
    (γ' * γt + γ * γt') / (1 - γ * γt) < 0 ∧
    0 < V' ∧
    (γ' * γt + γ * γt') / (1 - γ * γt) ≠ V' := by
  dsimp only
  set R1 : Matrix (Fin n) (Fin n) ℂ := 1
  have hα : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have h1_ne : R1 ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 ⟨0, hn⟩) ⟨0, hn⟩
    simp [R1] at h00
  have hfp_neg := kroneckerFixedPointDerivFst_neg Matrix.PosSemidef.one h1_ne
    Matrix.PosSemidef.one h1_ne hα hρ
  have hftp_neg := kroneckerFixedPointDerivSnd_neg Matrix.PosSemidef.one h1_ne
    Matrix.PosSemidef.one h1_ne hα hρ
  set f₀ := isotropicKroneckerFactor ρ
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos hρ
  have h1 : ρ * f₀ ^ 2 = 1 - f₀ := by linarith [isotropicKroneckerFactor_quadratic hρ]
  have hf₀_lt1 : f₀ < 1 := by nlinarith [sq_pos_of_pos hf₀_pos]
  have hγ_eq : kroneckerGammaR R1 R1 (1 / (n : ℝ)) ρ = f₀ ^ 2 :=
    kroneckerGammaR_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ
  have hγt_eq : kroneckerGammaT R1 R1 (1 / (n : ℝ)) ρ = f₀ ^ 2 :=
    kroneckerGammaT_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ
  have hp_pos := snd_add_mul_kroneckerFixedPointDerivSnd_pos Matrix.PosSemidef.one h1_ne
    Matrix.PosSemidef.one h1_ne hα hρ
  have hpt_pos := fst_add_mul_kroneckerFixedPointDerivFst_pos Matrix.PosSemidef.one h1_ne
    Matrix.PosSemidef.one h1_ne hα hρ
  have hcube : ((R1 * kroneckerResolventR R1
      (ρ * (kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).2)) ^ 3).trace.re =
      (n : ℝ) * f₀ ^ 3 := by
    have hp := kroneckerFixedPoint_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ
    have hres : kroneckerResolventR R1 (ρ * f₀) = (f₀ : ℂ) • R1 := by
      rw [kroneckerResolventR_def]; refine Matrix.inv_eq_right_inv ?_
      have hmul : f₀ + ρ * f₀ * f₀ = 1 := by linarith [isotropicKroneckerFactor_quadratic hρ]
      dsimp only [R1]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hmul,
        Complex.ofReal_one, one_smul]
    have hsq : ((f₀ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * ((f₀ : ℂ) • 1) =
        ((f₀ ^ 2 : ℝ) : ℂ) • 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, ← sq]
    have hcubeM : ((f₀ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 3 = ((f₀ ^ 3 : ℝ) : ℂ) • 1 := by
      rw [pow_succ, pow_two, hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul, ← pow_succ]
    rw [hp, hres]; dsimp only [R1]
    rw [Matrix.one_mul, hcubeM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hcubeT : ((R1 * kroneckerResolventR R1
      (ρ * (kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).1)) ^ 3).trace.re =
      (n : ℝ) * f₀ ^ 3 := by
    have hp := kroneckerFixedPoint_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ
    have h12 : (kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).1 =
        (kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).2 := by rw [hp]
    rw [h12]; exact hcube
  have hγ'_neg : kroneckerGammaRDeriv R1 R1 (1 / (n : ℝ)) ρ < 0 := by
    rw [kroneckerGammaRDeriv_def, hcube]
    have hl : -2 * (1 / (n : ℝ)) * ((n : ℝ) * f₀ ^ 3) *
        ((kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).2 +
          ρ * kroneckerFixedPointDerivSnd R1 R1 (1 / (n : ℝ)) ρ) =
        -(2 * f₀ ^ 3 * ((kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).2 +
          ρ * kroneckerFixedPointDerivSnd R1 R1 (1 / (n : ℝ)) ρ)) := by
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn0]
    rw [hl]; exact neg_lt_zero.mpr (mul_pos (by positivity) hp_pos)
  have hγt'_neg : kroneckerGammaTDeriv R1 R1 (1 / (n : ℝ)) ρ < 0 := by
    rw [kroneckerGammaTDeriv_def, hcubeT]
    have hl : -2 * (1 / (n : ℝ)) * ((n : ℝ) * f₀ ^ 3) *
        ((kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).1 +
          ρ * kroneckerFixedPointDerivFst R1 R1 (1 / (n : ℝ)) ρ) =
        -(2 * f₀ ^ 3 * ((kroneckerFixedPoint R1 R1 (1 / (n : ℝ)) ρ).1 +
          ρ * kroneckerFixedPointDerivFst R1 R1 (1 / (n : ℝ)) ρ)) := by
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn0]
    rw [hl]; exact neg_lt_zero.mpr (mul_pos (by positivity) hpt_pos)
  have hden_pos : 0 < 1 - kroneckerGammaR R1 R1 (1 / (n : ℝ)) ρ *
      kroneckerGammaT R1 R1 (1 / (n : ℝ)) ρ := by
    rw [hγ_eq, hγt_eq]
    have hsq1 : f₀ ^ 2 < 1 := by nlinarith
    nlinarith
  have h910_neg : (kroneckerGammaRDeriv R1 R1 (1 / (n : ℝ)) ρ *
      kroneckerGammaT R1 R1 (1 / (n : ℝ)) ρ +
      kroneckerGammaR R1 R1 (1 / (n : ℝ)) ρ *
      kroneckerGammaTDeriv R1 R1 (1 / (n : ℝ)) ρ) /
      (1 - kroneckerGammaR R1 R1 (1 / (n : ℝ)) ρ *
        kroneckerGammaT R1 R1 (1 / (n : ℝ)) ρ) < 0 := by
    have hγp : 0 < kroneckerGammaR R1 R1 (1 / (n : ℝ)) ρ := by rw [hγ_eq]; positivity
    have hγtp : 0 < kroneckerGammaT R1 R1 (1 / (n : ℝ)) ρ := by rw [hγt_eq]; positivity
    exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  have hV'_pos : 0 < kroneckerVarianceDeriv R1 R1 (1 / (n : ℝ)) ρ := by
    have hΔ : 1 - ρ ^ 2 * f₀ ^ 2 * f₀ ^ 2 = f₀ * (1 + ρ * f₀ ^ 2) := by
      calc 1 - ρ ^ 2 * f₀ ^ 2 * f₀ ^ 2 = (1 - ρ * f₀ ^ 2) * (1 + ρ * f₀ ^ 2) := by ring
        _ = f₀ * (1 + ρ * f₀ ^ 2) := by rw [h1]; ring
    have hnum : -f₀ ^ 2 * f₀ + ρ * f₀ ^ 2 * f₀ ^ 2 * f₀ = -f₀ ^ 4 := by
      calc -f₀ ^ 2 * f₀ + ρ * f₀ ^ 2 * f₀ ^ 2 * f₀ = -f₀ ^ 3 * (1 - ρ * f₀ ^ 2) := by ring
        _ = -f₀ ^ 4 := by rw [h1]; ring
    have hfp_eq : kroneckerFixedPointDerivFst R1 R1 (1 / (n : ℝ)) ρ =
        -f₀ ^ 3 / (1 + ρ * f₀ ^ 2) := by
      rw [kroneckerFixedPointDerivFst_def, kroneckerStabilityDenom_def,
        kroneckerFixedPoint_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ,
        hγ_eq, hγt_eq, hΔ, hnum]
      field_simp [hf₀_pos.ne', (by positivity : 1 + ρ * f₀ ^ 2 ≠ 0)]
    have hftp_eq : kroneckerFixedPointDerivSnd R1 R1 (1 / (n : ℝ)) ρ =
        -f₀ ^ 3 / (1 + ρ * f₀ ^ 2) := by
      rw [kroneckerFixedPointDerivSnd_def, kroneckerStabilityDenom_def,
        kroneckerFixedPoint_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ,
        hγ_eq, hγt_eq, hΔ, hnum]
      field_simp [hf₀_pos.ne', (by positivity : 1 + ρ * f₀ ^ 2 ≠ 0)]
    have hγ'_eq : kroneckerGammaRDeriv R1 R1 (1 / (n : ℝ)) ρ =
        -2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) := by
      rw [kroneckerGammaRDeriv_def, hcube,
        kroneckerFixedPoint_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ, hftp_eq]
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hc : f₀ + ρ * (-f₀ ^ 3 / (1 + ρ * f₀ ^ 2)) = f₀ / (1 + ρ * f₀ ^ 2) := by
        field_simp [(by positivity : 1 + ρ * f₀ ^ 2 ≠ 0)]; ring
      field_simp [hn0, (by positivity : 1 + ρ * f₀ ^ 2 ≠ 0)]; linarith [h1]
    have hγt'_eq : kroneckerGammaTDeriv R1 R1 (1 / (n : ℝ)) ρ =
        -2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) := by
      rw [kroneckerGammaTDeriv_def, hcubeT,
        kroneckerFixedPoint_one_one (Fintype.card_fin n) (Fintype.card_fin n) hn hρ, hfp_eq]
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn0, (by positivity : 1 + ρ * f₀ ^ 2 ≠ 0)]; linarith [h1]
    have hΔ_pos := kroneckerStabilityDenom_pos (RbarR := R1) (RbarT := R1)
      Matrix.PosSemidef.one h1_ne Matrix.PosSemidef.one h1_ne hα hρ
    rw [kroneckerVarianceDeriv_def, kroneckerStabilityDenom_def, hγ_eq, hγt_eq, hγ'_eq, hγt'_eq]
    have hnum_eq :
        2 * ρ * f₀ ^ 2 * f₀ ^ 2 + ρ ^ 2 * (-2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) * f₀ ^ 2 +
          f₀ ^ 2 * (-2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2))) =
        2 * ρ * f₀ ^ 5 / (1 + ρ * f₀ ^ 2) := by
      field_simp [(by positivity : 1 + ρ * f₀ ^ 2 ≠ 0)]; linarith [h1]
    rw [hnum_eq]
    have hΔ' : 0 < 1 - ρ ^ 2 * f₀ ^ 2 * f₀ ^ 2 := by
      calc 0 < kroneckerStabilityDenom R1 R1 (1 / (n : ℝ)) ρ := hΔ_pos
        _ = 1 - ρ ^ 2 * f₀ ^ 2 * f₀ ^ 2 := by rw [kroneckerStabilityDenom_def, hγ_eq, hγt_eq]
    exact div_pos (by positivity) hΔ'
  exact ⟨hfp_neg, hftp_neg, h910_neg, hV'_pos, (h910_neg.trans hV'_pos).ne⟩

end Papers.arxiv_2510_20307
