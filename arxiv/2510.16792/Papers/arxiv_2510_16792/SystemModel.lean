module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Wai Ho Mow, "Non-Orthogonal Pilot
   Sequence Design for Multi-Cells Interference Networks", arXiv:2510.16792 (v1),
   https://arxiv.org/abs/2510.16792v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Preliminaries, System Model, Channel Estimation, and Welch Bounds

This module formalizes Section II of Zhi Gu and Wai Ho Mow, *Non-Orthogonal Pilot Sequence Design
for Multi-Cells Interference Networks* (`arXiv:2510.16792v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_16792.seqInner` and `Papers.arxiv_2510_16792.seqNormSq`: inner product
  $\langle \mathbf{a}, \mathbf{b} \rangle = \sum_{k=0}^{\tau-1} a[k] b^*[k]$ and squared Euclidean
  norm $\|\mathbf{a}\|^2$ of complex sequences of length $\tau$, together with Cauchy-Schwarz
  (`norm_seqInner_sq_le`) and unit-energy predicate `IsUnitEnergySeq`.
- `Papers.arxiv_2510_16792.zeta` and `Papers.arxiv_2510_16792.fourierMatrix`: $N$-th complex
  root of unity $\zeta_N = e^{2\pi i / N}$ and normalized $N \times N$ Fourier matrix
  $[\mathbf{F}_N]_{i,j} = \frac{1}{\sqrt{N}} \zeta_N^{-ij}$, with root-of-unity orthogonality
  (`sum_zeta_orthogonality`) and unitarity (`fourierMatrix_mul_conjTranspose`,
  `conjTranspose_mul_fourierMatrix`).
- `Papers.arxiv_2510_16792.IsInterferenceMatrix`, `Papers.arxiv_2510_16792.PilotSeqSet`,
  `Papers.arxiv_2510_16792.receivedPilotSignalSplit`, and
  `Papers.arxiv_2510_16792.receivedPilotSignal`: Wyner-type multi-cell interference power factor
  matrix $\mathbf{B}$, multi-cell pilot sequence collection $\mathcal{S}$, and received uplink
  training signal models.
- `Papers.arxiv_2510_16792.lsChannelEstimate`, `Papers.arxiv_2510_16792.intraCellInterference`,
  `Papers.arxiv_2510_16792.interCellInterference`, `Papers.arxiv_2510_16792.lsMSE`,
  `Papers.arxiv_2510_16792.extendedGramMatrix`, `Papers.arxiv_2510_16792.etsc`, and
  `Papers.arxiv_2510_16792.sumLsMSE`: least-squares (LS) channel estimate, intra-cell and
  inter-cell training interference $\Psi_{j,k}$ and $\Upsilon_{j,k}$, Frobenius norm squared
  `frobNormSq`, extended Gram matrix $\mathbf{G_B}$, extended total squared correlation (ETSC),
  and the decomposition of sum LS MSE in terms of ETSC (`sumLsMSE_eq_etsc`).
- `Papers.arxiv_2510_16792.paprRatio`, `Papers.arxiv_2510_16792.paprDb`,
  `Papers.arxiv_2510_16792.IsUnimodularSeq`, and
  `Papers.arxiv_2510_16792.IsUnimodularPilotSet`: Peak-to-Average Power Ratio (PAPR) in linear
  scale and decibels, unimodular sequence predicates, and proofs that unimodular sequences have
  unit energy and achieve the minimum $0\text{ dB}$ PAPR (`paprRatio_ge_one`, `paprDb_nonneg`,
  `IsUnimodularSeq.paprRatio_eq_one`, `IsUnimodularSeq.paprDb_eq_zero`).
- `Papers.arxiv_2510_16792.systemGramMatrix`, `Papers.arxiv_2510_16792.tsc`,
  `Papers.arxiv_2510_16792.welch_bound_single_cell`, `Papers.arxiv_2510_16792.welch_bound`,
  `Papers.arxiv_2510_16792.IsWBESeqSet`,
  `Papers.arxiv_2510_16792.isWBESeqSet_iff_mul_conjTranspose`, and
  `Papers.arxiv_2510_16792.twoCellExtendedWelchBound`: traditional Gram matrix $\mathbf{G}$,
  total squared correlation (TSC), the Welch bound and Welch-bound-equality (WBE) row-orthogonality
  characterization $\mathbf{S}\mathbf{S}^H = \frac{K}{\tau}\mathbf{I}_\tau$, and the two-cell
  extended Welch bound formula.

## Source correspondence

- Section II notation list (`Manuscript_v6.tex`, lines 145–157): `seqInner`, `seqNormSq`,
  `IsUnitEnergySeq`, `zeta`, `fourierMatrix`, `seqPhase`.
- Section II-A, Eq. (1)–(3) (`Manuscript_v6.tex`, lines 159–202): `IsInterferenceMatrix`,
  `PilotSeqSet`, `userSeq`, `IsUnitEnergyPilotSet`, `receivedPilotSignalSplit`,
  `receivedPilotSignal`, `receivedPilotSignalSplit_eq_receivedPilotSignal`.
- Section II-B, Eq. (4)–(16) (`Manuscript_v6.tex`, lines 205–279): `lsChannelEstimate`,
  `lsChannelEstimate_sub_true_channel`, `intraCellInterference`, `interCellInterference`, `lsMSE`,
  `frobNormSq`, `totalIntraInterference`, `totalIntraInterference_eq`, `totalInterInterference`,
  `totalInterInterference_eq`, `extendedGramMatrix`, `extendedGramMatrix_isHermitian`, `etsc`,
  `etsc_eq_intra_add_inter`, `sumLsMSE`, `sumLsMSE_eq_etsc`, `paprRatio`, `paprDb`,
  `IsUnimodularSeq`, `IsUnimodularPilotSet`.
- Section II-C, Eq. (17)–(19) (`Manuscript_v6.tex`, lines 280–318): `allOnesMatrix`,
  `systemGramMatrix`, `tsc`, `etsc_allOnesMatrix_eq_tsc`, `welch_bound_single_cell`, `welch_bound`,
  `IsWBESeqSet`, `isWBESeqSet_iff_mul_conjTranspose`, `twoCellExtendedWelchBound`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16792

open Complex
open scoped BigOperators Matrix ComplexOrder

/-! ### Section II: Sequence Inner Product, Norms, Roots of Unity, and Fourier Matrix -/

/-- The inner product $\langle \mathbf{a}, \mathbf{b} \rangle = \sum_{k=0}^{\tau-1} a[k] b^*[k]$
between two complex-valued sequences of length $\tau$, linear in the first argument and
conjugate-linear in the second argument. -/
def seqInner {τ : ℕ} (a b : Fin τ → ℂ) : ℂ :=
  ∑ k : Fin τ, a k * star (b k)

theorem seqInner_def {τ : ℕ} (a b : Fin τ → ℂ) :
    seqInner a b = ∑ k : Fin τ, a k * star (b k) :=
  rfl

@[simp]
theorem seqInner_zero_left {τ : ℕ} (b : Fin τ → ℂ) :
    seqInner (0 : Fin τ → ℂ) b = 0 := by
  simp [seqInner]

@[simp]
theorem seqInner_zero_right {τ : ℕ} (a : Fin τ → ℂ) :
    seqInner a (0 : Fin τ → ℂ) = 0 := by
  simp [seqInner]

@[simp]
theorem seqInner_conj_symm {τ : ℕ} (a b : Fin τ → ℂ) :
    star (seqInner a b) = seqInner b a := by
  simp [seqInner, mul_comm]

theorem seqInner_eq_dotProduct_star {τ : ℕ} (a b : Fin τ → ℂ) :
    seqInner a b = a ⬝ᵥ star b :=
  rfl

theorem star_seqInner_eq_star_dotProduct {τ : ℕ} (a b : Fin τ → ℂ) :
    star (seqInner a b) = star a ⬝ᵥ b := by
  simp [seqInner, dotProduct]

theorem seqInner_self_eq_sum_norm_sq {τ : ℕ} (a : Fin τ → ℂ) :
    seqInner a a = ∑ k : Fin τ, (‖a k‖ ^ 2 : ℂ) := by
  unfold seqInner
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj']

@[simp]
theorem seqInner_self_re {τ : ℕ} (a : Fin τ → ℂ) :
    (seqInner a a).re = ∑ k : Fin τ, ‖a k‖ ^ 2 := by
  rw [seqInner_self_eq_sum_norm_sq]
  have h : (∑ k : Fin τ, (‖a k‖ ^ 2 : ℂ)) = ((∑ k : Fin τ, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, ofReal_re]

@[simp]
theorem seqInner_self_im {τ : ℕ} (a : Fin τ → ℂ) :
    (seqInner a a).im = 0 := by
  rw [seqInner_self_eq_sum_norm_sq]
  have h : (∑ k : Fin τ, (‖a k‖ ^ 2 : ℂ)) = ((∑ k : Fin τ, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, ofReal_im]

/-- The squared Euclidean norm $\|\mathbf{a}\|^2 = \sum_{k=0}^{\tau-1} |a[k]|^2$ of a complex
sequence of length $\tau$. -/
noncomputable def seqNormSq {τ : ℕ} (a : Fin τ → ℂ) : ℝ :=
  ∑ k : Fin τ, ‖a k‖ ^ 2

theorem seqNormSq_def {τ : ℕ} (a : Fin τ → ℂ) :
    seqNormSq a = ∑ k : Fin τ, ‖a k‖ ^ 2 :=
  rfl

theorem seqNormSq_nonneg {τ : ℕ} (a : Fin τ → ℂ) :
    0 ≤ seqNormSq a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem seqNormSq_zero {τ : ℕ} :
    seqNormSq (0 : Fin τ → ℂ) = 0 := by
  simp [seqNormSq]

theorem seqNormSq_eq_zero_iff {τ : ℕ} (a : Fin τ → ℂ) :
    seqNormSq a = 0 ↔ a = 0 := by
  unfold seqNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖a k‖)]
  simp [funext_iff]

theorem seqNormSq_eq_seqInner_re {τ : ℕ} (a : Fin τ → ℂ) :
    seqNormSq a = (seqInner a a).re :=
  (seqInner_self_re a).symm

theorem ofReal_seqNormSq {τ : ℕ} (a : Fin τ → ℂ) :
    (seqNormSq a : ℂ) = seqInner a a := by
  rw [seqInner_self_eq_sum_norm_sq, seqNormSq]
  push_cast
  rfl

/-- Cauchy-Schwarz inequality $|\langle \mathbf{a}, \mathbf{b} \rangle|^2 \le \|\mathbf{a}\|^2
\|\mathbf{b}\|^2$ for complex sequences of length $\tau$. -/
theorem norm_seqInner_sq_le {τ : ℕ} (a b : Fin τ → ℂ) :
    ‖seqInner a b‖ ^ 2 ≤ seqNormSq a * seqNormSq b := by
  have h1 : ‖seqInner a b‖ ≤ ∑ k : Fin τ, ‖a k‖ * ‖b k‖ := by
    unfold seqInner
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, norm_star]
  have h2 : ‖seqInner a b‖ ^ 2 ≤ (∑ k : Fin τ, ‖a k‖ * ‖b k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖a k‖) (fun k ↦ ‖b k‖))

/-- Predicate asserting that a complex sequence $\mathbf{a}$ has unit energy
$\|\mathbf{a}\|^2 = 1$. -/
def IsUnitEnergySeq {τ : ℕ} (a : Fin τ → ℂ) : Prop :=
  seqNormSq a = 1

@[simp]
theorem isUnitEnergySeq_iff {τ : ℕ} (a : Fin τ → ℂ) :
    IsUnitEnergySeq a ↔ seqNormSq a = 1 :=
  Iff.rfl

theorem IsUnitEnergySeq.seqInner_self {τ : ℕ} {a : Fin τ → ℂ} (ha : IsUnitEnergySeq a) :
    seqInner a a = 1 := by
  rw [← ofReal_seqNormSq, ha, ofReal_one]

theorem IsUnitEnergySeq.star_dotProduct_self {τ : ℕ} {a : Fin τ → ℂ} (ha : IsUnitEnergySeq a) :
    star a ⬝ᵥ a = 1 := by
  rw [← star_seqInner_eq_star_dotProduct, ha.seqInner_self, star_one]

/-- The primitive $N$-th complex root of unity $\zeta_N = e^{2\pi i / N}$. -/
noncomputable def zeta (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem zeta_def (N : ℕ) :
    zeta N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) :=
  rfl

private theorem zeta_eq_exp_ofReal_mul_I (N : ℕ) :
    zeta N = Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold zeta
  congr 1
  push_cast
  ring

@[simp]
theorem norm_zeta (N : ℕ) : ‖zeta N‖ = 1 := by
  rw [zeta_eq_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem zeta_ne_zero (N : ℕ) : zeta N ≠ 0 :=
  Complex.exp_ne_zero _

theorem star_zeta (N : ℕ) : star (zeta N) = (zeta N)⁻¹ := by
  rw [zeta_eq_exp_ofReal_mul_I, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem star_zeta_zpow (N : ℕ) (m : ℤ) :
    star (zeta N ^ m) = zeta N ^ (-m) := by
  rw [Complex.star_def, map_zpow₀, ← Complex.star_def, star_zeta, inv_zpow, ← zpow_neg]

theorem zeta_pow_N (N : ℕ) : zeta N ^ N = 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · unfold zeta
    rw [← Complex.exp_nat_mul]
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I :=
      mul_div_cancel₀ _ hN'
    rw [hmul, Complex.exp_two_pi_mul_I]

/-- Orthogonality of discrete Fourier modes: for $0 < N$ and $\mu, \nu \in \{0, \dots, N-1\}$,
$\sum_{k=0}^{N-1} \zeta_N^{-\mu k} (\zeta_N^{-\nu k})^* = N \delta_{\mu,\nu}$. -/
theorem sum_zeta_orthogonality {N : ℕ} (hN : 0 < N) (μ ν : Fin N) :
    ∑ k : Fin N,
      zeta N ^ (-((μ.val * k.val : ℕ) : ℤ)) * star (zeta N ^ (-((ν.val * k.val : ℕ) : ℤ))) =
      if μ = ν then (N : ℂ) else 0 := by
  split_ifs with hμν
  · subst hμν
    have hterm : ∀ k : Fin N,
        zeta N ^ (-((μ.val * k.val : ℕ) : ℤ)) * star (zeta N ^ (-((μ.val * k.val : ℕ) : ℤ))) =
        1 := by
      intro k
      rw [star_zeta_zpow, neg_neg, ← zpow_add₀ (zeta_ne_zero N), neg_add_cancel, zpow_zero]
    simp_rw [hterm]
    simp
  · let d : ℤ := (ν.val : ℤ) - (μ.val : ℤ)
    let r : ℂ := zeta N ^ d
    have hterm : ∀ k : Fin N,
        zeta N ^ (-((μ.val * k.val : ℕ) : ℤ)) * star (zeta N ^ (-((ν.val * k.val : ℕ) : ℤ))) =
        r ^ k.val := by
      intro k
      rw [star_zeta_zpow, neg_neg, ← zpow_add₀ (zeta_ne_zero N), ← zpow_natCast, ← zpow_mul]
      congr 1
      dsimp [d]
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ r ^ k)]
    have hrN : r ^ N = 1 := by
      dsimp [r]
      rw [← zpow_natCast, ← zpow_mul, mul_comm d (N : ℤ), zpow_mul, zpow_natCast, zeta_pow_N,
        one_zpow]
    have hr1 : r ≠ 1 := by
      intro hr1_eq
      dsimp [r, zeta] at hr1_eq
      rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at hr1_eq
      rcases hr1_eq with ⟨m, hm⟩
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd : (d : ℂ) = (m : ℂ) * (N : ℂ) := by
        apply mul_right_cancel₀ hpi_ne
        have hstep : (d : ℂ) * (2 * Real.pi * Complex.I) =
            (d : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) * (N : ℂ) := by
          field_simp [hN_ne]
        rw [hstep, hm]
        ring
      have hd_int : d = m * (N : ℤ) := by
        exact_mod_cast hd
      have hlt1 : -(N : ℤ) < d := by
        dsimp [d]
        omega
      have hlt2 : d < (N : ℤ) := by
        dsimp [d]
        omega
      have hm0 : m = 0 := by
        nlinarith
      have hd0 : d = 0 := by
        rw [hd_int, hm0, zero_mul]
      apply hμν
      ext
      dsimp [d] at hd0
      omega
    have hgeom : (∑ k ∈ Finset.range N, r ^ k) * (r - 1) = 0 := by
      rw [geom_sum_mul, hrN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr1)

/-- The normalized $N \times N$ Fourier matrix $\mathbf{F}_N$ with entries
$[\mathbf{F}_N]_{i,j} = \frac{1}{\sqrt{N}} \zeta_N^{-ij}$ for $0$-indexed $i, j \in \mathrm{Fin}\,N$
(corresponding to $1$-indexed $(i-1)(j-1)$). -/
noncomputable def fourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (1 / Real.sqrt (N : ℝ) : ℂ) * (zeta N) ^ (-((i.val * j.val : ℕ) : ℤ))

@[simp]
theorem fourierMatrix_apply (N : ℕ) (i j : Fin N) :
    fourierMatrix N i j =
      (1 / Real.sqrt (N : ℝ) : ℂ) * (zeta N) ^ (-((i.val * j.val : ℕ) : ℤ)) :=
  rfl

theorem fourierMatrix_isSymm (N : ℕ) : (fourierMatrix N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fourierMatrix_apply, mul_comm i.val j.val]

theorem norm_fourierMatrix_apply_sq {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    ‖fourierMatrix N i j‖ ^ 2 = 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fourierMatrix_apply, norm_mul, norm_zpow, norm_zeta, one_zpow, mul_one]
  have hnorm : ‖(1 / Real.sqrt (N : ℝ) : ℂ)‖ = 1 / Real.sqrt (N : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  rw [hnorm, div_pow, one_pow, Real.sq_sqrt hN_pos.le]

theorem fourierMatrix_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    fourierMatrix N * (fourierMatrix N)ᴴ = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  ext μ ν
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin N,
      fourierMatrix N μ k * (fourierMatrix N)ᴴ k ν =
        ((1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ)) *
          (zeta N ^ (-((μ.val * k.val : ℕ) : ℤ)) *
            star (zeta N ^ (-((ν.val * k.val : ℕ) : ℤ)))) := by
    intro k
    rw [Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply, star_mul,
      Complex.star_def, map_div₀, map_one, Complex.conj_ofReal, ← Complex.star_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_zeta_orthogonality hN μ ν]
  have hprod : (1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ) = 1 / (N : ℂ) := by
    have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hN_pos.le
    rw [one_div_mul_one_div, hsq]
  rw [hprod]
  split_ifs with hμν
  · subst hμν
    rw [Matrix.one_apply_eq, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')]
  · rw [Matrix.one_apply_ne hμν, mul_zero]

theorem conjTranspose_mul_fourierMatrix {N : ℕ} (hN : 0 < N) :
    (fourierMatrix N)ᴴ * fourierMatrix N = 1 := by
  have hsymm : (fourierMatrix N)ᵀ = fourierMatrix N := fourierMatrix_isSymm N
  have h1 := congrArg Matrix.transpose (fourierMatrix_mul_conjTranspose hN)
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymm] at h1
  have h2 : ((fourierMatrix N)ᴴ)ᵀ = (fourierMatrix N)ᴴ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, fourierMatrix_apply,
      mul_comm i.val j.val]
  rwa [h2] at h1

/-- The element-wise phase $\varphi(\mathbf{a})_k = \arg(a[k])$ of a complex sequence
$\mathbf{a}$. -/
noncomputable def seqPhase {τ : ℕ} (a : Fin τ → ℂ) (k : Fin τ) : ℝ :=
  Complex.arg (a k)

@[simp]
theorem seqPhase_apply {τ : ℕ} (a : Fin τ → ℂ) (k : Fin τ) :
    seqPhase a k = Complex.arg (a k) :=
  rfl

/-! ### Section II-A: Multi-Cell System Model -/

/-- Standing conditions on the $J \times J$ inter-cell interference power factor matrix
$\mathbf{B} = [\beta_{m,n}]$: $\mathbf{B}$ is symmetric, $\beta_{m,n} \in [0, 1]$ for all $m, n$,
and $\beta_{m,m} = 1$ for all $m$. -/
def IsInterferenceMatrix {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) : Prop :=
  B.IsSymm ∧ (∀ m n : Fin J, B m n ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ m : Fin J, B m m = 1

theorem isInterferenceMatrix_iff {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) :
    IsInterferenceMatrix B ↔
      B.IsSymm ∧ (∀ m n : Fin J, B m n ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ m : Fin J, B m m = 1 :=
  Iff.rfl

theorem IsInterferenceMatrix.isSymm {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : IsInterferenceMatrix B) : B.IsSymm :=
  hB.1

theorem IsInterferenceMatrix.entry_nonneg {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : IsInterferenceMatrix B) (m n : Fin J) : 0 ≤ B m n :=
  (hB.2.1 m n).1

theorem IsInterferenceMatrix.entry_le_one {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : IsInterferenceMatrix B) (m n : Fin J) : B m n ≤ 1 :=
  (hB.2.1 m n).2

theorem IsInterferenceMatrix.diag_eq_one {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : IsInterferenceMatrix B) (m : Fin J) : B m m = 1 :=
  hB.2.2 m

/-- A multi-cell pilot sequence collection $\mathcal{S} = [\mathbf{S}_0, \dots, \mathbf{S}_{J-1}]$,
where each cell $j \in \mathrm{Fin}\,J$ is assigned a pilot matrix
$\mathbf{S}_j \in \mathbb{C}^{\tau \times K}$ whose columns are the $K$ user pilot sequences of
length $\tau$. -/
abbrev PilotSeqSet (J K τ : ℕ) : Type :=
  Fin J → Matrix (Fin τ) (Fin K) ℂ

/-- The pilot sequence $\mathbf{s}_{j,k} \in \mathbb{C}^\tau$ assigned to user $k$ in cell $j$,
extracted as the $k$-th column of $\mathbf{S}_j$. -/
def userSeq {J K τ : ℕ} (S : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) : Fin τ → ℂ :=
  fun t ↦ S j t k

@[simp]
theorem userSeq_apply {J K τ : ℕ} (S : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) (t : Fin τ) :
    userSeq S j k t = S j t k :=
  rfl

theorem conjTranspose_mul_apply {J K τ : ℕ} (S : PilotSeqSet J K τ) (i j : Fin J) (m n : Fin K) :
    ((S i)ᴴ * S j) m n = star (seqInner (userSeq S i m) (userSeq S j n)) := by
  rw [Matrix.mul_apply, seqInner, star_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [userSeq, mul_comm]

theorem conjTranspose_mul_apply_eq_seqInner {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (i j : Fin J) (m n : Fin K) :
    ((S i)ᴴ * S j) m n = seqInner (userSeq S j n) (userSeq S i m) := by
  rw [conjTranspose_mul_apply, seqInner_conj_symm]

theorem norm_conjTranspose_mul_apply_sq {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (i j : Fin J) (m n : Fin K) :
    ‖((S i)ᴴ * S j) m n‖ ^ 2 = ‖seqInner (userSeq S i m) (userSeq S j n)‖ ^ 2 := by
  rw [conjTranspose_mul_apply, norm_star]

/-- Predicate asserting that every user's pilot sequence $\mathbf{s}_{j,k}$ in a multi-cell pilot
sequence collection $\mathcal{S}$ has unit energy $\|\mathbf{s}_{j,k}\|^2 = 1$. -/
def IsUnitEnergyPilotSet {J K τ : ℕ} (S : PilotSeqSet J K τ) : Prop :=
  ∀ j : Fin J, ∀ k : Fin K, IsUnitEnergySeq (userSeq S j k)

@[simp]
theorem isUnitEnergyPilotSet_iff {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    IsUnitEnergyPilotSet S ↔ ∀ j : Fin J, ∀ k : Fin K, IsUnitEnergySeq (userSeq S j k) :=
  Iff.rfl

theorem IsUnitEnergyPilotSet.diag_eq_one {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hS : IsUnitEnergyPilotSet S) (j : Fin J) (k : Fin K) :
    ((S j)ᴴ * S j) k k = 1 := by
  rw [conjTranspose_mul_apply, (hS j k).seqInner_self, star_one]

/-- The received uplink training pilot signal at base station $j$, decomposed explicitly into
desired intra-cell signal, inter-cell interference from cells $\bar{j} \ne j$, and additive noise
$\mathbf{n}^{\mathrm{pilot}}_j$. -/
noncomputable def receivedPilotSignalSplit {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (h : Fin J → Fin J → Fin K → ℂ)
    (nPilot : Fin J → Fin τ → ℂ) (j : Fin J) : Fin τ → ℂ :=
  (∑ k : Fin K, h j j k • userSeq S j k) +
    (∑ jBar ∈ Finset.univ.erase j,
      (Real.sqrt (B j jBar) : ℂ) • ∑ k : Fin K, h j jBar k • userSeq S jBar k) +
    nPilot j

/-- The unified received uplink training pilot signal
$\mathbf{y}^{\mathrm{pilot}}_j = \sum_{\bar{j}=0}^{J-1} \sqrt{\beta_{j,\bar{j}}}
\sum_{k=0}^{K-1} h_{j,\bar{j},k} \mathbf{s}_{\bar{j},k} + \mathbf{n}^{\mathrm{pilot}}_j$
at base station $j$. -/
noncomputable def receivedPilotSignal {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (h : Fin J → Fin J → Fin K → ℂ)
    (nPilot : Fin J → Fin τ → ℂ) (j : Fin J) : Fin τ → ℂ :=
  (∑ jBar : Fin J,
    (Real.sqrt (B j jBar) : ℂ) • ∑ k : Fin K, h j jBar k • userSeq S jBar k) +
    nPilot j

/-- Under $\beta_{j,j} = 1$, the split intra-cell/inter-cell received pilot signal expression
coincides with the unified received pilot signal sum over all cells. -/
theorem receivedPilotSignalSplit_eq_receivedPilotSignal {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (h : Fin J → Fin J → Fin K → ℂ)
    (nPilot : Fin J → Fin τ → ℂ) (j : Fin J) (hB : B j j = 1) :
    receivedPilotSignalSplit S B h nPilot j = receivedPilotSignal S B h nPilot j := by
  unfold receivedPilotSignalSplit receivedPilotSignal
  congr 1
  have h1 : (∑ k : Fin K, h j j k • userSeq S j k) =
      (Real.sqrt (B j j) : ℂ) • ∑ k : Fin K, h j j k • userSeq S j k := by
    rw [hB, Real.sqrt_one, ofReal_one, one_smul]
  rw [h1]
  exact Finset.add_sum_erase Finset.univ
    (fun jBar ↦ (Real.sqrt (B j jBar) : ℂ) • ∑ k : Fin K, h j jBar k • userSeq S jBar k)
    (Finset.mem_univ j)

/-! ### Section II-B: Channel Estimation, Interference, Extended Gram Matrix, ETSC, MSE, and PAPR -/

/-- The least-squares (LS) channel estimate
$\hat{h}_{j,j,k}^{\mathrm{LS}} = \mathbf{s}_{j,k}^H \mathbf{y}^{\mathrm{pilot}}_j$ at base
station $j$ for user $k$. -/
def lsChannelEstimate {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (yPilot : Fin J → Fin τ → ℂ) (j : Fin J) (k : Fin K) : ℂ :=
  star (userSeq S j k) ⬝ᵥ yPilot j

theorem lsChannelEstimate_def {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (yPilot : Fin J → Fin τ → ℂ) (j : Fin J) (k : Fin K) :
    lsChannelEstimate S yPilot j k = star (userSeq S j k) ⬝ᵥ yPilot j :=
  rfl

/-- Deterministic decomposition of the least-squares channel estimation error
$\hat{h}_{j,j,k}^{\mathrm{LS}} - h_{j,j,k}$ into intra-cell pilot interference, inter-cell pilot
interference, and projected noise when $\|\mathbf{s}_{j,k}\|^2 = 1$ and $\beta_{j,j} = 1$. -/
theorem lsChannelEstimate_sub_true_channel {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (h : Fin J → Fin J → Fin K → ℂ)
    (nPilot : Fin J → Fin τ → ℂ) (j : Fin J) (k : Fin K)
    (hs : IsUnitEnergySeq (userSeq S j k)) (hB : B j j = 1) :
    lsChannelEstimate S (receivedPilotSignal S B h nPilot) j k - h j j k =
      (∑ n ∈ Finset.univ.erase k,
        h j j n * star (seqInner (userSeq S j k) (userSeq S j n))) +
      (∑ jBar ∈ Finset.univ.erase j,
        (Real.sqrt (B j jBar) : ℂ) *
          ∑ n : Fin K, h j jBar n * star (seqInner (userSeq S j k) (userSeq S jBar n))) +
      (star (userSeq S j k) ⬝ᵥ nPilot j) := by
  unfold lsChannelEstimate
  rw [← receivedPilotSignalSplit_eq_receivedPilotSignal S B h nPilot j hB]
  unfold receivedPilotSignalSplit
  rw [dotProduct_add, dotProduct_add]
  have hinner : ∀ (jBar : Fin J) (n : Fin K),
      star (userSeq S j k) ⬝ᵥ (h j jBar n • userSeq S jBar n) =
        h j jBar n * star (seqInner (userSeq S j k) (userSeq S jBar n)) := by
    intro jBar n
    rw [dotProduct_smul, smul_eq_mul, star_seqInner_eq_star_dotProduct]
  have hintra :
      star (userSeq S j k) ⬝ᵥ (∑ n : Fin K, h j j n • userSeq S j n) =
        h j j k + ∑ n ∈ Finset.univ.erase k,
          h j j n * star (seqInner (userSeq S j k) (userSeq S j n)) := by
    rw [dotProduct_sum]
    simp_rw [hinner j]
    rw [← Finset.add_sum_erase Finset.univ
      (fun n ↦ h j j n * star (seqInner (userSeq S j k) (userSeq S j n))) (Finset.mem_univ k),
      hs.seqInner_self, star_one, mul_one]
  have hinter' :
      star (userSeq S j k) ⬝ᵥ
        (∑ jBar ∈ Finset.univ.erase j,
          (Real.sqrt (B j jBar) : ℂ) • ∑ n : Fin K, h j jBar n • userSeq S jBar n) =
        ∑ jBar ∈ Finset.univ.erase j,
          (Real.sqrt (B j jBar) : ℂ) *
            ∑ n : Fin K, h j jBar n * star (seqInner (userSeq S j k) (userSeq S jBar n)) := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun jBar _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]
    simp_rw [hinner jBar]
  rw [hintra, hinter']
  ring

/-- The intra-cell interference power
$\Psi_{j,k} = \sum_{n \ne k} |\langle \mathbf{s}_{j,k}, \mathbf{s}_{j,n} \rangle|^2$
experienced by user $k$ in cell $j$ during the training phase. -/
noncomputable def intraCellInterference {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (j : Fin J) (k : Fin K) : ℝ :=
  ∑ n ∈ Finset.univ.erase k, ‖seqInner (userSeq S j k) (userSeq S j n)‖ ^ 2

theorem intraCellInterference_def {J K τ : ℕ} (S : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) :
    intraCellInterference S j k =
      ∑ n ∈ Finset.univ.erase k, ‖seqInner (userSeq S j k) (userSeq S j n)‖ ^ 2 :=
  rfl

theorem intraCellInterference_nonneg {J K τ : ℕ} (S : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) :
    0 ≤ intraCellInterference S j k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The inter-cell interference power
$\Upsilon_{j,k} = \sum_{\bar{j} \ne j} \beta_{j,\bar{j}} \sum_{n=0}^{K-1}
|\langle \mathbf{s}_{j,k}, \mathbf{s}_{\bar{j},n} \rangle|^2$
experienced by user $k$ in cell $j$ during the training phase. -/
noncomputable def interCellInterference {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (j : Fin J) (k : Fin K) : ℝ :=
  ∑ jBar ∈ Finset.univ.erase j,
    B j jBar * ∑ n : Fin K, ‖seqInner (userSeq S j k) (userSeq S jBar n)‖ ^ 2

theorem interCellInterference_def {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (j : Fin J) (k : Fin K) :
    interCellInterference S B j k =
      ∑ jBar ∈ Finset.univ.erase j,
        B j jBar * ∑ n : Fin K, ‖seqInner (userSeq S j k) (userSeq S jBar n)‖ ^ 2 :=
  rfl

theorem interCellInterference_nonneg {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : ∀ i j, 0 ≤ B i j) (j : Fin J) (k : Fin K) :
    0 ≤ interCellInterference S B j k :=
  Finset.sum_nonneg fun jBar _ ↦
    mul_nonneg (hB j jBar) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The least-squares channel estimation mean-squared error
$\mathrm{MSE}_{j,k}^{\mathrm{LS}} = \Psi_{j,k} + \Upsilon_{j,k} + \sigma^2$ for user $k$ in cell $j$
under independent unit-variance channel coefficients and noise variance $\sigma^2$. -/
noncomputable def lsMSE {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ)
    (σSq : ℝ) (j : Fin J) (k : Fin K) : ℝ :=
  intraCellInterference S j k + interCellInterference S B j k + σSq

theorem lsMSE_def {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ)
    (σSq : ℝ) (j : Fin J) (k : Fin K) :
    lsMSE S B σSq j k = intraCellInterference S j k + interCellInterference S B j k + σSq :=
  rfl

/-- The squared Frobenius norm $\|\mathbf{M}\|_F^2 = \sum_{i,j} |[\mathbf{M}]_{i,j}|^2$ of a
complex matrix $\mathbf{M}$. -/
noncomputable def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

theorem frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq M = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 :=
  rfl

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq Mᴴ = frobNormSq M := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, norm_star]

theorem frobNormSq_eq_trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    (frobNormSq M : ℂ) = (Mᴴ * M).trace := by
  rw [frobNormSq_def, Matrix.trace]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj']

theorem frobNormSq_conjTranspose_mul_eq_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobNormSq (Aᴴ * A) = frobNormSq (A * Aᴴ) := by
  apply Complex.ofReal_inj.mp
  rw [frobNormSq_eq_trace_conjTranspose_mul_self, frobNormSq_eq_trace_conjTranspose_mul_self,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    ((Aᴴ * A) * (Aᴴ * A)).trace
        = (Aᴴ * (A * (Aᴴ * A))).trace := by rw [Matrix.mul_assoc]
    _ = ((A * (Aᴴ * A)) * Aᴴ).trace := Matrix.trace_mul_comm Aᴴ (A * (Aᴴ * A))
    _ = ((A * Aᴴ) * (A * Aᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- The total intra-cell interference $I_{\mathrm{intra}} = \sum_{j=0}^{J-1} \sum_{k=0}^{K-1}
\Psi_{j,k}$ across all users and cells during the training phase. -/
noncomputable def totalIntraInterference {J K τ : ℕ} (S : PilotSeqSet J K τ) : ℝ :=
  ∑ j : Fin J, ∑ k : Fin K, intraCellInterference S j k

/-- For unit-energy pilot sequences, total intra-cell interference satisfies
$I_{\mathrm{intra}} = \sum_{j=0}^{J-1} \|\mathbf{S}_j^H \mathbf{S}_j\|_F^2 - JK$. -/
theorem totalIntraInterference_eq {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hS : IsUnitEnergyPilotSet S) :
    totalIntraInterference S = (∑ j : Fin J, frobNormSq ((S j)ᴴ * S j)) - (J : ℝ) * (K : ℝ) := by
  have hcell : ∀ j : Fin J,
      frobNormSq ((S j)ᴴ * S j) = (K : ℝ) + ∑ k : Fin K, intraCellInterference S j k := by
    intro j
    unfold frobNormSq intraCellInterference
    have hrow : ∀ k : Fin K,
        (∑ n : Fin K, ‖((S j)ᴴ * S j) k n‖ ^ 2) =
          1 + ∑ n ∈ Finset.univ.erase k, ‖seqInner (userSeq S j k) (userSeq S j n)‖ ^ 2 := by
      intro k
      simp_rw [norm_conjTranspose_mul_apply_sq]
      rw [← Finset.add_sum_erase Finset.univ
        (fun n ↦ ‖seqInner (userSeq S j k) (userSeq S j n)‖ ^ 2) (Finset.mem_univ k),
        (hS j k).seqInner_self, norm_one, one_pow]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    simp
  unfold totalIntraInterference
  simp_rw [hcell]
  rw [Finset.sum_add_distrib]
  simp

/-- The total inter-cell interference $I_{\mathrm{inter}} = \sum_{j=0}^{J-1} \sum_{k=0}^{K-1}
\Upsilon_{j,k}$ across all users and cells during the training phase. -/
noncomputable def totalInterInterference {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  ∑ j : Fin J, ∑ k : Fin K, interCellInterference S B j k

/-- Total inter-cell interference satisfies
$I_{\mathrm{inter}} = \sum_{m=0}^{J-1} \sum_{n \ne m} \beta_{m,n}
\|\mathbf{S}_m^H \mathbf{S}_n\|_F^2$. -/
theorem totalInterInterference_eq {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) :
    totalInterInterference S B =
      ∑ m : Fin J, ∑ n ∈ Finset.univ.erase m, B m n * frobNormSq ((S m)ᴴ * S n) := by
  unfold totalInterInterference interCellInterference frobNormSq
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [norm_conjTranspose_mul_apply_sq]

/-- The $JK \times JK$ extended Gram matrix $\mathbf{G_B}$ with block entries
$[\mathbf{G_B}]_{i,j} = \sqrt{\beta_{i,j}} \mathbf{S}_i^H \mathbf{S}_j$, indexed by cell-user pairs
$(i, m), (j, n) \in \mathrm{Fin}\,J \times \mathrm{Fin}\,K$. -/
noncomputable def extendedGramMatrix {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) : Matrix (Fin J × Fin K) (Fin J × Fin K) ℂ :=
  Matrix.of fun (i, m) (j, n) ↦ (Real.sqrt (B i j) : ℂ) * ((S i)ᴴ * S j) m n

@[simp]
theorem extendedGramMatrix_apply {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (p q : Fin J × Fin K) :
    extendedGramMatrix S B p q =
      (Real.sqrt (B p.1 q.1) : ℂ) * ((S p.1)ᴴ * S q.1) p.2 q.2 :=
  rfl

/-- When the interference power factor matrix $\mathbf{B}$ is symmetric, the extended Gram matrix
$\mathbf{G_B}$ is Hermitian. -/
theorem extendedGramMatrix_isHermitian {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.IsSymm) :
    (extendedGramMatrix S B).IsHermitian := by
  ext ⟨i, m⟩ ⟨j, n⟩
  change star (extendedGramMatrix S B (j, n) (i, m)) = extendedGramMatrix S B (i, m) (j, n)
  dsimp only [extendedGramMatrix_apply]
  rw [star_mul, Complex.star_def, conj_ofReal, ← Complex.star_def, hB.apply j i,
    conjTranspose_mul_apply, conjTranspose_mul_apply, star_star, ← seqInner_conj_symm, mul_comm]

/-- The extended total squared correlation
$\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) = \|\mathbf{G_B}\|_F^2$. -/
noncomputable def etsc {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  frobNormSq (extendedGramMatrix S B)

theorem etsc_def {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ) :
    etsc S B = frobNormSq (extendedGramMatrix S B) :=
  rfl

theorem etsc_nonneg {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ) :
    0 ≤ etsc S B :=
  frobNormSq_nonneg _

theorem etsc_eq_sum_frobNormSq {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    etsc S B = ∑ i : Fin J, ∑ j : Fin J, B i j * frobNormSq ((S i)ᴴ * S j) := by
  unfold etsc frobNormSq
  simp_rw [Fintype.sum_prod_type, extendedGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hB i j)]

theorem etsc_eq_sum_seqInner {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    etsc S B =
      ∑ i : Fin J, ∑ j : Fin J,
        B i j * ∑ m : Fin K, ∑ n : Fin K, ‖seqInner (userSeq S i m) (userSeq S j n)‖ ^ 2 := by
  rw [etsc_eq_sum_frobNormSq S hB]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  unfold frobNormSq
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_conjTranspose_mul_apply_sq]

/-- Decomposition of ETSC into total intra-cell interference, total inter-cell interference, and
the constant $JK$ self-energy term:
$\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) = I_{\mathrm{intra}} + I_{\mathrm{inter}} + JK$. -/
theorem etsc_eq_intra_add_inter {J K τ : ℕ} {S : PilotSeqSet J K τ}
    {B : Matrix (Fin J) (Fin J) ℝ} (hS : IsUnitEnergyPilotSet S) (hB : IsInterferenceMatrix B) :
    etsc S B = totalIntraInterference S + totalInterInterference S B + (J : ℝ) * (K : ℝ) := by
  rw [etsc_eq_sum_frobNormSq S hB.entry_nonneg, totalIntraInterference_eq hS,
    totalInterInterference_eq]
  have hsplit : ∀ i : Fin J,
      (∑ j : Fin J, B i j * frobNormSq ((S i)ᴴ * S j)) =
        frobNormSq ((S i)ᴴ * S i) +
          ∑ j ∈ Finset.univ.erase i, B i j * frobNormSq ((S i)ᴴ * S j) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ B i j * frobNormSq ((S i)ᴴ * S j)) (Finset.mem_univ i),
      hB.diag_eq_one i, one_mul]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  ring

/-- The system-wide sum mean-squared error
$\mathrm{MSE}^{\mathrm{LS}} = \sum_{j=0}^{J-1} \sum_{k=0}^{K-1} \mathrm{MSE}_{j,k}^{\mathrm{LS}}$
of the least-squares channel estimator across all $JK$ users. -/
noncomputable def sumLsMSE {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (σSq : ℝ) : ℝ :=
  ∑ j : Fin J, ∑ k : Fin K, lsMSE S B σSq j k

/-- The system-wide sum LS MSE satisfies
$\mathrm{MSE}^{\mathrm{LS}} = \|\mathbf{G_B}\|_F^2 - JK + JK\sigma^2$. -/
theorem sumLsMSE_eq_etsc {J K τ : ℕ} {S : PilotSeqSet J K τ} {B : Matrix (Fin J) (Fin J) ℝ}
    (σSq : ℝ) (hS : IsUnitEnergyPilotSet S) (hB : IsInterferenceMatrix B) :
    sumLsMSE S B σSq = etsc S B - (J : ℝ) * (K : ℝ) + (J : ℝ) * (K : ℝ) * σSq := by
  unfold sumLsMSE lsMSE
  simp_rw [Finset.sum_add_distrib]
  have hconst : (∑ _j : Fin J, ∑ _k : Fin K, σSq) = (J : ℝ) * (K : ℝ) * σSq := by
    simp [mul_assoc]
  rw [hconst, ← totalIntraInterference, ← totalInterInterference,
    etsc_eq_intra_add_inter hS hB]
  ring

/-- The linear-scale Peak-to-Average Power Ratio
$\frac{\max_t |s[t]|^2}{\frac{1}{\tau} \sum_{t=0}^{\tau-1} |s[t]|^2}$ of a sequence
$\mathbf{s} \in \mathbb{C}^\tau$. -/
noncomputable def paprRatio {τ : ℕ} (s : Fin τ → ℂ) : ℝ :=
  (⨆ t : Fin τ, ‖s t‖ ^ 2) / ((1 / (τ : ℝ)) * seqNormSq s)

/-- The Peak-to-Average Power Ratio in decibels
$\mathrm{PAPR}(\mathbf{s}) = 10 \log_{10} \frac{\max_t |s[t]|^2}{\frac{1}{\tau} \|\mathbf{s}\|^2}$
of a sequence $\mathbf{s} \in \mathbb{C}^\tau$. -/
noncomputable def paprDb {τ : ℕ} (s : Fin τ → ℂ) : ℝ :=
  10 * Real.logb 10 (paprRatio s)

/-- Predicate asserting that a complex sequence $\mathbf{s}$ of length $\tau$ is unimodular:
$|s[t]|^2 = \frac{1}{\tau}$ for all $t \in \mathrm{Fin}\,\tau$. -/
def IsUnimodularSeq {τ : ℕ} (s : Fin τ → ℂ) : Prop :=
  ∀ t : Fin τ, ‖s t‖ ^ 2 = 1 / (τ : ℝ)

/-- Predicate asserting that every user's pilot sequence $\mathbf{s}_{j,k}$ in a multi-cell pilot
sequence collection $\mathcal{S}$ is unimodular. -/
def IsUnimodularPilotSet {J K τ : ℕ} (S : PilotSeqSet J K τ) : Prop :=
  ∀ j : Fin J, ∀ k : Fin K, IsUnimodularSeq (userSeq S j k)

/-- Every unimodular sequence of positive length $\tau > 0$ has unit energy
$\|\mathbf{s}\|^2 = 1$. -/
theorem IsUnimodularSeq.isUnitEnergySeq {τ : ℕ} {s : Fin τ → ℂ} (hτ : 0 < τ)
    (hs : IsUnimodularSeq s) : IsUnitEnergySeq s := by
  unfold IsUnitEnergySeq seqNormSq
  have hs' : ∀ t : Fin τ, ‖s t‖ ^ 2 = 1 / (τ : ℝ) := hs
  simp_rw [hs']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hτ.ne')]

/-- Every unimodular multi-cell pilot sequence set of positive sequence length $\tau > 0$ is a
unit-energy pilot sequence set. -/
theorem IsUnimodularPilotSet.isUnitEnergyPilotSet {J K τ : ℕ} {S : PilotSeqSet J K τ}
    (hτ : 0 < τ) (hS : IsUnimodularPilotSet S) : IsUnitEnergyPilotSet S :=
  fun j k ↦ (hS j k).isUnitEnergySeq hτ

/-- The linear-scale PAPR of any nonzero sequence of positive length $\tau > 0$ is at least $1$. -/
theorem paprRatio_ge_one {τ : ℕ} {s : Fin τ → ℂ} (hτ : 0 < τ) (hs : seqNormSq s ≠ 0) :
    1 ≤ paprRatio s := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hnorm_pos : 0 < seqNormSq s :=
    lt_of_le_of_ne (seqNormSq_nonneg s) hs.symm
  have hden_pos : 0 < (1 / (τ : ℝ)) * seqNormSq s :=
    mul_pos (one_div_pos.mpr hτ_pos) hnorm_pos
  unfold paprRatio
  rw [one_le_div₀ hden_pos]
  have hbdd : BddAbove (Set.range fun t : Fin τ ↦ ‖s t‖ ^ 2) :=
    (Set.finite_range _).bddAbove
  have hsum : seqNormSq s ≤ (τ : ℝ) * (⨆ t : Fin τ, ‖s t‖ ^ 2) := by
    unfold seqNormSq
    calc
      (∑ t : Fin τ, ‖s t‖ ^ 2)
          ≤ ∑ _t : Fin τ, (⨆ i : Fin τ, ‖s i‖ ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ le_ciSup hbdd t
      _ = (τ : ℝ) * (⨆ i : Fin τ, ‖s i‖ ^ 2) := by simp
  calc
    (1 / (τ : ℝ)) * seqNormSq s
        ≤ (1 / (τ : ℝ)) * ((τ : ℝ) * (⨆ t : Fin τ, ‖s t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hτ_pos.le)
    _ = ⨆ t : Fin τ, ‖s t‖ ^ 2 := by
          rw [← mul_assoc, one_div_mul_cancel hτ_pos.ne', one_mul]

/-- The PAPR in decibels of any nonzero sequence of positive length $\tau > 0$ is nonnegative
($\mathrm{PAPR}(\mathbf{s}) \ge 0\text{ dB}$). -/
theorem paprDb_nonneg {τ : ℕ} {s : Fin τ → ℂ} (hτ : 0 < τ) (hs : seqNormSq s ≠ 0) :
    0 ≤ paprDb s := by
  unfold paprDb
  exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (paprRatio_ge_one hτ hs))

/-- Every unimodular sequence of positive length $\tau > 0$ has linear-scale PAPR equal to $1$. -/
theorem IsUnimodularSeq.paprRatio_eq_one {τ : ℕ} {s : Fin τ → ℂ} (hτ : 0 < τ)
    (hs : IsUnimodularSeq s) : paprRatio s = 1 := by
  have : Nonempty (Fin τ) := Fin.pos_iff_nonempty.mp hτ
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  unfold paprRatio
  have hunit : seqNormSq s = 1 := hs.isUnitEnergySeq hτ
  have hs' : ∀ t : Fin τ, ‖s t‖ ^ 2 = 1 / (τ : ℝ) := hs
  simp_rw [hs']
  rw [ciSup_const, hunit, mul_one, div_self (one_div_ne_zero hτ_ne)]

/-- Every unimodular sequence of positive length $\tau > 0$ achieves the minimum PAPR of
$0\text{ dB}$. -/
theorem IsUnimodularSeq.paprDb_eq_zero {τ : ℕ} {s : Fin τ → ℂ} (hτ : 0 < τ)
    (hs : IsUnimodularSeq s) : paprDb s = 0 := by
  unfold paprDb
  rw [hs.paprRatio_eq_one hτ]
  simp [Real.logb]

/-! ### Section II-C: Welch Bound, WBE Sequence Sets, and Extended Welch Bound -/

/-- The $J \times J$ all-ones interference matrix $\mathbf{1}_{J \times J}$ with
$\beta_{m,n} = 1$ for all $m, n \in \mathrm{Fin}\,J$. -/
def allOnesMatrix (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun _ _ ↦ 1

@[simp]
theorem allOnesMatrix_apply (J : ℕ) (i j : Fin J) :
    allOnesMatrix J i j = 1 :=
  rfl

theorem allOnesMatrix_isInterferenceMatrix (J : ℕ) :
    IsInterferenceMatrix (allOnesMatrix J) := by
  refine ⟨?_, fun _ _ ↦ ⟨by simp, by simp⟩, fun _ ↦ rfl⟩
  ext _ _
  rfl

/-- The traditional system Gram matrix $\mathbf{G} = \mathcal{S}^H \mathcal{S}$ with block entries
$[\mathbf{G}]_{i,j} = \mathbf{S}_i^H \mathbf{S}_j$, indexed by cell-user pairs
$(i, m), (j, n) \in \mathrm{Fin}\,J \times \mathrm{Fin}\,K$. -/
def systemGramMatrix {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    Matrix (Fin J × Fin K) (Fin J × Fin K) ℂ :=
  Matrix.of fun (i, m) (j, n) ↦ ((S i)ᴴ * S j) m n

@[simp]
theorem systemGramMatrix_apply {J K τ : ℕ} (S : PilotSeqSet J K τ) (p q : Fin J × Fin K) :
    systemGramMatrix S p q = ((S p.1)ᴴ * S q.1) p.2 q.2 :=
  rfl

theorem extendedGramMatrix_allOnesMatrix {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    extendedGramMatrix S (allOnesMatrix J) = systemGramMatrix S := by
  ext ⟨i, m⟩ ⟨j, n⟩
  simp

/-- The traditional total squared correlation
$\mathrm{TSC}(\mathcal{S}) = \|\mathbf{G}\|_F^2 = \|\mathcal{S}^H \mathcal{S}\|_F^2$. -/
noncomputable def tsc {J K τ : ℕ} (S : PilotSeqSet J K τ) : ℝ :=
  frobNormSq (systemGramMatrix S)

theorem tsc_def {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    tsc S = frobNormSq (systemGramMatrix S) :=
  rfl

/-- When $\mathbf{B} = \mathbf{1}_{J \times J}$ is the all-ones matrix, ETSC reduces to the
traditional total squared correlation $\mathrm{TSC}(\mathcal{S})$. -/
theorem etsc_allOnesMatrix_eq_tsc {J K τ : ℕ} (S : PilotSeqSet J K τ) :
    etsc S (allOnesMatrix J) = tsc S := by
  rw [etsc_def, extendedGramMatrix_allOnesMatrix, tsc_def]

private theorem mul_conjTranspose_diag_eq_sum_norm_sq {τ K : ℕ} (S : Matrix (Fin τ) (Fin K) ℂ)
    (μ : Fin τ) :
    (S * Sᴴ) μ μ = ∑ k : Fin K, (‖S μ k‖ ^ 2 : ℂ) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']

private theorem mul_conjTranspose_diag_re {τ K : ℕ} (S : Matrix (Fin τ) (Fin K) ℂ) (μ : Fin τ) :
    ((S * Sᴴ) μ μ).re = ∑ k : Fin K, ‖S μ k‖ ^ 2 := by
  rw [mul_conjTranspose_diag_eq_sum_norm_sq]
  have h : (∑ k : Fin K, (‖S μ k‖ ^ 2 : ℂ)) = ((∑ k : Fin K, ‖S μ k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, ofReal_re]

private theorem mul_conjTranspose_diag_im {τ K : ℕ} (S : Matrix (Fin τ) (Fin K) ℂ) (μ : Fin τ) :
    ((S * Sᴴ) μ μ).im = 0 := by
  rw [mul_conjTranspose_diag_eq_sum_norm_sq]
  have h : (∑ k : Fin K, (‖S μ k‖ ^ 2 : ℂ)) = ((∑ k : Fin K, ‖S μ k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, ofReal_im]

private theorem norm_mul_conjTranspose_diag_sq {τ K : ℕ} (S : Matrix (Fin τ) (Fin K) ℂ)
    (μ : Fin τ) :
    ‖(S * Sᴴ) μ μ‖ ^ 2 = ((S * Sᴴ) μ μ).re ^ 2 := by
  have h : (S * Sᴴ) μ μ = (((S * Sᴴ) μ μ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [mul_conjTranspose_diag_im]
  conv_lhs => rw [h]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem sum_mul_conjTranspose_diag_re {τ K : ℕ} (S : Matrix (Fin τ) (Fin K) ℂ)
    (hS : ∀ k : Fin K, IsUnitEnergySeq (fun t ↦ S t k)) :
    (∑ μ : Fin τ, ((S * Sᴴ) μ μ).re) = (K : ℝ) := by
  simp_rw [mul_conjTranspose_diag_re]
  rw [Finset.sum_comm]
  have hcol : ∀ k : Fin K, (∑ μ : Fin τ, ‖S μ k‖ ^ 2) = 1 := fun k ↦ hS k
  simp_rw [hcol]
  simp

/-- Exact sum-of-squares decomposition of the Welch bound deficit
$\|\mathbf{S}^H \mathbf{S}\|_F^2 - \frac{K^2}{\tau}$ for any matrix $\mathbf{S} \in
\mathbb{C}^{\tau \times K}$ with unit-energy columns:
$$\|\mathbf{S}^H \mathbf{S}\|_F^2 - \frac{K^2}{\tau} =
\sum_{\mu=0}^{\tau-1} \left(\mathrm{Re}[\mathbf{S}\mathbf{S}^H]_{\mu,\mu} - \frac{K}{\tau}\right)^2
+ \sum_{\mu=0}^{\tau-1} \sum_{\nu \ne \mu} |[\mathbf{S}\mathbf{S}^H]_{\mu,\nu}|^2.$$ -/
theorem frobNormSq_conjTranspose_mul_sub_welch {τ K : ℕ} (hτ : 0 < τ)
    (S : Matrix (Fin τ) (Fin K) ℂ) (hS : ∀ k : Fin K, IsUnitEnergySeq (fun t ↦ S t k)) :
    frobNormSq (Sᴴ * S) - (K : ℝ) ^ 2 / (τ : ℝ) =
      (∑ μ : Fin τ, (((S * Sᴴ) μ μ).re - (K : ℝ) / (τ : ℝ)) ^ 2) +
        (∑ μ : Fin τ, ∑ ν ∈ Finset.univ.erase μ, ‖(S * Sᴴ) μ ν‖ ^ 2) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  rw [frobNormSq_conjTranspose_mul_eq_mul_conjTranspose, frobNormSq_def]
  have hsplit : ∀ μ : Fin τ,
      (∑ ν : Fin τ, ‖(S * Sᴴ) μ ν‖ ^ 2) =
        ((S * Sᴴ) μ μ).re ^ 2 + ∑ ν ∈ Finset.univ.erase μ, ‖(S * Sᴴ) μ ν‖ ^ 2 := by
    intro μ
    rw [← Finset.add_sum_erase Finset.univ (fun ν ↦ ‖(S * Sᴴ) μ ν‖ ^ 2) (Finset.mem_univ μ),
      norm_mul_conjTranspose_diag_sq]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hdiag :
      (∑ μ : Fin τ, (((S * Sᴴ) μ μ).re - (K : ℝ) / (τ : ℝ)) ^ 2) =
        (∑ μ : Fin τ, ((S * Sᴴ) μ μ).re ^ 2) - (K : ℝ) ^ 2 / (τ : ℝ) := by
    have hexpand : ∀ μ : Fin τ,
        (((S * Sᴴ) μ μ).re - (K : ℝ) / (τ : ℝ)) ^ 2 =
          ((S * Sᴴ) μ μ).re ^ 2 - 2 * ((K : ℝ) / (τ : ℝ)) * ((S * Sᴴ) μ μ).re +
            ((K : ℝ) / (τ : ℝ)) ^ 2 := by
      intro μ
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_conjTranspose_diag_re S hS]
    have hconst :
        (∑ _μ : Fin τ, ((K : ℝ) / (τ : ℝ)) ^ 2) = (τ : ℝ) * ((K : ℝ) / (τ : ℝ)) ^ 2 := by
      simp
    rw [hconst]
    field_simp [hτ_ne]
    ring
  rw [hdiag]
  ring

/-- The Welch bound for a single sequence matrix $\mathbf{S} \in \mathbb{C}^{\tau \times K}$ with
unit-energy columns: $\|\mathbf{S}^H \mathbf{S}\|_F^2 \ge \frac{K^2}{\tau}$. -/
theorem welch_bound_single_cell {τ K : ℕ} (hτ : 0 < τ) (S : Matrix (Fin τ) (Fin K) ℂ)
    (hS : ∀ k : Fin K, IsUnitEnergySeq (fun t ↦ S t k)) :
    ((K : ℝ) ^ 2) / (τ : ℝ) ≤ frobNormSq (Sᴴ * S) := by
  rw [← sub_nonneg, frobNormSq_conjTranspose_mul_sub_welch hτ S hS]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The traditional Welch bound $\mathrm{TSC}(\mathcal{S}) \ge \frac{(JK)^2}{\tau}$ for a
multi-cell unit-energy pilot sequence set $\mathcal{S}$ with $N = JK$ total users. -/
theorem welch_bound {J K τ : ℕ} (hτ : 0 < τ) (S : PilotSeqSet J K τ)
    (hS : IsUnitEnergyPilotSet S) :
    (((J * K : ℕ) : ℝ) ^ 2) / (τ : ℝ) ≤ tsc S := by
  let flatS : Matrix (Fin τ) (Fin (J * K)) ℂ :=
    Matrix.of fun t idx ↦
      let p := finProdFinEquiv.symm idx
      S p.1 t p.2
  have hflat_unit : ∀ idx : Fin (J * K), IsUnitEnergySeq (fun t ↦ flatS t idx) := by
    intro idx
    exact hS (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hflat_tsc : frobNormSq (flatSᴴ * flatS) = tsc S := by
    rw [tsc_def, frobNormSq_def, frobNormSq_def]
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 2
    rw [Matrix.mul_apply, systemGramMatrix_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [flatS, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← hflat_tsc]
  exact welch_bound_single_cell hτ flatS hflat_unit

/-- A matrix $\mathbf{S} \in \mathbb{C}^{\tau \times K}$ forms a Welch-bound-equality (WBE)
sequence set if all of its columns have unit energy and its total squared correlation
$\|\mathbf{S}^H \mathbf{S}\|_F^2$ achieves the Welch bound $\frac{K^2}{\tau}$. -/
def IsWBESeqSet {τ K : ℕ} (S : Matrix (Fin τ) (Fin K) ℂ) : Prop :=
  (∀ k : Fin K, IsUnitEnergySeq (fun t ↦ S t k)) ∧
    frobNormSq (Sᴴ * S) = (K : ℝ) ^ 2 / (τ : ℝ)

/-- Necessary and sufficient row-orthogonality characterization of Welch-bound-equality (WBE)
sequence sets: for $\tau > 0$ and $\mathbf{S} \in \mathbb{C}^{\tau \times K}$ with unit-energy
columns, $\mathbf{S}$ is a WBE sequence set if and only if
$\mathbf{S}\mathbf{S}^H = \frac{K}{\tau}\mathbf{I}_\tau$. -/
theorem isWBESeqSet_iff_mul_conjTranspose {τ K : ℕ} (hτ : 0 < τ) (S : Matrix (Fin τ) (Fin K) ℂ)
    (hS : ∀ k : Fin K, IsUnitEnergySeq (fun t ↦ S t k)) :
    IsWBESeqSet S ↔ S * Sᴴ = ((K : ℝ) / (τ : ℝ) : ℂ) • (1 : Matrix (Fin τ) (Fin τ) ℂ) := by
  unfold IsWBESeqSet
  rw [and_iff_right hS, ← sub_eq_zero, frobNormSq_conjTranspose_mul_sub_welch hτ S hS]
  have h1_nonneg : 0 ≤ ∑ μ : Fin τ, (((S * Sᴴ) μ μ).re - (K : ℝ) / (τ : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nonneg : 0 ≤ ∑ μ : Fin τ, ∑ ν ∈ Finset.univ.erase μ, ‖(S * Sᴴ) μ ν‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg h1_nonneg h2_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · rintro ⟨hdiag, hoff⟩
    ext μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have hre : ((S * Sᴴ) μ μ).re = (K : ℝ) / (τ : ℝ) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (hdiag μ (Finset.mem_univ μ)))
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      apply Complex.ext
      · simp [hre]
      · simp [mul_conjTranspose_diag_im]
    · have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (hoff μ (Finset.mem_univ μ))
      have hν : ν ∈ Finset.univ.erase μ :=
        Finset.mem_erase.mpr ⟨Ne.symm hμν, Finset.mem_univ ν⟩
      have h0 : (S * Sᴴ) μ ν = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hrow ν hν))
      rw [h0, Matrix.smul_apply, Matrix.one_apply_ne hμν, smul_zero]
  · intro hmat
    refine ⟨fun μ _ ↦ ?_, fun μ _ ↦ ?_⟩
    · have hμμ : (S * Sᴴ) μ μ =
          (((K : ℝ) / (τ : ℝ) : ℂ) • (1 : Matrix (Fin τ) (Fin τ) ℂ)) μ μ := by
        rw [hmat]
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hμμ
      have hre : ((S * Sᴴ) μ μ).re = (K : ℝ) / (τ : ℝ) := by
        rw [hμμ]
        have hcast : ((K : ℝ) / (τ : ℝ) : ℂ) = (((K : ℝ) / (τ : ℝ) : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, ofReal_re]
      rw [hre, sub_self, sq_eq_zero_iff]
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      intro ν hν
      have hμν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
      have hentry : (S * Sᴴ) μ ν =
          (((K : ℝ) / (τ : ℝ) : ℂ) • (1 : Matrix (Fin τ) (Fin τ) ℂ)) μ ν := by
        rw [hmat]
      rw [Matrix.smul_apply, Matrix.one_apply_ne hμν, smul_zero] at hentry
      rw [hentry, norm_zero, sq_eq_zero_iff]

/-- Every column of the normalized $\tau \times \tau$ Fourier matrix $\mathbf{F}_\tau$ ($\tau > 0$)
is a unimodular sequence. -/
theorem fourierMatrix_col_isUnimodularSeq {τ : ℕ} (hτ : 0 < τ) (k : Fin τ) :
    IsUnimodularSeq (fun t ↦ fourierMatrix τ t k) :=
  fun t ↦ norm_fourierMatrix_apply_sq hτ t k

/-- Every column of the normalized $\tau \times \tau$ Fourier matrix $\mathbf{F}_\tau$ ($\tau > 0$)
has unit energy. -/
theorem fourierMatrix_col_isUnitEnergySeq {τ : ℕ} (hτ : 0 < τ) (k : Fin τ) :
    IsUnitEnergySeq (fun t ↦ fourierMatrix τ t k) :=
  (fourierMatrix_col_isUnimodularSeq hτ k).isUnitEnergySeq hτ

/-- The normalized $\tau \times \tau$ Fourier matrix $\mathbf{F}_\tau$ ($\tau > 0$) forms a
Welch-bound-equality (WBE) sequence set. -/
theorem fourierMatrix_isWBESeqSet {τ : ℕ} (hτ : 0 < τ) :
    IsWBESeqSet (fourierMatrix τ) := by
  rw [isWBESeqSet_iff_mul_conjTranspose hτ (fourierMatrix τ) (fourierMatrix_col_isUnitEnergySeq hτ),
    fourierMatrix_mul_conjTranspose hτ, div_self (Nat.cast_ne_zero.mpr hτ.ne'), one_smul]

/-- The two-cell extended Welch bound expression
$\frac{2K^2(1+\beta)}{K + \beta(\tau - K)}$ for $J = 2$ cells with inter-cell interference factor
$\beta$. -/
noncomputable def twoCellExtendedWelchBound (K τ : ℕ) (β : ℝ) : ℝ :=
  2 * (K : ℝ) ^ 2 * (1 + β) / ((K : ℝ) + β * ((τ : ℝ) - (K : ℝ)))

/-- At $\beta = 1$, the two-cell extended Welch bound reduces to the traditional two-cell Welch
bound $\frac{(2K)^2}{\tau}$. -/
theorem twoCellExtendedWelchBound_at_one {K τ : ℕ} (hτ : (τ : ℝ) ≠ 0) :
    twoCellExtendedWelchBound K τ 1 = ((2 * K : ℝ) ^ 2) / (τ : ℝ) := by
  unfold twoCellExtendedWelchBound
  have hden : (K : ℝ) + 1 * ((τ : ℝ) - (K : ℝ)) = (τ : ℝ) := by ring
  rw [hden]
  field_simp [hτ]
  ring

/-- At $\beta = 0$ (no inter-cell interference) with $K > 0$, the two-cell extended Welch bound
equals $2K$. -/
theorem twoCellExtendedWelchBound_at_zero {K τ : ℕ} (hK : (K : ℝ) ≠ 0) :
    twoCellExtendedWelchBound K τ 0 = 2 * (K : ℝ) := by
  unfold twoCellExtendedWelchBound
  have hnum : 2 * (K : ℝ) ^ 2 * (1 + 0) = 2 * (K : ℝ) * (K : ℝ) := by ring
  have hden : (K : ℝ) + 0 * ((τ : ℝ) - (K : ℝ)) = (K : ℝ) := by ring
  rw [hnum, hden, mul_div_cancel_right₀ _ hK]

end Papers.arxiv_2510_16792
