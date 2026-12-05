module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Direct sampling method to
   retrieve small objects from two-dimensional limited-aperture scattered field data",
   arXiv:2504.18036 (v1), https://arxiv.org/abs/2504.18036, DOI:
   https://doi.org/10.3390/math13182923. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Problem Setup, 2D Helmholtz Green's Function, and Single-Source DSM Operators

This module formalizes the physical and geometric setup of Section 2 and the single-source
limited-aperture direct sampling method (DSM) indicator definitions of Section 3.1 of
Won-Kwang Park, *Direct sampling method to retrieve small objects from two-dimensional
limited-aperture scattered field data* (`arXiv:2504.18036v1`).

## Main declarations

* **Physical parameters & small inclusions**:
  - `wavenumber`, `wavenumber_pos`: background wavenumber $k = \omega\sqrt{\varepsilon_b \mu_b}$.
  - `contrast`, `objectContrast`, `objectContrast_pos`: dielectric contrast
    $\mathcal{O}(\mathbf{r}') = (\varepsilon(\mathbf{r}') - \varepsilon_b)/(\varepsilon_b \mu_b)$.
  - `scaledDomain`, `volume_real_scaledDomain`: scaled inclusion
    $D_s = \mathbf{r}_s + \alpha_s \mathbf{B}_s$ and area scaling
    $\mathrm{area}(D_s) = \alpha_s^2\,\mathrm{area}(\mathbf{B}_s)$.
* **Bistatic antenna geometry**:
  - `unitVec2D`, `norm_unitVec2D`, `inner_unitVec2D`: unit direction vectors in
    `EuclideanSpace ℝ (Fin 2)`.
  - `txAngle`, `rxAngle`, `txPos`, `rxPos`: uniform circular transmitter and receiver arrays
    $\mathbf{p}_m = P \boldsymbol{\vartheta}_m$ and $\mathbf{q}_n = Q \boldsymbol{\theta}_n$.
* **2D outgoing Helmholtz Green's function & scattered field**:
  - `helmholtzGreen2D`, `helmholtzGreen2D_self`, `helmholtzGreen2D_symm`,
    `exists_norm_helmholtzGreen2D_farField_sub_le`: fundamental solution
    $G(\mathbf{r}, \mathbf{r}') = -\frac{i}{4} H_0^{(1)}(k\|\mathbf{r} - \mathbf{r}'\|)$ and
    its far-field asymptotic expansion (`\eqref{Asymptotic_Hankel}`).
  - `slpScatteredField`, `bornScatteredField`, `mvtScatteredField`,
    `norm_bornScatteredField_sub_mvtScatteredField_le`: single-layer potential
    (`\eqref{ScatteredField-SLP}`), Born integral (`\eqref{ScatteredField}`), and multi-object
    MVT approximation (`\eqref{ScatteredField-MVT}`).
* **Discrete $\ell^2$ correlation & single-source limited-aperture DSM**:
  - `l2Inner`, `l2Norm`, `norm_l2Inner_le`, `classicalIndicator`, `classicalIndicator_le_one`,
    `classicalIndicator_smul_eq_one` (`\eqref{Orthogonality_Property}`,
    `\eqref{Classical_Indicator}`).
  - `activeRxSet`, `missingRxSet`, `card_activeRxSet_eq_of_dvd`, `card_missingRxSet_eq_of_dvd`,
    `convertedMeasurement`, `dataMatrixK`, `dsmIndicatorSingle`
    (`\eqref{IndicatorFunction_Single}`).

## Source correspondence

* `DSM.tex` (`arXiv:2504.18036v1`):
  - Section 2 (`\label{sec:2}`, lines 72–192): `wavenumber`, `contrast`, `objectContrast`,
    `scaledDomain`, `unitVec2D`, `txAngle`, `rxAngle`, `txPos`, `rxPos`, `helmholtzGreen2D`,
    `slpScatteredField`, `bornScatteredField`.
  - Section 3.1 (`\label{sec:3}`, lines 194–262): `mvtScatteredField`, `rxTestVec`,
    `targetGreenVec`, `l2Inner`, `l2Norm`, `classicalIndicator`, `activeRxSet`, `missingRxSet`,
    `convertedMeasurement`, `dataMatrixK`, `dsmIndicatorSingle`.
  - Section 3.2 (`\label{Theorem_Single}`, `\eqref{Asymptotic_Hankel}`, line 289):
    `exists_norm_helmholtzGreen2D_farField_sub_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for phase-factor notes on
`Theorem_Single` and `Theorem_Multiple`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2504_18036

/-! ### Physical parameters, dielectric contrast, and small inclusions -/

/-- Lossless background wavenumber $k = \omega \sqrt{\varepsilon_b \mu_b}$. -/
def wavenumber (ω epsB muB : ℝ) : ℝ :=
  ω * Real.sqrt (epsB * muB)

/-- Unfolding formula for `wavenumber`. -/
theorem wavenumber_def (ω epsB muB : ℝ) :
    wavenumber ω epsB muB = ω * Real.sqrt (epsB * muB) := rfl

/-- Positivity of the background wavenumber when $\omega, \varepsilon_b, \mu_b > 0$. -/
theorem wavenumber_pos {ω epsB muB : ℝ} (hω : 0 < ω) (heps : 0 < epsB) (hmu : 0 < muB) :
    0 < wavenumber ω epsB muB :=
  mul_pos hω (Real.sqrt_pos.mpr (mul_pos heps hmu))

/-- Spatially varying dielectric contrast $\mathcal{O}(\mathbf{r}') =
(\varepsilon(\mathbf{r}') - \varepsilon_b) / (\varepsilon_b \mu_b)$. -/
def contrast (eps : EuclideanSpace ℝ (Fin 2) → ℝ) (epsB muB : ℝ)
    (r' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (eps r' - epsB) / (epsB * muB)

/-- Unfolding formula for `contrast`. -/
theorem contrast_def (eps : EuclideanSpace ℝ (Fin 2) → ℝ) (epsB muB : ℝ)
    (r' : EuclideanSpace ℝ (Fin 2)) :
    contrast eps epsB muB r' = (eps r' - epsB) / (epsB * muB) := rfl

/-- Constant dielectric contrast $(\varepsilon_s - \varepsilon_b) / (\varepsilon_b \mu_b)$ of an
inclusion $D_s$. -/
def objectContrast (epsS epsB muB : ℝ) : ℝ :=
  (epsS - epsB) / (epsB * muB)

/-- Definitional unfolding lemma for `objectContrast`. -/
theorem objectContrast_def (epsS epsB muB : ℝ) :
    objectContrast epsS epsB muB = (epsS - epsB) / (epsB * muB) := rfl

/-- Positivity of `objectContrast` when $\varepsilon_s > \varepsilon_b > 0$ and $\mu_b > 0$. -/
theorem objectContrast_pos {epsS epsB muB : ℝ} (heps : epsB < epsS) (hepsB : 0 < epsB)
    (hmuB : 0 < muB) : 0 < objectContrast epsS epsB muB :=
  div_pos (sub_pos.mpr heps) (mul_pos hepsB hmuB)

/-- Scaled inclusion domain $D_s = \mathbf{r}_s + \alpha_s \mathbf{B}_s$ in $\mathbb{R}^2$. -/
def scaledDomain (center : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (shape : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun y ↦ center + α • y) '' shape

/-- Two-dimensional Lebesgue area scaling $\mathrm{area}(\mathbf{r}_s + \alpha_s \mathbf{B}_s) =
\alpha_s^2\,\mathrm{area}(\mathbf{B}_s)$. -/
theorem volume_real_scaledDomain (center : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (shape : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (scaledDomain center α shape) = α ^ 2 * volume.real shape := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (fun y : EuclideanSpace ℝ (Fin 2) ↦ α • y) '' shape
  have hpre : scaledDomain center α shape = (fun x ↦ (-center) + x) ⁻¹' S := by
    ext x
    simp only [scaledDomain, S, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by abel⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, by rw [hyx]; abel⟩
  have hsmul : S = α • shape := by
    ext x
    simp [S, Set.mem_smul_set]
  rw [Measure.real_def, hpre, measure_preimage_add volume (-center) S, hsmul,
    Measure.addHaar_smul volume α shape]
  simp only [finrank_euclideanSpace, Fintype.card_fin, abs_pow, sq_abs, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (sq_nonneg α), Measure.real_def]

/-! ### 2D unit vectors and bistatic circular antenna arrays -/

/-- Unit direction vector $(\cos\theta, \sin\theta) \in \mathbb{R}^2$ at polar angle $\theta$. -/
def unitVec2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

/-- First coordinate of `unitVec2D θ` is `cos θ`. -/
@[simp]
theorem unitVec2D_apply_zero (θ : ℝ) : unitVec2D θ 0 = Real.cos θ := rfl

/-- Second coordinate of `unitVec2D θ` is `sin θ`. -/
@[simp]
theorem unitVec2D_apply_one (θ : ℝ) : unitVec2D θ 1 = Real.sin θ := rfl

/-- Continuity of `unitVec2D : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_unitVec2D : Continuous unitVec2D := by
  have hcos : Continuous (fun θ : ℝ ↦ Real.cos θ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    Real.continuous_cos.smul continuous_const
  have hsin : Continuous (fun θ : ℝ ↦ Real.sin θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    Real.continuous_sin.smul continuous_const
  have heq : unitVec2D = fun θ : ℝ ↦
      Real.cos θ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext θ i
    fin_cases i <;> simp [unitVec2D, EuclideanSpace.single]
  rw [heq]
  exact hcos.add hsin

/-- Euclidean norm of `unitVec2D θ` is `1`. -/
@[simp]
theorem norm_unitVec2D (θ : ℝ) : ‖unitVec2D θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, unitVec2D_apply_zero, unitVec2D_apply_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Every `unitVec2D θ` is nonzero. -/
theorem unitVec2D_ne_zero (θ : ℝ) : unitVec2D θ ≠ 0 := by
  intro h
  have hn := norm_unitVec2D θ
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- Inner product of two unit vectors in $\mathbb{R}^2$ is $\cos(\theta - \phi)$. -/
theorem inner_unitVec2D (θ φ : ℝ) : ⟪unitVec2D θ, unitVec2D φ⟫_ℝ = Real.cos (θ - φ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, unitVec2D_apply_zero, unitVec2D_apply_one, star_trivial,
    dotProduct]
  rw [Real.cos_sub]
  ring

/-- Polar angle $\vartheta_m = 2\pi m / M$ of the $m$-th transmitter
($0$-indexed $m \in \mathrm{Fin}\,M$). -/
def txAngle (M : ℕ) (m : Fin M) : ℝ :=
  2 * Real.pi * (m : ℝ) / (M : ℝ)

/-- Unfolding formula for `txAngle`. -/
theorem txAngle_def (M : ℕ) (m : Fin M) :
    txAngle M m = 2 * Real.pi * (m : ℝ) / (M : ℝ) := rfl

/-- Polar angle $\theta_n = 2\pi n / N$ of the $n$-th receiver
($0$-indexed $n \in \mathrm{Fin}\,N$). -/
def rxAngle (N : ℕ) (n : Fin N) : ℝ :=
  2 * Real.pi * (n : ℝ) / (N : ℝ)

/-- Unfolding formula for `rxAngle`. -/
theorem rxAngle_def (N : ℕ) (n : Fin N) :
    rxAngle N n = 2 * Real.pi * (n : ℝ) / (N : ℝ) := rfl

/-- Position $\mathbf{p}_m = P \boldsymbol{\vartheta}_m$ of the $m$-th transmitter on the circle of
radius $P$. -/
def txPos (P : ℝ) (M : ℕ) (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  P • unitVec2D (txAngle M m)

/-- Position $\mathbf{q}_n = Q \boldsymbol{\theta}_n$ of the $n$-th receiver on the circle of
radius $Q$. -/
def rxPos (Q : ℝ) (N : ℕ) (n : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  Q • unitVec2D (rxAngle N n)

/-- Norm of `txPos P M m` for $0 \le P$. -/
theorem norm_txPos {P : ℝ} (hP : 0 ≤ P) (M : ℕ) (m : Fin M) : ‖txPos P M m‖ = P := by
  rw [txPos, norm_smul, Real.norm_of_nonneg hP, norm_unitVec2D, mul_one]

/-- Norm of `rxPos Q N n` for $0 \le Q$. -/
theorem norm_rxPos {Q : ℝ} (hQ : 0 ≤ Q) (N : ℕ) (n : Fin N) : ‖rxPos Q N n‖ = Q := by
  rw [rxPos, norm_smul, Real.norm_of_nonneg hQ, norm_unitVec2D, mul_one]

/-! ### 2D outgoing Helmholtz Green's function and far-field expansion -/

/-- Outgoing 2D Helmholtz fundamental solution
$G(\mathbf{r}, \mathbf{r}') = -\frac{i}{4} H_0^{(1)}(k \|\mathbf{r} - \mathbf{r}'\|)$
(totalized to `0` at $\mathbf{r} = \mathbf{r}'$). -/
def helmholtzGreen2D (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(I / 4) * hankelH1 0 (k * ‖r - r'‖)

/-- Unfolding formula for `helmholtzGreen2D`. -/
theorem helmholtzGreen2D_def (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D k r r' = -(I / 4) * hankelH1 0 (k * ‖r - r'‖) := rfl

/-- Diagonal totalized value $G(\mathbf{r}, \mathbf{r}) = 0$. -/
@[simp]
theorem helmholtzGreen2D_self (k : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D k r r = 0 := by
  simp [helmholtzGreen2D_def]

/-- Reciprocity symmetry $G(\mathbf{r}, \mathbf{r}') = G(\mathbf{r}', \mathbf{r})$. -/
theorem helmholtzGreen2D_symm (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D k r r' = helmholtzGreen2D k r' r := by
  simp [helmholtzGreen2D_def, norm_sub_rev]

/-- Off-diagonal connection to `Complex.hankelH1Int 0`. -/
theorem helmholtzGreen2D_eq_hankelH1Int {k : ℝ} (hk : 0 < k)
    {r r' : EuclideanSpace ℝ (Fin 2)} (hrr : r ≠ r') :
    helmholtzGreen2D k r r' = -(I / 4) * hankelH1Int 0 (k * ‖r - r'‖) := by
  have hd : 0 < k * ‖r - r'‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hrr))
  have hz0 : (0 : ℂ) = ((0 : ℤ) : ℂ) := Int.cast_zero.symm
  rw [helmholtzGreen2D_def, ← ofReal_mul, hz0, hankelH1_intCast_ofReal 0 hd]

/-- **Far-field asymptotic of the 2D outgoing Helmholtz Green's function**
(`\eqref{Asymptotic_Hankel}`): for $k > 0$ and $r_{\max} \ge 0$, there exist $Q_0 \ge 1$ and
$C \ge 0$ such that for all $Q \ge Q_0$, $\theta \in \mathbb{R}$, and $\|\mathbf{r}\| \le r_{\max}$,
$$\|G(Q\boldsymbol{\theta}, \mathbf{r}) -
  (-(1 + i) e^{i k Q} / (4\sqrt{k Q \pi})) e^{-i k \langle \boldsymbol{\theta}, \mathbf{r}\rangle}\|
  \le C Q^{-3/2}.$$ -/
theorem exists_norm_helmholtzGreen2D_farField_sub_le {k rMax : ℝ} (hk : 0 < k) (hr : 0 ≤ rMax) :
    ∃ Q₀ ≥ 1, ∃ C ≥ 0, ∀ Q : ℝ, Q₀ ≤ Q → ∀ (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)),
      ‖r‖ ≤ rMax →
      ‖helmholtzGreen2D k (Q • unitVec2D θ) r -
          (-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
              (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
            Complex.exp (-I * ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ))‖ ≤
        C * Q ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ := exists_norm_quarter_I_mul_hankelH2_zero_norm_sub_le hk hr
  refine ⟨max R₀ (2 * rMax + 1), le_max_of_le_left hR₀, C, hC, fun Q hQ θ r hrm ↦ ?_⟩
  have hQ_pos : 0 < Q := by linarith [(le_max_left R₀ (2 * rMax + 1)).trans hQ]
  have hd_pos : 0 < ‖Q • unitVec2D θ - r‖ := by
    have h2 : 2 * rMax + 1 ≤ Q := (le_max_right R₀ (2 * rMax + 1)).trans hQ
    have htri := norm_sub_norm_le (Q • unitVec2D θ) r
    rw [norm_smul, Real.norm_of_nonneg hQ_pos.le, norm_unitVec2D, mul_one] at htri
    linarith
  have hk_pos : 0 < k * ‖Q • unitVec2D θ - r‖ := mul_pos hk hd_pos
  have hz0 : (0 : ℂ) = ((0 : ℤ) : ℂ) := Int.cast_zero.symm
  have hconj_h1 : -(I / 4) * hankelH1 0 ((k * ‖Q • unitVec2D θ - r‖ : ℝ) : ℂ) =
      star ((I / 4) * hankelH2 0 ((k * ‖Q • unitVec2D θ - r‖ : ℝ) : ℂ)) := by
    rw [hz0, hankelH1_intCast_ofReal 0 hk_pos, hankelH2_intCast_ofReal 0 hk_pos,
      star_mul, star_hankelH2Int, star_div₀, Complex.star_def, Complex.conj_I,
      Complex.conj_ofNat]
    ring
  have hconj_rhs : (-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
        (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
      Complex.exp (-I * ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ)) =
      star (((-1 + I) / (4 * (Real.sqrt (k * Real.pi * Q) : ℂ))) *
        Complex.exp (-I * ((k * Q : ℝ) : ℂ)) *
        Complex.exp (I * ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ))) := by
    simp only [star_mul, star_div₀, star_add, star_neg, star_one, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat, ← Complex.exp_conj, map_mul, map_neg]
    have hpi : k * Q * Real.pi = k * Real.pi * Q := by ring
    rw [hpi]
    ring_nf
  rw [helmholtzGreen2D_def, ← ofReal_mul, hconj_h1, hconj_rhs, ← star_sub, norm_star]
  exact hbd Q ((le_max_left R₀ _).trans hQ) (unitVec2D θ) r (norm_unitVec2D θ) hrm

/-! ### Scattered field representations: SLP, Born, and multi-object MVT -/

/-- Single-layer potential scattered field representation (`\eqref{ScatteredField-SLP}`):
$u_{\mathrm{scat}}(\mathbf{q}, \mathbf{p}) =
\int_D G(\mathbf{q}, \mathbf{r}')\varphi(\mathbf{r}', \mathbf{p})\,\mathrm{d}\mathbf{r}'$. -/
def slpScatteredField (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (q p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ r' in D, helmholtzGreen2D k q r' * φ r' p

/-- Born volume-integral scattered field approximation (`\eqref{ScatteredField}`):
$u_{\mathrm{scat}}^{\mathrm{Born}}(\mathbf{q}, \mathbf{p}) = k^2 \int_D \mathcal{O}(\mathbf{r}')
G(\mathbf{q}, \mathbf{r}') G(\mathbf{r}', \mathbf{p})\,\mathrm{d}\mathbf{r}'$. -/
def bornScatteredField (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (q p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (k : ℂ) ^ 2 * ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p

/-- Definitional unfolding of `bornScatteredField`. -/
@[simp]
theorem bornScatteredField_def (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    bornScatteredField k D O q p =
      (k : ℂ) ^ 2 * ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p :=
  rfl

/-- Multi-object mean-value-theorem scattered field approximation (`\eqref{ScatteredField-MVT}`):
$u_{\mathrm{scat}}^{\mathrm{MVT}}(\mathbf{q}, \mathbf{p}) = k^2 \sum_{s=1}^S
\mathcal{O}_s\,\mathrm{area}(D_s)\,G(\mathbf{p}, \mathbf{r}_s) G(\mathbf{q}, \mathbf{r}_s)$. -/
def mvtScatteredField (k : ℝ) {S : ℕ} (contrastS areaS : Fin S → ℝ)
    (posS : Fin S → EuclideanSpace ℝ (Fin 2)) (q p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (k : ℂ) ^ 2 * ∑ s : Fin S,
    (contrastS s : ℂ) * (areaS s : ℂ) *
      helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s)

/-- Receiver Green's test vector $\mathbb{Q}(\mathbf{r}) =
(G(\mathbf{q}_n, \mathbf{r}))_{n=1}^N$ (`\eqref{TestVector_Receiver}`). -/
def rxTestVec (k Q : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin 2)) : Fin N → ℂ :=
  fun n ↦ helmholtzGreen2D k (rxPos Q N n) r

/-- Entry formula for `rxTestVec`. -/
@[simp]
theorem rxTestVec_apply (k Q : ℝ) (N : ℕ) (r : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    rxTestVec k Q N r n = helmholtzGreen2D k (rxPos Q N n) r :=
  rfl

/-- Target Green's vector $\mathbb{G}(\mathbf{r}_s) = (G(\mathbf{q}_n, \mathbf{r}_s))_{n=1}^N$. -/
def targetGreenVec (k Q : ℝ) (N : ℕ) (r_s : EuclideanSpace ℝ (Fin 2)) : Fin N → ℂ :=
  fun n ↦ helmholtzGreen2D k (rxPos Q N n) r_s

/-- Quantitative MVT approximation error between `bornScatteredField` on a finite disjoint union of
small inclusions $D = \bigcup_{s} D_s$ and `mvtScatteredField`. -/
theorem norm_bornScatteredField_sub_mvtScatteredField_le (k : ℝ) {S : ℕ}
    (D : Fin S → Set (EuclideanSpace ℝ (Fin 2)))
    (hD_meas : ∀ s : Fin S, MeasurableSet (D s))
    (hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hD_fin : ∀ s : Fin S, volume (D s) ≠ ⊤)
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (contrastS : Fin S → ℝ)
    (hO_const : ∀ s : Fin S, ∀ r' ∈ D s, O r' = contrastS s)
    (posS : Fin S → EuclideanSpace ℝ (Fin 2))
    {q p : EuclideanSpace ℝ (Fin 2)}
    (hint : ∀ s : Fin S, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p) (D s))
    {η : ℝ}
    (hker : ∀ s : Fin S, ∀ r' ∈ D s,
      ‖helmholtzGreen2D k q r' * helmholtzGreen2D k r' p -
        helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s)‖ ≤ η) :
    ‖bornScatteredField k (⋃ s, D s) O q p -
        mvtScatteredField k contrastS (fun s ↦ volume.real (D s)) posS q p‖ ≤
      k ^ 2 * (∑ s : Fin S, |contrastS s| * volume.real (D s)) * η := by
  have hunion :
      (∫ r' in ⋃ s, D s, (O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p) =
      ∑ s : Fin S, ∫ r' in D s,
        (O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p := by
    rw [← Set.biUnion_univ]
    simpa using integral_biUnion_finset Finset.univ (fun s _ ↦ hD_meas s)
      (fun i _ j _ hij ↦ hD_disj hij) (fun s _ ↦ hint s)
  rw [bornScatteredField, mvtScatteredField, hunion, ← mul_sub, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum :
      ‖(∑ s : Fin S, ∫ r' in D s,
          (O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p) -
        ∑ s : Fin S, (contrastS s : ℂ) * (volume.real (D s) : ℂ) *
          helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s)‖ ≤
      ∑ s : Fin S, |contrastS s| * volume.real (D s) * η := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hconst_int :
        (contrastS s : ℂ) * (volume.real (D s) : ℂ) *
          helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s) =
        ∫ _ in D s, (contrastS s : ℂ) *
          (helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s)) := by
      rw [setIntegral_const, Complex.real_smul]
      ring
    rw [hconst_int, ← integral_sub (hint s) (integrableOn_const (hD_fin s))]
    have hpt : ∀ r' ∈ D s,
        ‖(O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p -
          (contrastS s : ℂ) * (helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s))‖ ≤
        |contrastS s| * η := by
      intro r' hr'
      rw [hO_const s r' hr', mul_assoc (contrastS s : ℂ), ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hker s r' hr') (abs_nonneg _)
    calc ‖∫ r' in D s, ((O r' : ℂ) * helmholtzGreen2D k q r' * helmholtzGreen2D k r' p -
            (contrastS s : ℂ) * (helmholtzGreen2D k p (posS s) * helmholtzGreen2D k q (posS s)))‖
        ≤ (|contrastS s| * η) * volume.real (D s) :=
          norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (hD_fin s)) hpt
      _ = |contrastS s| * volume.real (D s) * η := by ring
  calc k ^ 2 * ‖∑ s : Fin S, _ - ∑ s : Fin S, _‖
      ≤ k ^ 2 * ∑ s : Fin S, |contrastS s| * volume.real (D s) * η :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg k)
    _ = k ^ 2 * (∑ s : Fin S, |contrastS s| * volume.real (D s)) * η := by
        rw [← Finset.sum_mul, mul_assoc]

/-! ### Discrete $\ell^2$ correlation, aperture index sets, and single-source DSM indicator -/

/-- Discrete $\ell^2$ inner product $\langle \mathbf{u}, \mathbf{v} \rangle_{\ell^2} =
\sum_i u_i \overline{v_i}$ (`\eqref{Orthogonality_Property}`). -/
def l2Inner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i, u i * star (v i)

/-- Definitional unfolding of `l2Inner`. -/
@[simp]
theorem l2Inner_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    l2Inner u v = ∑ i, u i * star (v i) :=
  rfl

/-- Discrete $\ell^2$ norm $\|\mathbf{u}\|_{\ell^2} = \sqrt{\sum_i \|u_i\|^2}$. -/
def l2Norm {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖u i‖ ^ 2)

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℂ) : 0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

/-- Squared `l2Norm` equals the sum of squared norms. -/
theorem l2Norm_sq {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    l2Norm u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Self-inner-product identity $\langle \mathbf{u}, \mathbf{u} \rangle_{\ell^2} =
\|\mathbf{u}\|_{\ell^2}^2$. -/
theorem l2Inner_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    l2Inner u u = ((l2Norm u ^ 2 : ℝ) : ℂ) := by
  rw [l2Inner, l2Norm_sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Left scalar linearity of `l2Inner`. -/
theorem l2Inner_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    l2Inner (fun i ↦ c * u i) v = c * l2Inner u v := by
  simp only [l2Inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scalar homogeneity of `l2Norm`. -/
theorem l2Norm_smul {ι : Type*} [Fintype ι] (c : ℂ) (u : ι → ℂ) :
    l2Norm (fun i ↦ c * u i) = ‖c‖ * l2Norm u := by
  rw [l2Norm, l2Norm, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, mul_pow]

/-- Cauchy–Schwarz / Hölder inequality $|\langle \mathbf{u}, \mathbf{v} \rangle_{\ell^2}| \le
\|\mathbf{u}\|_{\ell^2} \|\mathbf{v}\|_{\ell^2}$. -/
theorem norm_l2Inner_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖l2Inner u v‖ ≤ l2Norm u * l2Norm v := by
  have hsq : ‖l2Inner u v‖ ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    calc ‖l2Inner u v‖ ^ 2
        ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 := by
          have htri : ‖l2Inner u v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
            calc ‖l2Inner u v‖ ≤ ∑ i, ‖u i * star (v i)‖ := norm_sum_le _ _
              _ = ∑ i, ‖u i‖ * ‖v i‖ := by simp
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
      _ = (l2Norm u * l2Norm v) ^ 2 := by
          rw [mul_pow, l2Norm_sq, l2Norm_sq]
  have hdiff : 0 ≤ (l2Norm u * l2Norm v - ‖l2Inner u v‖) *
      (l2Norm u * l2Norm v + ‖l2Inner u v‖) := by
    nlinarith
  have hsum_nonneg : 0 ≤ l2Norm u * l2Norm v + ‖l2Inner u v‖ :=
    add_nonneg (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)) (norm_nonneg _)
  rcases eq_or_lt_of_le hsum_nonneg with h0 | hpos
  · have hprod0 : 0 ≤ l2Norm u * l2Norm v := mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)
    have hnorm0 : 0 ≤ ‖l2Inner u v‖ := norm_nonneg _
    linarith
  · have hsub : 0 ≤ l2Norm u * l2Norm v - ‖l2Inner u v‖ := nonneg_of_mul_nonneg_left hdiff hpos
    linarith

/-- Normalized discrete $\ell^2$ DSM correlation indicator (`\eqref{Classical_Indicator}`). -/
def classicalIndicator {ι : Type*} [Fintype ι] (s q : ι → ℂ) : ℝ :=
  ‖l2Inner s q‖ / (l2Norm s * l2Norm q)

/-- Definitional unfolding of `classicalIndicator`. -/
@[simp]
theorem classicalIndicator_def {ι : Type*} [Fintype ι] (s q : ι → ℂ) :
    classicalIndicator s q = ‖l2Inner s q‖ / (l2Norm s * l2Norm q) :=
  rfl

/-- Nonnegativity of `classicalIndicator`. -/
theorem classicalIndicator_nonneg {ι : Type*} [Fintype ι] (s q : ι → ℂ) :
    0 ≤ classicalIndicator s q :=
  div_nonneg (norm_nonneg _) (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))

/-- Upper bound `classicalIndicator s q ≤ 1` (`\eqref{Classical_Indicator}`). -/
theorem classicalIndicator_le_one {ι : Type*} [Fintype ι] (s q : ι → ℂ) :
    classicalIndicator s q ≤ 1 := by
  by_cases hden : l2Norm s * l2Norm q = 0
  · simp [classicalIndicator, hden]
  · have hpos : 0 < l2Norm s * l2Norm q :=
      lt_of_le_of_ne (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)) (Ne.symm hden)
    exact (div_le_one hpos).mpr (norm_l2Inner_le s q)

/-- Single-scatterer peak property: when $\mathbb{S}(m) = c\,\mathbb{G}(\mathbf{r}_s)$ with
$c \neq 0$ and $\mathbb{G}(\mathbf{r}_s) \neq 0$, the classical indicator equals `1` at
$\mathbf{r} = \mathbf{r}_s$. -/
theorem classicalIndicator_smul_eq_one {ι : Type*} [Fintype ι] {c : ℂ} (hc : c ≠ 0)
    {g : ι → ℂ} (hg : l2Norm g ≠ 0) :
    classicalIndicator (fun i ↦ c * g i) g = 1 := by
  rw [classicalIndicator, l2Inner_smul_left, l2Inner_self, l2Norm_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp [h1, hg]

/-- Active receiver index set
$\mathcal{I}(m) = \{n : \cos(\theta_n - \vartheta_m) \le \cos\alpha\}$. -/
def activeRxSet (M N : ℕ) (α : ℝ) (m : Fin M) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ Real.cos (rxAngle N n - txAngle M m) ≤ Real.cos α

/-- Membership characterization for `activeRxSet`. -/
@[simp]
theorem mem_activeRxSet_iff (M N : ℕ) (α : ℝ) (m : Fin M) (n : Fin N) :
    n ∈ activeRxSet M N α m ↔ Real.cos (rxAngle N n - txAngle M m) ≤ Real.cos α := by
  simp [activeRxSet]

/-- Missing (blocked) receiver index set
$\mathcal{J}(m) = \{1, \dots, N\} \setminus \mathcal{I}(m)$. -/
def missingRxSet (M N : ℕ) (α : ℝ) (m : Fin M) : Finset (Fin N) :=
  Finset.univ \ activeRxSet M N α m

/-- Membership characterization for `missingRxSet`. -/
@[simp]
theorem mem_missingRxSet_iff (M N : ℕ) (α : ℝ) (m : Fin M) (n : Fin N) :
    n ∈ missingRxSet M N α m ↔ n ∉ activeRxSet M N α m := by
  simp [missingRxSet]

/-- Partition identity $\#[\mathcal{I}(m)] + \#[\mathcal{J}(m)] = N$. -/
theorem card_activeRxSet_add_card_missingRxSet (M N : ℕ) (α : ℝ) (m : Fin M) :
    (activeRxSet M N α m).card + (missingRxSet M N α m).card = N := by
  rw [missingRxSet, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- For the first transmitter $m = 0$ ($\vartheta_0 = 0$) and $\alpha \in (0, \pi)$,
$n \in \mathcal{I}(0) \iff \alpha \le \theta_n \le 2\pi - \alpha$. -/
theorem mem_activeRxSet_zero_iff {M N : ℕ} [NeZero M] [NeZero N] {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (n : Fin N) :
    n ∈ activeRxSet M N α 0 ↔ α ≤ rxAngle N n ∧ rxAngle N n ≤ 2 * Real.pi - α := by
  simp only [activeRxSet, Finset.mem_filter, Finset.mem_univ, true_and, txAngle, Fin.val_zero,
    CharP.cast_eq_zero, mul_zero, zero_div, sub_zero]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hθ0 : 0 ≤ rxAngle N n := by
    unfold rxAngle; positivity
  have hθ2π : rxAngle N n ≤ 2 * Real.pi := by
    unfold rxAngle
    rw [div_le_iff₀ hN]
    have hn : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr n.isLt.le
    nlinarith [Real.pi_pos]
  by_cases hle : rxAngle N n ≤ Real.pi
  · constructor
    · intro hcos
      refine ⟨?_, by linarith⟩
      by_contra hlt
      push Not at hlt
      have hgt := Real.strictAntiOn_cos ⟨hθ0, hle⟩ ⟨hα0.le, hαπ.le⟩ hlt
      linarith
    · rintro ⟨h1, _⟩
      exact Real.strictAntiOn_cos.antitoneOn ⟨hα0.le, hαπ.le⟩ ⟨hθ0, hle⟩ h1
  · push Not at hle
    have hsub0 : 0 ≤ 2 * Real.pi - rxAngle N n := by linarith
    have hsubπ : 2 * Real.pi - rxAngle N n ≤ Real.pi := by linarith
    have hcos_eq : Real.cos (2 * Real.pi - rxAngle N n) = Real.cos (rxAngle N n) :=
      Real.cos_two_pi_sub _
    constructor
    · intro hcos
      refine ⟨by linarith, ?_⟩
      by_contra hlt
      push Not at hlt
      have hgt := Real.strictAntiOn_cos ⟨hsub0, hsubπ⟩ ⟨hα0.le, hαπ.le⟩ (by linarith)
      linarith
    · rintro ⟨_, h2⟩
      rw [← hcos_eq]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hα0.le, hαπ.le⟩ ⟨hsub0, hsubπ⟩ (by linarith)

/-- When $M \mid N$ ($M, N > 0$), every transmitter $m \in \mathrm{Fin}\,M$ has the same active
receiver count $\#[\mathcal{I}(m)] = \#[\mathcal{I}(0)]$. -/
theorem card_activeRxSet_eq_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N) (α : ℝ)
    (m : Fin M) :
    (activeRxSet M N α m).card = (activeRxSet M N α 0).card := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_ne : k ≠ 0 := by
    rintro rfl
    exact NeZero.ne (M * 0) (by simp)
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hMk_pos : 0 < M * k := mul_pos (NeZero.pos M) (Nat.pos_of_ne_zero hk_ne)
  let shift : Fin (M * k) ≃ Fin (M * k) :=
    { toFun := fun n ↦ ⟨((n : ℕ) + (m : ℕ) * k) % (M * k), Nat.mod_lt _ hMk_pos⟩
      invFun := fun n ↦ ⟨((n : ℕ) + (M - (m : ℕ)) * k) % (M * k), Nat.mod_lt _ hMk_pos⟩
      left_inv := fun n ↦ by
        ext
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, ← add_mul, Nat.add_sub_of_le m.isLt.le,
          Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt]
      right_inv := fun n ↦ by
        ext
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, ← add_mul, Nat.sub_add_cancel m.isLt.le,
          Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt] }
  refine Finset.card_bij (fun n _ ↦ shift.symm n) ?_ ?_ ?_
  · intro n hn
    simp only [activeRxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    simp only [activeRxSet, Finset.mem_filter, Finset.mem_univ, true_and, txAngle, Fin.val_zero,
      CharP.cast_eq_zero, mul_zero, zero_div, sub_zero]
    have hdiv := Nat.mod_add_div ((n : ℕ) + (M - (m : ℕ)) * k) (M * k)
    have hlt : (n : ℕ) + (M - (m : ℕ)) * k < 2 * (M * k) := by
      have hm_le : (M - (m : ℕ)) * k ≤ M * k := Nat.mul_le_mul_right k (Nat.sub_le M m)
      omega
    have hq_le : ((n : ℕ) + (M - (m : ℕ)) * k) / (M * k) ≤ 1 := by
      have hq_lt : ((n : ℕ) + (M - (m : ℕ)) * k) / (M * k) < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    have hbc : (M - (m : ℕ)) * k + (m : ℕ) * k = M * k := by
      rw [← add_mul, Nat.sub_add_cancel m.isLt.le]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
    · rw [hq0, mul_zero, add_zero] at hdiv
      have hang : rxAngle (M * k) (shift.symm n) =
          rxAngle (M * k) n - txAngle M m + 2 * Real.pi := by
        unfold rxAngle txAngle shift
        dsimp only [Equiv.coe_fn_symm_mk]
        have hcast : (((((n : ℕ) + (M - (m : ℕ)) * k) % (M * k) : ℕ) : ℝ)) +
            (m : ℝ) * (k : ℝ) = (n : ℝ) + (M : ℝ) * (k : ℝ) := by
          exact_mod_cast (by omega : ((n : ℕ) + (M - (m : ℕ)) * k) % (M * k) + (m : ℕ) * k =
            (n : ℕ) + M * k)
        push_cast
        field_simp [hM.ne', hk.ne']
        linarith
      rw [hang, Real.cos_add_two_pi]
      exact hn
    · rw [hq1, mul_one] at hdiv
      have hang : rxAngle (M * k) (shift.symm n) = rxAngle (M * k) n - txAngle M m := by
        unfold rxAngle txAngle shift
        dsimp only [Equiv.coe_fn_symm_mk]
        have hcast : (((((n : ℕ) + (M - (m : ℕ)) * k) % (M * k) : ℕ) : ℝ)) +
            (m : ℝ) * (k : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : ((n : ℕ) + (M - (m : ℕ)) * k) % (M * k) + (m : ℕ) * k =
            (n : ℕ))
        push_cast
        field_simp [hM.ne', hk.ne']
        linarith
      rw [hang]
      exact hn
  · intro n₁ _ n₂ _ h
    exact shift.symm.injective h
  · intro n hn
    refine ⟨shift n, ?_, shift.symm_apply_apply n⟩
    simp only [activeRxSet, Finset.mem_filter, Finset.mem_univ, true_and, txAngle, Fin.val_zero,
      CharP.cast_eq_zero, mul_zero, zero_div, sub_zero] at hn
    simp only [activeRxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiv := Nat.mod_add_div ((n : ℕ) + (m : ℕ) * k) (M * k)
    have hlt : (n : ℕ) + (m : ℕ) * k < 2 * (M * k) := by
      have hm_le : (m : ℕ) * k ≤ M * k := Nat.mul_le_mul_right k m.isLt.le
      omega
    have hq_le : ((n : ℕ) + (m : ℕ) * k) / (M * k) ≤ 1 := by
      have hq_lt : ((n : ℕ) + (m : ℕ) * k) / (M * k) < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
    · rw [hq0, mul_zero, add_zero] at hdiv
      have hang : rxAngle (M * k) (shift n) - txAngle M m = rxAngle (M * k) n := by
        unfold rxAngle txAngle shift
        dsimp only [Equiv.coe_fn_mk]
        have hcast : (((((n : ℕ) + (m : ℕ) * k) % (M * k) : ℕ) : ℝ)) =
            (n : ℝ) + (m : ℝ) * (k : ℝ) := by exact_mod_cast hdiv
        push_cast
        field_simp [hM.ne', hk.ne']
        linarith
      rw [hang]
      exact hn
    · rw [hq1, mul_one] at hdiv
      have hang : rxAngle (M * k) (shift n) - txAngle M m = rxAngle (M * k) n - 2 * Real.pi := by
        unfold rxAngle txAngle shift
        dsimp only [Equiv.coe_fn_mk]
        have hcast : (((((n : ℕ) + (m : ℕ) * k) % (M * k) : ℕ) : ℝ)) + (M : ℝ) * (k : ℝ) =
            (n : ℝ) + (m : ℝ) * (k : ℝ) := by exact_mod_cast hdiv
        push_cast
        field_simp [hM.ne', hk.ne']
        linarith
      rw [hang, Real.cos_sub_two_pi]
      exact hn

/-- When $M \mid N$ ($M, N > 0$), every transmitter $m \in \mathrm{Fin}\,M$ has the same missing
receiver count $\#[\mathcal{J}(m)] = \#[\mathcal{J}(0)]$. -/
theorem card_missingRxSet_eq_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N) (α : ℝ)
    (m : Fin M) :
    (missingRxSet M N α m).card = (missingRxSet M N α 0).card := by
  have h1 := card_activeRxSet_add_card_missingRxSet M N α m
  have h2 := card_activeRxSet_add_card_missingRxSet M N α 0
  have h3 := card_activeRxSet_eq_of_dvd hdvd α m
  omega

/-- Converted measurement vector $\mathbb{S}(C, m)$ replacing uncollectible entries
$n \in \mathcal{J}(m)$ by a fixed constant $C \in \mathbb{C}$. -/
def convertedMeasurement {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (α : ℝ) (C : ℂ) (m : Fin M) :
    Fin N → ℂ :=
  fun n ↦ if n ∈ activeRxSet M N α m then uScat n m else C

/-- Entry formula for `convertedMeasurement`. -/
@[simp]
theorem convertedMeasurement_apply {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (α : ℝ) (C : ℂ)
    (m : Fin M) (n : Fin N) :
    convertedMeasurement uScat α C m n = if n ∈ activeRxSet M N α m then uScat n m else C :=
  rfl

/-- Modulus matrix $\mathbb{K} = [|\mathbb{S}(0, 1)| \ \cdots \ |\mathbb{S}(0, M)|]$
(Figure `\ref{MSR}`). -/
def dataMatrixK {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (α : ℝ) : Fin N → Fin M → ℝ :=
  fun n m ↦ ‖convertedMeasurement uScat α 0 m n‖

/-- Single-source limited-aperture DSM indicator function
$\mathfrak{F}_{\mathrm{DSM}}(\mathbf{r}, m, C)$ (`\eqref{IndicatorFunction_Single}`). -/
def dsmIndicatorSingle {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k Q α : ℝ) (C : ℂ)
    (m : Fin M) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  classicalIndicator (convertedMeasurement uScat α C m) (rxTestVec k Q N r)

/-- Boundedness $0 \le \mathfrak{F}_{\mathrm{DSM}}(\mathbf{r}, m, C) \le 1$. -/
theorem dsmIndicatorSingle_mem_Icc {M N : ℕ} (uScat : Fin N → Fin M → ℂ) (k Q α : ℝ)
    (C : ℂ) (m : Fin M) (r : EuclideanSpace ℝ (Fin 2)) :
    dsmIndicatorSingle uScat k Q α C m r ∈ Icc 0 1 :=
  ⟨classicalIndicator_nonneg _ _, classicalIndicator_le_one _ _⟩

end Papers.arxiv_2504_18036
