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

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Papers.arxiv_2504_18036.Setup

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jacobi–Anger Arc Integrals, Bessel Disturbance Series, and Quadrature Estimates

This module develops the Bessel-series and Fourier-integral machinery underlying Theorems 3.1
and 4.1 and Discussions 3.1–3.2 of Won-Kwang Park, *Direct sampling method to retrieve small
objects from two-dimensional limited-aperture scattered field data* (`arXiv:2504.18036v1`).

## Main declarations

* **Polar decomposition & cosine Jacobi–Anger series**:
  - `polarAngle`, `inner_unitVec2D_eq_norm_mul_cos`: polar angle $\phi$ of
    $\mathbf{v} \in \mathbb{R}^2$ such that
    $\langle \boldsymbol{\theta}, \mathbf{v} \rangle = \|\mathbf{v}\| \cos(\theta - \phi)$.
  - `hasSum_cexp_I_mul_cos`, `summable_abs_besselJ_succ`: cosine Jacobi–Anger series
    $e^{i x \cos(\theta - \phi)} = J_0(x) + 2 \sum_{p=1}^\infty i^p J_p(x) \cos(p(\theta - \phi))$
    (`\eqref{Jacobi--Anger}`).
* **Exact symmetric-arc integrals & disturbance factors**:
  - `hasSum_integral_cexp_I_mul_cos`: exact integral of $e^{i x \cos(\theta - \phi)}$ over any
    non-degenerate interval $[\theta_1, \theta_2]$ in terms of $J_p(x)$,
    $\cos(p(\theta_2 + \theta_1 - 2\phi)/2)$, and $\mathrm{sinc}(p(\theta_2 - \theta_1)/2)$
    (`\eqref{Jacobi--Anger}`).
  - `disturbFactor1`, `disturbFactor1Paper`, `disturbFactor2`: series
    $\mathcal{E}_{1,\mathrm{exact}}$, $\mathcal{E}_1$, and $\mathcal{E}_2$
    (`\eqref{DisturbFactor}`).
  - `integral_activeArc_cexp_eq`, `integral_missingArc_cexp_eq`: exact arc-integral identities
    on $[\vartheta + \alpha, \vartheta + 2\pi - \alpha]$ and
    $[\vartheta - \alpha, \vartheta + \alpha]$.
  - `disturbFactor1_self`, `disturbFactor2_zero`: vanishing at $\mathbf{r} = \mathbf{r}'$ and
    $\mathbf{r} = 0$.
  - `tendsto_disturbFactor1_nhdsGT_zero`, `tendsto_besselJ_zero_add_disturbFactor1_nhdsLT_pi`:
    bistatic angle limits $\alpha \to 0^+$ and $\alpha \to \pi^-$.
* **Discrete angular quadrature bound**:
  - `norm_riemann_avg_cexp_sub_integral_le`: $O(N^{-1})$ quadrature error bound between a uniform
    receiver-grid average and the continuous arc integral.

## Source correspondence

* `DSM.tex` (`arXiv:2504.18036v1`):
  - Section 3.2 (`\label{Theorem_Single}`, `\eqref{DisturbFactor}`, `\eqref{Jacobi--Anger}`,
    lines 277–330): `disturbFactor1`, `disturbFactor2`, `hasSum_cexp_I_mul_cos`,
    `integral_cexp_I_mul_cos_eq_tsum`, `integral_activeArc_cexp_eq`, `integral_missingArc_cexp_eq`,
    `norm_riemann_avg_cexp_sub_integral_le`.
  - Section 3.3 (`\label{discussion1}`, lines 342–364):
    `disturbFactor1_self`, `disturbFactor2_zero`, `tendsto_disturbFactor1_nhdsGT_zero`,
    `tendsto_besselJ_zero_add_disturbFactor1_nhdsLT_pi`.

## Formalization Notes

See `README.md#formalization-notes` regarding the factor of $1/2$ inside $\mathrm{sinc}$ in
the general interval formula `\eqref{Jacobi--Anger}` (`DSM.tex` line 312).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2504_18036

/-! ### Polar decomposition in $\mathbb{R}^2$ -/

/-- Polar angle $\phi \in (-\pi, \pi]$ of $\mathbf{v} = (v_0, v_1) \in \mathbb{R}^2$ via
`Complex.arg (v 0 + I * v 1)`. -/
def polarAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ((v 0 : ℂ) + I * (v 1 : ℂ))

/-- Polar-coordinate inner product identity $\langle \boldsymbol{\theta}, \mathbf{v} \rangle =
\|\mathbf{v}\| \cos(\theta - \phi)$ valid for all $\mathbf{v} \in \mathbb{R}^2$ (including
$\mathbf{v} = 0$). -/
theorem inner_unitVec2D_eq_norm_mul_cos (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitVec2D θ, v⟫_ℝ = ‖v‖ * Real.cos (θ - polarAngle v) := by
  let z : ℂ := (v 0 : ℂ) + I * (v 1 : ℂ)
  have hz_re : z.re = v 0 := by simp [z]
  have hz_im : z.im = v 1 := by simp [z]
  have hnorm : ‖z‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, sq]
  have hcos : ‖v‖ * Real.cos (polarAngle v) = v 0 := by
    rw [← hnorm, polarAngle, Complex.norm_mul_cos_arg, hz_re]
  have hsin : ‖v‖ * Real.sin (polarAngle v) = v 1 := by
    rw [← hnorm, polarAngle, Complex.norm_mul_sin_arg, hz_im]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, unitVec2D_apply_zero, unitVec2D_apply_one, star_trivial, dotProduct]
  rw [Real.cos_sub]
  calc v 0 * Real.cos θ + v 1 * Real.sin θ
      = (‖v‖ * Real.cos (polarAngle v)) * Real.cos θ +
          (‖v‖ * Real.sin (polarAngle v)) * Real.sin θ := by rw [hcos, hsin]
    _ = ‖v‖ * (Real.cos θ * Real.cos (polarAngle v) +
          Real.sin θ * Real.sin (polarAngle v)) := by ring

/-! ### Bessel summability and cosine Jacobi–Anger expansion -/

/-- Absolute summability of integer-order Bessel values $\sum_{p=0}^\infty |J_{p+1}(x)| < \infty$
for every $x \in \mathbb{R}$. -/
theorem summable_abs_besselJ_succ (x : ℝ) :
    Summable fun p : ℕ ↦ |Real.besselJ ((p + 1 : ℕ) : ℝ) x| := by
  set C : ℝ := Real.exp ((|x| / 2) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
    (((Real.summable_pow_div_factorial (|x| / 2)).mul_left C).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h))
  let m : ℕ := p + 1
  have hterm_le (j : ℕ) :
      ‖(-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
        ((( |x| / 2) ^ 2) ^ j / j.factorial) * ((|x| / 2) ^ m / m.factorial) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, pow_add, pow_mul]
    have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
    calc ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
        ≤ ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
      _ = (((|x| / 2) ^ 2) ^ j / j.factorial) * ((|x| / 2) ^ m / m.factorial) := by ring
  have hsum_dom : HasSum (fun j : ℕ ↦
      ((( |x| / 2) ^ 2) ^ j / j.factorial) * ((|x| / 2) ^ m / m.factorial))
      (C * ((|x| / 2) ^ m / m.factorial)) := by
    have hexp : HasSum (fun j : ℕ ↦ ((|x| / 2) ^ 2) ^ j / j.factorial) C := by
      simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((|x| / 2) ^ 2)
    exact hexp.mul_right _
  have hsub := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hJ_eq : |Real.besselJ ((m : ℕ) : ℝ) x| = ‖Complex.besselJ (m : ℂ) (x : ℂ)‖ := by
    have h1 : Complex.besselJ (m : ℂ) (x : ℂ) = (Real.besselJ ((m : ℕ) : ℝ) x : ℂ) := by
      rw [show (m : ℂ) = ((m : ℤ) : ℂ) by simp, ← Real.ofReal_besselJ_intCast, Int.cast_natCast]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  rw [hJ_eq, ← (Complex.hasSum_besselJ_natCast m (x : ℂ)).tsum_eq]
  exact (norm_tsum_le_tsum_norm hsub).trans
    ((Summable.tsum_le_tsum hterm_le hsub hsum_dom.summable).trans hsum_dom.tsum_eq.le)

private lemma sum_Icc_neg_eq_zero_add_range (f : ℤ → ℂ) (K : ℕ) :
    ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n =
      f 0 + ∑ p ∈ Finset.range K, (f ((p + 1 : ℕ) : ℤ) + f (-((p + 1 : ℕ) : ℤ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K + 1 : ℕ) : ℤ) (insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((K + 1 : ℕ) : ℤ) ∉
        insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : (-((K + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, Finset.sum_range_succ]
    ring

private lemma hasSum_int_sub_zero {f : ℤ → ℂ} {s : ℂ} (hf : HasSum f s)
    (hpos : Summable fun p : ℕ ↦ f ((p + 1 : ℕ) : ℤ))
    (hneg : Summable fun p : ℕ ↦ f (-((p + 1 : ℕ) : ℤ))) :
    HasSum (fun p : ℕ ↦ f ((p + 1 : ℕ) : ℤ) + f (-((p + 1 : ℕ) : ℤ))) (s - f 0) := by
  have hsum : HasSum (fun p : ℕ ↦ f ((p + 1 : ℕ) : ℤ) + f (-((p + 1 : ℕ) : ℤ)))
      ((∑' p : ℕ, f ((p + 1 : ℕ) : ℤ)) + ∑' p : ℕ, f (-((p + 1 : ℕ) : ℤ))) :=
    hpos.hasSum.add hneg.hasSum
  suffices hval : (∑' p : ℕ, f ((p + 1 : ℕ) : ℤ)) + ∑' p : ℕ, f (-((p + 1 : ℕ) : ℤ)) = s - f 0 by
    rwa [hval] at hsum
  have hlim1 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n) atTop (𝓝 s) := by
    refine hf.comp ?_
    change Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop
    rw [Filter.tendsto_atTop_atTop]
    intro t
    refine ⟨t.sup Int.natAbs, fun K hK z hz ↦ ?_⟩
    rw [Finset.mem_Icc]
    have hle : z.natAbs ≤ K := (Finset.le_sup hz).trans hK
    omega
  have hlim2 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n) atTop
      (𝓝 (f 0 + ((∑' p : ℕ, f ((p + 1 : ℕ) : ℤ)) + ∑' p : ℕ, f (-((p + 1 : ℕ) : ℤ))))) := by
    simp_rw [sum_Icc_neg_eq_zero_add_range]
    exact tendsto_const_nhds.add hsum.tendsto_sum_nat
  have heq := tendsto_nhds_unique hlim1 hlim2
  linear_combination -heq

/-- **Cosine Jacobi–Anger expansion** (`\eqref{Jacobi--Anger}`, line 355):
$$e^{i x \cos(\theta - \phi)} - J_0(x) =
\sum_{p=0}^\infty 2 i^{p+1} J_{p+1}(x) \cos((p+1)(\theta - \phi)).$$ -/
theorem hasSum_cexp_I_mul_cos (x θ φ : ℝ) :
    HasSum
      (fun p : ℕ ↦ 2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) *
        (Real.cos ((p + 1 : ℕ) * (θ - φ)) : ℂ))
      (Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ)) - (Real.besselJ 0 x : ℂ)) := by
  let u : ℝ := Real.pi / 2 - (θ - φ)
  have hja := Complex.hasSum_jacobiAnger (x : ℂ) u
  have hsin : Real.sin u = Real.cos (θ - φ) := Real.sin_pi_div_two_sub (θ - φ)
  rw [hsin] at hja
  have hpos_sum : Summable fun p : ℕ ↦
      Complex.besselJ (((p + 1 : ℕ) : ℤ) : ℂ) (x : ℂ) *
        Complex.exp (I * (((p + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ)) := by
    refine Summable.of_norm ((summable_abs_besselJ_succ x).congr fun p ↦ ?_)
    have h1 : Complex.besselJ (((p + 1 : ℕ) : ℤ) : ℂ) (x : ℂ) =
        (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) := by
      rw [← Real.ofReal_besselJ_intCast, Int.cast_natCast]
    rw [norm_mul, h1, Complex.norm_real, Real.norm_eq_abs,
      show I * (((p + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ) =
        (((((p + 1 : ℕ) : ℤ) : ℝ) * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hneg_sum : Summable fun p : ℕ ↦
      Complex.besselJ (((-((p + 1 : ℕ) : ℤ)) : ℤ) : ℂ) (x : ℂ) *
        Complex.exp (I * (((-((p + 1 : ℕ) : ℤ)) : ℤ) : ℂ) * (u : ℂ)) := by
    refine Summable.of_norm ((summable_abs_besselJ_succ x).congr fun p ↦ ?_)
    have h1 : Complex.besselJ (((-((p + 1 : ℕ) : ℤ)) : ℤ) : ℂ) (x : ℂ) =
        (((-1 : ℝ) ^ ((p + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
          (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) := by
      rw [← Real.ofReal_besselJ_intCast, Real.besselJ_neg_int, Int.cast_natCast,
        Complex.ofReal_mul]
    rw [norm_mul, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Int.cast_neg, Int.cast_natCast,
      show I * -(((p + 1 : ℕ) : ℂ)) * (u : ℂ) =
        (((-((p + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcomb := hasSum_int_sub_zero hja hpos_sum hneg_sum
  have h0 : Complex.besselJ ((0 : ℤ) : ℂ) (x : ℂ) * Complex.exp (I * ((0 : ℤ) : ℂ) * (u : ℂ)) =
      (Real.besselJ 0 x : ℂ) := by
    rw [← Real.ofReal_besselJ_intCast]
    simp
  rw [h0] at hcomb
  refine hcomb.congr_fun fun p ↦ ?_
  let m : ℕ := p + 1
  have hpi2 : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
    rw [show I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hJ_pos : Complex.besselJ ((m : ℤ) : ℂ) (x : ℂ) = (Real.besselJ (m : ℝ) x : ℂ) := by
    rw [← Real.ofReal_besselJ_intCast, Int.cast_natCast]
  have hJ_neg : Complex.besselJ (((-((m : ℤ))) : ℤ) : ℂ) (x : ℂ) =
      (-1 : ℂ) ^ m * (Real.besselJ (m : ℝ) x : ℂ) := by
    rw [← Real.ofReal_besselJ_intCast, Real.besselJ_neg_int, Int.cast_natCast]
    push_cast
    rfl
  have hexp_pos : Complex.exp (I * ((m : ℤ) : ℂ) * (u : ℂ)) =
      I ^ m * Complex.exp (-I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ)) := by
    have h1 : I * ((m : ℤ) : ℂ) * (u : ℂ) =
        ((m : ℕ) : ℂ) * (I * ((Real.pi / 2 : ℝ) : ℂ)) +
          (-I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ)) := by
      dsimp only [u]
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, hpi2]
  have hexp_neg : Complex.exp (I * (((-((m : ℤ))) : ℤ) : ℂ) * (u : ℂ)) =
      (-I) ^ m * Complex.exp (I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ)) := by
    have h1 : I * (((-((m : ℤ))) : ℤ) : ℂ) * (u : ℂ) =
        ((m : ℕ) : ℂ) * (-(I * ((Real.pi / 2 : ℝ) : ℂ))) +
          (I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ)) := by
      dsimp only [u]
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, hpi2, inv_I]
  have hsign : (-1 : ℂ) ^ m * (-I) ^ m = I ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  have hcos_eq : 2 * (Real.cos ((m : ℝ) * (θ - φ)) : ℂ) =
      Complex.exp (-I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ)) +
        Complex.exp (I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have ha : (((m : ℝ) * (θ - φ) : ℝ) : ℂ) * I =
        I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ) := by push_cast; ring
    have hb : -(((m : ℝ) * (θ - φ) : ℝ) : ℂ) * I =
        -I * ((m : ℝ) : ℂ) * ((θ - φ : ℝ) : ℂ) := by push_cast; ring
    rw [ha, hb]
    field_simp
    ring
  dsimp only [m] at hJ_pos hJ_neg hexp_pos hexp_neg hsign hcos_eq ⊢
  rw [hJ_pos, hJ_neg, hexp_pos, hexp_neg]
  linear_combination
    I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) * hcos_eq -
      (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) *
        Complex.exp (I * ((p + 1 : ℕ) : ℂ) * ((θ - φ : ℝ) : ℂ)) * hsign

/-! ### Exact symmetric-arc integral formula and disturbance factors
$\mathcal{E}_1, \mathcal{E}_2$ -/

private lemma integral_cos_mul_sub_eq_sinc (n : ℕ) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (φ : ℝ) :
    (θ₂ - θ₁)⁻¹ * ∫ θ in θ₁..θ₂, Real.cos (((n + 1 : ℕ) : ℝ) * (θ - φ)) =
      Real.cos (((n + 1 : ℕ) : ℝ) * (θ₂ + θ₁ - 2 * φ) / 2) *
        Real.sinc (((n + 1 : ℕ) : ℝ) * (θ₂ - θ₁) / 2) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : m ≠ 0 := by positivity
  have hd : ∀ θ ∈ uIcc θ₁ θ₂,
      HasDerivAt (fun t : ℝ ↦ Real.sin (m * (t - φ)) / m) (Real.cos (m * (θ - φ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ m * (t - φ)) (m * (1 - 0)) θ :=
      ((hasDerivAt_id' θ).sub (hasDerivAt_const θ φ)).const_mul m
    have h2 := (Real.hasDerivAt_sin (m * (θ - φ))).comp θ h1
    refine (h2.div_const m).congr_deriv ?_
    field_simp [hm]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (m * (t - φ))).intervalIntegrable θ₁ θ₂)]
  have hsub : Real.sin (m * (θ₂ - φ)) - Real.sin (m * (θ₁ - φ)) =
      2 * Real.sin (m * (θ₂ - θ₁) / 2) * Real.cos (m * (θ₂ + θ₁ - 2 * φ) / 2) := by
    rw [Real.sin_sub_sin]
    congr 1
    · congr 2
      ring
    · congr 1
      ring
  have harg_ne : m * (θ₂ - θ₁) / 2 ≠ 0 := by
    have hdiff : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
    positivity
  rw [← sub_div, hsub, Real.sinc_of_ne_zero harg_ne]
  have hlen_ne : θ₂ - θ₁ ≠ 0 := (sub_pos.mpr hθ).ne'
  dsimp only [m]
  rw [mul_comm (((n + 1 : ℕ) : ℝ)) (θ₂ - θ₁),
    mul_comm (((n + 1 : ℕ) : ℝ)) (θ₂ + θ₁ - 2 * φ)]
  field_simp [hm, hlen_ne]

/-- **Exact symmetric-arc Jacobi–Anger integral** (`\eqref{Jacobi--Anger}` repaired):
for any $\theta_1 < \theta_2$,
$$(\theta_2 - \theta_1)^{-1}
  \int_{\theta_1}^{\theta_2} e^{i x \cos(\theta - \phi)}\,\mathrm{d}\theta
= J_0(x) + \sum_{p=0}^\infty 2 i^{p+1} J_{p+1}(x)
  \cos\!\left(\frac{(p+1)(\theta_2 + \theta_1 - 2\phi)}{2}\right)
  \mathrm{sinc}\!\left(\frac{(p+1)(\theta_2 - \theta_1)}{2}\right).$$ -/
theorem hasSum_integral_cexp_I_mul_cos {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (x φ : ℝ) :
    HasSum
      (fun p : ℕ ↦ 2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (θ₂ + θ₁ - 2 * φ) / 2) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (θ₂ - θ₁) / 2) : ℂ))
      ((((θ₂ - θ₁ : ℝ) : ℂ)⁻¹ *
        ∫ θ in θ₁..θ₂, Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ))) -
        (Real.besselJ 0 x : ℂ)) := by
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := θ₁) (b := θ₂)
    (fun p _ ↦ 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) x|)
    (fun p ↦ by fun_prop)
    (fun p ↦ ae_of_all _ fun θ _ ↦ ?_)
    (ae_of_all _ fun _ _ ↦ (summable_abs_besselJ_succ x).mul_left 2)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun θ _ ↦ hasSum_cexp_I_mul_cos x θ φ)
  · have hlen_ne : ((θ₂ - θ₁ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr hθ).ne'
    have hsub_int : (∫ θ in θ₁..θ₂,
        (Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ)) - (Real.besselJ 0 x : ℂ))) =
        (∫ θ in θ₁..θ₂, Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ))) -
          ((θ₂ - θ₁ : ℝ) : ℂ) * (Real.besselJ 0 x : ℂ) := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ))).intervalIntegrable θ₁ θ₂)
        intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul]
    rw [hsub_int] at hdom
    have hscaled := hdom.mul_left ((θ₂ - θ₁ : ℝ) : ℂ)⁻¹
    have hrhs : ((θ₂ - θ₁ : ℝ) : ℂ)⁻¹ *
        ((∫ θ in θ₁..θ₂, Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ))) -
          ((θ₂ - θ₁ : ℝ) : ℂ) * (Real.besselJ 0 x : ℂ)) =
        ((θ₂ - θ₁ : ℝ) : ℂ)⁻¹ *
          (∫ θ in θ₁..θ₂, Complex.exp (I * (x : ℂ) * (Real.cos (θ - φ) : ℂ))) -
        (Real.besselJ 0 x : ℂ) := by
      field_simp [hlen_ne]
    rw [hrhs] at hscaled
    have hterm_eq : ∀ p : ℕ,
        ((θ₂ - θ₁ : ℝ) : ℂ)⁻¹ * ∫ t in θ₁..θ₂,
          2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) *
            (Real.cos (((p + 1 : ℕ) : ℝ) * (t - φ)) : ℂ) =
        2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) *
          (Real.cos (((p + 1 : ℕ) : ℝ) * (θ₂ + θ₁ - 2 * φ) / 2) : ℂ) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (θ₂ - θ₁) / 2) : ℂ) := by
      intro p
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        mul_left_comm ((θ₂ - θ₁ : ℝ) : ℂ)⁻¹
          (2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ)),
        ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        integral_cos_mul_sub_eq_sinc p hθ φ]
      simp only [Complex.ofReal_mul]
      ring
    exact hscaled.congr_fun fun p ↦ (hterm_eq p).symm
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_I, one_pow,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) x| * |Real.cos (((p + 1 : ℕ) : ℝ) * (θ - φ))|
        ≤ 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) x| * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = 2 * |Real.besselJ ((p + 1 : ℕ) : ℝ) x| := mul_one _

/-- Exact first disturbance series
$\mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', \vartheta, \alpha)$
obtained from integrating over $[\vartheta + \alpha, \vartheta + 2\pi - \alpha]$ (where
$\cos(p(\vartheta + \pi - \phi)) = (-1)^p \cos(p(\vartheta - \phi))$ gives $(-i)^p$):
$$\mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', \vartheta, \alpha) =
2 \sum_{p=1}^\infty (-i)^p J_p(k\|\mathbf{r} - \mathbf{r}'\|) \cos(p(\vartheta - \phi))
  \mathrm{sinc}(p(\pi - \alpha)).$$ -/
def disturbFactor1 (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) : ℂ :=
  ∑' p : ℕ, 2 * (-I) ^ (p + 1) *
    (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
    (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
    (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)

/-- Definitional unfolding of `disturbFactor1`. -/
theorem disturbFactor1_def (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    disturbFactor1 k r r' ϑ α =
      ∑' p : ℕ, 2 * (-I) ^ (p + 1) *
        (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) :=
  rfl

/-- First disturbance series $\mathcal{E}_1(\mathbf{r}, \mathbf{r}', \vartheta, \alpha)$ as written
in `\eqref{DisturbFactor}` (`DSM.tex` line 279, omitting the alternating sign $(-1)^p$):
$$\mathcal{E}_1(\mathbf{r}, \mathbf{r}', \vartheta, \alpha) =
2 \sum_{p=1}^\infty i^p J_p(k\|\mathbf{r} - \mathbf{r}'\|) \cos(p(\vartheta - \phi))
  \mathrm{sinc}(p(\pi - \alpha)).$$ -/
def disturbFactor1Paper (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) : ℂ :=
  ∑' p : ℕ, 2 * I ^ (p + 1) *
    (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
    (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
    (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)

/-- Definitional unfolding lemma for `disturbFactor1Paper`. -/
theorem disturbFactor1Paper_def (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    disturbFactor1Paper k r r' ϑ α =
      ∑' p : ℕ, 2 * I ^ (p + 1) *
        (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := rfl

/-- Second disturbance series $\mathcal{E}_2(\mathbf{r}, \vartheta, \alpha)$
(`\eqref{DisturbFactor}`, line 280):
$$\mathcal{E}_2(\mathbf{r}, \vartheta, \alpha) =
2 \sum_{q=1}^\infty i^q J_q(k\|\mathbf{r}\|) \cos(q(\vartheta - \psi)) \mathrm{sinc}(q\alpha).$$ -/
def disturbFactor2 (k : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) : ℂ :=
  ∑' q : ℕ, 2 * I ^ (q + 1) *
    (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) *
    (Real.cos (((q + 1 : ℕ) : ℝ) * (ϑ - polarAngle r)) : ℂ) *
    (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)

/-- Definitional unfolding of `disturbFactor2`. -/
theorem disturbFactor2_def (k : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    disturbFactor2 k r ϑ α =
      ∑' q : ℕ, 2 * I ^ (q + 1) *
        (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) *
        (Real.cos (((q + 1 : ℕ) : ℝ) * (ϑ - polarAngle r)) : ℂ) *
        (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ) :=
  rfl

private lemma norm_bessel_cos_sinc_term_le {s : ℂ} (hs : ‖s‖ = 1) (n : ℕ) (x a b : ℝ) :
    ‖2 * s * (Real.besselJ ((n + 1 : ℕ) : ℝ) x : ℂ) *
        (Real.cos a : ℂ) * (Real.sinc b : ℂ)‖ ≤
      2 * |Real.besselJ ((n + 1 : ℕ) : ℝ) x| := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hs, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.besselJ ((n + 1 : ℕ) : ℝ) x| * |Real.cos a| * |Real.sinc b|
      ≤ 2 * |Real.besselJ ((n + 1 : ℕ) : ℝ) x| * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sinc_le_one _
    _ = 2 * |Real.besselJ ((n + 1 : ℕ) : ℝ) x| := by ring

/-- Summability of the series defining `disturbFactor1`. -/
theorem summable_disturbFactor1 (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    Summable fun p : ℕ ↦ 2 * (-I) ^ (p + 1) *
      (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
      (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
      (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) :=
  Summable.of_norm (((summable_abs_besselJ_succ (k * ‖r - r'‖)).mul_left 2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦
      norm_bessel_cos_sinc_term_le (by simp) p _ _ _)

/-- Summability of the series defining `disturbFactor2`. -/
theorem summable_disturbFactor2 (k : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    Summable fun q : ℕ ↦ 2 * I ^ (q + 1) *
      (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) *
      (Real.cos (((q + 1 : ℕ) : ℝ) * (ϑ - polarAngle r)) : ℂ) *
      (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ) :=
  Summable.of_norm (((summable_abs_besselJ_succ (k * ‖r‖)).mul_left 2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun q ↦
      norm_bessel_cos_sinc_term_le (by simp) q _ _ _)

/-- **Active-arc integral identity** (`DSM.tex` lines 318–321): for $\alpha < \pi$,
$$\frac{1}{2\pi - 2\alpha} \int_{\vartheta + \alpha}^{\vartheta + 2\pi - \alpha}
  e^{i k \langle \boldsymbol{\theta}, \mathbf{r} - \mathbf{r}'\rangle}\,\mathrm{d}\theta
= J_0(k\|\mathbf{r} - \mathbf{r}'\|) +
  \mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', \vartheta, \alpha).$$ -/
theorem integral_activeArc_cexp_eq (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) {α : ℝ}
    (hαπ : α < Real.pi) :
    ((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
        ∫ θ in (ϑ + α)..(ϑ + 2 * Real.pi - α),
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)) =
      (Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α := by
  have hlt : ϑ + α < ϑ + 2 * Real.pi - α := by linarith
  have hsum := hasSum_integral_cexp_I_mul_cos hlt (k * ‖r - r'‖) (polarAngle (r - r'))
  have hterm_eq : ∀ p : ℕ,
      2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) *
          ((ϑ + 2 * Real.pi - α) + (ϑ + α) - 2 * polarAngle (r - r')) / 2) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * ((ϑ + 2 * Real.pi - α) - (ϑ + α)) / 2) : ℂ) =
      2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by
    intro p
    have h1 : ((p + 1 : ℕ) : ℝ) *
        ((ϑ + 2 * Real.pi - α) + (ϑ + α) - 2 * polarAngle (r - r')) / 2 =
        ((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r')) + ((p + 1 : ℕ) : ℝ) * Real.pi := by ring
    have h2 : ((p + 1 : ℕ) : ℝ) * ((ϑ + 2 * Real.pi - α) - (ϑ + α)) / 2 =
        ((p + 1 : ℕ) : ℝ) * (Real.pi - α) := by ring
    rw [h1, h2, Real.cos_add_nat_mul_pi]
    have hpow : I ^ (p + 1) * (((-1 : ℝ) ^ (p + 1) : ℝ) : ℂ) = (-I) ^ (p + 1) := by
      push_cast
      rw [← mul_pow]
      congr 1
      ring
    simp only [Complex.ofReal_mul]
    calc 2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
            ((((-1 : ℝ) ^ (p + 1) : ℝ) : ℂ) *
              (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ)) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ)
        = 2 * (I ^ (p + 1) * (((-1 : ℝ) ^ (p + 1) : ℝ) : ℂ)) *
            (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
            (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by ring
      _ = 2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
            (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by rw [hpow]
  have hsum' : HasSum
      (fun p : ℕ ↦ 2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      ((((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
        ∫ θ in (ϑ + α)..(ϑ + 2 * Real.pi - α),
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))) -
        (Real.besselJ 0 (k * ‖r - r'‖) : ℂ)) := by
    have h1 := hsum.congr_fun fun p ↦ (hterm_eq p).symm
    have hrhs : ((((ϑ + 2 * Real.pi - α) - (ϑ + α) : ℝ) : ℂ)⁻¹ *
          ∫ θ in (ϑ + α)..(ϑ + 2 * Real.pi - α),
            Complex.exp (I * ((k * ‖r - r'‖ : ℝ) : ℂ) *
              (Real.cos (θ - polarAngle (r - r')) : ℂ))) -
          (Real.besselJ 0 (k * ‖r - r'‖) : ℂ) =
        (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (ϑ + α)..(ϑ + 2 * Real.pi - α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))) -
          (Real.besselJ 0 (k * ‖r - r'‖) : ℂ) := by
      congr 2
      · congr 2
        ring
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [inner_unitVec2D_eq_norm_mul_cos]
        simp only [Complex.ofReal_mul]
        ring
    rwa [hrhs] at h1
  have htsum := hsum'.tsum_eq
  change disturbFactor1 k r r' ϑ α = _ at htsum
  rw [htsum]
  ring

/-- **Missing-arc integral identity** (`DSM.tex` lines 326–328): for $0 < \alpha$,
$$\frac{1}{2\alpha} \int_{\vartheta - \alpha}^{\vartheta + \alpha}
  e^{i k \langle \boldsymbol{\theta}, \mathbf{r}\rangle}\,\mathrm{d}\theta
= J_0(k\|\mathbf{r}\|) + \mathcal{E}_2(\mathbf{r}, \vartheta, \alpha).$$ -/
theorem integral_missingArc_cexp_eq (k : ℝ) (r : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) {α : ℝ}
    (hα0 : 0 < α) :
    ((2 * α : ℝ) : ℂ)⁻¹ *
        ∫ θ in (ϑ - α)..(ϑ + α), Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ)) =
      (Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α := by
  have hlt : ϑ - α < ϑ + α := by linarith
  have hsum := hasSum_integral_cexp_I_mul_cos hlt (k * ‖r‖) (polarAngle r)
  have hsum' : HasSum
      (fun q : ℕ ↦ 2 * I ^ (q + 1) * (Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) *
        (Real.cos (((q + 1 : ℕ) : ℝ) * (ϑ - polarAngle r)) : ℂ) *
        (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ))
      ((((2 * α : ℝ) : ℂ)⁻¹ *
        ∫ θ in (ϑ - α)..(ϑ + α), Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))) -
        (Real.besselJ 0 (k * ‖r‖) : ℂ)) := by
    have h1 := hsum.congr_fun fun q ↦ by
      have harg1 : ((q + 1 : ℕ) : ℝ) * ((ϑ + α) + (ϑ - α) - 2 * polarAngle r) / 2 =
          ((q + 1 : ℕ) : ℝ) * (ϑ - polarAngle r) := by ring
      have harg2 : ((q + 1 : ℕ) : ℝ) * ((ϑ + α) - (ϑ - α)) / 2 =
          ((q + 1 : ℕ) : ℝ) * α := by ring
      rw [harg1, harg2]
    have hrhs : ((((ϑ + α) - (ϑ - α) : ℝ) : ℂ)⁻¹ *
          ∫ θ in (ϑ - α)..(ϑ + α),
            Complex.exp (I * ((k * ‖r‖ : ℝ) : ℂ) * (Real.cos (θ - polarAngle r) : ℂ))) -
          (Real.besselJ 0 (k * ‖r‖) : ℂ) =
        (((2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (ϑ - α)..(ϑ + α), Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))) -
          (Real.besselJ 0 (k * ‖r‖) : ℂ) := by
      congr 2
      · congr 2
        ring
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [inner_unitVec2D_eq_norm_mul_cos]
        simp only [Complex.ofReal_mul]
        ring
    rwa [hrhs] at h1
  have htsum := hsum'.tsum_eq
  change disturbFactor2 k r ϑ α = _ at htsum
  rw [htsum]
  ring

/-! ### Vanishing at target/origin and bistatic angle limits -/

/-- **Peak property at target**: when $\mathbf{r} = \mathbf{r}'$,
$J_0(k\|\mathbf{r} - \mathbf{r}'\|) = 1$ and
$\mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}', \mathbf{r}', \vartheta, \alpha) = 0$. -/
theorem disturbFactor1_self (k : ℝ) (r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    disturbFactor1 k r' r' ϑ α = 0 := by
  simp [disturbFactor1, Nat.cast_add_one_ne_zero]

/-- **Peak property at target for the paper's unalternated series**:
$\mathcal{E}_1(\mathbf{r}', \mathbf{r}', \vartheta, \alpha) = 0$. -/
theorem disturbFactor1Paper_self (k : ℝ) (r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    disturbFactor1Paper k r' r' ϑ α = 0 := by
  simp [disturbFactor1Paper, Nat.cast_add_one_ne_zero]

/-- **Origin artifact vanishing of disturbance**: at $\mathbf{r} = 0$,
$J_0(k\|0\|) = 1$ and $\mathcal{E}_2(0, \vartheta, \alpha) = 0$. -/
theorem disturbFactor2_zero (k : ℝ) (ϑ α : ℝ) :
    disturbFactor2 k 0 ϑ α = 0 := by
  simp [disturbFactor2, Nat.cast_add_one_ne_zero]

private lemma tendsto_finset_sum_complex {l : Filter ℝ} (s : Finset ℕ) (f : ℝ → ℕ → ℂ)
    (g : ℕ → ℂ) (hf : ∀ p ∈ s, Tendsto (fun α : ℝ ↦ f α p) l (𝓝 (g p))) :
    Tendsto (fun α : ℝ ↦ ∑ p ∈ s, f α p) l (𝓝 (∑ p ∈ s, g p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma tendsto_tsum_of_dominated {l : Filter ℝ} [NeBot l]
    {f : ℝ → ℕ → ℂ} {g : ℕ → ℂ} {M : ℕ → ℝ} (hM : Summable M)
    (hlim : ∀ p : ℕ, Tendsto (fun α : ℝ ↦ f α p) l (𝓝 (g p)))
    (hdom : ∀ (α : ℝ) (p : ℕ), ‖f α p‖ ≤ M p) :
    Tendsto (fun α : ℝ ↦ ∑' p : ℕ, f α p) l (𝓝 (∑' p : ℕ, g p)) := by
  have hg_norm : ∀ p : ℕ, ‖g p‖ ≤ M p := fun p ↦
    le_of_tendsto (hlim p).norm (Eventually.of_forall fun α ↦ hdom α p)
  have hg_sum : Summable g := Summable.of_norm (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto (fun K : ℕ ↦ ∑' p : ℕ, M (p + K)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun K : ℕ ↦ (∑' p : ℕ, M p) - ∑ p ∈ Finset.range K, M p) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' p : ℕ, M p)).sub hM.hasSum.tendsto_sum_nat
    refine hdiff.congr fun K ↦ ?_
    have hsplit := hM.sum_add_tsum_nat_add K
    linarith
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp htail_lim (ε / 3) (by linarith)).exists
  have hM_nonneg : ∀ p : ℕ, 0 ≤ M p := fun p ↦ (norm_nonneg (f 0 p)).trans (hdom 0 p)
  have htail_lt : ∑' p : ℕ, M (p + K) < ε / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun p ↦ hM_nonneg (p + K))] at hK
    exact hK
  have hfin_lim : Tendsto (fun α : ℝ ↦ ∑ p ∈ Finset.range K, f α p) l
      (𝓝 (∑ p ∈ Finset.range K, g p)) :=
    tendsto_finset_sum_complex _ _ _ fun p _ ↦ hlim p
  filter_upwards [Metric.tendsto_nhds.mp hfin_lim (ε / 3) (by linarith)] with α hα
  have hf_sum : Summable (f α) :=
    Summable.of_norm (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hdom α))
  rw [← hf_sum.sum_add_tsum_nat_add K, ← hg_sum.sum_add_tsum_nat_add K, dist_eq_norm]
  have htail_f : ‖∑' p : ℕ, f α (p + K)‖ ≤ ∑' p : ℕ, M (p + K) :=
    (norm_tsum_le_tsum_norm (hf_sum.norm.comp_injective (add_left_injective K))).trans
      (Summable.tsum_le_tsum (fun p ↦ hdom α (p + K))
        (hf_sum.norm.comp_injective (add_left_injective K))
        (hM.comp_injective (add_left_injective K)))
  have htail_g : ‖∑' p : ℕ, g (p + K)‖ ≤ ∑' p : ℕ, M (p + K) :=
    (norm_tsum_le_tsum_norm (hg_sum.norm.comp_injective (add_left_injective K))).trans
      (Summable.tsum_le_tsum (fun p ↦ hg_norm (p + K))
        (hg_sum.norm.comp_injective (add_left_injective K))
        (hM.comp_injective (add_left_injective K)))
  rw [dist_eq_norm] at hα
  calc ‖((∑ p ∈ Finset.range K, f α p) + ∑' p : ℕ, f α (p + K)) -
          ((∑ p ∈ Finset.range K, g p) + ∑' p : ℕ, g (p + K))‖
      = ‖((∑ p ∈ Finset.range K, f α p) - ∑ p ∈ Finset.range K, g p) +
          ((∑' p : ℕ, f α (p + K)) - ∑' p : ℕ, g (p + K))‖ := by congr 1; ring
    _ ≤ ‖(∑ p ∈ Finset.range K, f α p) - ∑ p ∈ Finset.range K, g p‖ +
          ‖(∑' p : ℕ, f α (p + K)) - ∑' p : ℕ, g (p + K)‖ := norm_add_le _ _
    _ ≤ ‖(∑ p ∈ Finset.range K, f α p) - ∑ p ∈ Finset.range K, g p‖ +
          (‖∑' p : ℕ, f α (p + K)‖ + ‖∑' p : ℕ, g (p + K)‖) := by gcongr; exact norm_sub_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private lemma tendsto_sinc_mul_pi_sub_nhdsGT_zero (p : ℕ) :
    Tendsto (fun α : ℝ ↦ (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun α : ℝ ↦
      (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by fun_prop
  have hne : ((p + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
  have h0 : (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - 0)) : ℂ) = 0 := by
    rw [sub_zero, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi, zero_div, Complex.ofReal_zero]
  convert (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact h0.symm

private lemma tendsto_sinc_mul_pi_sub_nhdsLT_pi (p : ℕ) :
    Tendsto (fun α : ℝ ↦ (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      (𝓝[<] Real.pi) (𝓝 1) := by
  have hcont : Continuous fun α : ℝ ↦
      (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by fun_prop
  have hπ : (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - Real.pi)) : ℂ) = 1 := by simp
  convert (hcont.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
  exact hπ.symm

/-- **Small bistatic angle limit** (`\label{discussion2}`, line 348): as $\alpha \to 0^+$,
$\mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', \vartheta, \alpha) \to 0$. -/
theorem tendsto_disturbFactor1_nhdsGT_zero (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) :
    Tendsto (fun α : ℝ ↦ disturbFactor1 k r r' ϑ α) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun α : ℝ ↦ disturbFactor1 k r r' ϑ α) (𝓝[>] 0)
      (𝓝 (∑' _ : ℕ, (0 : ℂ))) :=
    tendsto_tsum_of_dominated ((summable_abs_besselJ_succ (k * ‖r - r'‖)).mul_left 2)
      (fun p ↦ by
        simpa using (tendsto_sinc_mul_pi_sub_nhdsGT_zero p).const_mul
          (2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
            (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ)))
      (fun _ p ↦ norm_bessel_cos_sinc_term_le (by simp) p _ _ _)
  simpa using hlim

/-- **Small bistatic angle limit for `disturbFactor1Paper`** (`\label{discussion2}`, line 348):
as $\alpha \to 0^+$, $\mathcal{E}_1(\mathbf{r}, \mathbf{r}', \vartheta, \alpha) \to 0$. -/
theorem tendsto_disturbFactor1Paper_nhdsGT_zero (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) :
    Tendsto (fun α : ℝ ↦ disturbFactor1Paper k r r' ϑ α) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun α : ℝ ↦ disturbFactor1Paper k r r' ϑ α) (𝓝[>] 0)
      (𝓝 (∑' _ : ℕ, (0 : ℂ))) :=
    tendsto_tsum_of_dominated ((summable_abs_besselJ_succ (k * ‖r - r'‖)).mul_left 2)
      (fun p ↦ by
        simpa using (tendsto_sinc_mul_pi_sub_nhdsGT_zero p).const_mul
          (2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
            (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ)))
      (fun _ p ↦ norm_bessel_cos_sinc_term_le (by simp) p _ _ _)
  simpa using hlim

/-- **Full-blind limit $\alpha \to \pi^-$ (exact active arc)**:
as $\alpha \to \pi^-$, the active arc shrinks to $\vartheta + \pi$ and
$J_0(k\|\mathbf{r} - \mathbf{r}'\|) +
  \mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', \vartheta, \alpha)
\to e^{-i k \langle \boldsymbol{\vartheta}, \mathbf{r} - \mathbf{r}'\rangle}$. -/
theorem tendsto_besselJ_zero_add_disturbFactor1_nhdsLT_pi (k : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) :
    Tendsto (fun α : ℝ ↦
        (Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α)
      (𝓝[<] Real.pi)
      (𝓝 (Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, r - r'⟫_ℝ : ℂ)))) := by
  have hja := (hasSum_cexp_I_mul_cos (k * ‖r - r'‖) (ϑ + Real.pi) (polarAngle (r - r'))).tsum_eq
  rw [inner_unitVec2D_eq_norm_mul_cos]
  have hlim : Tendsto (fun α : ℝ ↦ disturbFactor1 k r r' ϑ α) (𝓝[<] Real.pi)
      (𝓝 (∑' p : ℕ, 2 * I ^ (p + 1) *
        (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * ((ϑ + Real.pi) - polarAngle (r - r'))) : ℂ))) := by
    refine tendsto_tsum_of_dominated
      ((summable_abs_besselJ_succ (k * ‖r - r'‖)).mul_left 2) (fun p ↦ ?_)
      (fun _ p ↦ norm_bessel_cos_sinc_term_le (by simp) p _ _ _)
    have hterm_id :
        2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
          (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) =
        2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
          (Real.cos (((p + 1 : ℕ) : ℝ) * ((ϑ + Real.pi) - polarAngle (r - r'))) : ℂ) := by
      have harg : ((p + 1 : ℕ) : ℝ) * ((ϑ + Real.pi) - polarAngle (r - r')) =
          ((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r')) +
            ((p + 1 : ℕ) : ℝ) * Real.pi := by ring
      rw [harg, Real.cos_add_nat_mul_pi]
      have hpow : I ^ (p + 1) * (((-1 : ℝ) ^ (p + 1) : ℝ) : ℂ) = (-I) ^ (p + 1) := by
        push_cast
        rw [← mul_pow]
        congr 1
        ring
      simp only [Complex.ofReal_mul]
      calc 2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
              (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ)
          = 2 * (I ^ (p + 1) * (((-1 : ℝ) ^ (p + 1) : ℝ) : ℂ)) *
              (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
              (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ) := by rw [hpow]
        _ = 2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
              ((((-1 : ℝ) ^ (p + 1) : ℝ) : ℂ) *
                (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ)) := by ring
    rw [← hterm_id]
    simpa using (tendsto_sinc_mul_pi_sub_nhdsLT_pi p).const_mul
      (2 * (-I) ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ))
  have hadd := hlim.const_add (Real.besselJ 0 (k * ‖r - r'‖) : ℂ)
  rw [hja] at hadd
  have hcos_shift : Real.cos ((ϑ + Real.pi) - polarAngle (r - r')) =
      -Real.cos (ϑ - polarAngle (r - r')) := by
    rw [show (ϑ + Real.pi) - polarAngle (r - r') =
      (ϑ - polarAngle (r - r')) + Real.pi by ring, Real.cos_add_pi]
  rw [hcos_shift] at hadd
  convert hadd using 1
  congr 2
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- **Full-blind limit $\alpha \to \pi^-$ (paper series `disturbFactor1Paper`)**
(`\label{discussion2}`, line 358): as $\alpha \to \pi^-$,
$J_0(k\|\mathbf{r} - \mathbf{r}'\|) + \mathcal{E}_1(\mathbf{r}, \mathbf{r}', \vartheta, \alpha)
\to e^{i k \langle \boldsymbol{\vartheta}, \mathbf{r} - \mathbf{r}'\rangle}$. -/
theorem tendsto_besselJ_zero_add_disturbFactor1Paper_nhdsLT_pi (k : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) :
    Tendsto (fun α : ℝ ↦
        (Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1Paper k r r' ϑ α)
      (𝓝[<] Real.pi)
      (𝓝 (Complex.exp (I * (k : ℂ) * (⟪unitVec2D ϑ, r - r'⟫_ℝ : ℂ)))) := by
  have hja := (hasSum_cexp_I_mul_cos (k * ‖r - r'‖) ϑ (polarAngle (r - r'))).tsum_eq
  rw [inner_unitVec2D_eq_norm_mul_cos]
  have hlim : Tendsto (fun α : ℝ ↦ disturbFactor1Paper k r r' ϑ α) (𝓝[<] Real.pi)
      (𝓝 (∑' p : ℕ, 2 * I ^ (p + 1) *
        (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
        (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ))) :=
    tendsto_tsum_of_dominated ((summable_abs_besselJ_succ (k * ‖r - r'‖)).mul_left 2)
      (fun p ↦ by
        simpa using (tendsto_sinc_mul_pi_sub_nhdsLT_pi p).const_mul
          (2 * I ^ (p + 1) * (Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) *
            (Real.cos (((p + 1 : ℕ) : ℝ) * (ϑ - polarAngle (r - r'))) : ℂ)))
      (fun _ p ↦ norm_bessel_cos_sinc_term_le (by simp) p _ _ _)
  have hadd := hlim.const_add (Real.besselJ 0 (k * ‖r - r'‖) : ℂ)
  rw [hja] at hadd
  convert hadd using 1
  congr 2
  simp only [Complex.ofReal_mul]
  ring

/-! ### Discrete Riemann-sum quadrature error bound -/

/-- Single-subinterval Riemann quadrature bound: if $f : \mathbb{R} \to \mathbb{C}$ is
$L$-Lipschitz on $[u, v]$ ($u \le v$), then for any $c \in [u, v]$,
$$\|(v - u) f(c) - \int_u^v f(\theta)\,\mathrm{d}\theta\| \le L (v - u)^2.$$ -/
theorem norm_sub_intervalIntegral_le_of_lipschitzOn {f : ℝ → ℂ} {L u v c : ℝ}
    (huv : u ≤ v) (hf_cont : ContinuousOn f (Icc u v))
    (hf_lip : ∀ θ ∈ Icc u v, ‖f c - f θ‖ ≤ L * (v - u)) :
    ‖((v - u : ℝ) : ℂ) * f c - ∫ θ in u..v, f θ‖ ≤ L * (v - u) ^ 2 := by
  have hconst : ((v - u : ℝ) : ℂ) * f c = ∫ _ in u..v, f c := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ f c) volume u v := intervalIntegrable_const
  have hint_f : IntervalIntegrable f volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hconst, ← intervalIntegral.integral_sub hint_c hint_f]
  have hbound : ∀ θ ∈ uIoc u v, ‖f c - f θ‖ ≤ L * (v - u) := by
    rw [uIoc_of_le huv]
    exact fun θ hθ ↦ hf_lip θ (Ioc_subset_Icc_self hθ)
  calc ‖∫ θ in u..v, (f c - f θ)‖
      ≤ (L * (v - u)) * |v - u| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (L * (v - u)) * (v - u) := by rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    _ = L * (v - u) ^ 2 := by ring

/-- Lipschitz bound for $\theta \mapsto e^{i k \langle \boldsymbol{\theta}, \mathbf{v}\rangle}$:
$\|e^{i k \langle \boldsymbol{\theta}_1, \mathbf{v}\rangle} -
  e^{i k \langle \boldsymbol{\theta}_2, \mathbf{v}\rangle}\| \le
|k| \|\mathbf{v}\| |\theta_1 - \theta_2|$. -/
theorem norm_cexp_inner_unitVec2D_sub_le (k : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ₁, v⟫_ℝ : ℂ)) -
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ₂, v⟫_ℝ : ℂ))‖ ≤
      |k| * ‖v‖ * |θ₁ - θ₂| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (I * (k : ℂ) * (⟪unitVec2D t, v⟫_ℝ : ℂ))
  have hinner_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ ⟪unitVec2D s, v⟫_ℝ) (-Real.sin t * v 0 + Real.cos t * v 1) t := by
    intro t
    have heq : (fun s : ℝ ↦ ⟪unitVec2D s, v⟫_ℝ) =
        fun s : ℝ ↦ Real.cos s * v 0 + Real.sin s * v 1 := by
      ext s
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Fin.sum_univ_two, dotProduct]
      ring
    rw [heq]
    exact ((Real.hasDerivAt_cos t).mul_const (v 0)).add ((Real.hasDerivAt_sin t).mul_const (v 1))
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (g t * (I * (k : ℂ) * ((-Real.sin t * v 0 + Real.cos t * v 1 : ℝ) : ℂ))) t := by
    intro t
    have hc : HasDerivAt (fun s : ℝ ↦ I * (k : ℂ) * (⟪unitVec2D s, v⟫_ℝ : ℂ))
        (I * (k : ℂ) * ((-Real.sin t * v 0 + Real.cos t * v 1 : ℝ) : ℂ)) t :=
      ((hinner_deriv t).ofReal_comp).const_mul (I * (k : ℂ))
    exact hc.cexp
  have hderiv_le : ∀ t : ℝ,
      ‖g t * (I * (k : ℂ) * ((-Real.sin t * v 0 + Real.cos t * v 1 : ℝ) : ℂ))‖ ≤ |k| * ‖v‖ := by
    intro t
    have hg_norm : ‖g t‖ = 1 := by
      dsimp only [g]
      rw [show I * (k : ℂ) * (⟪unitVec2D t, v⟫_ℝ : ℂ) =
        ((k * ⟪unitVec2D t, v⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hdot_le : |-Real.sin t * v 0 + Real.cos t * v 1| ≤ ‖v‖ := by
      have hvec : -Real.sin t * v 0 + Real.cos t * v 1 = ⟪unitVec2D (t + Real.pi / 2), v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [Fin.sum_univ_two, dotProduct, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        ring
      rw [hvec]
      calc |⟪unitVec2D (t + Real.pi / 2), v⟫_ℝ|
          ≤ ‖unitVec2D (t + Real.pi / 2)‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖v‖ := by rw [norm_unitVec2D, one_mul]
    rw [norm_mul, hg_norm, one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hdot_le (abs_nonneg k)
  by_cases h12 : θ₁ ≤ θ₂
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (fun t _ ↦ hderiv_le t) θ₂ ⟨h12, le_rfl⟩
    rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    simpa [g, norm_sub_rev] using hmvt
  · push Not at h12
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (fun t _ ↦ hderiv_le t) θ₁ ⟨h12.le, le_rfl⟩
    rw [abs_of_pos (sub_pos.mpr h12)]
    simpa [g] using hmvt

end Papers.arxiv_2504_18036
