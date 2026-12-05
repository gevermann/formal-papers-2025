module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.PdmExtensions

/-!
# Explicit `m = 1` Rational Extensions and Energy Benchmarks (Section 3.4)

Formalizes the explicit `m = 1` Type I rationally-extended position-dependent mass (PDM) radial
harmonic oscillator and its exact energy benchmarks from Section 3.4 of Christiane Quesne's
*Rationally-extended radial harmonic oscillator in a position-dependent mass background*
(`arXiv:2512.16510v1`):

* Explicit `m = 1` Type I denominator evaluation `pdmDenomPoly_one_typeI_eval` (Eq. (3.40))
  and extended potential `pdmExtPotential_one_typeI_eq`.
* Gómez-Ullate–Kamran–Milson `X_1`-Jacobi exceptional orthogonal polynomials `x1JacobiPoly`,
  normalization constants `pdmExtNormConstOne`, bound-state wavefunctions `pdmExtWaveOne`,
  proportionality with `pdmExtWave .typeI 1 n` (`pdmExtNormConstOne_mul_pdmExtWave_typeI_one`,
  `pdmExtWave_typeI_one_eq_pdmExtWaveOne`), deformed Schrödinger eigenvalue verification
  (`deformedOscillatorOp_pdmExtWaveOne`), and closed-form evaluations for `n = 0, 1, 2`
  (`x1JacobiPoly_one_eval`, `x1JacobiPoly_two_eval`, `x1JacobiPoly_three_eval`).
* Exact benchmark eigenvalues for `L = ω = 1, α = 1 / √3` (`pdmExtEigenvalue_benchmark_zero`,
  `pdmExtEigenvalue_benchmark_one`, `pdmExtEigenvalue_benchmark_two`).

## Main declarations

* `Papers.arxiv_2512_16510.pdmDenomPoly_one_typeI_eval`,
  `Papers.arxiv_2512_16510.pdmExtPotential_one_typeI_eq`,
  `Papers.arxiv_2512_16510.x1JacobiPoly`,
  `Papers.arxiv_2512_16510.pdmExtNormConstOne`,
  `Papers.arxiv_2512_16510.pdmExtWaveOne`,
  `Papers.arxiv_2512_16510.pdmExtNormConstOne_mul_pdmExtWave_typeI_one`,
  `Papers.arxiv_2512_16510.pdmExtWave_typeI_one_eq_pdmExtWaveOne`,
  `Papers.arxiv_2512_16510.deformedOscillatorOp_pdmExtWaveOne`,
  `Papers.arxiv_2512_16510.x1JacobiPoly_one_eval`,
  `Papers.arxiv_2512_16510.x1JacobiPoly_two_eval`,
  `Papers.arxiv_2512_16510.x1JacobiPoly_three_eval`,
  `Papers.arxiv_2512_16510.pdmExtEigenvalue_benchmark_zero`,
  `Papers.arxiv_2512_16510.pdmExtEigenvalue_benchmark_one`,
  `Papers.arxiv_2512_16510.pdmExtEigenvalue_benchmark_two`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 3.4):
  - Eq. (3.40) (`pdmDenomPoly_one_typeI_eval`).
  - Eq. `\label{eq:pot-1}` (`pdmExtPotential_one_typeI_eq`).
  - Eqs. `\label{eq:psi-ext-1}`, `\label{eq:psi-ext-3}`
    (`x1JacobiPoly`, `pdmExtNormConstOne`, `pdmExtWaveOne`,
    `pdmExtNormConstOne_mul_pdmExtWave_typeI_one`, `pdmExtWave_typeI_one_eq_pdmExtWaveOne`,
    `deformedOscillatorOp_pdmExtWaveOne`, `x1JacobiPoly_one_eval`, `x1JacobiPoly_two_eval`,
    `x1JacobiPoly_three_eval`).
  - Section 3.4 line 969 (`pdmExtEigenvalue_benchmark_zero`,
    `pdmExtEigenvalue_benchmark_one`, `pdmExtEigenvalue_benchmark_two`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial Real Set

namespace Papers.arxiv_2512_16510

/-- **Explicit `m = 1` Type I denominator polynomial evaluation** (Eq. (3.40)):
`p_1^{(L, Δ)}((1 - α r^2)/(1 + α r^2)) = (Δ r^2 + 2 L + 1) / (2 (1 + α r^2))`. -/
theorem pdmDenomPoly_one_typeI_eval {α : ℝ} (hα : 0 < α) (L ω r : ℝ) :
    (pdmDenomPoly .typeI 1 α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) =
      (ptDelta α ω * r ^ 2 + 2 * L + 1) / (2 * (1 + α * r ^ 2)) := by
  have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
  simp only [pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def,
    Polynomial.jacobiPoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X]
  field_simp [hα.ne', hf]; ring

/-- **Explicit `m = 1` Type I rationally-extended PDM potential**:
`V_{ext}^{(1)}(r; L, ω) = L(L+1)/r^2 + (1/4) ω^2 r^2 +`
`4[Δ - α(2L+1)](1 + α r^2)(Δ r^2 - 2L - 1)/(Δ r^2 + 2L + 1)^2`. -/
theorem pdmExtPotential_one_typeI_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (L ω : ℝ) :
    pdmExtPotential .typeI 1 α L ω r =
      L * (L + 1) / r ^ 2 + (1 / 4 : ℝ) * ω ^ 2 * r ^ 2 +
        4 * (ptDelta α ω - α * (2 * L + 1)) *
          ((1 + α * r ^ 2) * (ptDelta α ω * r ^ 2 - 2 * L - 1) /
            (ptDelta α ω * r ^ 2 + 2 * L + 1) ^ 2) := by
  have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
  have hωsq : ω ^ 2 = ptDelta α ω ^ 2 - α ^ 2 := by linarith [ptDelta_sq α ω]
  have hp_eq : pdmDenomPoly .typeI 1 α L ω =
      C ((1 / 2 : ℝ) * (L - ptDelta α ω / (2 * α) + 1 / 2)) * X +
        C ((1 / 2 : ℝ) * (L + ptDelta α ω / (2 * α) + 1 / 2)) := by
    simp only [pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def,
      Polynomial.jacobiPoly_one]
    ext i
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> ring
  have hdp_eq : (pdmDenomPoly .typeI 1 α L ω).derivative =
      C ((1 / 2 : ℝ) * (L - ptDelta α ω / (2 * α) + 1 / 2)) := by
    rw [hp_eq]; simp
  have hddp_eq : (pdmDenomPoly .typeI 1 α L ω).derivative.derivative = 0 := by
    rw [hdp_eq]; simp
  rw [pdmExtPotential_def, radialOscPotential_def, pdmRationalPotential_def]
  dsimp only
  rw [pdmDenomPoly_one_typeI_eval hα L ω r, hddp_eq, hdp_eq, hωsq]
  simp only [Polynomial.eval_C, Polynomial.eval_zero]
  field_simp [hα.ne', hr.ne', hf]; ring

/-- Gómez-Ullate–Kamran–Milson `X_1`-Jacobi exceptional orthogonal polynomial
`\hat{P}_{n+1}^{(a, b)}(z)` (Eq. (3.42)). -/
def x1JacobiPoly (a b : ℝ) (n : ℕ) : ℝ[X] :=
  C (-(1 / ((b + (n : ℝ)) * (a - b)))) * xmJacobiPoly .typeI 1 n (a + 1 / 2) (b + 1 / 2)

/-- Definitional formula for `x1JacobiPoly`. -/
theorem x1JacobiPoly_def (a b : ℝ) (n : ℕ) :
    x1JacobiPoly a b n =
      C (-(1 / ((b + (n : ℝ)) * (a - b)))) *
        xmJacobiPoly .typeI 1 n (a + 1 / 2) (b + 1 / 2) := rfl

/-- Normalization constant `𝒩_{n, L, ω}^{(ext)}` of the `m = 1` Type I extended PDM oscillator
bound states. -/
def pdmExtNormConstOne (n : ℕ) (α L ω : ℝ) : ℝ :=
  Real.sqrt
    ((8 * α ^ (L + 3 / 2) * (L + 1 / 2 - ptDelta α ω / (2 * α)) ^ 2 *
        (L + 3 / 2 + ptDelta α ω / (2 * α) + 2 * (n : ℝ)) * (n.factorial : ℝ) *
        Real.Gamma (L + 3 / 2 + ptDelta α ω / (2 * α) + (n : ℝ))) /
      ((L + 3 / 2 + (n : ℝ)) * ((n : ℝ) + 1 + ptDelta α ω / (2 * α)) *
        Real.Gamma (L + 1 / 2 + (n : ℝ)) * Real.Gamma ((n : ℝ) + ptDelta α ω / (2 * α))))

/-- Definitional formula for `pdmExtNormConstOne`. -/
theorem pdmExtNormConstOne_def (n : ℕ) (α L ω : ℝ) :
    pdmExtNormConstOne n α L ω =
      Real.sqrt
        ((8 * α ^ (L + 3 / 2) * (L + 1 / 2 - ptDelta α ω / (2 * α)) ^ 2 *
            (L + 3 / 2 + ptDelta α ω / (2 * α) + 2 * (n : ℝ)) * (n.factorial : ℝ) *
            Real.Gamma (L + 3 / 2 + ptDelta α ω / (2 * α) + (n : ℝ))) /
          ((L + 3 / 2 + (n : ℝ)) * ((n : ℝ) + 1 + ptDelta α ω / (2 * α)) *
            Real.Gamma (L + 1 / 2 + (n : ℝ)) * Real.Gamma ((n : ℝ) + ptDelta α ω / (2 * α)))) := rfl

/-- Normalized bound-state wavefunction `ψ_n^{(ext)}(r; L, ω)` of the `m = 1` Type I extended PDM
oscillator. -/
def pdmExtWaveOne (n : ℕ) (α L ω r : ℝ) : ℝ :=
  pdmExtNormConstOne n α L ω *
    (r ^ (L + 1) * deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 1 / 2 + ptDelta α ω / (2 * α))) /
      (2 * L + 1 + ptDelta α ω * r ^ 2)) *
    (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
      ((1 - α * r ^ 2) / (1 + α * r ^ 2))

/-- Definitional formula for `pdmExtWaveOne`. -/
theorem pdmExtWaveOne_def (n : ℕ) (α L ω r : ℝ) :
    pdmExtWaveOne n α L ω r =
      pdmExtNormConstOne n α L ω *
        (r ^ (L + 1) * deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 1 / 2 + ptDelta α ω / (2 * α))) /
          (2 * L + 1 + ptDelta α ω * r ^ 2)) *
        (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := rfl

/-- **Proportionality between general `m = 1` Type I extended wavefunctions and `X_1`-Jacobi
bound states**: for `α > 0` and `L + 1/2 ≠ Δ/(2α)`,
`𝒩_{n, L, ω}^{(ext)} ψ_n^{(ext)}(r; L, ω) =`
`-2 𝒩_{0, L, ω}^{(α)} (Δ/(2α) + n) (L + 1/2 - Δ/(2α)) pdmExtWaveOne n α L ω r`. -/
theorem pdmExtNormConstOne_mul_pdmExtWave_typeI_one {α : ℝ} (hα : 0 < α) (n : ℕ) (L ω r : ℝ)
    (hc : L + 1 / 2 ≠ ptDelta α ω / (2 * α)) :
    pdmExtNormConstOne n α L ω * pdmExtWave .typeI 1 n α L ω r =
      (-2 * pdmNormConst α L ω 0 * (ptDelta α ω / (2 * α) + (n : ℝ)) *
        (L + 1 / 2 - ptDelta α ω / (2 * α))) *
        pdmExtWaveOne n α L ω r := by
  have hf_pos : 0 < deformingFn α r := deformingFn_pos hα r
  have hf_ne : deformingFn α r ≠ 0 := hf_pos.ne'
  have hrpow :
      deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
          deformingFn α r =
        deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 1 / 2 + ptDelta α ω / (2 * α))) := by
    conv_lhs => rhs; rw [← Real.rpow_one (deformingFn α r)]
    rw [← Real.rpow_add hf_pos]
    congr 1; ring
  have hQ :
      (pdmXmJacobiPoly .typeI 1 n α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) =
        -((ptDelta α ω / (2 * α) + (n : ℝ)) * (L + 1 / 2 - ptDelta α ω / (2 * α))) *
          (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
            ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := by
    have h1 : ptParamA L = L + 1 / 2 + 1 / 2 := by rw [ptParamA_def]; ring
    have h2 : ptParamB α ω = ptDelta α ω / (2 * α) + 1 / 2 := by
      rw [ptParamB_def]; field_simp [hα.ne']; ring
    rw [pdmXmJacobiPoly_def, h1, h2, x1JacobiPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
    have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
    have hc1 : ptDelta α ω / (2 * α) + (n : ℝ) ≠ 0 := by positivity
    set Q := (xmJacobiPoly .typeI 1 n (L + 1 / 2 + 1 / 2)
      (ptDelta α ω / (2 * α) + 1 / 2)).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2))
    have hc2 : α * (2 * L + 1) - ptDelta α ω ≠ 0 := by
      intro h0; apply hc; field_simp [hα.ne']; linarith
    field_simp [hc1]
  rw [pdmExtWave_def, pdmExtWaveOne_def, pdmWavefunction_def]
  dsimp only
  rw [pdmDenomPoly_one_typeI_eval hα L ω r, hQ]
  simp only [Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one]
  calc
    pdmExtNormConstOne n α L ω *
        (pdmNormConst α L ω 0 * r ^ (L + 1) *
            deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) /
          ((ptDelta α ω * r ^ 2 + 2 * L + 1) / (2 * (1 + α * r ^ 2))) *
        (-((ptDelta α ω / (2 * α) + (n : ℝ)) * (L + 1 / 2 - ptDelta α ω / (2 * α))) *
          (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
            ((1 - α * r ^ 2) / (1 + α * r ^ 2))))
      = (-2 * pdmNormConst α L ω 0 * (ptDelta α ω / (2 * α) + (n : ℝ)) *
          (L + 1 / 2 - ptDelta α ω / (2 * α))) *
          (pdmExtNormConstOne n α L ω *
            (r ^ (L + 1) *
                (deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
                  deformingFn α r) /
              (2 * L + 1 + ptDelta α ω * r ^ 2)) *
            (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
              ((1 - α * r ^ 2) / (1 + α * r ^ 2))) := by
        rw [deformingFn_def]
        by_cases hd : 2 * L + 1 + ptDelta α ω * r ^ 2 = 0
        · have hd' : ptDelta α ω * r ^ 2 + 2 * L + 1 = 0 := by linarith
          simp [hd, hd']
        · have hd' : ptDelta α ω * r ^ 2 + 2 * L + 1 ≠ 0 := by intro h; exact hd (by linarith)
          field_simp [hf_ne, hd, hd']; ring
    _ = (-2 * pdmNormConst α L ω 0 * (ptDelta α ω / (2 * α) + (n : ℝ)) *
          (L + 1 / 2 - ptDelta α ω / (2 * α))) *
          (pdmExtNormConstOne n α L ω *
            (r ^ (L + 1) *
                deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 1 / 2 + ptDelta α ω / (2 * α))) /
              (2 * L + 1 + ptDelta α ω * r ^ 2)) *
            (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
              ((1 - α * r ^ 2) / (1 + α * r ^ 2))) := by
        rw [hrpow]

/-- **Explicit `m = 1` Type I extended wavefunction reduction**:
when `𝒩_{n, L, ω}^{(ext)} ≠ 0` and `L + 1/2 ≠ Δ/(2α)`, `ψ_n^{(ext)}(r; L, ω)` is an
`r`-independent scalar multiple of `pdmExtWaveOne n α L ω r`. -/
theorem pdmExtWave_typeI_one_eq_pdmExtWaveOne {α : ℝ} (hα : 0 < α) (n : ℕ) (L ω r : ℝ)
    (hc : L + 1 / 2 ≠ ptDelta α ω / (2 * α))
    (hN : pdmExtNormConstOne n α L ω ≠ 0) :
    pdmExtWave .typeI 1 n α L ω r =
      ((-2 * pdmNormConst α L ω 0 * (ptDelta α ω / (2 * α) + (n : ℝ)) *
        (L + 1 / 2 - ptDelta α ω / (2 * α))) / pdmExtNormConstOne n α L ω) *
        pdmExtWaveOne n α L ω r := by
  have h := pdmExtNormConstOne_mul_pdmExtWave_typeI_one hα n L ω r hc
  field_simp [hN] at h ⊢
  linarith

/-- **Deformed radial Schrödinger eigenvalue equation for `pdmExtWaveOne`**: for `α > 0`, `L +
1/2 > 0`, `L + 1/2 ≠ Δ/(2α)`, `r > 0`, and
`2L + 1 + Δ r^2 ≠ 0`, `pdmExtWaveOne n α L ω` solves the `m = 1` Type I deformed radial
Schrödinger equation with eigenvalue `E_n^{(ext)}(L, ω)`. -/
theorem deformedOscillatorOp_pdmExtWaveOne {α r L : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hL : 0 < L + 1 / 2) (ω : ℝ)
    (hc : L + 1 / 2 ≠ ptDelta α ω / (2 * α))
    (hdenom : 2 * L + 1 + ptDelta α ω * r ^ 2 ≠ 0) (n : ℕ) :
    deformedKineticOp α (pdmExtWaveOne n α L ω) r +
        pdmExtPotential .typeI 1 α L ω r * pdmExtWaveOne n α L ω r =
      pdmExtEigenvalue .typeI α L ω n * pdmExtWaveOne n α L ω r := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hD_div : 0 < ptDelta α ω / (2 * α) := div_pos hD (by positivity)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnorm0_pos : 0 < pdmNormConst α L ω 0 := by
    rw [pdmNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
    exact Real.sqrt_pos.mpr (div_pos
      (mul_pos (mul_pos (by positivity) (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))))
  have hN_pos : 0 < pdmExtNormConstOne n α L ω := by
    rw [pdmExtNormConstOne_def]
    have hsq : 0 < (L + 1 / 2 - ptDelta α ω / (2 * α)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
    exact Real.sqrt_pos.mpr (div_pos
      (mul_pos
        (mul_pos
          (mul_pos (mul_pos (by positivity) hsq) (by linarith))
          (Nat.cast_pos.mpr (Nat.factorial_pos n)))
        (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos
        (mul_pos (mul_pos (by linarith) (by positivity))
          (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by positivity))))
  set c := -2 * pdmNormConst α L ω 0 * (ptDelta α ω / (2 * α) + (n : ℝ)) *
    (L + 1 / 2 - ptDelta α ω / (2 * α))
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hnorm0_pos.ne') (by positivity))
      (sub_ne_zero.mpr hc)
  let κ := pdmExtNormConstOne n α L ω / c
  have hfn : pdmExtWaveOne n α L ω = fun s ↦ κ * pdmExtWave .typeI 1 n α L ω s := by
    ext s
    have h := pdmExtNormConstOne_mul_pdmExtWave_typeI_one hα n L ω s hc
    dsimp [κ]
    rw [div_mul_eq_mul_div, eq_div_iff hc_ne]
    linear_combination -h
  have hp : (pdmDenomPoly .typeI 1 α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0 := by
    rw [pdmDenomPoly_one_typeI_eval hα L ω r]
    have hf : 2 * (1 + α * r ^ 2) ≠ 0 := by positivity
    refine div_ne_zero ?_ hf
    intro h0; exact hdenom (by linarith)
  have heig := deformedOscillatorOp_pdmExtWave .typeI 1 n hα hr (by linarith) ω hp
  have hkin : deformedKineticOp α (pdmExtWaveOne n α L ω) r =
      κ * deformedKineticOp α (pdmExtWave .typeI 1 n α L ω) r := by
    rw [hfn]
    simp only [deformedKineticOp_def]
    have hd1 : deriv (fun t ↦ Real.sqrt (deformingFn α t) *
          (κ * pdmExtWave .typeI 1 n α L ω t)) =
        fun t ↦ κ * deriv (fun t' ↦ Real.sqrt (deformingFn α t') *
          pdmExtWave .typeI 1 n α L ω t') t := by
      ext t
      have hrew : (fun t' ↦ Real.sqrt (deformingFn α t') * (κ * pdmExtWave .typeI 1 n α L ω t')) =
          fun t' ↦ κ * (Real.sqrt (deformingFn α t') * pdmExtWave .typeI 1 n α L ω t') := by
        ext t'; ring
      rw [hrew, deriv_const_mul_field κ]
    rw [hd1]
    have hd2 : deriv (fun s ↦ deformingFn α s *
          (κ * deriv (fun t' ↦ Real.sqrt (deformingFn α t') *
            pdmExtWave .typeI 1 n α L ω t') s)) r =
        κ * deriv (fun s ↦ deformingFn α s *
          deriv (fun t' ↦ Real.sqrt (deformingFn α t') *
            pdmExtWave .typeI 1 n α L ω t') s) r := by
      have hrew : (fun s ↦ deformingFn α s *
            (κ * deriv (fun t' ↦ Real.sqrt (deformingFn α t') *
              pdmExtWave .typeI 1 n α L ω t') s)) =
          fun s ↦ κ * (deformingFn α s *
            deriv (fun t' ↦ Real.sqrt (deformingFn α t') *
              pdmExtWave .typeI 1 n α L ω t') s) := by
        ext s; ring
      rw [hrew, deriv_const_mul_field κ]
    rw [hd2]; ring
  rw [hkin, hfn]
  dsimp only
  linear_combination κ * heig

/-- **Explicit `n = 0` (`\hat{P}_1`) formula** (`\label{eq:psi-ext-3}`a):
`\hat{P}_1^{(L + 1/2, Δ/(2α))}(t) =`
`-(2L + 3 + (Δ + 2α) r^2) / (2 (L + 1/2 - Δ/(2α)) (1 + α r^2))`. -/
theorem x1JacobiPoly_one_eval {α : ℝ} (hα : 0 < α) (L ω r : ℝ) :
    (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) 0).eval
        ((1 - α * r ^ 2) / (1 + α * r ^ 2)) =
      -(1 / (2 * (L + 1 / 2 - ptDelta α ω / (2 * α)) * (1 + α * r ^ 2))) *
        (2 * L + 3 + (ptDelta α ω + 2 * α) * r ^ 2) := by
  have hD := (ptDelta_pos_of_alpha_ne_zero hα.ne' ω).ne'
  have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
  simp only [x1JacobiPoly_def, xmJacobiPoly_def, ptDenomPoly_def, Nat.one_ne_zero, ↓reduceIte,
    Nat.sub_self, Nat.cast_zero, add_zero, Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_zero]
  field_simp [hα.ne', hD, hf]; ring

private lemma jacobiPoly_two_eval_susy (α β x : ℝ) :
    (Polynomial.jacobiPoly ℝ α β 2).eval x =
      (1 / 2 : ℝ) * (α + 1) * (α + 2) +
        (α + 2) * (α + β + 3) * ((x - 1) / 2) +
        (1 / 2 : ℝ) * (α + β + 3) * (α + β + 4) * ((x - 1) / 2) ^ 2 := by
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Ring.choose_zero_right, Ring.choose_one_right,
    pow_zero, pow_one, mul_one, one_mul, add_zero]
  have hc2 : ∀ z : ℝ, Ring.choose z 2 = z * (z - 1) / 2 := fun z ↦ by
    have h := Ring.choose_smul_choose z (show 1 ≤ 2 by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_one, Nat.reduceSub,
      Nat.cast_ofNat, Ring.choose_one_right] at h
    linarith
  rw [hc2 (α + 2), hc2 (2 + α + β + 2)]
  ring

/-- **Explicit `n = 1` (`\hat{P}_2`) formula** (`\label{eq:psi-ext-3}`b):
`\hat{P}_2^{(L + 1/2, Δ/(2α))}(t) =`
`-((2L + 1)(2L + 5) - Δ(Δ + 4α) r^4) / (4 (L + 1/2 - Δ/(2α)) (1 + α r^2)^2)`. -/
theorem x1JacobiPoly_two_eval {α : ℝ} (hα : 0 < α) (L ω r : ℝ) :
    (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) 1).eval
        ((1 - α * r ^ 2) / (1 + α * r ^ 2)) =
      -(1 / (4 * (L + 1 / 2 - ptDelta α ω / (2 * α)) * (1 + α * r ^ 2) ^ 2)) *
        ((2 * L + 1) * (2 * L + 5) - ptDelta α ω * (ptDelta α ω + 4 * α) * r ^ 4) := by
  have hD : ptDelta α ω + 2 * α ≠ 0 := by
    have := ptDelta_pos_of_alpha_ne_zero hα.ne' ω; linarith
  have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
  simp only [x1JacobiPoly_def, xmJacobiPoly_def, ptDenomPoly_def, Nat.one_ne_zero, ↓reduceIte,
    Nat.sub_self, Nat.cast_one, Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  field_simp [hα.ne', hD, hf]; ring

/-- **Explicit `n = 2` (`\hat{P}_3`) formula** (`\label{eq:psi-ext-3}`c):
`\hat{P}_3^{(L + 1/2, Δ/(2α))}(t)` expanded in even powers `r^0, r^2, r^4, r^6`. -/
theorem x1JacobiPoly_three_eval {α : ℝ} (hα : 0 < α) (L ω r : ℝ) :
    (x1JacobiPoly (L + 1 / 2) (ptDelta α ω / (2 * α)) 2).eval
        ((1 - α * r ^ 2) / (1 + α * r ^ 2)) =
      -(1 / (16 * (L + 1 / 2 - ptDelta α ω / (2 * α)) * (1 + α * r ^ 2) ^ 3)) *
        ((2 * L + 1) * (2 * L + 3) * (2 * L + 7) -
          (2 * L + 1) * (2 * L + 7) * (ptDelta α ω + 6 * α) * r ^ 2 -
          (2 * L + 7) * ptDelta α ω * (ptDelta α ω + 6 * α) * r ^ 4 +
          ptDelta α ω * (ptDelta α ω + 2 * α) * (ptDelta α ω + 6 * α) * r ^ 6) := by
  have hD : 0 < ptDelta α ω := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have h1 : ptDelta α ω / (2 * α) + 2 ≠ 0 := by positivity
  have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
  have h2ne : (2 : ℕ) ≠ 0 := by decide
  simp only [x1JacobiPoly_def, xmJacobiPoly_def, ptDenomPoly_def, Nat.one_ne_zero, h2ne,
    ↓reduceIte, Nat.sub_self, Nat.reduceSub, Nat.cast_ofNat, Polynomial.jacobiPoly_zero,
    Polynomial.jacobiPoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    jacobiPoly_two_eval_susy]
  field_simp [hα.ne', h1, hf]; ring

private lemma ptDelta_benchmark : ptDelta (1 / Real.sqrt 3) 1 = 2 / Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [ptDelta_def]
  have harg : (1 : ℝ) ^ 2 + (1 / Real.sqrt 3) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
    nlinarith [hsq3]
  rw [harg, Real.sqrt_sq (by positivity)]

/-- **Benchmark ground-state energy** (Section 3.4, line 969):
for `L = ω = 1` and `α = 1 / √3`, `E_0^{(1/√3)}(1, 1) = 19 / (2 √3)`. -/
theorem pdmExtEigenvalue_benchmark_zero :
    pdmExtEigenvalue .typeI (1 / Real.sqrt 3) 1 1 0 = 19 / (2 * Real.sqrt 3) := by
  rw [pdmExtEigenvalue_def, ptDelta_benchmark]
  push_cast; ring

/-- **Benchmark first excited-state energy** (Section 3.4, line 969):
for `L = ω = 1` and `α = 1 / √3`, `E_1^{(1/√3)}(1, 1) = 55 / (2 √3)`. -/
theorem pdmExtEigenvalue_benchmark_one :
    pdmExtEigenvalue .typeI (1 / Real.sqrt 3) 1 1 1 = 55 / (2 * Real.sqrt 3) := by
  rw [pdmExtEigenvalue_def, ptDelta_benchmark]
  push_cast; ring

/-- **Benchmark second excited-state energy** (Section 3.4, line 969):
for `L = ω = 1` and `α = 1 / √3`, `E_2^{(1/√3)}(1, 1) = 107 / (2 √3)`. -/
theorem pdmExtEigenvalue_benchmark_two :
    pdmExtEigenvalue .typeI (1 / Real.sqrt 3) 1 1 2 = 107 / (2 * Real.sqrt 3) := by
  rw [pdmExtEigenvalue_def, ptDelta_benchmark]
  push_cast; ring

end Papers.arxiv_2512_16510
