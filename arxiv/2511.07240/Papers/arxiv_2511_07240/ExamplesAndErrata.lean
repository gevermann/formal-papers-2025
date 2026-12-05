module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Masyutka, Mikhail Moklyachuk,
   Maria Sidei, "Interpolation Problem for Multidimensional Stationary Processes with Missing
   Observations", arXiv:2511.07240, https://arxiv.org/abs/2511.07240. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07240.MinimaxGeneral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Non-Vacuity Witnesses and Source TeX Counterexamples

Explicit positive-definite rational spectral density witnesses verifying joint satisfiability of
the hypotheses of the main theorems, together with counterexamples demonstrating the exact
typographical and mathematical discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `lorentzScalarDensity`, `lorentzPosDefSpectralDensity`: $1 \times 1$ Lorentzian spectral
  density $F(\lambda) = \frac{c}{\lambda^2 + 1} I_1$ ($c > 0$) satisfying `IsPosDefSpectralDensity`
  with exact normalized trace integral
  $\frac{1}{2\pi}\int_{-\infty}^\infty \mathrm{Re}\,\mathrm{Tr}\,F(\lambda)\,d\lambda
  = \frac{c}{2}$.
* `nonvacuity_joint_witness`: joint satisfiability witness on genuine positive-definite
  spectral densities for `IsPosDefSpectralDensity`, pointwise invertibility of $F + G$, and
  membership in `classD0_1`.
* `hermitianWeight2`, `lorentzMatrix2Density`, `nonvacuity_hermitian_matrix2_witness`: $2 \times 2$
  witness with a non-real complex Hermitian weight matrix $B_1$ (`B1.IsHermitian`, `¬ B1.IsSymm`)
  and $2 \times 2$ positive-definite Lorentzian spectral densities in `classD0_3`.
* `erratum_section3_right_factor_counterexample`: counterexample to the right factor
  $((A_s(\lambda))^\top G^0(\lambda) - (C_s^0(\lambda))^\top)^*$ in Section 3 (line 419).
* `erratum_eq_4_2_slackness_counterexample`: counterexample to the slackness condition
  $\mathrm{Tr}\,F^0(\lambda) > (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda)$ in `\label{eq_4_2}`.
* `erratum_eq_4_8_matrix_complementarity_counterexample`: counterexample to strict matrix
  inequality complementarity $\Gamma(\lambda) = 0$ if $G^0(\lambda) > (1-\varepsilon)G_1(\lambda)$
  for $T \ge 2$ in `\label{eq_4_8}`.
* `erratum_cor_4_1_B2_counterexample`: counterexample to the $B_2^\top$ factor in Corollary 4.1
  for class $D_0^3$.
* `erratum_cor_5_1_copy_paste_counterexample`: counterexample to the
  $\beta_k^2(g_{kk}^0(\lambda) - g_{kk}^1(\lambda))$ factor in Corollary 5.1 for ${D_V^U}^2$.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 3 (line 419), Section 4 (`\label{eq_4_2}`, `\label{eq_4_8}`,
Corollary 4.1), and Section 5 (`\label{eq_5_3}`, `\label{eq_5_6}`, `\label{eq_5_9}`,
`\label{eq_5_12}`, Corollaries 5.1 and 5.2).
-/

open MeasureTheory Complex
open scoped ComplexOrder Matrix ComplexConjugate

namespace Papers.arxiv_2511_07240

public section

section NonVacuityWitness

/-- Scalar $1 \times 1$ Lorentzian spectral density $F_c(\lambda) = \frac{c}{\lambda^2 + 1} I_1$. -/
noncomputable def lorentzScalarDensity (c : ℝ) (lam : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  (((c / (lam ^ 2 + 1) : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

lemma lorentzScalarDensity_apply (c lam : ℝ) (i j : Fin 1) :
    lorentzScalarDensity c lam i j =
      if i = j then (((c / (lam ^ 2 + 1) : ℝ) : ℂ)) else 0 := by
  simp [lorentzScalarDensity, Matrix.one_apply]

/-- For $c > 0$, `lorentzScalarDensity c` is a genuine `IsPosDefSpectralDensity` on $\mathbb{R}$
with integrable entries and strictly positive definite values at every frequency $\lambda$. -/
theorem lorentzPosDefSpectralDensity {c : ℝ} (hc : 0 < c) :
    IsPosDefSpectralDensity (lorentzScalarDensity c) where
  posSemidef lam :=
    (Matrix.PosDef.one.smul (div_pos hc (by positivity : (0 : ℝ) < lam ^ 2 + 1))).posSemidef
  integrable i j := by
    fin_cases i; fin_cases j
    simp only [lorentzScalarDensity_apply, ↓reduceIte]
    have hint : Integrable (fun lam : ℝ ↦ c / (lam ^ 2 + 1)) volume := by
      simpa [div_eq_mul_inv, add_comm] using integrable_inv_one_add_sq.const_mul c
    exact Complex.ofRealCLM.integrable_comp hint
  posDef lam :=
    Matrix.PosDef.one.smul
      (by exact_mod_cast div_pos hc (by positivity : (0 : ℝ) < lam ^ 2 + 1))

/-- Exact normalized trace integral
$\frac{1}{2\pi}\int_{-\infty}^\infty \mathrm{Re}\,\mathrm{Tr}\,F_c(\lambda)\,d\lambda
= \frac{c}{2}$. -/
theorem lorentzScalarDensity_normalized_trace (c : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (lorentzScalarDensity c lam)).re =
      c / 2 := by
  have hint_real : ∫ lam : ℝ, c / (lam ^ 2 + 1) = c * Real.pi := by
    have h1 : (fun lam : ℝ ↦ c / (lam ^ 2 + 1)) = fun lam : ℝ ↦ c * (1 + lam ^ 2)⁻¹ := by
      ext lam; ring
    rw [h1, integral_const_mul, integral_univ_inv_one_add_sq]
  have htr : (∫ lam : ℝ, (Matrix.trace (lorentzScalarDensity c lam)).re) =
      ∫ lam : ℝ, c / (lam ^ 2 + 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, lorentzScalarDensity_apply,
      ↓reduceIte, Complex.ofReal_re]
  rw [htr, hint_real]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Joint non-vacuity witness: for $c_F = 2, c_G = 4$, both `lorentzScalarDensity 2` and
`lorentzScalarDensity 4` are positive-definite spectral densities, their sum is invertible at every
frequency, and `lorentzScalarDensity 2` belongs to `classD0_1` with parameter $p = 1$. -/
theorem nonvacuity_joint_witness :
    IsPosDefSpectralDensity (lorentzScalarDensity 2) ∧
      IsPosDefSpectralDensity (lorentzScalarDensity 4) ∧
      (∀ lam : ℝ, IsUnit (lorentzScalarDensity 2 lam + lorentzScalarDensity 4 lam)) ∧
      lorentzScalarDensity 2 ∈ classD0_1 (1 : ℝ) := by
  have hF := lorentzPosDefSpectralDensity (by norm_num : (0 : ℝ) < 2)
  have hG := lorentzPosDefSpectralDensity (by norm_num : (0 : ℝ) < 4)
  refine ⟨hF, hG, fun lam ↦ ((hF.posDef lam).add_posSemidef (hG.posSemidef lam)).isUnit, ?_⟩
  rw [mem_classD0_1_iff]
  refine ⟨hF.toIsSpectralDensityMatrix, ?_⟩
  rw [lorentzScalarDensity_normalized_trace 2]
  norm_num

/-- Non-real complex Hermitian $2 \times 2$ weight matrix
$B_1 = \begin{pmatrix} 2 & i \\ -i & 2 \end{pmatrix}$ (`B1.IsHermitian` and `¬ B1.IsSymm`). -/
def hermitianWeight2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else if i = 0 then Complex.I else -Complex.I

/-- $2 \times 2$ Lorentzian spectral density $F_c(\lambda) = \frac{c}{\lambda^2 + 1} I_2$. -/
noncomputable def lorentzMatrix2Density (c : ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((c / (lam ^ 2 + 1) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

lemma lorentzMatrix2Density_apply (c lam : ℝ) (i j : Fin 2) :
    lorentzMatrix2Density c lam i j =
      if i = j then (((c / (lam ^ 2 + 1) : ℝ) : ℂ)) else 0 := by
  simp [lorentzMatrix2Density, Matrix.one_apply]

/-- Non-vacuity witness in dimension $T = 2$ with a genuinely non-real complex Hermitian weight
matrix $B_1$ (`B1.IsHermitian`, `¬ B1.IsSymm`), confirming
`lorentzMatrix2Density 1 ∈ classD0_3 B1 2` and
$\mathrm{Re}\,\mathrm{Tr}(B_1^\top F(\lambda)) = \mathrm{Re}\,\langle B_1, F(\lambda) \rangle$. -/
theorem nonvacuity_hermitian_matrix2_witness :
    hermitianWeight2.IsHermitian ∧ ¬ hermitianWeight2.IsSymm ∧
      IsPosDefSpectralDensity (lorentzMatrix2Density 1) ∧
      lorentzMatrix2Density 1 ∈ classD0_3 hermitianWeight2 (2 : ℝ) ∧
      ∀ lam : ℝ,
        (Matrix.trace (hermitianWeight2ᵀ * lorentzMatrix2Density 1 lam)).re =
          (hsInner hermitianWeight2 (lorentzMatrix2Density 1 lam)).re := by
  have hHerm : hermitianWeight2.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermitianWeight2]
  have hNotSymm : ¬ hermitianWeight2.IsSymm := by
    intro hsymm
    have h01 := congrArg Complex.im (congrFun (congrFun hsymm.eq 0) 1)
    simp [hermitianWeight2] at h01
    norm_num at h01
  have hF : IsPosDefSpectralDensity (lorentzMatrix2Density 1) :=
    { posSemidef := fun lam ↦
        (Matrix.PosDef.one.smul
          (div_pos zero_lt_one (by positivity : (0 : ℝ) < lam ^ 2 + 1))).posSemidef
      integrable := fun i j ↦ by
        have hint : Integrable (fun lam : ℝ ↦ (1 : ℝ) / (lam ^ 2 + 1)) volume := by
          simpa [div_eq_mul_inv, add_comm] using integrable_inv_one_add_sq
        fin_cases i <;> fin_cases j
        · simp only [lorentzMatrix2Density_apply, ↓reduceIte]
          exact Complex.ofRealCLM.integrable_comp hint
        · simp [lorentzMatrix2Density_apply]
        · simp [lorentzMatrix2Density_apply]
        · simp only [lorentzMatrix2Density_apply, ↓reduceIte]
          exact Complex.ofRealCLM.integrable_comp hint
      posDef := fun lam ↦
        Matrix.PosDef.one.smul
          (by exact_mod_cast div_pos zero_lt_one (by positivity : (0 : ℝ) < lam ^ 2 + 1)) }
  have hmem : lorentzMatrix2Density 1 ∈ classD0_3 hermitianWeight2 (2 : ℝ) := by
    rw [mem_classD0_3_iff]
    refine ⟨hF.toIsSpectralDensityMatrix, ?_⟩
    have hhs : (fun lam : ℝ ↦ (hsInner hermitianWeight2 (lorentzMatrix2Density 1 lam)).re) =
        fun lam : ℝ ↦ 4 * (1 + lam ^ 2)⁻¹ := by
      ext lam
      simp only [hsInner_apply, Fin.sum_univ_two, hermitianWeight2, lorentzMatrix2Density_apply,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_add]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero,
        div_eq_mul_inv, one_mul, add_comm]
      ring
    rw [hhs, integral_const_mul, integral_univ_inv_one_add_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  refine ⟨hHerm, hNotSymm, hF, hmem, fun _ ↦ trace_transpose_mul_re_eq_hsInner_re⟩

end NonVacuityWitness

section ErrataCounterexamples

/-- **Erratum 1 counterexample (Section 3, line 419)**:
In the second term of $\Delta(h(F^0, G^0); F, G)$, the printed TeX writes
$((A_s(\lambda))^\top G^0(\lambda) - (C_s^0(\lambda))^\top)^*$ instead of
$((A_s(\lambda))^\top F^0(\lambda) - (C_s^0(\lambda))^\top)^*$ on the right.
For $1 \times 1$ $F^0 = 2 I_1$, $G^0 = 3 I_1$, $G = I_1$, $A_s = (1)$, $C_s^0 = (0)$, the true
integrand evaluates to $4/25$ whereas the printed expression evaluates to $6/25$. -/
theorem erratum_section3_right_factor_counterexample :
    let F0 : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    let G0 : Matrix (Fin 1) (Fin 1) ℂ := (3 : ℂ) • 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let As : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Cs0 : Matrix (Fin 1) (Fin 1) ℂ := 0
    let trueIntegrand :=
      (Asᵀ * F0 - Cs0ᵀ) * (F0 + G0)⁻¹ * G * (F0 + G0)⁻¹ * star (Asᵀ * F0 - Cs0ᵀ)
    let printedIntegrand :=
      (Asᵀ * F0 - Cs0ᵀ) * (F0 + G0)⁻¹ * G * (F0 + G0)⁻¹ * star (Asᵀ * G0 - Cs0ᵀ)
    trueIntegrand 0 0 = (4 / 25 : ℂ) ∧ printedIntegrand 0 0 = (6 / 25 : ℂ) ∧
      trueIntegrand ≠ printedIntegrand := by
  intro F0 G0 G As Cs0 trueIntegrand printedIntegrand
  have hFG : (F0 + G0)⁻¹ = ((5 : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [F0, G0, Matrix.mul_apply]
    norm_num
  have h1 : trueIntegrand 0 0 = (4 / 25 : ℂ) := by
    simp only [trueIntegrand, hFG, F0, G0, G, As, Cs0, Matrix.transpose_one,
      Matrix.transpose_zero, sub_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, star_smul,
      star_one, star_ofNat]
    norm_num
  have h2 : printedIntegrand 0 0 = (6 / 25 : ℂ) := by
    simp only [printedIntegrand, hFG, F0, G0, G, As, Cs0, Matrix.transpose_one,
      Matrix.transpose_zero, sub_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, star_smul,
      star_one, star_ofNat]
    norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [h1, h2] at h00
  norm_num at h00

/-- **Erratum 2 counterexample (Section 4, `\label{eq_4_2}`, line 492)**:
The slackness condition states $\gamma(\lambda) = 0$ if
$\mathrm{Tr}\,F^0(\lambda) > (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda)$, writing $F^0$ instead of
$G^0$. With $\varepsilon = 1/2$, $G_1 = I_1$, $G^0 = \frac{1}{2} I_1 = (1-\varepsilon)G_1$ (active
lower bound requiring $\gamma = -1 < 0$ for $\beta^2 = 13/9$), and $F^0 = I_1$, we have
$\mathrm{Tr}\,F^0 > (1-\varepsilon)\mathrm{Tr}\,G_1$, so the printed rule forces $\gamma = 0$ and
violates the stationarity equation. -/
theorem erratum_eq_4_2_slackness_counterexample :
    ∃ (ε : ℝ) (F0 G0 G1 : Matrix (Fin 1) (Fin 1) ℂ) (βsq γ : ℝ),
      0 < ε ∧ ε < 1 ∧
      (Matrix.trace G0).re = (1 - ε) * (Matrix.trace G1).re ∧
      (Matrix.trace F0).re > (1 - ε) * (Matrix.trace G1).re ∧
      γ ≤ 0 ∧
      (1 : ℂ) = (((βsq + γ : ℝ) : ℂ)) * ((F0 + G0) ^ 2) 0 0 ∧
      (1 : ℂ) ≠ (((βsq + 0 : ℝ) : ℂ)) * ((F0 + G0) ^ 2) 0 0 := by
  refine ⟨1 / 2, 1, ((1 / 2 : ℂ)) • 1, 1, 13 / 9, -1,
    by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · simp [Matrix.trace]
    norm_num
  · simp [Matrix.trace]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, sq,
      Matrix.mul_apply, Fin.sum_univ_one]
    norm_num
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, sq,
      Matrix.mul_apply, Fin.sum_univ_one]
    norm_num

/-- **Erratum 3 counterexample (Section 4, `\label{eq_4_8}`, line 548)**:
For $T \ge 2$, complementary slackness for $G^0(\lambda) \ge (1-\varepsilon)G_1(\lambda)$ is
$\mathrm{Tr}(\Gamma(\lambda)(G^0(\lambda) - (1-\varepsilon)G_1(\lambda))) = 0$, not
"$\Gamma(\lambda) = 0$ if $G^0(\lambda) > (1-\varepsilon)G_1(\lambda)$". Taking $2 \times 2$
diagonal matrices $G^0 - (1-\varepsilon)G_1 = \mathrm{diag}(1, 0) \ge 0$ (nonzero) and
$\Gamma = \mathrm{diag}(0, -1) \le 0$ gives zero trace product while $\Gamma \ne 0$. -/
theorem erratum_eq_4_8_matrix_complementarity_counterexample :
    ∃ (slack Γ : Matrix (Fin 2) (Fin 2) ℂ),
      slack.PosSemidef ∧ slack ≠ 0 ∧
      (-Γ).PosSemidef ∧
      Matrix.trace (Γ * slack) = 0 ∧
      Γ ≠ 0 := by
  let slack : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let Γ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, -1]
  refine ⟨slack, Γ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [slack] at h00
  · have hneg : -Γ = Matrix.diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
    rw [hneg, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · simp [slack, Γ, Matrix.trace, Fin.sum_univ_two]
  · intro h0
    have h11 := congrFun (congrFun h0 1) 1
    simp [Γ] at h11

/-- **Erratum 4 counterexample (Section 4, Corollary 4.1, line 573)**:
For class $D_0^3$ (which depends only on $B_1$), eq. (573) prints $B_2^\top$ instead of
$B_1^\top$. With $F^0 = I_1$, $B_1 = I_1$, $B_2 = 2 I_1$, $C_s^0 = (1)$, $\alpha^2 = 1$, the true
equation holds ($1 = 1$) whereas the printed equation gives $1 = 2$. -/
theorem erratum_cor_4_1_B2_counterexample :
    let F0 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B1 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B2 : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    (F0 * B1ᵀ * F0) 0 0 = (1 : ℂ) ∧ (F0 * B2ᵀ * F0) 0 0 = (2 : ℂ) ∧
      F0 * B1ᵀ * F0 ≠ F0 * B2ᵀ * F0 := by
  intro F0 B1 B2
  have h1 : (F0 * B1ᵀ * F0) 0 0 = (1 : ℂ) := by
    simp [F0, B1, Matrix.mul_apply]
  have h2 : (F0 * B2ᵀ * F0) 0 0 = (2 : ℂ) := by
    simp [F0, B2, Matrix.mul_apply]
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [h1, h2] at h00
  norm_num at h00

/-- **Erratum 5 counterexample (Section 5, Corollary 5.1, line 722)**:
For noiseless class ${D_V^U}^2$, eq. (722) prints
$F^0\{\beta_k^2(g_{kk}^0 - g_{kk}^1)\delta_{kl}\}F^0$ instead of
$F^0\{(\alpha_k^2 + \gamma_{1k} + \gamma_{2k})\delta_{kl}\}F^0$. When $g_{00}^0 = g_{00}^1 = 1$,
$F^0 = I_1$, and $\alpha_0^2 = 1, \gamma_{10} = \gamma_{20} = 0$, the true RHS equals $1$ whereas
the printed RHS equals $0$ for every $\beta_0 \in \mathbb{R}$. -/
theorem erratum_cor_5_1_copy_paste_counterexample (β0 : ℝ) :
    let F0 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let g00_0 : ℂ := 1
    let g00_1 : ℂ := 1
    let trueDiag : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal ![((1 + 0 + 0 : ℝ) : ℂ)]
    let printedDiag : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.diagonal ![((β0 ^ 2 : ℝ) : ℂ) * (g00_0 - g00_1)]
    (F0 * trueDiag * F0) 0 0 = (1 : ℂ) ∧ (F0 * printedDiag * F0) 0 0 = (0 : ℂ) := by
  intro F0 g00_0 g00_1 trueDiag printedDiag
  constructor
  · simp [F0, trueDiag, Matrix.mul_apply]
  · simp [F0, printedDiag, g00_0, g00_1, Matrix.mul_apply]

end ErrataCounterexamples

end

end Papers.arxiv_2511_07240
