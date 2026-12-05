module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Lapo, Samuele Mosso,
   J. Nathan Kutz, "Phasor notation of Dynamic Mode Decomposition",
   arXiv:2509.03183 (v1), https://arxiv.org/abs/2509.03183v1.
   Original paper copyright (c) 2025 Karl Lapo, Samuele Mosso, J. Nathan Kutz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2509_03183.PhasorNotation

/-!
# Uniscale Toy Model for Phasor-Notation Dynamic Mode Decomposition

Analytical formalization of Section 3 of Karl Lapo,
Samuele Mosso, and J. Nathan Kutz, *Phasor notation of Dynamic Mode Decomposition*
(`arXiv:2509.03183v1`), proved under standard Lean axioms in `namespace Papers.arxiv_2509_03183`
using canonical `Real.sech` from `PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`.

We define the two spatially non-stationary spatiotemporal benchmark components `uniscaleF1` and
`uniscaleF2`, their sum `uniscaleSignal`, and their target spatial amplitude envelopes
`uniscaleSpatialPattern1` and `uniscaleSpatialPattern2`. We construct the exact rank-4 strict
conjugate-pair Dynamic Mode Decomposition (DMD) realization `uniscaleModes` from `uniscaleMode1`
and `uniscaleMode2`, prove exact modewise and full-rank reconstructions in both complex and phasor
notation, establish exact recovery of $\hat{f}_1$ and $\hat{f}_2$ via $2 b |\boldsymbol{\phi}|$
in contrast to the classical real-part expression $2 b \boldsymbol{\phi}^R$ (quantifying both the
low-spatial-frequency approximation on $[-5, 5]$ for $f_1$ and the spurious interior zeros and
sign inversions on $[-5, 5]$ for $f_2$), prove absorption of the $\tanh x$ sign flip into the
spatiotemporal waveform $\boldsymbol{\mathcal{W}}$, and characterize the exact times at which
$\boldsymbol{\mathcal{W}}_2$ alternates between spatial evenness and spatial oddness.

## Main declarations

- **Uniscale benchmark signals and spatial patterns**: `uniscaleF1`, `uniscaleF2`,
  `uniscaleSignal`, `uniscaleSpatialPattern1`, `uniscaleSpatialPattern2`, and positivity/symmetry
  characterizations.
- **Exact conjugate-pair DMD realization and reconstructions**: `uniscaleMode1`, `uniscaleMode2`,
  `uniscaleModes`, `uniscaleModes_isConjugatePaired`, `uniscaleModes_injective`,
  `uniscaleMode1_eval_add_conj_eval`, `uniscaleMode2_eval_add_conj_eval`,
  `two_mul_uniscaleMode1_phasorEval`, `two_mul_uniscaleMode2_phasorEval`,
  `uniscaleModes_dmdEval`, `uniscaleModes_dmdPhasorEval`, `uniscaleModes_dmdPhasorEval_eq_signal`.
- **Phasor spatial-pattern recovery vs classical `2 b φ^R` failure**:
  `two_mul_uniscaleMode1_spatialPattern`, `two_mul_uniscaleMode2_spatialPattern`,
  `two_mul_uniscaleMode1_modeRe`, `two_mul_uniscaleMode2_modeRe`,
  `uniscaleMode1_modeRe_bounds_of_mem_Icc`, `two_mul_uniscaleMode1_modeRe_lt_spatialPattern1`,
  `exists_uniscaleMode2_spurious_node`, `exists_uniscaleMode2_spurious_neg_modeRe`.
- **Sign-flip absorption and alternating spatial symmetry/antisymmetry**: `uniscaleMode1_waveform`,
  `uniscaleMode2_waveform_of_pos`, `uniscaleMode2_waveform_of_neg`,
  `uniscaleMode2_waveform_zero_space`, `uniscaleMode2_phaseShift_ne_prescribed`,
  `uniscaleMode2_waveform_even_iff`, `uniscaleMode2_waveform_zero_time_even`,
  `uniscaleMode2_waveform_odd_on_ne_zero_iff`, `uniscaleMode2_waveform_odd_iff`,
  `uniscaleMode2_waveform_five_pi_div_twenty_eight_odd`,
  `uniscaleMode2_waveform_five_pi_div_twenty_eight_not_even`.

## Source correspondence

Anchored to `main_article_arxiv.tex` (`arXiv:2509.03183v1`),
Section 3 (`\label{sect:uniscale-results}`, lines 229–268): benchmark definitions $f_1, f_2$,
$\hat{f}_1, \hat{f}_2$ (lines 232–242); conjugate-pair DMD realization and exact reconstructions
(lines 236, 250); spatial-pattern recovery via $2 b |\boldsymbol{\phi}|$ vs classical
$2 b \boldsymbol{\phi}^R$ (lines 243, 252–254); sign-change absorption and alternating spatial
symmetry/antisymmetry of $\boldsymbol{\mathcal{W}}_2$ (lines 236, 261–266).
-/

public section

namespace Papers.arxiv_2509_03183

/-! ### 1. Uniscale benchmark signals and target spatial patterns -/

/-- First spatiotemporal component
$f_1(x, t) = \mathrm{sech}(x + 3) \cos\left(\frac{23}{10} t + \frac{x}{10}\right)$ of the uniscale
benchmark signal. -/
noncomputable def uniscaleF1 (x t : ℝ) : ℝ :=
  Real.sech (x + 3) * Real.cos ((23 / 10 : ℝ) * t + x / 10)

/-- Definitional unfolding of `uniscaleF1`. -/
theorem uniscaleF1_def (x t : ℝ) :
    uniscaleF1 x t = Real.sech (x + 3) * Real.cos ((23 / 10 : ℝ) * t + x / 10) := by rfl

/-- Second spatiotemporal component
$f_2(x, t) = 2 \, \mathrm{sech}(x) \tanh(x) \sin\left(\frac{14}{5} t + \frac{5}{2} x\right)$ of
the uniscale benchmark signal. -/
noncomputable def uniscaleF2 (x t : ℝ) : ℝ :=
  2 * Real.sech x * Real.tanh x * Real.sin ((14 / 5 : ℝ) * t + (5 / 2 : ℝ) * x)

/-- Definitional unfolding of `uniscaleF2`. -/
theorem uniscaleF2_def (x t : ℝ) :
    uniscaleF2 x t =
      2 * Real.sech x * Real.tanh x * Real.sin ((14 / 5 : ℝ) * t + (5 / 2 : ℝ) * x) := by rfl

/-- Total uniscale benchmark signal $f(x, t) = f_1(x, t) + f_2(x, t)$. -/
noncomputable def uniscaleSignal (x t : ℝ) : ℝ :=
  uniscaleF1 x t + uniscaleF2 x t

/-- Definitional unfolding of `uniscaleSignal`. -/
theorem uniscaleSignal_def (x t : ℝ) :
    uniscaleSignal x t = uniscaleF1 x t + uniscaleF2 x t := by rfl

/-- Target time-invariant spatial amplitude envelope $\hat{f}_1(x) = |\mathrm{sech}(x + 3)|$ of the
first uniscale mode. -/
noncomputable def uniscaleSpatialPattern1 (x : ℝ) : ℝ :=
  |Real.sech (x + 3)|

/-- Definitional unfolding of `uniscaleSpatialPattern1`. -/
theorem uniscaleSpatialPattern1_def (x : ℝ) :
    uniscaleSpatialPattern1 x = |Real.sech (x + 3)| := by rfl

/-- Because $\mathrm{sech}$ is strictly positive, $\hat{f}_1(x) = \mathrm{sech}(x + 3)$. -/
theorem uniscaleSpatialPattern1_eq_sech (x : ℝ) :
    uniscaleSpatialPattern1 x = Real.sech (x + 3) := by
  rw [uniscaleSpatialPattern1_def, abs_of_pos (Real.sech_pos (x + 3))]

/-- The first target spatial pattern $\hat{f}_1(x)$ is strictly positive everywhere on
$\mathbb{R}$. -/
theorem uniscaleSpatialPattern1_pos (x : ℝ) : 0 < uniscaleSpatialPattern1 x := by
  rw [uniscaleSpatialPattern1_eq_sech]
  exact Real.sech_pos (x + 3)

/-- Target time-invariant spatial amplitude envelope
$\hat{f}_2(x) = |2 \, \mathrm{sech}(x) \tanh(x)|$ of the second uniscale mode. -/
noncomputable def uniscaleSpatialPattern2 (x : ℝ) : ℝ :=
  |2 * Real.sech x * Real.tanh x|

/-- Definitional unfolding of `uniscaleSpatialPattern2`. -/
theorem uniscaleSpatialPattern2_def (x : ℝ) :
    uniscaleSpatialPattern2 x = |2 * Real.sech x * Real.tanh x| := by rfl

/-- Factored form $\hat{f}_2(x) = 2 \, \mathrm{sech}(x) |\tanh(x)|$. -/
theorem uniscaleSpatialPattern2_eq_two_mul_sech_mul_abs_tanh (x : ℝ) :
    uniscaleSpatialPattern2 x = 2 * Real.sech x * |Real.tanh x| := by
  rw [uniscaleSpatialPattern2_def, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos (Real.sech_pos x)]

@[simp, grind =]
theorem uniscaleSpatialPattern2_zero : uniscaleSpatialPattern2 0 = 0 := by
  simp [uniscaleSpatialPattern2_def]

@[simp, grind =]
theorem uniscaleSpatialPattern2_neg (x : ℝ) :
    uniscaleSpatialPattern2 (-x) = uniscaleSpatialPattern2 x := by
  simp [uniscaleSpatialPattern2_eq_two_mul_sech_mul_abs_tanh]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)

private lemma tanh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.tanh x < 0 := by
  simpa using tanh_pos_of_pos (neg_pos.mpr hx)

private lemma tanh_eq_zero_iff (x : ℝ) : Real.tanh x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact absurd h (tanh_neg_of_neg hx).ne
  · rfl
  · exact absurd h (tanh_pos_of_pos hx).ne'

/-- The second target spatial pattern $\hat{f}_2(x)$ is strictly positive if and only if
$x \neq 0$. -/
theorem uniscaleSpatialPattern2_pos_iff (x : ℝ) :
    0 < uniscaleSpatialPattern2 x ↔ x ≠ 0 := by
  rw [uniscaleSpatialPattern2_eq_two_mul_sech_mul_abs_tanh]
  have h2s : 0 < 2 * Real.sech x := mul_pos (by positivity) (Real.sech_pos x)
  rw [mul_pos_iff_of_pos_left h2s, abs_pos, ne_eq, tanh_eq_zero_iff]

/-! ### 2. Exact conjugate-pair DMD realization and reconstructions -/

/-- Exact oscillatory DMD mode realizing the positive-frequency branch of $f_1(x, t)$:
$\boldsymbol{\phi}_1(x) = \mathrm{sech}(x + 3) e^{i x / 10}$, $\lambda_1 = \frac{23}{10} i$, and
amplitude $b_1 = \frac{1}{2}$. -/
noncomputable def uniscaleMode1 : DmdMode ℝ where
  spatialMode := fun x ↦ (Real.sech (x + 3) : ℂ) * Complex.exp (Complex.I * (x / 10 : ℂ))
  eigenvalue := (23 / 10 : ℂ) * Complex.I
  amplitude := 1 / 2

/-- Definitional unfolding of `uniscaleMode1`. -/
theorem uniscaleMode1_def :
    uniscaleMode1 =
      ⟨fun x ↦ (Real.sech (x + 3) : ℂ) * Complex.exp (Complex.I * (x / 10 : ℂ)),
        (23 / 10 : ℂ) * Complex.I, 1 / 2⟩ := by rfl

@[simp, grind =]
theorem uniscaleMode1_spatialMode (x : ℝ) :
    uniscaleMode1.spatialMode x =
      (Real.sech (x + 3) : ℂ) * Complex.exp (Complex.I * (x / 10 : ℂ)) := by rfl

@[simp, grind =]
theorem uniscaleMode1_eigenvalue :
    uniscaleMode1.eigenvalue = (23 / 10 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem uniscaleMode1_amplitude : uniscaleMode1.amplitude = 1 / 2 := by rfl

@[simp, grind =]
theorem uniscaleMode1_growthRate : uniscaleMode1.growthRate = 0 := by
  rw [DmdMode.growthRate_def, uniscaleMode1_eigenvalue]
  norm_num

@[simp, grind =]
theorem uniscaleMode1_angularFreq : uniscaleMode1.angularFreq = 23 / 10 := by
  rw [DmdMode.angularFreq_def, uniscaleMode1_eigenvalue]
  norm_num

private lemma uniscaleMode1_spatialMode_eq_trig (x : ℝ) :
    uniscaleMode1.spatialMode x =
      ↑(Real.sech (x + 3) * Real.cos (x / 10)) +
        Complex.I * ↑(Real.sech (x + 3) * Real.sin (x / 10)) := by
  rw [uniscaleMode1_spatialMode]
  have harg : Complex.I * (x / 10 : ℂ) = ↑(x / 10) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_mul]
  ring

/-- Real part $\phi_1^R(x) = \mathrm{sech}(x + 3) \cos(x / 10)$ of the first uniscale DMD mode. -/
theorem uniscaleMode1_modeRe (x : ℝ) :
    uniscaleMode1.modeRe x = Real.sech (x + 3) * Real.cos (x / 10) := by
  rw [DmdMode.modeRe_def, uniscaleMode1_spatialMode_eq_trig]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]

/-- Imaginary part $\phi_1^I(x) = \mathrm{sech}(x + 3) \sin(x / 10)$ of the first uniscale DMD
mode. -/
theorem uniscaleMode1_modeIm (x : ℝ) :
    uniscaleMode1.modeIm x = Real.sech (x + 3) * Real.sin (x / 10) := by
  rw [DmdMode.modeIm_def, uniscaleMode1_spatialMode_eq_trig]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Exact oscillatory DMD mode realizing the positive-frequency branch of $f_2(x, t)$:
$\boldsymbol{\phi}_2(x) = -i \, \mathrm{sech}(x) \tanh(x) e^{i (5 / 2) x}$,
$\lambda_2 = \frac{14}{5} i$, and unit amplitude $b_2 = 1$. -/
noncomputable def uniscaleMode2 : DmdMode ℝ where
  spatialMode := fun x ↦
    -Complex.I * (Real.sech x * Real.tanh x : ℂ) *
      Complex.exp (Complex.I * ((5 / 2 : ℝ) * x : ℂ))
  eigenvalue := (14 / 5 : ℂ) * Complex.I
  amplitude := 1

/-- Definitional unfolding of `uniscaleMode2`. -/
theorem uniscaleMode2_def :
    uniscaleMode2 =
      ⟨fun x ↦
        -Complex.I * (Real.sech x * Real.tanh x : ℂ) *
          Complex.exp (Complex.I * ((5 / 2 : ℝ) * x : ℂ)),
        (14 / 5 : ℂ) * Complex.I, 1⟩ := by rfl

@[simp, grind =]
theorem uniscaleMode2_spatialMode (x : ℝ) :
    uniscaleMode2.spatialMode x =
      -Complex.I * (Real.sech x * Real.tanh x : ℂ) *
        Complex.exp (Complex.I * ((5 / 2 : ℝ) * x : ℂ)) := by rfl

@[simp, grind =]
theorem uniscaleMode2_eigenvalue :
    uniscaleMode2.eigenvalue = (14 / 5 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem uniscaleMode2_amplitude : uniscaleMode2.amplitude = 1 := by rfl

@[simp, grind =]
theorem uniscaleMode2_growthRate : uniscaleMode2.growthRate = 0 := by
  rw [DmdMode.growthRate_def, uniscaleMode2_eigenvalue]
  norm_num

@[simp, grind =]
theorem uniscaleMode2_angularFreq : uniscaleMode2.angularFreq = 14 / 5 := by
  rw [DmdMode.angularFreq_def, uniscaleMode2_eigenvalue]
  norm_num

private lemma uniscaleMode2_spatialMode_eq_trig (x : ℝ) :
    uniscaleMode2.spatialMode x =
      ↑(Real.sech x * Real.tanh x * Real.sin ((5 / 2 : ℝ) * x)) +
        Complex.I * ↑(-(Real.sech x * Real.tanh x * Real.cos ((5 / 2 : ℝ) * x))) := by
  rw [uniscaleMode2_spatialMode]
  have harg : Complex.I * ((5 / 2 : ℝ) * x : ℂ) = ↑((5 / 2 : ℝ) * x) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination
    -↑(Real.sech x) * ↑(Real.tanh x) * ↑(Real.sin ((5 / 2 : ℝ) * x)) * Complex.I_sq

/-- Real part $\phi_2^R(x) = \mathrm{sech}(x) \tanh(x) \sin\left(\frac{5}{2} x\right)$ of the
second uniscale DMD mode. -/
theorem uniscaleMode2_modeRe (x : ℝ) :
    uniscaleMode2.modeRe x = Real.sech x * Real.tanh x * Real.sin ((5 / 2 : ℝ) * x) := by
  rw [DmdMode.modeRe_def, uniscaleMode2_spatialMode_eq_trig]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]

/-- Imaginary part $\phi_2^I(x) = -\mathrm{sech}(x) \tanh(x) \cos\left(\frac{5}{2} x\right)$ of
the second uniscale DMD mode. -/
theorem uniscaleMode2_modeIm (x : ℝ) :
    uniscaleMode2.modeIm x = -(Real.sech x * Real.tanh x * Real.cos ((5 / 2 : ℝ) * x)) := by
  rw [DmdMode.modeIm_def, uniscaleMode2_spatialMode_eq_trig]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Rank-4 conjugate-paired DMD mode family realizing the full uniscale signal $f_1 + f_2$. -/
noncomputable def uniscaleModes : Fin 4 → DmdMode ℝ :=
  ![uniscaleMode1, uniscaleMode1.conj, uniscaleMode2, uniscaleMode2.conj]

/-- Definitional unfolding of `uniscaleModes`. -/
theorem uniscaleModes_def :
    uniscaleModes = ![uniscaleMode1, uniscaleMode1.conj, uniscaleMode2, uniscaleMode2.conj] := by
  rfl

@[simp, grind =]
theorem uniscaleModes_zero : uniscaleModes 0 = uniscaleMode1 := by rfl

@[simp, grind =]
theorem uniscaleModes_one : uniscaleModes 1 = uniscaleMode1.conj := by rfl

@[simp, grind =]
theorem uniscaleModes_two : uniscaleModes 2 = uniscaleMode2 := by rfl

@[simp, grind =]
theorem uniscaleModes_three : uniscaleModes 3 = uniscaleMode2.conj := by rfl

/-- `uniscaleModes` satisfies `IsConjugatePaired` via the disjoint transposition product
$(0\;1)(2\;3)$. -/
theorem uniscaleModes_isConjugatePaired : IsConjugatePaired uniscaleModes := by
  rw [isConjugatePaired_iff]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have h0 : σ 0 = 1 := by decide
  have h1 : σ 1 = 0 := by decide
  have h2 : σ 2 = 3 := by decide
  have h3 : σ 3 = 2 := by decide
  exact ⟨σ, fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3],
    fun j ↦ by fin_cases j <;> simp [h0, h1, h2, h3]⟩

/-- Every mode in `uniscaleModes` has strictly positive real amplitude $b_j > 0$. -/
theorem uniscaleModes_amplitude_pos (j : Fin 4) : 0 < (uniscaleModes j).amplitude := by
  fin_cases j <;> simp

/-- Every mode in `uniscaleModes` is purely oscillatory with zero exponential growth rate
$\mu_j = 0$. -/
theorem uniscaleModes_growthRate_eq_zero (j : Fin 4) : (uniscaleModes j).growthRate = 0 := by
  fin_cases j <;> simp

/-- The two primary uniscale modes oscillate at distinct temporal angular frequencies
$\frac{23}{10} \neq \frac{14}{5}$. -/
theorem uniscaleMode1_angularFreq_ne_uniscaleMode2_angularFreq :
    uniscaleMode1.angularFreq ≠ uniscaleMode2.angularFreq := by
  rw [uniscaleMode1_angularFreq, uniscaleMode2_angularFreq]
  norm_num

/-- `uniscaleMode1` is strictly distinct from its complex conjugate. -/
theorem uniscaleMode1_ne_conj : uniscaleMode1 ≠ uniscaleMode1.conj := by
  intro h
  have hω := congrArg DmdMode.angularFreq h
  simp only [uniscaleMode1_angularFreq, DmdMode.conj_angularFreq] at hω
  norm_num at hω

/-- `uniscaleMode2` is strictly distinct from its complex conjugate. -/
theorem uniscaleMode2_ne_conj : uniscaleMode2 ≠ uniscaleMode2.conj := by
  intro h
  have hω := congrArg DmdMode.angularFreq h
  simp only [uniscaleMode2_angularFreq, DmdMode.conj_angularFreq] at hω
  norm_num at hω

/-- All four modes in `uniscaleModes` are pairwise distinct. -/
theorem uniscaleModes_injective : Function.Injective uniscaleModes := by
  intro i j hij
  have hω := congrArg DmdMode.angularFreq hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uniscaleModes_zero, uniscaleModes_one,
      uniscaleModes_two, uniscaleModes_three, DmdMode.conj_angularFreq,
      uniscaleMode1_angularFreq, uniscaleMode2_angularFreq] at hω ⊢ <;>
    norm_num at hω

/-- Exact complex conjugate-pair reconstruction of $f_1(x, t)$ by `uniscaleMode1` and its
conjugate. -/
theorem uniscaleMode1_eval_add_conj_eval (t x : ℝ) :
    uniscaleMode1.eval t x + uniscaleMode1.conj.eval t x = ↑(uniscaleF1 x t) := by
  rw [DmdMode.eval_add_conj_eval, uniscaleMode1_growthRate, uniscaleMode1_amplitude,
    uniscaleMode1_angularFreq, uniscaleMode1_modeRe, uniscaleMode1_modeIm, uniscaleF1_def]
  congr 1
  rw [zero_mul, Real.exp_zero, Real.cos_add]
  ring

/-- Exact complex conjugate-pair reconstruction of $f_2(x, t)$ by `uniscaleMode2` and its
conjugate. -/
theorem uniscaleMode2_eval_add_conj_eval (t x : ℝ) :
    uniscaleMode2.eval t x + uniscaleMode2.conj.eval t x = ↑(uniscaleF2 x t) := by
  rw [DmdMode.eval_add_conj_eval, uniscaleMode2_growthRate, uniscaleMode2_amplitude,
    uniscaleMode2_angularFreq, uniscaleMode2_modeRe, uniscaleMode2_modeIm, uniscaleF2_def]
  congr 1
  rw [zero_mul, Real.exp_zero, Real.sin_add]
  ring

/-- Exact phasor conjugate-pair reconstruction $2 \, \mathrm{phasorEval}_1(t, x) = f_1(x, t)$. -/
theorem two_mul_uniscaleMode1_phasorEval (t x : ℝ) :
    2 * uniscaleMode1.phasorEval t x = uniscaleF1 x t := by
  have h := uniscaleMode1_eval_add_conj_eval t x
  rw [DmdMode.eval_add_conj_eval_eq_two_phasorEval] at h
  have hreal := Complex.ofReal_injective h
  rw [DmdMode.phasorEval_def]
  linarith

/-- Exact phasor conjugate-pair reconstruction $2 \, \mathrm{phasorEval}_2(t, x) = f_2(x, t)$. -/
theorem two_mul_uniscaleMode2_phasorEval (t x : ℝ) :
    2 * uniscaleMode2.phasorEval t x = uniscaleF2 x t := by
  have h := uniscaleMode2_eval_add_conj_eval t x
  rw [DmdMode.eval_add_conj_eval_eq_two_phasorEval] at h
  have hreal := Complex.ofReal_injective h
  rw [DmdMode.phasorEval_def]
  linarith

/-- Full rank-4 complex DMD superposition of `uniscaleModes` reconstructs $f_1(x, t) + f_2(x, t)$
with zero error. -/
theorem uniscaleModes_dmdEval (t x : ℝ) :
    dmdEval uniscaleModes t x = ↑(uniscaleF1 x t + uniscaleF2 x t) := by
  rw [dmdEval_def, Fin.sum_univ_four, uniscaleModes_zero, uniscaleModes_one, uniscaleModes_two,
    uniscaleModes_three]
  calc
    uniscaleMode1.eval t x + uniscaleMode1.conj.eval t x + uniscaleMode2.eval t x +
        uniscaleMode2.conj.eval t x
      = (uniscaleMode1.eval t x + uniscaleMode1.conj.eval t x) +
          (uniscaleMode2.eval t x + uniscaleMode2.conj.eval t x) := by ring
    _ = ↑(uniscaleF1 x t) + ↑(uniscaleF2 x t) := by
          rw [uniscaleMode1_eval_add_conj_eval, uniscaleMode2_eval_add_conj_eval]
    _ = ↑(uniscaleF1 x t + uniscaleF2 x t) := by push_cast; rfl

/-- Full rank-4 phasor DMD superposition of `uniscaleModes` reconstructs $f_1(x, t) + f_2(x, t)$
identically. -/
theorem uniscaleModes_dmdPhasorEval (t x : ℝ) :
    dmdPhasorEval uniscaleModes t x = uniscaleF1 x t + uniscaleF2 x t := by
  have h := uniscaleModes_isConjugatePaired.dmdEval_eq_dmdPhasorEval t x
  rw [uniscaleModes_dmdEval] at h
  exact Complex.ofReal_injective h.symm

/-- Full rank-4 phasor DMD superposition of `uniscaleModes` recovers `uniscaleSignal`. -/
theorem uniscaleModes_dmdPhasorEval_eq_signal (t x : ℝ) :
    dmdPhasorEval uniscaleModes t x = uniscaleSignal x t := by
  rw [uniscaleModes_dmdPhasorEval, uniscaleSignal_def]

/-! ### 3. Exact spatial-pattern recovery vs classical `2 b φ^R` failure -/

/-- Single-mode phasor spatial pattern $\mathbf{S}_1(x) = \mathrm{sech}(x + 3)$ of
`uniscaleMode1`. -/
theorem uniscaleMode1_spatialPattern (x : ℝ) :
    uniscaleMode1.spatialPattern x = Real.sech (x + 3) := by
  rw [DmdMode.spatialPattern_eq_norm, uniscaleMode1_spatialMode, norm_mul]
  have harg : Complex.I * (x / 10 : ℂ) = Complex.I * ↑(x / 10) := by push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sech_pos (x + 3))]

/-- Single-mode phasor spatial pattern $\mathbf{S}_2(x) = \mathrm{sech}(x) |\tanh(x)|$ of
`uniscaleMode2`. -/
theorem uniscaleMode2_spatialPattern (x : ℝ) :
    uniscaleMode2.spatialPattern x = Real.sech x * |Real.tanh x| := by
  rw [DmdMode.spatialPattern_eq_norm, uniscaleMode2_spatialMode, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, one_mul]
  have harg : Complex.I * ((5 / 2 : ℝ) * x : ℂ) = Complex.I * ↑((5 / 2 : ℝ) * x) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sech_pos x)]

/-- Exact recovery of $\hat{f}_1(x)$ by the conjugate-pair phasor spatial pattern
$2 b_1 \mathbf{S}_1(x)$. -/
theorem two_mul_uniscaleMode1_spatialPattern (x : ℝ) :
    2 * uniscaleMode1.amplitude * uniscaleMode1.spatialPattern x = uniscaleSpatialPattern1 x := by
  rw [uniscaleMode1_amplitude, uniscaleMode1_spatialPattern, uniscaleSpatialPattern1_eq_sech]
  ring

/-- Exact recovery of $\hat{f}_2(x)$ by the conjugate-pair phasor spatial pattern
$2 b_2 \mathbf{S}_2(x)$. -/
theorem two_mul_uniscaleMode2_spatialPattern (x : ℝ) :
    2 * uniscaleMode2.amplitude * uniscaleMode2.spatialPattern x = uniscaleSpatialPattern2 x := by
  rw [uniscaleMode2_amplitude, uniscaleMode2_spatialPattern,
    uniscaleSpatialPattern2_eq_two_mul_sech_mul_abs_tanh]
  ring

/-- Classical real-part spatial pattern $2 b_1 \phi_1^R(x) = \mathrm{sech}(x + 3) \cos(x / 10)$ for
the first uniscale mode. -/
theorem two_mul_uniscaleMode1_modeRe (x : ℝ) :
    2 * uniscaleMode1.amplitude * uniscaleMode1.modeRe x =
      Real.sech (x + 3) * Real.cos (x / 10) := by
  rw [uniscaleMode1_amplitude, uniscaleMode1_modeRe]
  ring

/-- Classical real-part spatial pattern
$2 b_2 \phi_2^R(x) = 2 \, \mathrm{sech}(x) \tanh(x) \sin\left(\frac{5}{2} x\right)$ for the second
uniscale mode. -/
theorem two_mul_uniscaleMode2_modeRe (x : ℝ) :
    2 * uniscaleMode2.amplitude * uniscaleMode2.modeRe x =
      2 * Real.sech x * Real.tanh x * Real.sin ((5 / 2 : ℝ) * x) := by
  rw [uniscaleMode2_amplitude, uniscaleMode2_modeRe]
  ring

/-- Quantitative positivity bound $\frac{87}{100} < \cos\left(\frac{1}{2}\right)$ explaining why the
classical expression $2 b_1 \phi_1^R$ remains close to $\hat{f}_1$ on $[-5, 5]$. -/
theorem cos_one_half_gt_eighty_seven_hundredths : (87 / 100 : ℝ) < Real.cos (1 / 2) := by
  have hb := Real.cos_bound (x := (1 / 2 : ℝ)) (by norm_num)
  have hlow : 1 - (1 / 2 : ℝ) ^ 2 / 2 - |(1 / 2 : ℝ)| ^ 4 * (5 / 96) ≤ Real.cos (1 / 2) :=
    sub_le_comm.mp (abs_sub_le_iff.mp hb).2
  exact lt_of_lt_of_le (by norm_num) hlow

/-- Low-spatial-frequency sandwich bound on $[-5, 5]$: for $x \in [-5, 5]$, the classical spatial
mode $2 b_1 \phi_1^R(x)$ lies between $\cos(1 / 2) \hat{f}_1(x)$ and $\hat{f}_1(x)$. -/
theorem uniscaleMode1_modeRe_bounds_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-5 : ℝ) 5) :
    Real.cos (1 / 2) * uniscaleSpatialPattern1 x ≤
        2 * uniscaleMode1.amplitude * uniscaleMode1.modeRe x ∧
      2 * uniscaleMode1.amplitude * uniscaleMode1.modeRe x ≤ uniscaleSpatialPattern1 x := by
  rw [two_mul_uniscaleMode1_modeRe, uniscaleSpatialPattern1_eq_sech]
  have habs : |x / 10| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_low : Real.cos (1 / 2) ≤ Real.cos (x / 10) := by
    rw [← Real.cos_abs (x / 10)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.two_le_pi]) habs
  have hsech : 0 ≤ Real.sech (x + 3) := (Real.sech_pos (x + 3)).le
  exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos_low hsech,
    mul_le_of_le_one_right hsech (Real.cos_le_one _)⟩

/-- Strict discrepancy for the low-spatial-frequency mode away from the origin: for every nonzero
$x \in [-5, 5]$, $2 b_1 \phi_1^R(x) < \hat{f}_1(x)$ because $\phi_1^I(x) \neq 0$. -/
theorem two_mul_uniscaleMode1_modeRe_lt_spatialPattern1 {x : ℝ} (hx0 : x ≠ 0)
    (hx : x ∈ Set.Icc (-5 : ℝ) 5) :
    2 * uniscaleMode1.amplitude * uniscaleMode1.modeRe x < uniscaleSpatialPattern1 x := by
  rw [two_mul_uniscaleMode1_modeRe, uniscaleSpatialPattern1_eq_sech]
  have habs_pos : 0 < |x / 10| := abs_pos.mpr (div_ne_zero hx0 (by norm_num))
  have habs_le : |x / 10| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_lt : Real.cos (x / 10) < 1 := by
    rw [← Real.cos_abs (x / 10), ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (habs_le.trans (by linarith [Real.two_le_pi])) habs_pos
  exact mul_lt_of_lt_one_right (Real.sech_pos (x + 3)) hcos_lt

/-- The benchmark point $x_1 = \frac{2 \pi}{5}$ lies inside the spatial domain $[-5, 5]$. -/
theorem two_pi_div_five_mem_Icc : 2 * Real.pi / 5 ∈ Set.Icc (-5 : ℝ) 5 :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_le_four]⟩

/-- At $x_1 = \frac{2 \pi}{5}$, the true spatial envelope $\hat{f}_2(x_1)$ is strictly positive. -/
theorem uniscaleSpatialPattern2_two_pi_div_five_pos :
    0 < uniscaleSpatialPattern2 (2 * Real.pi / 5) := by
  rw [uniscaleSpatialPattern2_pos_iff]
  linarith [Real.pi_pos]

/-- Spurious interior node of the classical DMD spatial mode: at $x_1 = \frac{2 \pi}{5}$,
$2 b_2 \phi_2^R(x_1) = 0$ even though $\hat{f}_2(x_1) > 0$. -/
theorem two_mul_uniscaleMode2_modeRe_two_pi_div_five :
    2 * uniscaleMode2.amplitude * uniscaleMode2.modeRe (2 * Real.pi / 5) = 0 := by
  rw [two_mul_uniscaleMode2_modeRe]
  have harg : (5 / 2 : ℝ) * (2 * Real.pi / 5) = Real.pi := by ring
  rw [harg, Real.sin_pi, mul_zero]

/-- Existence of a spurious interior zero of $2 b_2 \phi_2^R$ inside $[-5, 5]$ where the true
spatial pattern $\hat{f}_2$ is strictly positive. -/
theorem exists_uniscaleMode2_spurious_node :
    ∃ x ∈ Set.Icc (-5 : ℝ) 5,
      0 < uniscaleSpatialPattern2 x ∧ 2 * uniscaleMode2.amplitude * uniscaleMode2.modeRe x = 0 :=
  ⟨2 * Real.pi / 5, two_pi_div_five_mem_Icc, uniscaleSpatialPattern2_two_pi_div_five_pos,
    two_mul_uniscaleMode2_modeRe_two_pi_div_five⟩

/-- The benchmark point $x_2 = \frac{3 \pi}{5}$ lies inside the spatial domain $[-5, 5]$. -/
theorem three_pi_div_five_mem_Icc : 3 * Real.pi / 5 ∈ Set.Icc (-5 : ℝ) 5 :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_le_four]⟩

/-- Complete sign inversion of the classical spatial mode at $x_2 = \frac{3 \pi}{5}$:
$2 b_2 \phi_2^R(x_2) = -\hat{f}_2(x_2)$. -/
theorem two_mul_uniscaleMode2_modeRe_three_pi_div_five :
    2 * uniscaleMode2.amplitude * uniscaleMode2.modeRe (3 * Real.pi / 5) =
      -uniscaleSpatialPattern2 (3 * Real.pi / 5) := by
  rw [two_mul_uniscaleMode2_modeRe, uniscaleSpatialPattern2_eq_two_mul_sech_mul_abs_tanh,
    abs_of_pos (tanh_pos_of_pos (by positivity))]
  have harg : (5 / 2 : ℝ) * (3 * Real.pi / 5) = Real.pi / 2 + Real.pi := by ring
  rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  ring

/-- Spurious negative spatial amplitude of the classical DMD mode at $x_2 = \frac{3 \pi}{5} \in
[-5, 5]$. -/
theorem two_mul_uniscaleMode2_modeRe_three_pi_div_five_neg :
    2 * uniscaleMode2.amplitude * uniscaleMode2.modeRe (3 * Real.pi / 5) < 0 := by
  rw [two_mul_uniscaleMode2_modeRe_three_pi_div_five, neg_lt_zero, uniscaleSpatialPattern2_pos_iff]
  linarith [Real.pi_pos]

/-- Existence of a point inside $[-5, 5]$ where the classical DMD spatial pattern $2 b_2 \phi_2^R$
is strictly negative. -/
theorem exists_uniscaleMode2_spurious_neg_modeRe :
    ∃ x ∈ Set.Icc (-5 : ℝ) 5, 2 * uniscaleMode2.amplitude * uniscaleMode2.modeRe x < 0 :=
  ⟨3 * Real.pi / 5, three_pi_div_five_mem_Icc, two_mul_uniscaleMode2_modeRe_three_pi_div_five_neg⟩

/-! ### 4. Sign-change absorption into `waveform` and alternating spatial symmetry/antisymmetry -/

/-- Exact spatiotemporal waveform $\mathcal{W}_1(t, x) = \cos\left(\frac{23}{10} t +
\frac{x}{10}\right)$ of `uniscaleMode1` for all $t, x \in \mathbb{R}$. -/
theorem uniscaleMode1_waveform (t x : ℝ) :
    uniscaleMode1.waveform t x = Real.cos ((23 / 10 : ℝ) * t + x / 10) := by
  have h := two_mul_uniscaleMode1_phasorEval t x
  rw [DmdMode.phasorEval_def, uniscaleMode1_amplitude, uniscaleMode1_spatialPattern,
    uniscaleMode1_growthRate, zero_mul, Real.exp_zero, uniscaleF1_def] at h
  exact mul_left_cancel₀ (Real.sech_pos (x + 3)).ne' (by linarith)

/-- On the positive half-line $x > 0$ where $\tanh x > 0$, the waveform of `uniscaleMode2` equals
$\sin\left(\frac{14}{5} t + \frac{5}{2} x\right)$. -/
theorem uniscaleMode2_waveform_of_pos {x : ℝ} (hx : 0 < x) (t : ℝ) :
    uniscaleMode2.waveform t x = Real.sin ((14 / 5 : ℝ) * t + (5 / 2 : ℝ) * x) := by
  have h := two_mul_uniscaleMode2_phasorEval t x
  rw [DmdMode.phasorEval_def, uniscaleMode2_amplitude, uniscaleMode2_spatialPattern,
    abs_of_pos (tanh_pos_of_pos hx), uniscaleMode2_growthRate, zero_mul, Real.exp_zero,
    uniscaleF2_def] at h
  have hfac : (2 * Real.sech x * Real.tanh x) ≠ 0 :=
    (mul_pos (mul_pos (by positivity) (Real.sech_pos x)) (tanh_pos_of_pos hx)).ne'
  exact mul_left_cancel₀ hfac (by linarith)

/-- Sign-change absorption on the negative half-line $x < 0$: because $\mathbf{S}_2(x) > 0$ while
$\tanh x < 0$, the sign flip from $\tanh x$ is absorbed into $\mathcal{W}_2(t, x) =
-\sin\left(\frac{14}{5} t + \frac{5}{2} x\right)$. -/
theorem uniscaleMode2_waveform_of_neg {x : ℝ} (hx : x < 0) (t : ℝ) :
    uniscaleMode2.waveform t x = -Real.sin ((14 / 5 : ℝ) * t + (5 / 2 : ℝ) * x) := by
  have h := two_mul_uniscaleMode2_phasorEval t x
  rw [DmdMode.phasorEval_def, uniscaleMode2_amplitude, uniscaleMode2_spatialPattern,
    abs_of_neg (tanh_neg_of_neg hx), uniscaleMode2_growthRate, zero_mul, Real.exp_zero,
    uniscaleF2_def] at h
  have hfac : (2 * Real.sech x * (-Real.tanh x)) ≠ 0 :=
    (mul_pos (mul_pos (by positivity) (Real.sech_pos x)) (neg_pos.mpr (tanh_neg_of_neg hx))).ne'
  exact mul_left_cancel₀ hfac (by linarith)

/-- At the spatial node $x = 0$, the totalized phase shift $\mathrm{atan2}(0, 0) = 0$ gives
$\mathcal{W}_2(t, 0) = \cos\left(\frac{14}{5} t\right)$. -/
theorem uniscaleMode2_waveform_zero_space (t : ℝ) :
    uniscaleMode2.waveform t 0 = Real.cos ((14 / 5 : ℝ) * t) := by
  rw [DmdMode.waveform_def, DmdMode.phaseShift_def, uniscaleMode2_modeIm, uniscaleMode2_modeRe,
    uniscaleMode2_angularFreq]
  simp [Real.arctan2_zero_zero]

/-- The DMD phase shift $\varphi_2(x)$ of `uniscaleMode2` does not equal the prescribed sine
argument $\frac{5}{2} x$ (witnessed at $x = \frac{2 \pi}{5} \in [-5, 5]$). -/
theorem uniscaleMode2_phaseShift_ne_prescribed :
    uniscaleMode2.phaseShift (2 * Real.pi / 5) ≠ (5 / 2 : ℝ) * (2 * Real.pi / 5) := by
  intro h
  have hw := uniscaleMode2_waveform_of_pos (x := 2 * Real.pi / 5) (by positivity) 0
  rw [DmdMode.waveform_zero, h] at hw
  have harg : (5 / 2 : ℝ) * (2 * Real.pi / 5) = Real.pi := by ring
  rw [mul_zero, zero_add, harg, Real.cos_pi, Real.sin_pi] at hw
  norm_num at hw

/-- Spatial symmetry (evenness) of $\mathcal{W}_2(t, \cdot)$ whenever
$\sin\left(\frac{14}{5} t\right) = 0$. -/
theorem uniscaleMode2_waveform_even_of_sin_eq_zero {t : ℝ}
    (ht : Real.sin ((14 / 5 : ℝ) * t) = 0) (x : ℝ) :
    uniscaleMode2.waveform t (-x) = uniscaleMode2.waveform t x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [uniscaleMode2_waveform_of_pos (neg_pos.mpr hx), uniscaleMode2_waveform_of_neg hx,
      Real.sin_add, Real.sin_add, ht]
    simp [mul_neg, Real.sin_neg]
  · simp
  · rw [uniscaleMode2_waveform_of_neg (neg_lt_zero.mpr hx), uniscaleMode2_waveform_of_pos hx,
      Real.sin_add, Real.sin_add, ht]
    simp [mul_neg, Real.sin_neg]

/-- Exact characterization of spatial symmetry: $\mathcal{W}_2(t, \cdot)$ is even on $\mathbb{R}$
if and only if $\sin\left(\frac{14}{5} t\right) = 0$. -/
theorem uniscaleMode2_waveform_even_iff (t : ℝ) :
    (∀ x : ℝ, uniscaleMode2.waveform t (-x) = uniscaleMode2.waveform t x) ↔
      Real.sin ((14 / 5 : ℝ) * t) = 0 := by
  refine ⟨fun heven ↦ ?_, fun ht x ↦ uniscaleMode2_waveform_even_of_sin_eq_zero ht x⟩
  have hxpos : 0 < 2 * Real.pi / 5 := by positivity
  have h := heven (2 * Real.pi / 5)
  rw [uniscaleMode2_waveform_of_neg (neg_lt_zero.mpr hxpos),
    uniscaleMode2_waveform_of_pos hxpos] at h
  have harg1 : (14 / 5 : ℝ) * t + (5 / 2 : ℝ) * -(2 * Real.pi / 5) =
      (14 / 5 : ℝ) * t - Real.pi := by ring
  have harg2 : (14 / 5 : ℝ) * t + (5 / 2 : ℝ) * (2 * Real.pi / 5) =
      (14 / 5 : ℝ) * t + Real.pi := by ring
  rw [harg1, harg2, Real.sin_sub_pi, Real.sin_add_pi, neg_neg] at h
  linarith

/-- At $t = 0$, the waveform $\mathcal{W}_2(0, \cdot)$ is purely even in space, explaining why
inspecting $\mathcal{W}_2(0, x) = \cos(\varphi_2(x))$ alone masks later spatially antisymmetric
states. -/
theorem uniscaleMode2_waveform_zero_time_even (x : ℝ) :
    uniscaleMode2.waveform 0 (-x) = uniscaleMode2.waveform 0 x :=
  uniscaleMode2_waveform_even_of_sin_eq_zero (by simp) x

/-- Cosine of the DMD phase shift $\cos(\varphi_2(x))$ of `uniscaleMode2` is an even function of
$x \in \mathbb{R}$. -/
theorem cos_uniscaleMode2_phaseShift_even (x : ℝ) :
    Real.cos (uniscaleMode2.phaseShift (-x)) = Real.cos (uniscaleMode2.phaseShift x) := by
  simpa only [DmdMode.waveform_zero] using uniscaleMode2_waveform_zero_time_even x

/-- Spatial antisymmetry (oddness) of $\mathcal{W}_2(t, \cdot)$ across all $x \in \mathbb{R}$
whenever $\cos\left(\frac{14}{5} t\right) = 0$. -/
theorem uniscaleMode2_waveform_odd_of_cos_eq_zero {t : ℝ}
    (ht : Real.cos ((14 / 5 : ℝ) * t) = 0) (x : ℝ) :
    uniscaleMode2.waveform t (-x) = -uniscaleMode2.waveform t x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [uniscaleMode2_waveform_of_pos (neg_pos.mpr hx), uniscaleMode2_waveform_of_neg hx,
      Real.sin_add, Real.sin_add, ht]
    simp [mul_neg, Real.cos_neg]
  · simp [uniscaleMode2_waveform_zero_space, ht]
  · rw [uniscaleMode2_waveform_of_neg (neg_lt_zero.mpr hx), uniscaleMode2_waveform_of_pos hx,
      Real.sin_add, Real.sin_add, ht]
    simp [mul_neg, Real.cos_neg]

/-- Exact characterization of spatial antisymmetry away from the origin: $\mathcal{W}_2(t, \cdot)$
is odd on $\mathbb{R} \setminus \{0\}$ if and only if $\cos\left(\frac{14}{5} t\right) = 0$. -/
theorem uniscaleMode2_waveform_odd_on_ne_zero_iff (t : ℝ) :
    (∀ {x : ℝ}, x ≠ 0 → uniscaleMode2.waveform t (-x) = -uniscaleMode2.waveform t x) ↔
      Real.cos ((14 / 5 : ℝ) * t) = 0 := by
  refine ⟨fun hodd ↦ ?_, fun ht _ _ ↦ uniscaleMode2_waveform_odd_of_cos_eq_zero ht _⟩
  have hxpos : 0 < Real.pi / 5 := by positivity
  have h := hodd hxpos.ne'
  rw [uniscaleMode2_waveform_of_neg (neg_lt_zero.mpr hxpos),
    uniscaleMode2_waveform_of_pos hxpos] at h
  have harg1 : (14 / 5 : ℝ) * t + (5 / 2 : ℝ) * -(Real.pi / 5) =
      (14 / 5 : ℝ) * t - Real.pi / 2 := by ring
  have harg2 : (14 / 5 : ℝ) * t + (5 / 2 : ℝ) * (Real.pi / 5) =
      (14 / 5 : ℝ) * t + Real.pi / 2 := by ring
  rw [harg1, harg2, Real.sin_sub, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  linarith

/-- Exact characterization of spatial antisymmetry on $\mathbb{R}$: $\mathcal{W}_2(t, \cdot)$ is
odd on all of $\mathbb{R}$ if and only if $\cos\left(\frac{14}{5} t\right) = 0$. -/
theorem uniscaleMode2_waveform_odd_iff (t : ℝ) :
    (∀ x : ℝ, uniscaleMode2.waveform t (-x) = -uniscaleMode2.waveform t x) ↔
      Real.cos ((14 / 5 : ℝ) * t) = 0 :=
  ⟨fun hodd ↦ (uniscaleMode2_waveform_odd_on_ne_zero_iff t).mp fun _ ↦ hodd _,
    fun ht x ↦ uniscaleMode2_waveform_odd_of_cos_eq_zero ht x⟩

/-- The quarter-period time $t = \frac{5 \pi}{28}$ lies inside the uniscale time domain
$[0, 4 \pi]$. -/
theorem five_pi_div_twenty_eight_mem_Icc :
    5 * Real.pi / 28 ∈ Set.Icc (0 : ℝ) (4 * Real.pi) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- At $t = \frac{5 \pi}{28} \in [0, 4 \pi]$, the waveform $\mathcal{W}_2(t, \cdot)$ is strictly
antisymmetric (odd) in space. -/
theorem uniscaleMode2_waveform_five_pi_div_twenty_eight_odd (x : ℝ) :
    uniscaleMode2.waveform (5 * Real.pi / 28) (-x) =
      -uniscaleMode2.waveform (5 * Real.pi / 28) x := by
  apply uniscaleMode2_waveform_odd_of_cos_eq_zero
  have harg : (14 / 5 : ℝ) * (5 * Real.pi / 28) = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two]

/-- Witness of non-evenness at $t = \frac{5 \pi}{28} \in [0, 4 \pi]$ inside $[-5, 5]$: at
$x = \frac{2 \pi}{5} \in [-5, 5]$, $\mathcal{W}_2(t, -x) = 1 \neq -1 = \mathcal{W}_2(t, x)$. -/
theorem uniscaleMode2_waveform_five_pi_div_twenty_eight_not_even :
    uniscaleMode2.waveform (5 * Real.pi / 28) (-(2 * Real.pi / 5)) ≠
      uniscaleMode2.waveform (5 * Real.pi / 28) (2 * Real.pi / 5) := by
  have hxpos : 0 < 2 * Real.pi / 5 := by positivity
  rw [uniscaleMode2_waveform_five_pi_div_twenty_eight_odd, uniscaleMode2_waveform_of_pos hxpos]
  have harg : (14 / 5 : ℝ) * (5 * Real.pi / 28) + (5 / 2 : ℝ) * (2 * Real.pi / 5) =
      Real.pi / 2 + Real.pi := by ring
  rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

end Papers.arxiv_2509_03183
