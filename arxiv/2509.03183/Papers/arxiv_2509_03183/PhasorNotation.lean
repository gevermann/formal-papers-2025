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

public import Papers.arxiv_2509_03183.Defs

/-!
# Phasor Notation of Dynamic Mode Decomposition

Formalization of Sections 1 and 2 of Karl Lapo, Samuele Mosso, and J. Nathan Kutz,
*Phasor notation of Dynamic Mode Decomposition* (`arXiv:2509.03183v1`), under standard Lean
axioms in `namespace Papers.arxiv_2509_03183`, using `Papers.arxiv_2509_03183.Defs` and
canonical `Real.arctan2` (`PaperLib.Geometry.Euclidean.AnnularSector`).

## Main declarations

- **Arctangent & harmonic addition**: `sqrt_sq_add_mul_cos_arctan2`, `sqrt_sq_add_mul_sin_arctan2`,
  `cos_arctan2`, `sin_arctan2`, `arctan2_neg_left`, `mul_cos_add_mul_sin`, `mul_cos_sub_mul_sin`.
- **Euler expansions & conjugate pairs**: `DmdMode.eval_of_eigenvalue_eq_zero`,
  `DmdMode.eval_eq_complex_exp`, `dmdEval_eq_complex_exp`, `DmdMode.eval_eq_euler`,
  `dmdEval_eq_euler`, `DmdMode.eval_eq_sum_sin_cos`, `dmdEval_eq_sum_sin_cos`, `DmdMode.eval_re`,
  `DmdMode.eval_im`, `DmdMode.eval_zero_im_ne_zero`, `DmdMode.exists_eval_im_ne_zero`,
  `DmdMode.conj_conj`, `DmdMode.conj_eval_eq_sum_sin_cos`, `DmdMode.eval_add_conj_eval`,
  `DmdMode.eval_add_conj_eval_im`, `dmdEval_re_eq_dmdRealSum`,
  `IsConjugatePaired.dmdEval_im_eq_zero`, `IsConjugatePaired.dmdEval_eq_dmdRealSum`,
  `DmdMode.conj_eq_self_iff`, `IsConjugatePaired.exists_self_conj_of_odd`,
  `IsConjugatePaired.exists_real_mode_of_odd`, `not_isConjugatePaired_of_odd_of_forall_ne_conj`.
- **Phasor notation, sign-discrepancy witness, & time-delay invariance**:
  `DmdMode.spatialPattern_nonneg`,
  `DmdMode.spatialPattern_eq_norm`, `DmdMode.spatialPattern_eq_modeRe_iff`,
  `DmdMode.abs_waveform_le_one`, `DmdMode.conj_spatialPattern`, `DmdMode.conj_waveform`,
  `DmdMode.eval_re_eq_phasorEval`, `DmdMode.conj_phasorEval`, `dmdPhasorEval_eq_dmdRealSum`,
  `dmdPhasorEval_eq_sum_cos`, `IsConjugatePaired.dmdEval_eq_dmdPhasorEval`,
  `DmdMode.eval_add_conj_eval_eq_two_phasorEval`, `erratumBaseMode`, `erratumConjPairModes`,
  `erratumConjPairModes_minus_sum_ne_dmdRealSum`, `DmdMode.timeDelay_eval`,
  `DmdMode.timeDelay_spatialPattern`, `DmdMode.timeDelay_spatialPattern_of_growthRate_eq_zero`,
  `DmdMode.timeDelay_phasorEval_sub`, `DmdMode.timeDelay_waveform_sub`.
-/

public section

namespace Papers.arxiv_2509_03183

/-! ### Four-quadrant arctangent and harmonic addition -/

section Arctan2

/-- Polar cosine projection $\sqrt{x^2 + y^2} \cos(\mathrm{atan2}(y, x)) = x$ for all $x, y$. -/
theorem sqrt_sq_add_mul_cos_arctan2 (y x : ℝ) :
    √(x ^ 2 + y ^ 2) * Real.cos (Real.arctan2 y x) = x :=
  Real.norm_mul_cos_arctan2 y x

/-- Polar sine projection $\sqrt{x^2 + y^2} \sin(\mathrm{atan2}(y, x)) = y$ for all $x, y$. -/
theorem sqrt_sq_add_mul_sin_arctan2 (y x : ℝ) :
    √(x ^ 2 + y ^ 2) * Real.sin (Real.arctan2 y x) = y :=
  Real.norm_mul_sin_arctan2 y x

/-- Cosine of `Real.arctan2` for any nonzero point $(x, y) \neq (0, 0)$. -/
theorem cos_arctan2 {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    Real.cos (Real.arctan2 y x) = x / √(x ^ 2 + y ^ 2) := by
  rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by rcases h with hx | hy <;> positivity)), mul_comm]
  exact sqrt_sq_add_mul_cos_arctan2 y x

/-- Sine of `Real.arctan2` for any nonzero point $(x, y) \neq (0, 0)$. -/
theorem sin_arctan2 {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    Real.sin (Real.arctan2 y x) = y / √(x ^ 2 + y ^ 2) := by
  rw [eq_div_iff (Real.sqrt_ne_zero'.mpr (by rcases h with hx | hy <;> positivity)), mul_comm]
  exact sqrt_sq_add_mul_sin_arctan2 y x

/-- Value of `Real.arctan2` at $(1, 0)$. -/
theorem arctan2_zero_one : Real.arctan2 0 1 = 0 := by simp [Real.arctan2_def]

/-- Value of `Real.arctan2` at $(0, 1)$. -/
theorem arctan2_one_zero : Real.arctan2 1 0 = Real.pi / 2 := by simp [Real.arctan2_def]

/-- Value of `Real.arctan2` at $(-1, 0)$. -/
theorem arctan2_zero_neg_one : Real.arctan2 0 (-1) = Real.pi := by simp [Real.arctan2_def]

/-- Value of `Real.arctan2` at $(0, -1)$. -/
theorem arctan2_neg_one_zero : Real.arctan2 (-1) 0 = -(Real.pi / 2) := by simp [Real.arctan2_def]

/-- Conjugation branch-cut identity for `Real.arctan2` along the negative real axis. -/
theorem arctan2_neg_left (y x : ℝ) :
    Real.arctan2 (-y) x =
      if Real.arctan2 y x = Real.pi then Real.pi else -Real.arctan2 y x := by
  have hconj : ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ ((x : ℂ) + (y : ℂ) * Complex.I) := by apply Complex.ext <;> simp
  rw [Real.arctan2_def, Real.arctan2_def, hconj, Complex.arg_conj]

/-- Harmonic addition identity
$a \cos \theta + b \sin \theta = \sqrt{a^2 + b^2} \cos(\theta - \mathrm{atan2}(b, a))$. -/
theorem mul_cos_add_mul_sin (a b θ : ℝ) :
    a * Real.cos θ + b * Real.sin θ =
      √(a ^ 2 + b ^ 2) * Real.cos (θ - Real.arctan2 b a) := by
  rw [Real.cos_sub]
  linear_combination
    Real.cos θ * (sqrt_sq_add_mul_cos_arctan2 b a).symm +
      Real.sin θ * (sqrt_sq_add_mul_sin_arctan2 b a).symm

/-- Harmonic subtraction identity
$a \cos \theta - b \sin \theta = \sqrt{a^2 + b^2} \cos(\theta + \mathrm{atan2}(b, a))$. -/
theorem mul_cos_sub_mul_sin (a b θ : ℝ) :
    a * Real.cos θ - b * Real.sin θ =
      √(a ^ 2 + b ^ 2) * Real.cos (θ + Real.arctan2 b a) := by
  rw [Real.cos_add]
  linear_combination
    Real.cos θ * (sqrt_sq_add_mul_cos_arctan2 b a).symm -
      Real.sin θ * (sqrt_sq_add_mul_sin_arctan2 b a).symm

end Arctan2

/-! ### Complex DMD superposition and Euler expansions -/

section Superposition

variable {X : Type*}

/-- Cartesian splitting $\boldsymbol{\phi}(x) = \boldsymbol{\phi}^R(x) +
i\boldsymbol{\phi}^I(x)$. -/
theorem DmdMode.spatialMode_eq_modeRe_add_modeIm (m : DmdMode X) (x : X) :
    m.spatialMode x = m.modeRe x + Complex.I * m.modeIm x := by
  apply Complex.ext <;> simp [modeRe_def, modeIm_def]

/-- Cartesian splitting $\lambda = \mu + i \omega$ of the complex DMD eigenvalue. -/
theorem DmdMode.eigenvalue_eq_growthRate_add_angularFreq (m : DmdMode X) :
    m.eigenvalue = m.growthRate + Complex.I * m.angularFreq := by
  apply Complex.ext <;> simp [growthRate_def, angularFreq_def]

@[simp, grind =]
theorem DmdMode.eval_zero_time (m : DmdMode X) (x : X) :
    m.eval 0 x = m.spatialMode x * m.amplitude := by simp [eval_def]

@[simp, grind =]
theorem dmdEval_zero_rank (modes : Fin 0 → DmdMode X) (t : ℝ) (x : X) :
    dmdEval modes t x = 0 := by simp [dmdEval_def]

/-- Stationarity of a zero-eigenvalue (DC) DMD mode: when $\lambda = 0$, evaluation is
independent of $t$. -/
theorem DmdMode.eval_of_eigenvalue_eq_zero (m : DmdMode X) (h : m.eigenvalue = 0) (t : ℝ) (x : X) :
    m.eval t x = m.spatialMode x * m.amplitude := by simp [eval_def, h]

/-- Complex exponential form
$b (\boldsymbol{\phi}^R + i \boldsymbol{\phi}^I) e^{(\mu + i \omega) t}$ of a DMD mode. -/
theorem DmdMode.eval_eq_complex_exp (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x =
      m.amplitude * (m.modeRe x + Complex.I * m.modeIm x) *
        Complex.exp ((m.growthRate + Complex.I * m.angularFreq) * t) := by
  rw [eval_def, spatialMode_eq_modeRe_add_modeIm, eigenvalue_eq_growthRate_add_angularFreq]; ring

/-- Complex exponential form of a rank-$r$ DMD superposition. -/
theorem dmdEval_eq_complex_exp {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdEval modes t x =
      ∑ j, (modes j).amplitude *
        ((modes j).modeRe x + Complex.I * (modes j).modeIm x) *
        Complex.exp (((modes j).growthRate + Complex.I * (modes j).angularFreq) * t) := by
  rw [dmdEval_def]
  exact Finset.sum_congr rfl fun j _ ↦ (modes j).eval_eq_complex_exp t x

/-- Euler product decomposition
$e^{\mu t} b (\boldsymbol{\phi}^R + i \boldsymbol{\phi}^I) (\cos(\omega t) + i \sin(\omega t))$. -/
theorem DmdMode.eval_eq_euler (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x =
      Real.exp (m.growthRate * t) * m.amplitude *
        (m.modeRe x + Complex.I * m.modeIm x) *
        (Real.cos (m.angularFreq * t) + Complex.I * Real.sin (m.angularFreq * t)) := by
  rw [eval_eq_complex_exp]
  have hsplit : ((m.growthRate : ℂ) + Complex.I * m.angularFreq) * t =
      ↑(m.growthRate * t) + ↑(m.angularFreq * t) * Complex.I := by push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

/-- Euler product decomposition of a rank-$r$ DMD superposition. -/
theorem dmdEval_eq_euler {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdEval modes t x =
      ∑ j, Real.exp ((modes j).growthRate * t) * (modes j).amplitude *
        ((modes j).modeRe x + Complex.I * (modes j).modeIm x) *
        (Real.cos ((modes j).angularFreq * t) +
          Complex.I * Real.sin ((modes j).angularFreq * t)) := by
  rw [dmdEval_def]
  exact Finset.sum_congr rfl fun j _ ↦ (modes j).eval_eq_euler t x

/-- Four-term trigonometric expansion of a single DMD mode. -/
theorem DmdMode.eval_eq_sum_sin_cos (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x =
      Real.exp (m.growthRate * t) * m.amplitude *
        (m.modeRe x * Real.cos (m.angularFreq * t) +
          Complex.I * m.modeIm x * Real.cos (m.angularFreq * t) +
          Complex.I * m.modeRe x * Real.sin (m.angularFreq * t) -
          m.modeIm x * Real.sin (m.angularFreq * t)) := by
  rw [eval_eq_euler]
  linear_combination
    (Real.exp (m.growthRate * t) : ℂ) * m.amplitude * m.modeIm x *
      Real.sin (m.angularFreq * t) * Complex.I_sq

/-- Four-term trigonometric expansion of a rank-$r$ DMD superposition. -/
theorem dmdEval_eq_sum_sin_cos {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdEval modes t x =
      ∑ j, Real.exp ((modes j).growthRate * t) * (modes j).amplitude *
        ((modes j).modeRe x * Real.cos ((modes j).angularFreq * t) +
          Complex.I * (modes j).modeIm x * Real.cos ((modes j).angularFreq * t) +
          Complex.I * (modes j).modeRe x * Real.sin ((modes j).angularFreq * t) -
          (modes j).modeIm x * Real.sin ((modes j).angularFreq * t)) := by
  rw [dmdEval_def]
  exact Finset.sum_congr rfl fun j _ ↦ (modes j).eval_eq_sum_sin_cos t x

/-- Real part $b e^{\mu t} (\phi^R(x) \cos(\omega t) - \phi^I(x) \sin(\omega t))$ of a DMD
mode evaluation. -/
theorem DmdMode.eval_re (m : DmdMode X) (t : ℝ) (x : X) :
    (m.eval t x).re =
      m.amplitude * Real.exp (m.growthRate * t) *
        (m.modeRe x * Real.cos (m.angularFreq * t) -
          m.modeIm x * Real.sin (m.angularFreq * t)) := by
  rw [eval_eq_sum_sin_cos, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  ring

/-- Imaginary part $b e^{\mu t} (\phi^I(x) \cos(\omega t) + \phi^R(x) \sin(\omega t))$ of a DMD
mode evaluation. -/
theorem DmdMode.eval_im (m : DmdMode X) (t : ℝ) (x : X) :
    (m.eval t x).im =
      m.amplitude * Real.exp (m.growthRate * t) *
        (m.modeIm x * Real.cos (m.angularFreq * t) +
          m.modeRe x * Real.sin (m.angularFreq * t)) := by
  rw [eval_eq_sum_sin_cos, ← Complex.ofReal_mul]
  simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  ring

/-- At $t = 0$, an isolated DMD mode with $b \neq 0$ and $\phi^I(x) \neq 0$ has nonzero
imaginary evaluation. -/
theorem DmdMode.eval_zero_im_ne_zero {m : DmdMode X} {x : X}
    (hb : m.amplitude ≠ 0) (him : m.modeIm x ≠ 0) : (m.eval 0 x).im ≠ 0 := by
  rw [eval_im]; simp [hb, him]

/-- Any oscillatory DMD mode with $b \neq 0$, $\boldsymbol{\phi}(x) \neq 0$, and $\omega \neq 0$
acquires a nonzero imaginary evaluation at some $t \in \mathbb{R}$ when isolated. -/
theorem DmdMode.exists_eval_im_ne_zero {m : DmdMode X} {x : X}
    (hb : m.amplitude ≠ 0) (hφ : m.spatialMode x ≠ 0) (hω : m.angularFreq ≠ 0) :
    ∃ t : ℝ, (m.eval t x).im ≠ 0 := by
  by_cases him : m.modeIm x ≠ 0
  · exact ⟨0, m.eval_zero_im_ne_zero hb him⟩
  · push Not at him
    have hre : m.modeRe x ≠ 0 := by
      intro hre0; apply hφ
      rw [m.spatialMode_eq_modeRe_add_modeIm x, hre0, him]; simp
    refine ⟨Real.pi / (2 * m.angularFreq), ?_⟩
    rw [eval_im, him]
    have hangle : m.angularFreq * (Real.pi / (2 * m.angularFreq)) = Real.pi / 2 := by
      field_simp [hω]
    rw [hangle, Real.sin_pi_div_two]
    simp only [zero_mul, mul_one, zero_add]
    exact mul_ne_zero (mul_ne_zero hb (Real.exp_ne_zero _)) hre

end Superposition

/-! ### Complex conjugate pairs and odd-rank real modes -/

section ConjugatePairs

variable {X : Type*}

@[simp, grind =]
theorem DmdMode.conj_conj (m : DmdMode X) : m.conj.conj = m := by ext <;> simp

@[simp, grind =]
theorem DmdMode.conj_eval (m : DmdMode X) (t : ℝ) (x : X) :
    m.conj.eval t x = starRingEnd ℂ (m.eval t x) := by simp [eval_def, ← Complex.exp_conj]

/-- Four-term trigonometric expansion of the conjugate DMD mode. -/
theorem DmdMode.conj_eval_eq_sum_sin_cos (m : DmdMode X) (t : ℝ) (x : X) :
    m.conj.eval t x =
      Real.exp (m.growthRate * t) * m.amplitude *
        (m.modeRe x * Real.cos (m.angularFreq * t) -
          Complex.I * m.modeIm x * Real.cos (m.angularFreq * t) -
          Complex.I * m.modeRe x * Real.sin (m.angularFreq * t) -
          m.modeIm x * Real.sin (m.angularFreq * t)) := by
  rw [m.conj.eval_eq_sum_sin_cos t x]
  simp only [conj_growthRate, conj_amplitude, conj_modeRe, conj_modeIm, conj_angularFreq,
    neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Summing a DMD mode with its complex conjugate cancels imaginary parts and doubles
$2 e^{\mu t} b (\phi^R \cos(\omega t) - \phi^I \sin(\omega t))$. -/
theorem DmdMode.eval_add_conj_eval (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x + m.conj.eval t x =
      ↑(2 * Real.exp (m.growthRate * t) * m.amplitude *
        (m.modeRe x * Real.cos (m.angularFreq * t) -
          m.modeIm x * Real.sin (m.angularFreq * t))) := by
  rw [m.eval_eq_sum_sin_cos t x, m.conj_eval_eq_sum_sin_cos t x]; push_cast; ring

/-- Exact cancellation of the imaginary part of a conjugate DMD mode pair. -/
@[grind =]
theorem DmdMode.eval_add_conj_eval_im (m : DmdMode X) (t : ℝ) (x : X) :
    (m.eval t x + m.conj.eval t x).im = 0 := by simp

/-- Self-conjugacy characterization: a DMD mode equals its own complex conjugate if and only if
$\boldsymbol{\phi}^I(x) = 0$ everywhere and $\omega = 0$. -/
theorem DmdMode.conj_eq_self_iff (m : DmdMode X) :
    m.conj = m ↔ (∀ x, m.modeIm x = 0) ∧ m.angularFreq = 0 := by
  rw [DmdMode.ext_iff]
  simp only [DmdMode.conj_spatialMode, DmdMode.conj_eigenvalue, DmdMode.conj_amplitude,
    and_true, funext_iff, Complex.conj_eq_iff_im, DmdMode.modeIm_def, DmdMode.angularFreq_def]

private lemma even_card_of_involutive_ne {α : Type*}
    (f : α → α) (hf : Function.Involutive f) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  intro s
  generalize hcard : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hs hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [Finset.card_empty] at hcard; subst hcard; exact Even.zero
    · have hfa : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne a ha, hs a ha⟩
      let s' := (s.erase a).erase (f a)
      have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa
      have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
      have hs'_closed : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx3, hx4⟩ := Finset.mem_erase.mp hx2
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_, hs x hx4⟩⟩
        · have hfx := congrArg f h; rw [hf x, hf a] at hfx; exact hx3 hfx
        · have hfx := congrArg f h; rw [hf x] at hfx; exact hx1 hfx
      obtain ⟨k, hk⟩ := ih s'.card (by omega) s' rfl hs'_closed
        fun x hx ↦ hne x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
      exact ⟨k + 1, by omega⟩

/-- Odd-rank conjugate-paired DMD models necessarily contain at least one self-conjugate mode. -/
theorem IsConjugatePaired.exists_self_conj_of_odd {r : ℕ} {modes : Fin r → DmdMode X}
    (hr : Odd r) (h : IsConjugatePaired modes) :
    ∃ j : Fin r, (modes j).conj = modes j := by
  rw [isConjugatePaired_iff] at h
  rcases h with ⟨σ, hσ, hconj⟩
  by_contra hnone
  push Not at hnone
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin r)), σ j ≠ j :=
    fun j _ hfix ↦ hnone j (by rw [← hconj j, hfix])
  have heven : Even (Finset.univ : Finset (Fin r)).card :=
    even_card_of_involutive_ne σ hσ Finset.univ (fun j _ ↦ Finset.mem_univ (σ j)) hne
  rw [Finset.card_univ, Fintype.card_fin] at heven; exact (Nat.not_even_iff_odd.mpr hr) heven

/-- Odd-rank conjugate-paired DMD models necessarily contain at least one purely real,
non-oscillatory mode with $\boldsymbol{\phi}_j^I = 0$ and $\omega_j = 0$. -/
theorem IsConjugatePaired.exists_real_mode_of_odd {r : ℕ} {modes : Fin r → DmdMode X}
    (hr : Odd r) (h : IsConjugatePaired modes) :
    ∃ j : Fin r, (∀ x, (modes j).modeIm x = 0) ∧ (modes j).angularFreq = 0 := by
  obtain ⟨j, hj⟩ := h.exists_self_conj_of_odd hr
  exact ⟨j, (DmdMode.conj_eq_self_iff (modes j)).mp hj⟩

/-- An odd-rank DMD model in which no mode is self-conjugate cannot be conjugate-paired. -/
theorem not_isConjugatePaired_of_odd_of_forall_ne_conj {r : ℕ} {modes : Fin r → DmdMode X}
    (hr : Odd r) (hne : ∀ j : Fin r, (modes j).conj ≠ modes j) :
    ¬ IsConjugatePaired modes := by
  intro h; obtain ⟨j, hj⟩ := h.exists_self_conj_of_odd hr; exact hne j hj

/-- An odd-rank DMD model in which every mode has $\omega_j \neq 0$ cannot be
conjugate-paired. -/
theorem not_isConjugatePaired_of_odd_of_angularFreq_ne_zero {r : ℕ} {modes : Fin r → DmdMode X}
    (hr : Odd r) (hω : ∀ j : Fin r, (modes j).angularFreq ≠ 0) :
    ¬ IsConjugatePaired modes := by
  intro h; obtain ⟨j, _, hjω⟩ := h.exists_real_mode_of_odd hr; exact hω j hjω

end ConjugatePairs

/-! ### Phasor notation, sign-discrepancy counterexample, and time-delay invariance -/

section PhasorNotation

variable {X : Type*}

/-- The real part of the complex DMD superposition `dmdEval` always equals `dmdRealSum`. -/
theorem dmdEval_re_eq_dmdRealSum {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    (dmdEval modes t x).re = dmdRealSum modes t x := by
  rw [dmdEval_def, dmdRealSum_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (modes j).eval_re t x

/-- For any conjugate-paired DMD mode family, the imaginary part of the superposition vanishes. -/
theorem IsConjugatePaired.dmdEval_im_eq_zero {r : ℕ} {modes : Fin r → DmdMode X}
    (h : IsConjugatePaired modes) (t : ℝ) (x : X) :
    (dmdEval modes t x).im = 0 := by
  rw [isConjugatePaired_iff] at h
  rcases h with ⟨σ, hσ, hconj⟩
  have hswap : ∑ j, ((modes j).eval t x).im = -∑ j, ((modes j).eval t x).im := by
    calc
      ∑ j, ((modes j).eval t x).im
          = ∑ j, ((modes (σ (σ j))).eval t x).im :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hσ j]
      _ = ∑ j, ((modes (σ j)).eval t x).im :=
            Equiv.sum_comp σ fun k ↦ ((modes (σ k)).eval t x).im
      _ = ∑ j, -((modes j).eval t x).im :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hconj j, DmdMode.conj_eval, Complex.conj_im]
      _ = -∑ j, ((modes j).eval t x).im := by rw [Finset.sum_neg_distrib]
  rw [dmdEval_def, Complex.im_sum]
  linarith

/-- For any conjugate-paired DMD mode family, `dmdEval` is strictly real and equals
`dmdRealSum`. -/
theorem IsConjugatePaired.dmdEval_eq_dmdRealSum {r : ℕ} {modes : Fin r → DmdMode X}
    (h : IsConjugatePaired modes) (t : ℝ) (x : X) :
    dmdEval modes t x = ↑(dmdRealSum modes t x) := by
  apply Complex.ext <;> simp [dmdEval_re_eq_dmdRealSum, h.dmdEval_im_eq_zero]

/-- Bridge expressing `DmdMode.phaseShift` directly as `Complex.arg (m.spatialMode x)`. -/
theorem DmdMode.phaseShift_eq_arg (m : DmdMode X) (x : X) :
    m.phaseShift x = Complex.arg (m.spatialMode x) := by
  rw [phaseShift_def, Real.arctan2_def, modeRe_def, modeIm_def, Complex.re_add_im]

/-- Explicit cosine-and-phase-shift sum representation of `dmdPhasorEval`. -/
theorem dmdPhasorEval_eq_sum_cos {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdPhasorEval modes t x =
      ∑ j, (modes j).amplitude * Real.exp ((modes j).growthRate * t) *
        √((modes j).modeRe x ^ 2 + (modes j).modeIm x ^ 2) *
        Real.cos ((modes j).angularFreq * t +
          Real.arctan2 ((modes j).modeIm x) ((modes j).modeRe x)) := by
  rw [dmdPhasorEval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [DmdMode.phasorEval_def, DmdMode.spatialPattern_def, DmdMode.waveform_def,
    DmdMode.phaseShift_def]
  ring

/-- The spatial pattern $\mathbf{S}(x)$ equals the complex norm $\|\boldsymbol{\phi}(x)\|$. -/
theorem DmdMode.spatialPattern_eq_norm (m : DmdMode X) (x : X) :
    m.spatialPattern x = ‖m.spatialMode x‖ := by
  rw [spatialPattern_def, Complex.norm_def, Complex.normSq_apply, modeRe_def, modeIm_def]; ring_nf

/-- The spatial pattern $\mathbf{S}(x)$ is everywhere nonnegative. -/
theorem DmdMode.spatialPattern_nonneg (m : DmdMode X) (x : X) : 0 ≤ m.spatialPattern x :=
  spatialPattern_def m x ▸ Real.sqrt_nonneg _

/-- The spatial pattern $\mathbf{S}(x)$ is strictly positive if and only if
$\boldsymbol{\phi}(x) \neq 0$. -/
theorem DmdMode.spatialPattern_pos_iff (m : DmdMode X) (x : X) :
    0 < m.spatialPattern x ↔ m.spatialMode x ≠ 0 := by rw [spatialPattern_eq_norm, norm_pos_iff]

@[simp, grind =]
theorem DmdMode.conj_spatialPattern (m : DmdMode X) (x : X) :
    m.conj.spatialPattern x = m.spatialPattern x := by
  rw [spatialPattern_eq_norm, spatialPattern_eq_norm, conj_spatialMode, Complex.norm_conj]

/-- Stationary-phase characterization: $\mathbf{S}(x) = \boldsymbol{\phi}^R(x)$ if and only
if $\boldsymbol{\phi}^I(x) = 0$ and $0 \le \boldsymbol{\phi}^R(x)$. -/
theorem DmdMode.spatialPattern_eq_modeRe_iff (m : DmdMode X) (x : X) :
    m.spatialPattern x = m.modeRe x ↔ m.modeIm x = 0 ∧ 0 ≤ m.modeRe x := by
  rw [spatialPattern_def]
  constructor
  · intro h
    have hnonneg : 0 ≤ m.modeRe x := h ▸ Real.sqrt_nonneg _
    have hsq : m.modeRe x ^ 2 + m.modeIm x ^ 2 = m.modeRe x ^ 2 := by
      calc m.modeRe x ^ 2 + m.modeIm x ^ 2
          = √(m.modeRe x ^ 2 + m.modeIm x ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ = m.modeRe x ^ 2 := by rw [h]
    exact ⟨sq_eq_zero_iff.mp (by linarith), hnonneg⟩
  · rintro ⟨him, hre⟩; simp [him, Real.sqrt_sq hre]

/-- Uniform amplitude bound $|\boldsymbol{\mathcal{W}}(t, x)| \le 1$ on the DMD waveform. -/
theorem DmdMode.abs_waveform_le_one (m : DmdMode X) (t : ℝ) (x : X) : |m.waveform t x| ≤ 1 :=
  waveform_def m t x ▸ Real.abs_cos_le_one _

/-- Lower bound $-1 \le \boldsymbol{\mathcal{W}}(t, x)$ on the DMD waveform. -/
theorem DmdMode.waveform_neg_one_le (m : DmdMode X) (t : ℝ) (x : X) : -1 ≤ m.waveform t x :=
  waveform_def m t x ▸ Real.neg_one_le_cos _

/-- Upper bound $\boldsymbol{\mathcal{W}}(t, x) \le 1$ on the DMD waveform. -/
theorem DmdMode.waveform_le_one (m : DmdMode X) (t : ℝ) (x : X) : m.waveform t x ≤ 1 :=
  waveform_def m t x ▸ Real.cos_le_one _

@[simp, grind =]
theorem DmdMode.waveform_zero (m : DmdMode X) (x : X) :
    m.waveform 0 x = Real.cos (m.phaseShift x) := by simp [waveform_def]

/-- Temporal periodicity of the DMD waveform with period $2 \pi / \omega$ for $\omega \neq 0$. -/
theorem DmdMode.waveform_periodic (m : DmdMode X) (hω : m.angularFreq ≠ 0) (t : ℝ) (x : X) :
    m.waveform (t + 2 * Real.pi / m.angularFreq) x = m.waveform t x := by
  rw [waveform_def, waveform_def, mul_add, mul_div_cancel₀ _ hω, add_right_comm,
    Real.cos_add_two_pi]

/-- Unconditional conjugation invariance of the spatiotemporal waveform, including at zeros and
along the negative real branch cut. -/
@[simp, grind =]
theorem DmdMode.conj_waveform (m : DmdMode X) (t : ℝ) (x : X) :
    m.conj.waveform t x = m.waveform t x := by
  rw [waveform_def, waveform_def, conj_angularFreq, phaseShift_def, phaseShift_def,
    conj_modeIm, conj_modeRe, arctan2_neg_left]
  split_ifs with hπ
  · rw [hπ, Real.cos_add_pi, Real.cos_add_pi, neg_mul, Real.cos_neg]
  · have hneg : -m.angularFreq * t + -Real.arctan2 (m.modeIm x) (m.modeRe x) =
        -(m.angularFreq * t + Real.arctan2 (m.modeIm x) (m.modeRe x)) := by ring
    rw [hneg, Real.cos_neg]

private lemma DmdMode.spatialPattern_mul_waveform_eq (m : DmdMode X) (t : ℝ) (x : X) :
    m.spatialPattern x * m.waveform t x =
      m.modeRe x * Real.cos (m.angularFreq * t) -
        m.modeIm x * Real.sin (m.angularFreq * t) := by
  rw [spatialPattern_def, waveform_def, phaseShift_def, mul_cos_sub_mul_sin]

/-- Fundamental single-mode phasor identity: `(m.eval t x).re = m.phasorEval t x`. -/
theorem DmdMode.eval_re_eq_phasorEval (m : DmdMode X) (t : ℝ) (x : X) :
    (m.eval t x).re = m.phasorEval t x := by
  rw [eval_re, ← spatialPattern_mul_waveform_eq, phasorEval_def]; ring

/-- Equal half-amplitude splitting: a DMD mode and its conjugate carry identical phasor
evaluations. -/
@[simp, grind =]
theorem DmdMode.conj_phasorEval (m : DmdMode X) (t : ℝ) (x : X) :
    m.conj.phasorEval t x = m.phasorEval t x := by simp [phasorEval_def]

/-- Equality between `dmdPhasorEval` and `dmdRealSum`. -/
theorem dmdPhasorEval_eq_dmdRealSum {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdPhasorEval modes t x = dmdRealSum modes t x := by
  rw [← dmdEval_re_eq_dmdRealSum, dmdEval_def, dmdPhasorEval_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ ((modes j).eval_re_eq_phasorEval t x).symm

/-- For any conjugate-paired DMD mode family, `dmdEval` equals `↑(dmdPhasorEval modes t x)`. -/
theorem IsConjugatePaired.dmdEval_eq_dmdPhasorEval {r : ℕ} {modes : Fin r → DmdMode X}
    (h : IsConjugatePaired modes) (t : ℝ) (x : X) :
    dmdEval modes t x = ↑(dmdPhasorEval modes t x) := by
  rw [dmdPhasorEval_eq_dmdRealSum, h.dmdEval_eq_dmdRealSum]

/-- Reconstruction of a single conjugate pair:
$\tilde{\mathbf{x}}_j(t) + \tilde{\mathbf{x}}_j^*(t) = 2 b_j \mathbf{S}_j(x)
\boldsymbol{\mathcal{W}}_j(t, x) e^{\mu_j t}$. -/
theorem DmdMode.eval_add_conj_eval_eq_two_phasorEval (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x + m.conj.eval t x =
      ↑(2 * m.amplitude * m.spatialPattern x * m.waveform t x * Real.exp (m.growthRate * t)) := by
  rw [eval_add_conj_eval, ← spatialPattern_mul_waveform_eq]; congr 1; ring

/-- Explicit cosine-and-norm form of a single conjugate-pair reconstruction. -/
theorem DmdMode.eval_add_conj_eval_eq_two_cos (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x + m.conj.eval t x =
      ↑(2 * m.amplitude * Real.exp (m.growthRate * t) *
        √(m.modeRe x ^ 2 + m.modeIm x ^ 2) *
        Real.cos (m.angularFreq * t + Real.arctan2 (m.modeIm x) (m.modeRe x))) := by
  rw [eval_add_conj_eval_eq_two_phasorEval, spatialPattern_def, waveform_def, phaseShift_def]
  congr 1; ring

/-! ### Counterexample to the intermediate minus-sign display -/

/-- Base oscillatory DMD mode $\boldsymbol{\phi}(x) = i$, $\lambda = i$, $b = 1$ on $\mathbb{R}$. -/
def erratumBaseMode : DmdMode ℝ where
  spatialMode := fun _ ↦ Complex.I
  eigenvalue := Complex.I
  amplitude := 1

/-- Strict rank-2 conjugate-pair DMD family on $\mathbb{R}$ built from `erratumBaseMode`. -/
def erratumConjPairModes : Fin 2 → DmdMode ℝ :=
  fun j ↦ if j = 0 then erratumBaseMode else erratumBaseMode.conj

/-- Unfolding identity for `erratumBaseMode`. -/
theorem erratumBaseMode_def : erratumBaseMode = ⟨fun _ ↦ Complex.I, Complex.I, 1⟩ := by rfl

/-- Unfolding identity for `erratumConjPairModes`. -/
theorem erratumConjPairModes_def (j : Fin 2) :
    erratumConjPairModes j = if j = 0 then erratumBaseMode else erratumBaseMode.conj := by rfl

@[simp, grind =]
theorem erratumConjPairModes_zero : erratumConjPairModes 0 = erratumBaseMode := by rfl

@[simp, grind =]
theorem erratumConjPairModes_one : erratumConjPairModes 1 = erratumBaseMode.conj := by rfl

/-- `erratumConjPairModes` forms a valid conjugate-paired DMD family via `Equiv.swap 0 1`. -/
theorem erratumConjPairModes_isConjugatePaired : IsConjugatePaired erratumConjPairModes := by
  rw [isConjugatePaired_iff]
  refine ⟨Equiv.swap 0 1, fun j ↦ Equiv.swap_apply_self 0 1 j, ?_⟩
  rw [Fin.forall_fin_two]; simp [erratumConjPairModes_def]

/-- Both modes in `erratumConjPairModes` have strictly positive amplitude $b_j = 1 > 0$. -/
theorem erratumConjPairModes_amplitude_pos (j : Fin 2) :
    0 < (erratumConjPairModes j).amplitude := by fin_cases j <;> simp [erratumBaseMode_def]

/-- `erratumBaseMode` is strictly distinct from its complex conjugate. -/
theorem erratumBaseMode_ne_conj : erratumBaseMode ≠ erratumBaseMode.conj := by
  intro h; have him := congrArg (fun m ↦ m.eigenvalue.im) h
  norm_num [erratumBaseMode_def] at him

/-- The two ranks of `erratumConjPairModes` are distinct modes. -/
theorem erratumConjPairModes_zero_ne_one : erratumConjPairModes 0 ≠ erratumConjPairModes 1 :=
  erratumBaseMode_ne_conj

/-- Every mode in `erratumConjPairModes` has a nowhere-vanishing spatial mode. -/
theorem erratumConjPairModes_spatialMode_ne_zero (j : Fin 2) (x : ℝ) :
    (erratumConjPairModes j).spatialMode x ≠ 0 := by
  fin_cases j <;> simp [erratumBaseMode_def, Complex.I_ne_zero]

/-- At $t = \pi / 2$, `dmdEval erratumConjPairModes (Real.pi / 2) x = -2`. -/
theorem erratumConjPairModes_dmdEval_pi_div_two (x : ℝ) :
    dmdEval erratumConjPairModes (Real.pi / 2) x = -2 := by
  rw [dmdEval_def, Fin.sum_univ_two, erratumConjPairModes_zero, erratumConjPairModes_one,
    DmdMode.eval_add_conj_eval]
  simp [erratumBaseMode_def]

/-- At $t = \pi / 2$, `dmdPhasorEval erratumConjPairModes (Real.pi / 2) x = -2`. -/
theorem erratumConjPairModes_dmdPhasorEval_pi_div_two (x : ℝ) :
    dmdPhasorEval erratumConjPairModes (Real.pi / 2) x = -2 := by
  have h := erratumConjPairModes_isConjugatePaired.dmdEval_eq_dmdPhasorEval (Real.pi / 2) x
  rw [erratumConjPairModes_dmdEval_pi_div_two] at h
  exact Complex.ofReal_injective (by simpa using h.symm)

/-- At $t = \pi / 2$, `dmdRealSum erratumConjPairModes (Real.pi / 2) x = -2`. -/
theorem erratumConjPairModes_dmdRealSum_pi_div_two (x : ℝ) :
    dmdRealSum erratumConjPairModes (Real.pi / 2) x = -2 := by
  rw [← dmdPhasorEval_eq_dmdRealSum, erratumConjPairModes_dmdPhasorEval_pi_div_two]

/-- At $t = \pi / 2$, the minus-sign cosine sum evaluates to $2$ on `erratumConjPairModes`. -/
theorem erratumConjPairModes_minus_sum_eq_two (x : ℝ) :
    (∑ j : Fin 2, (erratumConjPairModes j).amplitude *
      Real.exp ((erratumConjPairModes j).growthRate * (Real.pi / 2)) *
      (erratumConjPairModes j).spatialPattern x *
      Real.cos ((erratumConjPairModes j).angularFreq * (Real.pi / 2) -
        Real.arctan2 ((erratumConjPairModes j).modeIm x) ((erratumConjPairModes j).modeRe x))) =
      2 := by
  rw [Fin.sum_univ_two]
  simp [erratumBaseMode_def, DmdMode.spatialPattern_def, Real.arctan2_def]; norm_num

/-- At $t = \pi / 2$, the minus-sign cosine sum disagrees with `dmdRealSum` on
`erratumConjPairModes`. -/
theorem erratumConjPairModes_minus_sum_ne_dmdRealSum (x : ℝ) :
    (∑ j : Fin 2, (erratumConjPairModes j).amplitude *
      Real.exp ((erratumConjPairModes j).growthRate * (Real.pi / 2)) *
      (erratumConjPairModes j).spatialPattern x *
      Real.cos ((erratumConjPairModes j).angularFreq * (Real.pi / 2) -
        Real.arctan2 ((erratumConjPairModes j).modeIm x) ((erratumConjPairModes j).modeRe x))) ≠
      dmdRealSum erratumConjPairModes (Real.pi / 2) x := by
  rw [erratumConjPairModes_minus_sum_eq_two, erratumConjPairModes_dmdRealSum_pi_div_two]; norm_num

/-! ### Time-delay embedding invariance -/

@[simp, grind =]
theorem DmdMode.timeDelay_zero (m : DmdMode X) : m.timeDelay 0 = m := by ext <;> simp

/-- Semigroup property of time-delay shifts on DMD modes. -/
theorem DmdMode.timeDelay_timeDelay (m : DmdMode X) (τ₁ τ₂ : ℝ) :
    (m.timeDelay τ₁).timeDelay τ₂ = m.timeDelay (τ₁ + τ₂) := by
  ext x <;> simp [mul_assoc, ← Complex.exp_add, Complex.ofReal_add, mul_add]

/-- Time-delay embedding commutes with mode conjugation. -/
theorem DmdMode.conj_timeDelay (m : DmdMode X) (τ : ℝ) :
    (m.timeDelay τ).conj = m.conj.timeDelay τ := by ext x <;> simp [← Complex.exp_conj]

/-- Evaluating `(m.timeDelay τ)` at $t$ recovers `m.eval (t + τ) x`. -/
theorem DmdMode.timeDelay_eval (m : DmdMode X) (τ t : ℝ) (x : X) :
    (m.timeDelay τ).eval t x = m.eval (t + τ) x := by
  rw [eval_def, eval_def, timeDelay_spatialMode, timeDelay_eigenvalue, timeDelay_amplitude]
  have hadd : m.eigenvalue * τ + m.eigenvalue * t = m.eigenvalue * ↑(t + τ) := by push_cast; ring
  rw [mul_assoc (m.spatialMode x), ← Complex.exp_add, hadd]

/-- Under a time-delay shift $\tau$, the spatial pattern scales uniformly by $e^{\mu \tau}$. -/
theorem DmdMode.timeDelay_spatialPattern (m : DmdMode X) (τ : ℝ) (x : X) :
    (m.timeDelay τ).spatialPattern x = Real.exp (m.growthRate * τ) * m.spatialPattern x := by
  rw [spatialPattern_eq_norm, spatialPattern_eq_norm, timeDelay_spatialMode, norm_mul,
    Complex.norm_exp, show (m.eigenvalue * τ).re = m.growthRate * τ by simp [growthRate_def],
    mul_comm]

/-- For neutral modes ($\mu = 0$), $\mathbf{S}(x)$ is invariant under arbitrary time delays. -/
theorem DmdMode.timeDelay_spatialPattern_of_growthRate_eq_zero (m : DmdMode X)
    (hμ : m.growthRate = 0) (τ : ℝ) (x : X) :
    (m.timeDelay τ).spatialPattern x = m.spatialPattern x := by
  rw [timeDelay_spatialPattern, hμ, zero_mul, Real.exp_zero, one_mul]

/-- Evaluating `(m.timeDelay τ).phasorEval (t - τ) x` recovers `m.phasorEval t x`. -/
theorem DmdMode.timeDelay_phasorEval_sub (m : DmdMode X) (τ t : ℝ) (x : X) :
    (m.timeDelay τ).phasorEval (t - τ) x = m.phasorEval t x := by
  rw [← eval_re_eq_phasorEval, timeDelay_eval, sub_add_cancel, eval_re_eq_phasorEval]

/-- Product invariance $\mathbf{S}(x) \boldsymbol{\mathcal{W}}_\tau(t - \tau, x) =
\mathbf{S}(x) \boldsymbol{\mathcal{W}}(t, x)$ at all points. -/
theorem DmdMode.spatialPattern_mul_timeDelay_waveform_sub (m : DmdMode X) (τ t : ℝ) (x : X) :
    m.spatialPattern x * (m.timeDelay τ).waveform (t - τ) x =
      m.spatialPattern x * m.waveform t x := by
  let m₁ : DmdMode X := ⟨m.spatialMode, m.eigenvalue, 1⟩
  have hg : m₁.growthRate = m.growthRate := by simp [m₁, growthRate_def]
  have hs : m₁.spatialPattern x = m.spatialPattern x := by
    simp [m₁, spatialPattern_def, modeRe_def, modeIm_def]
  have hw₁ : (m₁.timeDelay τ).waveform (t - τ) x = (m.timeDelay τ).waveform (t - τ) x := by
    simp [m₁, waveform_def, phaseShift_def, angularFreq_def, modeRe_def, modeIm_def]
  have hw₂ : m₁.waveform t x = m.waveform t x := by
    simp [m₁, waveform_def, phaseShift_def, angularFreq_def, modeRe_def, modeIm_def]
  have hre := m₁.timeDelay_phasorEval_sub τ t x
  rw [phasorEval_def, phasorEval_def, timeDelay_amplitude, timeDelay_growthRate,
    m₁.timeDelay_spatialPattern, hg, hs, hw₁, hw₂, one_mul, one_mul] at hre
  have hexp : Real.exp (m.growthRate * τ) * Real.exp (m.growthRate * (t - τ)) =
      Real.exp (m.growthRate * t) := by rw [← Real.exp_add]; ring_nf
  exact mul_right_cancel₀ (Real.exp_ne_zero _) (by
    linear_combination hre - m.spatialPattern x * (m.timeDelay τ).waveform (t - τ) x * hexp)

/-- Time-delay invariance of the spatiotemporal waveform at nonzero spatial points. -/
theorem DmdMode.timeDelay_waveform_sub {m : DmdMode X} {x : X} (hφ : m.spatialMode x ≠ 0)
    (τ t : ℝ) : (m.timeDelay τ).waveform (t - τ) x = m.waveform t x :=
  mul_left_cancel₀ ((m.spatialPattern_pos_iff x).mpr hφ).ne'
    (m.spatialPattern_mul_timeDelay_waveform_sub τ t x)

/-- Forward time-shift form of waveform delay invariance at nonzero spatial points. -/
theorem DmdMode.timeDelay_waveform {m : DmdMode X} {x : X} (hφ : m.spatialMode x ≠ 0)
    (τ t : ℝ) : (m.timeDelay τ).waveform t x = m.waveform (t + τ) x := by
  simpa [add_sub_cancel_right] using m.timeDelay_waveform_sub hφ τ (t + τ)

/-- Sharpness of `m.spatialMode x ≠ 0` in `DmdMode.timeDelay_waveform_sub` at a spatial node. -/
theorem DmdMode.timeDelay_waveform_sub_ne_of_zero_spatialMode (x : X) :
    ((DmdMode.mk 0 Complex.I 1 : DmdMode X).timeDelay (Real.pi / 2)).waveform
        (Real.pi / 2 - Real.pi / 2) x ≠
      (DmdMode.mk 0 Complex.I 1 : DmdMode X).waveform (Real.pi / 2) x := by
  simp [DmdMode.timeDelay_def, DmdMode.waveform_def, DmdMode.phaseShift_def,
    DmdMode.modeIm_def, DmdMode.modeRe_def, DmdMode.angularFreq_def]

end PhasorNotation

end Papers.arxiv_2509_03183
