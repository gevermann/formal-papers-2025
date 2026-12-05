module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.PfaffianQMC
public import Papers.arxiv_2511_13581.MatrixCalculus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Quadratic Variations and Untransformed Evolution SDE for $U$

Formalizes the first half of Section 5.2 (Theorem 5.3(a, b), lines 1950–2050, eqs. 2.22, 3.20,
3.24, 3.31–3.32, 6.23) of Lehmann (2025), *Thermodynamics of the Fermi-Hubbard Model through
Stochastic Calculus and Girsanov Transformation* (`arXiv:2511.13581v1`).

All Gaussian moments, quadratic variations, and cross-channel orthogonalities are derived
genuinely by integrating against `siteGaussianMeasure Γ`, `hubbardStepMeasure Γ`, and
`hubbardQMCMeasure Γ k` under standard Lean axioms.

## Main declarations

- `brownianDiag`, `theorem_5_3_b_integral`, `tendsto_L2_quadraticVariation_hubbardQMC`,
  `tendsto_L2_brownianDiag_quadraticVariation`: diagonal Brownian increment $dx$ and
  quadratic-variation identities in expectation and in $L^2(\mathrm{d}P_k)$.
- `dBx`, `dBy`, `dBz`, `stepDB`, `integrable_stepDB`, `integral_stepDB_eq_zero`,
  `integrable_and_integral_stepDB_mul_mat_mul_stepDB`, `integral_channel_dB_sq`,
  `integral_stepDB_mul_self`, `integral_stepDB_mul_G_mul_stepDB`: three-channel Brownian
  increment matrices and their Gaussian quadratic variations on `hubbardStepMeasure Γ`.
- `stepChannelComm`, `untransformedStepU`, `hubbardStepDh_eq_h0_add_stepDB`,
  `thermoEvolution_append_hubbardStepList`, `integrable_and_integral_stepChannelComm_eq_zero`,
  `theorem_5_3_a_one_factor_isBigO`, `theorem_5_3_a_four_factor_isBigO`,
  `theorem_5_3_a_integral_step`: one-factor and four-factor pathwise $O(\tau^3)$ expansions and
  Gaussian expectation identity for the thermodynamic evolution matrix $U$.

## Source correspondence

- **Section 5.2, Theorem 5.3(b)** (`arXiv:2511.13581v1`, eq. `eq:3.32`, lines 1975–2010):
  `theorem_5_3_b_integral`, `tendsto_L2_quadraticVariation_hubbardQMC`,
  `tendsto_L2_brownianDiag_quadraticVariation`.
- **Section 5.2, Channel Brownian increments** (`arXiv:2511.13581v1`, eq. `eq:3.31`,
  lines 1970–2005, 2082): `dBx`, `dBy`, `dBz`, `stepDB`, `integral_channel_dB_sq`,
  `integral_stepDB_mul_self`, `integral_stepDB_mul_G_mul_stepDB`.
- **Section 5.2, Theorem 5.3(a)** (`arXiv:2511.13581v1`, eqs. `eq:3.20`, `eq:3.24`, `eq:6.23`,
  lines 1984–2035): `thermoEvolution_append_hubbardStepList`, `untransformedStepU`,
  `theorem_5_3_a_one_factor_isBigO`, `theorem_5_3_a_four_factor_isBigO`,
  `theorem_5_3_a_integral_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13581

open scoped Matrix Matrix.Norms.Operator
open Filter Topology MeasureTheory ProbabilityTheory

/-- Local `ENormedAddCommMonoid` instance on matrices from the operator norm. -/
noncomputable local instance instENormedAddCommMonoidUntransformed {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddCommMonoid (Matrix m n ℂ) :=
  NormedAddCommGroup.toENormedAddCommMonoid

/-! ### Section 1: Genuine Gaussian Moments, Quadratic Variation, and Theorem 5.3(b) -/

section GaussianMomentsAndTheorem53b

private lemma integral_sq_gaussianReal_std :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

private lemma integrable_pow_four_gaussianReal_std :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  have h4 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_rpow
    (by norm_num) (by simp)
  refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [id_eq]
  rw [ENNReal.coe_toReal, show ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
  ring

private lemma measurePreserving_eval_pair {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun ω : ι → X ↦ (ω i, ω j)) (Measure.pi fun _ : ι ↦ μ) (μ.prod μ) := by
  classical
  have hm : Measurable (fun ω : ι → X ↦ (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hm, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht)]
  let g : ι → Set X := Function.update (Function.update (fun _ : ι ↦ Set.univ) i s) j t
  have hpre : (fun ω : ι → X ↦ (ω i, ω j)) ⁻¹' (s ×ˢ t) = Set.univ.pi g := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, g]
    refine ⟨fun ⟨hi, hj⟩ k ↦ ?_, fun hall ↦ ⟨by simpa [g, Function.update_of_ne hij] using hall i,
      by simpa [g] using hall j⟩⟩
    by_cases hkj : k = j
    · subst hkj; simpa using hj
    · rw [Function.update_of_ne hkj]; by_cases hki : k = i
      · subst hki; simpa using hi
      · simp [Function.update_of_ne hki]
  have hij_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hij_mem,
    show g i = s by simp [g, Function.update_of_ne hij], show g j = t by simp [g],
    Finset.prod_eq_one fun k hk ↦ by
      simp [g, Function.update_of_ne (Finset.mem_erase.mp hk).1,
        Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1], mul_one]

/-- Integrability of single-site coordinate $\phi \mapsto \phi_i$ under `siteGaussianMeasure Γ`. -/
theorem integrable_eval_siteGaussianMeasure {Γ : Type*} [Fintype Γ] (i : Γ) :
    Integrable (fun φ : Γ → ℝ ↦ φ i) (siteGaussianMeasure Γ) :=
  (measurePreserving_eval (μ := fun _ : Γ ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)

/-- First Gaussian moment $\int \phi_i\,\mathrm{d}P(\phi) = 0$ under `siteGaussianMeasure Γ`. -/
theorem integral_eval_siteGaussianMeasure {Γ : Type*} [Fintype Γ] (i : Γ) :
    ∫ φ, φ i ∂siteGaussianMeasure Γ = 0 := by
  have hsg : siteGaussianMeasure Γ = Measure.pi fun _ : Γ ↦ gaussianReal 0 1 := rfl
  rw [hsg]
  have hmp := measurePreserving_eval (μ := fun _ : Γ ↦ gaussianReal 0 1) i
  have hmap := integral_map (μ := Measure.pi fun _ : Γ ↦ gaussianReal 0 1)
    (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  rw [hmp.map_eq, integral_id_gaussianReal] at hmap
  exact hmap.symm

private lemma integrable_pow_four_siteGaussianMeasure {Γ : Type*} [Fintype Γ] (i : Γ) :
    Integrable (fun φ : Γ → ℝ ↦ φ i ^ 4) (siteGaussianMeasure Γ) :=
  (measurePreserving_eval (μ := fun _ : Γ ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
    integrable_pow_four_gaussianReal_std

/-- Integrability of $\phi \mapsto \phi_i \phi_j$ under `siteGaussianMeasure Γ`. -/
theorem integrable_mul_siteGaussianMeasure {Γ : Type*} [Fintype Γ] (i j : Γ) :
    Integrable (fun φ : Γ → ℝ ↦ φ i * φ j) (siteGaussianMeasure Γ) := by
  refine ((((integrable_const (1 : ℝ)).add (integrable_pow_four_siteGaussianMeasure i)).add
    (integrable_pow_four_siteGaussianMeasure j)).div_const 2).mono'
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hab : |φ i * φ j| ^ 2 = φ i ^ 2 * φ j ^ 2 := by rw [sq_abs]; ring
  have hid : (φ i ^ 2 - φ j ^ 2) ^ 2 = φ i ^ 4 + φ j ^ 4 - 2 * (φ i ^ 2 * φ j ^ 2) := by ring
  nlinarith [sq_nonneg (|φ i * φ j| - 1), sq_nonneg (φ i ^ 2 - φ j ^ 2),
    sq_nonneg (φ i ^ 2), sq_nonneg (φ j ^ 2)]

/-- Genuine Gaussian covariance $\int \phi_i \phi_j\,\mathrm{d}P(\phi) = \delta_{ij}$ under
`siteGaussianMeasure Γ`. -/
theorem integral_mul_siteGaussianMeasure {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (i j : Γ) :
    ∫ φ, φ i * φ j ∂siteGaussianMeasure Γ = if i = j then 1 else 0 := by
  have hsg : siteGaussianMeasure Γ = Measure.pi fun _ : Γ ↦ gaussianReal 0 1 := rfl
  rw [hsg]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hmp := measurePreserving_eval (μ := fun _ : Γ ↦ gaussianReal 0 1) i
    have hmap := integral_map (μ := Measure.pi fun _ : Γ ↦ gaussianReal 0 1)
      (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [hmp.map_eq] at hmap
    simpa [Function.eval, sq] using hmap.symm.trans integral_sq_gaussianReal_std
  · simp only [hij, ↓reduceIte]
    have hmp := measurePreserving_eval_pair (gaussianReal 0 1) hij
    have hmap := integral_map (μ := Measure.pi fun _ : Γ ↦ gaussianReal 0 1)
      hmp.measurable.aemeasurable (f := fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((measurable_fst.mul measurable_snd).aestronglyMeasurable)
    rw [hmp.map_eq, integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      integral_id_gaussianReal, mul_zero] at hmap
    exact hmap.symm

/-- Complex-valued first Gaussian moment $\int (\phi_i : \mathbb{C})\,\mathrm{d}P(\phi) = 0$. -/
theorem integral_complex_eval_siteGaussianMeasure {Γ : Type*} [Fintype Γ] (i : Γ) :
    ∫ φ, (φ i : ℂ) ∂siteGaussianMeasure Γ = 0 := by
  simpa [integral_eval_siteGaussianMeasure] using
    Complex.ofRealCLM.integral_comp_comm (integrable_eval_siteGaussianMeasure i)

/-- Complex-valued Gaussian covariance
$\int (\phi_i : \mathbb{C})(\phi_j : \mathbb{C})\,\mathrm{d}P(\phi) = \delta_{ij}$. -/
theorem integral_complex_mul_siteGaussianMeasure {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (i j : Γ) :
    ∫ φ, (φ i : ℂ) * (φ j : ℂ) ∂siteGaussianMeasure Γ = if i = j then 1 else 0 := by
  have h := Complex.ofRealCLM.integral_comp_comm (integrable_mul_siteGaussianMeasure i j)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, integral_mul_siteGaussianMeasure] at h
  rw [h]; split_ifs <;> simp

private def matrixEntryCLM {m n : Type*} (p : m) (q : n) :
    Matrix m n ℂ →L[ℝ] ℂ where
  toFun M := M p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply q).comp (continuous_apply p)

private lemma integrable_matrix_of_entries {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype n] {μ : Measure Ω} {F : Ω → Matrix m n ℂ}
    (h : ∀ p q, Integrable (fun ω ↦ F ω p q) μ) : Integrable F μ := by
  classical
  rw [show F = fun ω ↦ ∑ p : m, ∑ q : n, F ω p q • Matrix.single p q (1 : ℂ) from funext fun ω ↦ by
    ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]]
  exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (h p q).smul_const _

private lemma integral_matrix_apply {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} {F : Ω → Matrix m n ℂ} (hF : Integrable F μ) (p : m) (q : n) :
    (∫ ω, F ω ∂μ) p q = ∫ ω, F ω p q ∂μ :=
  ((matrixEntryCLM p q).integral_comp_comm hF).symm

/-- Diagonal Brownian increment matrix $dx = \mathrm{diag}(\sqrt{dt}\,\phi_j)_{j \in \Gamma}$. -/
noncomputable def brownianDiag {Γ : Type*} [DecidableEq Γ] (dt : ℝ) (φ : Γ → ℝ) :
    Matrix Γ Γ ℂ :=
  Matrix.diagonal fun j ↦ ((Real.sqrt dt * φ j : ℝ) : ℂ)

theorem brownianDiag_def {Γ : Type*} [DecidableEq Γ] (dt : ℝ) (φ : Γ → ℝ) :
    brownianDiag dt φ = Matrix.diagonal fun j ↦ ((Real.sqrt dt * φ j : ℝ) : ℂ) := by rfl

@[simp]
theorem brownianDiag_apply {Γ : Type*} [DecidableEq Γ] (dt : ℝ) (φ : Γ → ℝ) (i j : Γ) :
    brownianDiag dt φ i j = if i = j then ((Real.sqrt dt * φ i : ℝ) : ℂ) else 0 := by
  simp [brownianDiag, Matrix.diagonal_apply]

/-- Gaussian quadratic-variation expectation for diagonal Brownian increments: for $dt \ge 0$
and every matrix $A \in \mathbb{C}^{\Gamma \times \Gamma}$,
$\int dx\,A\,dx\,\mathrm{d}P(\phi) = dt\,\mathrm{diag}[A]$. -/
theorem theorem_5_3_b_integral {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {dt : ℝ} (hdt : 0 ≤ dt)
    (A : Matrix Γ Γ ℂ) :
    ∫ φ, brownianDiag dt φ * A * brownianDiag dt φ ∂siteGaussianMeasure Γ =
      (dt : ℂ) • diagExtract A := by
  have hentry (p q : Γ) (φ : Γ → ℝ) : (brownianDiag dt φ * A * brownianDiag dt φ) p q =
      ((dt : ℂ) * A p q) * ((φ p : ℂ) * (φ q : ℂ)) := by
    simp only [brownianDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_mul]
    have hsq : ((Real.sqrt dt : ℝ) : ℂ) * ((Real.sqrt dt : ℝ) : ℂ) = (dt : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdt]
    linear_combination A p q * (φ p : ℂ) * (φ q : ℂ) * hsq
  have hint : Integrable (fun φ ↦ brownianDiag dt φ * A * brownianDiag dt φ)
      (siteGaussianMeasure Γ) :=
    integrable_matrix_of_entries fun p q ↦ by
      simp_rw [hentry p q]
      exact ((integrable_mul_siteGaussianMeasure p q).ofReal.congr
        (Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_mul _ _)).const_mul _
  ext p q; rw [integral_matrix_apply hint p q]; simp_rw [hentry p q]
  rw [integral_const_mul, integral_complex_mul_siteGaussianMeasure, Matrix.smul_apply,
    diagExtract_apply, smul_eq_mul]
  split_ifs with hpq
  · subst hpq; ring
  · simp

/-- Pathwise quadratic-variation convergence in $L^2(\mathrm{d}P_k)$: for $0 \le \beta$, as
$k \to \infty$, $\sum_{\ell=1}^k dx_{\ell,i} dx_{\ell,j} \to \delta_{ij}\beta$ in
$L^2(\mathrm{hubbardQMCMeasure}\;\Gamma\;k)$. -/
theorem tendsto_L2_quadraticVariation_hubbardQMC {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {β : ℝ} (hβ : 0 ≤ β) (i j : Γ) :
    Tendsto (fun k : ℕ ↦ ∫ ω : HubbardPathNoise Γ k,
        (∑ ℓ : Fin k, (Real.sqrt (β / k) * (ω ℓ).1 i) * (Real.sqrt (β / k) * (ω ℓ).1 j) -
          if i = j then β else 0) ^ 2 ∂hubbardQMCMeasure Γ k)
      atTop (𝓝 0) := by
  let δ : ℝ := if i = j then 1 else 0
  let Y : HubbardStepNoise Γ → ℝ := fun st ↦ st.1 i * st.1 j - δ
  have hm_step : hubbardStepMeasure Γ =
      (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) := rfl
  have hmul_step : Integrable (fun st : HubbardStepNoise Γ ↦ st.1 i * st.1 j)
      (hubbardStepMeasure Γ) := by
    rw [hm_step]
    simpa using (integrable_mul_siteGaussianMeasure i j).mul_prod (integrable_const (1 : ℝ))
  have hY_int : Integrable Y (hubbardStepMeasure Γ) := hmul_step.sub (integrable_const δ)
  have hY_mean : ∫ st, Y st ∂hubbardStepMeasure Γ = 0 := by
    rw [integral_sub hmul_step (integrable_const δ), hm_step,
      integral_fun_fst (fun φ : Γ → ℝ ↦ φ i * φ j), probReal_univ, one_smul,
      integral_mul_siteGaussianMeasure, integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self]
  have hY2_int : Integrable (fun st ↦ Y st ^ 2) (hubbardStepMeasure Γ) := by
    have hsq_site : Integrable (fun φ : Γ → ℝ ↦ (φ i * φ j - δ) ^ 2) (siteGaussianMeasure Γ) := by
      refine (((integrable_pow_four_siteGaussianMeasure i).add
        (integrable_pow_four_siteGaussianMeasure j)).add (integrable_const (2 * δ ^ 2))).mono'
        ((((measurable_pi_apply i).mul (measurable_pi_apply j)).sub
          measurable_const).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun φ ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hid : (φ i * φ j - δ) ^ 2 + (φ i * φ j + δ) ^ 2 + (φ i ^ 2 - φ j ^ 2) ^ 2 =
          φ i ^ 4 + φ j ^ 4 + 2 * δ ^ 2 := by ring
      linarith [sq_nonneg (φ i * φ j + δ), sq_nonneg (φ i ^ 2 - φ j ^ 2)]
    rw [hm_step]; simpa using hsq_site.mul_prod (integrable_const (1 : ℝ))
  let C : ℝ := ∫ st, Y st ^ 2 ∂hubbardStepMeasure Γ
  refine (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun k : ℕ ↦ (β ^ 2 * C) / (k : ℝ)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hqmc : hubbardQMCMeasure Γ k = Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ := rfl
  have hterm (ω : HubbardPathNoise Γ k) :
      (∑ ℓ : Fin k, (Real.sqrt (β / k) * (ω ℓ).1 i) * (Real.sqrt (β / k) * (ω ℓ).1 j) -
          if i = j then β else 0) ^ 2 =
        (β / k) ^ 2 * ∑ ℓ₁ : Fin k, ∑ ℓ₂ : Fin k, Y (ω ℓ₁) * Y (ω ℓ₂) := by
    have h1 (ℓ : Fin k) : (Real.sqrt (β / k) * (ω ℓ).1 i) * (Real.sqrt (β / k) * (ω ℓ).1 j) =
        (β / k) * ((ω ℓ).1 i * (ω ℓ).1 j) := by
      linear_combination ((ω ℓ).1 i * (ω ℓ).1 j) *
        Real.mul_self_sqrt (div_nonneg hβ (Nat.cast_nonneg k))
    have hδ : (if i = j then β else 0) = ∑ _ : Fin k, (β / k) * δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ]; split_ifs <;> [field_simp [hkR]; simp]
    have hsum : ∑ ℓ : Fin k, (Real.sqrt (β / k) * (ω ℓ).1 i) * (Real.sqrt (β / k) * (ω ℓ).1 j) -
        (if i = j then β else 0) = (β / k) * ∑ ℓ : Fin k, Y (ω ℓ) := by
      simp_rw [h1, hδ, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.mul_sum]; rfl
    rw [hsum, mul_pow, sq (∑ ℓ : Fin k, Y (ω ℓ)), Finset.sum_mul]; simp_rw [Finset.mul_sum]
  simp_rw [hterm]; rw [integral_const_mul]
  have hpair (ℓ₁ ℓ₂ : Fin k) :
      Integrable (fun ω : HubbardPathNoise Γ k ↦ Y (ω ℓ₁) * Y (ω ℓ₂)) (hubbardQMCMeasure Γ k) ∧
      ∫ ω : HubbardPathNoise Γ k, Y (ω ℓ₁) * Y (ω ℓ₂) ∂hubbardQMCMeasure Γ k =
        if ℓ₁ = ℓ₂ then C else 0 := by
    rw [hqmc]; by_cases h12 : ℓ₁ = ℓ₂
    · subst h12; simp only [↓reduceIte]
      have hmp := measurePreserving_eval (μ := fun _ : Fin k ↦ hubbardStepMeasure Γ) ℓ₁
      refine ⟨(hmp.integrable_comp_of_integrable hY2_int).congr
        (Filter.Eventually.of_forall fun ω ↦ sq (Y (ω ℓ₁))), ?_⟩
      have hmap := integral_map (μ := Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ)
        (measurable_pi_apply ℓ₁).aemeasurable (f := fun st ↦ Y st ^ 2)
        (hmp.map_eq.symm ▸ hY2_int.aestronglyMeasurable)
      rw [hmp.map_eq] at hmap; simpa [C, sq] using hmap.symm
    · simp only [h12, ↓reduceIte]
      have hmp := measurePreserving_eval_pair (hubbardStepMeasure Γ) h12
      refine ⟨hmp.integrable_comp_of_integrable (hY_int.mul_prod hY_int), ?_⟩
      have hmap := integral_map (μ := Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ)
        hmp.measurable.aemeasurable
        (f := fun p : HubbardStepNoise Γ × HubbardStepNoise Γ ↦ Y p.1 * Y p.2)
        (hmp.map_eq.symm ▸ (hY_int.mul_prod hY_int).aestronglyMeasurable)
      rw [hmp.map_eq, integral_prod_mul Y Y, hY_mean, mul_zero] at hmap; exact hmap.symm
  rw [integral_finsetSum _ fun ℓ₁ _ ↦ integrable_finsetSum _ fun ℓ₂ _ ↦ (hpair ℓ₁ ℓ₂).1]
  have hinner (ℓ₁ : Fin k) :
      ∫ ω, ∑ ℓ₂ : Fin k, Y (ω ℓ₁) * Y (ω ℓ₂) ∂hubbardQMCMeasure Γ k = C := by
    rw [integral_finsetSum _ fun ℓ₂ _ ↦ (hpair ℓ₁ ℓ₂).1]; simp_rw [(hpair ℓ₁ _).2]; simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkR]

/-- Matrix-entry quadratic-variation convergence in $L^2(\mathrm{d}P_k)$: for $0 \le \beta$,
every $A \in \mathbb{C}^{\Gamma \times \Gamma}$, and $p, q \in \Gamma$,
$\sum_{\ell=1}^k (dx_\ell A dx_\ell)_{pq} \to \beta\,\mathrm{diag}[A]_{pq}$ in
$L^2(\mathrm{d}P_k)$. -/
theorem tendsto_L2_brownianDiag_quadraticVariation {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {β : ℝ} (hβ : 0 ≤ β) (A : Matrix Γ Γ ℂ) (p q : Γ) :
    Tendsto (fun k : ℕ ↦ ∫ ω : HubbardPathNoise Γ k,
        ‖(∑ ℓ : Fin k,
            (brownianDiag (β / k) (ω ℓ).1 * A * brownianDiag (β / k) (ω ℓ).1) p q) -
          (β : ℂ) * diagExtract A p q‖ ^ 2 ∂hubbardQMCMeasure Γ k)
      atTop (𝓝 0) := by
  have hfactor (k : ℕ) (ω : HubbardPathNoise Γ k) :
      ‖(∑ ℓ : Fin k,
          (brownianDiag (β / k) (ω ℓ).1 * A * brownianDiag (β / k) (ω ℓ).1) p q) -
        (β : ℂ) * diagExtract A p q‖ ^ 2 =
      ‖A p q‖ ^ 2 *
        (∑ ℓ : Fin k, (Real.sqrt (β / k) * (ω ℓ).1 p) * (Real.sqrt (β / k) * (ω ℓ).1 q) -
          if p = q then β else 0) ^ 2 := by
    have h1 (ℓ : Fin k) : (brownianDiag (β / k) (ω ℓ).1 * A * brownianDiag (β / k) (ω ℓ).1) p q =
        A p q *
          (((Real.sqrt (β / k) * (ω ℓ).1 p) * (Real.sqrt (β / k) * (ω ℓ).1 q) : ℝ) : ℂ) := by
      simp only [brownianDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_mul]; ring
    have h2 : (β : ℂ) * diagExtract A p q = A p q * ((if p = q then β else 0 : ℝ) : ℂ) := by
      rw [diagExtract_apply]; split_ifs with hpq
      · subst hpq; ring
      · simp
    simp_rw [h1, ← Finset.mul_sum, h2, ← Complex.ofReal_sum, ← mul_sub, ← Complex.ofReal_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hfactor, integral_const_mul]
  simpa using (tendsto_L2_quadraticVariation_hubbardQMC hβ p q).const_mul (‖A p q‖ ^ 2)

end GaussianMomentsAndTheorem53b

/-! ### Section 2: Channel Brownian Increments and `stepDB` Quadratic Variation -/

private lemma chan_smul_one {Γ : Type*} [DecidableEq Γ] (ν ε : ℂ) (j : Γ) :
    chanD ν ε j = ν • chanD 1 ε j ∧
    chanE ν ε j = ν • chanE 1 ε j ∧
    chanF ν ε j = ν • chanF 1 ε j := by
  have hD (μ : ℂ) : chanD μ ε j = μ • ofFlavorBlocks 0
      (ofSpinBlocks (unitDiag j) 0 0 (-(ε • unitDiag j)))
      (ofSpinBlocks (-unitDiag j) 0 0 (ε • unitDiag j)) 0 := rfl
  have hE (μ : ℂ) : chanE μ ε j = μ • ofFlavorBlocks 0
      (ofSpinBlocks 0 (unitDiag j) (ε • unitDiag j) 0)
      (ofSpinBlocks 0 (-(ε • unitDiag j)) (-unitDiag j) 0) 0 := rfl
  have hF (μ : ℂ) : chanF μ ε j = μ • ofFlavorBlocks
      (ofSpinBlocks 0 (unitDiag j) (-unitDiag j) 0) 0 0
      (ofSpinBlocks 0 (ε • unitDiag j) (-(ε • unitDiag j)) 0) := rfl
  rw [hD ν, hD 1, hE ν, hE 1, hF ν, hF 1, one_smul, one_smul, one_smul]
  exact ⟨rfl, rfl, rfl⟩

private lemma chan_zero {Γ : Type*} [DecidableEq Γ] (ε : ℂ) (j : Γ) :
    chanD 0 ε j = 0 ∧ chanE 0 ε j = 0 ∧ chanF 0 ε j = 0 := by
  obtain ⟨hD, hE, hF⟩ := chan_smul_one 0 ε j
  rw [hD, hE, hF, zero_smul, zero_smul, zero_smul]
  exact ⟨rfl, rfl, rfl⟩

section ChannelBrownianIncrements

private def stepNoiseChan {Γ : Type*} : Fin 3 → HubbardStepNoise Γ → Γ → ℝ
  | 0 => fun st ↦ st.1
  | 1 => fun st ↦ st.2.1
  | 2 => fun st ↦ st.2.2

private lemma integral_step_fst {Γ E : Type*} [Fintype Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Γ → ℝ) → E) :
    ∫ st : HubbardStepNoise Γ, f st.1 ∂hubbardStepMeasure Γ =
      ∫ φ, f φ ∂siteGaussianMeasure Γ := by
  change ∫ st, f st.1 ∂((siteGaussianMeasure Γ).prod _) = _
  rw [integral_fun_fst f, probReal_univ, one_smul]

private lemma integral_step_snd_fst {Γ E : Type*} [Fintype Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Γ → ℝ) → E) :
    ∫ st : HubbardStepNoise Γ, f st.2.1 ∂hubbardStepMeasure Γ =
      ∫ ξ, f ξ ∂siteGaussianMeasure Γ := by
  change ∫ st, (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ f p.1) st.2 ∂((siteGaussianMeasure Γ).prod _) = _
  rw [integral_fun_snd (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ f p.1), probReal_univ, one_smul,
    integral_fun_fst f, probReal_univ, one_smul]

private lemma integral_step_snd_snd {Γ E : Type*} [Fintype Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Γ → ℝ) → E) :
    ∫ st : HubbardStepNoise Γ, f st.2.2 ∂hubbardStepMeasure Γ =
      ∫ θ, f θ ∂siteGaussianMeasure Γ := by
  change ∫ st, (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ f p.2) st.2 ∂((siteGaussianMeasure Γ).prod _) = _
  rw [integral_fun_snd (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ f p.2), probReal_univ, one_smul,
    integral_fun_snd f, probReal_univ, one_smul]

private lemma integrable_and_integral_stepNoiseChan {Γ : Type*} [Fintype Γ]
    (m : Fin 3) (i : Γ) :
    Integrable (fun st : HubbardStepNoise Γ ↦ (stepNoiseChan m st i : ℂ)) (hubbardStepMeasure Γ) ∧
    ∫ st : HubbardStepNoise Γ, (stepNoiseChan m st i : ℂ) ∂hubbardStepMeasure Γ = 0 := by
  have hm : hubbardStepMeasure Γ =
      (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) := rfl
  have hc : Integrable (fun φ : Γ → ℝ ↦ (φ i : ℂ)) (siteGaussianMeasure Γ) :=
    (integrable_eval_siteGaussianMeasure i).ofReal
  fin_cases m
  · exact ⟨by rw [hm]; simpa [stepNoiseChan] using hc.mul_prod (integrable_const (1 : ℂ)), by
      simpa [stepNoiseChan] using (integral_step_fst (fun φ : Γ → ℝ ↦ (φ i : ℂ))).trans
        (integral_complex_eval_siteGaussianMeasure i)⟩
  · exact ⟨by rw [hm]; simpa [stepNoiseChan] using
      (integrable_const (1 : ℂ)).mul_prod (hc.mul_prod (integrable_const (1 : ℂ))), by
      simpa [stepNoiseChan] using (integral_step_snd_fst (fun ξ : Γ → ℝ ↦ (ξ i : ℂ))).trans
        (integral_complex_eval_siteGaussianMeasure i)⟩
  · exact ⟨by rw [hm]; simpa [stepNoiseChan] using
      (integrable_const (1 : ℂ)).mul_prod ((integrable_const (1 : ℂ)).mul_prod hc), by
      simpa [stepNoiseChan] using (integral_step_snd_snd (fun θ : Γ → ℝ ↦ (θ i : ℂ))).trans
        (integral_complex_eval_siteGaussianMeasure i)⟩

private lemma integrable_and_integral_stepNoiseChan_mul {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (m₁ m₂ : Fin 3) (i j : Γ) :
    Integrable (fun st : HubbardStepNoise Γ ↦
        (stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ)) (hubbardStepMeasure Γ) ∧
    ∫ st : HubbardStepNoise Γ,
        (stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ) ∂hubbardStepMeasure Γ =
      if m₁ = m₂ ∧ i = j then 1 else 0 := by
  have hm : hubbardStepMeasure Γ =
      (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) := rfl
  have h1 : Integrable (fun _ : Γ → ℝ ↦ (1 : ℂ)) (siteGaussianMeasure Γ) := integrable_const 1
  have hc (a : Γ) : Integrable (fun φ : Γ → ℝ ↦ (φ a : ℂ)) (siteGaussianMeasure Γ) :=
    (integrable_eval_siteGaussianMeasure a).ofReal
  have hsite (a b : Γ) : Integrable (fun φ : Γ → ℝ ↦ (φ a : ℂ) * (φ b : ℂ))
      (siteGaussianMeasure Γ) :=
    (integrable_mul_siteGaussianMeasure a b).ofReal.congr
      (Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_mul _ _)
  have hzero0 (g : (Γ → ℝ) × (Γ → ℝ) → ℂ) (a : Γ) :
      ∫ st : HubbardStepNoise Γ, (st.1 a : ℂ) * g st.2 ∂hubbardStepMeasure Γ = 0 := by
    rw [hm, integral_prod_mul (fun φ : Γ → ℝ ↦ (φ a : ℂ)) g,
      integral_complex_eval_siteGaussianMeasure, zero_mul]
  have hzero12 (a b : Γ) :
      ∫ st : HubbardStepNoise Γ, (st.2.1 a : ℂ) * (st.2.2 b : ℂ) ∂hubbardStepMeasure Γ = 0 := by
    change ∫ st, (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ (p.1 a : ℂ) * (p.2 b : ℂ)) st.2
      ∂((siteGaussianMeasure Γ).prod _) = 0
    rw [integral_fun_snd (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ (p.1 a : ℂ) * (p.2 b : ℂ)),
      integral_prod_mul (fun ξ : Γ → ℝ ↦ (ξ a : ℂ)) (fun θ : Γ → ℝ ↦ (θ b : ℂ)),
      integral_complex_eval_siteGaussianMeasure, zero_mul, smul_zero]
  fin_cases m₁ <;> fin_cases m₂
  · refine ⟨?_, ?_⟩
    · rw [hm]; simpa [stepNoiseChan] using (hsite i j).mul_prod (h1.mul_prod h1)
    · simpa [stepNoiseChan] using
        (integral_step_fst (fun φ : Γ → ℝ ↦ (φ i : ℂ) * (φ j : ℂ))).trans
        (integral_complex_mul_siteGaussianMeasure i j)
  · refine ⟨?_, ?_⟩
    · rw [hm]; simpa [stepNoiseChan] using (hc i).mul_prod ((hc j).mul_prod h1)
    · simpa [stepNoiseChan] using hzero0 (fun p ↦ (p.1 j : ℂ)) i
  · refine ⟨?_, ?_⟩
    · rw [hm]; simpa [stepNoiseChan] using (hc i).mul_prod (h1.mul_prod (hc j))
    · simpa [stepNoiseChan] using hzero0 (fun p ↦ (p.2 j : ℂ)) i
  · refine ⟨?_, ?_⟩
    · rw [hm]
      exact ((hc j).mul_prod ((hc i).mul_prod h1)).congr (Filter.Eventually.of_forall fun st ↦ by
        simp [stepNoiseChan, mul_comm])
    · simpa [stepNoiseChan, mul_comm] using hzero0 (fun p ↦ (p.1 i : ℂ)) j
  · refine ⟨?_, ?_⟩
    · rw [hm]; simpa [stepNoiseChan] using h1.mul_prod ((hsite i j).mul_prod h1)
    · simpa [stepNoiseChan] using
        (integral_step_snd_fst (fun ξ : Γ → ℝ ↦ (ξ i : ℂ) * (ξ j : ℂ))).trans
        (integral_complex_mul_siteGaussianMeasure i j)
  · refine ⟨?_, ?_⟩
    · rw [hm]; simpa [stepNoiseChan] using h1.mul_prod ((hc i).mul_prod (hc j))
    · simpa [stepNoiseChan] using hzero12 i j
  · refine ⟨?_, ?_⟩
    · rw [hm]
      exact ((hc j).mul_prod (h1.mul_prod (hc i))).congr (Filter.Eventually.of_forall fun st ↦ by
        simp [stepNoiseChan, mul_comm])
    · simpa [stepNoiseChan, mul_comm] using hzero0 (fun p ↦ (p.2 i : ℂ)) j
  · refine ⟨?_, ?_⟩
    · rw [hm]
      exact (h1.mul_prod ((hc j).mul_prod (hc i))).congr (Filter.Eventually.of_forall fun st ↦ by
        simp [stepNoiseChan, mul_comm])
    · simpa [stepNoiseChan, mul_comm] using hzero12 j i
  · refine ⟨?_, ?_⟩
    · rw [hm]; simpa [stepNoiseChan] using h1.mul_prod (h1.mul_prod (hsite i j))
    · simpa [stepNoiseChan] using
        (integral_step_snd_snd (fun θ : Γ → ℝ ↦ (θ i : ℂ) * (θ j : ℂ))).trans
        (integral_complex_mul_siteGaussianMeasure i j)

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

private def stepChanGen (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ) :
    Fin 3 → Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
  | 0 => chanD ν₁ (ε₁ : ℂ)
  | 1 => chanE ν₂ (ε₂ : ℂ)
  | 2 => chanF ν₃ (ε₃ : ℂ)

/-- Channel-$x$ Brownian increment matrix $dB^x(\phi)$. -/
noncomputable def dBx (ε₁ dt : ℝ) (φ : Γ → ℝ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, ((Real.sqrt dt * φ j : ℝ) : ℂ) • chanD 1 (ε₁ : ℂ) j

theorem dBx_def (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    dBx ε₁ dt φ = ∑ j : Γ, ((Real.sqrt dt * φ j : ℝ) : ℂ) • chanD 1 (ε₁ : ℂ) j := by rfl

@[simp]
theorem dBx_apply (ε₁ dt : ℝ) (φ : Γ → ℝ) (x y : MajoranaIdx Γ) :
    dBx ε₁ dt φ x y =
      ∑ j : Γ, ((Real.sqrt dt * φ j : ℝ) : ℂ) * chanD 1 (ε₁ : ℂ) j x y := by
  simp [dBx, Matrix.sum_apply]

/-- Channel-$y$ Brownian increment matrix $dB^y(\xi)$. -/
noncomputable def dBy (ε₂ dt : ℝ) (ξ : Γ → ℝ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, ((Real.sqrt dt * ξ j : ℝ) : ℂ) • chanE 1 (ε₂ : ℂ) j

theorem dBy_def (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    dBy ε₂ dt ξ = ∑ j : Γ, ((Real.sqrt dt * ξ j : ℝ) : ℂ) • chanE 1 (ε₂ : ℂ) j := by rfl

@[simp]
theorem dBy_apply (ε₂ dt : ℝ) (ξ : Γ → ℝ) (x y : MajoranaIdx Γ) :
    dBy ε₂ dt ξ x y =
      ∑ j : Γ, ((Real.sqrt dt * ξ j : ℝ) : ℂ) * chanE 1 (ε₂ : ℂ) j x y := by
  simp [dBy, Matrix.sum_apply]

/-- Channel-$z$ Brownian increment matrix $dB^z(\theta)$. -/
noncomputable def dBz (ε₃ dt : ℝ) (θ : Γ → ℝ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, ((Real.sqrt dt * θ j : ℝ) : ℂ) • chanF 1 (ε₃ : ℂ) j

theorem dBz_def (ε₃ dt : ℝ) (θ : Γ → ℝ) :
    dBz ε₃ dt θ = ∑ j : Γ, ((Real.sqrt dt * θ j : ℝ) : ℂ) • chanF 1 (ε₃ : ℂ) j := by rfl

@[simp]
theorem dBz_apply (ε₃ dt : ℝ) (θ : Γ → ℝ) (x y : MajoranaIdx Γ) :
    dBz ε₃ dt θ x y =
      ∑ j : Γ, ((Real.sqrt dt * θ j : ℝ) : ℂ) * chanF 1 (ε₃ : ℂ) j x y := by
  simp [dBz, Matrix.sum_apply]

/-- Combined single-step $4|\Gamma| \times 4|\Gamma|$ Brownian increment matrix
$dB = \nu_1 dB^x + \nu_2 dB^y + \nu_3 dB^z$. -/
noncomputable def stepDB (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  dBMatrix ν₁ ν₂ ν₃ (ε₁ : ℂ) (ε₂ : ℂ) (ε₃ : ℂ)
    (fun j ↦ ((Real.sqrt dt * st.1 j : ℝ) : ℂ))
    (fun j ↦ ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ))
    (fun j ↦ ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ))

theorem stepDB_def (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      dBMatrix ν₁ ν₂ ν₃ (ε₁ : ℂ) (ε₂ : ℂ) (ε₃ : ℂ)
        (fun j ↦ ((Real.sqrt dt * st.1 j : ℝ) : ℂ))
        (fun j ↦ ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ))
        (fun j ↦ ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ)) := by rfl

@[simp]
theorem stepDB_apply (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ)
    (x y : MajoranaIdx Γ) :
    stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st x y =
      ∑ j : Γ, (((Real.sqrt dt * st.1 j : ℝ) : ℂ) * chanD ν₁ (ε₁ : ℂ) j x y +
        ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ) * chanE ν₂ (ε₂ : ℂ) j x y +
        ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ) * chanF ν₃ (ε₃ : ℂ) j x y) := by
  have hdB : stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      ∑ j : Γ, (((Real.sqrt dt * st.1 j : ℝ) : ℂ) • chanD ν₁ (ε₁ : ℂ) j +
        ((Real.sqrt dt * st.2.1 j : ℝ) : ℂ) • chanE ν₂ (ε₂ : ℂ) j +
        ((Real.sqrt dt * st.2.2 j : ℝ) : ℂ) • chanF ν₃ (ε₃ : ℂ) j) := rfl
  rw [hdB]; simp [Matrix.sum_apply]

private lemma stepDB_eq_sum_fin3 (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      ∑ m : Fin 3, ∑ j : Γ,
        ((Real.sqrt dt * stepNoiseChan m st j : ℝ) : ℂ) • stepChanGen ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m j := by
  ext x y
  simp [Fin.sum_univ_three, stepNoiseChan, stepChanGen, Matrix.sum_apply, Finset.sum_add_distrib,
    add_assoc]

/-- Decomposition of `stepDB` into the three channel Brownian increments `dBx`, `dBy`, `dBz`. -/
theorem stepDB_eq_dBx_add_dBy_add_dBz (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ)
    (st : HubbardStepNoise Γ) :
    stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      ν₁ • dBx ε₁ dt st.1 + ν₂ • dBy ε₂ dt st.2.1 + ν₃ • dBz ε₃ dt st.2.2 := by
  have hcD (j : Γ) : chanD (Γ := Γ) ν₁ (ε₁ : ℂ) j = ν₁ • chanD 1 (ε₁ : ℂ) j :=
    (chan_smul_one ν₁ (ε₁ : ℂ) j).1
  have hcE (j : Γ) : chanE (Γ := Γ) ν₂ (ε₂ : ℂ) j = ν₂ • chanE 1 (ε₂ : ℂ) j :=
    (chan_smul_one ν₂ (ε₂ : ℂ) j).2.1
  have hcF (j : Γ) : chanF (Γ := Γ) ν₃ (ε₃ : ℂ) j = ν₃ • chanF 1 (ε₃ : ℂ) j :=
    (chan_smul_one ν₃ (ε₃ : ℂ) j).2.2
  ext x y
  simp only [stepDB_apply, dBx_apply, dBy_apply, dBz_apply, Matrix.add_apply, Matrix.smul_apply,
    hcD, hcE, hcF, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Skew-symmetry `(stepDB)ᵀ = -stepDB` of the combined Brownian increment matrix. -/
theorem stepDB_transpose (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    (stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)ᵀ = -stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st := by
  rw [stepDB_eq_sum_fin3, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  fin_cases m <;> simp [stepChanGen, chanD_transpose, chanE_transpose, chanF_transpose]

/-- Integrability of `stepDB` under `hubbardStepMeasure Γ`. -/
theorem integrable_stepDB (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) :
    Integrable (stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt) (hubbardStepMeasure Γ) := by
  rw [show stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt = fun st ↦
      ∑ m : Fin 3, ∑ j : Γ, (((Real.sqrt dt : ℝ) : ℂ) * (stepNoiseChan m st j : ℂ)) •
        stepChanGen ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m j from funext fun st ↦ by
    simpa [Complex.ofReal_mul] using stepDB_eq_sum_fin3 ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st]
  exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦
    (((integrable_and_integral_stepNoiseChan m j).1).const_mul _).smul_const _

/-- Mean-zero property $\int dB\,\mathrm{d}P(\phi,\xi,\theta) = 0$ under `hubbardStepMeasure Γ`. -/
theorem integral_stepDB_eq_zero (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) :
    ∫ st, stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st ∂hubbardStepMeasure Γ = 0 := by
  have heq : ∀ st, stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      ∑ m : Fin 3, ∑ j : Γ, (((Real.sqrt dt : ℝ) : ℂ) * (stepNoiseChan m st j : ℂ)) •
        stepChanGen ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m j := fun st ↦ by
    simpa [Complex.ofReal_mul] using stepDB_eq_sum_fin3 ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
  simp_rw [heq]
  have hint (m : Fin 3) (j : Γ) : Integrable (fun st : HubbardStepNoise Γ ↦
      (((Real.sqrt dt : ℝ) : ℂ) * (stepNoiseChan m st j : ℂ)) •
        stepChanGen ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ m j) (hubbardStepMeasure Γ) :=
    (((integrable_and_integral_stepNoiseChan m j).1).const_mul _).smul_const _
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦ hint m j]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint m j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_smul_const, integral_const_mul, (integrable_and_integral_stepNoiseChan m j).2,
    mul_zero, zero_smul]

/-- General quadratic-form expectation of `stepDB * K * stepDB` under `hubbardStepMeasure Γ`,
deriving both intra-channel variance and cross-channel orthogonality from `hubbardStepMeasure Γ`. -/
theorem integrable_and_integral_stepDB_mul_mat_mul_stepDB (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (K : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Integrable (fun st ↦
        stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * K * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)
      (hubbardStepMeasure Γ) ∧
    ∫ st, stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * K * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
        ∂hubbardStepMeasure Γ =
      (dt : ℂ) • ∑ j : Γ,
        (chanD ν₁ (ε₁ : ℂ) j * K * chanD ν₁ (ε₁ : ℂ) j +
         chanE ν₂ (ε₂ : ℂ) j * K * chanE ν₂ (ε₂ : ℂ) j +
         chanF ν₃ (ε₃ : ℂ) j * K * chanF ν₃ (ε₃ : ℂ) j) := by
  let C := stepChanGen (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
  have hsqdt : ((Real.sqrt dt : ℝ) : ℂ) * ((Real.sqrt dt : ℝ) : ℂ) = (dt : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdt]
  have hexp (st : HubbardStepNoise Γ) :
      stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * K * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
        ∑ m₁ : Fin 3, ∑ m₂ : Fin 3, ∑ i : Γ, ∑ j : Γ,
          ((dt : ℂ) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
            (C m₁ i * K * C m₂ j) := by
    rw [stepDB_eq_sum_fin3, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
    simp only [Complex.ofReal_mul]
    linear_combination (stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ) * hsqdt
  have ht (m₁ m₂ : Fin 3) (i j : Γ) : Integrable (fun st : HubbardStepNoise Γ ↦
      ((dt : ℂ) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
        (C m₁ i * K * C m₂ j)) (hubbardStepMeasure Γ) :=
    (((integrable_and_integral_stepNoiseChan_mul m₁ m₂ i j).1).const_mul (dt : ℂ)).smul_const _
  simp_rw [hexp]
  refine ⟨integrable_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht m₁ m₂ i j, ?_⟩
  rw [integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht m₁ m₂ i j]
  have hval (m₁ m₂ : Fin 3) (i j : Γ) :
      ∫ st : HubbardStepNoise Γ,
        ((dt : ℂ) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
          (C m₁ i * K * C m₂ j) ∂hubbardStepMeasure Γ =
      if m₁ = m₂ then (if i = j then (dt : ℂ) • (C m₁ i * K * C m₂ j) else 0) else 0 := by
    rw [integral_smul_const, integral_const_mul,
      (integrable_and_integral_stepNoiseChan_mul m₁ m₂ i j).2]
    by_cases hm : m₁ = m₂ <;> by_cases hij : i = j <;> simp [hm, hij]
  have hm1 (m₁ : Fin 3) :
      ∫ st, ∑ m₂ : Fin 3, ∑ i : Γ, ∑ j : Γ,
        ((dt : ℂ) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
          (C m₁ i * K * C m₂ j) ∂hubbardStepMeasure Γ =
      ∑ i : Γ, (dt : ℂ) • (C m₁ i * K * C m₁ i) := by
    rw [integral_finsetSum _ fun m₂ _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ ht m₁ m₂ i j]
    have hm2 (m₂ : Fin 3) :
        ∫ st, ∑ i : Γ, ∑ j : Γ,
          ((dt : ℂ) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
            (C m₁ i * K * C m₂ j) ∂hubbardStepMeasure Γ =
        if m₁ = m₂ then ∑ i : Γ, (dt : ℂ) • (C m₁ i * K * C m₂ i) else 0 := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht m₁ m₂ i j]
      simp_rw [integral_finsetSum _ fun j _ ↦ ht m₁ m₂ _ j, hval]
      by_cases hm : m₁ = m₂ <;> simp [hm]
    simp_rw [hm2]; simp
  simp_rw [hm1]
  simp [Fin.sum_univ_three, C, stepChanGen, Finset.smul_sum, Finset.sum_add_distrib, smul_add,
    add_assoc]

/-- Channel Brownian quadratic variations $\int (dB^x)^2 = \int (dB^y)^2 = \int (dB^z)^2 = -dt\,I$
under `siteGaussianMeasure Γ` when $\varepsilon_1^2 = \varepsilon_2^2 = \varepsilon_3^2 = 1$ and
$dt \ge 0$. -/
theorem integral_channel_dB_sq {ε₁ ε₂ ε₃ dt : ℝ} (hdt : 0 ≤ dt)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1) :
    (∫ φ, dBx (Γ := Γ) ε₁ dt φ * dBx ε₁ dt φ ∂siteGaussianMeasure Γ = -(dt : ℂ) • 1) ∧
    (∫ ξ, dBy (Γ := Γ) ε₂ dt ξ * dBy ε₂ dt ξ ∂siteGaussianMeasure Γ = -(dt : ℂ) • 1) ∧
    (∫ θ, dBz (Γ := Γ) ε₃ dt θ * dBz ε₃ dt θ ∂siteGaussianMeasure Γ = -(dt : ℂ) • 1) := by
  have h1C : (ε₁ : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2C : (ε₂ : ℂ) ^ 2 = 1 := by exact_mod_cast h2
  have h3C : (ε₃ : ℂ) ^ 2 = 1 := by exact_mod_cast h3
  have h0D (j : Γ) : chanD (Γ := Γ) 0 (ε₁ : ℂ) j = 0 := (chan_zero (ε₁ : ℂ) j).1
  have h0E (j : Γ) : chanE (Γ := Γ) 0 (ε₂ : ℂ) j = 0 := (chan_zero (ε₂ : ℂ) j).2.1
  have h0F (j : Γ) : chanF (Γ := Γ) 0 (ε₃ : ℂ) j = 0 := (chan_zero (ε₃ : ℂ) j).2.2
  refine ⟨?_, ?_, ?_⟩
  · have hq := (integrable_and_integral_stepDB_mul_mat_mul_stepDB
      (Γ := Γ) 1 0 0 ε₁ ε₂ ε₃ hdt 1).2
    have hpt (st : HubbardStepNoise Γ) :
        stepDB 1 0 0 ε₁ ε₂ ε₃ dt st * 1 * stepDB 1 0 0 ε₁ ε₂ ε₃ dt st =
          dBx ε₁ dt st.1 * dBx ε₁ dt st.1 := by
      rw [Matrix.mul_one, stepDB_eq_dBx_add_dBy_add_dBz]; simp
    simp_rw [hpt] at hq
    rw [integral_step_fst (fun φ ↦ dBx ε₁ dt φ * dBx ε₁ dt φ)] at hq
    simpa [Matrix.mul_one, h0E, h0F, (sum_chan_mul_self h1C).1, smul_neg] using hq
  · have hq := (integrable_and_integral_stepDB_mul_mat_mul_stepDB
      (Γ := Γ) 0 1 0 ε₁ ε₂ ε₃ hdt 1).2
    have hpt (st : HubbardStepNoise Γ) :
        stepDB 0 1 0 ε₁ ε₂ ε₃ dt st * 1 * stepDB 0 1 0 ε₁ ε₂ ε₃ dt st =
          dBy ε₂ dt st.2.1 * dBy ε₂ dt st.2.1 := by
      rw [Matrix.mul_one, stepDB_eq_dBx_add_dBy_add_dBz]; simp
    simp_rw [hpt] at hq
    rw [integral_step_snd_fst (fun ξ ↦ dBy ε₂ dt ξ * dBy ε₂ dt ξ)] at hq
    simpa [Matrix.mul_one, h0D, h0F, (sum_chan_mul_self h2C).2.1, smul_neg] using hq
  · have hq := (integrable_and_integral_stepDB_mul_mat_mul_stepDB
      (Γ := Γ) 0 0 1 ε₁ ε₂ ε₃ hdt 1).2
    have hpt (st : HubbardStepNoise Γ) :
        stepDB 0 0 1 ε₁ ε₂ ε₃ dt st * 1 * stepDB 0 0 1 ε₁ ε₂ ε₃ dt st =
          dBz ε₃ dt st.2.2 * dBz ε₃ dt st.2.2 := by
      rw [Matrix.mul_one, stepDB_eq_dBx_add_dBy_add_dBz]; simp
    simp_rw [hpt] at hq
    rw [integral_step_snd_snd (fun θ ↦ dBz ε₃ dt θ * dBz ε₃ dt θ)] at hq
    simpa [Matrix.mul_one, h0D, h0E, (sum_chan_mul_self h3C).2.2, smul_neg] using hq

/-- Genuine Gaussian quadratic variation
$\int (dB)^2\,\mathrm{d}P = -(w_1 \varepsilon_1 + w_2 \varepsilon_2 + w_3 \varepsilon_3)\,dt\,I$
under `hubbardStepMeasure Γ`. -/
theorem integral_stepDB_mul_self {w₁ w₂ w₃ ε₁ ε₂ ε₃ dt : ℝ} {ν₁ ν₂ ν₃ : ℂ}
    (hdt : 0 ≤ dt) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    ∫ st : HubbardStepNoise Γ,
        stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
        ∂hubbardStepMeasure Γ =
      -(((w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) * dt : ℝ) : ℂ) • 1 := by
  have h1C : (ε₁ : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2C : (ε₂ : ℂ) ^ 2 = 1 := by exact_mod_cast h2
  have h3C : (ε₃ : ℂ) ^ 2 = 1 := by exact_mod_cast h3
  have hq := (integrable_and_integral_stepDB_mul_mat_mul_stepDB
    (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt 1).2
  simp_rw [Matrix.mul_one] at hq
  rw [hq, Finset.sum_add_distrib, Finset.sum_add_distrib, (sum_chan_mul_self h1C).1,
    (sum_chan_mul_self h2C).2.1, (sum_chan_mul_self h3C).2.2, hν₁, hν₂, hν₃]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_add]; ring

/-- Gaussian quadratic variation with a skew-symmetric matrix $G^T = -G$:
$\int dB\,G\,dB\,\mathrm{d}P = dt\,(w_1 D_1 G + w_2 D_2 G + w_3 D_3 G)$. -/
theorem integral_stepDB_mul_G_mul_stepDB {w₁ w₂ w₃ ε₁ ε₂ ε₃ dt : ℝ} {ν₁ ν₂ ν₃ : ℂ}
    (hdt : 0 ≤ dt) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    ∫ st : HubbardStepNoise Γ,
        stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * G * stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
        ∂hubbardStepMeasure Γ =
      (dt : ℂ) • ((w₁ : ℂ) • D1G (ε₁ : ℂ) G + (w₂ : ℂ) • D2G (ε₂ : ℂ) G +
        (w₃ : ℂ) • D3G (ε₃ : ℂ) G) := by
  have h1C : (ε₁ : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2C : (ε₂ : ℂ) ^ 2 = 1 := by exact_mod_cast h2
  have h3C : (ε₃ : ℂ) ^ 2 = 1 := by exact_mod_cast h3
  rw [(integrable_and_integral_stepDB_mul_mat_mul_stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt G).2,
    sum_channels_mul_G_eq h1C h2C h3C (by simpa using hν₁) (by simpa using hν₂)
      (by simpa using hν₃) hG]

end ChannelBrownianIncrements

/-! ### Section 3: Theorem 5.3(a) — Untransformed SDE for $U$ -/

section Theorem53a

private lemma matrix_exp_sub_quad_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Asymptotics.IsBigO (𝓝 (0 : Matrix ι ι ℂ))
      (fun M : Matrix ι ι ℂ ↦ NormedSpace.exp M - (1 + M + (1 / 2 : ℂ) • (M * M)))
      (fun M ↦ ‖M‖ ^ 3) := by
  have hps := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)
    (𝔸 := Matrix ι ι ℂ)).isBigO_sub_partialSum_pow 3
  refine hps.congr' (Filter.Eventually.of_forall fun M ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [FormalMultilinearSeries.partialSum]
  rw [zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  refine congrArg₂ (· - ·) rfl ?_
  ext i j
  simp [NormedSpace.expSeries_apply_eq, sq]

private lemma matrix_exp_sub_lin_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Asymptotics.IsBigO (𝓝 (0 : Matrix ι ι ℂ))
      (fun M : Matrix ι ι ℂ ↦ NormedSpace.exp M - (1 + M))
      (fun M ↦ ‖M‖ ^ 2) := by
  have hps := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)
    (𝔸 := Matrix ι ι ℂ)).isBigO_sub_partialSum_pow 2
  refine hps.congr' (Filter.Eventually.of_forall fun M ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [FormalMultilinearSeries.partialSum]
  rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one]
  refine congrArg₂ (· - ·) rfl ?_
  ext i j
  simp [NormedSpace.expSeries_apply_eq]

private lemma isBigO_norm_pow_of_isBigO_id {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f (fun τ : ℝ ↦ τ)) (k : ℕ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ ‖f τ‖ ^ k) (fun τ : ℝ ↦ τ ^ k) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hf
  refine Asymptotics.isBigO_iff.mpr ⟨(max c 0) ^ k, hc.mono fun τ hτ ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), norm_pow, Real.norm_eq_abs]
  have hle : ‖f τ‖ ≤ max c 0 * |τ| :=
    hτ.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg τ))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle k

private lemma tendsto_zero_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {k : ℕ} (hk : 0 < k)
    (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f (fun τ : ℝ ↦ τ ^ k)) :
    Tendsto f (𝓝 (0 : ℝ)) (𝓝 0) :=
  hf.trans_tendsto ((continuous_pow k : Continuous fun τ : ℝ ↦ τ ^ k).tendsto' 0 0
    (zero_pow hk.ne'))

private lemma isBigO_mul_left_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {g : ℝ → ℝ} (U : Matrix ι ι ℂ)
    (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f g) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ U * f τ) g := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hf
  exact Asymptotics.isBigO_iff.mpr ⟨‖U‖ * c, hc.mono fun τ hτ ↦ (norm_mul_le U _).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hτ (norm_nonneg U))⟩

private lemma isBigO_pow_succ_pow (k : ℕ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ τ ^ (k + 1)) (fun τ : ℝ ↦ τ ^ k) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  have hlt : |τ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < 1).le
  rw [norm_pow, norm_pow, Real.norm_eq_abs, one_mul, pow_succ']
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg τ) k) hlt

private lemma isBigO_abs_cubed_quartic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₃ M₄ : Matrix ι ι ℂ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ ((|τ| ^ 3 : ℝ) : ℂ) • M₃ + ((|τ| ^ 4 : ℝ) : ℂ) • M₄)
      (fun τ : ℝ ↦ τ ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨‖M₃‖ + ‖M₄‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  have hlt : |τ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < 1).le
  rw [norm_pow, Real.norm_eq_abs]
  calc ‖((|τ| ^ 3 : ℝ) : ℂ) • M₃ + ((|τ| ^ 4 : ℝ) : ℂ) • M₄‖
      ≤ ‖((|τ| ^ 3 : ℝ) : ℂ) • M₃‖ + ‖((|τ| ^ 4 : ℝ) : ℂ) • M₄‖ := norm_add_le _ _
    _ = |τ| ^ 3 * ‖M₃‖ + |τ| ^ 3 * |τ| * ‖M₄‖ := by
        simp only [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (abs_nonneg τ) _)]; ring
    _ ≤ |τ| ^ 3 * ‖M₃‖ + |τ| ^ 3 * 1 * ‖M₄‖ := by gcongr
    _ = (‖M₃‖ + ‖M₄‖) * |τ| ^ 3 := by ring

/-- Exact four-factor single-step recursion for `thermoEvolution` upon appending
`hubbardStepList`. -/
theorem thermoEvolution_append_hubbardStepList {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ))
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ)
    (st : HubbardStepNoise Γ) :
    thermoEvolution (hs ++ hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) =
      thermoEvolution hs *
        NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) *
        NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1)) *
        NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1)) *
        NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt st.2.2)) := by
  have hstep : thermoEvolution (hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) =
      NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) *
        (NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1)) *
          (NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1)) *
            (NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt st.2.2)) * 1))) := rfl
  rw [thermoEvolution_append, hstep]; simp only [Matrix.mul_one, Matrix.mul_assoc]

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Decomposition of the combined step generator $dh = i\,dt\,h_0 + i\sqrt{u}\,dB$. -/
theorem hubbardStepDh_eq_h0_add_stepDB (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2 =
      Complex.I • ((dt : ℂ) • h0Matrix ε μ r s) +
        Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) := by
  have hd : hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2 =
      Complex.I • ((dt : ℂ) • h0Matrix ε μ r s) + Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1 +
        Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1 +
        Complex.I • dh3Mat sqrtU ν₃ ε₃ dt st.2.2 := rfl
  have h1 : dh1Mat sqrtU ν₁ ε₁ dt st.1 =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (st.1 j : ℂ)) • chanD ν₁ (ε₁ : ℂ) j := rfl
  have h2 : dh2Mat sqrtU ν₂ ε₂ dt st.2.1 =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (st.2.1 j : ℂ)) • chanE ν₂ (ε₂ : ℂ) j := rfl
  have h3 : dh3Mat sqrtU ν₃ ε₃ dt st.2.2 =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (st.2.2 j : ℂ)) • chanF ν₃ (ε₃ : ℂ) j := rfl
  rw [hd, h1, h2, h3]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, stepDB_apply, smul_eq_mul,
    Complex.ofReal_mul, Finset.mul_sum, add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cross-channel commutator $[dh_1, dh_2] + [dh_1, dh_3] + [dh_2, dh_3]$ separating the
four-factor Trotter step from the combined single-exponential step at order $dt$. -/
noncomputable def stepChannelComm (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ)
    (st : HubbardStepNoise Γ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  (dh1Mat sqrtU ν₁ ε₁ dt st.1 * dh2Mat sqrtU ν₂ ε₂ dt st.2.1 -
    dh2Mat sqrtU ν₂ ε₂ dt st.2.1 * dh1Mat sqrtU ν₁ ε₁ dt st.1) +
  (dh1Mat sqrtU ν₁ ε₁ dt st.1 * dh3Mat sqrtU ν₃ ε₃ dt st.2.2 -
    dh3Mat sqrtU ν₃ ε₃ dt st.2.2 * dh1Mat sqrtU ν₁ ε₁ dt st.1) +
  (dh2Mat sqrtU ν₂ ε₂ dt st.2.1 * dh3Mat sqrtU ν₃ ε₃ dt st.2.2 -
    dh3Mat sqrtU ν₃ ε₃ dt st.2.2 * dh2Mat sqrtU ν₂ ε₂ dt st.2.1)

theorem stepChannelComm_def (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      (dh1Mat sqrtU ν₁ ε₁ dt st.1 * dh2Mat sqrtU ν₂ ε₂ dt st.2.1 -
        dh2Mat sqrtU ν₂ ε₂ dt st.2.1 * dh1Mat sqrtU ν₁ ε₁ dt st.1) +
      (dh1Mat sqrtU ν₁ ε₁ dt st.1 * dh3Mat sqrtU ν₃ ε₃ dt st.2.2 -
        dh3Mat sqrtU ν₃ ε₃ dt st.2.2 * dh1Mat sqrtU ν₁ ε₁ dt st.1) +
      (dh2Mat sqrtU ν₂ ε₂ dt st.2.1 * dh3Mat sqrtU ν₃ ε₃ dt st.2.2 -
        dh3Mat sqrtU ν₃ ε₃ dt st.2.2 * dh2Mat sqrtU ν₂ ε₂ dt st.2.1) := by rfl

@[simp]
theorem stepChannelComm_apply (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ)
    (x y : MajoranaIdx Γ) :
    stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st x y =
      ((dh1Mat sqrtU ν₁ ε₁ dt st.1 * dh2Mat sqrtU ν₂ ε₂ dt st.2.1 -
        dh2Mat sqrtU ν₂ ε₂ dt st.2.1 * dh1Mat sqrtU ν₁ ε₁ dt st.1) +
      (dh1Mat sqrtU ν₁ ε₁ dt st.1 * dh3Mat sqrtU ν₃ ε₃ dt st.2.2 -
        dh3Mat sqrtU ν₃ ε₃ dt st.2.2 * dh1Mat sqrtU ν₁ ε₁ dt st.1) +
      (dh2Mat sqrtU ν₂ ε₂ dt st.2.1 * dh3Mat sqrtU ν₃ ε₃ dt st.2.2 -
        dh3Mat sqrtU ν₃ ε₃ dt st.2.2 * dh2Mat sqrtU ν₂ ε₂ dt st.2.1)) x y := by rfl

/-- Vanishing of `stepChannelComm` when only channel 1 is active ($\nu_2 = \nu_3 = 0$). -/
theorem stepChannelComm_eq_zero_of_nu2_nu3_eq_zero (sqrtU ν₁ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ)
    (st : HubbardStepNoise Γ) :
    stepChannelComm sqrtU ν₁ 0 0 ε₁ ε₂ ε₃ dt st = 0 := by
  have h2 : dh2Mat sqrtU 0 ε₂ dt st.2.1 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [(chan_zero (ε₂ : ℂ) j).2.1, smul_zero]
  have h3 : dh3Mat sqrtU 0 ε₃ dt st.2.2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [(chan_zero (ε₃ : ℂ) j).2.2, smul_zero]
  simp [stepChannelComm_def, h2, h3]

/-- Cross-channel orthogonality `∫ stepChannelComm = 0` under `hubbardStepMeasure Γ`. -/
theorem integrable_and_integral_stepChannelComm_eq_zero (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) :
    Integrable (stepChannelComm (Γ := Γ) sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt) (hubbardStepMeasure Γ) ∧
    ∫ st, stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st ∂hubbardStepMeasure Γ = 0 := by
  let c := sqrtU * ((Real.sqrt dt : ℝ) : ℂ)
  let C := stepChanGen (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
  let P (m₁ m₂ : Fin 3) : HubbardStepNoise Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
    fun st ↦ (∑ i : Γ, (c * (stepNoiseChan m₁ st i : ℂ)) • C m₁ i) *
      (∑ j : Γ, (c * (stepNoiseChan m₂ st j : ℂ)) • C m₂ j)
  have hpair (m₁ m₂ : Fin 3) (hm : m₁ ≠ m₂) :
      Integrable (P m₁ m₂) (hubbardStepMeasure Γ) ∧
      ∫ st, P m₁ m₂ st ∂hubbardStepMeasure Γ = 0 := by
    have hexp (st : HubbardStepNoise Γ) : P m₁ m₂ st = ∑ i : Γ, ∑ j : Γ,
        ((c * c) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
          (C m₁ i * C m₂ j) := by
      dsimp only [P]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    have ht (i j : Γ) : Integrable (fun st : HubbardStepNoise Γ ↦
        ((c * c) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
          (C m₁ i * C m₂ j)) (hubbardStepMeasure Γ) :=
      (((integrable_and_integral_stepNoiseChan_mul m₁ m₂ i j).1).const_mul _).smul_const _
    have hPeq : P m₁ m₂ = fun st ↦ ∑ i : Γ, ∑ j : Γ,
        ((c * c) * ((stepNoiseChan m₁ st i : ℂ) * (stepNoiseChan m₂ st j : ℂ))) •
          (C m₁ i * C m₂ j) := funext hexp
    rw [hPeq]
    refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht i j, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ht i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ ht i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_smul_const, integral_const_mul,
      (integrable_and_integral_stepNoiseChan_mul m₁ m₂ i j).2]; simp [hm]
  obtain ⟨hI12, hV12⟩ := hpair 0 1 (by decide)
  obtain ⟨hI21, hV21⟩ := hpair 1 0 (by decide)
  obtain ⟨hI13, hV13⟩ := hpair 0 2 (by decide)
  obtain ⟨hI31, hV31⟩ := hpair 2 0 (by decide)
  obtain ⟨hI23, hV23⟩ := hpair 1 2 (by decide)
  obtain ⟨hI32, hV32⟩ := hpair 2 1 (by decide)
  have h12 : Integrable (fun st ↦ P 0 1 st - P 1 0 st) (hubbardStepMeasure Γ) := hI12.sub hI21
  have h13 : Integrable (fun st ↦ P 0 2 st - P 2 0 st) (hubbardStepMeasure Γ) := hI13.sub hI31
  have h23 : Integrable (fun st ↦ P 1 2 st - P 2 1 st) (hubbardStepMeasure Γ) := hI23.sub hI32
  have h1213 : Integrable (fun st ↦ (P 0 1 st - P 1 0 st) + (P 0 2 st - P 2 0 st))
      (hubbardStepMeasure Γ) := h12.add h13
  have heq : ∀ st, stepChannelComm (Γ := Γ) sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      (P 0 1 st - P 1 0 st) + (P 0 2 st - P 2 0 st) + (P 1 2 st - P 2 1 st) := fun _ ↦ rfl
  refine ⟨(h1213.add h23).congr (Filter.Eventually.of_forall fun st ↦ (heq st).symm), ?_⟩
  simp_rw [heq]
  rw [integral_add h1213 h23, integral_add h12 h13,
    integral_sub hI12 hI21, integral_sub hI13 hI31, integral_sub hI23 hI32,
    hV12, hV21, hV13, hV31, hV23, hV32]
  simp

/-- Untransformed Euler–Itô increment `dU` for the thermodynamic evolution matrix $U$. -/
noncomputable def untransformedStepU (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ)
    (U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  U * (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)) +
    (((u * dt / 2) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) : ℝ) : ℂ) • 1 -
    Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st))

theorem untransformedStepU_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ)
    (U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    untransformedStepU ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st U =
      U * (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)) +
        (((u * dt / 2) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) : ℝ) : ℂ) • 1 -
        Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st)) := by rfl

@[simp]
theorem untransformedStepU_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ)
    (U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (x y : MajoranaIdx Γ) :
    untransformedStepU ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st U x y =
      (U * (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)) +
        (((u * dt / 2) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) : ℝ) : ℂ) • 1 -
        Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st))) x y := by rfl

private lemma stepDB_sq_param_eq (ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ τ : ℝ) (st : HubbardStepNoise Γ) :
    stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st =
      ((|τ| : ℝ) : ℂ) • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st := by
  ext x y; simp only [stepDB_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Real.sqrt_sq_eq_abs, Real.sqrt_one, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linear $O(\tau)$ bound on the single-step Hubbard generator `hubbardStepDh` with $dt = \tau^2$
as $\tau \to 0$. -/
theorem hubbardStepDh_isBigO_id (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ) (st : HubbardStepNoise Γ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2)
      (fun τ : ℝ ↦ τ) := by
  have h0 : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ Complex.I • (((τ ^ 2 : ℝ) : ℂ) • h0Matrix ε μ r s)) (fun τ : ℝ ↦ τ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖h0Matrix ε μ r s‖, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    have hlt : |τ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < 1).le
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Complex.norm_real, norm_pow,
      Real.norm_eq_abs, sq, mul_comm (|τ| * |τ|), ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (abs_nonneg τ)) hlt
  have hB : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st))
      (fun τ : ℝ ↦ τ) :=
    Asymptotics.isBigO_iff.mpr ⟨‖sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖,
      Filter.Eventually.of_forall fun τ ↦ by
        rw [stepDB_sq_param_eq, smul_comm sqrtU, norm_smul, Complex.norm_I, one_mul, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, abs_abs, mul_comm, ← Real.norm_eq_abs]⟩
  simpa only [hubbardStepDh_eq_h0_add_stepDB] using h0.add hB

omit [DecidableEq Γ] in
private lemma dh_chan_sq_scale (c : ℂ) (τ : ℝ) (f : Γ → ℝ)
    (G : Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    (∑ j : Γ, (c * ((Real.sqrt (τ ^ 2) : ℝ) : ℂ) * (f j : ℂ)) • G j) =
      ((|τ| : ℝ) : ℂ) • ∑ j : Γ, (c * ((Real.sqrt 1 : ℝ) : ℂ) * (f j : ℂ)) • G j := by
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_one, Complex.ofReal_one, mul_one, smul_smul]; congr 1; ring

/-- Quadratic $O(\tau^2)$ bound on `stepChannelComm` with $dt = \tau^2$ as $\tau \to 0$. -/
theorem stepChannelComm_isBigO_sq (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ)
    (st : HubbardStepNoise Γ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st)
      (fun τ : ℝ ↦ τ ^ 2) := by
  have hscale (τ : ℝ) : stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st =
      ((τ ^ 2 : ℝ) : ℂ) • stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st := by
    have h1 : dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1 = ((|τ| : ℝ) : ℂ) • dh1Mat sqrtU ν₁ ε₁ 1 st.1 :=
      dh_chan_sq_scale sqrtU τ st.1 (chanD ν₁ (ε₁ : ℂ))
    have h2 : dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1 =
        ((|τ| : ℝ) : ℂ) • dh2Mat sqrtU ν₂ ε₂ 1 st.2.1 :=
      dh_chan_sq_scale sqrtU τ st.2.1 (chanE ν₂ (ε₂ : ℂ))
    have h3 : dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2 =
        ((|τ| : ℝ) : ℂ) • dh3Mat sqrtU ν₃ ε₃ 1 st.2.2 :=
      dh_chan_sq_scale sqrtU τ st.2.2 (chanF ν₃ (ε₃ : ℂ))
    have habs : ((|τ| : ℝ) : ℂ) * ((|τ| : ℝ) : ℂ) = ((τ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, sq_abs]
    simp only [stepChannelComm_def, h1, h2, h3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, habs,
      smul_sub, smul_add]
  refine Asymptotics.isBigO_iff.mpr
    ⟨‖stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖, Filter.Eventually.of_forall fun τ ↦ ?_⟩
  rw [hscale τ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg τ), mul_comm]

/-- Single-exponential pathwise second-order expansion for $U$: with $dt = \tau^2$,
$U e^{-dh(\tau^2)} - U = U(-dh(\tau^2) + \frac{1}{2} dh(\tau^2)^2) + O(\tau^3)$ as $\tau \to 0$. -/
theorem theorem_5_3_a_one_factor_isBigO (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ) (st : HubbardStepNoise Γ)
    (U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ U * NormedSpace.exp (-dh τ) - U -
        U * (-dh τ + (1 / 2 : ℂ) • (dh τ * dh τ)))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro dh
  have hdhO := (hubbardStepDh_isBigO_id ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st).neg_left
  have hexp := (matrix_exp_sub_quad_isBigO.comp_tendsto
    (tendsto_zero_of_isBigO_pow zero_lt_one (by simpa using hdhO))).trans
    (isBigO_norm_pow_of_isBigO_id hdhO 3)
  refine (isBigO_mul_left_const U hexp).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only [Function.comp_apply]
  simp only [neg_mul_neg, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]; abel

private lemma mul_second_order_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F₁ F₂ : ℝ → Matrix ι ι ℂ} {L₁ Q₁ L₂ Q₂ : Matrix ι ι ℂ}
    (h₁ : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ F₁ τ - (1 + ((|τ| : ℝ) : ℂ) • L₁ + ((τ ^ 2 : ℝ) : ℂ) • Q₁)) (fun τ ↦ τ ^ 3))
    (h₂ : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ F₂ τ - (1 + ((|τ| : ℝ) : ℂ) • L₂ + ((τ ^ 2 : ℝ) : ℂ) • Q₂)) (fun τ ↦ τ ^ 3)) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ F₁ τ * F₂ τ -
        (1 + ((|τ| : ℝ) : ℂ) • (L₁ + L₂) + ((τ ^ 2 : ℝ) : ℂ) • (Q₁ + Q₂ + L₁ * L₂)))
      (fun τ ↦ τ ^ 3) := by
  let P₁ := fun τ : ℝ ↦ (1 : Matrix ι ι ℂ) + ((|τ| : ℝ) : ℂ) • L₁ + ((τ ^ 2 : ℝ) : ℂ) • Q₁
  let P₂ := fun τ : ℝ ↦ (1 : Matrix ι ι ℂ) + ((|τ| : ℝ) : ℂ) • L₂ + ((τ ^ 2 : ℝ) : ℂ) • Q₂
  have hcP₁ : ContinuousAt P₁ 0 :=
    ((continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_abs).smul continuous_const)).add
      ((Complex.continuous_ofReal.comp (continuous_pow 2)).smul continuous_const)).continuousAt
  have hcP₂ : ContinuousAt P₂ 0 :=
    ((continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_abs).smul continuous_const)).add
      ((Complex.continuous_ofReal.comp (continuous_pow 2)).smul continuous_const)).continuousAt
  have hbF₁ : Asymptotics.IsBigO (𝓝 (0 : ℝ)) F₁ (fun _ : ℝ ↦ (1 : ℝ)) :=
    (((tendsto_zero_of_isBigO_pow (by decide) h₁).isBigO_one ℝ).add
      (hcP₁.isBigO_one ℝ)).congr_left fun τ ↦ sub_add_cancel (F₁ τ) (P₁ τ)
  have hdiff : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ F₁ τ * F₂ τ - P₁ τ * P₂ τ)
      (fun τ ↦ τ ^ 3) := by
    rw [show (fun τ ↦ F₁ τ * F₂ τ - P₁ τ * P₂ τ) =
        fun τ ↦ F₁ τ * (F₂ τ - P₂ τ) + (F₁ τ - P₁ τ) * P₂ τ from funext fun _ ↦ by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact ((hbF₁.mul h₂).congr_right fun _ ↦ one_mul _).add
      ((h₁.mul (hcP₂.isBigO_one ℝ)).congr_right fun _ ↦ mul_one _)
  have hpoly : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ P₁ τ * P₂ τ -
        (1 + ((|τ| : ℝ) : ℂ) • (L₁ + L₂) + ((τ ^ 2 : ℝ) : ℂ) • (Q₁ + Q₂ + L₁ * L₂)))
      (fun τ ↦ τ ^ 3) := by
    refine (isBigO_abs_cubed_quartic (L₁ * Q₂ + Q₁ * L₂) (Q₁ * Q₂)).congr'
      (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
    have hsq : ((τ ^ 2 : ℝ) : ℂ) = ((|τ| ^ 2 : ℝ) : ℂ) := by rw [sq_abs]
    dsimp only [P₁, P₂]; rw [hsq]
    ext i j; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_pow]; ring
  simpa only [sub_add_sub_cancel] using hdiff.add hpoly

/-- Four-factor pathwise second-order expansion for $U$: with $dt = \tau^2$, the four-factor
Trotter step satisfies $U E_0 E_1 E_2 E_3 - U =
U(-dh - \frac{1}{2}\mathrm{stepChannelComm} + \frac{1}{2} dh^2) + O(\tau^3)$ as $\tau \to 0$. -/
theorem theorem_5_3_a_four_factor_isBigO (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ) (st : HubbardStepNoise Γ)
    (U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    let comm := fun τ : ℝ ↦ stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦
        U * NormedSpace.exp (-(Complex.I • (((τ ^ 2 : ℝ) : ℂ) • h0Matrix ε μ r s))) *
          NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1)) *
          NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1)) *
          NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2)) - U -
        U * (-dh τ - (1 / 2 : ℂ) • comm τ + (1 / 2 : ℂ) • (dh τ * dh τ)))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro dh comm
  let X₀ := -(Complex.I • h0Matrix ε μ r s)
  let X₁ := -(Complex.I • dh1Mat sqrtU ν₁ ε₁ 1 st.1)
  let X₂ := -(Complex.I • dh2Mat sqrtU ν₂ ε₂ 1 st.2.1)
  let X₃ := -(Complex.I • dh3Mat sqrtU ν₃ ε₃ 1 st.2.2)
  have h1s (τ : ℝ) : -(Complex.I • dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1) = ((|τ| : ℝ) : ℂ) • X₁ := by
    rw [show dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1 = ((|τ| : ℝ) : ℂ) • dh1Mat sqrtU ν₁ ε₁ 1 st.1 from
      dh_chan_sq_scale sqrtU τ st.1 (chanD ν₁ (ε₁ : ℂ)), smul_comm Complex.I, smul_neg]
  have h2s (τ : ℝ) : -(Complex.I • dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1) =
      ((|τ| : ℝ) : ℂ) • X₂ := by
    rw [show dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1 =
      ((|τ| : ℝ) : ℂ) • dh2Mat sqrtU ν₂ ε₂ 1 st.2.1 from
      dh_chan_sq_scale sqrtU τ st.2.1 (chanE ν₂ (ε₂ : ℂ)), smul_comm Complex.I, smul_neg]
  have h3s (τ : ℝ) : -(Complex.I • dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2) =
      ((|τ| : ℝ) : ℂ) • X₃ := by
    rw [show dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2 =
      ((|τ| : ℝ) : ℂ) • dh3Mat sqrtU ν₃ ε₃ 1 st.2.2 from
      dh_chan_sq_scale sqrtU τ st.2.2 (chanF ν₃ (ε₃ : ℂ)), smul_comm Complex.I, smul_neg]
  have h0s (τ : ℝ) : -(Complex.I • (((τ ^ 2 : ℝ) : ℂ) • h0Matrix ε μ r s)) =
      ((τ ^ 2 : ℝ) : ℂ) • X₀ := by simp only [X₀, smul_neg, smul_comm Complex.I]
  have hquadO (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
      Asymptotics.IsBigO (𝓝 (0 : ℝ))
        (fun τ : ℝ ↦ NormedSpace.exp (((|τ| : ℝ) : ℂ) • M) -
          (1 + ((|τ| : ℝ) : ℂ) • M + ((τ ^ 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (M * M))))
        (fun τ : ℝ ↦ τ ^ 3) := by
    have hlin : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ ((|τ| : ℝ) : ℂ) • M)
        (fun τ : ℝ ↦ τ) :=
      Asymptotics.isBigO_iff.mpr ⟨‖M‖, Filter.Eventually.of_forall fun τ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_abs, mul_comm,
          ← Real.norm_eq_abs]⟩
    have hexp := (matrix_exp_sub_quad_isBigO.comp_tendsto
      (tendsto_zero_of_isBigO_pow zero_lt_one (by simpa using hlin))).trans
      (isBigO_norm_pow_of_isBigO_id hlin 3)
    refine hexp.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only [Function.comp_apply]
    have hsq : (1 / 2 : ℂ) * ((|τ| : ℝ) : ℂ) * ((|τ| : ℝ) : ℂ) =
        ((τ ^ 2 : ℝ) : ℂ) * (1 / 2 : ℂ) := by
      rw [mul_assoc, ← Complex.ofReal_mul, ← sq, sq_abs]; ring
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, hsq]
  have hE0 : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ NormedSpace.exp (((τ ^ 2 : ℝ) : ℂ) • X₀) -
        (1 + ((|τ| : ℝ) : ℂ) • 0 + ((τ ^ 2 : ℝ) : ℂ) • X₀))
      (fun τ : ℝ ↦ τ ^ 3) := by
    have hX0O : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ ((τ ^ 2 : ℝ) : ℂ) • X₀)
        (fun τ : ℝ ↦ τ ^ 2) :=
      Asymptotics.isBigO_iff.mpr ⟨‖X₀‖, Filter.Eventually.of_forall fun τ ↦ by
        rw [norm_smul, Complex.norm_real, mul_comm]⟩
    have h4 : Asymptotics.IsBigO (𝓝 (0 : ℝ))
        (fun τ : ℝ ↦ NormedSpace.exp (((τ ^ 2 : ℝ) : ℂ) • X₀) - (1 + ((τ ^ 2 : ℝ) : ℂ) • X₀))
        (fun τ : ℝ ↦ τ ^ 4) := by
      have hsq : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ ‖((τ ^ 2 : ℝ) : ℂ) • X₀‖ ^ 2)
          (fun τ : ℝ ↦ τ ^ 4) :=
        Asymptotics.isBigO_iff.mpr ⟨‖X₀‖ ^ 2, Filter.Eventually.of_forall fun τ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Complex.norm_real, norm_pow,
            norm_pow, Real.norm_eq_abs, show (|τ| ^ 2 * ‖X₀‖) ^ 2 = ‖X₀‖ ^ 2 * |τ| ^ 4 by ring]⟩
      exact (matrix_exp_sub_lin_isBigO.comp_tendsto
        (tendsto_zero_of_isBigO_pow (by decide) hX0O)).trans hsq
    simpa using h4.trans (isBigO_pow_succ_pow 3)
  have hprod := mul_second_order_isBigO
    (mul_second_order_isBigO (mul_second_order_isBigO hE0 (hquadO X₁)) (hquadO X₂)) (hquadO X₃)
  have hQdiff : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ (((|τ| : ℝ) : ℂ) • (0 + X₁ + X₂ + X₃) + ((τ ^ 2 : ℝ) : ℂ) •
          (X₀ + (1 / 2 : ℂ) • (X₁ * X₁) + 0 * X₁ + (1 / 2 : ℂ) • (X₂ * X₂) +
            (0 + X₁) * X₂ + (1 / 2 : ℂ) • (X₃ * X₃) + (0 + X₁ + X₂) * X₃)) -
        (-dh τ - (1 / 2 : ℂ) • comm τ + (1 / 2 : ℂ) • (dh τ * dh τ)))
      (fun τ : ℝ ↦ τ ^ 3) := by
    refine (isBigO_abs_cubed_quartic
      ((1 / 2 : ℂ) • (X₀ * (X₁ + X₂ + X₃) + (X₁ + X₂ + X₃) * X₀))
      ((1 / 2 : ℂ) • (X₀ * X₀))).neg_left.congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only
    have hdh_eq : -dh τ = ((τ ^ 2 : ℝ) : ℂ) • X₀ + ((|τ| : ℝ) : ℂ) • (X₁ + X₂ + X₃) := by
      change -(Complex.I • (((τ ^ 2 : ℝ) : ℂ) • h0Matrix ε μ r s) +
        Complex.I • dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1 +
        Complex.I • dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1 +
        Complex.I • dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2) = _
      rw [neg_add, neg_add, neg_add, h0s τ, h1s τ, h2s τ, h3s τ, smul_add, smul_add]; abel
    have hd1 : dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1 = Complex.I • (((|τ| : ℝ) : ℂ) • X₁) := by
      rw [← h1s τ, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hd2 : dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1 = Complex.I • (((|τ| : ℝ) : ℂ) • X₂) := by
      rw [← h2s τ, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hd3 : dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2 = Complex.I • (((|τ| : ℝ) : ℂ) • X₃) := by
      rw [← h3s τ, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hsq : ((τ ^ 2 : ℝ) : ℂ) = ((|τ| ^ 2 : ℝ) : ℂ) := by rw [sq_abs]
    rw [show dh τ * dh τ = (-dh τ) * (-dh τ) by rw [neg_mul_neg], hdh_eq]
    simp only [comm, stepChannelComm_def, hd1, hd2, hd3, hsq]
    ext i j
    simp only [Matrix.zero_mul, zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, smul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Complex.ofReal_pow]
    linear_combination -((((|τ| : ℝ) : ℂ) ^ 2 *
      ((X₁ * X₂) i j + (X₁ * X₃) i j + (X₂ * X₃) i j -
        (X₂ * X₁) i j - (X₃ * X₁) i j - (X₃ * X₂) i j) / 2) * Complex.I_sq)
  refine (isBigO_mul_left_const U (hprod.add hQdiff)).congr'
    (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  rw [h0s τ, h1s τ, h2s τ, h3s τ]
  simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]; abel

private def leftMulCLM {m : Type*} [Fintype m] (L : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ where
  toFun M := L * M
  map_add' _ _ := Matrix.mul_add L _ _
  map_smul' _ _ := by simp
  cont := continuous_const.mul continuous_id

private def rightMulCLM {m : Type*} [Fintype m] (R : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ where
  toFun M := M * R
  map_add' _ _ := Matrix.add_mul _ _ R
  map_smul' _ _ := by simp
  cont := continuous_id.mul continuous_const

private lemma integrable_mul_left {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (L : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    Integrable (fun ω ↦ L * F ω) μ :=
  (leftMulCLM L).integrable_comp hF

private lemma integral_mul_left {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (L : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    ∫ ω, L * F ω ∂μ = L * ∫ ω, F ω ∂μ :=
  (leftMulCLM L).integral_comp_comm hF

private lemma integrable_mul_right {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (R : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    Integrable (fun ω ↦ F ω * R) μ :=
  (rightMulCLM R).integrable_comp hF

private lemma integral_mul_right {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (R : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    ∫ ω, F ω * R ∂μ = (∫ ω, F ω ∂μ) * R :=
  (rightMulCLM R).integral_comp_comm hF

/-- Conditional Gaussian expectation identity for $U$: integrating
$U(-dh + \frac{1}{2}dh^2)$ against `hubbardStepMeasure Γ` yields the expectation of
`untransformedStepU` minus the deterministic $O(dt^2)$ term $\frac{dt^2}{2} U h_0^2$. -/
theorem theorem_5_3_a_integral_step (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) {dt : ℝ} (hdt : 0 ≤ dt)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    let dh := fun st : HubbardStepNoise Γ ↦
      hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2
    ∫ st, U * (-dh st + (1 / 2 : ℂ) • (dh st * dh st)) ∂hubbardStepMeasure Γ =
      (∫ st, untransformedStepU ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st U
        ∂hubbardStepMeasure Γ) -
      ((dt ^ 2 / 2 : ℝ) : ℂ) • (U * (h0Matrix ε μ r s * h0Matrix ε μ r s)) := by
  intro dh
  let h₀ := h0Matrix ε μ r s
  let B := stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  have hIB : Integrable B (hubbardStepMeasure Γ) := integrable_stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  have hVB : ∫ st, B st ∂hubbardStepMeasure Γ = 0 := integral_stepDB_eq_zero ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  obtain ⟨hIB2, _⟩ := integrable_and_integral_stepDB_mul_mat_mul_stepDB
    (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt 1
  simp_rw [Matrix.mul_one] at hIB2
  have hVB2 := integral_stepDB_mul_self (Γ := Γ) hdt h1 h2 h3 hν₁ hν₂ hν₃
  have h_untr : ∫ st, untransformedStepU ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st U
      ∂hubbardStepMeasure Γ =
      U * (-(Complex.I • ((dt : ℂ) • h₀)) +
        (((u * dt / 2) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) : ℝ) : ℂ) • 1) := by
    have heq (st : HubbardStepNoise Γ) :
        untransformedStepU ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st U =
          U * (-(Complex.I • ((dt : ℂ) • h₀)) +
            (((u * dt / 2) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) : ℝ) : ℂ) • 1) -
          (Complex.I * sqrtU) • (U * B st) := by
      simp [untransformedStepU_def, Matrix.mul_sub, smul_smul, h₀, B]
    have hUB : Integrable (fun st ↦ (Complex.I * sqrtU) • (U * B st))
        (hubbardStepMeasure Γ) :=
      (integrable_mul_left U hIB).smul (Complex.I * sqrtU)
    simp_rw [heq]
    rw [integral_sub (integrable_const _) hUB, integral_const, probReal_univ, one_smul,
      integral_smul, integral_mul_left U hIB, hVB]
    simp
  let Llin := fun st : HubbardStepNoise Γ ↦
    (Complex.I * sqrtU) • B st + ((1 / 2 : ℂ) * (dt : ℂ) * sqrtU) • (h₀ * B st + B st * h₀)
  have hL1 : Integrable (fun st ↦ (Complex.I * sqrtU) • B st) (hubbardStepMeasure Γ) :=
    hIB.smul (Complex.I * sqrtU)
  have hL2_inner : Integrable (fun st ↦ h₀ * B st + B st * h₀) (hubbardStepMeasure Γ) :=
    (integrable_mul_left h₀ hIB).add (integrable_mul_right h₀ hIB)
  have hL2 : Integrable (fun st ↦ ((1 / 2 : ℂ) * (dt : ℂ) * sqrtU) • (h₀ * B st + B st * h₀))
      (hubbardStepMeasure Γ) :=
    hL2_inner.smul ((1 / 2 : ℂ) * (dt : ℂ) * sqrtU)
  have hlin_int : Integrable Llin (hubbardStepMeasure Γ) := hL1.add hL2
  have hlin_zero : ∫ st, U * Llin st ∂hubbardStepMeasure Γ = 0 := by
    rw [integral_mul_left U hlin_int]
    dsimp only [Llin]
    rw [integral_add hL1 hL2, integral_smul, integral_smul,
      integral_add (integrable_mul_left h₀ hIB) (integrable_mul_right h₀ hIB),
      integral_mul_left h₀ hIB, integral_mul_right h₀ hIB, hVB]
    simp
  have h_quad (st : HubbardStepNoise Γ) :
      U * (-dh st + (1 / 2 : ℂ) • (dh st * dh st)) =
        (U * (-(Complex.I • ((dt : ℂ) • h₀))) - ((dt ^ 2 / 2 : ℝ) : ℂ) • (U * (h₀ * h₀))) -
        ((1 / 2 : ℂ) * (u : ℂ)) • (U * (B st * B st)) - U * Llin st := by
    have hdh : dh st = Complex.I • ((dt : ℂ) • h₀) + (Complex.I * sqrtU) • B st := by
      simpa [dh, h₀, B, smul_smul] using
        hubbardStepDh_eq_h0_add_stepDB ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
    rw [hdh]; ext x y
    simp only [Llin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, smul_add, smul_smul, neg_add, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination -(1 / 2 : ℂ) * (U * (B st * B st)) x y * hsqrtU +
      ((1 / 2 : ℂ) * ((dt : ℂ) ^ 2 * (U * (h₀ * h₀)) x y) +
        (1 / 2 : ℂ) * ((dt : ℂ) * sqrtU * ((U * (h₀ * B st)) x y + (U * (B st * h₀)) x y)) +
        (1 / 2 : ℂ) * (sqrtU ^ 2 * (U * (B st * B st)) x y)) * Complex.I_sq
  have hUB2 : Integrable (fun st ↦ ((1 / 2 : ℂ) * (u : ℂ)) • (U * (B st * B st)))
      (hubbardStepMeasure Γ) :=
    (integrable_mul_left U hIB2).smul ((1 / 2 : ℂ) * (u : ℂ))
  have hsub1 : Integrable (fun st ↦
      (U * (-(Complex.I • ((dt : ℂ) • h₀))) - ((dt ^ 2 / 2 : ℝ) : ℂ) • (U * (h₀ * h₀))) -
        ((1 / 2 : ℂ) * (u : ℂ)) • (U * (B st * B st))) (hubbardStepMeasure Γ) :=
    (integrable_const _).sub hUB2
  have hUL : Integrable (fun st ↦ U * Llin st) (hubbardStepMeasure Γ) :=
    integrable_mul_left U hlin_int
  simp_rw [h_quad]
  rw [integral_sub hsub1 hUL, hlin_zero, sub_zero,
    integral_sub (integrable_const _) hUB2, integral_const, probReal_univ, one_smul,
    integral_smul, integral_mul_left U hIB2, hVB2, h_untr]
  ext x y
  simp only [Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_add,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

end Theorem53a

end Papers.arxiv_2511_13581
