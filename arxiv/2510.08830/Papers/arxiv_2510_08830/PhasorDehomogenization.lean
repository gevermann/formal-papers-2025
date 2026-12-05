module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhi Xu, Yifan Guo, Hiroki Kawabe,
   Kentaro Yaji, "Data-driven multifidelity and multiscale topology optimization based on
   phasor-based evolutionary de-homogenization", arXiv:2510.08830 (v1),
   https://arxiv.org/abs/2510.08830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Positivity

/-!
# Phasor-Based Evolutionary De-Homogenization (`arXiv:2510.08830v1`)

Formalizes the phasor-based de-homogenization pipeline mapping coarse-mesh orthotropic
microstructure parameters into oscillatory wave-fields, demodulated directional phase fields,
and thresholded binary microstructures.

## Main declarations

- **Orthogonal lamination frame**:
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationDir1`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationDir2`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationDir`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_laminationDir1`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_laminationDir2`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_laminationDir`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.inner_laminationDir1_laminationDir2`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.orthonormal_laminationDir`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationDir_add_pi`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationDir1_add_pi_div_two`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationDir2_add_pi_div_two`.
- **Anisotropic distance and phasor kernel**:
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.anisotropicDistSq`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.anisotropicDistSq_nonneg`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.anisotropicDistSq_one`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.anisotropicDistSq_eq_zero_iff`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorKernel`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_phasorKernel`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorKernel_ne_zero`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_phasorKernel_le_one`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorKernel_at_center`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorKernel_phase_shift`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorKernel_translation_phase`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.phasorKernel_conj_neg_dir`.
- **Coherent global wave-field superposition**:
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.globalPhasorField`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_globalPhasorField_le`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.norm_globalPhasorField_le_one`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.re_globalPhasorField`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.globalPhasorField_mul_unitPhase`.
- **Sawtooth wave demodulation and directional phase fields**:
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.sawtoothPeriodic`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.demodulatedPhase`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.demodulatedPhase_mem_Ico`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.demodulatedPhase_eq_of_arg_lt_pi`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.symmetricDemodPhase`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.symmetricDemodPhase_mem_Icc`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.symmetricDemodPhase_conj`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.symmetricDemodPhase_neg`.
- **Thresholding, Boolean union de-homogenization, and 1D period volume fraction**:
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationLayer`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.binaryMicrostructureSet`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.binaryMicrostructureBool`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.binaryMicrostructureBool_eq_true_iff`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.binaryMicrostructureSet_mono`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationLayer_zero`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.laminationLayer_one`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.volume_demodulatedPhase_lt_one_period`.
- **Concrete two-element coarse-mesh witness**:
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.twoElementWitness_valid`.

## Source correspondence

- Compiled source `main2.tex` (`arXiv:2510.08830v1`),
  Section 2.2.1 (detail pixel-based structure from phasor-based de-homogenization; Eqs. 8–11):
  orthogonal lamination frame, phasor kernel, coherent global wave-field superposition, sawtooth
  demodulation, and thresholded Boolean union.
-/

open scoped InnerProductSpace

public section

namespace Papers.arxiv_2510_08830.EvolutionaryDehomogenization

/-! ### 1. Orthogonal Lamination Frame -/

/-- First unit lamination direction vector $(\cos \theta, \sin \theta) \in \mathbb{R}^2$
determined by the local orientation angle $\theta$. -/
noncomputable def laminationDir1 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `laminationDir1`. -/
theorem laminationDir1_def (θ : ℝ) :
    laminationDir1 θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- Coordinate evaluation of `laminationDir1`. -/
@[simp, grind =]
theorem laminationDir1_apply (θ : ℝ) (i : Fin 2) :
    laminationDir1 θ i = ![Real.cos θ, Real.sin θ] i := by rfl

/-- Second unit lamination direction vector $(-\sin \theta, \cos \theta) \in \mathbb{R}^2$,
orthogonal to `laminationDir1 θ`. -/
noncomputable def laminationDir2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `laminationDir2`. -/
theorem laminationDir2_def (θ : ℝ) :
    laminationDir2 θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by rfl

/-- Coordinate evaluation of `laminationDir2`. -/
@[simp, grind =]
theorem laminationDir2_apply (θ : ℝ) (i : Fin 2) :
    laminationDir2 θ i = ![-Real.sin θ, Real.cos θ] i := by rfl

/-- Indexed family of the two orthogonal unit lamination directions at angle $\theta$:
index `0` selects `laminationDir1 θ` and index `1` selects `laminationDir2 θ`. -/
noncomputable def laminationDir (θ : ℝ) (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  Fin.cases (laminationDir1 θ) (fun _ ↦ laminationDir2 θ) j

/-- Definitional unfolding of `laminationDir`. -/
theorem laminationDir_def (θ : ℝ) (j : Fin 2) :
    laminationDir θ j = Fin.cases (laminationDir1 θ) (fun _ ↦ laminationDir2 θ) j := by rfl

/-- Coordinate evaluation of `laminationDir`. -/
@[simp, grind =]
theorem laminationDir_apply (θ : ℝ) (j i : Fin 2) :
    laminationDir θ j i =
      (Fin.cases (laminationDir1 θ) (fun _ ↦ laminationDir2 θ) j :
        EuclideanSpace ℝ (Fin 2)) i := by rfl

/-- Evaluation of `laminationDir` at index `0`. -/
@[simp, grind =]
theorem laminationDir_zero (θ : ℝ) : laminationDir θ 0 = laminationDir1 θ := by rfl

/-- Evaluation of `laminationDir` at index `1`. -/
@[simp, grind =]
theorem laminationDir_one (θ : ℝ) : laminationDir θ 1 = laminationDir2 θ := by rfl

/-- The first lamination direction vector has unit Euclidean norm. -/
theorem norm_laminationDir1 (θ : ℝ) : ‖laminationDir1 θ‖ = 1 := by
  have hsq : ‖laminationDir1 θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [laminationDir1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (laminationDir1 θ)]

/-- The second lamination direction vector has unit Euclidean norm. -/
theorem norm_laminationDir2 (θ : ℝ) : ‖laminationDir2 θ‖ = 1 := by
  have hsq : ‖laminationDir2 θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [laminationDir2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    exact Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (laminationDir2 θ)]

/-- Both lamination direction vectors have unit Euclidean norm. -/
theorem norm_laminationDir (θ : ℝ) (j : Fin 2) : ‖laminationDir θ j‖ = 1 := by
  fin_cases j
  · exact norm_laminationDir1 θ
  · exact norm_laminationDir2 θ

/-- The two lamination direction vectors are orthogonal in $\mathbb{R}^2$. -/
theorem inner_laminationDir1_laminationDir2 (θ : ℝ) :
    ⟪laminationDir1 θ, laminationDir2 θ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [laminationDir1_apply, laminationDir2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- The pair of lamination direction vectors forms an orthonormal basis family in $\mathbb{R}^2$. -/
theorem orthonormal_laminationDir (θ : ℝ) : Orthonormal ℝ (laminationDir θ) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, laminationDir_zero,
      real_inner_self_eq_norm_sq, norm_laminationDir1, one_pow]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
      laminationDir_zero, laminationDir_one, inner_laminationDir1_laminationDir2]
  · have hne : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
    simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, hne, ↓reduceIte,
      laminationDir_one, laminationDir_zero, real_inner_comm, inner_laminationDir1_laminationDir2]
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, laminationDir_one, real_inner_self_eq_norm_sq,
      norm_laminationDir2, one_pow]

/-- Rotating the orientation angle by $\pi$ negates both lamination direction vectors. -/
theorem laminationDir_add_pi (θ : ℝ) (j : Fin 2) :
    laminationDir (θ + Real.pi) j = -laminationDir θ j := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Rotating the orientation angle by $\pi / 2$ maps the first lamination direction to the
second. -/
theorem laminationDir1_add_pi_div_two (θ : ℝ) :
    laminationDir1 (θ + Real.pi / 2) = laminationDir2 θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Rotating the orientation angle by $\pi / 2$ maps the second lamination direction to the negative
of the first. -/
theorem laminationDir2_add_pi_div_two (θ : ℝ) :
    laminationDir2 (θ + Real.pi / 2) = -laminationDir1 θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-! ### 2. Anisotropic Distance Function and Phasor Kernel -/

/-- Anisotropic squared distance from element center $x_e$ to sample point $x$ along unit
direction $n$ with perpendicular weighting factor $\gamma$:
$$\Delta(x) = \langle n, x - x_e \rangle^2
  + \gamma (\|x - x_e\|^2 - \langle n, x - x_e \rangle^2).$$ -/
noncomputable def anisotropicDistSq (γ : ℝ) (n x x_e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (⟪n, x - x_e⟫_ℝ) ^ 2 + γ * (‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2)

/-- Definitional unfolding of `anisotropicDistSq`. -/
theorem anisotropicDistSq_def (γ : ℝ) (n x x_e : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDistSq γ n x x_e =
      (⟪n, x - x_e⟫_ℝ) ^ 2 + γ * (‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2) := by
  rfl

/-- Evaluation form of `anisotropicDistSq`. -/
@[simp, grind =]
theorem anisotropicDistSq_apply (γ : ℝ) (n x x_e : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDistSq γ n x x_e =
      (⟪n, x - x_e⟫_ℝ) ^ 2 + γ * (‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2) := by
  rfl

private lemma inner_sq_le_norm_sq_of_norm_eq_one
    {n v : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    (⟪n, v⟫_ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
  have hcs : |⟪n, v⟫_ℝ| ≤ ‖n‖ * ‖v‖ := abs_real_inner_le_norm n v
  rw [hn, one_mul] at hcs
  have hsq : |⟪n, v⟫_ℝ| ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hcs
  simpa [sq_abs] using hsq

/-- For $\gamma \ge 0$ and a unit vector $n$, the anisotropic squared distance is nonnegative. -/
theorem anisotropicDistSq_nonneg {γ : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 ≤ γ) (hn : ‖n‖ = 1) (x x_e : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ anisotropicDistSq γ n x x_e := by
  rw [anisotropicDistSq_def]
  have hperp : 0 ≤ ‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2 :=
    sub_nonneg.mpr (inner_sq_le_norm_sq_of_norm_eq_one hn)
  have h1 : 0 ≤ (⟪n, x - x_e⟫_ℝ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ γ * (‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2) := mul_nonneg hγ hperp
  linarith

/-- For isotropic weighting $\gamma = 1$, the anisotropic squared distance reduces to the squared
Euclidean distance $\|x - x_e\|^2$. -/
theorem anisotropicDistSq_one (n x x_e : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDistSq 1 n x x_e = ‖x - x_e‖ ^ 2 := by
  rw [anisotropicDistSq_def]
  ring

/-- For $\gamma > 0$ and a unit vector $n$, the anisotropic squared distance vanishes if and only if
$x = x_e$. -/
theorem anisotropicDistSq_eq_zero_iff {γ : ℝ} {n : EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 < γ) (hn : ‖n‖ = 1) (x x_e : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDistSq γ n x x_e = 0 ↔ x = x_e := by
  constructor
  · intro h
    rw [anisotropicDistSq_def] at h
    have hperp : 0 ≤ ‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2 :=
      sub_nonneg.mpr (inner_sq_le_norm_sq_of_norm_eq_one hn)
    have hpar : 0 ≤ (⟪n, x - x_e⟫_ℝ) ^ 2 := sq_nonneg _
    have hterm : 0 ≤ γ * (‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2) := mul_nonneg hγ.le hperp
    have hpar0 : (⟪n, x - x_e⟫_ℝ) ^ 2 = 0 := by linarith
    have hterm0 : γ * (‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2) = 0 := by linarith
    have hperp0 : ‖x - x_e‖ ^ 2 - (⟪n, x - x_e⟫_ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hγ.ne'
    have hnormsq0 : ‖x - x_e‖ ^ 2 = 0 := by linarith
    have hnorm0 : ‖x - x_e‖ = 0 := sq_eq_zero_iff.mp hnormsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    simp

/-- Complex-valued phasor kernel emitted from element center $x_e$ along direction $n$ with
spatial bandwidth $\tilde{\beta}$, oscillation frequency $\omega$, phase offset $\varphi_e$, and
anisotropic attenuation profile $\Delta$:
$$G_e(x) = \exp(-\tilde{\beta} \Delta(x))
  \exp(2\pi i \omega \langle n, x - x_e \rangle + i \varphi_e).$$ -/
noncomputable def phasorKernel (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.exp (-(β_tilde * Δ x)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪n, x - x_e⟫_ℝ + φ_e : ℝ) : ℂ))

/-- Definitional unfolding of `phasorKernel`. -/
theorem phasorKernel_def (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasorKernel β_tilde ω φ_e n x_e Δ x =
      ((Real.exp (-(β_tilde * Δ x)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪n, x - x_e⟫_ℝ + φ_e : ℝ) : ℂ)) := by
  rfl

/-- Evaluation form of `phasorKernel`. -/
@[simp, grind =]
theorem phasorKernel_apply (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasorKernel β_tilde ω φ_e n x_e Δ x =
      ((Real.exp (-(β_tilde * Δ x)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪n, x - x_e⟫_ℝ + φ_e : ℝ) : ℂ)) := by
  rfl

/-- The modulus of the phasor kernel equals the Gaussian attenuation envelope
$\exp(-\tilde{\beta} \Delta(x))$. -/
theorem norm_phasorKernel (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖phasorKernel β_tilde ω φ_e n x_e Δ x‖ = Real.exp (-(β_tilde * Δ x)) := by
  rw [phasorKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The phasor kernel is everywhere nonzero. -/
theorem phasorKernel_ne_zero (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasorKernel β_tilde ω φ_e n x_e Δ x ≠ 0 := by
  intro h
  have hn := norm_phasorKernel β_tilde ω φ_e n x_e Δ x
  rw [h, norm_zero] at hn
  exact (Real.exp_pos _).ne hn

/-- When $\tilde{\beta} \ge 0$ and $\Delta(x) \ge 0$, the modulus of the phasor kernel is at most
$1$. -/
theorem norm_phasorKernel_le_one {β_tilde : ℝ} (hβ : 0 ≤ β_tilde) (ω φ_e : ℝ)
    (n x_e : EuclideanSpace ℝ (Fin 2)) {Δ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hΔ : 0 ≤ Δ x) :
    ‖phasorKernel β_tilde ω φ_e n x_e Δ x‖ ≤ 1 := by
  rw [norm_phasorKernel]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hΔ))

/-- At the element center $x = x_e$ with $\Delta(x_e) = 0$, the phasor kernel reduces to the pure
phase factor $e^{i \varphi_e}$. -/
theorem phasorKernel_at_center (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    {Δ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΔ : Δ x_e = 0) :
    phasorKernel β_tilde ω φ_e n x_e Δ x_e = Complex.exp (Complex.I * (φ_e : ℂ)) := by
  rw [phasorKernel_def, hΔ]
  simp

/-- Shifting the phase offset by $\delta$ multiplies the phasor kernel by $e^{i \delta}$. -/
theorem phasorKernel_phase_shift (β_tilde ω φ_e δ : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasorKernel β_tilde ω (φ_e + δ) n x_e Δ x =
      phasorKernel β_tilde ω φ_e n x_e Δ x * Complex.exp (Complex.I * (δ : ℂ)) := by
  rw [phasorKernel_def, phasorKernel_def, mul_assoc _ (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Translating the spatial evaluation point by $v$ while keeping the attenuation value $\Delta$
unchanged multiplies the phasor kernel by the plane-wave phase factor
$\exp(2\pi i \omega \langle n, v \rangle)$. -/
theorem phasorKernel_translation_phase (β_tilde ω φ_e : ℝ) (n x_e v : EuclideanSpace ℝ (Fin 2))
    {Δ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hΔ : Δ (x + v) = Δ x) :
    phasorKernel β_tilde ω φ_e n x_e Δ (x + v) =
      phasorKernel β_tilde ω φ_e n x_e Δ x *
        Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪n, v⟫_ℝ : ℝ) : ℂ)) := by
  rw [phasorKernel_def, phasorKernel_def, hΔ, mul_assoc _ (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add]
  have hsub : x + v - x_e = (x - x_e) + v := by abel
  rw [hsub, inner_add_right]
  congr 2
  push_cast
  ring

/-- Complex conjugation of the phasor kernel negates both the lamination direction $n$ and the
phase offset $\varphi_e$. -/
theorem phasorKernel_conj_neg_dir (β_tilde ω φ_e : ℝ) (n x_e : EuclideanSpace ℝ (Fin 2))
    (Δ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    starRingEnd ℂ (phasorKernel β_tilde ω φ_e n x_e Δ x) =
      phasorKernel β_tilde ω (-φ_e) (-n) x_e Δ x := by
  rw [phasorKernel_def, phasorKernel_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]
  congr 2
  push_cast
  ring

/-! ### 3. Coherent Global Wave-Field Superposition -/

/-- Global complex-valued phasor wave-field obtained by coherently superposing filtered phasor
emissions over a finite index set $s$:
$$G(x) = \sum_{e \in s} A_e(x) G_e(x).$$ -/
noncomputable def globalPhasorField {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ e ∈ s, (A e x : ℂ) * G e x

/-- Definitional unfolding of `globalPhasorField`. -/
theorem globalPhasorField_def {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    globalPhasorField s A G x = ∑ e ∈ s, (A e x : ℂ) * G e x := by
  rfl

/-- Evaluation form of `globalPhasorField`. -/
@[simp, grind =]
theorem globalPhasorField_apply {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    globalPhasorField s A G x = ∑ e ∈ s, (A e x : ℂ) * G e x := by
  rfl

/-- Triangle-inequality bound for the global phasor wave-field modulus. -/
theorem norm_globalPhasorField_le {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖globalPhasorField s A G x‖ ≤ ∑ e ∈ s, |A e x| * ‖G e x‖ := by
  rw [globalPhasorField_def]
  calc
    ‖∑ e ∈ s, (A e x : ℂ) * G e x‖ ≤ ∑ e ∈ s, ‖(A e x : ℂ) * G e x‖ :=
      norm_sum_le s _
    _ = ∑ e ∈ s, |A e x| * ‖G e x‖ := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Under a nonnegative sub-partition-of-unity sampling filter ($\sum_{e \in s} A_e(x) \le 1$) and
unit-bounded phasor kernels ($\|G_e(x)\| \le 1$), the global wave-field modulus is at most $1$. -/
theorem norm_globalPhasorField_le_one {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2))
    (hA_nonneg : ∀ e ∈ s, 0 ≤ A e x)
    (hA_sum : ∑ e ∈ s, A e x ≤ 1)
    (hG_le : ∀ e ∈ s, ‖G e x‖ ≤ 1) :
    ‖globalPhasorField s A G x‖ ≤ 1 := by
  calc
    ‖globalPhasorField s A G x‖ ≤ ∑ e ∈ s, |A e x| * ‖G e x‖ :=
      norm_globalPhasorField_le s A G x
    _ ≤ ∑ e ∈ s, A e x := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [abs_of_nonneg (hA_nonneg e he)]
      exact mul_le_of_le_one_right (hA_nonneg e he) (hG_le e he)
    _ ≤ 1 := hA_sum

/-- The real part of the global phasor wave-field equals the filter-weighted superposition of the
real parts of the component kernels. -/
theorem re_globalPhasorField {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (globalPhasorField s A G x).re = ∑ e ∈ s, A e x * (G e x).re := by
  rw [globalPhasorField_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp

/-- Multiplying every component kernel by a common unit phase factor $e^{i \delta}$ multiplies the
global phasor wave-field by $e^{i \delta}$. -/
theorem globalPhasorField_mul_unitPhase {ι : Type*} (s : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (G : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    globalPhasorField s A (fun e y ↦ G e y * Complex.exp (Complex.I * (δ : ℂ))) x =
      globalPhasorField s A G x * Complex.exp (Complex.I * (δ : ℂ)) := by
  rw [globalPhasorField_def, globalPhasorField_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-! ### 4. Sawtooth Wave Demodulation and Directional Phase Fields -/

/-- Periodic sawtooth demodulation function with period $2\pi$ taking values in $[0, 1)$,
defined by $\mathrm{sawtoothPeriodic}(\alpha) = \mathrm{fract}((\alpha + \pi) / (2\pi))$. -/
noncomputable def sawtoothPeriodic (α : ℝ) : ℝ :=
  Int.fract ((α + Real.pi) / (2 * Real.pi))

/-- Definitional unfolding of `sawtoothPeriodic`. -/
theorem sawtoothPeriodic_def (α : ℝ) :
    sawtoothPeriodic α = Int.fract ((α + Real.pi) / (2 * Real.pi)) := by
  rfl

/-- Evaluation form of `sawtoothPeriodic`. -/
@[simp, grind =]
theorem sawtoothPeriodic_apply (α : ℝ) :
    sawtoothPeriodic α = Int.fract ((α + Real.pi) / (2 * Real.pi)) := by
  rfl

/-- Demodulated directional phase field value in $[0, 1)$ extracted from a complex wave-field value
$z$ by applying `sawtoothPeriodic` to its principal argument `Complex.arg z`. -/
noncomputable def demodulatedPhase (z : ℂ) : ℝ :=
  sawtoothPeriodic z.arg

/-- Definitional unfolding of `demodulatedPhase`. -/
theorem demodulatedPhase_def (z : ℂ) :
    demodulatedPhase z = sawtoothPeriodic z.arg := by
  rfl

/-- Evaluation form of `demodulatedPhase`. -/
@[simp, grind =]
theorem demodulatedPhase_apply (z : ℂ) :
    demodulatedPhase z = sawtoothPeriodic z.arg := by
  rfl

/-- The demodulated phase takes values in the half-open unit interval $[0, 1)$. -/
theorem demodulatedPhase_mem_Ico (z : ℂ) : demodulatedPhase z ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Whenever the principal argument satisfies $\mathrm{arg}(z) < \pi$, the demodulated phase is
given directly by $(\mathrm{arg}(z) + \pi) / (2\pi)$ without wrap-around. -/
theorem demodulatedPhase_eq_of_arg_lt_pi {z : ℂ} (harg : z.arg < Real.pi) :
    demodulatedPhase z = (z.arg + Real.pi) / (2 * Real.pi) := by
  rw [demodulatedPhase_def, sawtoothPeriodic_def, Int.fract_eq_self]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hlow : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  refine ⟨div_nonneg (by linarith) h2pi.le, (div_lt_one h2pi).mpr (by linarith)⟩

/-- Symmetric triangle-wave demodulated phase $|\mathrm{arg}(z)| / \pi \in [0, 1]$, invariant under
complex conjugation. -/
noncomputable def symmetricDemodPhase (z : ℂ) : ℝ :=
  |z.arg| / Real.pi

/-- Definitional unfolding of `symmetricDemodPhase`. -/
theorem symmetricDemodPhase_def (z : ℂ) :
    symmetricDemodPhase z = |z.arg| / Real.pi := by
  rfl

/-- Evaluation form of `symmetricDemodPhase`. -/
@[simp, grind =]
theorem symmetricDemodPhase_apply (z : ℂ) :
    symmetricDemodPhase z = |z.arg| / Real.pi := by
  rfl

/-- The symmetric demodulated phase takes values in the closed unit interval $[0, 1]$. -/
theorem symmetricDemodPhase_mem_Icc (z : ℂ) : symmetricDemodPhase z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [symmetricDemodPhase_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨div_nonneg (abs_nonneg _) hpi.le, (div_le_one hpi).mpr (Complex.abs_arg_le_pi z)⟩

/-- The symmetric demodulated phase is invariant under complex conjugation. -/
theorem symmetricDemodPhase_conj (z : ℂ) :
    symmetricDemodPhase (starRingEnd ℂ z) = symmetricDemodPhase z := by
  rw [symmetricDemodPhase_def, symmetricDemodPhase_def, Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

/-- Negating a nonzero complex number complements its symmetric demodulated phase to $1$:
$\mathrm{symmetricDemodPhase}(-z) = 1 - \mathrm{symmetricDemodPhase}(z)$. -/
theorem symmetricDemodPhase_neg {z : ℂ} (hz : z ≠ 0) :
    symmetricDemodPhase (-z) = 1 - symmetricDemodPhase z := by
  rw [symmetricDemodPhase_def, symmetricDemodPhase_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  rcases lt_trichotomy z.im 0 with him | him | him
  · have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr him
    have hlow : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have hneg : (-z).arg = z.arg + Real.pi := Complex.arg_neg_eq_arg_add_pi_of_im_neg him
    rw [hneg, abs_of_nonneg (by linarith), abs_of_neg harg_neg]
    field_simp [hpi_ne]
    ring
  · have hre_ne : z.re ≠ 0 := by
      intro hre
      apply hz
      exact Complex.ext hre him
    rcases lt_or_gt_of_ne hre_ne with hre | hre
    · have harg : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩
      have hneg : (-z).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [him]⟩
      rw [harg, hneg, abs_zero, abs_of_pos hpi, zero_div, div_self hpi_ne, sub_self]
    · have harg : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩
      have hneg : (-z).arg = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨by simp [hre], by simp [him]⟩
      rw [harg, hneg, abs_zero, abs_of_pos hpi, zero_div, div_self hpi_ne, sub_zero]
  · have harg_pos : 0 < z.arg := by
      have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
      refine lt_of_le_of_ne hnn ?_
      intro h0
      have him0 : z.im = 0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
      linarith
    have hhigh : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hneg : (-z).arg = z.arg - Real.pi := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
    rw [hneg, abs_of_nonpos (by linarith), abs_of_pos harg_pos]
    field_simp [hpi_ne]
    ring

/-! ### 5. Thresholding, Boolean Union De-Homogenization, and 1D Period Volume Fraction -/

/-- Single directional laminate layer obtained by thresholding a phase field against a thickness
field: $\{x \in \mathbb{R}^2 \mid \mathrm{phase}(x) < \mathrm{thickness}(x)\}$. -/
def laminationLayer (phase thickness : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | phase x < thickness x}

/-- Definitional unfolding of `laminationLayer`. -/
theorem laminationLayer_def (phase thickness : EuclideanSpace ℝ (Fin 2) → ℝ) :
    laminationLayer phase thickness = {x | phase x < thickness x} := by
  rfl

/-- Membership characterization of `laminationLayer`. -/
@[simp, grind =]
theorem laminationLayer_apply (phase thickness : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ laminationLayer phase thickness ↔ phase x < thickness x := by
  rfl

/-- Solid region of the de-homogenized binary microstructure formed by the Boolean union of two
thresholded directional laminate layers. -/
def binaryMicrostructureSet (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  laminationLayer φ₁ t₁ ∪ laminationLayer φ₂ t₂

/-- Definitional unfolding of `binaryMicrostructureSet`. -/
theorem binaryMicrostructureSet_def (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    binaryMicrostructureSet φ₁ φ₂ t₁ t₂ = laminationLayer φ₁ t₁ ∪ laminationLayer φ₂ t₂ := by
  rfl

/-- Membership characterization of `binaryMicrostructureSet`. -/
@[simp, grind =]
theorem binaryMicrostructureSet_apply (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ binaryMicrostructureSet φ₁ φ₂ t₁ t₂ ↔ φ₁ x < t₁ x ∨ φ₂ x < t₂ x := by
  rfl

/-- Boolean indicator representation of the de-homogenized binary microstructure at spatial point
$x \in \mathbb{R}^2$. -/
noncomputable def binaryMicrostructureBool (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Bool := by
  classical
  exact decide (φ₁ x < t₁ x) || decide (φ₂ x < t₂ x)

/-- Definitional unfolding of `binaryMicrostructureBool`. -/
theorem binaryMicrostructureBool_def (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    binaryMicrostructureBool φ₁ φ₂ t₁ t₂ x =
      (@decide (φ₁ x < t₁ x) (Classical.propDecidable _) ||
        @decide (φ₂ x < t₂ x) (Classical.propDecidable _)) := by
  rfl

/-- Evaluation characterization of `binaryMicrostructureBool`. -/
@[simp, grind =]
theorem binaryMicrostructureBool_apply (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (binaryMicrostructureBool φ₁ φ₂ t₁ t₂ x = true) ↔ φ₁ x < t₁ x ∨ φ₂ x < t₂ x := by
  classical
  simp [binaryMicrostructureBool]

/-- The Boolean indicator evaluates to `true` if and only if $x$ belongs to
`binaryMicrostructureSet`. -/
theorem binaryMicrostructureBool_eq_true_iff (φ₁ φ₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    binaryMicrostructureBool φ₁ φ₂ t₁ t₂ x = true ↔
      x ∈ binaryMicrostructureSet φ₁ φ₂ t₁ t₂ := by
  rw [binaryMicrostructureBool_apply, binaryMicrostructureSet_apply]

/-- Increasing either directional thickness field monotonically enlarges the solid microstructure
region. -/
theorem binaryMicrostructureSet_mono {φ₁ φ₂ t₁ t₁' t₂ t₂' : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ht₁ : ∀ x, t₁ x ≤ t₁' x) (ht₂ : ∀ x, t₂ x ≤ t₂' x) :
    binaryMicrostructureSet φ₁ φ₂ t₁ t₂ ⊆ binaryMicrostructureSet φ₁ φ₂ t₁' t₂' := by
  intro x hx
  rcases hx with h1 | h2
  · exact Or.inl (lt_of_lt_of_le h1 (ht₁ x))
  · exact Or.inr (lt_of_lt_of_le h2 (ht₂ x))

/-- A nonnegative phase field thresholded at thickness $0$ yields the empty (void) layer. -/
theorem laminationLayer_zero {phase : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hphase : ∀ x, 0 ≤ phase x) :
    laminationLayer phase (fun _ ↦ 0) = ∅ := by
  ext x
  simp only [laminationLayer_apply, Set.mem_empty_iff_false, iff_false, not_lt]
  exact hphase x

/-- A phase field taking values strictly below $1$ thresholded at thickness $1$ yields the entire
solid plane $\mathbb{R}^2$. -/
theorem laminationLayer_one {phase : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hphase : ∀ x, phase x < 1) :
    laminationLayer phase (fun _ ↦ 1) = Set.univ := by
  ext x
  simp only [laminationLayer_apply, Set.mem_univ, iff_true]
  exact hphase x

private lemma demodulatedPhase_exp_I_mul (α : ℝ) :
    demodulatedPhase (Complex.exp (Complex.I * (α : ℂ))) = sawtoothPeriodic α := by
  rw [demodulatedPhase_def, sawtoothPeriodic_def, sawtoothPeriodic_def, mul_comm Complex.I _,
    Complex.arg_exp_mul_I, Int.fract_eq_fract]
  have hmod := toIocMod_sub_self Real.two_pi_pos (-Real.pi) α
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) α, ?_⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [zsmul_eq_mul, Int.cast_neg] at hmod
  calc
    (toIocMod Real.two_pi_pos (-Real.pi) α + Real.pi) / (2 * Real.pi) -
        (α + Real.pi) / (2 * Real.pi)
      = (toIocMod Real.two_pi_pos (-Real.pi) α - α) / (2 * Real.pi) := by ring
    _ = (-(toIocDiv Real.two_pi_pos (-Real.pi) α : ℝ) * (2 * Real.pi)) / (2 * Real.pi) := by
      rw [hmod]
    _ = -(toIocDiv Real.two_pi_pos (-Real.pi) α : ℝ) := by
      field_simp [h2pi]
    _ = ((-toIocDiv Real.two_pi_pos (-Real.pi) α : ℤ) : ℝ) := by
      push_cast
      ring

private lemma demodulatedPhase_exp_one_period_eq
    {ω : ℝ} (hω : 0 < ω) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (1 / ω)) :
    demodulatedPhase (Complex.exp (Complex.I * ((2 * Real.pi * ω * s : ℝ) : ℂ))) =
      if s < 1 / (2 * ω) then ω * s + 1 / 2 else ω * s - 1 / 2 := by
  rw [demodulatedPhase_exp_I_mul, sawtoothPeriodic_def]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have harg : (2 * Real.pi * ω * s + Real.pi) / (2 * Real.pi) = ω * s + 1 / 2 := by
    field_simp [h2pi]
  rw [harg]
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s < 1 / ω := hs.2
  have hωs0 : 0 ≤ ω * s := mul_nonneg hω.le hs0
  have hωs1 : ω * s < 1 := (lt_div_iff₀' hω).mp hs1
  split_ifs with hhalf
  · have hωshalf : ω * s < 1 / 2 := by
      have := (lt_div_iff₀' (by positivity : 0 < 2 * ω)).mp hhalf
      linarith
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · push Not at hhalf
    have hωshalf : 1 / 2 ≤ ω * s := by
      have := (div_le_iff₀' (by positivity : 0 < 2 * ω)).mp hhalf
      linarith
    have hshift : ω * s + 1 / 2 = (ω * s - 1 / 2) + 1 := by ring
    rw [hshift, Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

/-- Exact one-dimensional period volume fraction theorem: for any positive oscillation frequency
$\omega > 0$ and thickness threshold $t \in [0, 1]$, the subset of one spatial period
$[0, 1/\omega)$ where the sawtooth-demodulated phase of $e^{2\pi i \omega s}$ lies below $t$ has
Lebesgue measure $t / \omega$. -/
theorem volume_demodulatedPhase_lt_one_period {ω t : ℝ} (hω : 0 < ω)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume
        {s ∈ Set.Ico (0 : ℝ) (1 / ω) |
          demodulatedPhase (Complex.exp (Complex.I * ((2 * Real.pi * ω * s : ℝ) : ℂ))) < t} =
      ENNReal.ofReal (t / ω) := by
  have hht0 : 0 ≤ t := ht.1
  have hht1 : t ≤ 1 := ht.2
  by_cases hhalf : t ≤ 1 / 2
  · have hset :
        {s ∈ Set.Ico (0 : ℝ) (1 / ω) |
          demodulatedPhase (Complex.exp (Complex.I * ((2 * Real.pi * ω * s : ℝ) : ℂ))) < t} =
          Set.Ico (1 / (2 * ω)) ((t + 1 / 2) / ω) := by
      ext s
      constructor
      · rintro ⟨hs, hlt⟩
        rw [demodulatedPhase_exp_one_period_eq hω hs] at hlt
        split_ifs at hlt with hs_half
        · exfalso
          have : 0 ≤ ω * s := mul_nonneg hω.le hs.1
          linarith
        · push Not at hs_half
          refine ⟨hs_half, (lt_div_iff₀' hω).mpr (by linarith)⟩
      · intro hs
        have hs_mem : s ∈ Set.Ico (0 : ℝ) (1 / ω) := by
          refine ⟨le_trans (by positivity) hs.1, ?_⟩
          have h1 : (t + 1 / 2) / ω ≤ 1 / ω :=
            div_le_div_of_nonneg_right (by linarith) hω.le
          exact lt_of_lt_of_le hs.2 h1
        refine ⟨hs_mem, ?_⟩
        rw [demodulatedPhase_exp_one_period_eq hω hs_mem,
          ite_eq_right (fun h ↦ False.elim ((not_lt.mpr hs.1) h))]
        have hlt' : ω * s < t + 1 / 2 := (lt_div_iff₀' hω).mp hs.2
        linarith
    rw [hset, Real.volume_Ico]
    congr 1
    field_simp [hω.ne']
    ring
  · push Not at hhalf
    have hset :
        {s ∈ Set.Ico (0 : ℝ) (1 / ω) |
          demodulatedPhase (Complex.exp (Complex.I * ((2 * Real.pi * ω * s : ℝ) : ℂ))) < t} =
          Set.Ico (0 : ℝ) ((t - 1 / 2) / ω) ∪ Set.Ico (1 / (2 * ω)) (1 / ω) := by
      ext s
      constructor
      · rintro ⟨hs, hlt⟩
        rw [demodulatedPhase_exp_one_period_eq hω hs] at hlt
        split_ifs at hlt with hs_half
        · left
          exact ⟨hs.1, (lt_div_iff₀' hω).mpr (by linarith)⟩
        · right
          push Not at hs_half
          exact ⟨hs_half, hs.2⟩
      · rintro (hs | hs)
        · have hs_half : s < 1 / (2 * ω) := by
            have h1 : (t - 1 / 2) / ω ≤ 1 / (2 * ω) := by
              rw [div_le_div_iff₀ hω (by positivity : 0 < 2 * ω)]
              nlinarith
            exact lt_of_lt_of_le hs.2 h1
          have hs_mem : s ∈ Set.Ico (0 : ℝ) (1 / ω) := by
            refine ⟨hs.1, lt_of_lt_of_le hs_half ?_⟩
            rw [div_le_div_iff₀ (by positivity : 0 < 2 * ω) hω]
            linarith
          refine ⟨hs_mem, ?_⟩
          rw [demodulatedPhase_exp_one_period_eq hω hs_mem]
          simp only [hs_half, ↓reduceIte]
          have hlt' : ω * s < t - 1 / 2 := (lt_div_iff₀' hω).mp hs.2
          linarith
        · have hs_mem : s ∈ Set.Ico (0 : ℝ) (1 / ω) :=
            ⟨le_trans (by positivity) hs.1, hs.2⟩
          refine ⟨hs_mem, ?_⟩
          rw [demodulatedPhase_exp_one_period_eq hω hs_mem]
          simp only [not_lt.mpr hs.1, ↓reduceIte]
          have hlt' : ω * s < 1 := (lt_div_iff₀' hω).mp hs.2
          linarith
    have hdisj :
        Disjoint (Set.Ico (0 : ℝ) ((t - 1 / 2) / ω)) (Set.Ico (1 / (2 * ω)) (1 / ω)) := by
      refine Set.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      have h1 : (t - 1 / 2) / ω ≤ 1 / (2 * ω) := by
        rw [div_le_div_iff₀ hω (by positivity : 0 < 2 * ω)]
        nlinarith
      linarith [hs1.2, hs2.1]
    have hnn1 : 0 ≤ (t - 1 / 2) / ω - 0 := by
      rw [sub_zero]
      exact div_nonneg (by linarith) hω.le
    have hnn2 : 0 ≤ 1 / ω - 1 / (2 * ω) := by
      have : 1 / (2 * ω) ≤ 1 / ω := by
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * ω) hω]
        linarith
      linarith
    rw [hset, MeasureTheory.measure_union hdisj measurableSet_Ico, Real.volume_Ico,
      Real.volume_Ico, ← ENNReal.ofReal_add hnn1 hnn2]
    congr 1
    field_simp [hω.ne']
    ring

/-! ### 6. Non-Vacuity Witness: Two-Element Coarse Mesh -/

/-- Non-vacuity witness instantiating the complete phasor de-homogenization pipeline on a concrete
two-element coarse mesh with orientation $\theta = \pi / 6$, oscillation frequency $\omega = 2$,
spatial bandwidth $\tilde{\beta} = 1$, isotropic weighting $\gamma = 1$, equal partition-of-unity
sampling weights $A_0 = A_1 = 1 / 2$ on two distinct coarse centers $x_0 = 0$ and
$x_1 = \frac{1}{2}\mathbf{n}_1(\theta) + \frac{1}{2}\mathbf{n}_2(\theta)$, and layer thicknesses
$\mu_1 = 1/3$ and $\mu_2 = 1/2$. Verifies orthonormality of the lamination frame, distinctness of
the two coarse element centers, uniform global wave-field modulus bound, membership of demodulated
phases in $[0, 1)$, non-degeneracy of the binary microstructure (containing both void and solid
points), and exact one-period volume fractions for both directional layers. -/
theorem twoElementWitness_valid :
    let θ : ℝ := Real.pi / 6
    let ω : ℝ := 2
    let β_tilde : ℝ := 1
    let μ₁ : ℝ := 1 / 3
    let μ₂ : ℝ := 1 / 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • laminationDir θ 0 + (1 / 2 : ℝ) • laminationDir θ 1
    let centers : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1 / 2
    let G : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ := fun j e x ↦
      phasorKernel β_tilde ω 0 (laminationDir θ j) (centers e)
        (fun y ↦ anisotropicDistSq 1 (laminationDir θ j) y (centers e)) x
    let globalField : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ := fun j x ↦
      globalPhasorField Finset.univ A (G j) x
    let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ demodulatedPhase (globalField 0 x)
    let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ demodulatedPhase (globalField 1 x)
    Orthonormal ℝ (laminationDir θ) ∧
    x₀ ≠ x₁ ∧
    (∀ j x, ‖globalField j x‖ ≤ 1) ∧
    (∀ j x, demodulatedPhase (globalField j x) ∈ Set.Ico (0 : ℝ) 1) ∧
    (x₀ ∉ binaryMicrostructureSet φ₁ φ₂ (fun _ ↦ μ₁) (fun _ ↦ μ₂)) ∧
    (((1 / 4 : ℝ) • laminationDir θ 0) ∈
      binaryMicrostructureSet φ₁ φ₂ (fun _ ↦ μ₁) (fun _ ↦ μ₂)) ∧
    MeasureTheory.volume
        {s ∈ Set.Ico (0 : ℝ) (1 / ω) |
          demodulatedPhase (Complex.exp (Complex.I * ((2 * Real.pi * ω * s : ℝ) : ℂ))) < μ₁} =
      ENNReal.ofReal (1 / 6) ∧
    MeasureTheory.volume
        {s ∈ Set.Ico (0 : ℝ) (1 / ω) |
          demodulatedPhase (Complex.exp (Complex.I * ((2 * Real.pi * ω * s : ℝ) : ℂ))) < μ₂} =
      ENNReal.ofReal (1 / 4) := by
  intro θ ω β_tilde μ₁ μ₂ x₀ x₁ centers A G globalField φ₁ φ₂
  have horth : Orthonormal ℝ (laminationDir θ) := orthonormal_laminationDir θ
  have hinner01 : ⟪laminationDir θ 0, laminationDir θ 1⟫_ℝ = 0 :=
    inner_laminationDir1_laminationDir2 θ
  have hinner10 : ⟪laminationDir θ 1, laminationDir θ 0⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hinner01
  have hinner_x1 : ∀ j, ⟪laminationDir θ j, x₁⟫_ℝ = 1 / 2 := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, x₁, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_laminationDir, one_pow, mul_one, hinner01, mul_zero,
        add_zero]
    · simp only [Fin.mk_one, Fin.isValue, x₁, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_laminationDir, one_pow, mul_one, hinner10, mul_zero,
        zero_add]
  have hx0_ne_x1 : x₀ ≠ x₁ := by
    intro h
    have h0 : ⟪laminationDir θ 0, x₁⟫_ℝ = 0 := by
      rw [← h]
      simp [x₀]
    linarith [hinner_x1 0]
  have hphase_eq : ∀ j x,
      Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪laminationDir θ j, x - x₁⟫_ℝ + 0 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪laminationDir θ j, x⟫_ℝ : ℝ) : ℂ)) := by
    intro j x
    rw [inner_sub_right, hinner_x1 j]
    have hexp_diff :
        Complex.I * ((2 * Real.pi * ω * (⟪laminationDir θ j, x⟫_ℝ - 1 / 2) + 0 : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * ω * ⟪laminationDir θ j, x⟫_ℝ : ℝ) : ℂ) -
            (2 * Real.pi * Complex.I) := by
      dsimp only [ω]
      push_cast
      ring
    rw [hexp_diff, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hG_factor : ∀ j x,
      globalField j x =
        (((1 / 2) * Real.exp (-(β_tilde * anisotropicDistSq 1 (laminationDir θ j) x x₀)) +
          (1 / 2) * Real.exp (-(β_tilde * anisotropicDistSq 1 (laminationDir θ j) x x₁)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * ω * ⟪laminationDir θ j, x⟫_ℝ : ℝ) : ℂ)) := by
    intro j x
    rw [show globalField j x = ∑ e ∈ Finset.univ, (A e x : ℂ) * G j e x from
      globalPhasorField_def _ _ _ _, Fin.sum_univ_two]
    simp only [A, G, centers, Matrix.cons_val_zero, Matrix.cons_val_one, phasorKernel_apply,
      hphase_eq j x]
    have hx0_sub : x - x₀ = x := sub_zero x
    rw [hx0_sub, add_zero]
    push_cast
    ring
  have hpos_env : ∀ j x,
      0 < (1 / 2) * Real.exp (-(β_tilde * anisotropicDistSq 1 (laminationDir θ j) x x₀)) +
        (1 / 2) * Real.exp (-(β_tilde * anisotropicDistSq 1 (laminationDir θ j) x x₁)) := by
    intro j x
    positivity
  refine ⟨horth, hx0_ne_x1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x
    refine norm_globalPhasorField_le_one Finset.univ A (G j) x
      (fun _ _ ↦ by norm_num [A])
      (by simp [A])
      (fun e _ ↦ ?_)
    exact norm_phasorKernel_le_one (by norm_num [β_tilde]) ω 0 _ _
      (anisotropicDistSq_nonneg zero_le_one (norm_laminationDir θ j) x (centers e))
  · intro j x
    exact demodulatedPhase_mem_Ico (globalField j x)
  · have harg0 : ∀ j, (globalField j x₀).arg = 0 := by
      intro j
      rw [hG_factor j x₀, Complex.arg_real_mul _ (hpos_env j x₀)]
      simp [x₀]
    have hphase0 : ∀ j, demodulatedPhase (globalField j x₀) = 1 / 2 := by
      intro j
      rw [demodulatedPhase_eq_of_arg_lt_pi (by rw [harg0 j]; exact Real.pi_pos), harg0 j, zero_add]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rw [binaryMicrostructureSet_apply]
    push Not
    refine ⟨?_, ?_⟩
    · simp only [φ₁, hphase0 0, μ₁]
      norm_num
    · simp only [φ₂, hphase0 1, μ₂]
      norm_num
  · rw [binaryMicrostructureSet_apply]
    left
    let x_solid : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • laminationDir θ 0
    have hinner : ⟪laminationDir θ 0, x_solid⟫_ℝ = 1 / 4 := by
      simp only [x_solid, inner_smul_right, real_inner_self_eq_norm_sq, norm_laminationDir,
        one_pow, mul_one]
    have harg : (globalField 0 x_solid).arg = Real.pi := by
      rw [hG_factor 0 x_solid, Complex.arg_real_mul _ (hpos_env 0 x_solid), hinner]
      have hangle : ((2 * Real.pi * ω * (1 / 4) : ℝ) : ℂ) = (Real.pi : ℂ) := by
        dsimp only [ω]
        push_cast
        ring
      rw [hangle, mul_comm Complex.I _, Complex.exp_pi_mul_I, Complex.arg_neg_one]
    have hphase_zero : φ₁ x_solid = 0 := by
      simp only [φ₁, demodulatedPhase_def, sawtoothPeriodic_def, harg]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have h1 : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by
        field_simp [h2pi]
        ring
      rw [h1, Int.fract_one]
    change φ₁ x_solid < μ₁
    rw [hphase_zero]
    norm_num [μ₁]
  · have hv := volume_demodulatedPhase_lt_one_period (ω := ω) (t := μ₁)
      (by norm_num [ω]) ⟨by norm_num [μ₁], by norm_num [μ₁]⟩
    have hratio : μ₁ / ω = 1 / 6 := by norm_num [ω, μ₁]
    rwa [hratio] at hv
  · have hv := volume_demodulatedPhase_lt_one_period (ω := ω) (t := μ₂)
      (by norm_num [ω]) ⟨by norm_num [μ₂], by norm_num [μ₂]⟩
    have hratio : μ₂ / ω = 1 / 4 := by norm_num [ω, μ₂]
    rwa [hratio] at hv

end Papers.arxiv_2510_08830.EvolutionaryDehomogenization

end
