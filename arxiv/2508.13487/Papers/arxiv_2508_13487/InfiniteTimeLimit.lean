module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Giovanni Giacomin, Enrico
   Valdinoci, "The Lévy flight foraging hypothesis: comparison between stationary distributions
   and anomalous diffusion", arXiv:2508.13487, https://arxiv.org/abs/2508.13487. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2508_13487.Efficiency

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Infinite-Time Limit and 1D Threshold Behavior (Corollary 3.4)

This module formalizes the one-dimensional infinite-time foraging limit functional
$\mathcal{J}_\infty^\Omega(r, s)$ and all parts of Corollary 3.4 (`pfff`) for bounded intervals
$\Omega \subset \mathbb{R}$, together with the Case 1 erratum repair for `\eqref{lmoetcbt5432}`
and its literal counterexample.

## Main declarations

* `Papers.arxiv_2508_13487.euclideanFin1Equiv`,
  `Papers.arxiv_2508_13487.fourier_Ioo_symm_interval`:
  canonical measure-preserving identification $\mathbb{R}^1 \simeq \mathbb{R}$ and Fourier
  transform of symmetric intervals $(-R, R)$ via `Real.sinc`.
* `Papers.arxiv_2508_13487.infTimeEfficiency`, `Papers.arxiv_2508_13487.infTimeG`:
  the infinite-time limit functional $\mathcal{J}_\infty^\Omega(r, s)$ and the normalized profile
  $g(s) = \int_{\mathbb{R}} |\widehat{\chi}_{(-1,1)}(\xi)|^2 (2\pi|\xi|)^{-2s}\,d\xi$.
* `Papers.arxiv_2508_13487.tendsto_mul_uniformDiffusiveEfficiency_dilate`,
  `Papers.arxiv_2508_13487.not_tendsto_mul_uniformDiffusiveEfficiency_unscaled`:
  repaired limit $\lim_{T \to \infty} T \mathcal{J}^{\Omega_r}(s, T) = |\Omega|^{-2}
  \mathcal{J}_\infty^\Omega(r, s)$ and explicit counterexample refuting the unscaled literal
  formula `\eqref{lmoetcbt5432}` on $\Omega = (-1, 1)$.
* `Papers.arxiv_2508_13487.contDiffOn_infTimeG`, `Papers.arxiv_2508_13487.infTimeGDeriv_pos`,
  `Papers.arxiv_2508_13487.tendsto_infTimeG_nhdsLT`:
  $C^2$ regularity, strict positivity of $g'(0)$ and $g'(s)$ on $[0, 1/2)$, and divergence
  $g(\sigma) \to +\infty$ as $\sigma \nearrow 1/2$.
* `Papers.arxiv_2508_13487.sharpThreshold`,
  `Papers.arxiv_2508_13487.exists_strictMonoOn_infTimeEfficiency`,
  `Papers.arxiv_2508_13487.tendsto_sharpThreshold`,
  `Papers.arxiv_2508_13487.strictAntiOn_infTimeEfficiency_of_lt_threshold`,
  `Papers.arxiv_2508_13487.not_antitoneOn_infTimeEfficiency_of_gt_threshold`:
  large-dilation strict monotonicity, sharp small-dilation threshold $r_{\sigma,\Omega} \to 0$,
  strict decrease below $r_{\sigma,\Omega}$, and failure of decrease above $r_{\sigma,\Omega}$.

## Source correspondence

* `STATIONARY_REVISED.tex` (`arXiv:2508.13487`):
  * Equations `\eqref{knrec53vdo97t}`, `\eqref{lmoetcbt5432}` (repaired), `\eqref{hbcyevco87tb}`,
    `\eqref{ukybgiygiy}`, `\eqref{uytvuytvuytvfruytf}`, `\eqref{uytvuytvuytvfruytf2}`
    (Corollary `pfff`, lines 579–612).
  * Appendix `OJldnfeABBpldfebfBas5Lr` (lines 1304–1456): note that the intermediate identity in
    `\eqref{lmrecSSaew}` prints a typographical $1/\pi^2$ factor in
    $-\frac{1}{4} g'(0) = -\frac{1}{\pi^2}(-1 + \gamma + \ln 2)$ (true value
    $-(-1 + \gamma + \ln 2)$), though only $g'(0) > 0$ is used; we prove $g'(0) > 0$ directly
    by elementary comparison on $(0, 1)$ and $(1, \infty)$. Moreover, `tendsto_sharpThreshold`
    derives $m_\sigma \to -\infty$ directly from $\int_0^\sigma f \to -\infty$ via
    $\frac{1}{2} m_\sigma \le \int_0^\sigma f$, bypassing the unproved intermediate assertion
    $\lim_{\sigma \nearrow 1/2} f(\sigma) = -\infty$ at line 1438.

## Formalization Notes

* Equation `\eqref{lmoetcbt5432}` (line 590, Corollary `pfff`) omits the factor $|\Omega|^{-2}$ on
  the right-hand side (inherited from `\eqref{fdscfre333}` / `\eqref{nhqwp01}`);
  `tendsto_mul_uniformDiffusiveEfficiency_dilate` establishes the exact limit
  $(|\Omega|^{-2}) \mathcal{J}_\infty^\Omega(r, s)$, while
  `not_tendsto_mul_uniformDiffusiveEfficiency_unscaled` refutes the literal unscaled formula on
  $\Omega = (-1, 1)$ with $r = 1$, $s = 1/4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13487

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

/-! ### 1D Euclidean Identification, Bounded Intervals, and Sinc Fourier Transforms -/

section OneDimFourier

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`,
sending `x` to `x 0`. -/
def euclideanFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]; rfl

@[simp]
theorem euclideanFin1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFin1Equiv x = x 0 := by unfold euclideanFin1Equiv; rfl

@[simp]
theorem euclideanFin1Equiv_symm_apply (t : ℝ) (i : Fin 1) :
    euclideanFin1Equiv.symm t i = t := by unfold euclideanFin1Equiv; rfl

theorem euclideanFin1Equiv_measurePreserving :
    MeasurePreserving euclideanFin1Equiv volume volume :=
  euclideanFin1Equiv.measurePreserving

theorem euclideanFin1Equiv_symm_measurePreserving :
    MeasurePreserving euclideanFin1Equiv.symm volume volume :=
  euclideanFin1Equiv.symm.measurePreserving

/-- Fourier transform of the indicator function of a bounded open interval
$(a, b) \subset \mathbb{R}$ for $a \le b$. -/
theorem fourier_Ioo {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) :
    𝓕 ((Ioo a b).indicator (fun _ ↦ (1 : ℂ))) ξ =
      Complex.exp (↑(-Real.pi * (a + b) * ξ) * Complex.I) *
        ↑((b - a) * Real.sinc (Real.pi * (b - a) * ξ)) := by
  have hae : (Ioo a b).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      (Ioc a b).indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x (hx : x ≠ b)
    simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioc, hx, le_iff_lt_or_eq, or_false]
  rw [Real.fourier_congr_ae hae, Real.fourier_real_eq_integral_exp_smul]
  have h1 : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      (Ioc a b).indicator (fun _ ↦ (1 : ℂ)) v) =
      (Ioc a b).indicator
        (fun v ↦ Complex.exp ((-(2 * Real.pi * ξ : ℂ) * Complex.I) * v)) := by
    ext v; by_cases hv : v ∈ Ioc a b <;> simp [hv]; congr 1; ring
  rw [h1, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
  by_cases hξ : ξ = 0
  · subst hξ; simp [intervalIntegral.integral_const, Real.sinc_zero]
  · have hc : (-(2 * Real.pi * ξ : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, hξ, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    set m : ℂ := ↑((a + b) / 2); set h : ℂ := ↑((b - a) / 2)
    set c : ℂ := -(2 * Real.pi * ξ : ℂ) * Complex.I
    have ha' : (a : ℂ) = m - h := by simp only [m, h]; push_cast; ring
    have hb' : (b : ℂ) = m + h := by simp only [m, h]; push_cast; ring
    have hexp_diff : Complex.exp (c * b) - Complex.exp (c * a) =
        Complex.exp (c * m) * (Complex.exp (c * h) - Complex.exp (-(c * h))) := by
      rw [ha', hb', mul_add, mul_sub, sub_eq_add_neg (c * m) (c * h),
        Complex.exp_add, Complex.exp_add, mul_sub]
    rw [hexp_diff, mul_div_assoc, show c * m = ↑(-Real.pi * (a + b) * ξ) * Complex.I by
      simp only [c, m]; push_cast; ring]
    congr 1; set θ : ℝ := Real.pi * (b - a) * ξ
    have hch : c * h = -(↑θ * Complex.I) := by simp only [c, h, θ]; push_cast; ring
    rw [hch, neg_neg, show -(↑θ * Complex.I) = (↑(-θ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    have hdiv : (Complex.cos ↑θ + -Complex.sin ↑θ * Complex.I -
        (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)) / c =
        ↑(Real.sin θ / (Real.pi * ξ)) := by
      have hpiξ : (Real.pi * ξ : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hξ]
      simp only [c]; push_cast; field_simp [Complex.I_ne_zero, hpiξ]; ring
    rw [hdiv]; congr 1
    by_cases hab' : b - a = 0
    · simp [θ, hab']
    · rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hab') hξ)]
      simp only [θ]; field_simp [Real.pi_ne_zero, hξ, hab']

/-- Fourier transform of the indicator function of a symmetric interval
$(-R, R) \subset \mathbb{R}$ for $R \ge 0$ (`\eqref{uybguhg6643dre}`). -/
theorem fourier_Ioo_symm_interval {R : ℝ} (hR : 0 ≤ R) (ξ : ℝ) :
    𝓕 ((Ioo (-R) R).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ↑(2 * R * Real.sinc (2 * Real.pi * R * ξ)) := by
  have h := fourier_Ioo (a := -R) (b := R) (by linarith) ξ
  simp only [neg_add_cancel, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
    sub_neg_eq_add, ← two_mul] at h
  rw [h, show Real.pi * (2 * R) * ξ = 2 * Real.pi * R * ξ by ring]

/-- Squared modulus of the Fourier transform of $\chi_{(a, b)}$ for $a \le b$. -/
theorem norm_sq_fourier_Ioo {a b : ℝ} (hab : a ≤ b) (ξ : ℝ) :
    ‖𝓕 ((Ioo a b).indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 =
      ((b - a) * Real.sinc (Real.pi * (b - a) * ξ)) ^ 2 := by
  rw [fourier_Ioo hab ξ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma interval_of_bounded_convex {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hΩpos : 0 < volume Ω) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ euclideanFin1Equiv '' Ω ∧
      euclideanFin1Equiv '' Ω ⊆ Icc a b ∧ b - a = volume.real Ω := by
  set S : Set ℝ := euclideanFin1Equiv '' Ω
  have hpre : S = euclideanFin1Equiv.symm ⁻¹' Ω := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_preimage, euclideanFin1Equiv.symm_apply_apply]; exact hx
    · intro hy; exact ⟨euclideanFin1Equiv.symm y, hy, euclideanFin1Equiv.apply_symm_apply y⟩
  have hSvol : volume S = volume Ω := by
    rw [hpre, euclideanFin1Equiv_symm_measurePreserving.measure_preimage hΩm.nullMeasurableSet]
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hΩpos.ne' (hSvol ▸ hemp ▸ measure_empty)
  have hSb : Bornology.IsBounded S := euclideanFin1Equiv.lipschitzWith.isBounded_image hΩb
  have hBddB := hSb.bddBelow; have hBddA := hSb.bddAbove
  have hSc : Convex ℝ S := hΩc.linear_image euclideanFin1Equiv.toLinearMap
  set a : ℝ := sInf S; set b : ℝ := sSup S
  have hsubIcc : S ⊆ Icc a b := fun _ hy ↦ ⟨csInf_le hBddB hy, le_csSup hBddA hy⟩
  have hIooSub : Ioo a b ⊆ S := by
    intro y hy
    obtain ⟨x₁, hx₁, hx₁y⟩ := (csInf_lt_iff hBddB hSne).mp hy.1
    obtain ⟨x₂, hx₂, hyx₂⟩ := (lt_csSup_iff hBddA hSne).mp hy.2
    have hpos : 0 < x₂ - x₁ := by linarith
    set t₁ : ℝ := (x₂ - y) / (x₂ - x₁); set t₂ : ℝ := (y - x₁) / (x₂ - x₁)
    have hcomb := hSc hx₁ hx₂ (div_nonneg (sub_nonneg.mpr hyx₂.le) hpos.le)
      (div_nonneg (sub_nonneg.mpr hx₁y.le) hpos.le) (by field_simp [hpos.ne']; ring)
    have heq : t₁ • x₁ + t₂ • x₂ = y := by
      simp only [t₁, t₂, smul_eq_mul]; field_simp [hpos.ne']; ring
    rwa [heq] at hcomb
  have hab : a < b := by
    by_contra hle; push Not at hle
    exact hΩpos.ne' (hSvol ▸ measure_mono_null (fun y hy ↦ by
      have := hsubIcc hy; simp [le_antisymm (this.2.trans hle) this.1]) (measure_singleton a))
  have hvol_eq : volume S = volume (Ioo a b) :=
    le_antisymm ((measure_mono hsubIcc).trans_eq (by rw [Real.volume_Icc, Real.volume_Ioo]))
      (measure_mono hIooSub)
  exact ⟨a, b, hab, hIooSub, hsubIcc, by
    rw [Measure.real, ← hSvol, hvol_eq, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le]⟩

private lemma volume_ne_top_of_bounded {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩb : Bornology.IsBounded Ω) : volume Ω ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hΩb.subset_ball (0 : EuclideanSpace ℝ (Fin 1))
  exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hR)

end OneDimFourier

/-! ### The Infinite-Time Efficiency Functional and Scaling -/

section InfTimeDefs

/-- The 1D infinite-time limit foraging efficiency functional `\eqref{knrec53vdo97t}`:
$$\mathcal{J}_\infty^\Omega(r, s) = r^{2s - 1} \int_{\mathbb{R}}
  \frac{|\widehat{\chi}_\Omega(\xi)|^2}{(2\pi|\xi|)^{2s}}\,d\xi.$$ -/
def infTimeEfficiency (Ω : Set (EuclideanSpace ℝ (Fin 1))) (r s : ℝ) : ℝ :=
  r ^ (2 * s - 1) * ∫ ξ : EuclideanSpace ℝ (Fin 1),
    ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s)

/-- Definitional unfolding of `infTimeEfficiency`. -/
theorem infTimeEfficiency_def (Ω : Set (EuclideanSpace ℝ (Fin 1))) (r s : ℝ) :
    infTimeEfficiency Ω r s = r ^ (2 * s - 1) * ∫ ξ : EuclideanSpace ℝ (Fin 1),
      ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) := by
  unfold infTimeEfficiency; rfl

/-- The normalized reference profile $g(s) = \mathcal{J}_\infty^{(-1, 1)}(1, s)$:
$$g(s) = \int_{\mathbb{R}} \frac{|\widehat{\chi}_{(-1, 1)}(\xi)|^2}{(2\pi|\xi|)^{2s}}\,d\xi.$$ -/
def infTimeG (s : ℝ) : ℝ :=
  ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s)

/-- Definitional unfolding of `infTimeG`. -/
theorem infTimeG_def (s : ℝ) : infTimeG s =
    ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) := by
  unfold infTimeG; rfl

/-- Translation invariance of `infTimeEfficiency` in $\Omega$. -/
theorem infTimeEfficiency_vadd (v : EuclideanSpace ℝ (Fin 1))
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) (r s : ℝ) :
    infTimeEfficiency (v +ᵥ Ω) r s = infTimeEfficiency Ω r s := by
  simp only [infTimeEfficiency_def]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hind : (v +ᵥ Ω).indicator (fun _ ↦ (1 : ℂ)) =
      (Ω.indicator (fun _ ↦ (1 : ℂ))) ∘ fun x ↦ x + (-v) := by
    ext x; by_cases hx : x ∈ v +ᵥ Ω
    · rw [indicator_of_mem hx, Function.comp_apply, indicator_of_mem
        (by rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm] at hx; exact hx)]
    · rw [indicator_of_notMem hx, Function.comp_apply, indicator_of_notMem fun h ↦ hx
        (by rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]; exact h)]
  have hfour : 𝓕 ((v +ᵥ Ω).indicator (fun _ ↦ (1 : ℂ))) ξ =
      𝐞 (⟪-v, ξ⟫_ℝ) • 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ := by
    simp only [Real.fourier_eq] at *; rw [hind]
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin 1))) (Ω.indicator (fun _ ↦ (1 : ℂ))) (-v)) ξ
  dsimp only; rw [hfour, Circle.norm_smul]

private lemma fourier_indicator_eq_euclideanFin1 (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    (ξ : EuclideanSpace ℝ (Fin 1)) : 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ =
      𝓕 ((euclideanFin1Equiv '' Ω).indicator (fun _ ↦ (1 : ℂ))) (euclideanFin1Equiv ξ) := by
  have hind : Ω.indicator (fun _ ↦ (1 : ℂ)) =
      ((euclideanFin1Equiv '' Ω).indicator (fun _ ↦ (1 : ℂ))) ∘ euclideanFin1Equiv := by
    ext x; by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, Function.comp_apply, indicator_of_mem (mem_image_of_mem _ hx)]
    · have hx' : euclideanFin1Equiv x ∉ euclideanFin1Equiv '' Ω := by
        rintro ⟨y, hy, hyx⟩; exact hx (euclideanFin1Equiv.injective hyx ▸ hy)
      rw [indicator_of_notMem hx, Function.comp_apply, indicator_of_notMem hx']
  rw [hind]
  exact Real.fourier_comp_linearIsometry euclideanFin1Equiv
    ((euclideanFin1Equiv '' Ω).indicator (fun _ ↦ (1 : ℂ))) ξ

private lemma norm_sq_fourier_bounded_convex {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hΩpos : 0 < volume Ω) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 =
      (volume.real Ω * Real.sinc (Real.pi * volume.real Ω * euclideanFin1Equiv ξ)) ^ 2 := by
  obtain ⟨a, b, hab, hIoo, hIcc, hvol⟩ := interval_of_bounded_convex hΩm hΩb hΩc hΩpos
  have hae : (euclideanFin1Equiv '' Ω).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      (Ioo a b).indicator (fun _ ↦ (1 : ℂ)) := by
    have hsub : {y : ℝ | ¬ (y ∈ euclideanFin1Equiv '' Ω ↔ y ∈ Ioo a b)} ⊆
        ({a} ∪ {b} : Set ℝ) := by
      intro y hy; by_cases h1 : y ∈ euclideanFin1Equiv '' Ω
      · have hyc := hIcc h1
        have h2 : y ∉ Ioo a b := fun hmem ↦ hy ⟨fun _ ↦ hmem, fun _ ↦ h1⟩
        rcases eq_or_lt_of_le hyc.1 with rfl | hgt
        · simp
        · simp [le_antisymm hyc.2 (not_lt.mp fun hlt ↦ h2 ⟨hgt, hlt⟩)]
      · exfalso; exact hy ⟨fun h ↦ absurd h h1, fun h ↦ absurd (hIoo h) h1⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hsub
      (measure_union_null (measure_singleton a) (measure_singleton b)))] with y hy
    have heq : y ∈ euclideanFin1Equiv '' Ω ↔ y ∈ Ioo a b := by by_contra hne; exact hy hne
    by_cases h1 : y ∈ Ioo a b
    · rw [indicator_of_mem (heq.mpr h1), indicator_of_mem h1]
    · rw [indicator_of_notMem (mt heq.mp h1), indicator_of_notMem h1]
  rw [fourier_indicator_eq_euclideanFin1, Real.fourier_congr_ae hae, norm_sq_fourier_Ioo hab.le,
    hvol]

/-- Scaling identity expressing $\mathcal{J}_\infty^\Omega(r, s)$ in terms of $R = |\Omega| / 2$
and the canonical profile `infTimeG s` (`\eqref{knrec53vdo97t}`, Appendix B). -/
theorem infTimeEfficiency_eq_scaling {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hΩpos : 0 < volume Ω) (r s : ℝ) : infTimeEfficiency Ω r s =
      (volume.real Ω / 2) ^ (1 + 2 * s) * r ^ (2 * s - 1) * infTimeG s := by
  have hvolpos : 0 < volume.real Ω := ENNReal.toReal_pos hΩpos.ne' (volume_ne_top_of_bounded hΩb)
  set R : ℝ := volume.real Ω / 2; have hRpos : 0 < R := half_pos hvolpos
  rw [infTimeEfficiency_def]
  have hint1 : (∫ ξ : EuclideanSpace ℝ (Fin 1), ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 /
        (2 * Real.pi * ‖ξ‖) ^ (2 * s)) =
      ∫ η : ℝ, (2 * R * Real.sinc (2 * Real.pi * R * η)) ^ 2 / (2 * Real.pi * |η|) ^ (2 * s) := by
    have hnorm : ∀ ξ, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) =
        ((fun η : ℝ ↦ (2 * R * Real.sinc (2 * Real.pi * R * η)) ^ 2 /
          (2 * Real.pi * |η|) ^ (2 * s)) (euclideanFin1Equiv ξ)) := fun ξ ↦ by
      dsimp only
      rw [norm_sq_fourier_bounded_convex hΩm hΩb hΩc hΩpos ξ,
        show volume.real Ω = 2 * R by simp [R]; ring,
        show Real.pi * (2 * R) * euclideanFin1Equiv ξ = 2 * Real.pi * R * euclideanFin1Equiv ξ by
          ring, ← euclideanFin1Equiv.norm_map ξ, Real.norm_eq_abs]
    simp_rw [hnorm]
    exact euclideanFin1Equiv_measurePreserving.integral_comp
      euclideanFin1Equiv.toHomeomorph.measurableEmbedding
      (fun η : ℝ ↦ (2 * R * Real.sinc (2 * Real.pi * R * η)) ^ 2 / (2 * Real.pi * |η|) ^ (2 * s))
  have hcov := Measure.integral_comp_mul_left (fun η : ℝ ↦
    (2 * R * Real.sinc (2 * Real.pi * η)) ^ 2 / (2 * Real.pi * |R⁻¹ * η|) ^ (2 * s)) R
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hRpos)] at hcov
  have hint2 : (∫ η : ℝ, (2 * R * Real.sinc (2 * Real.pi * R * η)) ^ 2 /
        (2 * Real.pi * |η|) ^ (2 * s)) = R⁻¹ * ∫ ζ : ℝ,
      (2 * R * Real.sinc (2 * Real.pi * ζ)) ^ 2 / (2 * Real.pi * |R⁻¹ * ζ|) ^ (2 * s) := by
    rw [← hcov]; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
    rw [show 2 * Real.pi * (R * η) = 2 * Real.pi * R * η by ring,
      show R⁻¹ * (R * η) = η by field_simp [hRpos.ne']]
  have hint3 : (∫ ζ : ℝ, (2 * R * Real.sinc (2 * Real.pi * ζ)) ^ 2 /
        (2 * Real.pi * |R⁻¹ * ζ|) ^ (2 * s)) = R ^ (2 + 2 * s) * infTimeG s := by
    rw [infTimeG_def, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only
    rw [abs_mul R⁻¹ ζ, abs_of_pos (inv_pos.mpr hRpos),
      show 2 * Real.pi * (R⁻¹ * |ζ|) = R⁻¹ * (2 * Real.pi * |ζ|) by ring,
      Real.mul_rpow (inv_nonneg.mpr hRpos.le) (by positivity), Real.inv_rpow hRpos.le,
      show (2 * R * Real.sinc (2 * Real.pi * ζ)) ^ 2 =
        R ^ 2 * (2 * Real.sinc (2 * Real.pi * ζ)) ^ 2 by ring,
      div_mul_eq_div_div, div_inv_eq_mul, Real.rpow_add hRpos, Real.rpow_two]; ring
  have hcomb : R⁻¹ * (R ^ (2 + 2 * s) * infTimeG s) = R ^ (1 + 2 * s) * infTimeG s := by
    rw [← mul_assoc, show R⁻¹ = R ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hRpos,
      show -1 + (2 + 2 * s) = 1 + 2 * s by ring]
  rw [hint1, hint2, hint3, hcomb]; ring

end InfTimeDefs

/-! ### Dominated Integrability, Repaired Corollary 3.4 Limit, and Counterexample -/

section DominatedAndLimit

private lemma abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div, div_le_iff₀ (abs_pos.mpr hx),
    inv_mul_cancel₀ (abs_ne_zero.mpr hx)]
  exact Real.abs_sin_le_one x

private lemma sq_two_sinc_ge {ξ : ℝ} (hξ0 : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) :
    (4 / Real.pi) ^ 2 ≤ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 := by
  have hpos : 0 < 2 * Real.pi * ξ := mul_pos (by positivity) hξ0
  have hle : 2 * Real.pi * ξ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsinc : 2 / Real.pi ≤ Real.sinc (2 * Real.pi * ξ) := by
    rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]; linarith [Real.mul_le_sin hpos.le hle]
  exact pow_le_pow_left₀ (by positivity)
    (calc 4 / Real.pi = 2 * (2 / Real.pi) := by ring
      _ ≤ 2 * Real.sinc (2 * Real.pi * ξ) := by gcongr) 2

private lemma kernel_div_ge_on_Ioo {a b s : ℝ} (ha : 0 < a) (hb : b ≤ 1 / 4)
    {ξ : ℝ} (hξ : ξ ∈ Ioo a b) :
    (4 / Real.pi) ^ 2 / max ((2 * Real.pi * a) ^ (2 * s)) ((2 * Real.pi * b) ^ (2 * s)) ≤
      (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) := by
  set M : ℝ := max ((2 * Real.pi * a) ^ (2 * s)) ((2 * Real.pi * b) ^ (2 * s))
  have hξ0 : 0 < ξ := ha.trans hξ.1
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
  have hden : (2 * Real.pi * |ξ|) ^ (2 * s) ≤ M := by
    rw [abs_of_pos hξ0]
    rcases le_or_gt 0 (2 * s) with h2s | h2s
    · exact le_trans (Real.rpow_le_rpow (by positivity) (by gcongr; exact hξ.2.le) h2s)
        (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact hξ.1.le)
        h2s.le) (le_max_left _ _)
  have hden_pos : 0 < (2 * Real.pi * |ξ|) ^ (2 * s) :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (abs_pos.mpr hξ0.ne')) _
  exact (div_le_div_of_nonneg_right (sq_two_sinc_ge hξ0 (hξ.2.le.trans hb)) hM_pos.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden)

private def domKernel (α β : ℝ) (m : ℕ) (ξ : ℝ) : ℝ :=
  |Real.log (2 * Real.pi * |ξ|)| ^ m *
    ((if |ξ| < (2 * Real.pi)⁻¹ then (2 * Real.pi * |ξ|) ^ (-(2 * β))
      else (2 * Real.pi * |ξ|) ^ (-(2 * α))) *
      (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2)

private lemma domKernel_nonneg (α β : ℝ) (m : ℕ) (ξ : ℝ) : 0 ≤ domKernel α β m ξ := by
  unfold domKernel
  refine mul_nonneg (pow_nonneg (abs_nonneg _) m) (mul_nonneg ?_ (sq_nonneg _))
  split_ifs <;> exact Real.rpow_nonneg (by positivity) _

private lemma domKernel_neg (α β : ℝ) (m : ℕ) (ξ : ℝ) :
    domKernel α β m (-ξ) = domKernel α β m ξ := by
  simp only [domKernel, abs_neg, mul_neg, Real.sinc_neg]

private lemma abs_log_pow_le_rpow_of_le_one {u δ : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1)
    (hδ : 0 < δ) (m : ℕ) : |Real.log u| ^ m ≤ (δ⁻¹) ^ m * u ^ (-(m * δ)) := by
  have hlog : |Real.log u| ≤ δ⁻¹ * u ^ (-δ) := by
    rw [abs_of_nonpos (Real.log_nonpos hu₀.le hu₁), ← Real.log_inv]
    have hle := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu₀ (-δ))).trans
      (sub_le_self _ zero_le_one)
    rw [show Real.log (u ^ (-δ)) = δ * Real.log u⁻¹ by rw [Real.log_rpow hu₀, Real.log_inv]; ring]
      at hle
    calc Real.log u⁻¹ = δ⁻¹ * (δ * Real.log u⁻¹) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * u ^ (-δ) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
  calc |Real.log u| ^ m ≤ (δ⁻¹ * u ^ (-δ)) ^ m := pow_le_pow_left₀ (abs_nonneg _) hlog m
    _ = (δ⁻¹) ^ m * u ^ (-(m * δ)) := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ (-δ)) m, ← Real.rpow_mul hu₀.le]; ring_nf

private lemma abs_log_pow_le_rpow_of_one_le {u δ : ℝ} (hu₁ : 1 ≤ u) (hδ : 0 < δ) (m : ℕ) :
    |Real.log u| ^ m ≤ (δ⁻¹) ^ m * u ^ (m * δ) := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
  have hlog : |Real.log u| ≤ δ⁻¹ * u ^ δ := by
    rw [abs_of_nonneg (Real.log_nonneg hu₁)]
    have hle := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu₀ δ)).trans
      (sub_le_self _ zero_le_one)
    rw [Real.log_rpow hu₀ δ] at hle
    calc Real.log u = δ⁻¹ * (δ * Real.log u) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * u ^ δ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
  calc |Real.log u| ^ m ≤ (δ⁻¹ * u ^ δ) ^ m := pow_le_pow_left₀ (abs_nonneg _) hlog m
    _ = (δ⁻¹) ^ m * u ^ (m * δ) := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ δ) m, ← Real.rpow_mul hu₀.le]; ring_nf

private lemma measurable_infTimeG_integrand (s : ℝ) (m : ℕ) :
    Measurable (fun ξ : ℝ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
      (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ m) :=
  ((((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).const_mul 2).pow 2
    |>.measurable).div ((measurable_const.mul measurable_norm).pow_const _)).mul
    ((Real.measurable_log.comp (measurable_const.mul measurable_norm)).pow_const m)

private lemma measurable_domKernel (α β : ℝ) (m : ℕ) : Measurable (domKernel α β m) := by
  unfold domKernel
  have h1 : Measurable (fun ξ : ℝ ↦ |Real.log (2 * Real.pi * |ξ|)| ^ m) :=
    (continuous_abs.measurable.comp
      (Real.measurable_log.comp (measurable_const.mul measurable_norm))).pow_const m
  have h2 : Measurable (fun ξ : ℝ ↦ if |ξ| < (2 * Real.pi)⁻¹ then
      (2 * Real.pi * |ξ|) ^ (-(2 * β)) else (2 * Real.pi * |ξ|) ^ (-(2 * α))) :=
    Measurable.ite (measurableSet_Iio.preimage measurable_norm)
      ((measurable_const.mul measurable_norm).pow_const _)
      ((measurable_const.mul measurable_norm).pow_const _)
  have h3 : Measurable (fun ξ : ℝ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2) :=
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).const_mul 2).pow 2
      |>.measurable
  exact h1.mul (h2.mul h3)

private lemma integrable_domKernel {α β : ℝ} (hα : -1 / 2 < α) (hβ : β < 1 / 2) (m : ℕ) :
    Integrable (domKernel α β m) volume := by
  set r₀ : ℝ := (2 * Real.pi)⁻¹; have hr₀ : 0 < r₀ := by positivity
  have hm_lt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hint_pos_ball : IntegrableOn (domKernel α β m) (Ioo 0 r₀) volume := by
    set δ : ℝ := (1 - 2 * β) / (2 * ((m : ℝ) + 1))
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    set p : ℝ := -(2 * β + m * δ)
    have hmd : (m : ℝ) * δ < (1 - 2 * β) / 2 := by
      have heq : (m : ℝ) * δ = ((m : ℝ) / ((m : ℝ) + 1)) * ((1 - 2 * β) / 2) := by
        simp only [δ]; field_simp
      nlinarith [mul_lt_mul_of_pos_right hm_lt (by linarith : 0 < (1 - 2 * β) / 2)]
    set C : ℝ := 4 * (δ⁻¹) ^ m * (2 * Real.pi) ^ p
    have hp_lt : -1 < p := by dsimp only [p]; linarith
    refine (((intervalIntegral.integrableOn_Ioo_rpow_iff hr₀).mpr hp_lt).const_mul C).mono'
      (measurable_domKernel α β m).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have hξ₀ : 0 < ξ := hξ.1; have hu₀ : 0 < 2 * Real.pi * ξ := mul_pos (by positivity) hξ₀
    have hu₁ : 2 * Real.pi * ξ ≤ 1 := (mul_le_mul_of_nonneg_left hξ.2.le
      (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    rw [Real.norm_of_nonneg (domKernel_nonneg α β m ξ), domKernel,
      ite_eq_left_iff.mpr (fun h ↦ (h ((abs_of_pos hξ₀).symm ▸ hξ.2)).elim), abs_of_pos hξ₀]
    have hsinc : (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 ≤ 4 := by
      have hsq : (Real.sinc (2 * Real.pi * ξ)) ^ 2 ≤ 1 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2
      linarith
    have hprod := mul_le_mul (abs_log_pow_le_rpow_of_le_one hu₀ hu₁ hδ m)
      (mul_le_mul_of_nonneg_left hsinc (Real.rpow_nonneg hu₀.le (-(2 * β))))
      (mul_nonneg (Real.rpow_nonneg hu₀.le (-(2 * β))) (sq_nonneg _)) (by positivity)
    refine hprod.trans_eq ?_
    calc ((δ⁻¹) ^ m * (2 * Real.pi * ξ) ^ (-(m * δ))) * ((2 * Real.pi * ξ) ^ (-(2 * β)) * 4)
        = 4 * (δ⁻¹) ^ m * ((2 * Real.pi * ξ) ^ (-(2 * β)) * (2 * Real.pi * ξ) ^ (-(m * δ))) := by
          ring
      _ = 4 * (δ⁻¹) ^ m * (2 * Real.pi * ξ) ^ p := by
          rw [← Real.rpow_add hu₀, show -(2 * β) + -(m * δ) = p by simp [p]; ring]
      _ = C * ξ ^ p := by rw [Real.mul_rpow (by positivity) hξ₀.le]; simp [C]; ring
  have hint_pos_tail : IntegrableOn (domKernel α β m) (Ioi (r₀ / 2)) volume := by
    have hint_r₀ : IntegrableOn (domKernel α β m) (Ici r₀) volume := by
      set δ : ℝ := (1 + 2 * α) / (2 * ((m : ℝ) + 1))
      have hδ : 0 < δ := div_pos (by linarith) (by positivity)
      set q : ℝ := m * δ - 2 - 2 * α
      have hmd : (m : ℝ) * δ < (1 + 2 * α) / 2 := by
        have heq : (m : ℝ) * δ = ((m : ℝ) / ((m : ℝ) + 1)) * ((1 + 2 * α) / 2) := by
          simp only [δ]; field_simp
        nlinarith [mul_lt_mul_of_pos_right hm_lt (by linarith : 0 < (1 + 2 * α) / 2)]
      set C : ℝ := 4 * (δ⁻¹) ^ m * (2 * Real.pi) ^ q
      have hq_lt : q < -1 := by dsimp only [q]; linarith
      have hint_rpow : IntegrableOn (fun ξ : ℝ ↦ C * ξ ^ q) (Ioi (r₀ / 2)) volume :=
        (integrableOn_Ioi_rpow_of_lt hq_lt (half_pos hr₀)).const_mul C
      refine (hint_rpow.mono_set fun _ hξ ↦ lt_of_lt_of_le (half_lt_self hr₀) hξ).mono'
        (measurable_domKernel α β m).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
      have hξ₀ : 0 < ξ := hr₀.trans_le hξ
      have hge : ¬ (|ξ| < r₀) := by rw [abs_of_pos hξ₀]; exact not_lt.mpr hξ
      have hu₁ : 1 ≤ 2 * Real.pi * ξ := (mul_inv_cancel₀ (by positivity)).symm.trans_le
        (mul_le_mul_of_nonneg_left hξ (by positivity))
      have hu₀ : 0 < 2 * Real.pi * ξ := zero_lt_one.trans_le hu₁
      rw [Real.norm_of_nonneg (domKernel_nonneg α β m ξ), domKernel,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hge), abs_of_pos hξ₀]
      have hsinc : (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 ≤ 4 * (2 * Real.pi * ξ) ^ (-2 : ℝ) := by
        have habs : |Real.sinc (2 * Real.pi * ξ)| ≤ (2 * Real.pi * ξ)⁻¹ := by
          simpa [abs_of_pos hu₀] using abs_sinc_le_inv_abs hu₀.ne'
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq
        calc (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2
            = 4 * (Real.sinc (2 * Real.pi * ξ)) ^ 2 := by ring
          _ ≤ 4 * ((2 * Real.pi * ξ)⁻¹) ^ 2 := by gcongr
          _ = 4 * (2 * Real.pi * ξ) ^ (-2 : ℝ) := by
              rw [Real.rpow_neg hu₀.le, Real.rpow_two, inv_pow]
      have hprod := mul_le_mul (abs_log_pow_le_rpow_of_one_le hu₁ hδ m)
        (mul_le_mul_of_nonneg_left hsinc (Real.rpow_nonneg hu₀.le (-(2 * α))))
        (mul_nonneg (Real.rpow_nonneg hu₀.le (-(2 * α))) (sq_nonneg _)) (by positivity)
      refine hprod.trans_eq ?_
      calc ((δ⁻¹) ^ m * (2 * Real.pi * ξ) ^ (m * δ)) *
            ((2 * Real.pi * ξ) ^ (-(2 * α)) * (4 * (2 * Real.pi * ξ) ^ (-2 : ℝ)))
          = 4 * (δ⁻¹) ^ m * (((2 * Real.pi * ξ) ^ (m * δ) * (2 * Real.pi * ξ) ^ (-2 : ℝ)) *
              (2 * Real.pi * ξ) ^ (-(2 * α))) := by ring
        _ = 4 * (δ⁻¹) ^ m * (2 * Real.pi * ξ) ^ q := by
            rw [← Real.rpow_add hu₀, ← Real.rpow_add hu₀,
              show m * δ + (-2 : ℝ) + -(2 * α) = q by simp [q]; ring]
        _ = C * ξ ^ q := by rw [Real.mul_rpow (by positivity) hξ₀.le]; simp [C]; ring
    exact (hint_pos_ball.union hint_r₀).mono_set fun ξ hξ ↦ by
      rcases lt_or_ge ξ r₀ with h | h
      · exact Or.inl ⟨(half_pos hr₀).trans hξ, h⟩
      · exact Or.inr h
  have hint_pos_Ioi : IntegrableOn (domKernel α β m) (Ioi 0) volume :=
    (hint_pos_ball.union hint_pos_tail).mono_set fun ξ hξ ↦ by
      rcases lt_or_ge ξ r₀ with h | h
      · exact Or.inl ⟨hξ, h⟩
      · exact Or.inr ((half_lt_self hr₀).trans_le h)
  have hint_neg_Iio : IntegrableOn (domKernel α β m) (Iio 0) volume :=
    (((by rw [neg_zero] : Ioi (-0 : ℝ) = Ioi 0) ▸ hint_pos_Ioi).comp_neg_Iio).congr_fun
      (fun ξ _ ↦ domKernel_neg α β m ξ) measurableSet_Iio
  have hint_compl : IntegrableOn (domKernel α β m) ({0}ᶜ : Set ℝ) volume := by
    rw [show ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 by ext ξ; exact ne_iff_lt_or_gt]
    exact hint_neg_Iio.union hint_pos_Ioi
  rw [← integrableOn_univ, show (univ : Set ℝ) = {0} ∪ ({0}ᶜ : Set ℝ) by simp]
  exact (integrableOn_singleton (by simp) (by simp)).union hint_compl

private lemma rpow_neg_le_domKernel {α β s ξ : ℝ} (hαs : α ≤ s) (hsβ : s ≤ β) (hξ : ξ ≠ 0) :
    (2 * Real.pi * |ξ|) ^ (-(2 * s)) ≤ (if |ξ| < (2 * Real.pi)⁻¹ then
      (2 * Real.pi * |ξ|) ^ (-(2 * β)) else (2 * Real.pi * |ξ|) ^ (-(2 * α))) := by
  have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ)
  split_ifs with h
  · refine Real.rpow_le_rpow_of_exponent_ge hpos ?_ (by linarith)
    exact ((mul_lt_mul_of_pos_left h (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))).le
  · exact Real.rpow_le_rpow_of_exponent_le ((mul_inv_cancel₀ (by positivity)).symm.trans_le
      (mul_le_mul_of_nonneg_left (not_lt.mp h) (by positivity))) (by linarith)

private lemma norm_kernel_mul_log_le_domKernel {α β s ξ : ℝ} {m : ℕ}
    (hαs : α ≤ s) (hsβ : s ≤ β) (hξ : ξ ≠ 0) :
    ‖(2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
      (Real.log (2 * Real.pi * |ξ|)) ^ m‖ ≤ domKernel α β m ξ := by
  have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), abs_pow, div_eq_mul_inv,
    ← Real.rpow_neg hpos.le, domKernel]
  have hle := rpow_neg_le_domKernel hαs hsβ hξ
  calc (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 * (2 * Real.pi * |ξ|) ^ (-(2 * s)) *
        |Real.log (2 * Real.pi * |ξ|)| ^ m
      = |Real.log (2 * Real.pi * |ξ|)| ^ m *
          ((2 * Real.pi * |ξ|) ^ (-(2 * s)) * (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2) := by ring
    _ ≤ _ := by gcongr

private lemma integrable_infTimeG_kernel {m : ℕ} {s : ℝ} (hsα : -1 / 2 < s) (hsβ : s < 1 / 2) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
      (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ m) volume := by
  refine (integrable_domKernel hsα hsβ m).mono'
    (measurable_infTimeG_integrand s m).aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
  exact norm_kernel_mul_log_le_domKernel le_rfl le_rfl hξ

/-- Positivity of `infTimeG s` for all $s \in (-1/2, 1/2)$. -/
theorem infTimeG_pos {s : ℝ} (hsα : -1 / 2 < s) (hsβ : s < 1 / 2) : 0 < infTimeG s := by
  rw [infTimeG_def]
  set f : ℝ → ℝ := fun ξ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s)
  have hf_int : Integrable f volume := by
    simpa [f] using integrable_infTimeG_kernel (m := 0) hsα hsβ
  have hle_set : ∫ ξ in Ioo (1 / 8 : ℝ) (1 / 4), f ξ ≤ ∫ ξ : ℝ, f ξ := setIntegral_le_integral
    hf_int (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
  set c : ℝ := (4 / Real.pi) ^ 2 /
    max ((2 * Real.pi * (1 / 8)) ^ (2 * s)) ((2 * Real.pi * (1 / 4)) ^ (2 * s))
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos (by positivity))
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _))
  have hconst_le : ∫ _ in Ioo (1 / 8 : ℝ) (1 / 4), c ≤ ∫ ξ in Ioo (1 / 8 : ℝ) (1 / 4), f ξ :=
    setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn measurableSet_Ioo
      fun _ hξ ↦ kernel_div_ge_on_Ioo (by norm_num) le_rfl hξ
  have hint_c : 0 < ∫ _ in Ioo (1 / 8 : ℝ) (1 / 4), c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]; positivity
  exact hint_c.trans_le (hconst_le.trans hle_set)

/-- **Corollary 3.4, `\eqref{lmoetcbt5432}` (repaired)**: For any bounded convex measurable
$\Omega \subset \mathbb{R}^1$ with $|\Omega| > 0$, $s \in (0, 1/2)$, and $r > 0$,
$$\lim_{T \to +\infty} T \mathcal{J}^{\Omega_r}(s, T) =
  |\Omega|^{-2} \mathcal{J}_\infty^\Omega(r, s).$$ -/
theorem tendsto_mul_uniformDiffusiveEfficiency_dilate
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo 0 (1 / 2)) :
    Tendsto (fun T ↦ T * uniformDiffusiveEfficiency 1 (dilateSet r Ω) s T)
      atTop (𝓝 ((volume.real Ω)⁻¹ ^ 2 * infTimeEfficiency Ω r s)) := by
  have hΩtop : volume Ω ≠ ⊤ := volume_ne_top_of_bounded hΩb
  set F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun T ξ ↦
    (1 - Real.exp (-T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  set L : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦
    ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s)
  have hne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 1) ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton, volume_singleton_eq_zero one_pos 0]
  have hev : (fun T ↦ T * uniformDiffusiveEfficiency 1 (dilateSet r Ω) s T) =ᶠ[atTop]
      fun T ↦ (volume.real Ω)⁻¹ ^ 2 * r ^ (2 * s - 1) * ∫ ξ, F T ξ := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
    have hr_eq : r⁻¹ = r ^ (2 * s - 1) * r ^ (-2 * s) := by
      rw [Real.rpow_sub hr, Real.rpow_one, show -2 * s = -(2 * s) by ring, Real.rpow_neg hr.le]
      field_simp [hr.ne']
    rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs.1.le
      (hs.2.le.trans (by norm_num)) hr hT hΩm hΩtop, renormEfficiency_def, pow_one, hr_eq,
      show T * (r ^ (2 * s - 1) * r ^ (-2 * s) * (volume.real Ω)⁻¹ ^ 2 *
          ∫ ξ, sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
            ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) =
        (volume.real Ω)⁻¹ ^ 2 * r ^ (2 * s - 1) *
          (T * r ^ (-2 * s) * ∫ ξ, sigma (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
            ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) by ring, ← integral_const_mul]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hne0] with ξ hξ
    have hξpos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
    have ha : 0 < T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
      mul_pos (mul_pos hT (Real.rpow_pos_of_pos hr _)) (Real.rpow_pos_of_pos hξpos _)
    rw [sigma_of_ne_zero ha.ne']; simp only [F]
    field_simp [hT.ne', (Real.rpow_pos_of_pos hr _).ne', (Real.rpow_pos_of_pos hξpos _).ne']
  refine Tendsto.congr' hev.symm ?_
  have hL_int : Integrable L volume := by
    set R : ℝ := volume.real Ω / 2
    have hRpos : 0 < R := half_pos (ENNReal.toReal_pos hΩpos.ne' hΩtop)
    set g : ℝ → ℝ := fun ζ ↦ (2 * Real.sinc (2 * Real.pi * ζ)) ^ 2 / (2 * Real.pi * |ζ|) ^ (2 * s)
    have hg_int : Integrable g volume := by
      simpa [g] using integrable_infTimeG_kernel (m := 0) (by linarith [hs.1]) hs.2
    refine ((euclideanFin1Equiv_measurePreserving.integrable_comp_emb
      euclideanFin1Equiv.toHomeomorph.measurableEmbedding).mpr
      ((hg_int.comp_mul_left' hRpos.ne').const_mul (R ^ (2 + 2 * s)))).congr
      (ae_of_all _ fun ξ ↦ ?_)
    have hnorm : ‖ξ‖ = |euclideanFin1Equiv ξ| := by
      rw [← euclideanFin1Equiv.norm_map ξ, Real.norm_eq_abs]
    simp only [Function.comp_apply, L, g, hnorm,
      norm_sq_fourier_bounded_convex hΩm hΩb hΩc hΩpos ξ]
    rw [show (volume.real Ω * Real.sinc (Real.pi * volume.real Ω * euclideanFin1Equiv ξ)) ^ 2 =
        R ^ 2 * (2 * Real.sinc (2 * Real.pi * (R * euclideanFin1Equiv ξ))) ^ 2 by
        simp only [R]; ring_nf,
      show (2 * Real.pi * |R * euclideanFin1Equiv ξ|) ^ (2 * s) =
        R ^ (2 * s) * (2 * Real.pi * |euclideanFin1Equiv ξ|) ^ (2 * s) by
        rw [abs_mul, abs_of_pos hRpos, show 2 * Real.pi * (R * |euclideanFin1Equiv ξ|) =
          R * (2 * Real.pi * |euclideanFin1Equiv ξ|) by ring, Real.mul_rpow hRpos.le
          (by positivity)], Real.rpow_add hRpos, Real.rpow_two]
    by_cases hξ0 : (2 * Real.pi * |euclideanFin1Equiv ξ|) ^ (2 * s) = 0
    · rw [hξ0, mul_zero, div_zero, div_zero, mul_zero]
    · field_simp [(Real.rpow_pos_of_pos hRpos _).ne', hξ0]
  have hF_meas : ∀ T : ℝ, AEStronglyMeasurable (F T) volume := fun T ↦ by
    have heq : F T = fun ξ ↦ (1 - Real.exp (-T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
        (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        (volume.real Ω * Real.sinc (Real.pi * volume.real Ω * euclideanFin1Equiv ξ)) ^ 2 := by
      ext ξ; simp only [F, norm_sq_fourier_bounded_convex hΩm hΩb hΩc hΩpos ξ]
    rw [heq]
    have hp : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
      (measurable_const.mul measurable_norm).pow_const _
    have hm1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        (1 - Real.exp (-T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
          (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
      (measurable_const.sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hp))).div hp
    have hm2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        (volume.real Ω * Real.sinc (Real.pi * volume.real Ω * euclideanFin1Equiv ξ)) ^ 2) :=
      ((Real.continuous_sinc.comp
        (continuous_const.mul euclideanFin1Equiv.continuous)).const_mul (volume.real Ω)).pow 2
          |>.measurable
    exact (hm1.mul hm2).aestronglyMeasurable
  have h_bound : ∀ᶠ T in atTop, ∀ᵐ ξ : EuclideanSpace ℝ (Fin 1) ∂volume, ‖F T ξ‖ ≤ L ξ := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
    refine ae_of_all _ fun ξ ↦ ?_
    have hexp_le : Real.exp (-T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ≤ 1 := by
      rw [show -T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) =
        -(T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) by ring]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
        (mul_nonneg hT.le (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg (by positivity) _)))
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hexp_le)
      (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _))]
    dsimp only [F, L]
    calc (1 - Real.exp (-T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) /
          (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
        ≤ 1 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
          gcongr; exact sub_le_self 1 (Real.exp_pos _).le
      _ = ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) := by ring
  have h_lim : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 1) ∂volume,
      Tendsto (fun T ↦ F T ξ) atTop (𝓝 (L ξ)) := by
    filter_upwards [hne0] with ξ hξ
    have ha : 0 < r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) := mul_pos
      (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (mul_pos (by positivity)
        (norm_pos_iff.mpr hξ)) _)
    have hexp : Tendsto (fun T : ℝ ↦
        Real.exp (-T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ha))).congr
        fun T ↦ by simp [neg_mul, mul_assoc]
    have hnum := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div_const
      ((2 * Real.pi * ‖ξ‖) ^ (2 * s))).mul_const (‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2)
    rwa [show (1 - (0 : ℝ)) / (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
      ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 = L ξ by simp [L]; ring] at hnum
  have hint_lim := tendsto_integral_filter_of_dominated_convergence L
    (Eventually.of_forall hF_meas) h_bound hL_int h_lim
  rw [infTimeEfficiency_def, ← mul_assoc]
  exact hint_lim.const_mul ((volume.real Ω)⁻¹ ^ 2 * r ^ (2 * s - 1))

/-- **Case 1 Erratum Counterexample for `\eqref{lmoetcbt5432}`**: On $\Omega = (-1, 1)$ with
$r = 1$ and $s = 1/4$, $T \mathcal{J}^{\Omega_1}(1/4, T) \to
\frac{1}{4}\mathcal{J}_\infty^\Omega(1, 1/4) \ne \mathcal{J}_\infty^\Omega(1, 1/4)$, refuting
the unscaled literal statement `\eqref{lmoetcbt5432}`. -/
theorem not_tendsto_mul_uniformDiffusiveEfficiency_unscaled :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    ¬ Tendsto (fun T ↦ T * uniformDiffusiveEfficiency 1 (dilateSet 1 Ω) (1 / 4) T)
        atTop (𝓝 (infTimeEfficiency Ω 1 (1 / 4))) := by
  intro Ω ht_unscaled
  have hpre : Ω = euclideanFin1Equiv ⁻¹' Ioo (-1 : ℝ) 1 := by ext x; simp [Ω]
  have hΩm : MeasurableSet Ω :=
    hpre ▸ measurableSet_Ioo.preimage euclideanFin1Equiv.continuous.measurable
  have hΩb : Bornology.IsBounded Ω := by
    rw [Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, ← euclideanFin1Equiv.norm_map x, Real.norm_eq_abs,
      euclideanFin1Equiv_apply, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hΩc : Convex ℝ Ω :=
    hpre ▸ (convex_Ioo (-1 : ℝ) 1).linear_preimage euclideanFin1Equiv.toLinearMap
  have hvol : volume Ω = ENNReal.ofReal 2 := by
    rw [hpre, euclideanFin1Equiv_measurePreserving.measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]; norm_num
  have hΩpos : 0 < volume Ω := by rw [hvol]; positivity
  have hvol_real : volume.real Ω = 2 := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by norm_num)]
  have ht_rep := tendsto_mul_uniformDiffusiveEfficiency_dilate hΩm hΩb hΩc hΩpos
    zero_lt_one (show (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) by norm_num)
  have heq := tendsto_nhds_unique ht_rep ht_unscaled
  have hJpos : 0 < infTimeEfficiency Ω 1 (1 / 4) := by
    rw [infTimeEfficiency_eq_scaling hΩm hΩb hΩc hΩpos 1 (1 / 4), hvol_real]; norm_num
    exact infTimeG_pos (by norm_num) (by norm_num)
  rw [hvol_real] at heq; linarith

end DominatedAndLimit

/-! ### Smoothness, Calculus, and Blowup of `infTimeG` -/

section InfTimeGCalculus

/-- First derivative formula for `infTimeG` on $(-1/2, 1/2)$ (`\eqref{lmcdfvchgbrt54i8654rvgv}`):
$$g'(s) = -2 \int_{\mathbb{R}} \frac{|\widehat{\chi}_{(-1, 1)}(\xi)|^2}{(2\pi|\xi|)^{2s}}
  \ln(2\pi|\xi|)\,d\xi.$$ -/
def infTimeGDeriv (s : ℝ) : ℝ :=
  -2 * ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
    Real.log (2 * Real.pi * |ξ|)

/-- Definitional unfolding of `infTimeGDeriv`. -/
theorem infTimeGDeriv_def (s : ℝ) : infTimeGDeriv s =
    -2 * ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
      Real.log (2 * Real.pi * |ξ|) := by
  unfold infTimeGDeriv; rfl

/-- Second derivative formula for `infTimeG` on $(-1/2, 1/2)$ (`\eqref{lmcdfvchgbrt54i8654rvgv}`):
$$g''(s) = 4 \int_{\mathbb{R}} \frac{|\widehat{\chi}_{(-1, 1)}(\xi)|^2}{(2\pi|\xi|)^{2s}}
  \ln^2(2\pi|\xi|)\,d\xi.$$ -/
def infTimeGDeriv2 (s : ℝ) : ℝ :=
  4 * ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
    (Real.log (2 * Real.pi * |ξ|)) ^ 2

/-- Definitional unfolding of `infTimeGDeriv2`. -/
theorem infTimeGDeriv2_def (s : ℝ) : infTimeGDeriv2 s =
    4 * ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
      (Real.log (2 * Real.pi * |ξ|)) ^ 2 := by
  unfold infTimeGDeriv2; rfl

private def infTimeMoment (m : ℕ) (s : ℝ) : ℝ :=
  ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
    (Real.log (2 * Real.pi * |ξ|)) ^ m

private lemma hasDerivAt_kernel_rpow {ξ : ℝ} (hξ : ξ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * |ξ|) ^ (-2 * t))
      (-2 * ((2 * Real.pi * |ξ|) ^ (-2 * s) * Real.log (2 * Real.pi * |ξ|))) s := by
  have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ)
  have h1 := (Real.hasStrictDerivAt_const_rpow hpos (-2 * s)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) s := by
    simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
  exact (h1.comp s h2).congr_deriv (by ring)

private lemma hasDerivAt_infTimeMoment (m : ℕ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 / 2) (1 / 2)) :
    HasDerivAt (infTimeMoment m) (-2 * infTimeMoment (m + 1) s₀) s₀ := by
  set α : ℝ := (s₀ - 1 / 2) / 2; set β : ℝ := (s₀ + 1 / 2) / 2
  have hα : -1 / 2 < α := by simp only [α]; linarith [hs₀.1]
  have hβ : β < 1 / 2 := by simp only [β]; linarith [hs₀.2]
  have hαs : α < s₀ := by simp only [α]; linarith [hs₀.1]
  have hsβ : s₀ < β := by simp only [β]; linarith [hs₀.2]
  set F : ℝ → ℝ → ℝ := fun s ξ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
    (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ m
  set F' : ℝ → ℝ → ℝ := fun s ξ ↦ -2 * ((2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
    (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ (m + 1))
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun ξ ↦ 2 * domKernel α β (m + 1) ξ) (Ioo_mem_nhds hαs hsβ)
    (Eventually.of_forall fun s ↦ (measurable_infTimeG_integrand s m).aestronglyMeasurable)
    (integrable_infTimeG_kernel hs₀.1 hs₀.2)
    ((measurable_infTimeG_integrand s₀ (m + 1)).const_mul (-2)).aestronglyMeasurable
    (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ s hs
      rw [show F' s ξ = (-2 : ℝ) * ((2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
        (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ (m + 1)) from rfl,
        norm_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_kernel_mul_log_le_domKernel hs.1.le hs.2.le hξ) (by positivity))
    ((integrable_domKernel hα hβ (m + 1)).const_mul 2)
    (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ s _
      have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ)
      have heq : (fun t : ℝ ↦ F t ξ) = fun t ↦ ((2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 *
          (Real.log (2 * Real.pi * |ξ|)) ^ m) * (2 * Real.pi * |ξ|) ^ (-2 * t) := by
        ext t; simp only [F, div_eq_mul_inv, ← Real.rpow_neg hpos.le, neg_mul]; ring
      rw [heq]; refine ((hasDerivAt_kernel_rpow hξ s).const_mul _).congr_deriv ?_
      simp only [F', div_eq_mul_inv, ← Real.rpow_neg hpos.le, neg_mul, pow_succ]; ring)
  rw [show -2 * infTimeMoment (m + 1) s₀ = ∫ ξ, F' s₀ ξ by
    simp only [infTimeMoment, F', integral_const_mul]]
  exact h_res.2

theorem hasDerivAt_infTimeG {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 / 2) (1 / 2)) :
    HasDerivAt infTimeG (infTimeGDeriv s₀) s₀ := by
  have heq : infTimeG = infTimeMoment 0 :=
    funext fun s ↦ by simp only [infTimeG_def, infTimeMoment, pow_zero, mul_one]
  have hd : infTimeGDeriv s₀ = -2 * infTimeMoment 1 s₀ := by
    simp only [infTimeGDeriv_def, infTimeMoment, pow_one]
  rw [heq, hd]; exact hasDerivAt_infTimeMoment 0 hs₀

theorem infTimeG_deriv {s : ℝ} (hs : s ∈ Ioo (-1 / 2) (1 / 2)) :
    deriv infTimeG s =
      -2 * ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
        Real.log (2 * Real.pi * |ξ|) := by
  rw [(hasDerivAt_infTimeG hs).deriv, infTimeGDeriv_def]

theorem hasDerivAt_infTimeGDeriv {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 / 2) (1 / 2)) :
    HasDerivAt infTimeGDeriv (infTimeGDeriv2 s₀) s₀ := by
  have heq : infTimeGDeriv = fun s ↦ -2 * infTimeMoment 1 s :=
    funext fun s ↦ by simp only [infTimeGDeriv_def, infTimeMoment, pow_one]
  have hd : infTimeGDeriv2 s₀ = -2 * (-2 * infTimeMoment 2 s₀) := by
    simp only [infTimeGDeriv2_def, infTimeMoment]; ring
  rw [heq, hd]; exact (hasDerivAt_infTimeMoment 1 hs₀).const_mul (-2)

theorem infTimeG_deriv2 {s : ℝ} (hs : s ∈ Ioo (-1 / 2) (1 / 2)) :
    deriv (deriv infTimeG) s =
      4 * ∫ ξ : ℝ, (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s) *
        (Real.log (2 * Real.pi * |ξ|)) ^ 2 := by
  have heq : EqOn (deriv infTimeG) infTimeGDeriv (Ioo (-1 / 2) (1 / 2)) :=
    fun t ht ↦ (hasDerivAt_infTimeG ht).deriv
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq),
    (hasDerivAt_infTimeGDeriv hs).deriv, infTimeGDeriv2_def]

private lemma continuousOn_infTimeGDeriv2 :
    ContinuousOn infTimeGDeriv2 (Ioo (-1 / 2) (1 / 2)) := by
  intro s₀ hs₀; refine ContinuousAt.continuousWithinAt ?_
  set α : ℝ := (s₀ - 1 / 2) / 2; set β : ℝ := (s₀ + 1 / 2) / 2
  have hα : -1 / 2 < α := by simp only [α]; linarith [hs₀.1]
  have hβ : β < 1 / 2 := by simp only [β]; linarith [hs₀.2]
  have hαs : α < s₀ := by simp only [α]; linarith [hs₀.1]
  have hsβ : s₀ < β := by simp only [β]; linarith [hs₀.2]
  set F : ℝ → ℝ → ℝ := fun s ξ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
    (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ 2
  have h_lim : Tendsto (fun s ↦ ∫ ξ, F s ξ) (𝓝 s₀) (𝓝 (∫ ξ, F s₀ ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (domKernel α β 2)
      (Eventually.of_forall fun s ↦ (measurable_infTimeG_integrand s 2).aestronglyMeasurable)
      ?_ (integrable_domKernel hα hβ 2) ?_
    · filter_upwards [Ioo_mem_nhds hαs hsβ] with s hs
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
      exact norm_kernel_mul_log_le_domKernel hs.1.le hs.2.le hξ
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
      have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ)
      exact ((continuous_const.div (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl hpos.ne')) (fun _ ↦ (Real.rpow_pos_of_pos hpos _).ne')).mul
        continuous_const).continuousAt
  rw [show infTimeGDeriv2 = fun s ↦ 4 * ∫ ξ, F s ξ from funext infTimeGDeriv2_def]
  exact h_lim.const_mul 4

theorem contDiffOn_infTimeG_Ioo : ContDiffOn ℝ 2 infTimeG (Ioo (-1 / 2) (1 / 2)) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦ (hasDerivAt_infTimeG hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_congr (fun s hs ↦ (hasDerivAt_infTimeG hs).deriv),
    show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦ (hasDerivAt_infTimeGDeriv hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact continuousOn_infTimeGDeriv2.congr (fun s hs ↦ (hasDerivAt_infTimeGDeriv hs).deriv)

/-- `infTimeG` is $C^2$ on $[0, 1/2)$. -/
theorem contDiffOn_infTimeG : ContDiffOn ℝ 2 infTimeG (Ico 0 (1 / 2)) :=
  contDiffOn_infTimeG_Ioo.mono (Ico_subset_Ioo_left (by norm_num))

/-- Strict positivity of `infTimeGDeriv2 s` for all $s \in (-1/2, 1/2)$. -/
theorem infTimeGDeriv2_pos {s : ℝ} (hs : s ∈ Ioo (-1 / 2) (1 / 2)) : 0 < infTimeGDeriv2 s := by
  rw [infTimeGDeriv2_def]
  set f : ℝ → ℝ := fun ξ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
    (2 * Real.pi * |ξ|) ^ (2 * s) * (Real.log (2 * Real.pi * |ξ|)) ^ 2
  have hf_int : Integrable f volume := by
    simpa [f] using integrable_infTimeG_kernel (m := 2) hs.1 hs.2
  have hle_set : ∫ ξ in Ioo (1 / 16 : ℝ) (1 / 8), f ξ ≤ ∫ ξ : ℝ, f ξ :=
    setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _))
  set M : ℝ := max ((2 * Real.pi * (1 / 16)) ^ (2 * s)) ((2 * Real.pi * (1 / 8)) ^ (2 * s))
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
  have hlog_pos : 0 < -Real.log (Real.pi / 4) :=
    neg_pos.mpr (Real.log_neg (by positivity) (by linarith [Real.pi_lt_four]))
  set c : ℝ := (4 / Real.pi) ^ 2 / M * (Real.log (Real.pi / 4)) ^ 2
  have hc_pos : 0 < c := mul_pos (div_pos (sq_pos_of_pos (by positivity)) hM_pos)
    (sq_pos_iff.mpr (neg_ne_zero.mp hlog_pos.ne'))
  have hconst_le : ∫ _ in Ioo (1 / 16 : ℝ) (1 / 8), c ≤ ∫ ξ in Ioo (1 / 16 : ℝ) (1 / 8), f ξ := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn
      measurableSet_Ioo fun ξ hξ ↦ ?_
    have hξ0 : 0 < ξ := by linarith [hξ.1]
    have hlog_sq : (Real.log (Real.pi / 4)) ^ 2 ≤ (Real.log (2 * Real.pi * |ξ|)) ^ 2 := by
      rw [← neg_sq (Real.log (Real.pi / 4)), ← neg_sq (Real.log (2 * Real.pi * |ξ|))]
      refine pow_le_pow_left₀ hlog_pos.le ?_ 2
      rw [abs_of_pos hξ0, neg_le_neg_iff]
      exact Real.log_le_log (mul_pos (by positivity) hξ0) (by nlinarith [hξ.2, Real.pi_pos])
    exact mul_le_mul (kernel_div_ge_on_Ioo (by norm_num) (by norm_num) hξ)
      hlog_sq (sq_nonneg _) (by positivity)
  have hint_c : 0 < ∫ _ in Ioo (1 / 16 : ℝ) (1 / 8), c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]; positivity
  have hint_pos : 0 < ∫ ξ : ℝ, f ξ := hint_c.trans_le (hconst_le.trans hle_set)
  dsimp only [f] at hint_pos; linarith

private lemma intervalIntegrable_sq_mul_log_zero_one :
    IntervalIntegrable (fun η : ℝ ↦ η ^ 2 * Real.log η) volume 0 1 := by
  refine intervalIntegral.intervalIntegrable_log'.norm.mono_fun'
    (((continuous_pow 2).measurable.mul Real.measurable_log).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with η hη
  rw [uIoc_of_le zero_le_one] at hη
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg η)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hη.1, hη.2])

private lemma intervalIntegral_sq_mul_log_zero_one :
    ∫ η in (0 : ℝ)..1, η ^ 2 * Real.log η = -1 / 9 := by
  set F : ℝ → ℝ := fun η ↦ η ^ 3 * Real.log η / 3 - η ^ 3 / 9
  have hderiv : ∀ η ∈ Ioo (0 : ℝ) 1, HasDerivAt F (η ^ 2 * Real.log η) η := fun η hη ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * η ^ 2) η := by simpa using hasDerivAt_pow 3 η
    refine (((hpow.mul (Real.hasDerivAt_log hη.1.ne')).div_const 3).sub
      (hpow.div_const 9)).congr_deriv ?_
    field_simp [hη.1.ne']; ring
  have ht0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1' : Tendsto (fun η : ℝ ↦ η ^ 3 * Real.log η / 3) (𝓝[>] 0) (𝓝 0) := by
      have hdiv := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 3)).div_const 3
      simp only [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η _
      rw [show η ^ (3 : ℝ) = η ^ 3 from Real.rpow_natCast η 3]; ring
    have h2 : Tendsto (fun η : ℝ ↦ η ^ 3 / 9) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun η : ℝ ↦ η ^ 3 / 9) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using h1'.sub h2
  have ht1 : Tendsto F (𝓝[<] 1) (𝓝 (-1 / 9)) := by
    have hc : ContinuousAt F 1 :=
      (((continuous_pow 3).continuousAt.mul (Real.continuousAt_log one_ne_zero)).div_const 3).sub
        (by fun_prop)
    exact (by simp [F]; norm_num : F 1 = -1 / 9) ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    intervalIntegrable_sq_mul_log_zero_one ht0 ht1]

private lemma integral_log_div_sq_Ioi_one :
    IntegrableOn (fun η : ℝ ↦ Real.log η / η ^ 2) (Ioi 1) volume ∧
      ∫ η in Ioi (1 : ℝ), Real.log η / η ^ 2 = 1 := by
  have hint : IntegrableOn (fun η : ℝ ↦ Real.log η / η ^ 2) (Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
      zero_lt_one).const_mul 2).mono'
      ((Real.measurable_log.div (continuous_pow 2).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη1 : 1 < η)
    have hη0 : 0 < η := zero_lt_one.trans hη1
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hη1.le) (sq_nonneg η))]
    have hlog : Real.log η ≤ 2 * η ^ (1 / 2 : ℝ) := by
      have hpow : Real.log (η ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log η := Real.log_rpow hη0 _
      linarith [(Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hη0 (1 / 2 : ℝ))).trans
        (sub_le_self _ zero_le_one)]
    calc Real.log η / η ^ 2 ≤ (2 * η ^ (1 / 2 : ℝ)) / η ^ 2 := by gcongr
      _ = 2 * (η ^ (1 / 2 : ℝ) * η ^ (-2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hη0.le, Real.rpow_two]; ring
      _ = 2 * η ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add hη0, show (1 / 2 : ℝ) + (-2 : ℝ) = -3 / 2 by norm_num]
  set G : ℝ → ℝ := fun η ↦ -(Real.log η + 1) / η
  have hderiv : ∀ η ∈ Ici (1 : ℝ), HasDerivAt G (Real.log η / η ^ 2) η := fun η hη ↦ by
    have hη0 : η ≠ 0 := (zero_lt_one.trans_le hη).ne'
    refine (((Real.hasDerivAt_log hη0).add_const 1).neg.div (hasDerivAt_id η) hη0).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; field_simp [hη0]; ring
  have ht : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ -(Real.log η / (1 * η + 0))) atTop (𝓝 0) := by
      simpa only [pow_one, neg_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).neg
    have hsub := h1.sub tendsto_inv_atTop_zero; simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with η _
    simp only [G, one_mul, add_zero]; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint ht
  rw [(by simp [G] : G 1 = -1), zero_sub, neg_neg] at hftc
  exact ⟨hint, hftc⟩

private lemma integral_sin_sq_div_sq_mul_log_neg :
    ∫ η in Ioi (0 : ℝ), (Real.sin η ^ 2 / η ^ 2) * Real.log η < 0 := by
  set f : ℝ → ℝ := fun η ↦ (Real.sin η ^ 2 / η ^ 2) * Real.log η
  have hm_f : Measurable f :=
    ((Real.continuous_sin.pow 2).measurable.div (continuous_pow 2).measurable).mul
      Real.measurable_log
  have hf_int01 : IntegrableOn f (Ioc 0 1) volume := by
    refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.norm.mono'
      hm_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    rw [Real.norm_eq_abs, abs_mul]
    have hsq : |Real.sin η ^ 2 / η ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_le_one (sq_pos_of_pos hη.1)]
      exact Real.sin_sq_le_sq
    exact mul_le_of_le_one_left (abs_nonneg _) hsq
  have hf_int1inf : IntegrableOn f (Ioi 1) volume := by
    refine integral_log_div_sq_Ioi_one.1.mono' hm_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη1 : 1 < η)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.log_nonneg hη1.le))]
    have hsq : Real.sin η ^ 2 ≤ 1 := Real.sin_sq_le_one η
    calc Real.sin η ^ 2 / η ^ 2 * Real.log η ≤ (1 / η ^ 2) * Real.log η := by
          gcongr; exact Real.log_nonneg hη1.le
      _ = Real.log η / η ^ 2 := by ring
  have hsplit : ∫ η in Ioi (0 : ℝ), f η = (∫ η in Ioc 0 1, f η) + ∫ η in Ioi 1, f η := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int01 hf_int1inf]
  have hbound01 : ∫ η in Ioc 0 1, f η ≤ -26 / 27 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    set g : ℝ → ℝ := fun η ↦ Real.log η - (1 / 3 : ℝ) * (η ^ 2 * Real.log η)
    have hg_int : IntervalIntegrable g volume 0 1 := intervalIntegral.intervalIntegrable_log'.sub
      (intervalIntegrable_sq_mul_log_zero_one.const_mul (1 / 3 : ℝ))
    have hfg : ∫ η in (0 : ℝ)..1, f η ≤ ∫ η in (0 : ℝ)..1, g η := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hf_int01) hg_int
        fun η hη ↦ ?_
      have hlb : 1 - η ^ 2 / 6 ≤ Real.sin η / η := by
        rw [le_div_iff₀ hη.1]; linarith [Real.sin_ge_sub_cube hη.1.le]
      have hsq_lb : 1 - η ^ 2 / 3 ≤ Real.sin η ^ 2 / η ^ 2 := by
        have hpow := pow_le_pow_left₀ (by nlinarith [hη.1, hη.2]) hlb 2; rw [div_pow] at hpow
        exact (by nlinarith [sq_nonneg (η ^ 2)] : 1 - η ^ 2 / 3 ≤ (1 - η ^ 2 / 6) ^ 2).trans hpow
      have hlog_np : Real.log η ≤ 0 := Real.log_nonpos hη.1.le hη.2.le
      calc f η ≤ (1 - η ^ 2 / 3) * Real.log η := by nlinarith
        _ = g η := by simp only [g]; ring
    have hg_val : ∫ η in (0 : ℝ)..1, g η = -26 / 27 := by
      rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log'
          (intervalIntegrable_sq_mul_log_zero_one.const_mul (1 / 3 : ℝ)),
        intervalIntegral.integral_const_mul, integral_log, intervalIntegral_sq_mul_log_zero_one]
      simp; norm_num
    exact hfg.trans_eq hg_val
  have hbound1inf : ∫ η in Ioi 1, f η < 26 / 27 := by
    have hlog2 := integral_log_div_sq_Ioi_one
    set D : ℝ → ℝ := fun η ↦ Real.log η / η ^ 2 - f η
    have hD_int : IntegrableOn D (Ioi 1) volume := hlog2.1.sub hf_int1inf
    have hD_nn : ∀ᵐ η ∂(volume.restrict (Ioi 1)), 0 ≤ D η := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with η (hη1 : 1 < η)
      have hsq : Real.sin η ^ 2 ≤ 1 := Real.sin_sq_le_one η
      have hle : Real.sin η ^ 2 / η ^ 2 * Real.log η ≤ Real.log η / η ^ 2 := by
        calc Real.sin η ^ 2 / η ^ 2 * Real.log η ≤ (1 / η ^ 2) * Real.log η := by
              gcongr; exact Real.log_nonneg hη1.le
          _ = Real.log η / η ^ 2 := by ring
      exact sub_nonneg.mpr hle
    set a₀ : ℝ := 5 * Real.pi / 6; set b₀ : ℝ := 7 * Real.pi / 6
    have ha₀_gt1 : 1 < a₀ := by simp only [a₀]; linarith [Real.pi_gt_three]
    have hsub_ioc : Ioc a₀ b₀ ⊆ Ioi 1 := fun _ hη ↦ ha₀_gt1.trans hη.1
    set c : ℝ := (3 / 4 : ℝ) * 0.6931471803 / (3.675 ^ 2)
    have hconst_le : ∫ _ in Ioc a₀ b₀, c ≤ ∫ η in Ioc a₀ b₀, D η := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hD_int.mono_set hsub_ioc)
        measurableSet_Ioc fun η hη ↦ ?_
      have hsin_sq : Real.sin η ^ 2 ≤ 1 / 4 := by
        set t : ℝ := η - Real.pi
        rw [show Real.sin η = -Real.sin t by
          rw [show η = t + Real.pi by simp [t], Real.sin_add_pi], neg_sq]
        have hmono := Real.strictMonoOn_sin.monotoneOn
        have hpi6 : Real.pi / 6 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
        have ht_ge : -(Real.pi / 6) ≤ t := by simp only [t, a₀] at *; linarith [hη.1]
        have ht_le : t ≤ Real.pi / 6 := by simp only [t, b₀] at *; linarith [hη.2]
        have ht_mem : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, ht_le.trans hpi6⟩
        have h1 : Real.sin t ≤ 1 / 2 :=
          (hmono ht_mem ⟨by linarith [Real.pi_pos], hpi6⟩ ht_le).trans_eq Real.sin_pi_div_six
        have h2 : -(1 / 2 : ℝ) ≤ Real.sin t :=
          (by rw [Real.sin_neg, Real.sin_pi_div_six] :
            -(1 / 2 : ℝ) = Real.sin (-(Real.pi / 6))).trans_le
            (hmono ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht_mem ht_ge)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨h2, h1⟩) 2).trans_eq (by norm_num)
      have hlog_ge : (0.6931471803 : ℝ) ≤ Real.log η := by
        have := Real.pi_gt_d2
        exact Real.log_two_gt_d9.le.trans
          (Real.log_le_log (by norm_num) (by simp only [a₀] at *; linarith [hη.1]))
      have hη_pos : 0 < η := by linarith [ha₀_gt1.trans hη.1]
      have hη_sq_le : η ^ 2 ≤ 3.675 ^ 2 := by
        have := Real.pi_lt_d2
        exact pow_le_pow_left₀ hη_pos.le (by simp only [b₀] at *; linarith [hη.2]) 2
      have hfac1 : (3 / 4 : ℝ) ≤ 1 - Real.sin η ^ 2 := by linarith
      have hfac2 : (0.6931471803 : ℝ) / (3.675 ^ 2) ≤ Real.log η / η ^ 2 :=
        div_le_div₀ (by linarith) hlog_ge (sq_pos_of_pos hη_pos) hη_sq_le
      rw [show D η = (1 - Real.sin η ^ 2) * (Real.log η / η ^ 2) by simp only [D, f]; ring]
      exact (mul_le_mul hfac1 hfac2 (by positivity) (by linarith)).trans_eq'
        (by simp only [c]; ring)
    have hvol_ioc : 1 ≤ volume.real (Ioc a₀ b₀) := by
      rw [Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by simp [a₀, b₀]; linarith [Real.pi_pos])]
      simp only [a₀, b₀]; linarith [Real.pi_gt_d2]
    have hint_c : 1 / 27 < ∫ _ in Ioc a₀ b₀, c := by
      rw [setIntegral_const, smul_eq_mul]
      calc (1 / 27 : ℝ) = 1 * (1 / 27) := (one_mul _).symm
        _ < volume.real (Ioc a₀ b₀) * c :=
            mul_lt_mul' hvol_ioc (by simp only [c]; norm_num) (by norm_num) (by linarith)
    have hD_gt : 1 / 27 < ∫ η in Ioi 1, D η := hint_c.trans_le
      (hconst_le.trans (setIntegral_mono_set hD_int hD_nn hsub_ioc.eventuallySubset))
    linarith [integral_sub hlog2.1 hf_int1inf, hlog2.2]
  linarith

/-- Strict positivity of $g'(0)$ (`\eqref{lmrecSSaew}`). -/
theorem infTimeGDeriv_zero_pos : 0 < infTimeGDeriv 0 := by
  rw [infTimeGDeriv_def]
  set h : ℝ → ℝ := fun ξ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 * Real.log (2 * Real.pi * |ξ|)
  rw [show (fun ξ : ℝ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 /
      (2 * Real.pi * |ξ|) ^ (2 * (0 : ℝ)) * Real.log (2 * Real.pi * |ξ|)) = h by ext ξ; simp [h]]
  have hh_int : Integrable h volume := by
    simpa [h] using integrable_infTimeG_kernel (m := 1) (s := 0) (by norm_num) (by norm_num)
  have hsplit : ∫ ξ : ℝ, h ξ = (∫ ξ in Ioi 0, h ξ) + ∫ ξ in Iic 0, h ξ := by
    rw [show (Iic (0 : ℝ)) = (Ioi 0)ᶜ by ext x; simp]
    exact (integral_add_compl measurableSet_Ioi hh_int).symm
  have hiic : ∫ ξ in Iic (0 : ℝ), h ξ = ∫ ξ in Ioi 0, h ξ := by
    have heq' : ∫ ξ in Iic (0 : ℝ), h (-ξ) = ∫ ξ in Iic (0 : ℝ), h ξ :=
      setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ by simp [h, Real.sinc_neg, abs_neg]
    rw [← heq', integral_comp_neg_Iic (0 : ℝ) h, neg_zero]
  have hcov : ∫ ξ in Ioi (0 : ℝ), h ξ =
      (2 * Real.pi)⁻¹ * 4 * ∫ η in Ioi (0 : ℝ), (Real.sin η ^ 2 / η ^ 2) * Real.log η := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hind : (Ioi (0 : ℝ)).indicator h = fun ξ ↦ ((Ioi (0 : ℝ)).indicator
        (fun η : ℝ ↦ 4 * ((Real.sin η ^ 2 / η ^ 2) * Real.log η))) (2 * Real.pi * ξ) := by
      ext ξ; by_cases hξ : 0 < ξ
      · have hη : 0 < 2 * Real.pi * ξ := mul_pos h2pi hξ
        simp only [mem_Ioi, hξ, indicator_of_mem, hη, h]
        rw [abs_of_pos hξ, Real.sinc_of_ne_zero hη.ne', mul_pow, div_pow]; ring
      · have hη : ¬ (0 < 2 * Real.pi * ξ) := fun hp ↦ hξ (pos_of_mul_pos_right hp h2pi.le)
        simp [hξ, hη]
    rw [← integral_indicator measurableSet_Ioi, hind,
      Measure.integral_comp_mul_left ((Ioi (0 : ℝ)).indicator
        (fun η : ℝ ↦ 4 * ((Real.sin η ^ 2 / η ^ 2) * Real.log η))) (2 * Real.pi),
      smul_eq_mul, abs_of_pos (inv_pos.mpr h2pi), integral_indicator measurableSet_Ioi,
      integral_const_mul]; ring
  rw [hsplit, hiic, hcov]
  have hneg_int := integral_sin_sq_div_sq_mul_log_neg
  have hfac : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  nlinarith

/-- Strict positivity of $g'(s)$ for all $s \in [0, 1/2)$. -/
theorem infTimeGDeriv_pos {s : ℝ} (hs : s ∈ Ico 0 (1 / 2)) : 0 < infTimeGDeriv s := by
  have hmono : StrictMonoOn infTimeGDeriv (Ioo (-1 / 2) (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 / 2) (1 / 2))
      (fun t ht ↦ (hasDerivAt_infTimeGDeriv ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hasDerivAt_infTimeGDeriv ht).deriv]; exact infTimeGDeriv2_pos ht
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · exact infTimeGDeriv_zero_pos
  · exact infTimeGDeriv_zero_pos.trans (hmono (by norm_num) (Ico_subset_Ioo_left (by norm_num) hs)
      hpos)

/-- The threshold exponent function $f(s) = -\frac{g'(s)}{2 g(s)}$ (`\eqref{JINFCONF-234}`). -/
def infTimeF (s : ℝ) : ℝ := -infTimeGDeriv s / (2 * infTimeG s)

/-- Definitional unfolding of `infTimeF`. -/
theorem infTimeF_def (s : ℝ) : infTimeF s = -infTimeGDeriv s / (2 * infTimeG s) := by
  unfold infTimeF; rfl

theorem infTimeF_neg {s : ℝ} (hs : s ∈ Ico 0 (1 / 2)) : infTimeF s < 0 := by
  rw [infTimeF_def]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (infTimeGDeriv_pos hs))
    (by linarith [infTimeG_pos (by linarith [hs.1] : -1 / 2 < s) hs.2])

theorem continuousOn_infTimeF : ContinuousOn infTimeF (Ico 0 (1 / 2)) := by
  refine ContinuousOn.congr ?_ (fun s _ ↦ infTimeF_def s)
  have h1 : ContinuousOn infTimeGDeriv (Ico 0 (1 / 2)) := fun s hs ↦
    (hasDerivAt_infTimeGDeriv
      (Ico_subset_Ioo_left (by norm_num) hs)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn infTimeG (Ico 0 (1 / 2)) := fun s hs ↦
    (hasDerivAt_infTimeG (Ico_subset_Ioo_left (by norm_num) hs)).continuousAt.continuousWithinAt
  refine h1.neg.div (continuousOn_const.mul h2) fun s hs ↦ ?_
  linarith [infTimeG_pos (by linarith [hs.1] : -1 / 2 < s) hs.2]

/-- Divergence $g(\sigma) \to +\infty$ as $\sigma \nearrow 1/2$ (Appendix B, line 1430). -/
theorem tendsto_infTimeG_nhdsLT : Tendsto infTimeG (𝓝[<] (1 / 2)) atTop := by
  have hlb : ∀ s ∈ Ico (0 : ℝ) (1 / 2), (2 / Real.pi ^ 3) / (1 - 2 * s) ≤ infTimeG s := by
    intro s hs; rw [infTimeG_def]
    set f : ℝ → ℝ := fun ξ ↦ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 / (2 * Real.pi * |ξ|) ^ (2 * s)
    have hf_int : Integrable f volume := by
      simpa [f] using integrable_infTimeG_kernel (m := 0) (by linarith [hs.1]) hs.2
    have hle_set : ∫ ξ in Ioo (0 : ℝ) (1 / 4), f ξ ≤ ∫ ξ : ℝ, f ξ := setIntegral_le_integral
      hf_int (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    set c₀ : ℝ := (4 / Real.pi) ^ 2 * (2 * Real.pi)⁻¹
    have hpow_int : IntegrableOn (fun ξ : ℝ ↦ c₀ * ξ ^ (-2 * s)) (Ioo (0 : ℝ) (1 / 4)) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 4)).mpr
        (by linarith [hs.2])).const_mul c₀
    have hmono_int : ∫ ξ in Ioo (0 : ℝ) (1 / 4), c₀ * ξ ^ (-2 * s) ≤
        ∫ ξ in Ioo (0 : ℝ) (1 / 4), f ξ := by
      refine setIntegral_mono_on hpow_int hf_int.integrableOn measurableSet_Ioo fun ξ hξ ↦ ?_
      have hξ0 : 0 < ξ := hξ.1; have hnum := sq_two_sinc_ge hξ0 hξ.2.le
      have h2pi_pow : (2 * Real.pi)⁻¹ ≤ (2 * Real.pi) ^ (-2 * s) :=
        (Real.rpow_neg_one (2 * Real.pi)).symm ▸
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith [hs.2])
      have hden_inv : (2 * Real.pi * |ξ|) ^ (-2 * s) =
          (2 * Real.pi) ^ (-2 * s) * ξ ^ (-2 * s) := by
        rw [abs_of_pos hξ0, Real.mul_rpow (by positivity) hξ0.le]
      have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ0.ne')
      calc c₀ * ξ ^ (-2 * s) = (4 / Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ * ξ ^ (-2 * s)) := by
            simp only [c₀]; ring
        _ ≤ (2 * Real.sinc (2 * Real.pi * ξ)) ^ 2 *
              ((2 * Real.pi) ^ (-2 * s) * ξ ^ (-2 * s)) := by gcongr
        _ = f ξ := by
            simp only [f, div_eq_mul_inv, ← Real.rpow_neg hpos.le]; rw [← hden_inv, neg_mul]
    have hval : ∫ ξ in Ioo (0 : ℝ) (1 / 4), c₀ * ξ ^ (-2 * s) =
        c₀ * ((1 / 4 : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith [hs.2] : -1 < -2 * s)),
        Real.zero_rpow (by linarith [hs.2]), sub_zero, show -2 * s + 1 = 1 - 2 * s by ring]
    have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 - 2 * s) :=
      (Real.rpow_one (1 / 4 : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hs.1]))
    have h12s : 0 < 1 - 2 * s := by linarith [hs.2]
    have hc_eq : c₀ * (1 / 4 : ℝ) = 2 / Real.pi ^ 3 := by
      simp only [c₀]; field_simp [Real.pi_ne_zero]; ring
    calc (2 / Real.pi ^ 3) / (1 - 2 * s)
        = c₀ * ((1 / 4 : ℝ) / (1 - 2 * s)) := by rw [← hc_eq]; ring
      _ ≤ c₀ * ((1 / 4 : ℝ) ^ (1 - 2 * s) / (1 - 2 * s)) := by gcongr
      _ ≤ infTimeG s := (hval ▸ hmono_int).trans hle_set
  have hlin : Tendsto (fun s : ℝ ↦ 1 - 2 * s) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ ↦ 1 - 2 * s) (1 / 2) := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1 / 2)
      exact sub_pos.mpr (by linarith)
  have hblow : Tendsto (fun s : ℝ ↦ (2 / Real.pi ^ 3) / (1 - 2 * s)) (𝓝[<] (1 / 2)) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp hlin).const_mul_atTop
      (by positivity : (0 : ℝ) < 2 / Real.pi ^ 3)).congr (fun s ↦ by simp [div_eq_mul_inv])
  have hev : ∀ᶠ s in 𝓝[<] (1 / 2), (2 / Real.pi ^ 3) / (1 - 2 * s) ≤ infTimeG s := by
    have hmem : Ico (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2) := by
      rw [show Ico (0 : ℝ) (1 / 2) = Iio (1 / 2) ∩ Ici 0 by ext x; simp [and_comm]]
      exact inter_mem_nhdsWithin (Iio (1 / 2)) (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hmem] with s hs using hlb s hs
  exact tendsto_atTop_mono' _ hev hblow

end InfTimeGCalculus

/-! ### Corollary 3.4: Large-Dilation Monotonicity and Sharp Small-Dilation Threshold -/

section Corollary34

/-- The sharp small-dilation threshold (`\eqref{223BIS}`):
$$r_{\sigma, \Omega} = \frac{\exp\bigl(\inf_{s \in (0, \sigma)} f(s)\bigr)}{|\Omega| / 2}.$$ -/
def sharpThreshold (Ω : Set (EuclideanSpace ℝ (Fin 1))) (σ : ℝ) : ℝ :=
  Real.exp (sInf (infTimeF '' Ioo 0 σ)) / (volume.real Ω / 2)

/-- Definitional unfolding of `sharpThreshold`. -/
theorem sharpThreshold_def (Ω : Set (EuclideanSpace ℝ (Fin 1))) (σ : ℝ) :
    sharpThreshold Ω σ = Real.exp (sInf (infTimeF '' Ioo 0 σ)) / (volume.real Ω / 2) := by
  unfold sharpThreshold; rfl

theorem sharpThreshold_pos {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩb : Bornology.IsBounded Ω) (hΩpos : 0 < volume Ω) {σ : ℝ} :
    0 < sharpThreshold Ω σ := by
  rw [sharpThreshold_def]
  exact div_pos (Real.exp_pos _)
    (half_pos (ENNReal.toReal_pos hΩpos.ne' (volume_ne_top_of_bounded hΩb)))

private lemma bddBelow_infTimeF_Ioo {σ : ℝ} (hσ : σ ∈ Ioo 0 (1 / 2)) :
    BddBelow (infTimeF '' Ioo 0 σ) :=
  ((isCompact_Icc.image_of_continuousOn
    (continuousOn_infTimeF.mono (Icc_subset_Ico_right hσ.2))).bddBelow).mono
    (image_mono Ioo_subset_Icc_self)

private lemma hasDerivAt_infTimeEfficiency {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hΩpos : 0 < volume Ω) {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (-1 / 2) (1 / 2)) :
    HasDerivAt (infTimeEfficiency Ω r) (2 * (volume.real Ω / 2) ^ (1 + 2 * s) * r ^ (2 * s - 1) *
      infTimeG s * (Real.log (volume.real Ω / 2 * r) - infTimeF s)) s := by
  set R : ℝ := volume.real Ω / 2
  have hRpos : 0 < R := half_pos (ENNReal.toReal_pos hΩpos.ne' (volume_ne_top_of_bounded hΩb))
  have hgpos : 0 < infTimeG s := infTimeG_pos hs.1 hs.2
  have heq : infTimeEfficiency Ω r = fun t ↦ R * r⁻¹ * ((R * r) ^ (2 * t) * infTimeG t) := by
    ext t; rw [infTimeEfficiency_eq_scaling hΩm hΩb hΩc hΩpos r t, Real.rpow_add hRpos,
      Real.rpow_one, Real.rpow_sub hr, Real.rpow_one, Real.mul_rpow hRpos.le hr.le]; ring
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ (R * r) ^ (2 * t))
      ((R * r) ^ (2 * s) * Real.log (R * r) * 2) s := by
    have hd := (Real.hasStrictDerivAt_const_rpow (mul_pos hRpos hr) (2 * s)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact hd.comp s hlin
  refine ((h1.mul (hasDerivAt_infTimeG hs)).const_mul (R * r⁻¹)).congr_deriv ?_
  rw [infTimeF_def, Real.rpow_add hRpos, Real.rpow_one, Real.rpow_sub hr, Real.rpow_one,
    Real.mul_rpow hRpos.le hr.le]
  field_simp [hgpos.ne']; ring

/-- **Corollary 3.4, `\eqref{hbcyevco87tb}`**: For any bounded convex measurable
$\Omega \subset \mathbb{R}^1$ with $|\Omega| > 0$, there exists $r_\Omega > 0$ such that
$\mathcal{J}_\infty^\Omega(r, \cdot)$ is strictly increasing on $(0, 1/2)$ for all
$r > r_\Omega$. -/
theorem exists_strictMonoOn_infTimeEfficiency {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hΩpos : 0 < volume Ω) :
    ∃ rΩ > 0, ∀ r > rΩ, StrictMonoOn (infTimeEfficiency Ω r) (Ioo 0 (1 / 2)) := by
  set R : ℝ := volume.real Ω / 2
  have hRpos : 0 < R := half_pos (ENNReal.toReal_pos hΩpos.ne' (volume_ne_top_of_bounded hΩb))
  set M : ℝ := sSup (infTimeF '' Ioo 0 (1 / 2))
  have hbdd : BddAbove (infTimeF '' Ioo 0 (1 / 2)) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (infTimeF_neg (Ioo_subset_Ico_self hs)).le⟩
  refine ⟨Real.exp M / R, div_pos (Real.exp_pos M) hRpos, fun r hr ↦ ?_⟩
  have hrpos : 0 < r := lt_trans (div_pos (Real.exp_pos M) hRpos) hr
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / 2))
    (fun s hs ↦ (hasDerivAt_infTimeEfficiency hΩm hΩb hΩc hΩpos hrpos
      (Ioo_subset_Ioo_left (by norm_num) hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  have hs' : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Ioo_left (by norm_num) hs
  rw [(hasDerivAt_infTimeEfficiency hΩm hΩb hΩc hΩpos hrpos hs').deriv]
  have hlog_gt : M < Real.log (R * r) := by
    rw [Real.lt_log_iff_exp_lt (mul_pos hRpos hrpos)]
    rw [gt_iff_lt, div_lt_iff₀ hRpos, mul_comm r R] at hr; exact hr
  have hf_le : infTimeF s ≤ M := le_csSup hbdd ⟨s, hs, rfl⟩
  have hg : 0 < infTimeG s := infTimeG_pos hs'.1 hs'.2
  exact mul_pos (by positivity) (by linarith)

/-- **Corollary 3.4, `\eqref{ukybgiygiy}`**: As $\sigma \nearrow 1/2$, the sharp threshold
satisfies $\lim_{\sigma \nearrow 1/2} r_{\sigma, \Omega} = 0$. -/
theorem tendsto_sharpThreshold {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩb : Bornology.IsBounded Ω) (hΩpos : 0 < volume Ω) :
    Tendsto (sharpThreshold Ω) (𝓝[<] (1 / 2)) (𝓝 0) := by
  set R : ℝ := volume.real Ω / 2
  have hm_le : ∀ σ ∈ Ioo (0 : ℝ) (1 / 2),
      sInf (infTimeF '' Ioo 0 σ) ≤ Real.log (infTimeG 0) - Real.log (infTimeG σ) := by
    intro σ hσ; set m : ℝ := sInf (infTimeF '' Ioo 0 σ)
    have hbdd := bddBelow_infTimeF_Ioo hσ
    have hm_nonpos : m ≤ 0 :=
      (csInf_le hbdd ⟨σ / 2, ⟨half_pos hσ.1, half_lt_self hσ.1⟩, rfl⟩).trans
        (infTimeF_neg ⟨(half_pos hσ.1).le, (half_lt_self hσ.1).trans hσ.2⟩).le
    have hint_int : IntervalIntegrable infTimeF volume 0 σ :=
      (continuousOn_infTimeF.mono (Icc_subset_Ico_right hσ.2)).intervalIntegrable_of_Icc hσ.1.le
    have hint_f : ∫ s in (0 : ℝ)..σ, infTimeF s =
        -(1 / 2 : ℝ) * (Real.log (infTimeG σ) - Real.log (infTimeG 0)) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) σ,
          HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * Real.log (infTimeG t)) (infTimeF s) s := by
        intro s hs; rw [uIcc_of_le hσ.1.le] at hs
        have hs' : s ∈ Ico (0 : ℝ) (1 / 2) := Icc_subset_Ico_right hσ.2 hs
        refine (((hasDerivAt_infTimeG (Ico_subset_Ioo_left (by norm_num) hs')).log
          (infTimeG_pos (by linarith [hs'.1]) hs'.2).ne').const_mul
          (-(1 / 2 : ℝ))).congr_deriv ?_
        rw [infTimeF_def]; ring
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_int]
    have hint_lb : σ * m ≤ ∫ s in (0 : ℝ)..σ, infTimeF s := by
      rw [← show ∫ _ in (0 : ℝ)..σ, m = σ * m by simp]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hσ.1.le intervalIntegrable_const hint_int
        fun s hs ↦ csInf_le hbdd ⟨s, hs, rfl⟩
    have hhalf := mul_le_mul_of_nonpos_right hσ.2.le hm_nonpos; linarith
  have hm_tendsto : Tendsto (fun σ ↦ sInf (infTimeF '' Ioo 0 σ)) (𝓝[<] (1 / 2)) atBot := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_infTimeG_nhdsLT
    have hdiff_bot : Tendsto (fun σ ↦ Real.log (infTimeG 0) - Real.log (infTimeG σ))
        (𝓝[<] (1 / 2)) atBot := by
      rw [tendsto_atBot]; intro b
      refine (tendsto_atTop.mp hlog_top (Real.log (infTimeG 0) - b)).mono fun σ hσ ↦ ?_
      dsimp only [Function.comp_apply] at hσ; linarith
    have hev : ∀ᶠ σ in 𝓝[<] (1 / 2),
        sInf (infTimeF '' Ioo 0 σ) ≤ Real.log (infTimeG 0) - Real.log (infTimeG σ) := by
      have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2) := by
        rw [show Ioo (0 : ℝ) (1 / 2) = Iio (1 / 2) ∩ Ioi 0 by ext x; simp [and_comm]]
        exact inter_mem_nhdsWithin (Iio (1 / 2)) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hmem] with σ hσ using hm_le σ hσ
    exact tendsto_atBot_mono' _ hev hdiff_bot
  have htop : Tendsto (fun σ ↦ Real.exp (sInf (infTimeF '' Ioo 0 σ)) / R) (𝓝[<] (1 / 2)) (𝓝 0) :=
    by simpa using (Real.tendsto_exp_atBot.comp hm_tendsto).div_const R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun _ ↦ (sharpThreshold_pos hΩb hΩpos).le)
    (Eventually.of_forall fun σ ↦ (sharpThreshold_def Ω σ).le)

/-- **Corollary 3.4, `\eqref{uytvuytvuytvfruytf}`**: For any bounded convex measurable
$\Omega \subset \mathbb{R}^1$ with $|\Omega| > 0$, any $\sigma \in (0, 1/2)$, and any
$r \in (0, r_{\sigma, \Omega})$, the functional $\mathcal{J}_\infty^\Omega(r, \cdot)$ is strictly
decreasing on $(0, \sigma)$. -/
theorem strictAntiOn_infTimeEfficiency_of_lt_threshold
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω)
    {σ r : ℝ} (hσ : σ ∈ Ioo 0 (1 / 2)) (hr : r ∈ Ioo 0 (sharpThreshold Ω σ)) :
    StrictAntiOn (infTimeEfficiency Ω r) (Ioo 0 σ) := by
  set R : ℝ := volume.real Ω / 2
  have hRpos : 0 < R := half_pos (ENNReal.toReal_pos hΩpos.ne' (volume_ne_top_of_bounded hΩb))
  have hbdd := bddBelow_infTimeF_Ioo hσ
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 σ)
    (fun s hs ↦ (hasDerivAt_infTimeEfficiency hΩm hΩb hΩc hΩpos hr.1
      ⟨by linarith [hs.1], hs.2.trans hσ.2⟩).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  have hs' : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs.1], hs.2.trans hσ.2⟩
  rw [(hasDerivAt_infTimeEfficiency hΩm hΩb hΩc hΩpos hr.1 hs').deriv]
  have hlog_lt : Real.log (R * r) < sInf (infTimeF '' Ioo 0 σ) := by
    rw [Real.log_lt_iff_lt_exp (mul_pos hRpos hr.1), mul_comm R r, ← lt_div_iff₀ hRpos]
    simpa [sharpThreshold_def, R] using hr.2
  have hm_le : sInf (infTimeF '' Ioo 0 σ) ≤ infTimeF s := csInf_le hbdd ⟨s, hs, rfl⟩
  have hrpos : 0 < r := hr.1; have hg : 0 < infTimeG s := infTimeG_pos hs'.1 hs'.2
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **Corollary 3.4, `\eqref{uytvuytvuytvfruytf2}`**: For any bounded convex measurable
$\Omega \subset \mathbb{R}^1$ with $|\Omega| > 0$, any $\sigma \in (0, 1/2)$, and any
$r > r_{\sigma, \Omega}$, the functional $\mathcal{J}_\infty^\Omega(r, \cdot)$ is not decreasing
on $(0, \sigma)$. -/
theorem not_antitoneOn_infTimeEfficiency_of_gt_threshold
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩm : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω)
    {σ r : ℝ} (hσ : σ ∈ Ioo 0 (1 / 2)) (hr : sharpThreshold Ω σ < r) :
    ¬ AntitoneOn (infTimeEfficiency Ω r) (Ioo 0 σ) := by
  intro hanti
  set R : ℝ := volume.real Ω / 2
  have hRpos : 0 < R := half_pos (ENNReal.toReal_pos hΩpos.ne' (volume_ne_top_of_bounded hΩb))
  have hrpos : 0 < r := (sharpThreshold_pos hΩb hΩpos).trans hr
  have hlog_gt : sInf (infTimeF '' Ioo 0 σ) < Real.log (R * r) := by
    rw [Real.lt_log_iff_exp_lt (mul_pos hRpos hrpos), mul_comm R r, ← div_lt_iff₀ hRpos]
    simpa [sharpThreshold_def, R] using hr
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hfs₀⟩ := (csInf_lt_iff (bddBelow_infTimeF_Ioo hσ)
    ⟨infTimeF (σ / 2), σ / 2, ⟨half_pos hσ.1, half_lt_self hσ.1⟩, rfl⟩).mp hlog_gt
  have hs₀' : s₀ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs₀.1], hs₀.2.trans hσ.2⟩
  have hg : 0 < infTimeG s₀ := infTimeG_pos hs₀'.1 hs₀'.2
  have hpos_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < h⁻¹ • (infTimeEfficiency Ω r (s₀ + h) - infTimeEfficiency Ω r s₀) :=
    (hasDerivAt_infTimeEfficiency hΩm hΩb hΩc hΩpos hrpos hs₀').tendsto_slope_zero_right
      |>.eventually (Ioi_mem_nhds (mul_pos (by positivity) (sub_pos.mpr hfs₀)))
  have hmem_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), s₀ + h ∈ Ioo 0 σ := by
    filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (sub_pos.mpr hs₀.2))] with h hh
    have hh1 : 0 < h := hh.1; have hh2 : h < σ - s₀ := hh.2
    exact ⟨by linarith [hs₀.1], by linarith⟩
  obtain ⟨h, ⟨hhslope, hhmem⟩, hhpos⟩ :=
    ((hpos_ev.and hmem_ev).and (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h)).exists
  rw [smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hhpos), sub_pos] at hhslope
  have hle := hanti hs₀ hhmem (by linarith : s₀ ≤ s₀ + h); linarith

end Corollary34

end Papers.arxiv_2508_13487
