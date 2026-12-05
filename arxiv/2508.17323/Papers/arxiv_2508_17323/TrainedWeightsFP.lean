module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.TrainedWeightsEvolution

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2508_17323.FixedWeightsFP

/-!
# Zero-Feedback Failure and Large-Degree Frequency Principle Asymptotics (Section 4.4)

Formalizes Corollary 4.2 (`\label{thm:fp-fails-trainedweights}`) and Remarks 4–5 from
Section 4.4 of `arXiv:2508.17323v1` (*Is the Frequency Principle always valid?* by Qijia Zhai):
1. **Zero-feedback immediate Frequency Principle failure (Corollary 4.2 & Remark 4)**: exact
   vanishing of `trainedDirectCoeff` / `trainedRotationCoeff` and `trainedDirectCoeffExact` /
   `trainedRotationCoeffExact` when the active-hemisphere residual projections vanish, together with
   a concrete continuous non-constant witness having positive $L^2(\mathbb{S}^2)$ loss
   ($\pi / 3$) and vanishing gradient and modal updates across all $(\ell, j)$.
2. **Large-$\ell_2$ asymptotic adherence vs. odd-degree parity violations (Remark 5)**: for any
   fixed active low mode $\ell_1$ with $C_{\ell_1}^j + G_{\ell_1}^j \neq 0$ and nonzero directions
   $w_i \neq 0$, `AdheresFPMagnitude` holds for all sufficiently large $\ell_2$ (including uniform
   thresholds over uniformly bounded trajectories); conversely, unconditional vanishing at odd
   degrees $\ell = 2k + 3 \ge 3$ forces `ViolatesFP` whenever higher even modes remain nonzero,
   refuting an unqualified large-$\ell$ statement over all pairs $\ell_1 < \ell_2$.

Rotation-induced violations and concrete Pythagorean $(1, 2)$ witnesses (Remark 6) are formalized
in `TrainedWeightsRotationWitnesses`. All proofs rely only on standard Lean axioms.

## Main declarations

* **Zero-feedback failure**: `trainedDirectCoeff_eq_zero_of_eq_zero`,
  `trainedRotationCoeff_eq_zero_of_eq_zero`, `violatesFP_trainedCoeff_of_zero_feedback`,
  `trainedDirectCoeffExact_eq_zero_of_integral_eq_zero`,
  `trainedRotationCoeffExact_eq_zero_of_moment_eq_zero`,
  `violatesFP_trainedCoeffExact_of_zero_feedback`,
  `violatesFP_trainedCoeffExact_of_eqOn_activeHemisphere`,
  `trainedWeights_zero_feedback_witness`.
* **Large-degree adherence & odd-degree caveat**: `trainedDirectCoeff_two_mul_add_three`,
  `trainedRotationCoeff_two_mul_add_three`, `trainedDirectCoeffExact_two_mul_add_three`,
  `trainedRotationCoeffExact_two_mul_add_three`, `violatesFP_trainedCoeff_two_mul_add_three`,
  `violatesFP_trainedCoeffExact_two_mul_add_three`,
  `exists_threshold_adheresFPMagnitude_trainedCoeff`,
  `exists_threshold_adheresFPMagnitude_trainedCoeffExact`,
  `exists_threshold_adheresFPMagnitude_trainedCoeff_uniform`,
  `exists_threshold_adheresFPMagnitude_trainedCoeffExact_uniform`,
  `not_eventually_forall_adheresFPMagnitude_trainedCoeff`,
  `not_eventually_forall_adheresFPMagnitude_trainedCoeffExact`.

## Source correspondence

* Section 4.4 (`sphereharmoic0331.tex`, lines 1671–1762): Corollary 4.2
  (`\label{thm:fp-fails-trainedweights}`), Remark 4 (lines 1743–1745), and Remark 5 (lines
  1747–1762).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open Asymptotics Filter MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Corollary 4.2 & Remark 4: Immediate Zero-Feedback FP Failure -/

/-- When every representative scalar feedback value $D(\tau_i^*, \phi_i^*)$ vanishes,
`trainedDirectCoeff w D τStar φStar ℓ j = 0` for all `ℓ, j`. -/
theorem trainedDirectCoeff_eq_zero_of_eq_zero {m : ℕ} (w : Fin m → E3) (D : ℝ → ℝ → ℝ)
    (τStar φStar : Fin m → ℝ) (hD : ∀ i : Fin m, D (τStar i) (φStar i) = 0)
    (ℓ : ℕ) (j : ℤ) :
    trainedDirectCoeff w D τStar φStar ℓ j = 0 := by
  rw [trainedDirectCoeff_apply]
  simp only [hD, mul_zero, zero_mul, Complex.ofReal_zero, Finset.sum_const_zero, neg_zero]

/-- When every representative directional feedback value $D(\tau_i^\dagger, \phi_i^\dagger)$
vanishes, `trainedRotationCoeff a w D τDag φDag ℓ j = 0` for all `ℓ, j`. -/
theorem trainedRotationCoeff_eq_zero_of_eq_zero {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ) (hD : ∀ i : Fin m, D (τDag i) (φDag i) = 0)
    (ℓ : ℕ) (j : ℤ) :
    trainedRotationCoeff a w D τDag φDag ℓ j = 0 := by
  rw [trainedRotationCoeff_apply]
  simp only [hD, mul_zero, zero_smul, map_zero, Finset.sum_const_zero, neg_zero]

/-- Corollary 4.2 (`\label{thm:fp-fails-trainedweights}`, representative-point form): if
$D(\tau_i^*, \phi_i^*) = 0$ and $D(\tau_i^\dagger, \phi_i^\dagger) = 0$ for all $i$, then both
$C_\ell^j$ and $G_\ell^j$ vanish identically and `ViolatesFP` holds across every $\ell_1 < \ell_2$
and $j \in \mathbb{Z}$. -/
theorem violatesFP_trainedCoeff_of_zero_feedback {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : ℝ → ℝ → ℝ) (τStar φStar τDag φDag : Fin m → ℝ)
    (hD : ∀ i : Fin m, D (τStar i) (φStar i) = 0 ∧ D (τDag i) (φDag i) = 0) :
    (∀ (ℓ : ℕ) (j : ℤ),
      trainedDirectCoeff w D τStar φStar ℓ j = 0 ∧
        trainedRotationCoeff a w D τDag φDag ℓ j = 0) ∧
      ∀ (j : ℤ) {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ →
        ViolatesFP
          (fun ℓ m ↦ trainedDirectCoeff w D τStar φStar ℓ m +
            trainedRotationCoeff a w D τDag φDag ℓ m)
          j ℓ₁ ℓ₂ := by
  have h0 : ∀ (ℓ : ℕ) (j : ℤ),
      trainedDirectCoeff w D τStar φStar ℓ j = 0 ∧
        trainedRotationCoeff a w D τDag φDag ℓ j = 0 := fun ℓ j ↦
    ⟨trainedDirectCoeff_eq_zero_of_eq_zero w D τStar φStar (fun i ↦ (hD i).1) ℓ j,
      trainedRotationCoeff_eq_zero_of_eq_zero a w D τDag φDag (fun i ↦ (hD i).2) ℓ j⟩
  refine ⟨h0, fun j ℓ₁ ℓ₂ hℓ ↦ ?_⟩
  rw [violatesFP_iff]
  refine ⟨hℓ, ?_⟩
  simp only [(h0 ℓ₁ j).1, (h0 ℓ₁ j).2, (h0 ℓ₂ j).1, (h0 ℓ₂ j).2, add_zero, norm_zero, le_refl]

/-- When every neuron's exact ReLU-weighted error integral $\int_{\mathbb{S}^2} D(\omega)\,
\mathrm{ReLU}(\langle w_i, \omega \rangle)\,d\sigma(\omega)$ vanishes, `trainedDirectCoeffExact`
vanishes identically for all $\ell, j$. -/
theorem trainedDirectCoeffExact_eq_zero_of_integral_eq_zero {m : ℕ} (w : Fin m → E3) (D : S2 → ℝ)
    (hD : ∀ i : Fin m,
      ∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere = 0)
    (ℓ : ℕ) (j : ℤ) :
    trainedDirectCoeffExact w D ℓ j = 0 := by
  rw [trainedDirectCoeffExact_apply]
  simp only [hD, zero_mul, Complex.ofReal_zero, Finset.sum_const_zero, neg_zero]

/-- When every neuron's active-hemisphere vector moment `activeHemisphereMoment (w i) D` vanishes,
`trainedRotationCoeffExact` vanishes identically for all $\ell, j$. -/
theorem trainedRotationCoeffExact_eq_zero_of_moment_eq_zero {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → E3) (D : S2 → ℝ) (hD : ∀ i : Fin m, activeHemisphereMoment (w i) D = 0)
    (ℓ : ℕ) (j : ℤ) :
    trainedRotationCoeffExact a w D ℓ j = 0 := by
  rw [trainedRotationCoeffExact_eq_activeHemisphereMoment]
  simp only [hD, map_zero, mul_zero, Finset.sum_const_zero, neg_zero]

/-- Corollary 4.2 (exact surface-integral form): if every neuron's scalar ReLU correlation
integral and active-hemisphere moment vanish, then $C_{\ell, \mathrm{exact}}^j = 0$,
$G_{\ell, \mathrm{exact}}^j = 0$, and `ViolatesFP` holds for all $\ell_1 < \ell_2$ and
$j \in \mathbb{Z}$. -/
theorem violatesFP_trainedCoeffExact_of_zero_feedback {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : S2 → ℝ)
    (hInt : ∀ i : Fin m,
      ∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere = 0)
    (hMom : ∀ i : Fin m, activeHemisphereMoment (w i) D = 0) :
    (∀ (ℓ : ℕ) (j : ℤ),
      trainedDirectCoeffExact w D ℓ j = 0 ∧ trainedRotationCoeffExact a w D ℓ j = 0) ∧
      ∀ (j : ℤ) {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ →
        ViolatesFP
          (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m + trainedRotationCoeffExact a w D ℓ m)
          j ℓ₁ ℓ₂ := by
  have h0 : ∀ (ℓ : ℕ) (j : ℤ),
      trainedDirectCoeffExact w D ℓ j = 0 ∧ trainedRotationCoeffExact a w D ℓ j = 0 := fun ℓ j ↦
    ⟨trainedDirectCoeffExact_eq_zero_of_integral_eq_zero w D hInt ℓ j,
      trainedRotationCoeffExact_eq_zero_of_moment_eq_zero a w D hMom ℓ j⟩
  refine ⟨h0, fun j ℓ₁ ℓ₂ hℓ ↦ ?_⟩
  rw [violatesFP_iff]
  refine ⟨hℓ, ?_⟩
  simp only [(h0 ℓ₁ j).1, (h0 ℓ₁ j).2, (h0 ℓ₂ j).1, (h0 ℓ₂ j).2, add_zero, norm_zero, le_refl]

/-- Remark 4 (active-hemisphere vanishing on $\mathbb{S}^2$): if the residual
$D = \mathrm{sphereError}\;a\;w\;h$ vanishes on every neuron's open active hemisphere
$\{ \omega \in \mathbb{S}^2 : \langle w_i, \omega \rangle > 0 \}$ (with $w_i \neq 0$ and
continuous target $h$), then every outer-weight loss derivative and inner-direction loss Fréchet
derivative vanishes, $C_{\ell, \mathrm{exact}}^j = 0$, $G_{\ell, \mathrm{exact}}^j = 0$, and
`ViolatesFP` holds for all $\ell_1 < \ell_2$ and $j \in \mathbb{Z}$. -/
theorem violatesFP_trainedCoeffExact_of_eqOn_activeHemisphere {m : ℕ} (a : Fin m → ℝ)
    {w : Fin m → E3} (hw : ∀ i : Fin m, w i ≠ 0) {h : S2 → ℝ} (hh : Continuous h)
    (hD : ∀ i : Fin m, ∀ ω : S2, 0 < inner ℝ (w i) (ω : E3) → sphereError a w h ω = 0) :
    (∀ i : Fin m, deriv (fun s : ℝ ↦ sphereL2Loss (Function.update a i s) w h) (a i) = 0) ∧
      (∀ i : Fin m, fderiv ℝ (fun u : E3 ↦ sphereL2Loss a (Function.update w i u) h) (w i) = 0) ∧
      (∀ (ℓ : ℕ) (j : ℤ),
        trainedDirectCoeffExact w (sphereError a w h) ℓ j = 0 ∧
          trainedRotationCoeffExact a w (sphereError a w h) ℓ j = 0) ∧
      ∀ (j : ℤ) {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ →
        ViolatesFP
          (fun ℓ m ↦ trainedDirectCoeffExact w (sphereError a w h) ℓ m +
            trainedRotationCoeffExact a w (sphereError a w h) ℓ m)
          j ℓ₁ ℓ₂ := by
  have hInt : ∀ i : Fin m,
      ∫ ω, sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3))
        ∂(volume : Measure E3).toSphere = 0 := fun i ↦ by
    have hzero : (fun ω : S2 ↦ sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3))) =
        fun _ ↦ 0 := by
      ext ω
      by_cases hpos : 0 < inner ℝ (w i) (ω : E3)
      · rw [hD i ω hpos, zero_mul]
      · rw [Real.relu_of_nonpos (not_lt.mp hpos), mul_zero]
    rw [hzero, integral_zero]
  have hMom : ∀ i : Fin m, activeHemisphereMoment (w i) (sphereError a w h) = 0 := fun i ↦ by
    rw [activeHemisphereMoment_def]
    have hzero : (fun ω : S2 ↦
        (if 0 < inner ℝ (w i) (ω : E3) then sphereError a w h ω else 0) • (ω : E3)) =
        fun _ ↦ (0 : E3) := by
      ext ω
      by_cases hpos : 0 < inner ℝ (w i) (ω : E3)
      · simp only [hpos, ↓reduceIte, hD i ω hpos, zero_smul]
      · simp only [hpos, ↓reduceIte, zero_smul]
    rw [hzero, integral_zero]
  have hfderiv : ∀ i : Fin m,
      fderiv ℝ (fun u : E3 ↦ sphereL2Loss a (Function.update w i u) h) (w i) = 0 := fun i ↦ by
    rw [(hasFDerivAt_sphereL2Loss_direction a w (hw i) hh).fderiv, hMom i, smul_zero, map_zero]
  have hviol := violatesFP_trainedCoeffExact_of_zero_feedback a w (sphereError a w h) hInt hMom
  exact ⟨fun i ↦ deriv_sphereL2Loss_weight_eq_zero_of_eqOn_activeHemisphere a w hh i (hD i),
    hfderiv, hviol.1, hviol.2⟩

/-- Non-trivial continuous witness for Corollary 4.2 and Remark 4: for $m = 1$, $a = (1)$,
$w = (e_3)$, and $h(\omega) = \omega_2$, the error $D(\omega) = \mathrm{ReLU}(\omega_2) - \omega_2$
vanishes on the entire active hemisphere $\omega_2 > 0$, yet `D ⟨-northPole, ...⟩ = 1`,
`sphereL2Loss a w h = π / 3 > 0`, all loss gradients vanish, and `ViolatesFP` holds across all
$\ell_1 < \ell_2$ and $j \in \mathbb{Z}$. -/
theorem trainedWeights_zero_feedback_witness :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let h : S2 → ℝ := fun ω ↦ (ω : E3) 2
    Continuous h ∧
      sphereError a w h ⟨-northPole, by simp⟩ = 1 ∧
      sphereL2Loss a w h = π / 3 ∧
      0 < sphereL2Loss a w h ∧
      (∀ ω : S2, 0 < inner ℝ northPole (ω : E3) → sphereError a w h ω = 0) ∧
      deriv (fun s : ℝ ↦ sphereL2Loss (Function.update a 0 s) w h) (a 0) = 0 ∧
      fderiv ℝ (fun u : E3 ↦ sphereL2Loss a (Function.update w 0 u) h) (w 0) = 0 ∧
      (∀ (ℓ : ℕ) (j : ℤ),
        trainedDirectCoeffExact w (sphereError a w h) ℓ j = 0 ∧
          trainedRotationCoeffExact a w (sphereError a w h) ℓ j = 0) ∧
      ∀ (j : ℤ) {ℓ₁ ℓ₂ : ℕ}, ℓ₁ < ℓ₂ →
        ViolatesFP
          (fun ℓ m ↦ trainedDirectCoeffExact w (sphereError a w h) ℓ m +
            trainedRotationCoeffExact a w (sphereError a w h) ℓ m)
          j ℓ₁ ℓ₂ := by
  intro a w h
  have hh : Continuous h :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val
  have hD_eq : ∀ ω : S2,
      sphereError a w h ω =
        Real.relu (inner ℝ northPole (ω : E3)) - inner ℝ northPole (ω : E3) := fun ω ↦ by
    have hin : inner ℝ northPole (ω : E3) = (ω : E3) 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
    simp only [a, w, h, sphereError_apply, shallowReluSphere_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, one_mul, hin]
  have hD_active : ∀ i : Fin 1, ∀ ω : S2,
      0 < inner ℝ (w i) (ω : E3) → sphereError a w h ω = 0 := fun i ω hpos ↦ by
    fin_cases i
    have hpos' : 0 < inner ℝ northPole (ω : E3) := hpos
    rw [hD_eq ω, Real.relu_of_nonneg hpos'.le, sub_self]
  have hsouth : sphereError a w h ⟨-northPole, by simp⟩ = 1 := by
    rw [hD_eq]
    have hin : inner ℝ northPole (-northPole) = -1 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_northPole]; norm_num
    rw [hin, Real.relu_of_nonpos (by norm_num)]
    norm_num
  have hloss : sphereL2Loss a w h = π / 3 := by
    rw [sphereL2Loss_apply]
    let g : ℝ → ℝ := fun t ↦ (Real.relu t - t) ^ 2
    have hg_cont : Continuous g := (Real.continuous_relu.sub continuous_id).pow 2
    have hfun : (fun ω : S2 ↦ (sphereError a w h ω) ^ 2) =
        fun ω : S2 ↦ g (inner ℝ (northPoleSphere : E3) (ω : E3)) := by
      ext ω; simp only [g, coe_northPoleSphere, hD_eq]
    rw [hfun, MvPolynomial.integral_toSphere_comp_inner_fin_three northPoleSphere
      (hg_cont.intervalIntegrable (-1) 1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)]
    have hneg : ∫ t in (-1 : ℝ)..0, g t = 1 / 3 := by
      have hcongr : Set.EqOn g (fun t : ℝ ↦ t ^ 2) (Set.uIcc (-1) 0) := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
        simp [g, Real.relu_of_nonpos ht.2]
      rw [intervalIntegral.integral_congr hcongr, integral_pow]
      norm_num
    have hpos : ∫ t in (0 : ℝ)..1, g t = 0 := by
      have hcongr : Set.EqOn g (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        simp [g, Real.relu_of_nonneg ht.1]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hneg, hpos, add_zero]
    ring
  have hw_ne : ∀ i : Fin 1, w i ≠ 0 := fun i ↦ by fin_cases i; exact northPole_ne_zero
  have hviol := violatesFP_trainedCoeffExact_of_eqOn_activeHemisphere a hw_ne hh hD_active
  refine ⟨hh, hsouth, hloss, ?_, ?_, hviol.1 0, hviol.2.1 0, hviol.2.2.1, hviol.2.2.2⟩
  · rw [hloss]; positivity
  · intro ω hω; exact hD_active 0 ω hω

/-! ### 2. Remark 5: Large-Degree Asymptotics vs. Odd-Degree Parity Caveat -/

/-- Exact vanishing of `trainedDirectCoeff` at every odd degree $\ell = 2k + 3 \ge 3$. -/
theorem trainedDirectCoeff_two_mul_add_three {m : ℕ} (w : Fin m → E3) (D : ℝ → ℝ → ℝ)
    (τStar φStar : Fin m → ℝ) (k : ℕ) (j : ℤ) :
    trainedDirectCoeff w D τStar φStar (2 * k + 3) j = 0 := by
  rw [trainedDirectCoeff_apply, reluHarmonicCoeff_two_mul_add_three]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, neg_zero]

/-- Exact vanishing of `trainedRotationCoeff` at every odd degree $\ell = 2k + 3 \ge 3$ (even
without `w i ≠ 0`, since $c_{2k+3} = 0$). -/
theorem trainedRotationCoeff_two_mul_add_three {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ) (k : ℕ) (j : ℤ) :
    trainedRotationCoeff a w D τDag φDag (2 * k + 3) j = 0 := by
  have hf0 : (fun u : E3 ↦ ((reluHarmonicCoeff (2 * k + 3) : ℝ) : ℂ) *
      wignerZonal (2 * k + 3) j u) = fun _ ↦ 0 := by
    ext u; rw [reluHarmonicCoeff_two_mul_add_three]; simp
  rw [trainedRotationCoeff_apply, hf0]
  simp

/-- Exact vanishing of `trainedDirectCoeffExact` at every odd degree $\ell = 2k + 3 \ge 3$. -/
theorem trainedDirectCoeffExact_two_mul_add_three {m : ℕ} (w : Fin m → E3) (D : S2 → ℝ)
    (k : ℕ) (j : ℤ) :
    trainedDirectCoeffExact w D (2 * k + 3) j = 0 := by
  rw [trainedDirectCoeffExact_apply, reluHarmonicCoeff_two_mul_add_three]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, neg_zero]

/-- Exact vanishing of `trainedRotationCoeffExact` at every odd degree $\ell = 2k + 3 \ge 3$. -/
theorem trainedRotationCoeffExact_two_mul_add_three {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : S2 → ℝ) (k : ℕ) (j : ℤ) :
    trainedRotationCoeffExact a w D (2 * k + 3) j = 0 := by
  have hf0 : (fun u : E3 ↦ ((reluHarmonicCoeff (2 * k + 3) : ℝ) : ℂ) *
      wignerZonal (2 * k + 3) j u) = fun _ ↦ 0 := by
    ext u; rw [reluHarmonicCoeff_two_mul_add_three]; simp
  rw [trainedRotationCoeffExact_apply, hf0]
  simp

/-- Unconditional Frequency Principle violation for representative-point trained-weight operators at
every odd degree $\ell_1 = 2k + 3 \ge 3$ against any higher mode $\ell_2 > 2k + 3$. -/
theorem violatesFP_trainedCoeff_two_mul_add_three {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : ℝ → ℝ → ℝ) (τStar φStar τDag φDag : Fin m → ℝ) (k : ℕ) (j : ℤ) {ℓ₂ : ℕ}
    (hℓ : 2 * k + 3 < ℓ₂) :
    ViolatesFP
      (fun ℓ m ↦ trainedDirectCoeff w D τStar φStar ℓ m +
        trainedRotationCoeff a w D τDag φDag ℓ m)
      j (2 * k + 3) ℓ₂ := by
  rw [violatesFP_iff]
  refine ⟨hℓ, ?_⟩
  rw [trainedDirectCoeff_two_mul_add_three, trainedRotationCoeff_two_mul_add_three, add_zero,
    norm_zero]
  exact norm_nonneg _

/-- Unconditional Frequency Principle violation for exact surface-integral trained-weight operators
at every odd degree $\ell_1 = 2k + 3 \ge 3$ against any higher mode $\ell_2 > 2k + 3$. -/
theorem violatesFP_trainedCoeffExact_two_mul_add_three {m : ℕ} (a : Fin m → ℝ) (w : Fin m → E3)
    (D : S2 → ℝ) (k : ℕ) (j : ℤ) {ℓ₂ : ℕ} (hℓ : 2 * k + 3 < ℓ₂) :
    ViolatesFP
      (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m + trainedRotationCoeffExact a w D ℓ m)
      j (2 * k + 3) ℓ₂ := by
  rw [violatesFP_iff]
  refine ⟨hℓ, ?_⟩
  rw [trainedDirectCoeffExact_two_mul_add_three, trainedRotationCoeffExact_two_mul_add_three,
    add_zero, norm_zero]
  exact norm_nonneg _

/-- Repaired Remark 5 (representative-point snapshot form): for any nonzero directions
$w_i \neq 0$ and any active low mode $\ell_1$ with $C_{\ell_1}^j + G_{\ell_1}^j \neq 0$,
`AdheresFPMagnitude` holds against all sufficiently large high frequencies $\ell_2 \ge L$. -/
theorem exists_threshold_adheresFPMagnitude_trainedCoeff {m : ℕ} (a : Fin m → ℝ)
    {w : Fin m → E3} (hw : ∀ i : Fin m, w i ≠ 0) (D : ℝ → ℝ → ℝ) (τStar φStar τDag φDag : Fin m → ℝ)
    {j : ℤ} {ℓ₁ : ℕ}
    (hne : trainedDirectCoeff w D τStar φStar ℓ₁ j +
      trainedRotationCoeff a w D τDag φDag ℓ₁ j ≠ 0) :
    ∃ L : ℕ, ℓ₁ < L ∧ ∀ ℓ₂ : ℕ, L ≤ ℓ₂ →
      AdheresFPMagnitude
        (fun ℓ m ↦ trainedDirectCoeff w D τStar φStar ℓ m +
          trainedRotationCoeff a w D τDag φDag ℓ m)
        j ℓ₁ ℓ₂ := by
  let f : ℕ → ℂ := fun ℓ ↦
    trainedDirectCoeff w D τStar φStar ℓ j + trainedRotationCoeff a w D τDag φDag ℓ j
  have hlim := tendsto_trainedCoeffSum_zero a hw D τStar φStar τDag φDag j
  have hpos : 0 < ‖f ℓ₁‖ := norm_pos_iff.mpr hne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ‖f ℓ₁‖ hpos
  refine ⟨max N (ℓ₁ + 1), lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _),
    fun ℓ₂ hℓ₂ ↦ ?_⟩
  have hN_le : N ≤ ℓ₂ := (le_max_left N (ℓ₁ + 1)).trans hℓ₂
  have hlt : ℓ₁ < ℓ₂ := (lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _)).trans_le hℓ₂
  rw [adheresFPMagnitude_iff]
  refine ⟨hlt, ?_⟩
  simpa only [dist_zero_right] using hN ℓ₂ hN_le

/-- Repaired Remark 5 (exact surface-integral snapshot form): for any nonzero directions
$w_i \neq 0$ and any active low mode $\ell_1$ with
$C_{\ell_1, \mathrm{exact}}^j + G_{\ell_1, \mathrm{exact}}^j \neq 0$, `AdheresFPMagnitude` holds
against all sufficiently large high frequencies $\ell_2 \ge L$. -/
theorem exists_threshold_adheresFPMagnitude_trainedCoeffExact {m : ℕ} (a : Fin m → ℝ)
    {w : Fin m → E3} (hw : ∀ i : Fin m, w i ≠ 0) (D : S2 → ℝ) {j : ℤ} {ℓ₁ : ℕ}
    (hne : trainedDirectCoeffExact w D ℓ₁ j + trainedRotationCoeffExact a w D ℓ₁ j ≠ 0) :
    ∃ L : ℕ, ℓ₁ < L ∧ ∀ ℓ₂ : ℕ, L ≤ ℓ₂ →
      AdheresFPMagnitude
        (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m + trainedRotationCoeffExact a w D ℓ m)
        j ℓ₁ ℓ₂ := by
  let f : ℕ → ℂ := fun ℓ ↦ trainedDirectCoeffExact w D ℓ j + trainedRotationCoeffExact a w D ℓ j
  have hlim := tendsto_trainedCoeffSumExact_zero a hw D j
  have hpos : 0 < ‖f ℓ₁‖ := norm_pos_iff.mpr hne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ‖f ℓ₁‖ hpos
  refine ⟨max N (ℓ₁ + 1), lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _),
    fun ℓ₂ hℓ₂ ↦ ?_⟩
  have hN_le : N ≤ ℓ₂ := (le_max_left N (ℓ₁ + 1)).trans hℓ₂
  have hlt : ℓ₁ < ℓ₂ := (lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _)).trans_le hℓ₂
  rw [adheresFPMagnitude_iff]
  refine ⟨hlt, ?_⟩
  simpa only [dist_zero_right] using hN ℓ₂ hN_le

private lemma norm_hemisphereAvgVec_le (τ φ : ℝ) : ‖hemisphereAvgVec τ φ‖ ≤ 2 := by
  have hsq : ‖hemisphereAvgVec τ φ‖ ^ 2 = 4 * Real.sin τ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hemisphereAvgVec_zero, hemisphereAvgVec_one, hemisphereAvgVec_two,
      Real.norm_eq_abs, sq_abs, Real.sin_two_mul]
    linear_combination
      4 * Real.sin τ ^ 2 * Real.cos_sq_add_sin_sq τ +
        4 * Real.sin τ ^ 4 * Real.cos_sq_add_sin_sq φ
  have hle : ‖hemisphereAvgVec τ φ‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [hsq]
    have hsin : Real.sin τ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq τ, sq_nonneg (Real.cos τ)]
    linarith
  exact le_of_sq_le_sq hle (by positivity)

/-- Repaired Remark 5 (uniform trajectory threshold, representative-point form): along any
training trajectory with $\|w_i(t)\| \ge r > 0$, $|a_i(t)| \le M_a$, and bounded representative
residuals $|D|$, there is a time-independent high-frequency threshold $L$ such that whenever mode
$\ell_1$ at time $t$ has magnitude $\ge c_0 > 0$, `AdheresFPMagnitude` holds for all $\ell_2 \ge L$.
-/
theorem exists_threshold_adheresFPMagnitude_trainedCoeff_uniform {m : ℕ}
    (a : ℝ → Fin m → ℝ) (w : ℝ → Fin m → E3) (D : ℝ → ℝ → ℝ → ℝ)
    (τStar φStar τDag φDag : ℝ → Fin m → ℝ) {r M_a M_D c₀ : ℝ}
    (hr : 0 < r) (hM_a : 0 ≤ M_a) (hM_D : 0 ≤ M_D) (hc₀ : 0 < c₀)
    (hw_bd : ∀ (t : ℝ) (i : Fin m), r ≤ ‖w t i‖)
    (ha_bd : ∀ (t : ℝ) (i : Fin m), |a t i| ≤ M_a)
    (hD_star : ∀ (t : ℝ) (i : Fin m), |D t (τStar t i) (φStar t i)| ≤ M_D)
    (hD_dag : ∀ (t : ℝ) (i : Fin m), |D t (τDag t i) (φDag t i)| ≤ M_D)
    (ℓ₁ : ℕ) :
    ∃ L : ℕ, ℓ₁ < L ∧ ∀ (t : ℝ) (j : ℤ),
      c₀ ≤ ‖trainedDirectCoeff (w t) (D t) (τStar t) (φStar t) ℓ₁ j +
        trainedRotationCoeff (a t) (w t) (D t) (τDag t) (φDag t) ℓ₁ j‖ →
      ∀ ℓ₂ : ℕ, L ≤ ℓ₂ →
        AdheresFPMagnitude
          (fun ℓ k ↦ trainedDirectCoeff (w t) (D t) (τStar t) (φStar t) ℓ k +
            trainedRotationCoeff (a t) (w t) (D t) (τDag t) (φDag t) ℓ k)
          j ℓ₁ ℓ₂ := by
  let K : ℝ := (m : ℝ) * (π * M_D * Real.sqrt (5 * π) +
    (M_a ^ 2 * (2 * π * M_D) / r) * (2 * Real.sqrt (5 * π)))
  have hK : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (K / c₀)
  refine ⟨max N (ℓ₁ + 1), lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _),
    fun t j hlow ℓ₂ hℓ₂ ↦ ?_⟩
  have hℓ₂_1 : 1 ≤ ℓ₂ := by omega
  have hlt : ℓ₁ < ℓ₂ := (lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _)).trans_le hℓ₂
  have hw_ne : ∀ i : Fin m, w t i ≠ 0 := fun i h0 ↦ by
    have hri := hw_bd t i; rw [h0, norm_zero] at hri; linarith
  have hC_bd : ‖trainedDirectCoeff (w t) (D t) (τStar t) (φStar t) ℓ₂ j‖ ≤
      ((m : ℝ) * (π * M_D * Real.sqrt (5 * π))) / (ℓ₂ : ℝ) := by
    have h1 := norm_trainedDirectCoeff_le (w t) (D t) (τStar t) (φStar t) hℓ₂_1 j
    have hsum : (∑ i : Fin m, π * |D t (τStar t i) (φStar t i)| * |Real.sin (2 * τStar t i)|) ≤
        (m : ℝ) * (π * M_D) := by
      have hterm : ∀ i : Fin m,
          π * |D t (τStar t i) (φStar t i)| * |Real.sin (2 * τStar t i)| ≤ π * M_D := fun i ↦ by
        calc π * |D t (τStar t i) (φStar t i)| * |Real.sin (2 * τStar t i)|
            ≤ (π * M_D) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hD_star t i) Real.pi_pos.le)
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = π * M_D := mul_one _
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hℓ_pos : (0 : ℝ) < (ℓ₂ : ℝ) := Nat.cast_pos.mpr hℓ₂_1
    have hℓ_ge : (1 : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast hℓ₂_1
    have hsq : (ℓ₂ : ℝ) ≤ (ℓ₂ : ℝ) ^ 2 := by nlinarith
    calc ‖trainedDirectCoeff (w t) (D t) (τStar t) (φStar t) ℓ₂ j‖
        ≤ (∑ i : Fin m, π * |D t (τStar t i) (φStar t i)| * |Real.sin (2 * τStar t i)|) *
            Real.sqrt (5 * π) / (ℓ₂ : ℝ) ^ 2 := h1
      _ ≤ ((m : ℝ) * (π * M_D)) * Real.sqrt (5 * π) / (ℓ₂ : ℝ) ^ 2 := by gcongr
      _ = ((m : ℝ) * (π * M_D * Real.sqrt (5 * π))) / (ℓ₂ : ℝ) ^ 2 := by ring
      _ ≤ ((m : ℝ) * (π * M_D * Real.sqrt (5 * π))) / (ℓ₂ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hℓ_pos hsq
  have hG_bd : ‖trainedRotationCoeff (a t) (w t) (D t) (τDag t) (φDag t) ℓ₂ j‖ ≤
      ((m : ℝ) * ((M_a ^ 2 * (2 * π * M_D) / r) * (2 * Real.sqrt (5 * π)))) / (ℓ₂ : ℝ) := by
    have h1 := norm_trainedRotationCoeff_le (a t) hw_ne (D t) (τDag t) (φDag t) hℓ₂_1 j
    have hsum : (∑ i : Fin m, a t i ^ 2 * (π * |D t (τDag t i) (φDag t i)| *
          ‖hemisphereAvgVec (τDag t i) (φDag t i)‖) / ‖w t i‖) ≤
        (m : ℝ) * (M_a ^ 2 * (2 * π * M_D) / r) := by
      have hterm : ∀ i : Fin m,
          a t i ^ 2 * (π * |D t (τDag t i) (φDag t i)| *
            ‖hemisphereAvgVec (τDag t i) (φDag t i)‖) / ‖w t i‖ ≤
            M_a ^ 2 * (2 * π * M_D) / r := fun i ↦ by
        have ha2 : a t i ^ 2 ≤ M_a ^ 2 := by
          rw [← sq_abs (a t i)]
          exact sq_le_sq' (by linarith [abs_nonneg (a t i), ha_bd t i]) (ha_bd t i)
        have hnum : a t i ^ 2 * (π * |D t (τDag t i) (φDag t i)| *
              ‖hemisphereAvgVec (τDag t i) (φDag t i)‖) ≤ M_a ^ 2 * (2 * π * M_D) := by
          calc a t i ^ 2 * (π * |D t (τDag t i) (φDag t i)| *
                ‖hemisphereAvgVec (τDag t i) (φDag t i)‖)
              ≤ M_a ^ 2 * (π * M_D * 2) :=
                mul_le_mul ha2 (mul_le_mul (mul_le_mul_of_nonneg_left (hD_dag t i)
                  Real.pi_pos.le) (norm_hemisphereAvgVec_le _ _) (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = M_a ^ 2 * (2 * π * M_D) := by ring
        exact div_le_div₀ (by positivity) hnum hr (hw_bd t i)
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    calc ‖trainedRotationCoeff (a t) (w t) (D t) (τDag t) (φDag t) ℓ₂ j‖
        ≤ (∑ i : Fin m, a t i ^ 2 * (π * |D t (τDag t i) (φDag t i)| *
            ‖hemisphereAvgVec (τDag t i) (φDag t i)‖) / ‖w t i‖) *
            (2 * Real.sqrt (5 * π)) / (ℓ₂ : ℝ) := h1
      _ ≤ ((m : ℝ) * (M_a ^ 2 * (2 * π * M_D) / r)) * (2 * Real.sqrt (5 * π)) / (ℓ₂ : ℝ) := by
          gcongr
      _ = ((m : ℝ) * ((M_a ^ 2 * (2 * π * M_D) / r) * (2 * Real.sqrt (5 * π)))) / (ℓ₂ : ℝ) := by
          ring
  have hsum_bd : ‖trainedDirectCoeff (w t) (D t) (τStar t) (φStar t) ℓ₂ j +
      trainedRotationCoeff (a t) (w t) (D t) (τDag t) (φDag t) ℓ₂ j‖ ≤ K / (ℓ₂ : ℝ) := by
    refine (norm_add_le _ _).trans ((add_le_add hC_bd hG_bd).trans_eq ?_)
    dsimp only [K]; ring
  have hℓ_pos : (0 : ℝ) < (ℓ₂ : ℝ) := Nat.cast_pos.mpr hℓ₂_1
  have hK_lt : K / (ℓ₂ : ℝ) < c₀ := by
    have hN_le : (N : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast (le_max_left N (ℓ₁ + 1)).trans hℓ₂
    have hlt_l : K / c₀ < (ℓ₂ : ℝ) := hN.trans_le hN_le
    rwa [div_lt_iff₀ hℓ_pos, ← div_lt_iff₀' hc₀]
  rw [adheresFPMagnitude_iff]
  exact ⟨hlt, (hsum_bd.trans_lt hK_lt).trans_le hlow⟩

/-- Repaired Remark 5 (uniform trajectory threshold, exact surface-integral form): along any
training trajectory with $r \le \|w_i(t)\| \le R$ ($r > 0$), $|a_i(t)| \le M_a$, and continuous
residuals satisfying $|D(t)(\omega)| \le M_D$ on $\mathbb{S}^2$, there is a time-independent
threshold $L$ such that whenever mode $\ell_1$ has magnitude $\ge c_0 > 0$, `AdheresFPMagnitude`
holds for all $\ell_2 \ge L$. -/
theorem exists_threshold_adheresFPMagnitude_trainedCoeffExact_uniform {m : ℕ}
    (a : ℝ → Fin m → ℝ) (w : ℝ → Fin m → E3) (D : ℝ → S2 → ℝ) {r R M_a M_D c₀ : ℝ}
    (hr : 0 < r) (hM_a : 0 ≤ M_a) (hM_D : 0 ≤ M_D) (hc₀ : 0 < c₀)
    (hw_low : ∀ (t : ℝ) (i : Fin m), r ≤ ‖w t i‖)
    (hw_hi : ∀ (t : ℝ) (i : Fin m), ‖w t i‖ ≤ R)
    (ha_bd : ∀ (t : ℝ) (i : Fin m), |a t i| ≤ M_a)
    (hD_bd : ∀ (t : ℝ) (ω : S2), |D t ω| ≤ M_D)
    (hD_cont : ∀ t : ℝ, Continuous (D t)) (ℓ₁ : ℕ) :
    ∃ L : ℕ, ℓ₁ < L ∧ ∀ (t : ℝ) (j : ℤ),
      c₀ ≤ ‖trainedDirectCoeffExact (w t) (D t) ℓ₁ j +
        trainedRotationCoeffExact (a t) (w t) (D t) ℓ₁ j‖ →
      ∀ ℓ₂ : ℕ, L ≤ ℓ₂ →
        AdheresFPMagnitude
          (fun ℓ k ↦ trainedDirectCoeffExact (w t) (D t) ℓ k +
            trainedRotationCoeffExact (a t) (w t) (D t) ℓ k)
          j ℓ₁ ℓ₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨ℓ₁ + 1, Nat.lt_succ_self ℓ₁, fun t j hlow ℓ₂ _ ↦ ?_⟩
    simp only [trainedDirectCoeffExact_apply, trainedRotationCoeffExact_apply, Finset.univ_eq_empty,
      Finset.sum_empty, neg_zero, add_zero, norm_zero] at hlow
    linarith
  · have hR : 0 ≤ R := hr.le.trans ((hw_low 0 ⟨0, hm⟩).trans (hw_hi 0 ⟨0, hm⟩))
    let K : ℝ := (m : ℝ) * ((4 * π * M_D * R) * Real.sqrt (5 * π) +
      (M_a ^ 2 * (4 * π * M_D) / r) * (2 * Real.sqrt (5 * π)))
    have hK : 0 ≤ K := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (K / c₀)
    refine ⟨max N (ℓ₁ + 1), lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _),
      fun t j hlow ℓ₂ hℓ₂ ↦ ?_⟩
    have hℓ₂_1 : 1 ≤ ℓ₂ := by omega
    have hlt : ℓ₁ < ℓ₂ := (lt_of_lt_of_le (Nat.lt_succ_self ℓ₁) (le_max_right N _)).trans_le hℓ₂
    have hw_ne : ∀ i : Fin m, w t i ≠ 0 := fun i h0 ↦ by
      have hri := hw_low t i; rw [h0, norm_zero] at hri; linarith
    let μS := (volume : Measure E3).toSphere
    have hμ_real : μS.real Set.univ = 4 * π := MvPolynomial.toSphere_volume_fin_three_real_univ
    have hC_bd : ‖trainedDirectCoeffExact (w t) (D t) ℓ₂ j‖ ≤
        ((m : ℝ) * ((4 * π * M_D * R) * Real.sqrt (5 * π))) / (ℓ₂ : ℝ) := by
      have h1 := norm_trainedDirectCoeffExact_le (w t) (D t) hℓ₂_1 j
      have hsum : (∑ i : Fin m, |∫ ω, D t ω * Real.relu (inner ℝ (w t i) (ω : E3)) ∂μS|) ≤
          (m : ℝ) * (4 * π * M_D * R) := by
        have hterm : ∀ i : Fin m,
            |∫ ω, D t ω * Real.relu (inner ℝ (w t i) (ω : E3)) ∂μS| ≤ 4 * π * M_D * R :=
          fun i ↦ by
            have hcont :
                Continuous (fun ω : S2 ↦ D t ω * Real.relu (inner ℝ (w t i) (ω : E3))) :=
              (hD_cont t).mul
                (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))
            have hint :
                Integrable (fun ω : S2 ↦ D t ω * Real.relu (inner ℝ (w t i) (ω : E3))) μS :=
              hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have hpt : ∀ ω : S2,
                ‖D t ω * Real.relu (inner ℝ (w t i) (ω : E3))‖ ≤ M_D * R := fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hrel : |Real.relu (inner ℝ (w t i) (ω : E3))| ≤ R := by
                rw [abs_of_nonneg (Real.relu_nonneg _)]
                have hin : Real.relu (inner ℝ (w t i) (ω : E3)) ≤
                    |inner ℝ (w t i) (ω : E3)| := by
                  rcases le_or_gt 0 (inner ℝ (w t i) (ω : E3)) with h0 | h0
                  · rw [Real.relu_of_nonneg h0]; exact le_abs_self _
                  · rw [Real.relu_of_nonpos h0.le]; exact abs_nonneg _
                exact hin.trans ((abs_real_inner_le_norm (w t i) (ω : E3)).trans
                  (by rw [mem_sphere_zero_iff_norm.mp ω.2, mul_one]; exact hw_hi t i))
              exact mul_le_mul (hD_bd t ω) hrel (abs_nonneg _) hM_D
            have hconst_int : Integrable (fun _ : S2 ↦ M_D * R) μS :=
              continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have hnorm_le : ‖∫ ω : S2, D t ω * Real.relu (inner ℝ (w t i) (ω : E3)) ∂μS‖ ≤
                ∫ _ : S2, M_D * R ∂μS :=
              (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hconst_int hpt)
            rw [Real.norm_eq_abs, integral_const, smul_eq_mul, hμ_real] at hnorm_le
            linarith
        exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hℓ_pos : (0 : ℝ) < (ℓ₂ : ℝ) := Nat.cast_pos.mpr hℓ₂_1
      have hℓ_ge : (1 : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast hℓ₂_1
      have hsq : (ℓ₂ : ℝ) ≤ (ℓ₂ : ℝ) ^ 2 := by nlinarith
      calc ‖trainedDirectCoeffExact (w t) (D t) ℓ₂ j‖
          ≤ (∑ i : Fin m, |∫ ω, D t ω * Real.relu (inner ℝ (w t i) (ω : E3)) ∂μS|) *
              Real.sqrt (5 * π) / (ℓ₂ : ℝ) ^ 2 := h1
        _ ≤ ((m : ℝ) * (4 * π * M_D * R)) * Real.sqrt (5 * π) / (ℓ₂ : ℝ) ^ 2 := by gcongr
        _ = ((m : ℝ) * ((4 * π * M_D * R) * Real.sqrt (5 * π))) / (ℓ₂ : ℝ) ^ 2 := by ring
        _ ≤ ((m : ℝ) * ((4 * π * M_D * R) * Real.sqrt (5 * π))) / (ℓ₂ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hℓ_pos hsq
    have hG_bd : ‖trainedRotationCoeffExact (a t) (w t) (D t) ℓ₂ j‖ ≤
        ((m : ℝ) * ((M_a ^ 2 * (4 * π * M_D) / r) * (2 * Real.sqrt (5 * π)))) / (ℓ₂ : ℝ) := by
      have h1 := norm_trainedRotationCoeffExact_le (a t) hw_ne (D t) hℓ₂_1 j
      have hsum : (∑ i : Fin m, a t i ^ 2 * ‖activeHemisphereMoment (w t i) (D t)‖ / ‖w t i‖) ≤
          (m : ℝ) * (M_a ^ 2 * (4 * π * M_D) / r) := by
        have hterm : ∀ i : Fin m,
            a t i ^ 2 * ‖activeHemisphereMoment (w t i) (D t)‖ / ‖w t i‖ ≤
              M_a ^ 2 * (4 * π * M_D) / r := fun i ↦ by
          have ha2 : a t i ^ 2 ≤ M_a ^ 2 := by
            rw [← sq_abs (a t i)]
            exact sq_le_sq' (by linarith [abs_nonneg (a t i), ha_bd t i]) (ha_bd t i)
          have hmom_bd : ‖activeHemisphereMoment (w t i) (D t)‖ ≤ 4 * π * M_D := by
            rw [activeHemisphereMoment_def]
            have hcont_ind : Continuous (fun ω : S2 ↦ inner ℝ (w t i) (ω : E3)) :=
              continuous_const.inner continuous_subtype_val
            let S : Set S2 := {ω : S2 | 0 < inner ℝ (w t i) (ω : E3)}
            have hS : MeasurableSet S := (isOpen_lt continuous_const hcont_ind).measurableSet
            have hint : Integrable (fun ω : S2 ↦
                (if 0 < inner ℝ (w t i) (ω : E3) then D t ω else 0) • (ω : E3)) μS :=
              (((hD_cont t).smul continuous_subtype_val).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).indicator hS |>.congr
                (Filter.Eventually.of_forall fun ω ↦ by
                  by_cases h0 : 0 < inner ℝ (w t i) (ω : E3) <;> simp [S, h0])
            have hpt : ∀ ω : S2,
                ‖(if 0 < inner ℝ (w t i) (ω : E3) then D t ω else 0) • (ω : E3)‖ ≤ M_D :=
              fun ω ↦ by
                rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
                split_ifs
                · exact hD_bd t ω
                · simpa using hM_D
            have hconst_int : Integrable (fun _ : S2 ↦ M_D) μS :=
              continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have hle := (norm_integral_le_integral_norm _).trans
              (integral_mono hint.norm hconst_int hpt)
            rw [integral_const, smul_eq_mul, hμ_real] at hle
            linarith
          have hnum :
              a t i ^ 2 * ‖activeHemisphereMoment (w t i) (D t)‖ ≤ M_a ^ 2 * (4 * π * M_D) :=
            mul_le_mul ha2 hmom_bd (norm_nonneg _) (by positivity)
          exact div_le_div₀ (by positivity) hnum hr (hw_low t i)
        exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      calc ‖trainedRotationCoeffExact (a t) (w t) (D t) ℓ₂ j‖
          ≤ (∑ i : Fin m, a t i ^ 2 * ‖activeHemisphereMoment (w t i) (D t)‖ / ‖w t i‖) *
              (2 * Real.sqrt (5 * π)) / (ℓ₂ : ℝ) := h1
        _ ≤ ((m : ℝ) * (M_a ^ 2 * (4 * π * M_D) / r)) * (2 * Real.sqrt (5 * π)) / (ℓ₂ : ℝ) := by
            gcongr
        _ = ((m : ℝ) * ((M_a ^ 2 * (4 * π * M_D) / r) * (2 * Real.sqrt (5 * π)))) /
              (ℓ₂ : ℝ) := by ring
    have hsum_bd : ‖trainedDirectCoeffExact (w t) (D t) ℓ₂ j +
        trainedRotationCoeffExact (a t) (w t) (D t) ℓ₂ j‖ ≤ K / (ℓ₂ : ℝ) := by
      refine (norm_add_le _ _).trans ((add_le_add hC_bd hG_bd).trans_eq ?_)
      dsimp only [K]; ring
    have hℓ_pos : (0 : ℝ) < (ℓ₂ : ℝ) := Nat.cast_pos.mpr hℓ₂_1
    have hK_lt : K / (ℓ₂ : ℝ) < c₀ := by
      have hN_le : (N : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast (le_max_left N (ℓ₁ + 1)).trans hℓ₂
      have hlt_l : K / c₀ < (ℓ₂ : ℝ) := hN.trans_le hN_le
      rwa [div_lt_iff₀ hℓ_pos, ← div_lt_iff₀' hc₀]
    rw [adheresFPMagnitude_iff]
    exact ⟨hlt, (hsum_bd.trans_lt hK_lt).trans_le hlow⟩

/-- Refutation of an unqualified large-$\ell$ Frequency Principle over all pairs $\ell_1 < \ell_2$
for the representative-point operators: even with $a_0 = 1$, $w_0 = e_3$, $D \equiv 1$, and
non-vanishing even modes, odd-degree vanishing at $\ell_1 = 2L + 3$ forces `ViolatesFP` against
$\ell_2 = 2L + 4$ for arbitrarily large $L$. -/
theorem not_eventually_forall_adheresFPMagnitude_trainedCoeff :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τStar : Fin 1 → ℝ := ![π / 4]
    let φStar : Fin 1 → ℝ := ![0]
    let τDag : Fin 1 → ℝ := ![0]
    let φDag : Fin 1 → ℝ := ![0]
    ¬ ∃ L : ℕ, ∀ ℓ₁ : ℕ, L ≤ ℓ₁ → ∀ ℓ₂ : ℕ, ℓ₁ < ℓ₂ →
      AdheresFPMagnitude
        (fun ℓ m ↦ trainedDirectCoeff w D τStar φStar ℓ m +
          trainedRotationCoeff a w D τDag φDag ℓ m)
        0 ℓ₁ ℓ₂ := by
  intro a w D τStar φStar τDag φDag ⟨L, hL⟩
  have hadh := hL (2 * L + 3) (by omega) (2 * (L + 2)) (by omega)
  rw [adheresFPMagnitude_iff, trainedDirectCoeff_two_mul_add_three,
    trainedRotationCoeff_two_mul_add_three, add_zero, norm_zero] at hadh
  have havg : hemisphereAvgVec 0 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hG0 : trainedRotationCoeff a w D τDag φDag (2 * (L + 2)) 0 = 0 := by
    rw [trainedRotationCoeff_apply, Fin.sum_univ_one]
    simp [τDag, φDag, havg]
  have hC0 : trainedDirectCoeff w D τStar φStar (2 * (L + 2)) 0 =
      -((π * reluHarmonicCoeff (2 * (L + 2)) : ℝ) : ℂ) := by
    rw [trainedDirectCoeff_apply, Fin.sum_univ_one]
    simp [w, D, τStar, show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two,
      wignerZonal_northPole]
  have hne : reluHarmonicCoeff (2 * (L + 2)) ≠ 0 := by
    rw [ne_eq, reluHarmonicCoeff_eq_zero_iff]
    rintro ⟨k, hk⟩
    omega
  rw [hG0, add_zero, hC0, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg Real.pi_pos.le] at hadh
  have hpos : 0 < π * |reluHarmonicCoeff (2 * (L + 2))| :=
    mul_pos Real.pi_pos (abs_pos.mpr hne)
  linarith [hadh.2]

/-- Refutation of an unqualified large-$\ell$ Frequency Principle over all pairs $\ell_1 < \ell_2$
for the exact surface-integral operators: with $a_0 = 1$, $w_0 = e_3$, and $D \equiv 1$, odd-degree
vanishing at $\ell_1 = 2L + 3$ forces `ViolatesFP` against $\ell_2 = 2L + 4$ for arbitrarily large
$L$. -/
theorem not_eventually_forall_adheresFPMagnitude_trainedCoeffExact :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let D : S2 → ℝ := sphereError ![0] ![northPole] (fun _ ↦ (-1 : ℝ))
    ¬ ∃ L : ℕ, ∀ ℓ₁ : ℕ, L ≤ ℓ₁ → ∀ ℓ₂ : ℕ, ℓ₁ < ℓ₂ →
      AdheresFPMagnitude
        (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m + trainedRotationCoeffExact a w D ℓ m)
        0 ℓ₁ ℓ₂ := by
  intro a w D ⟨L, hL⟩
  have hadh := hL (2 * L + 3) (by omega) (2 * (L + 2)) (by omega)
  rw [adheresFPMagnitude_iff, trainedDirectCoeffExact_two_mul_add_three,
    trainedRotationCoeffExact_two_mul_add_three, add_zero, norm_zero] at hadh
  have hG0 : trainedRotationCoeffExact a w D (2 * (L + 2)) 0 = 0 := by
    rw [trainedRotationCoeffExact_eq_activeHemisphereMoment, Fin.sum_univ_one]
    simp only [a, w, D, Matrix.cons_val_zero, one_pow, Complex.ofReal_one,
      activeHemisphereMoment_northPole_const_neg_one,
      fderiv_const_mul_wignerZonal _ (2 * (L + 2)) 0 northPole_ne_zero, map_smul,
      fderiv_wignerZonal_self (2 * (L + 2)) 0 northPole_ne_zero, smul_zero, mul_zero, neg_zero]
  have hD1 : D = fun _ ↦ (1 : ℝ) := by ext ω; simp [D]
  have hC0 : trainedDirectCoeffExact w D (2 * (L + 2)) 0 =
      -((π * reluHarmonicCoeff (2 * (L + 2)) : ℝ) : ℂ) := by
    rw [trainedDirectCoeffExact_apply, Fin.sum_univ_one]
    simp [w, hD1, integral_relu_inner_sphere norm_northPole, wignerZonal_northPole]
  have hne : reluHarmonicCoeff (2 * (L + 2)) ≠ 0 := by
    rw [ne_eq, reluHarmonicCoeff_eq_zero_iff]
    rintro ⟨k, hk⟩
    omega
  rw [hG0, add_zero, hC0, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg Real.pi_pos.le] at hadh
  have hpos : 0 < π * |reluHarmonicCoeff (2 * (L + 2))| :=
    mul_pos Real.pi_pos (abs_pos.mpr hne)
  linarith [hadh.2]

end Papers.arxiv_2508_17323
