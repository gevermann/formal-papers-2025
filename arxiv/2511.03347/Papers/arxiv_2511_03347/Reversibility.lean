module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03347.CovariantOperators

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Algebraic Conditions for Multivariate Langevin Reversibility

This module formalizes Section 3 (Step 4) and Section 3.1 (together with the corresponding claims
in Section 1.3) of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean
axioms:

1. **Riemannian-Gibbs algebraic reversibility criterion (`MainThmKlimGeo`)**:
   `gibbsReversibilityCondition` and `mainThmKlimGeo`, proving that
   `langevinLambdaGenerator lam V σ` is reversible on $C_c^\infty(\mathbb{R}^d)$ with respect to
   `diffusionGibbsMeasure Z_V V σ` if and only if
   $(2\lambda - 1)\,\nabla^c \cdot (\sigma\sigma^\top) = 2\lambda\,\sigma\,(\nabla^c \cdot
   \sigma^\top)$ everywhere.
2. **Itô, Stratonovich, and Klimontovich specializations**:
   - Itô ($\lambda = 0$): `rowCovDiv σ (diffusionMatrix σ) = 0`, equivalent to Euclidean harmonic
     coordinates (`eq.harmonic`).
   - Stratonovich ($\lambda = 1/2$): $\sigma\,(\nabla^c \cdot \sigma^\top) = 0$, which holds
     automatically in dimension $d = m = 1$ (`rowCovDiv_transpose_oneDim_eq_zero`).
   - Klimontovich ($\lambda = 1$): $\nabla^c \cdot (\sigma\sigma^\top) =
     2\sigma\,(\nabla^c \cdot \sigma^\top)$.
3. **Flat-Gibbs characterization and automatic $\lambda = 1$ reversibility**:
   `flatGibbsMeasure`, `flatGibbsReversibilityCondition`,
   `isReversibleFor_langevinLambdaGenerator_flatGibbs_iff`, and automatic flat-Gibbs
   reversibility at $\lambda = 1$ in $d = 1$, for diagonal $\sigma(x)$, and for constant orthogonal
   conjugates $U D(x) U^\top$.
4. **Counterexamples to 1D and diagonal Riemannian-Gibbs claims**:
   Using smooth uniformly elliptic `sinPerturbedVol1D` and `sinPerturbedDiag2D`, we refute the
   non-constancy claim for 1D Stratonovich reversibility (`main.tex:180`) and the automatic
   1D/diagonal Klimontovich Riemannian-Gibbs claims (`main.tex:185, 635, 637-643`).

## Main declarations

* `Papers.arxiv_2511_03347.gibbsReversibilityCondition`
* `Papers.arxiv_2511_03347.mainThmKlimGeo`
* `Papers.arxiv_2511_03347.isReversibleFor_langevinLambdaGenerator_ito_iff_harmonic`
* `Papers.arxiv_2511_03347.rowCovDiv_transpose_oneDim_eq_zero`
* `Papers.arxiv_2511_03347.flatGibbsMeasure`,
  `Papers.arxiv_2511_03347.flatGibbsReversibilityCondition`,
  `Papers.arxiv_2511_03347.isReversibleFor_langevinLambdaGenerator_flatGibbs_iff`
* `Papers.arxiv_2511_03347.sinPerturbedVol1D`,
  `Papers.arxiv_2511_03347.sinPerturbedVol1D_stratonovich_reversible_and_nonconstant`,
  `Papers.arxiv_2511_03347.not_gibbsReversibilityCondition_klimontovich_sinPerturbedVol1D`,
  `Papers.arxiv_2511_03347.not_gibbsReversibilityCondition_klimontovich_sinPerturbedDiag2D`

## Source correspondence

Corresponds to `main.tex`:
* Section 1.3 (`main.tex:169-187`) and Section 3 (`main.tex:525-650`).

## Formalization Notes

* `main.tex:180`: claims $\sigma(\nabla^c \cdot \sigma^\top) = 0$ fails in $d = 1$ unless
  $\sigma$ is constant; refuted by `sinPerturbedVol1D_stratonovich_reversible_and_nonconstant`.
* `main.tex:185, 635, 637-643`: claims $\nabla^c \cdot (\sigma\sigma^\top) =
  2\sigma(\nabla^c \cdot \sigma^\top)$ holds automatically in $d = 1$ and for diagonal/orthogonal
  conjugate $\sigma$; refuted with respect to `diffusionGibbsMeasure` by
  `not_gibbsReversibilityCondition_klimontovich_sinPerturbedVol1D` and
  `not_gibbsReversibilityCondition_klimontovich_sinPerturbedDiag2D` (the automatic identities hold
  instead for `flatGibbsMeasure`).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory
open scoped ContDiff

/-! ### Private analytic and continuity helpers -/

private lemma coordPartial_mul_at_rev {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single i (1 : ℝ)) hF hG

private lemma coordPartial_finset_sum_rev {d : ℕ} {ι : Type*} (s : Finset ι) (i : Fin d)
    {F : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordPartial i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, coordPartial i (F k) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [coordPartial_const]
  | @insert a s ha ih =>
    have hadd := vecFieldAct_add_of_lineDifferentiableAt (fun _ : Fin d → ℝ ↦ Pi.single i (1 : ℝ))
      (hF a (Finset.mem_insert_self a s)).lineDifferentiableAt
      (DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)).lineDifferentiableAt
    simp only [Finset.sum_insert ha, vecFieldAct_apply, ← coordPartial_apply] at hadd ⊢
    rw [hadd, ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

private lemma isSymm_diffusionMatrix_entry_rev {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    diffusionMatrix σ x i j = diffusionMatrix σ x j i := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm σ x).eq j) i

private lemma contDiff_diffusionMatrix_entry_rev {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ n (fun y ↦ σ y i ℓ)) (i j : Fin d) :
    ContDiff ℝ n (fun y ↦ diffusionMatrix σ y i j) := by
  simp_rw [diffusionMatrix_entry]
  exact ContDiff.sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

private lemma continuous_coordPartial_of_contDiff_one_rev {d : ℕ} (i : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (coordPartial i F) := by
  rw [show coordPartial i F =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ F y) from
    funext fun y ↦ by
      rw [coordPartial_apply, (hF.differentiable one_ne_zero y).lineDeriv_eq_fderiv]; rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private lemma continuous_sum_fn_rev {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma continuous_euclideanRowDiv {d : ℕ} {r : Type*}
    {A : (Fin d → ℝ) → Matrix r (Fin d) ℝ}
    (hA : ∀ j (i : Fin d), ContDiff ℝ 1 (fun x ↦ A x j i)) (j : r) :
    Continuous (fun x ↦ euclideanRowDiv A x j) := by
  simp_rw [euclideanRowDiv_apply]
  exact continuous_sum_fn_rev _ fun i _ ↦ continuous_coordPartial_of_contDiff_one_rev i (hA j i)

private lemma continuous_rowCovDiv {d m : ℕ} {r : Type*}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {A : (Fin d → ℝ) → Matrix r (Fin d) ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i ℓ))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef)
    (hA : ∀ j (i : Fin d), ContDiff ℝ 1 (fun x ↦ A x j i)) (j : r) :
    Continuous (fun x ↦ rowCovDiv σ A x j) := by
  have hρ := contDiff_riemannianVolDensity hσ hpos
  have hρ_pos : ∀ x, riemannianVolDensity σ x ≠ 0 :=
    fun x ↦ (riemannianVolDensity_pos (hpos x)).ne'
  have hσ_diff : ∀ x i ℓ, DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x :=
    fun x i ℓ ↦ (hσ i ℓ).differentiable one_ne_zero x
  have hfun : (fun x ↦ rowCovDiv σ A x j) = fun x ↦ euclideanRowDiv A x j + ∑ k : Fin d,
      ((riemannianVolDensity σ x)⁻¹ * coordPartial k (riemannianVolDensity σ) x) * A x j k := by
    ext x
    simp only [rowCovDiv_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial (hσ_diff x) (hpos x) k]
  rw [hfun]
  refine (continuous_euclideanRowDiv hA j).add (continuous_sum_fn_rev _ fun k _ ↦ ?_)
  exact ((hρ.continuous.inv₀ hρ_pos).mul
    (continuous_coordPartial_of_contDiff_one_rev k hρ)).mul (hA j k).continuous

private lemma eq_zero_of_forall_bump_sq_integral_eq_zero_fin {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : Continuous K)
    (hzero : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, K x * ψ x ^ 2 = 0)
    (x₀ : Fin d → ℝ) : K x₀ = 0 := by
  suffices hpos_case : ∀ {F : (Fin d → ℝ) → ℝ}, Continuous F →
      (∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        ∫ x, F x * ψ x ^ 2 = 0) →
      ¬ 0 < F x₀ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hpos_case (F := fun x ↦ -K x) hK.neg (fun ψ h1 h2 ↦ ?_) (neg_pos.mpr hlt)
      have heq : (fun x ↦ -K x * ψ x ^ 2) = fun x ↦ -(K x * ψ x ^ 2) := funext fun _ ↦ by ring
      rw [heq, integral_neg, hzero ψ h1 h2, neg_zero]
    · exact hpos_case hK hzero hgt
  intro F hF hF0 hFx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hF) x₀ hFx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hnonneg : ∀ x, 0 ≤ F x * ((b x) * (b x)) := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ (r / 2)
    · exact mul_nonneg (hball (Metric.closedBall_subset_ball (by linarith) hx)).le
        (mul_self_nonneg _)
    · rw [← b.tsupport_eq] at hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hb_supp2 : HasCompactSupport (fun x ↦ b x * b x) := b.hasCompactSupport.mul_left
  have hpos : 0 < ∫ x, F x * (b x * b x) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (hF.mul (b.continuous.mul b.continuous))
      ((hF.mul (b.continuous.mul b.continuous)).integrable_of_hasCompactSupport hb_supp2.mul_left)
      hnonneg (x := x₀) ?_
    have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    rw [hb1]
    linarith
  have hb0 := hF0 b b.contDiff b.hasCompactSupport
  simp_rw [sq] at hb0
  linarith

private lemma isReversibleFor_iff_residual_eq_zero {d : ℕ}
    {L L₀ : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ}
    {w : (Fin d → ℝ) → ℝ} {R : (Fin d → ℝ) → Fin d → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_cont : Continuous w)
    (hrev₀ : IsReversibleFor L₀ (smoothCompactSupport d)
      ((volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (w x))))
    (hR_cont : ∀ i : Fin d, Continuous (fun x ↦ R x i))
    (hdiff : ∀ f ∈ smoothCompactSupport d, ∀ x,
      L f x - L₀ f x = dotProduct (R x) (euclidGrad f x)) :
    IsReversibleFor L (smoothCompactSupport d)
        ((volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (w x))) ↔
      ∀ x, R x = 0 := by
  let μ : Measure (Fin d → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_cont.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ENNReal.ofReal (w x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [isReversibleFor_iff] at hrev₀ ⊢
  constructor
  · intro hrev x₀
    ext j
    let K : (Fin d → ℝ) → ℝ := fun x ↦ R x j * w x
    have hK_cont : Continuous K := (hR_cont j).mul hw_cont
    have hK0 : K x₀ = 0 := by
      refine eq_zero_of_forall_bump_sq_integral_eq_zero_fin hK_cont (fun φ hφd hφs ↦ ?_) x₀
      let f : (Fin d → ℝ) → ℝ := fun x ↦ (x j - x₀ j) * φ x
      have hf_mem : f ∈ smoothCompactSupport d := mem_smoothCompactSupport_iff.mpr
        ⟨((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).sub contDiff_const).mul hφd, hφs.mul_left⟩
      have hφ_mem : φ ∈ smoothCompactSupport d := mem_smoothCompactSupport_iff.mpr ⟨hφd, hφs⟩
      have hi1 : Integrable (fun x ↦ f x * L φ x - f x * L₀ φ x) μ :=
        (hrev.1 f hf_mem φ hφ_mem).sub (hrev₀.1 f hf_mem φ hφ_mem)
      have hi2 : Integrable (fun x ↦ φ x * L f x - φ x * L₀ f x) μ :=
        (hrev.1 φ hφ_mem f hf_mem).sub (hrev₀.1 φ hφ_mem f hf_mem)
      have hint1 : (∫ x, f x * L φ x - f x * L₀ φ x ∂μ) =
          ∫ x, φ x * L f x - φ x * L₀ f x ∂μ := by
        rw [integral_sub (hrev.1 f hf_mem φ hφ_mem) (hrev₀.1 f hf_mem φ hφ_mem),
          integral_sub (hrev.1 φ hφ_mem f hf_mem) (hrev₀.1 φ hφ_mem f hf_mem),
          hrev.2 f hf_mem φ hφ_mem, hrev₀.2 f hf_mem φ hφ_mem]
      have hμ_zero : ∫ x, (f x * L φ x - f x * L₀ φ x) - (φ x * L f x - φ x * L₀ f x) ∂μ =
          0 := by
        rw [integral_sub hi1 hi2, sub_eq_zero.mpr hint1]
      have hdf_cp : ∀ (x : Fin d → ℝ) (i : Fin d), coordPartial i f x =
          (if j = i then (1 : ℝ) else 0) * φ x + (x j - x₀ j) * coordPartial i φ x := by
        intro x i
        have hlin : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ y j - x₀ j) x :=
          (differentiable_apply j x).sub (differentiableAt_const _)
        have hcp_lin : coordPartial i (fun y : Fin d → ℝ ↦ y j - x₀ j) x =
            if j = i then 1 else 0 := by
          rw [coordPartial_eq_deriv_update]
          by_cases hji : j = i
          · subst hji
            have heq : (fun t : ℝ ↦ Function.update x j t j - x₀ j) = fun t ↦ t - x₀ j :=
              funext fun t ↦ by simp
            rw [heq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            exact ((hasDerivAt_id (x j)).sub_const (x₀ j)).deriv
          · have heq : (fun t : ℝ ↦ Function.update x i t j - x₀ j) = fun _ ↦ x j - x₀ j :=
              funext fun t ↦ by simp [hji]
            rw [heq, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), deriv_const]
        have hcp := coordPartial_mul_at_rev i hlin (hφd.differentiable (by decide) x)
        simpa [f, hcp_lin] using hcp
      have hpt : ∀ x : Fin d → ℝ,
          (f x * L φ x - f x * L₀ φ x) - (φ x * L f x - φ x * L₀ f x) =
            -(R x j * φ x ^ 2) := fun x ↦ by
        have h1 : f x * L φ x - f x * L₀ φ x = f x * dotProduct (R x) (euclidGrad φ x) := by
          rw [← mul_sub, hdiff φ hφ_mem x]
        have h2 : φ x * L f x - φ x * L₀ f x = φ x * dotProduct (R x) (euclidGrad f x) := by
          rw [← mul_sub, hdiff f hf_mem x]
        rw [h1, h2]
        simp only [dotProduct, euclidGrad_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hsum : (∑ i : Fin d, (f x * (R x i * coordPartial i φ x) -
            φ x * (R x i * coordPartial i f x))) = ∑ i : Fin d,
            -(R x i * (if j = i then φ x ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hdf_cp x i]
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte, one_mul, f]; ring
          · simp only [hji, ↓reduceIte, zero_mul, zero_add, f]; ring
        rw [hsum, Finset.sum_neg_distrib]
        simp
      have hvol : ∫ x, (ENNReal.ofReal (w x)).toReal • -(R x j * φ x ^ 2) = 0 := by
        rw [← integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top]
        simpa only [hpt] using hμ_zero
      have hvol' : (fun x ↦ (ENNReal.ofReal (w x)).toReal • -(R x j * φ x ^ 2)) =
          fun x ↦ -(K x * φ x ^ 2) := funext fun x ↦ by
        rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul]
        dsimp only [K]
        ring
      rw [hvol', integral_neg] at hvol
      linarith
    exact (mul_eq_zero.mp hK0).resolve_right (hw_pos x₀).ne'
  · intro hR
    have hL_eq : ∀ g ∈ smoothCompactSupport d, ∀ x, L g x = L₀ g x := fun g hg x ↦ by
      have h := hdiff g hg x
      rw [hR x, zero_dotProduct, sub_eq_zero] at h
      exact h
    refine ⟨fun f hf g hg ↦ ?_, fun f hf g hg ↦ ?_⟩
    · have hcongr : (fun x ↦ f x * L g x) = fun x ↦ f x * L₀ g x :=
        funext fun x ↦ by rw [hL_eq g hg x]
      rw [hcongr]
      exact hrev₀.1 f hf g hg
    · have h1 : (fun x ↦ f x * L g x) = fun x ↦ f x * L₀ g x :=
        funext fun x ↦ by rw [hL_eq g hg x]
      have h2 : (fun x ↦ g x * L f x) = fun x ↦ g x * L₀ f x :=
        funext fun x ↦ by rw [hL_eq f hf x]
      rw [h1, h2]
      exact hrev₀.2 f hf g hg

/-! ### Main Riemannian-Gibbs reversibility theorem (`MainThmKlimGeo`) -/

/-- Algebraic reversibility condition (`eq: geom cons`) for `langevinLambdaGenerator` with respect
to `diffusionGibbsMeasure`:
$(2\lambda - 1)\,\nabla^c \cdot (\sigma\sigma^\top)(x) =
2\lambda\,\sigma(x)\,(\nabla^c \cdot \sigma^\top)(x)$. -/
def gibbsReversibilityCondition {d m : ℕ} (lam : ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) : Prop :=
  (2 * lam - 1) • rowCovDiv σ (diffusionMatrix σ) x =
    (2 * lam) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x)

/-- Definitional function equality for `gibbsReversibilityCondition`. -/
theorem gibbsReversibilityCondition_def {d m : ℕ} (lam : ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    gibbsReversibilityCondition lam σ = fun x ↦
      (2 * lam - 1) • rowCovDiv σ (diffusionMatrix σ) x =
        (2 * lam) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x) := by rfl

/-- Pointwise logical characterization of `gibbsReversibilityCondition`. -/
@[simp, grind =] theorem gibbsReversibilityCondition_apply {d m : ℕ} (lam : ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    gibbsReversibilityCondition lam σ x ↔
      (2 * lam - 1) • rowCovDiv σ (diffusionMatrix σ) x =
        (2 * lam) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x) := by rfl

private lemma langevinLambdaGenerator_sub_gibbsGenerator_eq {d m : ℕ} (lam : ℝ)
    (V : (Fin d → ℝ) → ℝ) {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    langevinLambdaGenerator lam V σ f x - gibbsGenerator V σ f x =
      dotProduct ((2 * lam - 1) • rowCovDiv σ (diffusionMatrix σ) x -
          (2 * lam) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x))
        (euclidGrad f x) := by
  rw [langevinLambdaGenerator_eq_laplaceBeltrami_add lam V hσ hpos hf, gibbsGenerator_apply,
    langevinCorrectedDrift_eq_rowCovDiv lam V hσ hpos]
  simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

/-- Main reversibility theorem (`MainThmKlimGeo`, `eq: geom cons`): the $\lambda$-Langevin
generator is reversible on $C_c^\infty(\mathbb{R}^d)$ with respect to `diffusionGibbsMeasure` if
and only if `gibbsReversibilityCondition lam σ x` holds for every $x \in \mathbb{R}^d$. -/
theorem mainThmKlimGeo {d m : ℕ} (lam : ℝ) {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (langevinLambdaGenerator lam V σ) (smoothCompactSupport d)
        (diffusionGibbsMeasure Z_V V σ) ↔
      ∀ x, gibbsReversibilityCondition lam σ x := by
  let w : (Fin d → ℝ) → ℝ := fun x ↦ Z_V⁻¹ * Real.exp (-V x) * riemannianVolDensity σ x
  let R : (Fin d → ℝ) → Fin d → ℝ := fun x ↦
    (2 * lam - 1) • rowCovDiv σ (diffusionMatrix σ) x -
      (2 * lam) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x)
  have hw_pos : ∀ x, 0 < w x := fun x ↦
    mul_pos (mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)) (riemannianVolDensity_pos (hpos x))
  have hw_cont : Continuous w :=
    (continuous_const.mul (Real.contDiff_exp.comp hV.neg).continuous).mul
      (contDiff_riemannianVolDensity hσ hpos).continuous
  have hrevG : IsReversibleFor (gibbsGenerator V σ) (smoothCompactSupport d)
      ((volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
    simpa only [diffusionGibbsMeasure_def, w] using isReversibleFor_gibbsGenerator hZ hV hσ hpos
  have hM_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ diffusionMatrix σ x i j) :=
    fun i j ↦ contDiff_diffusionMatrix_entry_rev hσ i j
  have hσT_c1 : ∀ (ℓ : Fin m) (i : Fin d), ContDiff ℝ 1 (fun x ↦ (σ x).transpose ℓ i) :=
    fun ℓ i ↦ by simpa only [Matrix.transpose_apply] using hσ i ℓ
  have hR_cont : ∀ i : Fin d, Continuous (fun x ↦ R x i) := fun i ↦ by
    simp only [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (continuous_const.mul (continuous_rowCovDiv hσ hpos hM_c1 i)).sub
      (continuous_const.mul (continuous_sum_fn_rev _ fun ℓ _ ↦
        (hσ i ℓ).continuous.mul (continuous_rowCovDiv hσ hpos hσT_c1 ℓ)))
  have hdiff : ∀ f ∈ smoothCompactSupport d, ∀ x,
      langevinLambdaGenerator lam V σ f x - gibbsGenerator V σ f x =
        dotProduct (R x) (euclidGrad f x) := fun f hf x ↦
    langevinLambdaGenerator_sub_gibbsGenerator_eq lam V
      (fun i ℓ ↦ (hσ i ℓ).differentiable one_ne_zero x) (hpos x)
      (((mem_smoothCompactSupport_iff.mp hf).1).of_le (by simp)).contDiffAt
  have heq_iff := isReversibleFor_iff_residual_eq_zero hw_pos hw_cont hrevG hR_cont hdiff
  rw [diffusionGibbsMeasure_def]
  change IsReversibleFor (langevinLambdaGenerator lam V σ) (smoothCompactSupport d)
      ((volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (w x))) ↔
    ∀ x, gibbsReversibilityCondition lam σ x
  rw [heq_iff]
  exact forall_congr' fun x ↦ by rw [gibbsReversibilityCondition_apply, sub_eq_zero]

/-! ### Itô, Stratonovich, and Klimontovich Riemannian-Gibbs corollaries -/

/-- Itô ($\lambda = 0$) specialization of `gibbsReversibilityCondition`:
$\nabla^c \cdot (\sigma\sigma^\top)(x) = 0$. -/
theorem gibbsReversibilityCondition_ito_iff {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    gibbsReversibilityCondition 0 σ x ↔ rowCovDiv σ (diffusionMatrix σ) x = 0 := by
  rw [gibbsReversibilityCondition_apply]
  simp only [mul_zero, zero_sub, neg_one_smul, zero_smul, neg_eq_zero]

/-- Itô ($\lambda = 0$) Riemannian-Gibbs reversibility (`eq: geomcond ito`). -/
theorem isReversibleFor_langevinLambdaGenerator_ito_iff {d m : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (langevinLambdaGenerator 0 V σ) (smoothCompactSupport d)
        (diffusionGibbsMeasure Z_V V σ) ↔
      ∀ x, rowCovDiv σ (diffusionMatrix σ) x = 0 := by
  rw [mainThmKlimGeo 0 hZ hV hσ hpos]
  exact forall_congr' fun x ↦ gibbsReversibilityCondition_ito_iff σ x

/-- Harmonic Euclidean coordinates characterization of Itô Riemannian-Gibbs reversibility
(`eq.harmonic`): $\sum_{i, k} \Gamma^j_{ik}(x)\,M^{ik}(x) = 0$ for all $x, j$. -/
theorem isReversibleFor_langevinLambdaGenerator_ito_iff_harmonic {d m : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (langevinLambdaGenerator 0 V σ) (smoothCompactSupport d)
        (diffusionGibbsMeasure Z_V V σ) ↔
      ∀ (x : Fin d → ℝ) (j : Fin d),
        ∑ i : Fin d, ∑ k : Fin d, christoffelCoord σ x i k j * diffusionMatrix σ x i k = 0 := by
  rw [isReversibleFor_langevinLambdaGenerator_ito_iff hZ hV hσ hpos]
  refine forall_congr' fun x ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [rowCovDiv_diffusionMatrix_eq_neg_sum_christoffel
    (fun i ℓ ↦ (hσ i ℓ).differentiable one_ne_zero x) (hpos x) j, Pi.zero_apply, neg_eq_zero]

/-- Stratonovich ($\lambda = 1/2$) specialization of `gibbsReversibilityCondition`:
$\sigma(x)\,(\nabla^c \cdot \sigma^\top)(x) = 0$. -/
theorem gibbsReversibilityCondition_stratonovich_iff {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    gibbsReversibilityCondition (1 / 2 : ℝ) σ x ↔
      σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0 := by
  rw [gibbsReversibilityCondition_apply]
  have h1 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have h2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h1, h2, zero_smul, one_smul, eq_comm]

/-- Stratonovich ($\lambda = 1/2$) Riemannian-Gibbs reversibility (`eq: geom Strato cond`). -/
theorem isReversibleFor_langevinLambdaGenerator_stratonovich_iff {d m : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (langevinLambdaGenerator (1 / 2 : ℝ) V σ) (smoothCompactSupport d)
        (diffusionGibbsMeasure Z_V V σ) ↔
      ∀ x, σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0 := by
  rw [mainThmKlimGeo (1 / 2 : ℝ) hZ hV hσ hpos]
  exact forall_congr' fun x ↦ gibbsReversibilityCondition_stratonovich_iff σ x

/-- In one space and noise dimension ($d = 1, m = 1$), the Christoffel trace satisfies
$\Gamma^0_{00}(x) = -\partial_0 \sigma_{00}(x) / \sigma_{00}(x)$, so $\nabla^c \cdot \sigma^\top$
vanishes identically for every differentiable nondegenerate $\sigma$. -/
theorem rowCovDiv_transpose_oneDim_eq_zero {σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ}
    {x : Fin 1 → ℝ} (hσ : DifferentiableAt ℝ (fun y ↦ σ y 0 0) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    rowCovDiv σ (fun y ↦ (σ y).transpose) x = 0 := by
  have hs_ne : σ x 0 0 ≠ 0 := by
    have hM0 : 0 < diffusionMatrix σ x 0 0 := by
      have hne : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) ≠ 0 := by simp
      simpa [dotProduct_single] using hpos.dotProduct_mulVec_pos hne
    rw [diffusionMatrix_entry, Fin.sum_univ_one] at hM0
    intro h0
    simp [h0] at hM0
  have hω : ∀ y : Fin 1 → ℝ, omegaM σ y = ((σ y 0 0) ^ 2)⁻¹ := fun y ↦ by
    rw [omegaM_eq_det_inv, Matrix.det_fin_one, diffusionMatrix_entry, Fin.sum_univ_one, sq]
  have hcp_log : coordPartial 0 (fun y ↦ Real.log (omegaM σ y)) x =
      -2 * (coordPartial 0 (fun y ↦ σ y 0 0) x / σ x 0 0) := by
    let u : ℝ → ℝ := fun t ↦ σ (Function.update x 0 t) 0 0
    have hu_diff : DifferentiableAt ℝ u (x 0) :=
      (by simpa only [Function.update_eq_self] using hσ :
        DifferentiableAt ℝ (fun y ↦ σ y 0 0) (Function.update x 0 (x 0))).comp (x 0)
        (differentiable_update_coord x 0).differentiableAt
    have hu_deriv : HasDerivAt u (coordPartial 0 (fun y ↦ σ y 0 0) x) (x 0) := by
      rw [coordPartial_eq_deriv_update]
      exact hu_diff.hasDerivAt
    have hsq : HasDerivAt (fun t ↦ u t ^ 2) (2 * u (x 0) * coordPartial 0 (fun y ↦ σ y 0 0) x)
        (x 0) := by
      simpa [mul_assoc] using hu_deriv.fun_pow 2
    have hu0 : u (x 0) = σ x 0 0 := by simp [u]
    have hinv : HasDerivAt (fun t ↦ (u t ^ 2)⁻¹)
        (-(2 * u (x 0) * coordPartial 0 (fun y ↦ σ y 0 0) x) / (u (x 0) ^ 2) ^ 2) (x 0) :=
      hsq.inv (by rw [hu0]; exact pow_ne_zero 2 hs_ne)
    have hlog := hinv.log (by rw [hu0]; exact inv_ne_zero (pow_ne_zero 2 hs_ne))
    rw [coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ Real.log (omegaM σ (Function.update x 0 t))) =
        fun t ↦ Real.log ((u t ^ 2)⁻¹) := funext fun t ↦ by rw [hω]
    rw [heq, hlog.deriv, hu0]
    field_simp [hs_ne]
  have hchr : christoffelCoord σ x 0 0 0 = -(coordPartial 0 (fun y ↦ σ y 0 0) x / σ x 0 0) := by
    have htr := christoffelCoord_trace_eq_half_coordPartial_log_omegaM
      (fun i ℓ ↦ by
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim ℓ 0
        exact hσ)
      hpos 0
    rw [Fin.sum_univ_one, hcp_log] at htr
    rw [htr]
    ring
  ext j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [rowCovDiv_apply, euclideanRowDiv_apply, Fin.sum_univ_one, hchr, Pi.zero_apply]
  simp_rw [Matrix.transpose_apply]
  field_simp [hs_ne]
  ring

/-- In dimension $d = m = 1$, Stratonovich ($\lambda = 1/2$) Langevin dynamics is automatically
reversible with respect to `diffusionGibbsMeasure` for every $C^1$ potential $V$ and every
entrywise $C^1$ positive-definite $\sigma$. -/
theorem isReversibleFor_langevinLambdaGenerator_stratonovich_oneDim {Z_V : ℝ}
    {V : (Fin 1 → ℝ) → ℝ} {σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i j : Fin 1), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (langevinLambdaGenerator (1 / 2 : ℝ) V σ) (smoothCompactSupport 1)
      (diffusionGibbsMeasure Z_V V σ) := by
  rw [isReversibleFor_langevinLambdaGenerator_stratonovich_iff hZ hV hσ hpos]
  intro x
  rw [rowCovDiv_transpose_oneDim_eq_zero ((hσ 0 0).differentiable one_ne_zero x) (hpos x),
    Matrix.mulVec_zero]

/-- Klimontovich ($\lambda = 1$) specialization of `gibbsReversibilityCondition`:
$\nabla^c \cdot (\sigma\sigma^\top)(x) = 2\sigma(x)\,(\nabla^c \cdot \sigma^\top)(x)$. -/
theorem gibbsReversibilityCondition_klimontovich_iff {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    gibbsReversibilityCondition 1 σ x ↔
      rowCovDiv σ (diffusionMatrix σ) x =
        (2 : ℝ) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x) := by
  rw [gibbsReversibilityCondition_apply]
  have h1 : 2 * (1 : ℝ) - 1 = 1 := by norm_num
  have h2 : 2 * (1 : ℝ) = 2 := by norm_num
  rw [h1, h2, one_smul]

/-- Klimontovich ($\lambda = 1$) Riemannian-Gibbs reversibility (`eq: geom Klim cond`). -/
theorem isReversibleFor_langevinLambdaGenerator_klimontovich_iff {d m : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    IsReversibleFor (langevinLambdaGenerator 1 V σ) (smoothCompactSupport d)
        (diffusionGibbsMeasure Z_V V σ) ↔
      ∀ x, rowCovDiv σ (diffusionMatrix σ) x =
        (2 : ℝ) • (σ x *ᵥ rowCovDiv σ (fun y ↦ (σ y).transpose) x) := by
  rw [mainThmKlimGeo 1 hZ hV hσ hpos]
  exact forall_congr' fun x ↦ gibbsReversibilityCondition_klimontovich_iff σ x

/-- Exact 1D formula for the row covariant divergence of $M = \sigma\sigma^\top$:
$(\nabla^c \cdot M)_0(x) = \sigma_{00}(x)\,\partial_0 \sigma_{00}(x)$. -/
theorem rowCovDiv_diffusionMatrix_oneDim {σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ}
    {x : Fin 1 → ℝ} (hσ : DifferentiableAt ℝ (fun y ↦ σ y 0 0) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    rowCovDiv σ (diffusionMatrix σ) x 0 =
      σ x 0 0 * coordPartial 0 (fun y ↦ σ y 0 0) x := by
  have hsub := congrFun (rowCovDiv_sub_mulVec_transpose_eq_noiseDriftCorrection σ x) 0
  rw [rowCovDiv_transpose_oneDim_eq_zero hσ hpos, Matrix.mulVec_zero, Pi.sub_apply, Pi.zero_apply,
    sub_zero, noiseDriftCorrection_apply, Pi.sub_apply, euclideanRowDiv_apply, Fin.sum_univ_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, euclideanRowDiv_apply, Fin.sum_univ_one] at hsub
  simp_rw [Matrix.transpose_apply] at hsub
  have hentry : (fun y ↦ diffusionMatrix σ y 0 0) = fun y ↦ σ y 0 0 * σ y 0 0 :=
    funext fun y ↦ by rw [diffusionMatrix_entry, Fin.sum_univ_one]
  rw [hsub, hentry, coordPartial_mul_at_rev 0 hσ hσ]
  ring

/-! ### Flat-Gibbs reversibility characterization and automatic Klimontovich cases -/

/-- Flat Euclidean Gibbs measure $Z_V^{-1} e^{-V(x)}\,dx$ on $\mathbb{R}^d$. -/
noncomputable def flatGibbsMeasure {d : ℕ} (Z_V : ℝ) (V : (Fin d → ℝ) → ℝ) :
    Measure (Fin d → ℝ) :=
  (volume : Measure (Fin d → ℝ)).withDensity fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x))

/-- Definitional equality for `flatGibbsMeasure`. -/
theorem flatGibbsMeasure_def {d : ℕ} (Z_V : ℝ) (V : (Fin d → ℝ) → ℝ) :
    flatGibbsMeasure Z_V V =
      (volume : Measure (Fin d → ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x)) := by rfl

/-- Euclidean algebraic reversibility condition with respect to `flatGibbsMeasure`:
$(2\lambda - 1)\,\nabla \cdot (\sigma\sigma^\top)(x) =
2\lambda\,\sigma(x)\,(\nabla \cdot \sigma^\top)(x)$. -/
def flatGibbsReversibilityCondition {d m : ℕ} (lam : ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) : Prop :=
  (2 * lam - 1) • euclideanRowDiv (diffusionMatrix σ) x =
    (2 * lam) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x)

/-- Definitional function equality for `flatGibbsReversibilityCondition`. -/
theorem flatGibbsReversibilityCondition_def {d m : ℕ} (lam : ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    flatGibbsReversibilityCondition lam σ = fun x ↦
      (2 * lam - 1) • euclideanRowDiv (diffusionMatrix σ) x =
        (2 * lam) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x) := by rfl

/-- Pointwise logical characterization of `flatGibbsReversibilityCondition`. -/
@[simp, grind =] theorem flatGibbsReversibilityCondition_apply {d m : ℕ} (lam : ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    flatGibbsReversibilityCondition lam σ x ↔
      (2 * lam - 1) • euclideanRowDiv (diffusionMatrix σ) x =
        (2 * lam) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x) := by rfl

private lemma symmetricFluxGenerator_flat_eq {d m : ℕ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x)
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    symmetricFluxGenerator (fun y ↦ Real.exp (-V y)) (diffusionMatrix σ) f x =
      -dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) +
        dotProduct (euclideanRowDiv (diffusionMatrix σ) x) (euclidGrad f x) +
        ∑ i : Fin d, ∑ j : Fin d,
          diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x := by
  have hexp_pos : 0 < Real.exp (-V x) := Real.exp_pos _
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp (-V y)) x := hV.neg.exp
  have hM_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y i j) x :=
    fun i j ↦ by
      simp_rw [diffusionMatrix_entry]
      exact DifferentiableAt.fun_sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)
  have hgrad_diff : ∀ j : Fin d, DifferentiableAt ℝ (coordPartial j f) x := fun j ↦
    (((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (Pi.single j (1 : ℝ)))).congr_of_eventuallyEq
      (((hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by simp)).mono
        fun _ hy ↦ by rw [coordPartial_apply, hy.lineDeriv_eq_fderiv])
  have hcp_exp : ∀ i : Fin d, coordPartial i (fun y ↦ Real.exp (-V y)) x =
      -Real.exp (-V x) * coordPartial i V x := fun i ↦ by
    have hcomp := (Real.hasDerivAt_exp (-V x)).hasFDerivAt.comp x hV.neg.hasFDerivAt
    rw [coordPartial_apply, hexp_diff.lineDeriv_eq_fderiv]
    change (fderiv ℝ (Real.exp ∘ (-V)) x) (Pi.single i 1) = _
    rw [hcomp.fderiv]
    simp [coordPartial_apply, hV.lineDeriv_eq_fderiv, fderiv_neg, mul_comm]
  have hflux : ∀ i : Fin d, (Real.exp (-V x))⁻¹ * coordPartial i (fun y ↦ Real.exp (-V y) *
        ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y) x =
      -(coordPartial i V x * ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) +
        ∑ j : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
        ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x := by
    intro i
    have hG_diff : ∀ j : Fin d,
        DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y i j * coordPartial j f y) x :=
      fun j ↦ (hM_diff i j).mul (hgrad_diff j)
    rw [coordPartial_mul_at_rev i hexp_diff (DifferentiableAt.fun_sum fun j _ ↦ hG_diff j),
      hcp_exp i, coordPartial_finset_sum_rev Finset.univ i fun j _ ↦ hG_diff j,
      show (∑ j : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j * coordPartial j f y) x) =
          ∑ j : Fin d, (coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
            diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x) from
        Finset.sum_congr rfl fun j _ ↦ coordPartial_mul_at_rev i (hM_diff i j) (hgrad_diff j),
      Finset.sum_add_distrib, mul_add]
    have hcancel1 : (Real.exp (-V x))⁻¹ *
        (-Real.exp (-V x) * coordPartial i V x *
          ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) =
        -(coordPartial i V x * ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) := by
      field_simp [hexp_pos.ne']
    have hcancel2 : (Real.exp (-V x))⁻¹ *
        (Real.exp (-V x) * (∑ j : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j) x *
            coordPartial j f x +
          ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x)) =
        ∑ j : Fin d, coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x +
          ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x := by
      field_simp [hexp_pos.ne']
    rw [hcancel1, hcancel2, add_assoc]
  rw [symmetricFluxGenerator_apply, vecDiv_apply, Finset.mul_sum]
  simp_rw [hflux, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : (∑ i : Fin d, coordPartial i V x *
        ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial j f x) =
      dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) := by
    simp only [dotProduct, Matrix.mulVec, euclidGrad_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [isSymm_diffusionMatrix_entry_rev σ x i j]; ring
  have h2 : (∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (fun y ↦ diffusionMatrix σ y i j) x * coordPartial j f x) =
      dotProduct (euclideanRowDiv (diffusionMatrix σ) x) (euclidGrad f x) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, euclideanRowDiv_apply, euclidGrad_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun y ↦ diffusionMatrix σ y i j) = fun y ↦ diffusionMatrix σ y j i from
        funext fun y ↦ isSymm_diffusionMatrix_entry_rev σ y i j]
  rw [h1, h2]

/-- Exact characterization of reversibility of `langevinLambdaGenerator` on
$C_c^\infty(\mathbb{R}^d)$ with respect to `flatGibbsMeasure Z_V V`. -/
theorem isReversibleFor_langevinLambdaGenerator_flatGibbs_iff {d m : ℕ} (lam : ℝ) {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j)) :
    IsReversibleFor (langevinLambdaGenerator lam V σ) (smoothCompactSupport d)
        (flatGibbsMeasure Z_V V) ↔
      ∀ x, flatGibbsReversibilityCondition lam σ x := by
  let w : (Fin d → ℝ) → ℝ := fun x ↦ Z_V⁻¹ * Real.exp (-V x)
  let L₀ : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ :=
    symmetricFluxGenerator (fun y ↦ Real.exp (-V y)) (diffusionMatrix σ)
  let R : (Fin d → ℝ) → Fin d → ℝ := fun x ↦
    (2 * lam - 1) • euclideanRowDiv (diffusionMatrix σ) x -
      (2 * lam) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x)
  have hw_pos : ∀ x, 0 < w x := fun _ ↦ mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.contDiff_exp.comp hV.neg).continuous
  have hM_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ diffusionMatrix σ x i j) :=
    fun i j ↦ contDiff_diffusionMatrix_entry_rev hσ i j
  have hσT_c1 : ∀ (ℓ : Fin m) (i : Fin d), ContDiff ℝ 1 (fun x ↦ (σ x).transpose ℓ i) :=
    fun ℓ i ↦ by simpa only [Matrix.transpose_apply] using hσ i ℓ
  have hrev₀ : IsReversibleFor L₀ (smoothCompactSupport d)
      ((volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
    have hbase := isReversibleFor_symmetricFluxGenerator (Real.contDiff_exp.comp hV.neg)
      (fun _ ↦ Real.exp_pos _) hM_c1 (diffusionMatrix_isSymm σ)
    have hμ : (volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (w x)) =
        ENNReal.ofReal Z_V⁻¹ •
          (volume : Measure (Fin d → ℝ)).withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
      ext s hs
      rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
        ← lintegral_const_mul' (ENNReal.ofReal Z_V⁻¹) _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun hs fun x _ ↦ by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    rw [hμ, isReversibleFor_iff]
    rw [isReversibleFor_iff] at hbase
    refine ⟨fun f hf g hg ↦ (hbase.1 f hf g hg).smul_measure ENNReal.ofReal_ne_top,
      fun f hf g hg ↦ ?_⟩
    simp_rw [integral_smul_measure]
    congr 1
    exact hbase.2 f hf g hg
  have hR_cont : ∀ i : Fin d, Continuous (fun x ↦ R x i) := fun i ↦ by
    simp only [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (continuous_const.mul (continuous_euclideanRowDiv hM_c1 i)).sub
      (continuous_const.mul (continuous_sum_fn_rev _ fun ℓ _ ↦
        (hσ i ℓ).continuous.mul (continuous_euclideanRowDiv hσT_c1 ℓ)))
  have hdiff : ∀ f ∈ smoothCompactSupport d, ∀ x,
      langevinLambdaGenerator lam V σ f x - L₀ f x = dotProduct (R x) (euclidGrad f x) := by
    intro f hf x
    have hL₀ := symmetricFluxGenerator_flat_eq (hV.differentiable one_ne_zero x)
      (fun i ℓ ↦ (hσ i ℓ).differentiable one_ne_zero x)
      (((mem_smoothCompactSupport_iff.mp hf).1).of_le (by simp)).contDiffAt
    have hdrift : ∑ i : Fin d, langevinLambdaDrift lam V σ x i * coordPartial i f x =
        -dotProduct (diffusionMatrix σ x *ᵥ euclidGrad V x) (euclidGrad f x) +
          (2 * lam) * dotProduct (euclideanRowDiv (diffusionMatrix σ) x) (euclidGrad f x) -
          (2 * lam) * dotProduct (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x)
            (euclidGrad f x) := by
      have hdot : (∑ i : Fin d, langevinLambdaDrift lam V σ x i * coordPartial i f x) =
          dotProduct (langevinLambdaDrift lam V σ x) (euclidGrad f x) := by
        simp only [dotProduct, euclidGrad_apply]
      rw [hdot, langevinLambdaDrift_apply, noiseConvertedDrift_apply, noiseDriftCorrection_apply,
        sub_zero, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul, sub_dotProduct,
        mul_sub]
      ring
    have hR_dot : dotProduct (R x) (euclidGrad f x) =
        (2 * lam - 1) * dotProduct (euclideanRowDiv (diffusionMatrix σ) x) (euclidGrad f x) -
          (2 * lam) * dotProduct (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x)
            (euclidGrad f x) := by
      dsimp only [R]
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    dsimp only [L₀]
    rw [langevinLambdaGenerator_eq_coord_sum, hL₀, hdrift, hR_dot]
    ring
  rw [flatGibbsMeasure_def, isReversibleFor_iff_residual_eq_zero hw_pos hw_cont hrev₀ hR_cont hdiff]
  exact forall_congr' fun x ↦ by rw [flatGibbsReversibilityCondition_apply, sub_eq_zero]

/-- Klimontovich ($\lambda = 1$) flat-Gibbs condition:
$\nabla \cdot (\sigma\sigma^\top)(x) = 2\sigma(x)\,(\nabla \cdot \sigma^\top)(x)$. -/
theorem flatGibbsReversibilityCondition_klimontovich_iff {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    flatGibbsReversibilityCondition 1 σ x ↔
      euclideanRowDiv (diffusionMatrix σ) x =
        (2 : ℝ) • (σ x *ᵥ euclideanRowDiv (fun y ↦ (σ y).transpose) x) := by
  rw [flatGibbsReversibilityCondition_apply]
  have h1 : 2 * (1 : ℝ) - 1 = 1 := by norm_num
  have h2 : 2 * (1 : ℝ) = 2 := by norm_num
  rw [h1, h2, one_smul]

/-- In dimension $d = m = 1$, the flat-Gibbs Klimontovich reversibility condition holds
automatically for every differentiable $\sigma$. -/
theorem flatGibbsReversibilityCondition_klimontovich_oneDim
    {σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ} {x : Fin 1 → ℝ}
    (hσ : DifferentiableAt ℝ (fun y ↦ σ y 0 0) x) :
    flatGibbsReversibilityCondition 1 σ x := by
  rw [flatGibbsReversibilityCondition_klimontovich_iff]
  ext j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [euclideanRowDiv_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  simp_rw [Matrix.transpose_apply]
  rw [show (fun y ↦ diffusionMatrix σ y 0 0) = fun y ↦ σ y 0 0 * σ y 0 0 from
    funext fun y ↦ by rw [diffusionMatrix_entry, Fin.sum_univ_one], coordPartial_mul_at_rev 0 hσ hσ]
  ring

/-- In dimension $d = m = 1$, `langevinLambdaGenerator 1 V σ` is reversible on
$C_c^\infty(\mathbb{R})$ with respect to `flatGibbsMeasure Z_V V` for every $C^1$ potential $V$
and every entrywise $C^1$ volatility $\sigma$. -/
theorem isReversibleFor_langevinLambdaGenerator_flatGibbs_klimontovich_oneDim {Z_V : ℝ}
    {V : (Fin 1 → ℝ) → ℝ} {σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V)
    (hσ : ∀ i j : Fin 1, ContDiff ℝ 1 (fun x ↦ σ x i j)) :
    IsReversibleFor (langevinLambdaGenerator 1 V σ) (smoothCompactSupport 1)
      (flatGibbsMeasure Z_V V) :=
  (isReversibleFor_langevinLambdaGenerator_flatGibbs_iff 1 hZ hV hσ).mpr fun x ↦
    flatGibbsReversibilityCondition_klimontovich_oneDim ((hσ 0 0).differentiable one_ne_zero x)

private lemma euclideanRowDiv_conj_diagonal {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    {f : Fin d → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ∀ p : Fin d, DifferentiableAt ℝ (f p) x) (j : Fin d) :
    euclideanRowDiv (fun y ↦ U * Matrix.diagonal (fun p ↦ f p y) * U.transpose) x j =
      ∑ i : Fin d, ∑ p : Fin d, U j p * coordPartial i (f p) x * U i p := by
  rw [euclideanRowDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (fun y ↦ (U * Matrix.diagonal (fun p ↦ f p y) * U.transpose) j i) =
      fun y ↦ ∑ p : Fin d, U j p * f p y * U i p := funext fun y ↦ by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  rw [hentry, coordPartial_finset_sum_rev Finset.univ i
    (F := fun p y ↦ U j p * f p y * U i p)
    fun p _ ↦ ((differentiableAt_const _).fun_mul (hf p)).fun_mul (differentiableAt_const _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coordPartial_mul_at_rev i ((differentiableAt_const _).fun_mul (hf p))
      (differentiableAt_const _),
    coordPartial_const, mul_zero, add_zero,
    coordPartial_mul_at_rev i (differentiableAt_const _) (hf p), coordPartial_const, zero_mul,
    zero_add]

/-- For any constant orthogonal matrix $U$ ($U^\top U = I$) and differentiable diagonal entries
$a_p$, the conjugate volatility $\sigma(x) = U\,\mathrm{diag}(a_1(x), \dots, a_d(x))\,U^\top$
automatically satisfies the Klimontovich flat-Gibbs reversibility condition. -/
theorem flatGibbsReversibilityCondition_klimontovich_orthogonal_diagonal {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.transpose * U = 1)
    {a : Fin d → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (ha : ∀ p : Fin d, DifferentiableAt ℝ (a p) x) :
    flatGibbsReversibilityCondition 1
      (fun y ↦ U * Matrix.diagonal (fun p ↦ a p y) * U.transpose) x := by
  classical
  let σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ U * Matrix.diagonal (fun p ↦ a p y) * U.transpose
  have hM : diffusionMatrix σ =
      fun y ↦ U * Matrix.diagonal (fun p ↦ a p y * a p y) * U.transpose := funext fun y ↦ by
    rw [diffusionMatrix_apply]
    have hσT : (σ y).transpose = U * Matrix.diagonal (fun p ↦ a p y) * U.transpose := by
      simp only [σ, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [hσT]
    calc
      (U * Matrix.diagonal (fun p ↦ a p y) * U.transpose) *
          (U * Matrix.diagonal (fun p ↦ a p y) * U.transpose)
        = U * (Matrix.diagonal (fun p ↦ a p y) * (U.transpose * U) *
            Matrix.diagonal (fun p ↦ a p y)) * U.transpose := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun p ↦ a p y * a p y) * U.transpose := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hσT : (fun y ↦ (σ y).transpose) =
      fun y ↦ U * Matrix.diagonal (fun p ↦ a p y) * U.transpose := funext fun y ↦ by
    simp only [σ, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  change flatGibbsReversibilityCondition 1 σ x
  rw [flatGibbsReversibilityCondition_klimontovich_iff]
  ext j
  rw [hM, euclideanRowDiv_conj_diagonal U (fun p ↦ (ha p).fun_mul (ha p)) j,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hσT]
  have hdivσ : ∀ k, euclideanRowDiv (fun y ↦ U * Matrix.diagonal (fun p ↦ a p y) * U.transpose)
      x k = ∑ i : Fin d, ∑ p : Fin d, U k p * coordPartial i (a p) x * U i p :=
    fun k ↦ euclideanRowDiv_conj_diagonal U ha k
  simp_rw [hdivσ]
  have hσ_jk : ∀ k, σ x j k = ∑ q : Fin d, U j q * a q x * U k q := fun k ↦ by
    simp only [σ, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  simp_rw [hσ_jk]
  have hlhs : (∑ i : Fin d, ∑ p : Fin d, U j p * coordPartial i (fun y ↦ a p y * a p y) x *
        U i p) =
      2 * ∑ p : Fin d, ∑ i : Fin d, U j p * a p x * coordPartial i (a p) x * U i p := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_mul_at_rev i (ha p) (ha p)]
    ring
  have hrhs : (2 * ∑ k : Fin d, (∑ q : Fin d, U j q * a q x * U k q) *
        ∑ i : Fin d, ∑ p : Fin d, U k p * coordPartial i (a p) x * U i p) =
      2 * ∑ p : Fin d, ∑ i : Fin d, U j p * a p x * coordPartial i (a p) x * U i p := by
    congr 1
    calc
      ∑ k : Fin d, (∑ q : Fin d, U j q * a q x * U k q) *
          ∑ i : Fin d, ∑ p : Fin d, U k p * coordPartial i (a p) x * U i p
        = ∑ q : Fin d, ∑ i : Fin d, ∑ p : Fin d,
            (∑ k : Fin d, U k q * U k p) * (U j q * a q x * coordPartial i (a p) x * U i p) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ p : Fin d, ∑ i : Fin d, U j p * a p x * coordPartial i (a p) x * U i p := by
          have horth : ∀ q p : Fin d, ∑ k : Fin d, U k q * U k p = if q = p then 1 else 0 :=
            fun q p ↦ by
              have hqp := congrFun (congrFun hU q) p
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hqp
          simp_rw [horth, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_comm, show (∑ i : Fin d, ∑ q : Fin d, ∑ p : Fin d,
              if q = p then U j q * a q x * coordPartial i (a p) x * U i p else 0) =
              ∑ i : Fin d, ∑ p : Fin d, ∑ q : Fin d,
              if q = p then U j q * a q x * coordPartial i (a p) x * U i p else 0 from
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp
  rw [hlhs, hrhs]

/-- For diagonal volatility $\sigma(x) = \mathrm{diag}(a_1(x), \dots, a_d(x))$, the Klimontovich
flat-Gibbs reversibility condition holds automatically. -/
theorem flatGibbsReversibilityCondition_klimontovich_diagonal {d : ℕ}
    {a : Fin d → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (ha : ∀ p : Fin d, DifferentiableAt ℝ (a p) x) :
    flatGibbsReversibilityCondition 1 (fun y ↦ Matrix.diagonal (fun p ↦ a p y)) x := by
  have h := flatGibbsReversibilityCondition_klimontovich_orthogonal_diagonal
    (U := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp) ha
  simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using h

/-- Under `flatGibbsMeasure Z_V V`, `langevinLambdaGenerator 1 V` with diagonal volatility
$\sigma(x) = \mathrm{diag}(a_1(x), \dots, a_d(x))$ is automatically reversible on
$C_c^\infty(\mathbb{R}^d)$. -/
theorem isReversibleFor_langevinLambdaGenerator_flatGibbs_klimontovich_diagonal {d : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {a : Fin d → (Fin d → ℝ) → ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V) (ha : ∀ p : Fin d, ContDiff ℝ 1 (a p)) :
    IsReversibleFor (langevinLambdaGenerator 1 V (fun y ↦ Matrix.diagonal (fun p ↦ a p y)))
      (smoothCompactSupport d) (flatGibbsMeasure Z_V V) := by
  classical
  have hσ : ∀ i j : Fin d,
      ContDiff ℝ 1 (fun x ↦ (Matrix.diagonal (fun p ↦ a p x)) i j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.diagonal_apply_eq] using ha i
    · simpa only [Matrix.diagonal_apply_ne _ hij] using contDiff_const
  exact (isReversibleFor_langevinLambdaGenerator_flatGibbs_iff 1 hZ hV hσ).mpr fun x ↦
    flatGibbsReversibilityCondition_klimontovich_diagonal
      fun p ↦ (ha p).differentiable one_ne_zero x

/-- Under `flatGibbsMeasure Z_V V`, `langevinLambdaGenerator 1 V` with constant orthogonal conjugate
diagonal volatility $\sigma(x) = U\,\mathrm{diag}(a_1(x), \dots, a_d(x))\,U^\top$ ($U^\top U = I$)
is automatically reversible on $C_c^\infty(\mathbb{R}^d)$. -/
theorem isReversibleFor_langevinLambdaGenerator_flatGibbs_klimontovich_orthogonal_diagonal {d : ℕ}
    {Z_V : ℝ} {V : (Fin d → ℝ) → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.transpose * U = 1) {a : Fin d → (Fin d → ℝ) → ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 1 V) (ha : ∀ p : Fin d, ContDiff ℝ 1 (a p)) :
    IsReversibleFor
      (langevinLambdaGenerator 1 V (fun y ↦ U * Matrix.diagonal (fun p ↦ a p y) * U.transpose))
      (smoothCompactSupport d) (flatGibbsMeasure Z_V V) := by
  have hσ : ∀ i j : Fin d,
      ContDiff ℝ 1 (fun x ↦ (U * Matrix.diagonal (fun p ↦ a p x) * U.transpose) i j) :=
    fun i j ↦ by
      have heq : (fun x ↦ (U * Matrix.diagonal (fun p ↦ a p x) * U.transpose) i j) =
          fun x ↦ ∑ p : Fin d, U i p * a p x * U j p := funext fun x ↦ by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
      rw [heq]
      exact ContDiff.sum fun p _ ↦ (contDiff_const.mul (ha p)).mul contDiff_const
  exact (isReversibleFor_langevinLambdaGenerator_flatGibbs_iff 1 hZ hV hσ).mpr fun x ↦
    flatGibbsReversibilityCondition_klimontovich_orthogonal_diagonal hU
      fun p ↦ (ha p).differentiable one_ne_zero x

/-! ### Smooth uniformly elliptic counterexamples to 1D and diagonal claims -/

/-- Harmonic quadratic confining potential $V(x) = \frac{1}{2}\sum_{i=1}^d x_i^2$. -/
noncomputable def quadraticV (d : ℕ) (x : Fin d → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2

/-- Definitional function equality for `quadraticV`. -/
theorem quadraticV_def (d : ℕ) :
    quadraticV d = fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2 := by rfl

/-- Pointwise evaluation of `quadraticV`. -/
@[simp, grind =] theorem quadraticV_apply (d : ℕ) (x : Fin d → ℝ) :
    quadraticV d x = (1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2 := by rfl

/-- `quadraticV d` is $C^\infty$ on $\mathbb{R}^d$. -/
theorem contDiff_quadraticV (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (quadraticV d) := by
  rw [quadraticV_def]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).pow 2)

/-- `quadraticV d` is a smooth confining potential in every dimension $d$. -/
theorem isConfiningPotential_quadraticV (d : ℕ) : IsConfiningPotential (quadraticV d) := by
  rw [quadraticV_def]
  exact isConfiningPotential_quadratic d

/-- Smooth, globally uniformly elliptic, nonconstant 1D volatility field
$\sigma(x) := [2 + \sin(x_0)]$. -/
noncomputable def sinPerturbedVol1D (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![2 + Real.sin (x 0)]

/-- Definitional function equality for `sinPerturbedVol1D`. -/
theorem sinPerturbedVol1D_def :
    sinPerturbedVol1D = fun x ↦ !![2 + Real.sin (x 0)] := by rfl

/-- Pointwise evaluation of `sinPerturbedVol1D`. -/
@[simp, grind =] theorem sinPerturbedVol1D_apply (x : Fin 1 → ℝ) :
    sinPerturbedVol1D x = !![2 + Real.sin (x 0)] := by rfl

/-- Entrywise $C^\infty$ smoothness of `sinPerturbedVol1D`. -/
theorem contDiff_sinPerturbedVol1D (i j : Fin 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedVol1D x i j) := by
  fin_cases i; fin_cases j
  simp only [sinPerturbedVol1D_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  exact contDiff_const.add (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))

/-- Global uniform ellipticity ($C = 1$) of `sinPerturbedVol1D`. -/
theorem isUniformlyElliptic_sinPerturbedVol1D : IsUniformlyElliptic sinPerturbedVol1D := by
  rw [isUniformlyElliptic_iff]
  refine ⟨1, zero_lt_one, fun x ξ ↦ ?_⟩
  have hs : 1 ≤ 2 + Real.sin (x 0) := by linarith [Real.neg_one_le_sin (x 0)]
  have hs2 : 1 ≤ (2 + Real.sin (x 0)) ^ 2 := by nlinarith
  simp only [dotProduct, Matrix.mulVec, diffusionMatrix_entry, Fin.sum_univ_one,
    sinPerturbedVol1D_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, one_mul]
  nlinarith [sq_nonneg (ξ 0)]

/-- `sinPerturbedVol1D` is genuinely nonconstant on $\mathbb{R}^1$. -/
theorem not_const_sinPerturbedVol1D :
    ∃ x y : Fin 1 → ℝ, sinPerturbedVol1D x ≠ sinPerturbedVol1D y := by
  refine ⟨0, fun _ ↦ Real.pi / 2, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  simp [sinPerturbedVol1D_apply] at h00

/-- Counterexample refuting `main.tex:180`: `sinPerturbedVol1D` is entrywise $C^\infty$, uniformly
elliptic, satisfies $\sigma (\nabla^c \cdot \sigma^\top) = 0$ everywhere and is Stratonovich
reversible with respect to `diffusionGibbsMeasure`, yet is nonconstant. -/
theorem sinPerturbedVol1D_stratonovich_reversible_and_nonconstant :
    (∀ i j : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedVol1D x i j)) ∧
      IsUniformlyElliptic sinPerturbedVol1D ∧
      (∀ x : Fin 1 → ℝ,
        sinPerturbedVol1D x *ᵥ rowCovDiv sinPerturbedVol1D (fun y ↦ (sinPerturbedVol1D y).transpose)
          x = 0) ∧
      IsReversibleFor (langevinLambdaGenerator (1 / 2 : ℝ) (quadraticV 1) sinPerturbedVol1D)
        (smoothCompactSupport 1) (diffusionGibbsMeasure 1 (quadraticV 1) sinPerturbedVol1D) ∧
      ∃ x y : Fin 1 → ℝ, sinPerturbedVol1D x ≠ sinPerturbedVol1D y := by
  have hcont := contDiff_sinPerturbedVol1D
  have hell := isUniformlyElliptic_sinPerturbedVol1D
  refine ⟨hcont, hell, fun x ↦ ?_, ?_, not_const_sinPerturbedVol1D⟩
  · rw [rowCovDiv_transpose_oneDim_eq_zero ((hcont 0 0).differentiable (by simp) x) (hell.posDef x),
      Matrix.mulVec_zero]
  · exact isReversibleFor_langevinLambdaGenerator_stratonovich_oneDim zero_lt_one
      ((contDiff_quadraticV 1).of_le (by simp)) (fun i j ↦ (hcont i j).of_le (by simp))
      hell.posDef

/-- Counterexample refuting `main.tex:185, 635`: `sinPerturbedVol1D` is entrywise $C^\infty$ and
uniformly elliptic, yet fails the Klimontovich Riemannian-Gibbs condition
`gibbsReversibilityCondition 1 sinPerturbedVol1D 0` and fails Klimontovich reversibility with
respect to `diffusionGibbsMeasure` for every $C^1$ potential $V$ (in particular `quadraticV 1`). -/
theorem not_gibbsReversibilityCondition_klimontovich_sinPerturbedVol1D :
    (∀ i j : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedVol1D x i j)) ∧
      IsUniformlyElliptic sinPerturbedVol1D ∧
      ¬ gibbsReversibilityCondition 1 sinPerturbedVol1D 0 ∧
      (∀ {Z_V : ℝ} {V : (Fin 1 → ℝ) → ℝ}, 0 < Z_V → ContDiff ℝ 1 V →
        ¬ IsReversibleFor (langevinLambdaGenerator 1 V sinPerturbedVol1D) (smoothCompactSupport 1)
          (diffusionGibbsMeasure Z_V V sinPerturbedVol1D)) ∧
      ¬ IsReversibleFor (langevinLambdaGenerator 1 (quadraticV 1) sinPerturbedVol1D)
        (smoothCompactSupport 1) (diffusionGibbsMeasure 1 (quadraticV 1) sinPerturbedVol1D) := by
  have hcont := contDiff_sinPerturbedVol1D
  have hell := isUniformlyElliptic_sinPerturbedVol1D
  have hnot_cond : ¬ gibbsReversibilityCondition 1 sinPerturbedVol1D 0 := by
    rw [gibbsReversibilityCondition_klimontovich_iff]
    intro heq
    have h0 := congrFun heq 0
    rw [rowCovDiv_diffusionMatrix_oneDim ((hcont 0 0).differentiable (by simp) 0) (hell.posDef 0),
      rowCovDiv_transpose_oneDim_eq_zero ((hcont 0 0).differentiable (by simp) 0) (hell.posDef 0),
      Matrix.mulVec_zero, smul_zero, Pi.zero_apply] at h0
    have hcp0 : coordPartial 0 (fun y ↦ sinPerturbedVol1D y 0 0) 0 = 1 := by
      rw [coordPartial_eq_deriv_update]
      have heq' : (fun t : ℝ ↦ sinPerturbedVol1D (Function.update (0 : Fin 1 → ℝ) 0 t) 0 0) =
          fun t ↦ 2 + Real.sin t := funext fun t ↦ by simp [sinPerturbedVol1D_apply]
      rw [heq', Pi.zero_apply, ((Real.hasDerivAt_sin 0).const_add 2).deriv]
      simp
    have hs0 : sinPerturbedVol1D 0 0 0 = 2 := by simp [sinPerturbedVol1D_apply]
    rw [hs0, hcp0] at h0
    norm_num at h0
  refine ⟨hcont, hell, hnot_cond, fun {Z_V} {V} hZ hV hrev ↦ ?_, fun hrev ↦ ?_⟩
  · have hiff := (mainThmKlimGeo 1 hZ hV (fun i j ↦ (hcont i j).of_le (by simp))
      hell.posDef).mp hrev
    exact hnot_cond (hiff 0)
  · have hiff := (mainThmKlimGeo 1 zero_lt_one ((contDiff_quadraticV 1).of_le (by simp))
      (fun i j ↦ (hcont i j).of_le (by simp)) hell.posDef).mp hrev
    exact hnot_cond (hiff 0)

/-- Smooth, globally uniformly elliptic 2D diagonal volatility field
$\sigma(x) := \mathrm{diag}(2 + \sin(x_0), 1)$. -/
noncomputable def sinPerturbedDiag2D (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2 + Real.sin (x 0), 1]

/-- Definitional function equality for `sinPerturbedDiag2D`. -/
theorem sinPerturbedDiag2D_def :
    sinPerturbedDiag2D = fun x ↦ Matrix.diagonal ![2 + Real.sin (x 0), 1] := by rfl

/-- Pointwise evaluation of `sinPerturbedDiag2D`. -/
@[simp, grind =] theorem sinPerturbedDiag2D_apply (x : Fin 2 → ℝ) :
    sinPerturbedDiag2D x = Matrix.diagonal ![2 + Real.sin (x 0), 1] := by rfl

/-- Entrywise $C^\infty$ smoothness of `sinPerturbedDiag2D`. -/
theorem contDiff_sinPerturbedDiag2D (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedDiag2D x i j) := by
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · have heq : (fun x ↦ sinPerturbedDiag2D x 0 0) = fun x ↦ 2 + Real.sin (x 0) :=
        funext fun x ↦ by simp [sinPerturbedDiag2D_apply]
      change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedDiag2D x 0 0)
      rw [heq]
      exact contDiff_const.add (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0))
    · have heq : (fun x ↦ sinPerturbedDiag2D x 1 1) = fun _ ↦ 1 :=
        funext fun x ↦ by simp [sinPerturbedDiag2D_apply]
      change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedDiag2D x 1 1)
      rw [heq]
      exact contDiff_const
  · have heq : (fun x ↦ sinPerturbedDiag2D x i j) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [sinPerturbedDiag2D_apply, Matrix.diagonal_apply_ne _ hij]
    rw [heq]
    exact contDiff_const

/-- Global uniform ellipticity ($C = 1$) of `sinPerturbedDiag2D`. -/
theorem isUniformlyElliptic_sinPerturbedDiag2D : IsUniformlyElliptic sinPerturbedDiag2D := by
  rw [isUniformlyElliptic_iff]
  refine ⟨1, zero_lt_one, fun x ξ ↦ ?_⟩
  have hs : 1 ≤ 2 + Real.sin (x 0) := by linarith [Real.neg_one_le_sin (x 0)]
  have hs2 : 1 ≤ (2 + Real.sin (x 0)) ^ 2 := by nlinarith
  simp only [dotProduct, Matrix.mulVec, diffusionMatrix_entry, Fin.sum_univ_two,
    sinPerturbedDiag2D_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
    add_zero, zero_add, one_mul]
  nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- Counterexample refuting `main.tex:637-643` for Riemannian-Gibbs Klimontovich reversibility:
even a smooth uniformly elliptic diagonal (hence constant orthogonal conjugate with $U = I$)
matrix fails `gibbsReversibilityCondition 1` and fails reversibility with respect to
`diffusionGibbsMeasure`. -/
theorem not_gibbsReversibilityCondition_klimontovich_sinPerturbedDiag2D :
    (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ sinPerturbedDiag2D x i j)) ∧
      IsUniformlyElliptic sinPerturbedDiag2D ∧
      ¬ gibbsReversibilityCondition 1 sinPerturbedDiag2D 0 ∧
      ¬ IsReversibleFor (langevinLambdaGenerator 1 (quadraticV 2) sinPerturbedDiag2D)
        (smoothCompactSupport 2) (diffusionGibbsMeasure 1 (quadraticV 2) sinPerturbedDiag2D) := by
  have hcont := contDiff_sinPerturbedDiag2D
  have hell := isUniformlyElliptic_sinPerturbedDiag2D
  have hσ_diff : ∀ i ℓ : Fin 2, DifferentiableAt ℝ (fun y ↦ sinPerturbedDiag2D y i ℓ) 0 :=
    fun i ℓ ↦ (hcont i ℓ).differentiable (by simp) 0
  have hρ_eq : ∀ y : Fin 2 → ℝ, riemannianVolDensity sinPerturbedDiag2D y =
      (2 + Real.sin (y 0))⁻¹ := fun y ↦ by
    have hM_diag : diffusionMatrix sinPerturbedDiag2D y =
        Matrix.diagonal ![(2 + Real.sin (y 0)) ^ 2, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diffusionMatrix_entry, Fin.sum_univ_two, sinPerturbedDiag2D_apply, sq]
    have hdet : (diffusionMatrix sinPerturbedDiag2D y).det = (2 + Real.sin (y 0)) ^ 2 := by
      rw [hM_diag, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    have hs_pos : 0 < 2 + Real.sin (y 0) := by linarith [Real.neg_one_le_sin (y 0)]
    rw [riemannianVolDensity_apply, omegaM_eq_det_inv, hdet, Real.sqrt_inv, Real.sqrt_sq hs_pos.le]
  have hcp_ρ0 : coordPartial 0 (riemannianVolDensity sinPerturbedDiag2D) 0 = -(1 / 4 : ℝ) := by
    rw [coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ riemannianVolDensity sinPerturbedDiag2D (Function.update 0 0 t)) =
        fun t ↦ (2 + Real.sin t)⁻¹ := funext fun t ↦ by rw [hρ_eq]; simp
    rw [heq, Pi.zero_apply]
    have hd := ((Real.hasDerivAt_sin 0).const_add 2).fun_inv (by norm_num : 2 + Real.sin 0 ≠ 0)
    rw [hd.deriv, Real.sin_zero, Real.cos_zero]
    norm_num
  have hcp_ρ1 : coordPartial 1 (riemannianVolDensity sinPerturbedDiag2D) 0 = 0 := by
    rw [coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ riemannianVolDensity sinPerturbedDiag2D (Function.update 0 1 t)) =
        fun _ ↦ (2 : ℝ)⁻¹ := funext fun t ↦ by rw [hρ_eq]; simp
    rw [heq, deriv_const]
  have hchr0 : ∑ i : Fin 2, christoffelCoord sinPerturbedDiag2D 0 i 0 i = -(1 / 2 : ℝ) := by
    rw [christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial hσ_diff (hell.posDef 0) 0,
      hρ_eq 0, hcp_ρ0]
    norm_num
  have hchr1 : ∑ i : Fin 2, christoffelCoord sinPerturbedDiag2D 0 i 1 i = 0 := by
    rw [christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial hσ_diff (hell.posDef 0) 1,
      hcp_ρ1, mul_zero]
  have hdivM0 : rowCovDiv sinPerturbedDiag2D (diffusionMatrix sinPerturbedDiag2D) 0 0 = 2 := by
    have hM00 : coordPartial 0 (fun y ↦ diffusionMatrix sinPerturbedDiag2D y 0 0) 0 = 4 := by
      rw [coordPartial_eq_deriv_update]
      have heq : (fun t : ℝ ↦ diffusionMatrix sinPerturbedDiag2D (Function.update 0 0 t) 0 0) =
          fun t ↦ (2 + Real.sin t) ^ 2 := funext fun t ↦ by
        simp [diffusionMatrix_entry, Fin.sum_univ_two, sinPerturbedDiag2D_apply, sq]
      rw [heq, Pi.zero_apply]
      have hd := ((Real.hasDerivAt_sin 0).const_add 2).fun_pow 2
      rw [hd.deriv, Real.sin_zero, Real.cos_zero]
      norm_num
    have hM01 : coordPartial 1 (fun y ↦ diffusionMatrix sinPerturbedDiag2D y 0 1) 0 = 0 := by
      rw [coordPartial_eq_deriv_update]
      have heq : (fun t : ℝ ↦ diffusionMatrix sinPerturbedDiag2D (Function.update 0 1 t) 0 1) =
          fun _ ↦ 0 := funext fun t ↦ by
        simp [diffusionMatrix_entry, Fin.sum_univ_two, sinPerturbedDiag2D_apply]
      rw [heq, deriv_const]
    rw [rowCovDiv_apply, euclideanRowDiv_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hM00, hM01, hchr0, hchr1]
    simp only [diffusionMatrix_entry, Fin.sum_univ_two, sinPerturbedDiag2D_apply,
      Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Real.sin_zero]
    norm_num
  have hdivσT0 : rowCovDiv sinPerturbedDiag2D (fun y ↦ (sinPerturbedDiag2D y).transpose) 0 0 =
      0 := by
    have hs00 : coordPartial 0 (fun y ↦ (sinPerturbedDiag2D y).transpose 0 0) 0 = 1 := by
      rw [coordPartial_eq_deriv_update]
      have heq : (fun t : ℝ ↦ (sinPerturbedDiag2D (Function.update 0 0 t)).transpose 0 0) =
          fun t ↦ 2 + Real.sin t := funext fun t ↦ by simp [sinPerturbedDiag2D_apply]
      rw [heq, Pi.zero_apply, ((Real.hasDerivAt_sin 0).const_add 2).deriv]
      simp
    have hs01 : coordPartial 1 (fun y ↦ (sinPerturbedDiag2D y).transpose 0 1) 0 = 0 := by
      rw [coordPartial_eq_deriv_update]
      have heq : (fun t : ℝ ↦ (sinPerturbedDiag2D (Function.update 0 1 t)).transpose 0 1) =
          fun _ ↦ 0 := funext fun t ↦ by simp [sinPerturbedDiag2D_apply]
      rw [heq, deriv_const]
    rw [rowCovDiv_apply, euclideanRowDiv_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hs00, hs01, hchr0, hchr1]
    simp [sinPerturbedDiag2D_apply]
  have hnot_cond : ¬ gibbsReversibilityCondition 1 sinPerturbedDiag2D 0 := by
    rw [gibbsReversibilityCondition_klimontovich_iff]
    intro heq
    have h0 := congrFun heq 0
    have hmul0 : (sinPerturbedDiag2D 0 *ᵥ
        rowCovDiv sinPerturbedDiag2D (fun y ↦ (sinPerturbedDiag2D y).transpose) 0) 0 = 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdivσT0, mul_zero, zero_add]
      have hs01 : sinPerturbedDiag2D 0 0 1 = 0 := by simp [sinPerturbedDiag2D_apply]
      rw [hs01, zero_mul]
    rw [Pi.smul_apply, smul_eq_mul, hdivM0, hmul0, mul_zero] at h0
    norm_num at h0
  refine ⟨hcont, hell, hnot_cond, fun hrev ↦ ?_⟩
  have hiff := (mainThmKlimGeo 1 zero_lt_one ((contDiff_quadraticV 2).of_le (by simp))
    (fun i j ↦ (hcont i j).of_le (by simp)) hell.posDef).mp hrev
  exact hnot_cond (hiff 0)

end Papers.arxiv_2511_03347
end
