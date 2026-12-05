module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2508_10321.GaussianFactorization

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.BorelCantelli

/-!
# Cylindrical Gaussian Forms, Non-Radonification, and Finite-Rank Truncation

This module formalizes Remarks 4 and 5 of Section 2 of James Tian,
*Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`):

* `Papers.arxiv_2508_10321.isonormalGaussian`: canonical complex isonormal Gaussian process
  `G(h) = ∑_i ⟨e_i, h⟩ Z_i` on a complex Hilbert space `H'`.
* `Papers.arxiv_2508_10321.cylindricalGaussian` and
  `Papers.arxiv_2508_10321.cylindricalKernelForm` (**Remark 4**, cylindrical construction):
  for any `K ∈ pd(X, H)` (without assuming trace class), `W^∘_s(a) = G(V_s a)` defines a
  pathwise positive definite random sesquilinear form with expectation `K(s, t)`.
* `Papers.arxiv_2508_10321.not_isTraceClass_id_ellTwoNat` and
  `Papers.arxiv_2508_10321.not_exists_boundedOperator_cylindrical_id_ellTwoNat` (**Remark 4**,
  non-radonification): for `K(s, t) = I_{ℓ^2(ℕ)}`, `tr(K(s, s)) = ∞`, no `L^2` `H`-valued
  Gaussian process realizes `K`, and almost surely the cylindrical form is not induced by any
  bounded operator on `ℓ^2(ℕ)`.
* `Papers.arxiv_2508_10321.finiteRankGaussianApprox` and
  `Papers.arxiv_2508_10321.finiteRankRandomKernel` (**Remark 5**): finite-rank truncations
  `W^{(F)}_s = ∑_{i ∈ F} (V_s^* e_i) Z_i` whose mean kernels converge to `K(s, t)` in the weak
  operator topology, while `𝔼‖W^{(F)}_s‖^2 → ∞` and `{W^{(F)}_s}_F` fails to converge in `L^2`
  whenever `tr(K(s, s)) = ∞`.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

universe u v w

section IsonormalAndCylindrical

/-- Square-summability of Hilbert-basis coefficients `‖⟪e i, h⟫_ℂ‖ ^ 2`. -/
theorem summable_norm_inner_hilbertBasis {H' : Type w} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {ι : Type*}
    (e : HilbertBasis ι ℂ H') (h : H') :
    Summable fun i : ι ↦ ‖⟪e i, h⟫_ℂ‖ ^ 2 := by
  have hsum := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner h h)
  have hterm (i : ι) : Complex.reCLM (⟪h, e i⟫_ℂ * ⟪e i, h⟫_ℂ) = ‖⟪e i, h⟫_ℂ‖ ^ 2 := by
    simp only [Complex.reCLM_apply]
    rw [← inner_conj_symm h (e i), RCLike.conj_mul]
    simp [← Complex.ofReal_pow]
  have htot : Complex.reCLM ⟪h, h⟫_ℂ = ‖h‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hhas : HasSum (fun i : ι ↦ ‖⟪e i, h⟫_ℂ‖ ^ 2) (‖h‖ ^ 2) := by
    simpa only [hterm, htot] using hsum
  exact hhas.summable

/-- Canonical complex isonormal Gaussian process `G(h) = ∑_i ⟨e_i, h⟩ Z_i` on `(ι → ℝ)` indexed
by a Hilbert basis `e` of `H'`. -/
noncomputable def isonormalGaussian {H' : Type w} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {ι : Type*}
    (e : HilbertBasis ι ℂ H') (h : H') : (ι → ℝ) → ℂ :=
  (Lp.memLp (gaussianSeriesLp (summable_norm_inner_hilbertBasis e h))).aestronglyMeasurable.mk _

/-- Almost-sure equality between `isonormalGaussian e h` and `gaussianSeriesLp`. -/
theorem isonormalGaussian_ae_eq {H' : Type w} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {ι : Type*}
    (e : HilbertBasis ι ℂ H') (h : H') :
    isonormalGaussian e h =ᵐ[stdGaussianProduct ι]
      gaussianSeriesLp (summable_norm_inner_hilbertBasis e h) :=
  (Lp.memLp (gaussianSeriesLp
    (summable_norm_inner_hilbertBasis e h))).aestronglyMeasurable.ae_eq_mk.symm

/-- Measurability of `isonormalGaussian e h`. -/
theorem measurable_isonormalGaussian {H' : Type w} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {ι : Type*}
    (e : HilbertBasis ι ℂ H') (h : H') :
    Measurable (isonormalGaussian e h) :=
  (Lp.memLp (gaussianSeriesLp
    (summable_norm_inner_hilbertBasis e h))).aestronglyMeasurable.stronglyMeasurable_mk.measurable

/-- Square-integrability of `isonormalGaussian e h`. -/
theorem memLp_isonormalGaussian {H' : Type w} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {ι : Type*}
    (e : HilbertBasis ι ℂ H') (h : H') :
    MemLp (isonormalGaussian e h) 2 (stdGaussianProduct ι) :=
  (Lp.memLp (gaussianSeriesLp (summable_norm_inner_hilbertBasis e h))).ae_eq
    (isonormalGaussian_ae_eq e h).symm

/-- **Isometry property of the isonormal Gaussian process**:
`𝔼[overline{G(h_1)} G(h_2)] = ⟨h_1, h_2⟩_ℂ`. -/
theorem integral_conj_mul_isonormalGaussian {H' : Type w} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {ι : Type*}
    (e : HilbertBasis ι ℂ H') (h₁ h₂ : H') :
    (∫ ω : ι → ℝ, conj (isonormalGaussian e h₁ ω) * isonormalGaussian e h₂ ω
      ∂stdGaussianProduct ι) = ⟪h₁, h₂⟫_ℂ := by
  have hae :
      (fun ω : ι → ℝ ↦ conj (isonormalGaussian e h₁ ω) * isonormalGaussian e h₂ ω) =ᵐ[
        stdGaussianProduct ι]
        fun ω : ι → ℝ ↦
          ⟪(1 : ℂ), gaussianSeriesLp (summable_norm_inner_hilbertBasis e h₂) ω⟫_ℂ *
            ⟪gaussianSeriesLp (summable_norm_inner_hilbertBasis e h₁) ω, (1 : ℂ)⟫_ℂ := by
    filter_upwards [isonormalGaussian_ae_eq e h₁, isonormalGaussian_ae_eq e h₂] with ω h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one]
    exact mul_comm _ _
  rw [integral_congr_ae hae,
    integral_inner_gaussianSeriesLp (summable_norm_inner_hilbertBasis e h₂)
      (summable_norm_inner_hilbertBasis e h₁) 1 1]
  have hterm (i : ι) :
      ⟪(1 : ℂ), ⟪e i, h₂⟫_ℂ⟫_ℂ * ⟪⟪e i, h₁⟫_ℂ, (1 : ℂ)⟫_ℂ = ⟪h₁, e i⟫_ℂ * ⟪e i, h₂⟫_ℂ := by
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one]
    rw [← inner_conj_symm (e i) h₁, mul_comm]
    simp
  simp_rw [hterm]
  exact e.tsum_inner_mul_inner h₁ h₂

variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Cylindrical Gaussian `W^∘_s(a) := G(V_s a)`** (Remark 4) associated to any `K ∈ pd(X, H)`
via the Pedrick RKHS Kolmogorov factorization
`V_s = RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s`. -/
noncomputable def cylindricalGaussian {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (s : X) (a : H) : (ι → ℝ) → ℂ :=
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  isonormalGaussian e (RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s a)

/-- **Random sesquilinear kernel form** (Remark 4):
`⟨a, k(ω, s, t) b⟩ := overline{W^∘_s(a)(ω)} W^∘_t(b)(ω)`. -/
noncomputable def cylindricalKernelForm {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (ω : ι → ℝ) (s t : X) (a b : H) : ℂ :=
  conj (cylindricalGaussian hK e s a ω) * cylindricalGaussian hK e t b ω

/-- **Remark 4 (expectation identity)**: `𝔼[overline{W^∘_s(a)} W^∘_t(b)] = ⟨a, K(s, t) b⟩_ℂ`. -/
theorem integral_cylindricalKernelForm {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (s t : X) (a b : H) :
    (∫ ω : ι → ℝ, cylindricalKernelForm hK e ω s t a b ∂stdGaussianProduct ι) =
      ⟪a, K s t b⟫_ℂ := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun x ↦ RKHS.kerFun H' x
  have hVV : (V s).adjoint ∘L V t = K s t := by
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  change (∫ ω : ι → ℝ, conj (isonormalGaussian e (V s a) ω) * isonormalGaussian e (V t b) ω
    ∂stdGaussianProduct ι) = ⟪a, K s t b⟫_ℂ
  rw [integral_conj_mul_isonormalGaussian e (V s a) (V t b), ← adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply, hVV]

/-- **Remark 4 (pathwise positive definiteness of the cylindrical sesquilinear form)**:
`∑_{i, j} overline{W^∘_{s_i}(a_i)(ω)} W^∘_{s_j}(a_j)(ω) = |∑_i W^∘_{s_i}(a_i)(ω)|^2 ≥ 0`. -/
theorem cylindricalKernelForm_gram_nonneg {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (ω : ι → ℝ) (N : ℕ) (s : Fin N → X) (a : Fin N → H) :
    (0 : ℂ) ≤ ∑ i : Fin N, ∑ j : Fin N, cylindricalKernelForm hK e ω (s i) (s j) (a i) (a j) := by
  have hfactor :
      (∑ i : Fin N, ∑ j : Fin N, cylindricalKernelForm hK e ω (s i) (s j) (a i) (a j)) =
        conj (∑ i : Fin N, cylindricalGaussian hK e (s i) (a i) ω) *
          (∑ j : Fin N, cylindricalGaussian hK e (s j) (a j) ω) := by
    simp only [cylindricalKernelForm, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hfactor, RCLike.conj_mul]
  simp [Complex.nonneg_iff]

end IsonormalAndCylindrical

section NonRadonificationCounterexample

/-- Abbreviation for the sequence Hilbert space `ℓ^2(ℕ; ℂ)`. -/
noncomputable abbrev EllTwoNat := lp (fun _ : ℕ ↦ ℂ) 2

/-- The constant identity kernel `K(s, t) = I_{ℓ^2(ℕ)}` on `Unit × Unit` belongs to
`pd(Unit, ℓ^2(ℕ))`. -/
theorem isPDKernel_id_ellTwoNat :
    IsPDKernel (fun (_ _ : Unit) ↦ (1 : EllTwoNat →L[ℂ] EllTwoNat)) := by
  intro n _ a
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ⟪a i, a j⟫_ℂ) = ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  simp only [one_apply_eq_self]
  rw [hsum, inner_self_eq_norm_sq_to_K]
  simp [Complex.nonneg_iff]

/-- **Remark 4 (non-trace-class example)**: `I_{ℓ^2(ℕ)}` is not trace class (`tr(I) = ∞`). -/
theorem not_isTraceClass_id_ellTwoNat :
    ¬ IsTraceClass (1 : EllTwoNat →L[ℂ] EllTwoNat) := by
  intro hTr
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ EllTwoNat
  have hsumm := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hTr b
  have hconst : (fun i : ι ↦ ‖⟪b i, (1 : EllTwoNat →L[ℂ] EllTwoNat) (b i)⟫_ℂ‖) =
      fun _ : ι ↦ (1 : ℝ) := by
    ext i
    simp only [one_apply_eq_self]
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [hconst] at hsumm
  have hfin : Finite ι := by
    by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.1 hinf
    exact one_ne_zero ((summable_const_iff (a := (1 : ℝ))).1 hsumm)
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℂ (lp (fun _ : ι ↦ ℂ) 2) :=
    Module.Finite.of_injective
      ({ toFun := fun f : lp (fun _ : ι ↦ ℂ) 2 ↦ (f : ι → ℂ)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] (ι → ℂ))
      Subtype.val_injective
  have : FiniteDimensional ℂ EllTwoNat := Module.Finite.equiv b.repr.toLinearEquiv.symm
  let e : ℕ → EllTwoNat := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [e]
    · simp [e, lp.inner_single_left, lp.single_apply, hij]
  let m : ℕ := Module.finrank ℂ EllTwoNat + 1
  have hcard :=
    (he_ortho.comp (fun k : Fin m ↦ k.1)
      Fin.val_injective).linearIndependent.fintype_card_le_finrank
  simp [m] at hcard

/-- **Remark 4 (no `L^2` `H`-valued Gaussian realization)**: there is no `ℓ^2(ℕ)`-valued
Gaussian process in `L^2` with covariance `K(s, t) = I_{ℓ^2(ℕ)}`. -/
theorem not_exists_gaussianProcess_id_ellTwoNat :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (_ : MeasurableSpace EllTwoNat)
        (W : Unit → Ω → EllTwoNat),
        ProbabilityTheory.IsGaussianProcess W P ∧
        MemLp (W ()) 2 P ∧
        meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) =
          fun (_ _ : Unit) ↦ (1 : EllTwoNat →L[ℂ] EllTwoNat) := by
  rintro ⟨Ω, _, P, _, _, W, _, hW_mem, hcov⟩
  exact not_isTraceClass_id_ellTwoNat
    (isTraceClass_diag_of_meanKernel_rankOne isPDKernel_id_ellTwoNat (fun _ ↦ hW_mem) hcov ())

private lemma pos_measure_one_le_abs_gaussianReal :
    0 < gaussianReal 0 1 {x : ℝ | 1 ≤ |x|} := by
  have hnot_null : gaussianReal 0 1 {x : ℝ | 1 ≤ |x|} ≠ 0 := by
    intro hzero
    have hsub : Set.Ioi (1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx ↦
      le_trans (le_of_lt hx) (le_abs_self x)
    have hIoi_zero : gaussianReal 0 1 (Set.Ioi (1 : ℝ)) = 0 :=
      measure_mono_null hsub hzero
    rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ measurableSet_Ioi,
      lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)] at hIoi_zero
    have hae_vol := (ae_restrict_iff' measurableSet_Ioi).1 hIoi_zero
    have hae_open : ∀ᵐ x ∂volume, x ∉ Set.Ioi (1 : ℝ) := by
      filter_upwards [hae_vol] with x hx hx1
      have hpos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
      have hzero_x : gaussianPDF 0 1 x = 0 := hx hx1
      simp [gaussianPDF, ENNReal.ofReal_eq_zero, not_le_of_gt hpos] at hzero_x
    have hset : Set.Ioi (1 : ℝ) = {x : ℝ | ¬ (x ∉ Set.Ioi (1 : ℝ))} := by
      ext
      simp
    have hvol_zero : volume (Set.Ioi (1 : ℝ)) = 0 := by
      rw [hset, ← ae_iff]
      exact hae_open
    exact (ne_of_gt (isOpen_Ioi.measure_pos volume ⟨2, by norm_num⟩)) hvol_zero
  exact pos_iff_ne_zero.2 hnot_null

/-- **Remark 4 (failure of bounded-operator realization / non-radonification)**:
For the standard cylindrical Gaussian functional `W^∘(a)(ω) = ∑_{n ∈ supp(a)} ω_n a_n` on
finitely supported vectors `a ∈ ℓ^2(ℕ)` under `stdGaussianProduct ℕ`, almost surely there does
NOT exist a bounded linear operator `T(ω) : ℓ^2(ℕ) →L[ℂ] ℓ^2(ℕ)` satisfying
`⟨a, T(ω) c⟩ = overline{W^∘(a)(ω)} W^∘(c)(ω)` for all finitely supported `a, c ∈ ℓ^2(ℕ)`. -/
theorem not_exists_boundedOperator_cylindrical_id_ellTwoNat :
    ∀ᵐ ω ∂stdGaussianProduct ℕ,
      ¬ ∃ T : EllTwoNat →L[ℂ] EllTwoNat,
        ∀ (F : Finset ℕ) (a c : EllTwoNat),
          (∀ n ∉ F, a n = 0) → (∀ n ∉ F, c n = 0) →
          ⟪a, T c⟫_ℂ =
            conj (∑ n ∈ F, (ω n : ℂ) * a n) * (∑ n ∈ F, (ω n : ℂ) * c n) := by
  let μ := stdGaussianProduct ℕ
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω : ℕ → ℝ | 1 ≤ |ω n|}
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp (measurable_pi_apply n))
  have hE_measure (n : ℕ) : μ (E n) = gaussianReal 0 1 {x : ℝ | 1 ≤ |x|} := by
    have hmp := measurePreserving_eval_stdGaussianProduct n
    exact hmp.measure_preimage
      (measurableSet_Ici.preimage continuous_abs.measurable).nullMeasurableSet
  have hE_indep : iIndepSet E μ := by
    rw [iIndepSet_iff_meas_biInter hE_meas]
    intro S
    have hmp : MeasurePreserving S.restrict μ (Measure.pi (fun _ : S ↦ gaussianReal 0 1)) :=
      measurePreserving_restrict_stdGaussianProduct S
    have hset_box : MeasurableSet (Set.pi (Set.univ : Set S) fun _ : S ↦ {x : ℝ | 1 ≤ |x|}) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici.preimage continuous_abs.measurable
    have hpre_eq :
        (⋂ n ∈ S, E n) =
          S.restrict ⁻¹' (Set.pi (Set.univ : Set S) fun _ : S ↦ {x : ℝ | 1 ≤ |x|}) := by
      ext ω
      simp [E]
    rw [hpre_eq, hmp.measure_preimage hset_box.nullMeasurableSet, Measure.pi_pi]
    simp_rw [hE_measure]
    rw [← Finset.prod_coe_sort S fun _ : ℕ ↦ gaussianReal 0 1 {x : ℝ | 1 ≤ |x|}]
  have hsum_top : (∑' n : ℕ, μ (E n)) = ∞ := by
    simp_rw [hE_measure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt pos_measure_one_le_abs_gaussianReal)
  have hio := ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep hsum_top
  have hlimsup_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hae_io : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop := by
    rw [ae_iff]
    change μ (limsup E atTop)ᶜ = 0
    rw [prob_compl_eq_zero_iff hlimsup_meas]
    exact hio
  filter_upwards [hae_io] with ω hω
  rintro ⟨T, hT⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ‖T‖
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_le_of_lt (norm_nonneg T) hM
    exact Nat.cast_pos.1 this
  have hinf_many : ∀ K : ℕ, ∃ n ≥ K, ω ∈ E n := by
    intro K
    exact Filter.frequently_atTop.1 (Filter.mem_limsup_iff_frequently_mem.1 hω) K
  have exists_finset_card : ∀ k : ℕ, ∃ F : Finset ℕ, F.card = k ∧ ∀ n ∈ F, ω ∈ E n := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨F, hcard, hmem⟩ := ih
      let B : ℕ := F.sup id + 1
      obtain ⟨n, hnB, hnE⟩ := hinf_many B
      have hn_not : n ∉ F := by
        intro hnF
        have hle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
        omega
      refine ⟨insert n F, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hn_not, hcard]
      · intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hmF
        · exact hnE
        · exact hmem m hmF
  obtain ⟨F, hF_card, hF_mem⟩ := exists_finset_card (M + 1)
  let sgn : ℕ → ℂ := fun n ↦ if 0 ≤ ω n then 1 else -1
  have hsgn_norm (n : ℕ) : ‖sgn n‖ = 1 := by
    dsimp [sgn]
    split_ifs <;> simp
  have hsgn_mul (n : ℕ) : (ω n : ℂ) * sgn n = ((|ω n| : ℝ) : ℂ) := by
    dsimp [sgn]
    split_ifs with hpos
    · simp [abs_of_nonneg hpos]
    · push Not at hpos
      simp [abs_of_neg hpos]
  let a : EllTwoNat := ∑ n ∈ F, sgn n • (lp.single 2 n (1 : ℂ))
  have ha_apply (n : ℕ) : a n = if n ∈ F then sgn n else 0 := by
    dsimp [a]
    rw [lp.coeFn_sum]
    simp [lp.single_apply, Pi.single_apply]
  have ha_supp : ∀ n ∉ F, a n = 0 := fun n hn ↦ by simp [ha_apply, hn]
  have ha_norm_sq : ‖a‖ ^ 2 = (M + 1 : ℝ) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hnorm := lp.norm_rpow_eq_tsum hp a
    have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
    rw [h2] at hnorm
    norm_cast at hnorm
    rw [hnorm]
    have hsum_F : (∑' n : ℕ, ‖a n‖ ^ 2) = ∑ n ∈ F, ‖a n‖ ^ 2 := by
      refine tsum_eq_sum fun n hn ↦ ?_
      simp [ha_supp n hn]
    rw [hsum_F]
    have hterm (n : ℕ) (hn : n ∈ F) : ‖a n‖ ^ 2 = 1 := by
      simp [ha_apply, hn, hsgn_norm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hF_card, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  have hquad := hT F a a ha_supp ha_supp
  have hsum_val : (∑ n ∈ F, (ω n : ℂ) * a n) = ((∑ n ∈ F, |ω n| : ℝ) : ℂ) := by
    have hterm (n : ℕ) (hn : n ∈ F) : (ω n : ℂ) * a n = ((|ω n| : ℝ) : ℂ) := by
      simp [ha_apply, hn, hsgn_mul]
    rw [Finset.sum_congr rfl hterm]
    push_cast
    rfl
  rw [hsum_val] at hquad
  have hre_quad : (⟪a, T a⟫_ℂ).re = (∑ n ∈ F, |ω n|) ^ 2 := by
    rw [hquad]
    simp [sq]
  have hre_le : (⟪a, T a⟫_ℂ).re ≤ ‖T‖ * ‖a‖ ^ 2 := by
    calc (⟪a, T a⟫_ℂ).re
      _ ≤ ‖⟪a, T a⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖a‖ * ‖T a‖ := norm_inner_le_norm a (T a)
      _ ≤ ‖a‖ * (‖T‖ * ‖a‖) := mul_le_mul_of_nonneg_left (T.le_opNorm a) (norm_nonneg a)
      _ = ‖T‖ * ‖a‖ ^ 2 := by ring
  have hsum_ge : (M + 1 : ℝ) ≤ ∑ n ∈ F, |ω n| := by
    have h1 : (∑ n ∈ F, (1 : ℝ)) ≤ ∑ n ∈ F, |ω n| :=
      Finset.sum_le_sum fun n hn ↦ hF_mem n hn
    simpa [hF_card] using h1
  have hsq_ge : ((M + 1 : ℝ)) ^ 2 ≤ (∑ n ∈ F, |ω n|) ^ 2 :=
    sq_le_sq₀ (by positivity) (by positivity) |>.2 hsum_ge
  rw [hre_quad, ha_norm_sq] at hre_le
  nlinarith

end NonRadonificationCounterexample

section FiniteRankTruncation

variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Finite-rank Gaussian truncation** (Remark 5):
`W^{(F)}_s(ω) := ∑_{i ∈ F} (V_s^* e_i) Z_i(ω)` for a finite subset `F : Finset ι`. -/
noncomputable def finiteRankGaussianApprox {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) (s : X) (ω : ι → ℝ) : H :=
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  ∑ i ∈ F, (ω i : ℂ) • ((RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i))

/-- **Finite-rank random kernel truncation** (Remark 5):
`k_F(ω, s, t) := |W^{(F)}_s(ω)⟩⟨W^{(F)}_t(ω)|`. -/
noncomputable def finiteRankRandomKernel {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) (ω : ι → ℝ) (s t : X) : H →L[ℂ] H :=
  rankOne ℂ (finiteRankGaussianApprox hK e F s ω) (finiteRankGaussianApprox hK e F t ω)

/-- `W^{(F)}_s` belongs to `L^2(stdGaussianProduct ι; H)`. -/
theorem memLp_finiteRankGaussianApprox {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) (s : X) :
    MemLp (finiteRankGaussianApprox hK e F s) 2 (stdGaussianProduct ι) := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  exact memLp_finsetSum_coord F
    (fun i : ι ↦ (RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i))

/-- **Remark 5 (Gaussian law of finite-rank truncations)**: `{W^{(F)}_s}_{s ∈ X}` is an
`H`-valued Gaussian process on `(ι → ℝ, stdGaussianProduct ι)`. -/
theorem isGaussianProcess_finiteRankGaussianApprox
    [MeasurableSpace H] [BorelSpace H]
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) :
    ProbabilityTheory.IsGaussianProcess (finiteRankGaussianApprox hK e F)
      (stdGaussianProduct ι) := by
  classical
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let v : X → ι → H := fun s i ↦
    if i ∈ F then (RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i) else 0
  have hv (s : X) : Summable fun i : ι ↦ ‖v s i‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := F) fun i hi ↦ ?_
    simp [v, hi]
  have hW_meas (s : X) : Measurable (finiteRankGaussianApprox hK e F s) := by
    have hsm : StronglyMeasurable
        (∑ i ∈ F, fun ω : ι → ℝ ↦
          (ω i : ℂ) • ((RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i))) := by
      refine Finset.stronglyMeasurable_sum F fun i _ ↦ ?_
      exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_pi_apply i)).stronglyMeasurable).smul_const _
    have heq_fn :
        (∑ i ∈ F, fun ω : ι → ℝ ↦
          (ω i : ℂ) • ((RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i))) =
        finiteRankGaussianApprox hK e F s := by
      ext ω
      simp [finiteRankGaussianApprox]
    rw [heq_fn] at hsm
    exact hsm.measurable
  have hW_ae (s : X) :
      finiteRankGaussianApprox hK e F s =ᵐ[stdGaussianProduct ι] gaussianSeriesLp (hv s) := by
    have hLp_eq :
        (memLp_finiteRankGaussianApprox hK e F s).toLp (finiteRankGaussianApprox hK e F s) =
          gaussianSeriesLp (hv s) := by
      refine tendsto_nhds_unique
        (l := (atTop : Filter (Finset ι)))
        (f := fun _ : Finset ι ↦
          (memLp_finiteRankGaussianApprox hK e F s).toLp (finiteRankGaussianApprox hK e F s))
        tendsto_const_nhds ?_
      have ht := tendsto_gaussianSeriesLp (hv s)
      rw [Metric.tendsto_nhds] at ht ⊢
      intro ε hε
      obtain ⟨G₀, hG₀⟩ := eventually_atTop.1 (ht ε hε)
      rw [eventually_atTop]
      refine ⟨F ∪ G₀, fun G hG ↦ ?_⟩
      have hG_sub : F ⊆ G := Finset.union_subset_left hG
      have hsum_eq :
          (memLp_finsetSum_coord G (v s)).toLp (fun ω : ι → ℝ ↦ ∑ i ∈ G, (ω i : ℂ) • v s i) =
            (memLp_finiteRankGaussianApprox hK e F s).toLp
              (finiteRankGaussianApprox hK e F s) := by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_finsetSum_coord G (v s)).coeFn_toLp,
          (memLp_finiteRankGaussianApprox hK e F s).coeFn_toLp] with ω h1 h2
        rw [h1, h2]
        simp only [finiteRankGaussianApprox, v]
        rw [← Finset.sum_subset hG_sub (fun i _ hiF ↦ by simp [hiF])]
        refine Finset.sum_congr rfl fun i hiF ↦ ?_
        simp [hiF]
      rw [← hsum_eq]
      exact hG₀ G (Finset.union_subset_right hG)
    have h1 := (memLp_finiteRankGaussianApprox hK e F s).coeFn_toLp
    have h2 : (((memLp_finiteRankGaussianApprox hK e F s).toLp
        (finiteRankGaussianApprox hK e F s) : Lp H 2 (stdGaussianProduct ι)) : (ι → ℝ) → H) =ᵐ[
        stdGaussianProduct ι] gaussianSeriesLp (hv s) := by
      rw [hLp_eq]
    exact h1.symm.trans h2
  exact isGaussianProcess_gaussianSeries v hv (finiteRankGaussianApprox hK e F) hW_meas hW_ae

/-- **Remark 5 (pathwise positivity)**: `k_F(ω, ·, ·)` is positive definite for every `ω`. -/
theorem isPDKernel_finiteRankRandomKernel {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) (ω : ι → ℝ) :
    IsPDKernel (finiteRankRandomKernel hK e F ω) :=
  isPDKernel_rankOne_fn fun s ↦ finiteRankGaussianApprox hK e F s ω

private lemma integrable_rankOne_finsetSum {ι : Type*} (F : Finset ι) (u w : ι → H) :
    Integrable
      (fun ω : ι → ℝ ↦
        rankOne ℂ (∑ i ∈ F, (ω i : ℂ) • u i) (∑ j ∈ F, (ω j : ℂ) • w j))
      (stdGaussianProduct ι) := by
  have heq :
      (fun ω : ι → ℝ ↦
        rankOne ℂ (∑ i ∈ F, (ω i : ℂ) • u i) (∑ j ∈ F, (ω j : ℂ) • w j)) =
      fun ω : ι → ℝ ↦
        ∑ i ∈ F, ∑ j ∈ F, ((ω i : ℂ) * (ω j : ℂ)) • rankOne ℂ (u i) (w j) := by
    ext ω x
    simp only [rankOne_apply, sum_inner, inner_smul_left, Finset.smul_sum, Finset.sum_mul,
      smul_smul, sum_apply, FunLike.coe_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm, mul_assoc]
  rw [heq]
  refine MeasureTheory.integrable_finsetSum F fun i _ ↦
    MeasureTheory.integrable_finsetSum F fun j _ ↦ ?_
  have hint_ij : Integrable (fun ω : ι → ℝ ↦ (ω i : ℂ) * (ω j : ℂ)) (stdGaussianProduct ι) := by
    have h1 : MemLp (fun ω : ι → ℝ ↦ (ω i : ℂ)) 2 (stdGaussianProduct ι) := by
      simpa using memLp_finsetSum_coord ({i} : Finset ι) (fun _ : ι ↦ (1 : ℂ))
    have h2 : MemLp (fun ω : ι → ℝ ↦ (ω j : ℂ)) 2 (stdGaussianProduct ι) := by
      simpa using memLp_finsetSum_coord ({j} : Finset ι) (fun _ : ι ↦ (1 : ℂ))
    exact h1.integrable_mul h2
  exact hint_ij.smul_const (rankOne ℂ (u i) (w j))

/-- **Remark 5 (expectation of finite-rank truncation)**:
`⟨a, 𝔼[k_F(·, s, t)] b⟩ = ∑_{i ∈ F} ⟨V_s a, e_i⟩ ⟨e_i, V_t b⟩ = ⟨a, V_s^* P_F V_t b⟩`. -/
theorem inner_meanKernel_finiteRankRandomKernel {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) (s t : X) (a b : H) :
    (let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
     ⟪a, meanKernel (stdGaussianProduct ι) (finiteRankRandomKernel hK e F) s t b⟫_ℂ) =
      let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
      ∑ i ∈ F,
        ⟪RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s a, e i⟫_ℂ *
          ⟪e i, RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) t b⟫_ℂ := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun x ↦ RKHS.kerFun H' x
  let u : ι → H := fun i ↦ (V s).adjoint (e i)
  let w : ι → H := fun i ↦ (V t).adjoint (e i)
  have hk_int : Integrable (fun ω : ι → ℝ ↦ finiteRankRandomKernel hK e F ω s t)
      (stdGaussianProduct ι) :=
    integrable_rankOne_finsetSum F u w
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H b)
  have hL : ⟪a, meanKernel (stdGaussianProduct ι) (finiteRankRandomKernel hK e F) s t b⟫_ℂ =
      L (∫ ω : ι → ℝ, finiteRankRandomKernel hK e F ω s t ∂stdGaussianProduct ι) := rfl
  rw [hL, ← L.integral_comp_comm hk_int]
  have hrew :
      (∫ ω : ι → ℝ, L (finiteRankRandomKernel hK e F ω s t) ∂stdGaussianProduct ι) =
        ∫ ω : ι → ℝ,
          ⟪a, ∑ i ∈ F, (ω i : ℂ) • u i⟫_ℂ * ⟪∑ j ∈ F, (ω j : ℂ) • w j, b⟫_ℂ
          ∂stdGaussianProduct ι := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [L, finiteRankRandomKernel, finiteRankGaussianApprox, u, w, comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.apply_apply, rankOne_apply, inner_smul_right]
    rw [mul_comm]
  rw [hrew, integral_inner_finsetSum_coord F u w a b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [u, w, V]

/-- **Remark 5 (weak operator topology convergence)**:
`⟨a, 𝔼[k_F(·, s, t)] b⟩ → ⟨a, K(s, t) b⟩` as `F → ι` along `Finset ι`. -/
theorem tendsto_inner_meanKernel_finiteRankRandomKernel {K : X → X → (H →L[ℂ] H)}
    (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (s t : X) (a b : H) :
    Tendsto
      (fun F : Finset ι ↦
        ⟪a, meanKernel (stdGaussianProduct ι) (finiteRankRandomKernel hK e F) s t b⟫_ℂ)
      atTop (𝓝 ⟪a, K s t b⟫_ℂ) := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun x ↦ RKHS.kerFun H' x
  have hVV : (V s).adjoint ∘L V t = K s t := by
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  have hrew :
      (fun F : Finset ι ↦
        ⟪a, meanKernel (stdGaussianProduct ι) (finiteRankRandomKernel hK e F) s t b⟫_ℂ) =
      fun F : Finset ι ↦ ∑ i ∈ F, ⟪V s a, e i⟫_ℂ * ⟪e i, V t b⟫_ℂ := by
    ext F
    exact inner_meanKernel_finiteRankRandomKernel hK e F s t a b
  rw [hrew, ← hVV, ContinuousLinearMap.comp_apply, adjoint_inner_right]
  simpa only [HasSum, SummationFilter.unconditional_filter] using
    e.hasSum_inner_mul_inner (V s a) (V t b)

/-- **Remark 5 (second moment of finite-rank truncation)**:
`𝔼‖W^{(F)}_s‖^2 = ∑_{i ∈ F} ‖V_s^* e_i‖^2`. -/
theorem integral_norm_sq_finiteRankGaussianApprox {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    (F : Finset ι) (s : X) :
    (∫ ω : ι → ℝ, ‖finiteRankGaussianApprox hK e F s ω‖ ^ 2 ∂stdGaussianProduct ι) =
      let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
      ∑ i ∈ F, ‖(RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i)‖ ^ 2 := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  exact integral_norm_sq_finsetSum_coord F
    (fun i : ι ↦ (RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).adjoint (e i))

/-- **Remark 5 (divergence of `𝔼‖W^{(F)}_s‖^2` and failure of `L^2` limit when `tr(K(s, s)) = ∞`)**:
if `¬ IsTraceClass (K s s)`, then `𝔼‖W^{(F)}_s‖^2 → ∞` as `F → ι`, and `{W^{(F)}_s}_F` has no
limit in `L^2(stdGaussianProduct ι; H)`. -/
theorem not_tendsto_finiteRankGaussianApprox_of_not_isTraceClass
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {ι : Type*}
    (e : let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
         HilbertBasis ι ℂ (RKHS.OfKernel (Matrix.of K)))
    {s : X} (hNotTr : ¬ IsTraceClass (K s s)) :
    Tendsto
      (fun F : Finset ι ↦
        ∫ ω : ι → ℝ, ‖finiteRankGaussianApprox hK e F s ω‖ ^ 2 ∂stdGaussianProduct ι)
      atTop atTop ∧
    ¬ ∃ Y : Lp H 2 (stdGaussianProduct ι),
      Tendsto
        (fun F : Finset ι ↦
          (memLp_finiteRankGaussianApprox hK e F s).toLp (finiteRankGaussianApprox hK e F s))
        atTop (𝓝 Y) := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun x ↦ RKHS.kerFun H' x
  have hNotSumm : ¬ Summable fun i : ι ↦ ‖(V s).adjoint (e i)‖ ^ 2 := by
    intro hSumm
    have hV_adj_hs : (V s).adjoint.IsHilbertSchmidt := by
      rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
        ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
      exact hSumm
    have hV_hs : (V s).IsHilbertSchmidt := by
      simpa using hV_adj_hs.adjoint
    exact hNotTr ((isHilbertSchmidt_kerFun_iff_isTraceClass hK s).1 hV_hs)
  have ht_top :
      Tendsto
        (fun F : Finset ι ↦
          ∫ ω : ι → ℝ, ‖finiteRankGaussianApprox hK e F s ω‖ ^ 2 ∂stdGaussianProduct ι)
        atTop atTop := by
    have hrew :
        (fun F : Finset ι ↦
          ∫ ω : ι → ℝ, ‖finiteRankGaussianApprox hK e F s ω‖ ^ 2 ∂stdGaussianProduct ι) =
        fun F : Finset ι ↦ ∑ i ∈ F, ‖(V s).adjoint (e i)‖ ^ 2 := by
      ext F
      exact integral_norm_sq_finiteRankGaussianApprox hK e F s
    rw [hrew, tendsto_atTop]
    intro B
    have hex : ∃ F₀ : Finset ι, B ≤ ∑ i ∈ F₀, ‖(V s).adjoint (e i)‖ ^ 2 := by
      by_contra hno
      push Not at hno
      exact hNotSumm (summable_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ (hno F).le)
    obtain ⟨F₀, hF₀⟩ := hex
    rw [eventually_atTop]
    refine ⟨F₀, fun F hF ↦ hF₀.trans ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ ↦ sq_nonneg _
  refine ⟨ht_top, ?_⟩
  rintro ⟨Y, hY⟩
  have hnorm_tendsto :
      Tendsto
        (fun F : Finset ι ↦
          ‖(memLp_finiteRankGaussianApprox hK e F s).toLp (finiteRankGaussianApprox hK e F s)‖ ^ 2)
        atTop (𝓝 (‖Y‖ ^ 2)) :=
    (hY.norm).pow 2
  have hnorm_eq (F : Finset ι) :
      ‖(memLp_finiteRankGaussianApprox hK e F s).toLp (finiteRankGaussianApprox hK e F s)‖ ^ 2 =
        ∫ ω : ι → ℝ, ‖finiteRankGaussianApprox hK e F s ω‖ ^ 2 ∂stdGaussianProduct ι := by
    let fLp := (memLp_finiteRankGaussianApprox hK e F s).toLp (finiteRankGaussianApprox hK e F s)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hae : (fun ω : ι → ℝ ↦ ⟪fLp ω, fLp ω⟫_ℂ) =ᵐ[stdGaussianProduct ι]
        fun ω : ι → ℝ ↦ ((‖finiteRankGaussianApprox hK e F s ω‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(memLp_finiteRankGaussianApprox hK e F s).coeFn_toLp] with ω hω
      rw [hω]
      simp [inner_self_eq_norm_sq_to_K]
    rw [integral_congr_ae hae]
    have hint_sq : Integrable (fun ω : ι → ℝ ↦ ‖finiteRankGaussianApprox hK e F s ω‖ ^ 2)
        (stdGaussianProduct ι) :=
      (memLp_two_iff_integrable_sq_norm
        (memLp_finiteRankGaussianApprox hK e F s).aestronglyMeasurable).1
        (memLp_finiteRankGaussianApprox hK e F s)
    have hcomm := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_sq)
    simpa [sq] using hcomm.symm
  simp_rw [hnorm_eq] at hnorm_tendsto
  exact not_tendsto_nhds_of_tendsto_atTop ht_top (‖Y‖ ^ 2) hnorm_tendsto

end FiniteRankTruncation

end Papers.arxiv_2508_10321
