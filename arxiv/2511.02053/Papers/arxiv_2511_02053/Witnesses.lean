module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Papers.arxiv_2511_02053.ConvergenceAndVariance

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Matérn-3/2 Sobolev Equivalence and Joint Non-Vacuity Witness

This module establishes:

1. **Matérn $\nu = 3/2$ Sobolev equivalence** (`main_file.tex:762, 941–961`): the 1D Matérn RKHS
   of smoothness $\nu = 3/2$ is continuously linearly equivalent to the Sobolev space
   $H^2(\mathbb{R})$ (`TauCeti.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 2`) with explicit
   two-sided norm constants, and scaled $[0, R]$-restricted Matérn RKHSs identify cleanly via
   `RKHS.PullbackSpace`.
2. **Joint non-vacuity witness**: an explicit nontrivial model on the Matérn-3/2 pullback RKHS
   over $[0, 1]$ ($d = 3$, $N_1 = N_2 = 2$, $R = 1$, $M = L = 1$, coercivity $c = 1/256$,
   nonzero target $\boldsymbol{\phi} = B^{1/2} u \neq 0$, and Gaussian noise) simultaneously
   inhabiting all standing and local hypotheses of Theorems 5/B.4, 6, and B.5.
-/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

public section

namespace Papers.arxiv_2511_02053

/-! ### Part 1: Matérn $\nu = 3/2$ Sobolev Equivalence & Continuity (`main_file.tex:762, 941–961`)
-/

section MaternThreeHalves

/-- Canonical embedding of $r \in [0, R]$ into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def intervalToE1 {R : ℝ} (r : Set.Icc (0 : ℝ) R) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (r : ℝ))

/-- Unfolding equation for `intervalToE1`. -/
theorem intervalToE1_def {R : ℝ} (r : Set.Icc (0 : ℝ) R) :
    intervalToE1 r = WithLp.toLp 2 (fun _ ↦ (r : ℝ)) := by
  unfold intervalToE1; rfl

private lemma continuous_intervalToE1 {R : ℝ} : Continuous (intervalToE1 (R := R)) := by
  refine continuous_iff_continuousAt.2 fun r₀ ↦ ?_
  have hcoord : Continuous (fun r : Set.Icc (0 : ℝ) R ↦ fun _ : Fin 1 ↦ (r : ℝ)) :=
    continuous_pi fun _ ↦ continuous_subtype_val
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hcoord).continuousAt

private lemma norm_eq_mp_realFracSobolev_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : PaperLib.RealFracSobolev E s₁) :
    ‖Eq.mp (congrArg (fun t ↦ PaperLib.RealFracSobolev E s₁ ≃L[ℝ] PaperLib.RealFracSobolev E t) h)
      (ContinuousLinearEquiv.refl ℝ _) u‖ = ‖u‖ := by
  subst h; rfl

private lemma eq_mpr_realFracSobolev_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : PaperLib.RealFracSobolev E s₁) :
    Eq.mpr (congrArg (PaperLib.RealFracSobolev E) h)
      (Eq.mp (congrArg (fun t ↦
          PaperLib.RealFracSobolev E s₁ ≃L[ℝ] PaperLib.RealFracSobolev E t) h)
        (ContinuousLinearEquiv.refl ℝ _) u) = u := by
  subst h; rfl

/-- **Matérn $\nu = 3/2$ Sobolev Equivalence** (`main_file.tex:762, 948–960`):
in 1D, the Matérn RKHS of smoothness $\nu = 3/2$ (`s = 3/2 + 1/2 = 2`) is continuously linearly
equivalent to $H^2(\mathbb{R}) = \mathrm{RealFracSobolev}\;E_1\;2$, with explicit two-sided norm
constants and $[0, R]$-pullback identification for any scaled Matérn RKHS (`main_file.tex:943`). -/
theorem matern_three_halves_sobolev_equiv {R c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (Set.Icc (0 : ℝ) R) ℝ]
    (hker : ∀ x y : Set.Icc (0 : ℝ) R,
      RKHS.kernel H₀ x y 1 =
        c * Real.maternCorrelation (3 / 2) a (intervalToE1 x - intervalToE1 y)) :
    let hν : (0 : ℝ) < 3 / 2 := by norm_num
    let s : ℝ := (3 / 2 : ℝ) + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2
    let hs : s = 2 := by simp [s]; norm_num
    (∃ e : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha ≃L[ℝ]
        PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 2,
      (∀ (f : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha)
          (x : EuclideanSpace ℝ (Fin 1)),
        f x = Real.maternContinuousRep hν ha
          (Eq.mpr (congrArg (PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1))) hs) (e f)) x) ∧
      (∀ f : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha,
        Real.maternNormLowerConst 1 (3 / 2) a * ‖e f‖ ≤ ‖f‖) ∧
      (∀ f : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha,
        ‖f‖ ≤ Real.maternNormUpperConst 1 (3 / 2) a * ‖e f‖)) ∧
    (∃ eR : H₀ ≃L[ℝ]
        RKHS.PullbackSpace (Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha) intervalToE1,
      (∀ (f : H₀) (x : Set.Icc (0 : ℝ) R), eR f x = f x) ∧
      ∀ f : H₀, ‖eR f‖ = Real.sqrt c * ‖f‖) := by
  intro hν s hs
  refine ⟨?_, ?_⟩
  · have hm := Real.exists_continuousLinearEquiv_realFracSobolev_of_kernel_eq_mul_matern
      (E := EuclideanSpace ℝ (Fin 1)) (H := Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha)
      one_pos hν ha (fun x y ↦ by rw [Real.kernel_maternRKHS_one, one_mul])
    rcases hm with ⟨e₀, he₀_coe, he₀_lo, he₀_hi⟩
    let castCLE :
        PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) s ≃L[ℝ]
          PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 2 :=
      Eq.mp (congrArg (fun t ↦
          PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) s ≃L[ℝ]
            PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) t) hs)
        (ContinuousLinearEquiv.refl ℝ _)
    let e : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha ≃L[ℝ]
        PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 2 := e₀.trans castCLE
    have he_norm (f : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha) : ‖e f‖ = ‖e₀ f‖ := by
      dsimp only [e, ContinuousLinearEquiv.trans_apply, castCLE]
      exact norm_eq_mp_realFracSobolev_cast hs (e₀ f)
    have he_cast (f : Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha) :
        Eq.mpr (congrArg (PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1))) hs) (e f) =
          e₀ f := by
      dsimp only [e, ContinuousLinearEquiv.trans_apply, castCLE]
      exact eq_mpr_realFracSobolev_cast hs (e₀ f)
    refine ⟨e, fun f x ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
    · rw [he_cast f]; exact he₀_coe f x
    · rw [he_norm f]
      have hlo := he₀_lo f
      simpa [finrank_euclideanSpace_fin] using hlo
    · rw [he_norm f]
      have hhi := he₀_hi f
      simpa [finrank_euclideanSpace_fin] using hhi
  · obtain ⟨e₁, he₁_coe, he₁_norm⟩ := Real.exists_continuousLinearEquiv_of_kernel_eq_smul
      (H₁ := RKHS.PullbackSpace
        (Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν ha) intervalToE1)
      (H₂ := H₀) hc (fun x y ↦ by
        rw [hker x y, RKHS.kernel_pullbackSpace, Real.kernel_maternRKHS_one])
    refine ⟨e₁.symm, fun f x ↦ ?_, fun f ↦ ?_⟩
    · simpa using (he₁_coe (e₁.symm f) x).symm
    · have h := he₁_norm (e₁.symm f)
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h
      have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      calc ‖e₁.symm f‖ = Real.sqrt c * ((Real.sqrt c)⁻¹ * ‖e₁.symm f‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
        _ = Real.sqrt c * ‖f‖ := by rw [← h]

/-- Canonical 1D Matérn-3/2 RKHS pulled back along an arbitrary map `φ : Set.Icc 0 R → E1`. -/
abbrev MaternPullbackRKHS {R : ℝ} (φ : Set.Icc (0 : ℝ) R → EuclideanSpace ℝ (Fin 1)) : Type _ :=
  RKHS.PullbackSpace
    (Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) (by norm_num : (0 : ℝ) < 3 / 2) one_pos) φ

private lemma lp_secondCountable_of_p {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [TopologicalSpace.SeparableSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    SecondCountableTopology (Lp F p (volume : Measure E)) := inferInstance

private lemma realFracSobolev_secondCountable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) : SecondCountableTopology (PaperLib.RealFracSobolev E s) := by
  have hscR : SecondCountableTopology (Lp ℝ 2 (volume : Measure E)) :=
    @lp_secondCountable_of_p E ℝ _ _ _ _ _ _ _ 2 inferInstance ⟨by norm_num⟩
  have hscC : SecondCountableTopology (Lp ℂ 2 (volume : Measure E)) :=
    @lp_secondCountable_of_p E ℂ _ _ _ _ _ _ _ 2 inferInstance ⟨by norm_num⟩
  let Φ : PaperLib.RealFracSobolev E s →L[ℝ]
      Lp ℝ 2 (volume : Measure E) × Lp ℂ 2 (volume : Measure E) :=
    ContinuousLinearMap.prod PaperLib.RealFracSobolev.toLpCLM
      PaperLib.RealFracSobolev.weightedFourierCLM
  have hanti : AntilipschitzWith (Real.toNNReal (Real.sqrt 2)) Φ := by
    refine AddMonoidHomClass.antilipschitz_of_bound Φ fun u ↦ ?_
    have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖Φ u‖) ^ 2 := by
      have hΦ1 : ‖u.toLp‖ ≤ ‖Φ u‖ := by
        have := le_max_left ‖u.toLp‖ ‖u.weightedFourier‖
        simp [Φ, Prod.norm_def, PaperLib.RealFracSobolev.toLpCLM_apply,
          PaperLib.RealFracSobolev.weightedFourierCLM_apply]
      have hΦ2 : ‖u.weightedFourier‖ ≤ ‖Φ u‖ := by
        have := le_max_right ‖u.toLp‖ ‖u.weightedFourier‖
        simp [Φ, Prod.norm_def, PaperLib.RealFracSobolev.toLpCLM_apply,
          PaperLib.RealFracSobolev.weightedFourierCLM_apply]
      have h1sq : ‖u.toLp‖ ^ 2 ≤ ‖Φ u‖ ^ 2 := by gcongr
      have h2sq : ‖u.weightedFourier‖ ^ 2 ≤ ‖Φ u‖ ^ 2 := by gcongr
      have hsum : ‖u‖ ^ 2 = ‖u.weightedFourier‖ ^ 2 + ‖u.toLp‖ ^ 2 := by
        rw [PaperLib.RealFracSobolev.norm_sq_eq,
          PaperLib.RealFracSobolev.fracSeminormSq_eq_norm_sq]
      rw [hsum, mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    have hle := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
    simpa [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)] using hle
  have hsep : TopologicalSpace.SeparableSpace (PaperLib.RealFracSobolev E s) :=
    (hanti.isEmbedding Φ.continuous).separableSpace
  exact @UniformSpace.secondCountable_of_separable _ _ _ hsep

/-- Second-countability of any pullback 1D Matérn-3/2 RKHS. -/
theorem maternPullbackRKHS_secondCountable {R : ℝ}
    (φ : Set.Icc (0 : ℝ) R → EuclideanSpace ℝ (Fin 1)) :
    SecondCountableTopology (MaternPullbackRKHS φ) := by
  let hν : (0 : ℝ) < 3 / 2 := by norm_num
  have hscSob : SecondCountableTopology
      (PaperLib.RealFracSobolev (EuclideanSpace ℝ (Fin 1))
        ((3 / 2 : ℝ) + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2)) :=
    realFracSobolev_secondCountable _
  let e := Real.maternRKHSToSobolevCLE (E := EuclideanSpace ℝ (Fin 1)) hν one_pos
  have hsepMat : TopologicalSpace.SeparableSpace
      (Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν one_pos) :=
    e.toHomeomorph.isEmbedding.separableSpace
  have hdense : DenseRange
      (Submodule.Quotient.mk :
        Real.MaternRKHS (EuclideanSpace ℝ (Fin 1)) hν one_pos → MaternPullbackRKHS φ) :=
    (Submodule.Quotient.mk_surjective _).denseRange
  have hsepPull : TopologicalSpace.SeparableSpace (MaternPullbackRKHS φ) :=
    hdense.separableSpace continuous_quot_mk
  exact @UniformSpace.secondCountable_of_separable _ _ _ hsepPull

/-- Continuity of reproducing-kernel sections of `MaternPullbackRKHS`. -/
theorem continuous_rkhsKer_maternPullback {R : ℝ}
    {φ : Set.Icc (0 : ℝ) R → EuclideanSpace ℝ (Fin 1)} (hφ : Continuous φ) (pq : SpeciesPair) :
    Continuous (rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  have hcorr_cont : Continuous (fun r : Set.Icc (0 : ℝ) R ↦
      Real.maternCorrelation (3 / 2) 1 (φ r - φ r₀)) :=
    (Real.continuous_maternCorrelation (by norm_num : (0 : ℝ) < 3 / 2) one_pos).comp
      (hφ.sub continuous_const)
  have hcorr0 : Real.maternCorrelation (3 / 2) 1 (φ r₀ - φ r₀) = 1 := by
    rw [sub_self, Real.maternCorrelation_zero]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (Metric.continuousAt_iff.1 (hcorr_cont.continuousAt (x := r₀))) (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun {r} hr ↦ ?_⟩
  have hdiff : |Real.maternCorrelation (3 / 2) 1 (φ r - φ r₀) - 1| < ε ^ 2 / 2 := by
    simpa [Real.dist_eq, hcorr0] using hδ hr
  have hk (x y : Set.Icc (0 : ℝ) R) :
      rkhsKernel (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq x y =
        Real.maternCorrelation (3 / 2) 1 (φ x - φ y) := by
    rw [rkhsKernel_def, inner_rkhsKer_left, rkhsKer_def, RKHS.scalarKer_apply,
      RKHS.kernel_pullbackSpace, Real.kernel_maternRKHS_one,
      ← Real.maternCorrelation_neg, neg_sub]
  have hsq : dist (rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq r)
      (rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq r₀) ^ 2 =
      2 - 2 * Real.maternCorrelation (3 / 2) 1 (φ r - φ r₀) := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, ← rkhsKernel_def, ← rkhsKernel_def, ← rkhsKernel_def, ← rkhsKernel_def,
      rkhsKernel_symm _ pq r₀ r, hk r r, hk r r₀, hk r₀ r₀, sub_self, sub_self,
      Real.maternCorrelation_zero]
    ring
  have hlt : dist (rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq r)
      (rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq r₀) ^ 2 < ε ^ 2 := by
    rw [hsq]
    have h1 := (abs_lt.1 hdiff).1
    linarith
  nlinarith [dist_nonneg (x := rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq r)
    (y := rkhsKer (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) pq r₀)]

/-- Unit uniform diagonal kernel bound for any pullback 1D Matérn-3/2 RKHS. -/
theorem hasBoundedKernel_maternPullback {R : ℝ}
    (φ : Set.Icc (0 : ℝ) R → EuclideanSpace ℝ (Fin 1)) :
    HasBoundedKernel (fun _ : SpeciesPair ↦ MaternPullbackRKHS φ) (fun _ ↦ 1) := by
  rw [hasBoundedKernel_def]
  intro pq r
  refine ⟨zero_le_one, ?_⟩
  rw [rkhsKernel_def, inner_rkhsKer_left, rkhsKer_def, RKHS.scalarKer_apply,
    RKHS.kernel_pullbackSpace, Real.kernel_maternRKHS_one, sub_self,
    Real.maternCorrelation_zero, one_pow]

end MaternThreeHalves

/-! ### Part 2: Joint Non-Vacuity Witness (Theorems 5/B.4, 6, and B.5) -/

section JointNonVacuityWitness

/-- Any family of constant random elements is mutually independent (`iIndepFun`). -/
theorem iIndepFun_const_fun {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ι → β) :
    iIndepFun (fun (i : ι) (_ : Ω) ↦ c i) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ i ∈ S, c i ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ := by
      ext ω; simpa using hmem
    have hprod : (∏ i ∈ S, P ((fun _ : Ω ↦ c i) ⁻¹' sets i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [show ((fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ from Set.eq_univ_iff_forall.2
          fun _ ↦ hmem i hi, measure_univ]
    rw [hinter, measure_univ, hprod]
  · push Not at hmem
    rcases hmem with ⟨i₀, hi₀, hc₀⟩
    have hempty : ((fun _ : Ω ↦ c i₀) ⁻¹' sets i₀) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ ↦ hc₀
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦
        (Set.mem_iInter₂.1 hω i₀ hi₀ : c i₀ ∈ sets i₀) |> hc₀
    have hprod : (∏ i ∈ S, P ((fun _ : Ω ↦ c i) ⁻¹' sets i)) = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hempty, measure_empty])
    rw [hinter, measure_empty, hprod]

private lemma witness_integrable_finset_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ p ∈ s, Integrable f (μ p)) :
    Integrable f (∑ p ∈ s, μ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add_measure
        (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma witness_integral_finset_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ p ∈ s, Integrable f (μ p)) :
    ∫ x, f x ∂(∑ p ∈ s, μ p) = ∑ p ∈ s, ∫ x, f x ∂(μ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (hf a (Finset.mem_insert_self a s))
          (witness_integrable_finset_sum_measure s μ
            fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)),
        ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]

private noncomputable def witnessConfig : StateVec 3 2 2
  | Sum.inl 0 => 0
  | Sum.inl 1 => (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1
  | Sum.inr 0 => (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1
  | Sum.inr 1 => (1 / 2 : ℝ) • EuclideanSpace.single (2 : Fin 3) 1

private lemma witness_coord_sq_sum_basis {a b : Fin 3} (hab : a ≠ b) :
    ‖(1 / 2 : ℝ) • EuclideanSpace.single a (1 : ℝ) -
      (1 / 2 : ℝ) • EuclideanSpace.single b (1 : ℝ)‖ = Real.sqrt (1 / 2) := by
  have hsq : ‖(1 / 2 : ℝ) • EuclideanSpace.single a (1 : ℝ) -
      (1 / 2 : ℝ) • EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 3,
        ‖((1 / 2 : ℝ) • EuclideanSpace.single a (1 : ℝ) -
          (1 / 2 : ℝ) • EuclideanSpace.single b (1 : ℝ)) i‖ ^ 2 =
        ∑ i : Fin 3, (if i = a then (1 / 4 : ℝ) else 0) +
          ∑ i : Fin 3, (if i = b then (1 / 4 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
        smul_eq_mul]
      by_cases hia : i = a <;> by_cases hib : i = b
      · exact (hab (hia.symm.trans hib)).elim
      · subst hia; simp [hab]; norm_num
      · subst hib; simp [hab.symm]; norm_num
      · simp [hia, hib]
    rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma witness_pairDist_inl0_inl1 :
    pairDist witnessConfig (Sum.inl 0) (Sum.inl 1) = 1 / 2 := by
  simp only [pairDist_def, dispVec_def, witnessConfig, sub_zero, norm_smul,
    EuclideanSpace.single, PiLp.norm_single,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one, mul_one]

private lemma witness_pairDist_inl0_inr0 :
    pairDist witnessConfig (Sum.inl 0) (Sum.inr 0) = 1 / 2 := by
  simp only [pairDist_def, dispVec_def, witnessConfig, sub_zero, norm_smul,
    EuclideanSpace.single, PiLp.norm_single,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one, mul_one]

private lemma witness_pairDist_inl0_inr1 :
    pairDist witnessConfig (Sum.inl 0) (Sum.inr 1) = 1 / 2 := by
  simp only [pairDist_def, dispVec_def, witnessConfig, sub_zero, norm_smul,
    EuclideanSpace.single, PiLp.norm_single,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one, mul_one]

private lemma witness_pairDist_inl1_inr0 :
    pairDist witnessConfig (Sum.inl 1) (Sum.inr 0) = Real.sqrt (1 / 2) := by
  simpa [pairDist_def, dispVec_def, witnessConfig, norm_sub_rev] using
    witness_coord_sq_sum_basis (a := 0) (b := 1) (by decide)

private lemma witness_pairDist_inl1_inr1 :
    pairDist witnessConfig (Sum.inl 1) (Sum.inr 1) = Real.sqrt (1 / 2) := by
  simpa [pairDist_def, dispVec_def, witnessConfig, norm_sub_rev] using
    witness_coord_sq_sum_basis (a := 0) (b := 2) (by decide)

private lemma witness_pairDist_inr0_inr1 :
    pairDist witnessConfig (Sum.inr 0) (Sum.inr 1) = Real.sqrt (1 / 2) := by
  simpa [pairDist_def, dispVec_def, witnessConfig, norm_sub_rev] using
    witness_coord_sq_sum_basis (a := 1) (b := 2) (by decide)

private lemma witness_pairDist_mem_Icc (i i' : AgentIdx 2 2) :
    pairDist witnessConfig i i' ∈ Set.Icc (0 : ℝ) 1 := by
  have hsqrt_le : Real.sqrt (1 / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hsqrt : Real.sqrt (1 / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, hsqrt_le⟩
  rcases i with i | i <;> rcases i' with i' | i'
  · fin_cases i <;> fin_cases i' <;> dsimp
    · simp
    · rw [witness_pairDist_inl0_inl1]; exact hhalf
    · rw [pairDist_symm, witness_pairDist_inl0_inl1]; exact hhalf
    · simp
  · fin_cases i <;> fin_cases i' <;> dsimp
    · rw [witness_pairDist_inl0_inr0]; exact hhalf
    · rw [witness_pairDist_inl0_inr1]; exact hhalf
    · rw [witness_pairDist_inl1_inr0]; exact hsqrt
    · rw [witness_pairDist_inl1_inr1]; exact hsqrt
  · fin_cases i <;> fin_cases i' <;> dsimp
    · rw [pairDist_symm, witness_pairDist_inl0_inr0]; exact hhalf
    · rw [pairDist_symm, witness_pairDist_inl1_inr0]; exact hsqrt
    · rw [pairDist_symm, witness_pairDist_inl0_inr1]; exact hhalf
    · rw [pairDist_symm, witness_pairDist_inl1_inr1]; exact hsqrt
  · fin_cases i <;> fin_cases i' <;> dsimp
    · simp
    · rw [witness_pairDist_inr0_inr1]; exact hsqrt
    · rw [pairDist_symm, witness_pairDist_inr0_inr1]; exact hsqrt
    · simp

private lemma witness_coercivity :
    let H := fun _ : SpeciesPair ↦ MaternPullbackRKHS (intervalToE1 (R := 1))
    SatisfiesCoercivity H (trajStateMeasure (Measure.dirac witnessConfig) (fun _ : Fin 1 ↦ id))
      (fun _ ↦ 1 / 256) := by
  intro H
  rw [satisfiesCoercivity_def]
  refine ⟨fun _ ↦ by norm_num, fun φ ↦ ?_⟩
  have htraj_eq : trajStateMeasure (Measure.dirac witnessConfig) (fun _ : Fin 1 ↦ id) =
      Measure.dirac witnessConfig := by
    simp [trajStateMeasure_def]
  rw [htraj_eq]
  have hrhs : stateL2NormSq (Measure.dirac witnessConfig)
      (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) =
      (1 / 4 : ℝ) * ∑ i : AgentIdx 2 2, ‖interactionForce (prodRKHSExtendZero φ)
        witnessConfig i‖ ^ 2 := by
    rw [stateL2NormSq_def, stateL2Inner_def]
    simp_rw [integral_dirac]
    simp [totalAgents_def]
  have hlhs_pq (pq : SpeciesPair) :
      ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure
          (Measure.dirac witnessConfig) pq) =
        ((pairNormConst 2 2 pq : ℝ)⁻¹) * ∑ p ∈ activePairs 2 2 pq,
          pairDist witnessConfig p.1 p.2 ^ 2 *
            (prodRKHSExtendZero φ pq (pairDist witnessConfig p.1 p.2)) ^ 2 := by
    have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
    have hdens_lt : ∀ᵐ r ∂(pairDistMeasure (Measure.dirac witnessConfig) pq),
        ENNReal.ofReal (r ^ 2) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [weightedPairDistMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
      pairDistMeasure_def]
    simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Measure.map_dirac]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      witness_integral_finset_sum_measure _ _ (fun _ _ ↦ integrable_dirac (by finiteness))]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_dirac]
  have h12mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hsqmem : Real.sqrt (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by norm_num)⟩
  set a00 := (φ (0, 0)) ⟨1 / 2, h12mem⟩
  set a01 := (φ (0, 1)) ⟨1 / 2, h12mem⟩
  set b01 := (φ (0, 1)) ⟨Real.sqrt (1 / 2), hsqmem⟩
  set a10 := (φ (1, 0)) ⟨1 / 2, h12mem⟩
  set b10 := (φ (1, 0)) ⟨Real.sqrt (1 / 2), hsqmem⟩
  set c11 := (φ (1, 1)) ⟨Real.sqrt (1 / 2), hsqmem⟩
  have hsum_active (pq : SpeciesPair) (f : AgentIdx 2 2 × AgentIdx 2 2 → ℝ) :
      ∑ p ∈ activePairs 2 2 pq, f p =
        ∑ i : AgentIdx 2 2, ∑ i' : AgentIdx 2 2,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧ i' ≠ i then f (i, i') else 0 := by
    rw [activePairs_def, Finset.sum_filter, Fintype.sum_prod_type]
  have h00_val :
      (1 / 256 : ℝ) * ∫ r, (prodRKHSExtendZero φ (0, 0) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac witnessConfig) (0, 0)) =
        (1 / 1024 : ℝ) * a00 ^ 2 := by
    rw [hlhs_pq, hsum_active]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr]
    dsimp only [a00]
    norm_num [pairDist_symm, witness_pairDist_inl0_inl1, prodRKHSExtendZero_apply,
      extendZero_of_mem _ h12mem]
    ring
  have h01_val :
      (1 / 256 : ℝ) * ∫ r, (prodRKHSExtendZero φ (0, 1) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac witnessConfig) (0, 1)) =
        (1 / 2048 : ℝ) * a01 ^ 2 + (1 / 1024 : ℝ) * b01 ^ 2 := by
    rw [hlhs_pq, hsum_active]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr, witness_pairDist_inl0_inr0,
      witness_pairDist_inl0_inr1, witness_pairDist_inl1_inr0, witness_pairDist_inl1_inr1,
      prodRKHSExtendZero_apply, extendZero_of_mem _ h12mem, extendZero_of_mem _ hsqmem]
    dsimp only [a01, b01]
    norm_num; ring
  have h10_val :
      (1 / 256 : ℝ) * ∫ r, (prodRKHSExtendZero φ (1, 0) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac witnessConfig) (1, 0)) =
        (1 / 2048 : ℝ) * a10 ^ 2 + (1 / 1024 : ℝ) * b10 ^ 2 := by
    rw [hlhs_pq, hsum_active]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr, pairDist_symm, witness_pairDist_inl0_inr0,
      witness_pairDist_inl0_inr1, witness_pairDist_inl1_inr0, witness_pairDist_inl1_inr1,
      prodRKHSExtendZero_apply, extendZero_of_mem _ h12mem, extendZero_of_mem _ hsqmem]
    dsimp only [a10, b10]
    norm_num; ring
  have h11_val :
      (1 / 256 : ℝ) * ∫ r, (prodRKHSExtendZero φ (1, 1) r) ^ 2
          ∂(weightedPairDistMeasure (Measure.dirac witnessConfig) (1, 1)) =
        (1 / 512 : ℝ) * c11 ^ 2 := by
    rw [hlhs_pq, hsum_active]
    simp only [pairNormConst_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      agentSpecies_inl, agentSpecies_inr, pairDist_symm, witness_pairDist_inr0_inr1,
      prodRKHSExtendZero_apply, extendZero_of_mem _ hsqmem]
    dsimp only [c11]
    norm_num; ring
  have hF_inl0 :
      (1 / 4 : ℝ) * ‖interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inl 0)‖ ^ 2 =
        (1 / 256 : ℝ) * a00 ^ 2 + (1 / 128 : ℝ) * a01 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, interactionForce_inl]
    simp only [Fin.sum_univ_two, totalAgents_def, dispVec_def, witnessConfig,
      pairDist_self, witness_pairDist_inl0_inl1, witness_pairDist_inl0_inr0,
      witness_pairDist_inl0_inr1, prodRKHSExtendZero_apply, extendZero_of_mem _ h12mem,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    dsimp only [a00, a01]
    norm_num; ring
  have hF_inl1_coord1 :
      (1 / 4 : ℝ) * (interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inl 1) 1) ^ 2 =
        (1 / 256 : ℝ) * b01 ^ 2 := by
    rw [interactionForce_inl]
    simp only [Fin.sum_univ_two, totalAgents_def, dispVec_def, witnessConfig,
      pairDist_symm, witness_pairDist_inl0_inl1, pairDist_self, witness_pairDist_inl1_inr0,
      witness_pairDist_inl1_inr1, prodRKHSExtendZero_apply, extendZero_of_mem _ hsqmem,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul]
    dsimp only [b01]
    norm_num; ring
  have hF_inr0 :
      (1 / 4 : ℝ) * ‖interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inr 0)‖ ^ 2 =
        (1 / 256 : ℝ) * b10 ^ 2 + (1 / 256 : ℝ) * (a10 + b10 + c11) ^ 2 +
          (1 / 256 : ℝ) * c11 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, interactionForce_inr]
    simp only [Fin.sum_univ_two, totalAgents_def, dispVec_def, witnessConfig,
      pairDist_symm, witness_pairDist_inl0_inr0, witness_pairDist_inl1_inr0,
      pairDist_self, witness_pairDist_inr0_inr1, prodRKHSExtendZero_apply,
      extendZero_of_mem _ h12mem, extendZero_of_mem _ hsqmem,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    dsimp only [a10, b10, c11]
    norm_num; ring
  have hF_inl1_ge :
      (1 / 256 : ℝ) * b01 ^ 2 ≤
        (1 / 4 : ℝ) * ‖interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inl 1)‖ ^ 2 := by
    rw [← hF_inl1_coord1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : 0 ≤ (interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inl 1) 0) ^ 2 :=
      sq_nonneg _
    have h2 : 0 ≤ (interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inl 1) 2) ^ 2 :=
      sq_nonneg _
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  have hF_inr1_nn :
      0 ≤ (1 / 4 : ℝ) * ‖interactionForce (prodRKHSExtendZero φ) witnessConfig (Sum.inr 1)‖ ^ 2 :=
    by positivity
  have hcs : a10 ^ 2 ≤ 3 * (a10 + b10 + c11) ^ 2 + 3 * b10 ^ 2 + 3 * c11 ^ 2 := by
    nlinarith [sq_nonneg (2 * a10 + 3 * b10 + 3 * c11), sq_nonneg (a10 + 3 * b10),
      sq_nonneg (b10 - c11)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [h00_val, h01_val, h10_val, h11_val, hrhs, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_two]
  rw [mul_add, mul_add, mul_add, hF_inl0, hF_inr0]
  linarith [hcs, hF_inl1_ge, hF_inr1_nn, sq_nonneg a00, sq_nonneg a01, sq_nonneg b01,
    sq_nonneg b10, sq_nonneg c11, sq_nonneg (a10 + b10 + c11)]

/-- **Joint Non-Vacuity Witness** for Theorems 5/B.4 (`noisy_sample_error_confidence`),
6 (`krr_convergence_rate`), and B.5 (`gpPosteriorVar_abs_confidence`) on a genuine Matérn-3/2
pullback RKHS over $[0, 1]$, with $d = 3$, $N_1 = N_2 = 2$, $R = 1$, $M = L = 1$, coercivity
$c = 1/256$, source element $\boldsymbol{\phi} = B^{1/2} u \neq 0$, and i.i.d. $\mathcal{N}(0, 1)$
noise on the product probability space. -/
theorem joint_nonvacuity_witness_matern_three_halves :
    let H := fun _ : SpeciesPair ↦ MaternPullbackRKHS (intervalToE1 (R := 1))
    ∃ (μ₀ : Measure (StateVec 3 2 2))
      (_ : IsProbabilityMeasure μ₀)
      (traj : Fin 1 → StateVec 3 2 2 → StateVec 3 2 2)
      (htraj : ∀ l, Measurable (traj l))
      (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) 1)
      (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
      (κ : SpeciesPair → ℝ)
      (hκ : HasBoundedKernel H κ)
      (c : SpeciesPair → ℝ)
      (_ : SatisfiesCoercivity H (trajStateMeasure μ₀ traj) c)
      (u : ProdRKHS H)
      (φ : ProdRKHS H)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Xdata : Fin 1 → Ω → Fin 1 → StateVec 3 2 2)
      (eps : ObsIdx 3 2 2 1 1 → Ω → ℝ),
      u ≠ 0 ∧ φ ≠ 0 ∧
      φ = @popNormalPow 3 2 2 1 H _ _ _ _ zero_le_one hker_cont κ hκ
        (trajStateMeasure μ₀ traj) (isProbabilityMeasure_trajState Nat.one_pos htraj)
        hsupp (1 / 2) u ∧
      iIndepFun Xdata P ∧
      (∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P) ∧
      iIndepFun eps P ∧
      (∀ idx, HasLaw (eps idx) (gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩) P) ∧
      IndepFun (fun ω (m : Fin 1) (l : Fin 1) ↦ Xdata m ω l)
        (fun ω (idx : ObsIdx 3 2 2 1 1) ↦ eps idx ω) P ∧
      (1 - (1 / 2 : ℝ) ≤ P.real {ω |
        ‖krrEstimator (H := H) (fun _ ↦ 1) (fun m ↦ Xdata m ω)
              (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) -
            @popRegularizedEstimator 3 2 2 1 H _ _ _ _ zero_le_one hker_cont κ hκ
              (trajStateMeasure μ₀ traj) (isProbabilityMeasure_trajState Nat.one_pos htraj)
              hsupp (fun _ ↦ 1) φ‖ ≤
          sampleErrBoundWithNoise κ c 1 (fun _ ↦ 1) 1 φ 1 1 2 2 (1 / 2)}) ∧
      (1 - (1 / 2 : ℝ) ≤ P.real {ω |
        ‖krrEstimator (H := H) (fun _ ↦ balancedRegSchedule 1 (1 / 2))
              (fun m ↦ Xdata m ω)
              (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) - φ‖ ≤
          convergenceErrConst κ c 1 1 1 2 2 φ u * Real.log (8 / (1 / 2 : ℝ)) *
            ((1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) / (2 * (1 / 2) + 2)))}) ∧
      (1 - (1 / 2 : ℝ) ≤ P.real {ω |
        |gpPosteriorVar (scaledPriorKernel (N₁ := 2) (N₂ := 2) (M := 1) (L := 1) H 1 1)
            (fun m ↦ Xdata m ω) 1 (0, 0) (1 / 2)| ≤
          (maxKappa κ * (1 : ℝ) ^ 2 / (1 * 1 * 1 * totalAgents 2 2)) *
            (Real.sqrt 2 * maxKappa κ +
              noiseFreeSampleErrBound κ c 1 (fun _ ↦ 1)
                (kernelCrossTargetRKHS H (0, 0) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1))
                1 (1 / 2))}) := by
  intro H
  let μ₀ : Measure (StateVec 3 2 2) := Measure.dirac witnessConfig
  let traj : Fin 1 → StateVec 3 2 2 → StateVec 3 2 2 := fun _ ↦ id
  let ρ := trajStateMeasure μ₀ traj
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := inferInstance
  have htraj : ∀ l : Fin 1, Measurable (traj l) := fun _ ↦ measurable_id
  have hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) 1 := by
    have hX : ρ = Measure.dirac witnessConfig := by simp [ρ, trajStateMeasure_def, traj, μ₀]
    rw [hX, ae_dirac_iff (by measurability)]
    exact witness_pairDist_mem_Icc
  have hker_cont : ∀ pq, Continuous (rkhsKer H pq) := fun pq ↦
    continuous_rkhsKer_maternPullback continuous_intervalToE1 pq
  let κ : SpeciesPair → ℝ := fun _ ↦ 1
  have hκ : HasBoundedKernel H κ := hasBoundedKernel_maternPullback _
  have hprob_ρ : IsProbabilityMeasure ρ := isProbabilityMeasure_trajState Nat.one_pos htraj
  have hc : SatisfiesCoercivity H ρ (fun _ ↦ 1 / 256) := witness_coercivity
  have h12mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  set u := kernelCrossTargetRKHS H (0, 0) h12mem
  set B := popNormalOp zero_le_one hker_cont hκ hsupp
  set φ := popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2) u
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [kernelCrossTargetRKHS_def, PiLp.norm_single]
    have hsq : ‖rkhsKer H (0, 0) ⟨1 / 2, h12mem⟩‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_rkhsKer_left, rkhsKer_def, RKHS.scalarKer_apply,
        RKHS.kernel_pullbackSpace, Real.kernel_maternRKHS_one, sub_self,
        Real.maternCorrelation_zero]
    nlinarith [norm_nonneg (rkhsKer H (0, 0) ⟨1 / 2, h12mem⟩)]
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hBu_inner : 0 < ⟪B u, u⟫_ℝ := by
    have hco := ((satisfiesCoercivity_def _ _ _).1 hc).2 u
    have hdirac_ρ : ρ = Measure.dirac witnessConfig := by simp [ρ, trajStateMeasure_def, traj, μ₀]
    have hlhs : ∫ r, (prodRKHSExtendZero u (0, 0) r) ^ 2
        ∂(weightedPairDistMeasure ρ (0, 0)) = (1 / 4 : ℝ) := by
      have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
      have hdens_lt : ∀ᵐ r ∂(pairDistMeasure ρ (0, 0)), ENNReal.ofReal (r ^ 2) < ⊤ :=
        Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      rw [weightedPairDistMeasure_def,
        integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt, hdirac_ρ,
        pairDistMeasure_def]
      simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Measure.map_dirac]
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
        witness_integral_finset_sum_measure _ _ (fun _ _ ↦ integrable_dirac (by finiteness))]
      have hsum_act : ∑ p ∈ activePairs 2 2 (0, 0),
          ∫ r, r ^ 2 * (prodRKHSExtendZero u (0, 0) r) ^ 2
            ∂(Measure.dirac (pairDist witnessConfig p.1 p.2)) = (1 / 2 : ℝ) := by
        simp_rw [integral_dirac]
        rw [activePairs_def, Finset.sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, agentSpecies_inl, agentSpecies_inr]
        have hu12 : prodRKHSExtendZero u (0, 0) (1 / 2) = 1 := by
          rw [prodRKHSExtendZero_apply, extendZero_of_mem _ h12mem]
          dsimp only [u]
          rw [kernelCrossTargetRKHS_def]
          have hsing : (PiLp.single 2 (0, 0) (rkhsKer H (0, 0) ⟨1 / 2, h12mem⟩)) (0, 0) =
              rkhsKer H (0, 0) ⟨1 / 2, h12mem⟩ := PiLp.single_eq_same (p := 2) (0, 0) _
          rw [hsing, rkhsKer_def, RKHS.scalarKer_apply, RKHS.kernel_pullbackSpace,
            Real.kernel_maternRKHS_one, sub_self, Real.maternCorrelation_zero]
        have hpd10 : pairDist witnessConfig (Sum.inl 1) (Sum.inl 0) = 1 / 2 := by
          rw [pairDist_symm, witness_pairDist_inl0_inl1]
        simp only [witness_pairDist_inl0_inl1, hpd10, hu12]
        norm_num
      rw [hsum_act]
      simp [pairNormConst_eq]
      norm_num
    have hterm_ge : (1 / 1024 : ℝ) ≤
        ∑ pq : SpeciesPair, (1 / 256 : ℝ) *
          ∫ r, (prodRKHSExtendZero u pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      have h00 : (1 / 256 : ℝ) * ∫ r, (prodRKHSExtendZero u (0, 0) r) ^ 2
          ∂(weightedPairDistMeasure ρ (0, 0)) = 1 / 1024 := by rw [hlhs]; norm_num
      have hnn (pq : SpeciesPair) : 0 ≤ (1 / 256 : ℝ) *
          ∫ r, (prodRKHSExtendZero u pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith [h00, hnn (0, 1), hnn (1, 0), hnn (1, 1)]
    have hnormB : ⟪B u, u⟫_ℝ =
        stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero u) X) := by
      rw [real_inner_comm]
      exact inner_popNormalOp_self zero_le_one hker_cont hκ hsupp u
    linarith [hnormB, hco, hterm_ge]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hB_nn : 0 ≤ B := popNormalOp_nonneg zero_le_one hker_cont hκ hsupp
    have hspec : spectrum ℝ B ⊆ Set.Ici 0 := spectrum_nonneg_of_nonneg hB_nn
    have hcomp : popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2) *
        popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2) = B := by
      rw [popNormalPow_def, ← cfc_mul (f := fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
        (g := fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) B
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))]
      have hcongr : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) B =
          cfc (id : ℝ → ℝ) B := by
        refine cfc_congr fun x hx ↦ ?_
        have hx0 : 0 ≤ x := hspec hx
        rw [← Real.rpow_add' hx0 (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          Real.rpow_one, id_eq]
      rw [hcongr, cfc_id ℝ B]
    have hBu0 : B u = 0 := by
      calc B u = (popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2) *
              popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2)) u := by rw [hcomp]
        _ = popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2) φ := rfl
        _ = popNormalPow zero_le_one hker_cont hκ hsupp (1 / 2) 0 := by rw [h0]
        _ = 0 := map_zero _
    rw [hBu0, inner_zero_left] at hBu_inner
    exact lt_irrefl 0 hBu_inner
  let Ω := ObsIdx 3 2 2 1 1 → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.pi fun _ ↦ gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
  have hprob_P : IsProbabilityMeasure P :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _
      (fun _ ↦ gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
  let Xdata : Fin 1 → Ω → Fin 1 → StateVec 3 2 2 := fun _ _ _ ↦ witnessConfig
  let eps : ObsIdx 3 2 2 1 1 → Ω → ℝ := fun idx ω ↦ ω idx
  have hindepX : iIndepFun Xdata P :=
    @iIndepFun_const_fun _ _ _ _ _ P hprob_P (fun _ _ ↦ witnessConfig)
  have hlawX (m l : Fin 1) : HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    change P.map (fun _ : Ω ↦ witnessConfig) = Measure.map id (Measure.dirac witnessConfig)
    rw [Measure.map_const, Measure.map_id, measure_univ, one_smul]
  have hindepEps : iIndepFun eps P :=
    @iIndepFun_pi _ _ (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ ↦ gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      (fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hlawEps (idx : ObsIdx 3 2 2 1 1) :
      HasLaw (eps idx) (gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩) P :=
    (@measurePreserving_eval _ _ _ _
      (fun _ : ObsIdx 3 2 2 1 1 ↦ gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      idx).hasLaw
  have hindepXE : IndepFun (fun ω (m : Fin 1) (l : Fin 1) ↦ Xdata m ω l)
      (fun ω (idx : ObsIdx 3 2 2 1 1) ↦ eps idx ω) P :=
    @indepFun_const_left _ _ _ _ P _ _ (instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure P)
      (fun (_ _ : Fin 1) ↦ witnessConfig) _
  have h5 := @noisy_sample_error_confidence 3 2 2 1 H _ _ _ _ 1 1
    (by decide) (by decide) zero_le_one Nat.one_pos Nat.one_pos hker_cont κ hκ μ₀
    hprob_μ₀ traj htraj hsupp _ hc (fun _ ↦ 1) (fun _ ↦ one_pos) φ Ω mΩ P hprob_P
    Xdata hindepX hlawX eps hindepEps 1 zero_le_one hlawEps hindepXE (1 / 2)
    (by norm_num) (by norm_num)
  have h6 := @krr_convergence_rate 3 2 2 1 H _ _ _ _ 1 1
    (by decide) (by decide) zero_le_one Nat.one_pos Nat.one_pos hker_cont κ hκ μ₀
    hprob_μ₀ traj htraj hsupp _ hc (1 / 2) (by norm_num) (by norm_num) u Ω mΩ P hprob_P
    Xdata hindepX hlawX eps hindepEps 1 zero_le_one hlawEps hindepXE (1 / 2)
    (by norm_num) (by norm_num)
  have hB5 := @gpPosteriorVar_abs_confidence 3 2 2 1 H _ _ _ _ 1 1
    (by decide) (by decide) zero_le_one Nat.one_pos Nat.one_pos hker_cont κ hκ μ₀
    hprob_μ₀ traj htraj hsupp _ hc 1 1 one_pos one_pos (0, 0) (1 / 2) h12mem
    Ω mΩ P hprob_P Xdata hindepX hlawX (1 / 2) (by norm_num) (by norm_num)
  refine ⟨μ₀, hprob_μ₀, traj, htraj, hsupp, hker_cont, κ, hκ, fun _ ↦ 1 / 256, hc, u, φ,
    Ω, mΩ, P, hprob_P, Xdata, eps, hu_ne, hφ_ne, rfl, hindepX, hlawX, hindepEps, hlawEps,
    hindepXE, h5, h6, ?_⟩
  simpa only [Nat.cast_one] using hB5

end JointNonVacuityWitness

end Papers.arxiv_2511_02053
