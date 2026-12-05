module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.TiltedBoxModel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Canonical Adaptive Sampling Space and Joint Non-Vacuity Witness (`arXiv:2504.03560`)

This module constructs the canonical `Measure.infinitePi` probability space `(BoxOmega,
boxFiltration, boxMeasure)` for the 3-atom tilted box model from `TiltedBoxModel`, proves
`IsAdaptiveISSampling` and `AssumptionRegIV`, and establishes the joint non-vacuity master theorem
`exists_joint_coupled_nda_instance` simultaneously instantiating all assumptions and main theorems
(`thm_as_conv`, `prop_fin_time_ident`, `thm_asymp_norm`, `cor_asymp_norm`) under standard Lean
axioms.
-/

public section

open Bornology Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

attribute [local simp] mem_polyhedron_iff mem_activeFinset_iff mem_inactiveFinset_iff
  mem_activeNullspace_iff activeProjector_comp_self activeProjector_apply_idem
  hessianLin_apply toEuclideanLin_hessianMatrix ndaAvg_apply
  rnISStochGrad_apply paramISStochGrad_apply expTiltCgf_apply expTiltRatio_apply
  expTiltMeasure_apply_eq isVarLoss_apply isVarObj_apply isVarStochGrad_apply
  ofLp_jointVec jointFst_apply jointSnd_apply jointFst_jointVec jointSnd_jointVec
  jointVec_jointFst_jointSnd jointVec_zero jointVec_add jointVec_neg jointVec_sub
  jointVec_smul inner_jointVec norm_jointVec_sq coupledGSeq_apply coupledHSeq_apply
  coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ coupledNDAMu_succ
  ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ
  coupledNoiseG_apply coupledNoiseH_apply coupledNoise_apply

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "covM " μ:1024 => TauCeti.covMatrix μ
local notation:1024 "mvG " m:1024 S:1024 => ProbabilityTheory.multivariateGaussian m S

/-! ### 3. Canonical Probability Space and Adaptive Threshold Sampling (`RegIV`) -/

/-- Sample space `ℕ → ℝ × ℝ` of i.i.d. uniform `[0, 1]²` pairs driving adaptive IS and nominal
draws. -/
abbrev BoxOmega : Type := ℕ → ℝ × ℝ

/-- Uniform probability measure on `[0, 1]`. -/
noncomputable def unif01Measure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnif01 : IsProbabilityMeasure unif01Measure := ⟨by
  rw [unif01Measure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num⟩

/-- Product uniform law on `[0, 1]²` for a single coupled NDA step. -/
noncomputable def boxStepMeasure : Measure (ℝ × ℝ) := unif01Measure.prod unif01Measure

instance instIsProbabilityMeasureBoxStep : IsProbabilityMeasure boxStepMeasure := by
  unfold boxStepMeasure; infer_instance

/-- Canonical infinite-product probability measure on `BoxOmega`. -/
noncomputable def boxMeasure : Measure BoxOmega := Measure.infinitePi fun _ : ℕ ↦ boxStepMeasure

instance instIsProbabilityMeasureBox : IsProbabilityMeasure boxMeasure := by
  unfold boxMeasure; infer_instance

/-- `k`-th step uniform pair `(u_IS, u_nom)` on `BoxOmega`. -/
abbrev boxCoord (k : ℕ) (ω : BoxOmega) : ℝ × ℝ := ω k

/-- Shifted natural filtration `ℱ 0 = ⊥`, `ℱ (k + 1) = σ(ω 0, …, ω k)` on `BoxOmega`. -/
noncomputable def boxFiltration : Filtration ℕ (inferInstance : MeasurableSpace BoxOmega) where
  seq
    | 0 => ⊥
    | k + 1 => Filtration.natural boxCoord
        (fun i ↦ (measurable_pi_apply i).stronglyMeasurable) k
  mono' := by
    let F := Filtration.natural boxCoord
      (fun i ↦ (measurable_pi_apply i).stronglyMeasurable)
    intro i j hij
    cases i with
    | zero => exact bot_le
    | succ a =>
      cases j with
      | zero => omega
      | succ b => exact F.mono (Nat.le_of_succ_le_succ hij)
  le' := fun n ↦ by
    cases n with
    | zero => exact bot_le
    | succ k => exact (Filtration.natural boxCoord _).le k

private lemma boxFiltration_zero : boxFiltration 0 = ⊥ := rfl

private lemma boxFiltration_succ (k : ℕ) :
    boxFiltration (k + 1) = Filtration.natural boxCoord
      (fun i ↦ (measurable_pi_apply i).stronglyMeasurable) k := rfl

/-- Three-atom inverse-CDF threshold map on `[0, 1]`. -/
noncomputable def sample3Atom (p₁ p₂ u : ℝ) : EucV 1 :=
  if u ≤ p₁ then boxAtom1 else if u ≤ p₁ + p₂ then boxAtom2 else boxAtom3

private lemma measurable_sample3Atom_uncurry :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ sample3Atom q.1.1 q.1.2 q.2 := by
  unfold sample3Atom
  refine Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    measurable_const ?_
  exact Measurable.ite
    (measurableSet_le measurable_snd
      ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)))
    measurable_const measurable_const

private lemma measurable_sample3Atom (p₁ p₂ : ℝ) : Measurable (sample3Atom p₁ p₂) :=
  measurable_sample3Atom_uncurry.comp ((measurable_const (a := (p₁, p₂))).prodMk measurable_id)

private lemma map_unif01_sample3Atom {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp12 : p₁ + p₂ ≤ 1) :
    unif01Measure.map (sample3Atom p₁ p₂) =
      ENNReal.ofReal p₁ • Measure.dirac boxAtom1 +
        ENNReal.ofReal p₂ • Measure.dirac boxAtom2 +
        ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac boxAtom3 := by
  have hm : Measurable (sample3Atom p₁ p₂) := measurable_sample3Atom p₁ p₂
  ext S hS
  rw [Measure.map_apply hm hS, unif01Measure, Measure.restrict_apply (hm hS)]
  let J₁ : Set ℝ := Set.Icc 0 p₁
  let J₂ : Set ℝ := Set.Ioc p₁ (p₁ + p₂)
  let J₃ : Set ℝ := Set.Ioc (p₁ + p₂) 1
  have hJ_union : (J₁ ∪ J₂) ∪ J₃ = Set.Icc 0 1 := by
    dsimp only [J₁, J₂, J₃]
    rw [Set.Icc_union_Ioc_eq_Icc (by linarith) (by linarith),
      Set.Icc_union_Ioc_eq_Icc (by linarith) (by linarith)]
  have hdisj₁₂ : Disjoint (sample3Atom p₁ p₂ ⁻¹' S ∩ J₁) (sample3Atom p₁ p₂ ⁻¹' S ∩ J₂) :=
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hu₂.2.1.not_ge hu₁.2.2
  have hdisj₃ : Disjoint ((sample3Atom p₁ p₂ ⁻¹' S ∩ J₁) ∪ (sample3Atom p₁ p₂ ⁻¹' S ∩ J₂))
      (sample3Atom p₁ p₂ ⁻¹' S ∩ J₃) :=
    Set.disjoint_left.mpr fun u hu₁₂ hu₃ ↦ by
      rcases hu₁₂ with hu₁ | hu₂
      · linarith [hu₁.2.2, hu₃.2.1]
      · exact hu₃.2.1.not_ge hu₂.2.2
  have hpart : sample3Atom p₁ p₂ ⁻¹' S ∩ Set.Icc 0 1 =
      ((sample3Atom p₁ p₂ ⁻¹' S ∩ J₁) ∪ (sample3Atom p₁ p₂ ⁻¹' S ∩ J₂)) ∪
        (sample3Atom p₁ p₂ ⁻¹' S ∩ J₃) := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left, hJ_union]
  have hm₁ : MeasurableSet (sample3Atom p₁ p₂ ⁻¹' S ∩ J₁) := (hm hS).inter measurableSet_Icc
  have hm₂ : MeasurableSet (sample3Atom p₁ p₂ ⁻¹' S ∩ J₂) := (hm hS).inter measurableSet_Ioc
  have hm₃ : MeasurableSet (sample3Atom p₁ p₂ ⁻¹' S ∩ J₃) := (hm hS).inter measurableSet_Ioc
  rw [hpart, measure_union hdisj₃ hm₃, measure_union hdisj₁₂ hm₂]
  have hv₁ : volume (sample3Atom p₁ p₂ ⁻¹' S ∩ J₁) =
      (ENNReal.ofReal p₁ • Measure.dirac boxAtom1) S := by
    by_cases h1 : boxAtom1 ∈ S
    · have heq : sample3Atom p₁ p₂ ⁻¹' S ∩ J₁ = J₁ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, J₁, Set.mem_Icc,
          and_iff_right_iff_imp]
        intro hu; simp [sample3Atom, hu.2, h1]
      rw [heq]; simp [J₁, Real.volume_Icc, h1, hS]
    · have heq : sample3Atom p₁ p₂ ⁻¹' S ∩ J₁ = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, J₁, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hs _ hle; simp [sample3Atom, hle, h1] at hs
      rw [heq]; simp [h1, hS]
  have hv₂ : volume (sample3Atom p₁ p₂ ⁻¹' S ∩ J₂) =
      (ENNReal.ofReal p₂ • Measure.dirac boxAtom2) S := by
    by_cases h2 : boxAtom2 ∈ S
    · have heq : sample3Atom p₁ p₂ ⁻¹' S ∩ J₂ = J₂ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, J₂, Set.mem_Ioc,
          and_iff_right_iff_imp]
        intro hu; simp [sample3Atom, not_le.mpr hu.1, hu.2, h2]
      rw [heq]; simp [J₂, Real.volume_Ioc, h2, hS]
    · have heq : sample3Atom p₁ p₂ ⁻¹' S ∩ J₂ = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, J₂, Set.mem_Ioc,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hs hu₁ hle; simp [sample3Atom, not_le.mpr hu₁, hle, h2] at hs
      rw [heq]; simp [h2, hS]
  have hv₃ : volume (sample3Atom p₁ p₂ ⁻¹' S ∩ J₃) =
      (ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac boxAtom3) S := by
    by_cases h3 : boxAtom3 ∈ S
    · have heq : sample3Atom p₁ p₂ ⁻¹' S ∩ J₃ = J₃ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, J₃, Set.mem_Ioc,
          and_iff_right_iff_imp]
        intro hu
        simp [sample3Atom, not_le.mpr (by linarith : p₁ < u), not_le.mpr hu.1, h3]
      rw [heq]; simp [J₃, Real.volume_Ioc, sub_sub, h3, hS]
    · have heq : sample3Atom p₁ p₂ ⁻¹' S ∩ J₃ = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, J₃, Set.mem_Ioc,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hs hu₁ _
        simp [sample3Atom, not_le.mpr (by linarith : p₁ < u), not_le.mpr hu₁, h3] at hs
      rw [heq]; simp [h3, hS]
  simp only [add_apply, hv₁, hv₂, hv₃]

private noncomputable def p₁Tilt (μ : EucV 1) : ℝ :=
  (1 / 3 : ℝ) * Real.exp (-μ 0) / mgfScalar (μ 0)

private noncomputable def p₂Tilt (μ : EucV 1) : ℝ :=
  (1 / 2 : ℝ) / mgfScalar (μ 0)

private lemma pTilt_bounds (μ : EucV 1) :
    0 ≤ p₁Tilt μ ∧ 0 ≤ p₂Tilt μ ∧ p₁Tilt μ + p₂Tilt μ ≤ 1 ∧
      1 - p₁Tilt μ - p₂Tilt μ = (1 / 6 : ℝ) * Real.exp (2 * μ 0) / mgfScalar (μ 0) := by
  have hpos := mgfScalar_pos (μ 0)
  have hsum : p₁Tilt μ + p₂Tilt μ + (1 / 6 : ℝ) * Real.exp (2 * μ 0) / mgfScalar (μ 0) = 1 := by
    dsimp only [p₁Tilt, p₂Tilt]
    rw [mgfScalar_apply]
    field_simp [hpos.ne']
  have h3_nn : 0 ≤ (1 / 6 : ℝ) * Real.exp (2 * μ 0) / mgfScalar (μ 0) := by positivity
  exact ⟨by unfold p₁Tilt; positivity, by unfold p₂Tilt; positivity, by linarith, by linarith⟩

private lemma map_boxStep_eq_prod_tilt (μ : EucV 1) :
    boxStepMeasure.map
        (Prod.map (sample3Atom (p₁Tilt μ) (p₂Tilt μ)) (sample3Atom (1 / 3) (1 / 2))) =
      (expTiltMeasure tiltedBoxNomMeasure μ).prod tiltedBoxNomMeasure := by
  obtain ⟨hp1, hp2, hp12, hp3⟩ := pTilt_bounds μ
  have hm1 : Measurable (sample3Atom (p₁Tilt μ) (p₂Tilt μ)) :=
    measurable_sample3Atom (p₁Tilt μ) (p₂Tilt μ)
  have hm2 : Measurable (sample3Atom (1 / 3) (1 / 2)) :=
    measurable_sample3Atom (1 / 3) (1 / 2)
  rw [boxStepMeasure, ← Measure.map_prod_map _ _ hm1 hm2,
    map_unif01_sample3Atom hp1 hp2 hp12,
    map_unif01_sample3Atom (by norm_num) (by norm_num) (by norm_num)]
  have hnom : ENNReal.ofReal (1 - 1 / 3 - 1 / 2) = ENNReal.ofReal (1 / 6) := by norm_num
  rw [hnom, ← tiltedBoxNomMeasure_def]
  congr 1
  ext S hS
  rw [expTiltMeasure_apply_eq, tilted_apply, integral_exp_tiltedBoxNomMeasure μ,
    tiltedBoxNomMeasure_def, Measure.restrict_add, Measure.restrict_add,
    lintegral_add_measure, lintegral_add_measure]
  have hdir (a : EucV 1) (w : ℝ) (hw : 0 ≤ w) :
      ∫⁻ x in S, ENNReal.ofReal (Real.exp ⟪μ, x⟫ / mgfScalar (μ 0))
        ∂(ENNReal.ofReal w • Measure.dirac a) =
      (ENNReal.ofReal (w * Real.exp ⟪μ, a⟫ / mgfScalar (μ 0)) • Measure.dirac a) S := by
    classical
    have hfm : Measurable fun x : EucV 1 ↦ ENNReal.ofReal (Real.exp ⟪μ, x⟫ / mgfScalar (μ 0)) :=
      by fun_prop
    rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_dirac' hfm hS]
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte, smul_apply, Measure.dirac_apply' _ hS,
        Set.indicator_of_mem ha, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_mul hw, mul_div_assoc]
    · simp [ha, hS]
  rw [hdir boxAtom1 (1 / 3) (by norm_num), hdir boxAtom2 (1 / 2) (by norm_num),
    hdir boxAtom3 (1 / 6) (by norm_num)]
  have hc1 : 1 / 3 * Real.exp ⟪μ, boxAtom1⟫ / mgfScalar (μ 0) = p₁Tilt μ := by
    simp [p₁Tilt, PiLp.inner_apply, boxAtom1_apply]
  have hc2 : 1 / 2 * Real.exp ⟪μ, boxAtom2⟫ / mgfScalar (μ 0) = p₂Tilt μ := by
    simp [p₂Tilt, PiLp.inner_apply, boxAtom2_apply]
  have hc3 : 1 / 6 * Real.exp ⟪μ, boxAtom3⟫ / mgfScalar (μ 0) = 1 - p₁Tilt μ - p₂Tilt μ := by
    rw [hp3]; congr 2; simp [PiLp.inner_apply, boxAtom3_apply, mul_comm]
  simp only [add_apply, hc1, hc2, hc3]

/-- Coupled closed-loop state recursion driven by `BoxOmega`. -/
private noncomputable def boxCoupledRec (α_seq : ℕ → ℝ) (θ₀ : EucV 2) (μ₀ : EucV 1) :
    ℕ → BoxOmega → EucV 2 × EucV 1 × EucV 2 × EucV 1
  | 0, _ => (θ₀, μ₀, 0, 0)
  | n + 1, ω =>
    let st := boxCoupledRec α_seq θ₀ μ₀ n ω
    let x_is := sample3Atom (p₁Tilt st.2.1) (p₂Tilt st.2.1) (ω n).1
    let x_nm := sample3Atom (1 / 3) (1 / 2) (ω n).2
    let Sθ := st.2.2.1 + α_seq n •
      paramISStochGrad tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) st.2.1 st.1 x_is
    let Sμ := st.2.2.2 + α_seq n •
      isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) st.1 st.2.1 x_nm
    (ndaStep (polyhedron tiltedBoxA tiltedBoxB) θ₀ Sθ,
      ndaStep (polyhedron tiltedBoxC tiltedBoxD) μ₀ Sμ, Sθ, Sμ)

/-- Adaptive importance-sampled draw `X_IS k ω` on `BoxOmega`. -/
noncomputable def boxXIS (α_seq : ℕ → ℝ) (θ₀ : EucV 2) (μ₀ : EucV 1) (k : ℕ) (ω : BoxOmega) :
    EucV 1 :=
  let μk := (boxCoupledRec α_seq θ₀ μ₀ k ω).2.1
  sample3Atom (p₁Tilt μk) (p₂Tilt μk) (ω k).1

/-- Independent nominal draw `X_nom k ω` on `BoxOmega`. -/
noncomputable def boxXNom (k : ℕ) (ω : BoxOmega) : EucV 1 :=
  sample3Atom (1 / 3) (1 / 2) (ω k).2

private lemma coupledNDA_eq_boxCoupledRec (α_seq : ℕ → ℝ) (θ₀ : EucV 2) (μ₀ : EucV 1)
    (n : ℕ) (ω : BoxOmega) :
    coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω =
      (boxCoupledRec α_seq θ₀ μ₀ n ω).1 ∧
    coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω =
      (boxCoupledRec α_seq θ₀ μ₀ n ω).2.1 ∧
    (∑ k ∈ Finset.range n, α_seq k •
      coupledGSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω) =
      (boxCoupledRec α_seq θ₀ μ₀ n ω).2.2.1 ∧
    (∑ k ∈ Finset.range n, α_seq k •
      coupledHSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω) =
      (boxCoupledRec α_seq θ₀ μ₀ n ω).2.2.2 := by
  induction n with
  | zero => simp [boxCoupledRec]
  | succ m ih =>
    have hsum1 : (∑ k ∈ Finset.range (m + 1), α_seq k •
        coupledGSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω) =
        (boxCoupledRec α_seq θ₀ μ₀ (m + 1) ω).2.2.1 := by
      rw [Finset.sum_range_succ, ih.2.2.1, coupledGSeq_apply, ih.1, ih.2.1]; rfl
    have hsum2 : (∑ k ∈ Finset.range (m + 1), α_seq k •
        coupledHSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω) =
        (boxCoupledRec α_seq θ₀ μ₀ (m + 1) ω).2.2.2 := by
      rw [Finset.sum_range_succ, ih.2.2.2, coupledHSeq_apply, ih.1, ih.2.1]; rfl
    exact ⟨by rw [coupledNDATheta_succ, hsum1]; rfl,
      by rw [coupledNDAMu_succ, hsum2]; rfl, hsum1, hsum2⟩

private lemma measurable_tiltedBoxStochGrad_and_ratio :
    Measurable (Function.uncurry tiltedBoxStochGrad) ∧
      Measurable (Function.uncurry (expTiltRatio tiltedBoxNomMeasure)) := by
  refine ⟨?_, ?_⟩
  · have heq : Function.uncurry tiltedBoxStochGrad = fun p : EucV 2 × EucV 1 ↦
        toLp 2 ![p.1 0 - 2 + p.2 0, ((1 + p.2 0) * (2 - p.2 0)) * p.1 1 + p.2 0] :=
      funext fun p ↦ tiltedBoxStochGrad_apply p.1 p.2
    rw [heq]; fun_prop
  · have heq : Function.uncurry (expTiltRatio tiltedBoxNomMeasure) = fun p : EucV 1 × EucV 1 ↦
        mgfScalar (p.2 0) * Real.exp (-p.2 0 * p.1 0) :=
      funext fun p ↦ expTiltRatio_tiltedBox_eq p.1 p.2
    rw [heq]; simp_rw [mgfScalar_apply]; fun_prop

private lemma isAdaptiveISSampling_box (α_seq : ℕ → ℝ) (θ₀ : EucV 2) (μ₀ : EucV 1) :
    IsAdaptiveISSampling boxFiltration boxMeasure tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure)
      (coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀)
      (boxXIS α_seq θ₀ μ₀) boxXNom := by
  let μ_seq := coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀
  have hcoord_sm (k : ℕ) : StronglyMeasurable[boxFiltration (k + 1)] (boxCoord k) := by
    rw [boxFiltration_succ]
    exact ((Measurable.of_comap_le le_rfl).mono
      (le_iSup₂ (f := fun i (_ : i ≤ k) ↦ MeasurableSpace.comap (boxCoord i) inferInstance)
        k le_rfl) le_rfl).stronglyMeasurable
  have hX_nom_sm (k : ℕ) : StronglyMeasurable[boxFiltration (k + 1)] (boxXNom k) :=
    ((measurable_sample3Atom (1 / 3) (1 / 2)).comp
      (measurable_snd.comp (hcoord_sm k).measurable)).stronglyMeasurable
  have hp_meas : Measurable fun μ : EucV 1 ↦ (p₁Tilt μ, p₂Tilt μ) := by
    unfold p₁Tilt p₂Tilt; simp_rw [mgfScalar_apply]; fun_prop
  -- Simultaneous strong measurability of `μ_seq k` (`ℱ k`) and `boxXIS k` (`ℱ (k + 1)`)
  have hμ_X_sm : ∀ k : ℕ, StronglyMeasurable[boxFiltration k] (μ_seq k) ∧
      StronglyMeasurable[boxFiltration (k + 1)] (boxXIS α_seq θ₀ μ₀ k) := by
    have hIS_cls : AssumptionISClass Set.univ (expTiltRatio tiltedBoxNomMeasure) :=
      expTilt_assumptionISClass fun _ ↦ (tiltedBoxNom_integrable_and_integral _).1
    obtain ⟨hG_m, hℓ_m⟩ := measurable_tiltedBoxStochGrad_and_ratio
    have hX_of_μ {j : ℕ} (hμj : StronglyMeasurable[boxFiltration j] (μ_seq j)) :
        StronglyMeasurable[boxFiltration (j + 1)] (boxXIS α_seq θ₀ μ₀ j) := by
      have hμ_eq : (fun ω ↦ (boxCoupledRec α_seq θ₀ μ₀ j ω).2.1) = μ_seq j :=
        funext fun ω ↦ (coupledNDA_eq_boxCoupledRec α_seq θ₀ μ₀ j ω).2.1.symm
      have hμj' := hμj.mono (boxFiltration.mono j.le_succ)
      have harg : @Measurable BoxOmega ((ℝ × ℝ) × ℝ) (boxFiltration (j + 1)) _
          (fun ω ↦ ((p₁Tilt (μ_seq j ω), p₂Tilt (μ_seq j ω)), (boxCoord j ω).1)) :=
        (hp_meas.comp hμj'.measurable).prodMk (measurable_fst.comp (hcoord_sm j).measurable)
      have hfun : boxXIS α_seq θ₀ μ₀ j =
          fun ω ↦ sample3Atom (p₁Tilt (μ_seq j ω)) (p₂Tilt (μ_seq j ω)) (boxCoord j ω).1 := by
        ext ω i; simp only [boxXIS, boxCoord]; rw [congr_fun hμ_eq ω]
      rw [hfun]; exact (measurable_sample3Atom_uncurry.comp harg).stronglyMeasurable
    -- Prove by strong induction on `k` that `θ_seq k` and `μ_seq k` are `ℱ k`-strongly measurable
    have hθμ_sm : ∀ k : ℕ,
        StronglyMeasurable[boxFiltration k]
          (coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
            (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k) ∧
        StronglyMeasurable[boxFiltration k] (μ_seq k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero =>
          refine ⟨?_, ?_⟩
          · rw [show coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
                tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
                (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ 0 = fun _ ↦ θ₀ from
              funext fun _ ↦ coupledNDATheta_zero ..]
            exact stronglyMeasurable_const
          · rw [show μ_seq 0 = fun _ ↦ μ₀ from funext fun _ ↦ coupledNDAMu_zero ..]
            exact stronglyMeasurable_const
        | succ m =>
          have hstepG (j : ℕ) (hj : j < m + 1) :
              StronglyMeasurable[boxFiltration (m + 1)]
                (coupledGSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
                  (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j) :=
            by
              have hθj := (ih j hj).1.mono (boxFiltration.mono hj.le)
              have hμj := (ih j hj).2.mono (boxFiltration.mono hj.le)
              have hXj := (hX_of_μ (ih j hj).2).mono (boxFiltration.mono (Nat.succ_le_of_lt hj))
              have hΦ : Measurable fun z : (EucV 2 × EucV 1) × EucV 1 ↦
                  expTiltRatio tiltedBoxNomMeasure z.2 z.1.2 • tiltedBoxStochGrad z.1.1 z.2 :=
                (hℓ_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).smul
                  (hG_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
              have heqG : coupledGSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
                  tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
                  (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j =
                  fun ω ↦ expTiltRatio tiltedBoxNomMeasure (boxXIS α_seq θ₀ μ₀ j ω) (μ_seq j ω) •
                    tiltedBoxStochGrad
                      (coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
                        tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
                        (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j ω)
                      (boxXIS α_seq θ₀ μ₀ j ω) :=
                funext fun ω ↦ by rw [coupledGSeq_apply, paramISStochGrad_apply]
              rw [heqG]
              exact (hΦ.comp ((hθj.measurable.prodMk hμj.measurable).prodMk
                hXj.measurable)).stronglyMeasurable
          have hstepH (j : ℕ) (hj : j < m + 1) :
              StronglyMeasurable[boxFiltration (m + 1)]
                (coupledHSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
                  (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j) :=
            by
              have hθj := (ih j hj).1.mono (boxFiltration.mono hj.le)
              have hμj := (ih j hj).2.mono (boxFiltration.mono hj.le)
              have hYj := (hX_nom_sm j).mono (boxFiltration.mono (Nat.succ_le_of_lt hj))
              have hΦH := measurable_domISVarStochGrad tiltedBoxA tiltedBoxB isOpen_univ hG_m hℓ_m
                hIS_cls.differentiableAt
              have heq : coupledHSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
                  tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
                  (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j =
                  fun ω ↦ domISVarStochGrad tiltedBoxA tiltedBoxB Set.univ tiltedBoxStochGrad
                    (expTiltRatio tiltedBoxNomMeasure)
                    ((coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
                        tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
                        (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j ω,
                      μ_seq j ω), boxXNom j ω) :=
                funext fun ω ↦ (coupledHSeq_apply ..).trans
                  (domISVarStochGrad_eq_of_mem (mem_univ _) _).symm
              rw [heq]
              exact (hΦH.comp ((hθj.measurable.prodMk hμj.measurable).prodMk
                hYj.measurable)).stronglyMeasurable
          have hsumG : StronglyMeasurable[boxFiltration (m + 1)] (fun ω ↦
              ∑ j ∈ Finset.range (m + 1), α_seq j •
                coupledGSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
                  (expTiltRatio tiltedBoxNomMeasure) α_seq
                  (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j ω) :=
            Finset.stronglyMeasurable_fun_sum (Finset.range (m + 1)) fun j hj ↦
              (hstepG j (Finset.mem_range.mp hj)).const_smul (α_seq j)
          have hsumH : StronglyMeasurable[boxFiltration (m + 1)] (fun ω ↦
              ∑ j ∈ Finset.range (m + 1), α_seq j •
                coupledHSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
                  (expTiltRatio tiltedBoxNomMeasure) α_seq
                  (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j ω) :=
            Finset.stronglyMeasurable_fun_sum (Finset.range (m + 1)) fun j hj ↦
              (hstepH j (Finset.mem_range.mp hj)).const_smul (α_seq j)
          refine ⟨?_, ?_⟩
          · rw [show coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
                tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
                (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ (m + 1) =
              fun ω ↦ ndaStep (polyhedron tiltedBoxA tiltedBoxB) θ₀
                (∑ j ∈ Finset.range (m + 1), α_seq j •
                  coupledGSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
                    (expTiltRatio tiltedBoxNomMeasure) α_seq
                    (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j ω) from
              funext fun ω ↦ coupledNDATheta_succ ..]
            exact (continuous_ndaStep _ _).comp_stronglyMeasurable hsumG
          · rw [show μ_seq (m + 1) =
              fun ω ↦ ndaStep (polyhedron tiltedBoxC tiltedBoxD) μ₀
                (∑ j ∈ Finset.range (m + 1), α_seq j •
                  coupledHSeq tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
                    (expTiltRatio tiltedBoxNomMeasure) α_seq
                    (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ j ω) from
              funext fun ω ↦ coupledNDAMu_succ ..]
            exact (continuous_ndaStep _ _).comp_stronglyMeasurable hsumH
    exact fun k ↦ ⟨(hθμ_sm k).2, hX_of_μ (hθμ_sm k).2⟩
  refine ⟨fun s hs ↦ measurable_expTiltMeasure tiltedBoxNomMeasure hs,
    fun k ↦ (hμ_X_sm k).1, fun k ↦ (hμ_X_sm k).2, hX_nom_sm, fun k E hE ↦ ?_⟩
  -- Prove `condExp_joint_indicator` via `ae_eq_condExp_of_forall_setIntegral_eq` + independence
  have hind_all : ProbabilityTheory.iIndepFun boxCoord boxMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ boxStepMeasure) (X := fun _ (x : ℝ × ℝ) ↦ x) fun _ ↦ measurable_id
  have hind_k : ProbabilityTheory.Indep
      (MeasurableSpace.comap (boxCoord k) inferInstance) (boxFiltration k) boxMeasure := by
    cases k with
    | zero => rw [boxFiltration_zero]; exact ProbabilityTheory.indep_bot_right _ (μ := boxMeasure)
    | succ r =>
      rw [boxFiltration_succ]
      exact ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt
        (fun i ↦ (measurable_pi_apply i).stronglyMeasurable) hind_all (Nat.lt_succ_self r)
  have hmarg_k : boxMeasure.map (boxCoord k) = boxStepMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ boxStepMeasure) k
  let lhs_fn : BoxOmega → ℝ :=
    E.indicator (fun _ ↦ (1 : ℝ)) ∘ fun ω ↦ (boxXIS α_seq θ₀ μ₀ k ω, boxXNom k ω)
  let rhs_fn : BoxOmega → ℝ :=
    fun ω ↦ ((expTiltMeasure tiltedBoxNomMeasure (μ_seq k ω)).prod tiltedBoxNomMeasure).real E
  have hlhs_m : Measurable lhs_fn :=
    (measurable_const.indicator hE).comp
      ((((hμ_X_sm k).2.mono (boxFiltration.le (k + 1))).measurable).prodMk
        (((hX_nom_sm k).mono (boxFiltration.le (k + 1))).measurable))
  have hlhs_int : Integrable lhs_fn boxMeasure :=
    (integrable_const (1 : ℝ)).mono' hlhs_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [lhs_fn, Function.comp_apply]
        by_cases h : (boxXIS α_seq θ₀ μ₀ k ω, boxXNom k ω) ∈ E <;> simp [h])
  have hrhs_sm : StronglyMeasurable[boxFiltration k] rhs_fn := by
    have hκ_m : Measurable fun μ : EucV 1 ↦
        ((expTiltMeasure tiltedBoxNomMeasure μ).prod tiltedBoxNomMeasure).real E := by
      let κ₁ : Kernel (EucV 1) (EucV 1) := Kernel.mk (expTiltMeasure tiltedBoxNomMeasure)
        (Measure.measurable_of_measurable_coe _ fun t ht ↦
          measurable_expTiltMeasure tiltedBoxNomMeasure ht)
      have hprob_t (μ : EucV 1) : IsProbabilityMeasure (expTiltMeasure tiltedBoxNomMeasure μ) :=
        (isParametricISFamily_expTilt Set.univ
          (fun _ ↦ (tiltedBoxNom_integrable_and_integral _).1)).isProb μ (mem_univ μ)
      have : IsMarkovKernel κ₁ := ⟨hprob_t⟩
      let κp : Kernel (EucV 1) (EucV 1 × EucV 1) := κ₁ ×ₖ Kernel.const (EucV 1) tiltedBoxNomMeasure
      have heq : (fun μ : EucV 1 ↦
          ((expTiltMeasure tiltedBoxNomMeasure μ).prod tiltedBoxNomMeasure).real E) =
          fun μ ↦ (κp μ).real E := by
        ext μ; rw [Kernel.prod_apply, Kernel.const_apply]; rfl
      rw [heq]; exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe κp hE)
    exact (hκ_m.comp (hμ_X_sm k).1.measurable).stronglyMeasurable
  have hrhs_int : Integrable rhs_fn boxMeasure := by
    have hprob_t (μ : EucV 1) : IsProbabilityMeasure (expTiltMeasure tiltedBoxNomMeasure μ) :=
      (isParametricISFamily_expTilt Set.univ
        (fun _ ↦ (tiltedBoxNom_integrable_and_integral _).1)).isProb μ (mem_univ μ)
    refine (integrable_const (1 : ℝ)).mono'
      (hrhs_sm.mono (boxFiltration.le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have := hprob_t (μ_seq k ω)
    dsimp only [rhs_fn]
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq (boxFiltration.le k) hlhs_int
    (fun s _ _ ↦ hrhs_int.integrableOn) (fun s hs _ ↦ ?_)
    hrhs_sm.aestronglyMeasurable).symm
  -- Evaluate `∫ ω in s, rhs_fn ω = ∫ ω in s, lhs_fn ω` via `IndepFun.map_prod_eq_prod_map_map`
  let Z (ω : BoxOmega) : ℝ × EucV 1 := (s.indicator (fun _ ↦ (1 : ℝ)) ω, μ_seq k ω)
  have hZ_k : @Measurable BoxOmega (ℝ × EucV 1) (boxFiltration k) _ Z :=
    (measurable_const.indicator hs).prodMk (hμ_X_sm k).1.measurable
  have hZ_m : Measurable Z := hZ_k.mono (boxFiltration.le k) le_rfl
  have hind_ZU : ProbabilityTheory.IndepFun Z (boxCoord k) boxMeasure :=
    (ProbabilityTheory.IndepFun_iff_Indep Z (boxCoord k) boxMeasure).mpr
      (ProbabilityTheory.indep_of_indep_of_le_left hind_k.symm hZ_k.comap_le)
  have hmap_prod : boxMeasure.map (fun ω ↦ (Z ω, boxCoord k ω)) =
      (boxMeasure.map Z).prod boxStepMeasure := by
    rw [hind_ZU.map_prod_eq_prod_map_map hZ_m.aemeasurable
      (measurable_pi_apply k).aemeasurable, hmarg_k]
  let Ψ (z : ℝ × EucV 1) (u : ℝ × ℝ) : ℝ :=
    min (max z.1 0) 1 * E.indicator (fun _ ↦ (1 : ℝ))
      (sample3Atom (p₁Tilt z.2) (p₂Tilt z.2) u.1, sample3Atom (1 / 3) (1 / 2) u.2)
  have hΨ_m : Measurable (Function.uncurry Ψ) := by
    have hm_pair : Measurable fun p : (ℝ × EucV 1) × (ℝ × ℝ) ↦
        (sample3Atom (p₁Tilt p.1.2) (p₂Tilt p.1.2) p.2.1, sample3Atom (1 / 3) (1 / 2) p.2.2) :=
      (measurable_sample3Atom_uncurry.comp
        ((hp_meas.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_sample3Atom (1 / 3) (1 / 2)).comp (measurable_snd.comp measurable_snd))
    have hm_cl : Measurable fun p : (ℝ × EucV 1) × (ℝ × ℝ) ↦ min (max p.1.1 0) 1 := by fun_prop
    exact hm_cl.mul ((measurable_const.indicator hE).comp hm_pair)
  have hΨ_int : Integrable (Function.uncurry Ψ) ((boxMeasure.map Z).prod boxStepMeasure) := by
    have : IsProbabilityMeasure (boxMeasure.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_m.aemeasurable).mpr inferInstance
    refine (integrable_const (1 : ℝ)).mono' hΨ_m.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, Ψ]
    have hcl_nn : 0 ≤ min (max p.1.1 0) 1 := le_min (le_max_right _ _) zero_le_one
    have hcl_le : min (max p.1.1 0) 1 ≤ 1 := min_le_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcl_nn]
    set q_pt := (sample3Atom (p₁Tilt p.1.2) (p₂Tilt p.1.2) p.2.1,
      sample3Atom (1 / 3) (1 / 2) p.2.2)
    by_cases hp : q_pt ∈ E
    · rw [Set.indicator_of_mem hp, abs_one, mul_one]; exact hcl_le
    · rw [Set.indicator_of_notMem hp, abs_zero, mul_zero]; exact zero_le_one
  have hfib (z : ℝ × EucV 1) :
      ∫ u, Ψ z u ∂boxStepMeasure =
        min (max z.1 0) 1 *
          ((expTiltMeasure tiltedBoxNomMeasure z.2).prod tiltedBoxNomMeasure).real E := by
    dsimp only [Ψ]
    rw [integral_const_mul]
    congr 1
    have hm1 : Measurable (sample3Atom (p₁Tilt z.2) (p₂Tilt z.2)) :=
      measurable_sample3Atom (p₁Tilt z.2) (p₂Tilt z.2)
    have hm2 : Measurable (sample3Atom (1 / 3) (1 / 2)) :=
      measurable_sample3Atom (1 / 3) (1 / 2)
    have hmp := integral_map (μ := boxStepMeasure) (hm1.prodMap hm2).aemeasurable
      (f := E.indicator fun _ ↦ (1 : ℝ))
      (measurable_const.indicator hE).aestronglyMeasurable
    rw [map_boxStep_eq_prod_tilt z.2, integral_indicator hE, setIntegral_const, smul_eq_mul,
      mul_one] at hmp
    exact hmp.symm
  have hμ_rec (ω : BoxOmega) : (boxCoupledRec α_seq θ₀ μ₀ k ω).2.1 = μ_seq k ω :=
    (coupledNDA_eq_boxCoupledRec α_seq θ₀ μ₀ k ω).2.1.symm
  have hlhs_eq : ∫ ω in s, lhs_fn ω ∂boxMeasure =
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * lhs_fn ω ∂boxMeasure := by
    rw [← integral_indicator (boxFiltration.le k _ hs)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  have hrhs_eq : ∫ ω in s, rhs_fn ω ∂boxMeasure =
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * rhs_fn ω ∂boxMeasure := by
    rw [← integral_indicator (boxFiltration.le k _ hs)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  have hcl_ind (ω : BoxOmega) : min (max (Z ω).1 0) 1 = s.indicator (fun _ ↦ (1 : ℝ)) ω := by
    dsimp only [Z]; by_cases hω : ω ∈ s <;> simp [hω]
  rw [hlhs_eq, hrhs_eq]
  symm
  have hcomp_eq : (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * lhs_fn ω) =
      fun ω ↦ Function.uncurry Ψ (Z ω, boxCoord k ω) := by
    ext ω; dsimp only [Function.uncurry, Ψ, lhs_fn, Function.comp_apply, boxXIS, boxXNom]
    rw [hcl_ind ω, hμ_rec ω]
  rw [hcomp_eq,
    ← integral_map (hZ_m.prodMk (measurable_pi_apply k)).aemeasurable
      (hmap_prod ▸ hΨ_int.aestronglyMeasurable),
    hmap_prod, integral_prod _ hΨ_int]
  dsimp only [Function.uncurry]
  simp_rw [hfib]
  have hback := integral_map (μ := boxMeasure) hZ_m.aemeasurable
    (f := fun z : ℝ × EucV 1 ↦
      min (max z.1 0) 1 *
        ((expTiltMeasure tiltedBoxNomMeasure z.2).prod tiltedBoxNomMeasure).real E)
    (by
      let κ₁ : Kernel (EucV 1) (EucV 1) := Kernel.mk (expTiltMeasure tiltedBoxNomMeasure)
        (Measure.measurable_of_measurable_coe _ fun t ht ↦
          measurable_expTiltMeasure tiltedBoxNomMeasure ht)
      have hprob_t (μ : EucV 1) : IsProbabilityMeasure (expTiltMeasure tiltedBoxNomMeasure μ) :=
        (isParametricISFamily_expTilt Set.univ
          (fun _ ↦ (tiltedBoxNom_integrable_and_integral _).1)).isProb μ (mem_univ μ)
      have : IsMarkovKernel κ₁ := ⟨hprob_t⟩
      let κp : Kernel (EucV 1) (EucV 1 × EucV 1) := κ₁ ×ₖ Kernel.const (EucV 1) tiltedBoxNomMeasure
      have heq : (fun z : ℝ × EucV 1 ↦
          min (max z.1 0) 1 *
            ((expTiltMeasure tiltedBoxNomMeasure z.2).prod tiltedBoxNomMeasure).real E) =
          fun z ↦ min (max z.1 0) 1 * (κp z.2).real E := by
        ext z; rw [Kernel.prod_apply, Kernel.const_apply]; rfl
      rw [heq]
      have hm_cl : Measurable fun z : ℝ × EucV 1 ↦ min (max z.1 0) 1 := by fun_prop
      exact (hm_cl.mul
        ((ENNReal.measurable_toReal.comp (Kernel.measurable_coe κp hE)).comp
          measurable_snd)).aestronglyMeasurable)
  rw [hback]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ s <;> simp [Z, rhs_fn, hω]

/-! ### 4. Verification of `AssumptionRegIV` and Joint Non-Vacuity Master Theorem -/

private lemma quadratic_form_covMatrix_eq {r d : ℕ} {ν : Measure (EucV r)} [IsProbabilityMeasure ν]
    {X : EucV r → EucV d} (hX : MemLp X 2 ν) (u : EucV d) :
    u.ofLp ⬝ᵥ (covM (ν.map X)).mulVec u.ofLp =
      ∫ x, ⟪u, X x - ∫ y, X y ∂ν⟫ ^ 2 ∂ν := by
  have hXm : AEMeasurable X ν := hX.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (ν.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hbil : u.ofLp ⬝ᵥ (covM (ν.map X)).mulVec u.ofLp =
      ProbabilityTheory.covarianceBilin (ν.map X) u u := by
    rw [TauCeti.covarianceBilin_eq_covMatrix (ν.map X) hmap u u]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  rw [hbil, covarianceBilin_apply_eq_cov hmap, covariance_self (by fun_prop),
    variance_map (by fun_prop) hXm]
  have hY : MemLp (fun x ↦ ⟪u, X x⟫) 2 ν := (innerSL ℝ u).comp_memLp' hX
  change ProbabilityTheory.variance (fun x ↦ ⟪u, X x⟫) ν = _
  rw [variance_eq_integral hY.aemeasurable]
  have hcomm := (innerSL ℝ u).integral_comp_comm (hX.integrable one_le_two)
  change ∫ x, ⟪u, X x⟫ ∂ν = ⟪u, ∫ y, X y ∂ν⟫ at hcomm
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hcomm, ← inner_sub_right]

private lemma tiltedBox_atom_and_grad_bounds {θ : EucV 2}
    (hθ : θ ∈ polyhedron tiltedBoxA tiltedBoxB) {μ : EucV 1}
    (hμ : μ ∈ polyhedron tiltedBoxC tiltedBoxD) {x : EucV 1}
    (hx : x = boxAtom1 ∨ x = boxAtom2 ∨ x = boxAtom3) :
    |x 0| ≤ 2 ∧ |(1 + x 0) * (2 - x 0)| ≤ 2 ∧
      ‖tiltedBoxStochGrad θ x‖ ≤ 8 ∧
      mgfScalar (μ 0) ≤ 2 ∧ |mgfDeriv (μ 0)| ≤ 2 ∧ Real.exp (-μ 0 * x 0) ≤ 2 ∧
      ‖gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') μ‖ ≤ 12 := by
  obtain ⟨hθ0, hθ1⟩ := mem_tiltedBoxTheta_iff.mp hθ
  have hμ0 := mem_tiltedBoxMu_iff.mp hμ
  have hx_bd : |x 0| ≤ 2 ∧ |(1 + x 0) * (2 - x 0)| ≤ 2 := by
    rcases hx with rfl | rfl | rfl
    · rw [boxAtom1_apply]; norm_num
    · rw [boxAtom2_apply]; norm_num
    · rw [boxAtom3_apply]; norm_num
  have hG_norm : ‖tiltedBoxStochGrad θ x‖ ≤ 8 := by
    have hsq : ‖tiltedBoxStochGrad θ x‖ ^ 2 ≤ 8 ^ 2 := by
      rw [tiltedBoxStochGrad_apply, euc2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha : |θ 0 - 2 + x 0| ≤ 5 := abs_le.mpr
        ⟨by linarith [(abs_le.mp hθ0).1, (abs_le.mp hx_bd.1).1],
         by linarith [(abs_le.mp hθ0).2, (abs_le.mp hx_bd.1).2]⟩
      have hb : |((1 + x 0) * (2 - x 0)) * θ 1 + x 0| ≤ 4 := by
        have hmul : |((1 + x 0) * (2 - x 0)) * θ 1| ≤ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (θ 1), abs_nonneg ((1 + x 0) * (2 - x 0))]
        exact (abs_add_le _ _).trans (by linarith [hx_bd.1])
      rw [← sq_abs (θ 0 - 2 + x 0), ← sq_abs (((1 + x 0) * (2 - x 0)) * θ 1 + x 0)]
      nlinarith [abs_nonneg (θ 0 - 2 + x 0), abs_nonneg (((1 + x 0) * (2 - x 0)) * θ 1 + x 0)]
    exact le_of_sq_le_sq hsq (by norm_num)
  have he1 := exp_le_two_of_le_three_tenths (by linarith [(abs_le.mp hμ0).1] : -μ 0 ≤ 3 / 10)
  have he2 := exp_le_two_of_le_three_tenths (by linarith [(abs_le.mp hμ0).2] : 2 * μ 0 ≤ 3 / 10)
  have hmgf_le : mgfScalar (μ 0) ≤ 2 := by rw [mgfScalar_apply]; linarith
  have hmgfd_le : |mgfDeriv (μ 0)| ≤ 2 := by
    rw [abs_le, mgfDeriv_apply]
    constructor <;> linarith [Real.exp_pos (-μ 0), Real.exp_pos (2 * μ 0)]
  have hexp_le : Real.exp (-μ 0 * x 0) ≤ 2 :=
    exp_le_two_of_le_three_tenths (by
      have hm : |-μ 0 * x 0| ≤ (1 / 10) * 2 := by
        rw [abs_mul, abs_neg]; exact mul_le_mul hμ0 hx_bd.1 (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp hm).2])
  have hgl_le : ‖gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') μ‖ ≤ 12 := by
    rw [gradient_expTiltRatio_tiltedBox, norm_smul, norm_tiltedBoxE0, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hd_le : |mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)| ≤ 6 := by
      rw [abs_le]; constructor <;>
        nlinarith [(abs_le.mp hmgfd_le).1, (abs_le.mp hmgfd_le).2,
          (abs_le.mp hx_bd.1).1, (abs_le.mp hx_bd.1).2, mgfScalar_pos (μ 0)]
    nlinarith [abs_nonneg (mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)), Real.exp_pos (-μ 0 * x 0)]
  exact ⟨hx_bd.1, hx_bd.2, hG_norm, hmgf_le, hmgfd_le, hexp_le, hgl_le⟩

private lemma coupledNDA_tiltedBox_mem (α_seq : ℕ → ℝ) {θ₀ : EucV 2}
    (hθ₀ : θ₀ ∈ polyhedron tiltedBoxA tiltedBoxB) {μ₀ : EucV 1}
    (hμ₀ : μ₀ ∈ polyhedron tiltedBoxC tiltedBoxD) :
    (∀ k ω, coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω ∈
      polyhedron tiltedBoxA tiltedBoxB) ∧
    (∀ k ω, coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω ∈
      polyhedron tiltedBoxC tiltedBoxD) :=
  ⟨coupledNDATheta_mem _ _ _ _ _ _ _ _ _ _ _ hθ₀,
   coupledNDAMu_mem _ _ _ _ _ _ _ _ _ _ _ hμ₀⟩

private lemma tiltedBox_condLindeberg
    (hF : IsParametricISFamily (polyhedron tiltedBoxC tiltedBoxD) tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure) (expTiltRatio tiltedBoxNomMeasure))
    (hIS : AssumptionIS tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD Set.univ tiltedBoxNomMeasure
      tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar
      15 600)
    (α_seq : ℕ → ℝ) {θ₀ : EucV 2} (hθ₀ : θ₀ ∈ polyhedron tiltedBoxA tiltedBoxB)
    {μ₀ : EucV 1} (hμ₀ : μ₀ ∈ polyhedron tiltedBoxC tiltedBoxD)
    (t : EucV (2 + 1)) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ boxMeasure.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (boxMeasure[fun ω' ↦
        ⟪t, coupledNoise tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
          tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
          (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω'⟫ ^ 2 *
          Set.indicator {ω'' | ε * √(n : ℝ) <
            |⟪t, coupledNoise tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
              tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
              (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω''⟫|} 1 ω' | boxFiltration k]) ω})
      atTop (𝓝 0) := by
  obtain ⟨hθ_mem, hμ_mem⟩ := coupledNDA_tiltedBox_mem α_seq hθ₀ hμ₀
  obtain ⟨hG_m, hℓ_m⟩ := measurable_tiltedBoxStochGrad_and_ratio
  set X_IS := boxXIS α_seq θ₀ μ₀
  set X_nom := boxXNom
  set θ_seq := coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀
  set ξ := coupledNoise tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
    tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀
  have hXIS_atoms (k : ℕ) (ω : BoxOmega) :
      X_IS k ω = boxAtom1 ∨ X_IS k ω = boxAtom2 ∨ X_IS k ω = boxAtom3 := by
    dsimp only [X_IS, boxXIS, sample3Atom]; split_ifs <;> simp
  have hXNom_atoms (k : ℕ) (ω : BoxOmega) :
      X_nom k ω = boxAtom1 ∨ X_nom k ω = boxAtom2 ∨ X_nom k ω = boxAtom3 := by
    dsimp only [X_nom, boxXNom, sample3Atom]; split_ifs <;> simp
  have hξ_bound (k : ℕ) (ω : BoxOmega) : ‖ξ k ω‖ ≤ 2000 := by
    obtain ⟨hθ0, hθ1⟩ := mem_tiltedBoxTheta_iff.mp (hθ_mem k ω)
    obtain ⟨_, _, hG_is, hmgf_le, _, hexp_is, _⟩ :=
      tiltedBox_atom_and_grad_bounds (hθ_mem k ω) (hμ_mem k ω) (hXIS_atoms k ω)
    obtain ⟨_, _, hG_nm, _, _, _, hgl_nm⟩ :=
      tiltedBox_atom_and_grad_bounds (hθ_mem k ω) (hμ_mem k ω) (hXNom_atoms k ω)
    have hξG_le : ‖coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxObj
        tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀ k ω‖ ≤ 50 := by
      rw [coupledNoiseG_apply, coupledGSeq_apply, paramISStochGrad_apply, gradient_tiltedBoxObj]
      have hℓ_le : |expTiltRatio tiltedBoxNomMeasure (X_IS k ω) (μ_seq k ω)| ≤ 4 := by
        rw [abs_of_nonneg (hF.nonneg_ℓ _ _), expTiltRatio_tiltedBox_eq]
        nlinarith [mgfScalar_pos (μ_seq k ω 0), Real.exp_pos (-μ_seq k ω 0 * X_IS k ω 0)]
      have hgf_le : ‖θ_seq k ω - toLp 2 ![2, 0]‖ ≤ 5 := by
        have hsq : ‖θ_seq k ω - toLp 2 ![2, 0]‖ ^ 2 ≤ 5 ^ 2 := by
          rw [euc2_norm_sq, PiLp.sub_apply, PiLp.sub_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          have ha : |θ_seq k ω 0 - 2| ≤ 3 := abs_le.mpr
            ⟨by linarith [(abs_le.mp hθ0).1], by linarith [(abs_le.mp hθ0).2]⟩
          rw [← sq_abs (θ_seq k ω 0 - 2), ← sq_abs (θ_seq k ω 1)]
          nlinarith [abs_nonneg (θ_seq k ω 0 - 2), abs_nonneg (θ_seq k ω 1)]
        exact le_of_sq_le_sq hsq (by norm_num)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg (tiltedBoxStochGrad (θ_seq k ω) (X_IS k ω))]
    have hξH_le : ‖coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
        tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀ k ω‖ ≤
        1500 := by
      rw [coupledNoiseH_apply, coupledHSeq_apply, isVarStochGrad_apply]
      have hgv_le := (norm_gradient_isVarObj_le_of_assumptionIS hIS hG_m hℓ_m
        (hθ_mem k ω) (hμ_mem k ω)).1
      have hp_le : ‖activeProjector tiltedBoxA tiltedBoxB (θ_seq k ω)
          (tiltedBoxStochGrad (θ_seq k ω) (X_nom k ω))‖ ^ 2 ≤ 64 := by
        have h1 := (norm_activeProjector_apply_le tiltedBoxA tiltedBoxB (θ_seq k ω) _).trans hG_nm
        nlinarith [norm_nonneg (activeProjector tiltedBoxA tiltedBoxB (θ_seq k ω)
          (tiltedBoxStochGrad (θ_seq k ω) (X_nom k ω)))]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ‖activeProjector tiltedBoxA tiltedBoxB (θ_seq k ω)
        (tiltedBoxStochGrad (θ_seq k ω) (X_nom k ω))‖,
        norm_nonneg (gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure (X_nom k ω) μ')
          (μ_seq k ω))]
    have hsq : ‖ξ k ω‖ ^ 2 ≤ 2000 ^ 2 := by
      dsimp only [ξ]; rw [coupledNoise_apply, norm_jointVec_sq]
      nlinarith [norm_nonneg (coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
        tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom
        θ₀ μ₀ k ω),
        norm_nonneg (coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
          tiltedBoxNomMeasure tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
          X_IS X_nom θ₀ μ₀ k ω)]
    exact le_of_sq_le_sq hsq (by norm_num)
  have htop : Tendsto (fun n : ℕ ↦ ε * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [htop.eventually_ge_atTop (2000 * ‖t‖)] with n hn
  have hempty (k : ℕ) : {ω'' : BoxOmega | ε * √(n : ℝ) < |⟪t, ξ k ω''⟫|} = ∅ := by
    ext ω''; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (abs_real_inner_le_norm t (ξ k ω'')).trans <|
      (mul_le_mul_of_nonneg_left (hξ_bound k ω'') (norm_nonneg t)).trans
        (by linarith [mul_comm ‖t‖ 2000])
  have hzero (k : ℕ) : boxMeasure[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 *
      Set.indicator {ω'' | ε * √(n : ℝ) < |⟪t, ξ k ω''⟫|} 1 ω' | boxFiltration k] =ᵐ[boxMeasure]
      0 := by
    simp_rw [hempty k, Set.indicator_empty, mul_zero]
    change boxMeasure[(0 : BoxOmega → ℝ) | boxFiltration k] =ᵐ[boxMeasure] 0
    exact EventuallyEq.of_eq MeasureTheory.condExp_zero
  have hae : ∀ᵐ ω ∂boxMeasure, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (boxMeasure[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 *
        Set.indicator {ω'' | ε * √(n : ℝ) < |⟪t, ξ k ω''⟫|} 1 ω' |
        boxFiltration k]) ω < δ := by
    filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr fun k _ ↦ hzero k]
      with ω hω
    rw [Finset.sum_eq_zero fun k hk ↦ hω k hk, mul_zero]; exact hδ
  symm
  rw [Measure.real_def, ENNReal.toReal_eq_zero_iff]
  left
  exact measure_mono_null (fun ω (hge : δ ≤ _) ↦ not_lt_of_ge hge) (ae_iff.mp hae)

private lemma tiltedBox_condVar_G
    (hSO : AssumptionSO tiltedBoxA tiltedBoxB tiltedBoxObj tiltedBoxThetaStar)
    (hF : IsParametricISFamily (polyhedron tiltedBoxC tiltedBoxD) tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure) (expTiltRatio tiltedBoxNomMeasure))
    (hIS : AssumptionIS tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD Set.univ tiltedBoxNomMeasure
      tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar
      15 600)
    (hmean : ∀ θ ∈ polyhedron tiltedBoxA tiltedBoxB,
      ∫ x, tiltedBoxStochGrad θ x ∂tiltedBoxNomMeasure = gradient tiltedBoxObj θ)
    (α_seq : ℕ → ℝ) {θ₀ : EucV 2} (hθ₀ : θ₀ ∈ polyhedron tiltedBoxA tiltedBoxB)
    {μ₀ : EucV 1} (hμ₀ : μ₀ ∈ polyhedron tiltedBoxC tiltedBoxD)
    (hAdapt : IsAdaptiveISSampling boxFiltration boxMeasure tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure)
      (coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀)
      (boxXIS α_seq θ₀ μ₀) boxXNom)
    (has_conv : ∀ᵐ ω ∂boxMeasure, Tendsto (fun n ↦
      (coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω,
       coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω))
      atTop (𝓝 (tiltedBoxThetaStar, tiltedBoxMuStar)))
    (t₁ : EucV 2) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ boxMeasure.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (boxMeasure[fun ω' ↦
        ⟪t₁, coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxObj
          tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
          (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k]) ω -
      (t₁.ofLp ⬝ᵥ covM ((expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar).map
        (paramISStochGrad tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
          tiltedBoxMuStar tiltedBoxThetaStar)) *ᵥ t₁.ofLp)|})
      atTop (𝓝 0) := by
  let g_pt (θ : EucV 2) (μ x : EucV 1) : ℝ :=
    ⟪t₁, (mgfScalar (μ 0) * Real.exp (-μ 0 * x 0)) • tiltedBoxStochGrad θ x -
      (θ - toLp 2 ![2, 0])⟫ ^ 2 *
      (Real.exp (μ 0 * x 0) / mgfScalar (μ 0))
  let vG (z : EucV 2 × EucV 1) : ℝ :=
    (1 / 3 : ℝ) * g_pt z.1 z.2 boxAtom1 + (1 / 2 : ℝ) * g_pt z.1 z.2 boxAtom2 +
      (1 / 6 : ℝ) * g_pt z.1 z.2 boxAtom3
  obtain ⟨hθ_mem, hμ_mem⟩ := coupledNDA_tiltedBox_mem α_seq hθ₀ hμ₀
  obtain ⟨hG_m, hℓ_m⟩ := measurable_tiltedBoxStochGrad_and_ratio
  set X_IS := boxXIS α_seq θ₀ μ₀
  set X_nom := boxXNom
  set θ_seq := coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀
  have hvG_cont : Continuous vG := by
    have hg_c (a : EucV 1) : Continuous fun z : EucV 2 × EucV 1 ↦ g_pt z.1 z.2 a := by
      have hs_c : Continuous fun z : EucV 2 × EucV 1 ↦ tiltedBoxStochGrad z.1 a := by
        have heq : (fun z : EucV 2 × EucV 1 ↦ tiltedBoxStochGrad z.1 a) =
            fun z : EucV 2 × EucV 1 ↦
              toLp 2 ![z.1 0 - 2 + a 0, ((1 + a 0) * (2 - a 0)) * z.1 1 + a 0] :=
          funext fun z ↦ tiltedBoxStochGrad_apply z.1 a
        rw [heq]; fun_prop
      dsimp only [g_pt]
      refine (((innerSL ℝ t₁).continuous.comp ?_).pow 2).mul ?_
      · have hc_s : Continuous fun z : EucV 2 × EucV 1 ↦
            mgfScalar (z.2 0) * Real.exp (-z.2 0 * a 0) := by
          simp_rw [mgfScalar_apply]; fun_prop
        exact (hc_s.smul hs_c).sub (continuous_fst.sub continuous_const)
      · refine Continuous.div ?_ ?_ fun z ↦ (mgfScalar_pos (z.2 0)).ne'
        · fun_prop
        · simp_rw [mgfScalar_apply]; fun_prop
    dsimp only [vG]
    exact (((continuous_const.mul (hg_c boxAtom1)).add
      (continuous_const.mul (hg_c boxAtom2))).add (continuous_const.mul (hg_c boxAtom3)))
  have hint_fib (θ : EucV 2) (μ : EucV 1) (hμ : μ ∈ polyhedron tiltedBoxC tiltedBoxD) :
      let c := gradient tiltedBoxObj θ
      Integrable (fun x ↦ ⟪t₁, paramISStochGrad tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) μ θ x - c⟫ ^ 2)
        (expTiltMeasure tiltedBoxNomMeasure μ) ∧
      ∫ x, ⟪t₁, paramISStochGrad tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) μ θ x - c⟫ ^ 2
        ∂(expTiltMeasure tiltedBoxNomMeasure μ) = vG (θ, μ) := by
    intro c
    have := hF.isProb μ hμ
    have := Measure.haveLebesgueDecomposition_of_sigmaFinite
      (expTiltMeasure tiltedBoxNomMeasure μ) tiltedBoxNomMeasure
    have hrn : (expTiltMeasure tiltedBoxNomMeasure μ).rnDeriv tiltedBoxNomMeasure =ᵐ[
        tiltedBoxNomMeasure] fun x ↦ ENNReal.ofReal (Real.exp (μ 0 * x 0) / mgfScalar (μ 0)) := by
      have heq_m : expTiltMeasure tiltedBoxNomMeasure μ =
          tiltedBoxNomMeasure.withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (μ 0 * x 0) / mgfScalar (μ 0))) := by
        ext S hS
        rw [expTiltMeasure_apply_eq, tilted_apply, integral_exp_tiltedBoxNomMeasure μ,
          withDensity_apply _ hS]
        refine setLIntegral_congr_fun hS fun x _ ↦ ?_
        have hin : ⟪μ, x⟫ = μ 0 * x 0 := by simp [PiLp.inner_apply, mul_comm]
        rw [hin]
      rw [heq_m]
      exact Measure.rnDeriv_withDensity tiltedBoxNomMeasure (by fun_prop)
    have h_ac : expTiltMeasure tiltedBoxNomMeasure μ ≪ tiltedBoxNomMeasure := by
      refine Measure.AbsolutelyContinuous.mk fun S _ h0 ↦ ?_
      rw [expTiltMeasure_apply_eq, tilted_apply, Measure.restrict_eq_zero.mpr h0,
        lintegral_zero_measure]
    have hint_nom := (tiltedBoxNom_integrable_and_integral (g_pt θ μ)).1
    have hae_eq : (fun x ↦ ((expTiltMeasure tiltedBoxNomMeasure μ).rnDeriv
          tiltedBoxNomMeasure x).toReal •
          ⟪t₁, paramISStochGrad tiltedBoxStochGrad
            (expTiltRatio tiltedBoxNomMeasure) μ θ x - c⟫ ^ 2) =ᵐ[tiltedBoxNomMeasure]
        g_pt θ μ := by
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (mgfScalar_pos _).le),
        smul_eq_mul, paramISStochGrad_apply, expTiltRatio_tiltedBox_eq,
        show c = θ - toLp 2 ![2, 0] from gradient_tiltedBoxObj θ]
      dsimp only [g_pt]; ring
    have hint_is : Integrable
        (fun x ↦ ⟪t₁, paramISStochGrad tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) μ θ x - c⟫ ^ 2)
        (expTiltMeasure tiltedBoxNomMeasure μ) :=
      (integrable_rnDeriv_smul_iff h_ac).mp (hint_nom.congr hae_eq.symm)
    refine ⟨hint_is, ?_⟩
    rw [← integral_rnDeriv_smul h_ac, integral_congr_ae hae_eq,
      (tiltedBoxNom_integrable_and_integral (g_pt θ μ)).2]
    simp [vG, smul_eq_mul]
  have hce_k (k : ℕ) : boxMeasure[fun ω' ↦
      ⟪t₁, coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxObj
        tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom
        θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k] =ᵐ[boxMeasure]
      fun ω ↦ vG (θ_seq k ω, μ_seq k ω) := by
    have hsm_k := stronglyMeasurable_coupledNDA boxFiltration tiltedBoxA tiltedBoxB tiltedBoxC
      tiltedBoxD isOpen_univ (subset_univ _) hG_m hℓ_m hIS.isClass.differentiableAt α_seq
      hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
    let Φ (z : (EucV 2 × EucV 1) × (EucV 1 × EucV 1)) : ℝ :=
      ⟪t₁, paramISStochGrad tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
        z.1.2 z.1.1 z.2.1 - gradient tiltedBoxObj z.1.1⟫ ^ 2
    have hΦ_m : Measurable Φ := by
      have hm_p := measurable_paramISStochGrad_uncurry (s := 2) (r := 1) (m := 1) hG_m hℓ_m
      have hm_g : Measurable (gradient tiltedBoxObj) := TauCeti.measurable_gradient _
      exact (((innerSL ℝ t₁).measurable.comp
        ((hm_p.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
          (hm_g.comp (measurable_fst.comp measurable_fst)))).pow_const 2)
    obtain ⟨B_vG, hB_vG⟩ := (isCompact_polyhedron_of_isBounded hSO.isBounded |>.prod
      (isCompact_polyhedron_of_isBounded hIS.isBounded)).exists_bound_of_continuousOn
      hvG_cont.continuousOn
    have hdis := hAdapt.integrable_and_condExp_ae_eq_integral_prod k
      (isClosed_polyhedron tiltedBoxC tiltedBoxD).measurableSet (hμ_mem k) hF.isProb
      (hsm_k.1.prodMk hsm_k.2.1) hΦ_m (B := B_vG) fun ω ↦ by
        have hf := hint_fib (θ_seq k ω) (μ_seq k ω) (hμ_mem k ω)
        have := hF.isProb (μ_seq k ω) (hμ_mem k ω)
        dsimp only [Φ]
        refine ⟨hf.1.comp_fst tiltedBoxNomMeasure, ?_⟩
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [integral_prod _ (hf.1.comp_fst tiltedBoxNomMeasure)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hf.2]
        have hb_pt : ‖vG (θ_seq k ω, μ_seq k ω)‖ ≤ B_vG :=
          hB_vG (θ_seq k ω, μ_seq k ω) ⟨hθ_mem k ω, hμ_mem k ω⟩
        rw [Real.norm_eq_abs] at hb_pt
        exact (le_abs_self _).trans hb_pt
    have hfn_eq : (fun ω' ↦ ⟪t₁, coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
        tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom
        θ₀ μ₀ k ω'⟫ ^ 2) =
        fun ω' ↦ Φ ((θ_seq k ω', μ_seq k ω'), (X_IS k ω', X_nom k ω')) := by
      ext ω'; dsimp only [Φ, θ_seq, μ_seq]; rw [coupledNoiseG_apply, coupledGSeq_apply]
    rw [hfn_eq]
    refine hdis.2.2.trans (Eventually.of_forall fun ω ↦ ?_)
    have hf := hint_fib (θ_seq k ω) (μ_seq k ω) (hμ_mem k ω)
    have := hF.isProb (μ_seq k ω) (hμ_mem k ω)
    dsimp only [Φ]
    rw [integral_prod _ (hf.1.comp_fst tiltedBoxNomMeasure)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact hf.2
  have hvG_star : vG (tiltedBoxThetaStar, tiltedBoxMuStar) =
      t₁.ofLp ⬝ᵥ covM ((expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar).map
        (paramISStochGrad tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
          tiltedBoxMuStar tiltedBoxThetaStar)) *ᵥ t₁.ofLp := by
    have := hF.isProb tiltedBoxMuStar hIS.mem_polyhedron
    have := Measure.haveLebesgueDecomposition_of_sigmaFinite tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar)
    have hG_lp : MemLp (paramISStochGrad tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
        tiltedBoxMuStar tiltedBoxThetaStar) 2
        (expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar) := by
      rw [memLp_two_iff_integrable_sq_norm (by
        rw [paramISStochGrad_def]
        exact ((hF.measurable_ℓ _ hIS.mem_polyhedron).smul
          (hG_m.comp ((measurable_const (a := tiltedBoxThetaStar)).prodMk
            measurable_id))).aestronglyMeasurable)]
      refine ((integrable_rnDeriv_smul_iff (hF.absCont _ hIS.mem_polyhedron)).mpr
        (hIS.integrable_G_sq tiltedBoxThetaStar hSO.mem_polyhedron tiltedBoxMuStar
          (mem_univ _))).congr ?_
      filter_upwards [hF.rnDeriv_ae_eq _ hIS.mem_polyhedron] with x hx
      rw [smul_eq_mul, hx, paramISStochGrad_apply, norm_smul,
        Real.norm_of_nonneg (hF.nonneg_ℓ x _)]; ring
    have hmean_is : ∫ y, paramISStochGrad tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
        tiltedBoxMuStar tiltedBoxThetaStar y
        ∂(expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar) =
        gradient tiltedBoxObj tiltedBoxThetaStar :=
      (hF.integral_paramISStochGrad_eq hIS.mem_polyhedron tiltedBoxStochGrad
        tiltedBoxThetaStar).trans (hmean _ hSO.mem_polyhedron)
    rw [quadratic_form_covMatrix_eq hG_lp t₁, hmean_is,
      (hint_fib tiltedBoxThetaStar tiltedBoxMuStar hIS.mem_polyhedron).2]
  let D_G (n : ℕ) (ω : BoxOmega) : ℝ :=
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (boxMeasure[fun ω' ↦ ⟪t₁, coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
        tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom
        θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k]) ω - vG (tiltedBoxThetaStar, tiltedBoxMuStar)
  have hDG_aem (n : ℕ) : AEStronglyMeasurable (D_G n) boxMeasure := by
    have hsum : StronglyMeasurable fun ω ↦ ∑ k ∈ Finset.range n,
        (boxMeasure[fun ω' ↦ ⟪t₁, coupledNoiseG tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
          tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom
          θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k]) ω :=
      Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        stronglyMeasurable_condExp.mono (boxFiltration.le k)
    exact ((hsum.const_mul (n : ℝ)⁻¹).sub stronglyMeasurable_const).aestronglyMeasurable
  have hDG_ae : ∀ᵐ ω ∂boxMeasure, Tendsto (fun n ↦ D_G n ω) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hce_k, has_conv] with ω hce_ω hlim
    have hv_lim : Tendsto (fun k ↦ vG (θ_seq k ω, μ_seq k ω)) atTop
        (𝓝 (vG (tiltedBoxThetaStar, tiltedBoxMuStar))) :=
      (hvG_cont.tendsto _).comp hlim
    have hces := tendsto_sub_nhds_zero_iff.mpr (tendsto_ndaAvg hv_lim)
    refine hces.congr fun n ↦ ?_
    dsimp only [D_G]
    rw [ndaAvg_apply, smul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ (hce_ω k).symm
  have hm := MeasureTheory.tendstoInMeasure_of_tendsto_ae hDG_aem hDG_ae
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hm
  refine (hm δ hδ).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, D_G, hvG_star]

private lemma tiltedBox_condVar_H
    (hF : IsParametricISFamily (polyhedron tiltedBoxC tiltedBoxD) tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure) (expTiltRatio tiltedBoxNomMeasure))
    (hIS : AssumptionIS tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD Set.univ tiltedBoxNomMeasure
      tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar
      15 600)
    (α_seq : ℕ → ℝ) {θ₀ : EucV 2} (hθ₀ : θ₀ ∈ polyhedron tiltedBoxA tiltedBoxB)
    {μ₀ : EucV 1} (hμ₀ : μ₀ ∈ polyhedron tiltedBoxC tiltedBoxD)
    (hAdapt : IsAdaptiveISSampling boxFiltration boxMeasure tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure)
      (coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀)
      (boxXIS α_seq θ₀ μ₀) boxXNom)
    (has_conv : ∀ᵐ ω ∂boxMeasure, Tendsto (fun n ↦
      (coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω,
       coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω))
      atTop (𝓝 (tiltedBoxThetaStar, tiltedBoxMuStar)))
    (hface_ev : ∀ᵐ ω ∂boxMeasure, ∃ N : ℕ, ∀ n ≥ N,
      coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω 0 = 1 ∧
      |coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ n ω 1| < 1)
    (t₂ : EucV 1) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ boxMeasure.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (boxMeasure[fun ω' ↦
        ⟪t₂, coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
          tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
          (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k]) ω -
      (t₂.ofLp ⬝ᵥ covM (tiltedBoxNomMeasure.map
        (isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar)) *ᵥ t₂.ofLp)|})
      atTop (𝓝 0) := by
  let h_face (θ : EucV 2) (μ x : EucV 1) : EucV 1 :=
    (((1 + x 0) * (2 - x 0) * θ 1 + x 0) ^ 2 *
      (mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)) * Real.exp (-μ 0 * x 0)) • tiltedBoxE0
  let g_face (θ : EucV 2) (μ : EucV 1) : EucV 1 :=
    (vDeriv (μ 0) + 2 * (θ 1) ^ 2 * mgfDeriv (μ 0)) • tiltedBoxE0
  let q_pt (θ : EucV 2) (μ x : EucV 1) : ℝ := ⟪t₂, h_face θ μ x - g_face θ μ⟫ ^ 2
  let vH_face (z : EucV 2 × EucV 1) : ℝ :=
    (1 / 3 : ℝ) * q_pt z.1 z.2 boxAtom1 + (1 / 2 : ℝ) * q_pt z.1 z.2 boxAtom2 +
      (1 / 6 : ℝ) * q_pt z.1 z.2 boxAtom3
  have hvH_cont : Continuous vH_face := by
    have hq_c (a : EucV 1) : Continuous fun z : EucV 2 × EucV 1 ↦ q_pt z.1 z.2 a := by
      dsimp only [q_pt, h_face, g_face]
      simp_rw [mgfScalar_apply, mgfDeriv_apply, vDeriv_apply]
      fun_prop
    dsimp only [vH_face]
    exact (((continuous_const.mul (hq_c boxAtom1)).add
      (continuous_const.mul (hq_c boxAtom2))).add (continuous_const.mul (hq_c boxAtom3)))
  let vH_true (θ : EucV 2) (μ : EucV 1) : ℝ :=
    ∫ x, ⟪t₂, isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
      (expTiltRatio tiltedBoxNomMeasure) θ μ x -
      gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) θ) μ⟫ ^ 2 ∂tiltedBoxNomMeasure
  have hvH_eq_of_face {θ : EucV 2} (h0 : θ 0 = 1) (h1 : |θ 1| < 1) (μ : EucV 1) :
      vH_true θ μ = vH_face (θ, μ) := by
    dsimp only [vH_true]
    rw [(tiltedBoxNom_integrable_and_integral _).2]
    have hpt (a : EucV 1) :
        isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) θ μ a -
        gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) θ) μ =
        h_face θ μ a - g_face θ μ := by
      rw [isVarStochGrad_apply, tiltedBoxStochGrad_apply, activeProjector_tiltedBox_of_face h0 h1,
        gradient_expTiltRatio_tiltedBox, gradient_isVarObj_tiltedBox_of_face h0 h1,
        euc2_norm_sq, smul_smul]
      dsimp only [h_face, g_face]
      congr 1; congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp only [hpt, smul_eq_mul, vH_face, q_pt]
  obtain ⟨hθ_mem, hμ_mem⟩ := coupledNDA_tiltedBox_mem α_seq hθ₀ hμ₀
  obtain ⟨hG_m, hℓ_m⟩ := measurable_tiltedBoxStochGrad_and_ratio
  set θ_seq := coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀
  set μ_seq := coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
    (expTiltRatio tiltedBoxNomMeasure) α_seq (boxXIS α_seq θ₀ μ₀) boxXNom θ₀ μ₀
  set X_IS := boxXIS α_seq θ₀ μ₀
  set X_nom := boxXNom
  have hce_k (k : ℕ) : boxMeasure[fun ω' ↦
      ⟪t₂, coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
        tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom
        θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k] =ᵐ[boxMeasure]
      fun ω ↦ vH_true (θ_seq k ω) (μ_seq k ω) := by
    have hsm_k := stronglyMeasurable_coupledNDA boxFiltration tiltedBoxA tiltedBoxB tiltedBoxC
      tiltedBoxD isOpen_univ (subset_univ _) hG_m hℓ_m hIS.isClass.differentiableAt α_seq
      hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
    have hgv_sm := (condExp_coupledHSeq hF hIS hG_m hℓ_m hθ₀ hμ₀ hAdapt k).2.1
    let Z_k (ω : BoxOmega) : (EucV 2 × EucV 1) × EucV 1 :=
      ((θ_seq k ω, μ_seq k ω),
        gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) (θ_seq k ω)) (μ_seq k ω))
    have hZk_sm : StronglyMeasurable[boxFiltration k] Z_k :=
      (hsm_k.1.prodMk hsm_k.2.1).prodMk hgv_sm
    have hΦH := measurable_domISVarStochGrad tiltedBoxA tiltedBoxB isOpen_univ hG_m hℓ_m
      hIS.isClass.differentiableAt
    let Φ₂ (z : ((EucV 2 × EucV 1) × EucV 1) × (EucV 1 × EucV 1)) : ℝ :=
      ⟪t₂, domISVarStochGrad tiltedBoxA tiltedBoxB Set.univ tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) (z.1.1, z.2.2) - z.1.2⟫ ^ 2
    have hΦ₂_m : Measurable Φ₂ :=
      (((innerSL ℝ t₂).measurable.comp
        ((hΦH.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).sub
          (measurable_snd.comp measurable_fst))).pow_const 2)
    have hdis := hAdapt.integrable_and_condExp_ae_eq_integral_prod k
      (isClosed_polyhedron tiltedBoxC tiltedBoxD).measurableSet (hμ_mem k) hF.isProb
      hZk_sm hΦ₂_m (B := (2000 * ‖t₂‖) ^ 2) fun ω ↦ by
        have := hF.isProb (μ_seq k ω) (hμ_mem k ω)
        have hf_nom := (tiltedBoxNom_integrable_and_integral
          (fun y : EucV 1 ↦ ⟪t₂, isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
            (expTiltRatio tiltedBoxNomMeasure) (θ_seq k ω) (μ_seq k ω) y -
            (Z_k ω).2⟫ ^ 2)).1
        dsimp only [Φ₂]
        simp_rw [domISVarStochGrad_eq_of_mem (mem_univ _)]
        refine ⟨hf_nom.comp_snd _, ?_⟩
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [integral_prod _ (hf_nom.comp_snd _)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hbd_pt {y : EucV 1} (hy : y = boxAtom1 ∨ y = boxAtom2 ∨ y = boxAtom3) :
            ⟪t₂, isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
              (expTiltRatio tiltedBoxNomMeasure) (θ_seq k ω) (μ_seq k ω) y - (Z_k ω).2⟫ ^ 2 ≤
              (2000 * ‖t₂‖) ^ 2 := by
          obtain ⟨_, _, hG_y, _, _, _, hgl_y⟩ :=
            tiltedBox_atom_and_grad_bounds (hθ_mem k ω) (hμ_mem k ω) hy
          have hgv_le := (norm_gradient_isVarObj_le_of_assumptionIS hIS hG_m hℓ_m
            (hθ_mem k ω) (hμ_mem k ω)).1
          have hp2 : ‖activeProjector tiltedBoxA tiltedBoxB (θ_seq k ω)
              (tiltedBoxStochGrad (θ_seq k ω) y)‖ ^ 2 ≤ 64 := by
            have h1 := (norm_activeProjector_apply_le tiltedBoxA tiltedBoxB (θ_seq k ω) _).trans
              hG_y
            nlinarith [norm_nonneg (activeProjector tiltedBoxA tiltedBoxB (θ_seq k ω)
              (tiltedBoxStochGrad (θ_seq k ω) y))]
          have hH_norm : ‖isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
              (expTiltRatio tiltedBoxNomMeasure) (θ_seq k ω) (μ_seq k ω) y - (Z_k ω).2‖ ≤
              2000 := by
            dsimp only [Z_k]; refine (norm_sub_le _ _).trans ?_
            rw [isVarStochGrad_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg ‖activeProjector tiltedBoxA tiltedBoxB (θ_seq k ω)
              (tiltedBoxStochGrad (θ_seq k ω) y)‖,
              norm_nonneg (gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure y μ')
                (μ_seq k ω))]
          have hcs : |⟪t₂, isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
              (expTiltRatio tiltedBoxNomMeasure) (θ_seq k ω) (μ_seq k ω) y - (Z_k ω).2⟫| ≤
              2000 * ‖t₂‖ :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_left hH_norm (norm_nonneg t₂)).trans_eq (mul_comm _ _))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [(tiltedBoxNom_integrable_and_integral _).2]
        simp only [smul_eq_mul]
        linarith [hbd_pt (Or.inl rfl), hbd_pt (Or.inr (Or.inl rfl)),
          hbd_pt (Or.inr (Or.inr rfl))]
    have hfn_eq : (fun ω' ↦ ⟪t₂, coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
        tiltedBoxNomMeasure tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
        X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2) =
        fun ω' ↦ Φ₂ (Z_k ω', (X_IS k ω', X_nom k ω')) := by
      ext ω'; dsimp only [Φ₂, Z_k, θ_seq, μ_seq]
      rw [coupledNoiseH_apply, coupledHSeq_apply, domISVarStochGrad_eq_of_mem (Set.mem_univ _)]
    rw [hfn_eq]
    refine hdis.2.2.trans (Eventually.of_forall fun ω ↦ ?_)
    have := hF.isProb (μ_seq k ω) (hμ_mem k ω)
    have hf_nom := (tiltedBoxNom_integrable_and_integral
      (fun y : EucV 1 ↦ ⟪t₂, isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) (θ_seq k ω) (μ_seq k ω) y -
        (Z_k ω).2⟫ ^ 2)).1
    dsimp only [Φ₂]
    simp_rw [domISVarStochGrad_eq_of_mem (Set.mem_univ _)]
    rw [integral_prod _ (hf_nom.comp_snd _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  have hvH_star : vH_face (tiltedBoxThetaStar, tiltedBoxMuStar) =
      t₂.ofLp ⬝ᵥ covM (tiltedBoxNomMeasure.map
        (isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar)) *ᵥ
        t₂.ofLp := by
    have hH_lp : MemLp (isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar) 2
        tiltedBoxNomMeasure := by
      rw [memLp_two_iff_integrable_sq_norm (by
        rw [show isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
            (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar =
            fun x ↦ domISVarStochGrad tiltedBoxA tiltedBoxB Set.univ tiltedBoxStochGrad
              (expTiltRatio tiltedBoxNomMeasure)
              ((tiltedBoxThetaStar, tiltedBoxMuStar), x) from
          funext fun x ↦ (domISVarStochGrad_eq_of_mem (mem_univ _) x).symm]
        exact ((measurable_domISVarStochGrad tiltedBoxA tiltedBoxB isOpen_univ hG_m hℓ_m
          hIS.isClass.differentiableAt).comp
          ((measurable_const (a := (tiltedBoxThetaStar, tiltedBoxMuStar))).prodMk
            measurable_id)).aestronglyMeasurable)]
      exact (tiltedBoxNom_integrable_and_integral _).1
    have hmean_H : ∫ y, isVarStochGrad tiltedBoxA tiltedBoxB tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar y
        ∂tiltedBoxNomMeasure =
        gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar) tiltedBoxMuStar :=
      (gradient_isVarObj tiltedBoxA tiltedBoxB tiltedBoxStochGrad tiltedBoxThetaStar
        isOpen_univ hIS.isClass (fun _ _ ↦ (tiltedBoxNom_integrable_and_integral _).1)
        (mem_univ _)).symm
    rw [quadratic_form_covMatrix_eq hH_lp t₂, hmean_H,
      ← hvH_eq_of_face tiltedBoxThetaStar_apply.1 tiltedBoxThetaStar_apply.2 tiltedBoxMuStar]
  let D_H (n : ℕ) (ω : BoxOmega) : ℝ :=
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (boxMeasure[fun ω' ↦ ⟪t₂, coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
        tiltedBoxNomMeasure tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
        X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k]) ω -
      vH_face (tiltedBoxThetaStar, tiltedBoxMuStar)
  have hDH_aem (n : ℕ) : AEStronglyMeasurable (D_H n) boxMeasure := by
    have hsum : StronglyMeasurable fun ω ↦ ∑ k ∈ Finset.range n,
        (boxMeasure[fun ω' ↦ ⟪t₂, coupledNoiseH tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD
          tiltedBoxNomMeasure tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq
          X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 | boxFiltration k]) ω :=
      Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        stronglyMeasurable_condExp.mono (boxFiltration.le k)
    exact ((hsum.const_mul (n : ℝ)⁻¹).sub stronglyMeasurable_const).aestronglyMeasurable
  have hDH_ae : ∀ᵐ ω ∂boxMeasure, Tendsto (fun n ↦ D_H n ω) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hce_k, has_conv, hface_ev] with ω hce_ω hlim ⟨N, hN⟩
    have hv_face_lim : Tendsto (fun k ↦ vH_face (θ_seq k ω, μ_seq k ω)) atTop
        (𝓝 (vH_face (tiltedBoxThetaStar, tiltedBoxMuStar))) :=
      (hvH_cont.tendsto _).comp hlim
    have hv_true_lim : Tendsto (fun k ↦ vH_true (θ_seq k ω) (μ_seq k ω)) atTop
        (𝓝 (vH_face (tiltedBoxThetaStar, tiltedBoxMuStar))) := by
      refine hv_face_lim.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      exact (hvH_eq_of_face (hN k hk).1 (hN k hk).2 (μ_seq k ω)).symm
    have hces := tendsto_sub_nhds_zero_iff.mpr (tendsto_ndaAvg hv_true_lim)
    refine hces.congr fun n ↦ ?_
    dsimp only [D_H]
    rw [ndaAvg_apply, smul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ (hce_ω k).symm
  have hm := MeasureTheory.tendstoInMeasure_of_tendsto_ae hDH_aem hDH_ae
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hm
  refine (hm δ hδ).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, D_H, hvH_star]

/-- **Joint Non-Vacuity Master Theorem (`arXiv:2504.03560`)**: there exist an explicit probability
space `(Ω, ℱ, P)`, explicit polyhedral sets `Θ = [-1, 1]²` and `ℳ = [-1/10, 1/10]`, an asymmetric
3-atom nominal distribution `ℙ₀`, its exponential-tilting family `(ℙ_IS, ℓ)`, an objective `f` with
unique optimizer `θ* = (1, 0)`, an unbiased stochastic gradient `G`, optimal IS parameter
`μ* = (1/10)`, bounds `(G_M, H_M)`, feasible initializers `(θ₀, μ₀)`, step-size schedule
`α_n = 1 / n^(3/4)`, and adaptive sample sequences `(X_IS, X_nom)` such that:
1. All eight assumption bundles (`AssumptionSO`, `IsParametricISFamily`, `AssumptionIS`,
   `AssumptionRegI`, `AssumptionRegII`, `AssumptionRegIII`, `IsAdaptiveISSampling`, and
   `AssumptionRegIV`) hold simultaneously;
2. Both `θ*` and `μ*` have nonempty active and inactive constraint sets, `activeNullspace A b θ*`
   is nontrivial, and `ℙ_IS μ*` achieves strict asymptotic variance reduction over `ℙ₀`;
3. Almost-sure iterate and Cesàro convergence (`thm_as_conv`), finite-time active-set
   identification (`prop_fin_time_ident`), joint and marginal asymptotic normality
   (`thm_asymp_norm`), and projected-gradient optimal asymptotic normality (`cor_asymp_norm`) all
   hold on `(Ω, ℱ, P)`. -/
theorem exists_joint_coupled_nda_instance :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (A : Mat 4 2) (b : Fin 4 → ℝ) (C : Mat 2 1) (d : Fin 2 → ℝ)
      (ℙ₀ : Measure (EucV 1)) (_ : IsProbabilityMeasure ℙ₀)
      (ℙ_IS : EucV 1 → Measure (EucV 1)) (f : EucV 2 → ℝ)
      (G : EucV 2 → EucV 1 → EucV 2) (ℓ : EucV 1 → EucV 1 → ℝ)
      (θStar θ₀ : EucV 2) (μStar μ₀ : EucV 1) (G_M H_M α γ : ℝ)
      (X_IS X_nom : ℕ → Ω → EucV 1),
      0 < α ∧ 1 / 2 < γ ∧ γ < 1 ∧
      θ₀ ∈ polyhedron A b ∧ μ₀ ∈ polyhedron C d ∧
      (activeFinset A b θStar).Nonempty ∧ (inactiveFinset A b θStar).Nonempty ∧
      Nontrivial (activeNullspace A b θStar) ∧
      (activeFinset C d μStar).Nonempty ∧ (inactiveFinset C d μStar).Nonempty ∧
      AssumptionSO A b f θStar ∧
      IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ ∧
      AssumptionIS A b C d Set.univ ℙ₀ G ℓ θStar μStar G_M H_M ∧
      AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar ∧
      AssumptionRegII A b C d ℙ₀ f G ℓ θStar μStar ∧
      AssumptionRegIII A b C d ℙ₀ f G ℓ θStar μStar ∧
      (∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ) ∧
      projISVarTrace A b ℙ₀ (ℙ_IS μStar) G θStar < projISVarTrace A b ℙ₀ ℙ₀ G θStar ∧
      let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
      let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
      let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
      IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS μ_seq X_IS X_nom ∧
      AssumptionRegIV ℱ P A b C d ℙ₀ ℙ_IS f G ℓ α_seq X_IS X_nom θ₀ μ₀ θStar μStar ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (θ_seq n ω, μ_seq n ω)) atTop (𝓝 (θStar, μStar))) ∧
      (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
        activeFinset A b (θ_seq n ω) = activeFinset A b θStar ∧
        activeFinset C d (μ_seq n ω) = activeFinset C d μStar) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) •
          jointVec (ndaAvg (fun k ↦ θ_seq k ω) n - θStar)
            (ndaAvg (fun k ↦ μ_seq k ω) n - μStar))
        atTop id (fun _ ↦ P)
        (mvG 0 (blockDiagMatrix (sigmaGStarMatrix A b ℙ_IS f G ℓ θStar μStar)
          (sigmaHStarMatrix A b C d ℙ₀ G ℓ θStar μStar))) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) •
          activeProjector A b θStar (gradient f (ndaAvg (fun k ↦ θ_seq k ω) n)))
        atTop id (fun _ ↦ P)
        (mvG 0 (covM ((ℙ_IS μStar).map
          (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μStar θStar x))))) := by
  obtain ⟨hSO, hF, hIS, hRegI, hRegII, hRegIII, hmean, hvar_red⟩ :=
    tiltedBox_deterministic_assumptions
  obtain ⟨hG_m, hℓ_m⟩ := measurable_tiltedBoxStochGrad_and_ratio
  let α : ℝ := 1
  let γ : ℝ := 3 / 4
  have hα : 0 < α := zero_lt_one
  have hγ₁ : 1 / 2 < γ := by norm_num [γ]
  have hγ₂ : γ < 1 := by norm_num [γ]
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  let θ₀ : EucV 2 := 0
  let μ₀ : EucV 1 := 0
  have hθ₀ : θ₀ ∈ polyhedron tiltedBoxA tiltedBoxB :=
    mem_tiltedBoxTheta_iff.mpr ⟨by simp [θ₀], by simp [θ₀]⟩
  have hμ₀ : μ₀ ∈ polyhedron tiltedBoxC tiltedBoxD :=
    mem_tiltedBoxMu_iff.mpr (by simp [μ₀])
  let X_IS := boxXIS α_seq θ₀ μ₀
  let X_nom := boxXNom
  have hAdapt : IsAdaptiveISSampling boxFiltration boxMeasure tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure)
      (coupledNDAMu tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom :=
    isAdaptiveISSampling_box α_seq θ₀ μ₀
  have has_conv := (thm_as_conv hα hγ₁ hγ₂.le hθ₀ hμ₀ hSO hF hIS hRegI hG_m hℓ_m hmean hAdapt).1
  have hident := prop_fin_time_ident hα hγ₁ hγ₂.le hθ₀ hμ₀ hSO hF hIS hRegI hRegII hG_m hℓ_m
    hmean hAdapt
  have hact_θ := activeFinset_tiltedBoxThetaStar
  have hact_μ := activeFinset_tiltedBoxMuStar
  have hface_ev : ∀ᵐ ω ∂boxMeasure, ∃ N : ℕ, ∀ n ≥ N,
      coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀ n ω 0 = 1 ∧
      |coupledNDATheta tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀ n ω 1| < 1 := by
    have h0_mem : (0 : Fin 4) ∈ activeFinset tiltedBoxA tiltedBoxB tiltedBoxThetaStar := by
      rw [hact_θ.1]; exact Finset.mem_singleton_self 0
    have h2_mem : (2 : Fin 4) ∈ inactiveFinset tiltedBoxA tiltedBoxB tiltedBoxThetaStar := by
      rw [hact_θ.2]; decide
    have h3_mem : (3 : Fin 4) ∈ inactiveFinset tiltedBoxA tiltedBoxB tiltedBoxThetaStar := by
      rw [hact_θ.2]; decide
    exact hident.mono fun ω ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦
      tiltedBox_face_of_active_inactive
        ((hN n hn).1 0 h0_mem) ((hN n hn).2.1 2 h2_mem) ((hN n hn).2.1 3 h3_mem)⟩
  have hRegIV : AssumptionRegIV boxFiltration boxMeasure tiltedBoxA tiltedBoxB tiltedBoxC
      tiltedBoxD tiltedBoxNomMeasure (expTiltMeasure tiltedBoxNomMeasure) tiltedBoxObj
      tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) α_seq X_IS X_nom θ₀ μ₀
      tiltedBoxThetaStar tiltedBoxMuStar :=
    ⟨tiltedBox_condLindeberg hF hIS α_seq hθ₀ hμ₀,
      (assumptionRegIV_condVar_iff_decoupled hF hIS hG_m hℓ_m hmean hθ₀ hμ₀ hAdapt).mpr
        ⟨tiltedBox_condVar_G hSO hF hIS hmean α_seq hθ₀ hμ₀ hAdapt has_conv,
         tiltedBox_condVar_H hF hIS α_seq hθ₀ hμ₀ hAdapt has_conv hface_ev⟩⟩
  have hclt_joint := (thm_asymp_norm hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hRegI hRegII hRegIII hG_m
    hℓ_m hmean hAdapt hRegIV).1
  have hclt_cor := (cor_asymp_norm hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hRegI hRegII hRegIII hG_m
    hℓ_m (tiltedBoxNom_integrable_and_integral _).1 hmean hAdapt hRegIV).1
  exact ⟨BoxOmega, inferInstance, boxFiltration, boxMeasure, inferInstance,
    tiltedBoxA, tiltedBoxB, tiltedBoxC, tiltedBoxD,
    tiltedBoxNomMeasure, inferInstance, expTiltMeasure tiltedBoxNomMeasure, tiltedBoxObj,
    tiltedBoxStochGrad, expTiltRatio tiltedBoxNomMeasure,
    tiltedBoxThetaStar, θ₀, tiltedBoxMuStar, μ₀, 15, 600, α, γ, X_IS, X_nom,
    hα, hγ₁, hγ₂, hθ₀, hμ₀,
    ⟨0, by rw [hact_θ.1]; exact Finset.mem_singleton_self 0⟩,
    ⟨1, by rw [hact_θ.2]; decide⟩, nontrivial_activeNullspace_tiltedBoxThetaStar,
    ⟨0, by rw [hact_μ.1]; exact Finset.mem_singleton_self 0⟩,
    ⟨1, by rw [hact_μ.2]; exact Finset.mem_singleton_self 1⟩,
    hSO, hF, hIS, hRegI, hRegII, hRegIII, hmean, hvar_red,
    hAdapt, hRegIV, has_conv,
    hident.mono fun ω ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ⟨(hN n hn).2.2.1, (hN n hn).2.2.2.2.2.2.1⟩⟩,
    hclt_joint, hclt_cor⟩

end Papers.arxiv_2504_03560
