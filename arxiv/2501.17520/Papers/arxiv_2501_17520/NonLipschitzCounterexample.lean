module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.AsymptoticEfficiency

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Non-Lipschitz Plug-In Counterexample for Asymptotic Linearity (`arXiv:2501.17520`)

Counterexample (`nonLipschitz_mHat_not_asymptotically_linear_counterexample`) showing that in
Theorem `\label{th:asymp_eff}` / Appendix E (lines 1247–1255 of `arXiv:2501.17520`), Lipschitz
continuity of the true regression function `m`, all four regularity conditions A1–A4, rates B1–B3
with `√n / nCal(n) → 0`, and weak influence consistency B2 do not suffice for asymptotic linearity
of `sobolCpiEstimator` without additional control of `mHat - m` along `cpiSample` (such as uniform
Lipschitzness of `mHat` or `hmCpiRate`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section NonLipschitzCounterexample

private noncomputable abbrev nlE : Type := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev nlRedE : Type := EuclideanSpace ℝ {l : Fin 2 // l ≠ 0}

/-- Symmetric Rademacher distribution on `Bool`. -/
noncomputable def nlRad : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Product base measure `(nlRad × N(0, 1)) × N(0, 1)` for the non-Lipschitz counterexample. -/
noncomputable def nlBase : Measure ((Bool × ℝ) × ℝ) :=
  (nlRad.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)

/-- Embedding from `(Bool × ℝ) × ℝ` into `EuclideanSpace ℝ (Fin 2) × ℝ` mapping `Bool` to `±1`. -/
def nlMap (q : (Bool × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (WithLp.toLp 2 ![if q.1.1 then (1 : ℝ) else -1, q.1.2], q.2)

/-- Joint law of `(X, Y)` on `EuclideanSpace ℝ (Fin 2) × ℝ` with Rademacher `X₀`, Gaussian `X₁`,
and independent Gaussian `Y`. -/
noncomputable def nlJoint : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := nlBase.map nlMap

private abbrev sqL (a b : ℝ) : ℝ := (a - b) ^ 2

private lemma isProb_nlRad : IsProbabilityMeasure nlRad := by
  refine ⟨?_⟩
  rw [nlRad, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

private lemma isProb_nlBase : IsProbabilityMeasure nlBase := by
  have _ := isProb_nlRad; dsimp [nlBase]; infer_instance

private lemma measurable_ite_rad {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : Measurable f) : Measurable (fun a ↦ if f a then (1 : ℝ) else -1) :=
  (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp hf

private lemma measurable_nlMap : Measurable nlMap := by
  have hvec : Measurable (fun q : (Bool × ℝ) × ℝ ↦
      WithLp.toLp 2 ![if q.1.1 then (1 : ℝ) else -1, q.1.2]) := by
    have heq : (fun q : (Bool × ℝ) × ℝ ↦ WithLp.toLp 2 ![if q.1.1 then (1 : ℝ) else -1, q.1.2]) =
        fun q ↦ WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then (if q.1.1 then (1 : ℝ) else -1) else q.1.2 := by
      ext q i; fin_cases i <;> rfl
    rw [heq]
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using measurable_ite_rad measurable_fst.fst
    · simpa using measurable_fst.snd
  exact hvec.prodMk measurable_snd

private lemma isProb_nlJoint : IsProbabilityMeasure nlJoint :=
  ⟨by rw [nlJoint, Measure.map_apply measurable_nlMap .univ]; exact isProb_nlBase.measure_univ⟩

private lemma nlJoint_x0_ae : ∀ᵐ z : nlE × ℝ ∂nlJoint, |z.1 0| = 1 := by
  have h0 : Measurable (fun z : nlE × ℝ ↦ |z.1 0|) :=
    continuous_abs.measurable.comp ((measurable_eval_euclideanSpace 0).comp measurable_fst)
  have hm : MeasurableSet {z : nlE × ℝ | ¬ |z.1 0| = 1} := (h0 (measurableSet_singleton 1)).compl
  rw [nlJoint, ae_iff, Measure.map_apply measurable_nlMap hm]
  have hem : nlMap ⁻¹' {z : nlE × ℝ | ¬ |z.1 0| = 1} = ∅ := Set.eq_empty_of_forall_notMem fun q hq ↦
    hq <| by change |(nlMap q).1 0| = 1; dsimp [nlMap]; split_ifs <;> norm_num
  rw [hem, measure_empty]

private lemma nlJoint_x0_law :
    HasLaw (fun z : nlE × ℝ ↦ z.1 0)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) nlJoint := by
  have _ := isProb_nlRad; have _ := isProb_nlBase; have _ := isProb_nlJoint
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hg : Measurable g := measurable_of_countable _
  have hm : Measurable (fun z : nlE × ℝ ↦ z.1 0) :=
    (measurable_eval_euclideanSpace 0).comp measurable_fst
  have h1 : (nlBase.map Prod.fst).map Prod.fst = nlRad := by
    rw [nlBase, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod,
      measure_univ, one_smul]
  refine ⟨hm.aemeasurable, ?_⟩
  rw [nlJoint, Measure.map_map hm measurable_nlMap,
    show ((fun z : nlE × ℝ ↦ z.1 0) ∘ nlMap) = g ∘ (Prod.fst ∘ Prod.fst) from rfl,
    ← Measure.map_map hg (measurable_fst.comp measurable_fst),
    ← Measure.map_map measurable_fst measurable_fst, h1]
  ext s hs; rw [Measure.map_apply hg hs]
  simp only [nlRad, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hg hs), g]
  by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h2s : (-1 : ℝ) ∈ s <;> simp [Set.indicator, h1s, h2s]

private lemma nlJoint_x1_law :
    HasLaw (fun z : nlE × ℝ ↦ z.1 1) (gaussianReal 0 1) nlJoint := by
  have _ := isProb_nlRad; have _ := isProb_nlBase; have _ := isProb_nlJoint
  have hm : Measurable (fun z : nlE × ℝ ↦ z.1 1) :=
    (measurable_eval_euclideanSpace 1).comp measurable_fst
  refine ⟨hm.aemeasurable, ?_⟩
  rw [nlJoint, Measure.map_map hm measurable_nlMap,
    show ((fun z : nlE × ℝ ↦ z.1 1) ∘ nlMap) = Prod.snd ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_snd measurable_fst, nlBase, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

private lemma nlJoint_y_law : HasLaw (Prod.snd : nlE × ℝ → ℝ) (gaussianReal 0 1) nlJoint := by
  have _ := isProb_nlRad; have _ := isProb_nlBase; have _ := isProb_nlJoint
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  rw [nlJoint, Measure.map_map measurable_snd measurable_nlMap,
    show (Prod.snd ∘ nlMap) = Prod.snd from rfl, nlBase, Measure.map_snd_prod, measure_univ,
    one_smul]

private lemma nlJoint_indep_fst_snd :
    IndepFun (Prod.fst : nlE × ℝ → nlE) Prod.snd nlJoint := by
  have _ := isProb_nlRad; have _ := isProb_nlBase; have _ := isProb_nlJoint
  let f₁ : Bool × ℝ → nlE := fun p ↦ WithLp.toLp 2 ![if p.1 then (1 : ℝ) else -1, p.2]
  have hf₁ : Measurable f₁ := by
    have heq : f₁ = fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then (if p.1 then (1 : ℝ) else -1) else p.2 := by
      ext p i; fin_cases i <;> rfl
    rw [heq]
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using measurable_ite_rad measurable_fst
    · simpa using measurable_snd
  have hind : IndepFun (f₁ ∘ Prod.fst) (Prod.snd : (Bool × ℝ) × ℝ → ℝ) nlBase :=
    indepFun_prod hf₁ measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    nlJoint, Measure.map_map (measurable_fst.prodMk measurable_snd) measurable_nlMap,
    Measure.map_map measurable_fst measurable_nlMap,
    Measure.map_map measurable_snd measurable_nlMap]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp measurable_fst).aemeasurable
    measurable_snd.aemeasurable).mp hind

private lemma nlJoint_indep_x0_dropCoord :
    IndepFun (fun z : nlE × ℝ ↦ z.1 0) (fun z : nlE × ℝ ↦ dropCoord 0 z.1) nlJoint := by
  have _ := isProb_nlRad; have _ := isProb_nlBase; have _ := isProb_nlJoint
  have hm0 : Measurable (fun z : nlE × ℝ ↦ z.1 0) :=
    (measurable_eval_euclideanSpace 0).comp measurable_fst
  have hm1 : Measurable (fun z : nlE × ℝ ↦ dropCoord 0 z.1) :=
    (measurable_dropCoord 0).comp measurable_fst
  let g₀ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let g₁ : ℝ → nlRedE := fun r ↦ WithLp.toLp 2 fun _ ↦ r
  have hg₀ : Measurable g₀ := measurable_of_countable _
  have hg₁ : Measurable g₁ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  let f₀ : (Bool × ℝ) × ℝ → ℝ := fun q ↦ g₀ q.1.1
  let f₁ : (Bool × ℝ) × ℝ → nlRedE := fun q ↦ g₁ q.1.2
  have hmL : Measurable f₀ := hg₀.comp (measurable_fst.comp measurable_fst)
  have hmR : Measurable f₁ := hg₁.comp (measurable_snd.comp measurable_fst)
  have heq₀ : (fun z : nlE × ℝ ↦ z.1 0) ∘ nlMap = f₀ := rfl
  have heq₁ : (fun z : nlE × ℝ ↦ dropCoord 0 z.1) ∘ nlMap = f₁ := by
    ext q v; change (WithLp.toLp 2 ![if q.1.1 then (1 : ℝ) else -1, q.1.2]) v.1 = q.1.2
    rcases v with ⟨i, hi⟩; fin_cases i
    · exact (hi rfl).elim
    · rfl
  have hind₀ : IndepFun (g₀ ∘ Prod.fst) (g₁ ∘ Prod.snd) (nlRad.prod (gaussianReal 0 1)) :=
    indepFun_prod hg₀ hg₁
  have hmp : MeasurePreserving (Prod.fst : (Bool × ℝ) × ℝ → Bool × ℝ) nlBase
      (nlRad.prod (gaussianReal 0 1)) := ⟨measurable_fst, Measure.fst_prod⟩
  have hind : IndepFun f₀ f₁ nlBase := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable,
      show (fun ω : (Bool × ℝ) × ℝ ↦ (f₀ ω, f₁ ω)) =
        (fun p : Bool × ℝ ↦ ((g₀ ∘ Prod.fst) p, (g₁ ∘ Prod.snd) p)) ∘ Prod.fst from rfl,
      ← Measure.map_map ((hg₀.comp measurable_fst).prodMk (hg₁.comp measurable_snd)) measurable_fst,
      hmp.map_eq,
      show f₀ = (g₀ ∘ Prod.fst) ∘ Prod.fst from rfl,
      ← Measure.map_map (hg₀.comp measurable_fst) measurable_fst, hmp.map_eq,
      show f₁ = (g₁ ∘ Prod.snd) ∘ Prod.fst from rfl,
      ← Measure.map_map (hg₁.comp measurable_snd) measurable_fst, hmp.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hg₀.comp measurable_fst).aemeasurable
      (hg₁.comp measurable_snd).aemeasurable).mp hind₀
  rw [indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable, nlJoint,
    Measure.map_map (hm0.prodMk hm1) measurable_nlMap, Measure.map_map hm0 measurable_nlMap,
    Measure.map_map hm1 measurable_nlMap,
    show ((fun z : nlE × ℝ ↦ (z.1 0, dropCoord 0 z.1)) ∘ nlMap) =
      fun ω ↦ (((fun z : nlE × ℝ ↦ z.1 0) ∘ nlMap) ω,
        ((fun z : nlE × ℝ ↦ dropCoord 0 z.1) ∘ nlMap) ω) from rfl,
    heq₀, heq₁]
  exact (indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable).mp hind

private lemma nlJoint_x0_mean : ∫ z : nlE × ℝ, z.1 0 ∂nlJoint = 0 := by
  have _ := isProb_nlJoint
  rw [nlJoint_x0_law.integral_eq,
    integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by norm_num))
      (integrable_dirac (by simp) |>.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma gaussianReal_Icc_real_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Icc a b) := by
  have hne : gaussianReal 0 1 (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
    rw [gaussianReal_apply 0 one_ne_zero,
      lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)] at h0
    have hsup : volume.restrict (Set.Ioo a b) {x | gaussianPDF 0 1 x ≠ 0} = 0 := ae_iff.mp h0
    have hEq : {x : ℝ | gaussianPDF 0 1 x ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne'
    rw [hEq, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hsup
    linarith
  exact ENNReal.toReal_pos (fun h ↦ hne (measure_mono_null Set.Ioo_subset_Icc_self h))
    (measure_ne_top _ _)

private def nlM : nlE → ℝ := fun _ ↦ 0
private def nlMMinus : nlRedE → ℝ := fun _ ↦ 0
private def nlNu : nlRedE → ℝ := fun _ ↦ 0
private def nlNCal (n : ℕ) : ℕ := (n + 1) ^ 2

private noncomputable def nlMHat (n : ℕ) (x : nlE) : ℝ :=
  ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) * min (((n : ℝ) + 2) ^ 4 * (x 0 ^ 2 - 1) ^ 2) 1

private noncomputable def nlNuHat (n : ℕ) (u : nlRedE) : ℝ := (1 / ((n : ℝ) + 2)) * u ⟨1, by decide⟩

private lemma nlJoint_y_memLp2 : MemLp Prod.snd 2 nlJoint :=
  nlJoint_y_law.memLp (memLp_id_gaussianReal 2)

private lemma nlJoint_y_memLp4 : MemLp Prod.snd (4 : ℝ≥0) nlJoint :=
  nlJoint_y_law.memLp (memLp_id_gaussianReal (4 : ℝ≥0))

private lemma nlJoint_y_mean : ∫ z : nlE × ℝ, z.2 ∂nlJoint = 0 :=
  nlJoint_y_law.integral_eq.trans integral_id_gaussianReal

private lemma nlJoint_y_sq : ∫ z : nlE × ℝ, z.2 ^ 2 ∂nlJoint = 1 := by
  have _ := isProb_nlJoint
  rw [← variance_of_integral_eq_zero nlJoint_y_law.aemeasurable nlJoint_y_mean,
    nlJoint_y_law.variance_eq, variance_id_gaussianReal]
  simp

private lemma nlJoint_y_int4 : Integrable (fun z : nlE × ℝ ↦ (0 - z.2) ^ 4) nlJoint :=
  (nlJoint_y_memLp4.integrable_norm_rpow (by simp : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0)
    ENNReal.coe_ne_top).congr (.of_forall fun z ↦ by
    dsimp only; rw [zero_sub, ENNReal.coe_toReal,
      show ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      (by decide : Even 4).pow_abs, (by decide : Even 4).neg_pow])

private lemma nlJoint_x1_memLp2 : MemLp (fun z : nlE × ℝ ↦ z.1 1) 2 nlJoint :=
  nlJoint_x1_law.memLp (memLp_id_gaussianReal 2)

private lemma nlJoint_x1_mean : ∫ z : nlE × ℝ, z.1 1 ∂nlJoint = 0 :=
  nlJoint_x1_law.integral_eq.trans integral_id_gaussianReal

private lemma nlJoint_x1_sq : ∫ z : nlE × ℝ, z.1 1 ^ 2 ∂nlJoint = 1 := by
  have _ := isProb_nlJoint
  rw [← variance_of_integral_eq_zero nlJoint_x1_law.aemeasurable nlJoint_x1_mean,
    nlJoint_x1_law.variance_eq, variance_id_gaussianReal]
  simp

private lemma nlJoint_hInn : HasAdditiveInnovation nlJoint Prod.fst 0 nlNu :=
  ⟨measurable_const, by simpa [nlNu] using nlJoint_indep_x0_dropCoord,
    by simpa [nlNu] using nlJoint_x0_mean⟩

private lemma nlJoint_hCE :
    nlJoint[Prod.snd | MeasurableSpace.comap (fun z : nlE × ℝ ↦ id z.1) inferInstance] =ᵐ[nlJoint]
      fun _ ↦ 0 := by
  have _ := isProb_nlJoint
  exact HasAdditiveNoise.condExp_eq ⟨measurable_const, nlJoint_indep_fst_snd.symm.comp
    (by fun_prop : Measurable fun r : ℝ ↦ r - 0) measurable_id,
    by simpa using nlJoint_y_mean⟩ measurable_fst measurable_snd
      (nlJoint_y_memLp2.integrable one_le_two) (integrable_const _)

private lemma nlJoint_hRedCE :
    nlJoint[Prod.snd |
      MeasurableSpace.comap (fun z : nlE × ℝ ↦ dropCoord 0 z.1) inferInstance] =ᵐ[nlJoint]
      fun _ ↦ 0 := by
  have _ := isProb_nlJoint
  have hmSub_le : MeasurableSpace.comap (fun z : nlE × ℝ ↦ dropCoord 0 z.1) inferInstance ≤
      MeasurableSpace.comap (fun z : nlE × ℝ ↦ id z.1) inferInstance := by
    change MeasurableSpace.comap (dropCoord 0 ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_dropCoord 0).comap_le
  exact (condExp_condExp_of_le hmSub_le measurable_fst.comap_le).symm.trans
    ((condExp_congr_ae nlJoint_hCE).trans (EventuallyEq.of_eq
      (condExp_const (μ := nlJoint) ((measurable_dropCoord 0).comp measurable_fst).comap_le 0)))

private lemma nlMHat_nonneg (n : ℕ) (x : nlE) : 0 ≤ nlMHat n x := by
  dsimp [nlMHat]; positivity

private lemma nlMHat_le (n : ℕ) (x : nlE) : nlMHat n x ≤ ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) := by
  dsimp [nlMHat]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (mul_one _)

private lemma nlMHat_le_one (n : ℕ) (x : nlE) : nlMHat n x ≤ 1 :=
  (nlMHat_le n x).trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))

private lemma measurable_nlMHat (n : ℕ) : Measurable (nlMHat n) := by
  have h0 : Measurable (fun x : nlE ↦ x 0) := measurable_eval_euclideanSpace 0
  exact measurable_const.mul ((measurable_const.mul ((h0.pow_const 2
    |>.sub measurable_const).pow_const 2)).min measurable_const)

private lemma measurable_nlNuHat (n : ℕ) : Measurable (nlNuHat n) :=
  measurable_const.mul (measurable_eval_euclideanSpace _)

private lemma nlMHat_mem_factoring (n : ℕ) : nlMHat n ∈ FactoringL2Class nlJoint id := by
  have _ := isProb_nlJoint
  exact ⟨measurable_nlMHat n,
    MemLp.of_bound ((measurable_nlMHat n).comp measurable_fst).aestronglyMeasurable 1
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (nlMHat_nonneg n z.1)]
        exact nlMHat_le_one n z.1),
    nlMHat n, measurable_nlMHat n, rfl⟩

private lemma nlNCal_pos (n : ℕ) : 1 ≤ nlNCal n := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)

private lemma nlMHat_ae_zero (n : ℕ) : (fun z : nlE × ℝ ↦ nlMHat n z.1) =ᵐ[nlJoint] 0 :=
  nlJoint_x0_ae.mono fun z hz ↦ by
    dsimp [nlMHat]; rw [← sq_abs (z.1 0), hz]; simp

private lemma nlRed_le (n : ℕ) (xCal : Fin (nlNCal n) → nlE) (x : nlE) :
    0 ≤ sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) xCal x ∧
      sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) xCal x ≤ ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) := by
  have hn0 : (0 : ℝ) < nlNCal n := by exact_mod_cast nlNCal_pos n
  rw [sobolCpiReducedPred_def]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ nlMHat_nonneg n _), ?_⟩
  have hsum : ∑ k : Fin (nlNCal n), nlMHat n (cpiSample 0 (nlNuHat n) x (xCal k)) ≤
      (nlNCal n : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) :=
    (Finset.sum_le_sum fun k _ ↦ nlMHat_le n _).trans_eq (by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn0.ne'])

private lemma nlRed_mem_factoring (n : ℕ) (xCal : Fin (nlNCal n) → nlE) :
    sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) xCal ∈
      FactoringL2Class nlJoint (dropCoord 0) := by
  have _ := isProb_nlJoint
  have hEq := sobolCpiReducedPred_eq_comp_dropCoord 0 (nlMHat n) (nlNuHat n) xCal
  let g := fun u : nlRedE ↦ (1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlMHat n
    (reassembleCoord 0 u (nlNuHat n u + (xCal k 0 - nlNuHat n (dropCoord 0 (xCal k)))))
  have hgM : Measurable g := measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_nlMHat n).comp ((measurable_reassembleCoord 0).comp (measurable_id.prodMk
      (((measurable_nlNuHat n).add measurable_const)))))
  refine ⟨hEq ▸ hgM.comp (measurable_dropCoord 0), MemLp.of_bound
    ((measurable_sobolCpiReducedPred 0 (measurable_nlMHat n) (measurable_nlNuHat n)).comp
      (measurable_const.prodMk measurable_fst)).aestronglyMeasurable 1 (.of_forall fun z ↦ ?_),
    g, hgM, hEq⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (nlRed_le n xCal z.1).1]
  exact (nlRed_le n xCal z.1).2.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))

private lemma nl_hB1 :
    HasQuarterRootRate (calTestSampleP nlJoint nlNCal) (fun d ↦ l2PredDist nlJoint d 0)
      (fun n _ ↦ nlMHat n) nlM := by
  have _ := isProb_nlJoint
  intro ε hε
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have hd0 : l2PredDist nlJoint (fun x ↦ nlMHat n x - nlM x) 0 = 0 := by
    rw [l2PredDist_sub_zero, l2PredDist_def, l2PredSqDist_def]
    have hae : (fun z : nlE × ℝ ↦ (nlMHat n z.1 - nlM z.1) ^ 2) =ᵐ[nlJoint] fun _ ↦ 0 :=
      (nlMHat_ae_zero n).mono fun z hz ↦ by
        change nlMHat n z.1 = 0 at hz; dsimp [nlM]; rw [hz]; norm_num
    rw [integral_congr_ae hae, integral_zero, Real.sqrt_zero]
  have hem : {ω : calTestSampleΩ nlE nlNCal n | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      l2PredDist nlJoint (fun x ↦ nlMHat n x - nlM x) 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ by
      change ε ≤ _ at h; rw [hd0, mul_zero] at h; linarith
  rw [hem, measureReal_empty]

private lemma nl_hB2Full :
    HasWeakInfluenceConsistency (calTestSampleP nlJoint nlNCal) sqL nlJoint
      (fun n _ ↦ nlMHat n) nlM := by
  have _ := isProb_nlJoint
  have hExpEq (n : ℕ) : expectedLoss sqL (nlMHat n) nlJoint = expectedLoss sqL nlM nlJoint := by
    rw [expectedLoss_def, expectedLoss_def]
    exact integral_congr_ae ((nlMHat_ae_zero n).mono fun z hz ↦ by
      change nlMHat n z.1 = 0 at hz; dsimp [nlM, sqL]; rw [hz])
  have hInt1 (n : ℕ) : Integrable (fun z : nlE × ℝ ↦ sqL (nlMHat n z.1) z.2) nlJoint :=
    ((nlMHat_mem_factoring n).2.1.sub nlJoint_y_memLp2).integrable_sq
  have hInt0 : Integrable (fun z : nlE × ℝ ↦ sqL (nlM z.1) z.2) nlJoint :=
    nlJoint_y_memLp2.neg.integrable_sq.congr (.of_forall fun z ↦ by dsimp [nlM, sqL]; ring)
  refine ⟨fun n _ ↦ (memLp_const (0 : ℝ)).ae_eq ((nlMHat_ae_zero n).mono fun z hz ↦ by
    change nlMHat n z.1 = 0 at hz
    change (0 : ℝ) = lossInfluenceDiff sqL (nlMHat n) nlM nlJoint z
    rw [lossInfluenceDiff_def, lossGateauxDeriv_eq _ _ _ z (hInt1 n),
      lossGateauxDeriv_eq _ _ _ z hInt0, hExpEq n]
    dsimp [nlM, sqL]; rw [hz]; ring), fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ ?_⟩
  have hZ : ∫ z, lossInfluenceDiff sqL (nlMHat n) nlM nlJoint z ^ 2 ∂nlJoint = 0 := by
    refine integral_eq_zero_of_ae ((nlMHat_ae_zero n).mono fun z hz ↦ ?_)
    change nlMHat n z.1 = 0 at hz
    dsimp only
    rw [lossInfluenceDiff_def, lossGateauxDeriv_eq _ _ _ z (hInt1 n),
      lossGateauxDeriv_eq _ _ _ z hInt0, hExpEq n]
    dsimp [nlM, sqL]; rw [hz]; ring
  have hem : {ω : calTestSampleΩ nlE nlNCal n |
      ε ≤ ∫ z, lossInfluenceDiff sqL (nlMHat n) nlM nlJoint z ^ 2 ∂nlJoint} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ by change ε ≤ _ at h; rw [hZ] at h; linarith
  rw [hem, measureReal_empty]

private lemma nl_hB2Red :
    HasWeakInfluenceConsistency (calTestSampleP nlJoint nlNCal) sqL nlJoint (fun n ω ↦
      sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) ω.1) (fun x ↦ nlMMinus (dropCoord 0 x)) := by
  have _ := isProb_nlJoint
  have hProb := (calTestSample_laws nlJoint nlNCal).1
  refine hasWeakInfluenceConsistency_sq_of_tendsto_l4 (calTestSampleP nlJoint nlNCal)
    (fun n ω ↦ (nlRed_mem_factoring n ω.1).1) measurable_const nlJoint_y_memLp2
    (memLp_const _) nlJoint_y_int4
    (fun n ω ↦ (nlRed_mem_factoring n ω.1).2.1.sub (memLp_const _)) (fun n ω ↦ ?_) ?_
  · refine (MemLp.of_bound (((measurable_sobolCpiReducedPred 0 (measurable_nlMHat n)
        (measurable_nlNuHat n)).comp (measurable_const.prodMk measurable_fst) |>.sub
          measurable_const |>.pow_const 4).aestronglyMeasurable) 1
      (.of_forall fun z ↦ ?_)).integrable le_rfl
    have hb := nlRed_le n ω.1 z.1
    rw [Real.norm_eq_abs, abs_pow]
    have h1 : |sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) ω.1 z.1 - nlMMinus (dropCoord 0 z.1)|
        ≤ 1 := by
      dsimp [nlMMinus]; rw [sub_zero, abs_of_nonneg hb.1]
      exact hb.2.trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
    exact pow_le_one₀ (abs_nonneg _) h1
  · intro η hη
    have hLim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hLim.eventually (gt_mem_nhds hη)] with n hn
    have hem : {ω : calTestSampleΩ nlE nlNCal n |
        η ≤ ∫ z, (sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) ω.1 z.1 -
          nlMMinus (dropCoord 0 z.1)) ^ 4 ∂nlJoint} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have hd : (((n : ℝ) + 2) ^ (-(1 / 8 : ℝ))) ^ 4 = ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
        have hIntLe : (∫ z, (sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) ω.1 z.1 -
            nlMMinus (dropCoord 0 z.1)) ^ 4 ∂nlJoint) ≤ ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by
          refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            (integrable_const ((((n : ℝ) + 2) ^ (-(1 / 8 : ℝ))) ^ 4))
            (.of_forall fun z ↦ ?_)).trans_eq
              (by rw [integral_const, probReal_univ, one_smul, hd])
          dsimp [nlMMinus]; rw [sub_zero]
          exact pow_le_pow_left₀ (nlRed_le n ω.1 z.1).1 (nlRed_le n ω.1 z.1).2 4
        linarith [hω.trans hIntLe]
    rw [hem, measureReal_empty]

private lemma nl_hB3 :
    HasQuarterRootRate (calTestSampleP nlJoint nlNCal) (fun d ↦ l2PredDist nlJoint d 0)
      (fun n _ x ↦ nlNuHat n (dropCoord 0 x)) (fun x ↦ nlNu (dropCoord 0 x)) := by
  have _ := isProb_nlJoint
  have hQRate :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have hSub : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (1 / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        (fun _ ↦ by positivity) fun n ↦ ?_
      have hle : √(n : ℝ) ≤ (n : ℝ) + 2 := (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n + 2)).symm ▸
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq (by
        dsimp only [Function.comp_apply]; push_cast
        field_simp [(by positivity : ((n : ℝ) + 2) ≠ 0)]; ring)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSub).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [sqrt_mul_sq_eq_quarter_pow_sq, Real.sqrt_sq (by positivity)]
  intro ε hε; refine tendsto_const_nhds.congr' ?_
  filter_upwards [hQRate.eventually (gt_mem_nhds hε)] with n hn
  have hd : l2PredDist nlJoint (fun x ↦ nlNuHat n (dropCoord 0 x) - nlNu (dropCoord 0 x)) 0 =
      1 / ((n : ℝ) + 2) := by
    rw [l2PredDist_sub_zero, l2PredDist_def, l2PredSqDist_def,
      show (fun z : nlE × ℝ ↦ (nlNuHat n (dropCoord 0 z.1) - nlNu (dropCoord 0 z.1)) ^ 2) =
        fun z ↦ (1 / ((n : ℝ) + 2)) ^ 2 * z.1 1 ^ 2 by
          ext z; simp only [nlNuHat, nlNu, dropCoord_apply]; ring,
      integral_const_mul, nlJoint_x1_sq, mul_one, Real.sqrt_sq (by positivity)]
  have hem : {ω : calTestSampleΩ nlE nlNCal n | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) *
      l2PredDist nlJoint (fun x ↦ nlNuHat n (dropCoord 0 x) - nlNu (dropCoord 0 x)) 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ by change ε ≤ _ at h; rw [hd] at h; linarith
  rw [hem, measureReal_empty]

private lemma nl_hnCalRate : Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nlNCal n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity) fun n ↦ ?_
  have hle : √(n : ℝ) ≤ (n : ℝ) + 1 := (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n + 1)).symm ▸
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp [nlNCal]; push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma nl_hTSI : totalSobolIndex nlJoint Prod.fst Prod.snd 0 sqL nlM nlMMinus = 0 := by
  simp [totalSobolIndex_def, nlM, nlMMinus]

private noncomputable def nlP1 : ℝ := (gaussianReal 0 1).real (Set.Icc 1 2)
private noncomputable def nlP0 : ℝ := (gaussianReal 0 1).real (Set.Icc (-1 / 2) (1 / 2))

private noncomputable def nlIcal : nlE → ℝ :=
  Set.indicator {x : nlE | |x 0| = 1 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2} (fun _ ↦ 1)

private noncomputable def nlItest : nlE × ℝ → ℝ :=
  Set.indicator {z : nlE × ℝ | |z.1 0| = 1 ∧ z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} (fun _ ↦ 1)

private lemma nlP1_pos : 0 < nlP1 := gaussianReal_Icc_real_pos (by norm_num)
private lemma nlP0_pos : 0 < nlP0 := gaussianReal_Icc_real_pos (by norm_num)

private lemma nl_abs_x0_eq_one_measurableSet : MeasurableSet {x : nlE | |x 0| = 1} :=
  (isClosed_singleton.preimage
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))).measurableSet

private lemma measurable_nlIcal : Measurable nlIcal :=
  measurable_one.indicator <|
    nl_abs_x0_eq_one_measurableSet.inter ((measurable_eval_euclideanSpace 1) measurableSet_Icc)

private lemma measurable_nlItest : Measurable nlItest :=
  measurable_one.indicator <|
    (nl_abs_x0_eq_one_measurableSet.preimage measurable_fst).inter
      (((measurable_eval_euclideanSpace 1).comp measurable_fst) measurableSet_Icc)

private lemma nlIcal_props :
    let μX := nlJoint.map Prod.fst
    IsProbabilityMeasure μX ∧ (∫ x, nlIcal x ∂μX = nlP1) ∧
      MemLp (fun x ↦ nlIcal x - nlP1) 2 μX ∧ Integrable nlIcal μX ∧
      (∫ x, (nlIcal x - nlP1) ∂μX = 0) := by
  have _ := isProb_nlJoint
  let μX := nlJoint.map Prod.fst
  have hProbX : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩
  have hMean : ∫ x, nlIcal x ∂μX = nlP1 := by
    rw [integral_map measurable_fst.aemeasurable measurable_nlIcal.aestronglyMeasurable]
    have hae : (fun z : nlE × ℝ ↦ nlIcal z.1) =ᵐ[nlJoint]
        fun z ↦ (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) (z.1 1) :=
      nlJoint_x0_ae.mono fun z hz ↦ by
        dsimp only [nlIcal]
        by_cases h1 : z.1 1 ∈ Set.Icc (1 : ℝ) 2
        · have hm : z.1 ∈ {x : nlE | |x 0| = 1 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2} := ⟨hz, h1⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h1]
        · have hn : z.1 ∉ {x : nlE | |x 0| = 1 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2} := fun h ↦ h1 h.2
          rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem h1]
    have hiM : Measurable ((Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_one.indicator measurableSet_Icc
    rw [integral_congr_ae hae,
      ← integral_map nlJoint_x1_law.aemeasurable hiM.aestronglyMeasurable,
      nlJoint_x1_law.map_eq, integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul, mul_one]
    rfl
  have hL2 : MemLp (fun x ↦ nlIcal x - nlP1) 2 μX :=
    MemLp.of_bound (measurable_nlIcal.sub measurable_const).aestronglyMeasurable (1 + nlP1)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_sub (nlIcal x) nlP1).trans
          (add_le_add ?_ (by rw [abs_of_nonneg nlP1_pos.le]))
        dsimp only [nlIcal]
        by_cases hx : x ∈ {x : nlE | |x 0| = 1 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2}
        · rw [Set.indicator_of_mem hx, abs_one]
        · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one)
  have hInt : Integrable nlIcal μX :=
    (MemLp.of_bound measurable_nlIcal.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; dsimp only [nlIcal]
      by_cases hx : x ∈ {x : nlE | |x 0| = 1 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2}
      · rw [Set.indicator_of_mem hx, abs_one]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one)).integrable one_le_two
  have hZero : ∫ x, (nlIcal x - nlP1) ∂μX = 0 := by
    rw [integral_sub hInt (integrable_const _), hMean, integral_const, probReal_univ, one_smul,
      sub_self]
  exact ⟨hProbX, hMean, hL2, hInt, hZero⟩

private lemma nlItest_props :
    (∫ z, nlItest z ∂nlJoint = nlP0) ∧ MemLp (fun z ↦ nlItest z - nlP0) 2 nlJoint ∧
      Integrable nlItest nlJoint ∧ (∫ z, (nlItest z - nlP0) ∂nlJoint = 0) := by
  have _ := isProb_nlJoint
  have hMean : ∫ z, nlItest z ∂nlJoint = nlP0 := by
    have hae : nlItest =ᵐ[nlJoint]
        fun z ↦ (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) (z.1 1) :=
      nlJoint_x0_ae.mono fun z hz ↦ by
        dsimp only [nlItest]
        by_cases h1 : z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
        · have hm : z ∈ {z : nlE × ℝ | |z.1 0| = 1 ∧ z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} :=
            ⟨hz, h1⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h1]
        · have hn : z ∉ {z : nlE × ℝ | |z.1 0| = 1 ∧ z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} :=
            fun h ↦ h1 h.2
          rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem h1]
    have hiM : Measurable ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_one.indicator measurableSet_Icc
    rw [integral_congr_ae hae,
      ← integral_map nlJoint_x1_law.aemeasurable hiM.aestronglyMeasurable,
      nlJoint_x1_law.map_eq, integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul, mul_one]
    rfl
  have hL2 : MemLp (fun z ↦ nlItest z - nlP0) 2 nlJoint :=
    MemLp.of_bound (measurable_nlItest.sub measurable_const).aestronglyMeasurable (1 + nlP0)
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_sub (nlItest z) nlP0).trans
          (add_le_add ?_ (by rw [abs_of_nonneg nlP0_pos.le]))
        dsimp only [nlItest]
        by_cases hz : z ∈
            {z : nlE × ℝ | |z.1 0| = 1 ∧ z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
        · rw [Set.indicator_of_mem hz, abs_one]
        · rw [Set.indicator_of_notMem hz, abs_zero]; exact zero_le_one)
  have hInt : Integrable nlItest nlJoint :=
    (MemLp.of_bound measurable_nlItest.aestronglyMeasurable 1 (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [nlItest]
      by_cases hz : z ∈ {z : nlE × ℝ | |z.1 0| = 1 ∧ z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
      · rw [Set.indicator_of_mem hz, abs_one]
      · rw [Set.indicator_of_notMem hz, abs_zero]; exact zero_le_one)).integrable one_le_two
  have hZero : ∫ z, (nlItest z - nlP0) ∂nlJoint = 0 := by
    rw [integral_sub hInt (integrable_const _), hMean, integral_const, probReal_univ, one_smul,
      sub_self]
  exact ⟨hMean, hL2, hInt, hZero⟩

private lemma nl_hmRedVal {n : ℕ} (hn2 : 2 ≤ n) {x x' : nlE}
    (hx : |x 0| = 1 ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hx' : |x' 0| = 1 ∧ x' 1 ∈ Set.Icc (1 : ℝ) 2) :
    nlMHat n (cpiSample 0 (nlNuHat n) x x') = ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) := by
  let δ : ℝ := nlNuHat n (dropCoord 0 x) - nlNuHat n (dropCoord 0 x')
  have hδeq : δ = (x 1 - x' 1) / ((n : ℝ) + 2) := by
    simp only [δ, nlNuHat, dropCoord_apply]; ring
  have hdiff : x 1 - x' 1 ∈ Set.Icc (-5 / 2 : ℝ) (-1 / 2) :=
    ⟨by linarith [hx.2.1, hx'.2.2], by linarith [hx.2.2, hx'.2.1]⟩
  have hδ_neg : δ ≤ -(1 / (2 * ((n : ℝ) + 2))) :=
    (hδeq ▸ div_le_div_of_nonneg_right hdiff.2 (by positivity)).trans_eq (by field_simp)
  have hδ_abs_ge : 1 / (2 * ((n : ℝ) + 2)) ≤ |δ| := by
    have : δ < 0 := by linarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) by positivity]
    rw [abs_of_neg this]; linarith
  have hsq1 : x' 0 ^ 2 = 1 := by rw [← sq_abs (x' 0), hx'.1, one_pow]
  have hcpi : cpiSample 0 (nlNuHat n) x x' 0 = x' 0 + δ := by
    rw [cpiSample_apply_eq]; dsimp [δ]; ring
  have hpoly : cpiSample 0 (nlNuHat n) x x' 0 ^ 2 - 1 = 2 * x' 0 * δ + δ ^ 2 := by
    rw [hcpi]; linear_combination hsq1
  have hδ_abs_le : |δ| ≤ 1 := by
    have h1 : -(5 / (2 * ((n : ℝ) + 2))) ≤ δ :=
      (show -(5 / (2 * ((n : ℝ) + 2))) = (-5 / 2 : ℝ) / ((n : ℝ) + 2) by field_simp).symm ▸
        (div_le_div_of_nonneg_right hdiff.1 (by positivity)).trans_eq hδeq.symm
    have hle : |δ| ≤ 5 / (2 * ((n : ℝ) + 2)) :=
      abs_le.mpr ⟨h1, hδ_neg.trans (by
        have : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 2)) := by positivity
        have : (0 : ℝ) ≤ 5 / (2 * ((n : ℝ) + 2)) := by positivity
        linarith)⟩
    refine hle.trans ((div_le_one (by positivity)).mpr ?_)
    linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
  have hpoly_abs : |δ| ≤ |2 * x' 0 * δ + δ ^ 2| := by
    have hrev := abs_sub_abs_le_abs_sub (2 * x' 0 * δ) (-(δ ^ 2))
    rw [sub_neg_eq_add] at hrev
    have h2 : |2 * x' 0 * δ| = 2 * |δ| := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, hx'.1, mul_one]
    rw [h2, abs_neg, abs_pow, sq_abs] at hrev
    nlinarith [abs_nonneg δ, sq_abs δ, hδ_abs_le]
  have hsq_ge : 1 / (4 * ((n : ℝ) + 2) ^ 2) ≤ (cpiSample 0 (nlNuHat n) x x' 0 ^ 2 - 1) ^ 2 := by
    rw [hpoly, ← sq_abs (2 * x' 0 * δ + δ ^ 2)]
    have h1 := pow_le_pow_left₀ (by positivity) (hδ_abs_ge.trans hpoly_abs) 2
    rwa [div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  have hmin1 : 1 ≤ ((n : ℝ) + 2) ^ 4 * (cpiSample 0 (nlNuHat n) x x' 0 ^ 2 - 1) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ ((n : ℝ) + 2) ^ 4)
    have hid : ((n : ℝ) + 2) ^ 4 * (1 / (4 * ((n : ℝ) + 2) ^ 2)) = ((n : ℝ) + 2) ^ 2 / 4 := by
      field_simp [(by positivity : ((n : ℝ) + 2) ≠ 0)]
    rw [hid] at hmul
    have hn2r : (4 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    exact (by nlinarith : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 / 4).trans hmul
  dsimp [nlMHat]; rw [min_eq_right hmin1, mul_one]

private lemma nl_hIf0 (z : nlE × ℝ) :
    tsiInfluenceFunction sqL nlM (fun x ↦ nlMMinus (dropCoord 0 x)) nlJoint z = 0 := by
  have _ := isProb_nlJoint
  have hInt0 : Integrable (fun z : nlE × ℝ ↦ sqL 0 z.2) nlJoint :=
    nlJoint_y_memLp2.neg.integrable_sq.congr (.of_forall fun z ↦ by dsimp [sqL]; ring)
  rw [tsiInfluenceFunction_eq sqL nlM (fun x ↦ nlMMinus (dropCoord 0 x)) nlJoint z hInt0 hInt0]
  have hExp : expectedLoss sqL nlM nlJoint =
      expectedLoss sqL (fun x ↦ nlMMinus (dropCoord 0 x)) nlJoint := rfl
  rw [hExp, sub_self, sub_zero]
  simp [nlM, nlMMinus, sqL]

private noncomputable def nlGoodCal (n : ℕ) : Set (Fin (nlNCal n) → nlE) :=
  {a | nlP1 / 2 ≤ (1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlIcal (a k) ∧
    ∀ k : Fin (nlNCal n), |a k 0| = 1}

private noncomputable def nlGoodTest (n : ℕ) : Set (Fin n → nlE × ℝ) :=
  {b | nlP0 / 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, nlItest (b i) ∧
    ∀ i : Fin n, |(b i).1 0| = 1}

private noncomputable def nlCrossIntegrand (n : ℕ) (a : Fin (nlNCal n) → nlE)
    (z : nlE × ℝ) : ℝ :=
  2 * sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) a z.1 * z.2

private noncomputable def nlCross (n : ℕ) (a : Fin (nlNCal n) → nlE)
    (b : Fin n → nlE × ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, nlCrossIntegrand n a (b i)

private noncomputable def nlSmallCross (n : ℕ) (a : Fin (nlNCal n) → nlE) :
    Set (Fin n → nlE × ℝ) :=
  {b | √(n : ℝ) * |nlCross n a b| ≤ 4}

private noncomputable def nlGoodEvent (n : ℕ) : Set (calTestSampleΩ nlE nlNCal n) :=
  {ω | ω.1 ∈ nlGoodCal n ∧ ω.2 ∈ nlGoodTest n ∧ ω.2 ∈ nlSmallCross n ω.1}

private lemma measurableSet_nlGoodCal (n : ℕ) : MeasurableSet (nlGoodCal n) := by
  have hsumCalM : Measurable (fun a : Fin (nlNCal n) → nlE ↦
      (1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlIcal (a k)) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      measurable_nlIcal.comp (measurable_pi_apply k))
  have h1 : MeasurableSet {a : Fin (nlNCal n) → nlE |
      nlP1 / 2 ≤ (1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlIcal (a k)} :=
    measurableSet_le measurable_const hsumCalM
  have h2 : MeasurableSet {a : Fin (nlNCal n) → nlE |
      ∀ k : Fin (nlNCal n), |a k 0| = 1} := by
    rw [show {a : Fin (nlNCal n) → nlE | ∀ k : Fin (nlNCal n), |a k 0| = 1} =
        ⋂ k, Function.eval k ⁻¹' {x : nlE | |x 0| = 1} by ext a; simp]
    exact MeasurableSet.iInter fun k ↦
      nl_abs_x0_eq_one_measurableSet.preimage (measurable_pi_apply k)
  exact h1.inter h2

private lemma measurableSet_nlGoodTest (n : ℕ) : MeasurableSet (nlGoodTest n) := by
  have hsumTestM : Measurable (fun b : Fin n → nlE × ℝ ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, nlItest (b i)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      measurable_nlItest.comp (measurable_pi_apply i))
  have h1 : MeasurableSet {b : Fin n → nlE × ℝ |
      nlP0 / 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, nlItest (b i)} :=
    measurableSet_le measurable_const hsumTestM
  have h2 : MeasurableSet {b : Fin n → nlE × ℝ | ∀ i : Fin n, |(b i).1 0| = 1} := by
    rw [show {b : Fin n → nlE × ℝ | ∀ i : Fin n, |(b i).1 0| = 1} =
        ⋂ i, (Prod.fst ∘ Function.eval i) ⁻¹' {x : nlE | |x 0| = 1} by ext b; simp]
    exact MeasurableSet.iInter fun i ↦
      nl_abs_x0_eq_one_measurableSet.preimage (measurable_fst.comp (measurable_pi_apply i))
  exact h1.inter h2

private lemma measurableSet_nlGoodEvent (n : ℕ) : MeasurableSet (nlGoodEvent n) := by
  have hCrossM : Measurable (fun ω : calTestSampleΩ nlE nlNCal n ↦ nlCross n ω.1 ω.2) := by
    have hmR : Measurable (fun q : (Fin (nlNCal n) → nlE) × nlE ↦
        sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) q.1 q.2) :=
      measurable_sobolCpiReducedPred 0 (measurable_nlMHat n) (measurable_nlNuHat n)
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (measurable_const.mul (hmR.comp (measurable_fst.prodMk
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))).mul
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
  exact ((measurableSet_nlGoodCal n).preimage measurable_fst).inter
    (((measurableSet_nlGoodTest n).preimage measurable_snd).inter
      (measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp hCrossM))
        measurable_const))

private lemma nlGoodCal_prob (n : ℕ)
    (hM1 : Nat.ceil (4 * (∫ x, (nlIcal x - nlP1) ^ 2 ∂(nlJoint.map Prod.fst)) / (nlP1 / 2) ^ 2)
      ≤ nlNCal n) :
    (3 / 4 : ℝ≥0∞) ≤
      (Measure.pi fun _ : Fin (nlNCal n) ↦ nlJoint.map Prod.fst) (nlGoodCal n) := by
  have _ := isProb_nlJoint
  obtain ⟨hProbX, _, hIcalL2, _, hIcal0⟩ := nlIcal_props
  let μX := nlJoint.map Prod.fst
  let νC : Measure (Fin (nlNCal n) → nlE) := Measure.pi fun _ : Fin (nlNCal n) ↦ μX
  have hnCal1n : 1 ≤ nlNCal n := nlNCal_pos n
  have hnCal0 : (0 : ℝ) < nlNCal n := by exact_mod_cast hnCal1n
  let S₁ : Set (Fin (nlNCal n) → nlE) :=
    {a | nlP1 / 2 ≤ |(1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), (nlIcal (a k) - nlP1)|}
  let S₂ : Set (Fin (nlNCal n) → nlE) := ⋃ k : Fin (nlNCal n), {a | |a k 0| ≠ 1}
  have hSub : (nlGoodCal n)ᶜ ⊆ S₁ ∪ S₂ := by
    intro a ha
    by_cases h1 : ∀ k : Fin (nlNCal n), |a k 0| = 1
    · left; change nlP1 / 2 ≤ _
      have hlt : (1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlIcal (a k) < nlP1 / 2 :=
        lt_of_not_ge fun hge ↦ ha ⟨hge, h1⟩
      have heq : (1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), (nlIcal (a k) - nlP1) =
          ((1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlIcal (a k)) - nlP1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]; congr 1; field_simp [hnCal0.ne']
      rw [heq]; linarith [neg_le_abs (((1 / (nlNCal n : ℝ)) * ∑ k, nlIcal (a k)) - nlP1)]
    · right; push Not at h1; exact Set.mem_iUnion.mpr h1
  have hS₁ : νC S₁ ≤ ENNReal.ofReal (1 / 4) := by
    refine (meas_ge_avg_pi_le_div hnCal1n hIcalL2 hIcal0 (half_pos nlP1_pos)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hceil : 4 * (∫ x, (nlIcal x - nlP1) ^ 2 ∂μX) / (nlP1 / 2) ^ 2 ≤ (nlNCal n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hM1)
    have := nlP1_pos
    rw [div_le_iff₀ (by positivity)] at hceil ⊢; linarith
  have hS₂ : νC S₂ = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    have hmap := (measurePreserving_eval (fun _ : Fin (nlNCal n) ↦ μX) k).measure_preimage
      nl_abs_x0_eq_one_measurableSet.compl.nullMeasurableSet
    change νC (Function.eval k ⁻¹' {x : nlE | |x 0| = 1}ᶜ) = 0
    rw [hmap]; dsimp [μX]
    rw [Measure.map_apply measurable_fst nl_abs_x0_eq_one_measurableSet.compl]
    exact ae_iff.mp nlJoint_x0_ae
  have hCompl : νC.real (nlGoodCal n)ᶜ ≤ 1 / 4 := by
    have hle : νC (nlGoodCal n)ᶜ ≤ ENNReal.ofReal (1 / 4) :=
      (measure_mono hSub).trans
        ((measure_union_le S₁ S₂).trans (by rw [hS₂, add_zero]; exact hS₁))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hreal : 3 / 4 ≤ νC.real (nlGoodCal n) := by
    have hu := measureReal_le_add_of_subset νC (s := Set.univ)
      (a := nlGoodCal n) (b := (nlGoodCal n)ᶜ) fun x _ ↦ Classical.em (x ∈ nlGoodCal n)
    rw [probReal_univ] at hu; linarith
  calc (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal (νC.real (nlGoodCal n)) := ENNReal.ofReal_le_ofReal hreal
    _ = νC (nlGoodCal n) := ENNReal.ofReal_toReal (measure_ne_top νC _)

private lemma nlGoodTest_compl (n : ℕ) (hn1 : 1 ≤ n)
    (hM2 : Nat.ceil (8 * (∫ z, (nlItest z - nlP0) ^ 2 ∂nlJoint) / (nlP0 / 2) ^ 2) ≤ n) :
    (Measure.pi fun _ : Fin n ↦ nlJoint).real (nlGoodTest n)ᶜ ≤ 1 / 8 := by
  have _ := isProb_nlJoint
  obtain ⟨_, hItestL2, _, hItest0⟩ := nlItest_props
  let νT : Measure (Fin n → nlE × ℝ) := Measure.pi fun _ : Fin n ↦ nlJoint
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let T₁ : Set (Fin n → nlE × ℝ) :=
    {b | nlP0 / 2 ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (nlItest (b i) - nlP0)|}
  let T₂ : Set (Fin n → nlE × ℝ) := ⋃ i : Fin n, {b | |(b i).1 0| ≠ 1}
  have hSub : (nlGoodTest n)ᶜ ⊆ T₁ ∪ T₂ := by
    intro b hb
    by_cases h1 : ∀ i : Fin n, |(b i).1 0| = 1
    · left; change nlP0 / 2 ≤ _
      have hlt : (1 / (n : ℝ)) * ∑ i : Fin n, nlItest (b i) < nlP0 / 2 :=
        lt_of_not_ge fun hge ↦ hb ⟨hge, h1⟩
      have heq : (1 / (n : ℝ)) * ∑ i : Fin n, (nlItest (b i) - nlP0) =
          ((1 / (n : ℝ)) * ∑ i : Fin n, nlItest (b i)) - nlP0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]; congr 1; field_simp [hn0.ne']
      rw [heq]; linarith [neg_le_abs (((1 / (n : ℝ)) * ∑ i, nlItest (b i)) - nlP0)]
    · right; push Not at h1; exact Set.mem_iUnion.mpr h1
  have hT₁ : νT T₁ ≤ ENNReal.ofReal (1 / 8) := by
    refine (meas_ge_avg_pi_le_div hn1 hItestL2 hItest0 (half_pos nlP0_pos)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hceil : 8 * (∫ z, (nlItest z - nlP0) ^ 2 ∂nlJoint) / (nlP0 / 2) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hM2)
    have := nlP0_pos
    rw [div_le_iff₀ (by positivity)] at hceil ⊢; linarith
  have hT₂ : νT T₂ = 0 := by
    have hs := nl_abs_x0_eq_one_measurableSet.preimage
      (measurable_fst : Measurable (Prod.fst : nlE × ℝ → nlE))
    refine measure_iUnion_null fun i ↦ ?_
    have hmap := (measurePreserving_eval (fun _ : Fin n ↦ nlJoint) i).measure_preimage
      hs.compl.nullMeasurableSet
    change νT (Function.eval i ⁻¹' (Prod.fst ⁻¹' {x : nlE | |x 0| = 1})ᶜ) = 0
    rw [hmap]; exact ae_iff.mp nlJoint_x0_ae
  have hle : νT (nlGoodTest n)ᶜ ≤ ENNReal.ofReal (1 / 8) :=
    (measure_mono hSub).trans
      ((measure_union_le T₁ T₂).trans (by rw [hT₂, add_zero]; exact hT₁))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

private lemma nl_smallCross_compl_of_bound (n : ℕ) (hn1 : 1 ≤ n) (f : nlE → ℝ)
    (hfM : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ nlJoint).real
      {b | 4 / √(n : ℝ) ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (2 * f (b i).1 * (b i).2)|} ≤
      1 / 4 := by
  have _ := isProb_nlJoint
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let g : nlE × ℝ → ℝ := fun z ↦ 2 * f z.1 * z.2
  have hgM : Measurable g := (measurable_const.mul (hfM.comp measurable_fst)).mul measurable_snd
  have hgL2 : MemLp g 2 nlJoint :=
    (nlJoint_y_memLp2.const_mul 2).mono hgM.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        change |2 * f z.1 * z.2| ≤ |2 * z.2|
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (hf0 z.1)]
        nlinarith [hf1 z.1, abs_nonneg z.2])
  have hgMean : ∫ z, g z ∂nlJoint = 0 := by
    have hInd : IndepFun (fun z : nlE × ℝ ↦ 2 * f z.1) Prod.snd nlJoint :=
      nlJoint_indep_fst_snd.comp (measurable_const.mul hfM) measurable_id
    have heq : g = fun z ↦ (2 * f z.1) * z.2 := rfl
    rw [heq, hInd.integral_fun_mul_eq_mul_integral
        (measurable_const.mul (hfM.comp measurable_fst)).aestronglyMeasurable
        measurable_snd.aestronglyMeasurable,
      nlJoint_y_mean, mul_zero]
  have hgSqLe : ∫ z, g z ^ 2 ∂nlJoint ≤ 4 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      (nlJoint_y_memLp2.integrable_sq.const_mul 4) (.of_forall fun z ↦ ?_)).trans_eq
        (by rw [integral_const_mul, nlJoint_y_sq, mul_one])
    have hfsq : f z.1 ^ 2 ≤ 1 := by nlinarith [hf0 z.1, hf1 z.1]
    have hsq : g z ^ 2 = 4 * f z.1 ^ 2 * z.2 ^ 2 := by dsimp [g]; ring
    rw [hsq]; nlinarith [sq_nonneg z.2]
  have hTail := meas_ge_avg_pi_le_div hn1 hgL2 hgMean (show 0 < 4 / √(n : ℝ) by positivity)
  have hBnd : (∫ z, g z ^ 2 ∂nlJoint) / ((n : ℝ) * (4 / √(n : ℝ)) ^ 2) ≤ 1 / 4 := by
    have hden : (n : ℝ) * (4 / √(n : ℝ)) ^ 2 = 16 := by
      rw [div_pow, Real.sq_sqrt hn0.le]; field_simp [hn0.ne']; norm_num
    rw [hden]; linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hTail.trans (ENNReal.ofReal_le_ofReal hBnd))).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))

private lemma nlSmallCross_compl (n : ℕ) (hn1 : 1 ≤ n) (a : Fin (nlNCal n) → nlE) :
    (Measure.pi fun _ : Fin n ↦ nlJoint).real (nlSmallCross n a)ᶜ ≤ 1 / 4 := by
  have _ := isProb_nlJoint
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsub : (nlSmallCross n a)ᶜ ⊆
      {b | 4 / √(n : ℝ) ≤ |(1 / (n : ℝ)) * ∑ i : Fin n,
        (2 * sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) a (b i).1 * (b i).2)|} := by
    intro b hb
    rw [Set.mem_compl_iff, nlSmallCross, Set.mem_ofPred_eq, not_le] at hb
    dsimp only [nlCross, nlCrossIntegrand] at hb
    rw [Set.mem_ofPred_eq, div_le_iff₀' (Real.sqrt_pos.mpr hn0)]
    exact hb.le
  have hfM : Measurable (sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) a) := by
    rw [funext (sobolCpiReducedPred_def 0 (nlMHat n) (nlNuHat n) a)]
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_nlMHat n).comp ?_)
    exact (measurable_cpiSample 0 (measurable_nlNuHat n)).comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : nlE ↦ a k))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact nl_smallCross_compl_of_bound n hn1 (sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n) a) hfM
    (fun x ↦ (nlRed_le n a x).1)
    (fun x ↦ (nlRed_le n a x).2.trans (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)))

private lemma nlGoodEvent_prob (n : ℕ) (hn1 : 1 ≤ n)
    (hM1 : Nat.ceil (4 * (∫ x, (nlIcal x - nlP1) ^ 2 ∂(nlJoint.map Prod.fst)) / (nlP1 / 2) ^ 2)
      ≤ nlNCal n)
    (hM2 : Nat.ceil (8 * (∫ z, (nlItest z - nlP0) ^ 2 ∂nlJoint) / (nlP0 / 2) ^ 2) ≤ n) :
    (3 / 8 : ℝ) ≤ (calTestSampleP nlJoint nlNCal n).real (nlGoodEvent n) := by
  have _ := isProb_nlJoint
  have _ := (calTestSample_laws nlJoint nlNCal).1 n
  let μX := nlJoint.map Prod.fst
  have _ : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply measurable_fst .univ]; exact measure_univ⟩
  let νC : Measure (Fin (nlNCal n) → nlE) := Measure.pi fun _ : Fin (nlNCal n) ↦ μX
  let νT : Measure (Fin n → nlE × ℝ) := Measure.pi fun _ : Fin n ↦ nlJoint
  have hGoodCalM := measurableSet_nlGoodCal n
  have hGoodCalProb := nlGoodCal_prob n hM1
  have hGoodTestC := nlGoodTest_compl n hn1 hM2
  have hSetLower : (3 / 8 : ℝ≥0∞) ≤ (calTestSampleP nlJoint nlNCal n) (nlGoodEvent n) := by
    rw [calTestSampleP_def]
    change (3 / 8 : ℝ≥0∞) ≤ (νC.prod νT) (nlGoodEvent n)
    rw [Measure.prod_apply (measurableSet_nlGoodEvent n)]
    refine le_trans ?_
      (setLIntegral_le_lintegral (nlGoodCal n) fun a ↦ νT (Prod.mk a ⁻¹' nlGoodEvent n))
    have hSlice (a : Fin (nlNCal n) → nlE) (ha : a ∈ nlGoodCal n) :
        (1 / 2 : ℝ≥0∞) ≤ νT (Prod.mk a ⁻¹' nlGoodEvent n) := by
      have hGT : (1 / 2 : ℝ) ≤ νT.real (nlGoodTest n ∩ nlSmallCross n a) := by
        have hu := measureReal_le_add_of_subset νT (s := Set.univ)
          (a := nlGoodTest n ∩ nlSmallCross n a)
          (b := (nlGoodTest n)ᶜ ∪ (nlSmallCross n a)ᶜ) fun b _ ↦ by
          by_cases h1 : b ∈ nlGoodTest n <;> by_cases h2 : b ∈ nlSmallCross n a
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inl h1)
        have hu2 := measureReal_union_le (μ := νT) (nlGoodTest n)ᶜ (nlSmallCross n a)ᶜ
        rw [probReal_univ] at hu
        linarith [hGoodTestC, nlSmallCross_compl n hn1 a]
      have hhalf : (1 / 2 : ℝ≥0∞) ≤ νT (nlGoodTest n ∩ nlSmallCross n a) :=
        calc (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          _ ≤ ENNReal.ofReal (νT.real (nlGoodTest n ∩ nlSmallCross n a)) :=
            ENNReal.ofReal_le_ofReal hGT
          _ = νT (nlGoodTest n ∩ nlSmallCross n a) := ENNReal.ofReal_toReal (measure_ne_top νT _)
      exact hhalf.trans (measure_mono fun b hb ↦ ⟨ha, hb.1, hb.2⟩)
    have h38eq : (3 / 8 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) := by
      have h1 : (3 / 8 : ℝ≥0∞) = ENNReal.ofReal (3 / 8) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h3 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      rw [h1, h2, h3, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    calc (3 / 8 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) := h38eq
      _ ≤ (1 / 2 : ℝ≥0∞) * νC (nlGoodCal n) := by gcongr
      _ = ∫⁻ _ in nlGoodCal n, (1 / 2 : ℝ≥0∞) ∂νC := (setLIntegral_const (nlGoodCal n) _).symm
      _ ≤ ∫⁻ a in nlGoodCal n, νT (Prod.mk a ⁻¹' nlGoodEvent n) ∂νC :=
        setLIntegral_mono' hGoodCalM hSlice
  have h38 : (3 / 8 : ℝ) = (3 / 8 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_div]; norm_num
  exact h38 ▸ ENNReal.toReal_mono (measure_ne_top _ _) hSetLower

private lemma nlGoodEvent_sub (n : ℕ) (hn2 : 2 ≤ n)
    (hM3 : (Nat.ceil (5 / ((nlP0 / 2) * (nlP1 / 2) ^ 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ)))) + 1) ^ 4 ≤ n) :
    nlGoodEvent n ⊆ {ω : calTestSampleΩ nlE nlNCal n | 1 ≤ √(n : ℝ) *
      |sobolCpiEstimator 0 sqL (nlMHat n) (nlNuHat n) (fun i ↦ (ω.2 i).1)
          (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2) -
        totalSobolIndex nlJoint Prod.fst Prod.snd 0 sqL nlM nlMMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction sqL nlM (fun x ↦ nlMMinus (dropCoord 0 x)) nlJoint (ω.2 i)|} := by
  intro ω ⟨hCal, hTest, hCrossB⟩
  let c₀ : ℝ := (nlP0 / 2) * (nlP1 / 2) ^ 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hc₀ : 0 < c₀ := by have := nlP0_pos; have := nlP1_pos; positivity
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let fRed : (Fin (nlNCal n) → nlE) → nlE → ℝ := sobolCpiReducedPred 0 (nlMHat n) (nlNuHat n)
  change (1 : ℝ) ≤ _
  rw [nl_hTSI]; simp_rw [nl_hIf0]; simp only [Finset.sum_const_zero, mul_zero, sub_zero]
  have hfRed_ge {x : nlE} (hx : |x 0| = 1 ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      (nlP1 / 2) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) ≤ fRed ω.1 x := by
    have hterm (k : Fin (nlNCal n)) :
        nlIcal (ω.1 k) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) ≤
          nlMHat n (cpiSample 0 (nlNuHat n) x (ω.1 k)) := by
      by_cases hk : ω.1 k ∈ {x' : nlE | |x' 0| = 1 ∧ x' 1 ∈ Set.Icc (1 : ℝ) 2}
      · simp only [nlIcal, Set.indicator_of_mem hk, one_mul]
        exact (nl_hmRedVal hn2 hx hk).ge
      · simp only [nlIcal, Set.indicator_of_notMem hk, zero_mul]
        exact nlMHat_nonneg n _
    calc (nlP1 / 2) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ))
        ≤ ((1 / (nlNCal n : ℝ)) * ∑ k : Fin (nlNCal n), nlIcal (ω.1 k)) *
            ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) := by
          have := nlMHat_nonneg n (0 : nlE)
          gcongr; exact hCal.1
      _ = (1 / (nlNCal n : ℝ)) *
            ∑ k : Fin (nlNCal n), nlIcal (ω.1 k) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ (1 / (nlNCal n : ℝ)) *
            ∑ k : Fin (nlNCal n), nlMHat n (cpiSample 0 (nlNuHat n) x (ω.1 k)) := by
          gcongr with k; exact hterm k
      _ = fRed ω.1 x := by rw [← sobolCpiReducedPred_def]
  have hSqSum : (nlP0 / 2) * (nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, fRed ω.1 (ω.2 i).1 ^ 2 := by
    have hrpow : (((n : ℝ) + 2) ^ (-(1 / 8 : ℝ))) ^ 2 = ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hterm (i : Fin n) :
        nlItest (ω.2 i) * ((nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))) ≤
          fRed ω.1 (ω.2 i).1 ^ 2 := by
      by_cases hi : ω.2 i ∈
          {z : nlE × ℝ | |z.1 0| = 1 ∧ z.1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
      · simp only [nlItest, Set.indicator_of_mem hi, one_mul]
        have hf := hfRed_ge hi
        have hf0 : 0 ≤ (nlP1 / 2) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) := by
          have := nlP1_pos; positivity
        exact (by rw [mul_pow, hrpow] :
          (nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) =
            ((nlP1 / 2) * ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ))) ^ 2) ▸
          pow_le_pow_left₀ hf0 hf 2
      · simp only [nlItest, Set.indicator_of_notMem hi, zero_mul]; exact sq_nonneg _
    calc (nlP0 / 2) * (nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))
        ≤ ((1 / (n : ℝ)) * ∑ i : Fin n, nlItest (ω.2 i)) *
            ((nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))) := by
          rw [mul_assoc]; gcongr; exact hTest.1
      _ = (1 / (n : ℝ)) * ∑ i : Fin n,
            nlItest (ω.2 i) * ((nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))) := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, fRed ω.1 (ω.2 i).1 ^ 2 := by
          gcongr with i; exact hterm i
  have hmHatZero (i : Fin n) : nlMHat n (ω.2 i).1 = 0 := by
    dsimp [nlMHat]; rw [← sq_abs ((ω.2 i).1 0), hTest.2 i]; simp
  have hEstEq : sobolCpiEstimator 0 sqL (nlMHat n) (nlNuHat n) (fun i ↦ (ω.2 i).1)
        (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2) =
      (1 / (n : ℝ)) * ∑ i : Fin n, fRed ω.1 (ω.2 i).1 ^ 2 - nlCross n ω.1 ω.2 := by
    rw [sobolCpiEstimator_const_cal_eq]
    dsimp [fRed, nlCross, nlCrossIntegrand, sqL]
    simp_rw [hmHatZero]
    simp only [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hCrossAbs : √(n : ℝ) * nlCross n ω.1 ω.2 ≤ 4 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans hCrossB
  have hNAdd : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      √(n : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) := by
    have hle2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    have hr1 : (2 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hr1
    have hsr : √(n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; norm_num
    calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
        = √(n : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [← hsr]; ring
      _ ≤ √(n : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg _)
  have hC0Ge5 : 5 ≤ c₀ * (n : ℝ) ^ (1 / 4 : ℝ) := by
    let M₃ : ℕ := Nat.ceil (5 / c₀) + 1
    have hpow4 : (M₃ : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hM3
    have hr4 := Real.rpow_le_rpow (by positivity) hpow4 (by positivity : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (M₃ : ℝ) 4, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr4
    have hM3' : 5 / c₀ ≤ (M₃ : ℝ) :=
      (Nat.le_ceil (5 / c₀)).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀' hc₀).mp (hM3'.trans hr4)
  have hEstGe1 : 1 ≤ √(n : ℝ) * sobolCpiEstimator 0 sqL (nlMHat n) (nlNuHat n)
      (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2) := by
    rw [hEstEq, mul_sub]
    have hMain : c₀ * (n : ℝ) ^ (1 / 4 : ℝ) ≤
        √(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, fRed ω.1 (ω.2 i).1 ^ 2) := by
      calc c₀ * (n : ℝ) ^ (1 / 4 : ℝ)
          = ((nlP0 / 2) * (nlP1 / 2) ^ 2) *
              ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) := by dsimp [c₀]; ring
        _ ≤ ((nlP0 / 2) * (nlP1 / 2) ^ 2) * (√(n : ℝ) * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))) := by
          have := nlP0_pos; have := nlP1_pos; exact mul_le_mul_of_nonneg_left hNAdd (by positivity)
        _ = √(n : ℝ) * ((nlP0 / 2) * (nlP1 / 2) ^ 2 * ((n : ℝ) + 2) ^ (-(1 / 4 : ℝ))) := by ring
        _ ≤ √(n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, fRed ω.1 (ω.2 i).1 ^ 2) :=
          mul_le_mul_of_nonneg_left hSqSum (Real.sqrt_nonneg _)
    linarith
  exact hEstGe1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))

private lemma nl_hNotLin :
    ¬ ∀ ε > 0, Tendsto (fun n : ℕ ↦ (calTestSampleP nlJoint nlNCal n).real
      {ω | ε ≤ √(n : ℝ) * |sobolCpiEstimator 0 sqL (nlMHat n) (nlNuHat n)
          (fun i ↦ (ω.2 i).1) (fun _ k ↦ ω.1 k) (fun i ↦ (ω.2 i).2) -
        totalSobolIndex nlJoint Prod.fst Prod.snd 0 sqL nlM nlMMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
          tsiInfluenceFunction sqL nlM (fun x ↦ nlMMinus (dropCoord 0 x)) nlJoint (ω.2 i)|})
      atTop (𝓝 0) := fun hLin ↦ by
  have _ := isProb_nlJoint
  have _ := (calTestSample_laws nlJoint nlNCal).1
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hLin 1 one_pos).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let M₁ : ℕ :=
    Nat.ceil (4 * (∫ x, (nlIcal x - nlP1) ^ 2 ∂(nlJoint.map Prod.fst)) / (nlP1 / 2) ^ 2)
  let M₂ : ℕ := Nat.ceil (8 * (∫ z, (nlItest z - nlP0) ^ 2 ∂nlJoint) / (nlP0 / 2) ^ 2)
  let M₃ : ℕ := Nat.ceil (5 / ((nlP0 / 2) * (nlP1 / 2) ^ 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ)))) + 1
  let n : ℕ := max (max N 2) (max (max M₁ M₂) (M₃ ^ 4))
  have hnN : N ≤ n := (le_max_left N 2).trans (le_max_left _ _)
  have hn2 : 2 ≤ n := (le_max_right N 2).trans (le_max_left _ _)
  have hm1 : M₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hnM₁ : M₁ ≤ nlNCal n := hm1.trans (by dsimp [nlNCal]; nlinarith)
  have hnM₂ : M₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hnM₃ : M₃ ^ 4 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hProb := nlGoodEvent_prob n (by omega) hnM₁ hnM₂
  have hBad : (calTestSampleP nlJoint nlNCal n).real (nlGoodEvent n) < 1 / 4 :=
    (measureReal_mono (nlGoodEvent_sub n hn2 hnM₃)).trans_lt (hN n hnN)
  linarith

/-- Counterexample showing that without uniform Lipschitzness of `mHat` (or explicit `L²` control
of `mHat - m` along `cpiSample`), Theorem `\label{th:asymp_eff}` / Appendix E fails: for
independent `X₀ ~ Rademacher({-1, 1})`, `X₁ ~ N(0, 1)`, `Y ~ N(0, 1)`, true `m = mMinus = 0`,
`nCal n = (n + 1)^2`, and `mHat n x = (n + 2)^(-1/8) * min ((n + 2)^4 * (x₀^2 - 1)^2) 1`, all
hypotheses A1–A4, B1 (`L²` error `= 0` a.s.), B2Full, B2Red, B3, `hmLip`, and `hnCalRate` hold,
yet `√n * sobolCpiEstimator` diverges to `+∞` with positive probability and asymptotic linearity
fails. -/
theorem nonLipschitz_mHat_not_asymptotically_linear_counterexample :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := nlJoint
    let sqL : ℝ → ℝ → ℝ := fun a b ↦ (a - b) ^ 2
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 0
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ := fun _ ↦ 0
    let nCal : ℕ → ℕ := fun n ↦ (n + 1) ^ 2
    let mHat : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦
      ((n : ℝ) + 2) ^ (-(1 / 8 : ℝ)) * min (((n : ℝ) + 2) ^ 4 * (x 0 ^ 2 - 1) ^ 2) 1
    let νHat : ℕ → EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun n u ↦ (1 / ((n : ℝ) + 2)) * u ⟨1, by decide⟩
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n))
      (XCal : ∀ n, Fin (nCal n) → Ω n → EuclideanSpace ℝ (Fin 2))
      (ZTest : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin 2) × ℝ),
      IsProbabilityMeasure P₀ ∧ HasAdditiveInnovation P₀ Prod.fst 0 ν ∧ LipschitzWith 0 m ∧
      m ∈ FactoringL2Class P₀ id ∧
      (∀ n, mHat n ∈ FactoringL2Class P₀ id) ∧
      (∀ n (xCal : Fin (nCal n) → EuclideanSpace ℝ (Fin 2)),
        sobolCpiReducedPred 0 (mHat n) (νHat n) xCal ∈ FactoringL2Class P₀ (dropCoord 0)) ∧
      (∀ n k, HasLaw (XCal n k) (P₀.map Prod.fst) (P n)) ∧ (∀ n, iIndepFun (XCal n) (P n)) ∧
      (∀ n i, HasLaw (ZTest n i) P₀ (P n)) ∧ (∀ n, iIndepFun (ZTest n) (P n)) ∧
      (∀ n, IndepFun (fun ω k ↦ XCal n k ω) (fun ω i ↦ ZTest n i ω) (P n)) ∧
      (HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ id) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m ∧
        HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ id) (BoundedDensityClass P₀) P₀
          (fun d ↦ l2PredDist P₀ d 0) m) ∧
      (HasSecondOrderLossOptimality sqL (FactoringL2Class P₀ (dropCoord 0)) P₀
          (fun d ↦ l2PredDist P₀ d 0) (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasUniformLossGateauxDiff sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasLipschitzRiskMinimizer sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x)) ∧
        HasContinuousLossGateauxDeriv sqL (FactoringL2Class P₀ (dropCoord 0))
          (BoundedDensityClass P₀) P₀ (fun d ↦ l2PredDist P₀ d 0)
          (fun x ↦ mMinus (dropCoord 0 x))) ∧
      HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0) (fun n _ ↦ mHat n) m ∧
      HasWeakInfluenceConsistency P sqL P₀ (fun n _ ↦ mHat n) m ∧
      HasWeakInfluenceConsistency P sqL P₀ (fun n ω ↦
        sobolCpiReducedPred 0 (mHat n) (νHat n) (fun k ↦ XCal n k ω))
        (fun x ↦ mMinus (dropCoord 0 x)) ∧
      HasQuarterRootRate P (fun d ↦ l2PredDist P₀ d 0)
        (fun n _ x ↦ νHat n (dropCoord 0 x)) (fun x ↦ ν (dropCoord 0 x)) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) / (nCal n : ℝ)) atTop (𝓝 0) ∧
      totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus = 0 ∧
      ¬ ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ √(n : ℝ) *
        |sobolCpiEstimator 0 sqL (mHat n) (νHat n) (fun i ↦ (ZTest n i ω).1)
            (fun _ k ↦ XCal n k ω) (fun i ↦ (ZTest n i ω).2) -
          totalSobolIndex P₀ Prod.fst Prod.snd 0 sqL m mMinus - (1 / (n : ℝ)) * ∑ i : Fin n,
            tsiInfluenceFunction sqL m (fun x ↦ mMinus (dropCoord 0 x)) P₀ (ZTest n i ω)|})
        atTop (𝓝 0) := by
  intro P₀ sqL m mMinus ν nCal mHat νHat
  have _ := isProb_nlJoint
  have hmFac : nlM ∈ FactoringL2Class nlJoint id :=
    ⟨measurable_const, memLp_const _, nlM, measurable_const, rfl⟩
  have hmRedFac :
      (fun x : nlE ↦ nlMMinus (dropCoord 0 x)) ∈ FactoringL2Class nlJoint (dropCoord 0) :=
    ⟨measurable_const, memLp_const _, nlMMinus, measurable_const, rfl⟩
  have hRegFull := quadraticLoss_regularity_of_condExp measurable_id hmFac nlJoint_y_memLp2
    nlJoint_hCE
  have hRegRed := quadraticLoss_regularity_of_condExp (measurable_dropCoord 0) hmRedFac
    nlJoint_y_memLp2 nlJoint_hRedCE
  obtain ⟨hProb, hCalLaw, hCalIndep, hZLaw, hZIndep, hCross⟩ :=
    calTestSample_laws nlJoint nlNCal
  exact ⟨calTestSampleΩ nlE nlNCal, inferInstance, calTestSampleP nlJoint nlNCal, hProb,
    fun _ k ω ↦ ω.1 k, fun _ i ω ↦ ω.2 i, isProb_nlJoint, nlJoint_hInn, LipschitzWith.const 0,
    hmFac, nlMHat_mem_factoring, nlRed_mem_factoring, hCalLaw, hCalIndep, hZLaw, hZIndep,
    hCross, hRegFull, hRegRed, nl_hB1, nl_hB2Full, nl_hB2Red, nl_hB3, nl_hnCalRate, nl_hTSI,
    nl_hNotLin⟩

end NonLipschitzCounterexample
end Papers.arxiv_2501_17520
end
