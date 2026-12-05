module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.Defs
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2504_00217.LMixingBridge
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexample to Proposition 1 at `q = 1`

Proves under standard Lean axioms that both the Bartlett and repaired Welch bias bounds in
Proposition 1 (`prop:bias`, `arXiv:2504.00217v1` `main.tex:396-410`, resolved in `v2`
`main_journal.tex:483-513`) fail at `q = 1`.
-/

public section

namespace Papers.arxiv_2504_00217

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix Matrix.Norms.Frobenius

section SkewCounterexample

/-- Skewed coin measure on `Bool` with weights `1 / 101` (`true`) and `100 / 101` (`false`). -/
noncomputable def skewCoinMeasure : Measure Bool :=
  (101⁻¹ : ℝ≥0∞) • Measure.dirac true + ((100 : ℝ≥0∞) / 101) • Measure.dirac false
lemma skewCoinMeasure_def : skewCoinMeasure =
    (101⁻¹ : ℝ≥0∞) • Measure.dirac true + ((100 : ℝ≥0∞) / 101) • Measure.dirac false := by rfl
private instance instIsProbabilityMeasure_skewCoin : IsProbabilityMeasure skewCoinMeasure := by
  refine ⟨?_⟩; simp only [skewCoinMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one, div_eq_mul_inv]
  nth_rw 1 [← one_mul (101⁻¹ : ℝ≥0∞)]; rw [← add_mul, show (1 : ℝ≥0∞) + 100 = 101 by norm_num]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
/-- Product probability space $(\{0,1\}^{\mathbb{N}}, \nu^{\otimes \mathbb{N}})$. -/
noncomputable def skewMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ skewCoinMeasure
lemma skewMeasure_def : skewMeasure = Measure.infinitePi fun _ : ℕ ↦ skewCoinMeasure := by rfl
private instance instIsProbabilityMeasure_skew : IsProbabilityMeasure skewMeasure := by
  rw [skewMeasure_def]; infer_instance
/-- Zero-mean skewed random variable $\eta_k(\omega) \in \{100, -1\}$. -/
def skewEta (k : ℕ) (ω : ℕ → Bool) : ℝ := if ω k then 100 else -1
lemma skewEta_def (k : ℕ) (ω : ℕ → Bool) : skewEta k ω = if ω k then 100 else -1 := by rfl
/-- Past $\sigma$-algebra $\mathcal{F}_k = \sigma(\eta_0, \dots, \eta_{k+1})$. -/
@[instance_reducible] def skewPast (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Iic (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
lemma skewPast_def (k : ℕ) : skewPast k =
    ⨆ j ∈ Set.Iic (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance := by rfl
/-- Future $\sigma$-algebra $\mathcal{G}_k = \sigma(\eta_{k+2}, \eta_{k+3}, \dots)$. -/
@[instance_reducible] def skewFuture (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ Set.Ioi (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
lemma skewFuture_def (k : ℕ) : skewFuture k =
    ⨆ j ∈ Set.Ioi (k + 1), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance := by rfl
/-- Stationary $1$-dependent process $Y_k(\omega) = \eta_{k+1}(\omega) + \eta_k(\omega)$. -/
def skewProcess (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ skewEta (k + 1) ω + skewEta k ω
lemma skewProcess_def (k : ℕ) (ω : ℕ → Bool) :
    skewProcess k ω = WithLp.toLp 2 fun _ : Fin 1 ↦ skewEta (k + 1) ω + skewEta k ω := by rfl
/-- Unit taper $v = (1, 0)^\top \in \mathbb{R}^2$. -/
def skewTaper : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
lemma skewTaper_def : skewTaper = WithLp.toLp 2 ![1, 0] := by rfl
lemma skewTaper_ne_zero : skewTaper ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [skewTaper_def] at h0
private lemma norm_skewTaper : ‖skewTaper‖ = 1 := by
  rw [skewTaper_def, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp

private abbrev coordMs (j : ℕ) := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance
private lemma measurable_eta (k : ℕ) : Measurable (skewEta k) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (100 : ℝ) else -1)).comp (measurable_pi_apply k)
private lemma abs_eta_le (k : ℕ) (ω : ℕ → Bool) : |skewEta k ω| ≤ 100 := by
  simp only [skewEta_def]; split_ifs <;> norm_num
private lemma integrable_eta (k : ℕ) : Integrable (skewEta k) skewMeasure :=
  Integrable.of_bound (measurable_eta k).aestronglyMeasurable 100
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_eta_le k ω)
private lemma integrable_eta_mul (c d : ℕ) :
    Integrable (fun ω ↦ skewEta c ω * skewEta d ω) skewMeasure :=
  Integrable.of_bound ((measurable_eta c).mul (measurable_eta d)).aestronglyMeasurable 10000
    (Eventually.of_forall fun ω ↦ by simp [skewEta_def]; split_ifs <;> norm_num)
private lemma sm_eta_comap (k : ℕ) : StronglyMeasurable[coordMs k] (skewEta k) :=
  ((measurable_of_finite (fun b : Bool ↦ if b then (100 : ℝ) else -1)).comp
    (comap_measurable (fun ω : ℕ → Bool ↦ ω k))).stronglyMeasurable
private lemma iIndepFun_skewCoords : iIndepFun (fun (j : ℕ) (ω : ℕ → Bool) ↦ ω j) skewMeasure :=
  skewMeasure_def ▸ iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
private lemma isDiscretePastFuturePair_skew :
    IsDiscretePastFuturePair skewMeasure skewPast skewFuture := by
  rw [isDiscretePastFuturePair_def]; refine ⟨fun _ ↦ iSup₂_le fun j _ ↦
    (measurable_pi_apply j).comap_le, fun _ ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply
    j).comap_le, fun _ _ hk ↦ iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Iic _) ↦
    coordMs j) j (Set.mem_Iic.mpr (by simp only [Set.mem_Iic] at hj; omega)), fun _ _ hk ↦
    iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ∈ Set.Ioi _) ↦ coordMs j) j
    (Set.mem_Ioi.mpr (by simp only [Set.mem_Ioi] at hj; omega)), fun _ ↦ indep_iSup_of_disjoint
    (fun j ↦ (measurable_pi_apply j).comap_le) iIndepFun_skewCoords (Set.Iic_disjoint_Ioi le_rfl)⟩
private lemma integral_eval_skewMeasure (k : ℕ) (g : Bool → ℝ) :
    ∫ ω, g (ω k) ∂skewMeasure = (101 : ℝ)⁻¹ * g true + (100 / 101 : ℝ) * g false := by
  have : IsFiniteMeasure ((101⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (((100 : ℝ≥0∞) / 101) • Measure.dirac false) :=
    ⟨by simp [ENNReal.div_lt_top]⟩
  rw [← integral_map (measurable_pi_apply k).aemeasurable (measurable_of_finite
      g).aestronglyMeasurable, skewMeasure_def, Measure.infinitePi_map_eval, skewCoinMeasure_def,
    integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_div]
private lemma integral_eta_zero (k : ℕ) : ∫ ω, skewEta k ω ∂skewMeasure = 0 :=
  (integral_eval_skewMeasure k fun b ↦ if b then 100 else -1).trans (by norm_num)
private lemma integral_eta_sq (k : ℕ) : ∫ ω, skewEta k ω * skewEta k ω ∂skewMeasure = 100 :=
  (integral_eval_skewMeasure k fun b ↦
    (if b then (100 : ℝ) else -1) * (if b then 100 else -1)).trans (by norm_num)
private lemma integral_eta_mul_eta {j k : ℕ} (hjk : j ≠ k) :
    ∫ ω, skewEta j ω * skewEta k ω ∂skewMeasure = 0 := by
  have hce : skewMeasure[skewEta j | coordMs k] =ᵐ[skewMeasure] 0 := by
    filter_upwards [condExp_indep_eq (measurable_pi_apply j).comap_le
      (measurable_pi_apply k).comap_le (sm_eta_comap j) (iIndepFun_skewCoords.indepFun hjk)]
      with ω hω; rw [hω, integral_eta_zero j, Pi.zero_apply]
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (skewEta j ω) _),
    ← integral_condExp (measurable_pi_apply k).comap_le]
  refine integral_eq_zero_of_ae ?_; filter_upwards [condExp_mul_of_stronglyMeasurable_left
    (f := skewEta k) (g := skewEta j) (m := coordMs k) (sm_eta_comap k) (integrable_eta_mul k j)
    (integrable_eta j), hce] with ω h1 h2
  change skewMeasure[skewEta k * skewEta j | _] ω = 0
  rw [show skewMeasure[skewEta k * skewEta j | _] ω = skewEta k ω * skewMeasure[skewEta j | _] ω
    from h1, show skewMeasure[skewEta j | _] ω = 0 from h2, mul_zero]
private lemma condExp_eta_of_le {j k : ℕ} (hjk : j ≤ k + 1) :
    skewMeasure[skewEta j | skewFuture k] =ᵐ[skewMeasure] 0 := by
  have hind : Indep (coordMs j) (skewFuture k) skewMeasure := by
    have hdisj : Disjoint ({j} : Set ℕ) (Set.Ioi (k + 1)) :=
      Set.disjoint_singleton_left.mpr (by simp only [Set.mem_Ioi]; omega)
    simpa [skewFuture] using indep_iSup_of_disjoint
      (fun i ↦ (measurable_pi_apply i).comap_le) iIndepFun_skewCoords hdisj
  filter_upwards [condExp_indep_eq (measurable_pi_apply j).comap_le
    (isDiscretePastFuturePair_skew.future_le k) (sm_eta_comap j) hind] with ω hω
  rw [hω, integral_eta_zero j, Pi.zero_apply]
private lemma condExp_eta_of_gt {j k : ℕ} (hjk : k + 1 < j) :
    skewMeasure[skewEta j | skewFuture k] = skewEta j :=
  condExp_of_stronglyMeasurable (isDiscretePastFuturePair_skew.future_le k)
    ((sm_eta_comap j).mono (le_iSup₂ (f := fun i (_ : i ∈ Set.Ioi (k + 1)) ↦ coordMs i) j hjk))
    (integrable_eta j)

private noncomputable def toFin1L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.mkContinuous
  { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x, map_add' := fun _ _ ↦ by ext i; simp
    map_smul' := fun _ _ ↦ by ext i; simp } 1 (fun _ ↦ by
      simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs])
private noncomputable def toMat1L : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ := LinearMap.mkContinuous
  { toFun := fun x ↦ Matrix.of fun _ _ ↦ x, map_add' := fun _ _ ↦ by ext i j; simp
    map_smul' := fun _ _ ↦ by ext i j; simp } 1 (fun _ ↦ by
      rw [Matrix.frobenius_norm_def, Fin.sum_univ_one, Fin.sum_univ_one, ← Real.sqrt_eq_rpow]
      simp [Real.sqrt_sq_eq_abs])
private noncomputable def toMat1C : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ := LinearMap.mkContinuous
  { toFun := fun x ↦ Matrix.of fun _ _ ↦ (x : ℂ), map_add' := fun _ _ ↦ by ext i j; simp
    map_smul' := fun _ _ ↦ by ext i j; simp } 1 (fun _ ↦ by
      rw [Matrix.frobenius_norm_def, Fin.sum_univ_one, Fin.sum_univ_one, ← Real.sqrt_eq_rpow]
      simp [Complex.norm_real, Real.norm_eq_abs, Real.sqrt_sq_eq_abs])
private lemma norm_toFin1L (x : ℝ) : ‖toFin1L x‖ = |x| := by
  change ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ x : EuclideanSpace ℝ (Fin 1))‖ = |x|
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma aesm_skewProcess (k : ℕ) : AEStronglyMeasurable (skewProcess k) skewMeasure :=
  toFin1L.continuous.comp_aestronglyMeasurable
    ((measurable_eta (k + 1)).add (measurable_eta k)).aestronglyMeasurable
private lemma norm_skewProcess_le (k : ℕ) (ω : ℕ → Bool) : ‖skewProcess k ω‖ ≤ 200 := by
  change ‖toFin1L (skewEta (k + 1) ω + skewEta k ω)‖ ≤ 200; rw [norm_toFin1L]
  linarith [abs_add_le (skewEta (k + 1) ω) (skewEta k ω), abs_eta_le (k + 1) ω, abs_eta_le k ω]
private lemma sub_condExp_skewProcess_of_two_le {τ k : ℕ} (hτ : 2 ≤ τ) (hτk : τ ≤ k) :
    (fun ω ↦ skewProcess k ω - (skewMeasure[skewProcess k | skewFuture (k - τ)]) ω)
      =ᵐ[skewMeasure] 0 := by
  have hproc : skewProcess k = ⇑toFin1L ∘ (skewEta (k + 1) + skewEta k) := rfl
  filter_upwards [toFin1L.comp_condExp_comm (m := skewFuture (k - τ))
    ((integrable_eta (k + 1)).add (integrable_eta k)), condExp_add (integrable_eta (k + 1))
    (integrable_eta k) (skewFuture (k - τ))] with ω h1 h2
  rw [hproc, ← h1]; dsimp only [Function.comp_apply, Pi.add_apply]; rw [h2, Pi.add_apply,
    condExp_eta_of_gt (by omega), condExp_eta_of_gt (by omega)]; exact sub_self _

/-- The $1$-dependent skewed moving-average process is discrete-time $L$-mixing. -/
theorem isDiscreteLMixing_skewProcess :
    IsDiscreteLMixing skewMeasure skewPast skewFuture skewProcess := by
  rw [isDiscreteLMixing_def]
  refine ⟨isDiscretePastFuturePair_skew, fun k ↦ toFin1L.continuous.comp_stronglyMeasurable
      ((((sm_eta_comap (k + 1)).mono (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic _) ↦ coordMs j)
          (k + 1) (Set.mem_Iic.mpr le_rfl))).measurable).add (((sm_eta_comap k).mono (le_iSup₂
          (f := fun j (_ : j ∈ Set.Iic _) ↦ coordMs j) k (Set.mem_Iic.mpr (by
            omega)))).measurable)).stronglyMeasurable, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq).ne'
    refine (iSup_le fun k ↦ (eLpNorm_mono_ae_real (aesm_skewProcess k) (Eventually.of_forall
      (norm_skewProcess_le k))).trans ?_).trans_lt (show (200 : ℝ≥0∞) < ⊤ by norm_num)
    rw [eLpNorm_const (200 : ℝ) hq0 (IsProbabilityMeasure.ne_zero skewMeasure)]
    simp [Real.eNorm_eq_ofReal]
  · have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq).ne'
    rw [tsum_eq_sum (s := Finset.range 2) fun τ hτ ↦ le_antisymm (iSup₂_le fun k hk ↦ by
      rw [eLpNorm_congr_ae (sub_condExp_skewProcess_of_two_le (by simp at hτ; omega) hk),
        eLpNorm_zero]) bot_le]
    refine ENNReal.sum_lt_top.mpr fun τ _ ↦
      (iSup₂_le fun k _ ↦ ?_).trans_lt (show (400 : ℝ≥0∞) < ⊤ by norm_num)
    have hbdd : ∀ᵐ ω ∂skewMeasure, ‖skewProcess k ω -
        (skewMeasure[skewProcess k | skewFuture (k - τ)]) ω‖ ≤ (400 : ℝ) := by
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm
        (Eventually.of_forall (norm_skewProcess_le k))] with ω hω
      linarith [norm_sub_le (skewProcess k ω) ((skewMeasure[skewProcess k | skewFuture (k - τ)]) ω),
        norm_skewProcess_le k ω]
    refine (eLpNorm_mono_ae_real ((aesm_skewProcess k).sub (stronglyMeasurable_condExp.mono
      (isDiscretePastFuturePair_skew.future_le _)).aestronglyMeasurable) hbdd).trans ?_
    rw [eLpNorm_const (400 : ℝ) hq0 (IsProbabilityMeasure.ne_zero skewMeasure)]
    simp [Real.eNorm_eq_ofReal]

private lemma integral_skewProcess_zero (i : ℕ) : ∫ ω, skewProcess i ω ∂skewMeasure = 0 := by
  change ∫ ω, toFin1L ((skewEta (i + 1) + skewEta i) ω) ∂skewMeasure = 0
  have hcomm : ∫ ω, toFin1L ((skewEta (i + 1) + skewEta i) ω) ∂skewMeasure =
      toFin1L (∫ ω, (skewEta (i + 1) + skewEta i) ω ∂skewMeasure) :=
    toFin1L.integral_comp_comm ((integrable_eta (i + 1)).add (integrable_eta i))
  rw [hcomm]; change toFin1L (∫ ω, skewEta (i + 1) ω + skewEta i ω ∂skewMeasure) = 0
  rw [integral_add (integrable_eta (i + 1)) (integrable_eta i), integral_eta_zero,
    integral_eta_zero, add_zero, map_zero]
private lemma integrable_eta_pair_prod (r a : ℕ) : Integrable (fun ω ↦
    (skewEta (r + 1) ω + skewEta r ω) * (skewEta (a + 1) ω + skewEta a ω)) skewMeasure :=
  ((((integrable_eta_mul (r + 1) (a + 1)).add (integrable_eta_mul (r + 1) a)).add
    (integrable_eta_mul r (a + 1))).add (integrable_eta_mul r a)).congr
    (Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
private lemma integral_eta_pair_prod (r a : ℕ) :
    ∫ ω, (skewEta (r + 1) ω + skewEta r ω) * (skewEta (a + 1) ω + skewEta a ω) ∂skewMeasure =
      if r = a then (200 : ℝ) else if r + 1 = a ∨ a + 1 = r then 100 else 0 := by
  have hpair (c d : ℕ) : ∫ ω, skewEta c ω * skewEta d ω ∂skewMeasure =
      if c = d then 100 else 0 := by
    split_ifs with hcd <;> [exact hcd ▸ integral_eta_sq c; exact integral_eta_mul_eta hcd]
  let f1 ω := skewEta (r + 1) ω * skewEta (a + 1) ω; let f2 ω := skewEta (r + 1) ω * skewEta a ω
  let f3 ω := skewEta r ω * skewEta (a + 1) ω; let f4 ω := skewEta r ω * skewEta a ω
  have h12 := (integrable_eta_mul (r + 1) (a + 1)).add (integrable_eta_mul (r + 1) a)
  have h123 := h12.add (integrable_eta_mul r (a + 1))
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦ show (skewEta (r + 1) ω + skewEta r ω) *
        (skewEta (a + 1) ω + skewEta a ω) = f1 ω + f2 ω + f3 ω + f4 ω by
        dsimp only [f1, f2, f3, f4]; ring),
    integral_add (f := fun ω ↦ f1 ω + f2 ω + f3 ω) (g := f4) h123 (integrable_eta_mul r a),
    integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := f3) h12 (integrable_eta_mul r (a + 1)),
    integral_add (f := f1) (g := f2) (integrable_eta_mul _ _) (integrable_eta_mul _ _),
    hpair, hpair, hpair, hpair]
  split_ifs <;> first | omega | norm_num
private lemma integral_outerReal_skew_shift (a : ℕ) (k : ℤ) (hak : 0 ≤ (a : ℤ) + k) :
    ∫ ω, outerReal (skewProcess ((a : ℤ) + k).toNat ω) (skewProcess a ω) ∂skewMeasure =
      Matrix.of fun _ _ : Fin 1 ↦
        if k = 0 then (200 : ℝ) else if k = 1 ∨ k = -1 then 100 else 0 := by
  set r : ℕ := ((a : ℤ) + k).toNat
  have heq : (fun ω ↦ outerReal (skewProcess r ω) (skewProcess a ω)) = fun ω ↦ toMat1L
      ((skewEta (r + 1) ω + skewEta r ω) * (skewEta (a + 1) ω + skewEta a ω)) := funext fun ω ↦ by
    ext x y; rw [Subsingleton.elim x 0, Subsingleton.elim y 0, outerReal_apply, skewProcess_def,
      skewProcess_def]; rfl
  have hcomm : ∫ ω, toMat1L ((skewEta (r + 1) ω + skewEta r ω) *
        (skewEta (a + 1) ω + skewEta a ω)) ∂skewMeasure = toMat1L (∫ ω, (skewEta (r + 1) ω +
        skewEta r ω) * (skewEta (a + 1) ω + skewEta a ω) ∂skewMeasure) :=
    toMat1L.integral_comp_comm (integrable_eta_pair_prod r a)
  rw [heq, hcomm, integral_eta_pair_prod r a]; ext x y
  change (if r = a then (200 : ℝ) else if r + 1 = a ∨ a + 1 = r then 100 else 0) = _
  simp only [Matrix.of_apply]; split_ifs <;> first | omega | norm_num

/-- The $1$-dependent skewed moving-average process is second-order stationary. -/
theorem isSecondOrderStationary_skewProcess : IsSecondOrderStationary skewMeasure skewProcess := by
  rw [isSecondOrderStationary_def]; refine ⟨fun i ↦ by rw [integral_skewProcess_zero i,
    processMean_def, integral_skewProcess_zero], fun i j k hik hjk ↦ ?_⟩
  rw [processMean_def, integral_skewProcess_zero 0]; simp only [sub_zero,
    integral_outerReal_skew_shift i k hik, integral_outerReal_skew_shift j k hjk]
private lemma autocovarianceMat_skewProcess (k : ℤ) : autocovarianceMat skewMeasure skewProcess k =
    Matrix.of fun _ _ : Fin 1 ↦ if k = 0 then (200 : ℝ) else if k = 1 ∨ k = -1 then 100 else 0 := by
  rw [autocovarianceMat_def, processMean_def, integral_skewProcess_zero 0]; dsimp only
  simp only [sub_zero]; exact integral_outerReal_skew_shift (-k).toNat k (by omega)
private lemma momentBound_skewProcess_one_le :
    momentBound skewMeasure skewProcess 1 ≤ 400 / 101 := by
  refine momentBound_le_of_bound (by norm_num) (fun k ↦ ?_)
    (fun k ↦ isDiscreteLMixing_skewProcess.eLpNorm_ne_top le_rfl k)
  rw [ENNReal.coe_one, eLpNorm_one_eq_lintegral_eNorm (aesm_skewProcess k),
    ← integral_norm_eq_lintegral_eNorm (aesm_skewProcess k)]
  have habs (j) : ∫ ω, |skewEta j ω| ∂skewMeasure = 200 / 101 :=
    (integral_eval_skewMeasure j fun b ↦ |if b then (100 : ℝ) else -1|).trans (by norm_num)
  have hle : ∫ ω, ‖skewProcess k ω‖ ∂skewMeasure ≤
      ∫ ω, |skewEta (k + 1) ω| + |skewEta k ω| ∂skewMeasure :=
    integral_mono (isDiscreteLMixing_skewProcess.integrable k).norm
      (((integrable_eta (k + 1)).abs).add ((integrable_eta k).abs)) fun ω ↦ by
        change ‖toFin1L (skewEta (k + 1) ω + skewEta k ω)‖ ≤ _
        rw [norm_toFin1L]; exact abs_add_le _ _
  rw [integral_add (integrable_eta (k + 1)).abs (integrable_eta k).abs, habs, habs] at hle
  linarith
private lemma mixingCoeff_skewProcess_two_one_le :
    mixingCoeff skewMeasure skewFuture skewProcess 2 1 ≤ 10 := by
  refine mixingCoeff_le_of_bound (by norm_num) (fun k hk ↦ ?_)
    (fun k _ ↦ isDiscreteLMixing_skewProcess.eLpNorm_sub_condExp_ne_top (by norm_num) 1 k)
  have hproc : skewProcess k = ⇑toFin1L ∘ (skewEta (k + 1) + skewEta k) := rfl
  have hae : (fun ω ↦ skewProcess k ω - (skewMeasure[skewProcess k | skewFuture (k - 1)]) ω)
      =ᵐ[skewMeasure] fun ω ↦ toFin1L (skewEta k ω) := by
    filter_upwards [toFin1L.comp_condExp_comm (m := skewFuture (k - 1))
      ((integrable_eta (k + 1)).add (integrable_eta k)), condExp_add (integrable_eta (k + 1))
      (integrable_eta k) (skewFuture (k - 1)), condExp_eta_of_le (j := k) (k := k - 1)
      (by omega)] with ω h1 h2 h3
    rw [hproc, ← h1]; dsimp only [Function.comp_apply, Pi.add_apply]; rw [h2, Pi.add_apply,
      condExp_eta_of_gt (by omega), h3, Pi.zero_apply, add_zero, map_add, add_sub_cancel_left]
  have hmeas : AEStronglyMeasurable (skewEta k) skewMeasure :=
    (measurable_eta k).aestronglyMeasurable
  have h2_eq : (eLpNorm (skewEta k) 2 skewMeasure).toReal ^ 2 = 100 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← integral_eta_sq k,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ mul_self_nonneg _)
        ((measurable_eta k).mul (measurable_eta k)).aestronglyMeasurable]
    congr 1; refine lintegral_congr fun ω ↦ ?_; rw [ENNReal.rpow_two, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, sq]
  rw [ENNReal.coe_ofNat, eLpNorm_congr_ae hae, eLpNorm_congr_norm_ae
    (toFin1L.continuous.comp_aestronglyMeasurable hmeas) hmeas
    (Eventually.of_forall fun ω ↦ norm_toFin1L _)]
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (skewEta k) 2 skewMeasure)]
private lemma mixingCoeff_skewProcess_two_ge_two {τ : ℕ} (hτ : 2 ≤ τ) :
    mixingCoeff skewMeasure skewFuture skewProcess 2 τ = 0 := by
  rw [mixingCoeff_def, ENNReal.coe_ofNat, show (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦
    skewProcess k ω - (skewMeasure[skewProcess k | skewFuture (k - τ)]) ω) 2 skewMeasure) = 0
    from le_antisymm (iSup₂_le fun k hk ↦ by rw [eLpNorm_congr_ae
      (sub_condExp_skewProcess_of_two_le hτ hk), eLpNorm_zero]) bot_le, ENNReal.toReal_zero]

private lemma skew_psd_sub_ess (K : ℕ) (u : ℕ → ℝ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j s, w j s = (u j : ℂ) * Complex.exp (-2 * Real.pi * j * s * Complex.I)) :
    powerSpectralDensity skewMeasure skewProcess 0 -
      expectedSegmentSpectrum skewMeasure 2 K w skewProcess 0 = Matrix.of fun _ _ : Fin 1 ↦
        ((400 - 200 * (u 0 * u 0 + u 1 * u 1 + u 0 * u 1) : ℝ) : ℂ) := by
  have hpsd : powerSpectralDensity skewMeasure skewProcess 0 =
      Matrix.of fun _ _ : Fin 1 ↦ (400 : ℂ) := by
    rw [powerSpectralDensity_def, tsum_eq_sum (s := {-1, 0, 1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [autocovarianceMat_skewProcess k]; ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [hk.1, hk.2.1, hk.2.2],
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only
      [autocovarianceMat_skewProcess, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_smul, Matrix.add_apply, Matrix.of_apply]; norm_num
  let P (r : ℕ) (ω : ℕ → Bool) := skewEta (r + 1) ω + skewEta r ω
  let S (ω) := u 0 * P 0 ω + u 1 * P 1 ω
  have hcsf (ω) : centeredSegmentFourier skewMeasure 2 K w skewProcess 0 0 ω 0 = (S ω : ℂ) := by
    have hm : toComplexVec (processMean skewMeasure skewProcess) = 0 := by
      rw [processMean_def, integral_skewProcess_zero 0]; ext i; simp [toComplexVec_apply]
    rw [centeredSegmentFourier_def, hm, smul_zero, sub_zero, segmentFourier_def,
      show Finset.range 2 = {0, 1} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      hw 0 0, hw 1 0]; simp [S, P, skewProcess_def, toComplexVec_apply]; ring
  have heq : (fun ω ↦ outerComplex (centeredSegmentFourier skewMeasure 2 K w skewProcess 0 0 ω)
        (centeredSegmentFourier skewMeasure 2 K w skewProcess 0 0 ω)) =
      fun ω ↦ toMat1C (S ω * S ω) := funext fun ω ↦ by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0, outerComplex_apply, hcsf]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; rfl
  have i00 := (integrable_eta_pair_prod 0 0).const_mul (u 0 * u 0)
  have i01 := (integrable_eta_pair_prod 0 1).const_mul (2 * u 0 * u 1)
  have i11 := (integrable_eta_pair_prod 1 1).const_mul (u 1 * u 1)
  have hQ : (fun ω ↦ S ω * S ω) = fun ω ↦ u 0 * u 0 * (P 0 ω * P 0 ω) +
      2 * u 0 * u 1 * (P 0 ω * P 1 ω) + u 1 * u 1 * (P 1 ω * P 1 ω) := funext fun ω ↦ by
    dsimp only [S, P]; ring
  have hcomm : ∫ ω, toMat1C (S ω * S ω) ∂skewMeasure = toMat1C (∫ ω, S ω * S ω ∂skewMeasure) :=
    toMat1C.integral_comp_comm (((i00.add i01).add i11).congr (Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply]; dsimp only [S, P]; ring))
  have hS : ∫ ω, S ω * S ω ∂skewMeasure = 200 * (u 0 * u 0 + u 1 * u 1 + u 0 * u 1) := by
    rw [hQ, integral_add (f := fun ω ↦ u 0 * u 0 * (P 0 ω * P 0 ω) +
        2 * u 0 * u 1 * (P 0 ω * P 1 ω)) (g := fun ω ↦ u 1 * u 1 * (P 1 ω * P 1 ω))
        (i00.add i01) i11, integral_add (f := fun ω ↦ u 0 * u 0 * (P 0 ω * P 0 ω))
        (g := fun ω ↦ 2 * u 0 * u 1 * (P 0 ω * P 1 ω)) i00 i01, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_eta_pair_prod 0 0,
      integral_eta_pair_prod 0 1, integral_eta_pair_prod 1 1]; norm_num; ring
  rw [hpsd, expectedSegmentSpectrum_def, heq, hcomm, hS]; ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only [Matrix.sub_apply, Matrix.of_apply]
  change (400 : ℂ) - ((200 * (u 0 * u 0 + u 1 * u 1 + u 0 * u 1) : ℝ) : ℂ) = _; push_cast; ring
private lemma skew_bartlett_diff : powerSpectralDensity skewMeasure skewProcess 0 -
    expectedSegmentSpectrum skewMeasure 2 2 (bartlettWindow 2) skewProcess 0 =
    Matrix.of fun _ _ : Fin 1 ↦ ((100 : ℝ) : ℂ) := by
  let u : ℕ → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
  rw [skew_psd_sub_ess 2 u (bartlettWindow 2) fun j s ↦ by
    rw [bartlettWindow_def, Complex.real_smul]; rfl]
  ext a b; simp only [Matrix.of_apply, u, show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]]; norm_num
private lemma skew_welch_diff : powerSpectralDensity skewMeasure skewProcess 0 -
    expectedSegmentSpectrum skewMeasure 2 1 (welchWindow 2 skewTaper) skewProcess 0 =
    Matrix.of fun _ _ : Fin 1 ↦ ((200 : ℝ) : ℂ) := by
  let u : ℕ → ℝ := fun i ↦ if hi : i < 2 then skewTaper ⟨i, hi⟩ / ‖skewTaper‖ else 0
  rw [skew_psd_sub_ess 1 u (welchWindow 2 skewTaper) fun j s ↦ by
    rw [welchWindow_def]; dsimp only [u]; split_ifs <;> simp]
  have h0 : u 0 = 1 := by simp only [u, Nat.ofNat_pos, ↓reduceDIte, norm_skewTaper, div_one]; rfl
  have h1 : u 1 = 0 := by simp only [u, Nat.one_lt_ofNat, ↓reduceDIte, norm_skewTaper, div_one]; rfl
  ext a b; simp only [Matrix.of_apply, h0, h1]; norm_num
private lemma skew_tail_zero : (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then
    mixingCoeff skewMeasure skewFuture skewProcess 2 k.natAbs else 0) = 0 := by
  rw [tsum_eq_sum (s := ∅) fun k _ ↦ by
    split_ifs with hk; exacts [mixingCoeff_skewProcess_two_ge_two hk, rfl]]; simp
private lemma skew_head_sum (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Ioo (-(2 : ℕ) : ℤ) (2 : ℕ), f k = f (-1) + f 0 + f 1 := by
  rw [show Finset.Ioo (-(2 : ℕ) : ℤ) (2 : ℕ) = {-1, 0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
private lemma skew_bartlett_rhs_lt : 2 * momentBound skewMeasure skewProcess 1 *
      (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then mixingCoeff skewMeasure skewFuture skewProcess 2
        k.natAbs else 0) + (2 * momentBound skewMeasure skewProcess 1 / (2 : ℕ)) *
      ∑ k ∈ Finset.Ioo (-(2 : ℕ) : ℤ) (2 : ℕ), (k.natAbs : ℝ) *
        mixingCoeff skewMeasure skewFuture skewProcess 2 k.natAbs < 100 := by
  rw [skew_tail_zero, skew_head_sum]; simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero,
    Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, one_mul, zero_mul, add_zero, mul_zero]
  nlinarith [momentBound_nonneg skewMeasure skewProcess 1, momentBound_skewProcess_one_le,
    mixingCoeff_nonneg skewMeasure skewFuture skewProcess 2 1, mixingCoeff_skewProcess_two_one_le]
private lemma skew_welch_rhs_lt : 2 * momentBound skewMeasure skewProcess 1 *
      (∑' k : ℤ, if (2 : ℕ) ≤ k.natAbs then mixingCoeff skewMeasure skewFuture skewProcess 2
        k.natAbs else 0) + 2 * momentBound skewMeasure skewProcess 1 *
      ∑ k ∈ Finset.Ioo (-(2 : ℕ) : ℤ) (2 : ℕ), mixingCoeff skewMeasure skewFuture skewProcess 2
        k.natAbs * (1 - ∑ i ∈ Finset.Ico k.natAbs 2, (if h1 : i - k.natAbs < 2 then
          skewTaper ⟨i - k.natAbs, h1⟩ else 0) * (if h2 : i < 2 then skewTaper ⟨i, h2⟩ else 0)
          / ‖skewTaper‖ ^ 2) < 200 := by
  have ht0 : skewTaper ⟨0, by omega⟩ = 1 := rfl; have ht1 : skewTaper ⟨1, by omega⟩ = 0 := rfl
  rw [skew_tail_zero, skew_head_sum]; simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero,
    show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide, show Finset.Ico (1 : ℕ) 2 = {1} by decide,
    Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_singleton,
    Nat.sub_self, Nat.sub_zero, Nat.ofNat_pos, Nat.lt_add_one, ↓reduceDIte, ht0, ht1,
    norm_skewTaper]; norm_num
  nlinarith [momentBound_nonneg skewMeasure skewProcess 1, momentBound_skewProcess_one_le,
    mixingCoeff_nonneg skewMeasure skewFuture skewProcess 2 1, mixingCoeff_skewProcess_two_one_le]
private lemma norm_const_fin1 {c : ℝ} (hc : 0 ≤ c) : ‖Matrix.of fun _ _ : Fin 1 ↦ (c : ℂ)‖ = c := by
  rw [Matrix.frobenius_norm_def, Fin.sum_univ_one, Fin.sum_univ_one, ← Real.sqrt_eq_rpow]
  simp [Real.sqrt_sq hc]
private lemma opNorm_const_fin1 {c : ℝ} (hc : 0 ≤ c) :
    c ≤ ‖(Matrix.toEuclideanLin (Matrix.of fun _ _ : Fin 1 ↦ (c : ℂ))).toContinuousLinearMap‖ := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (c : ℂ)
  let e : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [e]
  have hAe : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap e‖ = c := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [A, e, Matrix.toLpLin_apply, Real.sqrt_sq hc]
  have hle := (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm e
  rwa [hAe, he, mul_one] at hle

/-- The Bartlett bias bound in Proposition 1 (`prop:bias`) fails when `q = 1` is allowed. -/
theorem proposition_bias_bartlett_q_one_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)},
        IsDiscreteLMixing μ ℱ 𝒢 Y → IsSecondOrderStationary μ Y → 1 ≤ n → ∀ {M : ℕ}, 1 ≤ M →
        ∀ {q : ℝ≥0}, 1 ≤ q → ∀ (s : ℝ), s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
          ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M M (bartlettWindow M) Y s‖ ≤
            2 * momentBound μ Y q * (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs
              else 0) + (2 * momentBound μ Y q / M) * ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
              (k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs) := by
  intro hclaim; have h := hclaim (n := 1) (μ := skewMeasure) isDiscreteLMixing_skewProcess
    isSecondOrderStationary_skewProcess le_rfl (M := 2) (by norm_num) (q := 1) le_rfl 0
    (by norm_num)
  rw [skew_bartlett_diff, norm_const_fin1 (by norm_num)] at h; linarith [h, skew_bartlett_rhs_lt]

/-- Operator-norm refutation of the Bartlett bias bound in `prop:bias` at `q = 1`. -/
theorem proposition_bias_bartlett_opNorm_q_one_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)},
        IsDiscreteLMixing μ ℱ 𝒢 Y → IsSecondOrderStationary μ Y → 1 ≤ n → ∀ {M : ℕ}, 1 ≤ M →
        ∀ {q : ℝ≥0}, 1 ≤ q → ∀ (s : ℝ), s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
          ‖(Matrix.toEuclideanLin (powerSpectralDensity μ Y s -
            expectedSegmentSpectrum μ M M (bartlettWindow M) Y s)).toContinuousLinearMap‖ ≤
            2 * momentBound μ Y q * (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs
              else 0) + (2 * momentBound μ Y q / M) * ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
              (k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs) := by
  intro hclaim; have h := hclaim (n := 1) (μ := skewMeasure) isDiscreteLMixing_skewProcess
    isSecondOrderStationary_skewProcess le_rfl (M := 2) (by norm_num) (q := 1) le_rfl 0
    (by norm_num); rw [skew_bartlett_diff] at h
  linarith [opNorm_const_fin1 (c := 100) (by norm_num), h, skew_bartlett_rhs_lt]

/-- The repaired Welch bias bound in Proposition 1 (`prop:bias`) fails when `q = 1` is allowed. -/
theorem proposition_bias_welch_repaired_q_one_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)},
        IsDiscreteLMixing μ ℱ 𝒢 Y → IsSecondOrderStationary μ Y → 1 ≤ n → ∀ {M K : ℕ}
          (v : EuclideanSpace ℝ (Fin M)), 1 ≤ K → K ≤ M → v ≠ 0 → ∀ {q : ℝ≥0}, 1 ≤ q →
          ∀ (s : ℝ), s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
            ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M K (welchWindow M v) Y s‖ ≤
              2 * momentBound μ Y q * (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2
                k.natAbs else 0) + 2 * momentBound μ Y q * ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
                mixingCoeff μ 𝒢 Y 2 k.natAbs * (1 - ∑ i ∈ Finset.Ico k.natAbs M, (if h1 : i -
                  k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) * (if h2 : i < M then v ⟨i, h2⟩
                  else 0) / ‖v‖ ^ 2)) := by
  intro hclaim; have h := hclaim (n := 1) (μ := skewMeasure) isDiscreteLMixing_skewProcess
    isSecondOrderStationary_skewProcess le_rfl (M := 2) (K := 1) skewTaper le_rfl (by norm_num)
    skewTaper_ne_zero (q := 1) le_rfl 0 (by norm_num); simp only [Nat.cast_ofNat] at h
  rw [skew_welch_diff, norm_const_fin1 (by norm_num)] at h; linarith [h, skew_welch_rhs_lt]

/-- Operator-norm refutation of the repaired Welch bias bound in `prop:bias` at `q = 1`. -/
theorem proposition_bias_welch_repaired_opNorm_q_one_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)},
        IsDiscreteLMixing μ ℱ 𝒢 Y → IsSecondOrderStationary μ Y → 1 ≤ n → ∀ {M K : ℕ}
          (v : EuclideanSpace ℝ (Fin M)), 1 ≤ K → K ≤ M → v ≠ 0 → ∀ {q : ℝ≥0}, 1 ≤ q →
          ∀ (s : ℝ), s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
            ‖(Matrix.toEuclideanLin (powerSpectralDensity μ Y s -
              expectedSegmentSpectrum μ M K (welchWindow M v) Y s)).toContinuousLinearMap‖ ≤
              2 * momentBound μ Y q * (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2
                k.natAbs else 0) + 2 * momentBound μ Y q * ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
                mixingCoeff μ 𝒢 Y 2 k.natAbs * (1 - ∑ i ∈ Finset.Ico k.natAbs M, (if h1 : i -
                  k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) * (if h2 : i < M then v ⟨i, h2⟩
                  else 0) / ‖v‖ ^ 2)) := by
  intro hclaim; have h := hclaim (n := 1) (μ := skewMeasure) isDiscreteLMixing_skewProcess
    isSecondOrderStationary_skewProcess le_rfl (M := 2) (K := 1) skewTaper le_rfl (by norm_num)
    skewTaper_ne_zero (q := 1) le_rfl 0 (by norm_num); simp only [Nat.cast_ofNat] at h
  rw [skew_welch_diff] at h; linarith [opNorm_const_fin1 (c := 200) (by norm_num), h,
    skew_welch_rhs_lt]
end SkewCounterexample
end Papers.arxiv_2504_00217
