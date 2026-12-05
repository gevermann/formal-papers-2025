module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.EReal.Operations

import all Papers.arxiv_2512_24367.Defs

/-!
# 5D Empirical-Mean Cramér LDP and Subspace Restriction on $\mathcal{E}$ ($p \ge 2$)

Ambient probability space `lpLDPMeasure5 p`, 5-dimensional empirical-mean Cramér LDP
`hasLDP_lpJoint5_sampleMean`, almost sure membership of $S_{n+1}$ in `lpEffectiveSet5`,
rate-function blowup `mvCramerRate_lpJointLaw5_eq_top_of_notMem` outside `lpEffectiveSet5`,
and restriction of the 5D LDP to `Subtype lpEffectiveSet5` (`hasLDP_lpJoint5_subspace`)
from Section 5.1 (`20261026_distance.tex`, lines 1056–1182).

## Main declarations

- `Papers.arxiv_2512_24367.unif01`, `Papers.arxiv_2512_24367.gpV2PairSeq`,
  `Papers.arxiv_2512_24367.lpLDPMeasure5`, `Papers.arxiv_2512_24367.gpV2VecFst`,
  `Papers.arxiv_2512_24367.gpV2VecSnd`, `Papers.arxiv_2512_24367.lpSampleMean5`.
- `Papers.arxiv_2512_24367.hasLDP_lpJoint5_sampleMean`.
- `Papers.arxiv_2512_24367.ae_mem_lpEffectiveSet5_sampleMean`.
- `Papers.arxiv_2512_24367.closure_lpEffectiveSet5_eq`,
  `Papers.arxiv_2512_24367.mvCramerRate_lpJointLaw5_eq_top_of_notMem`.
- `Papers.arxiv_2512_24367.hasLDP_lpJoint5_subspace`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 5.1, lines 1056–1086: `unif01`, `gpV2PairSeq`, `lpLDPMeasure5`,
    `gpV2VecFst`, `gpV2VecSnd`, `lpSampleMean5`, `hasLDP_lpJoint5_sampleMean`.
  - Section 5.1, lines 1090–1106: `ae_mem_lpEffectiveSet5_sampleMean`.
  - Section 5.1, lines 1109–1170: `closure_lpEffectiveSet5_eq`,
    `mvCramerRate_lpJointLaw5_eq_top_of_notMem`.
  - Section 5.1, lines 1172–1182: `hasLDP_lpJoint5_subspace`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 1. Ambient Probability Space and 5D Empirical Means -/

/-- Standard uniform probability measure on `(0, 1)`. -/
abbrev unif01 : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1

/-- Infinite product measure of i.i.d. pairs of unit-scale $p$-generalized Gaussian random
variables. -/
abbrev gpV2PairSeq (p : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (genGaussianV2Measure p).prod (genGaussianV2Measure p))

/-- Ambient probability measure on `(ℝ × ℝ) × (ℕ → ℝ × ℝ)` carrying independent uniform variables
$U, U' \sim \mathrm{Unif}(0, 1)$ and an i.i.d. sequence of unit-scale $p$-generalized Gaussian
coordinate pairs $(g_k, g'_k)_{k \ge 0}$. -/
def lpLDPMeasure5 (p : ℝ) : Measure ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) :=
  (unif01.prod unif01).prod (gpV2PairSeq p)

/-- Definitional expansion of `lpLDPMeasure5`. -/
theorem lpLDPMeasure5_def (p : ℝ) :
    lpLDPMeasure5 p = (unif01.prod unif01).prod (gpV2PairSeq p) := by rfl

/-- `lpLDPMeasure5 p` is a probability measure for $1 \le p$. -/
theorem isProbabilityMeasure_lpLDPMeasure5 {p : ℝ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (lpLDPMeasure5 p) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  rw [lpLDPMeasure5_def]
  infer_instance

/-- First marginal of `lpLDPMeasure5 p` is `unif01.prod unif01`. -/
theorem lpLDPMeasure5_map_fst {p : ℝ} (hp : 1 ≤ p) :
    (lpLDPMeasure5 p).map Prod.fst = unif01.prod unif01 := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  rw [lpLDPMeasure5_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Second marginal of `lpLDPMeasure5 p` is `gpV2PairSeq p`. -/
theorem lpLDPMeasure5_map_snd {p : ℝ} (hp : 1 ≤ p) :
    (lpLDPMeasure5 p).map Prod.snd = gpV2PairSeq p := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  rw [lpLDPMeasure5_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Each coordinate pair $(g_k, g'_k)$ under `lpLDPMeasure5 p` has law
`(genGaussianV2Measure p).prod (genGaussianV2Measure p)`. -/
theorem lpLDPMeasure5_map_coordPair {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    (lpLDPMeasure5 p).map (fun ω ↦ ω.2 k) =
      (genGaussianV2Measure p).prod (genGaussianV2Measure p) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  have hcomp :
      (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ ω.2 k) = (fun w : ℕ → ℝ × ℝ ↦ w k) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_snd, lpLDPMeasure5_map_snd hp]
  exact Measure.infinitePi_map_eval _ k

/-- Each uniform coordinate of `lpLDPMeasure5 p` has law `unif01`. -/
theorem lpLDPMeasure5_map_unifCoord {p : ℝ} (hp : 1 ≤ p) (fstCoord : Bool) :
    (lpLDPMeasure5 p).map (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      if fstCoord then ω.1.1 else ω.1.2) = unif01 := by
  have hcomp : (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ if fstCoord then ω.1.1 else ω.1.2) =
      (fun q : ℝ × ℝ ↦ if fstCoord then q.1 else q.2) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (by cases fstCoord <;> dsimp <;> fun_prop) measurable_fst,
    lpLDPMeasure5_map_fst hp]
  cases fstCoord
  · exact Measure.snd_prod
  · exact Measure.fst_prod

private lemma iIndepFun_infinitePi_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : ℕ → Measure β}
    [∀ k, IsProbabilityMeasure (ν k)] {γ : Type*} [MeasurableSpace γ]
    {f : β → γ} (hf : Measurable f) :
    iIndepFun (fun k (ω : α × (ℕ → β)) ↦ f (ω.2 k)) (μ.prod (Measure.infinitePi ν)) := by
  have hpi := ProbabilityTheory.iIndepFun_infinitePi (P := ν) (fun _ ↦ hf)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro s sets hsets
  have hpre : (⋂ k ∈ s, (fun ω : α × (ℕ → β) ↦ f (ω.2 k)) ⁻¹' sets k) =
      Prod.snd ⁻¹' (⋂ k ∈ s, (fun w : ℕ → β ↦ f (w k)) ⁻¹' sets k) := by
    ext ω; simp
  have hmeas_inter : MeasurableSet (⋂ k ∈ s, (fun w : ℕ → β ↦ f (w k)) ⁻¹' sets k) :=
    s.measurableSet_biInter fun k hk ↦ (hf.comp (measurable_pi_apply k)) (hsets k hk)
  rw [hpre, ← Measure.map_apply measurable_snd hmeas_inter, Measure.map_snd_prod, measure_univ,
    one_smul, hpi s hsets]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_meas : MeasurableSet ((fun w : ℕ → β ↦ f (w k)) ⁻¹' sets k) :=
    (hf.comp (measurable_pi_apply k)) (hsets k hk)
  calc (Measure.infinitePi ν) ((fun w : ℕ → β ↦ f (w k)) ⁻¹' sets k)
      = ((μ.prod (Measure.infinitePi ν)).map Prod.snd)
          ((fun w : ℕ → β ↦ f (w k)) ⁻¹' sets k) := by
        rw [Measure.map_snd_prod, measure_univ, one_smul]
    _ = (μ.prod (Measure.infinitePi ν)) ((fun ω : α × (ℕ → β) ↦ f (ω.2 k)) ⁻¹' sets k) :=
        Measure.map_apply measurable_snd hk_meas

/-- First unit-scale $p$-generalized Gaussian vector $G_{n+1} \in \mathbb{R}^{n+1}$ extracted from
`lpLDPMeasure5 p`. -/
def gpV2VecFst (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.2 i.1).1)

/-- Second unit-scale $p$-generalized Gaussian vector $G'_{n+1} \in \mathbb{R}^{n+1}$ extracted
from `lpLDPMeasure5 p`. -/
def gpV2VecSnd (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.2 i.1).2)

/-- Definitional expansion of `gpV2VecFst`. -/
theorem gpV2VecFst_def (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    gpV2VecFst n ω = WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.2 i.1).1) := by rfl

/-- Definitional expansion of `gpV2VecSnd`. -/
theorem gpV2VecSnd_def (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    gpV2VecSnd n ω = WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.2 i.1).2) := by rfl

/-- Measurability of `gpV2VecFst n`. -/
@[fun_prop]
theorem measurable_gpV2VecFst (n : ℕ) : Measurable (gpV2VecFst n) :=
  (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    (Measurable.of_eval fun i ↦ measurable_fst.comp ((measurable_pi_apply i.1).comp measurable_snd))

/-- Measurability of `gpV2VecSnd n`. -/
@[fun_prop]
theorem measurable_gpV2VecSnd (n : ℕ) : Measurable (gpV2VecSnd n) :=
  (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    (Measurable.of_eval fun i ↦ measurable_snd.comp ((measurable_pi_apply i.1).comp measurable_snd))

/-- Five-dimensional empirical mean
$S_{n+1} = \frac{1}{n+1} \sum_{k=0}^n (g_k^2, (g'_k)^2, g_k g'_k, |g_k|^p, |g'_k|^p)$ on
`lpLDPMeasure5 p` (`EqFiveMeans`, Section 5.1). -/
def lpSampleMean5 (p : ℝ) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    EuclideanSpace ℝ (Fin 5) :=
  ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (ω.2 k)

/-- Definitional expansion of `lpSampleMean5`. -/
theorem lpSampleMean5_def (p : ℝ) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    lpSampleMean5 p n ω =
      ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (ω.2 k) := by rfl

/-- Measurability of `lpSampleMean5 p n`. -/
@[fun_prop]
theorem measurable_lpSampleMean5 (p : ℝ) (n : ℕ) : Measurable (lpSampleMean5 p n) := by
  unfold lpSampleMean5
  refine (Finset.measurable_sum (Finset.range (n + 1))
    (f := fun k (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦ lpPairVec5 p (ω.2 k))
    fun k _ ↦ (measurable_lpPairVec5 p).comp
      ((measurable_pi_apply k).comp measurable_snd)).const_smul ((n + 1 : ℝ))⁻¹

/-- Inverse speed `((n + 1 : ℝ≥0))⁻¹` tends to `0`. -/
lemma tendsto_inv_add_one_nnreal :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)

/-- Nonnegativity of `((n + 1 : ℝ)⁻¹ : EReal)`. -/
lemma ereal_inv_add_one_nonneg (n : ℕ) :
    (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
  EReal.coe_nonneg.mpr (by positivity)

/-! ### 2. 5D Multivariate Cramér LDP and Effective Domain Support -/

private lemma lpJointLaw5_def (p : ℝ) :
    lpJointLaw5 p =
      ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p) := by rfl

/-- **5D Multivariate Cramér LDP** (`20261026_distance.tex`, Section 5.1, lines 1074–1086): for
$p \ge 2$, the 5D empirical averages $S_{n+1} = \frac{1}{n+1} \sum_{k=0}^n (g_k^2, (g'_k)^2,
g_k g'_k, |g_k|^p, |g'_k|^p)$ satisfy an LDP on $\mathbb{R}^5$ with speed $n + 1$ and good rate
function `mvCramerRate (lpJointLaw5 p)`. -/
theorem hasLDP_lpJoint5_sampleMean {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (lpLDPMeasure5 p).map (lpSampleMean5 p n))
        (ProbabilityTheory.mvCramerRate (lpJointLaw5 p)) ∧
      IsGoodRateFunction (ProbabilityTheory.mvCramerRate (lpJointLaw5 p)) := by
  have hp1 : 1 ≤ p := by linarith
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  let X : ℕ → (ℝ × ℝ) × (ℕ → ℝ × ℝ) → EuclideanSpace ℝ (Fin 5) :=
    fun k ω ↦ lpPairVec5 p (ω.2 k)
  have hindep : iIndepFun X (lpLDPMeasure5 p) := iIndepFun_infinitePi_snd (measurable_lpPairVec5 p)
  have hlaw (k : ℕ) : HasLaw (X k) (lpJointLaw5 p) (lpLDPMeasure5 p) := by
    have hX_meas : Measurable (X k) :=
      (measurable_lpPairVec5 p).comp ((measurable_pi_apply k).comp measurable_snd)
    refine ⟨hX_meas.aemeasurable, ?_⟩
    have hcomp : X k = lpPairVec5 p ∘ (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ ω.2 k) := rfl
    rw [hcomp, ← Measure.map_map (measurable_lpPairVec5 p)
      ((measurable_pi_apply k).comp measurable_snd), lpLDPMeasure5_map_coordPair hp1 k,
      lpJointLaw5_def]
  have hmean :
      (fun n : ℕ ↦ (lpLDPMeasure5 p).map (lpSampleMean5 p n)) =
        (fun n : ℕ ↦ (lpLDPMeasure5 p).map
          (fun ω ↦ ((n + 1 : ℝ))⁻¹ • ∑ k ∈ Finset.range (n + 1), X k ω)) := rfl
  rw [hmean]
  exact cramer_ldp_euclidean hindep (fun k ↦ (hlaw k).identDistrib (hlaw 0)) (hlaw 0)
    (zero_mem_interior_mvIntegrableExpSet_lpJointLaw5 hp)

private lemma lpLDP5_coord_eq_zero_null {p : ℝ} (hp : 1 ≤ p) (b : Bool) (k : ℕ) :
    lpLDPMeasure5 p {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) |
      (if b then (ω.2 k).1 else (ω.2 k).2) = 0} = 0 := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  let proj : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ if b then (ω.2 k).1 else (ω.2 k).2
  have hproj_meas : Measurable proj := by
    cases b <;> dsimp [proj]
    · exact measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
    · exact measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
  have hmap : (lpLDPMeasure5 p).map proj = genGaussianV2Measure p := by
    have hmeas_sel : Measurable (fun q : ℝ × ℝ ↦ if b then q.1 else q.2) := by
      cases b <;> dsimp <;> fun_prop
    calc (lpLDPMeasure5 p).map proj
        = ((lpLDPMeasure5 p).map (fun ω ↦ ω.2 k)).map (fun q : ℝ × ℝ ↦ if b then q.1 else q.2) :=
          (Measure.map_map hmeas_sel ((measurable_pi_apply k).comp measurable_snd)).symm
      _ = ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map
            (fun q : ℝ × ℝ ↦ if b then q.1 else q.2) := by
          rw [lpLDPMeasure5_map_coordPair hp k]
      _ = genGaussianV2Measure p := by
          cases b
          · exact Measure.snd_prod
          · exact Measure.fst_prod
  have hset : {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | proj ω = 0} = proj ⁻¹' {0} := rfl
  rw [hset, ← Measure.map_apply hproj_meas (measurableSet_singleton 0), hmap,
    genGaussianV2Measure_singleton_zero p]

private lemma lpSampleMean5_apply (p : ℝ) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) (i : Fin 5) :
    lpSampleMean5 p n ω i =
      (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (lpPairVec5 p (ω.2 k)) i := by
  rw [lpSampleMean5_def, PiLp.smul_apply, smul_eq_mul]
  congr 1
  induction Finset.range (n + 1) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Almost sure membership in $\mathcal{E}$** (`20261026_distance.tex`, Section 5.1, lines
1090–1106): for $p \ge 2$ and every $n \in \mathbb{N}$, the 5D empirical mean `lpSampleMean5 p n`
lies in `lpEffectiveSet5` almost surely under `lpLDPMeasure5 p`. -/
theorem ae_mem_lpEffectiveSet5_sampleMean {p : ℝ} (hp : 2 ≤ p) (n : ℕ) :
    ∀ᵐ ω ∂(lpLDPMeasure5 p), lpSampleMean5 p n ω ∈ lpEffectiveSet5 := by
  have hp1 : 1 ≤ p := by linarith
  have h1 : ∀ᵐ ω ∂(lpLDPMeasure5 p), (ω.2 0).1 ≠ 0 :=
    ae_iff.mpr (by simpa using lpLDP5_coord_eq_zero_null hp1 true 0)
  have h2 : ∀ᵐ ω ∂(lpLDPMeasure5 p), (ω.2 0).2 ≠ 0 :=
    ae_iff.mpr (by simpa using lpLDP5_coord_eq_zero_null hp1 false 0)
  filter_upwards [h1, h2] with ω hω1 hω2
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hv0 : lpSampleMean5 p n ω 0 = (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ω.2 k).1 ^ 2 := by
    rw [lpSampleMean5_apply]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sq_abs]
  have hv1 : lpSampleMean5 p n ω 1 = (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ω.2 k).2 ^ 2 := by
    rw [lpSampleMean5_apply]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sq_abs]
  have hv2 : lpSampleMean5 p n ω 2 =
      (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ω.2 k).1 * (ω.2 k).2 := by
    rw [lpSampleMean5_apply]; simp
  have hv3 : lpSampleMean5 p n ω 3 =
      (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω.2 k).1| ^ p := by
    rw [lpSampleMean5_apply]; simp
  have hv4 : lpSampleMean5 p n ω 4 =
      (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω.2 k).2| ^ p := by
    rw [lpSampleMean5_apply]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0]
    exact mul_nonneg hinv_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [hv1]
    exact mul_nonneg hinv_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [hv0, hv1, hv2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
      (fun k ↦ (ω.2 k).1) (fun k ↦ (ω.2 k).2)
    have hmul : ((n + 1 : ℝ)⁻¹) ^ 2 *
        (∑ k ∈ Finset.range (n + 1), (ω.2 k).1 * (ω.2 k).2) ^ 2 ≤
        ((n + 1 : ℝ)⁻¹) ^ 2 *
        ((∑ k ∈ Finset.range (n + 1), (ω.2 k).1 ^ 2) *
          (∑ k ∈ Finset.range (n + 1), (ω.2 k).2 ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    calc ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ω.2 k).1 * (ω.2 k).2) ^ 2
        = ((n + 1 : ℝ)⁻¹) ^ 2 * (∑ k ∈ Finset.range (n + 1), (ω.2 k).1 * (ω.2 k).2) ^ 2 := by
          ring
      _ ≤ ((n + 1 : ℝ)⁻¹) ^ 2 *
            ((∑ k ∈ Finset.range (n + 1), (ω.2 k).1 ^ 2) *
              (∑ k ∈ Finset.range (n + 1), (ω.2 k).2 ^ 2)) := hmul
      _ = ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ω.2 k).1 ^ 2) *
            ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ω.2 k).2 ^ 2) := by ring
  · rw [hv3]
    refine mul_pos hinv_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hω1) p) ?_)
    exact Finset.single_le_sum (f := fun k ↦ |(ω.2 k).1| ^ p)
      (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_range.mpr (Nat.succ_pos n))
  · rw [hv4]
    refine mul_pos hinv_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hω2) p) ?_)
    exact Finset.single_le_sum (f := fun k ↦ |(ω.2 k).2| ^ p)
      (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_range.mpr (Nat.succ_pos n))

/-! ### 3. Closure of $\mathcal{E}$, Rate Blowup Outside $\mathcal{E}$, and Subspace LDP -/

/-- Closure characterization of the effective state set $\mathcal{E}$ (`20261026_distance.tex`,
Section 5.1, lines 1134–1138):
$\overline{\mathcal{E}} = \{(a, b, c, u, v) \in \mathbb{R}^5 : a, b \ge 0,\ c^2 \le ab,\ u, v \ge
0\}$.
-/
theorem closure_lpEffectiveSet5_eq :
    closure lpEffectiveSet5 =
      {v : EuclideanSpace ℝ (Fin 5) |
        0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 ≤ v 0 * v 1 ∧ 0 ≤ v 3 ∧ 0 ≤ v 4} := by
  let C : Set (EuclideanSpace ℝ (Fin 5)) :=
    {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 ≤ v 0 * v 1 ∧ 0 ≤ v 3 ∧ 0 ≤ v 4}
  have hC_closed : IsClosed C := by
    have hc (i : Fin 5) : Continuous (fun v : EuclideanSpace ℝ (Fin 5) ↦ v i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i
    have h0 : IsClosed {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 0} :=
      isClosed_Ici.preimage (hc 0)
    have h1 : IsClosed {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 1} :=
      isClosed_Ici.preimage (hc 1)
    have h2 : IsClosed {v : EuclideanSpace ℝ (Fin 5) | v 2 ^ 2 - v 0 * v 1 ≤ 0} :=
      isClosed_Iic.preimage (((hc 2).pow 2).sub ((hc 0).mul (hc 1)))
    have h3 : IsClosed {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 3} :=
      isClosed_Ici.preimage (hc 3)
    have h4 : IsClosed {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 4} :=
      isClosed_Ici.preimage (hc 4)
    have hC_eq : C = {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 0} ∩
        ({v | (0 : ℝ) ≤ v 1} ∩ ({v | v 2 ^ 2 - v 0 * v 1 ≤ 0} ∩
          ({v | (0 : ℝ) ≤ v 3} ∩ {v | (0 : ℝ) ≤ v 4}))) := by
      ext v
      simp only [C, mem_inter_iff, mem_ofPred_eq, sub_nonpos]
    rw [hC_eq]
    exact h0.inter (h1.inter (h2.inter (h3.inter h4)))
  refine Subset.antisymm (closure_minimal (fun v hv ↦ ?_) hC_closed) fun v hv ↦ ?_
  · exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1.le, hv.2.2.2.2.le⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let diff : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 (fun i : Fin 5 ↦ if i = 3 ∨ i = 4 then δ else 0)
    let w : EuclideanSpace ℝ (Fin 5) := v + diff
    have hw_mem : w ∈ lpEffectiveSet5 := by
      have hw0 : w 0 = v 0 := by simp [w, diff]
      have hw1 : w 1 = v 1 := by simp [w, diff]
      have hw2 : w 2 = v 2 := by simp [w, diff]
      have hw3 : w 3 = v 3 + δ := by simp [w, diff]
      have hw4 : w 4 = v 4 + δ := by simp [w, diff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hw0]; exact hv.1
      · rw [hw1]; exact hv.2.1
      · rw [hw0, hw1, hw2]; exact hv.2.2.1
      · rw [hw3]; linarith [hv.2.2.2.1]
      · rw [hw4]; linarith [hv.2.2.2.2]
    have hdist : dist v w < ε := by
      rw [dist_eq_norm, show v - w = -diff by simp [w], norm_neg, EuclideanSpace.norm_eq,
        Fin.sum_univ_five]
      have hsq : ∑ i : Fin 5, ‖diff i‖ ^ 2 = 2 * δ ^ 2 := by
        simp only [Fin.sum_univ_five, diff, Real.norm_eq_abs, sq_abs]
        norm_num
        ring
      have hsum_eq : (‖diff 0‖ ^ 2 + ‖diff 1‖ ^ 2 + ‖diff 2‖ ^ 2 + ‖diff 3‖ ^ 2 + ‖diff 4‖ ^ 2) =
          2 * δ ^ 2 := by
        simpa [Fin.sum_univ_five] using hsq
      rw [hsum_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hδ.le]
      have hsqrt2 : Real.sqrt 2 < 2 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      dsimp only [δ]
      nlinarith
    exact ⟨w, hw_mem, hdist⟩

private lemma mvCramerRate_lpJointLaw5_eq_top_of_notMem_closure {p : ℝ} (hp : 2 ≤ p)
    {v : EuclideanSpace ℝ (Fin 5)} (hv : v ∉ closure lpEffectiveSet5) :
    ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v = ∞ := by
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl v hv
  have hball_disj : ∀ n : ℕ,
      ((lpLDPMeasure5 p).map (lpSampleMean5 p n)) (Metric.ball v δ) = 0 := by
    intro n
    have hsub : Metric.ball v δ ⊆ lpEffectiveSet5ᶜ := fun y hy hyE ↦
      hball_sub hy (subset_closure hyE)
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply (measurable_lpSampleMean5 p n) measurableSet_lpEffectiveSet5.compl]
    exact ae_iff.mp (ae_mem_lpEffectiveSet5_sampleMean hp n)
  have hlow := (hasLDP_lpJoint5_sampleMean hp).1.lower_bound (Metric.ball v δ) Metric.isOpen_ball
  have hliminf :
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((lpLDPMeasure5 p).map (lpSampleMean5 p n)) (Metric.ball v δ))) atTop = ⊥ := by
    have hbot (n : ℕ) :
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (((lpLDPMeasure5 p).map (lpSampleMean5 p n)) (Metric.ball v δ)) = ⊥ := by
      rw [hball_disj n, ENNReal.log_zero,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr (inv_pos.mpr (by positivity))))]
    simp_rw [hbot, liminf_const]
  rw [hliminf] at hlow
  have hinf_top : (⨅ y ∈ Metric.ball v δ, ProbabilityTheory.mvCramerRate (lpJointLaw5 p) y) =
    ⊤ := by
    by_contra hne
    lift (⨅ y ∈ Metric.ball v δ, ProbabilityTheory.mvCramerRate (lpJointLaw5 p) y) to ℝ≥0
      using hne with a ha
    exact not_le_of_gt (EReal.bot_lt_coe (-((a : ℝ≥0) : ℝ))) hlow
  exact top_le_iff.mp (hinf_top ▸ biInf_le (ProbabilityTheory.mvCramerRate (lpJointLaw5 p))
    (Metric.mem_ball_self hδ))

private lemma mvCramerRate_lpJointLaw5_eq_top_of_coord_zero {p : ℝ} (hp : 2 ≤ p)
    {v : EuclideanSpace ℝ (Fin 5)} (useFst : Bool)
    (hv0 : (if useFst then v 3 else v 4) = 0) :
    ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v = ∞ := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  let idx : Fin 5 := if useFst then 3 else 4
  have hθ_bound (lam : ℝ) (hlam : 0 < lam) :
      ENNReal.ofReal ((1 / p) * Real.log (1 + lam)) ≤
        ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v := by
    let θ : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 (fun i : Fin 5 ↦ if i = idx then -lam else 0)
    have hinner_v : ⟪θ, v⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single idx]
      · cases useFst <;> simp_all [θ, idx]
      · intro b _ hb
        simp [θ, hb]
      · intro hmem; exact absurd (Finset.mem_univ idx) hmem
    have hinner_pair (q : ℝ × ℝ) :
        ⟪θ, lpPairVec5 p q⟫_ℝ = -lam * |(if useFst then q.1 else q.2)| ^ p := by
      rw [PiLp.inner_apply, Finset.sum_eq_single idx]
      · cases useFst <;> simp [θ, idx] <;> ring
      · intro b _ hb
        simp [θ, hb]
      · intro hmem; exact absurd (Finset.mem_univ idx) hmem
    have hint1d :
        Integrable (fun x : ℝ ↦ Real.exp (-lam * |x| ^ p)) (genGaussianV2Measure p) :=
      integrable_exp_mul_rpow_genGaussianV2 hp1 (by linarith)
    have hint_prod :
        Integrable (fun q : ℝ × ℝ ↦ Real.exp (-lam * |(if useFst then q.1 else q.2)| ^ p))
          ((genGaussianV2Measure p).prod (genGaussianV2Measure p)) := by
      cases useFst <;> dsimp
      · exact (integrable_const (1 : ℝ)).mul_prod hint1d |>.congr
          (ae_of_all _ fun q ↦ by simp)
      · exact hint1d.mul_prod (integrable_const (1 : ℝ)) |>.congr
          (ae_of_all _ fun q ↦ by simp)
    have hθ_mem : θ ∈ ProbabilityTheory.mvIntegrableExpSet (lpJointLaw5 p) := by
      rw [ProbabilityTheory.mem_mvIntegrableExpSet_iff, lpJointLaw5_def]
      have hfn_meas :
          AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 5) ↦ Real.exp ⟪θ, z⟫_ℝ)
            (((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p)) :=
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
      rw [integrable_map_measure hfn_meas (measurable_lpPairVec5 p).aemeasurable]
      exact hint_prod.congr (ae_of_all _ fun q ↦ by simp [hinner_pair q])
    have hint_eq :
        ∫ z : EuclideanSpace ℝ (Fin 5), Real.exp ⟪θ, z⟫_ℝ ∂(lpJointLaw5 p) =
          (1 + lam) ^ (-(1 / p)) := by
      have hfn_meas :
          AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 5) ↦ Real.exp ⟪θ, z⟫_ℝ)
            (((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p)) :=
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
      rw [lpJointLaw5_def,
        MeasureTheory.integral_map (measurable_lpPairVec5 p).aemeasurable hfn_meas]
      have hcongr :
          ∫ q : ℝ × ℝ, Real.exp ⟪θ, lpPairVec5 p q⟫_ℝ
              ∂((genGaussianV2Measure p).prod (genGaussianV2Measure p)) =
            ∫ q : ℝ × ℝ, Real.exp (-lam * |(if useFst then q.1 else q.2)| ^ p)
              ∂((genGaussianV2Measure p).prod (genGaussianV2Measure p)) :=
        integral_congr_ae (ae_of_all _ fun q ↦ by simp [hinner_pair q])
      rw [hcongr]
      have h1d_eq :
          ∫ q : ℝ × ℝ, Real.exp (-lam * |(if useFst then q.1 else q.2)| ^ p)
              ∂((genGaussianV2Measure p).prod (genGaussianV2Measure p)) =
            ∫ x : ℝ, Real.exp (-lam * |x| ^ p) ∂(genGaussianV2Measure p) := by
        cases useFst <;> dsimp
        · have hmul :
              (fun q : ℝ × ℝ ↦ Real.exp (-lam * |q.2| ^ p)) =
                fun q : ℝ × ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) q.1 *
                  (fun y : ℝ ↦ Real.exp (-lam * |y| ^ p)) q.2 := by ext; simp
          rw [hmul, MeasureTheory.integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
            (fun y : ℝ ↦ Real.exp (-lam * |y| ^ p)), integral_const, probReal_univ, smul_eq_mul,
            mul_one, one_mul]
        · have hmul :
              (fun q : ℝ × ℝ ↦ Real.exp (-lam * |q.1| ^ p)) =
                fun q : ℝ × ℝ ↦ (fun x : ℝ ↦ Real.exp (-lam * |x| ^ p)) q.1 *
                  (fun _ : ℝ ↦ (1 : ℝ)) q.2 := by ext; simp
          rw [hmul, MeasureTheory.integral_prod_mul (fun x : ℝ ↦ Real.exp (-lam * |x| ^ p))
            (fun _ : ℝ ↦ (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul,
            mul_one, mul_one]
      rw [h1d_eq, integral_exp_mul_rpow_genGaussianV2 hp1 (by linarith : -lam < 1), sub_neg_eq_add]
    have hcgf : ProbabilityTheory.mvCgf (lpJointLaw5 p) θ = -(1 / p) * Real.log (1 + lam) := by
      rw [ProbabilityTheory.mvCgf_def, hint_eq, Real.log_rpow (by linarith)]
    have hle := ProbabilityTheory.le_mvCramerRate_of_mem hθ_mem v
    rwa [hinner_v, hcgf, zero_sub, neg_mul, neg_neg] at hle
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let lam : ℝ := Real.exp (p * ((M : ℝ) + 1))
  have hlam : 0 < lam := Real.exp_pos _
  have hlog : p * ((M : ℝ) + 1) < Real.log (1 + lam) := by
    calc p * ((M : ℝ) + 1) = Real.log lam := (Real.log_exp _).symm
      _ < Real.log (1 + lam) := Real.log_lt_log hlam (by linarith)
  have hM_lt : (M : ℝ) ≤ (1 / p) * Real.log (1 + lam) := by
    have h1 : (M : ℝ) + 1 < (1 / p) * Real.log (1 + lam) := by
      rw [one_div, lt_inv_mul_iff₀ hp0]
      exact hlog
    linarith
  exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hM_lt).trans (hθ_bound lam hlam)

/-- **Rate blowup outside $\mathcal{E}$** (`20261026_distance.tex`, Section 5.1, lines 1109–1170):
for $p \ge 2$ and every $v \notin \mathcal{E}$, `mvCramerRate (lpJointLaw5 p) v = ∞`. -/
theorem mvCramerRate_lpJointLaw5_eq_top_of_notMem {p : ℝ} (hp : 2 ≤ p)
    {v : EuclideanSpace ℝ (Fin 5)} (hv : v ∉ lpEffectiveSet5) :
    ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v = ∞ := by
  by_cases hv_cl : v ∈ closure lpEffectiveSet5
  · rw [closure_lpEffectiveSet5_eq] at hv_cl
    rcases hv_cl with ⟨hv0, hv1, hv2, hv3, hv4⟩
    have h34 : v 3 = 0 ∨ v 4 = 0 := by
      by_contra hne
      push Not at hne
      exact hv ⟨hv0, hv1, hv2, lt_of_le_of_ne hv3 (Ne.symm hne.1),
        lt_of_le_of_ne hv4 (Ne.symm hne.2)⟩
    rcases h34 with h3 | h4
    · exact mvCramerRate_lpJointLaw5_eq_top_of_coord_zero hp true h3
    · exact mvCramerRate_lpJointLaw5_eq_top_of_coord_zero hp false h4
  · exact mvCramerRate_lpJointLaw5_eq_top_of_notMem_closure hp hv_cl

/-- **5D Cramér LDP restricted to the effective domain $\mathcal{E}$** (`20261026_distance.tex`,
Section 5.1, lines 1172–1182): for $p \ge 2$, the empirical means `lpSampleMean5 p n` restricted
to `lpEffectiveSet5` (`Subtype (· ∈ lpEffectiveSet5)`) satisfy an LDP with speed $n + 1$ and good
rate function `fun v ↦ mvCramerRate (lpJointLaw5 p) v.1`. -/
theorem hasLDP_lpJoint5_subspace {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ ((lpLDPMeasure5 p).map (lpSampleMean5 p n)).comap Subtype.val)
        (fun v : lpEffectiveSet5 ↦ ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v.1) ∧
      IsGoodRateFunction
        (fun v : lpEffectiveSet5 ↦ ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v.1) := by
  obtain ⟨hldp, hgood⟩ := hasLDP_lpJoint5_sampleMean hp
  refine hasLDP_subspace_of_eq_top hldp hgood measurableSet_lpEffectiveSet5 ?_
    (fun v hv ↦ mvCramerRate_lpJointLaw5_eq_top_of_notMem hp hv)
  intro n
  rw [Measure.map_apply (measurable_lpSampleMean5 p n) measurableSet_lpEffectiveSet5.compl]
  exact ae_iff.mp (ae_mem_lpEffectiveSet5_sampleMean hp n)

end Papers.arxiv_2512_24367
