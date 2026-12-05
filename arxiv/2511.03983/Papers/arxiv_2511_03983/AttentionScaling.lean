module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Menezes, Barbara Su, Xinze Feng,
   Yehya Farhat, Hamza Shili, Anastasios Kyrillidis, "TwIST: Rigging the Lottery in Transformers
   with Independent Subnetwork Training", arXiv:2511.03983 (v1),
   https://arxiv.org/abs/2511.03983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03983.RandomMoments

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Multi-Head Attention Subnetwork Scaling Laws and Non-Vacuity (`arXiv:2511.03983v1`)

This module formalizes the multi-head attention subnetwork scaling results from Appendix A of
`arXiv:2511.03983v1` and constructs canonical non-vacuity witnesses for both random multi-head
attention initialization and a complete `PreLNTransformerLayer`.

## Main declarations

- `Papers.«arxiv-2511.03983».mhaWeightPair`, `Papers.«arxiv-2511.03983».mhaWeightPair_def`:
  coordinate weight pair `(headWeights, C_attn)` of a `MultiHeadAttention` layer.
- `Papers.«arxiv-2511.03983».mhaSubnet_eval_eq_sum`,
  `Papers.«arxiv-2511.03983».evalZeroBiasHead_memLp_two`,
  `Papers.«arxiv-2511.03983».identDistrib_evalZeroBiasHead`:
  bilinear expansion, `L²` integrability, and distributional symmetry across attention heads.
- `Papers.«arxiv-2511.03983».mhaSubnet_expected_norm_sq_of_memLp`,
  `Papers.«arxiv-2511.03983».attn_squared_scale_factor`,
  `Papers.«arxiv-2511.03983».attn_squared_scale_factor_castLE`:
  exact squared-norm scaling (`thm:attn_squared_scale_factor`).
- `Papers.«arxiv-2511.03983».mhaSubnet_component_integral_zero`,
  `Papers.«arxiv-2511.03983».mhaSubnet_component_memLp_two`,
  `Papers.«arxiv-2511.03983».mhaSubnet_component_variance`,
  `Papers.«arxiv-2511.03983».attn_subset_out_variance_of_memLp`,
  `Papers.«arxiv-2511.03983».attn_subset_out_variance`:
  componentwise zero mean and exact variance scaling (`lma:attn_subset_out`, proved identically
  without uniform-softmax approximation).
- `Papers.«arxiv-2511.03983».AttnSample`, `Papers.«arxiv-2511.03983».attnInitMeasure`,
  `Papers.«arxiv-2511.03983».attnSampleX`, `Papers.«arxiv-2511.03983».attnSampleM`,
  `Papers.«arxiv-2511.03983».exists_mha_he_init_nonvacuous`,
  `Papers.«arxiv-2511.03983».exists_preLNTransformerLayer_nonvacuous`:
  canonical product Gaussian realization and non-degenerate Pre-LN Transformer witness.

## Source correspondence

- `submission.tex`: `thm:attn_squared_scale_factor` (lines
  869–888) and `lma:attn_subset_out` (lines 890–911), `arXiv:2511.03983v1`.

## Formalization notes

- None in this module (`lma:attn_subset_out` holds identically without the uniform-softmax
  approximation used in the source proof; see `Papers/arxiv-2511.03983/README.md` for
  downstream claims `lma:attn_variance` and `thm:attn_scale_factor`).
-/

public section

namespace Papers.arxiv_2511_03983

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped NNReal ENNReal

/-! ### Multi-Head Attention Weight Extraction and Bridge Lemmas -/

section MHABridges

/-- Extract all weight matrices of a `MultiHeadAttention` layer as a pure function pair
`(headWeights, C_attn)` equipped with canonical `MeasurableSpace.pi`. -/
def mhaWeightPair {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) :
    (Fin H → (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
      (Fin d_head → Fin d_model → ℝ)) × (Fin d_model → Fin (H * d_head) → ℝ) :=
  (fun h ↦ mhaHeadWeights M h, mhaWoWeights M)

lemma mhaWeightPair_def {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) :
    mhaWeightPair M = (fun h ↦ mhaHeadWeights M h, mhaWoWeights M) := by rfl

/-- Componentwise expansion of a zero-bias `mhaSubnet` evaluation as a linear combination of
zero-bias single-head evaluations multiplied by the selected columns of `M.wo`. -/
theorem mhaSubnet_eval_eq_sum {H H' d_model d_head N : ℕ}
    {M : MultiHeadAttention H d_model d_head d_head} (hzero : IsZeroBiasMHA M)
    (ι : Fin H' ↪ Fin H) (X : Fin N → Fin d_model → ℝ) (i : Fin N) (k : Fin d_model) :
    (mhaSubnet M ι).eval (fullMask N N) X X i k =
      ∑ r : Fin (H' * d_head),
        let p := finProdFinEquiv.symm r
        M.wo.weight k (finProdFinEquiv (ι p.1, p.2)) *
          evalZeroBiasHead (mhaHeadWeights M (ι p.1)) X i p.2 := by
  have hwo : M.wo.bias = 0 := ((isZeroBiasMHA_iff M).mp hzero).1
  rw [MultiHeadAttention.eval_apply, AffineLayer.eval_apply, mhaSubnet_wo_bias, hwo,
    Pi.zero_apply, add_zero]
  simp only [Matrix.mulVec, dotProduct, mhaSubnet_wo_weight,
    MultiHeadAttention.concatHeads_apply, mhaSubnet_heads]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hhead := congrFun (congrFun
    (evalZeroBiasHead_eq_head_eval M hzero X (ι (finProdFinEquiv.symm r).1)) i)
    (finProdFinEquiv.symm r).2
  rw [← hhead]

private lemma aemeasurable_mhaHeadWeights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H d_model d_head : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    (hM : IsMHAHeInit P M) (h : Fin H) :
    AEMeasurable (fun ω ↦ mhaHeadWeights (M ω) h) P := by
  have hproj := (((isMHAHeInit_iff P M).mp hM).2.2.1 h).2
  have h0 : AEMeasurable (fun ω ↦ (mhaHeadWeights (M ω) h).1) P := by
    simpa only [mhaHeadProj_zero] using aemeasurable_of_isGaussianEntries (hproj 0)
  have h1 : AEMeasurable (fun ω ↦ (mhaHeadWeights (M ω) h).2.1) P := by
    simpa only [mhaHeadProj_one] using aemeasurable_of_isGaussianEntries (hproj 1)
  have h2 : AEMeasurable (fun ω ↦ (mhaHeadWeights (M ω) h).2.2) P := by
    simpa only [mhaHeadProj_two] using aemeasurable_of_isGaussianEntries (hproj 2)
  exact h0.prodMk (h1.prodMk h2)

/-- Each coordinate of a He-initialized zero-bias attention head belongs to `L²(P)` whenever
`0 < N`, `X` has `L²(P)` entries, and `M` is independent of `X`. -/
theorem evalZeroBiasHead_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hN : 0 < N) (hM : IsMHAHeInit P M)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (h : Fin H) (i : Fin N) (a : Fin d_head) :
    MemLp (fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) h) (X ω) i a) 2 P := by
  have hM' := (isMHAHeInit_iff P M).mp hM
  have hX_meas : AEMeasurable X P := aemeasurable_pi_iff.mpr fun j ↦
    aemeasurable_pi_iff.mpr fun r ↦ (hx j r).aestronglyMeasurable.aemeasurable
  have heval_meas : AEStronglyMeasurable
      (fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) h) (X ω) i a) P := by
    have hm : Measurable (fun p :
        ((Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
          (Fin d_head → Fin d_model → ℝ)) × (Fin N → Fin d_model → ℝ) ↦
        evalZeroBiasHead p.1 p.2 i a) :=
      (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (measurable_evalZeroBiasHead hN))
    exact (hm.comp_aemeasurable
      ((aemeasurable_mhaHeadWeights hM h).prodMk hX_meas)).aestronglyMeasurable
  have hproj2 := (hM'.2.2.1 h).2 2
  have hbound_mem : MemLp
      (fun ω ↦ ∑ j : Fin N, ∑ r : Fin d_model, |((M ω).heads h).wv.weight a r| * |X ω j r|)
      2 P := by
    refine memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun r _ ↦ ?_
    have hwv_mem : MemLp (fun ω ↦ ((M ω).heads h).wv.weight a r) 2 P := by
      have heq : (fun ω ↦ ((M ω).heads h).wv.weight a r) = fun ω ↦ mhaHeadProj (M ω) h 2 a r :=
        funext fun ω ↦ by rw [mhaHeadProj_two, mhaHeadWeights_def]
      rw [heq]; exact memLp_gaussian_entry hproj2 a r 2 (by simp)
    have hprod_meas : AEStronglyMeasurable
        (fun ω ↦ |((M ω).heads h).wv.weight a r| * |X ω j r|) P :=
      (continuous_abs.comp_aestronglyMeasurable hwv_mem.aestronglyMeasurable).mul
        (continuous_abs.comp_aestronglyMeasurable (hx j r).aestronglyMeasurable)
    rw [memLp_two_iff_integrable_sq hprod_meas]
    have hφ : Measurable (fun p :
        (Fin H → (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
          (Fin d_head → Fin d_model → ℝ)) × (Fin d_model → Fin (H * d_head) → ℝ) ↦
        (p.1 h).2.2 a r ^ 2) := by fun_prop
    have hψ : Measurable (fun x : Fin N → Fin d_model → ℝ ↦ x j r ^ 2) := by fun_prop
    have hind_sq : IndepFun (fun ω ↦ ((M ω).heads h).wv.weight a r ^ 2)
        (fun ω ↦ X ω j r ^ 2) P := by
      simpa only [Function.comp_def, mhaWeightPair_def, mhaHeadWeights_def] using hindep.comp hφ hψ
    refine (hind_sq.integrable_mul hwv_mem.integrable_sq (hx j r).integrable_sq).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply]; rw [mul_pow, sq_abs, sq_abs]
  refine hbound_mem.of_le heval_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hzero := (isZeroBiasMHA_iff (M ω)).mp (hM'.1 ω)
  have hhead_eq := congrFun (congrFun (evalZeroBiasHead_eq_head_eval (M ω) (hM'.1 ω) (X ω) h) i) a
  have hsum_nonneg : 0 ≤ ∑ j : Fin N, ∑ r : Fin d_model,
      |((M ω).heads h).wv.weight a r| * |X ω j r| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg, hhead_eq,
    AttentionHead.eval_apply, scaledDotProductAttention_apply, fullMask_def]
  calc
    |∑ j : Fin N, attentionWeights (fullMask N N)
        (fun r ↦ ((M ω).heads h).wq.eval (X ω r))
        (fun r ↦ ((M ω).heads h).wk.eval (X ω r)) i j *
        ((M ω).heads h).wv.eval (X ω j) a|
      ≤ ∑ j : Fin N, |attentionWeights (fullMask N N)
          (fun r ↦ ((M ω).heads h).wq.eval (X ω r))
          (fun r ↦ ((M ω).heads h).wk.eval (X ω r)) i j *
          ((M ω).heads h).wv.eval (X ω j) a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, attentionWeights (fullMask N N)
          (fun r ↦ ((M ω).heads h).wq.eval (X ω r))
          (fun r ↦ ((M ω).heads h).wk.eval (X ω r)) i j *
          |((M ω).heads h).wv.eval (X ω j) a| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (attentionWeights_nonneg _ _ _ i j)]
    _ ≤ ∑ j : Fin N, 1 * |((M ω).heads h).wv.eval (X ω j) a| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (attentionWeights_le_one _ _ _ i j) (abs_nonneg _)
    _ = ∑ j : Fin N, |∑ r : Fin d_model, ((M ω).heads h).wv.weight a r * X ω j r| :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [one_mul, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
            (hzero.2 h).2.2, Pi.zero_apply, add_zero]
    _ ≤ ∑ j : Fin N, ∑ r : Fin d_model, |((M ω).heads h).wv.weight a r| * |X ω j r| :=
        Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)

/-- Under `IsMHAHeInit` and independence of weights from `X`, any two heads produce identically
distributed sequence outputs `evalZeroBiasHead (mhaHeadWeights (M ω) h) (X ω)`. -/
theorem identDistrib_evalZeroBiasHead {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hN : 0 < N) (hM : IsMHAHeInit P M)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P) (h h' : Fin H) :
    IdentDistrib (fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) h) (X ω))
      (fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) h') (X ω)) P P := by
  have hM' := (isMHAHeInit_iff P M).mp hM
  have : IsProbabilityMeasure P := hM'.2.1.isProbabilityMeasure
  let v_qkv : ℝ≥0 := ⟨1 / (d_model : ℝ), by positivity⟩
  let unc : (Fin d_head × Fin d_model → ℝ) → (Fin d_head → Fin d_model → ℝ) := fun f a b ↦ f (a, b)
  have hunc_meas : Measurable unc := by fun_prop
  let μ_mat : Measure (Fin d_head → Fin d_model → ℝ) :=
    (Measure.pi fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 v_qkv).map unc
  have hproj_law : ∀ (k : Fin H) (c : Fin 3),
      HasLaw (fun ω ↦ mhaHeadProj (M ω) k c) μ_mat P := by
    intro k c
    have hg := (isGaussianEntries_iff P _ _).mp ((hM'.2.2.1 k).2 c)
    have hpi : HasLaw (fun ω (p : Fin d_head × Fin d_model) ↦ mhaHeadProj (M ω) k c p.1 p.2)
        (Measure.pi fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 v_qkv) P :=
      hg.1.hasLaw_pi fun p ↦ hg.2 p.1 p.2
    have hcomp : unc ∘ (fun ω (p : Fin d_head × Fin d_model) ↦ mhaHeadProj (M ω) k c p.1 p.2) =
        fun ω ↦ mhaHeadProj (M ω) k c := rfl
    refine ⟨hcomp ▸ hunc_meas.comp_aemeasurable hpi.aemeasurable, ?_⟩
    rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable hunc_meas.aemeasurable hpi.aemeasurable,
      hpi.map_eq]
  have hhead_law : ∀ k : Fin H,
      HasLaw (fun ω c ↦ mhaHeadProj (M ω) k c) (Measure.pi fun _ : Fin 3 ↦ μ_mat) P :=
    fun k ↦ (hM'.2.2.1 k).1.hasLaw_pi (hproj_law k)
  let pack : (Fin 3 → Fin d_head → Fin d_model → ℝ) →
      (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
        (Fin d_head → Fin d_model → ℝ) := fun g ↦ (g 0, g 1, g 2)
  have hid_w : IdentDistrib (fun ω ↦ mhaHeadWeights (M ω) h)
      (fun ω ↦ mhaHeadWeights (M ω) h') P P := by
    have hcomp := ((hhead_law h).identDistrib (hhead_law h')).comp
      (by fun_prop : Measurable pack)
    have hpack_eq : ∀ k : Fin H,
        (fun ω ↦ pack (fun c ↦ mhaHeadProj (M ω) k c)) = fun ω ↦ mhaHeadWeights (M ω) k := by
      intro k; ext ω : 1; dsimp only [pack]; rw [mhaHeadProj_zero, mhaHeadProj_one, mhaHeadProj_two]
    simpa only [Function.comp_def, hpack_eq] using hcomp
  have hx_meas : AEMeasurable X P := aemeasurable_pi_iff.mpr fun j ↦
    aemeasurable_pi_iff.mpr fun r ↦ (hx j r).aestronglyMeasurable.aemeasurable
  have hind_k : ∀ k : Fin H, IndepFun (fun ω ↦ mhaHeadWeights (M ω) k) X P := by
    intro k
    have hφ : Measurable (fun p :
        (Fin H → (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
          (Fin d_head → Fin d_model → ℝ)) × (Fin d_model → Fin (H * d_head) → ℝ) ↦
        p.1 k) := by fun_prop
    simpa only [Function.comp_def, mhaWeightPair_def, id_eq] using hindep.comp hφ measurable_id
  exact (hid_w.prodMk (IdentDistrib.refl hx_meas) (hind_k h) (hind_k h')).comp
    (measurable_evalZeroBiasHead hN)

end MHABridges

/-! ### Multi-Head Attention Squared Scale Factor (`thm:attn_squared_scale_factor`) -/

section MHASquaredScaling

private lemma mhaSubnet_C_isGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    (hM : IsMHAHeInit P M) (ι : Fin H' ↪ Fin H) :
    IsGaussianEntries P
      (fun ω (k : Fin d_model) (r : Fin (H' * d_head)) ↦
        let p := finProdFinEquiv.symm r
        (M ω).wo.weight k (finProdFinEquiv (ι p.1, p.2)))
      ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩ := by
  have hWo' := (isGaussianEntries_iff P _ _).mp ((isMHAHeInit_iff P M).mp hM).2.2.2.1
  let g : Fin d_model × Fin (H' * d_head) → Fin d_model × Fin (H * d_head) :=
    fun q ↦ (q.1, finProdFinEquiv (ι (finProdFinEquiv.symm q.2).1, (finProdFinEquiv.symm q.2).2))
  have hg_inj : Function.Injective g := fun q₁ q₂ hq ↦ by
    have h2' := finProdFinEquiv.injective (Prod.ext_iff.mp hq).2
    exact Prod.ext (Prod.ext_iff.mp hq).1 (finProdFinEquiv.symm.injective
      (Prod.ext (ι.injective (Prod.ext_iff.mp h2').1) (Prod.ext_iff.mp h2').2))
  refine (isGaussianEntries_iff P _ _).mpr ⟨?_, fun k r ↦ ?_⟩
  · simpa only [Function.comp_def, g, mhaWoWeights_def] using hWo'.1.precomp hg_inj
  · simpa only [mhaWoWeights_def] using hWo'.2 k _

private lemma mhaSubnet_indepFun_wo_heads {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hN : 0 < N) (hM : IsMHAHeInit P M)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) :
    IndepFun
      (fun ω (k : Fin d_model) (r : Fin (H' * d_head)) ↦
        let p := finProdFinEquiv.symm r
        (M ω).wo.weight k (finProdFinEquiv (ι p.1, p.2)))
      (fun ω (r : Fin (H' * d_head)) ↦
        let p := finProdFinEquiv.symm r
        evalZeroBiasHead (mhaHeadWeights (M ω) (ι p.1)) (X ω) i p.2) P := by
  have hM' := (isMHAHeInit_iff P M).mp hM
  have : IsProbabilityMeasure P := hM'.2.1.isProbabilityMeasure
  have hx_meas : AEMeasurable X P := aemeasurable_pi_iff.mpr fun j ↦
    aemeasurable_pi_iff.mpr fun r ↦ (hx j r).aestronglyMeasurable.aemeasurable
  have hHeads_meas : AEMeasurable (fun ω h ↦ mhaHeadWeights (M ω) h) P :=
    aemeasurable_pi_iff.mpr fun h ↦ aemeasurable_mhaHeadWeights hM h
  have hind_pair : IndepFun (fun ω ↦ (X ω, fun h ↦ mhaHeadWeights (M ω) h))
      (fun ω ↦ mhaWoWeights (M ω)) P := by
    have hind' : IndepFun X (fun ω ↦ (fun h ↦ mhaHeadWeights (M ω) h, mhaWoWeights (M ω))) P := by
      simpa only [mhaWeightPair_def] using hindep.symm
    exact indepFun_prod_left_of_indepFun_prod_right hx_meas hHeads_meas
      (aemeasurable_of_isGaussianEntries hM'.2.2.2.1) hind' hM'.2.2.2.2
  have hφ : Measurable (fun C : Fin d_model → Fin (H * d_head) → ℝ ↦
      fun (k : Fin d_model) (r : Fin (H' * d_head)) ↦
        let p := finProdFinEquiv.symm r
        C k (finProdFinEquiv (ι p.1, p.2))) := by fun_prop
  have hψ : Measurable (fun q : (Fin N → Fin d_model → ℝ) ×
      (Fin H → (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
        (Fin d_head → Fin d_model → ℝ)) ↦
      fun r : Fin (H' * d_head) ↦
        let p := finProdFinEquiv.symm r
        evalZeroBiasHead (q.2 (ι p.1)) q.1 i p.2) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    dsimp only
    have h1 : Measurable (fun q : (Fin N → Fin d_model → ℝ) ×
        (Fin H → (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
          (Fin d_head → Fin d_model → ℝ)) ↦
        (q.2 (ι (finProdFinEquiv.symm r).1), q.1)) :=
      ((measurable_pi_apply (ι (finProdFinEquiv.symm r).1)).comp measurable_snd).prodMk
        measurable_fst
    exact ((measurable_pi_apply (finProdFinEquiv.symm r).2).comp
      ((measurable_pi_apply i).comp (measurable_evalZeroBiasHead hN))).comp h1
  simpa only [Function.comp_def, mhaWoWeights_def] using hind_pair.symm.comp hφ hψ

private lemma mhaSubnet_head_sq_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N) (hM : IsMHAHeInit P M)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) :
    ∑ r : Fin (H' * d_head),
      ∫ ω, (evalZeroBiasHead (mhaHeadWeights (M ω) (ι (finProdFinEquiv.symm r).1))
        (X ω) i (finProdFinEquiv.symm r).2) ^ 2 ∂P =
      (H' : ℝ) * ∑ a : Fin d_head,
        ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) ⟨0, hH⟩) (X ω) i a ^ 2 ∂P := by
  have hsum : (∑ r : Fin (H' * d_head),
      ∫ ω, (evalZeroBiasHead (mhaHeadWeights (M ω) (ι (finProdFinEquiv.symm r).1))
        (X ω) i (finProdFinEquiv.symm r).2) ^ 2 ∂P) =
      ∑ h' : Fin H', ∑ a : Fin d_head,
        ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) (ι h')) (X ω) i a ^ 2 ∂P := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
  have hid : ∀ (h' : Fin H') (a : Fin d_head),
      ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) (ι h')) (X ω) i a ^ 2 ∂P =
        ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) ⟨0, hH⟩) (X ω) i a ^ 2 ∂P := fun h' a ↦ by
    have hcomp := (identDistrib_evalZeroBiasHead hN hM hx hindep (ι h') ⟨0, hH⟩).comp
      (((measurable_pi_apply a).comp (measurable_pi_apply i)).pow_const 2)
    simpa only [Function.comp_def] using hcomp.integral_eq
  rw [hsum]
  simp_rw [hid, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma mhaSubnet_expected_norm_sq_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) :
    ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P =
      (d_model : ℝ) * (1 / ((H * d_head : ℕ) : ℝ)) * ((H' : ℝ) * ∑ a : Fin d_head,
        ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) ⟨0, hH⟩) (X ω) i a ^ 2 ∂P) := by
  have hzero : ∀ ω, IsZeroBiasMHA (M ω) := ((isMHAHeInit_iff P M).mp hM).1
  let C' : Ω → Fin d_model → Fin (H' * d_head) → ℝ := fun ω k r ↦
    let p := finProdFinEquiv.symm r
    (M ω).wo.weight k (finProdFinEquiv (ι p.1, p.2))
  let A' : Ω → Fin (H' * d_head) → ℝ := fun ω r ↦
    let p := finProdFinEquiv.symm r
    evalZeroBiasHead (mhaHeadWeights (M ω) (ι p.1)) (X ω) i p.2
  have hA'_mem : ∀ r, MemLp (fun ω ↦ A' ω r) 2 P := fun r ↦
    evalZeroBiasHead_memLp_two hN hM hx hindep (ι (finProdFinEquiv.symm r).1) i
      (finProdFinEquiv.symm r).2
  have heval :
      (fun ω ↦ ‖WithLp.toLp 2
        ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2) =
        fun ω ↦ ‖WithLp.toLp 2 (fun k ↦ ∑ r : Fin (H' * d_head), C' ω k r * A' ω r)‖ ^ 2 := by
    ext ω; congr 2; ext k; exact mhaSubnet_eval_eq_sum (hzero ω) ι (X ω) i k
  rw [heval, preActivation_expected_norm_sq_of_memLp hA'_mem (mhaSubnet_C_isGaussian hM ι)
    (mhaSubnet_indepFun_wo_heads hN hM hx hindep ι i)]
  have hnorm_A : (fun ω ↦ ‖WithLp.toLp 2 (A' ω)‖ ^ 2) =
      fun ω ↦ ∑ r : Fin (H' * d_head), A' ω r ^ 2 := funext fun ω ↦ EuclideanSpace.real_norm_sq_eq _
  rw [hnorm_A, integral_finsetSum _ fun r _ ↦ (hA'_mem r).integrable_sq,
    mhaSubnet_head_sq_sum_eq hH hN hM hx hindep ι i]
  rfl

private lemma mhaSubnet_id {H d_model d_k d_v : ℕ} (M : MultiHeadAttention H d_model d_k d_v) :
    mhaSubnet M (Equiv.refl (Fin H)).toEmbedding = M := by
  ext <;> simp only [mhaSubnet_heads, mhaSubnet_wo_weight, mhaSubnet_wo_bias,
    Equiv.coe_toEmbedding, Equiv.refl_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Expected squared row norm scaling for a multi-head attention subnetwork under `L²` input
entries (`thm:attn_squared_scale_factor`, `submission.tex:869-888`). -/
theorem mhaSubnet_expected_norm_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) :
    ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P =
      ((H' : ℝ) / (H : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 ((M ω).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P := by
  let ι_id : Fin H ↪ Fin H := (Equiv.refl (Fin H)).toEmbedding
  have hsub := mhaSubnet_expected_norm_sq_formula hH hN hx hM hindep ι i
  have hfull := mhaSubnet_expected_norm_sq_formula hH hN hx hM hindep ι_id i
  have hM_id : (fun ω ↦ ‖WithLp.toLp 2 ((mhaSubnet (M ω) ι_id).eval
      (fullMask N N) (X ω) (X ω) i)‖ ^ 2) =
      fun ω ↦ ‖WithLp.toLp 2 ((M ω).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 := by
    ext ω; rw [mhaSubnet_id]
  rw [hM_id] at hfull
  rw [hsub, hfull]
  field_simp [Nat.cast_ne_zero.mpr hH.ne']

/-- Multi-head attention squared scale factor (`thm:attn_squared_scale_factor`,
`submission.tex:869-888`) for `N(0, I)` Gaussian input sequence `X`. -/
theorem attn_squared_scale_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hX : IsGaussianEntries P (fun ω j r ↦ X ω j r) 1) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) :
    ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P =
      ((H' : ℝ) / (H : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 ((M ω).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P :=
  mhaSubnet_expected_norm_sq_of_memLp hH hN
    (fun j r ↦ memLp_gaussian_entry hX j r 2 (by simp)) hM hindep ι i

/-- Multi-head attention squared scale factor specialized to prefix head selection
`Fin.castLEEmb hsub`. -/
theorem attn_squared_scale_factor_castLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} (hsub : H' ≤ H)
    {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hX : IsGaussianEntries P (fun ω j r ↦ X ω j r) 1) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P) (i : Fin N) :
    ∫ ω, ‖WithLp.toLp 2 ((mhaSubnet (M ω) (Fin.castLEEmb hsub)).eval
        (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P =
      ((H' : ℝ) / (H : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 ((M ω).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P :=
  attn_squared_scale_factor hH hN hX hM hindep (Fin.castLEEmb hsub) i

/-- Second-moment preservation under TwIST activation scaling `scaleSubnetOutput`
(`submission.tex:345-347` squared): scaling a non-empty MHA subnetwork output by
`√(H / H')` exactly restores the expected squared row norm of the full layer. -/
theorem mhaSubnet_scaleSubnetOutput_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hH' : 0 < H') (hN : 0 < N)
    (hX : IsGaussianEntries P (fun ω j r ↦ X ω j r) 1) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) :
    ∫ ω, ‖WithLp.toLp 2 (scaleSubnetOutput H H'
        ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω)) i)‖ ^ 2 ∂P =
      ∫ ω, ‖WithLp.toLp 2 ((M ω).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 ∂P := by
  let c : ℝ := Real.sqrt ((H : ℝ) / (H' : ℝ))
  have hc_sq : c ^ 2 = (H : ℝ) / (H' : ℝ) := Real.sq_sqrt (by positivity)
  have hnorm : (fun ω ↦ ‖WithLp.toLp 2 (scaleSubnetOutput H H'
      ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω)) i)‖ ^ 2) =
      fun ω ↦ c ^ 2 * ‖WithLp.toLp 2
        ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i)‖ ^ 2 := by
    ext ω
    have hvec : WithLp.toLp 2 (scaleSubnetOutput H H'
        ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω)) i) =
        c • WithLp.toLp 2 ((mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i) := by
      ext k; simp [scaleSubnetOutput_apply, c]
    rw [hvec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [hnorm, integral_const_mul, hc_sq, attn_squared_scale_factor hH hN hX hM hindep ι i]
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hH'_ne : (H' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH'.ne'
  field_simp [hH_ne, hH'_ne]

end MHASquaredScaling

/-! ### Multi-Head Attention Output Component Variance (`lma:attn_subset_out`) -/

section MHAVariance

private lemma mhaSubnet_row_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hN : 0 < N)
    (hx : ∀ j r, MemLp (fun ω ↦ X ω j r) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) (j : Fin d_model) :
    let C' : Ω → Fin d_model → Fin (H' * d_head) → ℝ := fun ω k r ↦
      let p := finProdFinEquiv.symm r
      (M ω).wo.weight k (finProdFinEquiv (ι p.1, p.2))
    let A' : Ω → Fin (H' * d_head) → ℝ := fun ω r ↦
      let p := finProdFinEquiv.symm r
      evalZeroBiasHead (mhaHeadWeights (M ω) (ι p.1)) (X ω) i p.2
    iIndepFun (fun r ω ↦ C' ω j r) P ∧
      (∀ r, HasLaw (fun ω ↦ C' ω j r)
        (gaussianReal 0 ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩) P) ∧
      (∀ r, MemLp (fun ω ↦ A' ω r) 2 P) ∧
      IndepFun (fun ω r ↦ C' ω j r) A' P ∧
      (∀ ω, (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j =
        ∑ r : Fin (H' * d_head), C' ω j r * A' ω r) := by
  intro C' A'
  have hzero : ∀ ω, IsZeroBiasMHA (M ω) := ((isMHAHeInit_iff P M).mp hM).1
  have hC' := (isGaussianEntries_iff P C' _).mp (mhaSubnet_C_isGaussian hM ι)
  have hA'_mem : ∀ r, MemLp (fun ω ↦ A' ω r) 2 P := fun r ↦
    evalZeroBiasHead_memLp_two hN hM hx hindep (ι (finProdFinEquiv.symm r).1) i
      (finProdFinEquiv.symm r).2
  exact ⟨hC'.1.precomp (g := fun r : Fin (H' * d_head) ↦ (j, r)) fun _ _ h ↦ (Prod.mk.inj h).2,
    fun r ↦ hC'.2 j r, hA'_mem,
    (mhaSubnet_indepFun_wo_heads hN hM hx hindep ι i).comp (measurable_pi_apply j) measurable_id,
    fun ω ↦ mhaSubnet_eval_eq_sum (hzero ω) ι (X ω) i j⟩

/-- Every output entry of a He-initialized multi-head attention subnetwork has zero
expectation. -/
theorem mhaSubnet_component_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hN : 0 < N)
    (hx : ∀ r k, MemLp (fun ω ↦ X ω r k) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) (j : Fin d_model) :
    ∫ ω, (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j ∂P = 0 := by
  obtain ⟨_, hC_law, hA_mem, hind_row, heval⟩ := mhaSubnet_row_setup hN hx hM hindep ι i j
  rw [show (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j) = _ from
    funext heval]
  exact integral_sum_mul_eq_zero hC_law hA_mem hind_row

/-- Every output entry of a He-initialized multi-head attention subnetwork belongs to `L²(P)`. -/
theorem mhaSubnet_component_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hN : 0 < N)
    (hx : ∀ r k, MemLp (fun ω ↦ X ω r k) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) (j : Fin d_model) :
    MemLp (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j) 2 P := by
  obtain ⟨_, hC_law, hA_mem, hind_row, heval⟩ := mhaSubnet_row_setup hN hx hM hindep ι i j
  rw [show (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j) = _ from
    funext heval]
  exact memLp_sum_mul_two hC_law hA_mem hind_row

/-- Exact componentwise variance formula for a He-initialized multi-head attention subnetwork. -/
theorem mhaSubnet_component_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hx : ∀ r k, MemLp (fun ω ↦ X ω r k) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) (j : Fin d_model) :
    variance (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j) P =
      ((H' : ℝ) / ((H * d_head : ℕ) : ℝ)) * ∑ a : Fin d_head,
        ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) ⟨0, hH⟩) (X ω) i a ^ 2 ∂P := by
  rw [variance_of_integral_eq_zero
    (mhaSubnet_component_memLp_two hN hx hM hindep ι i j).aemeasurable
    (mhaSubnet_component_integral_zero hN hx hM hindep ι i j)]
  obtain ⟨hrow_iIndep, hC_law, hA_mem, hind_row, heval⟩ :=
    mhaSubnet_row_setup hN hx hM hindep ι i j
  have hsq :
      (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j ^ 2) =
        fun ω ↦ (∑ r : Fin (H' * d_head),
          let p := finProdFinEquiv.symm r
          (M ω).wo.weight j (finProdFinEquiv (ι p.1, p.2)) *
            evalZeroBiasHead (mhaHeadWeights (M ω) (ι p.1)) (X ω) i p.2) ^ 2 :=
    funext fun ω ↦ congrArg (· ^ 2) (heval ω)
  rw [hsq, integral_sum_mul_sq_eq hrow_iIndep hC_law hA_mem hind_row,
    mhaSubnet_head_sq_sum_eq hH hN hM hx hindep ι i]
  change (1 / ((H * d_head : ℕ) : ℝ)) * ((H' : ℝ) * _) = _
  ring

/-- Multi-head attention subset output variance scaling (`lma:attn_subset_out`,
`submission.tex:890-911`) under general `L²` input entries, proved identically without uniform
softmax approximation. -/
theorem attn_subset_out_variance_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hx : ∀ r k, MemLp (fun ω ↦ X ω r k) 2 P) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) (j : Fin d_model) :
    variance (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j) P =
      ((H' : ℝ) / (H : ℝ)) *
        variance (fun ω ↦ (M ω).eval (fullMask N N) (X ω) (X ω) i j) P := by
  let ι_id : Fin H ↪ Fin H := (Equiv.refl (Fin H)).toEmbedding
  have hsub := mhaSubnet_component_variance hH hN hx hM hindep ι i j
  have hfull := mhaSubnet_component_variance hH hN hx hM hindep ι_id i j
  have hM_id : (fun ω ↦ (mhaSubnet (M ω) ι_id).eval (fullMask N N) (X ω) (X ω) i j) =
      fun ω ↦ (M ω).eval (fullMask N N) (X ω) (X ω) i j := by ext ω; rw [mhaSubnet_id]
  rw [hM_id] at hfull
  rw [hsub, hfull, ← mul_assoc, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hH.ne')]

/-- Multi-head attention subset output variance scaling (`lma:attn_subset_out`,
`submission.tex:890-911`) for `N(0, I)` Gaussian input sequence `X`, holding identically without
uniform softmax approximation. -/
theorem attn_subset_out_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H H' d_model d_head N : ℕ} {M : Ω → MultiHeadAttention H d_model d_head d_head}
    {X : Ω → Fin N → Fin d_model → ℝ} (hH : 0 < H) (hN : 0 < N)
    (hX : IsGaussianEntries P (fun ω j r ↦ X ω j r) 1) (hM : IsMHAHeInit P M)
    (hindep : IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P)
    (ι : Fin H' ↪ Fin H) (i : Fin N) (j : Fin d_model) :
    variance (fun ω ↦ (mhaSubnet (M ω) ι).eval (fullMask N N) (X ω) (X ω) i j) P =
      ((H' : ℝ) / (H : ℝ)) *
        variance (fun ω ↦ (M ω).eval (fullMask N N) (X ω) (X ω) i j) P :=
  attn_subset_out_variance_of_memLp hH hN
    (fun r k ↦ memLp_gaussian_entry hX r k 2 (by simp)) hM hindep ι i j

end MHAVariance

/-! ### Canonical Non-Vacuity and Pre-LN Transformer Layer Witness -/

section NonVacuity

/-- Canonical product sample space for an `N(0, I)` input matrix `X ∈ ℝ^{N × d_model}` and a
He-initialized multi-head attention layer with `H` heads of dimension `d_head`. -/
abbrev AttnSample (H N d_model d_head : ℕ) : Type :=
  (Fin N × Fin d_model → ℝ) ×
    (Fin H × Fin 3 × Fin d_head × Fin d_model → ℝ) ×
    (Fin d_model × Fin (H * d_head) → ℝ)

/-- Canonical product probability measure for `AttnSample`: `N(0, 1)` input entries,
`N(0, 1 / d_model)` query/key/value weights, and `N(0, 1 / (H * d_head))` output projection. -/
noncomputable def attnInitMeasure (H N d_model d_head : ℕ) :
    Measure (AttnSample H N d_model d_head) :=
  (gaussianPi (Fin N × Fin d_model) 1).prod
    ((gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
        ⟨1 / (d_model : ℝ), by positivity⟩).prod
      (gaussianPi (Fin d_model × Fin (H * d_head))
        ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩))

lemma attnInitMeasure_def (H N d_model d_head : ℕ) :
    attnInitMeasure H N d_model d_head =
      (gaussianPi (Fin N × Fin d_model) 1).prod
        ((gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
            ⟨1 / (d_model : ℝ), by positivity⟩).prod
          (gaussianPi (Fin d_model × Fin (H * d_head))
            ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩)) := by rfl

/-- `attnInitMeasure H N d_model d_head` is a probability measure. -/
instance isProbabilityMeasure_attnInitMeasure (H N d_model d_head : ℕ) :
    IsProbabilityMeasure (attnInitMeasure H N d_model d_head) := by
  rw [attnInitMeasure_def]
  have := isProbabilityMeasure_gaussianPi (Fin N × Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
    ⟨1 / (d_model : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (H * d_head))
    ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩
  infer_instance

/-- Input sequence coordinate random matrix on `AttnSample`. -/
def attnSampleX {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head) :
    Fin N → Fin d_model → ℝ := fun j r ↦ ω.1 (j, r)

lemma attnSampleX_def {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head) :
    attnSampleX ω = fun j r ↦ ω.1 (j, r) := by rfl

@[simp, grind =]
lemma attnSampleX_apply {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head)
    (j : Fin N) (r : Fin d_model) : attnSampleX ω j r = ω.1 (j, r) := by rfl

/-- Multi-head attention coordinate projection on `AttnSample`. -/
def attnSampleM (H N d_model d_head : ℕ) (ω : AttnSample H N d_model d_head) :
    MultiHeadAttention H d_model d_head d_head where
  heads h :=
    { wq := { weight := Matrix.of fun a b ↦ ω.2.1 (h, 0, a, b), bias := 0 }
      wk := { weight := Matrix.of fun a b ↦ ω.2.1 (h, 1, a, b), bias := 0 }
      wv := { weight := Matrix.of fun a b ↦ ω.2.1 (h, 2, a, b), bias := 0 } }
  wo := { weight := Matrix.of fun k r ↦ ω.2.2 (k, r), bias := 0 }

@[simp, grind =]
lemma attnSampleM_wq_weight {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head)
    (h : Fin H) (a : Fin d_head) (b : Fin d_model) :
    ((attnSampleM H N d_model d_head ω).heads h).wq.weight a b = ω.2.1 (h, 0, a, b) := by rfl

@[simp, grind =]
lemma attnSampleM_wk_weight {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head)
    (h : Fin H) (a : Fin d_head) (b : Fin d_model) :
    ((attnSampleM H N d_model d_head ω).heads h).wk.weight a b = ω.2.1 (h, 1, a, b) := by rfl

@[simp, grind =]
lemma attnSampleM_wv_weight {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head)
    (h : Fin H) (a : Fin d_head) (b : Fin d_model) :
    ((attnSampleM H N d_model d_head ω).heads h).wv.weight a b = ω.2.1 (h, 2, a, b) := by rfl

@[simp, grind =]
lemma attnSampleM_wo_weight {H N d_model d_head : ℕ} (ω : AttnSample H N d_model d_head)
    (k : Fin d_model) (r : Fin (H * d_head)) :
    (attnSampleM H N d_model d_head ω).wo.weight k r = ω.2.2 (k, r) := by rfl

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  have h1 : (μ.prod ν).map (fun p : α × β ↦ (p.1, p.2)) = μ.prod ν := Measure.map_id
  rw [h1, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul,
    measure_univ, one_smul]

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → Ω'}
    (hf : MeasurePreserving f P Q) {g₁ : Ω' → α} {g₂ : Ω' → β}
    (hg₁ : AEMeasurable g₁ Q) (hg₂ : AEMeasurable g₂ Q) (hind : IndepFun g₁ g₂ Q) :
    IndepFun (g₁ ∘ f) (g₂ ∘ f) P := by
  have hg₁' : AEMeasurable g₁ (P.map f) := hf.map_eq.symm ▸ hg₁
  have hg₂' : AEMeasurable g₂ (P.map f) := hf.map_eq.symm ▸ hg₂
  have hg12' : AEMeasurable (fun y ↦ (g₁ y, g₂ y)) (P.map f) := hf.map_eq.symm ▸ hg₁.prodMk hg₂
  rw [indepFun_iff_map_prod_eq_prod_map_map (hg₁'.comp_aemeasurable hf.aemeasurable)
    (hg₂'.comp_aemeasurable hf.aemeasurable)]
  have hp1 : P.map (g₁ ∘ f) = Q.map g₁ := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg₁' hf.aemeasurable, hf.map_eq]
  have hp2 : P.map (g₂ ∘ f) = Q.map g₂ := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg₂' hf.aemeasurable, hf.map_eq]
  have hpair : P.map (fun ω ↦ ((g₁ ∘ f) ω, (g₂ ∘ f) ω)) = Q.map (fun y ↦ (g₁ y, g₂ y)) := by
    change P.map ((fun y ↦ (g₁ y, g₂ y)) ∘ f) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg12' hf.aemeasurable, hf.map_eq]
  rw [hpair, hp1, hp2]
  exact (indepFun_iff_map_prod_eq_prod_map_map hg₁ hg₂).mp hind

private lemma isGaussianEntries_of_hasLaw_infinitePi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} {W : Ω → Fin m → Fin n → ℝ} {v : ℝ≥0}
    (hW : HasLaw (fun ω (p : Fin m × Fin n) ↦ W ω p.1 p.2) (gaussianPi (Fin m × Fin n) v) P) :
    IsGaussianEntries P W v := by
  rw [isGaussianEntries_iff]
  refine ⟨?_, fun i j ↦ ?_⟩
  · have hpi : HasLaw (fun ω p ↦ W ω p.1 p.2)
        (Measure.infinitePi fun _ : Fin m × Fin n ↦ gaussianReal 0 v) P := by
      simpa only [gaussianPi_def] using hW
    have hcoord : ∀ p : Fin m × Fin n, HasLaw (fun ω ↦ W ω p.1 p.2) (gaussianReal 0 v) P :=
      fun p ↦ (measurePreserving_eval_infinitePi
        (fun _ : Fin m × Fin n ↦ gaussianReal 0 v) p).hasLaw.comp hpi
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord hpi.aemeasurable).mpr hpi
  · have hev : HasLaw (fun f : Fin m × Fin n → ℝ ↦ f (i, j)) (gaussianReal 0 v)
        (gaussianPi (Fin m × Fin n) v) := by
      rw [gaussianPi_def]
      exact (measurePreserving_eval_infinitePi
        (fun _ : Fin m × Fin n ↦ gaussianReal 0 v) (i, j)).hasLaw
    exact hev.comp hW

private lemma iIndepFun_of_measurePreserving_infinitePi {Ω ι : Type*} {α β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {f : Ω → ∀ i, α i}
    (hf : MeasurePreserving f P (Measure.infinitePi μ)) {X : ∀ i, α i → β i}
    (hX : ∀ i, Measurable (X i)) :
    iIndepFun (fun i ω ↦ X i (f ω i)) P := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω ↦ X i (f ω i))
    fun i ↦ (hX i).comp ((measurable_pi_apply i).comp hf.measurable)).mpr ?_
  have heq : (fun ω i ↦ X i (f ω i)) = (fun u i ↦ X i (u i)) ∘ f := rfl
  rw [heq, ← Measure.map_map (by fun_prop) hf.measurable, hf.map_eq,
    Measure.infinitePi_map_pi _ hX]
  congrm Measure.infinitePi fun i ↦ ?_
  have heqi : (fun ω ↦ X i (f ω i)) = X i ∘ (fun u : ∀ j, α j ↦ u i) ∘ f := rfl
  rw [heqi, ← Measure.map_map (hX i) ((measurable_pi_apply i).comp hf.measurable),
    ← Measure.map_map (measurable_pi_apply i) hf.measurable, hf.map_eq,
    Measure.infinitePi_map_eval]

/-- The canonical input matrix `attnSampleX` has i.i.d. `N(0, 1)` entries on
`attnInitMeasure`. -/
theorem isGaussianEntries_attnSampleX (H N d_model d_head : ℕ) :
    IsGaussianEntries (attnInitMeasure H N d_model d_head)
      (fun ω j r ↦ attnSampleX ω j r) 1 := by
  have := isProbabilityMeasure_gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
    ⟨1 / (d_model : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (H * d_head))
    ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩
  have hmp : MeasurePreserving (fun ω : AttnSample H N d_model d_head ↦ ω.1)
      (attnInitMeasure H N d_model d_head) (gaussianPi (Fin N × Fin d_model) 1) := by
    rw [attnInitMeasure_def]; exact measurePreserving_fst
  have hlaw : HasLaw (fun ω (p : Fin N × Fin d_model) ↦ attnSampleX ω p.1 p.2)
      (gaussianPi (Fin N × Fin d_model) 1) (attnInitMeasure H N d_model d_head) := by
    simpa only [attnSampleX_apply] using hmp.hasLaw
  exact isGaussianEntries_of_hasLaw_infinitePi hlaw

/-- The canonical multi-head attention layer `attnSampleM` satisfies `IsMHAHeInit` on
`attnInitMeasure`. -/
theorem isMHAHeInit_attnSampleM (H N d_model d_head : ℕ) :
    IsMHAHeInit (attnInitMeasure H N d_model d_head) (attnSampleM H N d_model d_head) := by
  let v_qkv : ℝ≥0 := ⟨1 / (d_model : ℝ), by positivity⟩
  let v_wo : ℝ≥0 := ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin N × Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) v_qkv
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (H * d_head)) v_wo
  have hmp_snd : MeasurePreserving (Prod.snd : AttnSample H N d_model d_head → _)
      (attnInitMeasure H N d_model d_head)
      ((gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) v_qkv).prod
        (gaussianPi (Fin d_model × Fin (H * d_head)) v_wo)) := by
    rw [attnInitMeasure_def]; exact measurePreserving_snd
  have hmp_qkv : MeasurePreserving (fun ω : AttnSample H N d_model d_head ↦ ω.2.1)
      (attnInitMeasure H N d_model d_head)
      (gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) v_qkv) :=
    measurePreserving_fst.comp hmp_snd
  have hmp_wo : MeasurePreserving (fun ω : AttnSample H N d_model d_head ↦ ω.2.2)
      (attnInitMeasure H N d_model d_head) (gaussianPi (Fin d_model × Fin (H * d_head)) v_wo) :=
    measurePreserving_snd.comp hmp_snd
  have hqkv_idx_law : ∀ idx : Fin H × Fin 3 × Fin d_head × Fin d_model,
      HasLaw (fun ω : AttnSample H N d_model d_head ↦ ω.2.1 idx) (gaussianReal 0 v_qkv)
        (attnInitMeasure H N d_model d_head) := fun idx ↦ by
    have hev : HasLaw (Function.eval idx) (gaussianReal 0 v_qkv)
        (gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) v_qkv) := by
      rw [gaussianPi_def]
      exact (measurePreserving_eval_infinitePi
        (fun _ : Fin H × Fin 3 × Fin d_head × Fin d_model ↦ gaussianReal 0 v_qkv) idx).hasLaw
    exact hev.comp hmp_qkv.hasLaw
  have hqkv_iIndep : iIndepFun
      (fun (idx : Fin H × Fin 3 × Fin d_head × Fin d_model)
        (ω : AttnSample H N d_model d_head) ↦ ω.2.1 idx)
      (attnInitMeasure H N d_model d_head) := by
    have hpi : HasLaw (fun (ω : AttnSample H N d_model d_head) idx ↦ ω.2.1 idx)
        (Measure.infinitePi fun _ : Fin H × Fin 3 × Fin d_head × Fin d_model ↦
          gaussianReal 0 v_qkv) (attnInitMeasure H N d_model d_head) := by
      simpa only [gaussianPi_def] using hmp_qkv.hasLaw
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hqkv_idx_law hpi.aemeasurable).mpr hpi
  have hheads_iIndep : iIndepFun
      (fun h ω ↦ mhaHeadWeights (attnSampleM H N d_model d_head ω) h)
      (attnInitMeasure H N d_model d_head) := by
    let e := MeasurableEquiv.curry (Fin H) (Fin 3 × Fin d_head × Fin d_model) ℝ
    have hcomp_mp : MeasurePreserving (e ∘ fun ω : AttnSample H N d_model d_head ↦ ω.2.1)
        (attnInitMeasure H N d_model d_head)
        (Measure.infinitePi fun _ : Fin H ↦
          Measure.infinitePi fun _ : Fin 3 × Fin d_head × Fin d_model ↦ gaussianReal 0 v_qkv) :=
      ⟨e.measurable.comp hmp_qkv.measurable, by
        rw [← Measure.map_map e.measurable hmp_qkv.measurable, hmp_qkv.map_eq, gaussianPi_def]
        exact Measure.infinitePi_map_curry (fun _ _ ↦ gaussianReal 0 v_qkv)⟩
    let packHead : (Fin 3 × Fin d_head × Fin d_model → ℝ) →
        (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
          (Fin d_head → Fin d_model → ℝ) :=
      fun g ↦ (fun a b ↦ g (0, a, b), fun a b ↦ g (1, a, b), fun a b ↦ g (2, a, b))
    have hind := iIndepFun_of_measurePreserving_infinitePi hcomp_mp (X := fun _ ↦ packHead)
      (fun _ ↦ by fun_prop)
    have heq : (fun h (ω : AttnSample H N d_model d_head) ↦
        packHead ((e ∘ fun ω' ↦ ω'.2.1) ω h)) =
        fun h ω ↦ mhaHeadWeights (attnSampleM H N d_model d_head ω) h := by
      ext h ω <;> simp [packHead, e, mhaHeadWeights_def]
    rwa [← heq]
  have hproj_all : ∀ h : Fin H,
      iIndepFun (fun c ω ↦ mhaHeadProj (attnSampleM H N d_model d_head ω) h c)
        (attnInitMeasure H N d_model d_head) ∧
      ∀ c, IsGaussianEntries (attnInitMeasure H N d_model d_head)
        (fun ω ↦ mhaHeadProj (attnSampleM H N d_model d_head ω) h c) v_qkv := by
    intro h
    have heq_proj : ∀ (c : Fin 3) (ω : AttnSample H N d_model d_head) (a : Fin d_head)
        (b : Fin d_model), mhaHeadProj (attnSampleM H N d_model d_head ω) h c a b =
        ω.2.1 (h, c, a, b) := fun c ω a b ↦ by fin_cases c <;> simp [mhaHeadWeights_def]
    refine ⟨?_, fun c ↦ ?_⟩
    · let e_h : Fin 3 × (Fin d_head × Fin d_model) → Fin H × Fin 3 × Fin d_head × Fin d_model :=
        fun p ↦ (h, p.1, p.2.1, p.2.2)
      have he_h_inj : Function.Injective e_h := fun p₁ p₂ hp ↦ by
        have h1 := (Prod.ext_iff.mp hp).2
        exact Prod.ext (Prod.ext_iff.mp h1).1 (Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).1
          (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).2)
      let e₃ := MeasurableEquiv.curry (Fin 3) (Fin d_head × Fin d_model) ℝ
      have hsub_meas : Measurable (fun (ω : AttnSample H N d_model d_head)
          (p : Fin 3 × (Fin d_head × Fin d_model)) ↦ ω.2.1 (e_h p)) := by fun_prop
      have hmp_sub : MeasurePreserving
          (e₃ ∘ fun (ω : AttnSample H N d_model d_head)
            (p : Fin 3 × (Fin d_head × Fin d_model)) ↦ ω.2.1 (e_h p))
          (attnInitMeasure H N d_model d_head)
          (Measure.infinitePi fun _ : Fin 3 ↦
            Measure.infinitePi fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 v_qkv) := by
        refine ⟨e₃.measurable.comp hsub_meas, ?_⟩
        rw [← Measure.map_map e₃.measurable hsub_meas]
        have h1 : (attnInitMeasure H N d_model d_head).map
            (fun (ω : AttnSample H N d_model d_head) (p : Fin 3 × (Fin d_head × Fin d_model)) ↦
              ω.2.1 (e_h p)) =
            Measure.infinitePi fun _ : Fin 3 × (Fin d_head × Fin d_model) ↦
              gaussianReal 0 v_qkv := by
          have hc : (fun (ω : AttnSample H N d_model d_head) p ↦ ω.2.1 (e_h p)) =
              (fun (g : Fin H × Fin 3 × Fin d_head × Fin d_model → ℝ) p ↦ g (e_h p)) ∘
                fun ω ↦ ω.2.1 := rfl
          rw [hc, ← Measure.map_map (by fun_prop) hmp_qkv.measurable, hmp_qkv.map_eq,
            gaussianPi_def]
          exact Measure.map_infinitePi_infinitePi_of_inj he_h_inj
        rw [h1]; exact Measure.infinitePi_map_curry (fun _ _ ↦ gaussianReal 0 v_qkv)
      let unc : (Fin d_head × Fin d_model → ℝ) → (Fin d_head → Fin d_model → ℝ) :=
        fun g a b ↦ g (a, b)
      have hind := iIndepFun_of_measurePreserving_infinitePi hmp_sub (X := fun _ ↦ unc)
        (fun _ ↦ by fun_prop)
      have heq : (fun c (ω : AttnSample H N d_model d_head) ↦
          unc ((e₃ ∘ fun ω' p ↦ ω'.2.1 (e_h p)) ω c)) =
          fun c ω ↦ mhaHeadProj (attnSampleM H N d_model d_head ω) h c := by
        ext c ω a b; exact (heq_proj c ω a b).symm
      rwa [← heq]
    · have hg_inj : Function.Injective (fun p : Fin d_head × Fin d_model ↦ (h, c, p.1, p.2)) :=
        fun p₁ p₂ hp ↦ Prod.ext
          (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hp).2).2).1
          (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hp).2).2).2
      refine (isGaussianEntries_iff _ _ _).mpr ⟨?_, fun a b ↦ ?_⟩
      · have heq_c : (fun (p : Fin d_head × Fin d_model) (ω : AttnSample H N d_model d_head) ↦
            mhaHeadProj (attnSampleM H N d_model d_head ω) h c p.1 p.2) =
            fun p ω ↦ ω.2.1 (h, c, p.1, p.2) := funext fun p ↦ funext fun ω ↦ heq_proj c ω p.1 p.2
        rw [heq_c]; exact hqkv_iIndep.precomp hg_inj
      · rw [show (fun ω ↦ mhaHeadProj (attnSampleM H N d_model d_head ω) h c a b) =
            fun ω ↦ ω.2.1 (h, c, a, b) from funext fun ω ↦ heq_proj c ω a b]
        exact hqkv_idx_law (h, c, a, b)
  have hwo_gauss : IsGaussianEntries (attnInitMeasure H N d_model d_head)
      (fun ω ↦ mhaWoWeights (attnSampleM H N d_model d_head ω)) v_wo := by
    have hlaw_wo : HasLaw (fun ω (p : Fin d_model × Fin (H * d_head)) ↦
          mhaWoWeights (attnSampleM H N d_model d_head ω) p.1 p.2)
        (gaussianPi (Fin d_model × Fin (H * d_head)) v_wo)
        (attnInitMeasure H N d_model d_head) := by
      simpa only [mhaWoWeights_def, attnSampleM_wo_weight] using hmp_wo.hasLaw
    exact isGaussianEntries_of_hasLaw_infinitePi hlaw_wo
  have hind_heads_wo : IndepFun
      (fun ω h ↦ mhaHeadWeights (attnSampleM H N d_model d_head ω) h)
      (fun ω ↦ mhaWoWeights (attnSampleM H N d_model d_head ω))
      (attnInitMeasure H N d_model d_head) := by
    have hind_pair := indepFun_comp_measurePreserving hmp_snd measurable_fst.aemeasurable
      measurable_snd.aemeasurable (indepFun_prod_fst_snd _ _)
    have hφ : Measurable (fun g : Fin H × Fin 3 × Fin d_head × Fin d_model → ℝ ↦
        fun h : Fin H ↦
          (fun a b ↦ g (h, 0, a, b), fun a b ↦ g (h, 1, a, b), fun a b ↦ g (h, 2, a, b))) := by
      fun_prop
    have hψ : Measurable (fun g : Fin d_model × Fin (H * d_head) → ℝ ↦
        fun k r ↦ g (k, r)) := by fun_prop
    simpa only [Function.comp_def, mhaHeadWeights_def, mhaWoWeights_def,
      attnSampleM_wq_weight, attnSampleM_wk_weight, attnSampleM_wv_weight,
      attnSampleM_wo_weight] using hind_pair.comp hφ hψ
  exact (isMHAHeInit_iff _ (attnSampleM H N d_model d_head)).mpr
    ⟨fun _ ↦ (isZeroBiasMHA_iff _).mpr ⟨rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩,
      hheads_iIndep, hproj_all, hwo_gauss, hind_heads_wo⟩

/-- On `attnInitMeasure`, the weights of `attnSampleM` are independent of `attnSampleX`. -/
theorem indepFun_attnSampleM_x (H N d_model d_head : ℕ) :
    IndepFun (fun ω ↦ mhaWeightPair (attnSampleM H N d_model d_head ω))
      (attnSampleX (H := H) (N := N) (d_model := d_model) (d_head := d_head))
      (attnInitMeasure H N d_model d_head) := by
  have := isProbabilityMeasure_gaussianPi (Fin N × Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
    ⟨1 / (d_model : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (H * d_head))
    ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩
  have hind_fs : IndepFun (Prod.snd : AttnSample H N d_model d_head → _) Prod.fst
      (attnInitMeasure H N d_model d_head) := by
    rw [attnInitMeasure_def]; exact (indepFun_prod_fst_snd _ _).symm
  have hφ : Measurable (fun p : (Fin H × Fin 3 × Fin d_head × Fin d_model → ℝ) ×
      (Fin d_model × Fin (H * d_head) → ℝ) ↦
      (fun h : Fin H ↦
        (fun a b ↦ p.1 (h, 0, a, b), fun a b ↦ p.1 (h, 1, a, b), fun a b ↦ p.1 (h, 2, a, b)),
       fun k r ↦ p.2 (k, r))) := by fun_prop
  have hψ : Measurable (fun g : Fin N × Fin d_model → ℝ ↦ fun j r ↦ g (j, r)) := by fun_prop
  have hcomp := hind_fs.comp hφ hψ
  have hX_eq : (fun (ω : AttnSample H N d_model d_head) j r ↦ ω.1 (j, r)) = attnSampleX :=
    funext fun ω ↦ (attnSampleX_def ω).symm
  simpa only [Function.comp_def, mhaWeightPair_def, mhaHeadWeights_def, mhaWoWeights_def,
    attnSampleM_wq_weight, attnSampleM_wk_weight, attnSampleM_wv_weight,
    attnSampleM_wo_weight, hX_eq] using hcomp

/-- Joint non-vacuity witness: for all positive dimensions `H, N, d_model, d_head`, every MHA
standing hypothesis is jointly inhabited on `AttnSample H N d_model d_head`. -/
theorem exists_mha_he_init_nonvacuous {H N d_model d_head : ℕ}
    (_ : 0 < H) (_ : 0 < N) (_ : 0 < d_model) (_ : 0 < d_head) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin N → Fin d_model → ℝ) (M : Ω → MultiHeadAttention H d_model d_head d_head),
      IsGaussianEntries P (fun ω j r ↦ X ω j r) 1 ∧ IsMHAHeInit P M ∧
        IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P :=
  ⟨AttnSample H N d_model d_head, inferInstance, attnInitMeasure H N d_model d_head, inferInstance,
    attnSampleX, attnSampleM H N d_model d_head,
    isGaussianEntries_attnSampleX H N d_model d_head,
    isMHAHeInit_attnSampleM H N d_model d_head,
    indepFun_attnSampleM_x H N d_model d_head⟩

/-- Concrete non-vacuity witness for `PreLNTransformerLayer 2 4 2 8` (`normAttn.gain = 1`,
`normFfn.gain = 1`, nonzero weights) with non-trivial attention residual, full layer evaluation,
and reduced-width subnetworks. -/
theorem exists_preLNTransformerLayer_nonvacuous :
    ∃ (L : PreLNTransformerLayer 2 4 2 8) (X : Fin 2 → Fin 4 → ℝ),
      L.normAttn.gain = 1 ∧ L.normFfn.gain = 1 ∧
      IsZeroBiasMHA L.selfAttn ∧ IsZeroBiasFFN L.ffn ∧
      L.selfAttn.wo.weight ≠ 0 ∧
      (∀ h, (L.selfAttn.heads h).wq.weight ≠ 0 ∧ (L.selfAttn.heads h).wk.weight ≠ 0 ∧
        (L.selfAttn.heads h).wv.weight ≠ 0) ∧
      L.ffn.fc1.weight ≠ 0 ∧ L.ffn.fc2.weight ≠ 0 ∧
      L.attnResidual 1 X ≠ X ∧
      L.eval NeuralNetwork.relu 1 X ≠ L.attnResidual 1 X ∧
      L.eval NeuralNetwork.relu 1 X ≠ 0 ∧
      (mhaSubnet L.selfAttn (Fin.castLEEmb (by decide : 1 ≤ 2))).eval
        (fullMask 2 2) X X ≠ 0 ∧
      (ffnSubnet L.ffn (Fin.castLEEmb (by decide : 4 ≤ 8))).eval
        NeuralNetwork.relu (X 0) ≠ 0 := by
  let L : PreLNTransformerLayer 2 4 2 8 :=
    { normAttn := { gain := 1, bias := 0 }
      selfAttn :=
        { heads := fun _ ↦
            { wq := { weight := Matrix.of fun _ b ↦ if b = 2 then 1 else 0, bias := 0 }
              wk := { weight := Matrix.of fun _ b ↦ if b = 2 then 1 else 0, bias := 0 }
              wv := { weight := Matrix.of fun _ b ↦ if b = 0 then 1 else 0, bias := 0 } }
          wo := { weight := 1, bias := 0 } }
      normFfn := { gain := 1, bias := 0 }
      ffn :=
        { fc1 := { weight := Matrix.of fun _ b ↦ if b = 0 then 1 else 0, bias := 0 }
          fc2 := { weight := Matrix.of fun _ _ ↦ 1, bias := 0 } } }
  let X : Fin 2 → Fin 4 → ℝ := ![ ![3, -1, -1, -1], ![-1, 3, -1, -1] ]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hXln0 : L.normAttn.eval 1 (X 0) = ![3 / 2, -1 / 2, -1 / 2, -1 / 2] := by
    have hm : coordMean (X 0) = 0 := by rw [coordMean_def, Fin.sum_univ_four]; norm_num [X]
    have hv : coordVar (X 0) = 3 := by rw [coordVar_def, hm, Fin.sum_univ_four]; norm_num [X]
    ext i; rw [LayerNormAffine.eval_apply, layerNorm_apply, hm, hv]
    fin_cases i <;> simp [L, X] <;> norm_num [hsqrt4]
  have hXln1 : L.normAttn.eval 1 (X 1) = ![-1 / 2, 3 / 2, -1 / 2, -1 / 2] := by
    have hm : coordMean (X 1) = 0 := by rw [coordMean_def, Fin.sum_univ_four]; norm_num [X]
    have hv : coordVar (X 1) = 3 := by rw [coordVar_def, hm, Fin.sum_univ_four]; norm_num [X]
    ext i; rw [LayerNormAffine.eval_apply, layerNorm_apply, hm, hv]
    fin_cases i <;> simp [L, X] <;> norm_num [hsqrt4]
  have hhead_const : ∀ (Y : Fin 2 → Fin 4 → ℝ), Y 0 2 = Y 1 2 → ∀ h a : Fin 2,
      (L.selfAttn.heads h).eval (fullMask 2 2) Y Y 0 a = (1 / 2 : ℝ) * (Y 0 0 + Y 1 0) := by
    intro Y hY2 h a
    have hscore : ∀ j : Fin 2, attentionScore 2
        ((L.selfAttn.heads h).wq.eval (Y 0)) ((L.selfAttn.heads h).wk.eval (Y j)) =
        (Y 0 2 * Y 0 2 + Y 0 2 * Y 0 2) / Real.sqrt 2 := by
      intro j; rw [attentionScore_def, Fin.sum_univ_two]
      fin_cases j <;> simp [L, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hY2]
    have hwt : ∀ j : Fin 2, attentionWeights (fullMask 2 2)
        (fun r ↦ (L.selfAttn.heads h).wq.eval (Y r))
        (fun r ↦ (L.selfAttn.heads h).wk.eval (Y r)) 0 j = 1 / 2 := by
      intro j
      rw [attentionWeights_of_mem _ _ _ _ (mem_fullMask 0 j), Finset.softmax_apply, fullMask_def,
        Fin.sum_univ_two, hscore j, hscore 0, hscore 1]
      have hexp := (Real.exp_pos ((Y 0 2 * Y 0 2 + Y 0 2 * Y 0 2) / Real.sqrt 2)).ne'
      field_simp [hexp]; ring
    rw [AttentionHead.eval_apply, scaledDotProductAttention_apply, fullMask_def, Fin.sum_univ_two,
      hwt 0, hwt 1]
    simp [L, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]; ring
  have hhead_val : ∀ h a : Fin 2, (L.selfAttn.heads h).eval (fullMask 2 2)
      (fun r ↦ L.normAttn.eval 1 (X r)) (fun r ↦ L.normAttn.eval 1 (X r)) 0 a = 1 / 2 := by
    intro h a
    rw [hhead_const _ (by rw [hXln0, hXln1]; norm_num) h a, hXln0, hXln1]; norm_num
  have hres0 : L.attnResidual 1 X 0 = ![7 / 2, -1 / 2, -1 / 2, -1 / 2] := by
    ext k
    rw [PreLNTransformerLayer.attnResidual_apply, Pi.add_apply, MultiHeadAttention.eval_apply,
      AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hcat : ∀ r : Fin (2 * 2), L.selfAttn.concatHeads (fullMask 2 2)
        (fun s ↦ L.normAttn.eval 1 (X s)) (fun s ↦ L.normAttn.eval 1 (X s)) 0 r = 1 / 2 :=
      fun r ↦ by rw [MultiHeadAttention.concatHeads_apply]; exact hhead_val _ _
    simp only [hcat]; fin_cases k <;> simp [L, X, Matrix.one_apply] <;> norm_num
  have hffnln0 : L.normFfn.eval 1 (L.attnResidual 1 X 0) = ![3 / 2, -1 / 2, -1 / 2, -1 / 2] := by
    have hm : coordMean (L.attnResidual 1 X 0) = 1 / 2 := by
      rw [hres0, coordMean_def, Fin.sum_univ_four]; norm_num
    have hv : coordVar (L.attnResidual 1 X 0) = 3 := by
      rw [coordVar_def, hm, hres0, Fin.sum_univ_four]; norm_num
    ext i; rw [LayerNormAffine.eval_apply, layerNorm_apply, hm, hv, hres0]
    fin_cases i <;> simp [L] <;> norm_num [hsqrt4]
  have heval00 : L.eval NeuralNetwork.relu 1 X 0 0 = 31 / 2 := by
    rw [PreLNTransformerLayer.eval_apply, Pi.add_apply, FeedForwardSublayer.eval_apply,
      AffineLayer.eval_apply, hffnln0, hres0]
    simp [L, Matrix.mulVec, dotProduct, NeuralNetwork.relu_def]; norm_num
  have hsub_mha : (mhaSubnet L.selfAttn (Fin.castLEEmb (by decide : 1 ≤ 2))).eval
      (fullMask 2 2) X X 0 0 = 1 := by
    have hhd : ∀ a : Fin 2, (L.selfAttn.heads 0).eval (fullMask 2 2) X X 0 a = 1 := fun a ↦ by
      rw [hhead_const X (by simp [X]) 0 a]; simp [X]; norm_num
    rw [MultiHeadAttention.eval_apply, AffineLayer.eval_apply, mhaSubnet_wo_bias,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [mhaSubnet_wo_weight, MultiHeadAttention.concatHeads_apply, mhaSubnet_heads]
    have hp0 : finProdFinEquiv.symm (0 : Fin (1 * 2)) = (0, 0) := by decide
    have hp1 : finProdFinEquiv.symm (1 : Fin (1 * 2)) = (0, 1) := by decide
    have hι0 : Fin.castLEEmb (by decide : 1 ≤ 2) 0 = (0 : Fin 2) := rfl
    have hf0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := by decide
    have hf1 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := by decide
    rw [hp0, hp1]
    dsimp only
    rw [hι0, hhd 0, hhd 1, hf0, hf1]
    simp [L]
  have hsub_ffn : (ffnSubnet L.ffn (Fin.castLEEmb (by decide : 4 ≤ 8))).eval
      NeuralNetwork.relu (X 0) 0 = 12 := by
    simp [L, X, FeedForwardSublayer.eval_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      NeuralNetwork.relu_def]; norm_num
  refine ⟨L, X, rfl, rfl, (isZeroBiasMHA_iff _).mpr ⟨rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩,
    (isZeroBiasFFN_iff _).mpr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; exact absurd (congrFun (congrFun h0 0) 0) (by simp [L])
  · intro h
    refine ⟨fun h0 ↦ absurd (congrFun (congrFun h0 0) 2) (by simp [L]),
      fun h0 ↦ absurd (congrFun (congrFun h0 0) 2) (by simp [L]),
      fun h0 ↦ absurd (congrFun (congrFun h0 0) 0) (by simp [L])⟩
  · intro h0; exact absurd (congrFun (congrFun h0 0) 0) (by simp [L])
  · intro h0; exact absurd (congrFun (congrFun h0 0) 0) (by simp [L])
  · intro h
    have h00 := congrFun (congrFun h 0) 0; rw [hres0] at h00; simp [X] at h00; norm_num at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [heval00, hres0] at h00; norm_num at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [heval00] at h00; norm_num at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [hsub_mha] at h00; norm_num at h00
  · intro h; have h0 := congrFun h 0; rw [hsub_ffn] at h0; norm_num at h0

end NonVacuity

end Papers.arxiv_2511_03983
