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
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# FFN Subnetwork Scaling Laws and Refutation of the Unscaled Norm Claim (`arXiv:2511.03983v1`)

This module formalizes the feed-forward subnetwork scaling results from Appendix A of
`arXiv:2511.03983v1`, proves standing-hypothesis non-vacuity on an explicit product Gaussian space,
and establishes an exact refutation of the un-squared expected-norm claim
`thm:ffn_scale_factor`.

## Main declarations

- `Papers.«arxiv-2511.03983».ffnSubnet_expected_norm_sq`,
  `Papers.«arxiv-2511.03983».ffn_expected_norm_sq`,
  `Papers.«arxiv-2511.03983».ffn_squared_scale_factor`,
  `Papers.«arxiv-2511.03983».ffn_squared_scale_factor_castLE`:
  exact squared-norm scaling (`thm:ffn_squared_scale_factor`).
- `Papers.«arxiv-2511.03983».ffnSubnet_component_integral_zero`,
  `Papers.«arxiv-2511.03983».ffnSubnet_component_memLp_two`,
  `Papers.«arxiv-2511.03983».ffnSubnet_component_variance`,
  `Papers.«arxiv-2511.03983».ffn_subset_out_variance`,
  `Papers.«arxiv-2511.03983».ffn_variance`:
  componentwise zero mean, variance scaling (`lma:ffn_subset_out`), and exact unit output
  component variance for all `d_model ≥ 1` (`lma:ffn_variance`).
- `Papers.«arxiv-2511.03983».FFNSample`, `Papers.«arxiv-2511.03983».ffnInitMeasure`,
  `Papers.«arxiv-2511.03983».ffnSampleX`, `Papers.«arxiv-2511.03983».ffnSampleLayer`,
  `Papers.«arxiv-2511.03983».exists_ffn_he_init_nonvacuous`:
  canonical product Gaussian realization of all standing hypotheses.
- `Papers.«arxiv-2511.03983».ffn2DSubExpectation`,
  `Papers.«arxiv-2511.03983».ffn2DFullExpectation`,
  `Papers.«arxiv-2511.03983».ffn_scale_factor_exact_gap_every_dim`,
  `Papers.«arxiv-2511.03983».ffn_subnet_zero_prob_ge_half`,
  `Papers.«arxiv-2511.03983».not_thm_ffn_scale_factor`:
  strict gap and exact disproof of `thm:ffn_scale_factor` at `d_inner = 2`, `d_inner' = 1`, for
  every `d_model ≥ 1`.

## Source correspondence

- `submission.tex`: `thm:ffn_squared_scale_factor` (lines
  758–777), `lma:ffn_subset_out` (lines 779–799), `lma:ffn_variance` (lines 801–828), and
  `thm:ffn_scale_factor` (lines 830–867), `arXiv:2511.03983v1`.

## Formalization notes

- `thm:ffn_scale_factor` (`submission.tex:830-867`) is false for every `d_model ≥ 1` when
  `d_inner = 2`, `d_inner' = 1`: `not_thm_ffn_scale_factor` and
  `not_thm_ffn_scale_factor_general` give formal disproofs under all standing and local
  hypotheses. See `Papers/arxiv-2511.03983/README.md`.
-/

public section

namespace Papers.arxiv_2511_03983

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped NNReal ENNReal

/-! ### FFN Squared Scale Factor (`thm:ffn_squared_scale_factor`) -/

section FFNSquaredScaling

private lemma ffnSubnet_eval_eq_sum {d_model d_inner d_inner' : ℕ}
    {F : FeedForwardSublayer d_model d_inner} (hzero : IsZeroBiasFFN F)
    (ι : Fin d_inner' ↪ Fin d_inner) (x : Fin d_model → ℝ) (k : Fin d_model) :
    (ffnSubnet F ι).eval NeuralNetwork.relu x k =
      ∑ j : Fin d_inner', F.fc2.weight k (ι j) *
        NeuralNetwork.relu (∑ i : Fin d_model, F.fc1.weight (ι j) i * x i) := by
  have h1 : F.fc1.bias = 0 := ((isZeroBiasFFN_iff F).mp hzero).1
  have h2 : F.fc2.bias = 0 := ((isZeroBiasFFN_iff F).mp hzero).2
  simp only [FeedForwardSublayer.eval_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    ffnSubnet_fc2_weight, ffnSubnet_fc2_bias, ffnSubnet_fc1_weight, ffnSubnet_fc1_bias,
    h1, h2, Pi.zero_apply, add_zero, multidimAct_apply]

private lemma memLp_relu_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ NeuralNetwork.relu (Y ω)) 2 P := by
  refine hY.of_le (NeuralNetwork.measurable_relu.comp_aemeasurable
    hY.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, NeuralNetwork.relu_def]
  rcases le_total 0 (Y ω) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
  · rw [max_eq_right h, abs_zero]
    exact abs_nonneg _

private lemma isGaussianEntries_fc1_subnet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hF : IsFFNHeInit P F) (ι : Fin d_inner' ↪ Fin d_inner) :
    IsGaussianEntries P (fun ω j i ↦ (F ω).fc1.weight (ι j) i)
      ⟨2 / (d_model : ℝ), by positivity⟩ := by
  have hW := ((isFFNHeInit_iff P F).mp hF).2.1
  have hW' := (isGaussianEntries_iff P _ _).mp hW
  refine (isGaussianEntries_iff P (fun ω j i ↦ (F ω).fc1.weight (ι j) i) _).mpr
    ⟨?_, fun j i ↦ hW'.2 (ι j) i⟩
  exact hW'.1.precomp (g := fun p : Fin d_inner' × Fin d_model ↦ (ι p.1, p.2))
    fun p q h ↦ Prod.ext (ι.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2

private lemma isGaussianEntries_fc2_subnet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hF : IsFFNHeInit P F) (ι : Fin d_inner' ↪ Fin d_inner) :
    IsGaussianEntries P (fun ω k j ↦ (F ω).fc2.weight k (ι j))
      ⟨1 / (d_inner : ℝ), by positivity⟩ := by
  have hC := ((isFFNHeInit_iff P F).mp hF).2.2.1
  have hC' := (isGaussianEntries_iff P _ _).mp hC
  refine (isGaussianEntries_iff P (fun ω k j ↦ (F ω).fc2.weight k (ι j)) _).mpr
    ⟨?_, fun k j ↦ hC'.2 k (ι j)⟩
  exact hC'.1.precomp (g := fun p : Fin d_model × Fin d_inner' ↦ (p.1, ι p.2))
    fun p q h ↦ Prod.ext (Prod.ext_iff.mp h).1 (ι.injective (Prod.ext_iff.mp h).2)

private lemma indepFun_fc1_subnet_x {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} {F : Ω → FeedForwardSublayer d_model d_inner}
    {x : Ω → Fin d_model → ℝ} (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) :
    IndepFun (fun ω j i ↦ (F ω).fc1.weight (ι j) i) x P := by
  have hφ : Measurable (fun p :
      (Fin d_inner → Fin d_model → ℝ) × (Fin d_model → Fin d_inner → ℝ) ↦
      fun (j : Fin d_inner') (i : Fin d_model) ↦ p.1 (ι j) i) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply (ι j)).comp measurable_fst)
  have hcomp := hindep.comp hφ measurable_id
  simpa only [Function.comp_def, ffnWeightPair_def, id_eq] using hcomp

private lemma indepFun_fc2_subnet_hidden {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} {F : Ω → FeedForwardSublayer d_model d_inner}
    {x : Ω → Fin d_model → ℝ} (hx : IsIIDComponents P x) (hF : IsFFNHeInit P F)
    (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) :
    IndepFun (fun ω k j ↦ (F ω).fc2.weight k (ι j))
      (fun ω j ↦ NeuralNetwork.relu (∑ i : Fin d_model, (F ω).fc1.weight (ι j) i * x ω i))
      P := by
  have hF' := (isFFNHeInit_iff P F).mp hF
  have : IsProbabilityMeasure P := ((isGaussianEntries_iff P _ _).mp hF'.2.1).1.isProbabilityMeasure
  have hx_meas : AEMeasurable x P := aemeasurable_of_isIIDComponents hx
  have hW_meas : AEMeasurable (fun ω ↦ (ffnWeightPair (F ω)).1) P := by
    simp only [ffnWeightPair_def]
    exact aemeasurable_of_isGaussianEntries hF'.2.1
  have hC_meas : AEMeasurable (fun ω ↦ (ffnWeightPair (F ω)).2) P := by
    simp only [ffnWeightPair_def]
    exact aemeasurable_of_isGaussianEntries hF'.2.2.1
  have hind_pair : IndepFun (fun ω ↦ (x ω, (ffnWeightPair (F ω)).1))
      (fun ω ↦ (ffnWeightPair (F ω)).2) P :=
    indepFun_prod_left_of_indepFun_prod_right hx_meas hW_meas hC_meas
      hindep.symm hF'.2.2.2
  have hφ : Measurable (fun C : Fin d_model → Fin d_inner → ℝ ↦
      fun (k : Fin d_model) (j : Fin d_inner') ↦ C k (ι j)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (ι j)).comp (measurable_pi_apply k)
  have hψ : Measurable (fun p : (Fin d_model → ℝ) × (Fin d_inner → Fin d_model → ℝ) ↦
      fun j : Fin d_inner' ↦
        NeuralNetwork.relu (∑ i : Fin d_model, p.2 (ι j) i * p.1 i)) :=
    measurable_pi_iff.mpr fun j ↦
      measurable_relu.comp (Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp ((measurable_pi_apply (ι j)).comp measurable_snd)).mul
          ((measurable_pi_apply i).comp measurable_fst))
  have hres := hind_pair.symm.comp hφ hψ
  simpa only [Function.comp_def, ffnWeightPair_def] using hres

private lemma memLp_subnet_hidden {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} {F : Ω → FeedForwardSublayer d_model d_inner}
    {x : Ω → Fin d_model → ℝ} (hx : IsIIDComponents P x) (hF : IsFFNHeInit P F)
    (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) (j : Fin d_inner') :
    MemLp (fun ω ↦ NeuralNetwork.relu (∑ i : Fin d_model, (F ω).fc1.weight (ι j) i * x ω i))
      2 P := by
  have hx2 := ((isIIDComponents_iff P x).mp hx).2.2
  have hW' := (isGaussianEntries_iff P _ _).mp (isGaussianEntries_fc1_subnet hF ι)
  have hind_W'x := indepFun_fc1_subnet_x hindep ι
  have hrow_ind : IndepFun (fun ω i ↦ (F ω).fc1.weight (ι j) i) x P :=
    hind_W'x.comp (measurable_pi_apply j) measurable_id
  exact memLp_relu_of_memLp (memLp_sum_mul_two (fun i ↦ hW'.2 j i) hx2 hrow_ind)

private lemma ffnSubnet_row_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} {x : Ω → Fin d_model → ℝ}
    {F : Ω → FeedForwardSublayer d_model d_inner} (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) (i : Fin d_model) :
    let z : Ω → Fin d_inner' → ℝ :=
      fun ω j ↦ NeuralNetwork.relu (∑ r : Fin d_model, (F ω).fc1.weight (ι j) r * x ω r)
    let C' : Ω → Fin d_model → Fin d_inner' → ℝ := fun ω k j ↦ (F ω).fc2.weight k (ι j)
    (iIndepFun (fun j ω ↦ C' ω i j) P) ∧
      (∀ j, HasLaw (fun ω ↦ C' ω i j) (gaussianReal 0 ⟨1 / (d_inner : ℝ), by positivity⟩) P) ∧
      (∀ j, MemLp (fun ω ↦ z ω j) 2 P) ∧
      IndepFun (fun ω j ↦ C' ω i j) z P ∧
      (∀ ω, (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i =
        ∑ j : Fin d_inner', C' ω i j * z ω j) := by
  intro z C'
  have hzero : ∀ ω, IsZeroBiasFFN (F ω) := ((isFFNHeInit_iff P F).mp hF).1
  have hC' := (isGaussianEntries_iff P C' _).mp (isGaussianEntries_fc2_subnet hF ι)
  have hind_C'z : IndepFun C' z P := indepFun_fc2_subnet_hidden hx hF hindep ι
  have hz_mem : ∀ j : Fin d_inner', MemLp (fun ω ↦ z ω j) 2 P :=
    memLp_subnet_hidden hx hF hindep ι
  have hind_row : IndepFun (fun ω j ↦ C' ω i j) z P :=
    hind_C'z.comp (measurable_pi_apply i) measurable_id
  have hrow_iIndep : iIndepFun (fun j ω ↦ C' ω i j) P :=
    hC'.1.precomp (g := fun j : Fin d_inner' ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2
  exact ⟨hrow_iIndep, fun j ↦ hC'.2 i j, hz_mem, hind_row,
    fun ω ↦ ffnSubnet_eval_eq_sum (hzero ω) ι (x ω) i⟩

/-- Expected squared Euclidean norm of a feed-forward subnetwork output
(`thm:ffn_squared_scale_factor` for an arbitrary embedding `ι : Fin d_inner' ↪ Fin d_inner`). -/
theorem ffnSubnet_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) :
    ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω))‖ ^ 2 ∂P =
      ((d_inner' : ℝ) / (d_inner : ℝ)) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P := by
  have hzero : ∀ ω, IsZeroBiasFFN (F ω) := ((isFFNHeInit_iff P F).mp hF).1
  let z : Ω → Fin d_inner' → ℝ :=
    fun ω j ↦ NeuralNetwork.relu (∑ i : Fin d_model, (F ω).fc1.weight (ι j) i * x ω i)
  let W' : Ω → Fin d_inner' → Fin d_model → ℝ := fun ω j i ↦ (F ω).fc1.weight (ι j) i
  let C' : Ω → Fin d_model → Fin d_inner' → ℝ := fun ω k j ↦ (F ω).fc2.weight k (ι j)
  have hW' : IsGaussianEntries P W' ⟨2 / (d_model : ℝ), by positivity⟩ :=
    isGaussianEntries_fc1_subnet hF ι
  have hC' : IsGaussianEntries P C' ⟨1 / (d_inner : ℝ), by positivity⟩ :=
    isGaussianEntries_fc2_subnet hF ι
  have hind_W'x : IndepFun W' x P := indepFun_fc1_subnet_x hindep ι
  have hind_C'z : IndepFun C' z P := indepFun_fc2_subnet_hidden hx hF hindep ι
  have hz_mem : ∀ j : Fin d_inner', MemLp (fun ω ↦ z ω j) 2 P :=
    memLp_subnet_hidden hx hF hindep ι
  have heval :
      (fun ω ↦ ‖WithLp.toLp 2 ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω))‖ ^ 2) =
        fun ω ↦ ‖WithLp.toLp 2 (fun k ↦ ∑ j : Fin d_inner', C' ω k j * z ω j)‖ ^ 2 := by
    ext ω
    congr 2
    ext k
    exact ffnSubnet_eval_eq_sum (hzero ω) ι (x ω) k
  rw [heval]
  rw [preActivation_expected_norm_sq_of_memLp hz_mem hC' hind_C'z]
  rw [postActivation_expected_norm_sq hx hW' hind_W'x]
  have hm_ne : (d_model : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_m.ne'
  have hi_ne : (d_inner : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_i.ne'
  change (d_model : ℝ) * (1 / (d_inner : ℝ)) *
      ((1 / 2 : ℝ) * (d_inner' : ℝ) * (2 / (d_model : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P) =
    (d_inner' : ℝ) / (d_inner : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P
  field_simp [hm_ne, hi_ne]

/-- Expected squared Euclidean norm of a full He-initialized feed-forward sublayer equals the
expected squared norm of the input `x`. -/
theorem ffn_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P) :
    ∫ ω, ‖WithLp.toLp 2 ((F ω).eval NeuralNetwork.relu (x ω))‖ ^ 2 ∂P =
      ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P := by
  let ι : Fin d_inner ↪ Fin d_inner := (Equiv.refl (Fin d_inner)).toEmbedding
  have hsub : ∀ ω, ffnSubnet (F ω) ι = F ω := by
    intro ω
    ext <;> simp [ι]
  have h := ffnSubnet_expected_norm_sq hd_m hd_i hx hF hindep ι
  have hi_ne : (d_inner : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_i.ne'
  simp only [hsub, div_self hi_ne, one_mul] at h
  exact h

/-- FFN squared scale factor (`thm:ffn_squared_scale_factor`, `submission.tex:758-777`) for any
index embedding `ι : Fin d_inner' ↪ Fin d_inner`. -/
theorem ffn_squared_scale_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) :
    ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω))‖ ^ 2 ∂P =
      ((d_inner' : ℝ) / (d_inner : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 ((F ω).eval NeuralNetwork.relu (x ω))‖ ^ 2 ∂P := by
  rw [ffnSubnet_expected_norm_sq hd_m hd_i hx hF hindep ι,
    ffn_expected_norm_sq hd_m hd_i hx hF hindep]

/-- FFN squared scale factor specialized to the prefix embedding `Fin.castLEEmb hsub`. -/
theorem ffn_squared_scale_factor_castLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ} (hsub : d_inner' ≤ d_inner)
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P) :
    ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (F ω) (Fin.castLEEmb hsub)).eval
        NeuralNetwork.relu (x ω))‖ ^ 2 ∂P =
      ((d_inner' : ℝ) / (d_inner : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 ((F ω).eval NeuralNetwork.relu (x ω))‖ ^ 2 ∂P :=
  ffn_squared_scale_factor hd_m hd_i hx hF hindep (Fin.castLEEmb hsub)

/-- Second-moment preservation under TwIST activation scaling `scaleVecOutput`
(`submission.tex:345-347` squared): scaling a non-empty FFN subnetwork output by
`√(d_inner / d_inner')` exactly restores the expected squared norm of the full layer. -/
theorem ffnSubnet_scaleVecOutput_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hd_s : 0 < d_inner')
    (hx : IsIIDComponents P x) (hF : IsFFNHeInit P F)
    (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P) (ι : Fin d_inner' ↪ Fin d_inner) :
    ∫ ω, ‖WithLp.toLp 2 (scaleVecOutput d_inner d_inner'
        ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω)))‖ ^ 2 ∂P =
      ∫ ω, ‖WithLp.toLp 2 ((F ω).eval NeuralNetwork.relu (x ω))‖ ^ 2 ∂P := by
  let c : ℝ := Real.sqrt ((d_inner : ℝ) / (d_inner' : ℝ))
  have hc_sq : c ^ 2 = (d_inner : ℝ) / (d_inner' : ℝ) := Real.sq_sqrt (by positivity)
  have hnorm : (fun ω ↦ ‖WithLp.toLp 2 (scaleVecOutput d_inner d_inner'
      ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω)))‖ ^ 2) =
      fun ω ↦ c ^ 2 * ‖WithLp.toLp 2 ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω))‖ ^ 2 := by
    ext ω
    have hvec : WithLp.toLp 2 (scaleVecOutput d_inner d_inner'
        ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω))) =
        c • WithLp.toLp 2 ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω)) := by
      ext k; simp [scaleVecOutput_apply, c]
    rw [hvec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [hnorm, integral_const_mul, hc_sq, ffn_squared_scale_factor hd_m hd_i hx hF hindep ι]
  have hi : (d_inner : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_i.ne'
  have hs : (d_inner' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_s.ne'
  field_simp [hi, hs]

end FFNSquaredScaling

/-! ### Component Variance and Unit Output Variance (`lma:ffn_subset_out`, `lma:ffn_variance`) -/

section FFNVariance

/-- Every output coordinate of a He-initialized FFN subnetwork has zero expectation. -/
theorem ffnSubnet_component_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hx : IsIIDComponents P x) (hF : IsFFNHeInit P F)
    (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) (i : Fin d_model) :
    ∫ ω, (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i ∂P = 0 := by
  obtain ⟨_, hC_law, hz_mem, hind_row, heval⟩ := ffnSubnet_row_setup hx hF hindep ι i
  have hfun : (fun ω ↦ (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i) =
      fun ω ↦ ∑ j : Fin d_inner', (F ω).fc2.weight i (ι j) *
        NeuralNetwork.relu (∑ r : Fin d_model, (F ω).fc1.weight (ι j) r * x ω r) := funext heval
  rw [hfun]
  exact integral_sum_mul_eq_zero hC_law hz_mem hind_row

/-- Every output coordinate of a He-initialized FFN subnetwork belongs to `L²(P)`. -/
theorem ffnSubnet_component_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hx : IsIIDComponents P x) (hF : IsFFNHeInit P F)
    (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) (i : Fin d_model) :
    MemLp (fun ω ↦ (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i) 2 P := by
  obtain ⟨_, hC_law, hz_mem, hind_row, heval⟩ := ffnSubnet_row_setup hx hF hindep ι i
  have hfun : (fun ω ↦ (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i) =
      fun ω ↦ ∑ j : Fin d_inner', (F ω).fc2.weight i (ι j) *
        NeuralNetwork.relu (∑ r : Fin d_model, (F ω).fc1.weight (ι j) r * x ω r) := funext heval
  rw [hfun]
  exact memLp_sum_mul_two hC_law hz_mem hind_row

/-- Exact variance formula for any output coordinate of a He-initialized FFN subnetwork. -/
theorem ffnSubnet_component_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) (i : Fin d_model) :
    variance (fun ω ↦ (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i) P =
      ((d_inner' : ℝ) / (d_inner : ℝ)) *
        ((1 / (d_model : ℝ)) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P) := by
  have hmem := ffnSubnet_component_memLp_two hx hF hindep ι i
  have hint0 := ffnSubnet_component_integral_zero hx hF hindep ι i
  rw [variance_of_integral_eq_zero hmem.aemeasurable hint0]
  obtain ⟨hrow_iIndep, hC_law, hz_mem, hind_row, heval⟩ := ffnSubnet_row_setup hx hF hindep ι i
  let z : Ω → Fin d_inner' → ℝ :=
    fun ω j ↦ NeuralNetwork.relu (∑ r : Fin d_model, (F ω).fc1.weight (ι j) r * x ω r)
  let W' : Ω → Fin d_inner' → Fin d_model → ℝ := fun ω j i ↦ (F ω).fc1.weight (ι j) i
  have hW' : IsGaussianEntries P W' ⟨2 / (d_model : ℝ), by positivity⟩ :=
    isGaussianEntries_fc1_subnet hF ι
  have hind_W'x : IndepFun W' x P := indepFun_fc1_subnet_x hindep ι
  have hsq : (fun ω ↦ (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i ^ 2) =
      fun ω ↦ (∑ j : Fin d_inner', (F ω).fc2.weight i (ι j) * z ω j) ^ 2 := by
    ext ω
    rw [heval ω]
  rw [hsq, integral_sum_mul_sq_eq hrow_iIndep hC_law hz_mem hind_row]
  have hz_int : ∀ j : Fin d_inner', Integrable (fun ω ↦ z ω j ^ 2) P :=
    fun j ↦ (hz_mem j).integrable_sq
  have hnorm_z : (fun ω ↦ ‖WithLp.toLp 2 (z ω)‖ ^ 2) = fun ω ↦ ∑ j : Fin d_inner', z ω j ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [← integral_finsetSum _ fun j _ ↦ hz_int j, ← hnorm_z]
  rw [postActivation_expected_norm_sq hx hW' hind_W'x]
  have hm_ne : (d_model : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_m.ne'
  have hi_ne : (d_inner : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_i.ne'
  change (1 / (d_inner : ℝ)) *
      ((1 / 2 : ℝ) * (d_inner' : ℝ) * (2 / (d_model : ℝ)) *
        ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P) =
    (d_inner' : ℝ) / (d_inner : ℝ) *
      ((1 / (d_model : ℝ)) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P)
  field_simp [hm_ne, hi_ne]

/-- FFN subset component variance scaling (`lma:ffn_subset_out`, `submission.tex:779-799`). -/
theorem ffn_subset_out_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner d_inner' : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDComponents P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (ι : Fin d_inner' ↪ Fin d_inner) (i : Fin d_model) :
    variance (fun ω ↦ (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) i) P =
      ((d_inner' : ℝ) / (d_inner : ℝ)) *
        variance (fun ω ↦ (F ω).eval NeuralNetwork.relu (x ω) i) P := by
  let ι_id : Fin d_inner ↪ Fin d_inner := (Equiv.refl (Fin d_inner)).toEmbedding
  have hsub : ∀ ω, ffnSubnet (F ω) ι_id = F ω := fun ω ↦ by ext <;> simp [ι_id]
  have hfull := ffnSubnet_component_variance hd_m hd_i hx hF hindep ι_id i
  have hi_ne : (d_inner : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_i.ne'
  simp only [hsub, div_self hi_ne, one_mul] at hfull
  rw [ffnSubnet_component_variance hd_m hd_i hx hF hindep ι i, hfull]

/-- Unit component variance for a full He-initialized FFN (`lma:ffn_variance`,
`submission.tex:801-828`). Holds identically for every `d_model ≥ 1` without a large-`d_model`
Central Limit Theorem approximation. -/
theorem ffn_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_model d_inner : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hd_m : 0 < d_model) (hd_i : 0 < d_inner) (hx : IsIIDZeroMeanUnitVar P x)
    (hF : IsFFNHeInit P F) (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P)
    (i : Fin d_model) :
    variance (fun ω ↦ (F ω).eval NeuralNetwork.relu (x ω) i) P = 1 := by
  let ι_id : Fin d_inner ↪ Fin d_inner := (Equiv.refl (Fin d_inner)).toEmbedding
  have hsub : ∀ ω, ffnSubnet (F ω) ι_id = F ω := fun ω ↦ by ext <;> simp [ι_id]
  have hvar := ffnSubnet_component_variance hd_m hd_i hx.isIIDComponents hF hindep ι_id i
  have hi_ne : (d_inner : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_i.ne'
  simp only [hsub, div_self hi_ne, one_mul] at hvar
  have hx' := (isIIDZeroMeanUnitVar_iff P x).mp hx
  have hx_mem := ((isIIDComponents_iff P x).mp hx'.1).2.2
  have hx_sq : ∀ k : Fin d_model, ∫ ω, x ω k ^ 2 ∂P = 1 := fun k ↦ by
    rw [← variance_of_integral_eq_zero (hx_mem k).aemeasurable (hx'.2.1 k), hx'.2.2 k]
  have hnorm_x : ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P = (d_model : ℝ) := by
    have heq : (fun ω ↦ ‖WithLp.toLp 2 (x ω)‖ ^ 2) = fun ω ↦ ∑ k : Fin d_model, x ω k ^ 2 := by
      ext ω
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq, integral_finsetSum _ fun k _ ↦ (hx_mem k).integrable_sq]
    simp [hx_sq]
  rw [hvar, hnorm_x, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_m.ne')]

end FFNVariance

/-! ### Non-Vacuity, Dead-ReLU Probability, and Disproof of `thm:ffn_scale_factor` -/

section FFNCounterexample

private noncomputable def ffnVarW (d : ℕ) : ℝ≥0 :=
  NNReal.mk (2 / (d : ℝ)) (by positivity)

private noncomputable def ffnVarC (d : ℕ) : ℝ≥0 :=
  NNReal.mk (1 / (d : ℝ)) (by positivity)

private lemma ffnVarW_coe (d : ℕ) : (ffnVarW d : ℝ) = 2 / (d : ℝ) := rfl

private lemma ffnVarC_coe (d : ℕ) : (ffnVarC d : ℝ) = 1 / (d : ℝ) := rfl

/-- Canonical product sample space for an `N(0, I)` input vector and a He-initialized two-layer
feed-forward sublayer of dimensions `(d_model, d_inner)`. -/
abbrev FFNSample (d_model d_inner : ℕ) : Type :=
  (Fin d_model → ℝ) × (Fin d_inner × Fin d_model → ℝ) × (Fin d_model × Fin d_inner → ℝ)

/-- Canonical product probability measure matching Section A.3 of `arXiv:2511.03983v1`. -/
noncomputable def ffnInitMeasure (d_model d_inner : ℕ) : Measure (FFNSample d_model d_inner) :=
  (gaussianPi (Fin d_model) 1).prod
    ((gaussianPi (Fin d_inner × Fin d_model) (ffnVarW d_model)).prod
      (gaussianPi (Fin d_model × Fin d_inner) (ffnVarC d_inner)))

lemma ffnInitMeasure_def (d_model d_inner : ℕ) :
    ffnInitMeasure d_model d_inner =
      (gaussianPi (Fin d_model) 1).prod
        ((gaussianPi (Fin d_inner × Fin d_model)
          (NNReal.mk (2 / (d_model : ℝ)) (by positivity))).prod
          (gaussianPi (Fin d_model × Fin d_inner)
            (NNReal.mk (1 / (d_inner : ℝ)) (by positivity)))) := by
  rfl

private lemma ffnInitMeasure_eq_var (d_model d_inner : ℕ) :
    ffnInitMeasure d_model d_inner =
      (gaussianPi (Fin d_model) 1).prod
        ((gaussianPi (Fin d_inner × Fin d_model) (ffnVarW d_model)).prod
          (gaussianPi (Fin d_model × Fin d_inner) (ffnVarC d_inner))) := by
  rfl

/-- `ffnInitMeasure d_model d_inner` is a probability measure. -/
instance isProbabilityMeasure_ffnInitMeasure (d_model d_inner : ℕ) :
    IsProbabilityMeasure (ffnInitMeasure d_model d_inner) := by
  rw [ffnInitMeasure_eq_var]
  infer_instance

/-- Input coordinate random vector on `FFNSample`. -/
def ffnSampleX {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner) : Fin d_model → ℝ := ω.1

lemma ffnSampleX_def {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner) :
    ffnSampleX ω = ω.1 := by
  rfl

@[simp, grind =]
lemma ffnSampleX_apply {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner) (i : Fin d_model) :
    ffnSampleX ω i = ω.1 i := by
  rfl

/-- Feed-forward sublayer coordinate projection on `FFNSample`. -/
def ffnSampleLayer (d_model d_inner : ℕ) (ω : FFNSample d_model d_inner) :
    FeedForwardSublayer d_model d_inner where
  fc1 := { weight := Matrix.of fun j i ↦ ω.2.1 (j, i), bias := 0 }
  fc2 := { weight := Matrix.of fun k j ↦ ω.2.2 (k, j), bias := 0 }

@[simp, grind =]
lemma ffnSampleLayer_fc1_weight {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner)
    (j : Fin d_inner) (i : Fin d_model) :
    (ffnSampleLayer d_model d_inner ω).fc1.weight j i = ω.2.1 (j, i) := by
  rfl

@[simp, grind =]
lemma ffnSampleLayer_fc2_weight {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner)
    (k : Fin d_model) (j : Fin d_inner) :
    (ffnSampleLayer d_model d_inner ω).fc2.weight k j = ω.2.2 (k, j) := by
  rfl

@[simp, grind =]
lemma ffnSampleLayer_fc1_bias {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner) :
    (ffnSampleLayer d_model d_inner ω).fc1.bias = 0 := by
  rfl

@[simp, grind =]
lemma ffnSampleLayer_fc2_bias {d_model d_inner : ℕ} (ω : FFNSample d_model d_inner) :
    (ffnSampleLayer d_model d_inner ω).fc2.bias = 0 := by
  rfl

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
  have hg₁' : AEMeasurable g₁ (P.map f) := by rwa [hf.map_eq]
  have hg₂' : AEMeasurable g₂ (P.map f) := by rwa [hf.map_eq]
  have h1 : AEMeasurable (g₁ ∘ f) P := hg₁'.comp_aemeasurable hf.aemeasurable
  have h2 : AEMeasurable (g₂ ∘ f) P := hg₂'.comp_aemeasurable hf.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map h1 h2]
  have hp1 : P.map (g₁ ∘ f) = Q.map g₁ := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg₁' hf.aemeasurable, hf.map_eq]
  have hp2 : P.map (g₂ ∘ f) = Q.map g₂ := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg₂' hf.aemeasurable, hf.map_eq]
  have hpair : P.map (fun ω ↦ ((g₁ ∘ f) ω, (g₂ ∘ f) ω)) = Q.map (fun y ↦ (g₁ y, g₂ y)) := by
    have hcomp : (fun ω ↦ ((g₁ ∘ f) ω, (g₂ ∘ f) ω)) = (fun y ↦ (g₁ y, g₂ y)) ∘ f := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (hg₁'.prodMk hg₂') hf.aemeasurable, hf.map_eq]
  rw [hpair, hp1, hp2]
  exact (indepFun_iff_map_prod_eq_prod_map_map hg₁ hg₂).mp hind

private lemma isGaussianEntries_of_hasLaw_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {W : Ω → Fin m → Fin n → ℝ} {v : ℝ≥0}
    (hW : HasLaw (fun ω (p : Fin m × Fin n) ↦ W ω p.1 p.2) (gaussianPi (Fin m × Fin n) v) P) :
    IsGaussianEntries P W v := by
  have hlaw_idx : ∀ p : Fin m × Fin n, HasLaw (fun ω ↦ W ω p.1 p.2) (gaussianReal 0 v) P := by
    intro p
    have hev : HasLaw (fun f : Fin m × Fin n → ℝ ↦ f p) (gaussianReal 0 v)
        (gaussianPi (Fin m × Fin n) v) := by
      rw [gaussianPi_def]
      exact (measurePreserving_eval_infinitePi
        (fun _ : Fin m × Fin n ↦ gaussianReal 0 v) p).hasLaw
    exact hev.comp hW
  rw [isGaussianEntries_iff]
  refine ⟨?_, fun i j ↦ hlaw_idx (i, j)⟩
  have hpi : HasLaw (fun ω p ↦ W ω p.1 p.2)
      (Measure.infinitePi fun _ : Fin m × Fin n ↦ gaussianReal 0 v) P := by
    simpa only [gaussianPi_def] using hW
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw_idx
    (aemeasurable_pi_iff.mpr fun p ↦ (hlaw_idx p).aemeasurable)).mpr hpi

/-- The canonical input `ffnSampleX` has i.i.d. `N(0, 1)` components on `ffnInitMeasure`. -/
theorem isIIDZeroMeanUnitVar_ffnSampleX (d_model d_inner : ℕ) :
    IsIIDZeroMeanUnitVar (ffnInitMeasure d_model d_inner)
      (ffnSampleX (d_model := d_model) (d_inner := d_inner)) := by
  have hmp : MeasurePreserving (ffnSampleX (d_model := d_model) (d_inner := d_inner))
      (ffnInitMeasure d_model d_inner) (gaussianPi (Fin d_model) 1) := by
    rw [ffnInitMeasure_eq_var]
    exact measurePreserving_fst
  have hlaw : HasLaw (ffnSampleX (d_model := d_model) (d_inner := d_inner))
      (gaussianPi (Fin d_model) 1) (ffnInitMeasure d_model d_inner) := hmp.hasLaw
  have hlaw_i : ∀ i : Fin d_model,
      HasLaw (fun ω ↦ ffnSampleX ω i) (gaussianReal 0 1) (ffnInitMeasure d_model d_inner) := by
    intro i
    have hev : HasLaw (fun f : Fin d_model → ℝ ↦ f i) (gaussianReal 0 1)
        (gaussianPi (Fin d_model) 1) := by
      rw [gaussianPi_def]
      exact (measurePreserving_eval_infinitePi (fun _ : Fin d_model ↦ gaussianReal 0 1) i).hasLaw
    exact hev.comp hlaw
  have hind : iIndepFun (fun i ω ↦ ffnSampleX ω i) (ffnInitMeasure d_model d_inner) := by
    have hpi : HasLaw (fun ω i ↦ ffnSampleX ω i)
        (Measure.infinitePi fun _ : Fin d_model ↦ gaussianReal 0 1)
        (ffnInitMeasure d_model d_inner) := by
      simpa only [gaussianPi_def] using hlaw
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw_i
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw_i i).aemeasurable)).mpr hpi
  rw [isIIDZeroMeanUnitVar_iff, isIIDComponents_iff]
  refine ⟨⟨hind, fun i j ↦ (hlaw_i i).identDistrib (hlaw_i j), fun i ↦ ?_⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · exact memLp_of_hasLaw_gaussianReal (hlaw_i i) 2 (by simp)
  · rw [(hlaw_i i).integral_eq, integral_id_gaussianReal]
  · rw [(hlaw_i i).variance_eq, variance_id_gaussianReal]
    norm_num

/-- The canonical sublayer `ffnSampleLayer` satisfies `IsFFNHeInit` on `ffnInitMeasure`. -/
theorem isFFNHeInit_ffnSampleLayer (d_model d_inner : ℕ) :
    IsFFNHeInit (ffnInitMeasure d_model d_inner) (ffnSampleLayer d_model d_inner) := by
  have hmp_snd : MeasurePreserving
      (Prod.snd : FFNSample d_model d_inner →
        (Fin d_inner × Fin d_model → ℝ) × (Fin d_model × Fin d_inner → ℝ))
      (ffnInitMeasure d_model d_inner)
      ((gaussianPi (Fin d_inner × Fin d_model) (ffnVarW d_model)).prod
        (gaussianPi (Fin d_model × Fin d_inner) (ffnVarC d_inner))) := by
    rw [ffnInitMeasure_eq_var]
    exact measurePreserving_snd
  have hlaw_W : HasLaw (fun ω (p : Fin d_inner × Fin d_model) ↦
      (ffnSampleLayer d_model d_inner ω).fc1.weight p.1 p.2)
      (gaussianPi (Fin d_inner × Fin d_model) (ffnVarW d_model))
      (ffnInitMeasure d_model d_inner) :=
    (measurePreserving_fst.comp hmp_snd).hasLaw
  have hlaw_C : HasLaw (fun ω (p : Fin d_model × Fin d_inner) ↦
      (ffnSampleLayer d_model d_inner ω).fc2.weight p.1 p.2)
      (gaussianPi (Fin d_model × Fin d_inner) (ffnVarC d_inner))
      (ffnInitMeasure d_model d_inner) :=
    (measurePreserving_snd.comp hmp_snd).hasLaw
  rw [isFFNHeInit_iff]
  refine ⟨fun ω ↦ (isZeroBiasFFN_iff _).mpr ⟨rfl, rfl⟩,
    isGaussianEntries_of_hasLaw_pi hlaw_W, isGaussianEntries_of_hasLaw_pi hlaw_C, ?_⟩
  have h1 : Measurable (fun g : Fin d_inner × Fin d_model → ℝ ↦ fun j i ↦ g (j, i)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i)
  have h2 : Measurable (fun g : Fin d_model × Fin d_inner → ℝ ↦ fun k j ↦ g (k, j)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k, j)
  have hind_pair : IndepFun (Prod.fst ∘ Prod.snd : FFNSample d_model d_inner → _)
      (Prod.snd ∘ Prod.snd) (ffnInitMeasure d_model d_inner) :=
    indepFun_comp_measurePreserving hmp_snd measurable_fst.aemeasurable measurable_snd.aemeasurable
      (indepFun_prod_fst_snd _ _)
  have hcomp := hind_pair.comp h1 h2
  simpa only [Function.comp_def, ffnWeightPair_def, ffnSampleLayer_fc1_weight,
    ffnSampleLayer_fc2_weight] using hcomp

/-- On `ffnInitMeasure`, the weights of `ffnSampleLayer` are independent of `ffnSampleX`. -/
theorem indepFun_ffnSampleLayer_x (d_model d_inner : ℕ) :
    IndepFun (fun ω ↦ ffnWeightPair (ffnSampleLayer d_model d_inner ω))
      (ffnSampleX (d_model := d_model) (d_inner := d_inner))
      (ffnInitMeasure d_model d_inner) := by
  have hind_fs : IndepFun (Prod.snd : FFNSample d_model d_inner → _) Prod.fst
      (ffnInitMeasure d_model d_inner) := by
    rw [ffnInitMeasure_eq_var]
    exact (indepFun_prod_fst_snd _ _).symm
  have hφ : Measurable (fun p : (Fin d_inner × Fin d_model → ℝ) ×
      (Fin d_model × Fin d_inner → ℝ) ↦
      (fun (j : Fin d_inner) (i : Fin d_model) ↦ p.1 (j, i),
       fun (k : Fin d_model) (j : Fin d_inner) ↦ p.2 (k, j))) :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (j, i)).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (k, j)).comp measurable_snd)
  have hcomp := hind_fs.comp hφ measurable_id
  have hx_eq : (fun ω : FFNSample d_model d_inner ↦ ω.1) = ffnSampleX := rfl
  simpa only [Function.comp_def, id_eq, ffnWeightPair_def, ffnSampleLayer_fc1_weight,
    ffnSampleLayer_fc2_weight, hx_eq] using hcomp

/-- Joint non-vacuity witness: for all `d_model, d_inner > 0`, every FFN standing hypothesis is
jointly inhabited on `FFNSample d_model d_inner`. -/
theorem exists_ffn_he_init_nonvacuous {d_model d_inner : ℕ}
    (_ : 0 < d_model) (_ : 0 < d_inner) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x : Ω → Fin d_model → ℝ) (F : Ω → FeedForwardSublayer d_model d_inner),
      IsIIDZeroMeanUnitVar P x ∧ IsFFNHeInit P F ∧
        IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P :=
  ⟨FFNSample d_model d_inner, inferInstance, ffnInitMeasure d_model d_inner, inferInstance,
    ffnSampleX, ffnSampleLayer d_model d_inner, isIIDZeroMeanUnitVar_ffnSampleX d_model d_inner,
    isFFNHeInit_ffnSampleLayer d_model d_inner, indepFun_ffnSampleLayer_x d_model d_inner⟩

/-- Dead-ReLU probability lower bound: when pruning an FFN to a single neuron (`d_inner' = 1`),
the subnetwork output vanishes identically on an event of probability at least `1 / 2`. -/
theorem ffn_subnet_zero_prob_ge_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d_model d_inner : ℕ}
    {x : Ω → Fin d_model → ℝ} {F : Ω → FeedForwardSublayer d_model d_inner}
    (hx : IsIIDComponents P x) (hF : IsFFNHeInit P F)
    (hindep : IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P) (ι : Fin 1 ↪ Fin d_inner) :
    (1 / 2 : ℝ) ≤ P.real {ω | (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) = 0} := by
  let u : Ω → ℝ := fun ω ↦ ∑ i : Fin d_model, (F ω).fc1.weight (ι 0) i * x ω i
  have hW' := (isGaussianEntries_iff P _ _).mp (isGaussianEntries_fc1_subnet hF ι)
  have hrow_indep : iIndepFun (fun i ω ↦ (F ω).fc1.weight (ι 0) i) P :=
    hW'.1.precomp (g := fun i : Fin d_model ↦ ((0 : Fin 1), i)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hrow_law : ∀ i : Fin d_model, HasLaw (fun ω ↦ (F ω).fc1.weight (ι 0) i)
      (gaussianReal 0 ⟨2 / (d_model : ℝ), by positivity⟩) P :=
    fun i ↦ hW'.2 0 i
  have hind_ux : IndepFun (fun ω i ↦ (F ω).fc1.weight (ι 0) i) x P :=
    (indepFun_fc1_subnet_x hindep ι).comp (measurable_pi_apply 0) measurable_id
  have hid : IdentDistrib u (-u) P P :=
    identDistrib_neg_sum_mul hrow_indep hrow_law (aemeasurable_of_isIIDComponents hx) hind_ux
  have hS_eq : P.real {ω | u ω ≤ 0} = P.real {ω | -u ω ≤ 0} := by
    have h1 := congrArg ENNReal.toReal (hid.measure_mem_eq (s := Set.Iic (0 : ℝ)) measurableSet_Iic)
    simpa only [Measure.real_def, Set.preimage, Set.mem_Iic, Pi.neg_apply] using h1
  have huniv : ({ω | u ω ≤ 0} ∪ {ω | -u ω ≤ 0} : Set Ω) = Set.univ := by
    ext ω
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    rcases le_total (u ω) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by change -(u ω) ≤ 0; linarith)
  have hprob_u : (1 / 2 : ℝ) ≤ P.real {ω | u ω ≤ 0} := by
    have h1 : P.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
    have hle : P.real Set.univ ≤ P.real {ω | u ω ≤ 0} + P.real {ω | -u ω ≤ 0} := by
      rw [← huniv]
      exact measureReal_union_le (μ := P) _ _
    linarith
  have hzero : ∀ ω, IsZeroBiasFFN (F ω) := ((isFFNHeInit_iff P F).mp hF).1
  have hsub : {ω | u ω ≤ 0} ⊆ {ω | (ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω) = 0} := by
    intro ω hω
    ext k
    rw [ffnSubnet_eval_eq_sum (hzero ω) ι (x ω) k, Fin.sum_univ_one]
    have hrel : NeuralNetwork.relu (u ω) = 0 := by
      rw [NeuralNetwork.relu_def, max_eq_right hω]
    change (F ω).fc2.weight k (ι 0) * NeuralNetwork.relu (u ω) = 0
    rw [hrel, mul_zero]
  exact hprob_u.trans (measureReal_mono hsub (measure_ne_top P _))

/-- Hidden-layer ReLU activation of neuron `j` at `d_inner = 2` on `FFNSample`. -/
noncomputable def ffn2DHidden (d_model : ℕ) (j : Fin 2)
    (ω : FFNSample d_model 2) : ℝ :=
  NeuralNetwork.relu (∑ i : Fin d_model, (ffnSampleLayer d_model 2 ω).fc1.weight j i *
    ffnSampleX ω i)

lemma ffn2DHidden_def (d_model : ℕ) (j : Fin 2) (ω : FFNSample d_model 2) :
    ffn2DHidden d_model j ω =
      NeuralNetwork.relu (∑ i : Fin d_model, (ffnSampleLayer d_model 2 ω).fc1.weight j i *
        ffnSampleX ω i) := by
  rfl

private lemma ffn2DHidden_nonneg (d_model : ℕ) (j : Fin 2) (ω : FFNSample d_model 2) :
    0 ≤ ffn2DHidden d_model j ω := by
  dsimp only [ffn2DHidden]
  rw [NeuralNetwork.relu_def]
  exact le_max_right _ _

private lemma ffn2DHidden_memLp_two (d_model : ℕ) (j : Fin 2) :
    MemLp (ffn2DHidden d_model j) 2 (ffnInitMeasure d_model 2) := by
  let ιj : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
  have hx := (isIIDZeroMeanUnitVar_ffnSampleX d_model 2).isIIDComponents
  have hF := isFFNHeInit_ffnSampleLayer d_model 2
  have hind := indepFun_ffnSampleLayer_x d_model 2
  have h0 : ιj 0 = j := rfl
  have hm := memLp_subnet_hidden hx hF hind ιj 0
  simp only [h0] at hm
  exact hm

private lemma indepFun_ffn2DHidden_fc2 (d_model : ℕ) :
    IndepFun (fun ω ↦ (ffn2DHidden d_model 0 ω, ffn2DHidden d_model 1 ω))
      (fun ω k j ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k j) (ffnInitMeasure d_model 2) := by
  have hx := (isIIDZeroMeanUnitVar_ffnSampleX d_model 2).isIIDComponents
  have hF := isFFNHeInit_ffnSampleLayer d_model 2
  have hind := indepFun_ffnSampleLayer_x d_model 2
  let ιid : Fin 2 ↪ Fin 2 := (Equiv.refl (Fin 2)).toEmbedding
  have hind2 := indepFun_fc2_subnet_hidden hx hF hind ιid
  have hφ : Measurable (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hcomp := hind2.symm.comp hφ measurable_id
  simpa only [Function.comp_def, ιid, Equiv.coe_toEmbedding, Equiv.refl_apply, id_eq,
    ffn2DHidden] using hcomp

/-- Exact expected Euclidean norm of the 1-neuron subnetwork at `d_inner = 2, d_inner' = 1` on
`FFNSample`. -/
theorem ffn2DSubExpectation (d_model : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (ffnSampleLayer d_model 2 ω)
      (Fin.castLEEmb (by decide : 1 ≤ 2))).eval NeuralNetwork.relu (ffnSampleX ω))‖
      ∂(ffnInitMeasure d_model 2) =
      (∫ ω, ffn2DHidden d_model 0 ω ∂(ffnInitMeasure d_model 2)) *
        ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
          ∂(ffnInitMeasure d_model 2) := by
  let ι : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide : 1 ≤ 2)
  have hF := isFFNHeInit_ffnSampleLayer d_model 2
  have hC : IsGaussianEntries (ffnInitMeasure d_model 2)
      (fun ω k j ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k j) (ffnVarC 2) :=
    ((isFFNHeInit_iff (ffnInitMeasure d_model 2) _).mp hF).2.2.1
  have hA : MemLp (ffn2DHidden d_model 0) 2 (ffnInitMeasure d_model 2) :=
    ffn2DHidden_memLp_two d_model 0
  have hindA : IndepFun (ffn2DHidden d_model 0)
      (fun ω k j ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k j) (ffnInitMeasure d_model 2) :=
    (indepFun_ffn2DHidden_fc2 d_model).comp measurable_fst measurable_id
  have heval : (fun ω ↦ ‖WithLp.toLp 2 ((ffnSubnet (ffnSampleLayer d_model 2 ω) ι).eval
      NeuralNetwork.relu (ffnSampleX ω))‖) =
      fun ω ↦ ‖WithLp.toLp 2 (fun k ↦ ffn2DHidden d_model 0 ω *
        (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖ := by
    ext ω
    congr 2
    ext k
    rw [ffnSubnet_eval_eq_sum ((isZeroBiasFFN_iff _).mpr ⟨rfl, rfl⟩) ι (ffnSampleX ω) k,
      Fin.sum_univ_one]
    change (ffnSampleLayer d_model 2 ω).fc2.weight k 0 * ffn2DHidden d_model 0 ω =
      ffn2DHidden d_model 0 ω * (ffnSampleLayer d_model 2 ω).fc2.weight k 0
    ring
  rw [heval, expected_norm_single_col_gaussianEntries hC hA hindA]
  have habs : (fun ω ↦ |ffn2DHidden d_model 0 ω|) = ffn2DHidden d_model 0 := by
    ext ω; exact abs_of_nonneg (ffn2DHidden_nonneg d_model 0 ω)
  rw [habs]

/-- Exact expected Euclidean norm of the full 2-neuron FFN on `FFNSample`. -/
theorem ffn2DFullExpectation (d_model : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 ((ffnSampleLayer d_model 2 ω).eval
      NeuralNetwork.relu (ffnSampleX ω))‖ ∂(ffnInitMeasure d_model 2) =
      (∫ ω, Real.sqrt (ffn2DHidden d_model 0 ω ^ 2 + ffn2DHidden d_model 1 ω ^ 2)
        ∂(ffnInitMeasure d_model 2)) *
        ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
          ∂(ffnInitMeasure d_model 2) := by
  have hF := isFFNHeInit_ffnSampleLayer d_model 2
  have hC : IsGaussianEntries (ffnInitMeasure d_model 2)
      (fun ω k j ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k j) (ffnVarC 2) :=
    ((isFFNHeInit_iff (ffnInitMeasure d_model 2) _).mp hF).2.2.1
  have hA : MemLp (ffn2DHidden d_model 0) 2 (ffnInitMeasure d_model 2) :=
    ffn2DHidden_memLp_two d_model 0
  have hB : MemLp (ffn2DHidden d_model 1) 2 (ffnInitMeasure d_model 2) :=
    ffn2DHidden_memLp_two d_model 1
  have hindAB := indepFun_ffn2DHidden_fc2 d_model
  have heval : (fun ω ↦ ‖WithLp.toLp 2 ((ffnSampleLayer d_model 2 ω).eval
      NeuralNetwork.relu (ffnSampleX ω))‖) =
      fun ω ↦ ‖WithLp.toLp 2 (fun k ↦ ffn2DHidden d_model 0 ω *
        (ffnSampleLayer d_model 2 ω).fc2.weight k 0 +
        ffn2DHidden d_model 1 ω * (ffnSampleLayer d_model 2 ω).fc2.weight k 1)‖ := by
    ext ω
    congr 2
    ext k
    have hfull : (ffnSampleLayer d_model 2 ω).eval NeuralNetwork.relu (ffnSampleX ω) k =
        (ffnSubnet (ffnSampleLayer d_model 2 ω) (Equiv.refl (Fin 2)).toEmbedding).eval
          NeuralNetwork.relu (ffnSampleX ω) k := by
      have hsub : ffnSubnet (ffnSampleLayer d_model 2 ω) (Equiv.refl (Fin 2)).toEmbedding =
          ffnSampleLayer d_model 2 ω := by
        ext <;> simp
      rw [hsub]
    rw [hfull, ffnSubnet_eval_eq_sum ((isZeroBiasFFN_iff _).mpr ⟨rfl, rfl⟩)
      (Equiv.refl (Fin 2)).toEmbedding (ffnSampleX ω) k, Fin.sum_univ_two]
    simp only [Equiv.coe_toEmbedding, Equiv.refl_apply, ffn2DHidden]
    ring
  rw [heval, expected_norm_linear_comb_gaussianEntries hC hA hB hindAB]

private lemma integral_ffn2DHidden_eq (d_model : ℕ) :
    ∫ ω, ffn2DHidden d_model 0 ω ∂(ffnInitMeasure d_model 2) =
      ∫ ω, ffn2DHidden d_model 1 ω ∂(ffnInitMeasure d_model 2) := by
  have hF := isFFNHeInit_ffnSampleLayer d_model 2
  have hW := (isGaussianEntries_iff (ffnInitMeasure d_model 2) _ _).mp
    ((isFFNHeInit_iff (ffnInitMeasure d_model 2) _).mp hF).2.1
  have hrow_law : ∀ j : Fin 2, HasLaw (fun ω i ↦ (ffnSampleLayer d_model 2 ω).fc1.weight j i)
      (gaussianPi (Fin d_model) (ffnVarW d_model))
      (ffnInitMeasure d_model 2) := by
    intro j
    have hindj : iIndepFun (fun i ω ↦ (ffnSampleLayer d_model 2 ω).fc1.weight j i)
        (ffnInitMeasure d_model 2) :=
      hW.1.precomp (g := fun i : Fin d_model ↦ (j, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hpi := hindj.hasLaw_infinitePi (fun i ↦ hW.2 j i)
      (aemeasurable_pi_iff.mpr fun i ↦ (hW.2 j i).aemeasurable)
    rw [gaussianPi_def]
    exact hpi
  have hid_w : IdentDistrib (fun ω i ↦ (ffnSampleLayer d_model 2 ω).fc1.weight 0 i)
      (fun ω i ↦ (ffnSampleLayer d_model 2 ω).fc1.weight 1 i)
      (ffnInitMeasure d_model 2) (ffnInitMeasure d_model 2) :=
    (hrow_law 0).identDistrib (hrow_law 1)
  have hx_meas : AEMeasurable (ffnSampleX (d_model := d_model) (d_inner := 2))
      (ffnInitMeasure d_model 2) :=
    aemeasurable_of_isIIDComponents (isIIDZeroMeanUnitVar_ffnSampleX d_model 2).isIIDComponents
  have hind_x : ∀ j : Fin 2, IndepFun (fun ω i ↦ (ffnSampleLayer d_model 2 ω).fc1.weight j i)
      (ffnSampleX (d_model := d_model) (d_inner := 2)) (ffnInitMeasure d_model 2) := fun j ↦ by
    let ιj : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
    exact (indepFun_fc1_subnet_x (indepFun_ffnSampleLayer_x d_model 2) ιj).comp
      (measurable_pi_apply 0) measurable_id
  have hpair : IdentDistrib
      (fun ω ↦ (fun i ↦ (ffnSampleLayer d_model 2 ω).fc1.weight 0 i, ffnSampleX ω))
      (fun ω ↦ (fun i ↦ (ffnSampleLayer d_model 2 ω).fc1.weight 1 i, ffnSampleX ω))
      (ffnInitMeasure d_model 2) (ffnInitMeasure d_model 2) :=
    hid_w.prodMk (IdentDistrib.refl hx_meas) (hind_x 0) (hind_x 1)
  have hφ : Measurable (fun p : (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦
      NeuralNetwork.relu (∑ i : Fin d_model, p.1 i * p.2 i)) :=
    measurable_relu.comp (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd))
  exact (hpair.comp hφ).integral_eq

private lemma gaussianPi_norm_sq_ge_half_prob {d : ℕ} (hd : 0 < d) :
    (1 / 12 : ℝ) ≤ (gaussianPi (Fin d) 1).real {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ i, x i ^ 2} := by
  have hG_indep : iIndepFun (fun k (x : Fin d → ℝ) ↦ x k) (gaussianPi (Fin d) 1) := by
    rw [gaussianPi_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin d ↦ gaussianReal 0 1)
  have hG_law : ∀ k : Fin d,
      HasLaw (fun x : Fin d → ℝ ↦ x k) (gaussianReal 0 1) (gaussianPi (Fin d) 1) := by
    intro k
    rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin d ↦ gaussianReal 0 1) k).hasLaw
  let Y : (Fin d → ℝ) → ℝ := fun x ↦ (∑ k : Fin d, x k ^ 2) / (d : ℝ)
  have hG4 : ∀ k : Fin d, MemLp (fun x : Fin d → ℝ ↦ x k) 4 (gaussianPi (Fin d) 1) :=
    fun k ↦ memLp_of_hasLaw_gaussianReal (hG_law k) 4 (by simp)
  have hG2 : ∀ k : Fin d, MemLp (fun x : Fin d → ℝ ↦ x k ^ 2) 2 (gaussianPi (Fin d) 1) := by
    intro k
    have hm : AEStronglyMeasurable (fun x : Fin d → ℝ ↦ x k ^ 2) (gaussianPi (Fin d) 1) :=
      ((hG_law k).aemeasurable.pow_const 2).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    have h4 : Integrable (fun x : Fin d → ℝ ↦ ‖x k‖ ^ (4 : ℝ)) (gaussianPi (Fin d) 1) :=
      (hG4 k).integrable_norm_rpow (by norm_num) (by simp)
    refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_ofNat, Real.norm_eq_abs, ← sq_abs (x k)]
    ring
  have hY_mem : MemLp Y 2 (gaussianPi (Fin d) 1) := by
    have hsum : MemLp (fun x : Fin d → ℝ ↦ ∑ k : Fin d, x k ^ 2) 2 (gaussianPi (Fin d) 1) :=
      memLp_finsetSum Finset.univ fun k _ ↦ hG2 k
    have hmul := hsum.const_mul (d : ℝ)⁻¹
    have heq : (fun x : Fin d → ℝ ↦ (d : ℝ)⁻¹ * ∑ k : Fin d, x k ^ 2) = Y := by
      ext x; simp only [Y, div_eq_inv_mul]
    rwa [heq] at hmul
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hG_sq : ∀ k : Fin d, ∫ x : Fin d → ℝ, x k ^ 2 ∂(gaussianPi (Fin d) 1) = 1 := fun k ↦ by
    have hcomp := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
    rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at hcomp
    simpa only [Function.comp_def, NNReal.coe_one] using hcomp
  have hG_pow4 : ∀ k : Fin d, ∫ x : Fin d → ℝ, x k ^ 4 ∂(gaussianPi (Fin d) 1) = 3 := fun k ↦ by
    have hcomp := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 4) (by fun_prop)
    have htau : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one] using
        TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simpa only [Function.comp_def] using hcomp.trans htau
  have hY_int : ∫ x, Y x ∂(gaussianPi (Fin d) 1) = 1 := by
    simp only [Y, integral_div]
    rw [integral_finsetSum _ fun k _ ↦ (hG2 k).integrable one_le_two]
    simp only [hG_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hd_pos.ne'
  have hY_sq : ∫ x, Y x ^ 2 ∂(gaussianPi (Fin d) 1) ≤ 3 := by
    have hexp : (fun x ↦ Y x ^ 2) =
        fun x ↦ (∑ k : Fin d, ∑ j : Fin d, x k ^ 2 * x j ^ 2) / (d : ℝ) ^ 2 := by
      ext x
      dsimp only [Y]
      rw [div_pow, sq, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hterm_int : ∀ k j : Fin d,
        Integrable (fun x : Fin d → ℝ ↦ x k ^ 2 * x j ^ 2) (gaussianPi (Fin d) 1) :=
      fun k j ↦ (hG2 k).integrable_mul (hG2 j)
    rw [hexp, integral_div, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
      hterm_int k j]
    have hinner : ∀ k : Fin d, ∫ x : Fin d → ℝ, (∑ j : Fin d, x k ^ 2 * x j ^ 2)
        ∂(gaussianPi (Fin d) 1) =
        ∑ j : Fin d, ∫ x : Fin d → ℝ, x k ^ 2 * x j ^ 2 ∂(gaussianPi (Fin d) 1) :=
      fun k ↦ integral_finsetSum _ fun j _ ↦ hterm_int k j
    simp_rw [hinner]
    have hterm_val : ∀ k j : Fin d,
        ∫ x : Fin d → ℝ, x k ^ 2 * x j ^ 2 ∂(gaussianPi (Fin d) 1) = if k = j then 3 else 1 := by
      intro k j
      split_ifs with hkj
      · subst hkj
        have h4 : (fun x : Fin d → ℝ ↦ x k ^ 2 * x k ^ 2) = fun x ↦ x k ^ 4 := by
          ext x; ring
        rw [h4, hG_pow4 k]
      · have hind_sq : IndepFun (fun x : Fin d → ℝ ↦ x k ^ 2) (fun x ↦ x j ^ 2)
            (gaussianPi (Fin d) 1) :=
          (hG_indep.indepFun hkj).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [hind_sq.integral_fun_mul_eq_mul_integral
          (hG2 k).aestronglyMeasurable (hG2 j).aestronglyMeasurable,
          hG_sq k, hG_sq j, mul_one]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm_val k j]
    have hsum_eq : (∑ k : Fin d, ∑ j : Fin d, if k = j then (3 : ℝ) else 1) =
        (d : ℝ) ^ 2 + 2 * (d : ℝ) := by
      have hsplit : ∀ k : Fin d, (∑ j : Fin d, if k = j then (3 : ℝ) else 1) = (d : ℝ) + 2 := by
        intro k
        have hrew : (fun j : Fin d ↦ if k = j then (3 : ℝ) else 1) =
            fun j : Fin d ↦ (1 : ℝ) + if k = j then 2 else 0 := by
          ext j; split_ifs <;> ring
        rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, mul_one]
      simp_rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_eq, div_le_iff₀ (pow_pos hd_pos 2)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hpz := paleyZygmund_sq_half
    (fun x ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hd_pos.le)
    hY_mem hY_int hY_sq
  have hset : {x : Fin d → ℝ | (1 / 2 : ℝ) ≤ Y x} =
      {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ i, x i ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Y, le_div_iff₀ hd_pos]
    constructor <;> intro h <;> linarith
  rwa [hset] at hpz

private lemma gaussianReal_ge_half_sqrt_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (hu : HasLaw u (gaussianReal 0 v) P) :
    (3 / 32 : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) * Real.sqrt (v : ℝ) ≤ u ω} := by
  let s : ℝ := Real.sqrt (v : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv
  let G : Ω → ℝ := fun ω ↦ s⁻¹ * u ω
  have hG : HasLaw G (gaussianReal 0 1) P := by
    have hmul := gaussianReal_mul_const hu s⁻¹
    have hvar : NNReal.mk (s⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
      ext
      change s⁻¹ ^ 2 * (v : ℝ) = 1
      rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
    have hfn : (fun ω ↦ u ω * s⁻¹) = G := by ext ω; dsimp only [G]; ring
    simpa only [mul_zero, hvar, hfn] using hmul
  have hG_neg : HasLaw (-G) (gaussianReal 0 1) P := by
    simpa only [neg_zero] using gaussianReal_neg hG
  have heq : P.real {ω | (1 / 2 : ℝ) ≤ G ω} = P.real {ω | (1 / 2 : ℝ) ≤ (-G) ω} := by
    have h1 := hG.measureReal_eq (measurableSet_le measurable_const measurable_id :
      MeasurableSet {x : ℝ | (1 / 2 : ℝ) ≤ x})
    have h2 := hG_neg.measureReal_eq (measurableSet_le measurable_const measurable_id :
      MeasurableSet {x : ℝ | (1 / 2 : ℝ) ≤ x})
    rw [h1, h2]
  have hunion : {ω | (1 / 2 : ℝ) ≤ |G ω|} ⊆
      {ω | (1 / 2 : ℝ) ≤ G ω} ∪ {ω | (1 / 2 : ℝ) ≤ (-G) ω} := by
    intro ω hω
    change (1 / 2 : ℝ) ≤ |G ω| at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  have htail := gaussianReal_abs_ge_half hG
  have hmono := measureReal_mono hunion (measure_ne_top P _)
  have hule := measureReal_union_le (μ := P) {ω | (1 / 2 : ℝ) ≤ G ω} {ω | (1 / 2 : ℝ) ≤ (-G) ω}
  have hG_ge : (3 / 32 : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) ≤ G ω} := by linarith
  have hset : {ω | (1 / 2 : ℝ) ≤ G ω} = {ω | (1 / 2 : ℝ) * s ≤ u ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, G]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hs_pos.le
      rwa [mul_inv_cancel_left₀ hs_pos.ne', mul_comm s (1 / 2 : ℝ)] at this
    · intro h
      calc
        (1 / 2 : ℝ) = s⁻¹ * ((1 / 2 : ℝ) * s) := by field_simp [hs_pos.ne']
        _ ≤ s⁻¹ * u ω := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs_pos.le)
  rwa [← hset]

private lemma gaussianReal_nonpos_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → ℝ} {v : ℝ≥0} (hu : HasLaw u (gaussianReal 0 v) P) :
    (1 / 2 : ℝ) ≤ P.real {ω | u ω ≤ 0} := by
  have hu_neg : HasLaw (-u) (gaussianReal 0 v) P := by
    simpa only [neg_zero] using gaussianReal_neg hu
  have heq : P.real {ω | u ω ≤ 0} = P.real {ω | (-u) ω ≤ 0} := by
    rw [hu.measureReal_eq measurableSet_Iic, hu_neg.measureReal_eq measurableSet_Iic]
  have huniv : ({ω | u ω ≤ 0} ∪ {ω | (-u) ω ≤ 0} : Set Ω) = Set.univ := by
    ext ω
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    rcases le_total (u ω) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by change (-u) ω ≤ 0; rw [Pi.neg_apply]; linarith)
  have h1 : P.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
  have hle : P.real Set.univ ≤ P.real {ω | u ω ≤ 0} + P.real {ω | (-u) ω ≤ 0} := by
    rw [← huniv]
    exact measureReal_union_le (μ := P) _ _
  linarith

private lemma ffn2D_pos_zero_prob_ge {d_model : ℕ} (hd : 0 < d_model) :
    (1 / 256 : ℝ) ≤ (ffnInitMeasure d_model 2).real
      {ω | (1 / 2 : ℝ) ≤ ffn2DHidden d_model 0 ω ∧ ffn2DHidden d_model 1 ω = 0} := by
  let u₀ : (Fin d_model → ℝ) → (Fin 2 × Fin d_model → ℝ) → ℝ :=
    fun x w ↦ ∑ i : Fin d_model, w (0, i) * x i
  let u₁ : (Fin d_model → ℝ) → (Fin 2 × Fin d_model → ℝ) → ℝ :=
    fun x w ↦ ∑ i : Fin d_model, w (1, i) * x i
  let Ax : Set (Fin d_model → ℝ) := {x | (d_model : ℝ) / 2 ≤ ∑ i : Fin d_model, x i ^ 2}
  let S : Set ((Fin d_model → ℝ) × (Fin 2 × Fin d_model → ℝ)) :=
    {p | p.1 ∈ Ax ∧ (1 / 2 : ℝ) ≤ u₀ p.1 p.2 ∧ u₁ p.1 p.2 ≤ 0}
  have hAx_meas : MeasurableSet Ax :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).pow_const 2)
  have hu₀_meas : Measurable (fun p : (Fin d_model → ℝ) × (Fin 2 × Fin d_model → ℝ) ↦
      u₀ p.1 p.2) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply (0, i)).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
  have hu₁_meas : Measurable (fun p : (Fin d_model → ℝ) × (Fin 2 × Fin d_model → ℝ) ↦
      u₁ p.1 p.2) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply (1, i)).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
  have hS_meas : MeasurableSet S :=
    (hAx_meas.preimage measurable_fst).inter
      ((measurableSet_le measurable_const hu₀_meas).inter
        (measurableSet_le hu₁_meas measurable_const))
  let μW : Measure (Fin 2 × Fin d_model → ℝ) :=
    gaussianPi (Fin 2 × Fin d_model) (ffnVarW d_model)
  have hmp_xw : MeasurePreserving
      (fun ω : FFNSample d_model 2 ↦ (ω.1, ω.2.1))
      (ffnInitMeasure d_model 2) ((gaussianPi (Fin d_model) 1).prod μW) := by
    rw [ffnInitMeasure_eq_var]
    exact (MeasurePreserving.id (gaussianPi (Fin d_model) 1)).prod measurePreserving_fst
  have hsub_ev : {ω : FFNSample d_model 2 | (ω.1, ω.2.1) ∈ S} ⊆
      {ω | (1 / 2 : ℝ) ≤ ffn2DHidden d_model 0 ω ∧ ffn2DHidden d_model 1 ω = 0} := by
    rintro ω ⟨_, h0, h1⟩
    simp only [Set.mem_ofPred_eq, ffn2DHidden, ffnSampleLayer_fc1_weight, ffnSampleX_apply,
      NeuralNetwork.relu_def]
    exact ⟨le_trans h0 (le_max_left _ _), max_eq_right h1⟩
  have hreal_eq : ((gaussianPi (Fin d_model) 1).prod μW).real S =
      (ffnInitMeasure d_model 2).real {ω | (ω.1, ω.2.1) ∈ S} :=
    (hmp_xw.measureReal_preimage hS_meas.nullMeasurableSet).symm
  have hind_prod : Integrable (S.indicator fun _ ↦ (1 : ℝ))
      ((gaussianPi (Fin d_model) 1).prod μW) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hint_S : ((gaussianPi (Fin d_model) 1).prod μW).real S =
      ∫ x, (∫ w, (S.indicator fun _ ↦ (1 : ℝ)) (x, w) ∂μW) ∂(gaussianPi (Fin d_model) 1) := by
    rw [← integral_prod _ hind_prod, integral_indicator hS_meas]
    simp [smul_eq_mul]
  have hslice_meas : ∀ x : Fin d_model → ℝ,
      MeasurableSet {w : Fin 2 × Fin d_model → ℝ | (x, w) ∈ S} :=
    fun x ↦ hS_meas.preimage (measurable_const.prodMk measurable_id)
  have hslice_eq : ∀ x : Fin d_model → ℝ,
      (∫ w, (S.indicator fun _ ↦ (1 : ℝ)) (x, w) ∂μW) =
        μW.real {w : Fin 2 × Fin d_model → ℝ | (x, w) ∈ S} := by
    intro x
    have hind_x : (fun w ↦ (S.indicator fun _ ↦ (1 : ℝ)) (x, w)) =
        {w | (x, w) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext w
      simp [Set.indicator_apply]
    rw [hind_x, integral_indicator (hslice_meas x)]
    simp [smul_eq_mul]
  let f : (Fin d_model → ℝ) → ℝ := fun x ↦
    μW.real {w : Fin 2 × Fin d_model → ℝ | (x, w) ∈ S}
  have hf_int : Integrable f (gaussianPi (Fin d_model) 1) := by
    have hprod_left := hind_prod.integral_prod_left
    refine hprod_left.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact hslice_eq x
  have hf_ge : ∀ x ∈ Ax, (3 / 64 : ℝ) ≤ f x := by
    intro x hx
    have heq_set : {w : Fin 2 × Fin d_model → ℝ | (x, w) ∈ S} =
        {w | (1 / 2 : ℝ) ≤ u₀ x w} ∩ {w | u₁ x w ≤ 0} := by
      ext w
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, hx, true_and]
    let W₀ : (Fin 2 × Fin d_model → ℝ) → Fin d_model → ℝ := fun w i ↦ w (0, i)
    let W₁ : (Fin 2 × Fin d_model → ℝ) → Fin d_model → ℝ := fun w i ↦ w (1, i)
    have hW_iIndep : iIndepFun (fun idx (w : Fin 2 × Fin d_model → ℝ) ↦ w idx) μW := by
      dsimp only [μW]
      rw [gaussianPi_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : Fin 2 × Fin d_model ↦ gaussianReal 0 (ffnVarW d_model))
    have hW_law : ∀ idx : Fin 2 × Fin d_model,
        HasLaw (fun w : Fin 2 × Fin d_model → ℝ ↦ w idx)
          (gaussianReal 0 (ffnVarW d_model)) μW := by
      intro idx
      dsimp only [μW]
      rw [gaussianPi_def]
      exact (measurePreserving_eval_infinitePi
        (fun _ : Fin 2 × Fin d_model ↦ gaussianReal 0 (ffnVarW d_model)) idx).hasLaw
    have hW₀_iIndep : iIndepFun (fun i w ↦ W₀ w i) μW :=
      hW_iIndep.precomp (g := fun i ↦ ((0 : Fin 2), i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hW₁_iIndep : iIndepFun (fun i w ↦ W₁ w i) μW :=
      hW_iIndep.precomp (g := fun i ↦ ((1 : Fin 2), i)) fun _ _ h ↦ (Prod.mk.inj h).2
    let v_x : ℝ≥0 := NNReal.mk (((ffnVarW d_model : ℝ)) * ∑ i : Fin d_model, x i ^ 2)
      (by positivity)
    have hv_ge_one : 1 ≤ (v_x : ℝ) := by
      change 1 ≤ (ffnVarW d_model : ℝ) * ∑ i : Fin d_model, x i ^ 2
      rw [ffnVarW_coe]
      have hdm : (0 : ℝ) < d_model := Nat.cast_pos.mpr hd
      have hax : (d_model : ℝ) / 2 ≤ ∑ i : Fin d_model, x i ^ 2 := hx
      calc
        (1 : ℝ) = (2 / (d_model : ℝ)) * ((d_model : ℝ) / 2) := by
          field_simp [hdm.ne']
        _ ≤ (2 / (d_model : ℝ)) * ∑ i : Fin d_model, x i ^ 2 := by gcongr
    have hu₀_law : HasLaw (u₀ x) (gaussianReal 0 v_x) μW :=
      hasLaw_sum_mul_const_gaussianReal hW₀_iIndep (fun i ↦ hW_law (0, i)) x
    have hu₁_law : HasLaw (u₁ x) (gaussianReal 0 v_x) μW :=
      hasLaw_sum_mul_const_gaussianReal hW₁_iIndep (fun i ↦ hW_law (1, i)) x
    have hdisj : Disjoint (Finset.image (fun i : Fin d_model ↦ ((0 : Fin 2), i)) Finset.univ)
        (Finset.image (fun i : Fin d_model ↦ ((1 : Fin 2), i)) Finset.univ) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨_, _, h⟩
      simp at h
    have hind_sets := hW_iIndep.indepFun_finset₀
      (Finset.image (fun i : Fin d_model ↦ ((0 : Fin 2), i)) Finset.univ)
      (Finset.image (fun i : Fin d_model ↦ ((1 : Fin 2), i)) Finset.univ) hdisj
      fun idx ↦ (hW_law idx).aemeasurable
    let s₀ := Finset.image (fun i : Fin d_model ↦ ((0 : Fin 2), i)) Finset.univ
    let s₁ := Finset.image (fun i : Fin d_model ↦ ((1 : Fin 2), i)) Finset.univ
    have hφ₀ : Measurable (fun g : ↥s₀ → ℝ ↦ ∑ i : Fin d_model,
        g ⟨(0, i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ * x i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply _).mul measurable_const
    have hφ₁ : Measurable (fun g : ↥s₁ → ℝ ↦ ∑ i : Fin d_model,
        g ⟨(1, i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ * x i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply _).mul measurable_const
    have hind_u : IndepFun (u₀ x) (u₁ x) μW := hind_sets.comp hφ₀ hφ₁
    have hinter : μW.real ((u₀ x ⁻¹' Set.Ici (1 / 2 : ℝ)) ∩ (u₁ x ⁻¹' Set.Iic (0 : ℝ))) =
        μW.real (u₀ x ⁻¹' Set.Ici (1 / 2 : ℝ)) * μW.real (u₁ x ⁻¹' Set.Iic (0 : ℝ)) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        hind_u.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Iic,
        ENNReal.toReal_mul]
    have hp0_ge : (3 / 32 : ℝ) ≤ μW.real {w | (1 / 2 : ℝ) ≤ u₀ x w} := by
      have h32 := gaussianReal_ge_half_sqrt_prob (lt_of_lt_of_le zero_lt_one hv_ge_one) hu₀_law
      have hsqrt1 : 1 ≤ Real.sqrt (v_x : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hv_ge_one
      have hsub : {w | (1 / 2 : ℝ) * Real.sqrt (v_x : ℝ) ≤ u₀ x w} ⊆
          {w | (1 / 2 : ℝ) ≤ u₀ x w} := fun w hw ↦ by
        change (1 / 2 : ℝ) * Real.sqrt (v_x : ℝ) ≤ u₀ x w at hw
        change (1 / 2 : ℝ) ≤ u₀ x w
        nlinarith
      exact h32.trans (measureReal_mono hsub (measure_ne_top μW _))
    have hp1_ge : (1 / 2 : ℝ) ≤ μW.real {w | u₁ x w ≤ 0} :=
      gaussianReal_nonpos_prob hu₁_law
    have hp0 : (3 / 32 : ℝ) ≤ μW.real (u₀ x ⁻¹' Set.Ici (1 / 2 : ℝ)) := hp0_ge
    have hp1 : (1 / 2 : ℝ) ≤ μW.real (u₁ x ⁻¹' Set.Iic (0 : ℝ)) := hp1_ge
    dsimp only [f]
    rw [heq_set]
    change (3 / 64 : ℝ) ≤ μW.real ((u₀ x ⁻¹' Set.Ici (1 / 2 : ℝ)) ∩ (u₁ x ⁻¹' Set.Iic 0))
    rw [hinter]
    nlinarith [measureReal_nonneg (μ := μW) (s := u₀ x ⁻¹' Set.Ici (1 / 2 : ℝ)),
      measureReal_nonneg (μ := μW) (s := u₁ x ⁻¹' Set.Iic 0)]
  have hsplit := (integral_add_compl hAx_meas hf_int).symm
  have hcompl_nonneg : 0 ≤ ∫ x in Axᶜ, f x ∂(gaussianPi (Fin d_model) 1) :=
    setIntegral_nonneg hAx_meas.compl fun _ _ ↦ measureReal_nonneg
  have hAx_int : (3 / 64 : ℝ) * (gaussianPi (Fin d_model) 1).real Ax ≤
      ∫ x in Ax, f x ∂(gaussianPi (Fin d_model) 1) := by
    have hmono := setIntegral_mono_on integrableOn_const hf_int.integrableOn hAx_meas hf_ge
    simpa only [setIntegral_const, smul_eq_mul,
      mul_comm ((gaussianPi (Fin d_model) 1).real Ax) (3 / 64 : ℝ)] using hmono
  have hAx_prob : (1 / 12 : ℝ) ≤ (gaussianPi (Fin d_model) 1).real Ax :=
    gaussianPi_norm_sq_ge_half_prob hd
  have hfin : (1 / 256 : ℝ) ≤ ((gaussianPi (Fin d_model) 1).prod μW).real S := by
    rw [hint_S]
    simp_rw [hslice_eq]
    change (1 / 256 : ℝ) ≤ ∫ x, f x ∂(gaussianPi (Fin d_model) 1)
    linarith
  exact hfin.trans (by rw [hreal_eq]; exact measureReal_mono hsub_ev (measure_ne_top _ _))

/-- Exact quantitative gap for `thm:ffn_scale_factor` at `d_inner = 2, d_inner' = 1`, valid
for every model dimension `d_model ≥ 1`. -/
theorem ffn_scale_factor_exact_gap_every_dim {d_model : ℕ} (hd : 0 < d_model) :
    (1 / 80000 : ℝ) * Real.sqrt (d_model : ℝ) ≤
      Real.sqrt ((1 : ℝ) / 2) * ∫ ω, ‖WithLp.toLp 2 ((ffnSampleLayer d_model 2 ω).eval
          NeuralNetwork.relu (ffnSampleX ω))‖ ∂(ffnInitMeasure d_model 2) -
        ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (ffnSampleLayer d_model 2 ω)
            (Fin.castLEEmb (by decide : 1 ≤ 2))).eval
            NeuralNetwork.relu (ffnSampleX ω))‖ ∂(ffnInitMeasure d_model 2) := by
  let z0 := ffn2DHidden d_model 0
  let z1 := ffn2DHidden d_model 1
  let D : FFNSample d_model 2 → ℝ :=
    fun ω ↦ Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2) / Real.sqrt 2 - (z0 ω + z1 ω) / 2
  have hz0_mem : MemLp z0 2 (ffnInitMeasure d_model 2) := ffn2DHidden_memLp_two d_model 0
  have hz1_mem : MemLp z1 2 (ffnInitMeasure d_model 2) := ffn2DHidden_memLp_two d_model 1
  have hz0_int : Integrable z0 (ffnInitMeasure d_model 2) := hz0_mem.integrable one_le_two
  have hz1_int : Integrable z1 (ffnInitMeasure d_model 2) := hz1_mem.integrable one_le_two
  have hnorm_mem : MemLp (fun ω ↦ Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2)) 2
      (ffnInitMeasure d_model 2) := by
    have hle : ∀ ω, ‖Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2)‖ ≤ ‖z0 ω + z1 ω‖ := fun ω ↦ by
      have h0 := ffn2DHidden_nonneg d_model 0 ω
      have h1 := ffn2DHidden_nonneg d_model 1 ω
      dsimp only [z0, z1]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (add_nonneg h0 h1),
        ← Real.sqrt_sq (add_nonneg h0 h1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2))
        (ffnInitMeasure d_model 2) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hz0_mem.aestronglyMeasurable.pow 2).add (hz1_mem.aestronglyMeasurable.pow 2))
    exact (hz0_mem.add hz1_mem).of_le hmeas (Filter.Eventually.of_forall hle)
  have hD_int : Integrable D (ffnInitMeasure d_model 2) := by
    have h1 : Integrable (fun ω ↦ Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2) / Real.sqrt 2)
        (ffnInitMeasure d_model 2) :=
      (hnorm_mem.integrable one_le_two).div_const _
    have h2 : Integrable (fun ω ↦ (z0 ω + z1 ω) / 2) (ffnInitMeasure d_model 2) :=
      (hz0_int.add hz1_int).div_const _
    exact h1.sub h2
  have hD_nonneg : ∀ ω, 0 ≤ D ω := fun ω ↦ by
    have hle := sum_abs_div_sqrt2_le_norm (z0 ω) (z1 ω)
      (ffn2DHidden_nonneg d_model 0 ω) (ffn2DHidden_nonneg d_model 1 ω)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hdiv := div_le_div_of_nonneg_right hle hpos.le
    rw [div_div, ← sq, hsq2] at hdiv
    dsimp only [D]
    linarith
  let A : Set (FFNSample d_model 2) := {ω | (1 / 2 : ℝ) ≤ z0 ω ∧ z1 ω = 0}
  have hD_ge_on_A : ∀ ω ∈ A, (1 / 12 : ℝ) ≤ D ω := by
    intro ω ⟨hz0_ge, hz1_eq⟩
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hinv_gt : (2 / 3 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr zero_lt_two) |>.mpr hsqrt2_lt
    have hval : D ω = z0 ω * ((Real.sqrt 2)⁻¹ - 1 / 2) := by
      simp only [D, hz1_eq, zero_pow two_ne_zero, add_zero, div_eq_inv_mul]
      rw [Real.sqrt_sq (ffn2DHidden_nonneg d_model 0 ω)]
      ring
    rw [hval]
    nlinarith
  have hA_sub : A ⊆ {ω | (1 / 12 : ℝ) ≤ D ω} := fun ω hω ↦ hD_ge_on_A ω hω
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hD_nonneg) hD_int (1 / 12 : ℝ)
  have hprobA := ffn2D_pos_zero_prob_ge hd
  have hD_integral : (1 / 3072 : ℝ) ≤ ∫ ω, D ω ∂(ffnInitMeasure d_model 2) := by
    have h1 := measureReal_mono hA_sub (measure_ne_top (ffnInitMeasure d_model 2) _)
    nlinarith
  have hD_eq : ∫ ω, D ω ∂(ffnInitMeasure d_model 2) =
      Real.sqrt ((1 : ℝ) / 2) *
        ∫ ω, Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2) ∂(ffnInitMeasure d_model 2) -
        ∫ ω, z0 ω ∂(ffnInitMeasure d_model 2) := by
    have hsqrt_half : Real.sqrt ((1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    have hint_norm : Integrable (fun ω ↦ Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2))
        (ffnInitMeasure d_model 2) :=
      hnorm_mem.integrable one_le_two
    have heq_sub : ∫ ω, D ω ∂(ffnInitMeasure d_model 2) =
        (∫ ω, Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2) / Real.sqrt 2 ∂(ffnInitMeasure d_model 2)) -
          ∫ ω, (z0 ω + z1 ω) / 2 ∂(ffnInitMeasure d_model 2) :=
      integral_sub (hint_norm.div_const _) ((hz0_int.add hz1_int).div_const _)
    rw [heq_sub, integral_div, integral_div, integral_add hz0_int hz1_int,
      ← integral_ffn2DHidden_eq d_model, hsqrt_half, div_eq_inv_mul]
    ring
  have hF := isFFNHeInit_ffnSampleLayer d_model 2
  have hC := ((isFFNHeInit_iff (ffnInitMeasure d_model 2) _).mp hF).2.2.1
  have hC' := (isGaussianEntries_iff (ffnInitMeasure d_model 2) _ _).mp hC
  have hC0_indep : iIndepFun (fun k ω ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)
      (ffnInitMeasure d_model 2) :=
    hC'.1.precomp (g := fun k : Fin d_model ↦ (k, (0 : Fin 2))) fun _ _ h ↦ (Prod.mk.inj h).1
  have hC0_law : ∀ k : Fin d_model,
      HasLaw (fun ω ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)
        (gaussianReal 0 (ffnVarC 2)) (ffnInitMeasure d_model 2) :=
    fun k ↦ hC'.2 k 0
  have hcol_ge : (1 / 24 : ℝ) * Real.sqrt (d_model : ℝ) ≤
      ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
        ∂(ffnInitMeasure d_model 2) := by
    have hv_pos : (0 : ℝ) < (ffnVarC 2 : ℝ) := by rw [ffnVarC_coe]; norm_num
    have hge := gaussianEntries_col_expected_norm_ge hd hv_pos hC0_indep hC0_law
    rw [ffnVarC_coe] at hge
    have hsqrt_eq : Real.sqrt ((d_model : ℝ) * (1 / (2 : ℕ)) / 2) =
        (1 / 2 : ℝ) * Real.sqrt (d_model : ℝ) := by
      rw [show (d_model : ℝ) * (1 / ((2 : ℕ) : ℝ)) / 2 = (1 / 2 : ℝ) ^ 2 * (d_model : ℝ) by
        norm_num; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_eq] at hge
    linarith
  rw [ffn2DFullExpectation d_model, ffn2DSubExpectation d_model]
  have hfactor : Real.sqrt ((1 : ℝ) / 2) *
        ((∫ ω, Real.sqrt (z0 ω ^ 2 + z1 ω ^ 2) ∂(ffnInitMeasure d_model 2)) *
          ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
            ∂(ffnInitMeasure d_model 2)) -
        (∫ ω, z0 ω ∂(ffnInitMeasure d_model 2)) *
          ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
            ∂(ffnInitMeasure d_model 2) =
      (∫ ω, D ω ∂(ffnInitMeasure d_model 2)) *
        ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
          ∂(ffnInitMeasure d_model 2) := by
    rw [hD_eq]
    ring
  rw [hfactor]
  have h1 : (1 / 3072 : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (d_model : ℝ)) ≤
      (∫ ω, D ω ∂(ffnInitMeasure d_model 2)) *
        ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (ffnSampleLayer d_model 2 ω).fc2.weight k 0)‖
          ∂(ffnInitMeasure d_model 2) :=
    mul_le_mul hD_integral hcol_ge (by positivity) (by linarith)
  have h2 : (1 / 80000 : ℝ) * Real.sqrt (d_model : ℝ) ≤
      (1 / 3072 : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (d_model : ℝ)) := by
    have hnonneg : 0 ≤ Real.sqrt (d_model : ℝ) := Real.sqrt_nonneg _
    nlinarith
  exact h2.trans h1

/-- Formal refutation of `thm:ffn_scale_factor` (`submission.tex:830-867`) under all standing
and local hypotheses: at `d_inner = 2`, `d_inner' = 1`, for every threshold `D : ℕ` (in fact
for every `d_model ≥ 1`), there exists a probability space, `N(0, I)` input, and independent
He-initialized FFN violating `E[‖y'_ffn‖] = √(d_inner' / d_inner) * E[‖y_ffn‖]`. -/
theorem not_thm_ffn_scale_factor :
    ¬ (∃ D : ℕ, ∀ (d_model : ℕ), D ≤ d_model → 0 < d_model →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (x : Ω → Fin d_model → ℝ) (F : Ω → FeedForwardSublayer d_model 2),
        IsIIDZeroMeanUnitVar P x → IsFFNHeInit P F →
        IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P →
        ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (F ω) (Fin.castLEEmb (by decide : 1 ≤ 2))).eval
            NeuralNetwork.relu (x ω))‖ ∂P =
          Real.sqrt ((1 : ℝ) / 2) *
            ∫ ω, ‖WithLp.toLp 2 ((F ω).eval NeuralNetwork.relu (x ω))‖ ∂P) := by
  rintro ⟨D, hclaim⟩
  let d_model := max D 1
  have hd_D : D ≤ d_model := le_max_left D 1
  have hd_pos : 0 < d_model := lt_of_lt_of_le Nat.zero_lt_one (le_max_right D 1)
  have heq := hclaim d_model hd_D hd_pos (ffnInitMeasure d_model 2) ffnSampleX
    (ffnSampleLayer d_model 2) (isIIDZeroMeanUnitVar_ffnSampleX d_model 2)
    (isFFNHeInit_ffnSampleLayer d_model 2) (indepFun_ffnSampleLayer_x d_model 2)
  have hgap := ffn_scale_factor_exact_gap_every_dim hd_pos
  have hpos : (0 : ℝ) < (1 / 80000 : ℝ) * Real.sqrt (d_model : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))
  linarith

/-- Universally quantified refutation of `thm:ffn_scale_factor` (`submission.tex:830-867`)
across all dimensions `(d_model, d_inner, d_inner')` and subset embeddings `ι`. -/
theorem not_thm_ffn_scale_factor_general :
    ¬ (∃ D : ℕ, ∀ (d_model d_inner d_inner' : ℕ), D ≤ d_model → 0 < d_model → 0 < d_inner →
      d_inner' ≤ d_inner →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (x : Ω → Fin d_model → ℝ) (F : Ω → FeedForwardSublayer d_model d_inner)
        (ι : Fin d_inner' ↪ Fin d_inner),
        IsIIDZeroMeanUnitVar P x → IsFFNHeInit P F →
        IndepFun (fun ω ↦ ffnWeightPair (F ω)) x P →
        ∫ ω, ‖WithLp.toLp 2 ((ffnSubnet (F ω) ι).eval NeuralNetwork.relu (x ω))‖ ∂P =
          Real.sqrt ((d_inner' : ℝ) / (d_inner : ℝ)) *
            ∫ ω, ‖WithLp.toLp 2 ((F ω).eval NeuralNetwork.relu (x ω))‖ ∂P) := by
  rintro ⟨D, hclaim⟩
  refine not_thm_ffn_scale_factor ⟨D, fun d_model hd_D hd_pos Ω _ P _ x F hx hF hind ↦ ?_⟩
  simpa using hclaim d_model 2 1 hd_D hd_pos (by decide) (by decide) P x F
    (Fin.castLEEmb (by decide : 1 ≤ 2)) hx hF hind

end FFNCounterexample

end Papers.arxiv_2511_03983
