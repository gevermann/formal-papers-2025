module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Safder, Bum Jun Kim, "MAGDrop:
   Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees", arXiv:2510.18410
   (v3), https://arxiv.org/abs/2510.18410. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18410.Defs
public import Papers.arxiv_2510_18410.Algorithm
public import Papers.arxiv_2510_18410.SubspaceKL
public import Papers.arxiv_2510_18410.PacBayesKL
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.InformationTheory.KullbackLeibler.Variational
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# PAC-Bayes Generalization Bounds, Two-Phase Certification, and MC Certificates for MAGDrop

Clean-room Lean 4 formalization of Adeel Safder and Bum Jun Kim, *"MAGDrop: Momentum Adaptive
Gradient Dropout With Provable Generalization Guarantees"* (`arXiv:2510.18410v3`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `headPredict`, `headZeroOneLoss`, `measurable_argmaxFin`, `measurable_argmaxClass`,
  `measurable_headLogits`, `measurable_headPredict`, `measurable_headLoss`,
  `measurable_headZeroOneLoss`: classifier head prediction, bounded $0$--$1$ loss, measurability.
* `pacBayes_hoeffding_ereal`, `pacBayes_hoeffding_bound`: fixed-temperature PAC-Bayes–Hoeffding.
* `magdrop_fullHead_pacBayes_of_bounded_loss`, `magdrop_fullHead_pacBayes_theorem1`:
  end-to-end Full-Head MAGDrop Theorem 1.
* `magdrop_subspace_pacBayes_theorem1`, `magdrop_subspace_twoPhase_product_theorem1`:
  MAGDrop-Subspace Theorem 1 and $S_0 \perp S$ product-space certification.
* `mcEmpRisk_hoeffding`, `subspace_mc_certificate_joint`, `mcCorrection_cifar10_bounds`: MC
  concentration and joint $1 - \delta_{\mathrm{PB}} - \delta_{\mathrm{MC}}$ `compProd` certificates.
* `multilayer_pacBayes_theorem1`: $L$-layer product extension.
* `exists_magdrop_pacBayes_intended_witness`: joint intended-domain non-vacuity witness.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_18410

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 1: Classifier Head Prediction, Losses, and Measurability -/

/-- Linear classifier head prediction $h_{\mathbf{w}}(x) = \arg\max_j (W f(x) + b)_j$. -/
def headPredict {𝒳 : Type*} {K d : ℕ} [NeZero K] (f : 𝒳 → EuclideanSpace ℝ (Fin d))
    (b : Fin K → ℝ) (w : Fin (K * d) → ℝ) (x : 𝒳) : Fin K :=
  argmaxClass (headLogits f b (reshapeVec w) x)

@[simp] theorem headPredict_apply {𝒳 : Type*} {K d : ℕ} [NeZero K]
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) (w : Fin (K * d) → ℝ) (x : 𝒳) :
    headPredict f b w x = argmaxClass (headLogits f b (reshapeVec w) x) := by rfl

/-- Multiclass $0$--$1$ loss $\mathbf{1}[h_{\mathbf{w}}(x) \neq y]$ of the linear head. -/
def headZeroOneLoss {𝒳 : Type*} {K d : ℕ} [NeZero K] (f : 𝒳 → EuclideanSpace ℝ (Fin d))
    (b : Fin K → ℝ) (w : Fin (K * d) → ℝ) (x : 𝒳) (y : Fin K) : ℝ :=
  zeroOneLoss (headPredict f b w x) y

@[simp] theorem headZeroOneLoss_apply {𝒳 : Type*} {K d : ℕ} [NeZero K]
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) (w : Fin (K * d) → ℝ) (x : 𝒳)
    (y : Fin K) : headZeroOneLoss f b w x y = zeroOneLoss (headPredict f b w x) y := by rfl

/-- The multiclass $0$--$1$ head loss always lies in $[0, 1]$. -/
theorem headZeroOneLoss_mem_Icc {𝒳 : Type*} {K d : ℕ} [NeZero K]
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ) (w : Fin (K * d) → ℝ)
    (x : 𝒳) (y : Fin K) : headZeroOneLoss f b w x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [headZeroOneLoss_apply, zeroOneLoss_def]; split_ifs <;> norm_num

private lemma measurable_eval_fin {α ι β : Type*} [MeasurableSpace α] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace β]
    {idx : α → ι} (hidx : Measurable idx) (F : ι → α → β) (hF : ∀ i, Measurable (F i)) :
    Measurable fun a ↦ F (idx a) a := fun s hs ↦ by
  rw [show (fun a ↦ F (idx a) a) ⁻¹' s = ⋃ i : ι, idx ⁻¹' {i} ∩ F i ⁻¹' s from by ext a; simp]
  exact MeasurableSet.iUnion fun i ↦ (hidx (measurableSet_singleton i)).inter (hF i hs)

/-- Measurability of `argmaxFin` on `Fin (n + 1) → ℝ`. -/
theorem measurable_argmaxFin : ∀ {n : ℕ}, Measurable (@argmaxFin n)
  | 0 => (show (@argmaxFin 0) = fun _ ↦ (0 : Fin 1) from funext argmaxFin_zero) ▸ measurable_const
  | n + 1 => by
    rw [show (@argmaxFin (n + 1)) = fun f : Fin (n + 2) → ℝ ↦
        let j := argmaxFin (fun i : Fin (n + 1) ↦ f i.castSucc)
        if f j.castSucc < f (Fin.last (n + 1)) then Fin.last (n + 1) else j.castSucc from
      funext argmaxFin_succ]
    have hj : Measurable fun f : Fin (n + 2) → ℝ ↦
        argmaxFin (fun i : Fin (n + 1) ↦ f i.castSucc) :=
      measurable_argmaxFin.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)
    exact Measurable.ite (measurableSet_lt (measurable_eval_fin hj (fun i f ↦ f i.castSucc)
      fun i ↦ measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last (n + 1))))
      measurable_const (measurable_from_top.comp hj)

/-- Measurability of `argmaxClass` on `Fin K → ℝ` for `NeZero K`. -/
theorem measurable_argmaxClass {K : ℕ} [NeZero K] : Measurable (@argmaxClass K _) := by
  cases K with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact (funext argmaxClass_succ) ▸ measurable_argmaxFin

/-- Joint measurability of classifier head logits in `(w, x)`. -/
theorem measurable_headLogits {𝒳 : Type*} [MeasurableSpace 𝒳] {K d : ℕ}
    {f : 𝒳 → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (b : Fin K → ℝ) :
    Measurable fun p : (Fin (K * d) → ℝ) × 𝒳 ↦ headLogits f b (reshapeVec p.1) p.2 := by
  rw [show (fun p : (Fin (K * d) → ℝ) × 𝒳 ↦ headLogits f b (reshapeVec p.1) p.2) =
      fun p j ↦ (∑ i : Fin d, p.1 (finProdFinEquiv (j, i)) * f p.2 i) + b j from
    by ext p j; simp [headLogits_apply, reshapeVec_apply]]
  refine Measurable.of_eval fun j ↦ (Finset.measurable_sum _ fun i _ ↦ ?_).add measurable_const
  exact ((measurable_pi_apply _).comp measurable_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hf.comp measurable_snd))

/-- Joint measurability of `headPredict` in `(w, x)`. -/
theorem measurable_headPredict {𝒳 : Type*} [MeasurableSpace 𝒳] {K d : ℕ} [NeZero K]
    {f : 𝒳 → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (b : Fin K → ℝ) :
    Measurable fun p : (Fin (K * d) → ℝ) × 𝒳 ↦ headPredict f b p.1 p.2 :=
  (funext fun p ↦ headPredict_apply f b p.1 p.2 : _ = fun p : (Fin (K * d) → ℝ) × 𝒳 ↦
    argmaxClass (headLogits f b (reshapeVec p.1) p.2)) ▸
    measurable_argmaxClass.comp (measurable_headLogits hf b)

/-- Joint measurability of any measurable loss composed with `headLogits` in `(w, x, y)`. -/
theorem measurable_headLoss {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {K d : ℕ}
    {f : 𝒳 → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (b : Fin K → ℝ)
    {ℓ : (Fin K → ℝ) → 𝒴 → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable fun p : (Fin (K * d) → ℝ) × 𝒳 × 𝒴 ↦
      ℓ (headLogits f b (reshapeVec p.1) p.2.1) p.2.2 :=
  hℓ.comp (((measurable_headLogits hf b).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd))

/-- Joint measurability of `headZeroOneLoss` in `(w, x, y)`. -/
theorem measurable_headZeroOneLoss {𝒳 : Type*} [MeasurableSpace 𝒳] {K d : ℕ} [NeZero K]
    {f : 𝒳 → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (b : Fin K → ℝ) :
    Measurable fun p : (Fin (K * d) → ℝ) × 𝒳 × Fin K ↦
      headZeroOneLoss f b p.1 p.2.1 p.2.2 := by
  let ℓ : (Fin K → ℝ) → Fin K → ℝ := fun logits y ↦ zeroOneLoss (argmaxClass logits) y
  have hℓ : Measurable (Function.uncurry ℓ) :=
    (show Function.uncurry ℓ = fun q : (Fin K → ℝ) × Fin K ↦
        if argmaxClass q.1 = q.2 then (0 : ℝ) else 1 from by ext q; exact zeroOneLoss_def _ _) ▸
      Measurable.ite (measurableSet_eq_fun (measurable_argmaxClass.comp measurable_fst)
        measurable_snd) measurable_const measurable_const
  simpa [ℓ, headZeroOneLoss_apply, headPredict_apply] using measurable_headLoss hf b hℓ

/-- Empirical Gibbs risk lies in `[0, 1]` for `[0, 1]`-bounded measurable losses when `n > 0`. -/
theorem empGibbsRisk_mem_Icc {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ] {n : ℕ} (hn : 0 < n)
    (S : Fin n → 𝒳 × 𝒴) {loss : ℋ → 𝒳 → 𝒴 → ℝ}
    (hloss_meas : ∀ i, Measurable fun w ↦ loss w (S i).1 (S i).2)
    (hbnd : ∀ i w, loss w (S i).1 (S i).2 ∈ Set.Icc (0 : ℝ) 1)
    (Q : Measure ℋ) [IsProbabilityMeasure Q] : empGibbsRisk S loss Q ∈ Set.Icc (0 : ℝ) 1 :=
  (empGibbsRisk_def S loss Q) ▸ mean_fin_mem_Icc hn fun i ↦ integral_mem_Icc Q (hloss_meas i)
    (hbnd i)

/-- True Gibbs risk lies in `[0, 1]` for `[0, 1]`-bounded jointly measurable losses. -/
theorem trueGibbsRisk_mem_Icc {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (D : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure D]
    {loss : ℋ → 𝒳 → 𝒴 → ℝ} (hloss_meas : Measurable fun p : ℋ × 𝒳 × 𝒴 ↦ loss p.1 p.2.1 p.2.2)
    (hbnd : ∀ w x y, loss w x y ∈ Set.Icc (0 : ℝ) 1) (Q : Measure ℋ) [IsProbabilityMeasure Q] :
    trueGibbsRisk D loss Q ∈ Set.Icc (0 : ℝ) 1 :=
  (trueGibbsRisk_def D loss Q) ▸ integral_mem_Icc Q
    hloss_meas.stronglyMeasurable.integral_prod_right'.measurable fun w ↦
    integral_mem_Icc D (hloss_meas.comp (measurable_const.prodMk measurable_id)) fun _ ↦ hbnd w _ _

/-! ### Section 2: General PAC-Bayes–Hoeffding Bound (`eq:bound`, `thm:main`) -/

/-- Pushforward integral identity for a sample projection `S` with marginal `D`. -/
theorem integral_sample_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {D : Measure α} {S : Ω → α} (hS : Measurable S) (hmap : μ.map S = D)
    {g : α → ℝ} (hg : Measurable g) : ∫ ω, g (S ω) ∂μ = ∫ a, g a ∂D := by
  have h := integral_map hS.aemeasurable (by rw [hmap]; exact hg.aestronglyMeasurable)
  rw [hmap] at h; exact h.symm

private lemma integral_mem_Icc_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : (∫ x, f x ∂μ) ∈ Set.Icc a b :=
  have hi := Integrable.of_mem_Icc a b hf_meas.aemeasurable (ae_of_all μ hf)
  ⟨(by simp : (∫ _ : α, a ∂μ) = a) ▸ integral_mono (integrable_const a) hi fun x ↦ (hf x).1,
    (integral_mono hi (integrable_const b) fun x ↦ (hf x).2).trans_eq (by simp)⟩

/-- Sub-Gaussian MGF parameter `1 / 4` for centered `[0, 1]`-bounded random variables. -/
theorem hasSubgaussianMGF_mean_sub_of_mem_Icc {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {Y : α → ℝ} (hY : Measurable Y)
    (hbnd : ∀ a, Y a ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun a ↦ (∫ u, Y u ∂ν) - Y a) (1 / 4 : ℝ≥0) ν := by
  have h0 := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := Y) (a := (0 : ℝ)) (b := 1)
    hY.aemeasurable (ae_of_all ν hbnd)
  rw [show ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) from by ext; norm_num] at h0
  exact h0.neg.congr (ae_of_all ν fun a ↦ by simp)

/-- Variance scaling simplification `(1 / N)^2 * (N * 1/4) = 1 / (4 * N)`. -/
theorem avg_quarter_coe_eq {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card ι = N) (a : ℝ≥0) (ha : (a : ℝ) = ((N : ℝ)⁻¹) ^ 2) :
    ((a * ∑ _ : ι, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / (4 * (N : ℝ)) := by
  rw [NNReal.coe_mul, ha, NNReal.coe_sum, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
  field_simp [(Nat.cast_pos.mpr hN).ne']

private lemma markov_lt_real {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z ν) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hEZ : ∫ ω, Z ω ∂ν ≤ M) :
    MeasurableSet {ω | Z ω < (1 / δ) * M} ∧ 1 - δ ≤ ν.real {ω | Z ω < (1 / δ) * M} := by
  let T : ℝ := (1 / δ) * M; have hE := measurableSet_lt hZ_meas (measurable_const (a := T))
  have hmk : T * ν.real {ω | T ≤ Z ω} ≤ ∫ ω, Z ω ∂ν := by
    simpa [measureReal_def] using mul_meas_ge_le_integral_of_nonneg (ae_of_all ν hZ_nn) hZ_int T
  have hdiv : M / T = δ := by simp only [T]; field_simp [hδ.ne', hM.ne']
  have hEc : ν.real {ω | Z ω < T}ᶜ ≤ δ := by
    rw [show {ω | Z ω < T}ᶜ = {ω | T ≤ Z ω} by ext ω; simp]
    linarith [(le_div_iff₀' (mul_pos (one_div_pos.mpr hδ) hM)).mpr (hmk.trans hEZ)]
  rw [measureReal_compl hE, probReal_univ] at hEc; exact ⟨hE, by linarith⟩

private lemma markov_lt_ennreal {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {Z : Ω → ℝ≥0∞} (hZ_meas : Measurable Z)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hEZ : ∫⁻ ω, Z ω ∂ν ≤ ENNReal.ofReal M) :
    MeasurableSet {ω | Z ω < ENNReal.ofReal (M / δ)} ∧
      1 - δ ≤ ν.real {ω | Z ω < ENNReal.ofReal (M / δ)} := by
  let T : ℝ≥0∞ := ENNReal.ofReal (M / δ)
  have hE := measurableSet_lt hZ_meas (measurable_const (a := T))
  have hmul : T * ν {ω | Z ω < T}ᶜ ≤ T * ENNReal.ofReal δ := by
    rw [show {ω | Z ω < T}ᶜ = {ω | T ≤ Z ω} by ext ω; simp,
      ← ENNReal.ofReal_mul (div_pos hM hδ).le, div_mul_cancel₀ _ hδ.ne']
    exact (mul_meas_ge_le_lintegral hZ_meas T).trans hEZ
  have hEc : ν.real {ω | Z ω < T}ᶜ ≤ δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (div_pos hM hδ)).ne'
      ENNReal.ofReal_ne_top).mp hmul)).trans_eq (ENNReal.toReal_ofReal hδ.le)
  rw [measureReal_compl hE, probReal_univ] at hEc; exact ⟨hE, by linarith⟩

private lemma mgf_sub_emp_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (lam : ℝ)
    {Y : Fin n → Ω → ℝ} {r : ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y μ) (hY_bnd : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = r) :
    ∫ ω, Real.exp (lam * (r - (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω)) ∂μ ≤
      Real.exp (lam ^ 2 / (8 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun
    (hY_indep.comp (fun _ u ↦ r - u) (fun _ ↦ measurable_const.sub measurable_id))
    (s := Finset.univ) fun i _ ↦ (hY_mean i) ▸ hasSubgaussianMGF_mean_sub_of_mem_Icc μ
      (hY_meas i) (hY_bnd i)).const_mul (n : ℝ)⁻¹
  have hfun (ω : Ω) : r - (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (r - Y i ω) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hmgf := hscaled.mgf_le lam; simp only [ProbabilityTheory.mgf] at hmgf
  rw [show (∫ ω, Real.exp (lam * (r - (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω)) ∂μ) =
    ∫ ω, Real.exp (lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, (r - Y i ω))) ∂μ by simp_rw [hfun]]
  exact hmgf.trans_eq (congrArg Real.exp ((congrArg (fun x : ℝ ↦ x * lam ^ 2 / 2)
    (avg_quarter_coe_eq (ι := Fin n) hn (Fintype.card_fin n) _ rfl)).trans (by ring)))

private lemma hoeffding_of_integral_lt {ℋ : Type*} [MeasurableSpace ℋ]
    (P : Measure ℋ) [IsProbabilityMeasure P] (Q : Measure ℋ) [IsProbabilityMeasure Q]
    {n : ℕ} {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ)
    {R emp : ℋ → ℝ} (hR_meas : Measurable R) (hemp_meas : Measurable emp)
    (hR_bnd : ∀ h, R h ∈ Set.Icc (0 : ℝ) 1) (hemp_bnd : ∀ h, emp h ∈ Set.Icc (0 : ℝ) 1)
    (hkl : klDiv Q P ≠ ⊤)
    (hZ : ∫ h, Real.exp (lam * (R h - emp h)) ∂P < (1 / δ) * Real.exp (lam ^ 2 / (8 * (n : ℝ)))) :
    ∫ h, R h ∂Q ≤ (∫ h, emp h ∂Q) + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam +
      lam / (8 * (n : ℝ)) := by
  let g : ℋ → ℝ := fun h ↦ lam * (R h - emp h)
  have hgb (h : ℋ) : g h ∈ Set.Icc (-lam) lam :=
    ⟨by nlinarith [(hR_bnd h).1, (hemp_bnd h).2], by nlinarith [(hR_bnd h).2, (hemp_bnd h).1]⟩
  have hgm : Measurable g := (hR_meas.sub hemp_meas).const_mul lam
  have heint := Integrable.of_mem_Icc (Real.exp (-lam)) (Real.exp lam) hgm.exp.aemeasurable
    (ae_of_all P fun h ↦ ⟨Real.exp_le_exp.mpr (hgb h).1, Real.exp_le_exp.mpr (hgb h).2⟩)
  have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (Integrable.of_mem_Icc (-lam) lam hgm.aemeasurable (ae_of_all Q hgb)) heint)
  have hZp : 0 < ∫ h, Real.exp (g h) ∂P := lt_of_lt_of_le (Real.exp_pos (-lam)) <|
    (by simp : Real.exp (-lam) = ∫ _ : ℋ, Real.exp (-lam) ∂P) ▸
      integral_mono (integrable_const _) heint fun h ↦ Real.exp_le_exp.mpr (hgb h).1
  have hlog : Real.log (∫ h, Real.exp (g h) ∂P) ≤ Real.log (1 / δ) + lam ^ 2 / (8 * (n : ℝ)) := by
    have hlt := Real.log_le_log hZp hZ.le
    rwa [Real.log_mul (one_div_pos.mpr hδ0).ne' (Real.exp_pos _).ne', Real.log_exp] at hlt
  have hgap : ∫ h, g h ∂Q = lam * (∫ h, R h ∂Q - ∫ h, emp h ∂Q) := by
    rw [integral_const_mul, integral_sub (Integrable.of_mem_Icc 0 1 hR_meas.aemeasurable
      (ae_of_all Q hR_bnd)) (Integrable.of_mem_Icc 0 1 hemp_meas.aemeasurable
        (ae_of_all Q hemp_bnd))]
  have hdiv := (le_div_iff₀ hlam).mpr (by linarith : (∫ h, R h ∂Q - ∫ h, emp h ∂Q) * lam ≤
    (klDiv Q P).toReal + Real.log (1 / δ) + lam ^ 2 / (8 * (n : ℝ)))
  rw [show ((klDiv Q P).toReal + Real.log (1 / δ) + lam ^ 2 / (8 * (n : ℝ))) / lam =
    ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ)) by
    field_simp [hlam.ne']] at hdiv; linarith

/-- **PAC-Bayes–Hoeffding generalization bound (real-valued form, `eq:bound`, `thm:main`)**. -/
theorem pacBayes_hoeffding_bound {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ) (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        ∫ h, R h ∂Q ≤ (∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q) +
          ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ)) := by
  have hRb (h : ℋ) : R h ∈ Set.Icc (0 : ℝ) 1 := (hmean ⟨0, hn⟩ h) ▸ integral_mem_Icc μ
    ((hloss_meas ⟨0, hn⟩).comp (measurable_id.prodMk measurable_const)) fun ω ↦ hbnd ⟨0, hn⟩ ω h
  let emp : Ω → ℋ → ℝ := fun ω h ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h
  have hemp_m : Measurable (Function.uncurry emp) :=
    (Finset.measurable_sum _ fun i _ ↦ hloss_meas i).const_mul _
  have hemp_b (ω : Ω) (h : ℋ) := mean_fin_mem_Icc hn fun i ↦ hbnd i ω h
  let f : Ω → ℋ → ℝ := fun ω h ↦ Real.exp (lam * (R h - emp ω h))
  have hf_m : Measurable (Function.uncurry f) :=
    (((hR_meas.comp measurable_snd).sub hemp_m).const_mul lam).exp
  have hf_int := Integrable.of_mem_Icc (Real.exp (-lam)) (Real.exp lam) hf_m.aemeasurable
    (ae_of_all (μ.prod P) fun p ↦ ⟨Real.exp_le_exp.mpr (by nlinarith [(hRb p.2).1,
      (hemp_b p.1 p.2).2]), Real.exp_le_exp.mpr (by nlinarith [(hRb p.2).2,
        (hemp_b p.1 p.2).1])⟩)
  have hEZ : ∫ ω, (∫ h, f ω h ∂P) ∂μ ≤ Real.exp (lam ^ 2 / (8 * (n : ℝ))) :=
    calc ∫ ω, (∫ h, f ω h ∂P) ∂μ = ∫ h, (∫ ω, f ω h ∂μ) ∂P := integral_integral_swap hf_int
      _ ≤ ∫ _ : ℋ, Real.exp (lam ^ 2 / (8 * (n : ℝ))) ∂P := integral_mono hf_int.integral_prod_right
          (integrable_const _) fun h ↦ mgf_sub_emp_le_of_iIndepFun hn lam (fun i ↦
            (hloss_meas i).comp (measurable_id.prodMk measurable_const)) (hindep h)
            (fun i ω ↦ hbnd i ω h) (fun i ↦ hmean i h)
      _ = Real.exp (lam ^ 2 / (8 * (n : ℝ))) := by simp
  have ⟨hEm, hEp⟩ := markov_lt_real μ hf_m.stronglyMeasurable.integral_prod_right.measurable
    (fun ω ↦ integral_nonneg fun h ↦ (Real.exp_pos _).le) hf_int.integral_prod_left
    (Real.exp_pos _) hδ.1 hEZ
  exact ⟨_, hEm, hEp, fun ω hω Q _ hkl ↦ hoeffding_of_integral_lt P Q hlam hδ.1 hR_meas
    (hemp_m.comp (measurable_const.prodMk measurable_id)) hRb (hemp_b ω) hkl hω⟩

/-- **PAC-Bayes–Hoeffding generalization bound (`EReal` form, `eq:bound`, `thm:main`)**. -/
theorem pacBayes_hoeffding_ereal {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ) (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
        ((∫ h, R h ∂Q : ℝ) : EReal) ≤
          ((∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q : ℝ) : EReal) +
            (((klDiv Q P : ℝ≥0∞) : EReal) + ((Real.log (1 / δ) : ℝ) : EReal)) /
              ((lam : ℝ) : EReal) + ((lam / (8 * (n : ℝ)) : ℝ) : EReal) := by
  obtain ⟨E, hEm, hEp, hE⟩ :=
    pacBayes_hoeffding_bound μ P hn hlam hδ R lossSample hR_meas hloss_meas hindep hbnd hmean
  refine ⟨E, hEm, hEp, fun ω hω Q _ ↦ ?_⟩
  by_cases hkl : klDiv Q P = ⊤
  · rw [hkl, EReal.coe_ennreal_top, EReal.top_add_coe, EReal.top_div_of_pos_ne_top
      (by exact_mod_cast hlam) (EReal.coe_ne_top lam), EReal.coe_add_top, EReal.top_add_coe]
    exact le_top
  · have hkl_eq : ((klDiv Q P : ℝ≥0∞) : EReal) = ((klDiv Q P).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hkl]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hkl_eq, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]; exact hE ω hω Q hkl

/-! ### Section 3: Reusable Sample Theorem 1 and Full-Head MAGDrop Theorem 1 -/

/-- Nonnegativity of `log (2 * √n / δ)` for `0 < n` and `0 < δ ≤ 1`. -/
theorem log_two_sqrt_div_nonneg' {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (2 * Real.sqrt (n : ℝ) / δ) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hn
  rw [one_le_div hδ0]; linarith

private lemma kl_triple_of_transfer {ℋ ℋ' 𝒳 𝒴 : Type*} [MeasurableSpace ℋ] [MeasurableSpace ℋ']
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n) (D : Measure (𝒳 × 𝒴))
    (S : Fin n → 𝒳 × 𝒴) (loss : ℋ → 𝒳 → 𝒴 → ℝ) (P Q : Measure ℋ) (P' Q' : Measure ℋ')
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {e t : ℝ} {he : e ∈ Set.Icc (0 : ℝ) 1}
    {ht : t ∈ Set.Icc (0 : ℝ) 1} {empMem : empGibbsRisk S loss Q ∈ Set.Icc (0 : ℝ) 1}
    {trueMem : trueGibbsRisk D loss Q ∈ Set.Icc (0 : ℝ) 1}
    (hemp_eq : empGibbsRisk S loss Q = e) (htrue_eq : trueGibbsRisk D loss Q = t)
    (hkl_eq : klDiv Q P = klDiv Q' P') (hkl : klDiv Q' P' ≠ ⊤)
    (hraw : binaryKL ⟨e, he⟩ ⟨t, ht⟩ ≤
      (klDiv Q' P' + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ))) / n) :
    binaryKL ⟨empGibbsRisk S loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
      ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
    trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk S loss Q, empMem⟩
      (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
    trueGibbsRisk D loss Q ≤ empGibbsRisk S loss Q +
      Real.sqrt (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ))) := by
  have hleft : binaryKL ⟨empGibbsRisk S loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ =
      binaryKL ⟨e, he⟩ ⟨t, ht⟩ := by
    congr 1 <;> [exact Subtype.ext hemp_eq; exact Subtype.ext htrue_eq]
  have hklQP : klDiv Q P ≠ ⊤ := hkl_eq ▸ hkl
  have hkl_b : binaryKL ⟨empGibbsRisk S loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
      ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) := by
    refine (hleft ▸ hkl_eq ▸ hraw).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_add ENNReal.toReal_nonneg
      (log_two_sqrt_div_nonneg' hn hδ0 hδ1), ENNReal.ofReal_toReal hklQP, ENNReal.ofReal_natCast n]
  have hinv : trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk S loss Q, empMem⟩
      (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) := by
    rcases le_or_gt (trueGibbsRisk D loss Q) (empGibbsRisk S loss Q) with hte | het
    · exact hte.trans (InformationTheory.le_binaryKLUpperInv ⟨empGibbsRisk S loss Q, empMem⟩ _)
    · exact (InformationTheory.le_binaryKLUpperInv_iff
        (p := ⟨empGibbsRisk S loss Q, empMem⟩) (q := ⟨trueGibbsRisk D loss Q, trueMem⟩)
        het.le _).mpr hkl_b
  have hsqrt := (klInv_le_min_add_sqrt_div_two ⟨empGibbsRisk S loss Q, empMem⟩
    (div_nonneg (add_nonneg (ENNReal.toReal_nonneg (a := klDiv Q P))
      (log_two_sqrt_div_nonneg' hn hδ0 hδ1)) (Nat.cast_nonneg n))).trans (min_le_right _ _)
  exact ⟨hkl_b, hinv, hinv.trans (hsqrt.trans_eq (by ring_nf))⟩

/-- Reusable sample-based Theorem 1 pair (`eq:bound` and `eq:kl_bound`/`eq:kl_inv`/`eq:bound_opt`)
for an arbitrary prior `P` on `ℋ`. -/
theorem pacBayes_sample_theorem1_pair {ℋ 𝒳 𝒴 Ω : Type*} [MeasurableSpace ℋ]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (D : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (S : Ω → Fin n → 𝒳 × 𝒴) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (hloss_meas : Measurable fun p : ℋ × 𝒳 × 𝒴 ↦ loss p.1 p.2.1 p.2.2)
    (hloss_bnd : ∀ h x y, loss h x y ∈ Set.Icc (0 : ℝ) 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    (∃ E₁ : Set Ω, MeasurableSet E₁ ∧ 1 - δ ≤ μ.real E₁ ∧
      ∀ ω ∈ E₁, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q +
          ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ))) ∧
    (∃ E₂ : Set Ω, MeasurableSet E₂ ∧ 1 - δ ≤ μ.real E₂ ∧
      ∀ ω ∈ E₂, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        let empMem := empGibbsRisk_mem_Icc hn (S ω)
          (fun _ ↦ hloss_meas.comp (measurable_id.prodMk measurable_const))
          (fun _ w ↦ hloss_bnd w _ _) Q
        let trueMem := trueGibbsRisk_mem_Icc D hloss_meas hloss_bnd Q
        binaryKL ⟨empGibbsRisk (S ω) loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
          ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk (S ω) loss Q, empMem⟩
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q + Real.sqrt
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)))) := by
  let R : ℋ → ℝ := fun h ↦ ∫ xy, loss h xy.1 xy.2 ∂D
  let ls : Fin n → Ω → ℋ → ℝ := fun i ω h ↦ loss h (S ω i).1 (S ω i).2
  have hRm : Measurable R := hloss_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hlsm : ∀ i, Measurable (Function.uncurry (ls i)) := fun i ↦
    hloss_meas.comp (measurable_snd.prodMk ((hS_meas i).comp measurable_fst))
  have hind : ∀ h, iIndepFun (fun i ω ↦ ls i ω h) μ := fun h ↦ hS_indep.comp
    (fun _ xy ↦ loss h xy.1 xy.2) fun _ ↦ hloss_meas.comp (measurable_const.prodMk measurable_id)
  have hiid : ∀ h i, μ.map (fun ω ↦ ls i ω h) = μ.map (fun ω ↦ ls ⟨0, hn⟩ ω h) := fun h i ↦
    have hg : Measurable fun xy : 𝒳 × 𝒴 ↦ loss h xy.1 xy.2 :=
      hloss_meas.comp (measurable_const.prodMk measurable_id)
    ((Measure.map_map hg (hS_meas i)).symm.trans (congrArg (Measure.map _) (hS_marg i))).trans
      ((congrArg (Measure.map _) (hS_marg ⟨0, hn⟩)).symm.trans
        (Measure.map_map hg (hS_meas ⟨0, hn⟩)))
  have hmn : ∀ i h, ∫ ω, ls i ω h ∂μ = R h := fun i h ↦
    integral_sample_eq (hS_meas i) (hS_marg i)
      (hloss_meas.comp (measurable_const.prodMk measurable_id))
  have hemp_eq (ω : Ω) (Q : Measure ℋ) [IsProbabilityMeasure Q] :
      empGibbsRisk (S ω) loss Q = ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, ls i ω h) ∂Q :=
    (empGibbsRisk_def (S ω) loss Q).trans (integral_mean_fin_eq Q
      (fun _ ↦ hloss_meas.comp (measurable_id.prodMk measurable_const))
      (fun _ w ↦ hloss_bnd w _ _)).symm
  have htrue_eq (Q : Measure ℋ) : ∫ h, R h ∂Q = trueGibbsRisk D loss Q :=
    (trueGibbsRisk_def D loss Q).symm
  obtain ⟨E₁, hE₁m, hE₁p, hE₁⟩ := pacBayes_hoeffding_bound μ P hn hlam hδ R ls hRm hlsm hind
    (fun _ _ _ ↦ hloss_bnd _ _ _) hmn
  obtain ⟨E₂, hE₂m, hE₂p, hE₂⟩ := pacBayes_binaryKL_uniform_ennreal μ P hn hδ.1 R ls hRm hlsm hind
    hiid (fun _ _ _ ↦ hloss_bnd _ _ _) hmn
  exact ⟨⟨E₁, hE₁m, hE₁p, fun ω hω Q _ hkl ↦ by
      simpa only [htrue_eq Q, ← hemp_eq ω Q] using hE₁ ω hω Q hkl⟩,
    ⟨E₂, hE₂m, hE₂p, fun ω hω Q _ hkl ↦ kl_triple_of_transfer hn D (S ω) loss P Q P Q hδ.1 hδ.2
      (hemp_eq ω Q) (htrue_eq Q).symm rfl hkl (hE₂ ω hω Q)⟩⟩

/-- Nonnegativity of Phase-2 unit posterior variance across momentum steps. -/
theorem unitPosteriorVar_phase2Gamma_nonneg {K : ℕ} {σBaseSq : ℝ} (hσ : 0 < σBaseSq) (c β : ℝ)
    (g : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    0 ≤ unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin defaultGammaMax β g t j) :=
  (unitPosteriorVar_pos_of_pos hσ (phase2Gamma_pos defaultGammaMin_pos
    defaultGammaMin_le_defaultGammaMax g t j)).le

/-- Nonnegativity of Phase-2 subspace posterior variance across momentum steps. -/
theorem subspacePosteriorVar_phase2Gamma_nonneg {r : ℕ} (hr : 0 < r) (c β : ℝ)
    (g : ℕ → Fin r → ℝ) (t : ℕ) (i : Fin r) :
    0 ≤ subspacePosteriorVar (subspacePriorVar r)
      (phase2Gamma c defaultGammaMin defaultGammaMax β g t i) :=
  (subspacePosteriorVar_pos_of_pos (subspacePriorVar_pos hr) (phase2Gamma_pos
    defaultGammaMin_pos defaultGammaMin_le_defaultGammaMax g t i)).le

private lemma phase2_unit_σSq_ne_zero {K : ℕ} {σBaseSq : ℝ} (hσ : 0 < σBaseSq) (c β : ℝ)
    (g : ℕ → Fin K → ℝ) (T : ℕ) (j : Fin K) :
    (⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin defaultGammaMax β g T j),
      unitPosteriorVar_phase2Gamma_nonneg hσ c β g T j⟩ : ℝ≥0) ≠ 0 :=
  NNReal.coe_ne_zero.mp (unitPosteriorVar_pos_of_pos hσ
    (phase2Gamma_pos defaultGammaMin_pos defaultGammaMin_le_defaultGammaMax g T j)).ne'

/-- Positivity (nonzeroness in `ℝ≥0`) of Phase-2 subspace posterior variance. -/
theorem phase2_subspace_σSq_ne_zero {r : ℕ} (hr : 0 < r) (c β : ℝ) (g : ℕ → Fin r → ℝ)
    (T : ℕ) (i : Fin r) :
    (⟨subspacePosteriorVar (subspacePriorVar r)
      (phase2Gamma c defaultGammaMin defaultGammaMax β g T i),
      subspacePosteriorVar_phase2Gamma_nonneg hr c β g T i⟩ : ℝ≥0) ≠ 0 :=
  NNReal.coe_ne_zero.mp (subspacePosteriorVar_pos_of_pos (subspacePriorVar_pos hr)
    (phase2Gamma_pos defaultGammaMin_pos defaultGammaMin_le_defaultGammaMax g T i)).ne'

/-- **End-to-end Full-Head MAGDrop Theorem 1 for general `[0, 1]`-bounded losses**. -/
theorem magdrop_fullHead_pacBayes_of_bounded_loss {K d n : ℕ} (hd : 0 < d) (hn : 8 ≤ n)
    {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (D : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin n → 𝒳 × 𝒴) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (b : Fin K → ℝ)
    (ℓ : (Fin K → ℝ) → 𝒴 → ℝ) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_bnd : ∀ logits y, ℓ logits y ∈ Set.Icc (0 : ℝ) 1)
    (μ₀ : Matrix (Fin K) (Fin d) ℝ) {σBaseSq lam δ : ℝ}
    (hσBase : 0 < σBaseSq) (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (c β : ℝ) :
    let σPriorSq : ℝ≥0 := ⟨fullHeadPriorVar d, fullHeadPriorVar_nonneg d⟩
    let P := fullHeadPrior μ₀ σPriorSq
    let loss : (Fin (K * d) → ℝ) → 𝒳 → 𝒴 → ℝ := fun w x y ↦ ℓ (headLogits f b (reshapeVec w) x) y
    (∃ E₁ : Set Ω, MeasurableSet E₁ ∧ 1 - δ ≤ μ.real E₁ ∧
      ∀ ω ∈ E₁, ∀ (μ_post : Matrix (Fin K) (Fin d) ℝ) (T : ℕ) (g : ℕ → Fin K → ℝ),
        let σSq : Fin K → ℝ≥0 := fun j ↦ ⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin
          defaultGammaMax β g T j), unitPosteriorVar_phase2Gamma_nonneg hσBase c β g T j⟩
        let Q := fullHeadPosterior μ_post σSq
        (∀ j, (19 / 20 : ℝ) * σBaseSq ≤ (σSq j : ℝ) ∧ (σSq j : ℝ) ≤ (21 / 20 : ℝ) * σBaseSq) ∧
        (klDiv Q P).toReal = ∑ j : Fin K, ∑ i : Fin d,
          gaussianKLTerm (σSq j : ℝ) (μ_post j i) (μ₀ j i) (fullHeadPriorVar d) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q +
          ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ))) ∧
    (∃ E₂ : Set Ω, MeasurableSet E₂ ∧ 1 - δ ≤ μ.real E₂ ∧
      ∀ ω ∈ E₂, ∀ (μ_post : Matrix (Fin K) (Fin d) ℝ) (T : ℕ) (g : ℕ → Fin K → ℝ),
        let σSq : Fin K → ℝ≥0 := fun j ↦ ⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin
          defaultGammaMax β g T j), unitPosteriorVar_phase2Gamma_nonneg hσBase c β g T j⟩
        let Q := fullHeadPosterior μ_post σSq
        let empMem := empGibbsRisk_mem_Icc (by omega) (S ω)
          (fun _ ↦ (measurable_headLoss hf b hℓ_meas).comp (measurable_id.prodMk measurable_const))
          (fun _ _ ↦ hℓ_bnd _ _) Q
        let trueMem := trueGibbsRisk_mem_Icc D (measurable_headLoss hf b hℓ_meas)
          (fun _ _ _ ↦ hℓ_bnd _ _) Q
        (∀ j, (19 / 20 : ℝ) * σBaseSq ≤ (σSq j : ℝ) ∧ (σSq j : ℝ) ≤ (21 / 20 : ℝ) * σBaseSq) ∧
        (klDiv Q P).toReal = ∑ j : Fin K, ∑ i : Fin d,
          gaussianKLTerm (σSq j : ℝ) (μ_post j i) (μ₀ j i) (fullHeadPriorVar d) ∧
        binaryKL ⟨empGibbsRisk (S ω) loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
          ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk (S ω) loss Q, empMem⟩
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q + Real.sqrt
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)))) := by
  dsimp only; let σPriorSq : ℝ≥0 := ⟨fullHeadPriorVar d, fullHeadPriorVar_nonneg d⟩
  let P := fullHeadPrior μ₀ σPriorSq
  have hσ₀ : σPriorSq ≠ 0 := NNReal.coe_ne_zero.mp (fullHeadPriorVar_pos hd).ne'
  obtain ⟨⟨E₁, hE₁m, hE₁p, hE₁⟩, ⟨E₂, hE₂m, hE₂p, hE₂⟩⟩ := pacBayes_sample_theorem1_pair D μ P
    (by omega) S hS_meas hS_indep hS_marg (fun w x y ↦ ℓ (headLogits f b (reshapeVec w) x) y)
    (measurable_headLoss hf b hℓ_meas) (fun _ _ _ ↦ hℓ_bnd _ _) hlam hδ
  refine ⟨⟨E₁, hE₁m, hE₁p, fun ω hω μ_post T g ↦ ?_⟩, ⟨E₂, hE₂m, hE₂p, fun ω hω μ_post T g ↦ ?_⟩⟩
  · let σSq : Fin K → ℝ≥0 := fun j ↦ ⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin
        defaultGammaMax β g T j), unitPosteriorVar_phase2Gamma_nonneg hσBase c β g T j⟩
    exact ⟨fun j ↦ unitPosteriorVar_phase2Gamma_mem_Icc hσBase.le c β g T j,
      toReal_klDiv_fullHead_eq μ_post μ₀ (phase2_unit_σSq_ne_zero hσBase c β g T) hσ₀,
      hE₁ ω hω (fullHeadPosterior μ_post σSq)
        (klDiv_fullHead_ne_top μ_post μ₀ (phase2_unit_σSq_ne_zero hσBase c β g T) hσ₀)⟩
  · let σSq : Fin K → ℝ≥0 := fun j ↦ ⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin
        defaultGammaMax β g T j), unitPosteriorVar_phase2Gamma_nonneg hσBase c β g T j⟩
    obtain ⟨hb1, hb2, hb3⟩ := hE₂ ω hω (fullHeadPosterior μ_post σSq)
      (klDiv_fullHead_ne_top μ_post μ₀ (phase2_unit_σSq_ne_zero hσBase c β g T) hσ₀)
    exact ⟨fun j ↦ unitPosteriorVar_phase2Gamma_mem_Icc hσBase.le c β g T j,
      toReal_klDiv_fullHead_eq μ_post μ₀ (phase2_unit_σSq_ne_zero hσBase c β g T) hσ₀, hb1, hb2,
        hb3⟩

/-- **End-to-end Full-Head MAGDrop Theorem 1 (`thm:main`)** connected to `headZeroOneLoss`. -/
theorem magdrop_fullHead_pacBayes_theorem1 {K d n : ℕ} (hd : 0 < d) (hn : 8 ≤ n) [NeZero K]
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × Fin K)) [IsProbabilityMeasure D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin n → 𝒳 × Fin K) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (b : Fin K → ℝ)
    (μ₀ : Matrix (Fin K) (Fin d) ℝ) {σBaseSq lam δ : ℝ}
    (hσBase : 0 < σBaseSq) (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (c β : ℝ) :
    let σPriorSq : ℝ≥0 := ⟨fullHeadPriorVar d, fullHeadPriorVar_nonneg d⟩
    let P := fullHeadPrior μ₀ σPriorSq
    (∃ E₁ : Set Ω, MeasurableSet E₁ ∧ 1 - δ ≤ μ.real E₁ ∧
      ∀ ω ∈ E₁, ∀ (μ_post : Matrix (Fin K) (Fin d) ℝ) (T : ℕ) (g : ℕ → Fin K → ℝ),
        let σSq : Fin K → ℝ≥0 := fun j ↦ ⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin
          defaultGammaMax β g T j), unitPosteriorVar_phase2Gamma_nonneg hσBase c β g T j⟩
        let Q := fullHeadPosterior μ_post σSq
        (∀ j, (19 / 20 : ℝ) * σBaseSq ≤ (σSq j : ℝ) ∧ (σSq j : ℝ) ≤ (21 / 20 : ℝ) * σBaseSq) ∧
        (klDiv Q P).toReal = ∑ j : Fin K, ∑ i : Fin d,
          gaussianKLTerm (σSq j : ℝ) (μ_post j i) (μ₀ j i) (fullHeadPriorVar d) ∧
        trueGibbsRisk D (headZeroOneLoss f b) Q ≤ empGibbsRisk (S ω) (headZeroOneLoss f b) Q +
          ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ))) ∧
    (∃ E₂ : Set Ω, MeasurableSet E₂ ∧ 1 - δ ≤ μ.real E₂ ∧
      ∀ ω ∈ E₂, ∀ (μ_post : Matrix (Fin K) (Fin d) ℝ) (T : ℕ) (g : ℕ → Fin K → ℝ),
        let σSq : Fin K → ℝ≥0 := fun j ↦ ⟨unitPosteriorVar σBaseSq (phase2Gamma c defaultGammaMin
          defaultGammaMax β g T j), unitPosteriorVar_phase2Gamma_nonneg hσBase c β g T j⟩
        let Q := fullHeadPosterior μ_post σSq
        let empMem := empGibbsRisk_mem_Icc (by omega) (S ω)
          (fun _ ↦ (measurable_headZeroOneLoss hf b).comp (measurable_id.prodMk measurable_const))
          (fun _ w ↦ headZeroOneLoss_mem_Icc f b w _ _) Q
        let trueMem := trueGibbsRisk_mem_Icc D (measurable_headZeroOneLoss hf b)
          (headZeroOneLoss_mem_Icc f b) Q
        (∀ j, (19 / 20 : ℝ) * σBaseSq ≤ (σSq j : ℝ) ∧ (σSq j : ℝ) ≤ (21 / 20 : ℝ) * σBaseSq) ∧
        (klDiv Q P).toReal = ∑ j : Fin K, ∑ i : Fin d,
          gaussianKLTerm (σSq j : ℝ) (μ_post j i) (μ₀ j i) (fullHeadPriorVar d) ∧
        binaryKL ⟨empGibbsRisk (S ω) (headZeroOneLoss f b) Q, empMem⟩
          ⟨trueGibbsRisk D (headZeroOneLoss f b) Q, trueMem⟩ ≤
          ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D (headZeroOneLoss f b) Q ≤
          klInv ⟨empGibbsRisk (S ω) (headZeroOneLoss f b) Q, empMem⟩
            (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D (headZeroOneLoss f b) Q ≤ empGibbsRisk (S ω) (headZeroOneLoss f b) Q +
          Real.sqrt
            (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)))) := by
  let ℓ : (Fin K → ℝ) → Fin K → ℝ := fun logits y ↦ zeroOneLoss (argmaxClass logits) y
  have hℓ_meas : Measurable (Function.uncurry ℓ) :=
    (show Function.uncurry ℓ = fun q : (Fin K → ℝ) × Fin K ↦
        if argmaxClass q.1 = q.2 then (0 : ℝ) else 1 from by ext q; exact zeroOneLoss_def _ _) ▸
      Measurable.ite (measurableSet_eq_fun (measurable_argmaxClass.comp measurable_fst)
        measurable_snd) measurable_const measurable_const
  simpa [headZeroOneLoss_apply, headPredict_apply, ℓ] using
    magdrop_fullHead_pacBayes_of_bounded_loss hd hn D μ S hS_meas hS_indep hS_marg f hf b ℓ
      hℓ_meas (fun _ _ ↦ by simp only [ℓ, zeroOneLoss_def]; split_ifs <;> norm_num)
      μ₀ hσBase hlam hδ c β

/-! ### Section 4: End-to-End MAGDrop-Subspace Theorem 1 & Two-Phase Certification -/

/-- **End-to-end MAGDrop-Subspace Theorem 1 (`thm:main` + `eq:subspace_kl`)**. -/
theorem magdrop_subspace_pacBayes_theorem1 {K d r n : ℕ} (hr : 0 < r) (hn : 8 ≤ n) [NeZero K]
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × Fin K)) [IsProbabilityMeasure D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin n → 𝒳 × Fin K) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (b : Fin K → ℝ)
    (W₀ : Matrix (Fin K) (Fin d) ℝ) {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (c β : ℝ) :
    let τSq : ℝ≥0 := ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩
    let P := subspacePrior W₀ U τSq
    let loss := headZeroOneLoss f b
    (∃ E₁ : Set Ω, MeasurableSet E₁ ∧ 1 - δ ≤ μ.real E₁ ∧
      ∀ ω ∈ E₁, ∀ (μz : Fin r → ℝ) (T : ℕ) (g : ℕ → Fin r → ℝ),
        let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r)
          (phase2Gamma c defaultGammaMin defaultGammaMax β g T i),
          subspacePosteriorVar_phase2Gamma_nonneg hr c β g T i⟩
        let Q := subspacePosterior W₀ U μz σzSq
        (∀ i, (19 / 20 : ℝ) * (subspacePriorVar r / 2) ≤ (σzSq i : ℝ) ∧
          (σzSq i : ℝ) ≤ (21 / 20 : ℝ) * (subspacePriorVar r / 2)) ∧
        (klDiv Q P).toReal =
          ∑ i : Fin r, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar r) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q +
          ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ))) ∧
    (∃ E₂ : Set Ω, MeasurableSet E₂ ∧ 1 - δ ≤ μ.real E₂ ∧
      ∀ ω ∈ E₂, ∀ (μz : Fin r → ℝ) (T : ℕ) (g : ℕ → Fin r → ℝ),
        let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r)
          (phase2Gamma c defaultGammaMin defaultGammaMax β g T i),
          subspacePosteriorVar_phase2Gamma_nonneg hr c β g T i⟩
        let Q := subspacePosterior W₀ U μz σzSq
        let empMem := empGibbsRisk_mem_Icc (by omega) (S ω)
          (fun _ ↦ (measurable_headZeroOneLoss hf b).comp (measurable_id.prodMk measurable_const))
          (fun _ w ↦ headZeroOneLoss_mem_Icc f b w _ _) Q
        let trueMem := trueGibbsRisk_mem_Icc D (measurable_headZeroOneLoss hf b)
          (headZeroOneLoss_mem_Icc f b) Q
        (∀ i, (19 / 20 : ℝ) * (subspacePriorVar r / 2) ≤ (σzSq i : ℝ) ∧
          (σzSq i : ℝ) ≤ (21 / 20 : ℝ) * (subspacePriorVar r / 2)) ∧
        (klDiv Q P).toReal =
          ∑ i : Fin r, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar r) ∧
        binaryKL ⟨empGibbsRisk (S ω) loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
          ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk (S ω) loss Q, empMem⟩
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q + Real.sqrt
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)))) := by
  dsimp only; let τSq : ℝ≥0 := ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩
  let P := subspacePrior W₀ U τSq
  have hτ : τSq ≠ 0 := NNReal.coe_ne_zero.mp (subspacePriorVar_pos hr).ne'
  obtain ⟨⟨E₁, hE₁m, hE₁p, hE₁⟩, ⟨E₂, hE₂m, hE₂p, hE₂⟩⟩ := pacBayes_sample_theorem1_pair D μ P
    (by omega) S hS_meas hS_indep hS_marg (headZeroOneLoss f b) (measurable_headZeroOneLoss hf b)
    (headZeroOneLoss_mem_Icc f b) hlam hδ
  refine ⟨⟨E₁, hE₁m, hE₁p, fun ω hω μz T g ↦ ?_⟩, ⟨E₂, hE₂m, hE₂p, fun ω hω μz T g ↦ ?_⟩⟩
  · let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r) (phase2Gamma c
        defaultGammaMin defaultGammaMax β g T i), subspacePosteriorVar_phase2Gamma_nonneg hr c β g
          T i⟩
    exact ⟨fun i ↦ subspacePosteriorVar_phase2Gamma_mem_Icc (subspacePriorVar_nonneg r) c β g T i,
      toReal_klDiv_subspace_eq W₀ hU μz (phase2_subspace_σSq_ne_zero hr c β g T) hτ,
      hE₁ ω hω (subspacePosterior W₀ U μz σzSq)
        (klDiv_subspace_ne_top W₀ hU μz (phase2_subspace_σSq_ne_zero hr c β g T) hτ)⟩
  · let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r) (phase2Gamma c
        defaultGammaMin defaultGammaMax β g T i), subspacePosteriorVar_phase2Gamma_nonneg hr c β g
          T i⟩
    obtain ⟨hb1, hb2, hb3⟩ := hE₂ ω hω (subspacePosterior W₀ U μz σzSq)
      (klDiv_subspace_ne_top W₀ hU μz (phase2_subspace_σSq_ne_zero hr c β g T) hτ)
    exact ⟨fun i ↦ subspacePosteriorVar_phase2Gamma_mem_Icc (subspacePriorVar_nonneg r) c β g T i,
      toReal_klDiv_subspace_eq W₀ hU μz (phase2_subspace_σSq_ne_zero hr c β g T) hτ, hb1, hb2, hb3⟩

private lemma measurable_subspaceMap_pair {K d r : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {W₀ : Ω₀ → Matrix (Fin K) (Fin d) ℝ} (hW₀ : Measurable W₀)
    {U : Ω₀ → Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Measurable U) :
    Measurable fun q : Ω₀ × (Fin r → ℝ) ↦ subspaceMap (W₀ q.1) (U q.1) q.2 := by
  rw [show (fun q : Ω₀ × (Fin r → ℝ) ↦ subspaceMap (W₀ q.1) (U q.1) q.2) = fun q idx ↦
      vecMatrix (W₀ q.1) idx + ∑ i : Fin r, U q.1 idx i * q.2 i from
    by ext q idx; simp [subspaceMap_def, Matrix.mulVec, dotProduct]]
  exact Measurable.of_eval fun idx ↦ ((measurable_pi_apply idx).comp
    (measurable_vecMatrix.comp (hW₀.comp measurable_fst))).add (Finset.measurable_sum _ fun i _ ↦
      (Matrix.measurable_apply.comp (hU.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd))

/-- Measurable subspace prior Markov kernel `ω₀ ↦ subspacePrior (W₀ ω₀) (U ω₀) τSq`. -/
def subspacePriorKernel {K d r : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (W₀ : Ω₀ → Matrix (Fin K) (Fin d) ℝ) (hW₀ : Measurable W₀)
    (U : Ω₀ → Matrix (Fin (K * d)) (Fin r) ℝ) (hU : Measurable U) (τSq : ℝ≥0) :
    Kernel Ω₀ (Fin (K * d) → ℝ) :=
  Kernel.mk (fun ω₀ ↦ subspacePrior (W₀ ω₀) (U ω₀) τSq) <|
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      rw [show (fun ω₀ ↦ subspacePrior (W₀ ω₀) (U ω₀) τSq s) = fun ω₀ ↦
          ∫⁻ z, s.indicator 1 (subspaceMap (W₀ ω₀) (U ω₀) z) ∂(subspaceLatentPrior r τSq) from
        by ext ω₀; rw [subspacePrior_def, Measure.map_apply (measurable_subspaceMap _ _) hs,
          ← lintegral_indicator_one (hs.preimage (measurable_subspaceMap _ _))]; rfl]
      exact Measurable.lintegral_prod_right'
        ((measurable_const.indicator hs).comp (measurable_subspaceMap_pair hW₀ hU))

@[simp] theorem subspacePriorKernel_apply {K d r : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (W₀ : Ω₀ → Matrix (Fin K) (Fin d) ℝ) (hW₀ : Measurable W₀)
    (U : Ω₀ → Matrix (Fin (K * d)) (Fin r) ℝ) (hU : Measurable U) (τSq : ℝ≥0) (ω₀ : Ω₀) :
    subspacePriorKernel W₀ hW₀ U hU τSq ω₀ = subspacePrior (W₀ ω₀) (U ω₀) τSq := by rfl

instance instIsMarkovKernelSubspacePriorKernel {K d r : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (W₀ : Ω₀ → Matrix (Fin K) (Fin d) ℝ) (hW₀ : Measurable W₀)
    (U : Ω₀ → Matrix (Fin (K * d)) (Fin r) ℝ) (hU : Measurable U) (τSq : ℝ≥0) :
    IsMarkovKernel (subspacePriorKernel W₀ hW₀ U hU τSq) :=
  ⟨fun ω₀ ↦ by rw [subspacePriorKernel_apply]; infer_instance⟩

private lemma measurable_binaryKL_pair {α : Type*} [MeasurableSpace α]
    {emp R : α → ℝ} (hemp : Measurable emp) (hR : Measurable R)
    (hemp_bnd : ∀ a, emp a ∈ Set.Icc (0 : ℝ) 1) (hR_bnd : ∀ a, R a ∈ Set.Icc (0 : ℝ) 1) :
    Measurable fun a ↦ binaryKL ⟨emp a, hemp_bnd a⟩ ⟨R a, hR_bnd a⟩ := by
  have hval : (fun a ↦ binaryKL ⟨emp a, hemp_bnd a⟩ ⟨R a, hR_bnd a⟩) = fun a ↦
      if R a = 0 then (if emp a = 0 then 0 else ⊤) else if R a = 1 then (if emp a = 1 then 0 else ⊤)
      else ENNReal.ofReal (emp a * Real.log (emp a / R a) +
        (1 - emp a) * Real.log ((1 - emp a) / (1 - R a))) := by
    ext a; split_ifs with hR0 he0 hR1 he1
    · rw [show (⟨R a, hR_bnd a⟩ : unitInterval) = 0 from Subtype.ext hR0, binaryKL_zero_right,
        ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.ext he0) h]
    · rw [show (⟨R a, hR_bnd a⟩ : unitInterval) = 0 from Subtype.ext hR0, binaryKL_zero_right,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) he0]
    · rw [show (⟨R a, hR_bnd a⟩ : unitInterval) = 1 from Subtype.ext hR1, binaryKL_one_right,
        ite_eq_left_iff.mpr fun h ↦ absurd (Subtype.ext he1) h]
    · rw [show (⟨R a, hR_bnd a⟩ : unitInterval) = 1 from Subtype.ext hR1, binaryKL_one_right,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) he1]
    · exact binaryKL_of_pos_of_lt_one ⟨emp a, hemp_bnd a⟩
        (lt_of_le_of_ne (hR_bnd a).1 (Ne.symm hR0)) (lt_of_le_of_ne (hR_bnd a).2 hR1)
  rw [hval]; exact Measurable.ite (measurableSet_eq_fun hR measurable_const) (Measurable.ite
    (measurableSet_eq_fun hemp measurable_const) measurable_const measurable_const)
    (Measurable.ite (measurableSet_eq_fun hR measurable_const) (Measurable.ite
      (measurableSet_eq_fun hemp measurable_const) measurable_const measurable_const) (by fun_prop))

private lemma binaryKL_le_of_lintegral_exp_lt {ℋ : Type*} [MeasurableSpace ℋ]
    (P Q : Measure ℋ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R emp : ℋ → ℝ} (hR_meas : Measurable R) (hemp_meas : Measurable emp)
    (hR_bnd : ∀ h, R h ∈ Set.Icc (0 : ℝ) 1) (hemp_bnd : ∀ h, emp h ∈ Set.Icc (0 : ℝ) 1)
    (hklQP : klDiv Q P ≠ ⊤)
    (hZ : ∫⁻ h, (let kl := binaryKL ⟨emp h, hemp_bnd h⟩ ⟨R h, hR_bnd h⟩
        if kl = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * kl.toReal))) ∂P <
      ENNReal.ofReal (2 * Real.sqrt (n : ℝ) / δ)) :
    binaryKL ⟨∫ h, emp h ∂Q, integral_mem_Icc Q hemp_meas hemp_bnd⟩
      ⟨∫ h, R h ∂Q, integral_mem_Icc Q hR_meas hR_bnd⟩ ≤
      (klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ))) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let klFn : ℋ → ℝ≥0∞ := fun h ↦ binaryKL ⟨emp h, hemp_bnd h⟩ ⟨R h, hR_bnd h⟩
  have hklFn_m : Measurable klFn := measurable_binaryKL_pair hemp_meas hR_meas hemp_bnd hR_bnd
  let F : ℋ → ℝ≥0∞ := fun h ↦
    if klFn h = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * (klFn h).toReal))
  have hFm : Measurable F := Measurable.ite (measurableSet_eq_fun hklFn_m measurable_const)
    measurable_const (ENNReal.measurable_ofReal.comp (hklFn_m.ennreal_toReal.const_mul _).exp)
  change ∫⁻ h, F h ∂P < ENNReal.ofReal (2 * Real.sqrt (n : ℝ) / δ) at hZ
  have hFae : ∀ᵐ h ∂P, F h < ⊤ := ae_lt_top hFm (lt_of_lt_of_le hZ le_top).ne
  have hklae : ∀ᵐ h ∂Q, klFn h ≠ ⊤ := Filter.Eventually.mono
    ((klDiv_ne_top_iff.mp hklQP).1.ae_le hFae) fun h hh heq ↦ by simp [F, heq] at hh
  let g : ℋ → ℝ := fun h ↦ (n : ℝ) * (klFn h).toReal
  have hgm : Measurable g := hklFn_m.ennreal_toReal.const_mul (n : ℝ)
  have htrunc (M : ℕ) : ∫⁻ h, ENNReal.ofReal (min (M : ℝ) (g h)) ∂Q ≤
      klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := by
    let gM : ℋ → ℝ := fun h ↦ min (M : ℝ) (g h)
    have hMmem (h : ℋ) : gM h ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
      ⟨le_min (Nat.cast_nonneg M) (mul_nonneg hn_pos.le ENNReal.toReal_nonneg), min_le_left _ _⟩
    have hMint := Integrable.of_mem_Icc 0 M (measurable_const.min hgm).aemeasurable
      (ae_of_all Q hMmem)
    have heint := Integrable.of_mem_Icc 1 (Real.exp M) (measurable_const.min hgm).exp.aemeasurable
      (ae_of_all P fun h ↦ ⟨Real.one_le_exp (hMmem h).1, Real.exp_le_exp.mpr (hMmem h).2⟩)
    have hPle : ∫ h, Real.exp (gM h) ∂P ≤ 2 * Real.sqrt (n : ℝ) / δ := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal heint (ae_of_all P fun _ ↦ (Real.exp_pos _).le)]
      refine (lintegral_mono_ae (hFae.mono fun h hh ↦ ?_)).trans hZ.le
      have hne : klFn h ≠ ⊤ := fun heq ↦ by simp [F, heq] at hh
      rw [show F h = ENNReal.ofReal (Real.exp (g h)) by
        simp [F, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, g]]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_right _ _))
    have hPge : 1 ≤ ∫ h, Real.exp (gM h) ∂P := (by simp : (1 : ℝ) = ∫ _ : ℋ, (1 : ℝ) ∂P) ▸
      integral_mono (integrable_const 1) heint fun h ↦ Real.one_le_exp (hMmem h).1
    have hdv := (ENNReal.ofReal_le_iff_le_toReal hklQP).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hMint heint)
    have hlog := Real.log_le_log (zero_lt_one.trans_le hPge) hPle
    rw [← ofReal_integral_eq_lintegral_ofReal hMint (ae_of_all Q fun h ↦ (hMmem h).1),
      ← ENNReal.ofReal_toReal hklQP, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (log_two_sqrt_div_nonneg' hn hδ0 hδ1)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmul : (n : ℝ≥0∞) * ∫⁻ h, klFn h ∂Q ≤
      klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) :=
    calc (n : ℝ≥0∞) * ∫⁻ h, klFn h ∂Q = ∫⁻ h, (n : ℝ≥0∞) * klFn h ∂Q :=
          (lintegral_const_mul' (n : ℝ≥0∞) _ (ENNReal.natCast_ne_top n)).symm
      _ = ∫⁻ h, ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (g h)) ∂Q := lintegral_congr_ae <|
          hklae.mono fun h hne ↦ by
            dsimp only; rw [show (n : ℝ≥0∞) * klFn h = ENNReal.ofReal (g h) by
              rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast n,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]]
            exact le_antisymm (le_iSup_of_le (Nat.ceil (g h)) (ENNReal.ofReal_le_ofReal
              (le_min (Nat.le_ceil _) le_rfl))) (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
                (min_le_right _ _))
      _ = ⨆ M : ℕ, ∫⁻ h, ENNReal.ofReal (min (M : ℝ) (g h)) ∂Q := lintegral_iSup
          (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_const.min hgm))
          (fun _ _ hM _ ↦ ENNReal.ofReal_le_ofReal (min_le_min (Nat.cast_le.mpr hM) le_rfl))
      _ ≤ klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := iSup_le htrunc
  refine (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))).mpr ?_
  calc binaryKL _ _ * n = (n : ℝ≥0∞) * binaryKL _ _ := mul_comm _ _
    _ ≤ (n : ℝ≥0∞) * ∫⁻ h, klFn h ∂Q := by
        gcongr; exact binaryKL_integral_le Q hemp_meas hR_meas hemp_bnd hR_bnd
    _ ≤ klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := hmul

/-- **Two-phase sample-split `S₀ ⊥ S` product-space MAGDrop-Subspace Theorem 1**. -/
theorem magdrop_subspace_twoPhase_product_theorem1 {K d r n : ℕ} (hr : 0 < r) (hn : 8 ≤ n)
    [NeZero K] {𝒳 Ω₀ Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (D : Measure (𝒳 × Fin K)) [IsProbabilityMeasure D]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin n → 𝒳 × Fin K) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (f : Ω₀ → 𝒳 → EuclideanSpace ℝ (Fin d)) (hf : Measurable (Function.uncurry f))
    (b : Ω₀ → Fin K → ℝ) (hb : Measurable b)
    (W₀ : Ω₀ → Matrix (Fin K) (Fin d) ℝ) (hW₀ : Measurable W₀)
    (U : Ω₀ → Matrix (Fin (K * d)) (Fin r) ℝ) (hU_meas : Measurable U)
    (hU : ∀ ω₀, (U ω₀)ᵀ * U ω₀ = 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (c β : ℝ) :
    let τSq : ℝ≥0 := ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩
    let P_ker := subspacePriorKernel W₀ hW₀ U hU_meas τSq
    ((fun p : Ω₀ × Ω ↦ (W₀ p.1, U p.1, b p.1)) ⟂ᵢ[μ₀.prod μ] (fun p : Ω₀ × Ω ↦ S p.2)) ∧
    (∃ E₁ : Set (Ω₀ × Ω), MeasurableSet E₁ ∧ 1 - δ ≤ (μ₀.prod μ).real E₁ ∧
      ∀ p ∈ E₁, ∀ (μz : Fin r → ℝ) (T : ℕ) (g : ℕ → Fin r → ℝ),
        let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r)
          (phase2Gamma c defaultGammaMin defaultGammaMax β g T i),
          subspacePosteriorVar_phase2Gamma_nonneg hr c β g T i⟩
        let Q := subspacePosterior (W₀ p.1) (U p.1) μz σzSq
        let P := P_ker p.1; let loss := headZeroOneLoss (f p.1) (b p.1)
        (∀ i, (19 / 20 : ℝ) * (subspacePriorVar r / 2) ≤ (σzSq i : ℝ) ∧
          (σzSq i : ℝ) ≤ (21 / 20 : ℝ) * (subspacePriorVar r / 2)) ∧
        (klDiv Q P).toReal =
          ∑ i : Fin r, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar r) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S p.2) loss Q +
          ((klDiv Q P).toReal + Real.log (1 / δ)) / lam + lam / (8 * (n : ℝ))) ∧
    (∃ E₂ : Set (Ω₀ × Ω), MeasurableSet E₂ ∧ 1 - δ ≤ (μ₀.prod μ).real E₂ ∧
      ∀ p ∈ E₂, ∀ (μz : Fin r → ℝ) (T : ℕ) (g : ℕ → Fin r → ℝ),
        let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r)
          (phase2Gamma c defaultGammaMin defaultGammaMax β g T i),
          subspacePosteriorVar_phase2Gamma_nonneg hr c β g T i⟩
        let Q := subspacePosterior (W₀ p.1) (U p.1) μz σzSq
        let P := P_ker p.1; let loss := headZeroOneLoss (f p.1) (b p.1)
        let empMem := empGibbsRisk_mem_Icc (by omega) (S p.2)
          (fun _ ↦ (measurable_headZeroOneLoss
            (hf.comp (measurable_const.prodMk measurable_id)) (b p.1)).comp
            (measurable_id.prodMk measurable_const))
          (fun _ w ↦ headZeroOneLoss_mem_Icc (f p.1) (b p.1) w _ _) Q
        let trueMem := trueGibbsRisk_mem_Icc D
          (measurable_headZeroOneLoss (hf.comp (measurable_const.prodMk measurable_id)) (b p.1))
          (headZeroOneLoss_mem_Icc (f p.1) (b p.1)) Q
        (∀ i, (19 / 20 : ℝ) * (subspacePriorVar r / 2) ≤ (σzSq i : ℝ) ∧
          (σzSq i : ℝ) ≤ (21 / 20 : ℝ) * (subspacePriorVar r / 2)) ∧
        (klDiv Q P).toReal =
          ∑ i : Fin r, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar r) ∧
        binaryKL ⟨empGibbsRisk (S p.2) loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
          ENNReal.ofReal (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk (S p.2) loss Q, empMem⟩
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S p.2) loss Q + Real.sqrt
          (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)))) := by
  dsimp only; let τSq : ℝ≥0 := ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩
  let P₀ : Measure (Fin r → ℝ) := subspaceLatentPrior r τSq; have hn_pos : 0 < n := by omega
  have hτ : τSq ≠ 0 := NNReal.coe_ne_zero.mp (subspacePriorVar_pos hr).ne'
  let lossLat : Ω₀ → (Fin r → ℝ) → 𝒳 → Fin K → ℝ :=
    fun ω₀ z x y ↦ headZeroOneLoss (f ω₀) (b ω₀) (subspaceMap (W₀ ω₀) (U ω₀) z) x y
  have hlossLat : Measurable fun a : (Ω₀ × (Fin r → ℝ)) × (𝒳 × Fin K) ↦
      lossLat a.1.1 a.1.2 a.2.1 a.2.2 := by
    have hlog : Measurable fun a : (Ω₀ × (Fin r → ℝ)) × (𝒳 × Fin K) ↦
        headLogits (f a.1.1) (b a.1.1) (reshapeVec (subspaceMap (W₀ a.1.1) (U a.1.1) a.1.2))
          a.2.1 :=
      (show (fun a : (Ω₀ × (Fin r → ℝ)) × (𝒳 × Fin K) ↦ headLogits (f a.1.1) (b a.1.1)
          (reshapeVec (subspaceMap (W₀ a.1.1) (U a.1.1) a.1.2)) a.2.1) = fun a j ↦
          (∑ i : Fin d, subspaceMap (W₀ a.1.1) (U a.1.1) a.1.2 (finProdFinEquiv (j, i)) *
            f a.1.1 a.2.1 i) +
              b a.1.1 j from by ext a j; simp [headLogits_apply, reshapeVec_apply]) ▸
        Measurable.of_eval fun j ↦ (Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply _).comp ((measurable_subspaceMap_pair hW₀ hU_meas).comp
            measurable_fst)).mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (hf.comp ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd))))).add
          ((measurable_pi_apply j).comp (hb.comp (measurable_fst.comp measurable_fst)))
    exact (show (fun a : (Ω₀ × (Fin r → ℝ)) × (𝒳 × Fin K) ↦ lossLat a.1.1 a.1.2 a.2.1 a.2.2) =
        fun a ↦ if argmaxClass (headLogits (f a.1.1) (b a.1.1)
          (reshapeVec (subspaceMap (W₀ a.1.1) (U a.1.1) a.1.2)) a.2.1) = a.2.2 then (0 : ℝ) else 1
        from by ext a; simp [lossLat, headZeroOneLoss_apply, headPredict_apply]) ▸
      Measurable.ite (measurableSet_eq_fun (measurable_argmaxClass.comp hlog)
        (measurable_snd.comp measurable_snd)) measurable_const measurable_const
  let RLat : Ω₀ → (Fin r → ℝ) → ℝ := fun ω₀ z ↦ ∫ xy, lossLat ω₀ z xy.1 xy.2 ∂D
  have hRLat_m : Measurable (Function.uncurry RLat) :=
    hlossLat.stronglyMeasurable.integral_prod_right'.measurable
  have hRLat_b (ω₀ : Ω₀) (z : Fin r → ℝ) : RLat ω₀ z ∈ Set.Icc (0 : ℝ) 1 := integral_mem_Icc D
    (hlossLat.comp ((measurable_const (a := (ω₀, z))).prodMk measurable_id))
    fun _ ↦ headZeroOneLoss_mem_Icc _ _ _ _ _
  let empLat : (Ω₀ × Ω) → (Fin r → ℝ) → ℝ := fun p z ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, lossLat p.1 z (S p.2 i).1 (S p.2 i).2
  have hempLat_m : Measurable (Function.uncurry empLat) := (Finset.measurable_sum _ fun i _ ↦
    hlossLat.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((hS_meas i).comp (measurable_snd.comp measurable_fst)))).const_mul _
  have hempLat_b (p : Ω₀ × Ω) (z : Fin r → ℝ) : empLat p z ∈ Set.Icc (0 : ℝ) 1 :=
    mean_fin_mem_Icc hn_pos fun _ ↦ headZeroOneLoss_mem_Icc _ _ _ _ _
  have hω₀_ind (ω₀ : Ω₀) (z : Fin r → ℝ) := hS_indep.comp (fun _ xy ↦ lossLat ω₀ z xy.1 xy.2)
    fun _ ↦ hlossLat.comp ((measurable_const (a := (ω₀, z))).prodMk measurable_id)
  have hω₀_iid (ω₀ : Ω₀) (z : Fin r → ℝ) (i : Fin n) :
      μ.map (fun ω ↦ lossLat ω₀ z (S ω i).1 (S ω i).2) =
        μ.map (fun ω ↦ lossLat ω₀ z (S ω ⟨0, hn_pos⟩).1 (S ω ⟨0, hn_pos⟩).2) :=
    have hg : Measurable fun xy : 𝒳 × Fin K ↦ lossLat ω₀ z xy.1 xy.2 :=
      hlossLat.comp ((measurable_const (a := (ω₀, z))).prodMk measurable_id)
    ((Measure.map_map hg (hS_meas i)).symm.trans (congrArg (Measure.map _) (hS_marg i))).trans
      ((congrArg (Measure.map _) (hS_marg ⟨0, hn_pos⟩)).symm.trans
        (Measure.map_map hg (hS_meas ⟨0, hn_pos⟩)))
  have hω₀_mn (ω₀ : Ω₀) (i : Fin n) (z : Fin r → ℝ) :
      ∫ ω, lossLat ω₀ z (S ω i).1 (S ω i).2 ∂μ = RLat ω₀ z := integral_sample_eq (hS_meas i)
    (hS_marg i) (hlossLat.comp ((measurable_const (a := (ω₀, z))).prodMk measurable_id))
  let F₁ : (Ω₀ × Ω) → (Fin r → ℝ) → ℝ := fun p z ↦ Real.exp (lam * (RLat p.1 z - empLat p z))
  have hF₁m : Measurable (Function.uncurry F₁) := (((hRLat_m.comp ((measurable_fst.comp
    measurable_fst).prodMk measurable_snd)).sub hempLat_m).const_mul lam).exp
  have hF₁b (p : Ω₀ × Ω) (z : Fin r → ℝ) : F₁ p z ∈ Set.Icc (Real.exp (-lam)) (Real.exp lam) :=
    ⟨Real.exp_le_exp.mpr (by nlinarith [(hRLat_b p.1 z).1, (hempLat_b p z).2]),
      Real.exp_le_exp.mpr (by nlinarith [(hRLat_b p.1 z).2, (hempLat_b p z).1])⟩
  have hZ₁int := Integrable.of_mem_Icc (Real.exp (-lam)) (Real.exp lam)
    hF₁m.stronglyMeasurable.integral_prod_right.measurable.aemeasurable
    (ae_of_all (μ₀.prod μ) fun p ↦ integral_mem_Icc_bounds P₀
      (hF₁m.comp (measurable_const.prodMk measurable_id)) (hF₁b p))
  have hEZ₁ : ∫ p, (∫ z, F₁ p z ∂P₀) ∂(μ₀.prod μ) ≤ Real.exp (lam ^ 2 / (8 * (n : ℝ))) := by
    rw [integral_prod _ hZ₁int]; refine (integral_mono hZ₁int.integral_prod_left
      (integrable_const (Real.exp (lam ^ 2 / (8 * (n : ℝ))))) fun ω₀ ↦ ?_).trans_eq (by simp)
    have hF₁ω₀ := Integrable.of_mem_Icc (Real.exp (-lam)) (Real.exp lam) (hF₁m.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
      (ae_of_all (μ.prod P₀) fun q ↦ hF₁b (ω₀, q.1) q.2)
    calc ∫ ω, (∫ z, F₁ (ω₀, ω) z ∂P₀) ∂μ = ∫ z, (∫ ω, F₁ (ω₀, ω) z ∂μ) ∂P₀ :=
          integral_integral_swap hF₁ω₀
      _ ≤ ∫ _ : Fin r → ℝ, Real.exp (lam ^ 2 / (8 * (n : ℝ))) ∂P₀ := integral_mono
          hF₁ω₀.integral_prod_right (integrable_const _) fun z ↦ mgf_sub_emp_le_of_iIndepFun
            hn_pos lam (fun i ↦ hlossLat.comp ((measurable_const (a := (ω₀, z))).prodMk
              (hS_meas i))) (hω₀_ind ω₀ z) (fun _ _ ↦ headZeroOneLoss_mem_Icc _ _ _ _ _)
              (fun i ↦ hω₀_mn ω₀ i z)
      _ = Real.exp (lam ^ 2 / (8 * (n : ℝ))) := by simp
  have ⟨hE₁m, hE₁p⟩ := markov_lt_real (μ₀.prod μ)
    hF₁m.stronglyMeasurable.integral_prod_right.measurable
    (fun p ↦ integral_nonneg fun z ↦ (Real.exp_pos _).le) hZ₁int (Real.exp_pos _) hδ.1 hEZ₁
  let klFn : (Ω₀ × Ω) × (Fin r → ℝ) → ℝ≥0∞ := fun a ↦
    binaryKL ⟨empLat a.1 a.2, hempLat_b a.1 a.2⟩ ⟨RLat a.1.1 a.2, hRLat_b a.1.1 a.2⟩
  have hklFn_m : Measurable klFn := measurable_binaryKL_pair hempLat_m
    (hRLat_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (fun a ↦ hempLat_b a.1 a.2) (fun a ↦ hRLat_b a.1.1 a.2)
  let F₂ : (Ω₀ × Ω) → (Fin r → ℝ) → ℝ≥0∞ := fun p z ↦
    if klFn (p, z) = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * (klFn (p, z)).toReal))
  have hF₂m : Measurable (Function.uncurry F₂) := Measurable.ite
    (measurableSet_eq_fun hklFn_m measurable_const) measurable_const
    (ENNReal.measurable_ofReal.comp (hklFn_m.ennreal_toReal.const_mul (n : ℝ)).exp)
  have hEZ₂ : ∫⁻ p, (∫⁻ z, F₂ p z ∂P₀) ∂(μ₀.prod μ) ≤ ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
    rw [lintegral_prod _ hF₂m.lintegral_prod_right.aemeasurable]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * Real.sqrt (n : ℝ)))
      fun ω₀ ↦ ?_).trans_eq (by simp)
    calc ∫⁻ ω, (∫⁻ z, F₂ (ω₀, ω) z ∂P₀) ∂μ = ∫⁻ z, (∫⁻ ω, F₂ (ω₀, ω) z ∂μ) ∂P₀ :=
          lintegral_lintegral_swap (hF₂m.comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
      _ ≤ ∫⁻ _ : Fin r → ℝ, ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) ∂P₀ := lintegral_mono fun z ↦
          lintegral_exp_mul_binaryKL_le_two_sqrt hn_pos
            (Y := fun i ω ↦ lossLat ω₀ z (S ω i).1 (S ω i).2) (p := RLat ω₀ z)
            (fun i ↦ hlossLat.comp ((measurable_const (a := (ω₀, z))).prodMk (hS_meas i)))
            (hω₀_ind ω₀ z) (hω₀_iid ω₀ z) (fun _ _ ↦ headZeroOneLoss_mem_Icc _ _ _ _ _)
            (fun i ↦ hω₀_mn ω₀ i z)
      _ = ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by simp
  have ⟨hE₂m, hE₂p⟩ := markov_lt_ennreal (μ₀.prod μ) hF₂m.lintegral_prod_right
    (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))) hδ.1 hEZ₂
  have h_setup (p : Ω₀ × Ω) (μz : Fin r → ℝ) (T : ℕ) (g : ℕ → Fin r → ℝ) :
      let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r)
        (phase2Gamma c defaultGammaMin defaultGammaMax β g T i),
        subspacePosteriorVar_phase2Gamma_nonneg hr c β g T i⟩
      let Q := subspacePosterior (W₀ p.1) (U p.1) μz σzSq
      let Q_lat := subspaceLatentPosterior μz σzSq
      trueGibbsRisk D (headZeroOneLoss (f p.1) (b p.1)) Q = ∫ z, RLat p.1 z ∂Q_lat ∧
      empGibbsRisk (S p.2) (headZeroOneLoss (f p.1) (b p.1)) Q = ∫ z, empLat p z ∂Q_lat ∧
      klDiv Q_lat P₀ ≠ ⊤ ∧ klDiv Q (subspacePriorKernel W₀ hW₀ U hU_meas τSq p.1) = klDiv Q_lat P₀ ∧
      (klDiv Q (subspacePriorKernel W₀ hW₀ U hU_meas τSq p.1)).toReal =
        ∑ i : Fin r, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar r) := by
    intro σzSq Q Q_lat; have hfp : Measurable (f p.1) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hσ := phase2_subspace_σSq_ne_zero hr c β g T
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hm := (measurable_headZeroOneLoss hfp (b p.1)).stronglyMeasurable.integral_prod_right'
        (ν := D)
      dsimp only [Q, Q_lat]; rw [trueGibbsRisk_def, subspacePosterior_def, integral_map
        (measurable_subspaceMap _ _).aemeasurable hm.aestronglyMeasurable]
    · have hi (i : Fin n) : ∫ w, headZeroOneLoss (f p.1) (b p.1) w (S p.2 i).1 (S p.2 i).2 ∂Q =
          ∫ z, lossLat p.1 z (S p.2 i).1 (S p.2 i).2 ∂Q_lat := by
        have hm := (measurable_headZeroOneLoss hfp (b p.1)).comp
          (measurable_id.prodMk (measurable_const (a := S p.2 i)))
        dsimp only [Q, Q_lat]; rw [subspacePosterior_def]
        exact integral_map (measurable_subspaceMap _ _).aemeasurable hm.aestronglyMeasurable
      rw [empGibbsRisk_def]; simp_rw [hi]
      exact (integral_mean_fin_eq Q_lat (f := fun i z ↦ lossLat p.1 z (S p.2 i).1 (S p.2 i).2)
        (fun i ↦ hlossLat.comp (((measurable_const (a := p.1)).prodMk measurable_id).prodMk
          measurable_const)) (fun _ _ ↦ headZeroOneLoss_mem_Icc _ _ _ _ _)).symm
    · dsimp only [Q_lat, P₀]; rw [subspaceLatentPosterior_def, subspaceLatentPrior_def]
      exact klDiv_pi_gaussianReal_ne_top _ _ hσ (fun _ ↦ hτ)
    · dsimp only [Q, Q_lat]; rw [subspacePriorKernel_apply, subspacePosterior_def,
        subspacePrior_def, klDiv_subspaceMap_eq (W₀ p.1) (hU p.1)]
    · rw [subspacePriorKernel_apply]; exact toReal_klDiv_subspace_eq (W₀ p.1) (hU p.1) μz hσ hτ
  refine ⟨indepFun_prod (μ := μ₀) (ν := μ) (hW₀.prodMk (hU_meas.prodMk hb))
      (Measurable.of_eval hS_meas),
    ⟨_, hE₁m, hE₁p, fun p hp μz T g ↦ ?_⟩, ⟨_, hE₂m, hE₂p, fun p hp μz T g ↦ ?_⟩⟩
  · let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r) (phase2Gamma c
        defaultGammaMin defaultGammaMax β g T i), subspacePosteriorVar_phase2Gamma_nonneg hr c β g
          T i⟩
    obtain ⟨htrue, hemp, hne, heq, hkl_form⟩ := h_setup p μz T g
    have hh := hoeffding_of_integral_lt P₀ (subspaceLatentPosterior μz σzSq) hlam hδ.1
      (R := RLat p.1) (emp := empLat p) (hRLat_m.comp (measurable_const.prodMk measurable_id))
      (hempLat_m.comp (measurable_const.prodMk measurable_id)) (hRLat_b p.1) (hempLat_b p) hne hp
    rw [← htrue, ← hemp, ← heq] at hh
    exact ⟨fun i ↦ subspacePosteriorVar_phase2Gamma_mem_Icc (subspacePriorVar_nonneg r) c β g T i,
      hkl_form, hh⟩
  · let σzSq : Fin r → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar r) (phase2Gamma c
        defaultGammaMin defaultGammaMax β g T i), subspacePosteriorVar_phase2Gamma_nonneg hr c β g
          T i⟩
    obtain ⟨htrue, hemp, hne, heq, hkl_form⟩ := h_setup p μz T g
    have hbin := binaryKL_le_of_lintegral_exp_lt P₀ (subspaceLatentPosterior μz σzSq) hn_pos hδ.1
      hδ.2 (R := RLat p.1) (emp := empLat p) (hRLat_m.comp (measurable_const.prodMk measurable_id))
      (hempLat_m.comp (measurable_const.prodMk measurable_id)) (hRLat_b p.1) (hempLat_b p) hne hp
    obtain ⟨hb1, hb2, hb3⟩ := kl_triple_of_transfer hn_pos D (S p.2)
      (headZeroOneLoss (f p.1) (b p.1)) (subspacePriorKernel W₀ hW₀ U hU_meas τSq p.1)
      (subspacePosterior (W₀ p.1) (U p.1) μz σzSq) P₀ (subspaceLatentPosterior μz σzSq) hδ.1 hδ.2
      hemp htrue heq hne hbin
    exact ⟨fun i ↦ subspacePosteriorVar_phase2Gamma_mem_Icc (subspacePriorVar_nonneg r) c β g T i,
      hkl_form, hb1, hb2, hb3⟩

end Papers.arxiv_2510_18410
