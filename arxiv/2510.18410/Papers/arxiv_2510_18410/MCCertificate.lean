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

public import Papers.arxiv_2510_18410.PacBayesBound

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monte Carlo Empirical Risk, Multi-Layer Extension, and Non-Vacuity Witness

Continuation of `Papers.«arxiv-2510.18410».PacBayesBound` covering:
* Per-example Monte Carlo empirical risk Hoeffding concentration (`mcEmpRisk_hoeffding`) and
  combined $1 - \delta_{\mathrm{PB}} - \delta_{\mathrm{MC}}$ `compProd` certificates
  (`mc_certificate_joint`, `subspace_mc_certificate_joint`,
  `subspace_mc_certificate_joint_of_params`, `mcCorrection_cifar10_bounds`, Algorithm 1).
* Multi-layer stochastic PAC-Bayes extension (`multilayer_pacBayes_theorem1`, Section 5).
* Joint intended-domain non-vacuity witness (`exists_magdrop_pacBayes_intended_witness`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_18410

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 5: Monte Carlo Empirical Risk & Combined `1 - δ_PB - δ_MC` Certificate -/

/-- Product Markov kernel `ω ↦ Measure.pi (fun i ↦ κ i ω)` over `Fin r`. -/
def kernelPi : ∀ {r : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α],
    (Fin r → Kernel Ω α) → Kernel Ω (Fin r → α)
  | 0, Ω, _, _, _, _ => Kernel.const Ω (Measure.dirac Fin.elim0)
  | r + 1, _, α, _, _, κ => ((κ 0) ×ₖ kernelPi (fun i : Fin r ↦ κ i.succ)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) 0).symm

instance instIsMarkovKernelPi : ∀ {r : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (κ : Fin r → Kernel Ω α) [∀ i, IsMarkovKernel (κ i)], IsMarkovKernel (kernelPi κ)
  | 0, _, _, _, _, _, _ => by rw [kernelPi]; infer_instance
  | r + 1, _, α, _, _, κ, _ => by
    rw [kernelPi]
    have hmk : IsMarkovKernel (kernelPi (fun i : Fin r ↦ κ i.succ)) :=
      instIsMarkovKernelPi (fun i : Fin r ↦ κ i.succ)
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) 0).symm.measurable

@[simp] theorem kernelPi_apply : ∀ {r : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (κ : Fin r → Kernel Ω α) [∀ i, IsMarkovKernel (κ i)] (ω : Ω),
    kernelPi κ ω = Measure.pi (fun i ↦ κ i ω)
  | 0, _, _, _, _, _, _, ω => by
    rw [kernelPi, Kernel.const_apply]; refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Fin.prod_univ_zero, Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ Fin.elim0 i)]
    simp [Set.indicator]
  | r + 1, _, α, _, _, κ, _, ω => by
    rw [kernelPi]
    have hmk : IsMarkovKernel (kernelPi (fun i : Fin r ↦ κ i.succ)) :=
      instIsMarkovKernelPi (fun i : Fin r ↦ κ i.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) 0
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply, kernelPi_apply _ ω]
    have heq := congrArg (Measure.map e.symm)
      (measurePreserving_piFinSuccAbove (fun i ↦ κ i ω) 0).map_eq
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at heq
    exact heq.symm

/-- Per-example Monte Carlo sampling Markov kernel `ω ↦ Measure.pi (fun _ ↦ κQ ω)`. -/
def mcKernelOf {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ] (n M : ℕ)
    (κQ : Kernel Ω ℋ) : Kernel Ω ((Fin n × Fin M) → ℋ) :=
  (kernelPi (fun _ : Fin (n * M) ↦ κQ)).map
    (fun (w : Fin (n * M) → ℋ) (p : Fin n × Fin M) ↦ w (finProdFinEquiv p))

instance instIsMarkovKernelMcKernelOf {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (n M : ℕ) (κQ : Kernel Ω ℋ) [IsMarkovKernel κQ] : IsMarkovKernel (mcKernelOf n M κQ) := by
  rw [mcKernelOf]; exact Kernel.IsMarkovKernel.map _
    (Measurable.of_eval fun p ↦ measurable_pi_apply (finProdFinEquiv p))

@[simp] theorem mcKernelOf_apply {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (n M : ℕ) (κQ : Kernel Ω ℋ) [IsMarkovKernel κQ] (ω : Ω) :
    mcKernelOf n M κQ ω = Measure.pi (fun _ : Fin n × Fin M ↦ κQ ω) := by
  have hm : Measurable fun (w : Fin (n * M) → ℋ) (p : Fin n × Fin M) ↦ w (finProdFinEquiv p) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (finProdFinEquiv p)
  rw [mcKernelOf, Kernel.map_apply _ hm, kernelPi_apply]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : ((fun (w : Fin (n * M) → ℋ) (p : Fin n × Fin M) ↦ w (finProdFinEquiv p)) ⁻¹'
      Set.univ.pi s) = Set.univ.pi (fun idx ↦ s (finProdFinEquiv.symm idx)) := by
    ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h idx ↦ by have h1 := h (finProdFinEquiv.symm idx)
                          rwa [finProdFinEquiv.apply_symm_apply] at h1,
      fun h p ↦ by have h1 := h (finProdFinEquiv p); rwa [finProdFinEquiv.symm_apply_apply] at h1⟩
  rw [hpre, Measure.pi_pi]; exact Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl

/-- **Monte Carlo empirical risk Hoeffding bound (`alg:subspace`, lines 1044–1050)**. -/
theorem mcEmpRisk_hoeffding {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ]
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (S : Fin n → 𝒳 × 𝒴)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (hloss_meas : ∀ i, Measurable fun w ↦ loss w (S i).1 (S i).2)
    (hbnd : ∀ w x y, loss w x y ∈ Set.Icc (0 : ℝ) 1)
    (Q : Measure ℋ) [IsProbabilityMeasure Q] {δ_MC : ℝ} (hδMC : δ_MC ∈ Set.Ioc (0 : ℝ) 1) :
    let mcProb : Measure ((Fin n × Fin M) → ℋ) := Measure.pi (fun _ : Fin n × Fin M ↦ Q)
    let ε_MC : ℝ := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ)))
    let E_MC : Set ((Fin n × Fin M) → ℋ) :=
      {w | empGibbsRisk S loss Q ≤ mcEmpRisk S loss (fun i m ↦ w (i, m)) + ε_MC}
    MeasurableSet E_MC ∧ 1 - δ_MC ≤ mcProb.real E_MC := by
  dsimp only; let mcProb := Measure.pi (fun _ : Fin n × Fin M ↦ Q)
  let ε_MC := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ)))
  let E_MC : Set ((Fin n × Fin M) → ℋ) :=
    {w | empGibbsRisk S loss Q ≤ mcEmpRisk S loss (fun i m ↦ w (i, m)) + ε_MC}
  have hmc_m : Measurable fun w : (Fin n × Fin M) → ℋ ↦ mcEmpRisk S loss (fun i m ↦ w (i, m)) :=
    (show (fun w : (Fin n × Fin M) → ℋ ↦ mcEmpRisk S loss (fun i m ↦ w (i, m))) = fun w ↦
      ((n * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ m : Fin M, loss (w (i, m)) (S i).1 (S i).2 from
      by ext w; exact mcEmpRisk_def S loss _) ▸ (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun m _ ↦ (hloss_meas i).comp
          (measurable_pi_apply (i, m))).const_mul _
  have hEm : MeasurableSet E_MC := measurableSet_le measurable_const (hmc_m.add measurable_const)
  have hnM : 0 < n * M := Nat.mul_pos hn hM
  have hnM_pos : (0 : ℝ) < ((n * M : ℕ) : ℝ) := Nat.cast_pos.mpr hnM
  let X : (Fin n × Fin M) → ℋ → ℝ := fun p h ↦
    (∫ u, loss u (S p.1).1 (S p.1).2 ∂Q) - loss h (S p.1).1 (S p.1).2
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_pi (X := X) fun p ↦ (measurable_const.sub (hloss_meas p.1)).aemeasurable)
    (s := Finset.univ) fun p _ ↦ HasSubgaussianMGF.of_map
      (Y := fun w : (Fin n × Fin M) → ℋ ↦ w p) (X := X p) (measurable_pi_apply p).aemeasurable
      (by rw [(measurePreserving_eval (fun _ : Fin n × Fin M ↦ Q) p).map_eq]
          exact hasSubgaussianMGF_mean_sub_of_mem_Icc Q (hloss_meas p.1)
            fun h ↦ hbnd h _ _)).const_mul (((n * M : ℕ) : ℝ)⁻¹)
  have hdiff (w : (Fin n × Fin M) → ℋ) : ((n * M : ℕ) : ℝ)⁻¹ * ∑ p : Fin n × Fin M, X p (w p) =
      empGibbsRisk S loss Q - mcEmpRisk S loss (fun i m ↦ w (i, m)) := by
    rw [empGibbsRisk_def, mcEmpRisk_def, Fintype.sum_prod_type]
    simp only [X, Finset.sum_sub_distrib, mul_sub]
    rw [show ((n * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ _m : Fin M, ∫ u, loss u (S i).1 (S i).2 ∂Q =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, loss u (S i).1 (S i).2 ∂Q by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hM.ne']]
  have htail := (hscaled.congr (ae_of_all mcProb hdiff)).measure_ge_le (ε := ε_MC)
    (Real.sqrt_nonneg _)
  have hc_eq : ((⟨(((n * M : ℕ) : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ *
      ∑ _ : Fin n × Fin M, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / (4 * ((n * M : ℕ) : ℝ)) :=
    avg_quarter_coe_eq (ι := Fin n × Fin M) hnM
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) _ rfl
  have hexp_eq : Real.exp (-ε_MC ^ 2 / (2 * (1 / (4 * ((n * M : ℕ) : ℝ))))) = δ_MC := by
    rw [Real.sq_sqrt
        (div_nonneg (Real.log_nonneg ((one_le_div hδMC.1).mpr hδMC.2)) (by positivity)),
      show -(Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ))) /
        (2 * (1 / (4 * ((n * M : ℕ) : ℝ)))) = -Real.log (1 / δ_MC) by
        field_simp [hnM_pos.ne']; ring,
      Real.exp_neg, Real.exp_log (one_div_pos.mpr hδMC.1), one_div, inv_inv]
  change mcProb.real {w | ε_MC ≤ _} ≤ Real.exp (-ε_MC ^ 2 / (2 * ((_ : ℝ≥0) : ℝ))) at htail
  rw [hc_eq, hexp_eq] at htail
  have hEc : mcProb.real E_MCᶜ ≤ δ_MC := (measureReal_mono fun w hw ↦ by
    simp only [E_MC, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw ⊢; linarith).trans htail
  rw [measureReal_compl hEm, probReal_univ] at hEc; exact ⟨hEm, by linarith⟩

/-- Any clamped Monte Carlo upper bound lies in `[0, 1]` for `[0, 1]`-bounded loss and `ε ≥ 0`. -/
theorem min_one_mcEmpRisk_add_mem_Icc {ℋ 𝒳 𝒴 : Type*} {n M : ℕ} (S : Fin n → 𝒳 × 𝒴)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (hbnd : ∀ w x y, loss w x y ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Fin M → ℋ) {ε : ℝ} (hε : 0 ≤ ε) :
    min 1 (mcEmpRisk S loss w + ε) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (add_nonneg ((mcEmpRisk_def S loss w) ▸ mul_nonneg (inv_nonneg.mpr
    (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦
      (hbnd (w i m) (S i).1 (S i).2).1)) hε), min_le_left _ _⟩

/-- **General joint `1 - δ_PB - δ_MC` PAC-Bayes-kl + MC `compProd` certificate**
(`alg:subspace`). -/
theorem mc_certificate_joint {ℋ 𝒳 𝒴 Ω : Type*} [MeasurableSpace ℋ]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (D : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure ℋ) [IsProbabilityMeasure P]
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (S : Ω → Fin n → 𝒳 × 𝒴)
    (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (hloss_meas : Measurable fun p : ℋ × 𝒳 × 𝒴 ↦ loss p.1 p.2.1 p.2.2)
    (hbnd : ∀ w x y, loss w x y ∈ Set.Icc (0 : ℝ) 1)
    (κQ : Kernel Ω ℋ) [IsMarkovKernel κQ] (hkl : ∀ ω, klDiv (κQ ω) P ≠ ⊤)
    {δ_PB δ_MC : ℝ} (hδPB : δ_PB ∈ Set.Ioc (0 : ℝ) 1) (hδMC : δ_MC ∈ Set.Ioc (0 : ℝ) 1) :
    let mcKernel := mcKernelOf n M κQ
    let ε_MC : ℝ := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ)))
    ∃ E : Set (Ω × ((Fin n × Fin M) → ℋ)), MeasurableSet E ∧
      1 - δ_PB - δ_MC ≤ (μ ⊗ₘ mcKernel).real E ∧
      ∀ p ∈ E, trueGibbsRisk D loss (κQ p.1) ≤
        klInv ⟨min 1 (mcEmpRisk (S p.1) loss (fun i m ↦ p.2 (i, m)) + ε_MC),
          min_one_mcEmpRisk_add_mem_Icc (S p.1) loss hbnd _ (Real.sqrt_nonneg _)⟩
          (((klDiv (κQ p.1) P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ_PB)) / (n : ℝ)) := by
  classical
  dsimp only; let mcKernel := mcKernelOf n M κQ
  let ε_MC := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ)))
  let ls : Fin n → Ω → ℋ → ℝ := fun i ω h ↦ loss h (S ω i).1 (S ω i).2
  have hlsm : ∀ i, Measurable (Function.uncurry (ls i)) := fun i ↦
    hloss_meas.comp (measurable_snd.prodMk ((hS_meas i).comp measurable_fst))
  have hiid : ∀ h i, μ.map (fun ω ↦ ls i ω h) = μ.map (fun ω ↦ ls ⟨0, hn⟩ ω h) := fun h i ↦
    have hg : Measurable fun xy : 𝒳 × 𝒴 ↦ loss h xy.1 xy.2 :=
      hloss_meas.comp (measurable_const.prodMk measurable_id)
    ((Measure.map_map hg (hS_meas i)).symm.trans (congrArg (Measure.map _) (hS_marg i))).trans
      ((congrArg (Measure.map _) (hS_marg ⟨0, hn⟩)).symm.trans
        (Measure.map_map hg (hS_meas ⟨0, hn⟩)))
  obtain ⟨E_PB, hE_PBm, _, hPB⟩ := pacBayes_klInv_uniform μ P hn hδPB.1
    (fun h ↦ ∫ xy, loss h xy.1 xy.2 ∂D) ls
    hloss_meas.stronglyMeasurable.integral_prod_right'.measurable hlsm
    (fun h ↦ hS_indep.comp (fun _ xy ↦ loss h xy.1 xy.2) fun _ ↦
      hloss_meas.comp (measurable_const.prodMk measurable_id))
    hiid (fun _ _ h ↦ hbnd h _ _) (fun i h ↦ integral_sample_eq (hS_meas i) (hS_marg i)
      (hloss_meas.comp (measurable_const.prodMk measurable_id)))
  have hemp_m : Measurable fun ω ↦ empGibbsRisk (S ω) loss (κQ ω) :=
    (show (fun ω ↦ empGibbsRisk (S ω) loss (κQ ω)) = fun ω ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ w, loss w (S ω i).1 (S ω i).2 ∂(κQ ω) from
      by ext ω; exact empGibbsRisk_def _ _ _) ▸ (Finset.measurable_sum _ fun i _ ↦
        have hm : StronglyMeasurable (Function.uncurry fun ω w ↦
            loss w (S ω i).1 (S ω i).2) :=
          (hloss_meas.comp (measurable_snd.prodMk
            ((hS_meas i).comp measurable_fst))).stronglyMeasurable
        hm.integral_kernel_prod_right.measurable).const_mul _
  have hmc_m : Measurable fun p : Ω × ((Fin n × Fin M) → ℋ) ↦
      mcEmpRisk (S p.1) loss (fun i m ↦ p.2 (i, m)) :=
    (show (fun p : Ω × ((Fin n × Fin M) → ℋ) ↦ mcEmpRisk (S p.1) loss (fun i m ↦ p.2 (i, m))) =
      fun p ↦ ((n * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ m : Fin M,
        loss (p.2 (i, m)) (S p.1 i).1 (S p.1 i).2 from by ext p; exact mcEmpRisk_def _ _ _) ▸
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun m _ ↦
        hloss_meas.comp (f := fun p : Ω × ((Fin n × Fin M) → ℋ) ↦ (p.2 (i, m), S p.1 i))
          (((measurable_pi_apply (i, m)).comp measurable_snd).prodMk
            ((hS_meas i).comp measurable_fst))).const_mul _
  let A : Set (Ω × ((Fin n × Fin M) → ℋ)) :=
    {p | empGibbsRisk (S p.1) loss (κQ p.1) ≤
      mcEmpRisk (S p.1) loss (fun i m ↦ p.2 (i, m)) + ε_MC}
  have hAm : MeasurableSet A :=
    measurableSet_le (hemp_m.comp measurable_fst) (hmc_m.add measurable_const)
  let E := (E_PB ×ˢ Set.univ) ∩ A; have hEm := (hE_PBm.prod MeasurableSet.univ).inter hAm
  have hPB_c : (μ ⊗ₘ mcKernel) (E_PBᶜ ×ˢ Set.univ) ≤ ENNReal.ofReal δ_PB := by
    rw [Measure.compProd_apply_prod hE_PBm.compl MeasurableSet.univ, show ∫⁻ ω in E_PBᶜ,
        mcKernel ω Set.univ ∂μ = μ E_PBᶜ by simp [mcKernel, measure_univ],
      ← ENNReal.ofReal_toReal (measure_ne_top μ E_PBᶜ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← measureReal_def, measureReal_compl hE_PBm, probReal_univ]; linarith
  have hA_c : (μ ⊗ₘ mcKernel) Aᶜ ≤ ENNReal.ofReal δ_MC := by
    rw [Measure.compProd_apply hAm.compl]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal δ_MC) fun ω ↦ ?_).trans_eq (by simp)
    have hmc := mcEmpRisk_hoeffding hn hM (S ω) loss
      (fun _ ↦ hloss_meas.comp (measurable_id.prodMk measurable_const)) hbnd (κQ ω) hδMC
    rw [show Prod.mk ω ⁻¹' Aᶜ = {w | empGibbsRisk (S ω) loss (κQ ω) ≤
        mcEmpRisk (S ω) loss (fun i m ↦ w (i, m)) + ε_MC}ᶜ from by ext w; simp [A],
      mcKernelOf_apply, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← measureReal_def, measureReal_compl hmc.1, probReal_univ]; linarith [hmc.2]
  have hEc_le : (μ ⊗ₘ mcKernel).real Eᶜ ≤ δ_PB + δ_MC := by
    have hsub : Eᶜ ⊆ (E_PBᶜ ×ˢ Set.univ) ∪ Aᶜ := fun p hp ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        not_and] at hp; exact if h1 : p.1 ∈ E_PB then Or.inr (hp h1) else Or.inl ⟨h1, trivial⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
      ((measure_union_le _ _).trans ((add_le_add hPB_c hA_c).trans_eq
        (ENNReal.ofReal_add hδPB.1.le hδMC.1.le).symm)))).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hδPB.1.le hδMC.1.le))
  rw [measureReal_compl hEm, probReal_univ] at hEc_le
  refine ⟨E, hEm, by linarith, fun p ⟨⟨hp1, _⟩, hpA⟩ ↦ ?_⟩
  have hemp_mem := empGibbsRisk_mem_Icc hn (S p.1)
    (fun _ ↦ hloss_meas.comp (measurable_id.prodMk measurable_const)) (fun _ w ↦ hbnd w _ _)
      (κQ p.1)
  have hsub_eq : (⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, ls i p.1 h) ∂(κQ p.1),
      empRisk_mem_Icc (κQ p.1) hn p.1 ls (fun i ↦ (hlsm i).comp
        (measurable_const.prodMk measurable_id)) (fun _ h ↦ hbnd h _ _)⟩ : unitInterval) =
      ⟨empGibbsRisk (S p.1) loss (κQ p.1), hemp_mem⟩ :=
    Subtype.ext ((integral_mean_fin_eq (κQ p.1)
      (fun _ ↦ hloss_meas.comp (measurable_id.prodMk measurable_const))
      (fun _ h ↦ hbnd h _ _)).trans (empGibbsRisk_def (S p.1) loss (κQ p.1)).symm)
  rw [trueGibbsRisk_def]; exact (hsub_eq ▸ hPB p.1 hp1 (κQ p.1) (hkl p.1)).trans
    (InformationTheory.binaryKLUpperInv_mono_left
      (Subtype.mk_le_mk.mpr (le_min hemp_mem.2 hpA)) _)

/-- **MAGDrop-Subspace joint `1 - δ_PB - δ_MC` `compProd` certificate (`alg:subspace`)**. -/
theorem subspace_mc_certificate_joint {K d r n M : ℕ} (hn : 0 < n) (hM : 0 < M) [NeZero K]
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × Fin K)) [IsProbabilityMeasure D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin n → 𝒳 × Fin K) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (b : Fin K → ℝ)
    (W₀ : Matrix (Fin K) (Fin d) ℝ) (U : Matrix (Fin (K * d)) (Fin r) ℝ)
    (κQ : Kernel Ω (Fin (K * d) → ℝ)) [IsMarkovKernel κQ]
    (hkl : ∀ ω, klDiv (κQ ω) (subspacePrior W₀ U ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩) ≠
      ⊤)
    {δ_PB δ_MC : ℝ} (hδPB : δ_PB ∈ Set.Ioc (0 : ℝ) 1) (hδMC : δ_MC ∈ Set.Ioc (0 : ℝ) 1) :
    let τSq : ℝ≥0 := ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩
    let P := subspacePrior W₀ U τSq; let loss := headZeroOneLoss f b
    let mcKernel := mcKernelOf n M κQ
    let ε_MC : ℝ := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ)))
    ∃ E : Set (Ω × ((Fin n × Fin M) → Fin (K * d) → ℝ)), MeasurableSet E ∧
      1 - δ_PB - δ_MC ≤ (μ ⊗ₘ mcKernel).real E ∧
      ∀ p ∈ E, trueGibbsRisk D loss (κQ p.1) ≤
        klInv ⟨min 1 (mcEmpRisk (S p.1) loss (fun i m ↦ p.2 (i, m)) + ε_MC),
          min_one_mcEmpRisk_add_mem_Icc (S p.1) loss (headZeroOneLoss_mem_Icc f b) _
            (Real.sqrt_nonneg _)⟩
          (((klDiv (κQ p.1) P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ_PB)) / (n : ℝ)) :=
  have := instIsProbabilityMeasureSubspacePrior W₀ U ⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩
  mc_certificate_joint D μ _ hn hM S hS_meas hS_indep hS_marg (headZeroOneLoss f b)
    (measurable_headZeroOneLoss hf b) (headZeroOneLoss_mem_Icc f b) κQ hkl hδPB hδMC

private def gaussianKernelCoord {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μz : Ω → Fin r → ℝ) (hμ : Measurable μz) (σzSq : Ω → Fin r → ℝ≥0) (hσ : Measurable σzSq)
    (i : Fin r) : Kernel Ω ℝ :=
  Kernel.mk (fun ω ↦ gaussianReal (μz ω i) (σzSq ω i)) <| measurable_gaussianReal.comp
    (((measurable_pi_apply i).comp hμ).prodMk ((measurable_pi_apply i).comp hσ))

private instance instIsMarkovGaussianKernelCoord {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μz : Ω → Fin r → ℝ) (hμ : Measurable μz) (σzSq : Ω → Fin r → ℝ≥0) (hσ : Measurable σzSq)
    (i : Fin r) : IsMarkovKernel (gaussianKernelCoord μz hμ σzSq hσ i) :=
  ⟨fun ω ↦ by change IsProbabilityMeasure (gaussianReal (μz ω i) (σzSq ω i)); infer_instance⟩

/-- Measurable subspace posterior kernel `ω ↦ subspacePosterior W₀ U (μz ω) (σzSq ω)`. -/
def subspacePosteriorKernel {K d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (W₀ : Matrix (Fin K) (Fin d) ℝ) (U : Matrix (Fin (K * d)) (Fin r) ℝ)
    (μz : Ω → Fin r → ℝ) (hμ : Measurable μz) (σzSq : Ω → Fin r → ℝ≥0) (hσ : Measurable σzSq) :
    Kernel Ω (Fin (K * d) → ℝ) :=
  (kernelPi (gaussianKernelCoord μz hμ σzSq hσ)).map (subspaceMap W₀ U)

instance instIsMarkovKernelSubspacePosteriorKernel {K d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (W₀ : Matrix (Fin K) (Fin d) ℝ) (U : Matrix (Fin (K * d)) (Fin r) ℝ)
    (μz : Ω → Fin r → ℝ) (hμ : Measurable μz) (σzSq : Ω → Fin r → ℝ≥0) (hσ : Measurable σzSq) :
    IsMarkovKernel (subspacePosteriorKernel W₀ U μz hμ σzSq hσ) := by
  rw [subspacePosteriorKernel]; exact Kernel.IsMarkovKernel.map _ (measurable_subspaceMap W₀ U)

@[simp] theorem subspacePosteriorKernel_apply {K d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (W₀ : Matrix (Fin K) (Fin d) ℝ) (U : Matrix (Fin (K * d)) (Fin r) ℝ)
    (μz : Ω → Fin r → ℝ) (hμ : Measurable μz) (σzSq : Ω → Fin r → ℝ≥0) (hσ : Measurable σzSq)
    (ω : Ω) :
    subspacePosteriorKernel W₀ U μz hμ σzSq hσ ω = subspacePosterior W₀ U (μz ω) (σzSq ω) := by
  rw [subspacePosteriorKernel, Kernel.map_apply _ (measurable_subspaceMap W₀ U),
    kernelPi_apply, subspacePosterior_def, subspaceLatentPosterior_def]; rfl

/-- Parameterized MAGDrop-Subspace `1 - δ_PB - δ_MC` certificate for measurable `(μz, σzSq)`. -/
theorem subspace_mc_certificate_joint_of_params {K d r n M : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hM : 0 < M) [NeZero K] {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (D : Measure (𝒳 × Fin K)) [IsProbabilityMeasure D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin n → 𝒳 × Fin K) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (b : Fin K → ℝ)
    (W₀ : Matrix (Fin K) (Fin d) ℝ) {U : Matrix (Fin (K * d)) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (μz : Ω → Fin r → ℝ) (hμ : Measurable μz)
    (σzSq : Ω → Fin r → ℝ≥0) (hσ : Measurable σzSq) (hσ_ne : ∀ ω i, σzSq ω i ≠ 0)
    {δ_PB δ_MC : ℝ} (hδPB : δ_PB ∈ Set.Ioc (0 : ℝ) 1) (hδMC : δ_MC ∈ Set.Ioc (0 : ℝ) 1) :
    let κQ := subspacePosteriorKernel W₀ U μz hμ σzSq hσ
    let mcKernel := mcKernelOf n M κQ; let loss := headZeroOneLoss f b
    let ε_MC : ℝ := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((n * M : ℕ) : ℝ)))
    ∃ E : Set (Ω × ((Fin n × Fin M) → Fin (K * d) → ℝ)), MeasurableSet E ∧
      1 - δ_PB - δ_MC ≤ (μ ⊗ₘ mcKernel).real E ∧
      ∀ p ∈ E,
        let KL := ∑ i : Fin r, gaussianKLTerm (σzSq p.1 i : ℝ) (μz p.1 i) 0 (subspacePriorVar r)
        trueGibbsRisk D loss (subspacePosterior W₀ U (μz p.1) (σzSq p.1)) ≤
          klInv ⟨min 1 (mcEmpRisk (S p.1) loss (fun i m ↦ p.2 (i, m)) + ε_MC),
            min_one_mcEmpRisk_add_mem_Icc (S p.1) loss (headZeroOneLoss_mem_Icc f b) _
              (Real.sqrt_nonneg _)⟩
            ((KL + Real.log (2 * Real.sqrt (n : ℝ) / δ_PB)) / (n : ℝ)) := by
  dsimp only; have hτ : (⟨subspacePriorVar r, subspacePriorVar_nonneg r⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (subspacePriorVar_pos hr).ne'
  obtain ⟨E, hEm, hEp, hE⟩ := subspace_mc_certificate_joint hn hM D μ S hS_meas hS_indep hS_marg
    f hf b W₀ U (subspacePosteriorKernel W₀ U μz hμ σzSq hσ) (fun ω ↦ by
      rw [subspacePosteriorKernel_apply]; exact klDiv_subspace_ne_top W₀ hU (μz ω) (hσ_ne ω) hτ)
    hδPB hδMC
  exact ⟨E, hEm, hEp, fun p hp ↦ by
    have hspec := hE p hp; rw [subspacePosteriorKernel_apply] at hspec
    rwa [toReal_klDiv_subspace_eq W₀ hU (μz p.1) (hσ_ne p.1) hτ] at hspec⟩

/-- CIFAR-10 Monte Carlo confidence correction check (`n = 25000`, `M = 10`, `δ_MC = 1/20`). -/
theorem mcCorrection_cifar10_bounds :
    Real.sqrt (Real.log (1 / (1 / 20)) / (2 * ((25000 * 10 : ℕ) : ℝ))) ∈
      Set.Ioo (24 / 10000) (25 / 10000) := by
  have hexp_lo : Real.exp (288 / 100 : ℝ) < 20 := by
    have h0 : Real.exp (72 / 100 : ℝ) < (206 / 100 : ℝ) := by
      have hb := Real.exp_bound' (x := (72 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 7)
        (by positivity)
      have hsum : (∑ m ∈ Finset.range 7, (72 / 100 : ℝ) ^ m / m.factorial) +
          (72 / 100 : ℝ) ^ 7 * (7 + 1) / (Nat.factorial 7 * 7) < 206 / 100 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    rw [show Real.exp (288 / 100 : ℝ) = (Real.exp (72 / 100 : ℝ)) ^ 4 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact (pow_lt_pow_left₀ h0 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hexp_hi : (20 : ℝ) < Real.exp (3125 / 1000 : ℝ) := by
    have h0 : (186 / 100 : ℝ) < Real.exp (625 / 1000 : ℝ) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (625 / 1000 : ℝ)) (by norm_num) 7
      have hsum : (186 / 100 : ℝ) < ∑ i ∈ Finset.range 7, (625 / 1000 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    rw [show Real.exp (3125 / 1000 : ℝ) = (Real.exp (625 / 1000 : ℝ)) ^ 5 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ h0 (by norm_num) (by norm_num))
  have hlo := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lo
  have hhi := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_hi
  rw [show Real.log (1 / (1 / 20 : ℝ)) / (2 * ((25000 * 10 : ℕ) : ℝ)) = Real.log 20 / 500000 by
    norm_num]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

/-! ### Section 6: Multi-Layer Stochastic Extension (`lines 1695–1700`) -/

/-- **Multi-layer stochastic PAC-Bayes extension (lines 1695–1700)** reusing
`InformationTheory.klDiv_pi_eq_sum`. -/
theorem multilayer_pacBayes_theorem1 {L n : ℕ} (hn : 8 ≤ n)
    {W : Fin L → Type*} [∀ l, MeasurableSpace (W l)]
    {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (D : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure D] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P_l : ∀ l, Measure (W l)) [∀ l, IsProbabilityMeasure (P_l l)]
    (S : Ω → Fin n → 𝒳 × 𝒴) (hS_meas : ∀ i, Measurable fun ω ↦ S ω i)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ) (hS_marg : ∀ i, μ.map (fun ω ↦ S ω i) = D)
    (loss : (∀ l, W l) → 𝒳 → 𝒴 → ℝ)
    (hloss_meas : Measurable fun p : (∀ l, W l) × 𝒳 × 𝒴 ↦ loss p.1 p.2.1 p.2.2)
    (hloss_bnd : ∀ w x y, loss w x y ∈ Set.Icc (0 : ℝ) 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    let P := Measure.pi P_l
    (∃ E₁ : Set Ω, MeasurableSet E₁ ∧ 1 - δ ≤ μ.real E₁ ∧
      ∀ ω ∈ E₁, ∀ (Q_l : ∀ l, Measure (W l)) [∀ l, IsProbabilityMeasure (Q_l l)],
        (∀ l, klDiv (Q_l l) (P_l l) ≠ ⊤) →
        let Q := Measure.pi Q_l
        (klDiv Q P).toReal = ∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q +
          ((∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal) + Real.log (1 / δ)) / lam +
          lam / (8 * (n : ℝ))) ∧
    (∃ E₂ : Set Ω, MeasurableSet E₂ ∧ 1 - δ ≤ μ.real E₂ ∧
      ∀ ω ∈ E₂, ∀ (Q_l : ∀ l, Measure (W l)) [∀ l, IsProbabilityMeasure (Q_l l)],
        (∀ l, klDiv (Q_l l) (P_l l) ≠ ⊤) →
        let Q := Measure.pi Q_l
        let empMem := empGibbsRisk_mem_Icc (by omega) (S ω)
          (fun _ ↦ hloss_meas.comp (measurable_id.prodMk measurable_const))
          (fun _ w ↦ hloss_bnd w _ _) Q
        let trueMem := trueGibbsRisk_mem_Icc D hloss_meas hloss_bnd Q
        (klDiv Q P).toReal = ∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal ∧
        binaryKL ⟨empGibbsRisk (S ω) loss Q, empMem⟩ ⟨trueGibbsRisk D loss Q, trueMem⟩ ≤
          ENNReal.ofReal (((∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal) +
            Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ klInv ⟨empGibbsRisk (S ω) loss Q, empMem⟩
          (((∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal) +
            Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) ∧
        trueGibbsRisk D loss Q ≤ empGibbsRisk (S ω) loss Q +
          Real.sqrt (((∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal) +
            Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)))) := by
  dsimp only
  obtain ⟨⟨E₁, hE₁m, hE₁p, hE₁⟩, ⟨E₂, hE₂m, hE₂p, hE₂⟩⟩ := pacBayes_sample_theorem1_pair D μ
    (Measure.pi P_l) (by omega) S hS_meas hS_indep hS_marg loss hloss_meas hloss_bnd hlam hδ
  have hkl_pi (Q_l : ∀ l, Measure (W l)) [∀ l, IsProbabilityMeasure (Q_l l)]
      (hfin : ∀ l, klDiv (Q_l l) (P_l l) ≠ ⊤) : klDiv (Measure.pi Q_l) (Measure.pi P_l) ≠ ⊤ ∧
      (klDiv (Measure.pi Q_l) (Measure.pi P_l)).toReal =
        ∑ l : Fin L, (klDiv (Q_l l) (P_l l)).toReal :=
    have hsum := InformationTheory.klDiv_pi_eq_sum Q_l P_l
    ⟨by rw [hsum]; exact ENNReal.sum_ne_top.mpr fun l _ ↦ hfin l,
      by rw [hsum, ENNReal.toReal_sum fun l _ ↦ hfin l]⟩
  refine ⟨⟨E₁, hE₁m, hE₁p, fun ω hω Q_l _ hfin ↦ ?_⟩, ⟨E₂, hE₂m, hE₂p, fun ω hω Q_l _ hfin ↦ ?_⟩⟩
  · obtain ⟨hne, heq⟩ := hkl_pi Q_l hfin; have hb := hE₁ ω hω _ hne; rw [heq] at hb; exact ⟨heq, hb⟩
  · obtain ⟨hne, heq⟩ := hkl_pi Q_l hfin; obtain ⟨hb1, hb2, hb3⟩ := hE₂ ω hω _ hne
    rw [heq] at hb1 hb2 hb3; exact ⟨heq, hb1, hb2, hb3⟩

/-! ### Section 7: Joint Intended-Domain Non-Vacuity Witness -/

private lemma gaussianKLTerm_pos_of_ne {σSq μ μ₀ σPriorSq : ℝ} (hσ : 0 < σSq)
    (hσ₀ : 0 < σPriorSq) (hne : μ ≠ μ₀) : 0 < gaussianKLTerm σSq μ μ₀ σPriorSq := by
  rw [gaussianKLTerm_def]; have hlog := Real.log_le_sub_one_of_pos (div_pos hσ hσ₀)
  have hsq : 0 < (μ - μ₀) ^ 2 / σPriorSq := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hσ₀
  rw [show (σSq + (μ - μ₀) ^ 2) / σPriorSq - 1 - Real.log (σSq / σPriorSq) =
    (σSq / σPriorSq - 1 - Real.log (σSq / σPriorSq)) + (μ - μ₀) ^ 2 / σPriorSq from by
    field_simp [hσ₀.ne']; ring]; positivity

private lemma gaussianKLTerm_nonneg {σSq : ℝ} (μ μ₀ : ℝ) {σPriorSq : ℝ}
    (hσ : 0 < σSq) (hσ₀ : 0 < σPriorSq) : 0 ≤ gaussianKLTerm σSq μ μ₀ σPriorSq := by
  by_cases h : μ = μ₀
  · rw [gaussianKLTerm_def, h, sub_self]; have hlog := Real.log_le_sub_one_of_pos (div_pos hσ hσ₀)
    rw [show (σSq + 0 ^ 2) / σPriorSq - 1 - Real.log (σSq / σPriorSq) =
      σSq / σPriorSq - 1 - Real.log (σSq / σPriorSq) from by ring]; linarith
  · exact (gaussianKLTerm_pos_of_ne hσ hσ₀ h).le

private lemma nonempty_of_pos_measureReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : Set α} {c : ℝ} (hc : 0 < c) (hs : c ≤ ν.real s) : s.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hs; linarith

/-- **Joint intended-domain non-vacuity witness** (`K = 2, d = 3, r = 2, n = 8, M = 10`). -/
theorem exists_magdrop_pacBayes_intended_witness :
    ∃ (f : Bool → EuclideanSpace ℝ (Fin 3)) (b : Fin 2 → ℝ)
      (W₀ : Matrix (Fin 2) (Fin 3) ℝ) (U : Matrix (Fin (2 * 3)) (Fin 2) ℝ)
      (D : Measure (Bool × Fin 2)) (_ : IsProbabilityMeasure D)
      (μz : Fin 2 → ℝ) (g : ℕ → Fin 2 → ℝ),
      let τSq : ℝ≥0 := ⟨subspacePriorVar 2, subspacePriorVar_nonneg 2⟩
      let γ : Fin 2 → ℝ :=
        fun i ↦ phase2Gamma defaultAdaptCoeff defaultGammaMin defaultGammaMax defaultBeta g 1 i
      let σzSq : Fin 2 → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar 2) (γ i),
        subspacePosteriorVar_phase2Gamma_nonneg (r := 2) (by norm_num) defaultAdaptCoeff
          defaultBeta g 1 i⟩
      let P := subspacePrior W₀ U τSq; let Q := subspacePosterior W₀ U μz σzSq
      let μ : Measure (Fin 8 → Bool × Fin 2) := Measure.pi fun _ ↦ D
      let S : (Fin 8 → Bool × Fin 2) → Fin 8 → Bool × Fin 2 := fun ω ↦ ω
      let δ_PB : ℝ := 1 / 20; let δ_MC : ℝ := 1 / 20
      let κQ : Kernel (Fin 8 → Bool × Fin 2) (Fin (2 * 3) → ℝ) := Kernel.const _ Q
      let ε_MC : ℝ := Real.sqrt (Real.log (1 / δ_MC) / (2 * ((8 * 10 : ℕ) : ℝ)))
      f ≠ 0 ∧ W₀ ≠ 0 ∧ U ≠ 0 ∧ Uᵀ * U = 1 ∧ μz ≠ 0 ∧ γ 0 ≠ 1 ∧
      D {(true, (0 : Fin 2))} = 1 / 2 ∧ D {(false, (1 : Fin 2))} = 1 / 2 ∧
      (∀ i, (19 / 20 : ℝ) * (subspacePriorVar 2 / 2) ≤ (σzSq i : ℝ) ∧
        (σzSq i : ℝ) ≤ (21 / 20 : ℝ) * (subspacePriorVar 2 / 2)) ∧
      0 < klDiv Q P ∧ klDiv Q P ≠ ⊤ ∧
      (klDiv Q P).toReal = ∑ i : Fin 2, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar 2) ∧
      (∃ E₁ : Set (Fin 8 → Bool × Fin 2), MeasurableSet E₁ ∧ 1 - δ_PB ≤ μ.real E₁ ∧
        E₁.Nonempty ∧ ∀ ω ∈ E₁, trueGibbsRisk D (headZeroOneLoss f b) Q ≤
          empGibbsRisk (S ω) (headZeroOneLoss f b) Q +
            ((klDiv Q P).toReal + Real.log (1 / δ_PB)) / 1 + 1 / (8 * (8 : ℝ))) ∧
      (∃ E₂ : Set (Fin 8 → Bool × Fin 2), MeasurableSet E₂ ∧ 1 - δ_PB ≤ μ.real E₂ ∧
        E₂.Nonempty ∧ ∀ ω ∈ E₂, trueGibbsRisk D (headZeroOneLoss f b) Q ≤
          empGibbsRisk (S ω) (headZeroOneLoss f b) Q + Real.sqrt
            (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (8 : ℝ) / δ_PB)) / (2 * (8 : ℝ)))) ∧
      0 < 1 - δ_PB - δ_MC ∧
      (∃ E_mc : Set ((Fin 8 → Bool × Fin 2) × ((Fin 8 × Fin 10) → Fin (2 * 3) → ℝ)),
        MeasurableSet E_mc ∧ 1 - δ_PB - δ_MC ≤ (μ ⊗ₘ mcKernelOf 8 10 κQ).real E_mc ∧
        E_mc.Nonempty ∧ ∀ p ∈ E_mc,
          let eps := ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (8 : ℝ) / δ_PB)) / (8 : ℝ)
          let pHat : unitInterval :=
            ⟨min 1 (mcEmpRisk (S p.1) (headZeroOneLoss f b) (fun i m ↦ p.2 (i, m)) + ε_MC),
              min_one_mcEmpRisk_add_mem_Icc (S p.1) (headZeroOneLoss f b)
                (headZeroOneLoss_mem_Icc f b) _ (Real.sqrt_nonneg _)⟩
          trueGibbsRisk D (headZeroOneLoss f b) Q ≤ klInv pHat eps ∧
          klInv pHat eps ≤ min 1 ((pHat : ℝ) + Real.sqrt (eps / 2))) := by
  let f : Bool → EuclideanSpace ℝ (Fin 3) := fun b ↦
    if b then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![0, 1, 0]
  let b : Fin 2 → ℝ := 0; let W₀ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  let U : Matrix (Fin (2 * 3)) (Fin 2) ℝ := !![3 / 5, 0; 4 / 5, 0; 0, 3 / 5; 0, 4 / 5; 0, 0; 0, 0]
  let D : Measure (Bool × Fin 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (false, 1)
  have hD : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩
  let μz : Fin 2 → ℝ := ![1 / 4, -1 / 5]; let g : ℕ → Fin 2 → ℝ := fun _ ↦ ![2, 1]
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> norm_num
  let γ := fun i ↦ phase2Gamma defaultAdaptCoeff defaultGammaMin defaultGammaMax defaultBeta g 1 i
  have hγ0 : γ 0 ≠ 1 := by
    have hm1 : momentumSeq defaultBeta 0 g 1 = ![1 / 5, 1 / 10] := by
      ext i; fin_cases i <;> simp [g, defaultBeta_def] <;> norm_num
    have hmean : meanMomentum (momentumSeq defaultBeta 0 g 1) = 3 / 20 := by
      rw [hm1, meanMomentum_def, Fin.sum_univ_two]; norm_num
    have hnorm0 : normMomentum (momentumSeq defaultBeta 0 g 1) 0 = 4 / 3 := by
      rw [normMomentum_def, hmean, ite_eq_left_iff.mpr (by norm_num), hm1]; norm_num
    dsimp [γ]; rw [phase2Gamma_def, ite_eq_right_iff.mpr (by decide), gammaUpdate_def, hnorm0,
      defaultAdaptCoeff_def, defaultGammaMin_def, defaultGammaMax_def, clampVal_def]; norm_num
  let τSq : ℝ≥0 := ⟨subspacePriorVar 2, subspacePriorVar_nonneg 2⟩
  let σzSq : Fin 2 → ℝ≥0 := fun i ↦ ⟨subspacePosteriorVar (subspacePriorVar 2) (γ i),
    subspacePosteriorVar_phase2Gamma_nonneg (r := 2) (by norm_num) defaultAdaptCoeff
      defaultBeta g 1 i⟩
  let P := subspacePrior W₀ U τSq; let Q := subspacePosterior W₀ U μz σzSq
  have hσ_ne := phase2_subspace_σSq_ne_zero (r := 2) (by norm_num) defaultAdaptCoeff defaultBeta g 1
  have hτ : τSq ≠ 0 := NNReal.coe_ne_zero.mp (subspacePriorVar_pos (r := 2) (by norm_num)).ne'
  have hkl_ne := klDiv_subspace_ne_top W₀ hU μz hσ_ne hτ
  have hkl_eq : (klDiv Q P).toReal =
      ∑ i : Fin 2, gaussianKLTerm (σzSq i : ℝ) (μz i) 0 (subspacePriorVar 2) :=
    toReal_klDiv_subspace_eq W₀ hU μz hσ_ne hτ
  have hkl_pos : 0 < klDiv Q P := by
    rw [← ENNReal.ofReal_toReal hkl_ne, ENNReal.ofReal_pos, hkl_eq, Fin.sum_univ_two]
    linarith [gaussianKLTerm_pos_of_ne (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hσ_ne 0)))
      (subspacePriorVar_pos (r := 2) (by norm_num)) (show μz 0 ≠ 0 by norm_num [μz]),
      gaussianKLTerm_nonneg (μz 1) 0 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hσ_ne 1)))
        (subspacePriorVar_pos (r := 2) (by norm_num))]
  let μ : Measure (Fin 8 → Bool × Fin 2) := Measure.pi fun _ ↦ D
  let S : (Fin 8 → Bool × Fin 2) → Fin 8 → Bool × Fin 2 := fun ω ↦ ω
  obtain ⟨⟨E₁, hE₁m, hE₁p, hE₁⟩, ⟨E₂, hE₂m, hE₂p, hE₂⟩⟩ :=
    magdrop_subspace_pacBayes_theorem1 (r := 2) (n := 8) (by norm_num) (by norm_num) D μ S
      measurable_pi_apply (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin 8 ↦ D) i).map_eq) f (measurable_of_finite f)
      b W₀ hU (lam := 1) (δ := 1 / 20) zero_lt_one (by norm_num) defaultAdaptCoeff defaultBeta
  obtain ⟨E_mc, hE_mcm, hE_mcp, hE_mc⟩ :=
    subspace_mc_certificate_joint (n := 8) (M := 10) (by norm_num) (by norm_num) D μ S
      measurable_pi_apply (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin 8 ↦ D) i).map_eq) f (measurable_of_finite f)
      b W₀ U (Kernel.const _ Q) (fun _ ↦ hkl_ne) (δ_PB := 1 / 20) (δ_MC := 1 / 20)
      (by norm_num) (by norm_num)
  exact ⟨f, b, W₀, U, D, hD, μz, g,
    fun h ↦ by have h0 := congrArg (fun fn ↦ fn true 0) h; simp [f] at h0,
    fun h ↦ by have h0 := congrArg (fun M ↦ M 0 0) h; simp [W₀] at h0,
    fun h ↦ by have h0 := congrArg (fun M ↦ M 0 0) h; norm_num [U] at h0,
    hU, fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; norm_num [μz] at h0, hγ0,
    by simp [D], by simp [D], fun i ↦ subspacePosteriorVar_phase2Gamma_mem_Icc
      (subspacePriorVar_nonneg 2) defaultAdaptCoeff defaultBeta g 1 i, hkl_pos, hkl_ne, hkl_eq,
    ⟨E₁, hE₁m, hE₁p, nonempty_of_pos_measureReal (by norm_num) hE₁p,
      fun ω hω ↦ (hE₁ ω hω μz 1 g).2.2⟩,
    ⟨E₂, hE₂m, hE₂p, nonempty_of_pos_measureReal (by norm_num) hE₂p,
      fun ω hω ↦ (hE₂ ω hω μz 1 g).2.2.2.2⟩, by norm_num,
    ⟨E_mc, hE_mcm, hE_mcp, nonempty_of_pos_measureReal (by norm_num) hE_mcp,
      fun p hp ↦ ⟨hE_mc p hp, klInv_le_min_add_sqrt_div_two _ (div_nonneg (add_nonneg
        ENNReal.toReal_nonneg (log_two_sqrt_div_nonneg' (by norm_num) (by norm_num) (by norm_num)))
        (by norm_num))⟩⟩⟩

end Papers.arxiv_2510_18410
