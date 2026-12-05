module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.MultiplierReduction

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Probability.ConditionalExpectation
import Papers.arxiv_2510_16208.MartingaleBounds

/-!
# Self-Normalized Multiplier Process Bounds

This module formalizes the high-probability self-normalized multiplier process bounds for
`ϵ_{2,1}` and `ϵ_{2,2}` in Section 2.3 of Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam
Fazel, and Sarah Dean, *Explore-then-Commit for Nonstationary Linear Bandits with Latent
Dynamics* (`arXiv:2510.16208v1`), under standard Lean axioms, and re-exports Claim 3 and the
inverse-Gram norm comparison from `Papers.arxiv_2510_16208.MultiplierReduction`.

## Main declarations

* `Papers.arxiv_2510_16208.eps21_badEvent_exists`
* `Papers.arxiv_2510_16208.eps21_multiplier_bound`
* `Papers.arxiv_2510_16208.eps22_badEvent_exists`
* `Papers.arxiv_2510_16208.eps22_multiplier_bound`

## Source correspondence

* `supplement.tex` (`arXiv:2510.16208v1`): Section 2.3, Section `\label{subsubsec:eps_21}`, and
  the `ϵ_{2,2}` analysis.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Independence, Measurability, and Conditional Sub-Gaussianity Helpers -/

private abbrev actionProcessSigma {Ω α : Type*} [MeasurableSpace α] {H : ℕ}
    (u : ℕ → Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (t : Fin (H + 1)) ↦ u t.1 ω) inferInstance

private lemma actionProcessSigma_le {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {H : ℕ} {u : ℕ → Ω → α} (hu : ∀ t ≤ H, Measurable (u t)) :
    actionProcessSigma (H := H) u ≤ mΩ :=
  Measurable.comap_le (measurable_pi_iff.mpr fun t ↦ hu t.1 (Nat.le_of_lt_succ t.2))

private def shiftedFiltration {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {H : ℕ}
    {u : ℕ → Ω → α} (hu : ∀ t ≤ H, Measurable (u t))
    {ξ : ℕ → Ω → β} (hξ : ∀ t ≤ H, Measurable (ξ t))
    (offset : ℕ) : Filtration ℕ mΩ where
  seq k := actionProcessSigma (H := H) u ⊔
    ⨆ (r : Fin (H + 1)) (_ : r.1 < offset + k), MeasurableSpace.comap (ξ r.1) inferInstance
  mono' _ _ hij := sup_le le_sup_left (le_sup_of_le_right (iSup₂_le fun r hr ↦
    le_iSup₂_of_le r (lt_of_lt_of_le hr (Nat.add_le_add_left hij _)) le_rfl))
  le' _ := sup_le (actionProcessSigma_le hu)
    (iSup₂_le fun r _ ↦ (hξ r.1 (Nat.le_of_lt_succ r.2)).comap_le)

private lemma measurable_comap_apply {Ω ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (f : Ω → ∀ i, β i) (i : ι) :
    @Measurable Ω (β i) (MeasurableSpace.comap f inferInstance) _ (fun ω ↦ f ω i) :=
  (@measurable_pi_apply ι β _ i).comp (@Measurable.of_comap_le _ _ _ _ f le_rfl)

private lemma measurable_covariateVec_of_measurable {Ω : Type*} [MeasurableSpace Ω] {p L H : ℕ}
    {u : ℕ → Ω → Fin p → ℝ} (hu : ∀ t : Fin (H + 1), Measurable (u t.1))
    (s : ℕ) (hs : s < H - L) :
    Measurable (fun ω ↦ covariateVec L (fun r ↦ u r ω) (L + 1 + s)) := by
  refine measurable_pi_iff.mpr fun ⟨⟨k, b⟩, a⟩ ↦ ?_
  simp only [covariateVec_apply]
  exact ((measurable_pi_apply b).comp (hu ⟨(L + 1 + s) - 1 - k.1, by have := k.2; omega⟩)).mul
    ((measurable_pi_apply a).comp (hu ⟨L + 1 + s, by omega⟩))

private lemma measurable_covariateVec_comap {Ω : Type*} {p L H : ℕ}
    {u : ℕ → Ω → Fin p → ℝ} (s : ℕ) (hs : s < H - L) :
    Measurable[actionProcessSigma (H := H) u]
      (fun ω ↦ covariateVec L (fun r ↦ u r ω) (L + 1 + s)) :=
  @measurable_covariateVec_of_measurable Ω (actionProcessSigma (H := H) u) p L H u
    (fun t ↦ measurable_comap_apply (fun ω (r : Fin (H + 1)) ↦ u r.1 ω) t) s hs

private lemma indep_sup_of_indep_sup_right {Ω : Type*} {m₁ m₂ m₃ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h123 : Indep m₁ (m₂ ⊔ m₃) μ) (h23 : Indep m₂ m₃ μ) : Indep (m₁ ⊔ m₂) m₃ μ := by
  let P₁ : Set (Set Ω) := {u | ∃ s t, MeasurableSet[m₁] s ∧ MeasurableSet[m₂] t ∧ u = s ∩ t}
  let P₂ : Set (Set Ω) := {w | MeasurableSet[m₃] w}
  have hp1 : IsPiSystem P₁ := by
    rintro _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩ _
    exact ⟨s₁ ∩ s₂, t₁ ∩ t₂, hs₁.inter hs₂, ht₁.inter ht₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hp2 : IsPiSystem P₂ := fun _ hw₁ _ hw₂ _ ↦ hw₁.inter hw₂
  have hgen1 : m₁ ⊔ m₂ = MeasurableSpace.generateFrom P₁ := by
    refine le_antisymm (sup_le (fun s hs ↦ ?_) (fun t ht ↦ ?_)) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, @MeasurableSet.univ Ω m₂, by simp⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, t, @MeasurableSet.univ Ω m₁, ht, by simp⟩
    · rintro _ ⟨s, t, hs, ht, rfl⟩
      exact @MeasurableSet.inter Ω (m₁ ⊔ m₂) _ _
        (MeasurableSpace.le_def.mp le_sup_left _ hs)
        (MeasurableSpace.le_def.mp le_sup_right _ ht)
  have hgen2 : m₃ = MeasurableSpace.generateFrom P₂ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω m₃).symm
  refine IndepSets.indep (sup_le hm₁ hm₂) hm₃ hp1 hp2 hgen1 hgen2 ?_
  rw [IndepSets_iff]
  rintro _ w ⟨s, t, hs, ht, rfl⟩ hw
  have h1 := (Indep_iff _ _ _).mp h123 s (t ∩ w) hs
    (@MeasurableSet.inter Ω (m₂ ⊔ m₃) _ _
      (MeasurableSpace.le_def.mp le_sup_left _ ht)
      (MeasurableSpace.le_def.mp le_sup_right _ hw))
  have h2 := (Indep_iff _ _ _).mp h23 t w ht hw
  have h1' := (Indep_iff _ _ _).mp h123 s t hs (MeasurableSpace.le_def.mp le_sup_left _ ht)
  rw [Set.inter_assoc, h1, h2, ← mul_assoc, ← h1']

private lemma hasCondSubgaussianMGF_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable[mΩ] X)
    (hind : Indep (MeasurableSpace.comap X inferInstance) m μ) {c : ℝ≥0}
    (hsub : HasSubgaussianMGF X c μ) :
    ProbabilityTheory.HasCondSubgaussianMGF m hm X c μ := by
  refine ProbabilityTheory.Kernel.HasSubgaussianMGF.of_rat ?_ ?_
  · intro t; rw [condExpKernel_comp_trim hm]; exact hsub.integrable_exp_mul t
  · intro q
    let f : Ω → ℝ := fun ω ↦ Real.exp ((q : ℝ) * X ω)
    have hf_meas : StronglyMeasurable[MeasurableSpace.comap X inferInstance] f :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        (@Measurable.of_comap_le _ _ _ _ X le_rfl)).stronglyMeasurable
    have hcond_ae := MeasureTheory.condExp_indep_eq hX.comap_le hm hf_meas hind
    have hms : MeasurableSet[m] {ω | μ[f | m] ω ≠ μ[f]} := by
      rw [show {ω | μ[f | m] ω ≠ μ[f]} =
          (fun ω ↦ μ[f | m] ω - μ[f]) ⁻¹' ({0}ᶜ) by ext ω; simp [sub_eq_zero]]
      exact (stronglyMeasurable_condExp.measurable.sub measurable_const)
        (measurableSet_singleton (0 : ℝ)).compl
    have hcond_trim : μ[f | m] =ᵐ[μ.trim hm] fun _ ↦ μ[f] := by
      rw [Filter.EventuallyEq, ae_iff]
      change (μ.trim hm) {ω | μ[f | m] ω ≠ μ[f]} = 0
      rw [trim_measurableSet_eq hm hms]
      exact ae_iff.mp hcond_ae
    filter_upwards [condExp_ae_eq_trim_integral_condExpKernel hm (hsub.integrable_exp_mul q),
      hcond_trim] with ω' hker_ω' hcond_ω'
    change ∫ ω, f ω ∂(condExpKernel μ m ω') ≤ _
    rw [← hker_ω', hcond_ω']
    exact hsub.mgf_le q

private lemma hasCondSubgaussianMGF_dotProduct_mulVec_of_vertex_or_zero {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {n p : ℕ}
    {u_cur : Ω → Fin p → ℝ} (hu_meas : Measurable[m] u_cur)
    (hu_mem : ∀ ω, u_cur ω ∈ vertexActions p ∪ {0})
    {w_step : Ω → Fin n → ℝ} (hw_meas : Measurable[mΩ] w_step)
    (hind : Indep (MeasurableSpace.comap w_step inferInstance) m μ)
    {SigmaW : Matrix (Fin n) (Fin n) ℝ} (hw_subg : HasSubgaussianCovProxy w_step SigmaW μ)
    (M : Matrix (Fin p) (Fin n) ℝ) :
    ProbabilityTheory.HasCondSubgaussianMGF m hm
      (fun ω ↦ dotProduct (u_cur ω) (M.mulVec (w_step ω)))
      (Real.toNNReal ((M * SigmaW * Mᵀ).lambdaMax * (p : ℝ))) μ := by
  have hw_proxy := (hasSubgaussianCovProxy_def w_step SigmaW μ).mp hw_subg
  let S := M * SigmaW * Mᵀ
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hw_proxy.1.mul_mul_conjTranspose_same M
  let c : ℝ≥0 := Real.toNNReal (S.lambdaMax * (p : ℝ))
  let dirVec : Option (Fin p → Bool) → Fin p → ℝ
    | none => 0
    | some b => fun i ↦ if b i then 1 else -1
  have hu_dir : ∀ ω, ∃ e : Option (Fin p → Bool), u_cur ω = dirVec e := fun ω ↦ by
    rcases hu_mem ω with hv | h0
    · rw [mem_vertexSet_iff] at hv
      refine ⟨some fun i ↦ decide (u_cur ω i = 1), funext fun i ↦ ?_⟩
      rcases hv i with hm1 | h1
      · simp [dirVec, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
      · simp [dirVec, h1]
    · exact ⟨none, by simpa using h0⟩
  let X : Option (Fin p → Bool) → Ω → ℝ := fun e ω ↦ dotProduct (dirVec e) (M.mulVec (w_step ω))
  have hX_meas : ∀ e, Measurable[MeasurableSpace.comap w_step inferInstance] (X e) := fun e ↦ by
    simp only [X, dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_comap_apply w_step j))
  have hX_subg : ∀ e, HasSubgaussianMGF (X e) (Real.toNNReal (quadForm S (dirVec e))) μ :=
    fun e ↦ by
      have hdot : (fun ω ↦ dotProduct (Mᵀ.mulVec (dirVec e)) (w_step ω)) = X e := by
        ext ω; simp only [X, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hq : quadForm SigmaW (Mᵀ.mulVec (dirVec e)) = quadForm S (dirVec e) := by
        simp only [quadForm_def, S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [← hdot, ← hq]; exact hw_proxy.2.2 (Mᵀ.mulVec (dirVec e))
  have hquad_le : ∀ e, quadForm S (dirVec e) ≤ S.lambdaMax * (p : ℝ) := fun e ↦ by
    by_cases hp0 : p = 0
    · subst hp0; simp [quadForm_def, dotProduct]
    · have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp0⟩⟩
      have hS_le : S ≤ S.lambdaMax • (1 : Matrix (Fin p) (Fin p) ℝ) :=
        ((Matrix.isHermitian_iff_isSymm.mp hS_psd.1).lambdaMax_le_iff_le_smul_one S.lambdaMax).mp
          le_rfl
      have hq := (Matrix.le_iff.mp hS_le).dotProduct_mulVec_nonneg (dirVec e)
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, ← quadForm_def] at hq
      have hnorm : dotProduct (dirVec e) (dirVec e) ≤ (p : ℝ) := by
        cases e with
        | none => simp [dirVec, dotProduct]
        | some b =>
          have h1 : ∀ i : Fin p, dirVec (some b) i * dirVec (some b) i = 1 := fun i ↦ by
            by_cases hb : b i <;> simp [dirVec, hb]
          simp [dotProduct, h1]
      exact hq.trans (mul_le_mul_of_nonneg_left hnorm (Matrix.PosSemidef.lambdaMax_nonneg hS_psd))
  refine ProbabilityTheory.Kernel.HasSubgaussianMGF.of_rat ?_ ?_
  · intro t
    rw [condExpKernel_comp_trim hm]
    have hY_meas : Measurable[mΩ] (fun ω ↦ dotProduct (u_cur ω) (M.mulVec (w_step ω))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp (hu_meas.mono hm le_rfl)).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul ((measurable_pi_apply j).comp hw_meas))
    have hsum_int : Integrable (fun ω ↦ ∑ e : Option (Fin p → Bool), Real.exp (t * X e ω)) μ :=
      integrable_finsetSum Finset.univ fun e _ ↦ (hX_subg e).integrable_exp_mul t
    refine hsum_int.mono' (Real.continuous_exp.measurable.comp
        (measurable_const.mul hY_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨e, he⟩ := hu_dir ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      show u_cur ω ⬝ᵥ M.mulVec (w_step ω) = X e ω by simp [X, he]]
    exact Finset.single_le_sum (f := fun e' ↦ Real.exp (t * X e' ω))
      (fun e' _ ↦ (Real.exp_pos _).le) (Finset.mem_univ e)
  · intro q
    have hcond_e : ∀ e : Option (Fin p → Bool), ∀ᵐ ω' ∂(μ.trim hm),
        mgf (X e) (condExpKernel μ m ω') (q : ℝ) ≤ Real.exp ((c : ℝ) * (q : ℝ) ^ 2 / 2) :=
      fun e ↦ by
        have hind_e := indep_of_indep_of_le_left hind (hX_meas e).comap_le
        have hc_e := hasCondSubgaussianMGF_of_indep hm ((hX_meas e).mono hw_meas.comap_le le_rfl)
          hind_e (hX_subg e)
        filter_upwards [hc_e.mgf_le] with ω' hω'
        refine (hω' q).trans (Real.exp_le_exp.mpr ?_)
        have hce_le : ((Real.toNNReal (quadForm S (dirVec e)) : ℝ≥0) : ℝ) ≤ (c : ℝ) := by
          simp only [c, Real.coe_toNNReal']
          exact max_le (le_trans (hquad_le e) (le_max_left _ _)) (le_max_right _ _)
        gcongr
    filter_upwards [ae_all_iff.mpr hcond_e, ae_trim_condExpKernel_eq_of_measurable hm hu_meas] with
      ω' hmgf_ω' hu_ω'
    obtain ⟨e, he⟩ := hu_dir ω'
    have hae_YX : (fun ω ↦ dotProduct (u_cur ω) (M.mulVec (w_step ω))) =ᵐ[condExpKernel μ m ω']
        X e := by filter_upwards [hu_ω'] with ω hω; simp [X, ← hω, he]
    rw [mgf_congr hae_YX]; exact hmgf_ω' e

private lemma indep_comap_of_indepFun_iIndepFun {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSpace β]
    {H : ℕ} {u : ℕ → Ω → α} {ξ : ℕ → Ω → β}
    (hu_meas : ∀ t ≤ H, Measurable (u t)) (hξ_meas : ∀ t ≤ H, Measurable (ξ t))
    (hξ_indep : iIndepFun (fun t : Fin (H + 1) ↦ ξ t.1) μ)
    (huξ_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ ξ t.1 ω) μ)
    {k₀ j₀ : ℕ} (hj₀ : j₀ ≤ H) (hk₀ : k₀ ≤ j₀) :
    Indep (MeasurableSpace.comap (ξ j₀) inferInstance)
      (actionProcessSigma (H := H) u ⊔
        ⨆ (r : Fin (H + 1)) (_ : r.1 < k₀), MeasurableSpace.comap (ξ r.1) inferInstance) μ := by
  let r₀ : Fin (H + 1) := ⟨j₀, Nat.lt_succ_of_le hj₀⟩
  have hm_le_Ξ : ∀ r : Fin (H + 1),
      MeasurableSpace.comap (ξ r.1) inferInstance ≤ actionProcessSigma (H := H) ξ := fun r ↦
    Measurable.comap_le (measurable_comap_apply (fun ω (t : Fin (H + 1)) ↦ ξ t.1 ω) r)
  have hm₂ : (⨆ (r : Fin (H + 1)) (_ : r.1 < k₀), MeasurableSpace.comap (ξ r.1) inferInstance) ≤
      mΩ := iSup₂_le fun r _ ↦ (hξ_meas r.1 (Nat.le_of_lt_succ r.2)).comap_le
  have h123 : Indep (actionProcessSigma (H := H) u)
      ((⨆ (r : Fin (H + 1)) (_ : r.1 < k₀), MeasurableSpace.comap (ξ r.1) inferInstance) ⊔
        MeasurableSpace.comap (ξ j₀) inferInstance) μ :=
    indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp huξ_indep)
      (sup_le (iSup₂_le fun r _ ↦ hm_le_Ξ r) (hm_le_Ξ r₀))
  have hdisj : Disjoint {r : Fin (H + 1) | r.1 < k₀} ({r₀} : Set (Fin (H + 1))) :=
    Set.disjoint_left.mpr fun r hr hr0 ↦ by
      rw [Set.mem_singleton_iff] at hr0; subst hr0; dsimp [r₀] at hr; omega
  have h23_raw := indep_iSup_of_disjoint
    (fun r : Fin (H + 1) ↦ (hξ_meas r.1 (Nat.le_of_lt_succ r.2)).comap_le) hξ_indep.iIndep hdisj
  have h23_mid := indep_of_indep_of_le_right h23_raw
    (le_biSup (fun r : Fin (H + 1) ↦ MeasurableSpace.comap (ξ r.1) inferInstance)
      (Set.mem_singleton r₀))
  have h23 : Indep
      (⨆ (r : Fin (H + 1)) (_ : r.1 < k₀), MeasurableSpace.comap (ξ r.1) inferInstance)
      (MeasurableSpace.comap (ξ j₀) inferInstance) μ :=
    indep_of_indep_of_le_left h23_mid (iSup₂_le fun (r : Fin (H + 1)) (hr : r.1 < k₀) ↦
      le_biSup (fun r : Fin (H + 1) ↦ MeasurableSpace.comap (ξ r.1) inferInstance) hr)
  exact (indep_sup_of_indep_sup_right (actionProcessSigma_le hu_meas) hm₂
    (hξ_meas j₀ hj₀).comap_le h123 h23).symm

/-! ### 2. Self-Normalized Multiplier Bound for `ϵ_{2,1}` -/

private lemma eps21_selfNormalized_bad_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p L H : ℕ} (hLH : L ≤ H)
    {σz : ℝ≥0} {u : ℕ → Ω → Fin p → ℝ} {z : ℕ → Ω → ℝ} {δ4 : ℝ}
    (hδ4 : δ4 ∈ Set.Ioo (0 : ℝ) 1) (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hz_meas : ∀ t ≤ H, Measurable (z t))
    (hz_subg : ∀ t ≤ H, HasSubgaussianMGF (z t) (σz ^ 2) μ)
    (hz_indep : iIndepFun (fun t : Fin (H + 1) ↦ z t.1) μ)
    (huz_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ z t.1 ω) μ) :
    μ.real {ω | (σz : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω).det /
        (Real.sqrt (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ).det * δ4))) <
      ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω))⁻¹.mulVec
        (selfNormalizedSumVec (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s))
          (fun s ω' ↦ z (L + 1 + s) ω') (H - L) ω))‖} ≤ δ4 := by
  let ℱ := shiftedFiltration hu_meas hz_meas (L + 1)
  have hX_meas : ∀ s < H - L,
      Measurable[ℱ s] (fun ω ↦ covariateVec L (fun r ↦ u r ω) (L + 1 + s)) := fun s hs ↦
    (measurable_covariateVec_comap s hs).mono le_sup_left le_rfl
  have hη_meas : ∀ s < H - L, Measurable[ℱ (s + 1)] (fun ω ↦ z (L + 1 + s) ω) := fun s hs ↦ by
    let r₀ : Fin (H + 1) := ⟨L + 1 + s, by omega⟩
    exact (@Measurable.of_comap_le _ _ _ _ (z r₀.1) le_rfl).mono
      (le_trans (le_iSup₂_of_le r₀ (by dsimp [r₀]; omega) le_rfl) le_sup_right) le_rfl
  have hη_subg : ∀ s < H - L, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s)
      (fun ω ↦ z (L + 1 + s) ω) (σz ^ 2) μ := fun s hs ↦ by
    have hind := indep_comap_of_indepFun_iIndepFun hu_meas hz_meas hz_indep huz_indep
      (j₀ := L + 1 + s) (k₀ := L + 1 + s) (by omega) le_rfl
    exact hasCondSubgaussianMGF_of_indep (ℱ.le s) (hz_meas (L + 1 + s) (by omega)) hind
      (hz_subg (L + 1 + s) (by omega))
  exact abbasiYadkori_selfNormalized_bound_single Matrix.PosDef.one σz (H - L)
    hX_meas hη_meas hη_subg hδ4

/-- Existence of a `δ / 4`-measure bad event outside which the observation-noise multiplier
process `ϵ_{2,1}` satisfies its high-probability bound whenever persistence of excitation and
vertex exploration hold. -/
theorem eps21_badEvent_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {σz : ℝ≥0} {u : ℕ → Ω → Fin p → ℝ} {z : ℕ → Ω → ℝ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hz_meas : ∀ t ≤ H, Measurable (z t))
    (hz_subg : ∀ t ≤ H, HasSubgaussianMGF (z t) (σz ^ 2) μ)
    (hz_indep : iIndepFun (fun t : Fin (H + 1) ↦ z t.1) μ)
    (huz_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ z t.1 ω) μ)
    (hHL_four : (4 : ℝ) ≤ (H : ℝ) - (L : ℝ)) :
    ∃ Bad21 : Set Ω, μ.real Bad21 ≤ δ / 4 ∧
      ∀ ω, ω ∉ Bad21 → (∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p) →
        ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin →
        (gramUtil L H (fun s ↦ u s ω)).PosDef →
        ‖WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
          (∑ t ∈ Finset.Icc (L + 1) H, (z t ω) • covariateVec L (fun s ↦ u s ω) t))‖ ≤
          4 * (σz : ℝ) * Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
            Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) + Real.log (4 / δ)) /
            ((H : ℝ) - (L : ℝ))) := by
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  have hδ4 : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  refine ⟨_, eps21_selfNormalized_bad_le hLH hδ4 hu_meas hz_meas hz_subg hz_indep huz_indep, ?_⟩
  intro ω hnot hu_all hmin hpos
  simp only [Set.mem_ofPred_eq, not_lt] at hnot
  have hsum_eq : selfNormalizedSumVec (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s))
      (fun s ω' ↦ z (L + 1 + s) ω') (H - L) ω =
      ∑ t ∈ Finset.Icc (L + 1) H, (z t ω) • covariateVec L (fun s ↦ u s ω) t := by
    rw [selfNormalizedSumVec_def]
    exact sum_range_sub_eq_sum_Icc hLH fun t ↦ (z t ω) • covariateVec L (fun s ↦ u s ω) t
  rw [selfNormalizedGram_one_covariateVec hLH u ω, hsum_eq, Matrix.det_one, Real.sqrt_one,
    one_mul] at hnot
  have hred := deterministic_multiplier_reduction hp hL hHL_four
    (fun t ht ↦ hu_all ⟨t, by have := (Finset.mem_Icc.mp ht).2; omega⟩) hmin hpos hδ4 _ hnot
  rwa [one_div, inv_div] at hred

/-- High-probability bound on the observation-noise multiplier process `ϵ_{2,1}`: with
probability at least `1 - δ / 2`, `Ũ` is positive definite and
`‖Ũ⁻¹ ∑_{t=L+1}^H z_t ũ_t‖₂ ≤ 4 σ_z √((p^2 L log(p^2 L (H - L)) + log(4 / δ)) / (H - L))`. -/
theorem eps21_multiplier_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {σz : ℝ≥0} {u : ℕ → Ω → Fin p → ℝ} {z : ℕ → Ω → ℝ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ)
    (hu_indep : iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ)
    (hz_meas : ∀ t ≤ H, Measurable (z t))
    (hz_subg : ∀ t ≤ H, HasSubgaussianMGF (z t) (σz ^ 2) μ)
    (hz_indep : iIndepFun (fun t : Fin (H + 1) ↦ z t.1) μ)
    (huz_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ z t.1 ω) μ)
    (hHL_four : (4 : ℝ) ≤ (H : ℝ) - (L : ℝ))
    (hH_sample : peSampleComplexity p L 9 (δ / 4) ≤ (H : ℝ) - (L : ℝ)) :
    1 - δ / 2 ≤ μ.real {ω | (gramUtil L H (fun s ↦ u s ω)).PosDef ∧
      ‖WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
        (∑ t ∈ Finset.Icc (L + 1) H, (z t ω) • covariateVec L (fun s ↦ u s ω) t))‖ ≤
        4 * (σz : ℝ) * Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
          Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) + Real.log (4 / δ)) /
          ((H : ℝ) - (L : ℝ)))} := by
  have hδ4 : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  obtain ⟨Bad21, hBad21_le, hBad21⟩ :=
    eps21_badEvent_exists hp hL hδ hu_meas hz_meas hz_subg hz_indep huz_indep hHL_four
  refine measureReal_good_of_subset (fun ω hω ↦ ?_)
    (persistence_of_excitation_rademacher_bad_le hp hL hδ4 hu_meas hu_indep hu_law hH_sample)
    hBad21_le (ae_mem_vertexActions_bad_eq_zero hu_law)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
  rcases hnot with ⟨⟨hpe, hnot21⟩, hu_all⟩
  exact hω ⟨hpe.2, hBad21 ω hnot21 hu_all hpe.1 hpe.2⟩

/-! ### 3. Self-Normalized Multiplier Bound for `ϵ_{2,2}` -/

private lemma measurableSet_vertexActions (p : ℕ) : MeasurableSet (vertexActions p) := by
  have hrange : vertexActions p =
      Set.range (fun b : Fin p → Bool ↦ fun i ↦ if b i then 1 else -1) := by
    ext x; rw [mem_vertexSet_iff, Set.mem_range]; constructor
    · intro hx; refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
      rcases hx i with hm1 | h1
      · simp [hm1, show (-1 : ℝ) ≠ 1 by norm_num]
      · simp [h1]
    · rintro ⟨b, rfl⟩ i; by_cases hb : b i <;> simp [hb]
  rw [hrange]; exact (Set.finite_range _).measurableSet

private noncomputable def clampVertex (p : ℕ) (x : Fin p → ℝ) : Fin p → ℝ :=
  by classical exact if x ∈ vertexActions p then x else 0

private lemma measurable_clampVertex (p : ℕ) : Measurable (clampVertex p) := by
  classical
  change Measurable (fun x ↦ if x ∈ vertexActions p then x else 0)
  exact Measurable.ite (measurableSet_vertexActions p) measurable_id measurable_const

private lemma clampVertex_mem {p : ℕ} (x : Fin p → ℝ) :
    clampVertex p x ∈ vertexActions p ∪ {0} := by
  classical
  change (if x ∈ vertexActions p then x else 0) ∈ vertexActions p ∪ {0}
  split_ifs with hv
  · exact Or.inl hv
  · exact Or.inr rfl

private lemma clampVertex_eq_self {p : ℕ} {x : Fin p → ℝ} (hx : x ∈ vertexActions p) :
    clampVertex p x = x := by
  classical
  change (if x ∈ vertexActions p then x else 0) = x
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma noise_sum_eq_sum_range {n p L H : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) :
    (∑ t ∈ Finset.Icc (L + 1) H,
      (dotProduct (u t) ((noiseRowF A C L).mulVec (pastWindowVec L w t))) •
        covariateVec L u t) =
      ∑ k ∈ Finset.range L, ∑ t ∈ Finset.Icc (L + 1) H,
        (dotProduct (u t) ((C * (A ^ k)).mulVec (w (t - 1 - k)))) • covariateVec L u t := by
  have hdot : ∀ t, dotProduct (u t) ((noiseRowF A C L).mulVec (pastWindowVec L w t)) =
      ∑ k ∈ Finset.range L, dotProduct (u t) ((C * (A ^ k)).mulVec (w (t - 1 - k))) := fun t ↦ by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, noiseRowF_apply,
      pastWindowVec_apply, ← Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]
  simp_rw [hdot, Finset.sum_smul]
  exact Finset.sum_comm

private lemma eps22_single_k_bad_le {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H : ℕ} (hLH : L ≤ H)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {SigmaW : Matrix (Fin n) (Fin n) ℝ} {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {δ4L : ℝ} (hδ4L : δ4L ∈ Set.Ioo (0 : ℝ) 1) (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hw_meas : ∀ t ≤ H, Measurable (w t))
    (hw_subg : ∀ t ≤ H, HasSubgaussianCovProxy (w t) SigmaW μ)
    (hw_indep : iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ)
    (huw_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ)
    {k : ℕ} (hk : k < L) :
    let S_mat := (C * (A ^ k)) * SigmaW * (C * (A ^ k))ᵀ
    let Rk : ℝ≥0 := ⟨Real.sqrt (S_mat.lambdaMax * (p : ℝ)), Real.sqrt_nonneg _⟩
    μ.real {ω | (Rk : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω).det /
        (Real.sqrt (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ).det * δ4L))) <
      ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω))⁻¹.mulVec
        (selfNormalizedSumVec (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s))
          (fun s ω' ↦ dotProduct (clampVertex p (u (L + 1 + s) ω'))
            ((C * (A ^ k)).mulVec (w ((L - k) + s) ω'))) (H - L) ω))‖} ≤ δ4L := by
  intro S_mat Rk
  have hS_psd : S_mat.PosSemidef := by
    have hSigmaW_psd := ((hasSubgaussianCovProxy_def _ _ _).mp (hw_subg 0 (Nat.zero_le H))).1
    simpa only [S_mat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigmaW_psd.mul_mul_conjTranspose_same (C * (A ^ k))
  have hRk_sq : Rk ^ 2 = Real.toNNReal (S_mat.lambdaMax * (p : ℝ)) := by
    have hnn : 0 ≤ S_mat.lambdaMax * (p : ℝ) :=
      mul_nonneg (Matrix.PosSemidef.lambdaMax_nonneg hS_psd) (Nat.cast_nonneg p)
    ext; change (Real.sqrt (S_mat.lambdaMax * (p : ℝ))) ^ 2 = _
    rw [Real.sq_sqrt hnn, Real.coe_toNNReal _ hnn]
  let ℱk := shiftedFiltration hu_meas hw_meas (L - k)
  have hX_meas : ∀ s < H - L,
      Measurable[ℱk s] (fun ω ↦ covariateVec L (fun r ↦ u r ω) (L + 1 + s)) := fun s hs ↦
    (measurable_covariateVec_comap s hs).mono le_sup_left le_rfl
  have hu'_mU : ∀ s < H - L,
      Measurable[actionProcessSigma (H := H) u] (fun ω ↦ clampVertex p (u (L + 1 + s) ω)) :=
    fun s hs ↦ (measurable_clampVertex p).comp
      (measurable_comap_apply (fun ω (t : Fin (H + 1)) ↦ u t.1 ω) ⟨L + 1 + s, by omega⟩)
  have hη_meas : ∀ s < H - L, Measurable[ℱk (s + 1)] (fun ω ↦
      dotProduct (clampVertex p (u (L + 1 + s) ω)) ((C * (A ^ k)).mulVec (w ((L - k) + s) ω))) :=
    fun s hs ↦ by
      let r₀ : Fin (H + 1) := ⟨(L - k) + s, by omega⟩
      have hu'_f : Measurable[ℱk (s + 1)] (fun ω ↦ clampVertex p (u (L + 1 + s) ω)) :=
        (hu'_mU s hs).mono le_sup_left le_rfl
      have hw_f : Measurable[ℱk (s + 1)] (w r₀.1) :=
        (@Measurable.of_comap_le _ _ _ _ (w r₀.1) le_rfl).mono
          (le_trans (le_iSup₂_of_le r₀ (by dsimp [r₀]; omega) le_rfl) le_sup_right) le_rfl
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hu'_f).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul ((measurable_pi_apply j).comp hw_f))
  have hη_subg : ∀ s < H - L, ProbabilityTheory.HasCondSubgaussianMGF (ℱk s) (ℱk.le s)
      (fun ω ↦ dotProduct (clampVertex p (u (L + 1 + s) ω))
        ((C * (A ^ k)).mulVec (w ((L - k) + s) ω))) (Rk ^ 2) μ := fun s hs ↦ by
    have hind := indep_comap_of_indepFun_iIndepFun hu_meas hw_meas hw_indep huw_indep
      (j₀ := (L - k) + s) (k₀ := (L - k) + s) (by omega) le_rfl
    rw [hRk_sq]
    exact hasCondSubgaussianMGF_dotProduct_mulVec_of_vertex_or_zero (ℱk.le s)
      ((hu'_mU s hs).mono le_sup_left le_rfl) (fun ω ↦ clampVertex_mem _)
      (hw_meas ((L - k) + s) (by omega)) hind (hw_subg ((L - k) + s) (by omega)) (C * (A ^ k))
  exact abbasiYadkori_selfNormalized_bound_single Matrix.PosDef.one Rk (H - L)
    hX_meas hη_meas hη_subg hδ4L

/-- Existence of a `δ / 4`-measure bad event outside which the state-noise multiplier
process `ϵ_{2,2}` satisfies its high-probability bound whenever persistence of excitation and
vertex exploration hold. -/
theorem eps22_badEvent_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {SigmaW : Matrix (Fin n) (Fin n) ℝ} {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hw_meas : ∀ t ≤ H, Measurable (w t))
    (hw_subg : ∀ t ≤ H, HasSubgaussianCovProxy (w t) SigmaW μ)
    (hw_indep : iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ)
    (huw_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ)
    (hHL_four : (4 : ℝ) ≤ (H : ℝ) - (L : ℝ)) :
    ∃ Bad22 : Set Ω, μ.real Bad22 ≤ δ / 4 ∧
      ∀ ω, ω ∉ Bad22 → (∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p) →
        ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin →
        (gramUtil L H (fun s ↦ u s ω)).PosDef →
        ‖WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
          (∑ t ∈ Finset.Icc (L + 1) H,
            (dotProduct (u t ω)
              ((noiseRowF A C L).mulVec (pastWindowVec L (fun s ↦ w s ω) t))) •
              covariateVec L (fun s ↦ u s ω) t))‖ ≤
          4 * Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L * Real.sqrt
            (((p : ℝ) ^ 2 * (L : ℝ) *
              Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
              Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))) := by
  have hLH : L ≤ H := le_of_lt (Nat.cast_lt.mp (by linarith : (L : ℝ) < (H : ℝ)))
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hδ4L : δ / (4 * (L : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ.1 (by positivity), by rw [div_lt_one (by positivity)]; nlinarith [hδ.2]⟩
  let S_mat : ℕ → Matrix (Fin p) (Fin p) ℝ :=
    fun k ↦ (C * (A ^ k)) * SigmaW * (C * (A ^ k))ᵀ
  let Rk : ℕ → ℝ≥0 := fun k ↦ ⟨Real.sqrt ((S_mat k).lambdaMax * (p : ℝ)), Real.sqrt_nonneg _⟩
  let BadSN : ℕ → Set Ω := fun k ↦
    {ω | (Rk k : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω).det /
        (Real.sqrt (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ).det *
          (δ / (4 * (L : ℝ)))))) <
      ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram
        (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ)
        (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s)) (H - L) ω))⁻¹.mulVec
        (selfNormalizedSumVec (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s))
          (fun s ω' ↦ dotProduct (clampVertex p (u (L + 1 + s) ω'))
            ((C * (A ^ k)).mulVec (w ((L - k) + s) ω'))) (H - L) ω))‖}
  have hBadUnion_le : μ.real (⋃ k ∈ Finset.range L, BadSN k) ≤ δ / 4 := by
    have hbiUnion : ∀ s : Finset ℕ, μ.real (⋃ k ∈ s, BadSN k) ≤ ∑ k ∈ s, μ.real (BadSN k) := by
      intro s; induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    calc μ.real (⋃ k ∈ Finset.range L, BadSN k)
        ≤ ∑ k ∈ Finset.range L, μ.real (BadSN k) := hbiUnion (Finset.range L)
      _ ≤ ∑ _k ∈ Finset.range L, (δ / (4 * (L : ℝ))) := Finset.sum_le_sum fun k hk ↦
          eps22_single_k_bad_le hLH hδ4L hu_meas hw_meas hw_subg hw_indep huw_indep
            (Finset.mem_range.mp hk)
      _ = (L : ℝ) * (δ / (4 * (L : ℝ))) := by simp
      _ = δ / 4 := by field_simp
  refine ⟨⋃ k ∈ Finset.range L, BadSN k, hBadUnion_le, ?_⟩
  intro ω hnot hu_all hmin hpos
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, BadSN,
    Set.mem_ofPred_eq] at hnot
  let Sk := fun k ↦ ∑ t ∈ Finset.Icc (L + 1) H,
    (dotProduct (u t ω) ((C * (A ^ k)).mulVec (w (t - 1 - k) ω))) • covariateVec L (fun s ↦ u s ω) t
  have hk_bound : ∀ k ∈ Finset.range L,
      ‖WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec (Sk k))‖ ≤
        4 * (Rk k : ℝ) * Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
          Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
          Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))) := fun k hk ↦ by
    have hkL : k < L := Finset.mem_range.mp hk
    have hsn_k := not_lt.mp fun h ↦ hnot k ⟨hkL, h⟩
    have hsum_k : selfNormalizedSumVec (fun s ω' ↦ covariateVec L (fun r ↦ u r ω') (L + 1 + s))
        (fun s ω' ↦ dotProduct (clampVertex p (u (L + 1 + s) ω'))
          ((C * (A ^ k)).mulVec (w ((L - k) + s) ω'))) (H - L) ω = Sk k := by
      rw [selfNormalizedSumVec_def]
      refine Finset.sum_bij (fun s _ ↦ L + 1 + s)
        (fun s hs ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun t ht ↦ ⟨t - (L + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
          by have := Finset.mem_Icc.mp ht; omega⟩)
        (fun s hs ↦ ?_)
      have hs_lt : s < H - L := Finset.mem_range.mp hs
      rw [clampVertex_eq_self (hu_all ⟨L + 1 + s, by omega⟩),
        show (L + 1 + s) - 1 - k = (L - k) + s by omega]
    rw [selfNormalizedGram_one_covariateVec hLH u ω, hsum_k, Matrix.det_one, Real.sqrt_one,
      one_mul] at hsn_k
    have hred := deterministic_multiplier_reduction hp hL hHL_four
      (fun t ht ↦ hu_all ⟨t, by have := (Finset.mem_Icc.mp ht).2; omega⟩)
      hmin hpos hδ4L _ hsn_k
    rwa [one_div, inv_div] at hred
  have hsplit : WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
      (∑ t ∈ Finset.Icc (L + 1) H,
        (dotProduct (u t ω) ((noiseRowF A C L).mulVec (pastWindowVec L (fun s ↦ w s ω) t))) •
          covariateVec L (fun s ↦ u s ω) t)) =
      ∑ k ∈ Finset.range L, WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec (Sk k)) := by
    have hlin : (gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
        (∑ t ∈ Finset.Icc (L + 1) H,
          (dotProduct (u t ω) ((noiseRowF A C L).mulVec (pastWindowVec L (fun s ↦ w s ω) t))) •
            covariateVec L (fun s ↦ u s ω) t) =
        ∑ k ∈ Finset.range L, (gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec (Sk k) := by
      rw [noise_sum_eq_sum_range]
      exact map_sum (Matrix.mulVecLin (gramUtil L H (fun s ↦ u s ω))⁻¹) Sk (Finset.range L)
    ext i; simp [hlin, Finset.sum_apply]
  have hRk_eq : ∀ k, (Rk k : ℝ) = Real.sqrt (p : ℝ) *
      Real.sqrt ((C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ).lambdaMax) := fun k ↦ by
    change Real.sqrt ((S_mat k).lambdaMax * (p : ℝ)) = _
    rw [show S_mat k = C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ by
        simp only [S_mat, Matrix.transpose_mul, Matrix.mul_assoc],
      mul_comm, Real.sqrt_mul (Nat.cast_nonneg p)]
  refine (hsplit ▸ norm_sum_le _ _).trans ((Finset.sum_le_sum hk_bound).trans_eq ?_)
  simp_rw [hRk_eq]
  rw [noiseSpectralSum_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- High-probability bound on the state-noise multiplier process `ϵ_{2,2}`: with probability
at least `1 - δ / 2`, `Ũ` is positive definite and `‖Ũ⁻¹ ∑_{t=L+1}^H (u_tᵀ F w̄_{t-1}) ũ_t‖₂ ≤`
`4 √p Λ_w^{(L)} √((p^2 L log(p^2 L (H - L)) + log(4 L / δ)) / (H - L))`. -/
theorem eps22_multiplier_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {SigmaW : Matrix (Fin n) (Fin n) ℝ} {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ)
    (hu_indep : iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ)
    (hw_meas : ∀ t ≤ H, Measurable (w t))
    (hw_subg : ∀ t ≤ H, HasSubgaussianCovProxy (w t) SigmaW μ)
    (hw_indep : iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ)
    (huw_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ)
    (hHL_four : (4 : ℝ) ≤ (H : ℝ) - (L : ℝ))
    (hH_sample : peSampleComplexity p L 9 (δ / 4) ≤ (H : ℝ) - (L : ℝ)) :
    1 - δ / 2 ≤ μ.real {ω | (gramUtil L H (fun s ↦ u s ω)).PosDef ∧
      ‖WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
        (∑ t ∈ Finset.Icc (L + 1) H,
          (dotProduct (u t ω) ((noiseRowF A C L).mulVec (pastWindowVec L (fun s ↦ w s ω) t))) •
            covariateVec L (fun s ↦ u s ω) t))‖ ≤
        4 * Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L * Real.sqrt
          (((p : ℝ) ^ 2 * (L : ℝ) *
            Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
            Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ)))} := by
  have hδ4 : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  obtain ⟨Bad22, hBad22_le, hBad22⟩ :=
    eps22_badEvent_exists hp hL hδ hu_meas hw_meas hw_subg hw_indep huw_indep hHL_four
  refine measureReal_good_of_subset (fun ω hω ↦ ?_)
    (persistence_of_excitation_rademacher_bad_le hp hL hδ4 hu_meas hu_indep hu_law hH_sample)
    hBad22_le (ae_mem_vertexActions_bad_eq_zero hu_law)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
  rcases hnot with ⟨⟨hpe, hnot22⟩, hu_all⟩
  exact hω ⟨hpe.2, hBad22 ω hnot22 hu_all hpe.1 hpe.2⟩

end Papers.arxiv_2510_16208
