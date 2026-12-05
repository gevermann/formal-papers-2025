module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Nachmias, Yuval Peres, "Every
   recurrent network has a potential tending to infinity", arXiv:2502.17285,
   https://arxiv.org/abs/2502.17285, DOI: https://doi.org/10.5802/crmath.758. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17285.DoobTransform

/-!
# Escape of the Doob `h`-Process and Dipole-Mixture Path Convergence

Formalizes Claim 2.4 (`\label{lem:hProcessInfty}`) and Lemma 3.3 (`\label{lem:PathsConverge}`,
`\eqref{dipoledoob}`) of Asaf Nachmias and Yuval Peres, *Every recurrent network has a potential
tending to infinity* (`arXiv:2502.17285`).

## Main declarations

- `Papers.«arxiv-2502.17285».tendsto_prob_hProcess_gt`,
  `Papers.«arxiv-2502.17285».exists_step_le_prob_hInitialMeasure_ge`: Claim 2.4
  (`\label{lem:hProcessInfty}`) showing `ℙ^h_v(h(Y_ℓ) > M) → 1` as `ℓ → ∞`, and existence of a
  positive step `ℓ` with `1 / 2 ≤ ℙ^h_{μ_h}(2 * m ≤ h(Y_ℓ))`.
- `Papers.«arxiv-2502.17285».greenDensityMixture`,
  `Papers.«arxiv-2502.17285».cond_prob_prefix_eq_mul_greenDensity`,
  `Papers.«arxiv-2502.17285».tendsto_sum_sphere_mul_cond_prob_prefix`,
  `Papers.«arxiv-2502.17285».exists_step_le_liminf_sum_sphere_cond_prob_potential_ge`: Lemma 3.3
  (`\label{lem:PathsConverge}`) and its finite-path level-set consequence.

## Source correspondence

`PotentialKernel.tex`:
- `\label{lem:hProcessInfty}` (lines 381–389): `tendsto_prob_hProcess_gt`,
  `exists_step_le_prob_hInitialMeasure_ge`.
- `\label{lem:PathsConverge}` (lines 433–454): `greenDensityMixture`,
  `cond_prob_prefix_eq_mul_greenDensity`, `tendsto_sum_sphere_mul_cond_prob_prefix`,
  `exists_step_le_liminf_sum_sphere_cond_prob_potential_ge`.
-/

public section

namespace Papers.arxiv_2502_17285

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Divergence of the `h`-process along potentials (Claim 2.4) -/

section DoobProcessInfty

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- **Claim 2.4 (`\label{lem:hProcessInfty}`)**: on a recurrent connected locally finite network,
for any potential `h`, starting state `v ∈ posSupport h`, and level `0 < M`,
`ℙ^h_v(M < h(Y_ℓ)) → 1` as `ℓ → ∞`. -/
theorem tendsto_prob_hProcess_gt {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hh : IsNetworkPotential c o h) (v : posSupport h) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun ℓ : ℕ ↦ (markovChainLaw (Measure.dirac v) (hProcessKernel c h)).real
      {ω : ℕ → posSupport h | M < h (ω ℓ).1}) atTop (nhds 1) := by
  classical
  have hv_ne_o : v.1 ≠ o := fun hvo ↦ root_notMem_posSupport hh (hvo ▸ v.2)
  have : Nontrivial V := ⟨⟨v.1, o, hv_ne_o⟩⟩
  have _ := hc.isIrreducible_infConductanceKernel hconn
  let Ph := markovChainLaw (Measure.dirac v) (hProcessKernel c h)
  let Pv := markovChainLaw (Measure.dirac v.1) (infConductanceKernel c)
  have hle_bound : ∀ ℓ : ℕ, Ph.real {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M} ≤
      (M / h v.1) *
        Pv.real {ω : ℕ → V | (ℓ : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω} := by
    intro ℓ
    let Bℓ : Finset (posSupport h) :=
      ((finite_setOf_dist_le hconn v.1 ℓ).toFinset.filter (fun y ↦ h y ≤ M)).subtype
        (· ∈ posSupport h)
    have hae_B : ({ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M} : Set (ℕ → posSupport h)) =ᵐ[Ph]
        ⋃ y ∈ Bℓ, {ω : ℕ → posSupport h | ω ℓ = y} := by
      have hstep_ae : ∀ i : Fin ℓ, ∀ᵐ ω ∂Ph, G.Adj (ω i.1).1 (ω (i.1 + 1)).1 := fun i ↦ by
        have hbad : MeasurableSet {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1} :=
          {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1}.to_countable.measurableSet
        rw [ae_iff]
        change Ph ((fun ω : ℕ → posSupport h ↦ (ω i.1, ω (i.1 + 1))) ⁻¹'
          {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1}) = 0
        rw [← Measure.map_apply ((measurable_pi_apply i.1).prodMk (measurable_pi_apply (i.1 + 1)))
            hbad,
          markovChainLaw_map_pair_succ (Measure.dirac v) (hProcessKernel c h) i.1,
          Measure.compProd_apply hbad,
          lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
        refine Eventually.of_forall fun u ↦ ?_
        simp only [Pi.zero_apply]; change hProcessKernel c h u {z | ¬ G.Adj u.1 z.1} = 0
        rw [← Measure.sum_smul_dirac (hProcessKernel c h u), Measure.sum_apply_of_countable]
        refine tsum_eq_zero_iff.mpr fun z ↦ ?_
        rw [smul_apply, smul_eq_mul,
          Measure.dirac_apply' z {w : posSupport h | ¬ G.Adj u.1 w.1}.to_countable.measurableSet]
        by_cases hadj : G.Adj u.1 z.1
        · simp [hadj]
        · rw [hProcessKernel_apply_eq_zero_of_not_adj hconn hc hh hadj]; simp
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (hProcessKernel c h) v,
        ae_all_iff.mpr hstep_ae] with ω hω0 hall
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hleM ↦ ?_, fun ⟨y, hyB, hy⟩ ↦ ?_⟩
      · have hdist : ∀ j ≤ ℓ, G.dist v.1 (ω j).1 ≤ j := fun j hjℓ ↦ by
          induction j with
          | zero => simp [hω0]
          | succ m ih =>
            have h1 : G.dist (ω m).1 (ω (m + 1)).1 = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr (hall ⟨m, by omega⟩)
            have htri : G.dist v.1 (ω (m + 1)).1 ≤
                G.dist v.1 (ω m).1 + G.dist (ω m).1 (ω (m + 1)).1 := hconn.dist_triangle
            have hle := ih (Nat.le_of_succ_le hjℓ)
            linarith
        refine ⟨ω ℓ, Finset.mem_subtype.mpr (Finset.mem_filter.mpr
          ⟨(finite_setOf_dist_le hconn v.1 ℓ).mem_toFinset.mpr (hdist ℓ le_rfl), hleM⟩), rfl⟩
      · rw [hy]; exact (Finset.mem_filter.mp (Finset.mem_subtype.mp hyB)).2
    have hdisj : Pairwise (Function.onFun Disjoint fun y : posSupport h ↦
        {ω : ℕ → posSupport h | ω ℓ = y}) := fun y₁ y₂ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [measureReal_congr hae_B, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne)
      (fun y _ ↦ (measurableSet_singleton y).preimage (measurable_pi_apply ℓ))]
    have hv_pos : 0 < h v.1 := mem_posSupport.mp v.2
    have hterm_le : ∀ y ∈ Bℓ, Ph.real {ω : ℕ → posSupport h | ω ℓ = y} ≤
        (M / h v.1) * Pv.real {ω : ℕ → V | ω ℓ = y.1 ∧
          (ℓ : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω} := fun y hyB ↦ by
      rw [prob_hProcess_eq_killedEvent_mul_div hconn hc hh v y ℓ, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Finset.mem_filter.mp (Finset.mem_subtype.mp hyB)).2 hv_pos.le)
        measureReal_nonneg
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM.le hv_pos.le)
    rw [← Finset.sum_image (f := fun z : V ↦ Pv.real {ω : ℕ → V | ω ℓ = z ∧
        (ℓ : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω}) (g := Subtype.val)
      Subtype.val_injective.injOn]
    have hdisjV : Pairwise (Function.onFun Disjoint fun z : V ↦
        {ω : ℕ → V | ω ℓ = z ∧ (ℓ : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω}) :=
      fun z₁ z₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hdisjV hne) (fun z _ ↦
      ((measurableSet_singleton z).preimage (measurable_pi_apply ℓ)).inter
        (Filtration.le _ ℓ _ ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
          (measurableSet_singleton o)).measurableSet_gt ℓ)))]
    exact measureReal_mono fun _ hω ↦ let ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hω; h.2
  have htend_hit : Tendsto
      (fun ℓ : ℕ ↦ Pv.real {ω : ℕ → V | (ℓ : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω})
      atTop (nhds 0) := by
    let E : ℕ → Set (ℕ → V) := fun ℓ ↦
      {ω : ℕ → V | (ℓ : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω}
    have hanti : Antitone E := fun m n hmn _ hω ↦
      (WithTop.coe_le_coe.mpr hmn).trans_lt hω
    have hmeas : ∀ ℓ, MeasurableSet (E ℓ) := fun ℓ ↦
      Filtration.le _ ℓ _ ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton o)).measurableSet_gt ℓ)
    have hinter_null : Pv (⋂ ℓ : ℕ, E ℓ) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.mp (hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac v.1) o))
      change ¬ hittingAfter (fun n ω ↦ ω n) {o} 0 ω ≠ ⊤
      rw [not_not]
      by_contra hne
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      have hk_mem := Set.mem_iInter.mp hω k
      simp only [E, Set.mem_ofPred_eq, ← hk] at hk_mem
      exact lt_irrefl _ hk_mem
    have hlim := tendsto_measure_iInter_atTop (μ := Pv)
      (fun ℓ ↦ (hmeas ℓ).nullMeasurableSet) hanti ⟨0, measure_ne_top Pv (E 0)⟩
    rw [hinter_null] at hlim
    have hlim' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    exact hlim'
  have htend_le : Tendsto (fun ℓ : ℕ ↦ Ph.real {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M})
      atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) hle_bound
      (by simpa using htend_hit.const_mul (M / h v.1))
  have hcomp : ∀ ℓ : ℕ, Ph.real {ω : ℕ → posSupport h | M < h (ω ℓ).1} =
      1 - Ph.real {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M} := fun ℓ ↦ by
    have hmeas_le : MeasurableSet {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M} :=
      ((measurableSet_Iic (a := M)).preimage
        (measurable_of_countable fun u : posSupport h ↦ h u.1)).preimage (measurable_pi_apply ℓ)
    have hset_eq : {ω : ℕ → posSupport h | M < h (ω ℓ).1} =
        {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hadd := measureReal_add_measureReal_compl (μ := Ph) hmeas_le
    have huniv : Ph.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hset_eq]; linarith
  change Tendsto (fun ℓ : ℕ ↦ Ph.real {ω : ℕ → posSupport h | M < h (ω ℓ).1}) atTop (nhds 1)
  have hcomp_fun : (fun ℓ : ℕ ↦ Ph.real {ω : ℕ → posSupport h | M < h (ω ℓ).1}) =
      fun ℓ : ℕ ↦ 1 - Ph.real {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M} := funext hcomp
  rw [hcomp_fun]
  have hsub : Tendsto (fun ℓ : ℕ ↦ 1 - Ph.real {ω : ℕ → posSupport h | h (ω ℓ).1 ≤ M})
      atTop (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub htend_le
  rwa [sub_zero] at hsub

/-- Under `ℙ^h_{μ_h}`, for every `m > 0` there exists a step `ℓ : ℕ` (`0 < ℓ`) at which
`1 / 2 ≤ ℙ^h_{μ_h}(2 * m ≤ h(Y_ℓ))`. -/
theorem exists_step_le_prob_hInitialMeasure_ge {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hh : IsNetworkPotential c o h) {m : ℝ} (hm : 0 < m) :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      (1 / 2 : ℝ) ≤ (markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real
        {ω : ℕ → posSupport h | 2 * m ≤ h (ω ℓ).1} := by
  classical
  have _ := isProbabilityMeasure_hInitialMeasure hc hh
  let S : Finset (posSupport h) := (G.neighborFinset o).subtype (· ∈ posSupport h)
  have hmu_sum : (∑ v ∈ S, (hInitialMeasure c o h).real {v}) = 1 := by
    simp_rw [hInitialMeasure_real_singleton hh.nonneg]
    rw [sum_subtype_posSupport h (G.neighborFinset o) (fun z ↦ (c o z : ℝ) * h z)
        fun z _ hz ↦ by
          rw [mem_posSupport] at hz
          have hx0 : h z = 0 := le_antisymm (not_lt.mp hz) (hh.nonneg z)
          simp [hx0],
      hh.sum_neighborFinset_root hc]
  have hdisint : ∀ (ℓ : ℕ) (E : Set (ℕ → posSupport h)), MeasurableSet E →
      (markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real E =
        ∑ v ∈ S, (hInitialMeasure c o h).real {v} *
          (markovChainLaw (Measure.dirac v) (hProcessKernel c h)).real E := by
    intro _ E hE
    rw [Measure.real, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE (hProcessKernel c h).markovChainKernel.aemeasurable,
      lintegral_countable']
    have hsupp : Function.support (fun v : posSupport h ↦
          hInitialMeasure c o h {v} * (hProcessKernel c h).markovChainKernel v E) ⊆
        (S : Set (posSupport h)) := fun v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_subtype]
      by_contra hnot
      refine hv (mul_eq_zero.mpr (Or.inl ?_))
      rw [hInitialMeasure_apply_singleton,
        hc.eq_zero_iff.mpr (mt (G.mem_neighborFinset o v.1).mpr hnot)]
      simp
    rw [tsum_eq_sum (s := S) fun v hv ↦ by
      by_contra hne
      exact hv (Finset.mem_coe.mp (hsupp fun h0 ↦
        hne (mul_comm (hInitialMeasure c o h {v}) _ ▸ h0)))]
    rw [ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hdir : (hProcessKernel c h).markovChainKernel v =
        markovChainLaw (Measure.dirac v) (hProcessKernel c h) := by
      rw [Measure.markovChainLaw_eq_comp,
        Measure.dirac_bind (hProcessKernel c h).markovChainKernel.measurable]
    rw [ENNReal.toReal_mul, hdir, ← Measure.real, ← Measure.real, mul_comm]
  have htend_sum : ∀ (T : Finset (posSupport h)) (f : posSupport h → ℕ → ℝ)
      (a : posSupport h → ℝ),
      (∀ v ∈ T, Tendsto (f v) atTop (nhds (a v))) →
      Tendsto (fun ℓ : ℕ ↦ ∑ v ∈ T, f v ℓ) atTop (nhds (∑ v ∈ T, a v)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert x T hx ih =>
      intro f a hf
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x T)).add
        (ih f a fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))
  have htend_gt : Tendsto (fun ℓ : ℕ ↦
      (markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real
        {ω : ℕ → posSupport h | 2 * m < h (ω ℓ).1}) atTop (nhds 1) := by
    have heq : (fun ℓ : ℕ ↦ (markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real
          {ω : ℕ → posSupport h | 2 * m < h (ω ℓ).1}) =
        fun ℓ : ℕ ↦ ∑ v ∈ S, (hInitialMeasure c o h).real {v} *
          (markovChainLaw (Measure.dirac v) (hProcessKernel c h)).real
            {ω : ℕ → posSupport h | 2 * m < h (ω ℓ).1} := funext fun ℓ ↦ by
      refine hdisint ℓ _ ?_
      exact ((measurableSet_Ioi (a := 2 * m)).preimage
        (measurable_of_countable fun u : posSupport h ↦ h u.1)).preimage (measurable_pi_apply ℓ)
    have h1 : (1 : ℝ) = ∑ v ∈ S, (hInitialMeasure c o h).real {v} * 1 := by simp [hmu_sum]
    rw [heq, h1]
    have h2m : 0 < 2 * m := by positivity
    exact htend_sum S _ _ fun v _ ↦
      (tendsto_prob_hProcess_gt hconn hc hrec hh v h2m).const_mul
        ((hInitialMeasure c o h).real {v})
  have hev : ∀ᶠ ℓ : ℕ in atTop,
      (1 / 2 : ℝ) < (markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real
        {ω : ℕ → posSupport h | 2 * m < h (ω ℓ).1} :=
    (tendsto_order.mp htend_gt).1 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N + 1, Nat.succ_pos N, (hN (N + 1) (Nat.le_succ N)).le.trans (measureReal_mono ?_)⟩
  intro _ hlt
  simp only [Set.mem_ofPred_eq] at hlt ⊢
  exact le_of_lt hlt

end DoobProcessInfty

/-! ### Dipole mixtures and conditioned path convergence (`\label{lem:PathsConverge}`) -/

section DipoleMixtureAndPathsConverge

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Dipole mixture `g_o(x, η) = ∑_{v ∈ S} η(v) * g_o(x, v)` against weights `η` on a finite set
`S : Finset V`. -/
noncomputable def greenDensityMixture (c : V → V → ℝ≥0) (o : V) (S : Finset V) (η : V → ℝ)
    (x : V) : ℝ :=
  ∑ v ∈ S, η v * greenDensity c o x v

theorem greenDensityMixture_def (c : V → V → ℝ≥0) (o : V) (S : Finset V) (η : V → ℝ) (x : V) :
    greenDensityMixture c o S η x = ∑ v ∈ S, η v * greenDensity c o x v := by rfl

omit [Countable V] [MeasurableSingletonClass V] in
private lemma markovChainLaw_real_inter_shift_of_eval {κ : Kernel V V} [IsMarkovKernel κ]
    (x y : V) (k : ℕ) {H : Set (ℕ → V)} (hH : MeasurableSet[Filtration.piLE k] H)
    (hy : ∀ ω ∈ H, ω k = y) {B : Set (ℕ → V)} (hB : MeasurableSet B) :
    (markovChainLaw (Measure.dirac x) κ).real (H ∩ (shift V)^[k] ⁻¹' B) =
      (markovChainLaw (Measure.dirac x) κ).real H *
        (markovChainLaw (Measure.dirac y) κ).real B := by
  have hH_amb : MeasurableSet H := Filtration.le _ k _ hH
  rw [Filtration.piLE_eq_comap_prefix] at hH; obtain ⟨A, hA, rfl⟩ := hH
  set P := markovChainLaw (Measure.dirac x) κ
  set H' : Set (ℕ → V) := (fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' A
  have hmap_y : (P.restrict H').map (fun ω ↦ ω k) = P H' • Measure.dirac y := by
    rw [Measure.map_congr (ae_restrict_of_forall_mem hH_amb hy), Measure.map_const,
      Measure.restrict_apply_univ]
  rw [Measure.real, Measure.real, Measure.real, Set.inter_comm,
    ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate k)),
    ← Measure.map_apply (measurable_shift_iterate k) hB,
    Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ k hA, hmap_y,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_smul _ _ κ.markovChainKernel.measurable.aemeasurable,
    ← Measure.markovChainLaw_eq_comp, smul_apply, smul_eq_mul, ENNReal.toReal_mul]

variable {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- **Equation `\eqref{dipoledoob}`**: on a recurrent connected locally finite network, for any
path `δ : Fin (k + 1) → V` (`1 ≤ k`) starting at `δ 0 = o`, avoiding `o` after time `0`, and
avoiding `v`,
`ℙ_o(X_0 = δ_0, ..., X_k = δ_k | τ_v < τ_o^+) =
  c_o * ℙ_o(X_0 = δ_0, ..., X_k = δ_k) * g_o(δ_k, v)`. -/
theorem cond_prob_prefix_eq_mul_greenDensity {o v : V} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    {k : ℕ} (hk : 1 ≤ k) (δ : Fin (k + 1) → V) (h0 : δ 0 = o)
    (havoid_o : ∀ i : Fin (k + 1), 0 < i.1 → δ i ≠ o) (havoid_v : ∀ i : Fin (k + 1), δ i ≠ v) :
    (cond (markovChainLaw (Measure.dirac o) (infConductanceKernel c))
      {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
        hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
      {ω : ℕ → V | ∀ i : Fin (k + 1), ω i.1 = δ i} =
      infVertexConductance c o *
        (markovChainLaw (Measure.dirac o) (infConductanceKernel c)).real
          {ω : ℕ → V | ∀ i : Fin (k + 1), ω i.1 = δ i} *
        greenDensity c o (δ (Fin.last k)) v := by
  have hvo : v ≠ o := fun hvo ↦ havoid_v 0 (h0.trans hvo.symm)
  have : Nontrivial V := ⟨⟨v, o, hvo⟩⟩
  let Po := markovChainLaw (Measure.dirac o) (infConductanceKernel c)
  let C : Set (ℕ → V) := {ω | ∀ i : Fin (k + 1), ω i.1 = δ i}
  let Ev : Set (ℕ → V) :=
    {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω}
  let B : Set (ℕ → V) :=
    {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω}
  have hC_piLE : MeasurableSet[Filtration.piLE k] C := by
    have heq : C = ⋂ i : Fin (k + 1), (fun ω : ℕ → V ↦ ω i.1) ⁻¹' {δ i} := by ext ω; simp [C]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ Filtration.piLE.mono (Nat.lt_succ_iff.mp i.2) _
      (Filtration.adapted_piLE i.1 (measurableSet_singleton (δ i)))
  have hEv_meas : MeasurableSet Ev := measurableSet_lt
    ((Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton v)).measurable')
    ((Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton o)).measurable')
  have hB_meas : MeasurableSet B := measurableSet_lt
    ((Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton v)).measurable')
    ((Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton o)).measurable')
  have hinter : Ev ∩ C = C ∩ (shift V)^[k] ⁻¹' B := by
    ext ω; simp only [Ev, C, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    refine ⟨fun ⟨hlt, hC⟩ ↦ ⟨hC, ?_⟩, fun ⟨hC, hshift⟩ ↦ ⟨?_, hC⟩⟩
    · have hne_v : hittingAfter (fun t ω ↦ ω t) {v} 0 ω ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_v
      have hωm : ω m = v := by have := hittingAfter_mem_set_of_ne_top hne_v; rwa [← hm] at this
      have hkm : k ≤ m := by
        by_contra hlt_k
        have := hC ⟨m, by omega⟩; exact havoid_v ⟨m, by omega⟩ (this.symm.trans hωm)
      have hv_sh : ((shift V)^[k] ω) (m - k) ∈ ({v} : Set V) := by
        rw [Set.mem_singleton_iff, shift_iterate_apply, Nat.sub_add_cancel hkm]; exact hωm
      refine lt_of_le_of_lt
        (hittingAfter_le_of_mem (u := fun t (η : ℕ → V) ↦ η t) (Nat.zero_le _) hv_sh) ?_
      rw [lt_iff_not_ge, hittingAfter_le_iff]
      rintro ⟨j, ⟨_, hjm⟩, hjo⟩; rw [Set.mem_singleton_iff, shift_iterate_apply] at hjo
      have hjk_pos : 1 ≤ j + k := by omega
      have hle_o : hittingAfter (fun t ω ↦ ω t) {o} 1 ω ≤ ((j + k : ℕ) : WithTop ℕ) := by
        rw [Nat.cast_withTop]; exact hittingAfter_le_of_mem hjk_pos hjo
      have hlt' := hlt.trans_le hle_o
      rw [← hm] at hlt'
      have hlt_nat : m < j + k := WithTop.coe_lt_coe.mp hlt'
      omega
    · have hne_v : hittingAfter (fun t (η : ℕ → V) ↦ η t) {v} 0 ((shift V)^[k] ω) ≠ ⊤ :=
        ne_top_of_lt hshift
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_v
      have hωm : ω (m + k) = v := by
        have := hittingAfter_mem_set_of_ne_top hne_v
        rw [← hm, shift_iterate_apply] at this
        exact this
      refine lt_of_le_of_lt (hittingAfter_le_of_mem (Nat.zero_le _) hωm) ?_
      rw [lt_iff_not_ge, hittingAfter_le_iff]
      rintro ⟨j, ⟨hj1, hjmk⟩, hjo⟩
      rcases le_or_gt j k with hjk | hkj
      · exact havoid_o ⟨j, Nat.lt_succ_of_le hjk⟩ hj1
          ((hC ⟨j, Nat.lt_succ_of_le hjk⟩).symm.trans hjo)
      · have ho_sh : ((shift V)^[k] ω) (j - k) ∈ ({o} : Set V) := by
          rw [Set.mem_singleton_iff, shift_iterate_apply, Nat.sub_add_cancel hkj.le]; exact hjo
        have hle_o : hittingAfter (fun t (η : ℕ → V) ↦ η t) {o} 0 ((shift V)^[k] ω) ≤
            ((j - k : ℕ) : WithTop ℕ) := by
          rw [Nat.cast_withTop]; exact hittingAfter_le_of_mem (Nat.zero_le _) ho_sh
        have hlt' := hshift.trans_le hle_o
        rw [← hm] at hlt'
        have hlt_nat : m < j - k := WithTop.coe_lt_coe.mp hlt'
        omega
  have hcond_eq : (cond Po Ev).real C = (Po.real C *
      (markovChainLaw (Measure.dirac (δ (Fin.last k))) (infConductanceKernel c)).real B) /
      Po.real Ev := by
    rw [measureReal_def, cond_apply hEv_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← Measure.real, ← Measure.real, hinter,
      markovChainLaw_real_inter_shift_of_eval o (δ (Fin.last k)) k hC_piLE
        (fun _ hC ↦ by simpa [Fin.val_last] using hC (Fin.last k)) hB_meas,
      inv_mul_eq_div]
  have hg_diag_pos := pos_greenDensity_self hconn hc hvo
  have hEv_pos := pos_prob_hit_before_posReturn hconn hc hvo
  have hB_eq : (markovChainLaw (Measure.dirac (δ (Fin.last k))) (infConductanceKernel c)).real B =
      greenDensity c o (δ (Fin.last k)) v / greenDensity c o v v := by
    rw [greenDensity_eq_prob_hit_before_mul_diag hconn hc o (δ (Fin.last k)) v,
      mul_div_cancel_right₀ _ hg_diag_pos.ne']
  have hEv_inv :=
    infVertexConductance_mul_prob_hit_before_posReturn_eq_inv_greenDensity hconn hc hrec hvo
  calc (cond Po Ev).real C
      = Po.real C * (greenDensity c o (δ (Fin.last k)) v / greenDensity c o v v) / Po.real Ev := by
          rw [hcond_eq, hB_eq]
    _ = Po.real C * greenDensity c o (δ (Fin.last k)) v *
          (greenDensity c o v v)⁻¹ * (Po.real Ev)⁻¹ := by ring
    _ = Po.real C * greenDensity c o (δ (Fin.last k)) v *
          (infVertexConductance c o * Po.real Ev) * (Po.real Ev)⁻¹ := by rw [← hEv_inv]
    _ = (Po.real C * greenDensity c o (δ (Fin.last k)) v *
          infVertexConductance c o) * Po.real Ev / Po.real Ev := by ring
    _ = infVertexConductance c o * Po.real C * greenDensity c o (δ (Fin.last k)) v := by
          rw [mul_div_cancel_right₀ _ hEv_pos.ne']; ring

/-- **Lemma 3.3 (`\label{lem:PathsConverge}`)**: if `r n → ∞`, `η n` are weights on
`sphere G o (r n)`, and `greenDensityMixture c o (sphere G o (r n)) (η n)` converges pointwise
to a potential `h`, then for any finite path `γ : Fin (k + 1) → posSupport h` starting at a
neighbor of `o`,
`∑_{v ∈ ∂B(o, r n)} η n v * ℙ_o(o γ | τ_v < τ_o^+) → ℙ^h_{μ_h}(γ)` as `n → ∞`. -/
theorem tendsto_sum_sphere_mul_cond_prob_prefix {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hh : IsNetworkPotential c o h) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {η : ℕ → V → ℝ}
    (hmix : ∀ x : V, Tendsto (fun n ↦ greenDensityMixture c o
      (finite_sphere hconn o (r n)).toFinset (η n) x) atTop (nhds (h x)))
    (k : ℕ) (γ : Fin (k + 1) → posSupport h) (hadj0 : G.Adj o (γ 0).1)
    (hadj : ∀ i : Fin k, G.Adj (γ i.castSucc).1 (γ i.succ).1) :
    Tendsto (fun n ↦ ∑ v ∈ (finite_sphere hconn o (r n)).toFinset,
      η n v * (cond (markovChainLaw (Measure.dirac o) (infConductanceKernel c))
        {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
          hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
        {ω : ℕ → V | ∀ i : Fin (k + 2),
          ω i.1 = Fin.cons (α := fun _ ↦ V) o (fun j ↦ (γ j).1) i})
      atTop
      (nhds ((markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real
        {ω : ℕ → posSupport h | ∀ i : Fin (k + 1), ω i.1 = γ i})) := by
  let δ : Fin (k + 2) → V := Fin.cons (α := fun _ ↦ V) o (fun j ↦ (γ j).1)
  have hδ0 : δ 0 = o := Fin.cons_zero _ _
  have hδ_avoid_o : ∀ i : Fin (k + 2), 0 < i.1 → δ i ≠ o := fun i hi0 ↦ by
    obtain ⟨m, hm⟩ := i
    cases m with
    | zero => simp at hi0
    | succ j =>
      change (γ ⟨j, Nat.lt_of_succ_lt_succ hm⟩).1 ≠ o
      exact fun hjo ↦ root_notMem_posSupport hh (hjo ▸ (γ ⟨j, _⟩).2)
  have hδ_dist : ∀ i : Fin (k + 2), G.dist o (δ i) ≤ k + 1 := fun i ↦ by
    obtain ⟨m, hm⟩ := i
    have hstep : ∀ (j : ℕ) (hj : j < k + 2), G.dist o (δ ⟨j, hj⟩) ≤ j := fun j ↦ by
      induction j with
      | zero => intro _; simp [δ]
      | succ m ih =>
        intro hm1
        have hprev := ih (Nat.lt_of_succ_lt hm1)
        have hadj_m : G.Adj (δ ⟨m, Nat.lt_of_succ_lt hm1⟩) (δ ⟨m + 1, hm1⟩) := by
          cases m with
          | zero => exact hadj0
          | succ j => exact hadj ⟨j, by omega⟩
        have h1 : G.dist (δ ⟨m, Nat.lt_of_succ_lt hm1⟩) (δ ⟨m + 1, hm1⟩) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj_m
        have htri : G.dist o (δ ⟨m + 1, hm1⟩) ≤
            G.dist o (δ ⟨m, Nat.lt_of_succ_lt hm1⟩) +
              G.dist (δ ⟨m, Nat.lt_of_succ_lt hm1⟩) (δ ⟨m + 1, hm1⟩) := hconn.dist_triangle
        linarith
    exact (hstep m hm).trans (Nat.lt_succ_iff.mp hm)
  let Po := markovChainLaw (Measure.dirac o) (infConductanceKernel c)
  let C : Set (ℕ → V) := {ω | ∀ i : Fin (k + 2), ω i.1 = δ i}
  have hev_eq : ∀ᶠ n in atTop,
      (∑ v ∈ (finite_sphere hconn o (r n)).toFinset,
        η n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
          hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real C) =
      infVertexConductance c o * Po.real C *
        greenDensityMixture c o (finite_sphere hconn o (r n)).toFinset (η n)
          (γ (Fin.last k)).1 := by
    filter_upwards [(tendsto_atTop.mp hr) (k + 2)] with n hrn
    rw [greenDensityMixture_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvS ↦ ?_
    have hdv : G.dist o v = r n := mem_sphere.mp ((finite_sphere hconn o (r n)).mem_toFinset.mp hvS)
    have havoid_v : ∀ i : Fin (k + 2), δ i ≠ v := fun i hiv ↦ by
      have := hδ_dist i; rw [hiv, hdv] at this; omega
    rw [cond_prob_prefix_eq_mul_greenDensity hconn hc hrec (Nat.succ_pos k) δ hδ0
      hδ_avoid_o havoid_v]
    have hlast : δ (Fin.last (k + 1)) = (γ (Fin.last k)).1 := rfl
    rw [hlast]; ring
  rw [markovChainLaw_hInitialMeasure_cylinder_eq hconn hc hh k γ hadj0]
  refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
  exact (hmix (γ (Fin.last k)).1).const_mul (infVertexConductance c o * Po.real C)

/-- Finite-path level-set consequence of Lemma 3.3 (`\label{lem:PathsConverge}`, Section 3.2):
under the hypotheses of Lemma 3.3, for every `m > 0` there exists `ℓ ≥ 1` such that
`1 / 2 ≤ liminf_{n → ∞} ∑_{v ∈ ∂B(o, r n)} η n v * ℙ_o(2 * m ≤ h(X_ℓ) | τ_v < τ_o^+)`. -/
theorem exists_step_le_liminf_sum_sphere_cond_prob_potential_ge {o : V} {h : V → ℝ}
    (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hrec : (infConductanceKernel c).IsRecurrent o) (hh : IsNetworkPotential c o h)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {η : ℕ → V → ℝ}
    (hmix : ∀ x : V, Tendsto (fun n ↦ greenDensityMixture c o
      (finite_sphere hconn o (r n)).toFinset (η n) x) atTop (nhds (h x)))
    {m : ℝ} (hm : 0 < m) :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      (1 / 2 : ℝ) ≤ liminf (fun n ↦ ∑ v ∈ (finite_sphere hconn o (r n)).toFinset,
        η n v * (cond (markovChainLaw (Measure.dirac o) (infConductanceKernel c))
          {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
            hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
          {ω : ℕ → V | 2 * m ≤ h (ω ℓ)}) atTop := by
  classical
  obtain ⟨ℓ₀, _, hℓ₀_prob⟩ := exists_step_le_prob_hInitialMeasure_ge hconn hc hrec hh hm
  let k : ℕ := ℓ₀
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  let B : Finset V := (finite_setOf_dist_le hconn o (k + 1)).toFinset
  have hmem_B : ∀ {z : V}, G.dist o z ≤ k + 1 → z ∈ B := fun hz ↦
    (finite_setOf_dist_le hconn o (k + 1)).mem_toFinset.mpr hz
  let S_h : Finset (posSupport h) := B.subtype (· ∈ posSupport h)
  let GoodPath : Type _ := {γ : Fin (k + 1) → S_h //
    G.Adj o (γ 0).1.1 ∧
      (∀ i : Fin k, G.Adj (γ i.castSucc).1.1 (γ i.succ).1.1) ∧
      2 * m ≤ h (γ (Fin.last k)).1.1}
  let cylH : GoodPath → Set (ℕ → posSupport h) := fun γ ↦
    {ω | ∀ i : Fin (k + 1), ω i.1 = (γ.1 i).1}
  let cylV : GoodPath → Set (ℕ → V) := fun γ ↦
    {ω | ∀ i : Fin (k + 2), ω i.1 = Fin.cons (α := fun _ ↦ V) o (fun j ↦ ((γ.1 j).1).1) i}
  let Ph := markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)
  let Po := markovChainLaw (Measure.dirac o) (infConductanceKernel c)
  have _ := isProbabilityMeasure_hInitialMeasure hc hh
  have hcylH_meas : ∀ γ : GoodPath, MeasurableSet (cylH γ) := fun γ ↦ by
    have heq : cylH γ = ⋂ i : Fin (k + 1), (fun ω : ℕ → posSupport h ↦ ω i.1) ⁻¹' {(γ.1 i).1} := by
      ext ω; simp [cylH]
    exact heq ▸ MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
  have hcylV_meas : ∀ γ : GoodPath, MeasurableSet (cylV γ) := fun γ ↦ by
    have heq : cylV γ = ⋂ i : Fin (k + 2),
        (fun ω : ℕ → V ↦ ω i.1) ⁻¹' {Fin.cons (α := fun _ ↦ V) o (fun j ↦ ((γ.1 j).1).1) i} := by
      ext ω; simp [cylV]
    exact heq ▸ MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
  have hdisjH : Pairwise (Function.onFun Disjoint cylH) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (funext fun i ↦
      Subtype.ext ((h1 i).symm.trans (h2 i))))
  have hdisjV : Pairwise (Function.onFun Disjoint cylV) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (funext fun i ↦ by
      have hcon := (h1 i.succ).symm.trans (h2 i.succ)
      simp only [Fin.cons_succ] at hcon
      exact Subtype.ext (Subtype.ext hcon)))
  have hPh_eq : Ph.real {ω : ℕ → posSupport h | 2 * m ≤ h (ω k).1} =
      ∑ γ : GoodPath, Ph.real (cylH γ) := by
    have hae : ({ω : ℕ → posSupport h | 2 * m ≤ h (ω k).1} : Set (ℕ → posSupport h)) =ᵐ[Ph]
        ⋃ γ : GoodPath, cylH γ := by
      have h0_ae : ∀ᵐ ω ∂Ph, G.Adj o (ω 0).1 := by
        have hbad : MeasurableSet {ω : ℕ → posSupport h | ¬ G.Adj o (ω 0).1} :=
          ({u : posSupport h | ¬ G.Adj o u.1}.to_countable.measurableSet).preimage
            (measurable_pi_apply 0)
        rw [ae_iff]
        dsimp only [Ph]
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hbad (hProcessKernel c h).markovChainKernel.aemeasurable,
          lintegral_countable', tsum_eq_zero_iff]
        intro u
        by_cases hadj : G.Adj o u.1
        · have hzero : (hProcessKernel c h).markovChainKernel u
              {ω : ℕ → posSupport h | ¬ G.Adj o (ω 0).1} = 0 := by
            have hdir : (hProcessKernel c h).markovChainKernel u =
                markovChainLaw (Measure.dirac u) (hProcessKernel c h) := by
              rw [Measure.markovChainLaw_eq_comp,
                Measure.dirac_bind (hProcessKernel c h).markovChainKernel.measurable]
            rw [hdir]
            exact measure_mono_null (t := {ω : ℕ → posSupport h | ¬ ω 0 = u})
              (fun ω hnot h0 ↦ hnot ((h0 : ω 0 = u) ▸ hadj))
              (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (hProcessKernel c h) u))
          rw [hzero, zero_mul]
        · have hzero : hInitialMeasure c o h {u} = 0 := by
            rw [hInitialMeasure_apply_singleton, hc.eq_zero_iff.mpr hadj]
            simp
          rw [hzero, mul_zero]
      have hstep_ae : ∀ i : Fin k, ∀ᵐ ω ∂Ph, G.Adj (ω i.1).1 (ω (i.1 + 1)).1 := fun i ↦ by
        have hbad : MeasurableSet {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1} :=
          {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1}.to_countable.measurableSet
        rw [ae_iff]
        change Ph ((fun ω : ℕ → posSupport h ↦ (ω i.1, ω (i.1 + 1))) ⁻¹'
          {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1}) = 0
        rw [← Measure.map_apply ((measurable_pi_apply i.1).prodMk (measurable_pi_apply (i.1 + 1)))
            hbad,
          markovChainLaw_map_pair_succ (hInitialMeasure c o h) (hProcessKernel c h) i.1,
          Measure.compProd_apply hbad,
          lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
        refine Eventually.of_forall fun u ↦ ?_
        simp only [Pi.zero_apply]; change hProcessKernel c h u {z | ¬ G.Adj u.1 z.1} = 0
        rw [← Measure.sum_smul_dirac (hProcessKernel c h u), Measure.sum_apply_of_countable]
        refine tsum_eq_zero_iff.mpr fun z ↦ ?_
        rw [smul_apply, smul_eq_mul,
          Measure.dirac_apply' z {w : posSupport h | ¬ G.Adj u.1 w.1}.to_countable.measurableSet]
        by_cases hadj : G.Adj u.1 z.1
        · simp [hadj]
        · rw [hProcessKernel_apply_eq_zero_of_not_adj hconn hc hh hadj]; simp
      filter_upwards [h0_ae, ae_all_iff.mpr hstep_ae] with ω h0 hall
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cylH]
      refine ⟨fun hm_le ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
      · have hdist : ∀ j ≤ k, G.dist o (ω j).1 ≤ j + 1 := fun j hjk ↦ by
          induction j with
          | zero => exact (SimpleGraph.dist_eq_one_iff_adj.mpr h0).le
          | succ m ih =>
            have h1 : G.dist (ω m).1 (ω (m + 1)).1 = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr (hall ⟨m, by omega⟩)
            have htri : G.dist o (ω (m + 1)).1 ≤
                G.dist o (ω m).1 + G.dist (ω m).1 (ω (m + 1)).1 := hconn.dist_triangle
            have hle := ih (Nat.le_of_succ_le hjk)
            linarith
        refine ⟨⟨fun i ↦ ⟨ω i.1, Finset.mem_subtype.mpr
            (hmem_B ((hdist i.1 (Nat.le_of_lt_succ i.2)).trans
              (Nat.succ_le_succ (Nat.le_of_lt_succ i.2))))⟩,
          h0, fun i ↦ hall i, hm_le⟩, fun _ ↦ rfl⟩
      · have hk := hγ (Fin.last k); rw [Fin.val_last] at hk; rw [hk]; exact γ.2.2.2
    rw [measureReal_congr hae, measureReal_iUnion_fintype hdisjH hcylH_meas]
  have hev_eq : ∀ᶠ n in atTop,
      (∑ v ∈ (finite_sphere hconn o (r n)).toFinset,
        η n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
          hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
          {ω : ℕ → V | 2 * m ≤ h (ω (k + 1))}) =
      ∑ γ : GoodPath, ∑ v ∈ (finite_sphere hconn o (r n)).toFinset,
        η n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
          hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real (cylV γ) := by
    filter_upwards [(tendsto_atTop.mp hr) (k + 2)] with n hrn
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hvS ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hdv : G.dist o v = r n := mem_sphere.mp ((finite_sphere hconn o (r n)).mem_toFinset.mp hvS)
    have hvo : v ≠ o := fun hvo ↦ by rw [hvo, SimpleGraph.dist_self] at hdv; omega
    have : Nontrivial V := ⟨⟨v, o, hvo⟩⟩
    let Ev : Set (ℕ → V) :=
      {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω}
    have hEv_meas : MeasurableSet Ev := measurableSet_lt
      ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton v)).measurable')
      ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton o)).measurable')
    have hstep_ae : ∀ i : Fin (k + 1), ∀ᵐ ω ∂Po, G.Adj (ω i.1) (ω (i.1 + 1)) := fun i ↦ by
      have hbad : MeasurableSet {p : V × V | ¬ G.Adj p.1 p.2} :=
        {p : V × V | ¬ G.Adj p.1 p.2}.to_countable.measurableSet
      rw [ae_iff]
      change Po ((fun ω : ℕ → V ↦ (ω i.1, ω (i.1 + 1))) ⁻¹' {p : V × V | ¬ G.Adj p.1 p.2}) = 0
      rw [← Measure.map_apply ((measurable_pi_apply i.1).prodMk
            (measurable_pi_apply (i.1 + 1))) hbad,
        markovChainLaw_map_pair_succ (Measure.dirac o) (infConductanceKernel c) i.1,
        Measure.compProd_apply hbad,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
      refine Eventually.of_forall fun u ↦ ?_
      simp only [Pi.zero_apply]; change infConductanceKernel c u {w : V | ¬ G.Adj u w} = 0
      rw [← Measure.sum_smul_dirac (infConductanceKernel c u), Measure.sum_apply_of_countable]
      refine tsum_eq_zero_iff.mpr fun w ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' w {z : V | ¬ G.Adj u z}.to_countable.measurableSet]
      by_cases hadj : G.Adj u w
      · simp [hadj]
      · rw [infConductanceKernel_apply_singleton_of_pos
          (hc.isLocallyFiniteConductance.finite_support u)
          (hc.infVertexConductance_pos hconn u), hc.eq_zero_iff.mpr hadj]; simp
    have hnull_path : Po {ω | ¬ (ω 0 = o ∧ ∀ i : Fin (k + 1), G.Adj (ω i.1) (ω (i.1 + 1)))} = 0 :=
      ae_iff.mp (by filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) o,
        ae_all_iff.mpr hstep_ae] with ω h0 hall; exact ⟨h0, hall⟩)
    have hae_cond : ({ω : ℕ → V | 2 * m ≤ h (ω (k + 1))} : Set (ℕ → V)) =ᵐ[cond Po Ev]
        ⋃ γ : GoodPath, cylV γ := by
      have hae' : ∀ᵐ ω ∂cond Po Ev,
          ω ∈ ({ω : ℕ → V | 2 * m ≤ h (ω (k + 1))} : Set (ℕ → V)) ↔
            ω ∈ ⋃ γ : GoodPath, cylV γ := by
        rw [ae_iff, cond_apply hEv_meas, mul_eq_zero]; right
        refine measure_mono_null (fun ω ⟨hEvω, hdiff⟩ ↦ ?_) hnull_path
        rintro ⟨h0, hadj⟩
        refine hdiff ?_
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cylV]
        refine ⟨fun hm_le ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
        · have hdist : ∀ j ≤ k + 1, G.dist o (ω j) ≤ j := fun j hj ↦ by
            induction j with
            | zero => simp [h0]
            | succ j ih =>
              have h1 : G.dist (ω j) (ω (j + 1)) = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr (hadj ⟨j, by omega⟩)
              have htri : G.dist o (ω (j + 1)) ≤
                  G.dist o (ω j) + G.dist (ω j) (ω (j + 1)) := hconn.dist_triangle
              have hle := ih (Nat.le_of_succ_le hj)
              linarith
          have havoid_o : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ω j ≠ o := fun j hj1 hjk1 hjo ↦ by
            have hle_o : hittingAfter (fun t ω ↦ ω t) {o} 1 ω ≤ (j : WithTop ℕ) := by
              rw [Nat.cast_withTop]; exact hittingAfter_le_of_mem hj1 hjo
            have hlt_v := hEvω.trans_le hle_o
            rw [Nat.cast_withTop, hittingAfter_lt_iff] at hlt_v
            obtain ⟨i, ⟨_, hij⟩, hiv⟩ := hlt_v
            have := hdist i (by omega); rw [(hiv : ω i = v), hdv] at this; omega
          have hpos_last : ω (k + 1) ∈ posSupport h := by
            rw [mem_posSupport]; linarith
          have hpos_all : ∀ j ≤ k + 1, 1 ≤ j → ω j ∈ posSupport h := fun j hjk1 hj1 ↦ by
            let revW : Fin (k + 1 - j + 1) → V := fun i ↦ ω (k + 1 - i.1)
            have hr0 : revW 0 ∈ posSupport h := by simpa [revW] using hpos_last
            have hradj : ∀ i : Fin (k + 1 - j), G.Adj (revW i.castSucc) (revW i.succ) := fun i ↦ by
              dsimp only [revW]
              have hidx : k + 1 - i.succ.1 + 1 = k + 1 - i.castSucc.1 := by
                simp only [Fin.val_castSucc, Fin.val_succ]; omega
              exact (hidx ▸ hadj ⟨k + 1 - i.succ.1, by omega⟩).symm
            have hravoid : ∀ i : Fin (k + 1 - j + 1), revW i ≠ o := fun i ↦
              havoid_o (k + 1 - i.1) (by omega) (by omega)
            have hmem := walk_mem_posSupport_of_avoid_root hconn hc hh hr0 hradj hravoid
              (Fin.last (k + 1 - j))
            dsimp only [revW] at hmem; rw [Fin.val_last, Nat.sub_sub_self hjk1] at hmem; exact hmem
          let γ : GoodPath := ⟨fun i ↦ ⟨⟨ω (i.1 + 1), hpos_all (i.1 + 1) (by omega) (by omega)⟩,
              Finset.mem_subtype.mpr (hmem_B ((hdist (i.1 + 1) (by omega)).trans (by omega)))⟩,
            by simpa [h0] using hadj ⟨0, Nat.succ_pos k⟩,
            fun i ↦ hadj ⟨i.1 + 1, by omega⟩, hm_le⟩
          refine ⟨γ, fun i ↦ ?_⟩
          obtain ⟨m, hm⟩ := i
          cases m with
          | zero => exact h0
          | succ j => rfl
        · have hk := hγ (Fin.last (k + 1)); rw [Fin.val_last] at hk
          change ω (k + 1) = ((γ.1 (Fin.last k)).1).1 at hk
          rw [hk]; exact γ.2.2.2
      filter_upwards [hae'] with ω hω
      exact hω
    rw [measureReal_congr hae_cond, measureReal_iUnion_fintype hdisjV hcylV_meas]
  have htend_sum : ∀ (T : Finset GoodPath) (f : GoodPath → ℕ → ℝ) (a : GoodPath → ℝ),
      (∀ γ ∈ T, Tendsto (f γ) atTop (nhds (a γ))) →
      Tendsto (fun n : ℕ ↦ ∑ γ ∈ T, f γ n) atTop (nhds (∑ γ ∈ T, a γ)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert x T hx ih =>
      intro f a hf
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x T)).add
        (ih f a fun γ hγ ↦ hf γ (Finset.mem_insert_of_mem hγ))
  have htend_all : Tendsto (fun n ↦ ∑ v ∈ (finite_sphere hconn o (r n)).toFinset,
      η n v * (cond Po {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {v} 0 ω <
        hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
        {ω : ℕ → V | 2 * m ≤ h (ω (k + 1))})
      atTop (nhds (Ph.real {ω : ℕ → posSupport h | 2 * m ≤ h (ω k).1})) := by
    rw [hPh_eq]
    refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
    exact htend_sum Finset.univ _ _ fun γ _ ↦
      tendsto_sum_sphere_mul_cond_prob_prefix hconn hc hrec hh hr hmix k
        (fun i ↦ (γ.1 i).1) γ.2.1 γ.2.2.1
  rw [htend_all.liminf_eq]; exact hℓ₀_prob

end DipoleMixtureAndPathsConverge

end Papers.arxiv_2502_17285

end
