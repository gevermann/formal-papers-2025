module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12374.BallotWalk

/-!
# Competing Exponential Clocks and Equivalence with the Ballot Walk (`arXiv:2505.12374`)

This module connects the two-Poisson exponential clock race from `PoissonAndLaplace.lean` to the
Rademacher ballot walk from `BallotWalk.lean` (`main2.tex:150-153, 179-184`):

1. **Memoryless Step Recursion for Competing Exponential Clocks**:
   The probability `clockRaceProb c m r` that $r$ clocks at rate $c^{-1}$ finish ahead of the
   corresponding shifted sums of $m$ unit-rate clocks satisfies the same recursion as
   `walkSurviveProb (1 / (1 + c)) m r`.
2. **Clock Race = Ballot Walk Survival (`expMeasure_prod_clockRace_eq_walk_survival`)**:
   At $r = m$ and $c = \kappa^2$ ($p = 1 / (1 + \kappa^2)$),
   $$\mathbb{P}\{\kappa T''_1 < \kappa^{-1} T'_1, \dots, \kappa T''_m < \kappa^{-1} T'_m\}
     = \mathbb{P}\{\exists N,\, \tau_m = N \wedge \forall k \le N,\, 0 \le S_k\}.$$
3. **Evaluation via the Weak Ballot Theorem** (`expMeasure_prod_clockRace_eq_ballot_sum`,
   `integral_prob_driftedBrownianMotion_pos_eq_ballot_sum`):
   Composing with `infinitePi_walkPrefixSum_nonneg_upto_hittingTime` (`BallotWalk.lean`, proved
   via `weak_ballot_prob_hitting_slice_prefix` in `Ballot.lean`) yields the negative-binomial
   ballot sum $p(\mu)^m \sum_{w=0}^{m-1} (1 - p(\mu))^w \frac{m - w}{m} \binom{m + w - 1}{m - 1}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurePreserving_prodProdProdComm_cr
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving
      (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (measurePreserving_prodAssoc μb μc μd).symm
  have hswap : MeasurePreserving Prod.swap (μb.prod μc) (μc.prod μb) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h4 := measurePreserving_prodAssoc μc μb μd
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  have hmid : MeasurePreserving
      (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2)))
      (μb.prod (μc.prod μd)) (μc.prod (μb.prod μd)) :=
    h4.comp ((hswap.prod (MeasurePreserving.id μd)).comp h2)
  exact h5.comp ((MeasurePreserving.id μa).prod hmid |>.comp h1)

private theorem measurePreserving_piSucc_prod_piSucc_cr
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (m n : ℕ)
    (μ₁ : Measure α) (μ₂ : Measure β) [SigmaFinite μ₁] [SigmaFinite μ₂] :
    MeasurePreserving
      (fun p : (Fin (m + 1) → α) × (Fin (n + 1) → β) ↦
        ((p.1 0, p.2 0), (fun i : Fin m ↦ p.1 i.succ, fun j : Fin n ↦ p.2 j.succ)))
      ((Measure.pi fun _ : Fin (m + 1) ↦ μ₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ μ₂))
      ((μ₁.prod μ₂).prod
        ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂))) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0
  have h₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₂) 0
  exact (measurePreserving_prodProdProdComm_cr μ₁ (Measure.pi fun _ : Fin m ↦ μ₁)
    μ₂ (Measure.pi fun _ : Fin n ↦ μ₂)).comp (h₁.prod h₂)

private theorem map_sub_restrict_expMeasure_one_prod {c : ℝ} (hc : 0 < c) :
    (((expMeasure 1).prod (expMeasure 1)).restrict
      {q : ℝ × ℝ | 0 < q.2 ∧ c * q.2 < q.1}).map (fun q : ℝ × ℝ ↦ q.1 - c * q.2) =
      ENNReal.ofReal (1 / (1 + c)) • expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsub : Measurable (fun q : ℝ × ℝ ↦ q.1 - c * q.2) := by fun_prop
  have hW : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ c * q.2 < q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst)
  ext A hA
  rw [Measure.map_apply hsub hA, Measure.restrict_apply (hsub hA),
    smul_apply, smul_eq_mul, Measure.prod_apply_symm ((hsub hA).inter hW)]
  have hslice : ∀ᵐ b ∂(expMeasure 1),
      (expMeasure 1) ((fun a : ℝ ↦ (a, b)) ⁻¹'
        ((fun q : ℝ × ℝ ↦ q.1 - c * q.2) ⁻¹' A ∩ {q : ℝ × ℝ | 0 < q.2 ∧ c * q.2 < q.1})) =
      ENNReal.ofReal (Real.exp (-(c * b))) * (expMeasure 1) A := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with b hb
    have hcb : 0 ≤ c * b := mul_nonneg hc.le hb.le
    have hsub_b : Measurable (fun a : ℝ ↦ a - c * b) := by fun_prop
    have hset : (fun a : ℝ ↦ (a, b)) ⁻¹'
        ((fun q : ℝ × ℝ ↦ q.1 - c * q.2) ⁻¹' A ∩ {q : ℝ × ℝ | 0 < q.2 ∧ c * q.2 < q.1}) =
        (fun a : ℝ ↦ a - c * b) ⁻¹' A ∩ Ioi (c * b) := by
      ext a; simp [hb]
    rw [hset, Set.inter_comm]
    have hcond := congrArg (fun μ : Measure ℝ ↦ μ A)
      (TauCeti.Probability.map_sub_cond_expMeasure zero_lt_one hcb)
    rw [Measure.map_apply hsub_b hA, ProbabilityTheory.cond_apply measurableSet_Ioi] at hcond
    have htail : (expMeasure 1) (Ioi (c * b)) = ENNReal.ofReal (Real.exp (-(c * b))) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one (c * b), one_mul,
        ite_eq_left hcb]
    have hne0 : (expMeasure 1) (Ioi (c * b)) ≠ 0 := by
      rw [htail]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hnetop : (expMeasure 1) (Ioi (c * b)) ≠ ⊤ := measure_ne_top _ _
    calc
      (expMeasure 1) (Ioi (c * b) ∩ (fun a : ℝ ↦ a - c * b) ⁻¹' A)
        = (expMeasure 1) (Ioi (c * b)) *
            (((expMeasure 1) (Ioi (c * b)))⁻¹ *
              (expMeasure 1) (Ioi (c * b) ∩ (fun a : ℝ ↦ a - c * b) ⁻¹' A)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
      _ = ENNReal.ofReal (Real.exp (-(c * b))) * (expMeasure 1) A := by
          rw [hcond, htail]
  rw [lintegral_congr_ae hslice, lintegral_mul_const _ (by fun_prop)]
  congr 1
  have hint : Integrable (fun b : ℝ ↦ Real.exp (-c * b)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by linarith)
  have hmgf := TauCeti.Probability.mgf_id_expMeasure zero_lt_one (t := -c) (by linarith)
  simp only [ProbabilityTheory.mgf, id_eq, sub_neg_eq_add] at hmgf
  have heq : (fun b : ℝ ↦ ENNReal.ofReal (Real.exp (-(c * b)))) =
      fun b : ℝ ↦ ENNReal.ofReal (Real.exp (-c * b)) := by funext b; rw [neg_mul]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun b ↦ Real.exp_nonneg _),
    hmgf]

private theorem map_sub_restrict_expMeasure_one_prod_swap {c : ℝ} (hc : 0 < c) :
    (((expMeasure 1).prod (expMeasure 1)).restrict
      {q : ℝ × ℝ | 0 < q.1 ∧ c⁻¹ * q.1 < q.2}).map (fun q : ℝ × ℝ ↦ q.2 - c⁻¹ * q.1) =
      ENNReal.ofReal (1 - 1 / (1 + c)) • expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hsub : Measurable (fun q : ℝ × ℝ ↦ q.2 - c⁻¹ * q.1) := by fun_prop
  have hsub' : Measurable (fun q : ℝ × ℝ ↦ q.1 - c⁻¹ * q.2) := by fun_prop
  have hW : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ c⁻¹ * q.2 < q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst)
  have hswap_measure : ((expMeasure 1).prod (expMeasure 1)).map Prod.swap =
      (expMeasure 1).prod (expMeasure 1) := Measure.prod_swap
  have hcoeff : 1 / (1 + c⁻¹) = 1 - 1 / (1 + c) := by
    have hc0 : c ≠ 0 := hc.ne'
    have h1c : 1 + c ≠ 0 := by linarith
    have h1ci : 1 + c⁻¹ ≠ 0 := by positivity
    field_simp; ring
  rw [← hcoeff, ← map_sub_restrict_expMeasure_one_prod hcinv]
  ext A hA
  have hset : ((fun q : ℝ × ℝ ↦ q.2 - c⁻¹ * q.1) ⁻¹' A ∩ {q | 0 < q.1 ∧ c⁻¹ * q.1 < q.2}) =
      Prod.swap ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 - c⁻¹ * q.2) ⁻¹' A ∩
        {q | 0 < q.2 ∧ c⁻¹ * q.2 < q.1}) := rfl
  rw [Measure.map_apply hsub hA, Measure.restrict_apply (hsub hA),
    Measure.map_apply hsub' hA, Measure.restrict_apply (hsub' hA),
    hset, ← Measure.map_apply measurable_swap ((hsub' hA).inter hW), hswap_measure]

private def stepBlackMap (c : ℝ) (m r : ℕ)
    (p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin r → ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    (p.1 0 - c * p.2 0, fun i : Fin m ↦ p.1 i.succ),
   fun j : Fin r ↦ p.2 j.succ)

private def stepWhiteMap (c : ℝ) (m r : ℕ)
    (p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ)) :
    (Fin m → ℝ) × (Fin (r + 1) → ℝ) :=
  (fun i : Fin m ↦ p.1 i.succ,
   (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm
    (p.2 0 - c⁻¹ * p.1 0, fun j : Fin r ↦ p.2 j.succ))

@[fun_prop]
private theorem measurable_stepBlackMap (c : ℝ) (m r : ℕ) :
    Measurable (stepBlackMap c m r) := by unfold stepBlackMap; fun_prop

@[fun_prop]
private theorem measurable_stepWhiteMap (c : ℝ) (m r : ℕ) :
    Measurable (stepWhiteMap c m r) := by unfold stepWhiteMap; fun_prop

private theorem map_stepBlackMap_restrict {c : ℝ} (hc : 0 < c) (m r : ℕ) :
    (((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)).restrict
        {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.2 0 ∧ c * p.2 0 < p.1 0}).map
      (stepBlackMap c m r) =
      ENNReal.ofReal (1 / (1 + c)) •
        ((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin r ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  let μ_tail : Measure ((Fin m → ℝ) × (Fin r → ℝ)) :=
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).prod (Measure.pi fun _ : Fin r ↦ expMeasure 1)
  have hmp_split := measurePreserving_piSucc_prod_piSucc_cr m r (expMeasure 1) (expMeasure 1)
  let f_split : ((Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ)) →
      (ℝ × ℝ) × ((Fin m → ℝ) × (Fin r → ℝ)) :=
    fun p ↦ ((p.1 0, p.2 0), (fun i : Fin m ↦ p.1 i.succ, fun j : Fin r ↦ p.2 j.succ))
  have hf_split : Measurable f_split := by fun_prop
  let f_join : ℝ × ((Fin m → ℝ) × (Fin r → ℝ)) → (Fin (m + 1) → ℝ) × (Fin r → ℝ) :=
    fun q ↦ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
      (q.1, q.2.1), q.2.2)
  have hf_join : Measurable f_join := by fun_prop
  have hmp_join : MeasurePreserving f_join ((expMeasure 1).prod μ_tail)
      ((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin r ↦ expMeasure 1)) := by
    have h1 := (measurePreserving_prodAssoc (expMeasure 1)
      (Measure.pi fun _ : Fin m ↦ expMeasure 1) (Measure.pi fun _ : Fin r ↦ expMeasure 1)).symm
    have h2 := ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ expMeasure 1) 0).symm).prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin r ↦ expMeasure 1))
    exact h2.comp h1
  let W : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ c * q.2 < q.1}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst)
  let φ : ℝ × ℝ → ℝ := fun q ↦ q.1 - c * q.2
  have hφ : Measurable φ := by fun_prop
  let g := f_join ∘ Prod.map φ id
  have hg : Measurable g := hf_join.comp (hφ.prodMap measurable_id)
  have hmap_split :
      (((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)).restrict
          (f_split ⁻¹' (W ×ˢ Set.univ))).map (g ∘ f_split) =
        ((μ₁.prod μ_tail).restrict (W ×ˢ Set.univ)).map g := by
    ext A hA
    rw [Measure.map_apply (hg.comp hf_split) hA, Measure.restrict_apply (hg.comp hf_split hA),
      Measure.map_apply hg hA, Measure.restrict_apply (hg hA), ← hmp_split.map_eq,
      Measure.map_apply hf_split ((hg hA).inter (hW.prod MeasurableSet.univ)),
      Set.preimage_inter, Set.preimage_comp]
  have hpre_W : f_split ⁻¹' (W ×ˢ Set.univ) =
      {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.2 0 ∧ c * p.2 0 < p.1 0} := by
    ext p; simp [f_split, W]
  have hcomp_eq : stepBlackMap c m r = g ∘ f_split := rfl
  rw [← hpre_W, hcomp_eq, hmap_split, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.map_map hf_join (hφ.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id,
    map_sub_restrict_expMeasure_one_prod hc, Measure.prod_smul_left,
    Measure.map_smul _ hf_join.aemeasurable, hmp_join.map_eq]

private theorem map_stepWhiteMap_restrict {c : ℝ} (hc : 0 < c) (m r : ℕ) :
    (((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)).restrict
        {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.1 0 ∧ c⁻¹ * p.1 0 < p.2 0}).map
      (stepWhiteMap c m r) =
      ENNReal.ofReal (1 - 1 / (1 + c)) •
        ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  let μ_tail : Measure ((Fin m → ℝ) × (Fin r → ℝ)) :=
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).prod (Measure.pi fun _ : Fin r ↦ expMeasure 1)
  have hmp_split := measurePreserving_piSucc_prod_piSucc_cr m r (expMeasure 1) (expMeasure 1)
  let f_split : ((Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ)) →
      (ℝ × ℝ) × ((Fin m → ℝ) × (Fin r → ℝ)) :=
    fun p ↦ ((p.1 0, p.2 0), (fun i : Fin m ↦ p.1 i.succ, fun j : Fin r ↦ p.2 j.succ))
  have hf_split : Measurable f_split := by fun_prop
  let f_join : ℝ × ((Fin m → ℝ) × (Fin r → ℝ)) → (Fin m → ℝ) × (Fin (r + 1) → ℝ) :=
    fun q ↦ (q.2.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm
      (q.1, q.2.2))
  have hf_join : Measurable f_join := by fun_prop
  have hmp_join : MeasurePreserving f_join ((expMeasure 1).prod μ_tail)
      ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)) := by
    have hswap₁ : MeasurePreserving Prod.swap ((expMeasure 1).prod μ_tail)
        (μ_tail.prod (expMeasure 1)) := ⟨measurable_swap, Measure.prod_swap⟩
    have h1 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin m ↦ expMeasure 1)
      (Measure.pi fun _ : Fin r ↦ expMeasure 1) (expMeasure 1)).comp hswap₁
    have hswap₂ : MeasurePreserving Prod.swap
        ((Measure.pi fun _ : Fin r ↦ expMeasure 1).prod (expMeasure 1))
        ((expMeasure 1).prod (Measure.pi fun _ : Fin r ↦ expMeasure 1)) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ expMeasure 1)).prod
      (((measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ expMeasure 1) 0).symm).comp
        hswap₂)
    exact h2.comp h1
  let W : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ c⁻¹ * q.1 < q.2}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)
  let φ : ℝ × ℝ → ℝ := fun q ↦ q.2 - c⁻¹ * q.1
  have hφ : Measurable φ := by fun_prop
  let g := f_join ∘ Prod.map φ id
  have hg : Measurable g := hf_join.comp (hφ.prodMap measurable_id)
  have hmap_split :
      (((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)).restrict
          (f_split ⁻¹' (W ×ˢ Set.univ))).map (g ∘ f_split) =
        ((μ₁.prod μ_tail).restrict (W ×ˢ Set.univ)).map g := by
    ext A hA
    rw [Measure.map_apply (hg.comp hf_split) hA, Measure.restrict_apply (hg.comp hf_split hA),
      Measure.map_apply hg hA, Measure.restrict_apply (hg hA), ← hmp_split.map_eq,
      Measure.map_apply hf_split ((hg hA).inter (hW.prod MeasurableSet.univ)),
      Set.preimage_inter, Set.preimage_comp]
  have hpre_W : f_split ⁻¹' (W ×ˢ Set.univ) =
      {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.1 0 ∧ c⁻¹ * p.1 0 < p.2 0} := by
    ext p; simp [f_split, W]
  have hcomp_eq : stepWhiteMap c m r = g ∘ f_split := rfl
  rw [← hpre_W, hcomp_eq, hmap_split, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.map_map hf_join (hφ.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id,
    map_sub_restrict_expMeasure_one_prod_swap hc, Measure.prod_smul_left,
    Measure.map_smul _ hf_join.aemeasurable, hmp_join.map_eq]

private def clockRaceSet (c : ℝ) (m r : ℕ) : Set ((Fin m → ℝ) × (Fin r → ℝ)) :=
  {p | (∀ i : Fin m, 0 < p.1 i) ∧ (∀ j : Fin r, 0 < p.2 j) ∧
    ∀ k : Fin r,
      c * (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val ≤ k.val), p.2 j) <
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ k.val + (m - r)), p.1 i}

private theorem measurableSet_clockRaceSet (c : ℝ) (m r : ℕ) :
    MeasurableSet (clockRaceSet c m r) := by
  have heq : clockRaceSet c m r =
      (⋂ i : Fin m, {p : (Fin m → ℝ) × (Fin r → ℝ) | 0 < p.1 i}) ∩
      ((⋂ j : Fin r, {p : (Fin m → ℝ) × (Fin r → ℝ) | 0 < p.2 j}) ∩
       (⋂ k : Fin r, {p : (Fin m → ℝ) × (Fin r → ℝ) |
         c * (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val ≤ k.val), p.2 j) <
           ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ k.val + (m - r)), p.1 i})) := by
    ext p; simp [clockRaceSet]
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((MeasurableSet.iInter fun j ↦ measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun k ↦ measurableSet_lt (by fun_prop) (by fun_prop)))

private theorem sum_filter_val_le_succ (n N : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ N), x i =
      x 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val + 1 ≤ N), x i.succ := by
  simp only [Finset.sum_filter]; rw [Fin.sum_univ_succ]; simp

private theorem piFinSuccAbove_zero_symm_zero {n : ℕ} (z₀ : ℝ) (z' : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (z₀, z') 0 = z₀ := by
  change Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 z₀ z' 0 = z₀
  rw [Fin.insertNth_zero, Fin.cons_zero]

private theorem piFinSuccAbove_zero_symm_succ {n : ℕ} (z₀ : ℝ) (z' : Fin n → ℝ) (i : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (z₀, z') i.succ = z' i := by
  change Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) 0 z₀ z' i.succ = z' i
  rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]

private theorem preimage_stepBlackMap_clockRaceSet {c : ℝ} (hc : 0 < c) {m r : ℕ} (hr : r ≤ m) :
    (stepBlackMap c m r ⁻¹' clockRaceSet c (m + 1) r) ∩
        {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.2 0 ∧ c * p.2 0 < p.1 0} =
      clockRaceSet c (m + 1) (r + 1) ∩
        {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.2 0 ∧ c * p.2 0 < p.1 0} := by
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_preimage, clockRaceSet, stepBlackMap, mem_ofPred_eq]
  refine and_congr_left ?_
  rintro ⟨hy0, hcy0⟩
  have hx0 : 0 < x 0 := lt_trans (mul_pos hc hy0) hcy0
  have hx0_sub : 0 < x 0 - c * y 0 := sub_pos.mpr hcy0
  have hpos_x : (∀ i : Fin (m + 1),
      0 < (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
        (x 0 - c * y 0, fun i : Fin m ↦ x i.succ) i) ↔ (∀ i : Fin (m + 1), 0 < x i) := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, piFinSuccAbove_zero_symm_zero]
    simp_rw [piFinSuccAbove_zero_symm_succ]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hx0, h⟩, fun ⟨_, h⟩ ↦ ⟨hx0_sub, h⟩⟩
  have hpos_y : (∀ j : Fin r, 0 < y j.succ) ↔ (∀ j : Fin (r + 1), 0 < y j) := by
    rw [Fin.forall_fin_succ]; exact ⟨fun h ↦ ⟨hy0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hpos_x, hpos_y]
  refine and_congr_right fun hx_all ↦ and_congr_right fun _ ↦ ?_
  rw [Fin.forall_fin_succ]
  have hk0 : c * (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j.val ≤ (0 : Fin (r + 1)).val),
        y j) <
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦
        i.val ≤ (0 : Fin (r + 1)).val + (m + 1 - (r + 1))), x i := by
    rw [sum_filter_val_le_succ, sum_filter_val_le_succ]
    simp only [Fin.val_zero, zero_add, Nat.add_sub_add_right, not_le_of_gt (Nat.succ_pos _),
      Finset.filter_false, Finset.sum_empty, add_zero]
    have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val + 1 ≤ m - r), x i.succ :=
      Finset.sum_nonneg fun i _ ↦ (hx_all i.succ).le
    linarith
  rw [iff_true_intro hk0, true_and]
  refine forall_congr' fun k ↦ ?_
  have hN : k.val + (m + 1 - r) = (k.succ).val + (m + 1 - (r + 1)) := by
    rw [Nat.succ_sub hr, Fin.val_succ, Nat.add_sub_add_right]; omega
  rw [sum_filter_val_le_succ m (k.val + (m + 1 - r)), piFinSuccAbove_zero_symm_zero]
  simp_rw [piFinSuccAbove_zero_symm_succ]
  rw [hN, sum_filter_val_le_succ m ((k.succ).val + (m + 1 - (r + 1))) x]
  have hy_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j.val ≤ (k.succ).val), y j =
      y 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val ≤ k.val), y j.succ := by
    rw [sum_filter_val_le_succ]; simp only [Fin.val_succ, Nat.add_le_add_iff_right]
  rw [hy_sum]
  constructor <;> intro h <;> linarith

private theorem preimage_stepWhiteMap_clockRaceSet {c : ℝ} (hc : 0 < c) {m r : ℕ} (hr : r < m) :
    (stepWhiteMap c m r ⁻¹' clockRaceSet c m (r + 1)) ∩
        {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.1 0 ∧ c⁻¹ * p.1 0 < p.2 0} =
      clockRaceSet c (m + 1) (r + 1) ∩
        {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.1 0 ∧ c⁻¹ * p.1 0 < p.2 0} := by
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_preimage, clockRaceSet, stepWhiteMap, mem_ofPred_eq]
  refine and_congr_left ?_
  rintro ⟨hx0, hcx0⟩
  have hy0 : 0 < y 0 := lt_trans (mul_pos (inv_pos.mpr hc) hx0) hcx0
  have hy0_sub : 0 < y 0 - c⁻¹ * x 0 := sub_pos.mpr hcx0
  have hpos_x : (∀ i : Fin m, 0 < x i.succ) ↔ (∀ i : Fin (m + 1), 0 < x i) := by
    rw [Fin.forall_fin_succ]; exact ⟨fun h ↦ ⟨hx0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hpos_y : (∀ j : Fin (r + 1),
      0 < (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm
        (y 0 - c⁻¹ * x 0, fun j : Fin r ↦ y j.succ) j) ↔ (∀ j : Fin (r + 1), 0 < y j) := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, piFinSuccAbove_zero_symm_zero]
    simp_rw [piFinSuccAbove_zero_symm_succ]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hy0, h⟩, fun ⟨_, h⟩ ↦ ⟨hy0_sub, h⟩⟩
  rw [hpos_x, hpos_y]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [sum_filter_val_le_succ r k.val, piFinSuccAbove_zero_symm_zero]
  simp_rw [piFinSuccAbove_zero_symm_succ]
  have hy_sum := sum_filter_val_le_succ r k.val y
  have hN : k.val + (m + 1 - (r + 1)) = (k.val + (m - (r + 1))) + 1 := by omega
  have hx_sum : ∑ i ∈ Finset.univ.filter
        (fun i : Fin (m + 1) ↦ i.val ≤ k.val + (m + 1 - (r + 1))), x i =
      x 0 + ∑ i ∈ Finset.univ.filter
        (fun i : Fin m ↦ i.val ≤ k.val + (m - (r + 1))), x i.succ := by
    rw [sum_filter_val_le_succ]; simp only [hN, Nat.add_le_add_iff_right]
  have hcy : c * (y 0 - c⁻¹ * x 0) = c * y 0 - x 0 := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hx_sum, hy_sum, mul_add, hcy]
  constructor <;> intro h <;> linarith

private theorem clockRaceSet_inter_stepBlack_self (c : ℝ) (m : ℕ) :
    clockRaceSet c (m + 1) (m + 1) ∩
        {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | 0 < p.2 0 ∧ c * p.2 0 < p.1 0} =
      clockRaceSet c (m + 1) (m + 1) := by
  rw [Set.inter_eq_left]
  rintro ⟨x, y⟩ ⟨_, hy, hsum⟩
  refine ⟨hy 0, ?_⟩
  have h0 := hsum 0
  rw [sum_filter_val_le_succ, sum_filter_val_le_succ] at h0
  simpa only [Fin.val_zero, Nat.sub_self, add_zero, not_le_of_gt (Nat.succ_pos _),
    Finset.filter_false, Finset.sum_empty] using h0

private def clockRaceProb (c : ℝ) (m r : ℕ) : ℝ :=
  (((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
    (Measure.pi fun _ : Fin r ↦ expMeasure 1)).real (clockRaceSet c m r))

private theorem ae_all_pos_pi_expMeasure (m : ℕ) :
    ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1), ∀ i : Fin m, 0 < x i := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [eventually_all]
  intro i
  have hev := (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_pos_expMeasure 1)
  filter_upwards [hev] with x hx
  exact hx

private theorem clockRaceProb_zero (c : ℝ) (m : ℕ) : clockRaceProb c m 0 = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold clockRaceProb
  have hae : clockRaceSet c m 0 =ᵐ[
      (Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin 0 ↦ expMeasure 1)] Set.univ := by
    rw [ae_eq_univ]
    have hae_fst := (MeasureTheory.Measure.quasiMeasurePreserving_fst
      (μ := Measure.pi fun _ : Fin m ↦ expMeasure 1)
      (ν := Measure.pi fun _ : Fin 0 ↦ expMeasure 1)).ae (ae_all_pos_pi_expMeasure m)
    filter_upwards [hae_fst] with p hp
    exact ⟨hp, fun j ↦ Fin.elim0 j, fun k ↦ Fin.elim0 k⟩
  rw [measureReal_def, measure_congr hae, measure_univ, ENNReal.toReal_one]

private theorem measurableSet_stepBlackWin (c : ℝ) (m r : ℕ) :
    MeasurableSet
      {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.2 0 ∧ c * p.2 0 < p.1 0} := by
  change MeasurableSet
    ({p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.2 0} ∩
      {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | c * p.2 0 < p.1 0})
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

private theorem measurableSet_stepWhiteWin (c : ℝ) (m r : ℕ) :
    MeasurableSet
      {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.1 0 ∧ c⁻¹ * p.1 0 < p.2 0} := by
  change MeasurableSet
    ({p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | 0 < p.1 0} ∩
      {p : (Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ) | c⁻¹ * p.1 0 < p.2 0})
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

private theorem clockRaceProb_succ_self {c : ℝ} (hc : 0 < c) (m : ℕ) :
    clockRaceProb c (m + 1) (m + 1) = (1 / (1 + c)) * clockRaceProb c (m + 1) m := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hA := measurableSet_clockRaceSet c (m + 1) m
  have hmap := congrArg (fun ν ↦ (ν (clockRaceSet c (m + 1) m)).toReal)
    (map_stepBlackMap_restrict hc m m)
  rw [Measure.map_apply (measurable_stepBlackMap c m m) hA,
    Measure.restrict_apply (measurable_stepBlackMap c m m hA),
    preimage_stepBlackMap_clockRaceSet hc le_rfl,
    clockRaceSet_inter_stepBlack_self,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hmap
  exact hmap

private theorem clockRaceProb_succ_succ_of_lt {c : ℝ} (hc : 0 < c) {m r : ℕ} (hr : r < m) :
    clockRaceProb c (m + 1) (r + 1) =
      (1 / (1 + c)) * clockRaceProb c (m + 1) r +
        (1 - 1 / (1 + c)) * clockRaceProb c m (r + 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).prod
    (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1)
  let W₁ : Set ((Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ)) :=
    {p | 0 < p.2 0 ∧ c * p.2 0 < p.1 0}
  let W₂ : Set ((Fin (m + 1) → ℝ) × (Fin (r + 1) → ℝ)) :=
    {p | 0 < p.1 0 ∧ c⁻¹ * p.1 0 < p.2 0}
  have hW₁ : MeasurableSet W₁ := measurableSet_stepBlackWin c m r
  have hW₂ : MeasurableSet W₂ := measurableSet_stepWhiteWin c m r
  have hdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_iff]
    rintro ⟨x, y⟩ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    have h2' : x 0 < c * y 0 := by
      have := mul_lt_mul_of_pos_left h2 hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
    linarith
  have hA₁ := measurableSet_clockRaceSet c (m + 1) r
  have hA₂ := measurableSet_clockRaceSet c m (r + 1)
  have hA := measurableSet_clockRaceSet c (m + 1) (r + 1)
  have hp_nonneg : 0 ≤ 1 / (1 + c) := by positivity
  have hq_nonneg : 0 ≤ 1 - 1 / (1 + c) := by
    have : 1 / (1 + c) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hmap₁ := congrArg (fun ν ↦ (ν (clockRaceSet c (m + 1) r)).toReal)
    (map_stepBlackMap_restrict hc m r)
  rw [Measure.map_apply (measurable_stepBlackMap c m r) hA₁,
    Measure.restrict_apply (measurable_stepBlackMap c m r hA₁),
    preimage_stepBlackMap_clockRaceSet hc hr.le,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp_nonneg] at hmap₁
  have hmap₂ := congrArg (fun ν ↦ (ν (clockRaceSet c m (r + 1))).toReal)
    (map_stepWhiteMap_restrict hc m r)
  rw [Measure.map_apply (measurable_stepWhiteMap c m r) hA₂,
    Measure.restrict_apply (measurable_stepWhiteMap c m r hA₂),
    preimage_stepWhiteMap_clockRaceSet hc hr,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hq_nonneg] at hmap₂
  have huniv₁ := congrArg (fun ν ↦ (ν Set.univ).toReal) (map_stepBlackMap_restrict hc m r)
  rw [Measure.map_apply (measurable_stepBlackMap c m r) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.toReal_ofReal hp_nonneg] at huniv₁
  have huniv₂ := congrArg (fun ν ↦ (ν Set.univ).toReal) (map_stepWhiteMap_restrict hc m r)
  rw [Measure.map_apply (measurable_stepWhiteMap c m r) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.toReal_ofReal hq_nonneg] at huniv₂
  have hW_union : μ.real (W₁ ∪ W₂) = 1 := by
    rw [measureReal_union hdisj hW₂, measureReal_def, huniv₁, measureReal_def, huniv₂]; ring
  have hW_compl : μ.real (W₁ ∪ W₂)ᶜ = 0 := by
    rw [measureReal_compl (hW₁.union hW₂), probReal_univ, hW_union, sub_self]
  have hA_diff : μ.real (clockRaceSet c (m + 1) (r + 1) \ (W₁ ∪ W₂)) = 0 :=
    le_antisymm
      ((measureReal_mono (Set.sdiff_subset_compl (clockRaceSet c (m + 1) (r + 1))
        (W₁ ∪ W₂))).trans_eq hW_compl)
      measureReal_nonneg
  have hA_split : μ.real (clockRaceSet c (m + 1) (r + 1)) =
      μ.real (clockRaceSet c (m + 1) (r + 1) ∩ W₁) +
        μ.real (clockRaceSet c (m + 1) (r + 1) ∩ W₂) := by
    have h1 := measureReal_inter_add_sdiff (μ := μ) (s := clockRaceSet c (m + 1) (r + 1))
      (hW₁.union hW₂)
    rw [hA_diff, add_zero, Set.inter_union_distrib_left] at h1
    rw [← h1, measureReal_union (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
      (hA.inter hW₂)]
  unfold clockRaceProb
  change μ.real (clockRaceSet c (m + 1) (r + 1)) = _
  rw [hA_split, measureReal_def, hmap₁, measureReal_def, hmap₂]
  rfl

private theorem clockRaceProb_eq_walkSurviveProb {c : ℝ} (hc : 0 < c) :
    ∀ (m r : ℕ), r ≤ m → clockRaceProb c m r = walkSurviveProb (1 / (1 + c)) m r := by
  have hp0 : 0 ≤ 1 / (1 + c) := by positivity
  have hp1 : 1 / (1 + c) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  intro m
  induction m with
  | zero =>
      intro r hr
      rcases Nat.le_zero.mp hr with rfl
      rw [clockRaceProb_zero, walkSurviveProb_zero hp0 hp1]
  | succ m ihm =>
      intro r hr
      induction r with
      | zero => rw [clockRaceProb_zero, walkSurviveProb_zero hp0 hp1]
      | succ r ihr =>
          rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hr) with hrm | hlt
          · subst hrm
            rw [clockRaceProb_succ_self hc r, ihr (Nat.le_succ r),
              walkSurviveProb_succ_self hp0 hp1 r]
          · rw [clockRaceProb_succ_succ_of_lt hc hlt, ihr (Nat.le_succ_of_le hlt.le),
              ihm (r + 1) hlt, walkSurviveProb_succ_succ_of_lt hp0 hp1 hlt]

/-- **Clock race = Rademacher ballot walk survival** (`main2.tex:150-151, 179-181`):
for any $\kappa > 0$ and $m \ge 1$, the competing exponential clock race probability equals the
survival probability $\{S_1 \ge 0, \dots, S_{\tau_m} \ge 0\}$ of the `rademacherBiasMeasure p`
walk with $p = 1 / (1 + \kappa^2)$. -/
theorem expMeasure_prod_clockRace_eq_walk_survival {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin m ↦ expMeasure 1)).real
      {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k : Fin m,
        κ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.2 j) <
          κ⁻¹ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.1 j)} =
      (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure (1 / (1 + κ ^ 2))).real
        {Y : ℕ → ℤ | ∃ N : ℕ, blackBallHittingTime Y m = (N : ℕ∞) ∧
          ∀ k ≤ N, 0 ≤ walkPrefixSum Y k} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hc : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hp0 : 0 ≤ 1 / (1 + κ ^ 2) := by positivity
  have hp1 : 1 / (1 + κ ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hae_fst := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi fun _ : Fin m ↦ expMeasure 1)
    (ν := Measure.pi fun _ : Fin m ↦ expMeasure 1)).ae (ae_all_pos_pi_expMeasure m)
  have hae_snd := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun _ : Fin m ↦ expMeasure 1)
    (ν := Measure.pi fun _ : Fin m ↦ expMeasure 1)).ae (ae_all_pos_pi_expMeasure m)
  have hae_eq :
      ({p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k : Fin m,
        κ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.2 j) <
          κ⁻¹ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.1 j)} :
        Set ((Fin m → ℝ) × (Fin m → ℝ))) =ᵐ[
          (Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin m ↦ expMeasure 1)]
      clockRaceSet (κ ^ 2) m m := by
    filter_upwards [hae_fst, hae_snd] with ⟨x, y⟩ hx hy
    simp only [clockRaceSet, Nat.sub_self, add_zero, Fin.le_iff_val_le_val, mem_ofPred_eq]
    rw [iff_true_intro hx, iff_true_intro hy, true_and, true_and]
    refine forall_congr' fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := mul_lt_mul_of_pos_left h hκ
      have h1 : κ * (κ * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k.val), y j) =
          κ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k.val), y j := by ring
      have h2 : κ * (κ⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ k.val), x i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ k.val), x i := by
        rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
      rwa [h1, h2] at hmul
    · have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hκ)
      have h1 : κ⁻¹ * (κ ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k.val), y j) =
          κ * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ k.val), y j := by
        rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      rwa [h1] at hmul
  have hprob :
      ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin m ↦ expMeasure 1)).real
        {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k : Fin m,
          κ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.2 j) <
            κ⁻¹ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.1 j)} =
        clockRaceProb (κ ^ 2) m m := by
    unfold clockRaceProb; rw [measureReal_def, measureReal_def, measure_congr hae_eq]
  rw [hprob, clockRaceProb_eq_walkSurviveProb hc m m le_rfl,
    walkSurviveProb_self_eq_upto_hittingTime hp0 hp1 m]

/-- **Clock race evaluation via the weak ballot theorem** (`main2.tex:146-153, 179-182`):
for any $\kappa > 0$ and $m \ge 1$, the probability under i.i.d. unit-rate exponential
inter-arrival vectors $(e_1, e_2) \sim \mathrm{Exp}(1)^{\otimes m} \otimes
\mathrm{Exp}(1)^{\otimes m}$ that $\kappa \sum_{j \le k} e_{2,j} < \kappa^{-1} \sum_{j \le k}
e_{1,j}$ holds for all $k \in \mathrm{Fin}\, m$ equals the ballot walk sum
$p^m \sum_{w=0}^{m-1} (1 - p)^w \frac{m - w}{m} \binom{m + w - 1}{m - 1}$ with
$p = \frac{1}{1 + \kappa^2}$. -/
theorem expMeasure_prod_clockRace_eq_ballot_sum {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (hm : 1 ≤ m) :
    ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin m ↦ expMeasure 1)).real
      {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k : Fin m,
        κ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.2 j) <
          κ⁻¹ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.1 j)} =
      (1 / (1 + κ ^ 2)) ^ m * ∑ w ∈ Finset.range m,
        (1 - 1 / (1 + κ ^ 2)) ^ w * (((m : ℝ) - w) / m) *
          ((m + w - 1).choose (m - 1) : ℝ) := by
  have hp0 : 0 ≤ 1 / (1 + κ ^ 2) := by positivity
  have hp1 : 1 / (1 + κ ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [sq_pos_of_pos hκ]) (by positivity)
  rw [expMeasure_prod_clockRace_eq_walk_survival hκ m,
    infinitePi_walkPrefixSum_nonneg_upto_hittingTime hp0 hp1 hm]

/-- Specialization of `expMeasure_prod_clockRace_eq_ballot_sum` to the drift parameter
$\kappa(\mu) = (\sqrt{2 + \mu^2} - \mu) / \sqrt{2}$ and success probability
$p(\mu) = \frac{1}{1 + \kappa(\mu)^2}$ (`main2.tex:123, 134, 179-182`). -/
theorem expMeasure_prod_clockRace_driftParamKappa_eq_ballot_sum
    (μ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((Measure.pi fun _ : Fin m ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin m ↦ expMeasure 1)).real
      {p : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k : Fin m,
        driftParamKappa μ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.2 j) <
          (driftParamKappa μ)⁻¹ * (∑ j ∈ Finset.univ.filter (· ≤ k), p.1 j)} =
      (driftSuccessProb μ) ^ m * ∑ w ∈ Finset.range m,
        (1 - driftSuccessProb μ) ^ w * (((m : ℝ) - w) / m) *
          ((m + w - 1).choose (m - 1) : ℝ) := by
  simpa only [driftSuccessProb_def] using
    expMeasure_prod_clockRace_eq_ballot_sum (driftParamKappa_pos μ) hm

/-- Integrating the persistence probability $\mathbb{P}\{\forall k \in \mathrm{Fin}\, m,\;
0 < B^{(\mu)}_{t_k}\}$ of drifted Brownian motion over i.i.d. unit-rate exponential inter-arrival
times $e \sim \mathrm{Exp}(1)^{\otimes m}$ yields the ballot walk closed form
$p(\mu)^m \sum_{w=0}^{m-1} (1 - p(\mu))^w \frac{m - w}{m} \binom{m + w - 1}{m - 1}$ for all
$m \ge 1$ (`main2.tex:135, 149-153, 179-182`). -/
theorem integral_prob_driftedBrownianMotion_pos_eq_ballot_sum
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (μ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ e : Fin m → ℝ,
        P.real {ω | ∀ k : Fin m,
          0 < driftedBrownianMotion B μ
            (∑ j ∈ Finset.univ.filter (· ≤ k), e j).toNNReal ω}
        ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) =
      (driftSuccessProb μ) ^ m * ∑ w ∈ Finset.range m,
        (1 - driftSuccessProb μ) ^ w * (((m : ℝ) - w) / m) *
          ((m + w - 1).choose (m - 1) : ℝ) := by
  rw [integral_prob_driftedBrownianMotion_pos_eq_expMeasure_prod hB μ m,
    expMeasure_prod_clockRace_driftParamKappa_eq_ballot_sum μ hm]

end Papers.arxiv_2505_12374
