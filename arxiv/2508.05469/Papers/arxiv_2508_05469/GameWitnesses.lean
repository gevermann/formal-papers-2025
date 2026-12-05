module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import Papers.arxiv_2508_05469.TvdAndChannels
public import Papers.arxiv_2508_05469.Game

/-!
# Collapse Lemma, Three-Agent Witness, Relabeling Invariance, and Strict-DSIC Counterexample

This module formalizes the constant-kernel collapse lemma, the three-agent correlated binary
elicitation witness, measurable-equivalence relabeling invariance for $f$-mutual information, and
the strict-DSIC counterexample from Zachary Robertson and Sanmi Koyejo, *Let's Measure Information
Step-by-Step: AI-Based Evaluation Beyond Vibes* (`arXiv:2508.05469v4`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fMutualInfo_const_kernel_fst`: collapsing the first coordinate via a constant deterministic
  kernel reduces $f$-mutual information to zero when `f 1 = 0`.
* `threeAgent_symmetricBool_elicitation_witness`: three-agent correlated binary elicitation witness
  built from `balancedSymmChannel`, showing finite truthful overseer objective `3 / 2` and positive
  finite truthful agent utility `1 / 2` versus `0` under any constant collapse.
* `fMutualInfo_map_measurableEquiv`, `fMutualInfo_map_prodCongr`,
  `fMutualInfoRV_comp_measurableEquiv`: invariance of $f$-mutual information under measurable
  relabeling bijections.
* `erratum_dsic_strictness_counterexample`, `dsic_strictness_refuted`: explicit counterexample
  on `balancedSymmChannel` with $f(t) = (t - 1)^2$ showing that `Bool.not ≠ id` matches truthful
  identity reporting, and formal negation of the universal strict-DSIC uniqueness claim.

## Source correspondence

Formalizes `Lets_Measure.tex` (`arXiv:2508.05469v4`):
- `\label{sec:info-elicitation}` (Eq. `(2)`) and `\label{sec:incentiveQuality}`
  (Gaming-Resistance $\Rightarrow$ DPI, From GR to DSIC): collapse, relabeling invariance, and
  three-agent binary witness.

## Formalization notes

* In `\label{sec:incentiveQuality}` ("From GR to DSIC", `Lets_Measure.tex:230`,
  `arXiv:2508.05469v4`), the uniqueness claim for strictly convex $f$ and non-degenerate signals
  does not hold for deterministic relabeling bijections: `erratum_dsic_strictness_counterexample`
  constructs an explicit full-support balanced binary channel `balancedSymmChannel` and strictly
  convex, continuous-at-$0$, nowhere-constant generator $f(t) = (t - 1)^2$ where `Bool.not ≠ id`
  achieves the exact same score and affine utility as `id`. Non-vacuity of the standing game
  hypotheses is witnessed by `threeAgent_symmetricBool_elicitation_witness`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-! ### Collapse, three-agent witness, relabeling invariance, and strict-DSIC counterexample -/

section CollapseWitnessAndRelabeling

/-- Collapsing the first coordinate via a constant deterministic kernel reduces $f$-mutual
information to zero whenever `f 1 = 0`. -/
theorem fMutualInfo_const_kernel_fst
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (c : γ)
    (θ₂ : Kernel β δ) [IsMarkovKernel θ₂] :
    fMutualInfo f
        (((Kernel.deterministic (fun _ : α ↦ c) measurable_const : Kernel α γ) ∥ₖ θ₂) ∘ₘ ρ) =
      0 := by
  have hprod :
      ((Kernel.deterministic (fun _ : α ↦ c) measurable_const : Kernel α γ) ∥ₖ θ₂) ∘ₘ ρ =
        (Measure.dirac c).prod (θ₂ ∘ₘ ρ.snd) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hm : Measurable (fun p : α × β ↦ θ₂ p.2 t) :=
      (Kernel.measurable_coe θ₂ ht).comp measurable_snd
    rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _),
      show ∫⁻ p : α × β,
          ((Kernel.deterministic (fun _ : α ↦ c) measurable_const : Kernel α γ) ∥ₖ θ₂) p
            (s ×ˢ t) ∂ρ =
        ∫⁻ p : α × β, (Measure.dirac c s) * (θ₂ p.2 t) ∂ρ from
        lintegral_congr fun p ↦ by
          rw [Kernel.parallelComp_apply_prod, Kernel.deterministic_apply],
      lintegral_const_mul (Measure.dirac c s) hm,
      ← MeasureTheory.lintegral_map (Kernel.measurable_coe θ₂ ht) measurable_snd,
      ← Measure.snd, ← Measure.bind_apply ht (Kernel.aemeasurable _)]
  rw [hprod, fMutualInfo_prod hf1]

/-- **Three-agent correlated binary elicitation witness**: there exists a joint probability
measure `P` on `Fin 3 → Bool` (with pairwise signal laws `ρ i j := P.map (fun y ↦ (y i, y j))`)
such that under TVD-MI payments with truthful reporting `θ_id := fun _ ↦ Kernel.id`, the
overseer objective equals `ENNReal.ofReal (3 / 2)` (finite and strictly positive), every agent
`i : Fin 3` attains strictly positive finite truthful utility `1 / 2`, and every constant collapsed
deviation yields `0 < 1 / 2`. -/
theorem threeAgent_symmetricBool_elicitation_witness :
    ∃ (P : Measure (Fin 3 → Bool)),
      IsProbabilityMeasure P ∧
      let ρ : Fin 3 → Fin 3 → Measure (Bool × Bool) :=
        fun i j ↦ P.map (fun y ↦ (y i, y j))
      let θ_id : Fin 3 → Kernel Bool Bool := fun _ ↦ Kernel.id
      overseerScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id = ENNReal.ofReal (3 / 2) ∧
        0 < overseerScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id ∧
        overseerScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id < ⊤ ∧
        ∀ i : Fin 3,
          agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id 1 0 i = 1 / 2 ∧
          0 < agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id 1 0 i ∧
          ∀ c : Bool,
            agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ
              (Function.update θ_id i (Kernel.deterministic (fun _ ↦ c) measurable_const))
              1 0 i = 0 ∧
            agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ
              (Function.update θ_id i (Kernel.deterministic (fun _ ↦ c) measurable_const))
              1 0 i < agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id 1 0 i := by
  classical
  let w : (Fin 3 → Bool) → ℝ :=
    fun y ↦ if y 0 = y 1 ∧ y 1 = y 2 then (5 / 16 : ℝ) else (1 / 16 : ℝ)
  have hw : ∀ y, 0 ≤ w y := fun y ↦ by dsimp only [w]; split_ifs <;> norm_num
  let vec3 : Bool × Bool × Bool → Fin 3 → Bool :=
    fun t k ↦ if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2
  let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1, y 2)
      invFun := vec3
      left_inv := fun y ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum : ∑ y : Fin 3 → Bool, w y = 1 := by
    rw [← Equiv.sum_comp e3.symm]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [w, e3, vec3]
    norm_num
  let P : Measure (Fin 3 → Bool) := finWeightMeasure w
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_finWeightMeasure hw hsum
  have hpair_eq : ∀ {i j : Fin 3}, i ≠ j →
      P.map (fun y ↦ (y i, y j)) = balancedSymmChannel := by
    intro i j hij
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal]
    congr 1
    rw [finWeightMeasure_map_real_singleton hw hsum, balancedSymmChannel_real_singleton,
      ← Equiv.sum_comp e3.symm]
    rcases p with ⟨a, b⟩
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      cases a <;> cases b <;>
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool] <;>
        dsimp only [w, e3, vec3] <;>
        norm_num
  let ρ : Fin 3 → Fin 3 → Measure (Bool × Bool) := fun i j ↦ P.map (fun y ↦ (y i, y j))
  let θ_id : Fin 3 → Kernel Bool Bool := fun _ ↦ Kernel.id
  have hid_pair (i j : Fin 3) : pairReportLaw ρ θ_id i j = ρ i j := by
    rw [pairReportLaw_def]
    dsimp only [θ_id]
    rw [Kernel.id_parallelComp_id, Measure.id_comp]
  have hpair_mi {i j : Fin 3} (hij : i ≠ j) :
      fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id i j) =
        ENNReal.ofReal (1 / 4) := by
    rw [hid_pair]
    dsimp only [ρ]
    rw [hpair_eq hij, ← tvdMutualInfo_def, balancedSymmChannel_tvdMutualInfo]
  have hscore_id (i : Fin 3) :
      agentScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id i = ENNReal.ofReal (1 / 2) := by
    rw [agentScoreENN_def]
    have hcongr :
        ∑ j ∈ Finset.univ.erase i,
            fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id i j) =
          ∑ _j ∈ Finset.univ.erase i, ENNReal.ofReal (1 / 4) :=
      Finset.sum_congr rfl fun j hj ↦ hpair_mi (Finset.ne_of_mem_erase hj).symm
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, show (3 - 1 : ℕ) = 2 from rfl, nsmul_eq_mul,
      Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hov_eq :
      overseerScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id = ENNReal.ofReal (3 / 2) := by
    rw [overseerScoreENN_eq_sum_agentScoreENN]
    simp_rw [hscore_id]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hov_pos : 0 < overseerScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id := by
    rw [overseerScoreENN_def]
    have h01 : (0 : ℝ≥0∞) < fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id 0 1) := by
      rw [hpair_mi (by decide), ENNReal.ofReal_pos]
      norm_num
    have h1 :
        fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id 0 1) ≤
          ∑ j ∈ Finset.univ.erase (0 : Fin 3),
            fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id 0 j) :=
      Finset.single_le_sum
        (f := fun j : Fin 3 ↦ fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id 0 j))
        (fun _ _ ↦ zero_le) (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
    have h2 :
        (∑ j ∈ Finset.univ.erase (0 : Fin 3),
            fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id 0 j)) ≤
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id i j) :=
      Finset.single_le_sum
        (f := fun i : Fin 3 ↦ ∑ j ∈ Finset.univ.erase i,
          fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) (pairReportLaw ρ θ_id i j))
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 3))
    exact h01.trans_le (h1.trans h2)
  have hov_lt : overseerScoreENN (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id < ⊤ := by
    rw [overseerScoreENN_def, lt_top_iff_ne_top, ENNReal.sum_ne_top]
    intro i _
    rw [ENNReal.sum_ne_top]
    intro j _
    rw [hid_pair, ← tvdMutualInfo_def]
    exact tvdMutualInfo_ne_top (ρ i j)
  refine ⟨P, hP, hov_eq, hov_pos, hov_lt, fun i ↦ ?_⟩
  have hut_id : agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ θ_id 1 0 i = 1 / 2 := by
    rw [agentAffineUtility_def, hscore_id i, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨hut_id, by linarith, fun c ↦ ?_⟩
  have hconst_zero :
      agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ
        (Function.update θ_id i (Kernel.deterministic (fun _ ↦ c) measurable_const)) 1 0 i =
        0 := by
    rw [agentAffineUtility_def, agentScoreENN_def]
    have h0 :
        ∑ j ∈ Finset.univ.erase i,
            fMutualInfo (fun t : ℝ ↦ |t - 1| / 2)
              (pairReportLaw ρ
                (Function.update θ_id i (Kernel.deterministic (fun _ ↦ c) measurable_const))
                i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [pairReportLaw_def, Function.update_self,
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact fMutualInfo_const_kernel_fst (by simp) (ρ i j) c (θ_id j)
    rw [h0, ENNReal.toReal_zero]
    norm_num
  exact ⟨hconst_zero, by linarith⟩

/-- **Relabeling invariance (product of measurable equivalences)**: $f$-mutual information is
preserved identically under `Prod.map e₁ e₂` for any measurable equivalences `e₁ : α ≃ᵐ γ` and
`e₂ : β ≃ᵐ δ`, proven via the two-sided data-processing inequality. -/
theorem fMutualInfo_map_measurableEquiv
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    fMutualInfo f (ρ.map (Prod.map e₁ e₂)) = fMutualInfo f ρ := by
  refine le_antisymm (fMutualInfo_map_prodMap_le hf hf1 ρ e₁.measurable e₂.measurable) ?_
  have hcomp :
      (ρ.map (Prod.map e₁ e₂)).map (Prod.map e₁.symm e₂.symm) = ρ := by
    rw [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
      (e₁.measurable.prodMap e₂.measurable)]
    have hid : (Prod.map e₁.symm e₂.symm ∘ Prod.map e₁ e₂) = id := by
      ext ⟨a, b⟩ <;> simp
    rw [hid, Measure.map_id]
  calc
    fMutualInfo f ρ
        = fMutualInfo f ((ρ.map (Prod.map e₁ e₂)).map (Prod.map e₁.symm e₂.symm)) := by
          rw [hcomp]
    _ ≤ fMutualInfo f (ρ.map (Prod.map e₁ e₂)) :=
          fMutualInfo_map_prodMap_le hf hf1 _ e₁.symm.measurable e₂.symm.measurable

/-- **Relabeling invariance (`MeasurableEquiv.prodCongr` form)**. -/
theorem fMutualInfo_map_prodCongr
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    fMutualInfo f (ρ.map (e₁.prodCongr e₂)) = fMutualInfo f ρ :=
  fMutualInfo_map_measurableEquiv hf hf1 ρ e₁ e₂

/-- **Relabeling invariance (random-variable form)**. -/
theorem fMutualInfoRV_comp_measurableEquiv
    {α β γ δ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    fMutualInfoRV f (e₁ ∘ X) (e₂ ∘ Y) P = fMutualInfoRV f X Y P := by
  have hmap : (P.map fun ω ↦ (e₁ (X ω), e₂ (Y ω))) =
      (P.map fun ω ↦ (X ω, Y ω)).map (Prod.map e₁ e₂) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (e₁.measurable.prodMap e₂.measurable).aemeasurable (hX.prodMk hY)]
    rfl
  rw [fMutualInfoRV_def, fMutualInfoRV_def]
  change fMutualInfo f (P.map fun ω ↦ (e₁ (X ω), e₂ (Y ω))) = _
  rw [hmap]
  exact fMutualInfo_map_measurableEquiv hf hf1 _ e₁ e₂

/-- **Counterexample to strict DSIC under strictly convex $f$**: even for the strictly convex,
continuous-at-$0$, nowhere-constant generator $f(t) = (t - 1)^2$ ($f(1) = 0$) and the
full-support balanced binary channel `P` with `0 < (fMutualInfo f P).toReal` and
`fMutualInfo f P < ⊤`, the fixed-point-free permutation `Bool.not` (`Bool.not ≠ id`) attains the
exact same 2-agent score and affine utility as truthful identity reporting. -/
theorem erratum_dsic_strictness_counterexample :
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let P : Measure (Bool × Bool) := balancedSymmChannel
    let ρ : Fin 2 → Fin 2 → Measure (Bool × Bool) :=
      fun i j ↦ P.map fun p ↦ (if i = 0 then p.1 else p.2, if j = 0 then p.1 else p.2)
    let Y : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    let hnot_meas : Measurable Bool.not := fun _ _ ↦ (Set.to_countable _).measurableSet
    let θ_id : Fin 2 → Kernel Bool Bool := fun _ ↦ Kernel.id
    let θ_not : Fin 2 → Kernel Bool Bool :=
      Function.update θ_id 0 (Kernel.deterministic Bool.not hnot_meas)
    StrictConvexOn ℝ Set.univ f ∧ f 1 = 0 ∧ IsProbabilityMeasure P ∧
      0 < fMutualInfo f P ∧ fMutualInfo f P < ⊤ ∧ 0 < (fMutualInfo f P).toReal ∧
      (∀ b : Bool, Bool.not b ≠ b) ∧ Bool.not ≠ id ∧
      Kernel.deterministic Bool.not hnot_meas ≠ Kernel.id ∧
      agentAffineUtility f ρ θ_not 1 0 0 = agentAffineUtility f ρ θ_id 1 0 0 ∧
      agentScoreRV f Y (Function.update (fun _ ↦ id) 0 Bool.not) P 0 =
        agentScoreRV f Y (fun _ ↦ id) P 0 ∧
      0 < agentAffineUtility f ρ θ_id 1 0 0 ∧
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      (∀ a b : ℝ, a < b → ¬ ∀ x ∈ Set.Icc a b, f x = f a) ∧
      (∀ a b : Bool, 0 < P.real {(a, b)}) := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let P : Measure (Bool × Bool) := balancedSymmChannel
  let ρ : Fin 2 → Fin 2 → Measure (Bool × Bool) :=
    fun i j ↦ P.map fun p ↦ (if i = 0 then p.1 else p.2, if j = 0 then p.1 else p.2)
  let Y : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
  let hnot_meas : Measurable Bool.not := fun _ _ ↦ (Set.to_countable _).measurableSet
  let θ_id : Fin 2 → Kernel Bool Bool := fun _ ↦ Kernel.id
  let θ_not : Fin 2 → Kernel Bool Bool :=
    Function.update θ_id 0 (Kernel.deterministic Bool.not hnot_meas)
  have hP : IsProbabilityMeasure P := inferInstance
  have hmi_eq : fMutualInfo f P = ENNReal.ofReal (1 / 4) := balancedSymmChannel_chiSqMutualInfo
  have hmi_pos : 0 < fMutualInfo f P := by
    rw [hmi_eq, ENNReal.ofReal_pos]; norm_num
  have hmi_lt : fMutualInfo f P < ⊤ := by
    rw [hmi_eq]; exact ENNReal.ofReal_lt_top
  have hmi_real_pos : 0 < (fMutualInfo f P).toReal := by
    rw [hmi_eq, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hnot_fix : ∀ b : Bool, Bool.not b ≠ b := fun b ↦ by cases b <;> decide
  have hnot_ne_id : Bool.not ≠ id := fun h ↦ hnot_fix true (congrArg (fun φ ↦ φ true) h)
  have hk_ne : Kernel.deterministic Bool.not hnot_meas ≠ Kernel.id := fun h ↦ by
    have htrue := DFunLike.congr_fun h true
    rw [Kernel.deterministic_apply, Kernel.id_apply] at htrue
    have hdir := congrArg (fun μ : Measure Bool ↦ μ {false}) htrue
    simp at hdir
  have hρ01 : ρ 0 1 = P := by
    dsimp only [ρ]
    rw [show (fun p : Bool × Bool ↦
        (if (0 : Fin 2) = 0 then p.1 else p.2, if (1 : Fin 2) = 0 then p.1 else p.2)) = id from
      funext fun ⟨_, _⟩ ↦ rfl, Measure.map_id]
  let he₁ : Bool ≃ᵐ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      measurable_toFun := hnot_meas
      measurable_invFun := hnot_meas }
  have hpair_not :
      pairReportLaw ρ θ_not 0 1 = P.map (Prod.map he₁ (MeasurableEquiv.refl Bool)) := by
    rw [pairReportLaw_def, show θ_not 0 = Kernel.deterministic Bool.not hnot_meas from rfl,
      show θ_not 1 = Kernel.id from rfl, hρ01, Kernel.id,
      Kernel.deterministic_parallelComp_deterministic, Measure.deterministic_comp_eq_map]
    congr 2
  have hpair_id : pairReportLaw ρ θ_id 0 1 = P := by
    rw [pairReportLaw_def]
    dsimp only [θ_id]
    rw [Kernel.id_parallelComp_id, Measure.id_comp, hρ01]
  have heq_erase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have hut_eq : agentAffineUtility f ρ θ_not 1 0 0 = agentAffineUtility f ρ θ_id 1 0 0 := by
    rw [agentAffineUtility_def, agentAffineUtility_def, agentScoreENN_def, agentScoreENN_def,
      heq_erase, Finset.sum_singleton, Finset.sum_singleton, hpair_not, hpair_id,
      fMutualInfo_map_measurableEquiv convexOn_sq_sub_one_Ioi (by simp) P he₁
        (MeasurableEquiv.refl Bool)]
  have hrv_eq :
      agentScoreRV f Y (Function.update (fun _ ↦ id) 0 Bool.not) P 0 =
        agentScoreRV f Y (fun _ ↦ id) P 0 := by
    rw [agentScoreRV_def, agentScoreRV_def, heq_erase, Finset.sum_singleton, Finset.sum_singleton]
    have hleft :
        ((Function.update (fun _ : Fin 2 ↦ (id : Bool → Bool)) 0 Bool.not 0) ∘ Y 0) =
          he₁ ∘ Y 0 := by
      rw [Function.update_self]
      ext ω
      rfl
    have hright :
        ((Function.update (fun _ : Fin 2 ↦ (id : Bool → Bool)) 0 Bool.not 1) ∘ Y 1) =
          (MeasurableEquiv.refl Bool) ∘ Y 1 := by
      rw [Function.update_of_ne (by decide)]
      ext ω
      rfl
    rw [hleft, hright]
    exact fMutualInfoRV_comp_measurableEquiv convexOn_sq_sub_one_Ioi (by simp)
      measurable_fst.aemeasurable measurable_snd.aemeasurable he₁ (MeasurableEquiv.refl Bool)
  have hut_pos : 0 < agentAffineUtility f ρ θ_id 1 0 0 := by
    rw [agentAffineUtility_def, agentScoreENN_def, heq_erase, Finset.sum_singleton, hpair_id]
    linarith
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hcont : Continuous f := by fun_prop
    exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hnowhere : ∀ a b : ℝ, a < b → ¬ ∀ x ∈ Set.Icc a b, f x = f a := by
    intro a b hab hconst
    have hb : (b - 1) ^ 2 = (a - 1) ^ 2 := hconst b ⟨hab.le, le_rfl⟩
    have hm : ((a + b) / 2 - 1) ^ 2 = (a - 1) ^ 2 :=
      hconst ((a + b) / 2) ⟨by linarith, by linarith⟩
    have hprod : (b - a) * (a + b - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hba | hab2
    · linarith
    · have h1 : (a - 1) ^ 2 = 0 := by
        calc
          (a - 1) ^ 2 = ((a + b) / 2 - 1) ^ 2 := hm.symm
          _ = 0 := by rw [show (a + b) / 2 - 1 = (a + b - 2) / 2 by ring, hab2]; norm_num
      have ha1 : a = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      linarith
  have hsupp : ∀ a b : Bool, 0 < P.real {(a, b)} := by
    intro a b
    dsimp only [P]
    rw [balancedSymmChannel_real_singleton]
    split_ifs <;> norm_num
  exact ⟨strictConvexOn_sq_sub_one, by simp, hP, hmi_pos, hmi_lt, hmi_real_pos, hnot_fix,
    hnot_ne_id, hk_ne, hut_eq, hrv_eq, hut_pos, hcont0, hnowhere, hsupp⟩

/-- **Formal refutation of the strict-DSIC uniqueness claim** (`Lets_Measure.tex:230`):
even for a strictly convex generator `f` on `ℝ` (`f 1 = 0`, right-continuous at `0`, nowhere
constant), a full-support binary channel `P` on `Bool × Bool` with `0 < fMutualInfo f P < ⊤`,
and positive affine scaling `a > 0`, truthful reporting `Kernel.id` is not the unique
utility-maximizing strategy. -/
theorem dsic_strictness_refuted :
    ¬ (∀ (f : ℝ → ℝ), StrictConvexOn ℝ Set.univ f → f 1 = 0 →
        Tendsto f (𝓝[>] 0) (𝓝 (f 0)) →
        (∀ a b : ℝ, a < b → ¬ ∀ x ∈ Set.Icc a b, f x = f a) →
        ∀ (P : Measure (Bool × Bool)) [IsProbabilityMeasure P],
        (∀ a b : Bool, 0 < P.real {(a, b)}) →
        0 < fMutualInfo f P → fMutualInfo f P < ⊤ →
        ∀ (a b : ℝ), 0 < a →
        let ρ : Fin 2 → Fin 2 → Measure (Bool × Bool) :=
          fun i j ↦ P.map fun p ↦ (if i = 0 then p.1 else p.2, if j = 0 then p.1 else p.2)
        let θ_id : Fin 2 → Kernel Bool Bool := fun _ ↦ Kernel.id
        ∀ (θ₀ : Kernel Bool Bool) [IsMarkovKernel θ₀],
          agentAffineUtility f ρ (Function.update θ_id 0 θ₀) a b 0 =
            agentAffineUtility f ρ θ_id a b 0 →
          θ₀ = Kernel.id) := by
  intro h
  obtain ⟨hscvx, hf1, hP, hmi_pos, hmi_lt, _, _, _, hk_ne, hut_eq, _, _, hcont0, hnowhere, hsupp⟩ :=
    erratum_dsic_strictness_counterexample
  let hnot_meas : Measurable Bool.not := fun _ _ ↦ (Set.to_countable _).measurableSet
  exact hk_ne (h (fun t ↦ (t - 1) ^ 2) hscvx hf1 hcont0 hnowhere balancedSymmChannel hsupp
    hmi_pos hmi_lt 1 0 one_pos (Kernel.deterministic Bool.not hnot_meas) hut_eq)

end CollapseWitnessAndRelabeling

end Papers.arxiv_2508_05469
