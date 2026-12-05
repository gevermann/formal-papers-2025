module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17379.CondDistribChainRule

/-!
# Identification of $\Psi_1^g$ and $\Psi_2^g$ under $\mathcal{M}_1$ and $\mathcal{M}_2$

Proves the longitudinal $g$-formula identification theorems for $\Psi_1^g$ and $\Psi_2^g$ under
causal model classes $\mathcal{M}_1$ and $\mathcal{M}_2$ (Propositions 2 and 3, `\label{eq:ident}`
and `\label{prop:model2}`) and the corresponding average causal contrasts in Section 5 of Lan Wen,
Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring events like treatments"*
(`arXiv:2511.17379v1`).

## Main declarations

- `Papers.arxiv_2511_17379.psi1_eq_gFormula_of_isInClassM1`,
  `Papers.arxiv_2511_17379.causalContrast1_eq_gFormula_sub`
- `Papers.arxiv_2511_17379.psi2_eq_gFormula_of_nuisanceAssumptions`,
  `Papers.arxiv_2511_17379.psi2_eq_gFormula_of_isInClassM2`,
  `Papers.arxiv_2511_17379.psi1_eq_gFormula_of_isInClassM1_or_isInClassM2`,
  `Papers.arxiv_2511_17379.causalContrast2_eq_gFormula_sub`

## Source correspondence

- `newmain.tex:612-619`: `psi1_eq_gFormula_of_isInClassM1`,
  `causalContrast1_eq_gFormula_sub`.
- `newmain.tex:658-661`: `psi2_eq_gFormula_of_nuisanceAssumptions`,
  `psi2_eq_gFormula_of_isInClassM2`, `psi1_eq_gFormula_of_isInClassM1_or_isInClassM2`,
  `causalContrast2_eq_gFormula_sub`.

## Formalization Notes

- `newmain.tex:603,650`: Identification holds under the repaired $A_{k-1}$-indexed treatment
  exchangeability assumptions (`CondTreatmentExchangeableElim`, `CondTreatmentExchangeableNat`);
  see `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

section IdentificationM1M2

variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ℒ 𝒜 : ℕ → Type*} [∀ i, MeasurableSpace (ℒ i)] [∀ i, MeasurableSpace (𝒜 i)]

private lemma measurable_decide_exists_true [Countable J] :
    Measurable (fun f : J → Bool ↦ by classical exact decide (∃ j : J, f j = true)) := by
  classical
  let φ : (J → Bool) → Bool := fun f ↦ decide (∃ j : J, f j = true)
  have hset : MeasurableSet {f : J → Bool | φ f = true} := by
    have heq : {f : J → Bool | φ f = true} =
        ⋃ j : J, (fun f : J → Bool ↦ f j) ⁻¹' {true} := by
      ext f; simp [φ]
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ measurable_pi_apply j (measurableSet_singleton true)
  have hite : φ = fun f ↦ if f ∈ {f' | φ f' = true} then true else false := by
    ext f
    rcases Bool.eq_false_or_eq_true (φ f) with h | h <;> simp_all
  change Measurable φ
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

omit [∀ m, MeasurableSpace (𝒜 m)] in
private lemma condIndepNonObs_of_censoringExchangeable [Countable J] {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ}
    (hCE : CondCensoringExchangeable P L A C Y Y_elim g K) :
    ∀ k, 1 ≤ k → k ≤ K →
      CondIndepOn P (futureFrom (Y_elim g) k K) (nonObsIndicator C k)
        (histUpTo L (k - 1)) (stratumActUncens A C Y g k) := by
  rw [condCensoringExchangeable_iff] at hCE
  intro k hk1 hkK
  have hcomp : nonObsIndicator C k =
      (fun f : J → Bool ↦ by classical exact decide (∃ j : J, f j = true)) ∘
        fun ω j ↦ C k j ω := by
    ext ω
    rw [Function.comp_apply, Bool.eq_iff_iff]
    simp [nonObsIndicator_eq_true_iff]
  rw [hcomp]
  simpa only [Function.id_comp] using
    (hCE k hk1 hkK).comp measurable_id measurable_decide_exists_true

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [∀ m, MeasurableSpace (𝒜 m)] in
private lemma mem_stratumPreOutcome_adherent_uncens {A : (m : ℕ) → Ω → 𝒜 m}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ} (hk1 : 1 ≤ k)
    {ω : Ω} (hω : ω ∈ stratumPreOutcome A C Y g k) :
    (∀ m < k, A m ω = g m) ∧ (∀ m ≤ k, ∀ j, C m j ω = false) := by
  rw [mem_stratumPreOutcome_iff, mem_stratumActUncens_iff, mem_stratumSurvUncens_iff] at hω
  rcases hω with ⟨⟨⟨_, hA, hC⟩, hAk⟩, hCk⟩
  refine ⟨fun m hmk ↦ ?_, fun m hmk ↦ nonObsIndicator_eq_false_iff.mp ?_⟩
  · by_cases hm : m = k - 1
    · exact hm ▸ hAk
    · exact hA m (by omega)
  · by_cases hm : m = k
    · exact hm ▸ hCk
    · exact hC m (by omega)

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] in
private lemma futureFrom_eval_eq {Y_pot : ℕ → Ω → Bool} {k K n : ℕ} (hkn : k ≤ n) (hnK : n ≤ K) :
    (fun f : ((i : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ↦
      f ⟨⟨n, by omega⟩, hkn⟩) ∘ futureFrom Y_pot k K = Y_pot n := by
  ext ω
  simp [futureFrom_apply]

private lemma condDistrib_pot_ae_eq_gFormulaStage [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsFiniteMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y Y_pot : ℕ → Ω → Bool} {g : (i : ℕ) → 𝒜 i} {K : ℕ}
    (hY_pot_surv : IsSurvivalProcess Y_pot)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_pot : ∀ m, Measurable (Y_pot m))
    (hCI_nonObs : ∀ k, 1 ≤ k → k ≤ K →
      CondIndepOn P (futureFrom Y_pot k K) (nonObsIndicator C k)
        (histUpTo L (k - 1)) (stratumActUncens A C Y g k))
    (hCI_act : ∀ k, 1 ≤ k → k ≤ K →
      CondIndepOn P (futureFrom Y_pot k K) (A (k - 1))
        (histUpTo L (k - 1)) (stratumSurvUncens A C Y g (k - 1)))
    (hCons_Y : ∀ k, 1 ≤ k → k ≤ K → ∀ ω ∈ stratumPreOutcome A C Y g k, Y_pot k ω = Y k ω)
    (hPos : HasSequentialPositivity P L A C Y g K) :
    ∀ (r m : ℕ), m + r + 1 ≤ K →
      ∀ᵐ lbar ∂(P[|stratumSurvUncens A C Y g m]).map (covHist L m),
        (condDistrib (Y_pot (m + r + 1)) (covHist L m)
          (P[|stratumSurvUncens A C Y g m]) lbar).real {true} =
          gFormulaStage P L A C Y g m r lbar := by
  have hPosCov := hasSequentialPositivity_iff_covHist.mp hPos
  intro r
  induction r with
  | zero =>
      intro m hmK
      let S₀ := stratumSurvUncens A C Y g m
      let S₁ := stratumActUncens A C Y g (m + 1)
      let S₂ := stratumPreOutcome A C Y g (m + 1)
      let W := covHist L m
      have hW : Measurable W := measurable_covHist hL m
      have hS₀ : MeasurableSet S₀ := measurableSet_stratumSurvUncens hA hC hY g m
      have hS₁ : MeasurableSet S₁ := measurableSet_stratumActUncens hA hC hY g (m + 1)
      have hS₂ : MeasurableSet S₂ := measurableSet_stratumPreOutcome hA hC hY g (m + 1)
      have hS₁_eq : S₁ = S₀ ∩ A m ⁻¹' {g m} := by
        ext ω
        simp only [S₁, S₀, mem_stratumActUncens_iff, mem_inter_iff, mem_preimage,
          mem_singleton_iff]
        rfl
      have hS₂_eq : S₂ = S₁ ∩ nonObsIndicator C (m + 1) ⁻¹' {false} := by
        ext ω
        simp only [S₂, S₁, mem_stratumPreOutcome_iff, mem_inter_iff, mem_preimage,
          mem_singleton_iff]
      have hCI₁ : CondIndepOn P (Y_pot (m + 1)) (A m) W S₀ := by
        have hact : CondIndepOn P (futureFrom Y_pot (m + 1) K) (A m) (histUpTo L m) S₀ :=
          hCI_act (m + 1) (by omega) hmK
        have hc := hact.comp (measurable_pi_apply ⟨⟨m + 1, by omega⟩, le_rfl⟩) measurable_id
        rw [futureFrom_eval_eq (le_refl (m + 1)) hmK, Function.id_comp] at hc
        exact (condIndepOn_covHist_iff_histUpTo L m).mpr hc
      have hCI₂ : CondIndepOn P (Y_pot (m + 1)) (nonObsIndicator C (m + 1)) W S₁ := by
        have hno : CondIndepOn P (futureFrom Y_pot (m + 1) K) (nonObsIndicator C (m + 1))
            (histUpTo L m) S₁ := hCI_nonObs (m + 1) (by omega) hmK
        have hc := hno.comp (measurable_pi_apply ⟨⟨m + 1, by omega⟩, le_rfl⟩) measurable_id
        rw [futureFrom_eval_eq (le_refl (m + 1)) hmK, Function.id_comp] at hc
        exact (condIndepOn_covHist_iff_histUpTo L m).mpr hc
      have hpos₁ : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (S₀ ∩ W ⁻¹' D) →
          0 < (P[|S₀ ∩ W ⁻¹' D]) (A m ⁻¹' {g m}) := by
        intro D hD hPD
        have hp : 0 < (P[|S₀ ∩ W ⁻¹' D])
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false} :=
          hPosCov (m + 1) (by omega) hmK D hD hPD
        exact lt_of_lt_of_le hp (measure_mono fun _ hω ↦ hω.1)
      have hpos₂ : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (S₁ ∩ W ⁻¹' D) →
          0 < (P[|S₁ ∩ W ⁻¹' D]) (nonObsIndicator C (m + 1) ⁻¹' {false}) := by
        intro D hD hPD₁
        have hPD₀ : 0 < P (S₀ ∩ W ⁻¹' D) := by
          rw [hS₁_eq] at hPD₁
          exact lt_of_lt_of_le hPD₁ (measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩)
        have hp : 0 < (P[|S₀ ∩ W ⁻¹' D])
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false} :=
          hPosCov (m + 1) (by omega) hmK D hD hPD₀
        have hinter : 0 < P ((S₀ ∩ W ⁻¹' D) ∩
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false}) :=
          inter_pos_of_cond_ne_zero (hS₀.inter (hW hD)) hp.ne'
        have heq_set : (S₀ ∩ W ⁻¹' D) ∩
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false} =
            (S₁ ∩ W ⁻¹' D) ∩ (nonObsIndicator C (m + 1) ⁻¹' {false}) := by
          rw [hS₁_eq]
          ext ω
          simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
          tauto
        rw [heq_set] at hinter
        exact cond_pos_of_inter_ne_zero (hS₁.inter (hW hD)) hinter.ne'
      have hac₀₁ : (P[|S₀]).map W ≪ (P[|S₁]).map W := by
        rw [hS₁_eq]
        exact map_absolutelyContinuous_of_forall_cond_pos hW hS₀ hpos₁
      have hae₁ : ∀ᵐ lbar ∂(P[|S₀]).map W,
          (condDistrib (Y_pot (m + 1)) W (P[|S₁]) lbar).real {true} =
            (condDistrib (Y_pot (m + 1)) W (P[|S₀]) lbar).real {true} := by
        rw [hS₁_eq]
        exact condDistrib_bool_ae_eq_of_condIndepOn hCI₁ (hY_pot (m + 1)) (hA m) hW
          hS₀ (measurableSet_singleton (g m)) hpos₁
      have hae₂ : ∀ᵐ lbar ∂(P[|S₀]).map W,
          (condDistrib (Y_pot (m + 1)) W (P[|S₂]) lbar).real {true} =
            (condDistrib (Y_pot (m + 1)) W (P[|S₁]) lbar).real {true} := by
        refine hac₀₁ ?_
        rw [hS₂_eq]
        exact condDistrib_bool_ae_eq_of_condIndepOn hCI₂ (hY_pot (m + 1))
          (measurable_nonObsIndicator (hC (m + 1))) hW hS₁ (measurableSet_singleton false) hpos₂
      have hY_eq : Y_pot (m + 1) =ᵐ[P[|S₂]] Y (m + 1) :=
        ae_cond_of_forall_mem hS₂ (hCons_Y (m + 1) (by omega) hmK)
      have hcd_eq : condDistrib (Y_pot (m + 1)) W (P[|S₂]) =
          condDistrib (Y (m + 1)) W (P[|S₂]) :=
        condDistrib_congr_left hY_eq
      filter_upwards [hae₁, hae₂] with lbar h1 h2
      rw [Nat.add_zero, gFormulaStage_zero, ← h1, ← h2, hcd_eq, condSurvProb_def]
      rfl
  | succ r ih =>
      intro m hmK
      let S₀ := stratumSurvUncens A C Y g m
      let S₁ := stratumActUncens A C Y g (m + 1)
      let S₂ := stratumPreOutcome A C Y g (m + 1)
      let W := covHist L m
      let B_end := Y_pot (m + r + 2)
      have hW : Measurable W := measurable_covHist hL m
      have hS₀ : MeasurableSet S₀ := measurableSet_stratumSurvUncens hA hC hY g m
      have hS₁ : MeasurableSet S₁ := measurableSet_stratumActUncens hA hC hY g (m + 1)
      have hS₂ : MeasurableSet S₂ := measurableSet_stratumPreOutcome hA hC hY g (m + 1)
      have hS₁_eq : S₁ = S₀ ∩ A m ⁻¹' {g m} := by
        ext ω
        simp only [S₁, S₀, mem_stratumActUncens_iff, mem_inter_iff, mem_preimage,
          mem_singleton_iff]
        rfl
      have hS₂_eq : S₂ = S₁ ∩ nonObsIndicator C (m + 1) ⁻¹' {false} := by
        ext ω
        simp only [S₂, S₁, mem_stratumPreOutcome_iff, mem_inter_iff, mem_preimage,
          mem_singleton_iff]
      have hm1_le : m + 1 ≤ m + r + 2 := by omega
      have hmr2_le : m + r + 2 ≤ K := by omega
      have hCI₁ : CondIndepOn P B_end (A m) W S₀ := by
        have hact : CondIndepOn P (futureFrom Y_pot (m + 1) K) (A m) (histUpTo L m) S₀ :=
          hCI_act (m + 1) (by omega) (by omega)
        have hc := hact.comp (measurable_pi_apply ⟨⟨m + r + 2, by omega⟩, hm1_le⟩) measurable_id
        rw [futureFrom_eval_eq hm1_le hmr2_le, Function.id_comp] at hc
        exact (condIndepOn_covHist_iff_histUpTo L m).mpr hc
      have hCI₂ : CondIndepOn P B_end (nonObsIndicator C (m + 1)) W S₁ := by
        have hno : CondIndepOn P (futureFrom Y_pot (m + 1) K) (nonObsIndicator C (m + 1))
            (histUpTo L m) S₁ := hCI_nonObs (m + 1) (by omega) (by omega)
        have hc := hno.comp (measurable_pi_apply ⟨⟨m + r + 2, by omega⟩, hm1_le⟩) measurable_id
        rw [futureFrom_eval_eq hm1_le hmr2_le, Function.id_comp] at hc
        exact (condIndepOn_covHist_iff_histUpTo L m).mpr hc
      have hpos₁ : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (S₀ ∩ W ⁻¹' D) →
          0 < (P[|S₀ ∩ W ⁻¹' D]) (A m ⁻¹' {g m}) := by
        intro D hD hPD
        have hp : 0 < (P[|S₀ ∩ W ⁻¹' D])
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false} :=
          hPosCov (m + 1) (by omega) (by omega) D hD hPD
        exact lt_of_lt_of_le hp (measure_mono fun _ hω ↦ hω.1)
      have hpos₂ : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (S₁ ∩ W ⁻¹' D) →
          0 < (P[|S₁ ∩ W ⁻¹' D]) (nonObsIndicator C (m + 1) ⁻¹' {false}) := by
        intro D hD hPD₁
        have hPD₀ : 0 < P (S₀ ∩ W ⁻¹' D) := by
          rw [hS₁_eq] at hPD₁
          exact lt_of_lt_of_le hPD₁ (measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩)
        have hp : 0 < (P[|S₀ ∩ W ⁻¹' D])
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false} :=
          hPosCov (m + 1) (by omega) (by omega) D hD hPD₀
        have hinter : 0 < P ((S₀ ∩ W ⁻¹' D) ∩
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false}) :=
          inter_pos_of_cond_ne_zero (hS₀.inter (hW hD)) hp.ne'
        have heq_set : (S₀ ∩ W ⁻¹' D) ∩
            {ω | A m ω = g m ∧ nonObsIndicator C (m + 1) ω = false} =
            (S₁ ∩ W ⁻¹' D) ∩ (nonObsIndicator C (m + 1) ⁻¹' {false}) := by
          rw [hS₁_eq]
          ext ω
          simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
          tauto
        rw [heq_set] at hinter
        exact cond_pos_of_inter_ne_zero (hS₁.inter (hW hD)) hinter.ne'
      have hac₀₁ : (P[|S₀]).map W ≪ (P[|S₁]).map W := by
        rw [hS₁_eq]
        exact map_absolutelyContinuous_of_forall_cond_pos hW hS₀ hpos₁
      have hac₁₂ : (P[|S₁]).map W ≪ (P[|S₂]).map W := by
        rw [hS₂_eq]
        exact map_absolutelyContinuous_of_forall_cond_pos hW hS₁ hpos₂
      have hae₁ : ∀ᵐ lbar ∂(P[|S₀]).map W,
          (condDistrib B_end W (P[|S₁]) lbar).real {true} =
            (condDistrib B_end W (P[|S₀]) lbar).real {true} := by
        rw [hS₁_eq]
        exact condDistrib_bool_ae_eq_of_condIndepOn hCI₁ (hY_pot (m + r + 2)) (hA m) hW
          hS₀ (measurableSet_singleton (g m)) hpos₁
      have hae₂ : ∀ᵐ lbar ∂(P[|S₀]).map W,
          (condDistrib B_end W (P[|S₂]) lbar).real {true} =
            (condDistrib B_end W (P[|S₁]) lbar).real {true} := by
        refine hac₀₁ ?_
        rw [hS₂_eq]
        exact condDistrib_bool_ae_eq_of_condIndepOn hCI₂ (hY_pot (m + r + 2))
          (measurable_nonObsIndicator (hC (m + 1))) hW hS₁ (measurableSet_singleton false) hpos₂
      have hB_and : B_end =ᵐ[P[|S₂]] fun ω ↦ Y (m + 1) ω && B_end ω := by
        refine ae_cond_of_forall_mem hS₂ fun ω hω ↦ ?_
        dsimp only
        have hcons := hCons_Y (m + 1) (by omega) (by omega) ω hω
        rw [← hcons]
        cases hb : B_end ω
        · simp
        · have hm1 : Y_pot (m + 1) ω = true :=
            (isSurvivalProcess_iff.mp hY_pot_surv).2 (by omega : m + 1 ≤ m + r + 2) ω hb
          simp [hm1]
      have hcd_and : condDistrib B_end W (P[|S₂]) =
          condDistrib (fun ω ↦ Y (m + 1) ω && B_end ω) W (P[|S₂]) :=
        condDistrib_congr_left hB_and
      have hcond_next : (P[|S₂])[|Y (m + 1) ⁻¹' {true}] =
          P[|stratumSurvUncens A C Y g (m + 1)] := by
        rw [cond_cond_eq_cond_inter hS₂ (hY (m + 1) (measurableSet_singleton true)) P]
        change P[|stratumPreOutcome A C Y g (m + 1) ∩ {ω | Y (m + 1) ω = true}] = _
        rw [← stratumSurvUncens_eq_preOutcome_inter (by omega : 1 ≤ m + 1)]
      have ih_step := ih (m + 1) (by omega)
      have hm_idx : m + 1 + r + 1 = m + r + 2 := by omega
      rw [hm_idx] at ih_step
      have hcov_succ : covHist L (m + 1) = fun ω ↦ (W ω, L (m + 1) ω) :=
        funext (covHist_succ L m)
      have hV_ae : ∀ᵐ p ∂((P[|S₂])[|Y (m + 1) ⁻¹' {true}]).map (fun ω ↦ (W ω, L (m + 1) ω)),
          (condDistrib B_end (fun ω ↦ (W ω, L (m + 1) ω))
            ((P[|S₂])[|Y (m + 1) ⁻¹' {true}]) p).real {true} =
            gFormulaStage P L A C Y g (m + 1) r p := by
        simp_rw [hcond_next, ← hcov_succ]
        exact ih_step
      have hchain := hac₀₁ (hac₁₂ (condDistrib_and_real_ae_eq (hY (m + 1))
        (hY_pot (m + r + 2)) hW (hL (m + 1))
        (measurable_gFormulaStage P L A C Y g (m + 1) r)
        (gFormulaStage_nonneg P L A C Y g (m + 1) r)
        (gFormulaStage_le_one P L A C Y g (m + 1) r) hV_ae))
      filter_upwards [hae₁, hae₂, hchain] with lbar h1 h2 h3
      have hidx2 : m + (r + 1) + 1 = m + r + 2 := by omega
      rw [hidx2, ← h1, ← h2, hcd_and, h3]
      simp_rw [hcond_next, gFormulaStage_succ, condSurvProb_def, condCovKernel_def]
      rfl

private lemma integral_boolIndReal_eq_gFormula [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y Y_pot : ℕ → Ω → Bool} {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y) (hY_pot_surv : IsSurvivalProcess Y_pot)
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_pot : ∀ m, Measurable (Y_pot m))
    (hCI_nonObs : ∀ j, 1 ≤ j → j ≤ K →
      CondIndepOn P (futureFrom Y_pot j K) (nonObsIndicator C j)
        (histUpTo L (j - 1)) (stratumActUncens A C Y g j))
    (hCI_act : ∀ j, 1 ≤ j → j ≤ K →
      CondIndepOn P (futureFrom Y_pot j K) (A (j - 1))
        (histUpTo L (j - 1)) (stratumSurvUncens A C Y g (j - 1)))
    (hCons_Y : ∀ j, 1 ≤ j → j ≤ K → ∀ ω ∈ stratumPreOutcome A C Y g j, Y_pot j ω = Y j ω)
    (hPos : HasSequentialPositivity P L A C Y g K) (hk : k ≤ K) :
    (∫ ω, boolIndReal (Y_pot k ω) ∂P) = gFormula P L A C Y g k := by
  cases k with
  | zero =>
      have h0 : (fun ω ↦ boolIndReal (Y_pot 0 ω)) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [(isSurvivalProcess_iff.mp hY_pot_surv).1 ω]
      rw [h0, integral_const, smul_eq_mul, mul_one, gFormula_zero]
  | succ k =>
      have hae := condDistrib_pot_ae_eq_gFormulaStage hY_pot_surv hL hA hC hY hY_pot
        hCI_nonObs hCI_act hCons_Y hPos k 0 (by simpa using hk)
      have hcov0 : covHist L 0 = L 0 := funext (covHist_zero L)
      simp_rw [stratumSurvUncens_zero_eq_univ hY_surv hC_mono g, cond_univ, Nat.zero_add,
        hcov0] at hae
      change (∫ ω, boolIndReal (Y_pot (k + 1) ω) ∂P) = gFormula P L A C Y g (k + 1)
      rw [integral_boolIndReal_eq_measureReal (hY_pot (k + 1)),
        ← integral_condDistrib_bool_map_eq_measureReal (hY_pot (k + 1)) (hL 0),
        gFormula_succ_eq_integral_gFormulaStage]
      exact integral_congr_ae hae

/-- Identification of the joint-intervention cumulative survival estimand $\Psi_1^g(k)$ by
Robins's longitudinal $g$-formula under causal class $\mathcal{M}_1$ for all $k \le K$. -/
theorem psi1_eq_gFormula_of_isInClassM1 [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y) (hY_elim_surv : IsSurvivalProcess (Y_elim g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_elim : ∀ m, Measurable (Y_elim g m))
    (hM1 : IsInClassM1 P L A C Y L_elim Y_elim g K) (hk : k ≤ K) :
    psi1 P Y_elim g k = gFormula P L A C Y g k := by
  rw [isInClassM1_iff] at hM1
  rcases hM1 with ⟨hCE, hTE, hCons, hPos⟩
  rw [condTreatmentExchangeableElim_iff] at hTE
  rw [isConsistentElim_iff] at hCons
  rw [psi1_def]
  refine integral_boolIndReal_eq_gFormula hY_surv hY_elim_surv hC_mono hL hA hC hY hY_elim
    (condIndepNonObs_of_censoringExchangeable hCE) hTE (fun j hj1 hjK ω hω ↦ ?_) hPos hk
  obtain ⟨hAdh, hUnc⟩ := mem_stratumPreOutcome_adherent_uncens hj1 hω
  have heq := congr_fun (hCons j hj1 hjK ω hAdh hUnc).2 (Fin.last j)
  simpa [histUpTo_apply] using heq

/-- Average causal contrast $\Psi_1^{g_1}(k) - \Psi_1^{g_2}(k)$ equals the difference of
$g$-formula functionals when both regimes belong to $\mathcal{M}_1$. -/
theorem causalContrast1_eq_gFormula_sub [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g₁ g₂ : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_elim₁_surv : IsSurvivalProcess (Y_elim g₁))
    (hY_elim₂_surv : IsSurvivalProcess (Y_elim g₂))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_elim₁ : ∀ m, Measurable (Y_elim g₁ m))
    (hY_elim₂ : ∀ m, Measurable (Y_elim g₂ m))
    (hM1₁ : IsInClassM1 P L A C Y L_elim Y_elim g₁ K)
    (hM1₂ : IsInClassM1 P L A C Y L_elim Y_elim g₂ K) (hk : k ≤ K) :
    causalContrast1 P Y_elim g₁ g₂ k =
      gFormula P L A C Y g₁ k - gFormula P L A C Y g₂ k := by
  rw [causalContrast1_def,
    psi1_eq_gFormula_of_isInClassM1 hY_surv hY_elim₁_surv hC_mono hL hA hC hY hY_elim₁ hM1₁ hk,
    psi1_eq_gFormula_of_isInClassM1 hY_surv hY_elim₂_surv hC_mono hL hA hC hY hY_elim₂ hM1₂ hk]

/-- Identification of the treatment-only survival estimand $\Psi_2^g(k)$ by the $g$-formula under
sequential positivity, counterfactual conditional independence of $\Delta_k$, conditional treatment
exchangeability, and consistency (without needing right-censoring event irrelevance). -/
theorem psi2_eq_gFormula_of_nuisanceAssumptions [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y) (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_nat : ∀ m, Measurable (Y_nat g m))
    (hPos : HasSequentialPositivity P L A C Y g K)
    (hCI : CondIndepNonObsNat P L A C Y Y_nat g K)
    (hTE : CondTreatmentExchangeableNat P L A C Y Y_nat g K)
    (hCons : IsConsistentNat L A C Y L_nat C_nat Y_nat g K) (hk : k ≤ K) :
    psi2 P Y_nat g k = gFormula P L A C Y g k := by
  rw [condIndepNonObsNat_iff] at hCI
  rw [condTreatmentExchangeableNat_iff] at hTE
  rw [isConsistentNat_iff] at hCons
  rw [psi2_def]
  refine integral_boolIndReal_eq_gFormula hY_surv hY_nat_surv hC_mono hL hA hC hY hY_nat
    hCI hTE (fun j hj1 hjK ω hω ↦ ?_) hPos hk
  obtain ⟨hAdh, _⟩ := mem_stratumPreOutcome_adherent_uncens hj1 hω
  have heq := congr_fun (hCons j hj1 hjK ω hAdh).2.2 (Fin.last j)
  simpa [histUpTo_apply] using heq

/-- Under causal class $\mathcal{M}_2$, both $\Psi_2^g(k)$ and $\Psi_1^g(k)$ are identified by the
$g$-formula and coincide at every $k \le K$. -/
theorem psi2_eq_gFormula_of_isInClassM2 [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_elim_surv : IsSurvivalProcess (Y_elim g))
    (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_nat : ∀ m, Measurable (Y_nat g m))
    (hM2 : IsInClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g K) (hk : k ≤ K) :
    psi2 P Y_nat g k = gFormula P L A C Y g k ∧
      psi1 P Y_elim g k = gFormula P L A C Y g k := by
  rw [isInClassM2_iff] at hM2
  rcases hM2 with ⟨hIrr, hPos, hCI, hTE, hCons⟩
  have hpsi2 := psi2_eq_gFormula_of_nuisanceAssumptions hY_surv hY_nat_surv hC_mono
    hL hA hC hY hY_nat hPos hCI hTE hCons hk
  refine ⟨hpsi2, ?_⟩
  cases k with
  | zero =>
      have h0 : (fun ω ↦ boolIndReal (Y_elim g 0 ω)) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [(isSurvivalProcess_iff.mp hY_elim_surv).1 ω]
      rw [psi1_def, h0, integral_const, smul_eq_mul, mul_one, gFormula_zero]
  | succ k =>
      rw [psi1_eq_psi2_of_irrelevance (hIrr (k + 1) (by omega) hk), hpsi2]

/-- Under the union $\mathcal{M}_1 \cup \mathcal{M}_2$, $\Psi_1^g(k)$ is identified by the
$g$-formula for all $k \le K$. -/
theorem psi1_eq_gFormula_of_isInClassM1_or_isInClassM2 [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_elim_surv : IsSurvivalProcess (Y_elim g))
    (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_elim : ∀ m, Measurable (Y_elim g m))
    (hY_nat : ∀ m, Measurable (Y_nat g m))
    (hM : IsInClassM1 P L A C Y L_elim Y_elim g K ∨
      IsInClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g K)
    (hk : k ≤ K) :
    psi1 P Y_elim g k = gFormula P L A C Y g k := by
  rcases hM with hM1 | hM2
  · exact psi1_eq_gFormula_of_isInClassM1 hY_surv hY_elim_surv hC_mono
      hL hA hC hY hY_elim hM1 hk
  · exact (psi2_eq_gFormula_of_isInClassM2 hY_surv hY_elim_surv hY_nat_surv hC_mono
      hL hA hC hY hY_nat hM2 hk).2

/-- Average causal contrast $\Psi_2^{g_1}(k) - \Psi_2^{g_2}(k)$ equals the difference of
$g$-formula functionals when both regimes belong to $\mathcal{M}_2$. -/
theorem causalContrast2_eq_gFormula_sub [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g₁ g₂ : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_nat₁_surv : IsSurvivalProcess (Y_nat g₁))
    (hY_nat₂_surv : IsSurvivalProcess (Y_nat g₂))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_nat₁ : ∀ m, Measurable (Y_nat g₁ m))
    (hY_nat₂ : ∀ m, Measurable (Y_nat g₂ m))
    (hM2₁ : IsInClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g₁ K)
    (hM2₂ : IsInClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g₂ K) (hk : k ≤ K) :
    causalContrast2 P Y_nat g₁ g₂ k =
      gFormula P L A C Y g₁ k - gFormula P L A C Y g₂ k := by
  rw [isInClassM2_iff] at hM2₁ hM2₂
  rw [causalContrast2_def,
    psi2_eq_gFormula_of_nuisanceAssumptions hY_surv hY_nat₁_surv hC_mono hL hA hC hY hY_nat₁
      hM2₁.2.1 hM2₁.2.2.1 hM2₁.2.2.2.1 hM2₁.2.2.2.2 hk,
    psi2_eq_gFormula_of_nuisanceAssumptions hY_surv hY_nat₂_surv hC_mono hL hA hC hY hY_nat₂
      hM2₂.2.1 hM2₂.2.2.1 hM2₂.2.2.2.1 hM2₂.2.2.2.2 hk]

end IdentificationM1M2

end

end Papers.arxiv_2511_17379
