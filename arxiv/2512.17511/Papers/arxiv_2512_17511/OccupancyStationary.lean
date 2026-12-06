module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2512_17511.OccupancyDisintegration

/-!
# Stationary Disintegration, Lemma 2.9, and Sufficiency of Stationary Policies

This module establishes the stationary occupancy-measure characterization for absorbing Markov
decision processes (Sections 2.2 and 3 of Dufour–Prieto-Rumeau 2025, `arXiv:2512.17511`):
- `exists_stationaryPolicy_compProd_eq`: kernel disintegration of any finite measure on `X × A`
  concentrated on the admissible set `K`;
- `mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous` (Lemma 2.9 of
  `arXiv:2510.04808` / Dufour–Prieto-Rumeau 2025): any solution `ν ∈ 𝒞` of the characteristic
  equations that is absolutely continuous with respect to an occupancy measure `μ_{π₀}` is the
  occupancy measure of a randomized stationary policy `φ ∈ 𝕊`;
- `occupancySet_eq_stationary` (Remark 2.5(b)): `𝒪 = 𝒪_𝕊`.

## Main declarations

- `Papers.arxiv_2512_17511.exists_stationaryPolicy_compProd_eq`: stationary kernel disintegration.
- `Papers.arxiv_2512_17511.mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous`:
  Lemma 2.9 characterization of occupancy measures inside `𝒞`.
- `Papers.arxiv_2512_17511.occupancySet_eq_stationary`: `𝒪 = 𝒪_𝕊`.

## Source correspondence

- Section 2.2: `occupancySet_eq_stationary` (`𝒪 = 𝒪_𝕊`).
- Section 3:
  `mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous` (Lemma 2.9).

## Formalization Notes

None.
-/

public section

open Filter MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section Disintegration

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] [StandardBorelSpace A] {d : ℕ}

/-- Every finite measure `μ` on `X × A` concentrated on `M.admissible` (`μ K^c = 0`) disintegrates
as `μ = μ.fst ⊗ₘ φ.kernel` for an admissible randomized stationary policy `φ ∈ 𝕊`. -/
lemma exists_stationaryPolicy_compProd_eq (M : AbsorbingMDP X A d)
    (μ : Measure (X × A)) [IsFiniteMeasure μ] (hK : μ M.admissibleᶜ = 0) :
    ∃ φ : StationaryPolicy M, μ = μ.fst ⊗ₘ φ.kernel := by
  let _ : Nonempty A := M.nonempty_action
  let f : X → ℝ≥0∞ := fun x ↦ μ.condKernel x (Prod.mk x ⁻¹' M.admissibleᶜ)
  have hf : Measurable f :=
    μ.condKernel.measurable_kernel_prodMk_left M.measurableSet_admissible.compl
  let N : Set X := {x : X | f x ≠ 0}
  have hN : MeasurableSet N := (measurableSet_singleton 0).compl.preimage hf
  have hN_null : μ.fst N = 0 := by
    have hlint : ∫⁻ x : X, f x ∂μ.fst = 0 := by
      rw [← Measure.compProd_apply M.measurableSet_admissible.compl,
        Measure.IsCondKernel.disintegrate, hK]
    have hae : f =ᵐ[μ.fst] 0 := (lintegral_eq_zero_iff hf).mp hlint
    exact ae_iff.mp hae
  obtain ⟨θ, hθ_meas, hθ_mem⟩ := M.exists_measurable_selector
  let φ_ker : Kernel X A :=
    Kernel.piecewise hN (Kernel.deterministic θ hθ_meas) μ.condKernel
  have hφ_adm : ∀ x : X, φ_ker x (M.admissibleAt x) = 1 := by
    intro x
    dsimp [φ_ker]
    rw [Kernel.piecewise_apply]
    split_ifs with hx
    · have hmem : θ x ∈ M.admissibleAt x := hθ_mem x
      rw [Kernel.deterministic_apply' _ _ (M.measurableSet_admissibleAt x),
        Set.indicator_of_mem hmem]
    · simp only [N, mem_ofPred_eq, ne_eq, not_not, f] at hx
      have hpre : Prod.mk x ⁻¹' M.admissibleᶜ = (M.admissibleAt x)ᶜ := rfl
      rw [hpre] at hx
      exact (prob_compl_eq_zero_iff (M.measurableSet_admissibleAt x)).mp hx
  refine ⟨⟨φ_ker, inferInstance, hφ_adm⟩, ?_⟩
  conv_lhs => rw [← Measure.IsCondKernel.disintegrate (ρ := μ) (ρCond := μ.condKernel)]
  ext Γ hΓ
  rw [Measure.compProd_apply hΓ, Measure.compProd_apply hΓ]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
  have hxN : x ∉ N := hx
  simp [φ_ker, Kernel.piecewise_apply, hxN]

end Disintegration

section SemigroupBounds

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- Every iterate `absorbedStateKernelPow M φ n` is a substochastic kernel (`≤ 1` everywhere). -/
lemma absorbedStateKernelPow_apply_le_one (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) (n : ℕ) (x : X) (B : Set X) :
    absorbedStateKernelPow M φ n x B ≤ 1 := by
  induction n generalizing x B with
  | zero =>
    simp only [absorbedStateKernelPow_zero, Kernel.id_apply]
    exact prob_le_one
  | succ m ih =>
    rw [absorbedStateKernelPow_succ, Kernel.comp_apply]
    calc
      ((absorbedStateKernel M φ) ∘ₘ (absorbedStateKernelPow M φ m x)) B
        ≤ ((absorbedStateKernel M φ) ∘ₘ (absorbedStateKernelPow M φ m x)) Set.univ :=
          measure_mono (subset_univ _)
      _ = ∫⁻ y : X, absorbedStateKernel M φ y Set.univ ∂absorbedStateKernelPow M φ m x :=
          Measure.bind_apply MeasurableSet.univ (absorbedStateKernel M φ).aemeasurable
      _ ≤ ∫⁻ _y : X, (1 : ℝ≥0∞) ∂absorbedStateKernelPow M φ m x := by
          refine lintegral_mono fun y ↦ ?_
          rw [absorbedStateKernel_def, Kernel.restrict_apply]
          exact (Measure.restrict_apply_le _ _).trans prob_le_one
      _ = absorbedStateKernelPow M φ m x Set.univ := by simp
      _ ≤ 1 := ih x Set.univ

/-- `absorbedStateKernelPow M φ n` is a finite kernel for every `n : ℕ`. -/
instance instIsFiniteKernelAbsorbedStateKernelPow (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) (n : ℕ) :
    IsFiniteKernel (absorbedStateKernelPow M φ n) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩⟩
  exact absorbedStateKernelPow_apply_le_one M φ n x Set.univ

/-- Time-`0` finite-prefix marginal of `strategicMeasure M π`. -/
lemma strategicMeasure_map_frestrictLe_zero (M : AbsorbingMDP X A d) (π : Policy M) :
    (strategicMeasure M π).map (frestrictLe 0) =
      (initStateAction M π).map
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X × A)).symm := by
  rw [strategicMeasure_def M π, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]

/-- Glue a length-`m` prefix and the `(m + 1)`-st coordinate into a length-`(m + 1)` prefix. -/
def appendPrefixStep {X A : Type*} (m : ℕ) (p : ((i : Finset.Iic m) → X × A) × (X × A)) :
    (i : Finset.Iic (m + 1)) → X × A :=
  fun i ↦ if h : i.1 ≤ m then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2

omit [TopologicalSpace A] [BorelSpace A] [CompactSpace A] in
/-- Measurability of `appendPrefixStep`. -/
lemma measurable_appendPrefixStep (m : ℕ) :
    Measurable (appendPrefixStep (X := X) (A := A) m) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp [appendPrefixStep]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_snd

/-- Inductive decomposition of `(strategicMeasure M π).map (frestrictLe (m + 1))`. -/
lemma strategicMeasure_map_frestrictLe_succ_eq_map (M : AbsorbingMDP X A d) (π : Policy M) (m : ℕ) :
    (strategicMeasure M π).map (frestrictLe (m + 1)) =
      ((strategicMeasure M π).map (frestrictLe m) ⊗ₘ stepKernel M π m).map
        (appendPrefixStep m) := by
  have hcomp : frestrictLe (m + 1) =
      (appendPrefixStep m) ∘ (fun ω : ℕ → X × A ↦ (frestrictLe m ω, ω (m + 1))) := by
    ext ω i : 2
    dsimp [appendPrefixStep]
    split_ifs with h
    · rfl
    · have hi : i.1 = m + 1 := by
        have hle := Finset.mem_Iic.mp i.2
        omega
      simp [hi]
  rw [hcomp, ← Measure.map_map (measurable_appendPrefixStep m) (by fun_prop),
    strategicMeasure_map_frestrictLe_succ M π m]

/-- Before the switching epoch `k`, `switchedPolicy M π₀ φ k` agrees with `π₀` on all finite
prefixes `m < k`. -/
lemma strategicMeasure_map_frestrictLe_switchedPolicy (M : AbsorbingMDP X A d)
    (π₀ : Policy M) (φ : StationaryPolicy M) (k m : ℕ) (hmk : m < k) :
    (strategicMeasure M (switchedPolicy M π₀ φ k)).map (frestrictLe m) =
      (strategicMeasure M π₀).map (frestrictLe m) := by
  induction m with
  | zero =>
    rw [strategicMeasure_map_frestrictLe_zero M _, strategicMeasure_map_frestrictLe_zero M π₀]
    simp [initStateAction_def, switchedPolicy_def, hmk]
  | succ r ihr =>
    rw [strategicMeasure_map_frestrictLe_succ_eq_map, strategicMeasure_map_frestrictLe_succ_eq_map,
      ihr (Nat.lt_of_succ_lt hmk)]
    congr 2
    ext w B hB
    simp [stepKernel_def, switchedPolicy_def, hmk]

end SemigroupBounds

section Lemma29

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- Switched-policy pre-absorption state law at time `k + n`: for `π_k = switchedPolicy M π₀ φ k`,
the joint distribution of `(X_{k+n}, A_{k+n})` on `{T_Δ > k + n}` is
`((absorbedStateKernelPow M φ n) ∘ₘ ν_k) ⊗ₘ φ.kernel`, where `ν_k` is the pre-absorption state
law at time `k` under `π₀`. -/
lemma switchedPolicy_restrict_map_eq_compProd (M : AbsorbingMDP X A d)
    (π₀ : Policy M) (φ : StationaryPolicy M) (k n : ℕ) :
    ((strategicMeasure M (switchedPolicy M π₀ φ k)).restrict
        {ω | ((k + n : ℕ) : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω (k + n)) =
      ((absorbedStateKernelPow M φ n) ∘ₘ
        (((strategicMeasure M π₀).restrict
          {ω | (k : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ (ω k).1))) ⊗ₘ φ.kernel := by
  classical
  let ν₀ : Measure X :=
    ((strategicMeasure M π₀).restrict
      {ω | (k : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ (ω k).1)
  induction n with
  | zero =>
    simp only [Nat.add_zero, absorbedStateKernelPow_zero, Measure.id_comp]
    ext Γ hΓ
    rw [Measure.map_apply (measurable_pi_apply (k : ℕ)) hΓ,
      Measure.restrict_apply (hΓ.preimage (measurable_pi_apply (k : ℕ))),
      Measure.compProd_apply hΓ]
    cases k with
    | zero =>
      have hev : (fun ω : ℕ → X × A ↦ ω 0) ⁻¹' Γ ∩
            {ω : ℕ → X × A | ((0 : ℕ) : ℕ∞) < absorbingTime M ω} =
          (fun ω : ℕ → X × A ↦ ω 0) ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) := by
        ext ω
        have h0 : (((0 : ℕ) : ℕ∞) < absorbingTime M ω) ↔ (ω 0).1 ∉ M.absorbingSet := by
          rw [natCast_lt_absorbingTime_iff]; simp
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h0, mem_prod, mem_univ, and_true]
        rfl
      have hΓ' : MeasurableSet (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) :=
        hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ)
      rw [hev, ← Measure.map_apply (μ := strategicMeasure M (switchedPolicy M π₀ φ 0))
            (measurable_pi_apply (0 : ℕ)) hΓ',
        strategicMeasure_map_zero, initStateAction_def, Measure.compProd_apply hΓ']
      have hν₀_eq : ν₀ = M.initial.restrict M.absorbingSetᶜ := by
        ext B hB
        dsimp [ν₀]
        have hproj0 : Measurable (fun ω : ℕ → X × A ↦ (ω 0).1) :=
          measurable_fst.comp (measurable_pi_apply (0 : ℕ))
        rw [Measure.map_apply hproj0 hB, Measure.restrict_apply (hB.preimage hproj0),
          Measure.restrict_apply hB]
        have hev0 : (fun ω : ℕ → X × A ↦ (ω 0).1) ⁻¹' B ∩
              {ω : ℕ → X × A | ((0 : ℕ) : ℕ∞) < absorbingTime M ω} =
            (fun ω : ℕ → X × A ↦ ω 0) ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A)) := by
          ext ω
          have h0 : (((0 : ℕ) : ℕ∞) < absorbingTime M ω) ↔ (ω 0).1 ∉ M.absorbingSet := by
            rw [natCast_lt_absorbingTime_iff]; simp
          simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h0,
            mem_prod, mem_univ, and_true]
          rfl
        rw [hev0, ← Measure.map_apply (μ := strategicMeasure M π₀) (measurable_pi_apply 0)
              ((hB.inter M.measurableSet_absorbingSet.compl).prod MeasurableSet.univ),
          strategicMeasure_map_zero, initStateAction_def,
          Measure.compProd_apply ((hB.inter M.measurableSet_absorbingSet.compl).prod
            MeasurableSet.univ)]
        have hpre : ∀ x : X,
            Prod.mk x ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A)) =
              if x ∈ B ∩ M.absorbingSetᶜ then (Set.univ : Set A) else ∅ := by
          intro x; ext a; by_cases hx : x ∈ B ∩ M.absorbingSetᶜ <;> simp [hx]
        simp_rw [hpre]
        rw [← lintegral_indicator_one (hB.inter M.measurableSet_absorbingSet.compl)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ B ∩ M.absorbingSetᶜ <;> simp [hx]
      change ∫⁻ a : X,
          (((switchedPolicy M π₀ φ 0).kernel 0) (stateToHistoryZero a))
            (Prod.mk a ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A)))) ∂M.initial =
        ∫⁻ a : X, (φ.kernel a) (Prod.mk a ⁻¹' Γ) ∂ν₀
      rw [hν₀_eq, ← lintegral_indicator M.measurableSet_absorbingSet.compl]
      refine lintegral_congr fun x ↦ ?_
      simp only [switchedPolicy_def, lt_self_iff_false, ↓reduceIte, Kernel.comap_apply,
        History.currentState_def, stateToHistoryZero_def]
      by_cases hx : x ∈ M.absorbingSetᶜ
      · have hpre : Prod.mk x ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) =
            Prod.mk x ⁻¹' Γ := by
          ext a; simp [hx]
        simp [hx, hpre]
      · have hpre : Prod.mk x ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) = ∅ := by
          ext a; simp [hx]
        simp [hx, hpre]
    | succ m =>
      let E_m : Set ((i : Finset.Iic m) → X × A) :=
        {w | ∀ j : Finset.Iic m, (w j).1 ∉ M.absorbingSet}
      have hE_m : MeasurableSet E_m := by
        have heq : E_m =
            ⋂ j : Finset.Iic m,
              {w : (i : Finset.Iic m) → X × A | (w j).1 ∉ M.absorbingSet} := by
          ext w; simp [E_m]
        rw [heq]
        refine MeasurableSet.iInter fun j ↦ ?_
        exact M.measurableSet_absorbingSet.compl.preimage
          (measurable_fst.comp (measurable_pi_apply j))
      let Γ' : Set (X × A) := Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))
      have hΓ' : MeasurableSet Γ' :=
        hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ)
      have hev : (fun ω : ℕ → X × A ↦ ω (m + 1)) ⁻¹' Γ ∩
            {ω : ℕ → X × A | ((m + 1 : ℕ) : ℕ∞) < absorbingTime M ω} =
          (fun ω : ℕ → X × A ↦ (frestrictLe m ω, ω (m + 1))) ⁻¹' (E_m ×ˢ Γ') := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff,
          mem_prod, mem_univ, and_true, E_m, Γ', frestrictLe_apply]
        constructor
        · rintro ⟨hΓ_mem, hall⟩
          exact ⟨fun j ↦ hall j.1 (Nat.le_succ_of_le (Finset.mem_Iic.mp j.2)),
            hΓ_mem, hall (m + 1) le_rfl⟩
        · rintro ⟨hall, hΓ_mem, hnot_abs⟩
          refine ⟨hΓ_mem, fun j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
          · exact hall ⟨j, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
          · exact hnot_abs
      have hprefix :=
        strategicMeasure_map_frestrictLe_switchedPolicy M π₀ φ (m + 1) m (Nat.lt_succ_self m)
      rw [hev, ← Measure.map_apply (by fun_prop) (hE_m.prod hΓ'),
        strategicMeasure_map_frestrictLe_succ, hprefix, Measure.compProd_apply (hE_m.prod hΓ')]
      have hpre_w : ∀ w : (i : Finset.Iic m) → X × A,
          Prod.mk w ⁻¹' (E_m ×ˢ Γ') = if w ∈ E_m then Γ' else ∅ := by
        intro w; ext p; by_cases hw : w ∈ E_m <;> simp [hw]
      have hstep : ∀ w : (i : Finset.Iic m) → X × A,
          stepKernel M (switchedPolicy M π₀ φ (m + 1)) m w (Prod.mk w ⁻¹' (E_m ×ˢ Γ')) =
            E_m.indicator (fun w' ↦
              ∫⁻ x' in M.absorbingSetᶜ,
                φ.kernel x' (Prod.mk x' ⁻¹' Γ)
                  ∂M.transition (w' ⟨m, Finset.mem_Iic.mpr le_rfl⟩)) w := by
        intro w
        rw [hpre_w w]
        by_cases hw : w ∈ E_m
        · simp only [hw, ↓reduceIte, indicator_of_mem, stepKernel_def, Kernel.compProd_apply hΓ',
            ← lintegral_indicator M.measurableSet_absorbingSet.compl, Kernel.comap_apply,
            switchedPolicy_def, lt_self_iff_false, History.currentState_def, prefixToHistory_def]
          refine lintegral_congr fun x' ↦ ?_
          by_cases hx' : x' ∈ M.absorbingSetᶜ
          · have hpre_x : Prod.mk x' ⁻¹' Γ' = Prod.mk x' ⁻¹' Γ := by ext a; simp [Γ', hx']
            simp [hx', hpre_x]
          · have hpre_x : Prod.mk x' ⁻¹' Γ' = ∅ := by ext a; simp [Γ', hx']
            simp [hx', hpre_x]
        · simp [hw]
      simp_rw [hstep]
      let g : X × A → ℝ≥0∞ := fun p ↦
        ∫⁻ x' in M.absorbingSetᶜ, φ.kernel x' (Prod.mk x' ⁻¹' Γ) ∂M.transition p
      have hg : Measurable g := by
        let f2 : (X × A) × X → ℝ≥0∞ := fun q ↦
          M.absorbingSetᶜ.indicator (fun y ↦ φ.kernel y (Prod.mk y ⁻¹' Γ)) q.2
        have hf2 : Measurable f2 :=
          ((φ.kernel.measurable_kernel_prodMk_left hΓ).indicator
            M.measurableSet_absorbingSet.compl).comp measurable_snd
        have heq : g = fun p : X × A ↦ ∫⁻ x' : X, f2 (p, x') ∂M.transition p :=
          funext fun p ↦ (lintegral_indicator M.measurableSet_absorbingSet.compl
            (fun y ↦ φ.kernel y (Prod.mk y ⁻¹' Γ))).symm
        rw [heq]
        exact Measurable.lintegral_kernel_prod_right' hf2
      let lastCoord : ((i : Finset.Iic m) → X × A) → X × A :=
        fun w ↦ w ⟨m, Finset.mem_Iic.mpr le_rfl⟩
      have hlast : Measurable lastCoord := measurable_pi_apply _
      rw [lintegral_indicator hE_m, ← lintegral_map hg hlast]
      have hmap_last :
          (((strategicMeasure M π₀).map (frestrictLe m)).restrict E_m).map lastCoord =
            ((strategicMeasure M π₀).restrict
              {ω | (m : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω m) := by
        ext S hS
        rw [Measure.map_apply hlast hS, Measure.map_apply (measurable_pi_apply m) hS,
          Measure.restrict_apply (hS.preimage hlast),
          Measure.restrict_apply (hS.preimage (measurable_pi_apply m)),
          Measure.map_apply (measurable_frestrictLe m) ((hS.preimage hlast).inter hE_m)]
        congr 1
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff, E_m,
          frestrictLe_apply, lastCoord, Finset.mem_Iic, Subtype.forall]
      rw [hmap_last]
      have hν₀_succ : ν₀ =
          (M.transition ∘ₘ (((strategicMeasure M π₀).restrict
            {ω | (m : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω m))).restrict
              M.absorbingSetᶜ := by
        ext B hB
        dsimp [ν₀]
        have hprojm1 : Measurable (fun ω : ℕ → X × A ↦ (ω (m + 1)).1) :=
          measurable_fst.comp (measurable_pi_apply (m + 1 : ℕ))
        rw [Measure.map_apply hprojm1 hB, Measure.restrict_apply (hB.preimage hprojm1),
          Measure.restrict_apply hB,
          Measure.bind_apply (hB.inter M.measurableSet_absorbingSet.compl)
            M.transition.aemeasurable]
        have hev_m : (fun ω : ℕ → X × A ↦ (ω (m + 1)).1) ⁻¹' B ∩
              {ω : ℕ → X × A | ((m + 1 : ℕ) : ℕ∞) < absorbingTime M ω} =
            (fun ω : ℕ → X × A ↦ (frestrictLe m ω, ω (m + 1))) ⁻¹'
              (E_m ×ˢ ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A))) := by
          ext ω
          simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq,
            natCast_lt_absorbingTime_iff, mem_prod, mem_univ, and_true, E_m, frestrictLe_apply]
          constructor
          · rintro ⟨hB_mem, hall⟩
            exact ⟨fun j ↦ hall j.1 (Nat.le_succ_of_le (Finset.mem_Iic.mp j.2)),
              hB_mem, hall (m + 1) le_rfl⟩
          · rintro ⟨hall, hB_mem, hnot_abs⟩
            refine ⟨hB_mem, fun j hj ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
            · exact hall ⟨j, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
            · exact hnot_abs
        let R_B : Set (X × A) := (B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A)
        have hR_B : MeasurableSet R_B :=
          (hB.inter M.measurableSet_absorbingSet.compl).prod MeasurableSet.univ
        rw [hev_m, ← Measure.map_apply (by fun_prop) (hE_m.prod hR_B),
          strategicMeasure_map_frestrictLe_succ, Measure.compProd_apply (hE_m.prod hR_B)]
        have hpre_B : ∀ w : (i : Finset.Iic m) → X × A,
            Prod.mk w ⁻¹' (E_m ×ˢ R_B) = if w ∈ E_m then R_B else ∅ := by
          intro w; ext p; by_cases hw : w ∈ E_m <;> simp [hw]
        have hstep_B : ∀ w : (i : Finset.Iic m) → X × A,
            stepKernel M π₀ m w (Prod.mk w ⁻¹' (E_m ×ˢ R_B)) =
              E_m.indicator (fun w' ↦
                M.transition (w' ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
                  (B ∩ M.absorbingSetᶜ)) w := by
          intro w
          rw [hpre_B w]
          by_cases hw : w ∈ E_m
          · simp only [hw, ↓reduceIte, indicator_of_mem, stepKernel_def, Kernel.compProd_apply hR_B,
              R_B]
            have hslice : ∀ x' : X,
                Prod.mk x' ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A)) =
                  if x' ∈ B ∩ M.absorbingSetᶜ then (Set.univ : Set A) else ∅ := by
              intro x'; ext a; by_cases hx' : x' ∈ B ∩ M.absorbingSetᶜ <;> simp [hx']
            simp_rw [hslice]
            rw [← lintegral_indicator_one (hB.inter M.measurableSet_absorbingSet.compl)]
            refine lintegral_congr fun x' ↦ ?_
            by_cases hx' : x' ∈ B ∩ M.absorbingSetᶜ <;> simp [hx']
          · simp [hw]
        simp_rw [hstep_B]
        rw [lintegral_indicator hE_m,
          ← lintegral_map (M.transition.measurable_coe
            (hB.inter M.measurableSet_absorbingSet.compl)) hlast,
          hmap_last]
      change ∫⁻ p : X × A, g p ∂((strategicMeasure M π₀).restrict
          {ω | (m : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω m) =
        ∫⁻ a : X, (φ.kernel a) (Prod.mk a ⁻¹' Γ) ∂ν₀
      rw [hν₀_succ, ← lintegral_indicator M.measurableSet_absorbingSet.compl,
        Measure.lintegral_bind M.transition.aemeasurable
          ((φ.kernel.measurable_kernel_prodMk_left hΓ).indicator
            M.measurableSet_absorbingSet.compl).aemeasurable]
      refine lintegral_congr fun p ↦ ?_
      dsimp [g]
      rw [← lintegral_indicator M.measurableSet_absorbingSet.compl]
  | succ r ihr =>
    have hadd : k + (r + 1) = (k + r) + 1 := by omega
    rw [hadd]
    ext Γ hΓ
    rw [Measure.map_apply (measurable_pi_apply ((k + r) + 1)) hΓ,
      Measure.restrict_apply (hΓ.preimage (measurable_pi_apply ((k + r) + 1))),
      Measure.compProd_apply hΓ]
    let m := k + r
    let E_m : Set ((i : Finset.Iic m) → X × A) :=
      {w | ∀ j : Finset.Iic m, (w j).1 ∉ M.absorbingSet}
    have hE_m : MeasurableSet E_m := by
      have heq : E_m =
          ⋂ j : Finset.Iic m,
            {w : (i : Finset.Iic m) → X × A | (w j).1 ∉ M.absorbingSet} := by
        ext w; simp [E_m]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ ?_
      exact M.measurableSet_absorbingSet.compl.preimage
        (measurable_fst.comp (measurable_pi_apply j))
    let Γ' : Set (X × A) := Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))
    have hΓ' : MeasurableSet Γ' :=
      hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ)
    have hev : (fun ω : ℕ → X × A ↦ ω (m + 1)) ⁻¹' Γ ∩
          {ω : ℕ → X × A | ((m + 1 : ℕ) : ℕ∞) < absorbingTime M ω} =
        (fun ω : ℕ → X × A ↦ (frestrictLe m ω, ω (m + 1))) ⁻¹' (E_m ×ˢ Γ') := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff,
        mem_prod, mem_univ, and_true, E_m, Γ', frestrictLe_apply]
      constructor
      · rintro ⟨hΓ_mem, hall⟩
        exact ⟨fun j ↦ hall j.1 (Nat.le_succ_of_le (Finset.mem_Iic.mp j.2)),
          hΓ_mem, hall (m + 1) le_rfl⟩
      · rintro ⟨hall, hΓ_mem, hnot_abs⟩
        refine ⟨hΓ_mem, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
        · exact hall ⟨j, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
        · exact hnot_abs
    rw [hev, ← Measure.map_apply (by fun_prop) (hE_m.prod hΓ'),
      strategicMeasure_map_frestrictLe_succ, Measure.compProd_apply (hE_m.prod hΓ')]
    have hpre_w : ∀ w : (i : Finset.Iic m) → X × A,
        Prod.mk w ⁻¹' (E_m ×ˢ Γ') = if w ∈ E_m then Γ' else ∅ := by
      intro w; ext p; by_cases hw : w ∈ E_m <;> simp [hw]
    have hstep : ∀ w : (i : Finset.Iic m) → X × A,
        stepKernel M (switchedPolicy M π₀ φ k) m w (Prod.mk w ⁻¹' (E_m ×ˢ Γ')) =
          E_m.indicator (fun w' ↦
            ∫⁻ x' in M.absorbingSetᶜ,
              φ.kernel x' (Prod.mk x' ⁻¹' Γ)
                ∂M.transition (w' ⟨m, Finset.mem_Iic.mpr le_rfl⟩)) w := by
      intro w
      rw [hpre_w w]
      have hge : ¬ (m + 1 < k) := by omega
      by_cases hw : w ∈ E_m
      · simp only [hw, ↓reduceIte, indicator_of_mem, stepKernel_def, Kernel.compProd_apply hΓ',
          ← lintegral_indicator M.measurableSet_absorbingSet.compl, Kernel.comap_apply,
          switchedPolicy_def, hge, History.currentState_def, prefixToHistory_def]
        refine lintegral_congr fun x' ↦ ?_
        by_cases hx' : x' ∈ M.absorbingSetᶜ
        · have hpre_x : Prod.mk x' ⁻¹' Γ' = Prod.mk x' ⁻¹' Γ := by ext a; simp [Γ', hx']
          simp [hx', hpre_x]
        · have hpre_x : Prod.mk x' ⁻¹' Γ' = ∅ := by ext a; simp [Γ', hx']
          simp [hx', hpre_x]
      · simp [hw]
    simp_rw [hstep]
    let g : X × A → ℝ≥0∞ := fun p ↦
      ∫⁻ x' in M.absorbingSetᶜ, φ.kernel x' (Prod.mk x' ⁻¹' Γ) ∂M.transition p
    have hg : Measurable g := by
      let f2 : (X × A) × X → ℝ≥0∞ := fun q ↦
        M.absorbingSetᶜ.indicator (fun y ↦ φ.kernel y (Prod.mk y ⁻¹' Γ)) q.2
      have hf2 : Measurable f2 :=
        ((φ.kernel.measurable_kernel_prodMk_left hΓ).indicator
          M.measurableSet_absorbingSet.compl).comp measurable_snd
      have heq : g = fun p : X × A ↦ ∫⁻ x' : X, f2 (p, x') ∂M.transition p :=
        funext fun p ↦ (lintegral_indicator M.measurableSet_absorbingSet.compl
          (fun y ↦ φ.kernel y (Prod.mk y ⁻¹' Γ))).symm
      rw [heq]
      exact Measurable.lintegral_kernel_prod_right' hf2
    let lastCoord : ((i : Finset.Iic m) → X × A) → X × A :=
      fun w ↦ w ⟨m, Finset.mem_Iic.mpr le_rfl⟩
    have hlast : Measurable lastCoord := measurable_pi_apply _
    rw [lintegral_indicator hE_m, ← lintegral_map hg hlast]
    have hmap_last :
        (((strategicMeasure M (switchedPolicy M π₀ φ k)).map (frestrictLe m)).restrict E_m).map
            lastCoord =
          ((absorbedStateKernelPow M φ r) ∘ₘ ν₀) ⊗ₘ φ.kernel := by
      rw [← ihr]
      ext S hS
      rw [Measure.map_apply hlast hS, Measure.map_apply (measurable_pi_apply m) hS,
        Measure.restrict_apply (hS.preimage hlast),
        Measure.restrict_apply (hS.preimage (measurable_pi_apply m)),
        Measure.map_apply (measurable_frestrictLe m) ((hS.preimage hlast).inter hE_m)]
      congr 1
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff, E_m,
        frestrictLe_apply, lastCoord, Finset.mem_Iic, Subtype.forall, m]
    rw [hmap_last]
    have hpow_succ : (absorbedStateKernelPow M φ (r + 1)) ∘ₘ ν₀ =
        (M.transition ∘ₘ (((absorbedStateKernelPow M φ r) ∘ₘ ν₀) ⊗ₘ φ.kernel)).restrict
          M.absorbingSetᶜ := by
      rw [absorbedStateKernelPow_succ, ← Measure.comp_assoc, absorbedStateKernel_bind]
    rw [hpow_succ, ← lintegral_indicator M.measurableSet_absorbingSet.compl,
      Measure.lintegral_bind M.transition.aemeasurable
        ((φ.kernel.measurable_kernel_prodMk_left hΓ).indicator
          M.measurableSet_absorbingSet.compl).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    dsimp [g]
    rw [← lintegral_indicator M.measurableSet_absorbingSet.compl]

/-- Under a `Δ`-absorbing model `M`, the `n`-step substochastic mass
`((absorbedStateKernelPow M φ n) ∘ₘ (occupancyMeasure M π₀).fst) Set.univ` converges to `0` as
`n → ∞`. -/
lemma tendsto_absorbedStateKernelPow_occupancy_fst {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (π₀ : Policy M) (φ : StationaryPolicy M) :
    Tendsto (fun n : ℕ ↦
      ((absorbedStateKernelPow M φ n) ∘ₘ (occupancyMeasure M π₀).fst) Set.univ)
      atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (occupancyMeasure M π₀) := isFiniteMeasure_occupancyMeasure hM π₀
  let ν : ℕ → Measure X := fun k ↦
    ((strategicMeasure M π₀).restrict
      {ω | (k : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ (ω k).1)
  have hfst_eq : (occupancyMeasure M π₀).fst = Measure.sum ν := by
    ext B hB
    rw [Measure.fst_apply hB, ← Set.prod_univ, Measure.sum_apply _ hB,
      occupancyMeasure_apply M π₀ (hB.prod MeasurableSet.univ)]
    refine tsum_congr fun k ↦ ?_
    dsimp [ν]
    have hprojk : Measurable (fun ω : ℕ → X × A ↦ (ω k).1) :=
      measurable_fst.comp (measurable_pi_apply (k : ℕ))
    rw [Measure.map_apply hprojk hB, Measure.restrict_apply (hB.preimage hprojk)]
    congr 1
    ext ω
    simp [and_comm]
  let a : ℕ → ℕ → ℝ≥0∞ := fun n k ↦
    strategicMeasure M (switchedPolicy M π₀ φ k)
      {ω | ((k + n : ℕ) : ℕ∞) < absorbingTime M ω}
  let b : ℕ → ℝ≥0∞ := fun k ↦
    strategicMeasure M π₀ {ω | (k : ℕ∞) < absorbingTime M ω}
  have ha_le : ∀ n k : ℕ, a n k ≤ b k := by
    intro n k
    dsimp [a, b]
    have hsub : {ω : ℕ → X × A | ((k + n : ℕ) : ℕ∞) < absorbingTime M ω} ⊆
        {ω : ℕ → X × A | (k : ℕ∞) < absorbingTime M ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right k n)) hω
    have hagree : strategicMeasure M (switchedPolicy M π₀ φ k)
        {ω | (k : ℕ∞) < absorbingTime M ω} =
        strategicMeasure M π₀ {ω | (k : ℕ∞) < absorbingTime M ω} := by
      have h0 := congrArg (fun m : Measure (X × A) ↦ m Set.univ)
        (switchedPolicy_restrict_map_eq_compProd M π₀ φ k 0)
      have hprojk : Measurable (fun ω : ℕ → X × A ↦ (ω k).1) :=
        measurable_fst.comp (measurable_pi_apply (k : ℕ))
      simp only [Nat.add_zero, absorbedStateKernelPow_zero, Measure.id_comp,
        Measure.map_apply (measurable_pi_apply (k : ℕ)) MeasurableSet.univ,
        Measure.map_apply hprojk MeasurableSet.univ,
        Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,
        Measure.compProd_apply MeasurableSet.univ,
        measure_univ, lintegral_one] at h0
      exact h0
    exact (measure_mono hsub).trans hagree.le
  have ha_tendsto : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ a n k) atTop (𝓝 0) := by
    intro k
    let E : ℕ → Set (ℕ → X × A) := fun n ↦ {ω | ((k + n : ℕ) : ℕ∞) < absorbingTime M ω}
    have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
      measurableSet_natCast_lt_absorbingTime M (k + n)
    have hE_anti : Antitone E := by
      intro m n hmn ω hω
      simp only [E, mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.add_le_add_left hmn k)) hω
    have hE_inter : (⋂ n : ℕ, E n) = {ω | absorbingTime M ω = ⊤} := by
      ext ω
      simp only [mem_iInter, E, mem_ofPred_eq]
      constructor
      · intro hall
        by_contra hne
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        have hlt := hall m
        rw [← hm, Nat.cast_lt] at hlt
        omega
      · intro htop n
        rw [htop]
        exact ENat.natCast_lt_top _
    have hnull : strategicMeasure M (switchedPolicy M π₀ φ k) (⋂ n : ℕ, E n) = 0 := by
      rw [hE_inter]
      have hfin_k := hM (switchedPolicy M π₀ φ k)
      by_contra hne
      have hconst : ∀ t : ℕ,
          strategicMeasure M (switchedPolicy M π₀ φ k) {ω | absorbingTime M ω = ⊤} ≤
            strategicMeasure M (switchedPolicy M π₀ φ k) {ω | (t : ℕ∞) < absorbingTime M ω} := by
        intro t
        refine measure_mono fun ω hω ↦ ?_
        rw [mem_ofPred_eq] at hω ⊢
        rw [hω]
        exact ENat.natCast_lt_top t
      have htop : (∑' t : ℕ,
          strategicMeasure M (switchedPolicy M π₀ φ k) {ω | (t : ℕ∞) < absorbingTime M ω}) = ⊤ :=
        top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hne).symm.trans_le
          (tsum_le_tsum hconst))
      exact hfin_k.ne htop
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top _ _⟩
  have htsum_tendsto : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, a n k) atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) b
      (fun _ ↦ measurable_of_countable _)
      (fun n ↦ ae_of_all _ fun k ↦ ha_le n k)
      (by rw [lintegral_count]; exact (hM π₀).ne)
      (ae_of_all _ ha_tendsto)
    simp only [lintegral_count, tsum_zero] at hdom
    exact hdom
  have hrel : ∀ n : ℕ,
      ((absorbedStateKernelPow M φ n) ∘ₘ (occupancyMeasure M π₀).fst) Set.univ =
        ∑' k : ℕ, a n k := by
    intro n
    rw [hfst_eq, Measure.bind_apply MeasurableSet.univ (absorbedStateKernelPow M φ n).aemeasurable,
      lintegral_sum_measure]
    refine tsum_congr fun k ↦ ?_
    have h0 := congrArg (fun m : Measure (X × A) ↦ m Set.univ)
      (switchedPolicy_restrict_map_eq_compProd M π₀ φ k n)
    simp only [Measure.map_apply (measurable_pi_apply (k + n)) MeasurableSet.univ,
      Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,
      Measure.compProd_apply MeasurableSet.univ,
      measure_univ, lintegral_one,
      Measure.bind_apply MeasurableSet.univ
        (absorbedStateKernelPow M φ n).aemeasurable] at h0
    dsimp [ν, a]
    exact h0.symm
  simp_rw [hrel]
  exact htsum_tendsto

/-- If a finite measure `δ` on `X` is absolutely continuous with respect to
`(occupancyMeasure M π₀).fst`, then `((absorbedStateKernelPow M φ n) ∘ₘ δ) Set.univ → 0` as
`n → ∞`. -/
lemma tendsto_absorbedStateKernelPow_of_absolutelyContinuous {M : AbsorbingMDP X A d}
    (hM : IsAbsorbing M) (π₀ : Policy M) (φ : StationaryPolicy M)
    {δ : Measure X} [IsFiniteMeasure δ] (hδ : δ ≪ (occupancyMeasure M π₀).fst) :
    Tendsto (fun n : ℕ ↦ ((absorbedStateKernelPow M φ n) ∘ₘ δ) Set.univ) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (occupancyMeasure M π₀) := isFiniteMeasure_occupancyMeasure hM π₀
  let f : ℕ → X → ℝ≥0∞ := fun n x ↦ absorbedStateKernelPow M φ n x Set.univ
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (absorbedStateKernelPow M φ n).measurable_coe MeasurableSet.univ
  have hf_le : ∀ n : ℕ, ∀ x : X, f n x ≤ 1 := fun n x ↦
    absorbedStateKernelPow_apply_le_one M φ n x Set.univ
  have hf_anti : ∀ x : X, Antitone (fun n : ℕ ↦ f n x) := by
    intro x m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ r ihr =>
      refine le_trans ?_ (ihr (Nat.le_add_right m r))
      dsimp [f]
      rw [← Nat.add_assoc, absorbedStateKernelPow_succ, Kernel.comp_apply,
        Measure.bind_apply MeasurableSet.univ (absorbedStateKernel M φ).aemeasurable]
      calc
        ∫⁻ y : X, absorbedStateKernel M φ y Set.univ ∂absorbedStateKernelPow M φ (m + r) x
          ≤ ∫⁻ _y : X, (1 : ℝ≥0∞) ∂absorbedStateKernelPow M φ (m + r) x := by
            refine lintegral_mono fun y ↦ ?_
            rw [absorbedStateKernel_def, Kernel.restrict_apply]
            exact (Measure.restrict_apply_le _ _).trans prob_le_one
        _ = absorbedStateKernelPow M φ (m + r) x Set.univ := by simp
  have hlim_zero : ∀ᵐ x ∂(occupancyMeasure M π₀).fst, Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 0) := by
    let g : X → ℝ≥0∞ := fun x ↦ ⨅ n : ℕ, f n x
    have hg_meas : Measurable g := Measurable.iInf hf_meas
    have hg_tendsto : ∀ x : X, Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 (g x)) := fun x ↦
      tendsto_atTop_iInf (hf_anti x)
    have h_int_g : ∫⁻ x : X, g x ∂(occupancyMeasure M π₀).fst = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (tendsto_absorbedStateKernelPow_occupancy_fst hM π₀ φ) fun n ↦ ?_
      rw [Measure.bind_apply MeasurableSet.univ (absorbedStateKernelPow M φ n).aemeasurable]
      exact lintegral_mono fun x ↦ iInf_le (fun m ↦ f m x) n
    have hg_ae : g =ᵐ[(occupancyMeasure M π₀).fst] 0 :=
      (lintegral_eq_zero_iff hg_meas).mp h_int_g
    filter_upwards [hg_ae] with x hx
    simpa [hx] using hg_tendsto x
  have hlim_δ : ∀ᵐ x ∂δ, Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 0) := hδ hlim_zero
  have hdom : Tendsto (fun n : ℕ ↦ ∫⁻ x : X, f n x ∂δ) atTop (𝓝 (∫⁻ _x : X, (0 : ℝ≥0∞) ∂δ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      hf_meas
      (fun n ↦ ae_of_all _ fun x ↦ hf_le n x)
      ?_ hlim_δ
    simp [measure_ne_top]
  simp only [lintegral_const, zero_mul] at hdom
  have heq : ∀ n : ℕ, ((absorbedStateKernelPow M φ n) ∘ₘ δ) Set.univ = ∫⁻ x : X, f n x ∂δ := fun n ↦
    Measure.bind_apply MeasurableSet.univ (absorbedStateKernelPow M φ n).aemeasurable
  simp_rw [heq]
  exact hdom

/-- **Lemma 2.9** (`arXiv:2510.04808` / Dufour–Prieto-Rumeau 2025): if `M` is `Δ`-absorbing,
`ν ∈ 𝒞` solves the characteristic equations, and `ν ≪ μ_{π₀}` for some admissible policy `π₀`,
then there exists a randomized stationary policy `φ ∈ 𝕊` whose occupancy measure equals `ν`. -/
theorem mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous
    [StandardBorelSpace A] {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    {ν : SignedMeasure (X × A)} (hνC : ν ∈ characteristicSet M)
    (π₀ : Policy M) (h_ac : ν.toJordanDecomposition.posPart ≪ occupancyMeasure M π₀) :
    ∃ φ : StationaryPolicy M,
      (have : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
        isFiniteMeasure_occupancyMeasure hM φ.toPolicy
       (occupancyMeasure M φ.toPolicy).toSignedMeasure) = ν := by
  let δ : Measure (X × A) := ν.toJordanDecomposition.posPart
  have hδ_fin : IsFiniteMeasure δ := inferInstance
  have hδ_signed : δ.toSignedMeasure = ν := toSignedMeasure_posPart_eq_of_nonneg hνC.1
  have hδ_K : δ M.admissibleᶜ = 0 := by
    have hev := congrArg (fun ξ : SignedMeasure (X × A) ↦ ξ M.admissibleᶜ) hδ_signed
    simp only [Measure.toSignedMeasure_apply, M.measurableSet_admissible.compl, ↓reduceIte,
      Measure.real_def, hνC.2.1] at hev
    exact ((ENNReal.toReal_eq_zero_iff _).mp hev).resolve_right (measure_ne_top _ _)
  obtain ⟨φ, hφ_eq⟩ := exists_stationaryPolicy_compProd_eq M δ hδ_K
  have hδ_inv :
      δ.fst = M.initial.restrict M.absorbingSetᶜ + (absorbedStateKernel M φ) ∘ₘ δ.fst := by
    ext B hB
    have hcharB := congrArg (fun ξ : SignedMeasure X ↦ ξ B) hνC.2.2
    have hmapB : ν (Prod.fst ⁻¹' B) = (δ.fst B).toReal := by
      rw [← hδ_signed]
      simp [Measure.toSignedMeasure_apply, hB.preimage measurable_fst, Measure.real_def,
        Measure.fst_apply hB]
    have hbind_eq : (⇑M.transition ∘ₘ δ) = (⇑M.transition ∘ₘ (δ.fst ⊗ₘ φ.kernel)) := by
      rw [← hφ_eq]
    have hQ_eq : signedKernelComp M.transition ν (B ∩ M.absorbingSetᶜ) =
        (((absorbedStateKernel M φ) ∘ₘ δ.fst) B).toReal := by
      rw [← hδ_signed, signedKernelComp_toSignedMeasure, absorbedStateKernel_bind]
      simp only [Measure.toSignedMeasure_apply, hB.inter M.measurableSet_absorbingSet.compl,
        ↓reduceIte, Measure.real_def, Measure.restrict_apply hB]
      congr 2
    have hfin_abs : IsFiniteMeasure ((absorbedStateKernel M φ) ∘ₘ δ.fst) :=
      ⟨by rw [absorbedStateKernel_bind]; exact measure_lt_top _ _⟩
    simp only [VectorMeasure.map_apply _ measurable_fst hB,
      VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
      add_apply, Measure.toSignedMeasure_apply, hB.inter M.measurableSet_absorbingSet.compl,
      ↓reduceIte, Measure.real_def, hmapB, hQ_eq] at hcharB
    have h1 : (δ.fst B).toReal =
        ((M.initial.restrict M.absorbingSetᶜ + (absorbedStateKernel M φ) ∘ₘ δ.fst) B).toReal := by
      simp only [add_apply, Measure.restrict_apply hB,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact hcharB
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  obtain ⟨α, hα0, hα_succ, hα_traj⟩ := stationary_restrict_map_eq_compProd M φ
  have hα_fin : ∀ t : ℕ, IsFiniteMeasure (α t) := by
    intro t
    induction t with
    | zero => rw [hα0]; infer_instance
    | succ r ihr => rw [hα_succ r]; infer_instance
  have hα_pow : ∀ t : ℕ, (absorbedStateKernelPow M φ t) ∘ₘ α 0 = α t := by
    intro t
    induction t with
    | zero => simp [absorbedStateKernelPow_zero]
    | succ r ihr =>
      let _ : IsFiniteMeasure (α r) := hα_fin r
      rw [absorbedStateKernelPow_succ, ← Measure.comp_assoc, ihr, absorbedStateKernel_bind,
        hα_succ r]
  have hpow_comm : ∀ r : ℕ,
      (absorbedStateKernel M φ) ∘ₖ (absorbedStateKernelPow M φ r) =
        (absorbedStateKernelPow M φ r) ∘ₖ (absorbedStateKernel M φ) := by
    intro r
    induction r with
    | zero => simp [absorbedStateKernelPow_zero]
    | succ k ih =>
      rw [absorbedStateKernelPow_succ, Kernel.comp_assoc, ih]
  have hδ_expand : ∀ n : ℕ,
      δ.fst = (∑ t ∈ Finset.range n, α t) + (absorbedStateKernelPow M φ n) ∘ₘ δ.fst := by
    intro n
    induction n with
    | zero => simp [absorbedStateKernelPow_zero]
    | succ r ihr =>
      conv_lhs => rw [ihr]
      rw [Finset.sum_range_succ, add_assoc, ← hα_pow r]
      congr 1
      rw [absorbedStateKernelPow_succ, hpow_comm r, ← Measure.comp_assoc]
      conv_lhs => rw [hδ_inv, ← hα0]
      ext B hB
      rw [Measure.bind_apply hB (absorbedStateKernelPow M φ r).aemeasurable, lintegral_add_measure,
        add_apply, Measure.bind_apply hB (absorbedStateKernelPow M φ r).aemeasurable,
        Measure.bind_apply hB (absorbedStateKernelPow M φ r).aemeasurable]
  have hlint_range : ∀ (f : X → ℝ≥0∞) (n : ℕ),
      ∫⁻ x : X, f x ∂(∑ t ∈ Finset.range n, α t) =
        ∑ t ∈ Finset.range n, ∫⁻ x : X, f x ∂α t := by
    intro f n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure, ihm]
  have hμ_le_δ : occupancyMeasure M φ.toPolicy ≤ δ := by
    refine Measure.le_iff.mpr fun Γ hΓ ↦ ?_
    rw [occupancyMeasure_apply M φ.toPolicy hΓ, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
    calc
      ∑ t ∈ s, strategicMeasure M φ.toPolicy
          ({ω | (t : ℕ∞) < absorbingTime M ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ)
        ≤ ∑ t ∈ Finset.range n, strategicMeasure M φ.toPolicy
            ({ω | (t : ℕ∞) < absorbingTime M ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ) :=
          Finset.sum_le_sum_of_subset hn
      _ = ∑ t ∈ Finset.range n, (α t ⊗ₘ φ.kernel) Γ := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have ht := congrArg (fun m : Measure (X × A) ↦ m Γ) (hα_traj t)
          rwa [Measure.map_apply (measurable_pi_apply t) hΓ,
            Measure.restrict_apply (hΓ.preimage (measurable_pi_apply t)),
            Set.inter_comm] at ht
      _ ≤ δ Γ := by
          have hexp := congrArg (fun m : Measure X ↦ (m ⊗ₘ φ.kernel) Γ) (hδ_expand n)
          rw [← hφ_eq] at hexp
          conv_rhs =>
            rw [hexp, Measure.compProd_apply hΓ, lintegral_add_measure, hlint_range]
          simp only [Measure.compProd_apply hΓ]
          exact le_self_add
  have hδ_fst_ac : δ.fst ≪ (occupancyMeasure M π₀).fst := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 ↦ ?_
    rw [Measure.fst_apply hB] at h0 ⊢
    exact h_ac h0
  have huniv_eq : occupancyMeasure M φ.toPolicy Set.univ = δ Set.univ := by
    have htend_rem := tendsto_absorbedStateKernelPow_of_absolutelyContinuous hM π₀ φ hδ_fst_ac
    have hrem_eq : ∀ n : ℕ,
        δ Set.univ =
          (∑ t ∈ Finset.range n, (α t ⊗ₘ φ.kernel) Set.univ) +
            ((absorbedStateKernelPow M φ n) ∘ₘ δ.fst) Set.univ := by
      intro n
      have hexp := congrArg (fun m : Measure X ↦ (m ⊗ₘ φ.kernel) Set.univ) (hδ_expand n)
      rw [← hφ_eq] at hexp
      conv_lhs =>
        rw [hexp, Measure.compProd_apply MeasurableSet.univ, lintegral_add_measure, hlint_range]
      simp [Measure.compProd_apply MeasurableSet.univ]
    have htend_sum : Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, (α t ⊗ₘ φ.kernel) Set.univ)
        atTop (𝓝 (occupancyMeasure M φ.toPolicy Set.univ)) := by
      rw [occupancyMeasure_apply M φ.toPolicy MeasurableSet.univ]
      have hterm : ∀ t : ℕ,
          (α t ⊗ₘ φ.kernel) Set.univ =
            strategicMeasure M φ.toPolicy
              ({ω | (t : ℕ∞) < absorbingTime M ω} ∩
                (fun ω ↦ ω t) ⁻¹' Set.univ) := by
        intro t
        have ht := congrArg (fun m : Measure (X × A) ↦ m Set.univ) (hα_traj t)
        rw [Measure.map_apply (measurable_pi_apply t) MeasurableSet.univ,
          Measure.restrict_apply (MeasurableSet.univ.preimage (measurable_pi_apply t)),
          Set.inter_comm] at ht
        exact ht.symm
      simp_rw [hterm]
      exact ENNReal.tendsto_nat_tsum _
    have htend_rhs := htend_sum.add htend_rem
    rw [add_zero] at htend_rhs
    have htend_lhs : Tendsto (fun n : ℕ ↦
        (∑ t ∈ Finset.range n, (α t ⊗ₘ φ.kernel) Set.univ) +
          ((absorbedStateKernelPow M φ n) ∘ₘ δ.fst) Set.univ) atTop (𝓝 (δ Set.univ)) := by
      have hconst : Tendsto (fun _ : ℕ ↦ δ Set.univ) atTop (𝓝 (δ Set.univ)) := tendsto_const_nhds
      refine hconst.congr fun n ↦ ?_
      exact hrem_eq n
    exact tendsto_nhds_unique htend_rhs htend_lhs
  have hμ_eq_δ : occupancyMeasure M φ.toPolicy = δ := by
    let _ : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
      isFiniteMeasure_occupancyMeasure hM φ.toPolicy
    ext Γ hΓ
    have hle1 := Measure.le_iff.mp hμ_le_δ Γ hΓ
    have hle2 := Measure.le_iff.mp hμ_le_δ Γᶜ hΓ.compl
    have htot1 : occupancyMeasure M φ.toPolicy Γ + occupancyMeasure M φ.toPolicy Γᶜ =
        occupancyMeasure M φ.toPolicy Set.univ := measure_add_measure_compl hΓ
    have htot2 : δ Γ + δ Γᶜ = δ Set.univ := measure_add_measure_compl hΓ
    rw [huniv_eq] at htot1
    by_contra hne
    have hlt : occupancyMeasure M φ.toPolicy Γ < δ Γ := lt_of_le_of_ne hle1 hne
    have hsum_lt : occupancyMeasure M φ.toPolicy Γ + occupancyMeasure M φ.toPolicy Γᶜ <
        δ Γ + δ Γᶜ :=
      ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hle2
    rw [htot1, htot2] at hsum_lt
    exact lt_irrefl _ hsum_lt
  refine ⟨φ, ?_⟩
  simp only [hμ_eq_δ, hδ_signed]

/-- **Remark 2.5(b)**: for a `Δ`-absorbing control model `M`, every policy `π ∈ Π` has the same
occupancy measure as some randomized stationary policy `φ ∈ 𝕊`, i.e. `𝒪 = 𝒪_𝕊`. -/
theorem occupancySet_eq_stationary [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) :
    occupancySetOn M (Set.range StationaryPolicy.toPolicy) = occupancySet M := by
  ext μ
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ.toPolicy, rfl⟩
  · rintro ⟨π, rfl⟩
    let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
    have hmemC := occupancyMeasure_mem_characteristicSet hM π
    have hac : (occupancyMeasure M π).toSignedMeasure.toJordanDecomposition.posPart ≪
        occupancyMeasure M π := by
      rw [toSignedMeasure_posPart_eq_measure]
    obtain ⟨φ, hφ⟩ :=
      mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous hM hmemC π hac
    refine ⟨φ.toPolicy, ⟨φ, rfl⟩, ?_⟩
    let _ : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
      isFiniteMeasure_occupancyMeasure hM φ.toPolicy
    ext Γ hΓ
    have hev := congrArg (fun ξ : SignedMeasure (X × A) ↦ ξ Γ) hφ
    simp only [Measure.toSignedMeasure_apply, hΓ, ↓reduceIte, Measure.real_def] at hev
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hev

end Lemma29

end Papers.arxiv_2512_17511
