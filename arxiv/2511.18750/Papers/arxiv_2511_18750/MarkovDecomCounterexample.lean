module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.MarkovDecomposition
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bandit Markov Decomposition Erratum Counterexample

This module formalizes the genuine 2-arm symmetric greedy bandit counterexample
(`counterexample_lemma_MC_decom`) to the unqualified factorization claim (`lemma-MC-decom`) from
`arXiv:2511.18750v1` (`main.tex`).

## Main declarations

* `Papers.«arxiv-2511.18750».counterexample_lemma_MC_decom`

## Source correspondence

* `lemma-MC-decom` (`main.tex:964-993, 1027-1128`): `counterexample_lemma_MC_decom`

## Formalization notes

* The unqualified factorization `P(ℰ_1(T)) = (D_{1,T} / D_{2,T}) * D_{3,T}` (`lemma-MC-decom`)
  fails on a genuine 2-arm symmetric greedy bandit (`K = 2`, `T = 8`, `ucb _ a m _ := m a`,
  `γ₁ = γ₂ = 0`, `λ = 2 / 5`) with centered bounded `1`-sub-Gaussian rewards
  `ν = (1/2) δ_{-1/2} + (1/2) δ_{1/2}` and i.i.d. uniform tie-breaking; see
  `counterexample_lemma_MC_decom` (and `lemma_MC_decom_of_const_future` in
  `MarkovDecomposition.lean` for the repaired factorization).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section DecompositionCounterexample

private noncomputable def binCyl (Sp Sn : Finset (Fin 2 × ℕ)) (T0 T1 : Finset ℕ) :
    Set ((Fin 2 × ℕ → ℝ) × (ℕ → TiePriority 2)) :=
  ((⋂ p ∈ Sp, (fun ω ↦ ω.1 p) ⁻¹' {1 / 2}) ∩
    (⋂ p ∈ Sn, (fun ω ↦ ω.1 p) ⁻¹' {-1 / 2})) ∩
  ((⋂ s ∈ T0, (fun ω ↦ ω.2 s) ⁻¹' {p : TiePriority 2 | p.1 0 = 0}) ∩
    (⋂ s ∈ T1, (fun ω ↦ ω.2 s) ⁻¹' {p : TiePriority 2 | p.1 0 = 1}))

private lemma measurableSet_binCyl (Sp Sn : Finset (Fin 2 × ℕ)) (T0 T1 : Finset ℕ) :
    MeasurableSet (binCyl Sp Sn T0 T1) := by
  refine ((MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
    (MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦ ?_)).inter
    ((MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
    (MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ ?_))
  · exact (measurableSet_singleton _).preimage ((measurable_pi_apply p).comp measurable_fst)
  · exact (measurableSet_singleton _).preimage ((measurable_pi_apply p).comp measurable_fst)
  · exact (DiscreteMeasurableSpace.forall_measurableSet _).preimage
      ((measurable_pi_apply s).comp measurable_snd)
  · exact (DiscreteMeasurableSpace.forall_measurableSet _).preimage
      ((measurable_pi_apply s).comp measurable_snd)

private lemma binary_cylinder_prob
    {P₁ : Measure (Fin 2 × ℕ → ℝ)}
    {P₂ : Measure (ℕ → TiePriority 2)} [IsProbabilityMeasure P₂]
    {ν : Measure ℝ} (hν_pos : ν {1 / 2} = 1 / 2) (hν_neg : ν {-1 / 2} = 1 / 2)
    (ht1 : iIndepFun (fun (p : Fin 2 × ℕ) (x : Fin 2 × ℕ → ℝ) ↦ x p) P₁)
    (ht1_law : ∀ p : Fin 2 × ℕ, HasLaw (fun x : Fin 2 × ℕ → ℝ ↦ x p) ν P₁)
    (ht2 : iIndepFun (fun (s : ℕ) (y : ℕ → TiePriority 2) ↦ y s) P₂)
    (ht2_law : ∀ s : ℕ, HasLaw (fun y : ℕ → TiePriority 2 ↦ y s) (unifPermMeasure 2) P₂)
    (hunif : ∀ a : Fin 2, unifPermMeasure 2 {p : TiePriority 2 | p.1 0 = a} = 1 / 2)
    (Spos Sneg : Finset (Fin 2 × ℕ)) (T0 T1 : Finset ℕ)
    (hdisj : Disjoint Spos Sneg) (hdisjT : Disjoint T0 T1) :
    (P₁.prod P₂) (binCyl Spos Sneg T0 T1) =
      (1 / 2 : ℝ≥0∞) ^ (Spos.card + Sneg.card + T0.card + T1.card) := by
  let Ω₁ := Fin 2 × ℕ → ℝ; let Ω₂ := ℕ → TiePriority 2
  let fT : Fin 2 × ℕ → Set ℝ := fun p ↦ if p ∈ Spos then {1 / 2} else {-1 / 2}
  let fS : ℕ → Set (TiePriority 2) := fun s ↦ if s ∈ T0 then {p | p.1 0 = 0} else {p | p.1 0 = 1}
  let E₁ : Set Ω₁ := ⋂ p ∈ Spos ∪ Sneg, (fun x : Ω₁ ↦ x p) ⁻¹' fT p
  let E₂ : Set Ω₂ := ⋂ s ∈ T0 ∪ T1, (fun y : Ω₂ ↦ y s) ⁻¹' fS s
  have hE1 : (⋂ p ∈ Spos, (fun ω : Ω₁ × Ω₂ ↦ ω.1 p) ⁻¹' {1 / 2}) ∩
      (⋂ p ∈ Sneg, (fun ω : Ω₁ × Ω₂ ↦ ω.1 p) ⁻¹' {-1 / 2}) = Prod.fst ⁻¹' E₁ := by
    ext ⟨x, y⟩
    simp only [E₁, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_union, fT]
    refine ⟨fun ⟨h1, h2⟩ p hp ↦ hp.elim (fun h ↦ by simp [h, h1 p h])
        (fun h ↦ by simp [Finset.disjoint_left.mp hdisj.symm h, h2 p h]),
      fun h ↦ ⟨fun p hp ↦ by simpa [hp] using h p (Or.inl hp),
        fun p hp ↦ by simpa [Finset.disjoint_left.mp hdisj.symm hp] using h p (Or.inr hp)⟩⟩
  have hE2 : (⋂ s ∈ T0, (fun ω : Ω₁ × Ω₂ ↦ ω.2 s) ⁻¹' {p : TiePriority 2 | p.1 0 = 0}) ∩
      (⋂ s ∈ T1, (fun ω : Ω₁ × Ω₂ ↦ ω.2 s) ⁻¹' {p : TiePriority 2 | p.1 0 = 1}) =
      Prod.snd ⁻¹' E₂ := by
    ext ⟨x, y⟩
    simp only [E₂, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
      Finset.mem_union, fS]
    refine ⟨fun ⟨h0, h1⟩ s hs ↦ hs.elim (fun h ↦ by simp [h, h0 s h])
        (fun h ↦ by simp [Finset.disjoint_left.mp hdisjT.symm h, h1 s h]),
      fun h ↦ ⟨fun s hs ↦ by simpa [hs] using h s (Or.inl hs),
        fun s hs ↦ by simpa [Finset.disjoint_left.mp hdisjT.symm hs] using h s (Or.inr hs)⟩⟩
  have hmT : ∀ p ∈ Spos ∪ Sneg, MeasurableSet (fT p) := fun p _ ↦ by
    dsimp only [fT]; split_ifs <;> exact measurableSet_singleton _
  have hmS : ∀ s ∈ T0 ∪ T1, MeasurableSet (fS s) :=
    fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hP1 : ∀ p ∈ Spos ∪ Sneg, P₁ ((fun x : Ω₁ ↦ x p) ⁻¹' fT p) = 1 / 2 := fun p hp ↦ by
    rw [← Measure.map_apply (measurable_pi_apply p) (hmT p hp), (ht1_law p).map_eq]
    dsimp only [fT]; split_ifs <;> assumption
  have hP2 : ∀ s ∈ T0 ∪ T1, P₂ ((fun y : Ω₂ ↦ y s) ⁻¹' fS s) = 1 / 2 := fun s hs ↦ by
    rw [← Measure.map_apply (measurable_pi_apply s) (hmS s hs), (ht2_law s).map_eq]
    dsimp only [fS]; split_ifs <;> exact hunif _
  rw [binCyl, hE1, hE2, show Prod.fst ⁻¹' E₁ ∩ Prod.snd ⁻¹' E₂ = E₁ ×ˢ E₂ from rfl,
    Measure.prod_prod, show E₁ = ⋂ p ∈ Spos ∪ Sneg, (fun x : Ω₁ ↦ x p) ⁻¹' fT p from rfl,
    show E₂ = ⋂ s ∈ T0 ∪ T1, (fun y : Ω₂ ↦ y s) ⁻¹' fS s from rfl,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp ht1) (Spos ∪ Sneg) hmT,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp ht2) (T0 ∪ T1) hmS,
    Finset.prod_congr rfl hP1, Finset.prod_congr rfl hP2, Finset.prod_const, Finset.prod_const,
    Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisjT]
  ring

private lemma iIndepFun_prod_fst {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {f : ι → Ω₁ → α} (hf : iIndepFun f P₁)
    (hfm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.1) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap : ∀ s : Set Ω₁, MeasurableSet s → (P₁.prod P₂) (Prod.fst ⁻¹' s) = P₁ s :=
    fun s hs ↦ by
      rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod, measure_univ, one_smul]
  have hms : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    .biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hfm i)
  have hEq : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by ext; simp
  calc (P₁.prod P₂) (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i)
      = P₁ (⋂ i ∈ S, f i ⁻¹' sets i) := hEq ▸ hmap _ hms
    _ = ∏ i ∈ S, P₁ (f i ⁻¹' sets i) := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf S hsets
    _ = ∏ i ∈ S, (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) :=
      Finset.prod_congr rfl fun i hi ↦ (hmap _ ((hsets i hi).preimage (hfm i))).symm

private lemma iIndepFun_prod_snd {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {g : ι → Ω₂ → α} (hg : iIndepFun g P₂)
    (hgm : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ g i ω.2) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap : ∀ s : Set Ω₂, MeasurableSet s → (P₁.prod P₂) (Prod.snd ⁻¹' s) = P₂ s :=
    fun s hs ↦ by
      rw [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]
  have hms : MeasurableSet (⋂ i ∈ S, g i ⁻¹' sets i) :=
    .biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hgm i)
  have hEq : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by ext; simp
  calc (P₁.prod P₂) (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i)
      = P₂ (⋂ i ∈ S, g i ⁻¹' sets i) := hEq ▸ hmap _ hms
    _ = ∏ i ∈ S, P₂ (g i ⁻¹' sets i) := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg S hsets
    _ = ∏ i ∈ S, (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i) :=
      Finset.prod_congr rfl fun i hi ↦ (hmap _ ((hsets i hi).preimage (hgm i))).symm

/-- **Erratum counterexample for `lemma-MC-decom` (`main.tex:964-993, 1027-1128`)**: on a genuine
2-arm symmetric greedy bandit (`K = 2`, `T = 8`, `ucb _ a m _ := m a`, `γ₁ = γ₂ = 0`, `λ = 2 / 5`)
with centered bounded `1`-sub-Gaussian rewards `ν = (1/2) δ_{-1/2} + (1/2) δ_{1/2}` and i.i.d.
uniform tie-breaking, we have `D_{1,8} = 1 / 8`, `D_{2,8} = 5 / 16 > 0`, `D_{3,8} ≥ 11 / 1024`,
and `P(ℰ_1(8)) ≤ 1 / 256 < 11 / 2560 ≤ (D_{1,8} / D_{2,8}) * D_{3,8}`, so both
`P(ℰ_1(T))` and `P(ℰ_1(T) ∩ {λ < V_{0,γ₁}(T / (2K))})` strictly differ from
`(D_{1,T} / D_{2,T}) * D_{3,T}`. -/
theorem counterexample_lemma_MC_decom :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (ucb : ℕ → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℕ) → ℝ)
      (tape : Fin 2 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 2)
      (T : ℕ) (γ₁ γ₂ lam : ℝ),
      T = 8 ∧ 2 * 2 ≤ T ∧ T / (2 * 2) + 1 ≤ T ∧
      IsMeasurableUCB ucb ∧ IsSymmetricUCB ucb ∧ IsHorizonIndepUCB ucb ∧
      IsNonPulledAntitone ucb ∧
      (∀ b j, Measurable (tape b j)) ∧ (∀ s, Measurable (tie s)) ∧
      (∀ b j, HasLaw (tape b j) ν P) ∧
      (∀ b j, HasSubgaussianMGF (tape b j) 1 P) ∧
      (∀ b j, ∫ ω, tape b j ω ∂P = 0) ∧
      (∀ s, HasLaw (tie s) (unifPermMeasure 2) P) ∧
      iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P ∧
      iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P ∧
      0 < probD2 P tape (runOptimismAct ucb T tape tie) T γ₁ lam ∧
      P.real (eventE1 tape (runOptimismAct ucb T tape tie) T γ₁ γ₂ lam) ≠
        (probD1 P tape (runOptimismAct ucb T tape tie) T γ₁ γ₂ lam /
          probD2 P tape (runOptimismAct ucb T tape tie) T γ₁ lam) *
          probD3 P tape (runOptimismAct ucb T tape tie) T γ₁ lam ∧
      P.real (eventE1 tape (runOptimismAct ucb T tape tie) T γ₁ γ₂ lam ∩
          {ω | lam < pseudoUCB tape (runOptimismAct ucb T tape tie) 0 γ₁ (T / (2 * 2)) ω}) ≠
        (probD1 P tape (runOptimismAct ucb T tape tie) T γ₁ γ₂ lam /
          probD2 P tape (runOptimismAct ucb T tape tie) T γ₁ lam) *
          probD3 P tape (runOptimismAct ucb T tape tie) T γ₁ lam := by
  let ν : Measure ℝ :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ))
  have hhalf : ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞)) = 1 := by
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simpa only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hhalf⟩
  let Ω₁ := Fin 2 × ℕ → ℝ; let Ω₂ := ℕ → TiePriority 2; let Ω := Ω₁ × Ω₂
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ ↦ ν
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ ↦ unifPermMeasure 2
  let P : Measure Ω := P₁.prod P₂
  let ucb : ℕ → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℕ) → ℝ := fun _ a m _ ↦ m a
  let tape : Fin 2 → ℕ → Ω → ℝ := fun b j ω ↦ ω.1 (b, j)
  let tie : ℕ → Ω → TiePriority 2 := fun s ω ↦ ω.2 s
  let T : ℕ := 8; let act := runOptimismAct ucb T tape tie
  have htape_m : ∀ b j, Measurable (tape b j) :=
    fun b j ↦ (measurable_pi_apply (b, j)).comp measurable_fst
  have htie_m : ∀ s, Measurable (tie s) := fun s ↦ (measurable_pi_apply s).comp measurable_snd
  have hmeas_ucb : IsMeasurableUCB ucb :=
    (isMeasurableUCB_iff ucb).mpr fun _ a _ ↦ measurable_pi_apply a
  have hsym_ucb : IsSymmetricUCB ucb := (isSymmetricUCB_iff ucb).mpr fun _ _ _ _ _ ↦ by simp [ucb]
  have hhi_ucb : IsHorizonIndepUCB ucb := (isHorizonIndepUCB_iff ucb).mpr fun _ _ _ _ _ ↦ rfl
  have hanti_ucb : IsNonPulledAntitone ucb :=
    (isNonPulledAntitone_iff ucb).mpr fun _ _ _ _ _ _ _ _ _ h ↦ h.le
  have ht1_law : ∀ p : Fin 2 × ℕ, HasLaw (fun x : Ω₁ ↦ x p) ν P₁ := fun p ↦
    ⟨(measurable_pi_apply p).aemeasurable, Measure.infinitePi_map_eval _ p⟩
  have ht2_law : ∀ s : ℕ, HasLaw (fun y : Ω₂ ↦ y s) (unifPermMeasure 2) P₂ := fun s ↦
    ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  have htape_law : ∀ b j, HasLaw (tape b j) ν P := fun b j ↦
    ⟨(htape_m b j).aemeasurable, by
      change P.map ((fun x : Ω₁ ↦ x (b, j)) ∘ Prod.fst) = ν
      rw [← Measure.map_map (measurable_pi_apply (b, j)) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure 2) P := fun s ↦
    ⟨(htie_m s).aemeasurable, by
      change P.map ((fun y : Ω₂ ↦ y s) ∘ Prod.snd) = unifPermMeasure 2
      rw [← Measure.map_map (measurable_pi_apply s) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have ht1 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin 2 × ℕ ↦ ν)
  have ht2 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unifPermMeasure 2)
  have htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P :=
    iIndepFun_prod_fst ht1 fun p ↦ measurable_pi_apply p
  have htie_indep : iIndepFun tie P := iIndepFun_prod_snd ht2 fun s ↦ measurable_pi_apply s
  have hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P := by
    have hind : IndepFun (Prod.snd : Ω → Ω₂) (Prod.fst : Ω → Ω₁) P :=
      (@indepFun_prod Ω₁ Ω₂ _ _ P₁ P₂ _ _ Ω₁ Ω₂ _ _ id id measurable_id measurable_id).symm
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le hind (iSup_le fun s ↦ ?_) (iSup_le fun p ↦ ?_)
    · change MeasurableSpace.comap ((fun y : Ω₂ ↦ y s) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply s))
    · change MeasurableSpace.comap ((fun x : Ω₁ ↦ x p) ∘ Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply p))
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; change ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (by norm_num : (-1 / 2 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ),
      Set.indicator_of_notMem (by norm_num : (1 / 2 : ℝ) ∉ (Set.Icc (-1 : ℝ) 1)ᶜ),
      mul_zero, add_zero]
  have hν_int : ∫ x : ℝ, x ∂ν = 0 := by
    have hi : ∀ c : ℝ, Integrable (fun x : ℝ ↦ x) ((1 / 2 : ℝ≥0∞) • Measure.dirac c) := fun c ↦
      (integrable_dirac (f := fun x : ℝ ↦ x) (by simp)).smul_measure (by simp)
    dsimp only [ν]
    rw [integral_add_measure (hi (-1 / 2)) (hi (1 / 2)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; norm_num
  have htape_int : ∀ b j, ∫ ω, tape b j ω ∂P = 0 :=
    fun b j ↦ by rw [(htape_law b j).integral_eq, hν_int]
  have htape_subG : ∀ b j, HasSubgaussianMGF (tape b j) 1 P := fun b j ↦ by
    have hmem_ae : ∀ᵐ ω ∂P, tape b j ω ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff, show {ω : Ω | ¬tape b j ω ∈ Set.Icc (-1 : ℝ) 1} =
          tape b j ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
        ← Measure.map_apply (htape_m b j) measurableSet_Icc.compl, (htape_law b j).map_eq]
      exact ae_iff.mp hν_ae
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (htape_m b j).aemeasurable
      hmem_ae (htape_int b j)
    have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num]; ext; norm_num
    rwa [hc] at hsub
  have hν_pos : ν {1 / 2} = 1 / 2 := by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (1 / 2 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (-1 / 2 : ℝ) ∉ ({1 / 2} : Set ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (1 / 2 : ℝ)), Pi.one_apply, mul_zero, mul_one,
      zero_add]
  have hν_neg : ν {-1 / 2} = 1 / 2 := by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (-1 / 2 : ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (-1 / 2 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (1 / 2 : ℝ) ∉ ({-1 / 2} : Set ℝ)),
      Pi.one_apply, mul_zero, mul_one, add_zero]
  have htape_ae_vals : ∀ b j, ∀ᵐ ω ∂P, tape b j ω = -1 / 2 ∨ tape b j ω = 1 / 2 := fun b j ↦ by
    have hm : MeasurableSet ({-1 / 2, 1 / 2}ᶜ : Set ℝ) :=
      ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
    rw [ae_iff, show {ω : Ω | ¬(tape b j ω = -1 / 2 ∨ tape b j ω = 1 / 2)} =
        tape b j ⁻¹' ({-1 / 2, 1 / 2}ᶜ) by ext; simp,
      ← Measure.map_apply (htape_m b j) hm, (htape_law b j).map_eq]
    simp only [ν, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem (by simp : (-1 / 2 : ℝ) ∉ ({-1 / 2, 1 / 2}ᶜ : Set ℝ)),
      Set.indicator_of_notMem (by simp : (1 / 2 : ℝ) ∉ ({-1 / 2, 1 / 2}ᶜ : Set ℝ)),
      mul_zero, add_zero]
  have hunif_half : ∀ a : Fin 2, unifPermMeasure 2 {p : TiePriority 2 | p.1 0 = a} = 1 / 2 := by
    intro a; let S : Set (TiePriority 2) := {p | p.1 0 = a}
    have hS : MeasurableSet S := DiscreteMeasurableSpace.forall_measurableSet S
    have hcard_f : (Finset.univ.filter fun p : TiePriority 2 ↦ p.1 0 = a).card = 1 := by
      fin_cases a <;> decide
    have hfin : S = ↑(Finset.univ.filter fun p : TiePriority 2 ↦ p.1 0 = a) := by ext p; simp [S]
    rw [unifPermMeasure_def, smul_apply, smul_eq_mul,
      show Fintype.card (TiePriority 2) = 2 by decide, Measure.count_apply hS, hfin,
      Set.encard_coe_eq_coe_finsetCard, hcard_f]; norm_num
  have hcyl := binary_cylinder_prob hν_pos hν_neg ht1 ht1_law ht2 ht2_law hunif_half
  have hprob : ∀ {Sp Sn T0 T1} (k : ℕ), Disjoint Sp Sn → Disjoint T0 T1 →
      Sp.card + Sn.card + T0.card + T1.card = k → P (binCyl Sp Sn T0 T1) = (1 / 2 : ℝ≥0∞) ^ k :=
    fun k h1 h2 hk ↦ by rw [hcyl _ _ _ _ h1 h2, hk]
  have hpc2 : ∀ a ω, pullCount act a 2 ω = 1 :=
    fun a ω ↦ pullCount_runOptimismAct_at_K ucb T tape tie a ω
  have hm_one : ∀ a t ω, pullCount act a t ω = 1 → empMean tape act a t ω = tape a 0 ω :=
    fun a t ω h1 ↦ by rw [empMean_def, h1, tapeMean_of_pos _ _ zero_lt_one, tapeSum_def]; simp
  have hm2 : ∀ a ω, pseudoUCB tape act a 0 2 ω = tape a 0 ω := fun a ω ↦ by
    rw [pseudoUCB_def, hm_one a 2 ω (hpc2 a ω), zero_div, add_zero]
  have hn_pos2 : ∀ t, 2 ≤ t → ∀ a ω, 0 < pullCount act a t ω :=
    fun t ht a ω ↦ pullCount_runOptimismAct_pos_of_le ucb T tape tie ht a ω
  have hact_tie : ∀ (t : ℕ) (ω : Ω) (m : Fin 2 → ℝ) (n : Fin 2 → ℕ) (a : Fin 2),
      (∀ b, 0 < n b) → m 0 = m 1 → (tie t ω).1 0 = a →
      chooseOptimismArm ucb T m n (tie t ω).toPerm = a := by
    intro t ω m n a hnpos hm htie0; classical
    have hun : ¬ (Finset.univ.filter fun i : Fin 2 ↦ n ((tie t ω).toPerm i) = 0).Nonempty :=
      fun ⟨i, hi⟩ ↦ (hnpos _).ne' (Finset.mem_filter.mp hi).2
    rw [chooseOptimismArm_def]; dsimp only; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hun]
    have hu : ∀ b : Fin 2, ucb T b m n = m 0 := fun b ↦ by fin_cases b <;> [rfl; exact hm.symm]
    have humax : Finset.univ.sup' Finset.univ_nonempty (fun b : Fin 2 ↦ ucb T b m n) = m 0 :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ (hu b).le)
        ((hu 0).symm.le.trans (Finset.le_sup' (fun b : Fin 2 ↦ ucb T b m n) (Finset.mem_univ 0)))
    have h0mem : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ ucb T ((tie t ω).toPerm i) m n =
        Finset.univ.sup' Finset.univ_nonempty (fun b : Fin 2 ↦ ucb T b m n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu _).trans humax.symm⟩
    rw [le_antisymm (Finset.min'_le _ 0 h0mem) (Fin.zero_le _), TiePriority.toPerm_apply, htie0]
  let good : Set Ω :=
    {ω | ∀ b : Fin 2, ∀ j ∈ Finset.range 8, tape b j ω = -1 / 2 ∨ tape b j ω = 1 / 2}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good := ae_all_iff.mpr fun b ↦
    (Filter.eventually_all_finset (Finset.range 8)).mpr fun j _ ↦ htape_ae_vals b j
  have hreal_good : ∀ E : Set Ω, P.real E = P.real (E ∩ good) := fun E ↦
    (measureReal_congr (by filter_upwards [hgood_ae] with ω hω; simp [hω])).symm
  have hact2_of_gt : ∀ {ω}, tape 1 0 ω < tape 0 0 ω → act 2 ω = 0 := fun hlt ↦
    runOptimismAct_eq_of_strictMax ucb T tape tie (le_rfl : 2 ≤ 2) fun b hb ↦ by
      fin_cases b
      · exact absurd rfl hb
      · change empMean tape act 1 2 _ < empMean tape act 0 2 _
        rw [hm_one 1 2 _ (hpc2 1 _), hm_one 0 2 _ (hpc2 0 _)]; exact hlt
  have hpc0_3_of_0 : ∀ {ω}, act 2 ω = 0 → pullCount act 0 3 ω = 2 := fun {ω} ha2 ↦ by
    rw [pullCount_succ, ite_eq_left ha2, hpc2 0 ω]
  have hpc0_3_of_1 : ∀ {ω}, act 2 ω = 1 → pullCount act 0 3 ω = 1 := fun {ω} ha2 ↦ by
    rw [pullCount_succ, ite_eq_right (by rw [ha2]; decide), hpc2 0 ω]
  have hm3_0 : ∀ ω, act 2 ω = 0 → empMean tape act 0 3 ω = (tape 0 0 ω + tape 0 1 ω) / 2 :=
    fun ω ha2 ↦ by
      rw [empMean_def, hpc0_3_of_0 ha2, tapeMean_of_pos _ _ (by decide), tapeSum_def,
        Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hm3_1 : ∀ ω, act 2 ω = 1 → empMean tape act 0 3 ω = tape 0 0 ω := fun ω ha2 ↦
    hm_one 0 3 ω (hpc0_3_of_1 ha2)
  have hfin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  have hact_eq_tie : ∀ (t : ℕ) (ω : Ω) (a : Fin 2), 2 ≤ t →
      empMean tape act 0 t ω = empMean tape act 1 t ω → (tie t ω).1 0 = a → act t ω = a :=
    fun t ω a ht hm ht_tie ↦ by
      change runOptimismAct ucb T tape tie t ω = a; rw [runOptimismAct_apply]
      exact hact_tie t ω _ _ a (fun b ↦ hn_pos2 t ht b ω) hm ht_tie
  -- 1. P(eventE1) <= 1 / 256
  let G_E1 : Set Ω := binCyl ((Finset.range 7).image ((0 : Fin 2), ·)) {(1, 0)} ∅ ∅
  have hE1_sub : eventE1 tape act T 0 0 (2 / 5) ∩ good ⊆ G_E1 := by
    rintro ω ⟨hE1, hgood⟩
    obtain ⟨hother, hfut⟩ := (eventE1_iff tape act T 0 0 (2 / 5) ω).mp hE1
    have ht10_neg : tape 1 0 ω = -1 / 2 := by
      rcases hgood 1 0 (by decide) with hneg | hpos
      · exact hneg
      · have h1 := hother 1 (by decide)
        rw [show T / (2 * 2) = 2 by decide, hm2 1 ω, hpos] at h1; norm_num at h1
    have hstep : ∀ k ≤ 6, (∀ j ≤ k, tape 0 j ω = 1 / 2) ∧ empMean tape act 0 (k + 2) ω = 1 / 2 ∧
        pullCount act 0 (k + 2) ω = k + 1 ∧ pullCount act 1 (k + 2) ω = 1 ∧
        empMean tape act 1 (k + 2) ω = -1 / 2 := by
      intro k; induction k with
      | zero =>
        intro _
        have ht00 : tape 0 0 ω = 1 / 2 := by
          rcases hgood 0 0 (by decide) with hneg | hpos
          · exfalso; have h3 := hfut 3 (by decide)
            rcases hfin2_cases (act 2 ω) with ha2 | ha2
            · rw [pseudoUCB_def, zero_div, add_zero, hm3_0 ω ha2, hneg] at h3
              rcases hgood 0 1 (by decide) with h1n | h1p <;> [rw [h1n] at h3; rw [h1p] at h3] <;>
                norm_num at h3
            · rw [pseudoUCB_def, zero_div, add_zero, hm3_1 ω ha2, hneg] at h3; norm_num at h3
          · exact hpos
        exact ⟨fun j hj ↦ Nat.le_zero.mp hj ▸ ht00, by rw [hm_one 0 2 ω (hpc2 0 ω), ht00],
          hpc2 0 ω, hpc2 1 ω, by rw [hm_one 1 2 ω (hpc2 1 ω), ht10_neg]⟩
      | succ k ih =>
        intro hk
        obtain ⟨hprev, hm0k, hpc0k, hpc1k, hm1k⟩ := ih (Nat.le_of_succ_le hk)
        have ha_k : act (k + 2) ω = 0 :=
          runOptimismAct_eq_of_strictMax ucb T tape tie (by omega : 2 ≤ k + 2) fun b hb ↦ by
            fin_cases b
            · exact absurd rfl hb
            · change empMean tape act 1 (k + 2) ω < empMean tape act 0 (k + 2) ω
              rw [hm0k, hm1k]; norm_num
        have hpc0s : pullCount act 0 (k + 3) ω = k + 2 := by
          rw [pullCount_succ, ite_eq_left ha_k, hpc0k]
        have hpc1s : pullCount act 1 (k + 3) ω = 1 := by
          rw [pullCount_succ, ite_eq_right (by rw [ha_k]; decide), hpc1k]
        have hsum_k : ∑ j ∈ Finset.range (k + 1), tape 0 j ω = (k + 1 : ℝ) * (1 / 2) := by
          rw [Finset.sum_congr rfl fun j hj ↦
              hprev j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        have hm3 : pseudoUCB tape act 0 0 (k + 3) ω =
            ((k + 1 : ℝ) * (1 / 2) + tape 0 (k + 1) ω) / (k + 2 : ℝ) := by
          rw [pseudoUCB_def, zero_div, add_zero, empMean_def, hpc0s,
            tapeMean_of_pos _ _ (by omega : 0 < k + 2), tapeSum_def,
            Finset.sum_range_succ, hsum_k]
          push_cast; ring
        have hgt := hfut (k + 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have ht_next : tape 0 (k + 1) ω = 1 / 2 := by
          rcases hgood 0 (k + 1) (Finset.mem_range.mpr (by omega)) with hneg | hpos
          · exfalso; rw [hm3, hneg, lt_div_iff₀ (by positivity)] at hgt
            have hk_le : (k : ℝ) ≤ 5 := by exact_mod_cast (by omega : k ≤ 5)
            linarith
          · exact hpos
        have hm0s : empMean tape act 0 (k + 3) ω = 1 / 2 := by
          rw [show empMean tape act 0 (k + 3) ω = pseudoUCB tape act 0 0 (k + 3) ω by
            rw [pseudoUCB_def, zero_div, add_zero], hm3, ht_next]; field_simp; ring
        refine ⟨fun j hj ↦ (eq_or_lt_of_le hj).elim (· ▸ ht_next)
          (fun h ↦ hprev j (Nat.lt_succ_iff.mp h)), hm0s, hpc0s, hpc1s,
          hm_one 1 (k + 3) ω hpc1s ▸ ht10_neg⟩
    refine ⟨⟨Set.mem_iInter₂.mpr ?_, Set.mem_iInter₂.mpr ?_⟩, Set.mem_iInter₂.mpr (by simp),
      Set.mem_iInter₂.mpr (by simp)⟩
    · rintro ⟨b, j⟩ hp
      obtain ⟨j', hj', hbj⟩ := Finset.mem_image.mp hp
      rcases Prod.ext_iff.mp hbj with ⟨rfl, rfl⟩
      exact (hstep 6 le_rfl).1 j' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))
    · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ht10_neg
  have hE1_le : P.real (eventE1 tape act T 0 0 (2 / 5)) ≤ 1 / 256 := by
    rw [hreal_good]; refine (measureReal_mono hE1_sub).trans ?_
    rw [Measure.real_def, hprob 8 (by simp) (by simp) (by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_range,
        Finset.card_singleton, Finset.card_empty])]; norm_num
  have hE1_inter_le : P.real (eventE1 tape act T 0 0 (2 / 5) ∩
      {ω | (2 / 5 : ℝ) < pseudoUCB tape act 0 0 (T / (2 * 2)) ω}) ≤ 1 / 256 :=
    (measureReal_mono Set.inter_subset_left).trans hE1_le
  -- 2. Exact D1 = 1 / 8
  let G_D1 : Set Ω := binCyl {(0, 0), (0, 1)} {(1, 0)} ∅ ∅
  have hD1_prob : probD1 P tape act T 0 0 (2 / 5) = 1 / 8 := by
    have hD1_eq : eventD1 tape act T 0 0 (2 / 5) ∩ good = G_D1 ∩ good := by
      ext ω; refine ⟨?_, ?_⟩
      · rintro ⟨hD1, hgood⟩
        rw [eventD1_def] at hD1
        rcases hD1 with ⟨h1, h0, h3⟩
        have ht10 : tape 1 0 ω = -1 / 2 := by
          rcases hgood 1 0 (by decide) with h | h
          · exact h
          · have h' := h1 1 (by decide)
            rw [show T / (2 * 2) = 2 by decide, hm2 1 ω, h] at h'; norm_num at h'
        have ht00 : tape 0 0 ω = 1 / 2 := by
          rcases hgood 0 0 (by decide) with h | h
          · rw [show T / (2 * 2) = 2 by decide, hm2 0 ω, h] at h0; norm_num at h0
          · exact h
        have ha2 : act 2 ω = 0 := hact2_of_gt (by rw [ht10, ht00]; norm_num)
        have ht01 : tape 0 1 ω = 1 / 2 := by
          rcases hgood 0 1 (by decide) with h | h
          · rw [show T / (2 * 2) + 1 = 3 by decide, pseudoUCB_def, zero_div, add_zero,
              hm3_0 ω ha2, ht00, h] at h3; norm_num at h3
          · exact h
        refine ⟨⟨⟨Set.mem_iInter₂.mpr ?_, Set.mem_iInter₂.mpr ?_⟩,
          Set.mem_iInter₂.mpr (by simp), Set.mem_iInter₂.mpr (by simp)⟩, hgood⟩
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ht00
          · rw [Finset.mem_singleton.mp hp']; exact ht01
        · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ht10
      · rintro ⟨hmem, hgood⟩
        have ht00 : tape 0 0 ω = 1 / 2 := Set.mem_iInter₂.mp hmem.1.1 (0, 0) (by simp)
        have ht01 : tape 0 1 ω = 1 / 2 := Set.mem_iInter₂.mp hmem.1.1 (0, 1) (by simp)
        have ht10 : tape 1 0 ω = -1 / 2 := Set.mem_iInter₂.mp hmem.1.2 (1, 0) (by simp)
        have ha2 : act 2 ω = 0 := hact2_of_gt (by rw [ht10, ht00]; norm_num)
        refine ⟨?_, hgood⟩
        rw [eventD1_def]
        refine ⟨fun a ha ↦ ?_, ?_, ?_⟩
        · fin_cases a
          · exact absurd rfl ha
          · change pseudoUCB tape act 1 0 (T / (2 * 2)) ω < 2 / 5
            rw [show T / (2 * 2) = 2 by decide, hm2 1 ω, ht10]; norm_num
        · rw [show T / (2 * 2) = 2 by decide, hm2 0 ω, ht00]; norm_num
        · rw [show T / (2 * 2) + 1 = 3 by decide, pseudoUCB_def, zero_div, add_zero,
            hm3_0 ω ha2, ht00, ht01]; norm_num
    rw [probD1_def, hreal_good, hD1_eq, ← hreal_good, Measure.real_def,
      hprob 3 (by decide) (by simp) (by decide)]; norm_num
  -- 3. Exact D2 = 5 / 16
  let S_D2_b : Set Ω := binCyl {(0, 0), (1, 0)} ∅ ∅ {2}
  let S_D2_c : Set Ω := binCyl {(0, 0), (1, 0), (0, 1)} ∅ {2} ∅
  have hD2_prob : probD2 P tape act T 0 (2 / 5) = 5 / 16 := by
    have hD2_eq : {ω | (2 / 5 : ℝ) < pseudoUCB tape act 0 0 (T / (2 * 2) + 1) ω} ∩ good =
        (G_D1 ∪ S_D2_b ∪ S_D2_c) ∩ good := by
      ext ω; have h3_eq : T / (2 * 2) + 1 = 3 := by decide
      rw [Set.mem_inter_iff, Set.mem_inter_iff]; constructor
      · rintro ⟨h3, hgood⟩
        simp only [Set.mem_ofPred_eq, h3_eq, pseudoUCB_def, zero_div, add_zero] at h3
        have ht00 : tape 0 0 ω = 1 / 2 := by
          rcases hgood 0 0 (by decide) with hneg | hpos
          · exfalso; rcases hfin2_cases (act 2 ω) with ha2 | ha2
            · rcases hgood 0 1 (by decide) with h1n | h1p <;>
                [rw [hm3_0 ω ha2, hneg, h1n] at h3; rw [hm3_0 ω ha2, hneg, h1p] at h3] <;>
                norm_num at h3
            · rw [hm3_1 ω ha2, hneg] at h3; norm_num at h3
          · exact hpos
        refine ⟨?_, hgood⟩
        rcases hgood 1 0 (by decide) with ht10_neg | ht10_pos
        · have ha2 : act 2 ω = 0 := hact2_of_gt (by rw [ht10_neg, ht00]; norm_num)
          have ht01 : tape 0 1 ω = 1 / 2 := by
            rcases hgood 0 1 (by decide) with h | h
            · exfalso; rw [hm3_0 ω ha2, ht00, h] at h3; norm_num at h3
            · exact h
          refine Or.inl (Or.inl ⟨⟨Set.mem_iInter₂.mpr ?_, Set.mem_iInter₂.mpr ?_⟩,
            Set.mem_iInter₂.mpr (by simp), Set.mem_iInter₂.mpr (by simp)⟩)
          · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact ht00
            · rw [Finset.mem_singleton.mp hp']; exact ht01
          · intro p hp; rw [Finset.mem_singleton.mp hp]; exact ht10_neg
        · have hm_eq2 : empMean tape act 0 2 ω = empMean tape act 1 2 ω := by
            rw [hm_one 0 2 ω (hpc2 0 ω), hm_one 1 2 ω (hpc2 1 ω), ht00, ht10_pos]
          by_cases htie2 : (tie 2 ω).1 0 = 1
          · refine Or.inl (Or.inr ⟨⟨Set.mem_iInter₂.mpr ?_, Set.mem_iInter₂.mpr (by simp)⟩,
              Set.mem_iInter₂.mpr (by simp), Set.mem_iInter₂.mpr ?_⟩)
            · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact ht00
              · rw [Finset.mem_singleton.mp hp']; exact ht10_pos
            · intro s hs; rw [Finset.mem_singleton.mp hs]; exact htie2
          · have htie20 : (tie 2 ω).1 0 = 0 := (hfin2_cases ((tie 2 ω).1 0)).resolve_right htie2
            have ha2 : act 2 ω = 0 := hact_eq_tie 2 ω 0 le_rfl hm_eq2 htie20
            have ht01 : tape 0 1 ω = 1 / 2 := by
              rcases hgood 0 1 (by decide) with h | h
              · exfalso; rw [hm3_0 ω ha2, ht00, h] at h3; norm_num at h3
              · exact h
            refine Or.inr ⟨⟨Set.mem_iInter₂.mpr ?_, Set.mem_iInter₂.mpr (by simp)⟩,
              Set.mem_iInter₂.mpr ?_, Set.mem_iInter₂.mpr (by simp)⟩
            · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact ht00
              · rcases Finset.mem_insert.mp hp' with rfl | hp''
                · exact ht10_pos
                · rw [Finset.mem_singleton.mp hp'']; exact ht01
            · intro s hs; rw [Finset.mem_singleton.mp hs]; exact htie20
      · rintro ⟨(ha | hb) | hc, hgood⟩
        · have ht00 : tape 0 0 ω = 1 / 2 := Set.mem_iInter₂.mp ha.1.1 (0, 0) (by simp)
          have ht01 : tape 0 1 ω = 1 / 2 := Set.mem_iInter₂.mp ha.1.1 (0, 1) (by simp)
          have ht10 : tape 1 0 ω = -1 / 2 := Set.mem_iInter₂.mp ha.1.2 (1, 0) (by simp)
          have ha2 : act 2 ω = 0 := hact2_of_gt (by rw [ht10, ht00]; norm_num)
          refine ⟨?_, hgood⟩
          simp only [Set.mem_ofPred_eq, h3_eq, pseudoUCB_def, zero_div, add_zero]
          rw [hm3_0 ω ha2, ht00, ht01]; norm_num
        · have ht00 : tape 0 0 ω = 1 / 2 := Set.mem_iInter₂.mp hb.1.1 (0, 0) (by simp)
          have ht10 : tape 1 0 ω = 1 / 2 := Set.mem_iInter₂.mp hb.1.1 (1, 0) (by simp)
          have htie2 : (tie 2 ω).1 0 = 1 := Set.mem_iInter₂.mp hb.2.2 2 (by simp)
          have hm_eq2 : empMean tape act 0 2 ω = empMean tape act 1 2 ω := by
            rw [hm_one 0 2 ω (hpc2 0 ω), hm_one 1 2 ω (hpc2 1 ω), ht00, ht10]
          have ha2 : act 2 ω = 1 := hact_eq_tie 2 ω 1 le_rfl hm_eq2 htie2
          refine ⟨?_, hgood⟩
          simp only [Set.mem_ofPred_eq, h3_eq, pseudoUCB_def, zero_div, add_zero]
          rw [hm3_1 ω ha2, ht00]; norm_num
        · have ht00 : tape 0 0 ω = 1 / 2 := Set.mem_iInter₂.mp hc.1.1 (0, 0) (by simp)
          have ht10 : tape 1 0 ω = 1 / 2 := Set.mem_iInter₂.mp hc.1.1 (1, 0) (by simp)
          have ht01 : tape 0 1 ω = 1 / 2 := Set.mem_iInter₂.mp hc.1.1 (0, 1) (by simp)
          have htie2 : (tie 2 ω).1 0 = 0 := Set.mem_iInter₂.mp hc.2.1 2 (by simp)
          have hm_eq2 : empMean tape act 0 2 ω = empMean tape act 1 2 ω := by
            rw [hm_one 0 2 ω (hpc2 0 ω), hm_one 1 2 ω (hpc2 1 ω), ht00, ht10]
          have ha2 : act 2 ω = 0 := hact_eq_tie 2 ω 0 le_rfl hm_eq2 htie2
          refine ⟨?_, hgood⟩
          simp only [Set.mem_ofPred_eq, h3_eq, pseudoUCB_def, zero_div, add_zero]
          rw [hm3_0 ω ha2, ht00, ht01]; norm_num
    have hPa : P G_D1 = 1 / 8 := by
      rw [hprob 3 (by decide) (by simp) (by decide), one_div, one_div, ← ENNReal.inv_pow]
      norm_num
    have hPb : P S_D2_b = 1 / 8 := by
      rw [hprob 3 (by simp) (by simp) (by decide), one_div, one_div, ← ENNReal.inv_pow]
      norm_num
    have hPc : P S_D2_c = 1 / 16 := by
      rw [hprob 4 (by simp) (by simp) (by decide), one_div, one_div, ← ENNReal.inv_pow]
      norm_num
    have hdisj_ab : Disjoint G_D1 S_D2_b := Set.disjoint_left.mpr fun ω ha hb ↦ by
      have : (-1 / 2 : ℝ) = 1 / 2 := (Set.mem_iInter₂.mp ha.1.2 (1, 0) (by simp)).symm.trans
        (Set.mem_iInter₂.mp hb.1.1 (1, 0) (by simp))
      norm_num at this
    have hdisj_abc : Disjoint (G_D1 ∪ S_D2_b) S_D2_c := Set.disjoint_left.mpr fun ω hab hc ↦ by
      rcases hab with ha | hb
      · have : (-1 / 2 : ℝ) = 1 / 2 := (Set.mem_iInter₂.mp ha.1.2 (1, 0) (by simp)).symm.trans
          (Set.mem_iInter₂.mp hc.1.1 (1, 0) (by simp))
        norm_num at this
      · exact absurd ((Set.mem_iInter₂.mp hb.2.2 2 (by simp)).symm.trans
          (Set.mem_iInter₂.mp hc.2.1 2 (by simp))) (by decide)
    rw [probD2_def, hreal_good, hD2_eq, ← hreal_good, Measure.real_def,
      measure_union hdisj_abc (measurableSet_binCyl _ _ _ _),
      measure_union hdisj_ab (measurableSet_binCyl _ _ _ _), hPa, hPb, hPc,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]; norm_num
  -- 4. Lower bound D3 >= 11 / 1024
  let S6 := insert ((1 : Fin 2), 0) ((Finset.range 6).image ((0 : Fin 2), ·))
  let D3_G : Set Ω := binCyl ((Finset.range 7).image ((0 : Fin 2), ·)) ∅ ∅ ∅
  let D3_H1 : Set Ω := binCyl S6 {(0, 6)} ∅ {2}; let D3_H2 : Set Ω := binCyl S6 {(0, 6)} {2} {3}
  have hmean_pos : ∀ {t : ℕ} {ω : Ω}, 2 ≤ t →
      (∀ j < pullCount act 0 t ω, tape 0 j ω = 1 / 2) →
      (2 / 5 : ℝ) < pseudoUCB tape act 0 0 t ω :=
    fun {t ω} ht hall ↦ by
      have hpos := hn_pos2 t ht 0 ω
      have hsum : tapeSum tape 0 (pullCount act 0 t ω) ω =
          (pullCount act 0 t ω : ℝ) * (1 / 2) := by
        rw [tapeSum_def, Finset.sum_congr rfl fun j hj ↦ hall j (Finset.mem_range.mp hj),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hp : (pullCount act 0 t ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [pseudoUCB_def, zero_div, add_zero, empMean_def, tapeMean_of_pos _ _ hpos, hsum]
      field_simp; norm_num
  have hpc0_le_of_1 : ∀ {t : ℕ} {ω : Ω} (k : ℕ), k ≤ pullCount act 1 t ω → k ≤ t →
      pullCount act 0 t ω ≤ t - k := fun {t ω} k hk _ ↦ by
    have hsum : pullCount act 0 t ω + pullCount act 1 t ω = t := by
      have h := sum_pullCount act t ω; rwa [Fin.sum_univ_two] at h
    omega
  have hD3_G_sub : D3_G ⊆ {ω | ∀ t ∈ Finset.Icc (T / (2 * 2) + 1) T,
      (2 / 5 : ℝ) < pseudoUCB tape act 0 0 t ω} := fun ω hω t ht ↦ by
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    have := hpc0_le_of_1 (t := t) 1 (hpc2 1 ω ▸ pullCount_mono act 1 (by omega : 2 ≤ t) ω)
      (by omega)
    exact hmean_pos (by omega) fun j hj ↦ Set.mem_iInter₂.mp hω.1.1 (0, j)
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have hS6_mem : ∀ {ω : Ω} {Sn T0 T1}, ω ∈ binCyl S6 Sn T0 T1 →
      tape 1 0 ω = 1 / 2 ∧ ∀ j < 6, tape 0 j ω = 1 / 2 := fun {ω _ _ _} hω ↦
    ⟨Set.mem_iInter₂.mp hω.1.1 (1, 0) (Finset.mem_insert_self _ _), fun j hj ↦
      Set.mem_iInter₂.mp hω.1.1 (0, j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))⟩
  have hD3_H1_sub : D3_H1 ⊆ {ω | ∀ t ∈ Finset.Icc (T / (2 * 2) + 1) T,
      (2 / 5 : ℝ) < pseudoUCB tape act 0 0 t ω} := fun ω hω t ht ↦ by
    obtain ⟨ht10, h6⟩ := hS6_mem hω
    have htie2 : (tie 2 ω).1 0 = 1 := Set.mem_iInter₂.mp hω.2.2 2 (by simp)
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    have h3_eq : T / (2 * 2) + 1 = 3 := by decide
    rw [h3_eq] at ht_lo
    have hm_eq2 : empMean tape act 0 2 ω = empMean tape act 1 2 ω := by
      rw [hm_one 0 2 ω (hpc2 0 ω), hm_one 1 2 ω (hpc2 1 ω), h6 0 (by decide), ht10]
    have ha2 : act 2 ω = 1 := hact_eq_tie 2 ω 1 le_rfl hm_eq2 htie2
    have hpc1_3 : pullCount act 1 3 ω = 2 := by rw [pullCount_succ, ite_eq_left ha2, hpc2 1 ω]
    have := hpc0_le_of_1 (t := t) 2 (hpc1_3.symm.trans_le (pullCount_mono act 1 ht_lo ω))
      (by omega)
    exact hmean_pos (by omega) fun j hj ↦ h6 j (by omega)
  have hD3_H2_sub : D3_H2 ⊆ {ω | ∀ t ∈ Finset.Icc (T / (2 * 2) + 1) T,
      (2 / 5 : ℝ) < pseudoUCB tape act 0 0 t ω} := fun ω hω t ht ↦ by
    obtain ⟨ht10, h6⟩ := hS6_mem hω
    have htie2 : (tie 2 ω).1 0 = 0 := Set.mem_iInter₂.mp hω.2.1 2 (by simp)
    have htie3 : (tie 3 ω).1 0 = 1 := Set.mem_iInter₂.mp hω.2.2 3 (by simp)
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    have h3_eq : T / (2 * 2) + 1 = 3 := by decide
    rw [h3_eq] at ht_lo
    have hm_eq2 : empMean tape act 0 2 ω = empMean tape act 1 2 ω := by
      rw [hm_one 0 2 ω (hpc2 0 ω), hm_one 1 2 ω (hpc2 1 ω), h6 0 (by decide), ht10]
    have ha2 : act 2 ω = 0 := hact_eq_tie 2 ω 0 le_rfl hm_eq2 htie2
    have hpc1_3 : pullCount act 1 3 ω = 1 := by
      rw [pullCount_succ, ite_eq_right (by rw [ha2]; decide), hpc2 1 ω]
    have hm_eq3 : empMean tape act 0 3 ω = empMean tape act 1 3 ω := by
      have h1 : empMean tape act 0 3 ω = 1 / 2 := by
        rw [hm3_0 ω ha2, h6 0 (by decide), h6 1 (by decide)]; norm_num
      have h2 : empMean tape act 1 3 ω = 1 / 2 := by rw [hm_one 1 3 ω hpc1_3, ht10]
      exact h1.trans h2.symm
    have ha3 : act 3 ω = 1 := hact_eq_tie 3 ω 1 (by decide) hm_eq3 htie3
    have hpc1_4 : pullCount act 1 4 ω = 2 := by rw [pullCount_succ, ite_eq_left ha3, hpc1_3]
    have hpc0_le : pullCount act 0 t ω ≤ 6 := by
      rcases eq_or_lt_of_le ht_lo with rfl | ht4
      · have := hpc0_le_of_1 (t := 3) 1 hpc1_3.symm.le (by decide); omega
      · have := hpc0_le_of_1 (t := t) 2
          (hpc1_4.symm.trans_le (pullCount_mono act 1 (Nat.succ_le_of_lt ht4) ω)) (by omega)
        omega
    exact hmean_pos (by omega) fun j hj ↦ h6 j (by omega)
  have hS6_card : S6.card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_range]
  have hdisj6 : Disjoint S6 {(0, 6)} := by simp [S6, Finset.disjoint_singleton_right]
  have hD3_G_p : P D3_G = (1 / 2 : ℝ≥0∞) ^ 7 := hprob 7 (by simp) (by simp) (by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_range]; simp)
  have hD3_H1_p : P D3_H1 = (1 / 2 : ℝ≥0∞) ^ 9 := hprob 9 hdisj6 (by simp) (by simp [hS6_card])
  have hD3_H2_p : P D3_H2 = (1 / 2 : ℝ≥0∞) ^ 10 :=
    hprob 10 hdisj6 (by decide) (by simp [hS6_card])
  have hD3_ge : (11 / 1024 : ℝ) ≤ probD3 P tape act T 0 (2 / 5) := by
    have hdisj_GH1 : Disjoint D3_G D3_H1 := Set.disjoint_left.mpr fun ω hg h1 ↦ by
      have : (1 / 2 : ℝ) = -1 / 2 := (Set.mem_iInter₂.mp hg.1.1 (0, 6) (by simp)).symm.trans
        (Set.mem_iInter₂.mp h1.1.2 (0, 6) (by simp))
      norm_num at this
    have hdisj_GH12 : Disjoint (D3_G ∪ D3_H1) D3_H2 := Set.disjoint_left.mpr fun ω hg1 h2 ↦ by
      rcases hg1 with hg | h1
      · have : (1 / 2 : ℝ) = -1 / 2 := (Set.mem_iInter₂.mp hg.1.1 (0, 6) (by simp)).symm.trans
          (Set.mem_iInter₂.mp h2.1.2 (0, 6) (by simp))
        norm_num at this
      · exact absurd ((Set.mem_iInter₂.mp h1.2.2 2 (by simp)).symm.trans
          (Set.mem_iInter₂.mp h2.2.1 2 (by simp))) (by decide)
    have hle := measureReal_mono (μ := P)
      (Set.union_subset (Set.union_subset hD3_G_sub hD3_H1_sub) hD3_H2_sub)
    rw [Measure.real_def, measure_union hdisj_GH12 (measurableSet_binCyl _ _ _ _),
      measure_union hdisj_GH1 (measurableSet_binCyl _ _ _ _), hD3_G_p, hD3_H1_p, hD3_H2_p,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)] at hle
    rw [probD3_def]
    exact le_trans (by norm_num) hle
  refine ⟨Ω, inferInstance, P, inferInstance, ν, hν_prob, ucb, tape, tie, T, 0, 0, 2 / 5,
    rfl, by decide, by decide, hmeas_ucb, hsym_ucb, hhi_ucb, hanti_ucb, htape_m, htie_m,
    htape_law, htape_subG, htape_int, htie_law, htape_indep, htie_indep, hjoint_indep, ?_, ?_, ?_⟩
  · rw [hD2_prob]; norm_num
  · rw [hD1_prob, hD2_prob]; intro heq; rw [heq] at hE1_le; linarith
  · rw [hD1_prob, hD2_prob]; intro heq; rw [heq] at hE1_inter_le; linarith

end DecompositionCounterexample

end Papers.arxiv_2511_18750
