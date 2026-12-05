module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.MultivariateDonsker
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Papers.arxiv_2510_20240.ZadehMetrics

/-!
# Completeness and Complete Metrizability of Fuzzy Hyperspaces

This module establishes the two completeness pillars cited in Section 5.2 of
*Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez
(`arXiv:2510.20240v2`):
1. **Completeness of $\mathcal{F}_\infty(X)$ (`FuzzySup.instCompleteSpace`)**: when $(X, d)$ is a
   complete metric space, `(FuzzySup X, distSup)` is a complete metric space (Joo--Kim,
   Theorem 3.8).
2. **Complete metrizability of $\mathcal{F}_0(X)$**:
   `FuzzySkorokhod.instIsCompletelyMetrizableSpace` shows that when $(X, d)$ is a complete metric
   space, `(FuzzySkorokhod X, distSkorokhod)` is completely metrizable via Billingsley's log-slope
   metric `distSkorokhodComplete` (Huang, Proposition 4.6).

## Main declarations

- `FuzzySup.instCompleteSpace`: `CompleteSpace (FuzzySup X)` when
  `[MetricSpace X] [CompleteSpace X]`.
- `distSkorokhodComplete`, `distSkorokhodComplete_def`,
  `distSkorokhodComplete_nonneg`, `distSkorokhodComplete_le_of_witness`,
  `exists_timeChangeLip01_of_distSkorokhodComplete_lt`,
  `distSkorokhodComplete_self`, `distSkorokhodComplete_comm`,
  `distSkorokhodComplete_triangle`, `distSkorokhodComplete_eq_zero_iff`,
  `distSkorokhod_le_exp_distSkorokhodComplete_sub_one`: Billingsley's log-slope
  complete metric on `NormalFuzzySet X`, its metric axioms, and its comparison with
  `distSkorokhod`.
- `FuzzySkorokhod.instIsCompletelyMetrizableSpace`:
  `TopologicalSpace.IsCompletelyMetrizableSpace (FuzzySkorokhod X)` when
  `[MetricSpace X] [CompleteSpace X]`.

## Source correspondence

`arXiv:2510.20240v2` (`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`),
Section 5, Subsection 5.2, proof of `\label{The:operators}` (line 1448):
- Completeness of $(\mathcal{F}_\infty(X), d_\infty)$: `FuzzySup.instCompleteSpace`.
- Complete metrizability of $(\mathcal{F}_0(X), d_0)$:
  `FuzzySkorokhod.instIsCompletelyMetrizableSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Filter Set TopologicalSpace
open scoped Topology unitInterval

section FuzzySupCompleteness

private lemma cauchySeq_levelSet_of_cauchySeq_fuzzySup {X : Type*} [MetricSpace X]
    {u : ℕ → FuzzySup X} (hu : CauchySeq u) (α : unitInterval) :
    CauchySeq (fun n ↦ (u n).toFuzzy.levelSet α) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn ↦
    (dist_levelSet_le_distSup (u m).toFuzzy (u n).toFuzzy α).trans_lt (hN m hm n hn)⟩

private lemma tendsto_levelSet_uniform_of_cauchySeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {u : ℕ → FuzzySup X} (hu : CauchySeq u) :
    ∃ K : unitInterval → NonemptyCompacts X,
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
        dist ((u n).toFuzzy.levelSet α) (K α) < ε := by
  have hex : ∀ α : unitInterval, ∃ L : NonemptyCompacts X,
      Tendsto (fun n ↦ (u n).toFuzzy.levelSet α) atTop (𝓝 L) :=
    fun α ↦ cauchySeq_tendsto_of_complete (cauchySeq_levelSet_of_cauchySeq_fuzzySup hu α)
  choose K hK using hex
  refine ⟨K, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn α ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hK α) (ε / 2) (half_pos hε)
  let m : ℕ := max N M
  have h1 : dist ((u n).toFuzzy.levelSet α) ((u m).toFuzzy.levelSet α) < ε / 2 :=
    (dist_levelSet_le_distSup (u n).toFuzzy (u m).toFuzzy α).trans_lt
      (hN n hn m (le_max_left N M))
  have h2 : dist ((u m).toFuzzy.levelSet α) (K α) < ε / 2 := hM m (le_max_right N M)
  linarith [dist_triangle ((u n).toFuzzy.levelSet α) ((u m).toFuzzy.levelSet α) (K α)]

private lemma antitone_of_uniform_levelSet_limit {X : Type*} [MetricSpace X]
    {u : ℕ → FuzzySup X} {K : unitInterval → NonemptyCompacts X}
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toFuzzy.levelSet α) (K α) < ε) :
    Antitone K := by
  intro α β hαβ x hx
  change x ∈ (K α : Set X)
  rw [← (K α).isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
  have hβ_dist : dist (K β) ((u N).toFuzzy.levelSet β) ≤ ε / 3 := by
    rw [dist_comm]; exact (hN N le_rfl β).le
  rcases ((dist_nonemptyCompacts_le_iff (K β) ((u N).toFuzzy.levelSet β)
    (by positivity)).mp hβ_dist).1 hx with ⟨y, hyβ, hxy⟩
  have hyα : y ∈ (u N).toFuzzy.levelSet α := (u N).toFuzzy.levelSet_antitone hαβ hyβ
  have hα_dist : dist ((u N).toFuzzy.levelSet α) (K α) ≤ ε / 3 := (hN N le_rfl α).le
  rcases ((dist_nonemptyCompacts_le_iff ((u N).toFuzzy.levelSet α) (K α)
    (by positivity)).mp hα_dist).1 hyα with ⟨z, hzα, hyz⟩
  exact ⟨z, hzα, by linarith [dist_triangle x y z]⟩

private lemma iInter_Ioo_eq_of_uniform_levelSet_limit {X : Type*} [MetricSpace X]
    {u : ℕ → FuzzySup X} {K : unitInterval → NonemptyCompacts X} (hanti : Antitone K)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toFuzzy.levelSet α) (K α) < ε)
    {β : unitInterval} (hβ : 0 < β) :
    (⋂ α ∈ Set.Ioo (0 : unitInterval) β, (K α : Set X)) = (K β : Set X) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.subset_iInter₂ fun α hα ↦ hanti hα.2.le)
  rw [← (K β).isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
  obtain ⟨γ, hγβ, hγstep⟩ := exists_lt_dist_levelSet_lt (u N).toFuzzy hβ (by positivity : 0 < ε / 3)
  let η : unitInterval :=
    ⟨((γ : ℝ) + (β : ℝ)) / 2, by linarith [γ.2.1, β.2.1], by linarith [γ.2.2, β.2.2]⟩
  have hηγ : γ < η := show (γ : ℝ) < ((γ : ℝ) + (β : ℝ)) / 2 by linarith [show (γ : ℝ) < β from hγβ]
  have hηβ : η < β := show ((γ : ℝ) + (β : ℝ)) / 2 < (β : ℝ) by linarith [show (γ : ℝ) < β from hγβ]
  have hη0 : 0 < η := lt_of_le_of_lt γ.2.1 hηγ
  have hxη : x ∈ K η := Set.mem_iInter₂.mp hx η ⟨hη0, hηβ⟩
  have hd_uN : dist ((u N).toFuzzy.levelSet η) ((u N).toFuzzy.levelSet β) < ε / 3 :=
    hγstep η hηγ hηβ.le
  have hd_K : dist (K η) (K β) < ε := by
    have h1 : dist (K η) ((u N).toFuzzy.levelSet η) < ε / 3 := by
      rw [dist_comm]; exact hN N le_rfl η
    have h2 : dist ((u N).toFuzzy.levelSet β) (K β) < ε / 3 := hN N le_rfl β
    linarith [dist_triangle (K η) ((u N).toFuzzy.levelSet η) (K β),
      dist_triangle ((u N).toFuzzy.levelSet η) ((u N).toFuzzy.levelSet β) (K β)]
  rcases ((dist_nonemptyCompacts_le_iff (K η) (K β) dist_nonneg).mp le_rfl).1 hxη
    with ⟨z, hzβ, hxz⟩
  exact ⟨z, hzβ, hxz.trans_lt hd_K⟩

private lemma closure_iUnion_Ioi_eq_of_uniform_levelSet_limit {X : Type*} [MetricSpace X]
    {u : ℕ → FuzzySup X} {K : unitInterval → NonemptyCompacts X} (hanti : Antitone K)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toFuzzy.levelSet α) (K α) < ε) :
    closure (⋃ α ∈ Set.Ioi (0 : unitInterval), (K α : Set X)) = (K 0 : Set X) := by
  refine Set.Subset.antisymm ((K 0).isCompact.isClosed.closure_subset_iff.mpr
    (Set.iUnion₂_subset fun α _ ↦ hanti unitInterval.nonneg')) (fun x hx ↦ ?_)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
  obtain ⟨δ, hδ0, hδ_eq, -⟩ :=
    exists_gt_dist_levelSet_lt (u N).toFuzzy (show (0 : unitInterval) < 1 from zero_lt_one)
      (by positivity : 0 < ε / 3)
  have hd_uN : dist ((u N).toFuzzy.levelSet 0) ((u N).toFuzzy.levelSet δ) < ε / 3 := hδ_eq rfl
  have hd_K : dist (K 0) (K δ) < ε := by
    have h1 : dist (K 0) ((u N).toFuzzy.levelSet 0) < ε / 3 := by
      rw [dist_comm]; exact hN N le_rfl 0
    have h2 : dist ((u N).toFuzzy.levelSet δ) (K δ) < ε / 3 := hN N le_rfl δ
    linarith [dist_triangle (K 0) ((u N).toFuzzy.levelSet 0) (K δ),
      dist_triangle ((u N).toFuzzy.levelSet 0) ((u N).toFuzzy.levelSet δ) (K δ)]
  rcases ((dist_nonemptyCompacts_le_iff (K 0) (K δ) dist_nonneg).mp le_rfl).1 hx
    with ⟨z, hzδ, hxz⟩
  exact ⟨z, Set.mem_biUnion hδ0 hzδ, hxz.trans_lt hd_K⟩

private noncomputable def levelSetFun {X : Type*} [TopologicalSpace X]
    (K : unitInterval → NonemptyCompacts X) (x : X) : ℝ :=
  sSup (insert (0 : ℝ) (Subtype.val '' {α : unitInterval | 0 < α ∧ x ∈ K α}))

private lemma levelSetFun_nonneg {X : Type*} [TopologicalSpace X]
    (K : unitInterval → NonemptyCompacts X) (x : X) :
    0 ≤ levelSetFun K x :=
  le_csSup ⟨1, by rintro _ (rfl | ⟨α, -, rfl⟩); exacts [zero_le_one, α.2.2]⟩ (Set.mem_insert 0 _)

private lemma levelSetFun_le_one {X : Type*} [TopologicalSpace X]
    (K : unitInterval → NonemptyCompacts X) (x : X) :
    levelSetFun K x ≤ 1 :=
  csSup_le ⟨0, Set.mem_insert 0 _⟩ (by rintro _ (rfl | ⟨α, -, rfl⟩); exacts [zero_le_one, α.2.2])

private lemma levelSetFun_superlevel_eq {X : Type*} [TopologicalSpace X]
    (K : unitInterval → NonemptyCompacts X) (hanti : Antitone K)
    (hleft : ∀ {β : unitInterval}, 0 < β →
      (⋂ α ∈ Set.Ioo (0 : unitInterval) β, (K α : Set X)) = (K β : Set X))
    {β : unitInterval} (hβ : 0 < β) :
    {x : X | (β : ℝ) ≤ levelSetFun K x} = (K β : Set X) := by
  ext x; simp only [Set.mem_ofPred_eq]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hleft hβ, Set.mem_iInter₂]
    intro α hα
    have hlt : (α : ℝ) < levelSetFun K x := lt_of_lt_of_le hα.2 hx
    obtain ⟨r, hr, hαr⟩ := exists_lt_of_lt_csSup ⟨0, Set.mem_insert 0 _⟩ hlt
    rcases hr with rfl | ⟨γ, ⟨-, hxγ⟩, rfl⟩
    · exact absurd hαr (not_lt.mpr (show (0 : ℝ) ≤ α from α.2.1))
    · exact hanti (show α ≤ γ from hαr.le) hxγ
  · exact le_csSup ⟨1, by rintro _ (rfl | ⟨α, -, rfl⟩); exacts [zero_le_one, α.2.2]⟩
      (Set.mem_insert_of_mem 0 ⟨β, ⟨hβ, hx⟩, rfl⟩)

private lemma levelSetFun_support_eq {X : Type*} [TopologicalSpace X]
    (K : unitInterval → NonemptyCompacts X) :
    {x : X | 0 < levelSetFun K x} = ⋃ α ∈ Set.Ioi (0 : unitInterval), (K α : Set X) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioi, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨α, hα, hx⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hrpos⟩ := exists_lt_of_lt_csSup ⟨0, Set.mem_insert 0 _⟩ hx
    rcases hr with rfl | ⟨α, ⟨hα, hxα⟩, rfl⟩
    · exact (lt_irrefl (0 : ℝ) hrpos).elim
    · exact ⟨α, hα, hxα⟩
  · exact (show (0 : ℝ) < α from hα).trans_le
      (le_csSup ⟨1, by rintro _ (rfl | ⟨γ, -, rfl⟩); exacts [zero_le_one, γ.2.2]⟩
        (Set.mem_insert_of_mem 0 ⟨α, ⟨hα, hx⟩, rfl⟩))

private noncomputable def limitFuzzyOfLevelSets {X : Type*} [MetricSpace X]
    (K : unitInterval → NonemptyCompacts X) (hanti : Antitone K)
    (hleft : ∀ {β : unitInterval}, 0 < β →
      (⋂ α ∈ Set.Ioo (0 : unitInterval) β, (K α : Set X)) = (K β : Set X))
    (hzero : closure (⋃ α ∈ Set.Ioi (0 : unitInterval), (K α : Set X)) = (K 0 : Set X)) :
    NormalFuzzySet X where
  toFun := levelSetFun K
  nonneg := levelSetFun_nonneg K
  le_one := levelSetFun_le_one K
  upperSemicontinuous := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc0 : 0 < c
    · by_cases hc1 : c ≤ 1
      · let β : unitInterval := ⟨c, hc0.le, hc1⟩
        have heq : levelSetFun K ⁻¹' Set.Ici c = (K β : Set X) :=
          levelSetFun_superlevel_eq K hanti hleft (show 0 < β from hc0)
        rw [heq]; exact (K β).isCompact.isClosed
      · have hempty : levelSetFun K ⁻¹' Set.Ici c = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          (not_le.mp hc1).not_ge ((Set.mem_Ici.mp hx).trans (levelSetFun_le_one K x))
        rw [hempty]; exact isClosed_empty
    · have huniv : levelSetFun K ⁻¹' Set.Ici c = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ (not_lt.mp hc0).trans (levelSetFun_nonneg K x)
      rw [huniv]; exact isClosed_univ
  isCompact_closure_support := by
    rw [levelSetFun_support_eq K, hzero]; exact (K 0).isCompact
  exists_eq_one := by
    rcases (K 1).nonempty with ⟨x₁, hx₁⟩
    have hge : (1 : ℝ) ≤ levelSetFun K x₁ := by
      have hmem : x₁ ∈ {x : X | ((1 : unitInterval) : ℝ) ≤ levelSetFun K x} := by
        rw [levelSetFun_superlevel_eq K hanti hleft zero_lt_one]; exact hx₁
      simpa using hmem
    exact ⟨x₁, le_antisymm (levelSetFun_le_one K x₁) hge⟩

private lemma levelSet_limitFuzzyOfLevelSets {X : Type*} [MetricSpace X]
    (K : unitInterval → NonemptyCompacts X) (hanti : Antitone K)
    (hleft : ∀ {β : unitInterval}, 0 < β →
      (⋂ α ∈ Set.Ioo (0 : unitInterval) β, (K α : Set X)) = (K β : Set X))
    (hzero : closure (⋃ α ∈ Set.Ioi (0 : unitInterval), (K α : Set X)) = (K 0 : Set X))
    (α : unitInterval) :
    (limitFuzzyOfLevelSets K hanti hleft hzero).levelSet α = K α := by
  apply NonemptyCompacts.ext
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with rfl | hpos
  · rw [(limitFuzzyOfLevelSets K hanti hleft hzero).coe_levelSet_zero]
    change closure {x : X | 0 < levelSetFun K x} = (K 0 : Set X)
    rw [levelSetFun_support_eq K, hzero]
  · rw [(limitFuzzyOfLevelSets K hanti hleft hzero).coe_levelSet_of_pos hpos]
    exact levelSetFun_superlevel_eq K hanti hleft hpos

/-- Completeness of `(FuzzySup X, distSup)` when `X` is a complete metric space. -/
instance FuzzySup.instCompleteSpace {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (FuzzySup X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨K, hunif⟩ := tendsto_levelSet_uniform_of_cauchySeq hu
  have hanti : Antitone K := antitone_of_uniform_levelSet_limit hunif
  have hleft : ∀ {β : unitInterval}, 0 < β →
      (⋂ α ∈ Set.Ioo (0 : unitInterval) β, (K α : Set X)) = (K β : Set X) :=
    fun hβ ↦ iInter_Ioo_eq_of_uniform_levelSet_limit hanti hunif hβ
  have hzero : closure (⋃ α ∈ Set.Ioi (0 : unitInterval), (K α : Set X)) = (K 0 : Set X) :=
    closure_iUnion_Ioi_eq_of_uniform_levelSet_limit hanti hunif
  let w : NormalFuzzySet X := limitFuzzyOfLevelSets K hanti hleft hzero
  refine ⟨FuzzySup.ofFuzzy w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  change distSup (u n).toFuzzy w < ε
  have hle : distSup (u n).toFuzzy w ≤ ε / 2 := distSup_le_iff.mpr fun α ↦ by
    rw [levelSet_limitFuzzyOfLevelSets]; exact (hN n hn α).le
  exact hle.trans_lt (half_lt_self hε)

end FuzzySupCompleteness

section FuzzySkorokhodCompleteness

section LogSlopeHelpers

private lemma toTimeChange01_one :
    (1 : ProbabilityTheory.TimeChangeLip01).toTimeChange01 = 1 := by
  ext t
  exact congrArg Subtype.val (ProbabilityTheory.TimeChangeLip01.one_apply t)

private lemma toTimeChange01_mul (lam mu : ProbabilityTheory.TimeChangeLip01) :
    (lam * mu).toTimeChange01 = lam.toTimeChange01 * mu.toTimeChange01 := by
  ext t
  exact congrArg Subtype.val (ProbabilityTheory.TimeChangeLip01.mul_apply lam mu t)

private lemma toTimeChange01_inv (lam : ProbabilityTheory.TimeChangeLip01) :
    (lam⁻¹).toTimeChange01 = lam.toTimeChange01⁻¹ := by
  ext t
  exact congrArg Subtype.val (by
    apply lam.strictMono.injective
    change lam ((lam⁻¹) t) = lam.toTimeChange01 (lam.toTimeChange01⁻¹ t)
    simp)

private lemma mul_assoc_timeChangeLip01 (a b c : ProbabilityTheory.TimeChangeLip01) :
    (a * b) * c = a * (b * c) := by
  ext t; simp

private lemma one_mul_timeChangeLip01 (a : ProbabilityTheory.TimeChangeLip01) :
    1 * a = a := by
  ext t; simp

private lemma mul_one_timeChangeLip01 (a : ProbabilityTheory.TimeChangeLip01) :
    a * 1 = a := by
  ext t; simp

private lemma inv_mul_apply_timeChangeLip01 (a b : ProbabilityTheory.TimeChangeLip01)
    (t : unitInterval) :
    (a * b)⁻¹ t = b⁻¹ (a⁻¹ t) := by
  apply (a * b).strictMono.injective
  simp

private lemma logLip_of_logSlopeNorm_le (lam : ProbabilityTheory.TimeChangeLip01) {M : ℝ}
    (hM : lam.logSlopeNorm ≤ M) {s t : unitInterval} (hst : s ≤ t) :
    Real.exp (-M) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) ∧
      (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp M * ((t : ℝ) - (s : ℝ)) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hlt
    have hn : 0 < (lam t : ℝ) - (lam s : ℝ) := sub_pos.mpr (lam.strictMono hlt)
    have hlog := abs_le.mp ((ProbabilityTheory.TimeChangeLip01.abs_log_slope_le hlt).trans hM)
    have h1 : Real.exp (-M) ≤ ((lam t : ℝ) - (lam s : ℝ)) / ((t : ℝ) - (s : ℝ)) := by
      have hex := Real.exp_le_exp.mpr hlog.1
      rwa [Real.exp_log (div_pos hn hd)] at hex
    have h2 : ((lam t : ℝ) - (lam s : ℝ)) / ((t : ℝ) - (s : ℝ)) ≤ Real.exp M := by
      have hex := Real.exp_le_exp.mpr hlog.2
      rwa [Real.exp_log (div_pos hn hd)] at hex
    exact ⟨(le_div_iff₀ hd).mp h1, (div_le_iff₀ hd).mp h2⟩

private lemma two_le_exp_add_exp_neg (r : ℝ) : 2 ≤ Real.exp r + Real.exp (-r) := by
  have hpos : 0 < Real.exp r := Real.exp_pos r
  rw [Real.exp_neg]
  refine (mul_le_mul_iff_right₀ hpos).mp ?_
  rw [mul_add, mul_inv_cancel₀ hpos.ne']
  nlinarith [sq_nonneg (Real.exp r - 1)]

private lemma exp_sub_one_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    Real.exp r - 1 ≤ 2 * r := by
  have hlow : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  have hr_pos : 0 < 1 - r := by linarith
  have hex : Real.exp r ≤ (1 - r)⁻¹ := by
    rw [← inv_inv (Real.exp r), ← Real.exp_neg]
    exact inv_anti₀ hr_pos hlow
  have halg : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_le_iff_one_le_mul₀ hr_pos]
    nlinarith
  linarith

end LogSlopeHelpers

section DistSkorokhodComplete
variable {X : Type*} [MetricSpace X]

/-- Billingsley's log-slope complete metric $d_0^\circ(u, v)$ on `NormalFuzzySet X`, defined as the
infimum of $\max(\|\lambda\|^\circ, d_\infty(u, \lambda \circ v))$ over bi-Lipschitz
order-preserving homeomorphisms $\lambda : [0, 1] \to [0, 1]$. -/
noncomputable def distSkorokhodComplete (u v : NormalFuzzySet X) : ℝ :=
  ⨅ lam : ProbabilityTheory.TimeChangeLip01,
    max lam.logSlopeNorm (distSup u (v.compTimeChange lam.toTimeChange01))

/-- Definitional unfolding of `distSkorokhodComplete`. -/
lemma distSkorokhodComplete_def (u v : NormalFuzzySet X) :
    distSkorokhodComplete u v =
      ⨅ lam : ProbabilityTheory.TimeChangeLip01,
        max lam.logSlopeNorm (distSup u (v.compTimeChange lam.toTimeChange01)) := rfl

private lemma bddBelow_range_distSkorokhodComplete (u v : NormalFuzzySet X) :
    BddBelow (Set.range fun lam : ProbabilityTheory.TimeChangeLip01 ↦
      max lam.logSlopeNorm (distSup u (v.compTimeChange lam.toTimeChange01))) :=
  ⟨0, by rintro _ ⟨lam, rfl⟩; exact le_max_of_le_left lam.logSlopeNorm_nonneg⟩

/-- Nonnegativity of `distSkorokhodComplete`. -/
theorem distSkorokhodComplete_nonneg (u v : NormalFuzzySet X) :
    0 ≤ distSkorokhodComplete u v :=
  le_ciInf fun lam ↦ le_max_of_le_left lam.logSlopeNorm_nonneg

/-- Any bi-Lipschitz time change `lam` yields an upper bound on `distSkorokhodComplete u v`. -/
theorem distSkorokhodComplete_le_of_witness {u v : NormalFuzzySet X}
    (lam : ProbabilityTheory.TimeChangeLip01) :
    distSkorokhodComplete u v ≤
      max lam.logSlopeNorm (distSup u (v.compTimeChange lam.toTimeChange01)) :=
  ciInf_le (bddBelow_range_distSkorokhodComplete u v) lam

/-- Extraction of a bi-Lipschitz time change witnessing `distSkorokhodComplete u v < r`. -/
theorem exists_timeChangeLip01_of_distSkorokhodComplete_lt {u v : NormalFuzzySet X} {r : ℝ}
    (h : distSkorokhodComplete u v < r) :
    ∃ lam : ProbabilityTheory.TimeChangeLip01,
      lam.logSlopeNorm < r ∧ distSup u (v.compTimeChange lam.toTimeChange01) < r := by
  obtain ⟨_, ⟨lam, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
  exact ⟨lam, max_lt_iff.mp hlt⟩

/-- Comparison between Billingsley's log-slope metric and the Skorokhod metric:
`distSkorokhod u v ≤ Real.exp (distSkorokhodComplete u v) - 1`. -/
theorem distSkorokhod_le_exp_distSkorokhodComplete_sub_one (u v : NormalFuzzySet X) :
    distSkorokhod u v ≤ Real.exp (distSkorokhodComplete u v) - 1 := by
  have hlog : Real.log (distSkorokhod u v + 1) ≤ distSkorokhodComplete u v := by
    refine le_ciInf fun lam ↦ ?_
    let M : ℝ := max lam.logSlopeNorm (distSup u (v.compTimeChange lam.toTimeChange01))
    have hdist : distSkorokhod u v ≤ Real.exp M - 1 := by
      refine distSkorokhod_le_of_witness lam.toTimeChange01 ?_ ?_
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨α, rfl⟩
        have h1 : |((lam.toTimeChange01 α : unitInterval) : ℝ) - (α : ℝ)| ≤
            Real.exp lam.logSlopeNorm - 1 := lam.abs_sub_le_exp_logSlopeNorm_sub_one α
        exact h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr (le_max_left _ _)) 1)
      · exact (le_max_right _ _).trans (by linarith [Real.add_one_le_exp M])
    have hpos : 0 < distSkorokhod u v + 1 := by linarith [distSkorokhod_nonneg u v]
    exact (Real.log_le_log hpos (by linarith)).trans_eq (Real.log_exp M)
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by linarith [distSkorokhod_nonneg u v])] at hexp
  linarith

/-- Reflexivity of `distSkorokhodComplete`. -/
@[simp] theorem distSkorokhodComplete_self (u : NormalFuzzySet X) :
    distSkorokhodComplete u u = 0 := by
  refine le_antisymm ?_ (distSkorokhodComplete_nonneg u u)
  have h := distSkorokhodComplete_le_of_witness (u := u) (v := u) 1
  simpa [toTimeChange01_one] using h

/-- Symmetry of `distSkorokhodComplete`. -/
theorem distSkorokhodComplete_comm (u v : NormalFuzzySet X) :
    distSkorokhodComplete u v = distSkorokhodComplete v u := by
  have hle : ∀ w₁ w₂ : NormalFuzzySet X,
      distSkorokhodComplete w₁ w₂ ≤ distSkorokhodComplete w₂ w₁ := fun w₁ w₂ ↦ by
    refine le_ciInf fun lam ↦ ?_
    refine (distSkorokhodComplete_le_of_witness (u := w₁) (v := w₂) lam⁻¹).trans_eq ?_
    rw [lam.logSlopeNorm_inv, toTimeChange01_inv,
      ← distSup_compTimeChange_both lam.toTimeChange01 w₁
        (w₂.compTimeChange lam.toTimeChange01⁻¹),
      ← compTimeChange_mul, mul_inv_cancel, compTimeChange_one, distSup_comm]
  exact le_antisymm (hle u v) (hle v u)

/-- Triangle inequality for `distSkorokhodComplete`. -/
theorem distSkorokhodComplete_triangle (u v w : NormalFuzzySet X) :
    distSkorokhodComplete u w ≤ distSkorokhodComplete u v + distSkorokhodComplete v w := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨lam₁, hlam₁, hd₁⟩ := exists_timeChangeLip01_of_distSkorokhodComplete_lt
    (lt_add_of_pos_right (distSkorokhodComplete u v) (half_pos hη))
  obtain ⟨lam₂, hlam₂, hd₂⟩ := exists_timeChangeLip01_of_distSkorokhodComplete_lt
    (lt_add_of_pos_right (distSkorokhodComplete v w) (half_pos hη))
  refine (distSkorokhodComplete_le_of_witness (u := u) (v := w) (lam₁ * lam₂)).trans ?_
  refine max_le ?_ ?_
  · exact (lam₁.logSlopeNorm_mul_le lam₂).trans (by linarith)
  · rw [toTimeChange01_mul, compTimeChange_mul]
    have hd₂' : distSup (v.compTimeChange lam₁.toTimeChange01)
        ((w.compTimeChange lam₂.toTimeChange01).compTimeChange lam₁.toTimeChange01) <
        distSkorokhodComplete v w + η / 2 := by
      rwa [distSup_compTimeChange_both]
    linarith [distSup_triangle u (v.compTimeChange lam₁.toTimeChange01)
      ((w.compTimeChange lam₂.toTimeChange01).compTimeChange lam₁.toTimeChange01)]

/-- Separation (`distSkorokhodComplete u v = 0 ↔ u = v`). -/
@[simp] theorem distSkorokhodComplete_eq_zero_iff {u v : NormalFuzzySet X} :
    distSkorokhodComplete u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ distSkorokhod_eq_zero_iff.mp ?_, fun h ↦ h ▸ distSkorokhodComplete_self u⟩
  have hle := distSkorokhod_le_exp_distSkorokhodComplete_sub_one u v
  rw [h, Real.exp_zero, sub_self] at hle
  exact le_antisymm hle (distSkorokhod_nonneg u v)

end DistSkorokhodComplete

@[ext] private structure FuzzySkorokhodComplete (X : Type*) [TopologicalSpace X] where
  ofFuzzy ::
  toFuzzy : NormalFuzzySet X

private noncomputable instance FuzzySkorokhodComplete.instMetricSpace
    {X : Type*} [MetricSpace X] : MetricSpace (FuzzySkorokhodComplete X) where
  dist u v := distSkorokhodComplete u.toFuzzy v.toFuzzy
  dist_self u := distSkorokhodComplete_self u.toFuzzy
  dist_comm u v := distSkorokhodComplete_comm u.toFuzzy v.toFuzzy
  dist_triangle u v w := distSkorokhodComplete_triangle u.toFuzzy v.toFuzzy w.toFuzzy
  eq_of_dist_eq_zero h := FuzzySkorokhodComplete.ext (distSkorokhodComplete_eq_zero_iff.mp h)

private lemma continuous_fuzzySkorokhodComplete_to_fuzzySkorokhod
    {X : Type*} [MetricSpace X] :
    Continuous (fun u : FuzzySkorokhodComplete X ↦ FuzzySkorokhod.ofFuzzy u.toFuzzy) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨Real.log (1 + ε), Real.log_pos (by linarith), fun v hvu ↦ ?_⟩
  change distSkorokhod v.toFuzzy u.toFuzzy < ε
  have hle := distSkorokhod_le_exp_distSkorokhodComplete_sub_one v.toFuzzy u.toFuzzy
  have hexp : Real.exp (distSkorokhodComplete v.toFuzzy u.toFuzzy) < 1 + ε := by
    calc Real.exp (distSkorokhodComplete v.toFuzzy u.toFuzzy)
        < Real.exp (Real.log (1 + ε)) := Real.exp_lt_exp.mpr hvu
      _ = 1 + ε := Real.exp_log (by linarith)
  linarith

private lemma pwLinear_logSlopeNorm_le_of_close {k : ℕ}
    {α : Fin (k + 2) → unitInterval} (hmono : StrictMono α)
    (hα0 : α 0 = 0) (hαlast : α (Fin.last (k + 1)) = 1)
    {ξ : ProbabilityTheory.TimeChange01} {δ η : ℝ} (hδ : 0 ≤ δ)
    (hgap : 2 * δ / (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦
      ((α j.succ : unitInterval) : ℝ) - ((α j.castSucc : unitInterval) : ℝ)) ≤
        1 - Real.exp (-η))
    (hξ : sSup (Set.range fun β : unitInterval ↦ |(ξ β : ℝ) - (β : ℝ)|) < δ) :
    let t : Fin (k + 2) → ℝ := fun i ↦ (α i : ℝ)
    let s : Fin (k + 2) → ℝ := fun i ↦ (ξ (α i) : ℝ)
    (ProbabilityTheory.TimeChangeLip01.pwLinearTimeChangeLip01
      (t := t) (s := s)
      (by simp [t, hα0]) (by simp [t, hαlast]) (fun _ _ h ↦ hmono h)
      (by simp [s, hα0]) (by simp [s, hαlast]) (fun _ _ h ↦ ξ.strictMono (hmono h))).logSlopeNorm
      ≤ η := by
  intro t s
  refine ProbabilityTheory.TimeChangeLip01.logSlopeNorm_pwLinearTimeChangeLip01_le
    (t := t) (s := s) _ _ _ _ _ _ fun j ↦ ?_
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (k + 1) ↦ t i.succ - t i.castSucc
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (hmono i.castSucc_lt_succ)
  have hgap_le : gap ≤ t j.succ - t j.castSucc :=
    Finset.inf'_le (fun i : Fin (k + 1) ↦ t i.succ - t i.castSucc) (Finset.mem_univ j)
  have hdiff_pos : 0 < t j.succ - t j.castSucc := hgap_pos.trans_le hgap_le
  have h1 : |s j.succ - t j.succ| < δ :=
    (le_csSup (ProbabilityTheory.TimeChange01.bddAbove_range_abs_sub ξ) ⟨α j.succ, rfl⟩).trans_lt
      hξ
  have h2 : |s j.castSucc - t j.castSucc| < δ :=
    (le_csSup (ProbabilityTheory.TimeChange01.bddAbove_range_abs_sub ξ)
      ⟨α j.castSucc, rfl⟩).trans_lt hξ
  have hnum : |(s j.succ - s j.castSucc) - (t j.succ - t j.castSucc)| < 2 * δ := by
    have heq : (s j.succ - s j.castSucc) - (t j.succ - t j.castSucc) =
        (s j.succ - t j.succ) - (s j.castSucc - t j.castSucc) := by ring
    rw [heq]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hratio : |(s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) - 1| ≤
      1 - Real.exp (-η) := by
    have hdiv : (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) - 1 =
        ((s j.succ - s j.castSucc) - (t j.succ - t j.castSucc)) / (t j.succ - t j.castSucc) := by
      field_simp [hdiff_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hdiff_pos]
    exact ((div_le_div_of_nonneg_right hnum.le hdiff_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith) hgap_pos hgap_le)).trans hgap
  let m : ℝ := (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
  have hm_pos : 0 < m :=
    div_pos (sub_pos.mpr (ξ.strictMono (hmono j.castSucc_lt_succ))) hdiff_pos
  have hm_lo : Real.exp (-η) ≤ m := by linarith [(abs_le.mp hratio).1]
  have hm_hi : m ≤ Real.exp η := by
    have h2exp := two_le_exp_add_exp_neg η
    linarith [(abs_le.mp hratio).2]
  exact abs_le.mpr ⟨(Real.log_exp (-η)).symm.trans_le (Real.log_le_log (Real.exp_pos (-η)) hm_lo),
    (Real.log_le_log hm_pos hm_hi).trans_eq (Real.log_exp η)⟩

private lemma distSup_pwLinear_lt_of_partition {X : Type*} [MetricSpace X]
    {u v : NormalFuzzySet X} {ε δ : ℝ} (hε : 0 < ε) (hδ_le : δ ≤ ε / 4)
    {k : ℕ} {α : Fin (k + 2) → unitInterval} (hmono : StrictMono α)
    (hα0 : α 0 = 0) (hαlast : α (Fin.last (k + 1)) = 1)
    (hstep : ∀ l : Fin (k + 1), ∀ β : unitInterval,
      α l.castSucc < β → β ≤ α l.succ → dist (u.levelSet β) (u.levelSet (α l.succ)) < ε / 4)
    {ξ : ProbabilityTheory.TimeChange01} (hd : distSup v (u.compTimeChange ξ) < δ) :
    let t : Fin (k + 2) → ℝ := fun i ↦ (α i : ℝ)
    let s : Fin (k + 2) → ℝ := fun i ↦ (ξ (α i) : ℝ)
    let lam := ProbabilityTheory.TimeChangeLip01.pwLinearTimeChangeLip01
      (t := t) (s := s)
      (by simp [t, hα0]) (by simp [t, hαlast]) (fun _ _ h ↦ hmono h)
      (by simp [s, hα0]) (by simp [s, hαlast]) (fun _ _ h ↦ ξ.strictMono (hmono h))
    distSup v (u.compTimeChange lam.toTimeChange01) ≤ 3 * ε / 4 := by
  intro t s lam
  refine distSup_le_iff.mpr fun γ ↦ ?_
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := γ)) with rfl | hγ0
  · have h0 := (dist_levelSet_le_distSup v (u.compTimeChange ξ) 0).trans hd.le
    simpa [levelSet_compTimeChange] using h0.trans (hδ_le.trans (by linarith))
  · let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ γ ≤ ξ (α i)
    have hlast_mem : Fin.last (k + 1) ∈ S := by
      simp [S, hαlast, unitInterval.le_one']
    let i₀ : Fin (k + 2) := S.min' ⟨Fin.last (k + 1), hlast_mem⟩
    have hi₀_ne : i₀ ≠ 0 := by
      intro h0
      have hmem0 : (0 : Fin (k + 2)) ∈ S := h0 ▸ S.min'_mem ⟨Fin.last (k + 1), hlast_mem⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hα0, ξ.map_zero] at hmem0
      exact not_lt_of_ge hmem0 hγ0
    obtain ⟨l, hl⟩ := Fin.eq_succ_of_ne_zero hi₀_ne
    have hl_mem : l.succ ∈ S := hl ▸ S.min'_mem ⟨Fin.last (k + 1), hlast_mem⟩
    have hγ_le : γ ≤ ξ (α l.succ) := (Finset.mem_filter.mp hl_mem).2
    have hlt_γ : ξ (α l.castSucc) < γ := by
      by_contra hnot
      have hmem_cast : l.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
      have hle_min := S.min'_le l.castSucc hmem_cast
      change i₀ ≤ l.castSucc at hle_min
      rw [hl] at hle_min
      exact l.castSucc_lt_succ.not_ge hle_min
    have hnode : ∀ i : Fin (k + 2), lam.toTimeChange01 (α i) = ξ (α i) := fun i ↦ by
      apply Subtype.ext
      have ht : StrictMono t := fun _ _ h ↦ hmono h
      have hα_eq : α i = ⟨t i, (by simp [t, hα0] : t 0 = 0) ▸ ht.monotone (Fin.zero_le i),
          (by simp [t, hαlast] : t (Fin.last (k + 1)) = 1) ▸ ht.monotone (Fin.le_last i)⟩ :=
        Subtype.ext rfl
      rw [hα_eq]
      exact ProbabilityTheory.TimeChangeLip01.pwLinearTimeChangeLip01_apply_node _ _ _ _ _ _ i
    have hξ_lo : α l.castSucc < ξ⁻¹ γ := by
      simpa [ξ.inv_apply_apply] using ξ⁻¹.strictMono hlt_γ
    have hξ_hi : ξ⁻¹ γ ≤ α l.succ := by
      simpa [ξ.inv_apply_apply] using ξ⁻¹.monotone hγ_le
    have hlam_lo : α l.castSucc < lam.toTimeChange01⁻¹ γ := by
      rw [← hnode l.castSucc] at hlt_γ
      simpa [lam.toTimeChange01.inv_apply_apply] using lam.toTimeChange01⁻¹.strictMono hlt_γ
    have hlam_hi : lam.toTimeChange01⁻¹ γ ≤ α l.succ := by
      rw [← hnode l.succ] at hγ_le
      simpa [lam.toTimeChange01.inv_apply_apply] using lam.toTimeChange01⁻¹.monotone hγ_le
    have h1 : dist (v.levelSet γ) (u.levelSet (ξ⁻¹ γ)) < δ := by
      simpa [levelSet_compTimeChange] using
        (dist_levelSet_le_distSup v (u.compTimeChange ξ) γ).trans_lt hd
    have h2 : dist (u.levelSet (ξ⁻¹ γ)) (u.levelSet (α l.succ)) < ε / 4 :=
      hstep l (ξ⁻¹ γ) hξ_lo hξ_hi
    have h3 : dist (u.levelSet (lam.toTimeChange01⁻¹ γ)) (u.levelSet (α l.succ)) < ε / 4 :=
      hstep l (lam.toTimeChange01⁻¹ γ) hlam_lo hlam_hi
    rw [levelSet_compTimeChange]
    linarith [dist_triangle (v.levelSet γ) (u.levelSet (ξ⁻¹ γ))
        (u.levelSet (lam.toTimeChange01⁻¹ γ)),
      dist_triangle (u.levelSet (ξ⁻¹ γ)) (u.levelSet (α l.succ))
        (u.levelSet (lam.toTimeChange01⁻¹ γ)),
      dist_comm (u.levelSet (lam.toTimeChange01⁻¹ γ)) (u.levelSet (α l.succ))]

private lemma continuous_fuzzySkorokhod_to_fuzzySkorokhodComplete
    {X : Type*} [MetricSpace X] :
    Continuous (fun u : FuzzySkorokhod X ↦ FuzzySkorokhodComplete.ofFuzzy u.toFuzzy) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨N, hN, α, hmono, hα0, hαlast, -, hstep⟩ :=
    exists_strictMono_levelSet_partition u.toFuzzy (by positivity : 0 < ε / 4)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨k, rfl⟩
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦
    ((α j.succ : unitInterval) : ℝ) - ((α j.castSucc : unitInterval) : ℝ)
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ sub_pos.mpr (hmono j.castSucc_lt_succ)
  let η : ℝ := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hε) one_pos
  have hexp_pos : 0 < 1 - Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη_pos))
  let δ : ℝ := min (ε / 4) (gap * (1 - Real.exp (-η)) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun v hvu ↦ ?_⟩
  change distSkorokhodComplete v.toFuzzy u.toFuzzy < ε
  obtain ⟨ξ, hξ, hd⟩ := exists_timeChange01_of_distSkorokhod_lt hvu
  let t : Fin (k + 2) → ℝ := fun i ↦ (α i : ℝ)
  let s : Fin (k + 2) → ℝ := fun i ↦ (ξ (α i) : ℝ)
  let lam := ProbabilityTheory.TimeChangeLip01.pwLinearTimeChangeLip01
    (t := t) (s := s)
    (by simp [t, hα0]) (by simp [t, hαlast]) (fun _ _ h ↦ hmono h)
    (by simp [s, hα0]) (by simp [s, hαlast]) (fun _ _ h ↦ ξ.strictMono (hmono h))
  have hgap_bd : 2 * δ / gap ≤ 1 - Real.exp (-η) := by
    rw [div_le_iff₀ hgap_pos]
    linarith [min_le_right (ε / 4) (gap * (1 - Real.exp (-η)) / 2)]
  have hnorm_le : lam.logSlopeNorm ≤ η :=
    pwLinear_logSlopeNorm_le_of_close hmono hα0 hαlast hδ_pos.le hgap_bd hξ
  have hdist_le : distSup v.toFuzzy (u.toFuzzy.compTimeChange lam.toTimeChange01) ≤ 3 * ε / 4 :=
    distSup_pwLinear_lt_of_partition hε (min_le_left _ _) hmono hα0 hαlast hstep hd
  have hmax_le : max lam.logSlopeNorm
      (distSup v.toFuzzy (u.toFuzzy.compTimeChange lam.toTimeChange01)) ≤ 3 * ε / 4 :=
    max_le (hnorm_le.trans ((min_le_left _ _).trans (by linarith))) hdist_le
  exact ((distSkorokhodComplete_le_of_witness (u := v.toFuzzy) (v := u.toFuzzy) lam).trans
    hmax_le).trans_lt (by linarith)

private noncomputable def fuzzySkorokhodCompleteHomeomorph {X : Type*} [MetricSpace X] :
    FuzzySkorokhodComplete X ≃ₜ FuzzySkorokhod X where
  toFun u := FuzzySkorokhod.ofFuzzy u.toFuzzy
  invFun u := FuzzySkorokhodComplete.ofFuzzy u.toFuzzy
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fuzzySkorokhodComplete_to_fuzzySkorokhod
  continuous_invFun := continuous_fuzzySkorokhod_to_fuzzySkorokhodComplete

private noncomputable def timeChangePrefixProd
    (μ : ℕ → ProbabilityTheory.TimeChangeLip01) : ℕ → ProbabilityTheory.TimeChangeLip01
  | 0 => 1
  | k + 1 => timeChangePrefixProd μ k * μ k

private noncomputable def timeChangeTailProd
    (μ : ℕ → ProbabilityTheory.TimeChangeLip01) (k : ℕ) : ℕ → ProbabilityTheory.TimeChangeLip01
  | 0 => 1
  | r + 1 => timeChangeTailProd μ k r * μ (k + r)

private lemma timeChangePrefixProd_add (μ : ℕ → ProbabilityTheory.TimeChangeLip01) (k r : ℕ) :
    timeChangePrefixProd μ (k + r) = timeChangePrefixProd μ k * timeChangeTailProd μ k r := by
  induction r with
  | zero => exact (mul_one_timeChangeLip01 _).symm
  | succ r ih =>
    change timeChangePrefixProd μ (k + r) * μ (k + r) =
      timeChangePrefixProd μ k * (timeChangeTailProd μ k r * μ (k + r))
    rw [ih, mul_assoc_timeChangeLip01]

private lemma logSlopeNorm_timeChangeTailProd_le
    {μ : ℕ → ProbabilityTheory.TimeChangeLip01}
    (hμ : ∀ k : ℕ, (μ k).logSlopeNorm < (1 / 2 : ℝ) ^ (k + 1)) (k r : ℕ) :
    (timeChangeTailProd μ k r).logSlopeNorm ≤ (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + r) := by
  induction r with
  | zero => simp [timeChangeTailProd]
  | succ r ih =>
    change (timeChangeTailProd μ k r * μ (k + r)).logSlopeNorm ≤
      (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + (r + 1))
    have hmul := (timeChangeTailProd μ k r).logSlopeNorm_mul_le (μ (k + r))
    have hstep := (hμ (k + r)).le
    have hpow : (1 / 2 : ℝ) ^ (k + r) = 2 * (1 / 2 : ℝ) ^ (k + r + 1) := by
      rw [pow_succ (1 / 2 : ℝ) (k + r)]; ring
    rw [← add_assoc]
    linarith

private lemma logSlopeNorm_timeChangePrefixProd_le
    {μ : ℕ → ProbabilityTheory.TimeChangeLip01}
    (hμ : ∀ k : ℕ, (μ k).logSlopeNorm < (1 / 2 : ℝ) ^ (k + 1)) (m : ℕ) :
    (timeChangePrefixProd μ m).logSlopeNorm ≤ 1 := by
  have h0 : timeChangePrefixProd μ m = timeChangeTailProd μ 0 m := by
    have h := timeChangePrefixProd_add μ 0 m
    simpa [timeChangePrefixProd, one_mul_timeChangeLip01] using h
  rw [h0]
  have hle := logSlopeNorm_timeChangeTailProd_le hμ 0 m
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (0 + m) by positivity]

private noncomputable def limitTimeChangeLip01
    {μ : ℕ → ProbabilityTheory.TimeChangeLip01}
    (hμ : ∀ k : ℕ, (μ k).logSlopeNorm < (1 / 2 : ℝ) ^ (k + 1)) :
    {ψ : ProbabilityTheory.TimeChangeLip01 //
      ∀ t : unitInterval, Tendsto (fun m ↦ (((timeChangePrefixProd μ m)⁻¹ t : unitInterval) : ℝ))
        atTop (𝓝 (ψ t : ℝ))} := by
  let Λ := timeChangePrefixProd μ
  have hcauchy : ∀ t : unitInterval,
      CauchySeq (fun m ↦ (((Λ m)⁻¹ t : unitInterval) : ℝ)) := fun t ↦ by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k ↦ ?_
    rw [one_mul, Real.dist_eq, abs_sub_comm]
    have hinv : (Λ (k + 1))⁻¹ t = (μ k)⁻¹ ((Λ k)⁻¹ t) := by
      change (Λ k * μ k)⁻¹ t = (μ k)⁻¹ ((Λ k)⁻¹ t)
      exact inv_mul_apply_timeChangeLip01 (Λ k) (μ k) t
    rw [hinv]
    have hsub := ((μ k)⁻¹).abs_sub_le_exp_logSlopeNorm_sub_one ((Λ k)⁻¹ t)
    rw [ProbabilityTheory.TimeChangeLip01.logSlopeNorm_inv] at hsub
    have h1 : Real.exp ((μ k).logSlopeNorm) - 1 ≤ Real.exp ((1 / 2 : ℝ) ^ (k + 1)) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (hμ k).le) 1
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ (1 / 2 : ℝ) k
        _ ≤ 1 * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
        _ = 1 / 2 := one_mul _
    have h2 : Real.exp ((1 / 2 : ℝ) ^ (k + 1)) - 1 ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) :=
      exp_sub_one_le_two_mul (by positivity) hpow_le
    have h3 : 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
      rw [pow_succ']; ring
    exact hsub.trans (h1.trans (h2.trans_eq h3))
  have hex : ∀ t : unitInterval,
      ∃ y : ℝ, Tendsto (fun m ↦ (((Λ m)⁻¹ t : unitInterval) : ℝ)) atTop (𝓝 y) :=
    fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  choose ψVal hψVal using hex
  have hψ0 : ψVal 0 = 0 := tendsto_nhds_unique (hψVal 0) (by
    simp only [ProbabilityTheory.TimeChangeLip01.map_zero, Set.Icc.coe_zero]
    exact tendsto_const_nhds)
  have hψ1 : ψVal 1 = 1 := tendsto_nhds_unique (hψVal 1) (by
    simp only [ProbabilityTheory.TimeChangeLip01.map_one, Set.Icc.coe_one]
    exact tendsto_const_nhds)
  have hψ_mem : ∀ t : unitInterval, ψVal t ∈ unitInterval := fun t ↦
    ⟨ge_of_tendsto (hψVal t) (Eventually.of_forall fun m ↦ ((Λ m)⁻¹ t).2.1),
     le_of_tendsto (hψVal t) (Eventually.of_forall fun m ↦ ((Λ m)⁻¹ t).2.2)⟩
  have hψ_logLip : ∀ s t : unitInterval, s ≤ t →
      Real.exp (-1) * ((t : ℝ) - (s : ℝ)) ≤ ψVal t - ψVal s ∧
        ψVal t - ψVal s ≤ Real.exp 1 * ((t : ℝ) - (s : ℝ)) := fun s t hst ↦ by
    have hm : ∀ m : ℕ,
        Real.exp (-1) * ((t : ℝ) - (s : ℝ)) ≤
          (((Λ m)⁻¹ t : unitInterval) : ℝ) - (((Λ m)⁻¹ s : unitInterval) : ℝ) ∧
        (((Λ m)⁻¹ t : unitInterval) : ℝ) - (((Λ m)⁻¹ s : unitInterval) : ℝ) ≤
          Real.exp 1 * ((t : ℝ) - (s : ℝ)) := fun m ↦ by
      refine logLip_of_logSlopeNorm_le (Λ m)⁻¹ ?_ hst
      rw [ProbabilityTheory.TimeChangeLip01.logSlopeNorm_inv]
      exact logSlopeNorm_timeChangePrefixProd_le hμ m
    have htend := (hψVal t).sub (hψVal s)
    exact ⟨ge_of_tendsto htend (Eventually.of_forall fun m ↦ (hm m).1),
      le_of_tendsto htend (Eventually.of_forall fun m ↦ (hm m).2)⟩
  have hψ_mono : StrictMono (fun t : unitInterval ↦ (⟨ψVal t, hψ_mem t⟩ : unitInterval)) :=
    fun a b hab ↦ by
      change ψVal a < ψVal b
      linarith [(hψ_logLip a b hab.le).1, mul_pos (Real.exp_pos (-1)) (sub_pos.mpr hab)]
  have hψVal_cont : Continuous ψVal := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε / Real.exp 1, div_pos hε (Real.exp_pos 1), fun s hst ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hst
    rw [Real.dist_eq]
    rcases le_total s t with hle | hle
    · have hbd := (hψ_logLip s t hle).2
      have h0 : 0 ≤ ψVal t - ψVal s := by
        linarith [(hψ_logLip s t hle).1,
          mul_nonneg (Real.exp_pos (-1)).le (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hle))]
      rw [abs_sub_comm, abs_of_nonneg h0]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hle))] at hst
      calc ψVal t - ψVal s ≤ Real.exp 1 * ((t : ℝ) - (s : ℝ)) := hbd
        _ < Real.exp 1 * (ε / Real.exp 1) :=
          mul_lt_mul_of_pos_left hst (Real.exp_pos 1)
        _ = ε := mul_div_cancel₀ ε (Real.exp_pos 1).ne'
    · have hbd := (hψ_logLip t s hle).2
      have h0 : 0 ≤ ψVal s - ψVal t := by
        linarith [(hψ_logLip t s hle).1,
          mul_nonneg (Real.exp_pos (-1)).le (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from hle))]
      rw [abs_of_nonneg h0]
      rw [abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from hle))] at hst
      calc ψVal s - ψVal t ≤ Real.exp 1 * ((s : ℝ) - (t : ℝ)) := hbd
        _ < Real.exp 1 * (ε / Real.exp 1) :=
          mul_lt_mul_of_pos_left hst (Real.exp_pos 1)
        _ = ε := mul_div_cancel₀ ε (Real.exp_pos 1).ne'
  have hψ_cont : Continuous (fun t : unitInterval ↦ (⟨ψVal t, hψ_mem t⟩ : unitInterval)) :=
    hψVal_cont.subtype_mk hψ_mem
  let eqv : unitInterval ≃ unitInterval :=
    Equiv.ofBijective (fun t : unitInterval ↦ (⟨ψVal t, hψ_mem t⟩ : unitInterval))
      ⟨hψ_mono.injective, fun y ↦ by
        have hiv : (y : ℝ) ∈ Set.Icc (ψVal 0) (ψVal 1) := by
          rw [hψ0, hψ1]; exact y.2
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
          hψVal_cont.continuousOn hiv
        exact ⟨t, Subtype.ext ht⟩⟩
  refine ⟨⟨⟨Continuous.homeoOfEquivCompactToT2 (f := eqv) hψ_cont, hψ_mono⟩,
    1, zero_le_one, fun s t hst ↦ hψ_logLip s t hst⟩, hψVal⟩

private lemma logSlopeNorm_limitTimeChange_mul_prefixProd_le
    {μ : ℕ → ProbabilityTheory.TimeChangeLip01}
    (hμ : ∀ k : ℕ, (μ k).logSlopeNorm < (1 / 2 : ℝ) ^ (k + 1)) (k : ℕ) :
    ((limitTimeChangeLip01 hμ).1 * timeChangePrefixProd μ k).logSlopeNorm ≤ (1 / 2 : ℝ) ^ k := by
  let ψ := (limitTimeChangeLip01 hμ).1
  have hψVal := (limitTimeChangeLip01 hμ).2
  let Λ := timeChangePrefixProd μ
  refine ProbabilityTheory.TimeChangeLip01.logSlopeNorm_le_of_logLip fun s t hst ↦ ?_
  have hr_bd : ∀ r : ℕ,
      Real.exp (-((1 / 2 : ℝ) ^ k)) * ((t : ℝ) - (s : ℝ)) ≤
        (((Λ (k + r))⁻¹ (Λ k t) : unitInterval) : ℝ) -
          (((Λ (k + r))⁻¹ (Λ k s) : unitInterval) : ℝ) ∧
      (((Λ (k + r))⁻¹ (Λ k t) : unitInterval) : ℝ) -
        (((Λ (k + r))⁻¹ (Λ k s) : unitInterval) : ℝ) ≤
        Real.exp ((1 / 2 : ℝ) ^ k) * ((t : ℝ) - (s : ℝ)) := fun r ↦ by
    have heq : ∀ x : unitInterval, (Λ (k + r))⁻¹ (Λ k x) = (timeChangeTailProd μ k r)⁻¹ x := by
      intro x
      change (timeChangePrefixProd μ (k + r))⁻¹ (Λ k x) = _
      rw [timeChangePrefixProd_add, inv_mul_apply_timeChangeLip01,
        ProbabilityTheory.TimeChangeLip01.inv_apply_apply]
    rw [heq t, heq s]
    refine logLip_of_logSlopeNorm_le (timeChangeTailProd μ k r)⁻¹ ?_ hst
    rw [ProbabilityTheory.TimeChangeLip01.logSlopeNorm_inv]
    have htail := logSlopeNorm_timeChangeTailProd_le hμ k r
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + r) by positivity]
  have htend : Tendsto (fun r ↦ (((Λ (k + r))⁻¹ (Λ k t) : unitInterval) : ℝ) -
      (((Λ (k + r))⁻¹ (Λ k s) : unitInterval) : ℝ))
      atTop (𝓝 (((ψ * Λ k) t : ℝ) - ((ψ * Λ k) s : ℝ))) := by
    have h1 := (hψVal (Λ k t)).comp (tendsto_add_atTop_nat k)
    have h2 := (hψVal (Λ k s)).comp (tendsto_add_atTop_nat k)
    simp only [ProbabilityTheory.TimeChangeLip01.mul_apply]
    simp_rw [add_comm k]
    exact h1.sub h2
  exact ⟨ge_of_tendsto htend (Eventually.of_forall fun r ↦ (hr_bd r).1),
    le_of_tendsto htend (Eventually.of_forall fun r ↦ (hr_bd r).2)⟩

private lemma completeSpace_fuzzySkorokhodComplete {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (FuzzySkorokhodComplete X) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) (fun _ ↦ by positivity) fun u hu ↦ ?_
  have hstep_dist : ∀ k : ℕ,
      distSkorokhodComplete (u k).toFuzzy (u (k + 1)).toFuzzy < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ hu k k (k + 1) le_rfl (Nat.le_succ k)
  have hchoice : ∀ k : ℕ, ∃ μ : ProbabilityTheory.TimeChangeLip01,
      μ.logSlopeNorm < (1 / 2 : ℝ) ^ (k + 1) ∧
        distSup (u k).toFuzzy ((u (k + 1)).toFuzzy.compTimeChange μ.toTimeChange01) <
          (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ exists_timeChangeLip01_of_distSkorokhodComplete_lt (hstep_dist k)
  choose μ hμ_norm hμ_dist using hchoice
  let Λ := timeChangePrefixProd μ
  let w : ℕ → FuzzySup X :=
    fun k ↦ FuzzySup.ofFuzzy ((u k).toFuzzy.compTimeChange (Λ k).toTimeChange01)
  have hw_cauchy : CauchySeq w := by
    refine cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun k ↦ ?_
    change distSup ((u k).toFuzzy.compTimeChange (Λ k).toTimeChange01)
      ((u (k + 1)).toFuzzy.compTimeChange (Λ (k + 1)).toTimeChange01) ≤ (1 / 2 : ℝ) * (1 / 2) ^ k
    have hΛ_succ : Λ (k + 1) = Λ k * μ k := rfl
    rw [hΛ_succ, toTimeChange01_mul, compTimeChange_mul, distSup_compTimeChange_both]
    exact (hμ_dist k).le.trans_eq (pow_succ' (1 / 2 : ℝ) k)
  obtain ⟨wLim, hwLim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  let ψ := (limitTimeChangeLip01 hμ_norm).1
  let vLim : FuzzySkorokhodComplete X :=
    FuzzySkorokhodComplete.ofFuzzy (wLim.toFuzzy.compTimeChange ψ.toTimeChange01)
  refine ⟨vLim, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hbd : ∀ k : ℕ, dist (u k) vLim ≤ max ((1 / 2 : ℝ) ^ k) (dist (w k) wLim) := fun k ↦ by
    let lam : ProbabilityTheory.TimeChangeLip01 := (ψ * Λ k)⁻¹
    have hnorm : lam.logSlopeNorm ≤ (1 / 2 : ℝ) ^ k := by
      rw [ProbabilityTheory.TimeChangeLip01.logSlopeNorm_inv]
      exact logSlopeNorm_limitTimeChange_mul_prefixProd_le hμ_norm k
    have hcomp_id :
        ((vLim.toFuzzy.compTimeChange lam.toTimeChange01).compTimeChange (Λ k).toTimeChange01) =
          wLim.toFuzzy := by
      change ((wLim.toFuzzy.compTimeChange ψ.toTimeChange01).compTimeChange
          (ψ * Λ k)⁻¹.toTimeChange01).compTimeChange (Λ k).toTimeChange01 = wLim.toFuzzy
      rw [← compTimeChange_mul, ← compTimeChange_mul]
      have hgrp : ((Λ k).toTimeChange01 * (ψ * Λ k)⁻¹.toTimeChange01) * ψ.toTimeChange01 = 1 := by
        rw [toTimeChange01_inv, toTimeChange01_mul, mul_inv_rev]
        group
      rw [hgrp, compTimeChange_one]
    have hdist : distSup (u k).toFuzzy (vLim.toFuzzy.compTimeChange lam.toTimeChange01) =
        dist (w k) wLim := by
      rw [← distSup_compTimeChange_both (Λ k).toTimeChange01, hcomp_id]
      rfl
    exact (distSkorokhodComplete_le_of_witness (u := (u k).toFuzzy) (v := vLim.toFuzzy) lam).trans
      (max_le_max hnorm hdist.le)
  have hmax_tend : Tendsto (fun k ↦ max ((1 / 2 : ℝ) ^ k) (dist (w k) wLim)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h2 : Tendsto (fun k : ℕ ↦ dist (w k) wLim) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hwLim
    simpa using h1.max h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax_tend
    (fun _ ↦ dist_nonneg) hbd

/-- Complete metrizability of `(FuzzySkorokhod X, distSkorokhod)` when `X` is a complete metric
space. -/
instance FuzzySkorokhod.instIsCompletelyMetrizableSpace {X : Type*} [MetricSpace X]
    [CompleteSpace X] : TopologicalSpace.IsCompletelyMetrizableSpace (FuzzySkorokhod X) :=
  let _ : CompleteSpace (FuzzySkorokhodComplete X) := completeSpace_fuzzySkorokhodComplete
  (fuzzySkorokhodCompleteHomeomorph (X := X)).symm.isClosedEmbedding.IsCompletelyMetrizableSpace

end FuzzySkorokhodCompleteness

end Papers.arxiv_2510_20240
