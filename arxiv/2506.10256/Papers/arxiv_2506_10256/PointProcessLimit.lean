module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10256.CatastropheEquivalence
public import Papers.arxiv_2506_10256.IntendedDomainWitness
public import Papers.arxiv_2506_10256.LimitCriteria
import TauCeti.Probability.ConditionalProbability

/-!
# Conditional Point-Process Convergence in the Short-Memory Catastrophe Regime

Conditional single-jump exponential reduction, Laplace convergence, vague weak convergence of
$N_n$ given $B_0(n, \Gamma)$ to `singleJumpPointProcessLaw`, uniform jump-time law over $[0, 1]$,
and matrix/witness specializations (`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Source correspondence (`ClusteringLDPheavy0609.tex`)
* `\label{coro:sum_exp_equi}`, `\label{e:event.i}`:
  `tendsto_sum_integral_exp_singleJumpIndexEvent_sub_div_zero`,
  `tendsto_sum_exp_singleJumpIndexEvent_sub_div_zero`.
* `\label{sec:proof_thm1}`, `\label{e:Laplace.conv}`, `\label{eq:sum_single_large_jump}`:
  `tendsto_cond_laplace_rescaledPointProcess`.
* `\label{thm:ptprocess}`: `tendsto_cond_rescaledPointProcess`,
  `tendsto_finiteMeasure_cond_rescaledPointProcess`, `tendsto_cond_integral_rescaledPointProcess`,
  `tendsto_cond_rescaledPointProcess_matrix`, `tendsto_cond_rescaledPointProcess_witness`.
* `\label{rk:unif.time}`, `\label{sec:proof_thm2}`: `tendsto_cond_jump_location_uniform`,
  `tendsto_cond_jump_time_interval`.
-/

public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Null-Measurability, Indicator Bounds, and Window Helpers -/
section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma integrable_exp_neg_indicator [IsFiniteMeasure P] {s : Set Ω}
    (hs : NullMeasurableSet s P) {h : Ω → ℝ} (hh : AEMeasurable h P) (hh0 : ∀ ω, 0 ≤ h ω) :
    Integrable (s.indicator (fun ω ↦ Real.exp (-h ω))) P :=
  Integrable.of_bound ((Real.continuous_exp.measurable.comp_aemeasurable
    hh.neg).aestronglyMeasurable.indicator₀ hs) 1 <| Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ s <;> simp [hω, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh0 ω))]

private lemma abs_integral_indicator_sub_le_of_subset [IsFiniteMeasure P] {s t : Set Ω}
    (hs : NullMeasurableSet s P) (ht : NullMeasurableSet t P) (hsub : s ⊆ t) {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) (hb : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    |(∫ ω, s.indicator g ω ∂P) - (∫ ω, t.indicator g ω ∂P)| ≤ P.real (t \ s) := by
  have hi {u : Set Ω} (hu : NullMeasurableSet u P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
      (hfb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) := Integrable.of_bound (hf.indicator₀ hu) 1 <|
    Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ u <;> simp [hω, Real.norm_eq_abs, abs_of_nonneg (hfb ω).1, (hfb ω).2]
  have hs_i := hi hs hg hb; have ht_i := hi ht hg hb; rw [← integral_sub hs_i ht_i]
  refine (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun ω ↦
      s.indicator g ω - t.indicator g ω : |∫ ω, (s.indicator g ω - t.indicator g ω) ∂P| ≤ _).trans
    ((integral_mono (hs_i.sub ht_i).abs (hi (ht.diff hs) aestronglyMeasurable_const
      fun _ ↦ ⟨zero_le_one, le_rfl⟩) fun ω ↦ by by_cases hωs : ω ∈ s <;>
        [simp [hωs, hsub hωs]; (by_cases hωt : ω ∈ t <;> simp [hωs, hωt, abs_of_nonneg (hb ω).1,
          (hb ω).2])]).trans_eq
      (by rw [integral_indicator₀ (ht.diff hs), setIntegral_const, smul_eq_mul, mul_one]))

private lemma sum_measureReal_le_biUnion_add_pairs [IsFiniteMeasure P] (s : Finset ℤ)
    {F : ℤ → Set Ω} (hF : ∀ i ∈ s, NullMeasurableSet (F i) P) :
    ∑ i ∈ s, P.real (F i) ≤
      P.real (⋃ i ∈ s, F i) + ∑ i ∈ s, ∑ j ∈ s.erase i, P.real (F i ∩ F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha IH =>
    have hFt i (hi : i ∈ t) := hF i (Finset.mem_insert_of_mem hi)
    have hIE := measureReal_union_add_inter₀ (μ := P) (s := F a) (t.nullMeasurableSet_biUnion hFt)
      (measure_ne_top P _) (measure_ne_top P _)
    have hinter := Set.inter_iUnion₂ (F a) _ ▸
      measureReal_biUnion_finset_le (μ := P) t (F a ∩ F ·)
    have hpairs : (∑ i ∈ insert a t, ∑ j ∈ (insert a t).erase i, P.real (F i ∩ F j)) =
        (∑ j ∈ t, P.real (F a ∩ F j)) + ∑ i ∈ t,
          (P.real (F i ∩ F a) + ∑ j ∈ t.erase i, P.real (F i ∩ F j)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
          Finset.sum_insert fun hm ↦ ha (Finset.mem_erase.mp hm).2]
    rw [Finset.sum_insert ha, hpairs, Finset.sum_add_distrib, Finset.set_biUnion_insert]
    linarith [IH hFt, show (0 : ℝ) ≤ ∑ i ∈ t, P.real (F i ∩ F a) from
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg]

private lemma abs_measureReal_inter_sub_le [IsFiniteMeasure P] (E B C : Set Ω) :
    |P.real (E ∩ B) - P.real (E ∩ C)| ≤ P.real (symmDiff B C) :=
  let h {X Y : Set Ω} (hsub : E ∩ X ⊆ (E ∩ Y) ∪ symmDiff B C) := sub_le_iff_le_add'.mpr <|
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  abs_sub_le_iff.mpr ⟨h fun _ ⟨ha, hb⟩ ↦ (Classical.em _).elim (fun hc ↦ Or.inl ⟨ha, hc⟩)
    (fun hc ↦ Or.inr (Or.inl ⟨hb, hc⟩)), h fun _ ⟨ha, hc⟩ ↦ (Classical.em _).elim
    (fun hb ↦ Or.inl ⟨ha, hb⟩) (fun hb ↦ Or.inr (Or.inr ⟨hc, hb⟩))⟩

private lemma double_sum_norm_gt_mono [IsFiniteMeasure P] {s u t : Finset ℤ}
    (hst : s ⊆ t) (hut : u ⊆ t) {n : ℕ} {δ' : ℝ} {E₁ E₂ : ℤ → Set Ω}
    (h1 : ∀ i ∈ s, ∀ ω ∈ E₁ i, (n : ℝ) * δ' < ‖Z i ω‖)
    (h2 : ∀ j ∈ u, ∀ ω ∈ E₂ j, (n : ℝ) * δ' < ‖Z j ω‖) :
    (∑ i ∈ s, ∑ j ∈ u.erase i, P.real (E₁ i ∩ E₂ j)) ≤ ∑ i ∈ t, ∑ j ∈ t.erase i,
      P.real {ω | (n : ℝ) * δ' < ‖Z i ω‖ ∧ (n : ℝ) * δ' < ‖Z j ω‖} :=
  (Finset.sum_le_sum fun i hi ↦ (Finset.sum_le_sum fun j hj ↦ measureReal_mono (s₁ := E₁ i ∩ E₂ j)
    (s₂ := {ω | (n : ℝ) * δ' < ‖Z i ω‖ ∧ (n : ℝ) * δ' < ‖Z j ω‖}) (fun ω ⟨h1ω, h2ω⟩ ↦
      ⟨h1 i hi ω h1ω, h2 j (Finset.mem_of_mem_erase hj) ω h2ω⟩) (measure_ne_top P _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hut) fun _ _ _ ↦
      measureReal_nonneg)).trans (Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

private lemma norm_gt_of_mem_nat_smul
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} {δ₀ δ' : ℝ} (hδ' : δ' ≤ δ₀ / max ‖T‖ 1)
    (hΨ : Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : T x ∈ (n : ℝ) • Ψ) : (n : ℝ) * δ' < ‖x‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); obtain ⟨y, hyΨ, hyn⟩ := hx
  have hTx : (n : ℝ) * δ₀ < max ‖T‖ 1 * ‖x‖ := (mul_lt_mul_of_pos_left (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hΨ hyΨ) hn_pos).trans_le
    ((by rw [← hyn, norm_smul, Real.norm_of_nonneg hn_pos.le] : (n : ℝ) * ‖y‖ = ‖T x‖).trans_le
      ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))))
  exact (mul_le_mul_of_nonneg_left hδ' hn_pos.le).trans_lt
    (by rw [mul_div_assoc', div_lt_iff₀ (zero_lt_one.trans_le (le_max_right _ _))]; linarith)

private lemma ico_subset_icc_mul {n : ℕ} {M : ℝ} (hM : 1 ≤ M) :
    Finset.Ico (0 : ℤ) (n : ℤ) ⊆ Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋ := fun i hi ↦ by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_Icc.mpr
    ⟨Int.ceil_le.mpr (by nlinarith [show (0 : ℝ) ≤ i by exact_mod_cast h1]),
      Int.le_floor.mpr (by nlinarith [show (i : ℝ) ≤ n by exact_mod_cast h2.le])⟩

private lemma cond_real_eq_inter_div {B : Set Ω}
    (hB : NullMeasurableSet B P) (E : Set Ω) : (P[|B]).real E = P.real (E ∩ B) / P.real B := by
  have hae := hB.toMeasurable_ae_eq.symm
  rw [cond_congr_ae hae, measureReal_def, cond_apply (measurableSet_toMeasurable P _),
    ← measure_congr hae, ← measure_congr (hae.inter .rfl), Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma aemeasurable_scaled_comp (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (n : ℕ) (i : ℤ) :
    AEMeasurable (fun ω ↦ f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω))) P :=
  (hf.comp (measurable_const.prodMk ((continuous_const_smul (n : ℝ)⁻¹).measurable.comp
    𝒜.continuous.measurable))).comp_aemeasurable (h_ident i).aemeasurable_fst

private lemma nullMeasurableSet_jumpAt (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : MeasurableSet Ψ) (n : ℕ) (i : ℤ) :
    NullMeasurableSet {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ} P :=
  (h_ident i).aemeasurable_fst.nullMeasurable
    (𝒜.continuous.measurable (measurableSet_nat_smul n hΨ))

private lemma nullMeasurableSet_rareEvent [IsProbabilityMeasure P]
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) (n : ℕ) (j : ℤ) : NullMeasurableSet (rareEvent A Z n Γ j) P :=
  (rareEvent_def A Z n Γ j).symm ▸ (aemeasurable_partialSum hA_sum h_ident hRV hα n
    j).nullMeasurable (measurableSet_nat_smul n hΓ)

private lemma nullMeasurableSet_singleJumpIndexEvent [IsProbabilityMeasure P]
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : MeasurableSet Γ) (M δ : ℝ) (n : ℕ) (i : ℤ) :
    NullMeasurableSet (singleJumpIndexEvent A 𝒜.toContinuousLinearMap Z Γ M δ n i) P :=
  (Set.ext fun _ ↦ by
    simp only [mem_singleJumpIndexEvent_iff, rareEvent_def, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun l ↦ by
      by_cases hl : -(n : ℝ) * M ≤ l ∧ (l : ℝ) ≤ (n : ℝ) * M ∧ l ≠ i <;> simp [hl] :
    singleJumpIndexEvent A 𝒜.toContinuousLinearMap Z Γ M δ n i = rareEvent A Z n Γ 0 ∩
      ({ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ∩ ⋂ l : ℤ, if -(n : ℝ) * M ≤ l ∧ (l : ℝ) ≤ (n : ℝ) * M ∧
        l ≠ i then {ω | ‖Z l ω‖ ≤ (n : ℝ) * δ} else Set.univ)) ▸
    (nullMeasurableSet_rareEvent h_ident hRV hα hA_sum hΓ n 0).inter
      ((nullMeasurableSet_jumpAt h_ident 𝒜 hΓ n i).inter (NullMeasurableSet.iInter fun l ↦ by
        split_ifs <;> [exact (h_ident l).aemeasurable_fst.nullMeasurable
          (isClosed_le continuous_norm continuous_const).measurableSet;
          exact MeasurableSet.univ.nullMeasurableSet]))

private lemma integral_cond_map_eq_integral_normalize
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hmap_prob : IsProbabilityMeasure ((P[|rareEvent A Z n Γ 0]).map
      (rescaledPointProcess (𝒜 : _) Z n)))
    {φ : LocallyFiniteMeasure (ℝ × PuncturedERealSpace d) → ℝ} (hφ : Continuous φ) :
    ∫ ω, φ (rescaledPointProcess (𝒜 : _) Z n ω) ∂(P[|rareEvent A Z n Γ 0]) =
      ∫ η, φ η ∂(FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
        (rescaledPointProcess (𝒜 : _) Z n), inferInstance⟩ :
        FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))) : Measure _) := by
  have hnorm_eq : (FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
      (rescaledPointProcess (𝒜 : _) Z n), inferInstance⟩ :
      FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))) : Measure _) =
      (P[|rareEvent A Z n Γ 0]).map (rescaledPointProcess (𝒜 : _) Z n) :=
    congr_arg ProbabilityMeasure.toMeasure (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self
      (⟨_, hmap_prob⟩ : ProbabilityMeasure _))
  rw [hnorm_eq, integral_map ((aemeasurable_rescaledPointProcess (𝒜 : _)
    (fun i ↦ (h_ident i).aemeasurable_fst) n).mono_ac cond_absolutelyContinuous)
    hφ.aestronglyMeasurable]

end Helpers

/-! ### 2. Single-Jump Exponential Sum Reduction and Conditional Laplace Convergence -/
section PointProcessConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} [IsProbabilityMeasure P] (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
  (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A)
include h_indep h_ident hmean0 hRV hα hA_sum h𝒜

private lemma tendsto_div_rareEvent_of_div_single_tail {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun n ↦ u n / ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}))
      atTop (𝓝 L)) : Tendsto (fun n ↦ u n / P.real (rareEvent A Z n Γ 0)) atTop (𝓝 L) := by
  refine (hu.mul ((tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
    hΓ).inv₀ one_ne_zero)).congr' ?_ |>.trans (by rw [inv_one, mul_one])
  filter_upwards [(asymptoticallyEquivalent_iff.mp (asymptoticallyEquivalent_rareEvent_single_tail
    h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ)).2.1] with n hden
  rw [inv_div, div_mul_div_cancel₀ hden]
private lemma tendsto_symmDiff_add_double_norm_zero {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {c M' δ' : ℝ} (hM' : 0 < M') (hδ' : 0 < δ') :
    Tendsto (fun n : ℕ ↦ P.real (symmDiff (rareEvent A Z n Γ 0)
        {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
        P.real (rareEvent A Z n Γ 0) + c * ((∑ i ∈ Finset.Icc ⌈-(n : ℝ) * M'⌉ ⌊(n : ℝ) * M'⌋,
        ∑ j ∈ (Finset.Icc ⌈-(n : ℝ) * M'⌉ ⌊(n : ℝ) * M'⌋).erase i,
          P.real {ω | (n : ℝ) * δ' < ‖Z i ω‖ ∧ (n : ℝ) * δ' < ‖Z j ω‖}) /
        P.real (rareEvent A Z n Γ 0))) atTop (𝓝 0) :=
  (by simpa using (tendsto_div_rareEvent_of_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜
    h𝒜 hΓ (tendsto_symmDiff_rareEvent_exists_jump_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜
      h𝒜 hΓ)).add ((tendsto_sum_double_norm_gt_div_rareEvent_zero h_indep h_ident hmean0 hRV hα
        hA_sum 𝒜 h𝒜 hΓ (M := M') (δ := δ') hM' hδ').const_mul c))

/-- Summed-integral single-jump exponential reduction for nonnegative Borel test functions. -/
theorem tendsto_sum_integral_exp_singleJumpIndexEvent_sub_div_zero
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p) {M δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), ∫ ω, (singleJumpIndexEvent A
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z Γ M δ n i).indicator
            (fun ω' ↦ Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω')))) ω ∂P) /
          P.real (rareEvent A Z n Γ 0) -
        (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), ∫ ω, {ω' | 𝒜 (Z i ω') ∈ (n : ℝ) • Γ}.indicator
            (fun ω' ↦ Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω')))) ω ∂P) /
          P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) := by
  obtain ⟨hΓ_meas, ⟨δ₀, hδ₀, hΓ_sub⟩, _, _⟩ := isFailureSet_iff.mp hΓ
  let 𝒜_clm := 𝒜.toContinuousLinearMap; let M' := max M 1; let δ' := min δ (δ₀ / max ‖𝒜_clm‖ 1)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall
    fun _ ↦ norm_nonneg _) ?_ (tendsto_symmDiff_add_double_norm_zero h_indep h_ident hmean0 hRV
      hα hA_sum 𝒜 h𝒜 hΓ (c := 2) (M' := M') (δ' := δ') (lt_max_of_lt_right zero_lt_one)
      (lt_min hδ (div_pos hδ₀ (zero_lt_one.trans_le (le_max_right _ _))))))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
    with n hn1 ⟨_, hB_pos, _⟩
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hB_pos, ← Finset.sum_sub_distrib]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let I₀ := Finset.Ico (0 : ℤ) (n : ℤ); let L := Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋
  let L' := Finset.Icc ⌈-(n : ℝ) * M'⌉ ⌊(n : ℝ) * M'⌋
  let F_not i : Set Ω := {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧ partialSum A Z n 0 ω ∉ (n : ℝ) • Γ}
  let g (i : ℤ) ω' := Real.exp (-f ((i : ℝ) / n, (n : ℝ)⁻¹ • 𝒜 (Z i ω')))
  have hterm_le (i : ℤ) : |(∫ ω, (singleJumpIndexEvent A 𝒜_clm Z Γ M δ n i).indicator (g i) ω ∂P)
        - (∫ ω, {ω' | 𝒜 (Z i ω') ∈ (n : ℝ) • Γ}.indicator (g i) ω ∂P)| ≤
      P.real (F_not i) + ∑ l ∈ L.erase i,
        P.real {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧ (n : ℝ) * δ < ‖Z l ω‖} :=
    (abs_integral_indicator_sub_le_of_subset (g := g i) (nullMeasurableSet_singleJumpIndexEvent
        h_ident hRV hα hA_sum 𝒜 hΓ_meas M δ n i) (nullMeasurableSet_jumpAt h_ident 𝒜 hΓ_meas n i)
      (fun _ hω ↦ (mem_singleJumpIndexEvent_iff.mp hω).2.1) (aemeasurable_scaled_comp h_ident 𝒜
        (Real.continuous_exp.measurable.comp hf_meas.neg) n i).aestronglyMeasurable
      fun _ ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nonneg _))⟩).trans
      ((measureReal_mono (s₁ := {ω' | 𝒜 (Z i ω') ∈ (n : ℝ) • Γ} \
          singleJumpIndexEvent A 𝒜_clm Z Γ M δ n i) (s₂ := F_not i ∪ ⋃ l ∈ L.erase i,
            {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧ (n : ℝ) * δ < ‖Z l ω‖}) (fun ω ⟨hAi, hnotB⟩ ↦ by
          by_cases hS : partialSum A Z n 0 ω ∈ (n : ℝ) • Γ
          · have hnot : ¬ ∀ l : ℤ, (-(n : ℝ) * M ≤ l ∧ (l : ℝ) ≤ (n : ℝ) * M ∧ l ≠ i) →
                ‖Z l ω‖ ≤ (n : ℝ) * δ :=
              fun h ↦ hnotB (mem_singleJumpIndexEvent_iff.mpr ⟨hS, hAi, h⟩)
            push Not at hnot; obtain ⟨l, ⟨hl1, hl2, hne⟩, hgt⟩ := hnot
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_erase.mpr
              ⟨hne, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl1, Int.le_floor.mpr hl2⟩⟩, hAi, hgt⟩)
          · exact Or.inl ⟨hAi, hS⟩) (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))))
  let D_n := ∑ i ∈ L', ∑ j ∈ L'.erase i,
    P.real {ω | (n : ℝ) * δ' < ‖Z i ω‖ ∧ (n : ℝ) * δ' < ‖Z j ω‖}
  have h1 := double_sum_norm_gt_mono (P := P) (Z := Z) (δ' := δ')
    (ico_subset_icc_mul (n := n) (le_max_right M 1))
    (ico_subset_icc_mul (n := n) (le_max_right M 1)) (E₁ := F_not) (E₂ := F_not)
    (fun _ _ _ h ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_right _ _) hΓ_sub hn1 h.1)
    fun _ _ _ h ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_right _ _) hΓ_sub hn1 h.1
  have h2 : ∑ i ∈ I₀, ∑ l ∈ L.erase i, P.real {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ ∧
      (n : ℝ) * δ < ‖Z l ω‖} ≤ D_n := double_sum_norm_gt_mono (P := P) (Z := Z) (δ' := δ')
    (ico_subset_icc_mul (n := n) (le_max_right M 1)) (Finset.Icc_subset_Icc
      (Int.ceil_le_ceil (by nlinarith [le_max_left M 1]))
      (Int.floor_le_floor (by nlinarith [le_max_left M 1])))
    (E₁ := fun i ↦ {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) (E₂ := fun l ↦ {ω | (n : ℝ) * δ < ‖Z l ω‖})
    (fun _ _ _ h ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_right _ _) hΓ_sub hn1 h)
    fun _ _ _ h ↦ (mul_le_mul_of_nonneg_left (min_le_left _ _) hn_pos.le).trans_lt h
  have hsum := (Finset.abs_sum_le_sum_abs _ I₀).trans
    ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq (Finset.sum_add_distrib (s := I₀)))
  have hIE := sum_measureReal_le_biUnion_add_pairs I₀ (F := F_not) fun i _ ↦
    (nullMeasurableSet_jumpAt h_ident 𝒜 hΓ_meas n i).inter (rareEvent_def A Z n Γ 0 ▸
      (nullMeasurableSet_rareEvent h_ident hRV hα hA_sum hΓ_meas n 0).compl)
  have hu : P.real (⋃ i ∈ I₀, F_not i) ≤ P.real
      (symmDiff (rareEvent A Z n Γ 0) {ω | ∃ i ∈ I₀, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) :=
    measureReal_mono (fun _ hω ↦ let ⟨i, hi, hAi, hnotS⟩ := Set.mem_iUnion₂.mp hω
      Or.inr ⟨⟨i, hi, hAi⟩, fun hB ↦ hnotS (mem_rareEvent_iff.mp hB)⟩) (measure_ne_top P _)
  exact (div_le_div_of_nonneg_right (by linarith : |∑ i ∈ I₀,
    ((∫ ω, (singleJumpIndexEvent A 𝒜_clm Z Γ M δ n i).indicator (g i) ω ∂P) -
      (∫ ω, {ω' | 𝒜 (Z i ω') ∈ (n : ℝ) • Γ}.indicator (g i) ω ∂P))| ≤
    P.real (symmDiff (rareEvent A Z n Γ 0) {ω | ∃ i ∈ I₀, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) + 2 * D_n)
    hB_pos.le).trans_eq (by dsimp only [D_n, L']; rw [add_div, mul_div_assoc])

/-- Expectation-of-sum single-jump exponential reduction relative to $P(B_0(n, \Gamma))$. -/
theorem tendsto_sum_exp_singleJumpIndexEvent_sub_div_zero
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ p, 0 ≤ f p) {M δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), (singleJumpIndexEvent A
            (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z Γ M δ n i).indicator
          (fun ω' ↦ Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω')))) ω) ∂P) /
          P.real (rareEvent A Z n Γ 0) -
        (∫ ω, (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), {ω' | 𝒜 (Z i ω') ∈ (n : ℝ) • Γ}.indicator
          (fun ω' ↦ Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω')))) ω) ∂P) /
          P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) := by
  obtain ⟨hΓ_meas, _, _, _⟩ := isFailureSet_iff.mp hΓ
  have hm (n : ℕ) (i : ℤ) := aemeasurable_scaled_comp h_ident 𝒜 hf_meas n i
  refine (tendsto_sum_integral_exp_singleJumpIndexEvent_sub_div_zero h_indep h_ident hmean0 hRV
    hα hA_sum 𝒜 h𝒜 hΓ hf_meas hf_nonneg (M := M) hδ).congr fun n ↦ ?_
  rw [← integral_finsetSum _ (f := fun i ↦ (singleJumpIndexEvent A 𝒜.toContinuousLinearMap
        Z Γ M δ n i).indicator (fun ω' ↦ Real.exp (-f ((i : ℝ) / n, (n : ℝ)⁻¹ • 𝒜 (Z i ω')))))
      fun i _ ↦ integrable_exp_neg_indicator (nullMeasurableSet_singleJumpIndexEvent h_ident hRV
        hα hA_sum 𝒜 hΓ_meas M δ n i) (hm n i) fun _ ↦ hf_nonneg _,
    ← integral_finsetSum _ (f := fun i ↦ {ω' | 𝒜 (Z i ω') ∈ (n : ℝ) • Γ}.indicator
        (fun ω' ↦ Real.exp (-f ((i : ℝ) / n, (n : ℝ)⁻¹ • 𝒜 (Z i ω')))))
      fun i _ ↦ integrable_exp_neg_indicator (nullMeasurableSet_jumpAt h_ident 𝒜 hΓ_meas n i)
        (hm n i) fun _ ↦ hf_nonneg _]

/-- Conditional Laplace-functional convergence of $N_n$ given $B_0(n, \Gamma)$. -/
theorem tendsto_cond_laplace_rescaledPointProcess
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) (hf_nonneg : ∀ z, 0 ≤ f z) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (- ∫ z, f z ∂(rescaledPointProcess
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω :
        Measure (ℝ × PuncturedERealSpace d))) ∂(P[|rareEvent A Z n Γ 0]))
      atTop (𝓝 (∫ p, Real.exp (- euclideanTestLift f p)
        ∂(stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ)))) := by
  obtain ⟨hΓ_meas, ⟨δ₀, hδ₀, hΓ_sub⟩, _, _⟩ := isFailureSet_iff.mp hΓ
  obtain ⟨M₀, _, θ, hθ_pos, hf_cont, hf_supp, hf_lift_imp⟩ :=
    exists_support_bounds_euclideanTestLift f
  let 𝒜_clm := 𝒜.toContinuousLinearMap; let M := max M₀ 1; let C_A := max ‖𝒜_clm‖ 1
  let δ := min (δ₀ / (2 * C_A)) (θ / (2 * C_A))
  have hCA_pos : 0 < C_A := zero_lt_one.trans_le (le_max_right _ _)
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  have hδ_pos : 0 < δ :=
    lt_min (div_pos hδ₀ (mul_pos two_pos hCA_pos)) (div_pos hθ_pos (mul_pos two_pos hCA_pos))
  let I₀ (n : ℕ) := Finset.Ico (0 : ℤ) (n : ℤ)
  let H n ω := Real.exp (- ∫ z, f z ∂(rescaledPointProcess 𝒜_clm Z n ω :
    Measure (ℝ × PuncturedERealSpace d)))
  have hstep_B1 : Tendsto (fun n : ℕ ↦
      (∫ ω, (rareEvent A Z n Γ 0).indicator (H n) ω ∂P) / P.real (rareEvent A Z n Γ 0) -
      (∫ ω, (singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)).indicator (H n) ω ∂P) /
        P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall
      fun _ ↦ norm_nonneg _) ?_ (show Tendsto (fun n : ℕ ↦ 1 - P.real
        (singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)) / P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0)
        from (sub_self (1 : ℝ)) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((asymptoticallyEquivalent_iff.mp ((catastrophe_equiProb h_indep h_ident hmean0 hRV hα
            hA_sum 𝒜 h𝒜 hΓ hM_pos hδ_pos (fun _ _ ↦ Subset.rfl) (tendsto_id.congr fun n ↦ by
              change n = (Finset.Ico (0 : ℤ) (n : ℤ)).card; simp)).2.2.2.2 _
            (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _ (Or.inl rfl))).2.2).congr'
            (eventually_atTop.mpr ⟨1, fun n hn1 ↦ by dsimp only [I₀]; rw [Int.card_Ico, sub_zero,
              Int.toNat_natCast, div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]⟩))))
    filter_upwards [eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
      with n ⟨_, hB_pos, _⟩
    have hB1_null : NullMeasurableSet (singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)) P :=
      (singleJumpEvent_def A 𝒜_clm Z Γ M δ n (I₀ n)).symm ▸ (I₀ n).nullMeasurableSet_biUnion
        fun i _ ↦ nullMeasurableSet_singleJumpIndexEvent h_ident hRV hα hA_sum 𝒜 hΓ_meas M δ n i
    have hsub : singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n) ⊆ rareEvent A Z n Γ 0 :=
      fun _ hω ↦ mem_rareEvent_iff.mpr (mem_singleJumpEvent_iff.mp hω).1
    have hdiff := abs_integral_indicator_sub_le_of_subset hB1_null (nullMeasurableSet_rareEvent
        h_ident hRV hα hA_sum hΓ_meas n 0) hsub ((LocallyFiniteMeasure.continuous_exp_neg_integral
        f).measurable.comp_aemeasurable (aemeasurable_rescaledPointProcess 𝒜_clm
        (fun i ↦ (h_ident i).aemeasurable_fst) n)).aestronglyMeasurable fun _ ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf_nonneg))⟩
    have hadd := measureReal_inter_add_sdiff₀ (μ := P) (s := rareEvent A Z n Γ 0) hB1_null
      (measure_ne_top P _); rw [Set.inter_eq_right.mpr hsub] at hadd; rw [abs_sub_comm] at hdiff
    rw [show P.real (rareEvent A Z n Γ 0 \ singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)) =
        P.real (rareEvent A Z n Γ 0) - P.real (singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)) by
      linarith] at hdiff
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hB_pos]
    exact (div_le_div_of_nonneg_right hdiff hB_pos.le).trans_eq
      ((sub_div _ _ _).trans (by rw [div_self hB_pos.ne']))
  have hB1_eq_sum (n : ℕ) (hn1 : 1 ≤ n) :
      (singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)).indicator (H n) = fun ω ↦
        ∑ i ∈ I₀ n, (singleJumpIndexEvent A 𝒜_clm Z Γ M δ n i).indicator (fun ω' ↦
          Real.exp (- euclideanTestLift f ((i : ℝ) / n, (n : ℝ)⁻¹ • 𝒜 (Z i ω')))) ω := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdisj i (_ : i ∈ I₀ n) j (hj : j ∈ I₀ n) (hne : i ≠ j) :
        Disjoint (singleJumpIndexEvent A 𝒜_clm Z Γ M δ n i)
          (singleJumpIndexEvent A 𝒜_clm Z Γ M δ n j) := Set.disjoint_left.mpr fun ω hωi hωj ↦ by
      have hjl := Finset.mem_Icc.mp (ico_subset_icc_mul (le_max_right M₀ 1) hj)
      have hZj_le := (mem_singleJumpIndexEvent_iff.mp hωi).2.2 j
        ⟨Int.ceil_le.mp hjl.1, Int.le_floor.mp hjl.2, hne.symm⟩
      have hZj_gt := norm_gt_of_mem_nat_smul 𝒜_clm le_rfl hΓ_sub hn1
        (mem_singleJumpIndexEvent_iff.mp hωj).2.1
      have hδ_lt : δ < δ₀ / C_A := (min_le_left _ _).trans_lt
        ((div_lt_div_iff_of_pos_left hδ₀ (by positivity) hCA_pos).mpr (by linarith))
      linarith [mul_lt_mul_of_pos_left hδ_lt hn_pos]
    funext ω; by_cases hω : ω ∈ singleJumpEvent A 𝒜_clm Z Γ M δ n (I₀ n)
    · rw [Set.indicator_of_mem hω]; rw [singleJumpEvent_def] at hω
      obtain ⟨i₀, hi₀, hωi₀⟩ := Set.mem_iUnion₂.mp hω
      rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
          (hdisj i₀ hi₀ j hj hne.symm) hωi₀) _) (fun hnot ↦ False.elim (hnot hi₀)),
        Set.indicator_of_mem hωi₀]; dsimp only [H]; congr 2
      rw [(integral_rescaledPointProcess_eq_sum 𝒜_clm Z f
        (fun t x ht ↦ hf_supp t x (Or.inl ((le_max_left M₀ 1).trans_lt ht))) hn1 ω).2.2]
      refine Finset.sum_eq_single i₀ (fun l hl hne ↦ hf_supp _ _ (Or.inr ?_))
        (fun hnot ↦ False.elim (hnot (ico_subset_icc_mul (le_max_right M₀ 1) hi₀)))
      rw [Finset.mem_Icc] at hl
      have hZl_le := (mem_singleJumpIndexEvent_iff.mp hωi₀).2.2 l
        ⟨Int.ceil_le.mp hl.1, Int.le_floor.mp hl.2, hne⟩
      have hnorm_le : ‖(n : ℝ)⁻¹ • 𝒜_clm (Z l ω)‖ ≤ C_A * δ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]; dsimp only [C_A]
        exact (mul_le_mul_of_nonneg_left ((𝒜_clm.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
          (le_max_left _ _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hZl_le hCA_pos.le)))
          (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
      linarith [(mul_le_mul_of_nonneg_left (show δ ≤ θ / (2 * C_A) from min_le_right _ _)
        hCA_pos.le).trans_eq (by field_simp [hCA_pos.ne'] : C_A * (θ / (2 * C_A)) = θ / 2)]
    · rw [Set.indicator_of_notMem hω]; symm; exact Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (fun hωi ↦ hω <| (singleJumpEvent_def A 𝒜_clm Z Γ M δ n
          (I₀ n)).symm ▸ Set.mem_iUnion₂.mpr ⟨i, hi, hωi⟩) _
  refine (hstep_B1.add ((tendsto_sum_integral_exp_singleJumpIndexEvent_sub_div_zero h_indep
    h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hf_cont.measurable (hf_lift_imp hf_nonneg) (M := M)
    hδ_pos).add (tendsto_div_rareEvent_of_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜
      h𝒜 hΓ ((tendsto_uncond_ratio_exp_neg h_ident hRV 𝒜 hΓ hf_cont
        (hf_lift_imp hf_nonneg)).congr fun n ↦ inv_mul_eq_div _ _)))).congr'
    ?_ |>.trans (by rw [zero_add, zero_add])
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
    with n hn1 ⟨_, hB_pos, _⟩
  have hB1_int := (hB1_eq_sum n hn1 ▸ integral_finsetSum (I₀ n) (f := fun i ↦
    (singleJumpIndexEvent A 𝒜_clm Z Γ M δ n i).indicator (fun ω' ↦
      Real.exp (- euclideanTestLift f ((i : ℝ) / n, (n : ℝ)⁻¹ • 𝒜 (Z i ω'))))) fun i _ ↦
    integrable_exp_neg_indicator (nullMeasurableSet_singleJumpIndexEvent h_ident hRV hα hA_sum 𝒜
      hΓ_meas M δ n i) (aemeasurable_scaled_comp h_ident 𝒜 hf_cont.measurable n i) fun _ ↦
      hf_lift_imp hf_nonneg _)
  have hsm := Measure.toNNReal_smul_integral_cond_eq_setIntegral P (rareEvent A Z n Γ 0) (H n)
    (measure_ne_top P _)
  rw [NNReal.smul_def, smul_eq_mul, show ((P (rareEvent A Z n Γ 0)).toNNReal : ℝ) =
      P.real (rareEvent A Z n Γ 0) by rw [measureReal_def, ENNReal.coe_toNNReal_eq_toReal],
    ← integral_indicator₀ (nullMeasurableSet_rareEvent h_ident hRV hα hA_sum hΓ_meas n 0)] at hsm
  have hcond_eq : ∫ ω, H n ω ∂(P[|rareEvent A Z n Γ 0]) = (∫ ω, (rareEvent A Z n Γ 0).indicator
      (H n) ω ∂P) / P.real (rareEvent A Z n Γ 0) := (eq_div_iff hB_pos.ne').mpr (by linarith)
  dsimp only [I₀] at hB1_int; change _ = ∫ ω, H n ω ∂(P[|rareEvent A Z n Γ 0])
  simp_rw [← integral_indicator₀ (nullMeasurableSet_jumpAt h_ident 𝒜 hΓ_meas n _)]
  rw [hcond_eq, hB1_int]; ring

/-! ### 3. Conditional Vague Convergence of the Rescaled Point Process -/
/-- Weak convergence of the normalized conditional law of $N_n$ given $B_0(n, \Gamma)$. -/
theorem tendsto_cond_rescaledPointProcess
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    (∀ᶠ n : ℕ in atTop, P (rareEvent A Z n Γ 0) ≠ 0 ∧ IsProbabilityMeasure
      ((P[|rareEvent A Z n Γ 0]).map (rescaledPointProcess
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
        (rescaledPointProcess (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n),
      inferInstance⟩ : FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))))
      atTop (𝓝 (singleJumpPointProcessLaw ν 𝒜 hΓ)) :=
  let hev : ∀ᶠ n : ℕ in atTop, P (rareEvent A Z n Γ 0) ≠ 0 ∧ IsProbabilityMeasure
      ((P[|rareEvent A Z n Γ 0]).map (rescaledPointProcess 𝒜.toContinuousLinearMap Z n)) :=
    (eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ).mono
      fun n ⟨hP_ne, _, hcp⟩ ↦ ⟨hP_ne, (Measure.isProbabilityMeasure_map_iff
        ((aemeasurable_rescaledPointProcess _ (fun i ↦ (h_ident i).aemeasurable_fst) n).mono_ac
          cond_absolutelyContinuous)).mpr hcp⟩
  ⟨hev, tendsto_singleJumpPointProcessLaw_of_laplace hΓ fun f hf_nonneg ↦
    (tendsto_cond_laplace_rescaledPointProcess h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
      f hf_nonneg).congr' (hev.mono fun _ ⟨_, hmp⟩ ↦ integral_cond_map_eq_integral_normalize
        h_ident 𝒜 hmp (LocallyFiniteMeasure.continuous_exp_neg_integral f))⟩

/-- Direct convergence in `FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))`. -/
theorem tendsto_finiteMeasure_cond_rescaledPointProcess
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    Tendsto (β := FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d)))
      (fun n : ℕ ↦ ⟨(P[|rareEvent A Z n Γ 0]).map (rescaledPointProcess
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n), inferInstance⟩)
      atTop (𝓝 (singleJumpPointProcessLaw ν 𝒜 hΓ).toFiniteMeasure) :=
  let ⟨hev, hlim⟩ :=
    tendsto_cond_rescaledPointProcess h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
  ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hlim).congr'
    (hev.mono fun _ ⟨_, hmp⟩ ↦ congr_arg ProbabilityMeasure.toFiniteMeasure
      (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self (⟨_, hmp⟩ : ProbabilityMeasure _)))

/-- Bounded-continuous functional convergence of $N_n$ given $B_0(n, \Gamma)$. -/
theorem tendsto_cond_integral_rescaledPointProcess
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (G : LocallyFiniteMeasure (ℝ × PuncturedERealSpace d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, G (rescaledPointProcess
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω)
        ∂(P[|rareEvent A Z n Γ 0]))
      atTop (𝓝 (∫ η, G η ∂(singleJumpPointProcessLaw ν 𝒜 hΓ :
        Measure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))))) :=
  let ⟨hev, hlim⟩ :=
    tendsto_cond_rescaledPointProcess h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
  ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G).congr'
    (hev.mono fun _ ⟨_, hmp⟩ ↦ (integral_cond_map_eq_integral_normalize h_ident 𝒜 hmp
      G.continuous).symm)

/-! ### 4. Uniform Conditional Jump-Time Distribution and Overlap Asymptotics -/
/-- Conditional asymptotic probability $(b - a) \mu(\Psi)$ for jump times in $[a, b]$. -/
theorem tendsto_cond_jump_location_uniform
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_meas : MeasurableSet Ψ)
    (hΨ_bdd : ∃ δ₁ > 0, Ψ ⊆ (Metric.closedBall 0 δ₁)ᶜ)
    (hΨ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Ψ)) = 0) :
    Tendsto (fun n : ℕ ↦ (P[|rareEvent A Z n Γ 0]).real
        {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * a⌋ ⌊(n : ℝ) * b⌋, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ})
      atTop (𝓝 ((b - a) * failureOverlapProb ν 𝒜 Γ Ψ)) := by
  classical
  obtain ⟨hΓ_meas, ⟨δ₀, hδ₀, hΓ_sub⟩, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  obtain ⟨δ₁, hδ₁, hΨ_sub⟩ := hΨ_bdd; have hZ0 := (h_ident 0).aemeasurable_snd
  let 𝒜_clm := 𝒜.toContinuousLinearMap; let C_A := max ‖𝒜_clm‖ 1
  let δ' := min (δ₀ / C_A) (δ₁ / C_A)
  have hCA_pos : 0 < C_A := zero_lt_one.trans_le (le_max_right _ _)
  let J (n : ℕ) := Finset.Icc ⌊(n : ℝ) * a⌋ ⌊(n : ℝ) * b⌋
  let I₀ (n : ℕ) := Finset.Ico (0 : ℤ) (n : ℤ)
  let K (n : ℕ) := Finset.Icc ⌊(n : ℝ) * a⌋ (min ⌊(n : ℝ) * b⌋ ((n : ℤ) - 1))
  have hinter_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' (Ψ ∩ Γ))) = 0 := by
    rw [Set.preimage_inter]; exact measure_mono_null ((frontier_inter_subset _ _).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
      (measure_union_null hΨ_front hΓ_front)
  have hmain_lim : Tendsto (fun n : ℕ ↦ (((K n).card : ℝ) *
      P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • (Ψ ∩ Γ)}) / P.real (rareEvent A Z n Γ 0))
      atTop (𝓝 ((b - a) * failureOverlapProb ν 𝒜 Γ Ψ)) := by
    have hwin {n : ℕ} (hn1 : 1 ≤ n) : (n : ℝ) * (b - a) ≤ ((K n).card : ℝ) ∧
        ((K n).card : ℝ) ≤ (n : ℝ) * (b - a) + 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      let c : ℤ := min ⌊(n : ℝ) * b⌋ ((n : ℤ) - 1)
      have hcb_lo : (n : ℝ) * b - 1 ≤ (c : ℝ) := by
        simp only [c, Int.cast_min]; exact le_min (Int.sub_one_lt_floor _).le
          (by push_cast; linarith [mul_le_of_le_one_right hn_pos.le hb])
      have h0 : 0 ≤ c + 1 - ⌊(n : ℝ) * a⌋ := by
        exact_mod_cast (show (0 : ℝ) ≤ (c + 1 - ⌊(n : ℝ) * a⌋ : ℤ) by
          push_cast
          linarith [Int.floor_le ((n : ℝ) * a), mul_nonneg hn_pos.le (sub_nonneg.mpr hab)])
      rw [show ((K n).card : ℝ) = ((c + 1 - ⌊(n : ℝ) * a⌋ : ℤ) : ℝ) by
        change ((Finset.Icc ⌊(n : ℝ) * a⌋ c).card : ℝ) = _; rw [Int.card_Icc]
        exact_mod_cast Int.toNat_of_nonneg h0]
      have hcb_hi := (Int.cast_le.mpr (min_le_left ⌊(n : ℝ) * b⌋ ((n : ℤ) - 1))).trans
        (Int.floor_le ((n : ℝ) * b))
      push_cast; exact ⟨by linarith [Int.floor_le ((n : ℝ) * a)],
        by linarith [Int.sub_one_lt_floor ((n : ℝ) * a)]⟩
    have hcard_lim : Tendsto (fun n : ℕ ↦ ((K n).card : ℝ) / n) atTop (𝓝 (b - a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa using (tendsto_const_nhds (x := b - a)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
        (eventually_atTop.mpr ⟨1, fun n hn1 ↦ (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
          ((mul_comm _ _).trans_le (hwin hn1).1)⟩)
        (eventually_atTop.mpr ⟨1, fun n hn1 ↦ (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr <|
          by have h : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
             rw [add_mul, div_mul_cancel₀ _ h.ne', mul_comm (b - a)]; exact (hwin hn1).2⟩)
    have hrat := ((hRV.tendsto_map_tail_ratio hZ0 𝒜 (hΨ_meas.inter hΓ_meas) ⟨δ₀, hδ₀,
      Set.inter_subset_right.trans hΓ_sub⟩ hinter_front).comp tendsto_natCast_atTop_atTop).div
      ((hRV.tendsto_map_tail_ratio hZ0 𝒜 hΓ_meas ⟨δ₀, hδ₀, hΓ_sub⟩ hΓ_front).comp
        tendsto_natCast_atTop_atTop) hΓ_pos.ne'
    rw [← failureOverlapProb_def] at hrat
    refine tendsto_div_rareEvent_of_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
      ((hcard_lim.mul hrat).congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_natCast_atTop_atTop :
      Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually (isVaguelyRegularlyVarying_iff.mp hRV).2.1]
      with n hn1 hnorm_pos
    simp only [Pi.div_apply, Function.comp_apply]; rw [div_div_div_cancel_right₀ hnorm_pos.ne']
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (P[|rareEvent A Z n Γ 0]).real {ω | ∃ i ∈ J n, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ} -
      (((K n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • (Ψ ∩ Γ)}) /
        P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall
      fun _ ↦ norm_nonneg _) ?_ (tendsto_symmDiff_add_double_norm_zero h_indep h_ident hmean0 hRV
        hα hA_sum 𝒜 h𝒜 hΓ (c := 1) (M' := 1) (δ' := δ') zero_lt_one
        (lt_min (div_pos hδ₀ hCA_pos) (div_pos hδ₁ hCA_pos))))
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
      with n hn1 ⟨_, hB_pos, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let E_Ψ := {ω | ∃ i ∈ J n, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
    let E_Γ := {ω | ∃ j ∈ I₀ n, 𝒜 (Z j ω) ∈ (n : ℝ) • Γ}
    let E_int := {ω | ∃ i ∈ K n, 𝒜 (Z i ω) ∈ (n : ℝ) • (Ψ ∩ Γ)}
    let L₁ := Finset.Icc ⌈-(n : ℝ) * 1⌉ ⌊(n : ℝ) * 1⌋
    let D_n := ∑ i ∈ L₁, ∑ j ∈ L₁.erase i,
      P.real {ω | (n : ℝ) * δ' < ‖Z i ω‖ ∧ (n : ℝ) * δ' < ‖Z j ω‖}
    rw [cond_real_eq_inter_div (nullMeasurableSet_rareEvent h_ident hRV hα hA_sum hΓ_meas n 0)
        E_Ψ, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hB_pos]
    have hK_eq : K n = J n ∩ I₀ n := by
      ext i; simp only [K, J, I₀, Finset.mem_Icc, Finset.mem_inter, Finset.mem_Ico, le_min_iff]
      have ha0 : 0 ≤ ⌊(n : ℝ) * a⌋ := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le ha); omega
    have hJ_L₁ : J n ⊆ L₁ := fun i hi ↦ Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by
        have h1 : (0 : ℝ) ≤ i := by exact_mod_cast (Int.floor_nonneg.mpr
          (mul_nonneg hn_pos.le ha)).trans (Finset.mem_Icc.mp hi).1
        nlinarith), Int.le_floor.mpr (((Int.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans
        (Int.floor_le _)).trans (by nlinarith))⟩
    have hsmul_inter := Set.smul_set_inter₀ (s := Ψ) (t := Γ) hn_pos.ne'
    have hE_int_sub : E_int ⊆ E_Ψ ∩ E_Γ := fun _ ⟨i, hiK, hAi⟩ ↦
      ⟨⟨i, (Finset.mem_inter.mp (hK_eq ▸ hiK)).1, (hsmul_inter ▸ hAi).1⟩,
        ⟨i, (Finset.mem_inter.mp (hK_eq ▸ hiK)).2, (hsmul_inter ▸ hAi).2⟩⟩
    have hE_int_up : P.real (E_Ψ ∩ E_Γ) ≤ P.real E_int + D_n := (measureReal_mono (s₂ := E_int ∪
        ⋃ i ∈ J n, ⋃ j ∈ (I₀ n).erase i, {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ ∧ 𝒜 (Z j ω) ∈ (n : ℝ) • Γ})
      (by rintro ω ⟨⟨i, hiJ, hAi⟩, ⟨j, hjI, hAj⟩⟩; by_cases hij : i = j
          · subst hij; exact Or.inl ⟨i, hK_eq ▸ Finset.mem_inter.mpr ⟨hiJ, hjI⟩,
              hsmul_inter ▸ ⟨hAi, hAj⟩⟩
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hiJ, Set.mem_iUnion₂.mpr
              ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hjI⟩, hAi, hAj⟩⟩))
        (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
      (((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        measureReal_biUnion_finset_le _ _)).trans (double_sum_norm_gt_mono (P := P) (Z := Z)
          (δ' := δ') hJ_L₁ (ico_subset_icc_mul le_rfl)
          (E₁ := fun i ↦ {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ})
          (E₂ := fun j ↦ {ω | 𝒜 (Z j ω) ∈ (n : ℝ) • Γ})
          (fun _ _ _ ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_right _ _) hΨ_sub hn1)
          (fun _ _ _ ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_left _ _) hΓ_sub hn1)))))
    let hm_inter := 𝒜.continuous.measurable (measurableSet_nat_smul n (hΨ_meas.inter hΓ_meas))
    let F_int : ℤ → Set Ω := fun i ↦ {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • (Ψ ∩ Γ)}
    have hsum_F : ∑ i ∈ K n, P.real (F_int i) =
        ((K n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • (Ψ ∩ Γ)} :=
      (Finset.sum_congr rfl fun i _ ↦ (congrArg ENNReal.toReal
        ((h_ident i).measure_mem_eq hm_inter) : P.real (F_int i) = _)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
    have hE_int_eq : E_int = ⋃ i ∈ K n, F_int i := by ext ω; simp [E_int, F_int]
    have hbonf := hE_int_eq ▸ hsum_F ▸ measureReal_biUnion_finset_le (μ := P) (K n) F_int
    have hIE := hsum_F ▸ hE_int_eq ▸ sum_measureReal_le_biUnion_add_pairs (K n) (F := F_int)
      fun i _ ↦ (h_ident i).aemeasurable_fst.nullMeasurable hm_inter
    have hpairs := double_sum_norm_gt_mono (P := P) (Z := Z) (δ' := δ')
      (hK_eq ▸ Finset.inter_subset_left.trans hJ_L₁)
      (hK_eq ▸ Finset.inter_subset_left.trans hJ_L₁) (E₁ := F_int) (E₂ := F_int)
      (fun _ _ _ ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_left _ _)
        (Set.inter_subset_right.trans hΓ_sub) hn1)
      fun _ _ _ ↦ norm_gt_of_mem_nat_smul 𝒜_clm (min_le_left _ _)
        (Set.inter_subset_right.trans hΓ_sub) hn1
    exact (div_le_div_of_nonneg_right ((abs_sub_le (P.real (E_Ψ ∩ rareEvent A Z n Γ 0))
      (P.real (E_Ψ ∩ E_Γ)) (((K n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • (Ψ ∩ Γ)})).trans
      (add_le_add (abs_measureReal_inter_sub_le E_Ψ (rareEvent A Z n Γ 0) E_Γ)
        (abs_sub_le_iff.mpr ⟨by linarith,
          by linarith [measureReal_mono hE_int_sub (measure_ne_top P _)]⟩ :
          |P.real (E_Ψ ∩ E_Γ) - ((K n).card : ℝ) *
            P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • (Ψ ∩ Γ)}| ≤ D_n)))
      hB_pos.le).trans_eq (by rw [add_div, one_mul])
  exact (hdiff_zero.add hmain_lim).congr (fun n ↦ sub_add_cancel _ _) |>.trans (by rw [zero_add])

/-- Conditional jump-time distribution on $[a, b] \subseteq [0, 1]$ given $B_0(n, \Gamma)$. -/
theorem tendsto_cond_jump_time_interval
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun n : ℕ ↦ (P[|rareEvent A Z n Γ 0]).real
        {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * a⌋ ⌊(n : ℝ) * b⌋, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ})
      atTop (𝓝 (b - a)) := by
  obtain ⟨hΓ_meas, hΓ_bdd, _, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  simpa [failureOverlapProb_self hΓ] using tendsto_cond_jump_location_uniform h_indep h_ident
    hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ ha hab hb hΓ_meas hΓ_bdd hΓ_front

end PointProcessConvergence

/-! ### 5. Matrix-Coefficient Specialization and Concrete Two-Dimensional Witness -/
/-- Matrix-coefficient specialization of conditional point-process convergence. -/
theorem tendsto_cond_rescaledPointProcess_matrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {M : ℤ → Matrix (Fin d) (Fin d) ℝ} (hM_sum : Summable fun i : ℤ ↦ ‖matrixCoeffs M i‖)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      totalCoeff (matrixCoeffs M))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    (∀ᶠ n : ℕ in atTop, P (rareEvent (matrixCoeffs M) Z n Γ 0) ≠ 0 ∧ IsProbabilityMeasure
      ((P[|rareEvent (matrixCoeffs M) Z n Γ 0]).map (rescaledPointProcess
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize (⟨(P[|rareEvent (matrixCoeffs M) Z n Γ 0]).map
        (rescaledPointProcess (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n),
      inferInstance⟩ : FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))))
      atTop (𝓝 (singleJumpPointProcessLaw ν 𝒜 hΓ)) :=
  tendsto_cond_rescaledPointProcess h_indep h_ident hmean0 hRV hα hM_sum 𝒜 h𝒜 hΓ

/-- Concrete two-sided symmetric Pareto witness instantiation in dimension $d = 2$. -/
theorem tendsto_cond_rescaledPointProcess_witness {α : ℝ} (hα : 1 < α) :
    (∀ᶠ n : ℕ in atTop,
      witnessMeasure (rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0) ≠ 0 ∧
      IsProbabilityMeasure
        ((witnessMeasure[|rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0]).map
          (rescaledPointProcess (witnessTotalEquiv :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (witnessNoise α) n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize
      (⟨(witnessMeasure[|rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0]).map
          (rescaledPointProcess (witnessTotalEquiv :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (witnessNoise α) n),
        inferInstance⟩ : FiniteMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace 2))))
      atTop (𝓝 (singleJumpPointProcessLaw (symmetricParetoTailMeasure 2 α)
        witnessTotalEquiv (isFailureSet_witnessGamma hα))) ∧
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ 1 → Tendsto (fun n : ℕ ↦
        (witnessMeasure[|rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0]).real
          {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * a⌋ ⌊(n : ℝ) * b⌋,
            witnessTotalEquiv (witnessNoise α i ω) ∈ (n : ℝ) • witnessGamma})
      atTop (𝓝 (b - a)) :=
  let hj := witness_joint_hypotheses hα
  let hpp := tendsto_cond_rescaledPointProcess hj.1 hj.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hα
    hj.2.2.2.2.2.2.1 witnessTotalEquiv hj.2.2.2.2.2.2.2.2.1 (isFailureSet_witnessGamma hα)
  ⟨hpp.1, hpp.2, fun _ _ ha hab hb ↦ tendsto_cond_jump_time_interval hj.1 hj.2.1 hj.2.2.2.1
    hj.2.2.2.2.1 hα hj.2.2.2.2.2.2.1 witnessTotalEquiv hj.2.2.2.2.2.2.2.2.1
    (isFailureSet_witnessGamma hα) ha hab hb⟩

end Papers.arxiv_2506_10256
end
