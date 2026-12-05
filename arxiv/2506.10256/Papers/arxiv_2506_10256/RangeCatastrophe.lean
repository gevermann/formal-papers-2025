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
public import Papers.arxiv_2506_10256.MaximalErgodic

import PaperLib.Probability.RegularVariation.SingleBigJump
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Consecutive-Window Range Catastrophe Equivalence and Fixed-Shift Persistence

Asymptotic symmetric-difference equivalence between consecutive-window persistence
$\bigcap_{0 \le j \le n \theta} B_j(n, \Gamma)$ and single-innovation overlap
$\{\exists i \in \{\lfloor n \theta \rfloor, \dots, n - 1\},\, \mathcal{A} Z_i \in n \Gamma\}$,
shift-covariant backward range identities, and fixed-lag conditional persistence
$P(B_j(n, \Gamma) \mid B_0(n, \Gamma)) \to 1$ (`arXiv:2506.10256v1`), proved under standard Lean
axioms.

## Main declarations

* `measureReal_symmDiff_range_rareEvent_shift_eq`, `tendsto_symmDiff_range_rareEvent_div`,
  `tendsto_symmDiff_range_partialSum_div`, `tendsto_symmDiff_neg_range_rareEvent_div`,
  `tendsto_cond_rareEvent_shift_one`.

## Source correspondence

Corresponds to Section 1 (`\label{e:first.stop}`), Section 2 (`\label{c:range}`,
`\label{e:almost.same.range}`), and Section 4 of
`ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`).

## Formalization notes

None.
-/

public section
noncomputable section
open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology
namespace Papers.arxiv_2506_10256

/-! ### 1. Tail-Measure Continuity and Probability Helpers -/

section Helpers

private lemma neZero_of_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {α : ℝ} (hRV : IsVaguelyRegularlyVarying Z P ν α) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩; subst hd
  obtain ⟨u, _, hupos⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (isVaguelyRegularlyVarying_iff.mp hRV).2.1).exists
  have hemp : {ω : Ω | u < ‖Z ω‖} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    change u < ‖Z ω‖ at hω; rw [Subsingleton.elim (Z ω) 0, norm_zero] at hω; linarith
  simp [hemp] at hupos

private lemma subset_compl_closedBall_preimage_cle {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    ∃ δ₁ > 0, 𝒜 ⁻¹' Ψ ⊆ (Metric.closedBall 0 δ₁)ᶜ := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  have hM : 0 < max ‖T‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨δ₀ / max ‖T‖ 1, div_pos hδ₀ hM, fun x hx hxb ↦ hΨ hx ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
  exact (T.le_opNorm x).trans ((mul_le_mul (le_max_left ‖T‖ 1) hxb (norm_nonneg x) hM.le).trans_eq
    (mul_div_cancel₀ δ₀ hM.ne'))

private lemma exists_inner_bdry_lt {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hΨ : Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hfront : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Ψ)) = 0) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (closure Ψ \ innerCthickening ε Ψ)) < r := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := subset_compl_closedBall_preimage_cle 𝒜 ⟨(δ₀ - δ₀ / 2) / 2, by linarith,
    cthickening_subset_compl_closedBall hΨ (half_pos hδ₀).le (half_lt_self hδ₀)⟩
  let F : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun ε ↦ closure Ψ \ innerCthickening ε Ψ
  have hm := tendsto_measure_biInter_gt (μ := tailMeasureEuclidean ν) (s := fun ε ↦ 𝒜 ⁻¹' F ε)
    (a := 0) (fun ε _ ↦ (𝒜.continuous.measurable (isClosed_closure.measurableSet.diff
      (isOpen_innerCthickening ε Ψ).measurableSet)).nullMeasurableSet)
    (fun _ _ _ hij ↦ Set.preimage_mono (sdiff_le_sdiff_left (innerCthickening_anti hij Ψ)))
    ⟨1, zero_lt_one, ((measure_mono ((Set.preimage_mono (sdiff_subset.trans
      (Metric.closure_subset_cthickening (δ₀ / 2) Ψ))).trans
        (hsub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)))).trans_lt
      (tailMeasureEuclidean_compl_ball_lt_top ν hδ₁)).ne⟩
  have h1 : (⋂ ε > (0 : ℝ), F ε) = frontier Ψ := by
    ext x; simp only [F, Set.mem_iInter, Set.mem_sdiff, frontier]
    rw [← iUnion_innerCthickening_eq_interior Ψ, Set.mem_iUnion₂]
    exact ⟨fun h ↦ ⟨(h 1 zero_lt_one).1, fun ⟨ε, hε, hx⟩ ↦ (h ε hε).2 hx⟩,
      fun ⟨hcl, hint⟩ ε hε ↦ ⟨hcl, fun hx ↦ hint ⟨ε, hε, hx⟩⟩⟩
  have hfr : (⋂ ε > (0 : ℝ), 𝒜 ⁻¹' F ε) = frontier (𝒜 ⁻¹' Ψ) := by
    rw [← Set.preimage_iInter₂, h1]; exact 𝒜.toHomeomorph.preimage_frontier Ψ
  rw [hfr, hfront] at hm
  have hlim := (ENNReal.tendsto_toReal (by simp)).comp hm; rw [ENNReal.toReal_zero] at hlim
  obtain ⟨ε, hlt, hpos⟩ := ((hlim.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hlt⟩

private lemma eventually_single_tail_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hZ₀ : AEMeasurable Z₀ P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z₀ P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    ∀ᶠ n : ℕ in atTop, 0 < P.real {ω | 𝒜 (Z₀ ω) ∈ (n : ℝ) • Γ} := by
  obtain ⟨hΓ_meas, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (isVaguelyRegularlyVarying_iff.mp hRV).2.1,
    ((hRV.tendsto_map_tail_ratio hZ₀ 𝒜 hΓ_meas hΓ_bdd hΓ_front).comp hnat).eventually
      (lt_mem_nhds hΓ_pos)] with n hnorm hrat
  exact (div_pos_iff_of_pos_right hnorm).mp hrat

private lemma measureReal_le_add_of_ae_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {B U₁ U₂ : Set Ω} {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω)
    (hsub : ∀ ω, ω ∈ B → p ω → ω ∈ U₁ ∪ U₂) : P.real B ≤ P.real U₁ + P.real U₂ := by
  classical
  have hle : P B ≤ P (U₁ ∪ U₂) + P ({ω | p ω}ᶜ) := (measure_mono fun ω hω ↦
    if h : p ω then Or.inl (hsub ω hω h) else Or.inr h).trans (measure_union_le _ _)
  rw [mem_ae_iff.mp hp, add_zero] at hle
  simpa only [measureReal_def, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    using ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      (hle.trans (measure_union_le U₁ U₂))

private lemma measureReal_preimage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (i : ℤ) :
    P.real {ω | Z i ω ∈ S} = P.real {ω | Z 0 ω ∈ S} := by
  simp only [measureReal_def]; congr 1; exact (h_ident i).measure_mem_eq hS

end Helpers

/-! ### 2. Punctured Multi-Window Independence and Shift-Covariant Range Identity -/

section RangeShiftAndPunctured

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
include hA_sum h_indep h_ident hRV hα

private lemma indepFun_punctured_windowWeight_tuple (n : ℕ) (i : ℤ) (J : Finset ℤ) :
    (fun ω (j : J) ↦ ∑' l : ℤ, if l = i then 0 else windowWeight A n (l - j.val) (Z l ω))
      ⟂ᵢ[P] Z i := by
  let S : Set ℤ := ({i} : Set ℤ)ᶜ; let T : Set ℤ := {i}
  have hmZ : ∀ l : ℤ, AEMeasurable (Z l) P := fun l ↦ (h_ident l).aemeasurable_fst
  let Z_mk : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun l ↦ (hmZ l).mk (Z l)
  let f : Ω → (S → EuclideanSpace ℝ (Fin d)) := fun ω l ↦ Z_mk l.val ω
  have hf_m : Measurable f := measurable_pi_iff.mpr fun l ↦ (hmZ l.val).measurable_mk
  have hfg : f ⟂ᵢ[P] (fun ω (l : T) ↦ Z_mk l.val ω) := (h_indep.congr fun l ↦
    (hmZ l).ae_eq_mk).indepFun_set S T (Set.disjoint_singleton_right.mpr fun h ↦ h rfl)
      fun l ↦ (hmZ l).measurable_mk
  let QS := P.map f
  let _ : IsProbabilityMeasure QS := (Measure.isProbabilityMeasure_map_iff hf_m.aemeasurable).mpr
    inferInstance
  let Y : ℤ → (S → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun l z ↦ if h : l ≠ i then z ⟨l, h⟩ else z ⟨i + 1, by simp [S]⟩
  have hY_m : ∀ l : ℤ, Measurable (Y l) := fun l ↦ by
    dsimp [Y]; split_ifs <;> exact measurable_pi_apply _
  have hY_map : ∀ l : ℤ, QS.map (Y l) = P.map (Z 0) := fun l ↦ by
    let idx : ℤ := if l = i then i + 1 else l
    rw [Measure.map_map (hY_m l) hf_m, show Y l ∘ f = Z_mk idx from funext fun _ ↦ by
      by_cases h : l = i <;> simp [Y, f, idx, h]]
    exact (Measure.map_congr (hmZ idx).ae_eq_mk.symm).trans (h_ident idx).map_eq
  have hY_id : ∀ l : ℤ, IdentDistrib (Y l) (Y 0) QS QS := fun l ↦
    ⟨(hY_m l).aemeasurable, (hY_m 0).aemeasurable, (hY_map l).trans (hY_map 0).symm⟩
  let W : J → ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun j l ↦ if l = i then 0 else windowWeight A n (l - j.val)
  have hW_sum : ∀ j : J, Summable fun l : ℤ ↦ ‖W j l‖ := fun j ↦
    ((Equiv.subRight j.val).summable_iff.mpr (summable_norm_windowWeight hA_sum n)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun l ↦ by dsimp only [W, Equiv.subRight_apply]; split_ifs <;> simp
  have hae : ((fun z (j : J) ↦ ∑' l : ℤ, W j l (Y l z)) ∘ f) =ᵐ[P] fun ω (j : J) ↦
      ∑' l : ℤ, if l = i then 0 else windowWeight A n (l - j.val) (Z l ω) := by
    filter_upwards [ae_all_iff.mpr fun l ↦ (hmZ l).ae_eq_mk] with ω hω
    refine funext fun (j : J) ↦ tsum_congr fun l ↦ ?_
    by_cases h : l = i <;> [simp [W, h]; (simp [W, Y, f, h, hω l]; rfl)]
  exact (hfg.comp₀ hf_m.aemeasurable (measurable_pi_iff.mpr fun (l : T) ↦
      (hmZ l.val).measurable_mk).aemeasurable
    (aemeasurable_pi_iff.mpr fun j ↦ (ae_summable_and_integrable_tsum_op (hW_sum j) hY_id
      ((IdentDistrib.integrable_iff ⟨(hY_m 0).aemeasurable, hmZ 0, hY_map 0⟩).mpr
        (integrable_innovation h_ident hRV hα 0))).2.2.1.aemeasurable)
    (measurable_pi_apply (⟨i, rfl⟩ : T)).aemeasurable).congr hae (hmZ i).ae_eq_mk.symm

private lemma measureReal_exists_not_mem_smul_inter_inner_le
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    {n : ℕ} (hn1 : 1 ≤ n) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (J : Finset ℤ) (i : ℤ)
    (hop : ∀ j ∈ J, ‖(𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      windowWeight A n (i - j)‖ ≤ τ * (ε / 2)) :
    P.real {ω | (∃ j ∈ J, partialSum A Z n j ω ∉ (n : ℝ) • Γ) ∧
        𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ} ≤
      (P.real {ω | ∃ j ∈ J, (n : ℝ) * (ε / 4) < ‖partialSum A Z n j ω‖} +
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}) *
          P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} := by
  let _ : NeZero d := neZero_of_rv hRV
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hB_pos : 0 < coeffAbsSum A := coeffAbsSum_pos hA_sum 𝒜 h𝒜
  let 𝒜_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  let R_ij : ℤ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun j ω ↦ ∑' l : ℤ, if l = i then 0 else windowWeight A n (l - j) (Z l ω)
  have hm_norm : ∀ c : ℝ,
      P.real {ω | (n : ℝ) * c < ‖Z 0 ω‖} = P.real {ω | (n : ℝ) * c < ‖Z i ω‖} := fun c ↦
    (measureReal_preimage_eq h_ident (S := {v | (n : ℝ) * c < ‖v‖})
      (isOpen_lt continuous_const continuous_norm).measurableSet i).symm
  have hae_fub : ∀ᵐ ω ∂P, ∀ j : ℤ,
      partialSum A Z n j ω = windowWeight A n (i - j) (Z i ω) + R_ij j ω :=
    ae_all_iff.mpr fun j ↦ by
      filter_upwards [partialSum_ae_eq_tsum_windowWeight hA_sum h_ident hRV hα n j,
        (ae_summable_and_integrable_tsum_op ((Equiv.subRight j).summable_iff.mpr
          (summable_norm_windowWeight hA_sum n)) h_ident
          (integrable_innovation h_ident hRV hα 0)).2.1] with ω hS hsum
      have hsub := (hsum.hasSum.sub (hasSum_ite_eq i (windowWeight A n (i - j) (Z i ω)))).tsum_eq
      simp only [Equiv.subRight_apply] at hsub
      rw [show (fun l ↦ windowWeight A n (l - j) (Z l ω) -
            if l = i then windowWeight A n (i - j) (Z i ω) else 0) = fun l ↦
          if l = i then 0 else windowWeight A n (l - j) (Z l ω) from
        funext fun l ↦ by by_cases h : l = i <;> simp [h]] at hsub
      dsimp only [R_ij]; rw [hsub, hS, add_sub_cancel]
  have hsplit : P.real {ω | (∃ j ∈ J, partialSum A Z n j ω ∉ (n : ℝ) • Γ) ∧
        𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ} ≤
      P.real ({ω | ∃ j ∈ J, (n : ℝ) * (ε / 2) < ‖R_ij j ω‖} ∩
          {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} := by
    rw [hm_norm]
    refine measureReal_le_add_of_ae_subset hae_fub fun ω ⟨⟨j, hjJ, hnotΓ⟩, hin⟩ hω_eq ↦ ?_
    have hAΓ := Set.smul_set_mono (innerCthickening_subset ε Γ) hin
    rw [smul_innerCthickening hn_pos ε Γ] at hin
    by_cases hR : (n : ℝ) * (ε / 2) < ‖R_ij j ω‖; · exact Or.inl ⟨⟨j, hjJ, hR⟩, hAΓ⟩
    have hgt : (n : ℝ) * ε < ‖(windowWeight A n (i - j) - 𝒜_clm) (Z i ω) + R_ij j ω‖ := by
      by_contra hle; push Not at hle
      exact hnotΓ ((show 𝒜 (Z i ω) + ((windowWeight A n (i - j) - 𝒜_clm) (Z i ω) + R_ij j ω) =
        partialSum A Z n j ω by rw [hω_eq j, sub_apply]; dsimp [𝒜_clm]; abel) ▸
          add_mem_of_mem_innerCthickening hin hle)
    have htri := norm_add_le ((windowWeight A n (i - j) - 𝒜_clm) (Z i ω)) (R_ij j ω)
    have hlt : (n : ℝ) * (ε / 2) < ‖(𝒜_clm - windowWeight A n (i - j)) (Z i ω)‖ := by
      rw [show (𝒜_clm - windowWeight A n (i - j)) (Z i ω) =
        -((windowWeight A n (i - j) - 𝒜_clm) (Z i ω)) by simp [sub_apply], norm_neg]
      linarith [not_lt.mp hR]
    have hop_le := hlt.trans_le (((𝒜_clm - windowWeight A n (i - j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hop j hjJ) (norm_nonneg _)))
    exact Or.inr ((mul_inv_lt_iff₀ hτ).mpr (by nlinarith [hε]))
  let U_J : Set (J → EuclideanSpace ℝ (Fin d)) :=
    ⋃ j : J, (fun q : J → _ ↦ q j) ⁻¹' {v | (n : ℝ) * (ε / 2) < ‖v‖}
  have hm_Γ := 𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)
  have hfactor : P.real ({ω | ∃ j ∈ J, (n : ℝ) * (ε / 2) < ‖R_ij j ω‖} ∩
        {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) = P.real {ω | ∃ j ∈ J, (n : ℝ) * (ε / 2) < ‖R_ij j ω‖} *
        P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} := by
    have hind := (indepFun_punctured_windowWeight_tuple hA_sum h_indep h_ident hRV hα n i J)
      |>.measure_inter_preimage_eq_mul U_J (𝒜 ⁻¹' ((n : ℝ) • Γ)) (MeasurableSet.iUnion fun j ↦
        (isOpen_lt continuous_const continuous_norm).measurableSet.preimage (measurable_pi_apply j))
      hm_Γ
    rw [show {ω | ∃ j ∈ J, (n : ℝ) * (ε / 2) < ‖R_ij j ω‖} =
        (fun ω (j : J) ↦ R_ij j.val ω) ⁻¹' U_J from by ext ω; simp [U_J]]
    change P.real ((fun ω (j : J) ↦ R_ij j.val ω) ⁻¹' U_J ∩ Z i ⁻¹' (𝒜 ⁻¹' ((n : ℝ) • Γ))) = _
    rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact congrArg (_ * ·) (measureReal_preimage_eq h_ident hm_Γ i)
  have hR_le : P.real {ω | ∃ j ∈ J, (n : ℝ) * (ε / 2) < ‖R_ij j ω‖} ≤
      P.real {ω | ∃ j ∈ J, (n : ℝ) * (ε / 4) < ‖partialSum A Z n j ω‖} +
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖} := by
    rw [hm_norm]; refine measureReal_le_add_of_ae_subset hae_fub fun ω ⟨j, hjJ, hR_gt⟩ hω_eq ↦ ?_
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
    have hw : ‖windowWeight A n (i - j) (Z i ω)‖ ≤ (n : ℝ) * (ε / 4) :=
      (((windowWeight A n (i - j)).le_opNorm _).trans (mul_le_mul
        (norm_windowWeight_le hA_sum n (i - j)) hnot.2 (norm_nonneg _) hB_pos.le)).trans_eq
        (by field_simp [hB_pos.ne'])
    have hnot_j : ‖partialSum A Z n j ω‖ ≤ (n : ℝ) * (ε / 4) := not_lt.mp fun h ↦ hnot.1 j ⟨hjJ, h⟩
    rw [show R_ij j ω = partialSum A Z n j ω - windowWeight A n (i - j) (Z i ω) by
      rw [hω_eq j, add_sub_cancel_left]] at hR_gt
    linarith [norm_sub_le (partialSum A Z n j ω) (windowWeight A n (i - j) (Z i ω))]
  rw [hfactor] at hsplit
  exact hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hR_le measureReal_nonneg) le_rfl)

/-- Shift invariance of the symmetric-difference probability between the consecutive-window
intersection $\bigcap_{j = m}^{m + k} B_j(n, \Gamma)$ and the shifted innovation union
$\{\exists i \in \{m + k, \dots, m + n - 1\},\, \mathcal{A} Z_i \in n \Gamma\}$. -/
theorem measureReal_symmDiff_range_rareEvent_shift_eq
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : MeasurableSet Γ) (n : ℕ) (m : ℤ) (k : ℕ) :
    P.real (symmDiff (⋂ j ∈ Finset.Icc m (m + (k : ℤ)), rareEvent A Z n Γ j)
        {ω | ∃ i ∈ Finset.Ico (m + (k : ℤ)) (m + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) =
      P.real (symmDiff (⋂ j ∈ Finset.Icc (0 : ℤ) (k : ℤ), rareEvent A Z n Γ j)
        {ω | ∃ i ∈ Finset.Ico (k : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) := by
  let J₀ : Finset ℤ := Finset.Icc (0 : ℤ) (k : ℤ); let S₀ : Finset ℤ := Finset.Ico (k : ℤ) (n : ℤ)
  let β := (J₀ → EuclideanSpace ℝ (Fin d)) × (S₀ → EuclideanSpace ℝ (Fin d))
  let Φ : (ℤ → EuclideanSpace ℝ (Fin d)) → β :=
    fun z ↦ (fun j : J₀ ↦ seqPartialSum A n j.val z, fun i : S₀ ↦ 𝒜 (z i.val))
  let f : Ω → β := fun ω ↦
    (fun j : J₀ ↦ partialSum A Z n (j.val + m) ω, fun i : S₀ ↦ 𝒜 (Z (i.val + m) ω))
  let g : Ω → β := fun ω ↦ (fun j : J₀ ↦ partialSum A Z n j.val ω, fun i : S₀ ↦ 𝒜 (Z i.val ω))
  have hmS : ∀ (F : ℤ → Ω → EuclideanSpace ℝ (Fin d)), (∀ idx, AEMeasurable (F idx) P) →
      AEMeasurable (fun ω (i : S₀) ↦ 𝒜 (F i.val ω)) P := fun _ hF ↦
    aemeasurable_pi_iff.mpr fun (i : S₀) ↦ 𝒜.continuous.measurable.comp_aemeasurable (hF i.val)
  have hid := identDistrib_comp_reindexed_seq h_indep h_ident (Equiv.addRight m) Φ
    ((aemeasurable_pi_iff.mpr fun (j : J₀) ↦ aemeasurable_seqPartialSum hA_sum h_indep h_ident
      hRV hα n j.val).prodMk (aemeasurable_pi_iff.mpr fun (i : S₀) ↦
        (𝒜.continuous.comp (continuous_apply i.val)).measurable.aemeasurable))
    ((aemeasurable_pi_iff.mpr fun (j : J₀) ↦ aemeasurable_partialSum hA_sum h_ident hRV hα n
      (j.val + m)).prodMk (hmS _ fun i ↦ (h_ident (i + m)).aemeasurable_fst))
    ((aemeasurable_pi_iff.mpr fun (j : J₀) ↦ aemeasurable_partialSum hA_sum h_ident hRV hα n
      j.val).prodMk (hmS _ fun i ↦ (h_ident i).aemeasurable_fst))
    (fun ω ↦ Prod.ext (funext fun j ↦ by
      dsimp only [f, Φ]; rw [partialSum_add_shift A Z n j.val m ω,
        partialSum_eq_seqPartialSum A (shiftedNoise Z m) n j.val ω]
      simp only [shiftedNoise_apply]; rfl) rfl)
    (fun ω ↦ Prod.ext (funext fun j ↦ partialSum_eq_seqPartialSum A Z n j.val ω) rfl)
  have hm_smul := measurableSet_nat_smul n hΓ
  let T : Set β := symmDiff (⋂ j : J₀, (fun p : β ↦ p.1 j) ⁻¹' ((n : ℝ) • Γ))
    (⋃ i : S₀, (fun p : β ↦ p.2 i) ⁻¹' ((n : ℝ) • Γ))
  have hpre_f : f ⁻¹' T = symmDiff (⋂ j ∈ Finset.Icc m (m + (k : ℤ)), rareEvent A Z n Γ j)
      {ω | ∃ i ∈ Finset.Ico (m + (k : ℤ)) (m + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} := by
    change symmDiff (f ⁻¹' ⋂ j : J₀, _) (f ⁻¹' ⋃ i : S₀, _) = _; congr 1 <;> ext ω
    · simp only [Set.mem_preimage, Set.mem_iInter, Subtype.forall, J₀, Finset.mem_Icc,
        mem_rareEvent_iff, f]
      exact ⟨fun h j _ ↦ by simpa [sub_add_cancel] using h (j - m) (by omega),
        fun h j _ ↦ h (j + m) (by omega)⟩
    · simp only [Set.mem_preimage, Set.mem_iUnion, Subtype.exists, S₀, Finset.mem_Ico,
        Set.mem_ofPred_eq, f]
      exact ⟨fun ⟨i, _, hA⟩ ↦ ⟨i + m, by omega, hA⟩,
        fun ⟨i, _, hA⟩ ↦ ⟨i - m, by omega, by simpa [sub_add_cancel] using hA⟩⟩
  have hpre_g : g ⁻¹' T = symmDiff (⋂ j ∈ Finset.Icc (0 : ℤ) (k : ℤ), rareEvent A Z n Γ j)
      {ω | ∃ i ∈ Finset.Ico (k : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} := by
    change symmDiff (g ⁻¹' ⋂ j : J₀, _) (g ⁻¹' ⋃ i : S₀, _) = _
    congr 1 <;> ext ω <;> simp [J₀, S₀, mem_rareEvent_iff, g]
  rw [← hpre_f, ← hpre_g, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (hid.measure_mem_eq ((MeasurableSet.iInter fun j ↦
    hm_smul.preimage ((measurable_pi_apply j).comp measurable_fst)).symmDiff
    (MeasurableSet.iUnion fun i ↦ hm_smul.preimage ((measurable_pi_apply i).comp measurable_snd))))

end RangeShiftAndPunctured

/-! ### 3. Consecutive-Window Range Catastrophe Equivalence and Fixed-Shift Persistence -/

section RangeCatastrophe

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
  (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A)
include h_indep h_ident hmean0 hRV hα hA_sum h𝒜

private lemma tendsto_range_sdiff_exists_jump_div
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun n : ℕ ↦
      P.real ((⋂ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, rareEvent A Z n Γ j) \
        {ω | ∃ i ∈ Finset.Ico ⌊(n : ℝ) * θ⌋ (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  obtain ⟨hΓ_meas, hΓ_bdd, _, _⟩ := isFailureSet_iff.mp hΓ
  obtain ⟨δ₁, hδ₁, hpre_bdd⟩ := subset_compl_closedBall_preimage_cle 𝒜 hΓ_bdd
  have hsymm :=
    tendsto_symmDiff_rareEvent_exists_jump_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
  have hdbl := (tendsto_sum_double_norm_gt_div_rareEvent_zero h_indep h_ident hmean0 hRV hα hA_sum
    𝒜 h𝒜 hΓ (show (0 : ℝ) < 2 by norm_num) hδ₁).mul
    (tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ)
  rw [zero_mul] at hdbl
  have htot := (hsymm.add hsymm).add hdbl; rw [add_zero, add_zero] at htot
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ htot
  filter_upwards [eventually_ge_atTop 1,
    eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
    with n hn1 ⟨_, hB0_pos, _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  let k_n : ℤ := ⌊(n : ℝ) * θ⌋
  have hk_nn : 0 ≤ k_n := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le hθ0)
  let G₀ : Set Ω := {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
  let G_k : Set Ω := {ω | ∃ i ∈ Finset.Ico k_n (k_n + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
  let L_fin : Finset ℤ := Finset.Icc ⌈-(n : ℝ) * 2⌉ ⌊(n : ℝ) * 2⌋
  have hL_eq : L_fin = Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ)) := by
    dsimp [L_fin]; rw [show -(n : ℝ) * 2 = ((-2 * (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast, show (n : ℝ) * 2 = ((2 * (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  have hnorm_gt : ∀ i : ℤ, ∀ ω : Ω, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ → (n : ℝ) * δ₁ < ‖Z i ω‖ :=
    fun i ω ⟨y, hyΓ, hyn⟩ ↦ by
      have hgt : δ₁ < ‖𝒜.symm y‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hpre_bdd (by simpa using hyΓ)
      have hz : Z i ω = (n : ℝ) • 𝒜.symm y :=
        𝒜.injective (by rw [← hyn, map_smul, 𝒜.apply_symm_apply])
      rw [hz, norm_smul, Real.norm_of_nonneg hn_pos.le]; exact mul_lt_mul_of_pos_left hgt hn_pos
  have hcov : (⋂ j ∈ Finset.Icc (0 : ℤ) k_n, rareEvent A Z n Γ j) \
        {ω | ∃ i ∈ Finset.Ico k_n (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ⊆
      symmDiff (rareEvent A Z n Γ 0) G₀ ∪ symmDiff (rareEvent A Z n Γ k_n) G_k ∪
        ⋃ i₁ ∈ L_fin, ⋃ i₂ ∈ L_fin.erase i₁,
          {ω | (n : ℝ) * δ₁ < ‖Z i₁ ω‖ ∧ (n : ℝ) * δ₁ < ‖Z i₂ ω‖} := fun ω ⟨hInter, hnotF⟩ ↦ by
    have hB0 := Set.mem_iInter₂.mp hInter 0 (Finset.mem_Icc.mpr ⟨le_rfl, hk_nn⟩)
    have hBk := Set.mem_iInter₂.mp hInter k_n (Finset.mem_Icc.mpr ⟨hk_nn, le_rfl⟩)
    by_cases hG0 : ω ∈ G₀; swap; · exact Or.inl (Or.inl (Or.inl ⟨hB0, hG0⟩))
    by_cases hGk : ω ∈ G_k; swap; · exact Or.inl (Or.inr (Or.inl ⟨hBk, hGk⟩))
    obtain ⟨i₁, hi₁, hAi₁⟩ := hG0; obtain ⟨i₂, hi₂, hAi₂⟩ := hGk; rw [Finset.mem_Ico] at hi₁ hi₂
    have hi₁_lt_k : i₁ < k_n := by
      by_contra hge; push Not at hge; exact hnotF ⟨i₁, Finset.mem_Ico.mpr ⟨hge, hi₁.2⟩, hAi₁⟩
    have hk_lt : k_n < (n : ℤ) := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_natCast]
      exact (Int.floor_le ((n : ℝ) * θ)).trans_lt (by nlinarith)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i₁, by rw [hL_eq, Finset.mem_Icc]; omega,
      Set.mem_iUnion₂.mpr ⟨i₂, Finset.mem_erase.mpr ⟨by omega,
        by rw [hL_eq, Finset.mem_Icc]; omega⟩, hnorm_gt i₁ ω hAi₁, hnorm_gt i₂ ω hAi₂⟩⟩)
  have hmeas_sum := (measureReal_mono hcov (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      ((measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _))))
  rw [measureReal_symmDiff_rareEvent_shift_eq hA_sum h_indep h_ident hRV hα 𝒜 hΓ_meas n k_n]
    at hmeas_sum
  refine (div_le_div_of_nonneg_right hmeas_sum (by positivity)).trans_eq ?_
  rw [add_div, add_div]; congr 1; exact (div_mul_div_cancel₀ hB0_pos.ne').symm

private lemma tendsto_exists_jump_sdiff_range_div
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    Tendsto (fun n : ℕ ↦
      P.real ({ω | ∃ i ∈ Finset.Ico ⌊(n : ℝ) * θ⌋ (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} \
        (⋂ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, rareEvent A Z n Γ j)) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  classical
  let _ : NeZero d := neZero_of_rv hRV; have hZ0 := (h_ident 0).aemeasurable_snd
  obtain ⟨hΓ_meas, ⟨δ₀, hδ₀, hΓ_sub⟩, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  let cΓ : ℝ := (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ); have hcΓ : cΓ ≠ 0 := hΓ_pos.ne'
  let p : ℕ → ℝ := fun n ↦ P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}
  let D_seq : ℕ → ℝ := fun n ↦ (n : ℝ) * p n
  let I_seq : ℕ → Finset ℤ := fun n ↦ Finset.Ico ⌊(n : ℝ) * θ⌋ (n : ℤ)
  let J_seq : ℕ → Finset ℤ := fun n ↦ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋
  let r_not : ℕ → ℝ := fun n ↦ ∑ i ∈ I_seq n,
    P.real {ω | (∃ j ∈ J_seq n, partialSum A Z n j ω ∉ (n : ℝ) • Γ) ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
  have hr_lim : Tendsto (fun n ↦ r_not n / D_seq n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨ε, hε_pos, hε_bdry⟩ :=
      exists_inner_bdry_lt ν 𝒜 hδ₀ hΓ_sub hΓ_front (show 0 < (η / 16) * cΓ by positivity)
    let S_bdry : Set (EuclideanSpace ℝ (Fin d)) := closure Γ \ innerCthickening ε Γ
    have hS_cl : IsClosed (𝒜 ⁻¹' S_bdry) :=
      (isClosed_closure.sdiff (isOpen_innerCthickening ε Γ)).preimage 𝒜.continuous
    have hS_bdd : ∃ r > 0, 𝒜 ⁻¹' S_bdry ⊆ (Metric.closedBall 0 r)ᶜ :=
      subset_compl_closedBall_preimage_cle 𝒜 ⟨δ₀ / 2, half_pos hδ₀, fun x hx hxb ↦
        closure_minimal (hΓ_sub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))
          Metric.isOpen_ball.isClosed_compl hx.1
          (Metric.closedBall_subset_ball (half_lt_self hδ₀) hxb)⟩
    have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    have hev_bdry := hnat.eventually
      (eventually_tail_ratio_le_closure_add hZ0 hRV hS_bdd (show 0 < (η / 16) * cΓ by positivity))
    have hden_lim := (hRV.tendsto_map_tail_ratio hZ0 𝒜 hΓ_meas ⟨δ₀, hδ₀, hΓ_sub⟩ hΓ_front).comp hnat
    let d_seq : ℕ → ℕ := Nat.sqrt
    have hd_top : Tendsto d_seq atTop atTop := tendsto_atTop.mpr fun K ↦
      (eventually_ge_atTop (K * K)).mono fun _ hn ↦ Nat.le_sqrt.mpr hn
    have hd_ratio : Tendsto (fun n : ℕ ↦ 2 * (d_seq n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (hnat.comp hd_top))
      filter_upwards [hd_top.eventually_ge_atTop 1] with n hdn
      have hd_pos : (0 : ℝ) < d_seq n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hdn)
      exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hd_pos hd_pos)
        (by exact_mod_cast Nat.sqrt_le n)).trans_eq
        (by dsimp only [Function.comp_apply]; field_simp [hd_pos.ne'])
    have hrem_lim : Tendsto (fun n : ℕ ↦
        P.real {ω | ∃ j ∈ J_seq n, (n : ℝ) * (ε / 4) < ‖partialSum A Z n j ω‖} +
          P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}) atTop (𝓝 0) := by
      have hZ_dec : Tendsto (fun n : ℕ ↦
          P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}) atTop (𝓝 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
          ((eventually_ge_atTop 1).mono fun _ hn ↦ le_mul_of_one_le_left measureReal_nonneg
            (Nat.one_le_cast.mpr hn))
          (hRV.tendsto_nat_mul_norm_tail_zero hZ0 hα (div_pos hε_pos
            (mul_pos (by positivity) (coeffAbsSum_pos hA_sum 𝒜 h𝒜))))
      simpa only [J_seq, add_zero] using (tendsto_exists_partialSum_norm_gt_zero hA_sum h_indep
        h_ident hmean0 hRV hα hθ0 (by positivity : 0 < ε / 4)).add hZ_dec
    let τ : ℝ := min 1 (η * cΓ / 32); have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
    have hnum_τ := ((isRegularlyVarying_norm_tail hZ0 hRV).tendsto_div_mul_right
      (inv_pos.mpr hτ_pos)).comp hnat
    rw [Real.inv_rpow hτ_pos.le, Real.rpow_neg hτ_pos.le, inv_inv] at hnum_τ
    have hτ_rat : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} / p n) atTop
        (𝓝 (τ ^ α / cΓ)) := (hnum_τ.div hden_lim hΓ_pos.ne').congr' (by
      filter_upwards [hnat.eventually (isVaguelyRegularlyVarying_iff.mp hRV).2.1,
        eventually_single_tail_pos hZ0 hRV 𝒜 hΓ] with n hnorm _
      exact div_div_div_cancel_right₀ hnorm.ne' _ _)
    have hτ_lt : τ ^ α / cΓ < η / 4 := by
      have hpow1 : τ ^ α ≤ τ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hτ_pos (min_le_left _ _) hα.le
      exact (div_le_div_of_nonneg_right (hpow1.trans (min_le_right _ _)) hΓ_pos.le).trans_lt
        (by field_simp [hcΓ]; linarith)
    filter_upwards [eventually_ge_atTop 1,
      hnat.eventually (isVaguelyRegularlyVarying_iff.mp hRV).2.1, hev_bdry,
      hden_lim.eventually (lt_mem_nhds (half_lt_self hΓ_pos)),
      hd_ratio.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)),
      hrem_lim.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)),
      hτ_rat.eventually (gt_mem_nhds hτ_lt),
      ((tendsto_tail_norm_A_zero hA_sum).comp hd_top).eventually
        (gt_mem_nhds (mul_pos hτ_pos (half_pos hε_pos)))]
      with n hn1 hnorm_pos hbdry_n hden_n hd_rat_n hrem_n hτ_n htail_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    dsimp only [Function.comp_apply] at hbdry_n hden_n htail_n
    have hp_pos : 0 < p n :=
      (div_pos_iff_of_pos_right hnorm_pos).mp ((half_pos hΓ_pos).trans hden_n)
    have hD_pos : 0 < D_seq n := mul_pos hn_pos hp_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hD_pos.le)]
    have hI_card_le : ((I_seq n).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card fun i hi ↦ by
        have hk0 : 0 ≤ ⌊(n : ℝ) * θ⌋ := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le hθ0)
        rw [Finset.mem_Ico] at hi ⊢; exact ⟨hk0.trans hi.1, hi.2⟩).trans_eq (by simp [Int.card_Ico])
    let f_in : ℤ → ℝ := fun i ↦ P.real {ω | (∃ j ∈ J_seq n,
      partialSum A Z n j ω ∉ (n : ℝ) • Γ) ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ}
    have hsplit_Γ : ∀ i ∈ I_seq n, P.real {ω | (∃ j ∈ J_seq n,
        partialSum A Z n j ω ∉ (n : ℝ) • Γ) ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ≤
          f_in i + P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} := fun i _ ↦ by
      rw [show P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} =
          P.real {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • S_bdry} from (measureReal_preimage_eq h_ident
            (𝒜.continuous.measurable (measurableSet_nat_smul n
              (isClosed_closure.sdiff (isOpen_innerCthickening ε Γ)).measurableSet)) i).symm]
      refine (measureReal_mono ?_ (measure_ne_top P _)).trans (measureReal_union_le _ _)
      intro ω ⟨hS, y, hyΓ, hy⟩
      exact if hin : 𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ then Or.inl ⟨hS, hin⟩ else
        Or.inr ⟨y, ⟨subset_closure hyΓ, fun hy_in ↦ hin ⟨y, hy_in, hy⟩⟩, hy⟩
    have hbdry_rat : P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / p n ≤ η / 4 := by
      rw [hS_cl.closure_eq, show {ω | Z 0 ω ∈ (n : ℝ) • (𝒜 ⁻¹' S_bdry)} =
          {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxn⟩ ↦ ⟨𝒜 x, hx, by rw [← map_smul, hxn]⟩,
          fun ⟨y, hy, hyn⟩ ↦ ⟨𝒜.symm y, by simpa using hy,
            𝒜.injective (by rw [← hyn, map_smul, 𝒜.apply_symm_apply])⟩⟩] at hbdry_n
      rw [(div_div_div_cancel_right₀ hnorm_pos.ne' _ _).symm]
      calc (P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / P.real {ω | (n : ℝ) < ‖Z 0 ω‖}) /
              (p n / P.real {ω | (n : ℝ) < ‖Z 0 ω‖})
          ≤ ((η / 8) * cΓ) / (cΓ / 2) :=
            div_le_div₀ (by positivity) (by linarith) (half_pos hΓ_pos) hden_n.le
        _ = η / 4 := by field_simp [hcΓ]; norm_num
    let P_int : ℤ → Prop :=
      fun i ↦ ⌊(n : ℝ) * θ⌋ + (d_seq n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 - (d_seq n : ℤ)
    let J_int := (I_seq n).filter P_int; let J_ext := (I_seq n).filter fun i ↦ ¬ P_int i
    have hext_lt : (∑ i ∈ J_ext, f_in i) / D_seq n < η / 4 := by
      have hext_card : (J_ext.card : ℝ) ≤ 2 * (d_seq n : ℝ) := by
        have hsub : J_ext ⊆ Finset.Ico ⌊(n : ℝ) * θ⌋ (⌊(n : ℝ) * θ⌋ + (d_seq n : ℤ)) ∪
            Finset.Ico ((n : ℤ) - (d_seq n : ℤ)) (n : ℤ) := fun i hi ↦ by
          obtain ⟨hiI, hnot⟩ := Finset.mem_filter.mp hi; have := Finset.mem_Ico.mp hiI
          simp only [Finset.mem_union, Finset.mem_Ico, P_int] at hnot ⊢; omega
        exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans_eq
          (by simp [Int.card_Ico]; omega)
      have hle_p : ∀ i ∈ J_ext, f_in i ≤ p n := fun i _ ↦ by
        rw [show p n = P.real {ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} from (measureReal_preimage_eq
          h_ident (𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)) i).symm]
        exact measureReal_mono (fun _ h ↦ Set.smul_set_mono (innerCthickening_subset ε Γ) h.2)
          (measure_ne_top P _)
      calc (∑ i ∈ J_ext, f_in i) / D_seq n
          ≤ ((J_ext.card : ℝ) * p n) / ((n : ℝ) * p n) :=
            div_le_div_of_nonneg_right ((Finset.sum_le_sum hle_p).trans_eq (by simp)) hD_pos.le
        _ ≤ 2 * (d_seq n : ℝ) / (n : ℝ) := by
          rw [mul_div_mul_right _ _ hp_pos.ne']
          exact div_le_div_of_nonneg_right hext_card hn_pos.le
        _ < η / 4 := hd_rat_n
    have hint_lt : (∑ i ∈ J_int, f_in i) / D_seq n < η / 2 := by
      let rem_n := P.real {ω | ∃ j ∈ J_seq n, (n : ℝ) * (ε / 4) < ‖partialSum A Z n j ω‖} +
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}
      have hterm : ∀ i ∈ J_int,
          f_in i ≤ rem_n * p n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} := fun i hi ↦ by
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
        refine measureReal_exists_not_mem_smul_inter_inner_le hA_sum h_indep h_ident hRV hα 𝒜 h𝒜
          hΓ_meas hn1 hε_pos hτ_pos (J_seq n) i fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact (norm_sub_windowWeight_le_tail hA_sum h𝒜 (m := d_seq n) (by omega) (by omega)).trans
          htail_n.le
      calc (∑ i ∈ J_int, f_in i) / D_seq n
          ≤ ((J_int.card : ℝ) * (rem_n * p n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖})) /
              ((n : ℝ) * p n) := div_le_div_of_nonneg_right ((Finset.sum_le_sum hterm).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul])) hD_pos.le
        _ ≤ ((n : ℝ) * (rem_n * p n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖})) / ((n : ℝ) * p n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
              (Finset.card_filter_le _ _)).trans hI_card_le) (by positivity)) hD_pos.le
        _ = rem_n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} / p n := by
            field_simp [hn_pos.ne', hp_pos.ne']
        _ < η / 4 + η / 4 := add_lt_add hrem_n hτ_n
        _ = η / 2 := by ring
    have hsum_all : r_not n / D_seq n ≤ (∑ i ∈ J_int, f_in i) / D_seq n +
        (∑ i ∈ J_ext, f_in i) / D_seq n + P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / p n := by
      have hs := Finset.sum_le_sum hsplit_Γ
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_filter_add_sum_filter_not (I_seq n) P_int f_in] at hs
      have hbdry_mul := mul_le_mul_of_nonneg_right hI_card_le
        (measureReal_nonneg : 0 ≤ P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry})
      have hs2 : r_not n ≤ (∑ i ∈ J_int, f_in i) + (∑ i ∈ J_ext, f_in i) +
          (n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} := by
        dsimp only [J_int, J_ext]; linarith
      refine (div_le_div_of_nonneg_right hs2 hD_pos.le).trans_eq ?_
      dsimp only [D_seq]; field_simp [hn_pos.ne', hp_pos.ne']
    linarith
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hr_lim
  refine Filter.Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  rintro ω ⟨⟨i, hi, hAi⟩, hnotInter⟩; rw [Set.mem_iInter₂] at hnotInter; push Not at hnotInter
  obtain ⟨j, hj, hnotB⟩ := hnotInter; rw [mem_rareEvent_iff] at hnotB
  exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨j, hj, hnotB⟩, hAi⟩

/-- Asymptotic negligibility of the symmetric difference between
$\bigcap_{j = 0}^{\lfloor n \theta \rfloor} B_j(n, \Gamma)$ and
$\{\exists i \in \{\lfloor n \theta \rfloor, \dots, n - 1\},\, \mathcal{A} Z_i \in n \Gamma\}$
relative to $n P(\mathcal{A} Z_0 \in n \Gamma)$ for $0 \le \theta < 1$. -/
theorem tendsto_symmDiff_range_rareEvent_div {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun n : ℕ ↦
      P.real (symmDiff (⋂ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, rareEvent A Z n Γ j)
        {ω | ∃ i ∈ Finset.Ico ⌊(n : ℝ) * θ⌋ (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  have h12 := (tendsto_range_sdiff_exists_jump_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
    hθ0 hθ1).add (tendsto_exists_jump_sdiff_range_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
      hΓ hθ0)
  rw [add_zero] at h12
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ h12
  exact Filter.Eventually.of_forall fun n ↦ by
    rw [← add_div, Set.symmDiff_def]
    exact div_le_div_of_nonneg_right (measureReal_union_le _ _) (by positivity)

/-- Real-inequality formulation of `tendsto_symmDiff_range_rareEvent_div` for
$\{\forall j \in \mathbb{Z},\, 0 \le j \le n \theta \Rightarrow S_j^n \in n \Gamma\}$ and
$\{\exists i \in \{\lfloor n \theta \rfloor, \dots, n - 1\},\, \mathcal{A} Z_i \in n \Gamma\}$. -/
theorem tendsto_symmDiff_range_partialSum_div {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun n : ℕ ↦
      P.real (symmDiff
        {ω | ∀ j : ℤ, 0 ≤ j → (j : ℝ) ≤ (n : ℝ) * θ → partialSum A Z n j ω ∈ (n : ℝ) • Γ}
        {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * θ⌋ ((n : ℤ) - 1), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  refine (tendsto_symmDiff_range_rareEvent_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
    hθ0 hθ1).congr fun n ↦ ?_
  have heq : symmDiff (⋂ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ⌋, rareEvent A Z n Γ j)
      {ω | ∃ i ∈ Finset.Ico ⌊(n : ℝ) * θ⌋ (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} =
      symmDiff
        {ω | ∀ j : ℤ, 0 ≤ j → (j : ℝ) ≤ (n : ℝ) * θ → partialSum A Z n j ω ∈ (n : ℝ) • Γ}
        {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * θ⌋ ((n : ℤ) - 1), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} := by
    congr 1 <;> ext ω
    · simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, mem_rareEvent_iff]
      exact ⟨fun h j hj0 hj1 ↦ h j ⟨hj0, Int.le_floor.mpr hj1⟩,
        fun h j ⟨hj0, hj1⟩ ↦ h j hj0 (Int.le_floor.mp hj1)⟩
    · simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_Ico]
      exact exists_congr fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [heq]

/-- Backward consecutive-window range catastrophe equivalence over $[-\lfloor n \theta \rfloor, 0]$
and $\{0, \dots, n - \lfloor n \theta \rfloor - 1\}$ for $0 \le \theta < 1$. -/
theorem tendsto_symmDiff_neg_range_rareEvent_div {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun n : ℕ ↦
      P.real (symmDiff (⋂ j ∈ Finset.Icc (-⌊(n : ℝ) * θ⌋) (0 : ℤ), rareEvent A Z n Γ j)
        {ω | ∃ i ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - ⌊(n : ℝ) * θ⌋), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  refine (tendsto_symmDiff_range_rareEvent_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
    hθ0 hθ1).congr fun n ↦ ?_
  have hshift := measureReal_symmDiff_range_rareEvent_shift_eq hA_sum h_indep h_ident hRV hα 𝒜
    (isFailureSet_iff.mp hΓ).1 n (-⌊(n : ℝ) * θ⌋) ⌊(n : ℝ) * θ⌋.toNat
  rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hθ0)),
    neg_add_cancel, show -⌊(n : ℝ) * θ⌋ + (n : ℤ) = (n : ℤ) - ⌊(n : ℝ) * θ⌋ by omega] at hshift
  exact congrArg (· / _) hshift.symm

/-- Fixed-lag conditional persistence: for every fixed shift $j \in \mathbb{Z}$ and admissible
failure set $\Gamma$, $P(B_j(n, \Gamma) \mid B_0(n, \Gamma)) \to 1$ as $n \to \infty$. -/
theorem tendsto_cond_rareEvent_shift_one {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) (j : ℤ) :
    Tendsto (fun n : ℕ ↦ (P[|rareEvent A Z n Γ 0]).real (rareEvent A Z n Γ j)) atTop (𝓝 1) := by
  have hΓ_meas := (isFailureSet_iff.mp hΓ).1
  have hsymm :=
    tendsto_symmDiff_rareEvent_exists_jump_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
  have hnum_D : Tendsto (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0 \ rareEvent A Z n Γ j) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
    let symm0 : ℕ → ℝ := fun n ↦ P.real (symmDiff (rareEvent A Z n Γ 0)
        {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})
    have hsum0 : Tendsto (fun n : ℕ ↦ symm0 n + symm0 n + (j.natAbs : ℝ) / (n : ℝ))
        atTop (𝓝 ((0 + 0) + 0)) := (hsymm.add hsymm).add
      ((tendsto_const_nhds (x := (j.natAbs : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero, add_zero] at hsum0
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hsum0
    filter_upwards [eventually_ge_atTop 1,
      eventually_single_tail_pos (h_ident 0).aemeasurable_snd hRV 𝒜 hΓ] with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    let G₀ : Set Ω := {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
    let G_j : Set Ω := {ω | ∃ i ∈ Finset.Ico j (j + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
    let S_diff := Finset.Ico (0 : ℤ) (n : ℤ) \ Finset.Ico j (j + (n : ℤ))
    have hcard_le : (S_diff.card : ℝ) ≤ (j.natAbs : ℝ) := by
      rcases le_or_gt 0 j with hj0 | hj0
      · exact_mod_cast (Finset.card_le_card (t := Finset.Ico (0 : ℤ) j) fun i hi ↦ by
          have := Finset.mem_sdiff.mp hi; simp only [Finset.mem_Ico] at this ⊢; omega).trans_eq
            (by rw [Int.card_Ico]; omega)
      · exact_mod_cast (Finset.card_le_card (t := Finset.Ico (j + (n : ℤ)) (n : ℤ)) fun i hi ↦ by
          have := Finset.mem_sdiff.mp hi; simp only [Finset.mem_Ico] at this ⊢; omega).trans_eq
            (by rw [Int.card_Ico]; omega)
    have hcov : rareEvent A Z n Γ 0 \ rareEvent A Z n Γ j ⊆ symmDiff (rareEvent A Z n Γ 0) G₀ ∪
        symmDiff (rareEvent A Z n Γ j) G_j ∪
        ⋃ i ∈ S_diff, {ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} := fun ω ⟨hB0, hnotBj⟩ ↦ by
      by_cases hG0 : ω ∈ G₀; swap; · exact Or.inl (Or.inl (Or.inl ⟨hB0, hG0⟩))
      by_cases hGj : ω ∈ G_j; · exact Or.inl (Or.inr (Or.inr ⟨hGj, hnotBj⟩))
      obtain ⟨i, hi0, hAi⟩ := hG0
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_sdiff.mpr ⟨hi0, fun hij ↦ hGj ⟨i, hij, hAi⟩⟩, hAi⟩)
    have hmeas_le := (measureReal_mono hcov (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
        ((measureReal_biUnion_finset_le _ _).trans (by
          simp_rw [measureReal_preimage_eq h_ident (𝒜.continuous.measurable
            (measurableSet_nat_smul n hΓ_meas)), Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg))))
    rw [measureReal_symmDiff_rareEvent_shift_eq hA_sum h_indep h_ident hRV hα 𝒜 hΓ_meas n j]
      at hmeas_le
    refine (div_le_div_of_nonneg_right hmeas_le (mul_nonneg hn_pos.le hp_pos.le)).trans_eq ?_
    rw [add_div, add_div]; dsimp only [symm0, G₀]; congr 1
    exact show (j.natAbs : ℝ) * P.real {ω | Z 0 ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) = (j.natAbs : ℝ) / (n : ℝ) from
      by field_simp [hp_pos.ne', hn_pos.ne']; rfl
  have hq : Tendsto (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0 \ rareEvent A Z n Γ j) /
      P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) := by
    have hdiv := hnum_D.div
      (tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ) one_ne_zero
    rw [zero_div] at hdiv; refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      eventually_single_tail_pos (h_ident 0).aemeasurable_snd hRV 𝒜 hΓ] with n hn1 hp_pos
    exact div_div_div_cancel_right₀
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)) hp_pos).ne' _ _
  have h1_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub hq; rw [sub_zero] at h1_sub
  refine h1_sub.congr' ?_
  filter_upwards [eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
    with n ⟨_, hB0_pos, _⟩
  have hnull : ∀ k : ℤ, NullMeasurableSet (rareEvent A Z n Γ k) P := fun k ↦ by
    rw [rareEvent_def]; exact (aemeasurable_partialSum hA_sum h_ident hRV hα n k).nullMeasurable
      (measurableSet_nat_smul n hΓ_meas)
  have hcond_eq : (P[|rareEvent A Z n Γ 0]).real (rareEvent A Z n Γ j) =
      P.real (rareEvent A Z n Γ 0 ∩ rareEvent A Z n Γ j) / P.real (rareEvent A Z n Γ 0) := by
    rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' (hnull 0), Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hsplit := measureReal_inter_add_sdiff₀ (μ := P) (s := rareEvent A Z n Γ 0) (hnull j)
    (measure_ne_top P _)
  rw [hcond_eq]; field_simp [hB0_pos.ne']; linarith

end RangeCatastrophe
end Papers.arxiv_2506_10256
end
