module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Topology.Order.WithTop
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Extended Signed Measures and Extended `𝕜`-Measures

Foundation module for σ-additive extended signed measures (`Σ → (-∞, ∞]`) and extended
`𝕜`-measures (`Σ → (-∞, ∞] × i(-∞, ∞]`, `𝕜 ∈ {ℝ, ℂ}`) in Lean under standard Lean axioms, including
Hahn–Jordan decomposition, Euclidean total variation `|μ|`, discrete `𝕜`-measures, and Bochner
integration.

## Main declarations

* `Papers.arxiv_2511_15425.ExtendedSignedMeasure`: σ-additive set functions valued in
  `WithTop ℝ` (`(-∞, ∞]`), with Hahn decomposition (`exists_compl_positive_negative`) and Jordan
  parts (`posPart`, `negPart`, `mutuallySingular_posPart_negPart`, `apply_eq_posPart_sub_negPart`).
* `Papers.arxiv_2511_15425.KMeasure`: extended `𝕜`-measures with real and imaginary
  `ExtendedSignedMeasure` components, permutation invariance (`hasSum_perm`), discreteness
  predicate (`IsDiscrete`), Euclidean `preVariation` total variation (`totalVariation`), and
  Bochner integration (`integral`, `integral_add`, `integral_smul`, `integral_finset_sum`,
  `integral_comp_comm`, `integral_ofSignedMeasure`, `integral_const_one`).

## Source correspondence

* Section 2.1 definition of `𝕜`-measure (`eq:sigma-additivity`), discrete `𝕜`-measures, and
  unconditional convergence remark: `ExtendedSignedMeasure`, `KMeasure`, `KMeasure.hasSum_perm`,
  `KMeasure.IsDiscrete`, `KMeasure.totalVariation`, `KMeasure.integrable_totalVariation_iff`,
  `KMeasure.integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-- An extended signed measure on `Ω` is a σ-additive set function valued in `WithTop ℝ`
(`(-∞, ∞]`) mapping `∅` and non-measurable sets to `0`. -/
abbrev ExtendedSignedMeasure (Ω : Type*) [MeasurableSpace Ω] :=
  MeasureTheory.VectorMeasure Ω (WithTop ℝ)

/-- Unconditional convergence under permutations of `ℕ` for any `ExtendedSignedMeasure`. -/
theorem ExtendedSignedMeasure.hasSum_perm {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {S : ℕ → Set Ω} (hmeas : ∀ j, MeasurableSet (S j))
    (hdisj : Pairwise (Disjoint on S)) (σ : Equiv.Perm ℕ) :
    HasSum (fun j ↦ ν (S (σ j))) (ν (⋃ j, S j)) :=
  σ.hasSum_iff.mpr (ν.m_iUnion hmeas hdisj)

private lemma coe_untopD_of_ne_top {x : WithTop ℝ} (d : ℝ) (hx : x ≠ ⊤) :
    ((x.untopD d : ℝ) : WithTop ℝ) = x := by
  cases x with
  | top => exact False.elim (hx rfl)
  | coe r => rfl

private lemma withTop_coe_neg (r : ℝ) : ((-r : ℝ) : WithTop ℝ) = -(r : WithTop ℝ) := rfl

private lemma withTop_coe_sub (a b : ℝ) : ((a - b : ℝ) : WithTop ℝ) = (a : WithTop ℝ) - b := rfl

private lemma hasSum_untop_of_hasSum_coe {f : ℕ → ℝ} {r : ℝ}
    (h : HasSum (fun i ↦ (f i : WithTop ℝ)) (r : WithTop ℝ)) : HasSum f r := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hopen : IsOpen (((↑) : ℝ → WithTop ℝ) '' Metric.ball r ε) :=
    WithTop.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  filter_upwards [h.eventually (hopen.mem_nhds ⟨r, Metric.mem_ball_self hε, rfl⟩)] with s hs
  rcases hs with ⟨y, hy, hy_eq⟩
  rw [← WithTop.coe_sum, WithTop.coe_inj] at hy_eq
  rwa [← hy_eq]

private lemma not_hasSum_top_of_nonpos {f : ℕ → ℝ} (hf : ∀ i, f i ≤ 0) :
    ¬HasSum (fun i ↦ (f i : WithTop ℝ)) ⊤ := by
  intro h
  have hnat := h.tendsto_sum_nat
  rw [WithTop.tendsto_nhds_top_iff] at hnat
  rcases eventually_atTop.mp (hnat 0) with ⟨N, hN⟩
  have hlt := hN N le_rfl
  rw [← WithTop.coe_sum, WithTop.coe_lt_coe] at hlt
  linarith [Finset.sum_nonpos (s := Finset.range N) fun i _ ↦ hf i]

private lemma subset_ne_top_of_ne_top {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hfin : ν A ≠ ⊤) : ν B ≠ ⊤ := by
  have hadd := ν.of_add_of_sdiff hB hA hBA
  intro htop; rw [htop, WithTop.top_add] at hadd; exact hfin hadd.symm

private noncomputable def restrictSignedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) (A : Set Ω) (hA : MeasurableSet A) (hfin : ν A ≠ ⊤) :
    SignedMeasure Ω where
  measureOf' s := (ν.restrict A s).untopD 0
  empty' := by simp
  not_measurable' s hs := by simp [(ν.restrict A).not_measurable hs]
  m_iUnion' f hf hdisj := by
    have hmeas_inter : ∀ i, MeasurableSet (f i ∩ A) := fun i ↦ (hf i).inter hA
    have hdisj_inter : Pairwise (Disjoint on fun i ↦ f i ∩ A) :=
      fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hne_i : ∀ i, ν (f i ∩ A) ≠ ⊤ :=
      fun i ↦ subset_ne_top_of_ne_top ν hA (hmeas_inter i) Set.inter_subset_right hfin
    have hne_u : ν ((⋃ i, f i) ∩ A) ≠ ⊤ :=
      subset_ne_top_of_ne_top ν hA ((MeasurableSet.iUnion hf).inter hA)
        Set.inter_subset_right hfin
    have hsum_wt := ν.m_iUnion hmeas_inter hdisj_inter
    rw [← Set.iUnion_inter] at hsum_wt
    simp only [ν.restrict_apply hA, hf, MeasurableSet.iUnion hf]
    refine hasSum_untop_of_hasSum_coe ?_
    convert hsum_wt using 1
    · ext i; exact coe_untopD_of_ne_top 0 (hne_i i)
    · exact coe_untopD_of_ne_top 0 hne_u

private lemma restrictSignedMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {A : Set Ω} (hA : MeasurableSet A) (hfin : ν A ≠ ⊤)
    {B : Set Ω} (hB : MeasurableSet B) (hBA : B ⊆ A) :
    (restrictSignedMeasure ν A hA hfin B : WithTop ℝ) = ν B := by
  have hne : ν B ≠ ⊤ := subset_ne_top_of_ne_top ν hA hB hBA hfin
  change (((ν.restrict A B).untopD 0 : ℝ) : WithTop ℝ) = ν B
  rw [ν.restrict_apply hA hB, Set.inter_eq_self_of_subset_left hBA,
    coe_untopD_of_ne_top 0 hne]

private lemma exists_nonpos_subset_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {A : Set Ω} (hA : MeasurableSet A) (hfin : ν A ≠ ⊤) :
    ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ A ∧ ν ≤[M] 0 ∧ ν M ≤ ν A := by
  let σ := restrictSignedMeasure ν A hA hfin
  obtain ⟨P, hP_meas, hP_pos, hPc_neg⟩ := σ.exists_compl_positive_negative
  let M := Pᶜ ∩ A
  have hM_meas : MeasurableSet M := hP_meas.compl.inter hA
  refine ⟨M, hM_meas, Set.inter_subset_right, ?_, ?_⟩
  · refine VectorMeasure.restrict_le_restrict_of_subset_le _ _ fun B hB hBM ↦ ?_
    have hσB : σ B ≤ 0 := by
      simpa using VectorMeasure.subset_le_of_restrict_le_restrict σ 0 hP_meas.compl hPc_neg
        (hBM.trans Set.inter_subset_left)
    rw [← restrictSignedMeasure_apply ν hA hfin hB (hBM.trans Set.inter_subset_right), zero_apply]
    exact WithTop.coe_le_coe.mpr hσB
  · have hPA_meas : MeasurableSet (P ∩ A) := hP_meas.inter hA
    have hσPA : 0 ≤ σ (P ∩ A) := by
      simpa using VectorMeasure.subset_le_of_restrict_le_restrict 0 σ hP_meas hP_pos
        (Set.inter_subset_left : P ∩ A ⊆ P)
    have hνPA : (0 : WithTop ℝ) ≤ ν (P ∩ A) := by
      rw [← restrictSignedMeasure_apply ν hA hfin hPA_meas Set.inter_subset_right]
      exact WithTop.coe_le_coe.mpr hσPA
    have hunion : M ∪ (P ∩ A) = A := by
      ext x; simp only [M, mem_union, mem_inter_iff, mem_compl_iff]; tauto
    have hdisj : Disjoint M (P ∩ A) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_left
    rw [← hunion, ν.of_union hdisj hM_meas hPA_meas]
    exact le_add_of_nonneg_right hνPA

private lemma iUnion_nonpos_sets {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {F : ℕ → Set Ω} (hF : ∀ k, MeasurableSet (F k))
    (hneg : ∀ k, ν ≤[F k] 0) :
    MeasurableSet (⋃ k, F k) ∧ ν ≤[⋃ k, F k] 0 ∧ ν (⋃ k, F k) ≤ 0 ∧ ν (⋃ k, F k) ≠ ⊤ := by
  have hU_meas : MeasurableSet (⋃ k, F k) := MeasurableSet.iUnion hF
  let D := disjointed F
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hF
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed F
  have hneg_sub : ∀ (B : Set Ω), MeasurableSet B → B ⊆ ⋃ k, F k → ν B ≤ 0 := by
    intro B hB hBU
    have hB_eq : B = ⋃ k, B ∩ D k := by
      rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hBU]
    have hBD_meas : ∀ k, MeasurableSet (B ∩ D k) := fun k ↦ hB.inter (hD_meas k)
    have hBD_disj : Pairwise (Disjoint on fun k ↦ B ∩ D k) :=
      fun i j hij ↦ (hD_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hBD_le : ∀ k, ν (B ∩ D k) ≤ 0 := fun k ↦ by
      have hsubk : B ∩ D k ⊆ F k := Set.inter_subset_right.trans (disjointed_subset F k)
      simpa using VectorMeasure.subset_le_of_restrict_le_restrict ν 0 (hF k) (hneg k) hsubk
    have hBD_ne_top : ∀ k, ν (B ∩ D k) ≠ ⊤ :=
      fun k ↦ ((hBD_le k).trans_lt (WithTop.coe_lt_top 0)).ne
    have hsum := ν.m_iUnion hBD_meas hBD_disj
    rw [← hB_eq] at hsum
    have hcoe : (fun k ↦ ν (B ∩ D k)) = fun k ↦ (((ν (B ∩ D k)).untopD 0 : ℝ) : WithTop ℝ) :=
      funext fun k ↦ (coe_untopD_of_ne_top 0 (hBD_ne_top k)).symm
    rw [hcoe] at hsum
    have huntop_le : ∀ k, (ν (B ∩ D k)).untopD 0 ≤ 0 := fun k ↦ by
      have hk := hBD_le k; rw [← coe_untopD_of_ne_top 0 (hBD_ne_top k)] at hk
      exact WithTop.coe_le_coe.mp hk
    have hB_ne_top : ν B ≠ ⊤ := fun htop ↦ not_hasSum_top_of_nonpos huntop_le (htop ▸ hsum)
    lift ν B to ℝ using hB_ne_top with r
    have hr_sum := hasSum_untop_of_hasSum_coe hsum
    exact WithTop.coe_le_coe.mpr (hr_sum.tsum_eq ▸ tsum_nonpos huntop_le)
  have hrestr : ν ≤[⋃ k, F k] 0 :=
    VectorMeasure.restrict_le_restrict_of_subset_le _ _ fun B hB hBU ↦ by
      simpa using hneg_sub B hB hBU
  have hU_le := hneg_sub (⋃ k, F k) hU_meas Set.Subset.rfl
  exact ⟨hU_meas, hrestr, hU_le, (hU_le.trans_lt (WithTop.coe_lt_top 0)).ne⟩

/-- **Hahn decomposition theorem for extended signed measures (`VectorMeasure Ω (WithTop ℝ)`)**:
there exists a measurable set `P` such that `0 ≤[P] ν`, `ν ≤[Pᶜ] 0`, and `ν Pᶜ ≠ ⊤`. -/
theorem ExtendedSignedMeasure.exists_compl_positive_negative {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) :
    ∃ P : Set Ω, MeasurableSet P ∧ 0 ≤[P] ν ∧ ν ≤[Pᶜ] 0 ∧ ν Pᶜ ≠ ⊤ := by
  let S_neg : Set ℝ :=
    {r : ℝ | ∃ M : Set Ω, MeasurableSet M ∧ ν ≤[M] 0 ∧ ν M = (r : WithTop ℝ)}
  have h0_mem : (0 : ℝ) ∈ S_neg :=
    ⟨∅, MeasurableSet.empty, VectorMeasure.le_restrict_empty _ _, ν.empty⟩
  have hbdd : BddBelow S_neg := by
    simp_rw [BddBelow, Set.Nonempty, mem_lowerBounds]
    by_contra! h
    choose r hr_mem hr_lt using fun k : ℕ ↦ h (-k : ℝ)
    choose M hM_meas hM_neg hM_eq using hr_mem
    obtain ⟨hU_meas, hU_neg, -, hU_ne_top⟩ := iUnion_nonpos_sets ν hM_meas hM_neg
    lift ν (⋃ k, M k) to ℝ using hU_ne_top with u hu
    have hle_all : ∀ k : ℕ, (u : ℝ) < -k := fun k ↦ by
      have hsub_k : (⋃ j, M j) \ M k ⊆ ⋃ j, M j := Set.sdiff_subset
      have hdiff_le : ν ((⋃ j, M j) \ M k) ≤ 0 := by
        simpa using VectorMeasure.subset_le_of_restrict_le_restrict ν 0 hU_meas hU_neg hsub_k
      have hadd := ν.of_add_of_sdiff (hM_meas k) hU_meas (Set.subset_iUnion M k)
      rw [← hu, hM_eq k] at hadd
      have hle_wt : (u : WithTop ℝ) ≤ (r k : WithTop ℝ) :=
        hadd ▸ add_le_of_nonpos_right hdiff_le
      exact (WithTop.coe_le_coe.mp hle_wt).trans_lt (hr_lt k)
    obtain ⟨k, hk⟩ := exists_nat_gt (-u)
    linarith [hle_all k]
  obtain ⟨seq, -, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sInf ⟨0, h0_mem⟩ hbdd
  choose M hM_meas hM_neg hM_eq using hseq_mem
  let N := ⋃ k, M k
  obtain ⟨hN_meas, hN_neg, -, hN_ne_top⟩ := iUnion_nonpos_sets ν hM_meas hM_neg
  have hN_val : ν N = ((sInf S_neg : ℝ) : WithTop ℝ) := by
    rcases eq_or_ne (ν N) ((sInf S_neg : ℝ) : WithTop ℝ) with heq | hne
    · exact heq
    exfalso
    lift ν N to ℝ using hN_ne_top with u hu
    have h_ge : sInf S_neg ≤ u := csInf_le hbdd ⟨N, hN_meas, hN_neg, hu.symm⟩
    have h_le : u ≤ sInf S_neg := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hseq_lim (Eventually.of_forall fun k ↦ ?_)
      have hsub_k : N \ M k ⊆ N := Set.sdiff_subset
      have hdiff_le : ν (N \ M k) ≤ 0 := by
        simpa using VectorMeasure.subset_le_of_restrict_le_restrict ν 0 hN_meas hN_neg hsub_k
      have hadd := ν.of_add_of_sdiff (hM_meas k) hN_meas (Set.subset_iUnion M k)
      rw [← hu, hM_eq k] at hadd
      exact WithTop.coe_le_coe.mp (hadd ▸ add_le_of_nonpos_right hdiff_le)
    exact hne (congrArg ((↑) : ℝ → WithTop ℝ) (le_antisymm h_le h_ge))
  refine ⟨Nᶜ, hN_meas.compl, ?_, (compl_compl N).symm ▸ hN_neg,
    by simpa [compl_compl] using hN_ne_top⟩
  refine VectorMeasure.restrict_le_restrict_of_subset_le _ _ fun A hA hANc ↦ ?_
  rw [zero_apply]
  by_contra! hA_neg
  have hA_ne_top : ν A ≠ ⊤ := (hA_neg.trans (WithTop.coe_lt_top 0)).ne
  obtain ⟨D, hD_meas, hDA, hD_neg, hD_le⟩ := exists_nonpos_subset_le ν hA hA_ne_top
  have hD_lt : ν D < 0 := hD_le.trans_lt hA_neg
  have hD_ne_top : ν D ≠ ⊤ := (hD_lt.trans (WithTop.coe_lt_top 0)).ne
  have hdisj : Disjoint N D := Disjoint.mono_right (hDA.trans hANc) disjoint_compl_right
  have hND_neg : ν ≤[N ∪ D] 0 := by
    let F : ℕ → Set Ω := fun k ↦ if k = 0 then N else D
    have hF_eq : (⋃ k, F k) = N ∪ D := by
      ext x; simp only [Set.mem_iUnion, F, Set.mem_union]
      exact ⟨fun ⟨k, hk⟩ ↦ by split_ifs at hk <;> [exact Or.inl hk; exact Or.inr hk],
        fun h ↦ h.elim (fun hx ↦ ⟨0, by simp [hx]⟩) (fun hx ↦ ⟨1, by simp [hx]⟩)⟩
    rw [← hF_eq]
    exact (iUnion_nonpos_sets ν (fun k ↦ by dsimp [F]; split_ifs <;> assumption)
      (fun k ↦ by dsimp [F]; split_ifs <;> assumption)).2.1
  have hND_val : ν (N ∪ D) = ν N + ν D := ν.of_union hdisj hN_meas hD_meas
  lift ν D to ℝ using hD_ne_top with d hd
  have hd_neg : d < 0 := WithTop.coe_lt_coe.mp (by simpa [← hd] using hD_lt)
  have hND_mem : sInf S_neg + d ∈ S_neg :=
    ⟨N ∪ D, hN_meas.union hD_meas, hND_neg, by rw [hND_val, hN_val, WithTop.coe_add]⟩
  linarith [csInf_le hbdd hND_mem]

private noncomputable def withTopToENNReal (x : WithTop ℝ) : ℝ≥0∞ :=
  match x with
  | ⊤ => ∞
  | (r : ℝ) => ENNReal.ofReal r

@[simp] private lemma withTopToENNReal_top : withTopToENNReal ⊤ = ∞ := rfl
@[simp] private lemma withTopToENNReal_coe (r : ℝ) :
    withTopToENNReal (r : WithTop ℝ) = ENNReal.ofReal r := rfl
@[simp] private lemma withTopToENNReal_zero : withTopToENNReal 0 = 0 := by
  change ENNReal.ofReal 0 = 0; simp

/-- Positive Jordan part `ν⁺ : Measure Ω` (valued in `ℝ≥0∞`) of `ν : ExtendedSignedMeasure Ω`. -/
noncomputable def ExtendedSignedMeasure.posPart {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) : Measure Ω :=
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  Measure.ofMeasurable (fun s _ ↦ withTopToENNReal (ν (s ∩ P))) (by simp)
    (fun f hf hdisj ↦ by
      have hmeas_inter : ∀ i, MeasurableSet (f i ∩ P) := fun i ↦ (hf i).inter hP.1
      have hdisj_inter : Pairwise (Disjoint on fun i ↦ f i ∩ P) :=
        fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hnonneg : ∀ i, 0 ≤ ν (f i ∩ P) := fun i ↦ by
        have hsub : f i ∩ P ⊆ P := Set.inter_subset_right
        simpa using VectorMeasure.subset_le_of_restrict_le_restrict 0 ν hP.1 hP.2.1 hsub
      have hsum := ν.m_iUnion hmeas_inter hdisj_inter
      rw [← Set.iUnion_inter] at hsum
      by_cases htop : ∃ i, ν (f i ∩ P) = ⊤
      · rcases htop with ⟨i₀, hi₀⟩
        have hu_top : ν ((⋃ i, f i) ∩ P) = ⊤ := by
          by_contra hne
          exact subset_ne_top_of_ne_top ν ((MeasurableSet.iUnion hf).inter hP.1)
            (hmeas_inter i₀) (Set.inter_subset_inter_left P (Set.subset_iUnion f i₀)) hne hi₀
        rw [hu_top, withTopToENNReal_top, tsum_eq_top_of_eq_top ⟨i₀, by simp [hi₀]⟩]
      · push Not at htop
        have hcoe : ∀ i, ν (f i ∩ P) = (((ν (f i ∩ P)).untopD 0 : ℝ) : WithTop ℝ) :=
          fun i ↦ (coe_untopD_of_ne_top 0 (htop i)).symm
        have huntop_nonneg : ∀ i, 0 ≤ (ν (f i ∩ P)).untopD 0 := fun i ↦ by
          have hi := hnonneg i; rw [hcoe i] at hi; exact WithTop.coe_le_coe.mp hi
        rw [show (fun i ↦ withTopToENNReal (ν (f i ∩ P))) =
            fun i ↦ ENNReal.ofReal ((ν (f i ∩ P)).untopD 0) by
          ext i; conv_lhs => rw [hcoe i, withTopToENNReal_coe]]
        cases hu : ν ((⋃ i, f i) ∩ P) with
        | top =>
          rw [hu] at hsum; rw [withTopToENNReal_top]; symm
          by_contra hne_top
          have hnn : Summable (fun i ↦ ((ν (f i ∩ P)).untopD 0).toNNReal) := by
            unfold ENNReal.ofReal at hne_top
            exact ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
          have hreal : Summable (fun i ↦ (ν (f i ∩ P)).untopD 0) := by
            convert NNReal.summable_coe.mpr hnn with i
            exact (Real.coe_toNNReal _ (huntop_nonneg i)).symm
          have hmap := hreal.hasSum.map (WithTop.addHom : ℝ →+ WithTop ℝ) WithTop.continuous_coe
          have hfun : (⇑(WithTop.addHom : ℝ →+ WithTop ℝ) ∘ fun i ↦ (ν (f i ∩ P)).untopD 0) =
              fun i ↦ ν (f i ∩ P) := funext fun i ↦ (hcoe i).symm
          rw [hfun] at hmap
          exact WithTop.coe_ne_top (tendsto_nhds_unique hmap hsum)
        | coe r =>
          rw [hu] at hsum; rw [withTopToENNReal_coe]
          have hsum_coe : HasSum (fun i ↦ (((ν (f i ∩ P)).untopD 0 : ℝ) : WithTop ℝ))
              (r : WithTop ℝ) := by convert hsum using 1; ext i; exact (hcoe i).symm
          have hr_hasSum := hasSum_untop_of_hasSum_coe hsum_coe
          rw [← hr_hasSum.tsum_eq]
          exact ENNReal.ofReal_tsum_of_nonneg huntop_nonneg hr_hasSum.summable)

private lemma posPart_apply {Ω : Type*} [MeasurableSpace Ω] (ν : ExtendedSignedMeasure Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    ν.posPart s = withTopToENNReal (ν (s ∩ ν.exists_compl_positive_negative.choose)) := by
  unfold ExtendedSignedMeasure.posPart
  exact Measure.ofMeasurable_apply s hs

/-- Negative Jordan part `ν⁻ : Measure Ω` of `ν : ExtendedSignedMeasure Ω`. -/
noncomputable def ExtendedSignedMeasure.negPart {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) : Measure Ω :=
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  (restrictSignedMeasure ν Pᶜ hP.1.compl hP.2.2.2).toJordanDecomposition.negPart

instance instIsFiniteMeasureNegPart {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) : IsFiniteMeasure ν.negPart := by
  unfold ExtendedSignedMeasure.negPart; infer_instance

private lemma restrictSignedMeasure_negHahn_le_zero {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) :
    restrictSignedMeasure ν ν.exists_compl_positive_negative.chooseᶜ
      ν.exists_compl_positive_negative.choose_spec.1.compl
      ν.exists_compl_positive_negative.choose_spec.2.2.2 ≤ 0 := by
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  intro s hs
  have hsub : s ∩ Pᶜ ⊆ Pᶜ := Set.inter_subset_right
  have hle : ν (s ∩ Pᶜ) ≤ 0 := by
    simpa using VectorMeasure.subset_le_of_restrict_le_restrict ν 0 hP.1.compl hP.2.2.1 hsub
  have hval := restrictSignedMeasure_apply ν hP.1.compl hP.2.2.2 (hs.inter hP.1.compl) hsub
  have h_eq : restrictSignedMeasure ν Pᶜ hP.1.compl hP.2.2.2 s =
      restrictSignedMeasure ν Pᶜ hP.1.compl hP.2.2.2 (s ∩ Pᶜ) := by
    change (ν.restrict Pᶜ s).untopD 0 = (ν.restrict Pᶜ (s ∩ Pᶜ)).untopD 0
    rw [ν.restrict_apply hP.1.compl hs, ν.restrict_apply hP.1.compl (hs.inter hP.1.compl),
      Set.inter_assoc, Set.inter_self]
  rw [h_eq, zero_apply]
  rw [← hval] at hle
  exact WithTop.coe_le_coe.mp hle

private lemma restrictSignedMeasure_negHahn_posPart_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) :
    (restrictSignedMeasure ν ν.exists_compl_positive_negative.chooseᶜ
      ν.exists_compl_positive_negative.choose_spec.1.compl
      ν.exists_compl_positive_negative.choose_spec.2.2.2).toJordanDecomposition.posPart = 0 := by
  let σ := restrictSignedMeasure ν ν.exists_compl_positive_negative.chooseᶜ
    ν.exists_compl_positive_negative.choose_spec.1.compl
    ν.exists_compl_positive_negative.choose_spec.2.2.2
  have hσ_le : σ ≤[Set.univ] 0 :=
    (VectorMeasure.le_restrict_univ_iff_le _ _).mpr (restrictSignedMeasure_negHahn_le_zero ν)
  let j : JordanDecomposition Ω :=
    ⟨0, σ.toMeasureOfLEZero Set.univ MeasurableSet.univ hσ_le, Measure.MutuallySingular.zero_left⟩
  have hj : j.toSignedMeasure = σ := by
    dsimp [JordanDecomposition.toSignedMeasure, j]
    rw [Measure.toSignedMeasure_zero, zero_sub,
      SignedMeasure.toMeasureOfLEZero_toSignedMeasure _ hσ_le, neg_neg]
  exact congrArg JordanDecomposition.posPart <|
    JordanDecomposition.toSignedMeasure_injective
      (σ.toSignedMeasure_toJordanDecomposition.trans hj.symm)

private lemma negPart_real_apply {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    ((ν.negPart.real s : ℝ) : WithTop ℝ) =
      -ν (s ∩ ν.exists_compl_positive_negative.chooseᶜ) := by
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  let σ := restrictSignedMeasure ν Pᶜ hP.1.compl hP.2.2.2
  have hdecomp := σ.toSignedMeasure_toJordanDecomposition
  have hpos0 : σ.toJordanDecomposition.posPart = 0 :=
    restrictSignedMeasure_negHahn_posPart_eq_zero ν
  have hneg_def : ν.negPart = σ.toJordanDecomposition.negPart := by
    unfold ExtendedSignedMeasure.negPart; rfl
  have hsub : ∀ {t : Set Ω} (ht : MeasurableSet t), σ t = -ν.negPart.real t := fun {t} ht ↦ by
    have happ := congrArg (fun m : SignedMeasure Ω ↦ m t) hdecomp
    dsimp [JordanDecomposition.toSignedMeasure] at happ
    rw [Measure.toSignedMeasure_sub_apply ht, hpos0, measureReal_zero,
      Pi.zero_apply, zero_sub, ← hneg_def] at happ
    exact happ.symm
  have h2 : σ s = σ (s ∩ Pᶜ) := by
    change (ν.restrict Pᶜ s).untopD 0 = (ν.restrict Pᶜ (s ∩ Pᶜ)).untopD 0
    rw [ν.restrict_apply hP.1.compl hs, ν.restrict_apply hP.1.compl (hs.inter hP.1.compl),
      Set.inter_assoc, Set.inter_self]
  have hsupp : ν.negPart.real s = ν.negPart.real (s ∩ Pᶜ) := by
    linarith [hsub hs, hsub (hs.inter hP.1.compl)]
  rw [hsupp, show (ν.negPart.real (s ∩ Pᶜ) : ℝ) = -σ (s ∩ Pᶜ) by
    linarith [hsub (hs.inter hP.1.compl)],
    withTop_coe_neg, restrictSignedMeasure_apply ν hP.1.compl hP.2.2.2 (hs.inter hP.1.compl)
      Set.inter_subset_right]

/-- Mutual singularity `ν⁺ ⟂ₘ ν⁻` of the Jordan parts of an `ExtendedSignedMeasure`. -/
theorem ExtendedSignedMeasure.mutuallySingular_posPart_negPart {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) : ν.posPart ⟂ₘ ν.negPart := by
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  refine ⟨Pᶜ, hP.1.compl, ?_, ?_⟩
  · rw [posPart_apply ν hP.1.compl, Set.compl_inter_self, ν.empty, withTopToENNReal_zero]
  · rw [compl_compl]
    have hreal := negPart_real_apply ν hP.1
    rw [Set.inter_compl_self, ν.empty, neg_zero] at hreal
    exact (measureReal_eq_zero_iff (μ := ν.negPart) (s := P)).mp (WithTop.coe_inj.mp hreal)

/-- Conversion from `ℝ≥0∞` (`[0, ∞]`) to `WithTop ℝ` (`(-∞, ∞]`). -/
noncomputable def ennrealToWithTopReal (x : ℝ≥0∞) : WithTop ℝ :=
  if x = ∞ then ⊤ else (x.toReal : WithTop ℝ)

theorem ennrealToWithTopReal_def (x : ℝ≥0∞) :
    ennrealToWithTopReal x = if x = ∞ then ⊤ else (x.toReal : WithTop ℝ) := by
  rw [ennrealToWithTopReal]

/-- **Jordan decomposition theorem for extended signed measures**: `ν s = ν⁺ s - ν⁻ s`. -/
theorem ExtendedSignedMeasure.apply_eq_posPart_sub_negPart {Ω : Type*} [MeasurableSpace Ω]
    (ν : ExtendedSignedMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    ν s = ennrealToWithTopReal (ν.posPart s) - (ν.negPart.real s : WithTop ℝ) := by
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  have hsplit : ν s = ν (s ∩ P) + ν (s ∩ Pᶜ) := by
    have hdisj : Disjoint (s ∩ P) (s ∩ Pᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have hu := ν.of_union hdisj (hs.inter hP.1) (hs.inter hP.1.compl)
    rwa [Set.inter_union_compl] at hu
  have hneg := negPart_real_apply ν hs
  have hpos_apply := posPart_apply ν hs
  have hsub : s ∩ P ⊆ P := Set.inter_subset_right
  have hnonneg : 0 ≤ ν (s ∩ P) := by
    simpa using VectorMeasure.subset_le_of_restrict_le_restrict 0 ν hP.1 hP.2.1 hsub
  have hpos_wt : ennrealToWithTopReal (ν.posPart s) = ν (s ∩ P) := by
    rw [hpos_apply]
    cases hval : ν (s ∩ P) with
    | top => simp [ennrealToWithTopReal_def]
    | coe r =>
      rw [hval] at hnonneg
      simp [ennrealToWithTopReal_def, ENNReal.toReal_ofReal (WithTop.coe_le_coe.mp hnonneg)]
  rw [hsplit, hpos_wt]
  have h_sPc_ne_top : ν (s ∩ Pᶜ) ≠ ⊤ :=
    subset_ne_top_of_ne_top ν hP.1.compl (hs.inter hP.1.compl) Set.inter_subset_right hP.2.2.2
  lift ν (s ∩ Pᶜ) to ℝ using h_sPc_ne_top with b hb
  change ((ν.negPart.real s : ℝ) : WithTop ℝ) = -ν (s ∩ Pᶜ) at hneg
  rw [← hb, ← withTop_coe_neg, WithTop.coe_inj] at hneg
  rw [hneg, withTop_coe_neg, sub_neg_eq_add]

/-- Extended `𝕜`-measure on `Ω` (`Σ → (-∞, ∞]` for `𝕜 = ℝ`, `Σ → (-∞, ∞] × i(-∞, ∞]` for `𝕜 = ℂ`),
represented by its extended real and imaginary parts with `im = 0` when `RCLike.I = 0`. -/
@[ext]
structure KMeasure (Ω : Type*) [MeasurableSpace Ω] (𝕜 : Type*) [RCLike 𝕜] where
  /-- Extended real part `Σ → (-∞, ∞]`. -/
  re : ExtendedSignedMeasure Ω
  /-- Extended imaginary part `Σ → (-∞, ∞]`. -/
  im : ExtendedSignedMeasure Ω
  /-- When `𝕜 = ℝ` (`RCLike.I = 0`), the imaginary part vanishes identically. -/
  im_eq_zero : (RCLike.I : 𝕜) = 0 → im = 0

namespace KMeasure

section Basic

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

/-- Unconditional convergence of `μ (S (σ j))` under permutations `σ : Equiv.Perm ℕ`. -/
theorem hasSum_perm (μ : KMeasure Ω 𝕜) {S : ℕ → Set Ω} (hmeas : ∀ j, MeasurableSet (S j))
    (hdisj : Pairwise (Disjoint on S)) (σ : Equiv.Perm ℕ) :
    HasSum (fun j ↦ (μ.re (S (σ j)), μ.im (S (σ j)))) (μ.re (⋃ j, S j), μ.im (⋃ j, S j)) :=
  (μ.re.hasSum_perm hmeas hdisj σ).prodMk (μ.im.hasSum_perm hmeas hdisj σ)

/-- An extended `𝕜`-measure `μ` on `Ω` is discrete if there exists an at most countable set
`S ⊆ Ω` whose singletons are measurable and every measurable subset of `Ω \ S` has `μ`-measure
zero (`re = 0` and `im = 0`). -/
def IsDiscrete (μ : KMeasure Ω 𝕜) : Prop :=
  ∃ S : Set Ω, S.Countable ∧ (∀ x ∈ S, MeasurableSet ({x} : Set Ω)) ∧
    ∀ T : Set Ω, MeasurableSet T → T ⊆ Sᶜ → μ.re T = 0 ∧ μ.im T = 0

theorem isDiscrete_def (μ : KMeasure Ω 𝕜) :
    μ.IsDiscrete ↔
      ∃ S : Set Ω, S.Countable ∧ (∀ x ∈ S, MeasurableSet ({x} : Set Ω)) ∧
        ∀ T : Set Ω, MeasurableSet T → T ⊆ Sᶜ → μ.re T = 0 ∧ μ.im T = 0 := by
  rw [IsDiscrete]

instance instZero : Zero (KMeasure Ω 𝕜) := ⟨⟨0, 0, fun _ ↦ rfl⟩⟩

@[simp, grind =] theorem zero_re : (0 : KMeasure Ω 𝕜).re = 0 := by rfl
@[simp, grind =] theorem zero_im : (0 : KMeasure Ω 𝕜).im = 0 := by rfl

private noncomputable def ennrealToWithTopAddHom : ℝ≥0∞ →+ WithTop ℝ where
  toFun := ennrealToWithTopReal
  map_zero' := by simp [ennrealToWithTopReal_def]
  map_add' x y := by
    by_cases hx : x = ∞; · simp [ennrealToWithTopReal_def, hx]
    by_cases hy : y = ∞; · simp [ennrealToWithTopReal_def, hy]
    simp [ennrealToWithTopReal_def, hx, hy, ENNReal.add_ne_top.mpr ⟨hx, hy⟩,
      ENNReal.toReal_add hx hy, WithTop.coe_add]

private lemma continuous_ennrealToWithTopAddHom : Continuous ennrealToWithTopAddHom := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = ∞
  · subst hx
    rw [ContinuousAt, ennrealToWithTopAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      show ennrealToWithTopReal ∞ = ⊤ by simp [ennrealToWithTopReal_def],
      WithTop.tendsto_nhds_top_iff]
    intro r
    have hlt_top : (∞ : ℝ≥0∞) ∈ Set.Ioi (ENNReal.ofReal (max r 0 + 1)) := ENNReal.ofReal_lt_top
    filter_upwards [isOpen_Ioi.mem_nhds hlt_top] with y hy
    by_cases hy_top : y = ∞
    · simp [ennrealToWithTopReal_def, hy_top]
    · simp only [ennrealToWithTopReal_def, hy_top, ↓reduceIte, WithTop.coe_lt_coe]
      have hlt : ENNReal.ofReal (max r 0 + 1) < y := hy
      rw [← ENNReal.ofReal_toReal hy_top, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
        at hlt
      linarith [le_max_left r 0]
  · rw [ContinuousAt, ennrealToWithTopAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      show ennrealToWithTopReal x = (x.toReal : WithTop ℝ) by
        rw [ennrealToWithTopReal_def]; exact ite_eq_right hx]
    refine ((WithTop.continuous_coe.tendsto x.toReal).comp
      (ENNReal.continuousAt_toReal hx)).congr' ?_
    filter_upwards [isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hx)] with y hy
    rw [ennrealToWithTopReal_def]
    exact (ite_eq_right hy.ne).symm

/-- Embed a classical positive measure `μ : Measure Ω` as an `ExtendedSignedMeasure Ω`. -/
noncomputable def measureToExtended (μ : Measure Ω) : ExtendedSignedMeasure Ω :=
  μ.toENNRealVectorMeasure.mapRange ennrealToWithTopAddHom continuous_ennrealToWithTopAddHom

@[simp, grind =]
theorem measureToExtended_apply_measurable (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    measureToExtended μ s = ennrealToWithTopReal (μ s) := by
  unfold measureToExtended
  rw [VectorMeasure.mapRange_apply, Measure.toENNRealVectorMeasure_apply_measurable hs]
  rfl

/-- Embed a classical positive `Measure Ω` into `KMeasure Ω 𝕜`. -/
noncomputable def ofMeasure (μ : Measure Ω) : KMeasure Ω 𝕜 :=
  ⟨measureToExtended μ, 0, fun _ ↦ rfl⟩

theorem ofMeasure_def (μ : Measure Ω) :
    ofMeasure (𝕜 := 𝕜) μ = ⟨measureToExtended μ, 0, fun _ ↦ rfl⟩ := by rw [ofMeasure]
@[simp, grind =] theorem ofMeasure_re (μ : Measure Ω) :
    (ofMeasure (𝕜 := 𝕜) μ).re = measureToExtended μ := by rw [ofMeasure]
@[simp, grind =] theorem ofMeasure_im (μ : Measure Ω) :
    (ofMeasure (𝕜 := 𝕜) μ).im = 0 := by rw [ofMeasure]

private lemma continuous_withTopAddHom : Continuous ⇑(WithTop.addHom : ℝ →+ WithTop ℝ) :=
  WithTop.continuous_coe

/-- Embed a real `SignedMeasure Ω` into `ExtendedSignedMeasure Ω`. -/
noncomputable def signedMeasureToExtended (σ : SignedMeasure Ω) : ExtendedSignedMeasure Ω :=
  σ.mapRange WithTop.addHom continuous_withTopAddHom

@[simp, grind =]
theorem signedMeasureToExtended_apply (σ : SignedMeasure Ω) (s : Set Ω) :
    signedMeasureToExtended σ s = (σ s : WithTop ℝ) := by
  unfold signedMeasureToExtended
  rw [VectorMeasure.mapRange_apply]
  rfl

/-- Embed a `SignedMeasure Ω` into `KMeasure Ω 𝕜`. -/
noncomputable def ofSignedMeasure (σ : SignedMeasure Ω) : KMeasure Ω 𝕜 :=
  ⟨signedMeasureToExtended σ, 0, fun _ ↦ rfl⟩

theorem ofSignedMeasure_def (σ : SignedMeasure Ω) :
    ofSignedMeasure (𝕜 := 𝕜) σ = ⟨signedMeasureToExtended σ, 0, fun _ ↦ rfl⟩ := by
  rw [ofSignedMeasure]
@[simp, grind =] theorem ofSignedMeasure_re (σ : SignedMeasure Ω) :
    (ofSignedMeasure (𝕜 := 𝕜) σ).re = signedMeasureToExtended σ := by rw [ofSignedMeasure]
@[simp, grind =] theorem ofSignedMeasure_im (σ : SignedMeasure Ω) :
    (ofSignedMeasure (𝕜 := 𝕜) σ).im = 0 := by rw [ofSignedMeasure]

/-- Embed a finite `𝕜`-valued `VectorMeasure Ω 𝕜` into `KMeasure Ω 𝕜`. -/
noncomputable def ofVectorMeasure (v : VectorMeasure Ω 𝕜) : KMeasure Ω 𝕜 where
  re := signedMeasureToExtended (VectorMeasure.scalarMeasureRealPart v)
  im := signedMeasureToExtended (VectorMeasure.scalarMeasureImagPart v)
  im_eq_zero hI := by ext s; simp [RCLike.im_eq_zero hI]

@[simp, grind =] theorem ofVectorMeasure_re (v : VectorMeasure Ω 𝕜) :
    (ofVectorMeasure v).re = signedMeasureToExtended (VectorMeasure.scalarMeasureRealPart v) := by
  rw [ofVectorMeasure]
@[simp, grind =] theorem ofVectorMeasure_im (v : VectorMeasure Ω 𝕜) :
    (ofVectorMeasure v).im = signedMeasureToExtended (VectorMeasure.scalarMeasureImagPart v) := by
  rw [ofVectorMeasure]

/-- Pointwise Euclidean norm on `WithTop ℝ × WithTop ℝ` valued in `ℝ≥0∞`. -/
noncomputable def pairEnorm (p : WithTop ℝ × WithTop ℝ) : ℝ≥0∞ :=
  match p.1, p.2 with
  | ⊤, _ => ∞
  | _, ⊤ => ∞
  | (a : ℝ), (b : ℝ) => ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2))

@[simp] private lemma pairEnorm_top_left (y : WithTop ℝ) : pairEnorm (⊤, y) = ∞ := rfl
@[simp] private lemma pairEnorm_top_right (x : WithTop ℝ) : pairEnorm (x, ⊤) = ∞ := by
  cases x <;> rfl
@[simp] private lemma pairEnorm_coe_apply (a b : ℝ) :
    pairEnorm ((a : WithTop ℝ), (b : WithTop ℝ)) = ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2)) := rfl

@[simp] private lemma pairEnorm_zero : pairEnorm (0, 0) = 0 := by
  simpa using pairEnorm_coe_apply 0 0

private lemma pairEnorm_coe (a b : ℝ) :
    pairEnorm ((a : WithTop ℝ), (b : WithTop ℝ)) =
      ‖WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)‖ₑ := by
  rw [pairEnorm_coe_apply, ← ofReal_norm, EuclideanSpace.norm_eq]; congr 2
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma isSigmaSubadditiveSetFun_kMeasure (μ : KMeasure Ω 𝕜) :
    IsSigmaSubadditiveSetFun (fun s ↦ pairEnorm (μ.re s, μ.im s)) := by
  intro s hs
  have hmeas : ∀ i, MeasurableSet (s i).val := fun i ↦ (s i).prop
  by_cases htop : ∃ i, μ.re (s i) = ⊤ ∨ μ.im (s i) = ⊤
  · rcases htop with ⟨i₀, hre_top | him_top⟩
    · rw [tsum_eq_top_of_eq_top ⟨i₀, by simp [hre_top]⟩]; exact le_top
    · rw [tsum_eq_top_of_eq_top ⟨i₀, by simp [him_top]⟩]; exact le_top
  · push Not at htop
    have hre_coe : ∀ i, μ.re (s i) = (((μ.re (s i)).untopD 0 : ℝ) : WithTop ℝ) :=
      fun i ↦ (coe_untopD_of_ne_top 0 (htop i).1).symm
    have him_coe : ∀ i, μ.im (s i) = (((μ.im (s i)).untopD 0 : ℝ) : WithTop ℝ) :=
      fun i ↦ (coe_untopD_of_ne_top 0 (htop i).2).symm
    let vec (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(μ.re (s i)).untopD 0, (μ.im (s i)).untopD 0]
    simp_rw [show ∀ i, pairEnorm (μ.re (s i), μ.im (s i)) = ‖vec i‖ₑ from fun i ↦ by
      rw [hre_coe i, him_coe i, pairEnorm_coe]]
    by_cases hsum_top : ∑' i, ‖vec i‖ₑ = ∞
    · rw [hsum_top]; exact le_top
    · have hsumm_vec : Summable vec :=
        .of_norm (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hsum_top))
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hp0 : ∀ i, p0 (vec i) = (μ.re (s i)).untopD 0 := fun _ ↦ rfl
      have hp1 : ∀ i, p1 (vec i) = (μ.im (s i)).untopD 0 := fun _ ↦ rfl
      have hsumm_re : Summable (fun i ↦ (μ.re (s i)).untopD 0) := by
        simpa only [Function.comp_def, hp0] using p0.summable hsumm_vec
      have hsumm_im : Summable (fun i ↦ (μ.im (s i)).untopD 0) := by
        simpa only [Function.comp_def, hp1] using p1.summable hsumm_vec
      have haddHom_coe : ∀ r : ℝ, (WithTop.addHom : ℝ →+ WithTop ℝ) r = (r : WithTop ℝ) :=
        fun _ ↦ rfl
      have hre_wt : HasSum (fun i ↦ μ.re (s i))
          ((∑' i, (μ.re (s i)).untopD 0 : ℝ) : WithTop ℝ) := by
        have hmap := hsumm_re.hasSum.map (WithTop.addHom : ℝ →+ WithTop ℝ) WithTop.continuous_coe
        rw [haddHom_coe] at hmap
        convert hmap using 1
        ext i; rw [Function.comp_apply, haddHom_coe, ← hre_coe]
      have him_wt : HasSum (fun i ↦ μ.im (s i))
          ((∑' i, (μ.im (s i)).untopD 0 : ℝ) : WithTop ℝ) := by
        have hmap := hsumm_im.hasSum.map (WithTop.addHom : ℝ →+ WithTop ℝ) WithTop.continuous_coe
        rw [haddHom_coe] at hmap
        convert hmap using 1
        ext i; rw [Function.comp_apply, haddHom_coe, ← him_coe]
      rw [tendsto_nhds_unique (μ.re.m_iUnion hmeas hs) hre_wt,
        tendsto_nhds_unique (μ.im.m_iUnion hmeas hs) him_wt, pairEnorm_coe,
        show WithLp.toLp 2 ![∑' i, (μ.re (s i)).untopD 0, ∑' i, (μ.im (s i)).untopD 0] =
          ∑' i, vec i by
          ext j; fin_cases j
          · simpa [p0, hp0] using (p0.map_tsum hsumm_vec).symm
          · simpa [p1, hp1] using (p1.map_tsum hsumm_vec).symm]
      exact eNorm_tsum_le_tsum_eNorm

/-- Total variation `|μ| : Measure Ω` of an extended `𝕜`-measure `μ : KMeasure Ω 𝕜`. -/
noncomputable def totalVariation (μ : KMeasure Ω 𝕜) : Measure Ω :=
  preVariation (fun s ↦ pairEnorm (μ.re s, μ.im s))
    (isSigmaSubadditiveSetFun_kMeasure μ) (by simp)

private lemma totalVariation_eq_preVariation (μ : KMeasure Ω 𝕜) :
    μ.totalVariation = preVariation (fun s ↦ pairEnorm (μ.re s, μ.im s))
      (isSigmaSubadditiveSetFun_kMeasure μ) (by simp) := by
  rw [totalVariation]

private lemma measure_sPc_eq_zero (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    let P := (measureToExtended μ).exists_compl_positive_negative.choose
    measureToExtended μ (s ∩ Pᶜ) = 0 ∧ μ (s ∩ Pᶜ) = 0 := by
  let ν := measureToExtended μ
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  have hsub : s ∩ Pᶜ ⊆ Pᶜ := Set.inter_subset_right
  have hsPc_le : ν (s ∩ Pᶜ) ≤ 0 := by
    simpa using VectorMeasure.subset_le_of_restrict_le_restrict ν 0 hP.1.compl hP.2.2.1 hsub
  have hsPc_ge : (0 : WithTop ℝ) ≤ ν (s ∩ Pᶜ) := by
    change (0 : WithTop ℝ) ≤ measureToExtended μ (s ∩ Pᶜ)
    rw [measureToExtended_apply_measurable μ (hs.inter hP.1.compl),
      ennrealToWithTopReal_def]
    split_ifs; · exact le_top
    · exact WithTop.coe_le_coe.mpr ENNReal.toReal_nonneg
  have hsPc_zero : measureToExtended μ (s ∩ Pᶜ) = 0 := le_antisymm hsPc_le hsPc_ge
  refine ⟨hsPc_zero, ?_⟩
  rw [measureToExtended_apply_measurable μ (hs.inter hP.1.compl),
    ennrealToWithTopReal_def] at hsPc_zero
  split_ifs at hsPc_zero with htop
  · exact False.elim (WithTop.top_ne_zero hsPc_zero)
  · exact (ENNReal.toReal_eq_zero_iff _).mp (WithTop.coe_inj.mp hsPc_zero) |>.resolve_right htop

private lemma posPart_ofExtendedSignedMeasure_eq (μ : Measure Ω) :
    (measureToExtended μ).posPart = μ := by
  let ν := measureToExtended μ
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  ext s hs
  rw [posPart_apply ν hs]
  have hμ_sPc := (measure_sPc_eq_zero μ hs).2
  have hμ_eq : μ (s ∩ P) = μ s := by
    have hdisj : Disjoint (s ∩ P) (s ∩ Pᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have hu := measure_union (μ := μ) hdisj (hs.inter hP.1.compl)
    rw [Set.inter_union_compl, hμ_sPc, add_zero] at hu
    exact hu.symm
  change withTopToENNReal (measureToExtended μ (s ∩ P)) = μ s
  rw [measureToExtended_apply_measurable μ (hs.inter hP.1), hμ_eq]
  by_cases htop : μ s = ∞ <;> simp [ennrealToWithTopReal_def, htop, ENNReal.ofReal_toReal]

private lemma negPart_ofExtendedSignedMeasure_eq_zero (μ : Measure Ω) :
    (measureToExtended μ).negPart = 0 := by
  let ν := measureToExtended μ
  ext s hs
  have hreal := negPart_real_apply ν hs
  change ((ν.negPart.real s : ℝ) : WithTop ℝ) =
    -ν (s ∩ ν.exists_compl_positive_negative.chooseᶜ) at hreal
  rw [(measure_sPc_eq_zero μ hs).1, neg_zero] at hreal
  simpa using (measureReal_eq_zero_iff (μ := ν.negPart) (s := s)).mp (WithTop.coe_inj.mp hreal)

@[simp, grind =]
theorem totalVariation_ofMeasure (μ : Measure Ω) :
    (ofMeasure (𝕜 := 𝕜) μ).totalVariation = μ := by
  ext s hs
  rw [totalVariation_eq_preVariation, preVariation_apply,
    VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply, preVariationFun_apply _ hs]
  have hterm : ∀ t : Set Ω, MeasurableSet t →
      pairEnorm ((ofMeasure (𝕜 := 𝕜) μ).re t, (ofMeasure (𝕜 := 𝕜) μ).im t) = μ t := by
    intro t ht
    simp only [ofMeasure_re, ofMeasure_im, zero_apply,
      measureToExtended_apply_measurable μ ht]
    by_cases htop : μ t = ∞
    · simp [ennrealToWithTopReal_def, htop]
    · simp only [ennrealToWithTopReal_def, htop, ↓reduceIte]
      change pairEnorm (((μ t).toReal : WithTop ℝ), ((0 : ℝ) : WithTop ℝ)) = μ t
      rw [pairEnorm_coe_apply, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  apply le_antisymm
  · refine iSup_le fun P ↦ ?_
    calc
      ∑ p ∈ P.parts, pairEnorm ((ofMeasure (𝕜 := 𝕜) μ).re p.1, (ofMeasure (𝕜 := 𝕜) μ).im p.1)
        = ∑ p ∈ P.parts, μ p.1 := Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2
      _ = μ (⋃ p ∈ P.parts, p.1) := by
        rw [measure_biUnion_finset]
        · intro p hp q hq hpq
          have hdisj : Disjoint p q := P.disjoint hp hq hpq
          rw [disjoint_iff, Subtype.ext_iff] at hdisj
          exact Set.disjoint_iff_inter_eq_empty.mpr hdisj
        · exact fun p _ ↦ p.2
      _ ≤ μ s := measure_mono (Set.iUnion₂_subset fun p hp ↦ P.le hp)
  · classical
    by_cases hs0 : s = ∅; · simp [hs0]
    let s_sub : Subtype MeasurableSet := ⟨s, hs⟩
    let P := Finpartition.indiscrete (a := s_sub) (fun h ↦ hs0 (congrArg Subtype.val h))
    have hP : ∑ p ∈ P.parts, pairEnorm ((ofMeasure (𝕜 := 𝕜) μ).re p.1,
        (ofMeasure (𝕜 := 𝕜) μ).im p.1) = μ s := by
      rw [Finpartition.indiscrete_parts, Finset.sum_singleton]; exact hterm s hs
    exact hP ▸ le_iSup (fun Q : Finpartition s_sub ↦
      ∑ p ∈ Q.parts, pairEnorm ((ofMeasure (𝕜 := 𝕜) μ).re p.1,
        (ofMeasure (𝕜 := 𝕜) μ).im p.1)) P

private lemma pairEnorm_symm (x y : WithTop ℝ) : pairEnorm (x, y) = pairEnorm (y, x) := by
  cases x <;> cases y <;> simp [add_comm]

private lemma jordan_component_le_two_smul {ν η : ExtendedSignedMeasure Ω} {tv : Measure Ω}
    (hsingle : ∀ {t : Set Ω}, MeasurableSet t → pairEnorm (ν t, η t) ≤ tv t) :
    ν.posPart + ν.negPart ≤ 2 • tv := by
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [add_apply, smul_apply, two_smul]
  let P := ν.exists_compl_positive_negative.choose
  have hP := ν.exists_compl_positive_negative.choose_spec
  refine add_le_add ?_ ?_
  · rw [posPart_apply ν ht]
    refine (?_ : withTopToENNReal (ν (t ∩ P)) ≤ pairEnorm (ν (t ∩ P), η (t ∩ P))).trans
      ((hsingle (ht.inter hP.1)).trans (measure_mono Set.inter_subset_left))
    cases ν (t ∩ P) with
    | top => simp
    | coe a =>
      cases η (t ∩ P) with
      | top => simp
      | coe b =>
        rw [withTopToENNReal_coe, pairEnorm_coe_apply]
        exact ENNReal.ofReal_le_ofReal <| (le_abs_self a).trans <|
          (Real.sqrt_sq_eq_abs a).symm.trans_le <|
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  · have hneg := negPart_real_apply ν ht
    have htPc_ne := subset_ne_top_of_ne_top ν hP.1.compl (ht.inter hP.1.compl)
      Set.inter_subset_right hP.2.2.2
    lift ν (t ∩ Pᶜ) to ℝ using htPc_ne with a ha
    change ((ν.negPart.real t : ℝ) : WithTop ℝ) = -ν (t ∩ Pᶜ) at hneg
    rw [← ha, ← withTop_coe_neg, WithTop.coe_inj] at hneg
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν.negPart t), ← measureReal_def, hneg]
    refine (?_ : ENNReal.ofReal (-a) ≤ pairEnorm (ν (t ∩ Pᶜ), η (t ∩ Pᶜ))).trans
      ((hsingle (ht.inter hP.1.compl)).trans (measure_mono Set.inter_subset_left))
    rw [← ha]
    cases η (t ∩ Pᶜ) with
    | top => simp
    | coe b =>
      rw [pairEnorm_coe_apply]
      exact ENNReal.ofReal_le_ofReal <| (neg_le_abs a).trans <|
        (Real.sqrt_sq_eq_abs a).symm.trans_le <|
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))

private lemma jordanParts_le_and_totalVariation_le (μ : KMeasure Ω 𝕜) :
    μ.re.posPart + μ.re.negPart ≤ 2 • μ.totalVariation ∧
      μ.im.posPart + μ.im.negPart ≤ 2 • μ.totalVariation ∧
      μ.totalVariation ≤ μ.re.posPart + μ.re.negPart + μ.im.posPart + μ.im.negPart := by
  let f_enorm : Set Ω → ℝ≥0∞ := fun s ↦ pairEnorm (μ.re s, μ.im s)
  have hsingle : ∀ {t : Set Ω} (ht : MeasurableSet t), f_enorm t ≤ μ.totalVariation t := by
    intro t ht
    classical
    by_cases ht0 : t = ∅; · simp [f_enorm, ht0]
    rw [totalVariation_eq_preVariation, preVariation_apply,
      VectorMeasure.ennrealToMeasure_apply ht, ennrealPreVariation_apply]
    let P := Finpartition.indiscrete (a := (⟨t, ht⟩ : Subtype MeasurableSet))
      (fun h ↦ ht0 (congrArg Subtype.val h))
    have hsum := preVariation.sum_le f_enorm ht P
    rwa [Finpartition.indiscrete_parts, Finset.sum_singleton] at hsum
  refine ⟨jordan_component_le_two_smul hsingle,
    jordan_component_le_two_smul (fun ht ↦ (pairEnorm_symm _ _).trans_le (hsingle ht)),
    Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [totalVariation_eq_preVariation, preVariation_apply,
    VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply, preVariationFun_apply _ hs]
  refine iSup_le fun P ↦ ?_
  let M := μ.re.posPart + μ.re.negPart + μ.im.posPart + μ.im.negPart
  have hpart_le : ∀ p : Subtype MeasurableSet, pairEnorm (μ.re p.1, μ.im p.1) ≤ M p.1 := by
    intro ⟨t, ht⟩
    change pairEnorm (μ.re t, μ.im t) ≤
      μ.re.posPart t + μ.re.negPart t + μ.im.posPart t + μ.im.negPart t
    have hre_j := μ.re.apply_eq_posPart_sub_negPart ht
    have him_j := μ.im.apply_eq_posPart_sub_negPart ht
    by_cases hre_top : μ.re.posPart t = ∞; · simp [hre_top]
    by_cases him_top : μ.im.posPart t = ∞; · simp [him_top]
    simp only [ennrealToWithTopReal_def, hre_top, him_top, ↓reduceIte, ← withTop_coe_sub,
      ← measureReal_def] at hre_j him_j
    rw [hre_j, him_j, pairEnorm_coe_apply]
    let S := μ.re.posPart.real t + μ.re.negPart.real t +
        μ.im.posPart.real t + μ.im.negPart.real t
    have hS0 : 0 ≤ S := by dsimp [S]; positivity
    have hsqrt_le : Real.sqrt ((μ.re.posPart.real t - μ.re.negPart.real t) ^ 2 +
          (μ.im.posPart.real t - μ.im.negPart.real t) ^ 2) ≤ S := by
      rw [← Real.sqrt_sq hS0]
      refine Real.sqrt_le_sqrt ?_
      dsimp [S]
      nlinarith [measureReal_nonneg (μ := μ.re.posPart) (s := t),
        measureReal_nonneg (μ := μ.re.negPart) (s := t),
        measureReal_nonneg (μ := μ.im.posPart) (s := t),
        measureReal_nonneg (μ := μ.im.negPart) (s := t)]
    refine (ENNReal.ofReal_le_ofReal hsqrt_le).trans_eq ?_
    dsimp [S]
    repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [measureReal_def, ENNReal.ofReal_toReal, hre_top, him_top,
      measure_ne_top μ.re.negPart t, measure_ne_top μ.im.negPart t]
  calc
    ∑ p ∈ P.parts, pairEnorm (μ.re p.1, μ.im p.1)
      ≤ ∑ p ∈ P.parts, M p.1 := Finset.sum_le_sum fun p _ ↦ hpart_le p
    _ = M (⋃ p ∈ P.parts, p.1) := by
      rw [measure_biUnion_finset]
      · intro p hp q hq hpq
        have hdisj : Disjoint p q := P.disjoint hp hq hpq
        rw [disjoint_iff, Subtype.ext_iff] at hdisj
        exact Set.disjoint_iff_inter_eq_empty.mpr hdisj
      · exact fun p _ ↦ p.2
    _ ≤ M s := measure_mono (Set.iUnion₂_subset fun p hp ↦ P.le hp)

/-- Integrability against `μ.totalVariation` iff integrable against all four Jordan parts. -/
theorem integrable_totalVariation_iff {E : Type*} [NormedAddCommGroup E]
    (μ : KMeasure Ω 𝕜) (f : Ω → E) :
    Integrable f μ.totalVariation ↔
      Integrable f μ.re.posPart ∧ Integrable f μ.re.negPart ∧
        Integrable f μ.im.posPart ∧ Integrable f μ.im.negPart := by
  obtain ⟨hre, him, htv⟩ := jordanParts_le_and_totalVariation_le μ
  have h2eq : (2 : ℕ) • μ.totalVariation = (2 : ℝ≥0∞) • μ.totalVariation := by
    ext s hs; simp [two_smul]
  refine ⟨fun hf ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦
    (((h1.add_measure h2).add_measure h3).add_measure h4).mono_measure htv⟩
  have hf2 : Integrable f ((2 : ℝ≥0∞) • μ.totalVariation) := hf.smul_measure (by simp)
  have hre_int := hf2.mono_measure (h2eq ▸ hre)
  have him_int := hf2.mono_measure (h2eq ▸ him)
  exact ⟨hre_int.left_of_add_measure, hre_int.right_of_add_measure,
    him_int.left_of_add_measure, him_int.right_of_add_measure⟩

/-- Integral of `f : Ω → E` with respect to an extended `𝕜`-measure `μ : KMeasure Ω 𝕜`. -/
noncomputable def integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (μ : KMeasure Ω 𝕜) (f : Ω → E) : E :=
  (∫ x, f x ∂μ.re.posPart - ∫ x, f x ∂μ.re.negPart) +
    (RCLike.I : 𝕜) • (∫ x, f x ∂μ.im.posPart - ∫ x, f x ∂μ.im.negPart)

theorem integral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (μ : KMeasure Ω 𝕜) (f : Ω → E) :
    μ.integral f =
      (∫ x, f x ∂μ.re.posPart - ∫ x, f x ∂μ.re.negPart) +
        (RCLike.I : 𝕜) • (∫ x, f x ∂μ.im.posPart - ∫ x, f x ∂μ.im.negPart) := by
  rw [integral]

@[simp, grind =]
theorem integral_ofMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (μ : Measure Ω) (f : Ω → E) :
    (ofMeasure (𝕜 := 𝕜) μ).integral f = ∫ x, f x ∂μ := by
  have h0_eq : measureToExtended (0 : Measure Ω) = 0 := by
    ext s hs; simp [hs, ennrealToWithTopReal_def]
  have h0_pos : (0 : ExtendedSignedMeasure Ω).posPart = 0 := by
    rw [← h0_eq]; exact posPart_ofExtendedSignedMeasure_eq 0
  have h0_neg : (0 : ExtendedSignedMeasure Ω).negPart = 0 := by
    rw [← h0_eq]; exact negPart_ofExtendedSignedMeasure_eq_zero 0
  simp [integral_def, posPart_ofExtendedSignedMeasure_eq,
    negPart_ofExtendedSignedMeasure_eq_zero, h0_pos, h0_neg]

private lemma jordanParts_signedMeasureToExtended (σ : SignedMeasure Ω) :
    (signedMeasureToExtended σ).posPart = σ.toJordanDecomposition.posPart ∧
      (signedMeasureToExtended σ).negPart = σ.toJordanDecomposition.negPart := by
  set ν := signedMeasureToExtended σ
  have hfin_ν : ν.posPart Set.univ ≠ ∞ := by
    rw [posPart_apply ν MeasurableSet.univ, Set.univ_inter, signedMeasureToExtended_apply]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ν.posPart := ⟨lt_top_iff_ne_top.mpr hfin_ν⟩
  let j : JordanDecomposition Ω := ⟨ν.posPart, ν.negPart, ν.mutuallySingular_posPart_negPart⟩
  have hj : j.toSignedMeasure = σ := by
    ext s hs
    have h1 := ν.apply_eq_posPart_sub_negPart hs
    rw [signedMeasureToExtended_apply, ennrealToWithTopReal_def,
      ite_eq_right (measure_ne_top ν.posPart s), ← measureReal_def,
      ← withTop_coe_sub, WithTop.coe_inj] at h1
    dsimp [JordanDecomposition.toSignedMeasure, j]
    rw [Measure.toSignedMeasure_sub_apply hs, h1]
  have heq : j = σ.toJordanDecomposition := JordanDecomposition.toSignedMeasure_injective
    (hj.trans σ.toSignedMeasure_toJordanDecomposition.symm)
  exact ⟨by simpa [j] using congrArg JordanDecomposition.posPart heq,
    by simpa [j] using congrArg JordanDecomposition.negPart heq⟩

@[simp, grind =]
theorem posPart_signedMeasureToExtended (σ : SignedMeasure Ω) :
    (signedMeasureToExtended σ).posPart = σ.toJordanDecomposition.posPart :=
  (jordanParts_signedMeasureToExtended σ).1

@[simp, grind =]
theorem negPart_signedMeasureToExtended (σ : SignedMeasure Ω) :
    (signedMeasureToExtended σ).negPart = σ.toJordanDecomposition.negPart :=
  (jordanParts_signedMeasureToExtended σ).2

/-- Total variation of `ofSignedMeasure σ` equals `σ.totalVariation`. -/
@[simp, grind =]
theorem totalVariation_ofSignedMeasure (σ : SignedMeasure Ω) :
    (ofSignedMeasure (𝕜 := 𝕜) σ).totalVariation = σ.totalVariation := by
  have hfn : (fun t ↦ pairEnorm ((ofSignedMeasure (𝕜 := 𝕜) σ).re t,
      (ofSignedMeasure (𝕜 := 𝕜) σ).im t)) = fun t ↦ ‖σ t‖ₑ := funext fun t ↦ by
    simp only [ofSignedMeasure_re, ofSignedMeasure_im, zero_apply, signedMeasureToExtended_apply]
    change pairEnorm ((σ t : WithTop ℝ), ((0 : ℝ) : WithTop ℝ)) = ‖σ t‖ₑ
    rw [pairEnorm_coe_apply, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      ← Real.norm_eq_abs, ofReal_norm]
  rw [σ.totalVariation_eq_variation]
  ext s hs
  rw [totalVariation_eq_preVariation, preVariation_apply,
    VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply,
    VectorMeasure.variation, preVariation_apply,
    VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply]
  simp_rw [hfn]

/-- For any finite `VectorMeasure Ω 𝕜`, `(ofVectorMeasure v).totalVariation` is a finite measure. -/
instance instIsFiniteMeasureTotalVariationOfVectorMeasure (v : VectorMeasure Ω 𝕜) :
    IsFiniteMeasure (ofVectorMeasure v).totalVariation := by
  refine ⟨lt_of_le_of_lt
    ((jordanParts_le_and_totalVariation_le (ofVectorMeasure v)).2.2 Set.univ) ?_⟩
  simp only [ofVectorMeasure_re, ofVectorMeasure_im, posPart_signedMeasureToExtended,
    negPart_signedMeasureToExtended, FunLike.coe_add, Pi.add_apply]
  finiteness

/-- Integral against `ofSignedMeasure σ` in terms of the Jordan parts of `σ`. -/
theorem integral_ofSignedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (σ : SignedMeasure Ω) (f : Ω → E) :
    (ofSignedMeasure (𝕜 := 𝕜) σ).integral f =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  have h0_eq : signedMeasureToExtended (0 : SignedMeasure Ω) = 0 := by ext s; simp
  have h0_pos : (0 : ExtendedSignedMeasure Ω).posPart = 0 := by
    rw [← h0_eq, posPart_signedMeasureToExtended, SignedMeasure.toJordanDecomposition_zero]; rfl
  have h0_neg : (0 : ExtendedSignedMeasure Ω).negPart = 0 := by
    rw [← h0_eq, negPart_signedMeasureToExtended, SignedMeasure.toJordanDecomposition_zero]; rfl
  simp [integral_def, h0_pos, h0_neg]

/-- Integrability helper for `signedMeasureToExtended (α.toSignedMeasure - β.toSignedMeasure)` on a
finite discrete measurable space. -/
theorem signedMeasureToExtended_sub_finite_integral [Finite Ω] [MeasurableSingletonClass Ω]
    (α β : Measure Ω) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Ω → E) :
    let σ := α.toSignedMeasure - β.toSignedMeasure
    IsFiniteMeasure (signedMeasureToExtended σ).posPart ∧
      ∫ x, v x ∂(signedMeasureToExtended σ).posPart -
        ∫ x, v x ∂(signedMeasureToExtended σ).negPart =
        ∫ x, v x ∂α - ∫ x, v x ∂β := by
  set σ := α.toSignedMeasure - β.toSignedMeasure
  have hIfin : IsFiniteMeasure (signedMeasureToExtended σ).posPart := by
    rw [posPart_signedMeasureToExtended]; infer_instance
  refine ⟨hIfin, ?_⟩
  set ν := signedMeasureToExtended σ
  have hmeas_eq : ν.posPart + β = ν.negPart + α := by
    ext s hs
    have hj := ν.apply_eq_posPart_sub_negPart hs
    rw [signedMeasureToExtended_apply, ennrealToWithTopReal_def,
      ite_eq_right (measure_ne_top ν.posPart s), ← measureReal_def,
      ← withTop_coe_sub, WithTop.coe_inj, sub_apply,
      Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable hs] at hj
    have hsum_real : ν.posPart.real s + β.real s = ν.negPart.real s + α.real s := by linarith
    rw [add_apply, add_apply,
      ← ENNReal.ofReal_toReal (measure_ne_top ν.posPart s),
      ← ENNReal.ofReal_toReal (measure_ne_top β s),
      ← ENNReal.ofReal_toReal (measure_ne_top ν.negPart s),
      ← ENNReal.ofReal_toReal (measure_ne_top α s),
      ← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, hsum_real]
  have h1 := integral_add_measure (f := v)
    (Integrable.of_finite (μ := ν.posPart)) (Integrable.of_finite (μ := β))
  have h2 := integral_add_measure (f := v)
    (Integrable.of_finite (μ := ν.negPart)) (Integrable.of_finite (μ := α))
  rw [hmeas_eq] at h1
  have heq := h1.symm.trans h2
  rw [add_comm (∫ x, v x ∂ν.negPart)] at heq
  exact sub_eq_sub_iff_add_eq_add.mpr heq

@[simp, grind =]
theorem integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (μ : KMeasure Ω 𝕜) : μ.integral (0 : Ω → E) = 0 := by simp [integral_def]

@[simp]
private lemma integral_fun_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (μ : KMeasure Ω 𝕜) : (μ.integral fun _ ↦ (0 : E)) = 0 :=
  integral_zero μ

theorem integral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (μ : KMeasure Ω 𝕜) {f g : Ω → E}
    (hf : Integrable f μ.totalVariation) (hg : Integrable g μ.totalVariation) :
    μ.integral (f + g) = μ.integral f + μ.integral g := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := (integrable_totalVariation_iff μ f).mp hf
  obtain ⟨hg1, hg2, hg3, hg4⟩ := (integrable_totalVariation_iff μ g).mp hg
  simp only [integral_def, Pi.add_apply, MeasureTheory.integral_add hf1 hg1,
    MeasureTheory.integral_add hf2 hg2, MeasureTheory.integral_add hf3 hg3,
    MeasureTheory.integral_add hf4 hg4]
  rw [show (∫ x, f x ∂μ.im.posPart + ∫ x, g x ∂μ.im.posPart) -
        (∫ x, f x ∂μ.im.negPart + ∫ x, g x ∂μ.im.negPart) =
      (∫ x, f x ∂μ.im.posPart - ∫ x, f x ∂μ.im.negPart) +
        (∫ x, g x ∂μ.im.posPart - ∫ x, g x ∂μ.im.negPart) by abel, smul_add]
  abel

/-- `𝕜`-linearity (homogeneity) of `KMeasure.integral`. -/
theorem integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (μ : KMeasure Ω 𝕜) (c : 𝕜) (f : Ω → E) :
    μ.integral (c • f) = c • μ.integral f := by
  let L : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ 𝕜 c
  have hcomm : ∀ ν : Measure Ω, ∫ x, c • f x ∂ν = c • ∫ x, f x ∂ν := fun ν ↦ by
    by_cases hc : c = 0
    · simp [hc]
    · have hanti : AntilipschitzWith (‖c‖₊⁻¹) L :=
        AntilipschitzWith.of_le_mul_dist fun x y ↦ by
          simp only [L, ContinuousLinearMap.lsmul_apply, dist_eq_norm, ← smul_sub, norm_smul,
            NNReal.coe_inv, coe_nnNorm]
          rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
      exact (L.integral_comp_comm' hanti f : ∫ x, L (f x) ∂ν = L (∫ x, f x ∂ν))
  simp only [integral_def, Pi.smul_apply, hcomm, smul_sub, smul_add, smul_comm c (RCLike.I : 𝕜)]

private lemma integrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (ν : Measure Ω) (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha iht =>
    have hfn : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).add
      (iht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (μ : KMeasure Ω 𝕜) (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ.totalVariation) :
    μ.integral (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.integral (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hsum_fn : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    have h_int_t : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ.totalVariation :=
      integrable_finset_sum_aux μ.totalVariation t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hsum_fn, integral_add μ (hf a (Finset.mem_insert_self a t)) h_int_t,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Continuous `𝕜`-linear maps commute with `KMeasure.integral` for integrable functions. -/
theorem integral_comp_comm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]
    (L : E →L[𝕜] F) (μ : KMeasure Ω 𝕜) {f : Ω → E}
    (hf : Integrable f μ.totalVariation) :
    L (μ.integral f) = μ.integral (L ∘ f) := by
  obtain ⟨h1, h2, h3, h4⟩ := (integrable_totalVariation_iff μ f).mp hf
  let LR : E →L[ℝ] F := L.restrictScalars ℝ
  have hc1 : L (∫ x, f x ∂μ.re.posPart) = ∫ x, L (f x) ∂μ.re.posPart :=
    (LR.integral_comp_comm h1).symm
  have hc2 : L (∫ x, f x ∂μ.re.negPart) = ∫ x, L (f x) ∂μ.re.negPart :=
    (LR.integral_comp_comm h2).symm
  have hc3 : L (∫ x, f x ∂μ.im.posPart) = ∫ x, L (f x) ∂μ.im.posPart :=
    (LR.integral_comp_comm h3).symm
  have hc4 : L (∫ x, f x ∂μ.im.negPart) = ∫ x, L (f x) ∂μ.im.negPart :=
    (LR.integral_comp_comm h4).symm
  simp only [integral_def, Function.comp_apply, map_add, map_sub, L.map_smul, hc1, hc2, hc3, hc4]

/-- Integral of the constant function `1 : Ω → 𝕜` against `μ : KMeasure Ω 𝕜`. -/
theorem integral_const_one (μ : KMeasure Ω 𝕜) :
    μ.integral (fun _ ↦ (1 : 𝕜)) =
      ((μ.re.posPart.real Set.univ - μ.re.negPart.real Set.univ : ℝ) : 𝕜) +
        (RCLike.I : 𝕜) *
          ((μ.im.posPart.real Set.univ - μ.im.negPart.real Set.univ : ℝ) : 𝕜) := by
  simp only [integral_def, MeasureTheory.integral_const, RCLike.real_smul_eq_coe_mul, mul_one,
    smul_eq_mul]
  push_cast; ring

end Basic

end KMeasure

end Papers.arxiv_2511_15425
