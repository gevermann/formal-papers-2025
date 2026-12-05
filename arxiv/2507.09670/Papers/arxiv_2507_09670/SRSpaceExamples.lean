module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09670.Preliminaries
public import Papers.arxiv_2507_09670.PseudocompactEmbeddings
public import Papers.arxiv_2507_09670.OmegaOneProducts
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.Compactness.CorsonSigma
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import PaperLib.Topology.Cardinal.ProductWeightCellularity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Pseudocompact Non-Countably-Compact $s_{\mathbb{R}}$-Space Counterexample (Remark `rem:kR-1` (ii))

This module formalizes Remark `rem:kR-1` (ii) (lines 748--752) of Gabriyelyan and Reznichenko,
*"Functions on products $X \times Y$ with applications to Ascoli spaces,
$k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces"* (`arXiv:2507.09670`), proving all results
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`rem_kR_1_ii` (`\label{rem:kR-1}` (ii))**: for
  $Y = [0, 1]^{\omega_1} \setminus \{\mathbf{0}\}$, $Y$ is a locally compact, pseudocompact,
  non-countably-compact space of weight $\aleph_1$, and $X = Y^{\omega_1}$ is a pseudocompact
  $s_{\mathbb{R}}$-space of weight $\aleph_1$ containing a closed copy of $\mathbb{N}^{\omega_1}$
  and hence not a $k$-space (`¬ CompactlyGeneratedSpace X`).
-/

public section

namespace Papers.arxiv_2507_09670

open TopologicalSpace Filter Topology Set
open scoped Cardinal

section PuncturedTychonoffCubePower

private abbrev OmegaOneIdx : Type := (Cardinal.aleph.{0} 1).out

private abbrev PuncturedCubeOmegaOne : Type :=
  {y : OmegaOneIdx → unitInterval // y ≠ 0}

private noncomputable def puncturedCubeNatSeq (e : ℕ ↪ OmegaOneIdx) (n : ℕ) :
    PuncturedCubeOmegaOne :=
  ⟨Set.indicator {e n} (fun _ ↦ (1 : unitInterval)), fun h ↦ by
    have h0 := congrFun h (e n)
    simp at h0⟩

private lemma puncturedCubeNatSeq_injective (e : ℕ ↪ OmegaOneIdx) :
    Function.Injective (puncturedCubeNatSeq e) := by
  intro n m h
  have h0 := congrArg (fun y : PuncturedCubeOmegaOne ↦ y.1 (e n)) h
  simp [puncturedCubeNatSeq] at h0
  by_cases heq : e n = e m
  · exact e.injective heq
  · simp [heq] at h0

private lemma isClosed_range_puncturedCubeNatSeq (e : ℕ ↪ OmegaOneIdx) :
    IsClosed (Set.range (puncturedCubeNatSeq e)) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun y hy_cl ↦ ?_) subset_closure
  have hy_ne : ∃ i₀ : OmegaOneIdx, y.1 i₀ ≠ 0 := Function.ne_iff.mp y.2
  obtain ⟨i₀, hi₀⟩ := hy_ne
  have hi₀_pos : (0 : ℝ) < (y.1 i₀ : ℝ) :=
    lt_of_le_of_ne (y.1 i₀).2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hi₀))
  let U : Set PuncturedCubeOmegaOne := {z | (0 : ℝ) < (z.1 i₀ : ℝ)}
  have hUo : IsOpen U :=
    isOpen_lt continuous_const
      (continuous_subtype_val.comp ((continuous_apply i₀).comp continuous_subtype_val))
  obtain ⟨z, hzU, n, rfl⟩ := mem_closure_iff_nhds.mp hy_cl U (hUo.mem_nhds hi₀_pos)
  have hi₀_eq : i₀ = e n := by
    by_contra hne
    change (0 : ℝ) < ((puncturedCubeNatSeq e n).1 i₀ : ℝ) at hzU
    simp [puncturedCubeNatSeq, hne] at hzU
  by_contra hy_not
  have hUo' : IsOpen (U \ {puncturedCubeNatSeq e n}) := hUo.sdiff isClosed_singleton
  have hy_mem' : y ∈ U \ {puncturedCubeNatSeq e n} :=
    ⟨hi₀_pos, fun heq ↦ hy_not ⟨n, heq.symm⟩⟩
  obtain ⟨w, ⟨hwU, hw_ne⟩, m, rfl⟩ :=
    mem_closure_iff_nhds.mp hy_cl _ (hUo'.mem_nhds hy_mem')
  have hnm : n = m := by
    by_contra hne
    change (0 : ℝ) < ((puncturedCubeNatSeq e m).1 i₀ : ℝ) at hwU
    rw [hi₀_eq] at hwU
    simp [puncturedCubeNatSeq, e.injective.ne hne] at hwU
  exact hw_ne (congrArg (puncturedCubeNatSeq e) hnm.symm)

private lemma isClosedEmbedding_puncturedCubeNatSeq (e : ℕ ↪ OmegaOneIdx) :
    IsClosedEmbedding (puncturedCubeNatSeq e) := by
  refine ⟨⟨isInducing_iff_nhds.mpr fun n ↦ ?_, puncturedCubeNatSeq_injective e⟩,
    isClosed_range_puncturedCubeNatSeq e⟩
  rw [nhds_discrete]
  refine le_antisymm
    (fun S hS ↦ by
      obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
      have hmemT : puncturedCubeNatSeq e n ∈ T := mem_of_mem_nhds hT
      exact hTS hmemT)
    (le_pure_iff.mpr ?_)
  let U : Set PuncturedCubeOmegaOne := {z | (1 / 2 : ℝ) < (z.1 (e n) : ℝ)}
  have hUo : IsOpen U :=
    isOpen_lt continuous_const
      (continuous_subtype_val.comp ((continuous_apply (e n)).comp continuous_subtype_val))
  have hnU : puncturedCubeNatSeq e n ∈ U := by
    change (1 / 2 : ℝ) < ((puncturedCubeNatSeq e n).1 (e n) : ℝ)
    simp [puncturedCubeNatSeq]
    norm_num
  refine mem_comap.mpr ⟨U, hUo.mem_nhds hnU, fun m hmU ↦ ?_⟩
  simp only [mem_singleton_iff]
  by_contra hne
  change (1 / 2 : ℝ) < ((puncturedCubeNatSeq e m).1 (e n) : ℝ) at hmU
  simp [puncturedCubeNatSeq, Ne.symm hne] at hmU
  norm_num at hmU

private lemma not_countablyCompactSpace_puncturedCube :
    ¬ CountablyCompactSpace PuncturedCubeOmegaOne := by
  intro hcc
  have hΩ₁_inf : Infinite OmegaOneIdx := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_out]
    exact Cardinal.aleph0_le_aleph 1
  let e : ℕ ↪ OmegaOneIdx := Infinite.natEmbedding OmegaOneIdx
  have hcomp : IsCountablyCompact (Set.range (puncturedCubeNatSeq e)) :=
    (isClosed_range_puncturedCubeNatSeq e).isCountablyCompact
  obtain ⟨y, hy_rng, hy_cl⟩ := hcomp.seq_clusterPt (puncturedCubeNatSeq e)
    (Eventually.of_forall fun n ↦ mem_range_self n)
  obtain ⟨n₀, rfl⟩ := hy_rng
  have hnhds : {z : PuncturedCubeOmegaOne | (1 / 2 : ℝ) < (z.1 (e n₀) : ℝ)} ∈
      𝓝 (puncturedCubeNatSeq e n₀) := by
    refine (isOpen_lt continuous_const (continuous_subtype_val.comp
      ((continuous_apply (e n₀)).comp continuous_subtype_val))).mem_nhds ?_
    change (1 / 2 : ℝ) < ((puncturedCubeNatSeq e n₀).1 (e n₀) : ℝ)
    simp [puncturedCubeNatSeq]
    norm_num
  have hfreq := mapClusterPt_iff_frequently.mp hy_cl _ hnhds
  obtain ⟨m, hm_gt, hmU⟩ := frequently_atTop.mp hfreq (n₀ + 1)
  change (1 / 2 : ℝ) < ((puncturedCubeNatSeq e m).1 (e n₀) : ℝ) at hmU
  simp [puncturedCubeNatSeq, (Nat.ne_of_gt hm_gt).symm] at hmU
  norm_num at hmU

private lemma isPseudocompact_puncturedCube : IsPseudocompact PuncturedCubeOmegaOne := by
  classical
  rw [← feeblyCompactSpace_iff_isPseudocompact, feeblyCompactSpace_iff_exists_clusterPt_open]
  intro U hUo hUne
  let S : Set (OmegaOneIdx → unitInterval) := countableSupportCube OmegaOneIdx
  have hS_dense : Dense {y : PuncturedCubeOmegaOne | y.1 ∈ S} := by
    rw [dense_iff_closure_eq]
    ext y
    simp only [mem_univ, iff_true, mem_closure_iff_nhds]
    intro W hW
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hW
    obtain ⟨V, hVy, hVW⟩ := hW
    rw [nhds_pi, Filter.mem_pi'] at hVy
    obtain ⟨F, G, hG, hFG⟩ := hVy
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp y.2
    let F' : Finset OmegaOneIdx := insert i₀ F
    let s : OmegaOneIdx → unitInterval := fun i ↦ if i ∈ F' then y.1 i else 0
    have hs_ne : s ≠ 0 := fun h0 ↦ hi₀ (by
      have := congrFun h0 i₀
      simpa [s, F'] using this)
    have hsS : s ∈ S := by
      rw [mem_countableSupportCube_iff]
      refine F'.finite_toSet.countable.mono fun i hi ↦ ?_
      change s i ≠ 0 at hi
      by_contra hiF
      have hnot : i ∉ F' := hiF
      exact hi (ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h))
    refine ⟨⟨s, hs_ne⟩, hVW (hFG fun i hi ↦ ?_), hsS⟩
    have hsi : s i = y.1 i :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_insert_of_mem hi))
    change s i ∈ G i
    rw [hsi]
    exact mem_of_mem_nhds (hG i)
  have hex_step : ∀ n : ℕ, ∃ (y : PuncturedCubeOmegaOne) (F : Finset OmegaOneIdx),
      y.1 ∈ S ∧
      (∀ z : PuncturedCubeOmegaOne, (∀ i ∈ F, z.1 i = y.1 i) → z ∈ U n) := by
    intro n
    obtain ⟨y, hyU, hyS⟩ := hS_dense.inter_open_nonempty (U n) (hUo n) (hUne n)
    have hmem : U n ∈ 𝓝 y := (hUo n).mem_nhds hyU
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hmem
    obtain ⟨V, hVy, hVU⟩ := hmem
    rw [nhds_pi, Filter.mem_pi'] at hVy
    obtain ⟨F, G, hG, hFG⟩ := hVy
    refine ⟨y, F, hyS, fun z hz ↦ hVU (hFG fun i hi ↦ ?_)⟩
    rw [hz i hi]
    exact mem_of_mem_nhds (hG i)
  choose y F hyS hyFU using hex_step
  let A : Set OmegaOneIdx :=
    (⋃ n : ℕ, (F n : Set OmegaOneIdx)) ∪ (⋃ n : ℕ, {i : OmegaOneIdx | (y n).1 i ≠ 0})
  have hA_count : A.Countable :=
    (countable_iUnion fun n ↦ (F n).finite_toSet.countable).union
      (countable_iUnion fun n ↦ mem_countableSupportCube_iff.mp (hyS n))
  have hA_ne_univ : A ≠ Set.univ := fun huniv ↦ by
    have hle : #OmegaOneIdx ≤ Cardinal.aleph0.{0} := by
      have h1 : #(Set.univ : Set OmegaOneIdx) = #OmegaOneIdx := Cardinal.mk_univ
      rw [← huniv] at h1
      exact h1 ▸ Cardinal.mk_le_aleph0_iff.mpr hA_count
    rw [Cardinal.mk_out] at hle
    exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
  obtain ⟨i_star, hi_star⟩ := Set.ne_univ_iff_exists_notMem A |>.mp hA_ne_univ
  let z : ℕ → S := fun n ↦ ⟨Function.update (y n).1 i_star 1, by
    rw [mem_countableSupportCube_iff]
    refine ((mem_countableSupportCube_iff.mp (hyS n)).insert i_star).mono fun i hi ↦ ?_
    change Function.update (y n).1 i_star 1 i ≠ 0 at hi
    by_cases h : i = i_star
    · exact Or.inl h
    · rw [Function.update_of_ne h] at hi
      exact Or.inr hi⟩
  have hS_seq : SeqCompactSpace S := seqCompactSpace_countableSupportCube OmegaOneIdx
  obtain ⟨s_lim, -, φ, hφ, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (z n))
  have hs_lim_istar : s_lim.1 i_star = 1 := by
    have hcont : Continuous (fun s : S ↦ s.1 i_star) :=
      (continuous_apply i_star).comp continuous_subtype_val
    have h1 := (hcont.tendsto s_lim).comp hlim
    have hconst : ((fun s : S ↦ s.1 i_star) ∘ z ∘ φ) = fun _ ↦ 1 := funext fun k ↦ by
      simp [z]
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hs_lim_ne : s_lim.1 ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i_star
    rw [hs_lim_istar] at this
    simp at this
  let y_lim : PuncturedCubeOmegaOne := ⟨s_lim.1, hs_lim_ne⟩
  refine ⟨y_lim, fun W hWo hyW ↦ Set.infinite_of_forall_exists_gt fun M ↦ ?_⟩
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
  have hpre_open : IsOpen ((Subtype.val : S → OmegaOneIdx → unitInterval) ⁻¹' V) :=
    hVo.preimage continuous_subtype_val
  have hev := (tendsto_atTop'.mp hlim) _ (hpre_open.mem_nhds hyW)
  obtain ⟨N, hN⟩ := hev
  let k := max N (M + 1)
  have hzk_ne : (z (φ k)).1 ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i_star
    simp [z] at this
  refine ⟨φ k, ⟨⟨(z (φ k)).1, hzk_ne⟩, hN k (le_max_left _ _),
    hyFU (φ k) ⟨(z (φ k)).1, hzk_ne⟩ fun i hiF ↦ ?_⟩,
    Nat.lt_of_succ_le ((le_max_right N (M + 1)).trans (hφ.id_le k))⟩
  have hnot_istar : i ≠ i_star := fun heq ↦
    hi_star (Or.inl (mem_iUnion.mpr ⟨φ k, Finset.mem_coe.mpr (heq ▸ hiF)⟩))
  change (z (φ k)).1 i = (y (φ k)).1 i
  simp [z, hnot_istar]

private lemma topologicalWeight_puncturedCube :
    topologicalWeight PuncturedCubeOmegaOne = Cardinal.aleph.{0} 1 := by
  have hle : topologicalWeight PuncturedCubeOmegaOne ≤ Cardinal.aleph.{0} 1 := by
    have hemb : IsEmbedding (fun (y : PuncturedCubeOmegaOne) (i : OmegaOneIdx) ↦ (y.1 i : ℝ)) :=
      (IsEmbedding.piMap fun _ : OmegaOneIdx ↦ IsEmbedding.subtypeVal).comp
        IsEmbedding.subtypeVal
    have h1 := (topologicalWeight_le_of_isEmbedding hemb).trans
      (topologicalWeight_pi_real_le_max_aleph0 OmegaOneIdx)
    rw [Cardinal.mk_out, max_eq_right (Cardinal.aleph0_le_aleph 1)] at h1
    exact h1
  have hge : Cardinal.aleph.{0} 1 ≤ topologicalWeight PuncturedCubeOmegaOne := by
    classical
    obtain ⟨ℬ, hℬ, hℬ_card⟩ :=
      exists_isTopologicalBasis_card_eq_topologicalWeight PuncturedCubeOmegaOne
    let pt : OmegaOneIdx → PuncturedCubeOmegaOne := fun i ↦
      ⟨fun j ↦ if j = i then 1 else 0, fun h0 ↦ by
        have := congrFun h0 i; simp at this⟩
    let U : OmegaOneIdx → Set PuncturedCubeOmegaOne := fun i ↦ {y | (1 / 2 : ℝ) < (y.1 i : ℝ)}
    have hUo : ∀ i, IsOpen (U i) := fun i ↦
      isOpen_lt continuous_const
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))
    have hptU : ∀ i, pt i ∈ U i := fun i ↦ by
      change (1 / 2 : ℝ) < ((pt i).1 i : ℝ); simp [pt]; norm_num
    have hexB : ∀ i : OmegaOneIdx, ∃ B : ↥ℬ, pt i ∈ B.1 ∧ B.1 ⊆ U i := fun i ↦ by
      obtain ⟨B, hBm, hptB, hBU⟩ := hℬ.isOpen_iff.mp (hUo i) (pt i) (hptU i)
      exact ⟨⟨B, hBm⟩, hptB, hBU⟩
    choose B hB_in hB_sub using hexB
    have hinj : Function.Injective B := by
      intro i₁ i₂ hB_eq
      by_contra hne
      have hU1 := hB_sub i₁ (hB_eq ▸ hB_in i₂)
      change (1 / 2 : ℝ) < ((pt i₂).1 i₁ : ℝ) at hU1
      simp [pt, hne] at hU1
      norm_num at hU1
    rw [← hℬ_card, ← Cardinal.mk_out (Cardinal.aleph.{0} 1)]
    exact Cardinal.mk_le_of_injective hinj
  exact le_antisymm hle hge

private lemma isPseudocompact_pi_puncturedCube :
    IsPseudocompact (OmegaOneIdx → PuncturedCubeOmegaOne) := by
  classical
  rw [← feeblyCompactSpace_iff_isPseudocompact, feeblyCompactSpace_iff_exists_clusterPt_open]
  intro U hUo hUne
  let const1 : PuncturedCubeOmegaOne := ⟨fun _ ↦ 1, fun h0 ↦ by
    have hΩ₁_ne : Nonempty OmegaOneIdx := Cardinal.mk_ne_zero_iff.mp
      (by rw [Cardinal.mk_out]; exact (Cardinal.aleph_pos 1).ne')
    obtain ⟨i₀⟩ := hΩ₁_ne
    have := congrFun h0 i₀
    simp at this⟩
  let base : OmegaOneIdx → PuncturedCubeOmegaOne := fun _ ↦ const1
  let S : Set (OmegaOneIdx → PuncturedCubeOmegaOne) := corsonSigmaProduct base
  have hS_dense : Dense S := dense_corsonSigmaProduct base
  have hex_step : ∀ n : ℕ, ∃ (x : OmegaOneIdx → PuncturedCubeOmegaOne)
      (F : Finset OmegaOneIdx) (G : OmegaOneIdx → Finset OmegaOneIdx),
      x ∈ S ∧
      (∀ z : OmegaOneIdx → PuncturedCubeOmegaOne,
        (∀ α ∈ F, ∀ i ∈ G α, (z α).1 i = (x α).1 i) → z ∈ U n) := by
    intro n
    obtain ⟨x, hxU, hxS⟩ := hS_dense.inter_open_nonempty (U n) (hUo n) (hUne n)
    have hmem : U n ∈ 𝓝 x := (hUo n).mem_nhds hxU
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨F, V, hV, hFV⟩ := hmem
    have hex_G : ∀ α : OmegaOneIdx, ∃ G : Finset OmegaOneIdx,
        ∀ y : PuncturedCubeOmegaOne, (∀ i ∈ G, y.1 i = (x α).1 i) → y ∈ V α := by
      intro α
      have hVα := hV α
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hVα
      obtain ⟨W, hWx, hWV⟩ := hVα
      rw [nhds_pi, Filter.mem_pi'] at hWx
      obtain ⟨G, H, hH, hGH⟩ := hWx
      refine ⟨G, fun y hy ↦ hWV (hGH fun i hi ↦ ?_)⟩
      rw [hy i hi]
      exact mem_of_mem_nhds (hH i)
    choose G hG using hex_G
    refine ⟨x, F, G, hxS, fun z hz ↦ hFV fun α hα ↦ hG α (z α) (hz α hα)⟩
  choose x F G hxS hxFGU using hex_step
  let A : Set OmegaOneIdx := ⋃ n : ℕ, ⋃ α ∈ F n, (G n α : Set OmegaOneIdx)
  have hA_count : A.Countable :=
    countable_iUnion fun n ↦ (F n).finite_toSet.countable.biUnion fun α _ ↦
      (G n α).finite_toSet.countable
  have hA_ne_univ : A ≠ Set.univ := fun huniv ↦ by
    have hle : #OmegaOneIdx ≤ Cardinal.aleph0.{0} := by
      have h1 : #(Set.univ : Set OmegaOneIdx) = #OmegaOneIdx := Cardinal.mk_univ
      rw [← huniv] at h1
      exact h1 ▸ Cardinal.mk_le_aleph0_iff.mpr hA_count
    rw [Cardinal.mk_out] at hle
    exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
  obtain ⟨i_star, hi_star⟩ := Set.ne_univ_iff_exists_notMem A |>.mp hA_ne_univ
  let K : Set PuncturedCubeOmegaOne := {y : PuncturedCubeOmegaOne | y.1 i_star = 1}
  have hK_closed : IsClosed K := isClosed_eq
    ((continuous_apply i_star).comp continuous_subtype_val) continuous_const
  have hK_comp : IsCompact K := by
    rw [Subtype.isCompact_iff]
    have heq : (Subtype.val : PuncturedCubeOmegaOne → OmegaOneIdx → unitInterval) '' K =
        {u : OmegaOneIdx → unitInterval | u i_star = 1} := by
      ext u
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right, K]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun h0 ↦ ?_, h⟩⟩
      have := congrFun h0 i_star
      rw [h] at this
      simp at this
    rw [heq]
    exact (isClosed_eq (continuous_apply i_star) continuous_const).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let baseK : OmegaOneIdx → K := fun _ ↦ ⟨const1, rfl⟩
  have hSK_cc : CountablyCompactSpace (corsonSigmaProduct baseK) :=
    countablyCompactSpace_corsonSigmaProduct baseK
  let z : ℕ → corsonSigmaProduct baseK := fun n ↦
    ⟨fun α ↦ ⟨⟨Function.update (x n α).1 i_star 1, fun h0 ↦ by
        have := congrFun h0 i_star
        simp at this⟩, by simp [K]⟩, by
      rw [mem_corsonSigmaProduct_iff]
      refine (hxS n).mono fun α hα ↦ ?_
      simp only [mem_ofPred_eq, ne_eq] at hα ⊢
      by_contra heq
      apply hα
      apply Subtype.ext
      apply Subtype.ext
      ext i
      by_cases hi : i = i_star
      · subst hi
        simp [baseK, const1]
      · have := congrArg (fun y : PuncturedCubeOmegaOne ↦ y.1 i) heq
        simpa [Function.update_apply, hi, baseK, const1] using this⟩
  obtain ⟨w_lim, -, hw_lim⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt z
      (Eventually.of_forall fun _ ↦ mem_univ _)
  let toX : corsonSigmaProduct baseK → (OmegaOneIdx → PuncturedCubeOmegaOne) :=
    fun w α ↦ (w.1 α).1
  have htoX_cont : Continuous toX :=
    continuous_pi fun α ↦ continuous_subtype_val.comp
      ((continuous_apply α).comp continuous_subtype_val)
  let x_lim : OmegaOneIdx → PuncturedCubeOmegaOne := toX w_lim
  refine ⟨x_lim, fun W hWo hxW ↦ Set.infinite_of_forall_exists_gt fun M ↦ ?_⟩
  have hfreq := mapClusterPt_iff_frequently.mp hw_lim (toX ⁻¹' W)
    ((hWo.preimage htoX_cont).mem_nhds hxW)
  obtain ⟨k, hk_gt, hkW⟩ := frequently_atTop.mp hfreq (M + 1)
  refine ⟨k, ⟨toX (z k), hkW, hxFGU k (toX (z k)) fun α hαF i hiG ↦ ?_⟩, Nat.lt_of_succ_le hk_gt⟩
  have hnot_istar : i ≠ i_star := fun heq ↦
    hi_star (mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨α, hαF, Finset.mem_coe.mpr (heq ▸ hiG)⟩⟩)
  change ((z k).1 α).1.1 i = (x k α).1 i
  simp [z, hnot_istar]

private lemma countable_Iic_firstUncountableOrdinal (b₀ : FirstUncountableOrdinal) :
    (Set.Iic b₀).Countable := by
  rw [Set.Countable, ← Cardinal.mk_le_aleph0_iff]
  have hsucc : Order.succ b₀.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt b₀.2
  have hcard : (Order.succ b₀.1).card ≤ Cardinal.aleph0 := by
    have hlt : (Order.succ b₀.1).card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hsucc
    have h1 : Cardinal.aleph.{0} 1 = Order.succ (Cardinal.aleph0.{0}) := by simp
    exact Order.lt_succ_iff.mp (h1 ▸ hlt)
  let g : Set.Iic b₀ → Set.Iio (Order.succ b₀.1) :=
    fun x ↦ ⟨x.1.1, Order.lt_succ_of_le (show x.1.1 ≤ b₀.1 from x.2)⟩
  have hinj : Function.Injective g := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio (Order.succ b₀.1) ↦ z.1) hab))
  calc
    #(Set.Iic b₀) ≤ #(Set.Iio (Order.succ b₀.1)) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.lift.{1, 0} (Order.succ b₀.1).card := Ordinal.cardinalMk_Iio _
    _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := Cardinal.lift_le.mpr hcard
    _ = Cardinal.aleph0.{1} := Cardinal.lift_aleph0

private lemma isSRSpace_pi_puncturedCube :
    IsSRSpace (OmegaOneIdx → PuncturedCubeOmegaOne) := by
  classical
  let X := OmegaOneIdx → PuncturedCubeOmegaOne
  let eΩ := omegaOneEquivOrdinal
  rw [isSRSpace_iff]
  intro f hf_seq
  rw [continuous_iff_continuousAt]
  intro u₀
  by_contra hnot_cont
  rw [Metric.continuousAt_iff'] at hnot_cont
  push Not at hnot_cont
  obtain ⟨ε, hε, hbad⟩ := hnot_cont
  have hstep : ∀ (G : Finset (OmegaOneIdx × OmegaOneIdx)) (δ : ℝ), 0 < δ →
      ∃ (F : Finset (OmegaOneIdx × OmegaOneIdx)) (z : X),
        ε / 2 < |f z - f u₀| ∧
        (∀ p ∈ G, |((z p.1).1 p.2 : ℝ) - ((u₀ p.1).1 p.2 : ℝ)| < δ) ∧
        (∀ p ∉ F, (z p.1).1 p.2 = (u₀ p.1).1 p.2) := by
    intro G δ hδ
    let V : Set X := {y : X | ∀ p ∈ G, |((y p.1).1 p.2 : ℝ) - ((u₀ p.1).1 p.2 : ℝ)| < δ}
    have hVo : IsOpen V := by
      have heq : V = ⋂ p ∈ (G : Set (OmegaOneIdx × OmegaOneIdx)),
          {y : X | |((y p.1).1 p.2 : ℝ) - ((u₀ p.1).1 p.2 : ℝ)| < δ} := by
        ext y; simp [V]
      rw [heq]
      exact G.finite_toSet.isOpen_biInter fun p _ ↦
        isOpen_lt
          ((continuous_subtype_val.comp ((continuous_apply p.2).comp
            (continuous_subtype_val.comp (continuous_apply p.1)))).sub continuous_const).abs
          continuous_const
    have hu₀V : u₀ ∈ V := fun p _ ↦ by simpa using hδ
    obtain ⟨y, hy_far, hyV⟩ := (hbad.and_eventually (hVo.mem_nhds hu₀V)).exists
    obtain ⟨αy, hαy⟩ := exists_trunc_eq_of_sContinuous u₀ hf_seq y
    let C : Set OmegaOneIdx := {β : OmegaOneIdx | eΩ β < αy}
    have hC_count : C.Countable :=
      ((countable_Iic_firstUncountableOrdinal αy).preimage eΩ.injective).mono
        fun _ h ↦ le_of_lt (show eΩ _ < αy from h)
    have hy_trunc : f (fun β ↦ if eΩ β < αy then y β else u₀ β) = f y := hαy αy le_rfl
    choose iy hiy using fun β : C ↦ Function.ne_iff.mp (y β.1).2
    let T_in : OmegaOneIdx → Type := fun i ↦
      {g : C → unitInterval // ∀ β : C, iy β = i → g β = (y β.1).1 i}
    let base_in : ∀ i : OmegaOneIdx, T_in i := fun i ↦
      ⟨fun β ↦ if iy β = i then (y β.1).1 i else (u₀ β.1).1 i,
        fun β h ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)⟩
    let toX : (∀ i : OmegaOneIdx, T_in i) → X := fun w β ↦
      if hβ : β ∈ C then
        ⟨fun i ↦ (w i).1 ⟨β, hβ⟩, fun h0 ↦ by
          have h1 := congrFun h0 (iy ⟨β, hβ⟩)
          have h2 := (w (iy ⟨β, hβ⟩)).2 ⟨β, hβ⟩ rfl
          rw [h2] at h1
          exact hiy ⟨β, hβ⟩ h1⟩
      else u₀ β
    have htoX_cont : Continuous toX := by
      refine continuous_pi fun β ↦ ?_
      by_cases hβ : β ∈ C
      · have heq : (fun w : ∀ i, T_in i ↦ toX w β) = fun w ↦
            ⟨fun i ↦ (w i).1 ⟨β, hβ⟩, fun h0 ↦ by
              have h1 := congrFun h0 (iy ⟨β, hβ⟩)
              have h2 := (w (iy ⟨β, hβ⟩)).2 ⟨β, hβ⟩ rfl
              rw [h2] at h1
              exact hiy ⟨β, hβ⟩ h1⟩ := funext fun w ↦ by simp [toX, hβ]
        rw [heq]
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i ↦ ?_
        have hi_cont : Continuous (fun w : ∀ j, T_in j ↦ (w i).1) :=
          continuous_subtype_val.comp (continuous_apply i)
        exact (continuous_apply ⟨β, hβ⟩).comp hi_cont
      · have heq : (fun w : ∀ i, T_in i ↦ toX w β) = fun _ ↦ u₀ β :=
          funext fun w ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
        rw [heq]; exact continuous_const
    let wy : ∀ i : OmegaOneIdx, T_in i := fun i ↦ ⟨fun β ↦ (y β.1).1 i, fun _ _ ↦ rfl⟩
    have htoX_wy : toX wy = fun β ↦ if eΩ β < αy then y β else u₀ β := by
      ext β
      by_cases hβ : β ∈ C <;> simp [toX, wy, C]
    have hftoX_seq : SeqContinuous (f ∘ toX) :=
      fun s c hsc ↦ hf_seq (htoX_cont.continuousAt.tendsto.comp hsc)
    obtain ⟨γy, hγy⟩ := exists_trunc_eq_of_sContinuous base_in hftoX_seq wy
    let E : Set OmegaOneIdx := {i : OmegaOneIdx | eΩ i < γy} ∪ Set.range iy
    have hE_count : E.Countable := by
      have hcnt_pre : {i : OmegaOneIdx | eΩ i < γy}.Countable :=
        ((countable_Iic_firstUncountableOrdinal γy).preimage eΩ.injective).mono
          fun _ h ↦ le_of_lt (show eΩ _ < γy from h)
      have hcnt_rng : (Set.range iy).Countable := by
        have : Countable C := hC_count.to_subtype
        exact Set.countable_range iy
      exact hcnt_pre.union hcnt_rng
    let y1 : X := toX (fun i ↦ if eΩ i < γy then wy i else base_in i)
    have hfy1 : f y1 = f y := by
      change (f ∘ toX) (fun i ↦ if eΩ i < γy then wy i else base_in i) = f y
      rw [hγy γy le_rfl]
      change f (toX wy) = f y
      rw [htoX_wy, hy_trunc]
    have hdiff_sub : {p : OmegaOneIdx × OmegaOneIdx | (y1 p.1).1 p.2 ≠ (u₀ p.1).1 p.2} ⊆
        C ×ˢ E := by
      rintro ⟨β, i⟩ hp
      simp only [mem_ofPred_eq, ne_eq] at hp
      have hβC : β ∈ C := by
        by_contra hβC
        apply hp
        have hy1_β : y1 β = u₀ β := dite_eq_right_iff.mpr fun h ↦ False.elim (hβC h)
        rw [hy1_β]
      refine ⟨hβC, ?_⟩
      by_cases hi : eΩ i < γy
      · exact Or.inl hi
      · right
        by_contra hi_iy
        apply hp
        have hy1_βi : (y1 β).1 i = (base_in i).1 ⟨β, hβC⟩ := by
          simp [y1, toX, hβC, hi]
        rw [hy1_βi]
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hi_iy ⟨⟨β, hβC⟩, heq⟩)
    let D : Set (OmegaOneIdx × OmegaOneIdx) := insert (eΩ.symm (⟨0, (Cardinal.isSuccLimit_ord
      (Cardinal.aleph0_le_aleph 1)).bot_lt⟩), eΩ.symm (⟨0, (Cardinal.isSuccLimit_ord
      (Cardinal.aleph0_le_aleph 1)).bot_lt⟩)) ((C ×ˢ E) ∪ (G : Set (OmegaOneIdx × OmegaOneIdx)))
    have hD_count : D.Countable :=
      ((hC_count.prod hE_count).union G.finite_toSet.countable).insert _
    have hD_cnt_sub : Countable D := hD_count.to_subtype
    have hD_ne_sub : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
    obtain ⟨enum, henum⟩ := exists_surjective_nat D
    let z_seq : ℕ → X := fun n β ↦
      if hβ : β ∈ C then
        let F_n : Finset (OmegaOneIdx × OmegaOneIdx) :=
          (Finset.range (n + 1)).image fun k ↦ (enum k).1
        if ∃ p ∈ F_n, p.1 = β then
          ⟨fun i ↦ if (β, i) ∈ F_n ∨ iy ⟨β, hβ⟩ = i then (y1 β).1 i else (u₀ β).1 i, fun h0 ↦ by
            have h1 := congrFun h0 (iy ⟨β, hβ⟩)
            have h2 : (if (β, iy ⟨β, hβ⟩) ∈ F_n ∨ iy ⟨β, hβ⟩ = iy ⟨β, hβ⟩ then
                (y1 β).1 (iy ⟨β, hβ⟩) else (u₀ β).1 (iy ⟨β, hβ⟩)) = (y1 β).1 (iy ⟨β, hβ⟩) :=
              ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (Or.inr rfl))
            rw [h2] at h1
            have hy1_iy : (y1 β).1 (iy ⟨β, hβ⟩) = (y β).1 (iy ⟨β, hβ⟩) := by
              by_cases hi : eΩ (iy ⟨β, hβ⟩) < γy <;> simp [y1, toX, wy, base_in, hβ, hi]
            exact hiy ⟨β, hβ⟩ (hy1_iy.symm.trans h1)⟩
        else u₀ β
      else u₀ β
    have hz_tend : Tendsto z_seq atTop (𝓝 y1) := by
      refine tendsto_pi_nhds.mpr fun β ↦ ?_
      by_cases hβ : β ∈ C
      · rw [tendsto_subtype_rng]
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        have hiy_mem : (β, iy ⟨β, hβ⟩) ∈ D :=
          Set.mem_insert_of_mem _ (Or.inl ⟨hβ, Or.inr ⟨⟨β, hβ⟩, rfl⟩⟩)
        obtain ⟨m₀, hm₀⟩ := henum ⟨(β, iy ⟨β, hβ⟩), hiy_mem⟩
        by_cases hpD : (β, i) ∈ D
        · obtain ⟨m, hm⟩ := henum ⟨(β, i), hpD⟩
          have hm_eq : (enum m).1 = (β, i) := congrArg Subtype.val hm
          refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨max m m₀, fun n hn ↦ ?_⟩)
          have hmemF : (β, i) ∈ (Finset.range (n + 1)).image (fun k ↦ (enum k).1) :=
            Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr
              (Nat.lt_succ_of_le ((le_max_left _ _).trans hn)), hm_eq⟩
          have hexF : ∃ p ∈ (Finset.range (n + 1)).image (fun k ↦ (enum k).1), p.1 = β :=
            ⟨(β, i), hmemF, rfl⟩
          simp only [z_seq, hβ, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hexF)]
          exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl hmemF))
        · have hp_not_CE : (β, i) ∉ C ×ˢ E := fun hCE ↦ hpD (Set.mem_insert_of_mem _ (Or.inl hCE))
          have hy1_eq : (y1 β).1 i = (u₀ β).1 i := by
            by_contra hne; exact hp_not_CE (hdiff_sub hne)
          refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun n ↦ ?_)
          simp only [z_seq, hβ, ↓reduceDIte]
          by_cases hex : ∃ p ∈ (Finset.range (n + 1)).image (fun k ↦ (enum k).1), p.1 = β
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hex)]
            change (if (β, i) ∈ (Finset.range (n + 1)).image (fun k ↦ (enum k).1) ∨
              iy ⟨β, hβ⟩ = i then (y1 β).1 i else (u₀ β).1 i) = (y1 β).1 i
            split_ifs
            · rfl
            · exact hy1_eq.symm
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)]
            exact hy1_eq.symm
      · have heq : (fun n : ℕ ↦ z_seq n β) = fun _ ↦ y1 β := funext fun n ↦ by
          have hy1β : y1 β = u₀ β := dite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
          rw [hy1β]
          exact dite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
        rw [heq]; exact tendsto_const_nhds
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf_seq hz_tend) (ε / 2) (half_pos hε)
    have hN0 : |f (z_seq N) - f y1| < ε / 2 := Real.dist_eq _ _ ▸ hN N le_rfl
    have hy_far' : ε ≤ |f y1 - f u₀| := by
      rw [hfy1, ← Real.dist_eq]; exact hy_far
    have hfar_N : ε / 2 < |f (z_seq N) - f u₀| := by
      have htri := abs_sub_le (f u₀) (f (z_seq N)) (f y1)
      rw [abs_sub_comm (f u₀) (f y1), abs_sub_comm (f u₀) (f (z_seq N))] at htri
      linarith
    let FN : Finset (OmegaOneIdx × OmegaOneIdx) :=
      (Finset.range (N + 1)).image fun k ↦ (enum k).1
    let C_fin : Finset C := FN.biUnion fun p ↦ if hβ : p.1 ∈ C then {⟨p.1, hβ⟩} else ∅
    let F_all : Finset (OmegaOneIdx × OmegaOneIdx) :=
      FN ∪ C_fin.image fun β ↦ (β.1, iy β)
    have hy1_le_δ : ∀ p ∈ G, |((y1 p.1).1 p.2 : ℝ) - ((u₀ p.1).1 p.2 : ℝ)| < δ := by
      intro p hpG
      by_cases hβ : p.1 ∈ C
      · by_cases hpE : eΩ p.2 < γy
        · have heq : (y1 p.1).1 p.2 = (y p.1).1 p.2 := by simp [y1, toX, wy, hβ, hpE]
          rw [heq]; exact hyV p hpG
        · by_cases hiy_eq : iy ⟨p.1, hβ⟩ = p.2
          · have heq : (y1 p.1).1 p.2 = (y p.1).1 p.2 := by
              simp [y1, toX, base_in, hβ, hpE, hiy_eq]
            rw [heq]; exact hyV p hpG
          · have heq : (y1 p.1).1 p.2 = (u₀ p.1).1 p.2 := by
              simp [y1, toX, base_in, hβ, hpE, hiy_eq]
            rw [heq, sub_self, abs_zero]; exact hδ
      · have hy1β : y1 p.1 = u₀ p.1 := dite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
        rw [hy1β, sub_self, abs_zero]; exact hδ
    refine ⟨F_all, z_seq N, hfar_N, fun p hpG ↦ ?_, fun p hpF ↦ ?_⟩
    · by_cases hβ : p.1 ∈ C
      · simp only [z_seq, hβ, ↓reduceDIte]
        by_cases hex : ∃ q ∈ FN, q.1 = p.1
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hex)]
          change |((if (p.1, p.2) ∈ FN ∨ iy ⟨p.1, hβ⟩ = p.2 then (y1 p.1).1 p.2
            else (u₀ p.1).1 p.2 : unitInterval) : ℝ) - ((u₀ p.1).1 p.2 : ℝ)| < δ
          split_ifs
          · exact hy1_le_δ p hpG
          · rw [sub_self, abs_zero]; exact hδ
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hex h), sub_self, abs_zero]
          exact hδ
      · have hzβ : z_seq N p.1 = u₀ p.1 := dite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
        rw [hzβ, sub_self, abs_zero]; exact hδ
    · by_cases hβ : p.1 ∈ C
      · simp only [z_seq, hβ, ↓reduceDIte]
        by_cases hex : ∃ q ∈ FN, q.1 = p.1
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hex)]
          change (if (p.1, p.2) ∈ FN ∨ iy ⟨p.1, hβ⟩ = p.2 then (y1 p.1).1 p.2
            else (u₀ p.1).1 p.2) = (u₀ p.1).1 p.2
          split_ifs with hor
          · exfalso
            apply hpF
            rcases hor with hpFN | hiy_eq
            · exact Finset.mem_union.mpr (Or.inl hpFN)
            · apply Finset.mem_union.mpr
              right
              rw [Finset.mem_image]
              refine ⟨⟨p.1, hβ⟩, ?_, Prod.ext rfl hiy_eq⟩
              rw [Finset.mem_biUnion]
              obtain ⟨q, hqFN, hq1⟩ := hex
              refine ⟨q, hqFN, ?_⟩
              have hqC : q.1 ∈ C := hq1 ▸ hβ
              have hsub_eq : (⟨q.1, hqC⟩ : C) = ⟨p.1, hβ⟩ := Subtype.ext hq1
              simp [hqC, hsub_eq]
          · rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)]
      · exact congrArg (fun y : PuncturedCubeOmegaOne ↦ y.1 p.2)
          (dite_eq_right_iff.mpr fun h ↦ False.elim (hβ h))
  let G0 := (hstep ∅ 1 zero_lt_one).choose
  let z0 := (hstep ∅ 1 zero_lt_one).choose_spec.choose
  let iterStep : Finset (OmegaOneIdx × OmegaOneIdx) × X → ℕ →
      Finset (OmegaOneIdx × OmegaOneIdx) × X := fun st k ↦
    let h := hstep st.1 (1 / ((k : ℝ) + 2)) (by positivity)
    (st.1 ∪ h.choose, h.choose_spec.choose)
  let chain : ℕ → Finset (OmegaOneIdx × OmegaOneIdx) × X := Nat.rec (G0, z0)
    (fun k st ↦ iterStep st k)
  have hchain_far : ∀ k : ℕ, ε / 2 < |f (chain k).2 - f u₀| := by
    intro k
    cases k with
    | zero => exact (hstep ∅ 1 zero_lt_one).choose_spec.choose_spec.1
    | succ k =>
      exact (hstep (chain k).1 (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.choose_spec.1
  have hchain_close : ∀ (k : ℕ) (p : OmegaOneIdx × OmegaOneIdx),
      p ∈ (chain k).1 → |(((chain (k + 1)).2 p.1).1 p.2 : ℝ) - ((u₀ p.1).1 p.2 : ℝ)| <
        1 / ((k : ℝ) + 2) := fun k p hp ↦
    (hstep (chain k).1 (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.choose_spec.2.1 p hp
  have hchain_out : ∀ (k : ℕ) (p : OmegaOneIdx × OmegaOneIdx),
      p ∉ (chain (k + 1)).1 → (((chain (k + 1)).2 p.1).1 p.2) = (u₀ p.1).1 p.2 := fun k p hp ↦
    (hstep (chain k).1 (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.choose_spec.2.2 p
      (fun hF ↦ hp (Finset.mem_union_right _ hF))
  have hchain_mono : Monotone (fun k ↦ (chain k).1) := monotone_nat_of_le_succ fun k ↦
    Finset.subset_union_left
  have hz_conv : Tendsto (fun k : ℕ ↦ (chain k).2) atTop (𝓝 u₀) := by
    refine tendsto_pi_nhds.mpr fun β ↦ ?_
    rw [tendsto_subtype_rng]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    by_cases hex : ∃ k₀ : ℕ, (β, i) ∈ (chain k₀).1
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
      refine ⟨max (k₀ + 1) (M + 1), fun k hk ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ k₀) ((le_max_left _ _).trans hk)))
      have hmem_r : (β, i) ∈ (chain r).1 :=
        hchain_mono (Nat.le_of_succ_le_succ ((le_max_left _ _).trans hk)) hk₀
      have hlt_r := hchain_close r (β, i) hmem_r
      rw [Subtype.dist_eq, Real.dist_eq]
      have hpos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have hM_le : (M : ℝ) < (r : ℝ) + 2 := by
        have h1 : M + 1 ≤ r + 1 := (le_max_right _ _).trans hk
        have h2 : (M : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have h1e : 1 < (M : ℝ) * η := (div_lt_iff₀ hη).mp hM
      exact hlt_r.trans ((div_lt_iff₀ hpos).mpr (by nlinarith))
    · push Not at hex
      refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
      exact hchain_out r (β, i) (hex (r + 1))
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hf_seq hz_conv) (ε / 2) (half_pos hε)
  have hk0 : |f (chain k).2 - f u₀| < ε / 2 := Real.dist_eq _ _ ▸ hk k le_rfl
  linarith [hchain_far k]

private lemma not_compactlyGeneratedSpace_pi_nat_omega1 :
    ¬ CompactlyGeneratedSpace (OmegaOneIdx → ℕ) := by
  classical
  let A : Set (OmegaOneIdx → ℕ) :=
    {x | ∃ n : ℕ, #{β : OmegaOneIdx | x β = 0} ≤ (n : Cardinal.{0}) ∧
      ∀ β : OmegaOneIdx, x β = 0 ∨ x β = n + 1}
  have h0_notA : (fun _ : OmegaOneIdx ↦ (0 : ℕ)) ∉ A := by
    rintro ⟨n, hcard, _⟩
    have huniv : {β : OmegaOneIdx | (0 : ℕ) = 0} = Set.univ := by ext β; simp
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_out] at hcard
    exact not_lt_of_ge hcard
      (Cardinal.natCast_lt_aleph0.trans (Cardinal.aleph0_lt_aleph.mpr zero_lt_one))
  have h0_clA : (fun _ : OmegaOneIdx ↦ (0 : ℕ)) ∈ closure A := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F, V, hV, hFV⟩ := hU
    let x : OmegaOneIdx → ℕ := fun β ↦ if β ∈ F then 0 else F.card + 1
    refine ⟨x, hFV fun β hβ ↦ ?_, ⟨F.card, ?_, fun β ↦ ?_⟩⟩
    · have hx0 : x β = 0 := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hβ)
      rw [hx0]; exact mem_of_mem_nhds (hV β)
    · have hsub : {β : OmegaOneIdx | x β = 0} ⊆ (F : Set OmegaOneIdx) := by
        intro β hβ
        simp only [mem_ofPred_eq, x] at hβ
        by_contra hnot
        have hnot' : β ∉ F := hnot
        simp [hnot'] at hβ
      exact (Cardinal.mk_le_mk_of_subset hsub).trans (by simp)
    · dsimp only [x]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  intro hCG
  have hA_closed : IsClosed A := by
    refine hCG.isClosed fun K hK ↦ ?_
    have hex_b : ∀ β : OmegaOneIdx, ∃ b : ℕ, ∀ x ∈ K, x β ≤ b := by
      intro β
      have hKβ : (Function.eval β '' K).Finite := (hK.image (continuous_apply β)).finite_of_discrete
      by_cases hne : (Function.eval β '' K).Nonempty
      · obtain ⟨b, hb⟩ := hKβ.bddAbove
        exact ⟨b, fun x hx ↦ hb ⟨x, hx, rfl⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun x hx ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp hne (x β) ⟨x, hx, rfl⟩)⟩
    choose b hb using hex_b
    have hex_M : ∃ M : ℕ, ¬ {β : OmegaOneIdx | b β = M}.Countable := by
      by_contra hall
      push Not at hall
      have huniv : (Set.univ : Set OmegaOneIdx) = ⋃ M : ℕ, {β : OmegaOneIdx | b β = M} := by
        ext β; simp
      have hcnt : (Set.univ : Set OmegaOneIdx).Countable := by
        rw [huniv]; exact countable_iUnion hall
      have hle : #OmegaOneIdx ≤ Cardinal.aleph0.{0} := by
        have h1 : #(Set.univ : Set OmegaOneIdx) = #OmegaOneIdx := Cardinal.mk_univ
        rw [← h1]; exact Cardinal.mk_le_aleph0_iff.mpr hcnt
      rw [Cardinal.mk_out] at hle
      exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
    obtain ⟨M, hSM⟩ := hex_M
    have hSM_inf : {β : OmegaOneIdx | b β = M}.Infinite := fun hfin ↦ hSM hfin.countable
    have : Infinite {β : OmegaOneIdx | b β = M} := hSM_inf.to_subtype
    let emb : ℕ ↪ OmegaOneIdx :=
      (Infinite.natEmbedding {β : OmegaOneIdx | b β = M}).trans (Function.Embedding.subtype _)
    have hemb_b : ∀ j : ℕ, b (emb j) = M := fun j ↦
      (Infinite.natEmbedding {β : OmegaOneIdx | b β = M} j).2
    let C : ℕ → Set (OmegaOneIdx → ℕ) := fun n ↦
      {x | #{β : OmegaOneIdx | x β = 0} ≤ (n : Cardinal.{0}) ∧
        ∀ β : OmegaOneIdx, x β = 0 ∨ x β = n + 1}
    have hC_closed : ∀ n : ℕ, IsClosed (C n) := by
      intro n
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      simp only [mem_compl_iff, C, mem_ofPred_eq, not_and_or, not_le, not_forall] at hx
      rcases hx with hgt | ⟨β, hβ⟩
      · have hex_F : ∃ F : Finset OmegaOneIdx, F.card = n + 1 ∧ ∀ β ∈ F, x β = 0 := by
          by_cases hfin : {β : OmegaOneIdx | x β = 0}.Finite
          · have hlt_card : n < hfin.toFinset.card := by
              have hmk_eq : #(hfin.toFinset : Set OmegaOneIdx) =
                  (hfin.toFinset.card : Cardinal.{0}) := Cardinal.mk_coe_finset
              rw [hfin.coe_toFinset] at hmk_eq
              rw [hmk_eq] at hgt
              exact Nat.cast_lt.mp hgt
            obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt_card)
            exact ⟨F, hFcard, fun β hβ ↦ hfin.mem_toFinset.mp (hFsub hβ)⟩
          · obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hfin (n + 1)
            exact ⟨F, hFcard, fun β hβ ↦ hFsub (Finset.mem_coe.mpr hβ)⟩
        obtain ⟨F, hF_card, hF_zero⟩ := hex_F
        refine mem_of_superset (set_pi_mem_nhds F.finite_toSet
          fun β _ ↦ (isOpen_discrete ({x β} : Set ℕ)).mem_nhds rfl) fun z hz hCz ↦ ?_
        have hsub : (F : Set OmegaOneIdx) ⊆ {β : OmegaOneIdx | z β = 0} := fun β hβ ↦ by
          have hzβ : z β = x β := hz β hβ
          change z β = 0
          rw [hzβ]; exact hF_zero β (Finset.mem_coe.mp hβ)
        have hle1 : ((n + 1 : ℕ) : Cardinal.{0}) ≤ #{β : OmegaOneIdx | z β = 0} := by
          rw [← hF_card]; simpa using Cardinal.mk_le_mk_of_subset hsub
        exact not_lt_of_ge (hle1.trans hCz.1) (by exact_mod_cast Nat.lt_succ_self n)
      · refine mem_of_superset ((isOpen_discrete ({x β} : Set ℕ)).preimage (continuous_apply β)
          |>.mem_nhds (by simp)) fun z hz hCz ↦ hβ ?_
        have hzβ : z β = x β := hz
        rw [← hzβ]; exact hCz.2 β
    have hAK_eq : A ∩ K = (⋃ n ∈ Finset.range M, C n) ∩ K := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, Finset.mem_range, A, C, mem_ofPred_eq]
      refine ⟨fun ⟨⟨n, hcard, hvals⟩, hxK⟩ ↦ ⟨⟨n, ?_, hcard, hvals⟩, hxK⟩,
        fun ⟨⟨n, _, hcard, hvals⟩, hxK⟩ ↦ ⟨⟨n, hcard, hvals⟩, hxK⟩⟩
      by_contra hge
      have hMn : M ≤ n := not_lt.mp hge
      have hsub : Set.range emb ⊆ {β : OmegaOneIdx | x β = 0} := by
        rintro _ ⟨j, rfl⟩
        simp only [mem_ofPred_eq]
        have hle_b : x (emb j) ≤ M := hemb_b j ▸ hb (emb j) x hxK
        rcases hvals (emb j) with h0 | h1
        · exact h0
        · omega
      have hle_inf : Cardinal.aleph0.{0} ≤ #{β : OmegaOneIdx | x β = 0} := by
        have hmk : #(Set.range emb) = Cardinal.aleph0.{0} := by
          rw [Cardinal.mk_range_eq _ emb.injective, Cardinal.mk_denumerable]
        rw [← hmk]; exact Cardinal.mk_le_mk_of_subset hsub
      exact not_lt_of_ge (hle_inf.trans hcard) Cardinal.natCast_lt_aleph0
    rw [hAK_eq]
    exact ((Finset.finite_toSet _).isClosed_biUnion fun n _ ↦ hC_closed n).inter hK.isClosed
  exact h0_notA (hA_closed.closure_eq ▸ h0_clA)

/-- **Remark (`rem:kR-1`) (ii)**. Let $Y = [0, 1]^{\omega_1} \setminus \{\mathbf{0}\}$. Then $Y$
is a locally compact, pseudocompact, non-countably-compact space of weight $\aleph_1$, and
$X = Y^{\omega_1}$ is a pseudocompact $s_{\mathbb{R}}$-space of weight $\aleph_1$ containing a
closed copy of $\mathbb{N}^{\omega_1}$ and hence not a $k$-space (`¬ CompactlyGeneratedSpace X`). -/
theorem rem_kR_1_ii :
    let Y := {y : (Cardinal.aleph.{0} 1).out → unitInterval // y ≠ 0}
    let X := (Cardinal.aleph.{0} 1).out → Y
    LocallyCompactSpace Y ∧ IsPseudocompact Y ∧ ¬ CountablyCompactSpace Y ∧
      topologicalWeight Y = Cardinal.aleph.{0} 1 ∧
      IsPseudocompact X ∧ IsSRSpace X ∧
      topologicalWeight X = Cardinal.aleph.{0} 1 ∧
      (∃ e : ((Cardinal.aleph.{0} 1).out → ℕ) → X, IsClosedEmbedding e) ∧
      ¬ CompactlyGeneratedSpace X := by
  have hY_open : IsOpen {y : OmegaOneIdx → unitInterval | y ≠ 0} := isOpen_ne
  have hY_lc : LocallyCompactSpace PuncturedCubeOmegaOne := hY_open.locallyCompactSpace
  have hΩ₁_inf : Infinite OmegaOneIdx := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_out]
    exact Cardinal.aleph0_le_aleph 1
  let e_nat : ℕ ↪ OmegaOneIdx := Infinite.natEmbedding OmegaOneIdx
  have hy_seq_closed : IsClosedEmbedding (puncturedCubeNatSeq e_nat) :=
    isClosedEmbedding_puncturedCubeNatSeq e_nat
  let embPi : (OmegaOneIdx → ℕ) → (OmegaOneIdx → PuncturedCubeOmegaOne) :=
    fun f α ↦ puncturedCubeNatSeq e_nat (f α)
  have hembPi_closed : IsClosedEmbedding embPi :=
    IsClosedEmbedding.piMap fun _ : OmegaOneIdx ↦ hy_seq_closed
  have hwX : topologicalWeight (OmegaOneIdx → PuncturedCubeOmegaOne) = Cardinal.aleph.{0} 1 := by
    refine le_antisymm ?_ ?_
    · let uncurryH : (OmegaOneIdx → OmegaOneIdx → ℝ) ≃ₜ (OmegaOneIdx × OmegaOneIdx → ℝ) :=
        { toFun := fun g p ↦ g p.1 p.2
          invFun := fun f α i ↦ f (α, i)
          continuous_toFun := continuous_pi fun p ↦
            (continuous_apply p.2).comp (continuous_apply p.1)
          continuous_invFun := continuous_pi fun α ↦ continuous_pi fun i ↦
            continuous_apply (α, i) }
      have hembR : IsEmbedding (fun (x : OmegaOneIdx → PuncturedCubeOmegaOne)
          (p : OmegaOneIdx × OmegaOneIdx) ↦ ((x p.1).1 p.2 : ℝ)) := by
        change IsEmbedding (uncurryH ∘
          Pi.map fun _ : OmegaOneIdx ↦
            (Pi.map fun _ : OmegaOneIdx ↦ (Subtype.val : unitInterval → ℝ)) ∘
              (Subtype.val : PuncturedCubeOmegaOne → OmegaOneIdx → unitInterval))
        exact uncurryH.isEmbedding.comp
          (IsEmbedding.piMap fun _ : OmegaOneIdx ↦
            (IsEmbedding.piMap fun _ : OmegaOneIdx ↦ IsEmbedding.subtypeVal).comp
              IsEmbedding.subtypeVal)
      have h1 := (topologicalWeight_le_of_isEmbedding hembR).trans
        (topologicalWeight_pi_real_le_max_aleph0 (OmegaOneIdx × OmegaOneIdx))
      have hprod : #(OmegaOneIdx × OmegaOneIdx) = Cardinal.aleph.{0} 1 := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out,
          Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)]
      rw [hprod, max_eq_right (Cardinal.aleph0_le_aleph 1)] at h1
      exact h1
    · rw [← topologicalWeight_puncturedCube]
      exact topologicalWeight_le_of_isEmbedding isEmbedding_const_pi
  have hX_not_CG : ¬ CompactlyGeneratedSpace (OmegaOneIdx → PuncturedCubeOmegaOne) := by
    intro hCG
    refine not_compactlyGeneratedSpace_pi_nat_omega1 (compactlyGeneratedSpace_of_isClosed_of_t2 ?_)
    intro s hs
    have hcl_im : IsClosed (embPi '' s) := by
      refine hCG.isClosed fun K hK ↦ ?_
      have hpre_comp : IsCompact (embPi ⁻¹' K) :=
        hembPi_closed.isProperMap.isCompact_preimage hK
      have heq : embPi '' s ∩ K = embPi '' (s ∩ embPi ⁻¹' K) := by
        ext x
        simp only [mem_inter_iff, mem_image, mem_preimage]
        exact ⟨by rintro ⟨⟨y, hy, rfl⟩, hxK⟩; exact ⟨y, ⟨hy, hxK⟩, rfl⟩,
          by rintro ⟨y, ⟨hy, hxK⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hxK⟩⟩
      rw [heq]
      exact hembPi_closed.isClosedMap _ (hs (embPi ⁻¹' K) hpre_comp)
    rw [← hembPi_closed.injective.preimage_image s]
    exact hcl_im.preimage hembPi_closed.continuous
  exact ⟨hY_lc, isPseudocompact_puncturedCube, not_countablyCompactSpace_puncturedCube,
    topologicalWeight_puncturedCube, isPseudocompact_pi_puncturedCube,
    isSRSpace_pi_puncturedCube, hwX, ⟨embPi, hembPi_closed⟩, hX_not_CG⟩

end PuncturedTychonoffCubePower

end Papers.arxiv_2507_09670
