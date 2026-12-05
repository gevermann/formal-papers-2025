module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Jessalyn Bolkema, "SASH:
   Decoding Community Structure in Graphs", arXiv:2507.16583 (v1),
   https://arxiv.org/abs/2507.16583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AsymmetricDiscrepancy
public import Papers.arxiv_2507_16583.CodeParameters
public import Papers.arxiv_2507_16583.CommunityCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SASH: Slide Along, Shuffle/Hop Decoding Algorithm

This module formalizes Section IV (`sec:decoder`, Algorithm 1 `\label{alg:decoder}`) of Beemer
and Bolkema (`arXiv:2507.16583v1`) under standard Lean axioms:

1. **Achievable codeword weights and partition-type indexing (`Algorithm 1`, lines 2–5)**:
   the achievable Hamming weight spectrum `codeWeightSpectrum n m`, weight-filtered codewords
   `codewordsOfWeight n m W`, partition-type-filtered codewords `codewordsOfPartitionType μ`,
   and achievable partition types of weight `W` (`partitionTypesOfWeight n m W`).
2. **Weight-shell pruning inequality (`Section IV`, `while Δ < ρ`)**:
   lower bounds `le_bacDiscrepancy_of_abs_hammingNorm_sub_ge` and
   `not_bacDiscrepancy_lt_of_shell_ge` showing that once an incumbent codeword of discrepancy `ρ`
   has been found, no codeword in any radial weight shell `|wt_H(c) - wt_H(y)| ≥ ρ` can improve
   the incumbent.
3. **SASH decoder execution and optimality guarantees (`Algorithm 1`, lines 6–18)**:
   the state machine `SashState`, `initialSashState`, candidate fold `sashUpdateList` (with exact
   `min`/`argmin` threshold characterizations `sashUpdateList_eq_of_forall_le` and
   `exists_mem_sashUpdateList_eq`), shell step `sashShellStep`, bounded radial search `sashRun` /
   `sashFinalDelta`, and decoder output `sashDecode`, together with proofs of codeword validity
   (`sashDecode_mem_communityCode`), radius soundness (`bacDiscrepancy_sashDecode_le_radius`),
   finite termination in at most `n.choose 2 + 1` shell steps
   (`sashRun_terminates_in_choose_two_add_one`), dominance over arbitrary per-partition-type
   candidate samples across all shells including pruned shells (`sashDecode_le_of_mem_typeSamples`),
   and global minimum-discrepancy and maximum-likelihood optimality under exhaustive shell or
   partition-type sampling (`sashDecode_optimal_of_exhaustive`,
   `sashDecode_optimal_of_exhaustive_typeSamples`).

## Main declarations

* `codeWeightSpectrum`, `mem_codeWeightSpectrum_iff`, `le_choose_two_of_mem_codeWeightSpectrum`,
  `codewordsOfWeight`, `mem_codewordsOfWeight_iff`, `codewordPartitionType`,
  `codewordsOfPartitionType`, `mem_codewordsOfPartitionType_iff`, `partitionTypesOfWeight`,
  `mem_partitionTypesOfWeight_iff`.
* `le_bacDiscrepancy_of_abs_hammingNorm_sub_ge`, `not_bacDiscrepancy_lt_of_shell_ge`,
  `le_bacDiscrepancy_of_natAbs_hammingNorm_sub_ge`.
* `SashState`, `initialSashState`, `initialSashState_estimate_mem`,
  `bacDiscrepancy_initialSashState_le`, `sashUpdateCandidate`, `sashUpdateList`,
  `sashUpdateList_eq_of_forall_le`, `exists_mem_sashUpdateList_eq`, `sashShellStep`, `sashRun`,
  `sashFinalDelta`, `sashDecode`.
* `sashDecode_mem_communityCode`, `bacDiscrepancy_sashDecode_le_radius`,
  `sashRun_terminates_in_choose_two_add_one`, `bacDiscrepancy_sashDecode_le_of_mem_samples`,
  `sashDecode_optimal_of_exhaustive`, `shellWeights`, `shellCandidatesOfTypeSamples`,
  `sashDecode_le_of_mem_typeSamples`, `sashDecode_optimal_of_exhaustive_typeSamples`.
* `codeWeightSpectrum_four_two`, `sashDecode_four_two_exact_witness`.

## Source correspondence

* Section IV (`sec:decoder`, Algorithm 1 `\label{alg:decoder}`, lines 2–5):
  `codeWeightSpectrum`, `codewordsOfWeight`, `codewordPartitionType`, `codewordsOfPartitionType`,
  `partitionTypesOfWeight`, `shellWeights`.
* Section IV (`sec:decoder`, weight-difference pruning bound):
  `le_bacDiscrepancy_of_abs_hammingNorm_sub_ge`, `not_bacDiscrepancy_lt_of_shell_ge`,
  `le_bacDiscrepancy_of_natAbs_hammingNorm_sub_ge`.
* Section IV (`sec:decoder`, Algorithm 1 `\label{alg:decoder}`, lines 6–18):
  `SashState`, `initialSashState`, `sashUpdateCandidate`, `sashUpdateList`,
  `sashUpdateList_eq_of_forall_le`, `exists_mem_sashUpdateList_eq`, `sashShellStep`, `sashRun`,
  `sashFinalDelta`, `sashDecode`, `sashDecode_mem_communityCode`,
  `bacDiscrepancy_sashDecode_le_radius`, `sashRun_terminates_in_choose_two_add_one`,
  `bacDiscrepancy_sashDecode_le_of_mem_samples`, `sashDecode_optimal_of_exhaustive`,
  `shellCandidatesOfTypeSamples`, `sashDecode_le_of_mem_typeSamples`,
  `sashDecode_optimal_of_exhaustive_typeSamples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16583

open Finset Function

/-! ### Achievable codeword weights and weight-indexed partition types -/

/-- The finite set `L = {wt_H(c) | c ∈ C_{n,m}}` of achievable Hamming weights of codewords in
`C_{n,m}` (Algorithm 1, line 2). -/
noncomputable def codeWeightSpectrum (n m : ℕ) : Finset ℕ :=
  (communityCodeFinset n m).image hammingNorm

theorem codeWeightSpectrum_def (n m : ℕ) :
    codeWeightSpectrum n m = (communityCodeFinset n m).image hammingNorm := by
  rw [codeWeightSpectrum]

/-- A weight `W` belongs to `codeWeightSpectrum n m` if and only if some codeword in `C_{n,m}`
has Hamming weight `W`. -/
@[simp]
theorem mem_codeWeightSpectrum_iff {n m W : ℕ} :
    W ∈ codeWeightSpectrum n m ↔ ∃ c ∈ communityCode n m, hammingNorm c = W := by
  simp [codeWeightSpectrum]

/-- Every achievable codeword weight in `C_{n,m}` is bounded above by `n.choose 2`. -/
theorem le_choose_two_of_mem_codeWeightSpectrum {n m W : ℕ}
    (hW : W ∈ codeWeightSpectrum n m) : W ≤ n.choose 2 := by
  obtain ⟨c, _, rfl⟩ := mem_codeWeightSpectrum_iff.1 hW
  simpa using hammingNorm_le_card_fintype (x := c)

/-- The finite set of codewords in `C_{n,m}` having Hamming weight `W`. -/
noncomputable def codewordsOfWeight (n m W : ℕ) : Finset (Fin (n.choose 2) → ZMod 2) := by
  classical
  exact (communityCodeFinset n m).filter fun c ↦ hammingNorm c = W

@[simp]
theorem mem_codewordsOfWeight_iff {n m W : ℕ} {c : Fin (n.choose 2) → ZMod 2} :
    c ∈ codewordsOfWeight n m W ↔ c ∈ communityCode n m ∧ hammingNorm c = W := by
  classical
  simp [codewordsOfWeight]

/-- The partition type of the unique vertex partition underlying a codeword `c ∈ C_{n,m}`. -/
noncomputable def codewordPartitionType {n m : ℕ} (c : Fin (n.choose 2) → ZMod 2)
    (hc : c ∈ communityCode n m) : PartitionType n m :=
  let P := (clusterPartitionEquiv m).symm ⟨(graphUpperEquiv n).symm c, hc⟩
  partitionTypeOfFinpartition P.1 P.2

/-- The Hamming weight of `c ∈ C_{n,m}` equals the weight of its partition type. -/
theorem partitionTypeWeight_codewordPartitionType {n m : ℕ}
    (c : Fin (n.choose 2) → ZMod 2) (hc : c ∈ communityCode n m) :
    partitionTypeWeight (codewordPartitionType c hc) = hammingNorm c := by
  let P := (clusterPartitionEquiv m).symm ⟨(graphUpperEquiv n).symm c, hc⟩
  have hwt := hammingNorm_graphUpperEquiv_clusterGraph P.1 P.2
  have hG : clusterGraph P.1 = (graphUpperEquiv n).symm c :=
    clusterGraph_clusterPartitionEquiv_symm m ⟨(graphUpperEquiv n).symm c, hc⟩
  rw [hG, Equiv.apply_symm_apply] at hwt
  exact hwt.symm

/-- The finite set of codewords in `C_{n,m}` having partition type `μ`. -/
noncomputable def codewordsOfPartitionType {n m : ℕ} (μ : PartitionType n m) :
    Finset (Fin (n.choose 2) → ZMod 2) := by
  classical
  exact (communityCodeFinset n m).filter fun c ↦
    ∃ hc : c ∈ communityCode n m, codewordPartitionType c hc = μ

@[simp]
theorem mem_codewordsOfPartitionType_iff {n m : ℕ} {μ : PartitionType n m}
    {c : Fin (n.choose 2) → ZMod 2} :
    c ∈ codewordsOfPartitionType μ ↔
      ∃ hc : c ∈ communityCode n m, codewordPartitionType c hc = μ := by
  classical
  simp only [codewordsOfPartitionType, Finset.mem_filter, mem_communityCodeFinset,
    and_iff_right_iff_imp]
  rintro ⟨hc, _⟩
  exact hc

/-- Every codeword of partition type `μ` has Hamming weight `partitionTypeWeight μ`. -/
theorem hammingNorm_eq_of_mem_codewordsOfPartitionType {n m : ℕ} {μ : PartitionType n m}
    {c : Fin (n.choose 2) → ZMod 2} (hc : c ∈ codewordsOfPartitionType μ) :
    hammingNorm c = partitionTypeWeight μ := by
  obtain ⟨hmem, rfl⟩ := mem_codewordsOfPartitionType_iff.1 hc
  exact (partitionTypeWeight_codewordPartitionType c hmem).symm

/-- The finite set `P_{n,m}(W)` of partition types realized by codewords of `C_{n,m}` of
Hamming weight `W` (Algorithm 1, line 4). -/
noncomputable def partitionTypesOfWeight (n m W : ℕ) : Finset (PartitionType n m) :=
  (codewordsOfWeight n m W).attach.image fun c ↦
    codewordPartitionType c.1 (mem_codewordsOfWeight_iff.1 c.2).1

/-- Every partition type in `partitionTypesOfWeight n m W` has weight `W`. -/
theorem partitionTypeWeight_eq_of_mem_partitionTypesOfWeight {n m W : ℕ}
    {μ : PartitionType n m} (hμ : μ ∈ partitionTypesOfWeight n m W) :
    partitionTypeWeight μ = W := by
  rw [partitionTypesOfWeight, Finset.mem_image] at hμ
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := hμ
  rw [partitionTypeWeight_codewordPartitionType]
  exact (mem_codewordsOfWeight_iff.1 hc).2

private lemma exists_finpartition_of_list_sum :
    ∀ (l : List ℕ) (n : ℕ), (∀ a ∈ l, 1 ≤ a) → l.sum = n →
      ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
        P.parts.val.map Finset.card = (l : Multiset ℕ)
  | [], n, _, hsum => by
    subst hsum
    have hemp : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
    refine ⟨⊥, ?_⟩
    have hparts : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ := by
      have hsub : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts ⊆ ∅ := by
        intro B hB
        have hle := (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).le hB
        rw [hemp] at hle
        exact False.elim ((⊥ : Finpartition _).ne_empty hB (Finset.subset_empty.1 hle))
      exact Finset.subset_empty.1 hsub
    have hval : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts.val = 0 :=
      congrArg Finset.val hparts
    exact (congrArg (Multiset.map Finset.card) hval).trans rfl
  | a :: t, n, hpos, hsum => by
    simp only [List.sum_cons] at hsum
    subst hsum
    have ha1 : 1 ≤ a := hpos a (by simp)
    obtain ⟨Q, hQ⟩ := exists_finpartition_of_list_sum t t.sum
      (fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)) rfl
    let A : Finset (Fin (a + t.sum)) := Finset.univ.filter fun x : Fin (a + t.sum) ↦ x.1 < a
    have hAcard : A.card = a := by
      have hinj : Injective (Fin.castLE (by omega : a ≤ a + t.sum)) := Fin.castLE_injective _
      have himg : A = Finset.univ.image (Fin.castLE (by omega : a ≤ a + t.sum)) := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hAne : A ≠ ∅ := by
      rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos, hAcard]
      exact ha1
    let f : Fin t.sum ↪ Fin (a + t.sum) :=
      ⟨fun i ↦ ⟨a + i.1, by omega⟩, fun i j hij ↦ Fin.ext (by
        have := congrArg Fin.val hij
        dsimp only at this
        omega)⟩
    have hf_univ : (Finset.univ : Finset (Fin t.sum)).map f = Finset.univ \ A := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff, A,
        Finset.mem_filter, not_lt]
      constructor
      · rintro ⟨i, rfl⟩
        change a ≤ a + i.1
        omega
      · intro hxa
        refine ⟨⟨x.1 - a, by omega⟩, Fin.ext ?_⟩
        change a + (x.1 - a) = x.1
        omega
    let Q' : Finpartition (Finset.univ \ A) :=
      { parts := Q.parts.map ⟨Finset.map f, Finset.map_injective f⟩
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_map]
          rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
          have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (Finset.map f) h)
          exact (Finset.disjoint_map f).2 (Q.disjoint hB₁ hB₂ hBne)
        sup_parts := by
          rw [← hf_univ, Finset.sup_map]
          change Q.parts.sup (fun B ↦ B.map f) = (Finset.univ : Finset (Fin t.sum)).map f
          ext x
          simp only [Finset.mem_sup, Finset.mem_map]
          constructor
          · rintro ⟨B, hB, b, hb, rfl⟩
            exact ⟨b, Q.le hB hb, rfl⟩
          · rintro ⟨b, hb, rfl⟩
            obtain ⟨B, hB, hbB⟩ := Q.exists_mem hb
            exact ⟨B, hB, b, hbB, rfl⟩
        bot_notMem := by
          rw [Finset.mem_map]
          rintro ⟨B, hB, hemp⟩
          change B.map f = ⊥ at hemp
          obtain ⟨b, hb⟩ := Q.nonempty_of_mem_parts hB
          have hfb : f b ∈ B.map f := Finset.mem_map_of_mem f hb
          rw [hemp] at hfb
          simp at hfb }
    have hunion : (Finset.univ \ A) ∪ A = (Finset.univ : Finset (Fin (a + t.sum))) := by
      rw [Finset.union_comm]
      exact sup_sdiff_cancel_right (Finset.subset_univ A)
    let P : Finpartition (Finset.univ : Finset (Fin (a + t.sum))) :=
      Q'.extend hAne disjoint_sdiff_self_right.symm hunion
    have hA_notMem : A ∉ Q'.parts := by
      intro hAQ'
      obtain ⟨x, hxA⟩ := Finset.nonempty_iff_ne_empty.2 hAne
      have hx_sdiff := Q'.le hAQ' hxA
      exact (Finset.mem_sdiff.1 hx_sdiff).2 hxA
    refine ⟨P, ?_⟩
    have hparts_val : P.parts.val = A ::ₘ Q'.parts.val := by
      simp only [P, Finpartition.extend_parts]
      exact Finset.insert_val_of_notMem hA_notMem
    have hQ'_val : Q'.parts.val = Q.parts.val.map (Finset.map f) := by
      simp [Q']
    rw [hparts_val, Multiset.map_cons, hAcard, hQ'_val, Multiset.map_map]
    have hcard_map : (Q.parts.val.map (Finset.card ∘ Finset.map f)) =
        Q.parts.val.map Finset.card := by
      refine Multiset.map_congr rfl fun B _ ↦ ?_
      simp
    rw [hcard_map, hQ]
    rfl

/-- For `1 ≤ m`, `partitionTypesOfWeight n m W` consists of all partition types in
`PartitionType n m` of weight `W` (Algorithm 1, line 4). -/
theorem mem_partitionTypesOfWeight_iff {n m W : ℕ} (hm : 1 ≤ m) {μ : PartitionType n m} :
    μ ∈ partitionTypesOfWeight n m W ↔ partitionTypeWeight μ = W := by
  refine ⟨partitionTypeWeight_eq_of_mem_partitionTypesOfWeight, fun hW ↦ ?_⟩
  obtain ⟨l, hl⟩ := Quotient.exists_rep μ.1.parts
  have hls : (l : Multiset ℕ) = μ.1.parts := hl
  obtain ⟨P, hP_parts⟩ := exists_finpartition_of_list_sum l n
    (fun a ha ↦ hm.trans (μ.2 a (hls ▸ Multiset.mem_coe.2 ha)))
    ((congrArg Multiset.sum hls).trans μ.1.parts_sum)
  have hP_ge : ∀ B ∈ P.parts, m ≤ B.card := fun B hB ↦ by
    apply μ.2 B.card
    rw [← hls, ← hP_parts]
    exact Multiset.mem_map.2 ⟨B, Finset.mem_def.1 hB, rfl⟩
  let c : Fin (n.choose 2) → ZMod 2 := graphUpperEquiv n (clusterGraph P)
  have hc_mem : c ∈ communityCode n m := by
    rw [mem_communityCode_iff, Equiv.symm_apply_apply]
    exact isClusterGraph_clusterGraph hP_ge
  have hc_norm : hammingNorm c = W := by
    rw [hammingNorm_graphUpperEquiv_clusterGraph P hP_ge]
    have hμ_eq : partitionTypeOfFinpartition P hP_ge = μ :=
      PartitionType.ext (hP_parts.trans hls)
    rw [hμ_eq]
    exact hW
  have hc_wt : c ∈ codewordsOfWeight n m W :=
    mem_codewordsOfWeight_iff.2 ⟨hc_mem, hc_norm⟩
  rw [partitionTypesOfWeight, Finset.mem_image]
  refine ⟨⟨c, hc_wt⟩, Finset.mem_attach _ _, ?_⟩
  apply PartitionType.ext
  have hQ_eq : ((clusterPartitionEquiv m).symm ⟨(graphUpperEquiv n).symm c, hc_mem⟩).1 = P := by
    apply clusterGraph_injective
    have h1 := clusterGraph_clusterPartitionEquiv_symm m ⟨(graphUpperEquiv n).symm c, hc_mem⟩
    rw [h1]
    exact (graphUpperEquiv n).symm_apply_apply (clusterGraph P)
  simp only [codewordPartitionType, partitionTypeOfFinpartition_parts, hQ_eq]
  exact hP_parts.trans hls

/-! ### Weight-shell pruning inequality -/

/-- Weight-shell lower bound on BAC discrepancy (`Section IV`, `while Δ < ρ`): if the absolute
Hamming-weight difference between `c` and `y` is at least `ρ`, then `δ_{p,q}(y, c) ≥ ρ`. -/
theorem le_bacDiscrepancy_of_abs_hammingNorm_sub_ge {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    {N : ℕ} {y c : Fin N → ZMod 2} {ρ : ℝ}
    (hρ : ρ ≤ |(hammingNorm c : ℝ) - (hammingNorm y : ℝ)|) :
    ρ ≤ InformationTheory.bacDiscrepancy p q y c := by
  rw [abs_sub_comm] at hρ
  exact hρ.trans (InformationTheory.abs_hammingNorm_sub_le_bacDiscrepancy hp hpq hpq1 y c)

/-- Weight-shell pruning criterion (`Section IV`, `while Δ < ρ`): no codeword `c` whose Hamming
weight differs from `wt_H(y)` by at least `ρ` can have BAC discrepancy strictly less than `ρ`. -/
theorem not_bacDiscrepancy_lt_of_shell_ge {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    {N : ℕ} {y c : Fin N → ZMod 2} {ρ : ℝ}
    (hρ : ρ ≤ |(hammingNorm c : ℝ) - (hammingNorm y : ℝ)|) :
    ¬ InformationTheory.bacDiscrepancy p q y c < ρ :=
  not_lt.mpr (le_bacDiscrepancy_of_abs_hammingNorm_sub_ge hp hpq hpq1 hρ)

/-- Natural-number weight-shell lower bound on BAC discrepancy. -/
theorem le_bacDiscrepancy_of_natAbs_hammingNorm_sub_ge {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    {N : ℕ} {y c : Fin N → ZMod 2} {Δ : ℕ} {ρ : ℝ}
    (hΔ : Δ ≤ ((hammingNorm c : ℤ) - (hammingNorm y : ℤ)).natAbs)
    (hρ : ρ ≤ (Δ : ℝ)) :
    ρ ≤ InformationTheory.bacDiscrepancy p q y c := by
  have hcast : (Δ : ℝ) ≤ (((hammingNorm y : ℤ) - (hammingNorm c : ℤ)).natAbs : ℝ) := by
    rw [← Int.natAbs_neg, neg_sub]
    exact_mod_cast hΔ
  exact hρ.trans
    (hcast.trans (InformationTheory.natAbs_hammingNorm_sub_le_bacDiscrepancy hp hpq hpq1 y c))

/-! ### SASH decoder state, shell step, and loop execution -/

/-- Decoder state for SASH on `n` vertices, tracking the incumbent codeword estimate `estimate`
and current search radius `radius` (Algorithm 1, lines 6–18). -/
@[ext]
structure SashState (n : ℕ) where
  /-- Current best codeword estimate `\hat{x}`. -/
  estimate : Fin (n.choose 2) → ZMod 2
  /-- Current search radius `ρ`. -/
  radius : ℝ

/-- Initial SASH decoder state `(1, \binom{n}{2})` (Algorithm 1, line 6). -/
@[expose] def initialSashState (n : ℕ) : SashState n :=
  ⟨1, (n.choose 2 : ℝ)⟩

@[simp]
theorem initialSashState_estimate (n : ℕ) :
    (initialSashState n).estimate = (1 : Fin (n.choose 2) → ZMod 2) :=
  rfl

@[simp]
theorem initialSashState_radius (n : ℕ) :
    (initialSashState n).radius = (n.choose 2 : ℝ) :=
  rfl

/-- For `m ≤ n`, the initial incumbent codeword `1` belongs to `C_{n,m}`. -/
theorem initialSashState_estimate_mem {n m : ℕ} (hmn : m ≤ n) :
    (initialSashState n).estimate ∈ communityCode n m :=
  one_mem_communityCode hmn

/-- The discrepancy from `y` to the initial estimate `1` is at most the initial radius
`n.choose 2`. -/
theorem bacDiscrepancy_initialSashState_le (p q : ℝ) (n : ℕ)
    (y : Fin (n.choose 2) → ZMod 2) :
    InformationTheory.bacDiscrepancy p q y (initialSashState n).estimate ≤
      (initialSashState n).radius := by
  rw [initialSashState_estimate, initialSashState_radius,
    InformationTheory.bacDiscrepancy_one_right, Fintype.card_fin]
  have hy : (0 : ℝ) ≤ (hammingNorm y : ℝ) := Nat.cast_nonneg _
  linarith

/-- Single-candidate state update in SASH (Algorithm 1, lines 11–13). -/
noncomputable def sashUpdateCandidate {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (c : Fin (n.choose 2) → ZMod 2) : SashState n :=
  let δ := InformationTheory.bacDiscrepancy p q y c
  if δ < st.radius then ⟨c, δ⟩ else st

theorem sashUpdateCandidate_def {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (c : Fin (n.choose 2) → ZMod 2) :
    sashUpdateCandidate p q y st c =
      if InformationTheory.bacDiscrepancy p q y c < st.radius then
        ⟨c, InformationTheory.bacDiscrepancy p q y c⟩
      else st := by
  rw [sashUpdateCandidate]

/-- Fold SASH candidate updates over a list of candidate codewords (Algorithm 1, lines 8–15). -/
noncomputable def sashUpdateList {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (cs : List (Fin (n.choose 2) → ZMod 2)) : SashState n :=
  cs.foldl (sashUpdateCandidate p q y) st

theorem sashUpdateList_def {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (cs : List (Fin (n.choose 2) → ZMod 2)) :
    sashUpdateList p q y st cs = cs.foldl (sashUpdateCandidate p q y) st := by
  rw [sashUpdateList]

/-- One radial shell step of SASH at distance `Δ` (Algorithm 1, lines 8–16). -/
noncomputable def sashShellStep {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (shellCandidates : List (Fin (n.choose 2) → ZMod 2)) : SashState n :=
  sashUpdateList p q y st shellCandidates

theorem sashShellStep_def {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (shellCandidates : List (Fin (n.choose 2) → ZMod 2)) :
    sashShellStep p q y st shellCandidates = sashUpdateList p q y st shellCandidates := by
  rw [sashShellStep]

private lemma sashUpdateCandidate_radius_le {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (c : Fin (n.choose 2) → ZMod 2) :
    (sashUpdateCandidate p q y st c).radius ≤ st.radius := by
  rw [sashUpdateCandidate_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

private lemma sashUpdateCandidate_radius_le_self {n : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2) (st : SashState n) (c : Fin (n.choose 2) → ZMod 2) :
    (sashUpdateCandidate p q y st c).radius ≤ InformationTheory.bacDiscrepancy p q y c := by
  rw [sashUpdateCandidate_def]
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp h

private lemma sashUpdateCandidate_invariant {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (c : Fin (n.choose 2) → ZMod 2)
    (hinv : InformationTheory.bacDiscrepancy p q y st.estimate ≤ st.radius) :
    InformationTheory.bacDiscrepancy p q y (sashUpdateCandidate p q y st c).estimate ≤
      (sashUpdateCandidate p q y st c).radius := by
  rw [sashUpdateCandidate_def]
  split_ifs
  · exact le_rfl
  · exact hinv

private lemma sashUpdateCandidate_estimate_mem {n m : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2) (st : SashState n) (c : Fin (n.choose 2) → ZMod 2)
    (hst : st.estimate ∈ communityCode n m) (hc : c ∈ communityCode n m) :
    (sashUpdateCandidate p q y st c).estimate ∈ communityCode n m := by
  rw [sashUpdateCandidate_def]
  split_ifs
  · exact hc
  · exact hst

private lemma sashUpdateList_radius_le {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2) :
    ∀ (cs : List (Fin (n.choose 2) → ZMod 2)) (st : SashState n),
      (sashUpdateList p q y st cs).radius ≤ st.radius
  | [], _ => le_rfl
  | c :: cs, st =>
    (sashUpdateList_radius_le p q y cs (sashUpdateCandidate p q y st c)).trans
      (sashUpdateCandidate_radius_le p q y st c)

private lemma sashUpdateList_invariant {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2) :
    ∀ (cs : List (Fin (n.choose 2) → ZMod 2)) (st : SashState n),
      InformationTheory.bacDiscrepancy p q y st.estimate ≤ st.radius →
      InformationTheory.bacDiscrepancy p q y (sashUpdateList p q y st cs).estimate ≤
        (sashUpdateList p q y st cs).radius
  | [], _, hinv => hinv
  | c :: cs, st, hinv =>
    sashUpdateList_invariant p q y cs (sashUpdateCandidate p q y st c)
      (sashUpdateCandidate_invariant p q y st c hinv)

private lemma sashUpdateList_estimate_mem {n m : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2) :
    ∀ (cs : List (Fin (n.choose 2) → ZMod 2)) (st : SashState n),
      st.estimate ∈ communityCode n m →
      (∀ c ∈ cs, c ∈ communityCode n m) →
      (sashUpdateList p q y st cs).estimate ∈ communityCode n m
  | [], _, hst, _ => hst
  | a :: cs, st, hst, hcs =>
    sashUpdateList_estimate_mem p q y cs (sashUpdateCandidate p q y st a)
      (sashUpdateCandidate_estimate_mem p q y st a hst (hcs a List.mem_cons_self))
      fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)

private lemma sashUpdateList_radius_le_of_mem {n : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2) :
    ∀ (cs : List (Fin (n.choose 2) → ZMod 2)) (st : SashState n)
      {c : Fin (n.choose 2) → ZMod 2}, c ∈ cs →
      (sashUpdateList p q y st cs).radius ≤ InformationTheory.bacDiscrepancy p q y c
  | [], _, _, hc => nomatch hc
  | a :: cs, st, c, hc => by
    rcases List.mem_cons.1 hc with rfl | htail
    · exact (sashUpdateList_radius_le p q y cs (sashUpdateCandidate p q y st c)).trans
        (sashUpdateCandidate_radius_le_self p q y st c)
    · exact sashUpdateList_radius_le_of_mem p q y cs (sashUpdateCandidate p q y st a) htail

/-- If every candidate in `cs` has BAC discrepancy at least `st.radius`, `sashUpdateList` leaves
the decoder state `st` unchanged (Algorithm 1, lines 11–13). -/
theorem sashUpdateList_eq_of_forall_le {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (cs : List (Fin (n.choose 2) → ZMod 2))
    (hle : ∀ c ∈ cs, st.radius ≤ InformationTheory.bacDiscrepancy p q y c) :
    sashUpdateList p q y st cs = st := by
  induction cs generalizing st with
  | nil => rfl
  | cons a cs ih =>
    have hst : sashUpdateCandidate p q y st a = st := by
      rw [sashUpdateCandidate_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hle a List.mem_cons_self))]
    simpa only [sashUpdateList_def, List.foldl_cons, hst] using
      ih st fun c hc ↦ hle c (List.mem_cons_of_mem _ hc)

/-- Whenever `cs` contains a candidate strictly beating `st.radius`, `sashUpdateList` updates the
state to `⟨c, δ_{p,q}(y, c)⟩` for a candidate `c ∈ cs` achieving the minimum BAC discrepancy over
`cs` (Algorithm 1, lines 11–13). -/
theorem exists_mem_sashUpdateList_eq {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (st : SashState n) (cs : List (Fin (n.choose 2) → ZMod 2))
    (hlt : ∃ c ∈ cs, InformationTheory.bacDiscrepancy p q y c < st.radius) :
    ∃ c ∈ cs, sashUpdateList p q y st cs = ⟨c, InformationTheory.bacDiscrepancy p q y c⟩ ∧
      ∀ c' ∈ cs, InformationTheory.bacDiscrepancy p q y c ≤
        InformationTheory.bacDiscrepancy p q y c' := by
  induction cs generalizing st with
  | nil =>
    obtain ⟨c, hc, _⟩ := hlt
    nomatch hc
  | cons a cs ih =>
    let st₁ := sashUpdateCandidate p q y st a
    by_cases htail : ∃ c ∈ cs, InformationTheory.bacDiscrepancy p q y c < st₁.radius
    · obtain ⟨c, hc, heq, hmin⟩ := ih st₁ htail
      refine ⟨c, List.mem_cons_of_mem _ hc, ?_, ?_⟩
      · simpa only [sashUpdateList_def, List.foldl_cons] using heq
      · intro c' hc'
        rcases List.mem_cons.1 hc' with rfl | hc'
        · obtain ⟨d, hd, hdlt⟩ := htail
          exact (hmin d hd).trans
            (hdlt.le.trans (sashUpdateCandidate_radius_le_self p q y st c'))
        · exact hmin c' hc'
    · have hge : ∀ c ∈ cs, st₁.radius ≤ InformationTheory.bacDiscrepancy p q y c := by
        intro c hc
        exact not_lt.mp fun hltc ↦ htail ⟨c, hc, hltc⟩
      have ha_lt : InformationTheory.bacDiscrepancy p q y a < st.radius := by
        by_contra hnot
        have hst₁ : st₁ = st := by
          dsimp only [st₁]
          rw [sashUpdateCandidate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        obtain ⟨c, hc, hclt⟩ := hlt
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hnot hclt
        · exact htail ⟨c, hc, hst₁ ▸ hclt⟩
      have hst₁ : st₁ = ⟨a, InformationTheory.bacDiscrepancy p q y a⟩ := by
        dsimp only [st₁]
        rw [sashUpdateCandidate_def, ite_eq_left_iff.mpr fun h ↦ absurd ha_lt h]
      refine ⟨a, List.mem_cons_self, ?_, ?_⟩
      · calc
          sashUpdateList p q y st (a :: cs) = sashUpdateList p q y st₁ cs := by
            simp only [sashUpdateList_def, List.foldl_cons, st₁]
          _ = st₁ := sashUpdateList_eq_of_forall_le p q y st₁ cs hge
          _ = ⟨a, InformationTheory.bacDiscrepancy p q y a⟩ := hst₁
      · intro c' hc'
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact le_rfl
        · have hrad : st₁.radius = InformationTheory.bacDiscrepancy p q y a := by rw [hst₁]
          exact hrad ▸ hge c' hc'

/-- Bounded execution of SASH's `while Δ < ρ` radial search loop (Algorithm 1, lines 7–17). -/
noncomputable def sashRun {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    SashState n → ℕ → ℕ → SashState n
  | st, _, 0 => st
  | st, Δ, fuel + 1 =>
    if (Δ : ℝ) < st.radius then
      sashRun p q y samples (sashShellStep p q y st (samples Δ)) (Δ + 1) fuel
    else
      st

/-- The final shell counter `Δ` at which `sashRun` terminates. -/
noncomputable def sashFinalDelta {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    SashState n → ℕ → ℕ → ℕ
  | _, Δ, 0 => Δ
  | st, Δ, fuel + 1 =>
    if (Δ : ℝ) < st.radius then
      sashFinalDelta p q y samples (sashShellStep p q y st (samples Δ)) (Δ + 1) fuel
    else
      Δ

/-- SASH codeword estimate returned after radial fuel `n.choose 2 + 1` (Algorithm 1, line 18). -/
noncomputable def sashDecode {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    Fin (n.choose 2) → ZMod 2 :=
  (sashRun p q y samples (initialSashState n) 0 (n.choose 2 + 1)).estimate

theorem sashDecode_def {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    sashDecode p q y samples =
      (sashRun p q y samples (initialSashState n) 0 (n.choose 2 + 1)).estimate := by
  rw [sashDecode]

private lemma sashRun_radius_le {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    ∀ (fuel : ℕ) (st : SashState n) (Δ : ℕ),
      (sashRun p q y samples st Δ fuel).radius ≤ st.radius
  | 0, _, _ => le_rfl
  | fuel + 1, st, Δ => by
    simp only [sashRun]
    split_ifs
    · exact (sashRun_radius_le p q y samples fuel _ _).trans
        (sashUpdateList_radius_le p q y (samples Δ) st)
    · exact le_rfl

private lemma sashRun_invariant {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    ∀ (fuel : ℕ) (st : SashState n) (Δ : ℕ),
      InformationTheory.bacDiscrepancy p q y st.estimate ≤ st.radius →
      InformationTheory.bacDiscrepancy p q y (sashRun p q y samples st Δ fuel).estimate ≤
        (sashRun p q y samples st Δ fuel).radius
  | 0, _, _, hinv => hinv
  | fuel + 1, st, Δ, hinv => by
    simp only [sashRun]
    split_ifs
    · exact sashRun_invariant p q y samples fuel _ _
        (sashUpdateList_invariant p q y (samples Δ) st hinv)
    · exact hinv

private lemma sashRun_estimate_mem {n m : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    ∀ (fuel : ℕ) (st : SashState n) (Δ : ℕ),
      st.estimate ∈ communityCode n m →
      (∀ k c, c ∈ samples k → c ∈ communityCode n m) →
      (sashRun p q y samples st Δ fuel).estimate ∈ communityCode n m
  | 0, _, _, hst, _ => hst
  | fuel + 1, st, Δ, hst, hsamples => by
    simp only [sashRun]
    split_ifs
    · exact sashRun_estimate_mem p q y samples fuel _ _
        (sashUpdateList_estimate_mem p q y (samples Δ) st hst (hsamples Δ)) hsamples
    · exact hst

/-- Whenever `m ≤ n` and every candidate in every shell belongs to `C_{n,m}`, the output of
`sashDecode` belongs to `C_{n,m}`. -/
theorem sashDecode_mem_communityCode {n m : ℕ} (hmn : m ≤ n)
    (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2))
    (hsamples : ∀ Δ c, c ∈ samples Δ → c ∈ communityCode n m) :
    sashDecode p q y samples ∈ communityCode n m :=
  sashRun_estimate_mem p q y samples (n.choose 2 + 1) (initialSashState n) 0
    (initialSashState_estimate_mem hmn) hsamples

/-- The BAC discrepancy of the returned SASH estimate is bounded above by the final search
radius. -/
theorem bacDiscrepancy_sashDecode_le_radius {n : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
      (sashRun p q y samples (initialSashState n) 0 (n.choose 2 + 1)).radius :=
  sashRun_invariant p q y samples (n.choose 2 + 1) (initialSashState n) 0
    (bacDiscrepancy_initialSashState_le p q n y)

private lemma sashRun_terminates_aux {n : ℕ} (p q : ℝ) (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) (N : ℕ) :
    ∀ (fuel : ℕ) (st : SashState n) (Δ : ℕ),
      st.radius ≤ (N : ℝ) → N + 1 ≤ Δ + fuel →
      ¬ ((sashFinalDelta p q y samples st Δ fuel : ℝ) <
        (sashRun p q y samples st Δ fuel).radius)
  | 0, st, Δ, hrad, hfuel => by
    simp only [sashFinalDelta, sashRun, not_lt]
    have hlt : (N : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : N < Δ)
    linarith
  | fuel + 1, st, Δ, hrad, hfuel => by
    simp only [sashFinalDelta, sashRun]
    split_ifs with hlt
    · refine sashRun_terminates_aux p q y samples N fuel _ _ ?_ (by omega)
      exact (sashUpdateList_radius_le p q y (samples Δ) st).trans hrad
    · exact hlt

/-- The SASH `while Δ < ρ` loop terminates within at most `n.choose 2 + 1` iterations, with final
search radius at most the final shell index. -/
theorem sashRun_terminates_in_choose_two_add_one {n : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    let stFinal := sashRun p q y samples (initialSashState n) 0 (n.choose 2 + 1)
    let ΔFinal := sashFinalDelta p q y samples (initialSashState n) 0 (n.choose 2 + 1)
    ¬ ((ΔFinal : ℝ) < stFinal.radius) :=
  sashRun_terminates_aux p q y samples (n.choose 2) (n.choose 2 + 1)
    (initialSashState n) 0 le_rfl (by omega)

private lemma sashRun_radius_le_of_mem_samples_aux {n : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2)) :
    ∀ (fuel : ℕ) (st : SashState n) (Δ k : ℕ) {c : Fin (n.choose 2) → ZMod 2},
      Δ ≤ k → k < sashFinalDelta p q y samples st Δ fuel → c ∈ samples k →
      (sashRun p q y samples st Δ fuel).radius ≤ InformationTheory.bacDiscrepancy p q y c
  | 0, _, Δ, k, _, hΔk, hklt, _ => by
    simp only [sashFinalDelta] at hklt
    omega
  | fuel + 1, st, Δ, k, c, hΔk, hklt, hc => by
    simp only [sashFinalDelta, sashRun] at hklt ⊢
    split_ifs at hklt ⊢
    · rcases eq_or_lt_of_le hΔk with rfl | hlt
      · exact (sashRun_radius_le p q y samples fuel _ _).trans
          (sashUpdateList_radius_le_of_mem p q y (samples Δ) st hc)
      · exact sashRun_radius_le_of_mem_samples_aux p q y samples fuel _ _ k
          (Nat.succ_le_of_lt hlt) hklt hc
    · omega

/-- Every candidate inspected in any shell `Δ < Δ_final` has discrepancy at least that of the
returned SASH estimate. -/
theorem bacDiscrepancy_sashDecode_le_of_mem_samples {n : ℕ} (p q : ℝ)
    (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2))
    {Δ : ℕ} (hΔ : Δ < sashFinalDelta p q y samples (initialSashState n) 0 (n.choose 2 + 1))
    {c : Fin (n.choose 2) → ZMod 2} (hc : c ∈ samples Δ) :
    InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
      InformationTheory.bacDiscrepancy p q y c :=
  (bacDiscrepancy_sashDecode_le_radius p q y samples).trans
    (sashRun_radius_le_of_mem_samples_aux p q y samples (n.choose 2 + 1)
      (initialSashState n) 0 Δ (Nat.zero_le Δ) hΔ hc)

/-- **Maximum-likelihood optimality of SASH under exhaustive shell search (`Section IV`)**:
when `0 < p ≤ q`, `p + q < 1`, `m ≤ n`, every candidate in `samples` belongs to `C_{n,m}`, and
every radial shell `Δ` includes all codewords in `C_{n,m}` at weight distance
`|wt_H(c) - wt_H(y)| = Δ`, `sashDecode` returns a valid codeword in `C_{n,m}` achieving global
minimum discrepancy and maximum likelihood over `C_{n,m}`. -/
theorem sashDecode_optimal_of_exhaustive {n m : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    (hmn : m ≤ n)
    (y : Fin (n.choose 2) → ZMod 2)
    (samples : ℕ → List (Fin (n.choose 2) → ZMod 2))
    (hsamples_mem : ∀ Δ c, c ∈ samples Δ → c ∈ communityCode n m)
    (hexh : ∀ Δ (c : Fin (n.choose 2) → ZMod 2), c ∈ communityCode n m →
      ((hammingNorm c : ℤ) - (hammingNorm y : ℤ)).natAbs = Δ → c ∈ samples Δ) :
    sashDecode p q y samples ∈ communityCode n m ∧
    (∀ c ∈ communityCode n m,
      InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
        InformationTheory.bacDiscrepancy p q y c) ∧
    (∀ c ∈ communityCode n m,
      InformationTheory.bacTransitionProb p q y c ≤
        InformationTheory.bacTransitionProb p q y (sashDecode p q y samples)) := by
  have hmem : sashDecode p q y samples ∈ communityCode n m :=
    sashDecode_mem_communityCode hmn p q y samples hsamples_mem
  have hmin : ∀ c ∈ communityCode n m,
      InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
        InformationTheory.bacDiscrepancy p q y c := by
    intro c hc
    set Δ := ((hammingNorm c : ℤ) - (hammingNorm y : ℤ)).natAbs
    set ΔFinal := sashFinalDelta p q y samples (initialSashState n) 0 (n.choose 2 + 1)
    by_cases hlt : Δ < ΔFinal
    · exact bacDiscrepancy_sashDecode_le_of_mem_samples p q y samples hlt (hexh Δ c hc rfl)
    · have hge : ΔFinal ≤ Δ := not_lt.mp hlt
      have hterm :
          (sashRun p q y samples (initialSashState n) 0 (n.choose 2 + 1)).radius ≤
            (ΔFinal : ℝ) :=
        not_lt.mp (sashRun_terminates_in_choose_two_add_one p q y samples)
      have hcast : (ΔFinal : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hge
      exact (bacDiscrepancy_sashDecode_le_radius p q y samples).trans
        (le_bacDiscrepancy_of_natAbs_hammingNorm_sub_ge hp hpq hpq1 le_rfl (hterm.trans hcast))
  refine ⟨hmem, hmin, fun c hc ↦ ?_⟩
  exact (InformationTheory.bacTransitionProb_le_iff_bacDiscrepancy_le hp hpq hpq1 y
    (sashDecode p q y samples) c).2 (hmin c hc)

/-! ### Partition-type-indexed shell assembly (Algorithm 1, lines 8–15) -/

/-- Achievable codeword weights in `{w - Δ, w + Δ} ∩ L` at radial distance `Δ` from `w`
(Algorithm 1, line 8). -/
noncomputable def shellWeights (n m w Δ : ℕ) : Finset ℕ := by
  classical
  exact (codeWeightSpectrum n m).filter fun W ↦ ((W : ℤ) - (w : ℤ)).natAbs = Δ

@[simp]
theorem mem_shellWeights_iff {n m w Δ W : ℕ} :
    W ∈ shellWeights n m w Δ ↔
      W ∈ codeWeightSpectrum n m ∧ ((W : ℤ) - (w : ℤ)).natAbs = Δ := by
  classical
  simp [shellWeights]

/-- Assemble the candidate list for shell `Δ` from per-partition-type candidate lists
`typeSamples : PartitionType n m → List (Fin (n.choose 2) → ZMod 2)` by iterating over
`W ∈ {wt_H(y) - Δ, wt_H(y) + Δ} ∩ L` and `μ ∈ P_{n,m}(W)` (Algorithm 1, lines 8–10). -/
noncomputable def shellCandidatesOfTypeSamples (n m : ℕ)
    (y : Fin (n.choose 2) → ZMod 2)
    (typeSamples : PartitionType n m → List (Fin (n.choose 2) → ZMod 2))
    (Δ : ℕ) : List (Fin (n.choose 2) → ZMod 2) :=
  (shellWeights n m (hammingNorm y) Δ).toList.flatMap fun W ↦
    (partitionTypesOfWeight n m W).toList.flatMap typeSamples

/-- For any (not necessarily exhaustive, e.g. `t`-bounded) per-partition-type candidate lists
`typeSamples : PartitionType n m → List (Fin (n.choose 2) → ZMod 2)` consisting of valid codewords
of each partition type, `sashDecode` with `shellCandidatesOfTypeSamples` returns a codeword in
`C_{n,m}` whose BAC discrepancy is at most (and transition probability at least) that of every
candidate `c ∈ typeSamples μ` across all `μ : PartitionType n m`, including shells pruned by the
`while Δ < ρ` stopping rule. -/
theorem sashDecode_le_of_mem_typeSamples {n m : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (y : Fin (n.choose 2) → ZMod 2)
    (typeSamples : PartitionType n m → List (Fin (n.choose 2) → ZMod 2))
    (htype_mem : ∀ μ c, c ∈ typeSamples μ → c ∈ codewordsOfPartitionType μ) :
    let samples := shellCandidatesOfTypeSamples n m y typeSamples
    sashDecode p q y samples ∈ communityCode n m ∧
    (∀ μ c, c ∈ typeSamples μ →
      InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
        InformationTheory.bacDiscrepancy p q y c) ∧
    (∀ μ c, c ∈ typeSamples μ →
      InformationTheory.bacTransitionProb p q y c ≤
        InformationTheory.bacTransitionProb p q y (sashDecode p q y samples)) := by
  intro samples
  have hsamples_mem : ∀ Δ c, c ∈ samples Δ → c ∈ communityCode n m := by
    intro Δ c hc
    simp only [samples, shellCandidatesOfTypeSamples, List.mem_flatMap, Finset.mem_toList] at hc
    obtain ⟨_, _, μ, _, hcμ⟩ := hc
    obtain ⟨hmem, _⟩ := mem_codewordsOfPartitionType_iff.1 (htype_mem μ c hcμ)
    exact hmem
  have hmem : sashDecode p q y samples ∈ communityCode n m :=
    sashDecode_mem_communityCode hmn p q y samples hsamples_mem
  have hmin : ∀ μ c, c ∈ typeSamples μ →
      InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
        InformationTheory.bacDiscrepancy p q y c := by
    intro μ c hc
    obtain ⟨hc_code, hμ_eq⟩ := mem_codewordsOfPartitionType_iff.1 (htype_mem μ c hc)
    set Δ := ((hammingNorm c : ℤ) - (hammingNorm y : ℤ)).natAbs
    set ΔFinal := sashFinalDelta p q y samples (initialSashState n) 0 (n.choose 2 + 1)
    by_cases hlt : Δ < ΔFinal
    · have hc_sample : c ∈ samples Δ := by
        simp only [samples, shellCandidatesOfTypeSamples, List.mem_flatMap, Finset.mem_toList]
        have hW_spec : hammingNorm c ∈ codeWeightSpectrum n m :=
          mem_codeWeightSpectrum_iff.2 ⟨c, hc_code, rfl⟩
        have hW_shell : hammingNorm c ∈ shellWeights n m (hammingNorm y) Δ :=
          mem_shellWeights_iff.2 ⟨hW_spec, rfl⟩
        have hμ_mem : μ ∈ partitionTypesOfWeight n m (hammingNorm c) :=
          (mem_partitionTypesOfWeight_iff hm).2
            (hμ_eq ▸ partitionTypeWeight_codewordPartitionType c hc_code)
        exact ⟨hammingNorm c, hW_shell, μ, hμ_mem, hc⟩
      exact bacDiscrepancy_sashDecode_le_of_mem_samples p q y samples hlt hc_sample
    · have hge : ΔFinal ≤ Δ := not_lt.mp hlt
      have hterm :
          (sashRun p q y samples (initialSashState n) 0 (n.choose 2 + 1)).radius ≤
            (ΔFinal : ℝ) :=
        not_lt.mp (sashRun_terminates_in_choose_two_add_one p q y samples)
      have hcast : (ΔFinal : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hge
      exact (bacDiscrepancy_sashDecode_le_radius p q y samples).trans
        (le_bacDiscrepancy_of_natAbs_hammingNorm_sub_ge hp hpq hpq1 le_rfl (hterm.trans hcast))
  refine ⟨hmem, hmin, fun μ c hc ↦ ?_⟩
  exact (InformationTheory.bacTransitionProb_le_iff_bacDiscrepancy_le hp hpq hpq1 y
    (sashDecode p q y samples) c).2 (hmin μ c hc)

/-- Exhaustive sampling within every partition type `μ : PartitionType n m` yields an optimal
ML decoder via `shellCandidatesOfTypeSamples`. -/
theorem sashDecode_optimal_of_exhaustive_typeSamples {n m : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (y : Fin (n.choose 2) → ZMod 2)
    (typeSamples : PartitionType n m → List (Fin (n.choose 2) → ZMod 2))
    (htype_mem : ∀ μ c, c ∈ typeSamples μ → c ∈ codewordsOfPartitionType μ)
    (htype_exh : ∀ μ c, c ∈ codewordsOfPartitionType μ → c ∈ typeSamples μ) :
    let samples := shellCandidatesOfTypeSamples n m y typeSamples
    sashDecode p q y samples ∈ communityCode n m ∧
    (∀ c ∈ communityCode n m,
      InformationTheory.bacDiscrepancy p q y (sashDecode p q y samples) ≤
        InformationTheory.bacDiscrepancy p q y c) ∧
    (∀ c ∈ communityCode n m,
      InformationTheory.bacTransitionProb p q y c ≤
        InformationTheory.bacTransitionProb p q y (sashDecode p q y samples)) := by
  have hsub := sashDecode_le_of_mem_typeSamples hp hpq hpq1 hm hmn y typeSamples htype_mem
  refine ⟨hsub.1, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hc_mem : c ∈ typeSamples (codewordPartitionType c hc) :=
      htype_exh _ c (mem_codewordsOfPartitionType_iff.2 ⟨hc, rfl⟩)
    exact hsub.2.1 _ c hc_mem
  · have hc_mem : c ∈ typeSamples (codewordPartitionType c hc) :=
      htype_exh _ c (mem_codewordsOfPartitionType_iff.2 ⟨hc, rfl⟩)
    exact hsub.2.2 _ c hc_mem

/-! ### Concrete spectrum and decoder witness on `C_{4,2}` -/

/-- The achievable weight spectrum of `C_{4,2}` is `{2, 6}`. -/
theorem codeWeightSpectrum_four_two : codeWeightSpectrum 4 2 = {2, 6} := by
  classical
  ext W
  rw [mem_codeWeightSpectrum_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h42 : Nat.choose 4 2 = 6 := by decide
  have hwt_pos : ∀ k : Fin (Nat.choose 4 2 + 1),
      0 < weightDistribution 4 2 k ↔ ∃ c ∈ communityCode 4 2, hammingNorm c = k.1 := by
    intro k
    rw [weightDistribution_def, Finset.card_pos]
    simp [Finset.Nonempty, mem_communityCodeFinset]
  have hlist : ∀ k : Fin (Nat.choose 4 2 + 1),
      weightDistribution 4 2 k = [0, 0, 3, 0, 0, 0, 1][k.1] := by
    intro k
    have h := congrArg (fun l : List ℕ ↦ l[k.1]?) weightDistribution_four_two
    rw [List.getElem?_ofFn, dite_eq_left k.2] at h
    have hk7 : k.1 < 7 := by
      have hk := k.2
      omega
    rw [List.getElem?_eq_getElem (by simpa using hk7)] at h
    exact Option.some.inj h
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hk : hammingNorm c < Nat.choose 4 2 + 1 :=
      Nat.lt_succ_of_le (by simpa using hammingNorm_le_card_fintype (x := c))
    have hpos : 0 < weightDistribution 4 2 ⟨hammingNorm c, hk⟩ :=
      (hwt_pos ⟨hammingNorm c, hk⟩).2 ⟨c, hc, rfl⟩
    rw [hlist ⟨hammingNorm c, hk⟩] at hpos
    have hk7 : hammingNorm c < 7 := by omega
    rcases (by omega : hammingNorm c = 0 ∨ hammingNorm c = 1 ∨ hammingNorm c = 2 ∨
      hammingNorm c = 3 ∨ hammingNorm c = 4 ∨ hammingNorm c = 5 ∨ hammingNorm c = 6) with
      h0 | h1 | h2 | h3 | h4 | h5 | h6 <;> simp_all
  · rintro (rfl | rfl)
    · have hpos : 0 < weightDistribution 4 2 ⟨2, by decide⟩ := by
        rw [hlist ⟨2, by decide⟩]
        decide
      exact (hwt_pos ⟨2, by decide⟩).1 hpos
    · have hpos : 0 < weightDistribution 4 2 ⟨6, by decide⟩ := by
        rw [hlist ⟨6, by decide⟩]
        decide
      exact (hwt_pos ⟨6, by decide⟩).1 hpos

/-- On `C_{4,2}` over a BAC with `p = 1/10` and `q = 3/10`, exhaustive partition-type decoding
on a received codeword `y ∈ C_{4,2}` recovers `y` with discrepancy `0` and strictly higher
likelihood than every other codeword. -/
theorem sashDecode_four_two_exact_witness (y : Fin (Nat.choose 4 2) → ZMod 2)
    (hy : y ∈ communityCode 4 2) :
    let samples := shellCandidatesOfTypeSamples 4 2 y fun μ ↦ (codewordsOfPartitionType μ).toList
    sashDecode (1 / 10 : ℝ) (3 / 10 : ℝ) y samples = y := by
  intro samples
  have hopt := sashDecode_optimal_of_exhaustive_typeSamples (n := 4) (m := 2)
    (p := 1 / 10) (q := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) y (fun μ ↦ (codewordsOfPartitionType μ).toList)
    (fun μ c hc ↦ Finset.mem_toList.1 hc)
    (fun μ c hc ↦ Finset.mem_toList.2 hc)
  have hle := hopt.2.1 y hy
  rw [InformationTheory.bacDiscrepancy_self] at hle
  have hge := InformationTheory.bacDiscrepancy_nonneg (p := 1 / 10) (q := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) y (sashDecode (1 / 10 : ℝ) (3 / 10 : ℝ) y samples)
  exact ((InformationTheory.bacDiscrepancy_eq_zero_iff (p := 1 / 10) (q := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num)).1 (le_antisymm hle hge)).symm

end Papers.arxiv_2507_16583
