module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.BravermanMosselPrep
public import Papers.arxiv_2502_00841.BravermanMosselBound
public import Papers.arxiv_2502_00841.QueryModel
public import Papers.arxiv_2502_00841.NoisyBinarySearch
public import Papers.arxiv_2502_00841.SubsamplingChain
public import Papers.arxiv_2502_00841.BravermanMosselAlgDefs
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Correctness of the Braverman–Mossel Algorithm (Theorem 1)

This module completes the unconditional proof of **Theorem 1 (`theorem:mainbraverman`)** of
`arXiv:2502.00841` (originally Braverman–Mossel 2008): combining the deterministic query and work
bounds of `BravermanMosselAlgDefs` with disjoint-pair adaptivity independence
(`QueryProg.indepFun_of_disjoint`), zero-resampling MWU noisy binary search (`mwuSearchProg`),
and the subsampling-chain Chernoff bounds (`SubsamplingChain`), we prove that `nswrAlgProg`
returns an exact `s`-optimal permutation except with probability at most `(n : ℝ) ^ (-α)`.

## Main results

- `Papers.arxiv_2502_00841.nswrAlgProg_fail_prob_le`: failure probability `≤ n ^ (-α)`.
- `Papers.arxiv_2502_00841.theorem_mainbraverman`: full Theorem 1 (`theorem:mainbraverman`).
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-- Set of pairs connecting an element `x ∉ S` to elements of `S`. -/
private def starPairs {n : ℕ} (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S) :
    Finset (UpperPair n) :=
  (Finset.univ : Finset (Fin S.card)).image fun i ↦
    QueryProg.pairOf (subsetOrderEmb S i) x (fun h ↦ hx (h ▸ subsetOrderEmb_mem S i))

private theorem disjoint_subsetPairs_starPairs {n : ℕ} {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ S) :
    Disjoint (subsetPairs (subsetOrderEmb S).toEmbedding) (starPairs x S hx) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  rw [mem_subsetPairs] at hr1
  simp only [starPairs, Finset.mem_image, Finset.mem_univ, true_and] at hr2
  obtain ⟨p, rfl⟩ := hr1
  obtain ⟨i, hi⟩ := hr2
  rw [QueryProg.pairOf_eq_iff] at hi
  rcases hi with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hx (h2 ▸ subsetOrderEmb_mem S p.1.2)
  · exact hx (h2 ▸ subsetOrderEmb_mem S p.1.1)

private theorem subsetPairs_mono {n : ℕ} {S₀ S₁ : Finset (Fin n)} (hsub : S₀ ⊆ S₁) :
    subsetPairs (subsetOrderEmb S₀).toEmbedding ⊆ subsetPairs (subsetOrderEmb S₁).toEmbedding := by
  intro r hr
  rw [mem_subsetPairs] at hr ⊢
  obtain ⟨p, rfl⟩ := hr
  have h1 : subsetOrderEmb S₀ p.1.1 ∈ S₁ := hsub (subsetOrderEmb_mem S₀ p.1.1)
  have h2 : subsetOrderEmb S₀ p.1.2 ∈ S₁ := hsub (subsetOrderEmb_mem S₀ p.1.2)
  obtain ⟨i₁, hi₁⟩ := mem_iff_exists_subsetOrderEmb.mp h1
  obtain ⟨i₂, hi₂⟩ := mem_iff_exists_subsetOrderEmb.mp h2
  have hlt : i₁ < i₂ := by
    rw [← (subsetOrderEmb S₁).lt_iff_lt, hi₁, hi₂]
    exact (subsetOrderEmb S₀).strictMono p.2
  refine ⟨⟨(i₁, i₂), hlt⟩, ?_⟩
  rw [QueryProg.pairOf_eq_iff]
  exact Or.inl ⟨hi₁, hi₂⟩

private theorem starPairs_subset_subsetPairs {n : ℕ} {S₀ S₁ : Finset (Fin n)} (hsub : S₀ ⊆ S₁)
    {x : Fin n} (hx1 : x ∈ S₁) (hx0 : x ∉ S₀) :
    starPairs x S₀ hx0 ⊆ subsetPairs (subsetOrderEmb S₁).toEmbedding := by
  intro r hr
  simp only [starPairs, Finset.mem_image, Finset.mem_univ, true_and] at hr
  rw [mem_subsetPairs]
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨u, hu⟩ := mem_iff_exists_subsetOrderEmb.mp (hsub (subsetOrderEmb_mem S₀ i))
  obtain ⟨v, hv⟩ := mem_iff_exists_subsetOrderEmb.mp hx1
  have huv : u ≠ v := fun h ↦ hx0 (hv ▸ h ▸ hu ▸ subsetOrderEmb_mem S₀ i)
  by_cases hlt : u < v
  · refine ⟨⟨(u, v), hlt⟩, ?_⟩
    rw [QueryProg.pairOf_eq_iff]; exact Or.inl ⟨hu, hv⟩
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
    refine ⟨⟨(v, u), hgt⟩, ?_⟩
    rw [QueryProg.pairOf_eq_iff]; exact Or.inr ⟨hv, hu⟩

private theorem stageProg_queriesIn {n K : ℕ} (α ε : ℝ) (c : CoinSpace n K) :
    ∀ t : ℕ, QueryProg.QueriesIn (subsetPairs (subsetOrderEmb (subSet c t)).toEmbedding)
      (stageProg α ε c t) := by
  intro t
  induction t with
  | zero =>
    rw [stageProg_zero]
    exact bandedRefineProg_queriesIn _ _ _
  | succ t ih =>
    rw [stageProg_succ]
    have hsub := subSet_mono c (Nat.le_succ t)
    refine ((ih.mono (subsetPairs_mono hsub)).bind fun π₀ ↦ ?_)
    refine (searchManyProg_queriesIn ε _ _ fun x hx j s ↦ ?_).bind fun gapOf ↦ ?_
    · rw [Finset.mem_sort, Finset.mem_sdiff] at hx
      have hb : 2 * bmSearchSteps n α ε ≤ bmBlockSize n α ε := by rw [bmBlockSize_eq]; omega
      have hne := stageBlocks_ne hb π₀ hx.2 j s
      refine ⟨hne, starPairs_subset_subsetPairs hsub hx.1 hx.2 ?_⟩
      simp only [starPairs, Finset.mem_image, Finset.mem_univ, true_and]
      obtain ⟨hlt, hblk⟩ := stageBlocks_apply hb (subSet c t) π₀ j s
      exact ⟨π₀ ⟨4 * j.val * bmBlockSize n α ε + s.val, hlt⟩, by
        rw [QueryProg.pairOf_eq_iff]; exact Or.inl ⟨hblk.symm, rfl⟩⟩
    · exact bandedRefineProg_queriesIn _ _ _

/-- Number of elements of `S₀` strictly preceding `x` in the hidden ordering `σStar`. -/
private def gapInSubset {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S₀ : Finset (Fin n))
    (x : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin S₀.card)).filter fun y ↦
    σStar.symm (subsetOrderEmb S₀ y) < σStar.symm x).card

private theorem rank_lt_gapInSubset_iff {n : ℕ} (σStar : Equiv.Perm (Fin n))
    (S₀ : Finset (Fin n)) (x : Fin n) (u : Fin S₀.card) :
    ((inducedPerm σStar S₀).symm u).val < gapInSubset σStar S₀ x ↔
      σStar.symm (subsetOrderEmb S₀ u) < σStar.symm x := by
  let F := (Finset.univ : Finset (Fin S₀.card)).filter fun y ↦
    σStar.symm (subsetOrderEmb S₀ y) < σStar.symm x
  let R := F.image fun y ↦ ((inducedPerm σStar S₀).symm y).val
  have hRcard : R.card = F.card := Finset.card_image_of_injective F fun a b h ↦
    (inducedPerm σStar S₀).symm.injective (Fin.ext h)
  have hdown : ∀ k ∈ R, ∀ j < k, j ∈ R := by
    intro k hk j hjk
    rw [Finset.mem_image] at hk
    obtain ⟨y, hy, rfl⟩ := hk
    have hj_lt : j < S₀.card := lt_trans hjk ((inducedPerm σStar S₀).symm y).isLt
    let z : Fin S₀.card := inducedPerm σStar S₀ ⟨j, hj_lt⟩
    have hz_rank : ((inducedPerm σStar S₀).symm z).val = j := by simp [z]
    refine Finset.mem_image.mpr ⟨z, ?_, hz_rank⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hlt_zy : (inducedPerm σStar S₀).symm z < (inducedPerm σStar S₀).symm y := by
      change ((inducedPerm σStar S₀).symm z).val < ((inducedPerm σStar S₀).symm y).val
      omega
    exact ((inducedPerm_symm_lt_iff σStar S₀ z y).mp hlt_zy).trans hy
  have hReq : R = Finset.range F.card := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_range, hRcard])
    intro k hk
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    have hsub : Finset.range (k + 1) ⊆ R := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hdown k hk j hlt
      · exact hk
    have hle := (Finset.card_le_card hsub).trans_eq hRcard
    rw [Finset.card_range] at hle
    omega
  constructor
  · intro hlt
    have hmemR : ((inducedPerm σStar S₀).symm u).val ∈ R := by
      rw [hReq, Finset.mem_range]; exact hlt
    rw [Finset.mem_image] at hmemR
    obtain ⟨y, hy, heq⟩ := hmemR
    have huy : y = u := (inducedPerm σStar S₀).symm.injective (Fin.ext heq)
    subst huy
    exact (Finset.mem_filter.mp hy).2
  · intro hlt
    have hmemR : ((inducedPerm σStar S₀).symm u).val ∈ R :=
      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩, rfl⟩
    rwa [hReq, Finset.mem_range] at hmemR

private theorem gapInSubset_self {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S₀ : Finset (Fin n))
    (y : Fin S₀.card) :
    gapInSubset σStar S₀ (subsetOrderEmb S₀ y) = ((inducedPerm σStar S₀).symm y).val := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (rank_lt_gapInSubset_iff σStar S₀ (subsetOrderEmb S₀ y)
      (inducedPerm σStar S₀ ⟨gapInSubset σStar S₀ (subsetOrderEmb S₀ y),
        lt_trans hlt ((inducedPerm σStar S₀).symm y).isLt⟩)).mpr
    have h2 : σStar.symm (subsetOrderEmb S₀
        (inducedPerm σStar S₀ ⟨gapInSubset σStar S₀ (subsetOrderEmb S₀ y),
          lt_trans hlt ((inducedPerm σStar S₀).symm y).isLt⟩)) <
        σStar.symm (subsetOrderEmb S₀ y) := by
      rw [← inducedPerm_symm_lt_iff]
      simp only [Equiv.symm_apply_apply]
      exact hlt
    have h3 := h1 h2
    simp at h3
  · have h1 := (rank_lt_gapInSubset_iff σStar S₀ (subsetOrderEmb S₀ y) y).mp hgt
    exact lt_irrefl _ h1

/-- Deterministic merging displacement bound: if `π₀` has displacement `≤ D₀`, every new element
`x ∈ S₁ \ S₀` has gap estimate in `[q(x), q(x) + 2]`, and `¬HasSparseInterval σStar c t L`, then
`mergeStagePerm` has displacement `≤ L` on `S₁`. -/
private theorem mergeStagePerm_posDisplacement_le {n K t D₀ b : ℕ} (σStar : Equiv.Perm (Fin n))
    (c : CoinSpace n K) (hD0 : 2 * D₀ < b)
    {π₀ : Equiv.Perm (Fin (subSet c t).card)}
    (hπ₀ : posDisplacement (inducedPerm σStar (subSet c t)) π₀ ≤ D₀)
    {gapOf : Fin n → ℕ}
    (hgap : ∀ x ∈ subSet c (t + 1) \ subSet c t,
      gapInSubset σStar (subSet c t) x / (4 * b) ≤ gapOf x ∧
      gapOf x ≤ gapInSubset σStar (subSet c t) x / (4 * b) + 2)
    (hdense : ¬HasSparseInterval σStar c t (4 * (16 * b + 1))) :
    posDisplacement (inducedPerm σStar (subSet c (t + 1)))
      (mergeStagePerm (b := b) π₀ gapOf) ≤
      4 * (16 * b + 1) := by
  let key : Fin (subSet c (t + 1)).card → ℕ := fun u ↦
    if hmem : subsetOrderEmb (subSet c (t + 1)) u ∈ subSet c t then
      (π₀.symm (mem_iff_exists_subsetOrderEmb.mp hmem).choose).val
    else
      4 * gapOf (subsetOrderEmb (subSet c (t + 1)) u) * b
  have hkey_close : ∀ u : Fin (subSet c (t + 1)).card,
      Int.natAbs ((key u : ℤ) -
        (gapInSubset σStar (subSet c t) (subsetOrderEmb (subSet c (t + 1)) u) : ℤ)) ≤ 8 * b := by
    intro u
    dsimp only [key]
    split_ifs with hmem
    · set y := (mem_iff_exists_subsetOrderEmb.mp hmem).choose
      have hy : subsetOrderEmb (subSet c t) y = subsetOrderEmb (subSet c (t + 1)) u :=
        (mem_iff_exists_subsetOrderEmb.mp hmem).choose_spec
      rw [← hy, gapInSubset_self]
      have hd := (posDisplacement_le_iff.mp hπ₀) y
      omega
    · have hmem_diff : subsetOrderEmb (subSet c (t + 1)) u ∈ subSet c (t + 1) \ subSet c t :=
        Finset.mem_sdiff.mpr ⟨subsetOrderEmb_mem (subSet c (t + 1)) u, hmem⟩
      obtain ⟨hg1, hg2⟩ := hgap _ hmem_diff
      set g := gapInSubset σStar (subSet c t) (subsetOrderEmb (subSet c (t + 1)) u)
      have hdiv1 : 4 * (g / (4 * b)) * b ≤ g := by
        have := Nat.mul_div_le g (4 * b); linarith
      have hdiv2 : g < 4 * (g / (4 * b) + 1) * b := by
        have hpos : 0 < 4 * b := by omega
        have h1 := Nat.div_add_mod g (4 * b)
        have h2 := Nat.mod_lt g hpos
        nlinarith
      have hlo : 4 * (g / (4 * b)) * b ≤
          4 * gapOf (subsetOrderEmb (subSet c (t + 1)) u) * b := by nlinarith
      have hhi : 4 * gapOf (subsetOrderEmb (subSet c (t + 1)) u) * b ≤
          4 * (g / (4 * b) + 2) * b := by nlinarith
      have hspan1 : 4 * (g / (4 * b) + 1) * b = 4 * (g / (4 * b)) * b + 4 * b := by ring
      have hspan2 : 4 * (g / (4 * b) + 2) * b = 4 * (g / (4 * b)) * b + 8 * b := by ring
      omega
  refine posDisplacement_le_of_inv_span_le fun u v huv hinv ↦ ?_
  by_contra hspan_gt
  push Not at hspan_gt
  have hkey_le : key v ≤ key u := by
    have hinv' : (sortByKey key).symm v < (sortByKey key).symm u := by
      rw [mergeStagePerm_eq] at hinv
      exact hinv
    have hmono := sortByKey_mono key hinv'
    simpa only [Equiv.apply_symm_apply] using hmono
  have hcu := hkey_close u
  have hcv := hkey_close v
  have hgap_diff : gapInSubset σStar (subSet c t) (subsetOrderEmb (subSet c (t + 1)) v) ≤
      gapInSubset σStar (subSet c t) (subsetOrderEmb (subSet c (t + 1)) u) + 16 * b := by omega
  -- Contradict `hdense` on the `L`-element block starting at `a := rank(u) + 1`.
  let a : ℕ := ((inducedPerm σStar (subSet c (t + 1))).symm u).val + 1
  have ha : a + 4 * (16 * b + 1) ≤ (subSet c (t + 1)).card := by
    have := ((inducedPerm σStar (subSet c (t + 1))).symm v).isLt; omega
  apply hdense
  rw [hasSparseInterval_iff]
  refine ⟨a, ha, ?_⟩
  let hits := (Finset.univ : Finset (Fin (4 * (16 * b + 1)))).filter fun r ↦
    subsetOrderEmb (subSet c (t + 1))
      (inducedPerm σStar (subSet c (t + 1)) ⟨a + r.val, by omega⟩) ∈ subSet c t
  let Fu := (Finset.univ : Finset (Fin (subSet c t).card)).filter fun y ↦
    σStar.symm (subsetOrderEmb (subSet c t) y) <
      σStar.symm (subsetOrderEmb (subSet c (t + 1)) u)
  let Fv := (Finset.univ : Finset (Fin (subSet c t).card)).filter fun y ↦
    σStar.symm (subsetOrderEmb (subSet c t) y) <
      σStar.symm (subsetOrderEmb (subSet c (t + 1)) v)
  have hFsub : Fu ⊆ Fv := by
    intro y hy
    simp only [Fu, Fv, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.trans ((inducedPerm_symm_lt_iff σStar (subSet c (t + 1)) u v).mp huv)
  have hdiff_card : (Fv \ Fu).card =
      gapInSubset σStar (subSet c t) (subsetOrderEmb (subSet c (t + 1)) v) -
        gapInSubset σStar (subSet c t) (subsetOrderEmb (subSet c (t + 1)) u) :=
    Finset.card_sdiff_of_subset hFsub
  let embHits := hits.image fun r ↦
    subsetOrderEmb (subSet c (t + 1))
      (inducedPerm σStar (subSet c (t + 1)) ⟨a + r.val, by omega⟩)
  let embDiff := (Fv \ Fu).image (subsetOrderEmb (subSet c t))
  have hsub_img : embHits ⊆ embDiff := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    have hwS0 : subsetOrderEmb (subSet c (t + 1))
        (inducedPerm σStar (subSet c (t + 1)) ⟨a + r.val, by omega⟩) ∈ subSet c t :=
      (Finset.mem_filter.mp hr).2
    obtain ⟨y, hy⟩ := mem_iff_exists_subsetOrderEmb.mp hwS0
    refine Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hy⟩
    · simp only [Fv, Finset.mem_filter, Finset.mem_univ, true_and, hy]
      rw [← inducedPerm_symm_lt_iff]
      simp only [Equiv.symm_apply_apply]
      change a + r.val < ((inducedPerm σStar (subSet c (t + 1))).symm v).val
      have := r.isLt; omega
    · simp only [Fu, Finset.mem_filter, Finset.mem_univ, true_and, hy, not_lt]
      have hlt_uw : σStar.symm (subsetOrderEmb (subSet c (t + 1)) u) <
          σStar.symm (subsetOrderEmb (subSet c (t + 1))
            (inducedPerm σStar (subSet c (t + 1)) ⟨a + r.val, by omega⟩)) := by
        rw [← inducedPerm_symm_lt_iff]
        simp only [Equiv.symm_apply_apply]
        change ((inducedPerm σStar (subSet c (t + 1))).symm u).val < a + r.val
        omega
      exact hlt_uw.le
  have hcard_hits : embHits.card = hits.card :=
    Finset.card_image_of_injective _ fun r₁ r₂ heq ↦ by
      have h1 := (inducedPerm σStar (subSet c (t + 1))).injective
        ((subsetOrderEmb (subSet c (t + 1))).injective heq)
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
  have hcard_diff : embDiff.card = (Fv \ Fu).card :=
    Finset.card_image_of_injective _ (subsetOrderEmb (subSet c t)).injective
  have hle_cards : hits.card ≤ (Fv \ Fu).card := by
    rw [← hcard_hits, ← hcard_diff]
    exact Finset.card_le_card hsub_img
  change hits.card ≤ 4 * (16 * b + 1) / 4
  omega

/-- Single-element MWU failure bound conditioned on `posDisplacement σStar₀ π_t ≤ D₀` via
disjoint-pair independence (`QueryProg.indepFun_of_disjoint`). -/
private theorem stage_mwu_single_fail_le {Ω : Type*} [MeasurableSpace Ω] {n K t : ℕ}
    (hn : 2 ≤ n) {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ}
    {q : Ω → QueryMatrix n} (hmodel : IsNoisyPredictionModel μ σStar ε q)
    (hα : 0 < α) (c : CoinSpace n K) {x : Fin n} (hx : x ∈ subSet c (t + 1) \ subSet c t) :
    let S₀ := subSet c t
    let b := bmBlockSize n α ε
    let T := bmSearchSteps n α ε
    let hb : 2 * T ≤ b := by dsimp only [b, T]; rw [bmBlockSize_eq]; omega
    let g := gapInSubset σStar S₀ x
    μ.real {ω | posDisplacement (inducedPerm σStar S₀) ((stageProg α ε c t).run (q ω)) ≤
        bmDispRadius n α ε ∧
      ¬(g / (4 * b) ≤ (mwuSearchProg ε x (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run
          (q ω) ∧
        (mwuSearchProg ε x (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ≤
          g / (4 * b) + 2)} ≤
      8 * (n : ℝ) ^ (-(α + 6)) := by
  intro S₀ b T hb g
  have : IsProbabilityMeasure μ := hmodel.isProb
  let : MeasurableSpace (Equiv.Perm (Fin S₀.card)) := ⊤
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin S₀.card)) := ⟨fun _ ↦ trivial⟩
  have hx0 : x ∉ S₀ := (Finset.mem_sdiff.mp hx).2
  set R := S₀.card / (4 * b)
  by_cases hR : 0 < R
  · -- Nonempty blocks (`R ≥ 1`): decompose over fixed good `π_fixed : Equiv.Perm (Fin S₀.card)`.
    let GoodPerms : Finset (Equiv.Perm (Fin S₀.card)) :=
      Finset.univ.filter fun π ↦ posDisplacement (inducedPerm σStar S₀) π ≤ bmDispRadius n α ε
    have hq_le_R : g / (4 * b) ≤ R := by
      have hg_le : g ≤ S₀.card := (Finset.card_filter_le _ _).trans (by simp)
      exact Nat.div_le_div_right hg_le
    let g₀ : Fin (R + 1) := ⟨g / (4 * b), by omega⟩
    let g₁ : Fin (R + 1) := ⟨min (g / (4 * b) + 2) R, by omega⟩
    have hper_perm : ∀ π ∈ GoodPerms,
        μ.real {ω | ¬(g₀.val ≤ (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ∧
          (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ≤ g₁.val)} ≤
        8 * (n : ℝ) ^ (-(α + 6)) := by
      intro π hπ
      have hdisp : posDisplacement (inducedPerm σStar S₀) π ≤ bmDispRadius n α ε :=
        (Finset.mem_filter.mp hπ).2
      have hD0_lt : 2 * bmDispRadius n α ε < b := by dsimp only [b]; rw [bmBlockSize_eq]; omega
      have hT_ge : 8 ≤ T := by dsimp only [T]; rw [bmSearchSteps_eq]; omega
      have hLeft : ∀ (j : Fin R) (s : Fin (2 * T)), j.val < g₀.val →
          1 / 2 + ε ≤ μ.real {ω | (q ω).val (stageBlocks hb S₀ π j s) x = 1} := by
        intro j s hj
        obtain ⟨hlt_u, hblk_u⟩ := stageBlocks_apply hb S₀ π j s
        set u : Fin S₀.card := π ⟨4 * j.val * b + s.val, hlt_u⟩
        have hdu := (posDisplacement_le_iff.mp hdisp) u
        have hpu : (π.symm u).val = 4 * j.val * b + s.val := by simp [u]
        have hrank_lt : ((inducedPerm σStar S₀).symm u).val < g := by
          have hs_lt := s.isLt
          have hmul : 4 * (g / (4 * b)) * b ≤ g := by
            have := Nat.mul_div_le g (4 * b); linarith
          have hj1 : j.val + 1 ≤ g / (4 * b) := hj
          have h1 : 4 * (j.val + 1) * b ≤ 4 * (g / (4 * b)) * b := by nlinarith
          have h2 : ((inducedPerm σStar S₀).symm u).val ≤ 4 * j.val * b + s.val +
              bmDispRadius n α ε := by omega
          nlinarith
        have hsig_lt : σStar.symm (stageBlocks hb S₀ π j s) < σStar.symm x := by
          rw [hblk_u]
          exact (rank_lt_gapInSubset_iff σStar S₀ x u).mp hrank_lt
        have hp := hmodel.prob_correct (σStar.symm (stageBlocks hb S₀ π j s)) (σStar.symm x) hsig_lt
        simpa only [Equiv.apply_symm_apply] using hp
      have hRight : ∀ (j : Fin R) (s : Fin (2 * T)), g₁.val ≤ j.val →
          1 / 2 + ε ≤ μ.real {ω | (q ω).val (stageBlocks hb S₀ π j s) x = -1} := by
        intro j s hj
        obtain ⟨hlt_u, hblk_u⟩ := stageBlocks_apply hb S₀ π j s
        set u : Fin S₀.card := π ⟨4 * j.val * b + s.val, hlt_u⟩
        have hdu := (posDisplacement_le_iff.mp hdisp) u
        have hpu : (π.symm u).val = 4 * j.val * b + s.val := by simp [u]
        have hj_ge2 : g / (4 * b) + 2 ≤ j.val := by
          have := j.isLt; dsimp only [g₁] at hj; omega
        have hrank_ge : g ≤ ((inducedPerm σStar S₀).symm u).val := by
          have hpos : 0 < 4 * b := by omega
          have hg_lt : g < 4 * (g / (4 * b) + 1) * b := by
            have h1 := Nat.div_add_mod g (4 * b)
            have h2 := Nat.mod_lt g hpos
            nlinarith
          have h1 : 4 * (g / (4 * b) + 2) * b ≤ 4 * j.val * b := by nlinarith
          have h2 : 4 * j.val * b ≤ ((inducedPerm σStar S₀).symm u).val + bmDispRadius n α ε := by
            omega
          nlinarith
        have hnot_lt : ¬σStar.symm (stageBlocks hb S₀ π j s) < σStar.symm x := by
          rw [hblk_u]
          intro hlt
          have := (rank_lt_gapInSubset_iff σStar S₀ x u).mpr hlt
          omega
        have hne : σStar.symm (stageBlocks hb S₀ π j s) ≠ σStar.symm x :=
          fun h ↦ stageBlocks_ne hb π hx0 j s (σStar.symm.injective h)
        have hsig_gt : σStar.symm x < σStar.symm (stageBlocks hb S₀ π j s) :=
          lt_of_le_of_ne (not_lt.mp hnot_lt) hne.symm
        have hp := hmodel.prob_correct (σStar.symm x) (σStar.symm (stageBlocks hb S₀ π j s)) hsig_gt
        simp only [Equiv.apply_symm_apply] at hp
        have hset : {ω | (q ω).val x (stageBlocks hb S₀ π j s) = 1} =
            {ω | (q ω).val (stageBlocks hb S₀ π j s) x = -1} := by
          ext ω; simp only [Set.mem_ofPred_eq]
          have ha := (q ω).antisymm x (stageBlocks hb S₀ π j s)
          omega
        rwa [← hset]
      have hmwu := mwuSearchProg_fail_prob_le hR hT_ge hmodel (stageBlocks_ne hb π hx0)
        (stageBlocks_inj hb S₀ π) hLeft hRight
      refine hmwu.trans ?_
      -- Bound `4 * √(R + 1) * (1 - ε²/8)^(T/4 - 1) ≤ 8 * n^(-(α+6))`.
      have hR_le_n : R ≤ n := by
        have h1 : S₀.card ≤ n := (Finset.card_le_univ S₀).trans_eq (Fintype.card_fin n)
        exact (Nat.div_le_self _ _).trans h1
      have hsqrt_le : Real.sqrt ((R : ℝ) + 1) ≤ 2 * (n : ℝ) := by
        rw [Real.sqrt_le_iff]
        have hRR : (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hR_le_n
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact ⟨by positivity, by nlinarith⟩
      have hpow_le : (1 - ε ^ 2 / 8) ^ (T / 4 - 1) ≤ (n : ℝ) ^ (-(α + 7)) := by
        have h1m_nn : 0 ≤ 1 - ε ^ 2 / 8 := by
          have := hmodel.eps_lt_half; have := hmodel.eps_pos; nlinarith
        have hexp1 : (1 - ε ^ 2 / 8) ^ (T / 4 - 1) ≤
            Real.exp (-(ε ^ 2 / 8) * ((T / 4 - 1 : ℕ) : ℝ)) := by
          calc (1 - ε ^ 2 / 8) ^ (T / 4 - 1)
              ≤ (Real.exp (-(ε ^ 2 / 8))) ^ (T / 4 - 1) :=
                pow_le_pow_left₀ h1m_nn (by linarith [Real.add_one_le_exp (-(ε ^ 2 / 8))]) _
            _ = Real.exp (((T / 4 - 1 : ℕ) : ℝ) * -(ε ^ 2 / 8)) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-(ε ^ 2 / 8) * ((T / 4 - 1 : ℕ) : ℝ)) := by ring_nf
        have hT4 : 8 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤ ((T / 4 - 1 : ℕ) : ℝ) := by
          have hceil : 32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤
              (Nat.ceil (32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
          have hT_div : (T : ℝ) - 7 ≤ 4 * ((T / 4 - 1 : ℕ) : ℝ) := by
            have h1 : T ≤ 4 * (T / 4) + 3 := by omega
            have h2 : 1 ≤ T / 4 := by omega
            have h3 : T ≤ 4 * (T / 4 - 1) + 7 := by omega
            have h3R : (T : ℝ) ≤ 4 * ((T / 4 - 1 : ℕ) : ℝ) + 7 := by exact_mod_cast h3
            linarith
          have hT_ge_c : (Nat.ceil (32 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) : ℝ) + 8 ≤
              (T : ℝ) := by dsimp only [T]; rw [bmSearchSteps_eq]; push_cast; linarith
          linarith
        have hprod : (α + 7) * Real.log (n : ℝ) ≤
            (ε ^ 2 / 8) * ((T / 4 - 1 : ℕ) : ℝ) := by
          have hε_ne : ε ≠ 0 := hmodel.eps_pos.ne'
          calc (α + 7) * Real.log (n : ℝ)
              = (ε ^ 2 / 8) * (8 * (α + 7) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) := by
                field_simp
            _ ≤ (ε ^ 2 / 8) * ((T / 4 - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hT4 (by have := hmodel.eps_pos; positivity)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Real.rpow_def_of_pos hn_pos]
        refine hexp1.trans (Real.exp_le_exp.mpr ?_)
        linarith
      calc 4 * Real.sqrt ((R : ℝ) + 1) * (1 - ε ^ 2 / 8) ^ (T / 4 - 1)
          ≤ 4 * (2 * (n : ℝ)) * (n : ℝ) ^ (-(α + 7)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hpow_le
              (pow_nonneg (by have := hmodel.eps_lt_half; have := hmodel.eps_pos; nlinarith) _)
              (by positivity)
        _ = 8 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 7))) := by rw [Real.rpow_one]; ring
        _ = 8 * (n : ℝ) ^ (-(α + 6)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
            congr 2; ring
    have hsub_ev : {ω | posDisplacement (inducedPerm σStar S₀) ((stageProg α ε c t).run (q ω)) ≤
          bmDispRadius n α ε ∧
        ¬(g / (4 * b) ≤ (mwuSearchProg ε x
            (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ∧
          (mwuSearchProg ε x (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ≤
            g / (4 * b) + 2)} ⊆
        ⋃ π ∈ GoodPerms,
          ({ω | (stageProg α ε c t).run (q ω) = π} ∩
           {ω | ¬(g₀.val ≤ (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ∧
            (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ≤ g₁.val)}) := by
      intro ω ⟨hdisp, hfail⟩
      refine Set.mem_iUnion₂.mpr ⟨(stageProg α ε c t).run (q ω),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisp⟩, rfl, fun ⟨h1, h2⟩ ↦ hfail ⟨h1, ?_⟩⟩
      exact h2.trans (Nat.min_le_left _ _)
    have hsum_eq1 : ∑ π ∈ GoodPerms, μ.real {ω | (stageProg α ε c t).run (q ω) = π} ≤ 1 := by
      have hmeas : ∀ π ∈ GoodPerms, MeasurableSet {ω | (stageProg α ε c t).run (q ω) = π} :=
        fun π _ ↦ (QueryProg.measurable_run hmodel _ (stageProg_queriesIn α ε c t))
          (MeasurableSet.of_discrete (s := {π}))
      have hdisj : (GoodPerms : Set (Equiv.Perm (Fin S₀.card))).PairwiseDisjoint
          fun π ↦ {ω | (stageProg α ε c t).run (q ω) = π} := by
        intro π₁ _ π₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.symm.trans h2)
      rw [← measureReal_biUnion_finset hdisj hmeas]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    calc μ.real _
        ≤ μ.real (⋃ π ∈ GoodPerms,
            ({ω | (stageProg α ε c t).run (q ω) = π} ∩
             {ω | ¬(g₀.val ≤ (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ∧
              (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ≤ g₁.val)})) :=
          measureReal_mono hsub_ev (measure_ne_top _ _)
      _ ≤ ∑ π ∈ GoodPerms,
            μ.real ({ω | (stageProg α ε c t).run (q ω) = π} ∩
              {ω | ¬(g₀.val ≤ (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ∧
                (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ≤ g₁.val)}) :=
          measureReal_biUnion_finset_le GoodPerms _
      _ = ∑ π ∈ GoodPerms,
            μ.real {ω | (stageProg α ε c t).run (q ω) = π} *
            μ.real {ω | ¬(g₀.val ≤ (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ∧
              (mwuSearchProg ε x (stageBlocks hb S₀ π)).run (q ω) ≤ g₁.val)} := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          have hS_in := stageProg_queriesIn α ε c t
          have hM_in : QueryProg.QueriesIn (starPairs x S₀ hx0)
              (mwuSearchProg ε x (stageBlocks hb S₀ π)) := by
            refine mwuSearchProg_queriesIn ε x _ fun j s ↦ ⟨stageBlocks_ne hb π hx0 j s, ?_⟩
            simp only [starPairs, Finset.mem_image, Finset.mem_univ, true_and]
            obtain ⟨hlt, hblk⟩ := stageBlocks_apply hb S₀ π j s
            exact ⟨π ⟨4 * j.val * b + s.val, hlt⟩, by
              rw [QueryProg.pairOf_eq_iff]; exact Or.inl ⟨hblk.symm, rfl⟩⟩
          have hind := QueryProg.indepFun_of_disjoint hmodel (disjoint_subsetPairs_starPairs hx0)
            hS_in hM_in
          have hmul := hind.measure_inter_preimage_eq_mul {π}
            {k : ℕ | ¬(g₀.val ≤ k ∧ k ≤ g₁.val)} .of_discrete .of_discrete
          simpa only [Measure.real, Set.preimage_singleton, Set.preimage_ofPred_eq,
            ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul
      _ ≤ ∑ π ∈ GoodPerms,
            μ.real {ω | (stageProg α ε c t).run (q ω) = π} * (8 * (n : ℝ) ^ (-(α + 6))) :=
          Finset.sum_le_sum fun π hπ ↦
            mul_le_mul_of_nonneg_left (hper_perm π hπ) measureReal_nonneg
      _ = (∑ π ∈ GoodPerms, μ.real {ω | (stageProg α ε c t).run (q ω) = π}) *
            (8 * (n : ℝ) ^ (-(α + 6))) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (8 * (n : ℝ) ^ (-(α + 6))) :=
          mul_le_mul_of_nonneg_right hsum_eq1 (by positivity)
      _ = 8 * (n : ℝ) ^ (-(α + 6)) := one_mul _
  · -- Degenerate case `R = 0`: `mwuSearchProg` returns `0` and `g / (4 * b) = 0`.
    have hR0 : R = 0 := Nat.eq_zero_of_not_pos hR
    have hg0 : g / (4 * b) = 0 := by
      have hg_le : g ≤ S₀.card := (Finset.card_filter_le _ _).trans (by simp)
      exact Nat.le_zero.mp (hR0 ▸ Nat.div_le_div_right hg_le)
    have hempty : {ω | posDisplacement (inducedPerm σStar S₀) ((stageProg α ε c t).run (q ω)) ≤
          bmDispRadius n α ε ∧
        ¬(g / (4 * b) ≤ (mwuSearchProg ε x
            (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ∧
          (mwuSearchProg ε x (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ≤
            g / (4 * b) + 2)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      have hrun0 : (mwuSearchProg ε x
          (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) = 0 :=
        mwuSearchProg_run_of_not_pos hR ε x _ (q ω)
      rw [hrun0, hg0]
      omega
    rw [hempty, measureReal_empty]
    positivity

/-- Fixed-coin inductive failure bound across all levels `t ≤ K`. -/
private theorem stageProg_fail_prob_le_of_good_coin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 2 ≤ n) {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ}
    {q : Ω → QueryMatrix n} (hmodel : IsNoisyPredictionModel μ σStar ε q)
    (hα : 0 < α) (c : CoinSpace n (bmLevels n α))
    (hdense : ∀ t : Fin (bmLevels n α), ¬HasSparseInterval σStar c t.val (bmSparseLen n α ε)) :
    ∀ t : ℕ, t ≤ bmLevels n α →
      μ.real {ω | ¬(IsSOptimal ((q ω).restrict (subsetOrderEmb (subSet c t)).toEmbedding)
            ((stageProg α ε c t).run (q ω)) ∧
          posDisplacement (inducedPerm σStar (subSet c t)) ((stageProg α ε c t).run (q ω)) ≤
            bmDispRadius n α ε)} ≤
        ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(α + 3)) +
        (((subSet c t).card - (subSet c 0).card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  have hdisp_stage : ∀ S : Finset (Fin n),
      μ.real {ω | ∃ π : Equiv.Perm (Fin S.card),
          IsSOptimal ((q ω).restrict (subsetOrderEmb S).toEmbedding) π ∧
          bmDispRadius n α ε < posDisplacement (inducedPerm σStar S) π} ≤
        (n : ℝ) ^ (-(α + 3)) := by
    intro S
    by_cases hS : 2 ≤ S.card
    · have hS_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hb := nswr_max_displacement_bound_of_le (hmodel.restrict_subset S)
        (β := α + 3) (by linarith) hS hS_le
      refine (measureReal_mono ?_).trans hb
      rintro ω ⟨π, hopt, hlt⟩
      refine ⟨π, hopt, ?_⟩
      have hceil : nswrDisplacementBound n (α + 4) ε ≤ (bmDispRadius n α ε : ℝ) := by
        rw [bmDispRadius_eq]
        have h1 : nswrDisplacementBound n (α + 4) ε ≤
            (Nat.ceil (nswrDisplacementBound n (α + 4) ε) : ℝ) := Nat.le_ceil _
        push_cast; linarith
      have hltR : (bmDispRadius n α ε : ℝ) < (posDisplacement (inducedPerm σStar S) π : ℝ) := by
        exact_mod_cast hlt
      have heq : α + 3 + 1 = α + 4 := by ring
      rw [heq]
      exact hceil.trans_lt hltR
    · have hempty : {ω | ∃ π : Equiv.Perm (Fin S.card),
          IsSOptimal ((q ω).restrict (subsetOrderEmb S).toEmbedding) π ∧
          bmDispRadius n α ε < posDisplacement (inducedPerm σStar S) π} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
          not_lt]
        intro π _
        have h1 := posDisplacement_le_self_len (inducedPerm σStar S) π
        have hD : 1 ≤ bmDispRadius n α ε := by rw [bmDispRadius_eq]; omega
        omega
      rw [hempty, measureReal_empty]
      positivity
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine (measureReal_mono ?_).trans (hdisp_stage (subSet c 0))
    intro ω hfail
    have hopt0 : IsSOptimal ((q ω).restrict (subsetOrderEmb (subSet c 0)).toEmbedding)
        ((stageProg α ε c 0).run (q ω)) := by
      rw [stageProg_zero]
      obtain ⟨πStar, hopt⟩ :=
        exists_isSOptimal ((q ω).restrict (subsetOrderEmb (subSet c 0)).toEmbedding)
      exact bandedRefineProg_isSOptimal (q ω) (subsetOrderEmb (subSet c 0)).toEmbedding 1
        (subSet c 0).card ⟨πStar, hopt, posDisplacement_le_self_len 1 πStar⟩
    refine ⟨(stageProg α ε c 0).run (q ω), hopt0, ?_⟩
    by_contra hle
    exact hfail ⟨hopt0, not_lt.mp hle⟩
  | succ t ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    set S₀ := subSet c t
    set S₁ := subSet c (t + 1)
    set b := bmBlockSize n α ε
    set T := bmSearchSteps n α ε
    have hb : 2 * T ≤ b := by dsimp only [b, T]; rw [bmBlockSize_eq]; omega
    have hD0_lt : 2 * bmDispRadius n α ε < b := by dsimp only [b]; rw [bmBlockSize_eq]; omega
    let Eprev : Set Ω := {ω | ¬(IsSOptimal ((q ω).restrict (subsetOrderEmb S₀).toEmbedding)
          ((stageProg α ε c t).run (q ω)) ∧
        posDisplacement (inducedPerm σStar S₀) ((stageProg α ε c t).run (q ω)) ≤
          bmDispRadius n α ε)}
    let Edisp : Set Ω := {ω | ∃ π : Equiv.Perm (Fin S₁.card),
        IsSOptimal ((q ω).restrict (subsetOrderEmb S₁).toEmbedding) π ∧
        bmDispRadius n α ε < posDisplacement (inducedPerm σStar S₁) π}
    let Emwu (x : Fin n) : Set Ω :=
      {ω | posDisplacement (inducedPerm σStar S₀) ((stageProg α ε c t).run (q ω)) ≤
            bmDispRadius n α ε ∧
        ¬(gapInSubset σStar S₀ x / (4 * b) ≤
            (mwuSearchProg ε x (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ∧
          (mwuSearchProg ε x (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))).run (q ω) ≤
            gapInSubset σStar S₀ x / (4 * b) + 2)}
    have hsub_ev : {ω | ¬(IsSOptimal ((q ω).restrict (subsetOrderEmb S₁).toEmbedding)
            ((stageProg α ε c (t + 1)).run (q ω)) ∧
          posDisplacement (inducedPerm σStar S₁) ((stageProg α ε c (t + 1)).run (q ω)) ≤
            bmDispRadius n α ε)} ⊆
        Eprev ∪ Edisp ∪ ⋃ x ∈ S₁ \ S₀, Emwu x := by
      intro ω hfail
      by_contra hgood
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hgood
      obtain ⟨⟨hgood_prev, hgood_disp⟩, hgood_mwu⟩ := hgood
      simp only [Eprev, Set.mem_ofPred_eq, not_not] at hgood_prev
      simp only [Edisp, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgood_disp
      have hgap_all : ∀ x ∈ S₁ \ S₀,
          gapInSubset σStar S₀ x / (4 * b) ≤
            (searchManyProg ε (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))
              ((S₁ \ S₀).sort (· ≤ ·))).run (q ω) x ∧
          (searchManyProg ε (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))
              ((S₁ \ S₀).sort (· ≤ ·))).run (q ω) x ≤
            gapInSubset σStar S₀ x / (4 * b) + 2 := by
        intro x hx
        have hrun_eq := searchManyProg_run_mem ε
          (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω))) (q ω)
          ((S₁ \ S₀).sort_nodup (· ≤ ·)) ((Finset.mem_sort (· ≤ ·)).mpr hx)
        rw [hrun_eq]
        by_contra hbad
        exact hgood_mwu x hx ⟨hgood_prev.2, hbad⟩
      set π' := mergeStagePerm (b := b)
        ((stageProg α ε c t).run (q ω))
        ((searchManyProg ε (stageBlocks hb S₀ ((stageProg α ε c t).run (q ω)))
          ((S₁ \ S₀).sort (· ≤ ·))).run (q ω))
      have hπ'_disp : posDisplacement (inducedPerm σStar S₁) π' ≤ bmSparseLen n α ε := by
        rw [bmSparseLen_eq]
        have hdense_t := hdense ⟨t, by omega⟩
        rw [bmSparseLen_eq] at hdense_t
        exact mergeStagePerm_posDisplacement_le σStar c hD0_lt hgood_prev.2 hgap_all hdense_t
      obtain ⟨πStar₁, hoptStar₁⟩ :=
        exists_isSOptimal ((q ω).restrict (subsetOrderEmb S₁).toEmbedding)
      have hStar_disp : posDisplacement (inducedPerm σStar S₁) πStar₁ ≤ bmDispRadius n α ε :=
        hgood_disp πStar₁ hoptStar₁
      have htri : posDisplacement π' πStar₁ ≤ bmBandWidth n α ε := by
        have h1 := posDisplacement_triangle π' (inducedPerm σStar S₁) πStar₁
        rw [posDisplacement_comm π' (inducedPerm σStar S₁)] at h1
        rw [bmBandWidth_eq]
        omega
      have hopt_next : IsSOptimal ((q ω).restrict (subsetOrderEmb S₁).toEmbedding)
          ((stageProg α ε c (t + 1)).run (q ω)) := by
        rw [stageProg_succ]
        simp only [QueryProg.run_bind]
        exact bandedRefineProg_isSOptimal (q ω) (subsetOrderEmb S₁).toEmbedding π'
          (bmBandWidth n α ε) ⟨πStar₁, hoptStar₁, htri⟩
      exact hfail ⟨hopt_next, hgood_disp _ hopt_next⟩
    have hmwu_sum : μ.real (⋃ x ∈ S₁ \ S₀, Emwu x) ≤
        ((S₁.card - S₀.card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) := by
      calc μ.real (⋃ x ∈ S₁ \ S₀, Emwu x)
          ≤ ∑ x ∈ S₁ \ S₀, μ.real (Emwu x) := measureReal_biUnion_finset_le (S₁ \ S₀) _
        _ ≤ ∑ _x ∈ S₁ \ S₀, 8 * (n : ℝ) ^ (-(α + 6)) :=
            Finset.sum_le_sum fun x hx ↦ stage_mwu_single_fail_le hn hmodel hα c hx
        _ = ((S₁ \ S₀).card : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) := by simp
        _ = ((S₁.card - S₀.card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) := by
            rw [Finset.card_sdiff_of_subset (subSet_mono c (Nat.le_succ t))]
    have hcard_mono0 : (subSet c 0).card ≤ S₀.card :=
      Finset.card_le_card (subSet_mono c (Nat.zero_le t))
    have hcard_mono1 : S₀.card ≤ S₁.card :=
      Finset.card_le_card (subSet_mono c (Nat.le_succ t))
    have hcard_add : (((S₀.card - (subSet c 0).card : ℕ) : ℝ) + ((S₁.card - S₀.card : ℕ) : ℝ)) =
        ((S₁.card - (subSet c 0).card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : S₀.card - (subSet c 0).card + (S₁.card - S₀.card) =
        S₁.card - (subSet c 0).card)
    calc μ.real _
        ≤ μ.real (Eprev ∪ Edisp ∪ ⋃ x ∈ S₁ \ S₀, Emwu x) := measureReal_mono hsub_ev
      _ ≤ μ.real (Eprev ∪ Edisp) + μ.real (⋃ x ∈ S₁ \ S₀, Emwu x) := measureReal_union_le _ _
      _ ≤ μ.real Eprev + μ.real Edisp + μ.real (⋃ x ∈ S₁ \ S₀, Emwu x) :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(α + 3)) +
            (((S₀.card - (subSet c 0).card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))))) +
          (n : ℝ) ^ (-(α + 3)) +
          ((S₁.card - S₀.card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) :=
          add_le_add (add_le_add hprev (hdisp_stage S₁)) hmwu_sum
      _ = ((t + 1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(α + 3)) +
          (((S₁.card - (subSet c 0).card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6)))) := by
          rw [← hcard_add]; push_cast; ring

/-- Probability that the subsampling coin flips violate `IsSizeGood` or have a sparse interval is
at most `(1 / 2) * n ^ (-α)` whenever `bmLevels n α ≥ 1`. -/
private theorem coinMeasure_badCoins_le {n : ℕ} (hn : 2 ≤ n) (σStar : Equiv.Perm (Fin n))
    {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hKpos : 0 < bmLevels n α) :
    (coinMeasure n (bmLevels n α)).real
      {c | ¬IsSizeGood n (bmLevels n α) c ∨
        ∃ t : Fin (bmLevels n α), HasSparseInterval σStar c t.val (bmSparseLen n α ε)} ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
  set K := bmLevels n α
  have : IsProbabilityMeasure (coinMeasure n K) := coinMeasure_isProb n K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge2B : 2 * bmBaseSize n α ≤ n := by
    by_contra hlt; push Not at hlt
    have : K = 0 := by dsimp only [K]; rw [bmLevels_eq]; simp [hlt]
    omega
  have hK_eq : K = Nat.log 2 (n / bmBaseSize n α) := by
    dsimp only [K]
    rw [bmLevels_eq]
    have hnot : ¬n < 2 * bmBaseSize n α := by omega
    simp [hnot]
  have hdiv_pos : 0 < n / bmBaseSize n α :=
    Nat.div_pos (by omega) (by rw [bmBaseSize_eq]; omega)
  have hK_le_n : K + 1 ≤ n := by
    have hB : 1 ≤ bmBaseSize n α := by rw [bmBaseSize_eq]; omega
    have hpow : 2 ^ K ≤ n / bmBaseSize n α := by
      rw [hK_eq]; exact Nat.pow_log_le_self 2 (by omega)
    have hpow_le_n : 2 ^ K ≤ n := hpow.trans (Nat.div_le_self n _)
    have hlin : K + 1 ≤ 2 ^ K := by
      induction K with
      | zero => omega
      | succ k ih =>
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
    omega
  have hB_exp : Real.exp (-(bmBaseSize n α : ℝ)) ≤ (n : ℝ) ^ (-(α + 6)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [bmBaseSize_eq]
    have h1 : (α + 6) * Real.log (n : ℝ) ≤ (Nat.ceil ((α + 6) * Real.log (n : ℝ)) : ℝ) :=
      Nat.le_ceil _
    push_cast; linarith
  -- Part 1: size-bad probability `≤ (K + 1) * n^(-(α+6)) ≤ (1/4) * n^(-α)`.
  have hsize_le : (coinMeasure n K).real {c | ¬IsSizeGood n K c} ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
    have hsub : {c : CoinSpace n K | ¬IsSizeGood n K c} ⊆
        ⋃ t : Fin (K + 1), {c | 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val)) <
          ((subSet c t.val).card : ℝ)} := by
      intro c hc
      rw [Set.mem_ofPred_eq, isSizeGood_iff] at hc
      push Not at hc
      obtain ⟨t, ht⟩ := hc
      refine Set.mem_iUnion.mpr ⟨t, ?_⟩
      have htR : 4 * (n : ℝ) < ((subSet c t.val).card : ℝ) * (2 : ℝ) ^ (K - t.val) := by
        exact_mod_cast ht
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K - t.val) := by positivity
      have hlhs : 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val)) =
          (4 * (n : ℝ)) / (2 : ℝ) ^ (K - t.val) := by
        rw [one_div, inv_pow, div_eq_mul_inv]; ring
      change 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val)) < ((subSet c t.val).card : ℝ)
      rw [hlhs, div_lt_iff₀ h2pos]
      exact htR
    have hper : ∀ t : Fin (K + 1),
        (coinMeasure n K).real {c | 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val)) <
          ((subSet c t.val).card : ℝ)} ≤ (n : ℝ) ^ (-(α + 6)) := by
      intro t
      have h1 := coinMeasure_card_subSet_gt_le (n := n) (K := K) (t := t.val) (by omega)
      refine h1.trans ((Real.exp_le_exp.mpr ?_).trans hB_exp)
      have hpow : 2 ^ K ≤ n / bmBaseSize n α := by
        rw [hK_eq]; exact Nat.pow_log_le_self 2 (by omega)
      have hB_le_mu : (bmBaseSize n α : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val) := by
        have hmul : 2 ^ K * bmBaseSize n α ≤ n :=
          (Nat.le_div_iff_mul_le (by rw [bmBaseSize_eq]; omega)).mp hpow
        have hmulR : (bmBaseSize n α : ℝ) * (2 : ℝ) ^ K ≤ (n : ℝ) := by
          have : bmBaseSize n α * 2 ^ K ≤ n := by linarith
          exact_mod_cast this
        have hpow_le : (2 : ℝ) ^ (K - t.val) ≤ (2 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ _)]
        nlinarith [show (0 : ℝ) ≤ (bmBaseSize n α : ℝ) by positivity]
      linarith
    calc (coinMeasure n K).real {c | ¬IsSizeGood n K c}
        ≤ (coinMeasure n K).real (⋃ t ∈ (Finset.univ : Finset (Fin (K + 1))),
            {c | 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val)) < ((subSet c t.val).card : ℝ)}) := by
          refine measureReal_mono (hsub.trans ?_) (measure_ne_top _ _)
          intro c hc; rw [Set.mem_iUnion] at hc; obtain ⟨t, ht⟩ := hc
          exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_univ t, ht⟩
      _ ≤ ∑ t : Fin (K + 1), (coinMeasure n K).real
            {c | 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ (K - t.val)) < ((subSet c t.val).card : ℝ)} :=
          measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _t : Fin (K + 1), (n : ℝ) ^ (-(α + 6)) := Finset.sum_le_sum fun t _ ↦ hper t
      _ = ((K + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(α + 6)) := by simp
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(α + 6)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le_n) (by positivity)
      _ = (n : ℝ) ^ (-5 : ℝ) * (n : ℝ) ^ (-α) := by
          have h1 : (n : ℝ) * (n : ℝ) ^ (-(α + 6)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 6)) := by rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h5 : (4 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by
            calc (4 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
              _ ≤ (n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 5
          rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast, one_div]
          exact inv_anti₀ (by norm_num) h5
  -- Part 2: sparse-interval probability `≤ K * n * exp(-L / 16) ≤ (1/4) * n^(-α)`.
  have hsparse_le : (coinMeasure n K).real
      {c | ∃ t : Fin K, HasSparseInterval σStar c t.val (bmSparseLen n α ε)} ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
    have hL_ge : 1 ≤ bmSparseLen n α ε := by rw [bmSparseLen_eq]; omega
    have hexpL : Real.exp (-(bmSparseLen n α ε : ℝ) / 16) ≤ (n : ℝ) ^ (-(α + 6)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hD0_ge : 640 * (α + 5) * ε⁻¹ ^ 4 * Real.log (n : ℝ) ≤ (bmDispRadius n α ε : ℝ) := by
        rw [bmDispRadius_eq, nswrDisplacementBound_eq]
        have h1 : 640 * (α + 4 + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) ≤
            (Nat.ceil (640 * (α + 4 + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
        push_cast; linarith
      have hinv4 : (16 : ℝ) ≤ ε⁻¹ ^ 4 := by
        have hinv : (2 : ℝ) < ε⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hε0]; linarith
        have hinv2 : (4 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
        have : ε⁻¹ ^ 4 = (ε⁻¹ ^ 2) ^ 2 := by ring
        rw [this]; nlinarith
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hb_ge : 2 * (bmDispRadius n α ε : ℝ) ≤ (bmBlockSize n α ε : ℝ) := by
        rw [bmBlockSize_eq]; exact_mod_cast (by omega : 2 * bmDispRadius n α ε ≤
          max (2 * bmDispRadius n α ε) (2 * bmSearchSteps n α ε) + 1)
      have hL_ge_b : 64 * (bmBlockSize n α ε : ℝ) ≤ (bmSparseLen n α ε : ℝ) := by
        rw [bmSparseLen_eq]; push_cast; linarith
      have h6 : (α + 6) * Real.log (n : ℝ) ≤ 640 * (α + 5) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
        have hcoeff : α + 6 ≤ 640 * (α + 5) * ε⁻¹ ^ 4 := by nlinarith
        exact mul_le_mul_of_nonneg_right hcoeff hlog_nn
      linarith
    calc (coinMeasure n K).real
          {c | ∃ t : Fin K, HasSparseInterval σStar c t.val (bmSparseLen n α ε)}
        ≤ (coinMeasure n K).real (⋃ t ∈ (Finset.univ : Finset (Fin K)),
            {c | HasSparseInterval σStar c t.val (bmSparseLen n α ε)}) := by
          refine measureReal_mono (fun c hc ↦ ?_) (measure_ne_top _ _)
          obtain ⟨t, ht⟩ := hc
          exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_univ t, ht⟩
      _ ≤ ∑ t : Fin K, (coinMeasure n K).real
            {c | HasSparseInterval σStar c t.val (bmSparseLen n α ε)} :=
          measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _t : Fin K, (n : ℝ) * (n : ℝ) ^ (-(α + 6)) :=
          Finset.sum_le_sum fun t _ ↦
            (coinMeasure_hasSparseInterval_le σStar t.isLt hL_ge).trans
              (mul_le_mul_of_nonneg_left hexpL (by positivity))
      _ = (K : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(α + 6))) := by simp
      _ ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(α + 6))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ n)) (by positivity)
      _ = (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (-α) := by
          have h1 : (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(α + 6))) =
              (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 6))) := by
            rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
            calc (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
              _ ≤ (n : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 4
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast, one_div]
          exact inv_anti₀ (by norm_num) h4
  calc (coinMeasure n K).real
        {c | ¬IsSizeGood n K c ∨
          ∃ t : Fin K, HasSparseInterval σStar c t.val (bmSparseLen n α ε)}
      = (coinMeasure n K).real ({c | ¬IsSizeGood n K c} ∪
          {c | ∃ t : Fin K, HasSparseInterval σStar c t.val (bmSparseLen n α ε)}) := rfl
    _ ≤ (coinMeasure n K).real {c | ¬IsSizeGood n K c} +
        (coinMeasure n K).real
          {c | ∃ t : Fin K, HasSparseInterval σStar c t.val (bmSparseLen n α ε)} :=
        measureReal_union_le _ _
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) + (1 / 4 : ℝ) * (n : ℝ) ^ (-α) :=
        add_le_add hsize_le hsparse_le
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by ring

private theorem isSOptimal_permOfTop {n K : ℕ} (c : CoinSpace n K) (q : QueryMatrix n)
    {π : Equiv.Perm (Fin (subSet c K).card)}
    (hopt : IsSOptimal (q.restrict (subsetOrderEmb (subSet c K)).toEmbedding) π) :
    IsSOptimal q (permOfTop c π) := by
  have htop : subSet c K = Finset.univ := subSet_top c le_rfl
  have hcard : (subSet c K).card = n := by rw [htop, Finset.card_univ, Fintype.card_fin]
  let eC : Fin (subSet c K).card ≃ Fin n := Equiv.cast (congrArg Fin hcard)
  have hcast_val : ∀ {a b : ℕ} (h : a = b) (i : Fin a),
      (Equiv.cast (congrArg Fin h) i).val = i.val := by
    rintro a _ rfl i; rfl
  have hsub_val : ∀ {S : Finset (Fin n)} (hS : S = Finset.univ) (i : Fin S.card),
      (subsetOrderEmb S i).val = i.val := by
    rintro S rfl i; exact subsetOrderEmb_univ_val i
  have he_eq : ∀ i : Fin (subSet c K).card, subsetOrderEmb (subSet c K) i = eC i := fun i ↦
    Fin.ext ((hsub_val htop i).trans (hcast_val hcard i).symm)
  have hscore_eq : ∀ τ : Equiv.Perm (Fin (subSet c K).card),
      score (q.restrict (subsetOrderEmb (subSet c K)).toEmbedding) τ =
        score q (permOfTop c τ) := by
    intro τ
    rw [score_eq_sum, score_eq_sum]
    rw [← Equiv.sum_comp eC]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt_iff : ∀ j : Fin (subSet c K).card, eC i < eC j ↔ i < j := fun j ↦ by
      change (eC i).val < (eC j).val ↔ i.val < j.val
      rw [hcast_val hcard i, hcast_val hcard j]
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp eC]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hlt_iff]
    split_ifs
    · simp only [QueryMatrix.restrict_val]
      have hp1 : permOfTop c τ (eC i) = eC (τ i) := permOfTop_apply c τ i hcard
      have hp2 : permOfTop c τ (eC j) = eC (τ j) := permOfTop_apply c τ j hcard
      rw [hp1, hp2, ← he_eq, ← he_eq]
      rfl
    · rfl
  rw [isSOptimal_iff]
  intro σ
  let τ : Equiv.Perm (Fin (subSet c K).card) := eC.trans (σ.trans eC.symm)
  have hperm_eq : permOfTop c τ = σ := by
    refine Equiv.ext fun i ↦ ?_
    have h1 := permOfTop_apply c τ (eC.symm i) hcard
    change permOfTop c τ (eC (eC.symm i)) = eC (τ (eC.symm i)) at h1
    simpa only [Equiv.apply_symm_apply, τ, Equiv.trans_apply] using h1
  rw [← hperm_eq, ← hscore_eq τ, ← hscore_eq π]
  exact hopt.le τ

/-- **Main failure-probability bound for `nswrAlgProg` (`theorem:mainbraverman`)**:
under the product probability measure `μ.prod (coinMeasure n (bmLevels n α))`, `nswrAlgProg`
outputs an exact `s`-optimal permutation except with probability at most `(n : ℝ) ^ (-α)`. -/
theorem nswrAlgProg_fail_prob_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ} {q : Ω → QueryMatrix n}
    (hmodel : IsNoisyPredictionModel μ σStar ε q) (hα : 0 < α) :
    (μ.prod (coinMeasure n (bmLevels n α))).real
      {p : Ω × CoinSpace n (bmLevels n α) |
        ¬IsSOptimal (q p.1) ((nswrAlgProg n α ε p.2).run (q p.1))} ≤
      (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  have : IsProbabilityMeasure (coinMeasure n (bmLevels n α)) := coinMeasure_isProb _ _
  set K := bmLevels n α
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hK : K = 0
  · -- Small-`n` case: `bandedRefineProg` on full `Fin n` is 100% deterministic `s`-optimal!
    have hempty : {p : Ω × CoinSpace n K |
        ¬IsSOptimal (q p.1) ((nswrAlgProg n α ε p.2).run (q p.1))} = ∅ := by
      ext ⟨ω, c⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [nswrAlgProg_of_levels_zero c hK]
      obtain ⟨πStar, hopt⟩ := exists_isSOptimal (q ω)
      have hq_refl : (q ω).restrict (Function.Embedding.refl (Fin n)) = q ω := by
        ext i j; exact QueryMatrix.restrict_val _ _ i j
      have hres := bandedRefineProg_isSOptimal (q ω) (Function.Embedding.refl (Fin n)) 1 n
        ⟨πStar, by rwa [hq_refl], posDisplacement_le_self_len 1 πStar⟩
      rwa [hq_refl] at hres
    rw [hempty, measureReal_empty]
    positivity
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    have hK_le_n : K + 1 ≤ n := by
      have hge2B : 2 * bmBaseSize n α ≤ n := by
        by_contra hlt; push Not at hlt
        exact hK (by dsimp only [K]; rw [bmLevels_eq]; simp [hlt])
      have hK_eq : K = Nat.log 2 (n / bmBaseSize n α) := by
        dsimp only [K]; rw [bmLevels_eq]
        have hnot : ¬n < 2 * bmBaseSize n α := by omega
        simp [hnot]
      have hB : 1 ≤ bmBaseSize n α := by rw [bmBaseSize_eq]; omega
      have hdiv_pos : 0 < n / bmBaseSize n α := Nat.div_pos (by omega) (by omega)
      have hpow : 2 ^ K ≤ n :=
        (by rw [hK_eq]; exact Nat.pow_log_le_self 2 (by omega) : 2 ^ K ≤ n / bmBaseSize n α).trans
          (Nat.div_le_self n _)
      have hlin : K + 1 ≤ 2 ^ K := by
        induction K with
        | zero => omega
        | succ k ih =>
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
      omega
    -- Decompose the product event by slicing over the finite space `CoinSpace n K`.
    let FailSlice (c : CoinSpace n K) : Set Ω :=
      {ω | ¬IsSOptimal (q ω) ((nswrAlgProg n α ε c).run (q ω))}
    have hslice : {p : Ω × CoinSpace n K |
          ¬IsSOptimal (q p.1) ((nswrAlgProg n α ε p.2).run (q p.1))} ⊆
        ⋃ c ∈ (Finset.univ : Finset (CoinSpace n K)),
          FailSlice c ×ˢ ({c} : Set (CoinSpace n K)) := by
      intro ⟨ω, c⟩ h
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_univ c, h, rfl⟩
    let GoodC (c : CoinSpace n K) : Prop :=
      IsSizeGood n K c ∧ ∀ t : Fin K, ¬HasSparseInterval σStar c t.val (bmSparseLen n α ε)
    classical
    have hgood_bound : ∀ c : CoinSpace n K, GoodC c →
        μ.real (FailSlice c) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
      intro c ⟨hsize, hdense⟩
      have hstage := stageProg_fail_prob_le_of_good_coin hn hmodel hα c hdense K le_rfl
      have hsub_fail : FailSlice c ⊆
          {ω | ¬(IsSOptimal ((q ω).restrict (subsetOrderEmb (subSet c K)).toEmbedding)
                ((stageProg α ε c K).run (q ω)) ∧
              posDisplacement (inducedPerm σStar (subSet c K)) ((stageProg α ε c K).run (q ω)) ≤
                bmDispRadius n α ε)} := by
        intro ω hfail hgood
        apply hfail
        rw [nswrAlgProg_of_sizeGood c hK hsize, QueryProg.run_map]
        exact isSOptimal_permOfTop c (q ω) hgood.1
      refine (measureReal_mono hsub_fail).trans (hstage.trans ?_)
      have hcard_le : (subSet c K).card - (subSet c 0).card ≤ n := by
        have := (Finset.card_le_univ (subSet c K)).trans_eq (Fintype.card_fin n)
        omega
      have ht1 : ((K + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(α + 3)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
        calc ((K + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(α + 3))
            ≤ (n : ℝ) * (n : ℝ) ^ (-(α + 3)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le_n) (by positivity)
          _ = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-α) := by
              have h1 : (n : ℝ) * (n : ℝ) ^ (-(α + 3)) =
                  (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 3)) := by rw [Real.rpow_one]
              rw [h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 1; ring
          _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h2 : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
                Real.rpow_natCast, one_div]
              exact inv_anti₀ (by norm_num) h2
      have ht2 : (((subSet c K).card - (subSet c 0).card : ℕ) : ℝ) *
            (8 * (n : ℝ) ^ (-(α + 6))) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
        calc (((subSet c K).card - (subSet c 0).card : ℕ) : ℝ) * (8 * (n : ℝ) ^ (-(α + 6)))
            ≤ (n : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = (8 * (n : ℝ) ^ (-5 : ℝ)) * (n : ℝ) ^ (-α) := by
              have hrew : (n : ℝ) * (8 * (n : ℝ) ^ (-(α + 6))) =
                  8 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(α + 6))) := by rw [Real.rpow_one]; ring
              rw [hrew, ← Real.rpow_add hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
              congr 2; ring
          _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-α) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h5 : (32 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by
                calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
                  _ ≤ (n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 5
              rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
                Real.rpow_natCast]
              have hinv : ((n : ℝ) ^ (5 : ℕ))⁻¹ ≤ (32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
              linarith
      linarith
    have hbad_coins := coinMeasure_badCoins_le hn σStar hα hmodel.eps_pos hmodel.eps_lt_half hKpos
    have hsingle_coin : ∀ c : CoinSpace n K,
        (coinMeasure n K).real ({c} : Set (CoinSpace n K)) =
          (Fintype.card (CoinSpace n K) : ℝ)⁻¹ := by
      intro c
      have h1 := coinMeasure_real_eq (n := n) (K := K) (fun x ↦ x = c)
      have hset : {x : CoinSpace n K | x = c} = {c} := rfl
      rw [hset] at h1
      rw [h1]
      have hfilt : ((Finset.univ : Finset (CoinSpace n K)).filter fun x ↦ x = c) = {c} := by
        ext x; simp
      rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]
    have hbad_sum : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬GoodC c),
          (coinMeasure n K).real ({c} : Set (CoinSpace n K)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
      have hbad_eq : {c : CoinSpace n K | ¬GoodC c} =
          {c | ¬IsSizeGood n K c ∨
            ∃ t : Fin K, HasSparseInterval σStar c t.val (bmSparseLen n α ε)} := by
        ext c; simp only [Set.mem_ofPred_eq, GoodC, not_and_or, not_forall, not_not]
      rw [← hbad_eq] at hbad_coins
      rw [coinMeasure_real_eq] at hbad_coins
      simp_rw [hsingle_coin]
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      exact hbad_coins
    have hgood_sum_le : ∑ c ∈ Finset.univ.filter GoodC,
          (coinMeasure n K).real ({c} : Set (CoinSpace n K)) ≤ 1 := by
      simp_rw [hsingle_coin]
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
        div_le_one (by positivity : (0 : ℝ) < Fintype.card (CoinSpace n K))]
      exact_mod_cast Finset.card_le_univ _
    calc (μ.prod (coinMeasure n K)).real
            {p : Ω × CoinSpace n K | ¬IsSOptimal (q p.1) ((nswrAlgProg n α ε p.2).run (q p.1))}
        ≤ (μ.prod (coinMeasure n K)).real
            (⋃ c ∈ (Finset.univ : Finset (CoinSpace n K)),
              FailSlice c ×ˢ ({c} : Set (CoinSpace n K))) :=
          measureReal_mono hslice (measure_ne_top _ _)
      _ ≤ ∑ c : CoinSpace n K,
            (μ.prod (coinMeasure n K)).real (FailSlice c ×ˢ ({c} : Set (CoinSpace n K))) :=
          measureReal_biUnion_finset_le Finset.univ _
      _ = ∑ c : CoinSpace n K,
            μ.real (FailSlice c) * (coinMeasure n K).real ({c} : Set (CoinSpace n K)) := by
          refine Finset.sum_congr rfl fun c _ ↦ MeasureTheory.measureReal_prod_prod _ _
      _ = (∑ c ∈ Finset.univ.filter GoodC,
              μ.real (FailSlice c) * (coinMeasure n K).real ({c} : Set (CoinSpace n K))) +
          (∑ c ∈ Finset.univ.filter (fun c ↦ ¬GoodC c),
              μ.real (FailSlice c) * (coinMeasure n K).real ({c} : Set (CoinSpace n K))) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ GoodC _).symm
      _ ≤ (∑ c ∈ Finset.univ.filter GoodC,
              ((1 / 2 : ℝ) * (n : ℝ) ^ (-α)) *
                (coinMeasure n K).real ({c} : Set (CoinSpace n K))) +
          (∑ c ∈ Finset.univ.filter (fun c ↦ ¬GoodC c),
              1 * (coinMeasure n K).real ({c} : Set (CoinSpace n K))) := by
          refine add_le_add
            (Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_right
              (hgood_bound c (Finset.mem_filter.mp hc).2) measureReal_nonneg)
            (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
              ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) measureReal_nonneg)
      _ = ((1 / 2 : ℝ) * (n : ℝ) ^ (-α)) *
            (∑ c ∈ Finset.univ.filter GoodC,
              (coinMeasure n K).real ({c} : Set (CoinSpace n K))) +
          (∑ c ∈ Finset.univ.filter (fun c ↦ ¬GoodC c),
              (coinMeasure n K).real ({c} : Set (CoinSpace n K))) := by
          rw [← Finset.mul_sum]; simp only [one_mul]
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (-α)) * 1 + (1 / 2 : ℝ) * (n : ℝ) ^ (-α) :=
          add_le_add (mul_le_mul_of_nonneg_left hgood_sum_le (by positivity)) hbad_sum
      _ = (n : ℝ) ^ (-α) := by ring

/-- **Theorem 1 (`theorem:mainbraverman`, Braverman–Mossel 2008)**:
for every `α > 0` and `ε ∈ (0, 1/2)`, there exist universal constants `C_q, C_t > 0` (independent
of `n`, `α`, `ε`, `σStar`) and a randomized adaptive query algorithm `nswrAlgProg` such that for
every `n ≥ 2` and noisy prediction model `IsNoisyPredictionModel μ σStar ε q`:
1. Every execution makes at most `C_q * (α + 1) * ε⁻¹ ^ 4 * n * Real.log n` queries (`O(n log n)`).
2. Every execution performs at most `(n : ℝ) ^ (C_t * (α + 1) * ε⁻¹ ^ 4)` operations
   (`n^{O((α + 1) ε^{-4})}` time).
3. Under the joint product probability measure `μ.prod (coinMeasure n (bmLevels n α))`, the output
   is an exact `s`-optimal permutation except with probability at most `(n : ℝ) ^ (-α)`. -/
theorem theorem_mainbraverman :
    ∃ (C_q C_t : ℝ), 0 < C_q ∧ 0 < C_t ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {α ε : ℝ} {q : Ω → QueryMatrix n},
          0 < α → IsNoisyPredictionModel μ σStar ε q →
          (∀ c : CoinSpace n (bmLevels n α),
            ((nswrAlgProg n α ε c).maxQueries : ℝ) ≤
              C_q * (α + 1) * ε⁻¹ ^ 4 * (n : ℝ) * Real.log (n : ℝ)) ∧
          (∀ c : CoinSpace n (bmLevels n α),
            (nswrAlgOps n α ε c : ℝ) ≤ (n : ℝ) ^ (C_t * (α + 1) * ε⁻¹ ^ 4)) ∧
          (μ.prod (coinMeasure n (bmLevels n α))).real
            {p : Ω × CoinSpace n (bmLevels n α) |
              ¬IsSOptimal (q p.1) ((nswrAlgProg n α ε p.2).run (q p.1))} ≤
            (n : ℝ) ^ (-α) := by
  refine ⟨9000000, 4100000, by norm_num, by norm_num, ?_⟩
  intro Ω _ n hn μ σStar α ε q hα hmodel
  exact ⟨fun c ↦ nswrAlgProg_maxQueries_le hn hα hmodel.eps_pos hmodel.eps_lt_half c,
    fun c ↦ nswrAlgOps_le hn hα hmodel.eps_pos hmodel.eps_lt_half c,
    nswrAlgProg_fail_prob_le hn hmodel hα⟩

end Papers.arxiv_2502_00841
