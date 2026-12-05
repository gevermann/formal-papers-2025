module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.ClusterSampling
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Construction of Near-Optimal Chromatic Cluster LP Solution (`main.tex:268-271, 955-1062`)

This module formalizes Section 4.4 (`subsec:clp`, `main.tex:955-1062`) and Theorem `thm:solution`
(`main.tex:268-271`) of Dahoon Lee, Chenglin Fan, and Euiwoong Lee, *1.64-Approximation for
Chromatic Correlation Clustering via Chromatic Cluster LP* (`arXiv:2507.15417`):

- `prefixTrunc` and `prefixTrunc_sdiff_inter_le` (Chromatic Extension of Claim 21 of Cao et al.
  2024, `main.tex:1021-1046`): prefix truncation of each vertex's sample list to its `K` smallest
  indices preserves `|A' \ G'| ≤ max(|A \ G|, |B \ G|)` and reduces `|A' ∩ B'|`.
- Algorithm 8 (`alg:solution`, `clusterLPSolOfSamples`, `main.tex:959-982`): constructs a
  feasible `ClusterLPSol V L` of explicit support size `≤ M` from a pool of `M` cluster samples.
- `chernoff_good_sample_pool` (Lemma `lem:chernoff`, `main.tex:986-1014`): proves via
  `Cslib.Probability.PMF.{pi_sum_le_one_sub_mul,pi_sum_ge_one_add_mul_of_le_one}` and a union
  bound that an i.i.d. sample pool from Algorithm 7 (`sampleSingleCluster`) satisfies all
  concentration bounds with probability at least `1 - 1 / n`.
- `exists_near_optimal_clusterLP` (Theorem `thm:solution`, `main.tex:268-271`): for every finite
  CCC instance `φ` with nonempty finite color set `L` and every `ε > 0`, there exists a feasible
  Chromatic Cluster LP solution `z` with `z.obj φ ≤ (1 + ε) * opt(φ)`.
-/

public section

namespace Papers.arxiv_2507_15417

open scoped ENNReal NNReal
open Cslib.Probability.PMF

/-! ### Prefix truncation and Claim 21 extension (`main.tex:1021-1046`) -/

section PrefixTrunc

/-- Prefix truncation `prefixTrunc K A`: keeps the `K` smallest elements of `A : Finset (Fin M)`. -/
def prefixTrunc {M : ℕ} (K : ℕ) (A : Finset (Fin M)) : Finset (Fin M) :=
  A.filter fun i ↦ (A.filter fun j ↦ j < i).card < K

/-- `prefixTrunc K A ⊆ A`. -/
theorem prefixTrunc_subset {M : ℕ} (K : ℕ) (A : Finset (Fin M)) : prefixTrunc K A ⊆ A :=
  Finset.filter_subset _ _

/-- Downward closure of `prefixTrunc K A` inside `A`. -/
theorem prefixTrunc_downward {M : ℕ} {K : ℕ} {A : Finset (Fin M)} {i j : Fin M}
    (hi : i ∈ prefixTrunc K A) (hjA : j ∈ A) (hji : j ≤ i) :
    j ∈ prefixTrunc K A := by
  refine Finset.mem_filter.2 ⟨hjA, ?_⟩
  have hsub : A.filter (fun x ↦ x < j) ⊆ A.filter (fun x ↦ x < i) := fun x hx ↦ by
    rcases Finset.mem_filter.1 hx with ⟨hxA, hxj⟩
    exact Finset.mem_filter.2 ⟨hxA, lt_of_lt_of_le hxj hji⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.mem_filter.1 hi).2

/-- Exact cardinality `(prefixTrunc K A).card = K` whenever `K ≤ A.card`. -/
theorem card_prefixTrunc {M : ℕ} {K : ℕ} {A : Finset (Fin M)} (hKA : K ≤ A.card) :
    (prefixTrunc K A).card = K := by
  let e : Fin A.card ↪o Fin M := A.orderEmbOfFin rfl
  have he_mem : ∀ p : Fin A.card, e p ∈ A := fun p ↦ Finset.orderEmbOfFin_mem A rfl p
  have he_surj : ∀ a ∈ A, ∃ p : Fin A.card, e p = a := by
    intro a ha
    have hrange : Set.range e = (A : Set (Fin M)) := Finset.range_orderEmbOfFin A rfl
    have : a ∈ Set.range e := hrange.symm ▸ ha
    exact this
  have hrank : ∀ p : Fin A.card, (A.filter fun j ↦ j < e p).card = p.1 := by
    intro p
    have himg : A.filter (fun j ↦ j < e p) =
        (Finset.univ.filter fun q : Fin A.card ↦ q < p).image e := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjA, hlt⟩
        rcases he_surj j hjA with ⟨q, rfl⟩
        exact ⟨q, (e.lt_iff_lt).1 hlt, rfl⟩
      · rintro ⟨q, hqp, rfl⟩
        exact ⟨he_mem q, (e.lt_iff_lt).2 hqp⟩
    rw [himg, Finset.card_image_of_injective _ e.injective]
    have hcard_lt : (Finset.univ.filter fun q : Fin A.card ↦ q < p).card = p.1 := by
      have hbij : (Finset.univ.filter fun q : Fin A.card ↦ q < p).card =
          (Finset.univ : Finset (Fin p.1)).card := by
        refine Finset.card_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.1 hq).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun q₁ _ q₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun r _ ↦ ⟨⟨r.1, lt_trans r.2 p.2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    exact hcard_lt
  have htrunc_img : prefixTrunc K A =
      (Finset.univ.filter fun p : Fin A.card ↦ p.1 < K).image e := by
    ext j
    simp only [prefixTrunc, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjA, hlt⟩
      rcases he_surj j hjA with ⟨p, rfl⟩
      rw [hrank p] at hlt
      exact ⟨p, hlt, rfl⟩
    · rintro ⟨p, hpK, rfl⟩
      exact ⟨he_mem p, (hrank p).symm ▸ hpK⟩
  rw [htrunc_img, Finset.card_image_of_injective _ e.injective]
  have hbij : (Finset.univ.filter fun p : Fin A.card ↦ p.1 < K).card =
      (Finset.univ : Finset (Fin K)).card := by
    refine Finset.card_bij (fun p hp ↦ ⟨p.1, (Finset.mem_filter.1 hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hKA⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Chromatic Extension of Claim 21 of Cao et al. 2024** (`main.tex:1021-1046`):
for `A, B, G ⊆ Fin M` with `G ⊆ A ∩ B` and `K ≤ |A|, |B|`, letting `A' = prefixTrunc K A`,
`B' = prefixTrunc K B`, and `G' = G ∩ A' ∩ B'`, we have
`|A' \ G'| ≤ max(|A \ G|, |B \ G|)`. -/
theorem prefixTrunc_sdiff_inter_le {M K : ℕ} {A B G : Finset (Fin M)}
    (hKA : K ≤ A.card) (hKB : K ≤ B.card) (hG : G ⊆ A ∩ B) :
    (prefixTrunc K A \ (G ∩ prefixTrunc K A ∩ prefixTrunc K B)).card ≤
      max (A \ G).card (B \ G).card := by
  set A' := prefixTrunc K A
  set B' := prefixTrunc K B
  set G' := G ∩ A' ∩ B'
  have hA'card : A'.card = K := card_prefixTrunc hKA
  have hB'card : B'.card = K := card_prefixTrunc hKB
  by_cases hK0 : K = 0
  · have hA'0 : A' = ∅ := Finset.card_eq_zero.1 (hA'card.trans hK0)
    simp [hA'0]
  · have hA'ne : A'.Nonempty := Finset.card_pos.1 (by omega)
    have hB'ne : B'.Nonempty := Finset.card_pos.1 (by omega)
    set a_max := A'.max' hA'ne
    set b_max := B'.max' hB'ne
    have hGA' : G' ⊆ A' := fun x hx ↦ (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
    have hGB' : G' ⊆ B' := fun x hx ↦ (Finset.mem_inter.1 hx).2
    rcases le_total a_max b_max with hle | hle
    · have hsub : A' \ G' ⊆ A \ G := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxA', hxG'⟩
        refine Finset.mem_sdiff.2 ⟨prefixTrunc_subset K A hxA', fun hxG ↦ hxG' ?_⟩
        have hxB : x ∈ B := (Finset.mem_inter.1 (hG hxG)).2
        have hxle : x ≤ b_max := (Finset.le_max' A' x hxA').trans hle
        have hxB' : x ∈ B' := prefixTrunc_downward (Finset.max'_mem B' hB'ne) hxB hxle
        exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hxG, hxA'⟩, hxB'⟩
      exact (Finset.card_le_card hsub).trans (le_max_left _ _)
    · have hsub : B' \ G' ⊆ B \ G := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxB', hxG'⟩
        refine Finset.mem_sdiff.2 ⟨prefixTrunc_subset K B hxB', fun hxG ↦ hxG' ?_⟩
        have hxA : x ∈ A := (Finset.mem_inter.1 (hG hxG)).1
        have hxle : x ≤ a_max := (Finset.le_max' B' x hxB').trans hle
        have hxA' : x ∈ A' := prefixTrunc_downward (Finset.max'_mem A' hA'ne) hxA hxle
        exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hxG, hxA'⟩, hxB'⟩
      have heq_card : (A' \ G').card = (B' \ G').card := by
        rw [Finset.card_sdiff_of_subset hGA', Finset.card_sdiff_of_subset hGB', hA'card, hB'card]
      rw [heq_card]
      exact (Finset.card_le_card hsub).trans (le_max_right _ _)

end PrefixTrunc

/-! ### Algorithm 8 (`alg:solution`, `main.tex:959-982`): Sample-Pool Cluster LP Construction -/

section SamplePool

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Raw sample index list `R_u = {i | u ∈ C_i}` (`main.tex:968-970, 983`). -/
def rawOcc {M : ℕ} (ω : Fin M → Finset V × L) (u : V) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ u ∈ (ω i).1

/-- Colored raw sample index list `R_u^c = {i | u ∈ C_i ∧ c_i = c}` (`main.tex:969`). -/
def rawOccColor {M : ℕ} (ω : Fin M → Finset V × L) (u : V) (c : L) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ u ∈ (ω i).1 ∧ (ω i).2 = c

/-- Truncated sample index list `R'_u = prefixTrunc K (R_u)` (`main.tex:975-978`). -/
def truncOcc {M : ℕ} (K : ℕ) (ω : Fin M → Finset V × L) (u : V) : Finset (Fin M) :=
  prefixTrunc K (rawOcc ω u)

/-- Truncated cluster `C'_i` obtained by removing `u` from `C_i` whenever `i ∉ truncOcc K ω u`
(`main.tex:976`). -/
def truncCluster {M : ℕ} (K : ℕ) (ω : Fin M → Finset V × L) (i : Fin M) : Finset V :=
  Finset.univ.filter fun u ↦ i ∈ truncOcc K ω u

/-- Algorithm 8 (`alg:solution`, `main.tex:980`): Chromatic Cluster LP solution `{z_S^c}` built
from the truncated sample pool `{C'_i}` with normalization factor `K = ⌈(1 - ε) Δ⌉`. -/
noncomputable def clusterLPSolOfSamples {M : ℕ} (K : ℕ) (ω : Fin M → Finset V × L) :
    ClusterLPSol V L :=
  fun S c ↦
    if S = ∅ then 0
    else ((Finset.univ.filter fun i : Fin M ↦ truncCluster K ω i = S ∧ (ω i).2 = c).card : ℝ) /
      (K : ℝ)

/-- Support size of `clusterLPSolOfSamples K ω` is at most the pool size `M`. -/
theorem card_support_clusterLPSolOfSamples_le {M : ℕ} (K : ℕ) (ω : Fin M → Finset V × L) :
    (clusterLPSolOfSamples K ω).support.card ≤ M := by
  classical
  have hsub : (clusterLPSolOfSamples K ω).support ⊆
      Finset.univ.image (fun i : Fin M ↦ (truncCluster K ω i, (ω i).2)) := by
    intro ⟨S, c⟩ hp
    have hne : clusterLPSolOfSamples K ω S c ≠ 0 :=
      (ClusterLPSol.mem_support_iff _ _).1 hp
    unfold clusterLPSolOfSamples at hne
    by_cases hS : S = ∅
    · simp [hS] at hne
    · rw [ite_eq_right hS] at hne
      have hcard_ne : (Finset.univ.filter fun i : Fin M ↦
          truncCluster K ω i = S ∧ (ω i).2 = c).card ≠ 0 := by
        intro h0; simp [h0] at hne
      rcases Finset.card_pos.1 (Nat.pos_of_ne_zero hcard_ne) with ⟨i, hi⟩
      rcases (Finset.mem_filter.1 hi).2 with ⟨h1, h2⟩
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, Prod.ext h1 h2⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

/-- Feasibility of `clusterLPSolOfSamples K ω` (`main.tex:1049`): whenever `K ≥ 1` and
`|R_u| ≥ K` for all `u ∈ V`, `{z_S^c}` is a feasible Chromatic Cluster LP solution. -/
theorem clusterLPSolOfSamples_feasible {M K : ℕ} (hK1 : 1 ≤ K) (ω : Fin M → Finset V × L)
    (hcov : ∀ u : V, K ≤ (rawOcc ω u).card) :
    ClusterLPSol.Feasible (clusterLPSolOfSamples K ω) where
  nonneg S c := by
    unfold clusterLPSolOfSamples
    split_ifs <;> positivity
  empty_eq_zero c := by
    unfold clusterLPSolOfSamples
    simp
  cover_eq_one u := by
    have hsum_eq : (∑ c : L, ∑ S : Finset V with u ∈ S, clusterLPSolOfSamples K ω S c) =
        ((truncOcc K ω u).card : ℝ) / (K : ℝ) := by
      have hinner : ∀ c : L, (∑ S : Finset V with u ∈ S, clusterLPSolOfSamples K ω S c) =
          (((Finset.univ.filter fun i : Fin M ↦ i ∈ truncOcc K ω u ∧ (ω i).2 = c).card : ℝ)) /
            (K : ℝ) := by
        intro c
        have hpt : ∀ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ u ∈ S),
            clusterLPSolOfSamples K ω S c =
            ((Finset.univ.filter fun i : Fin M ↦
              truncCluster K ω i = S ∧ (ω i).2 = c).card : ℝ) / (K : ℝ) := by
          intro S hS
          have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨u, (Finset.mem_filter.1 hS).2⟩
          unfold clusterLPSolOfSamples
          rw [ite_eq_right hne]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
        congr 1
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨S, huS, htr, hci⟩
            rw [← htr, truncCluster, Finset.mem_filter] at huS
            exact ⟨huS.2, hci⟩
          · rintro ⟨hi, hci⟩
            refine ⟨truncCluster K ω i, ?_, rfl, hci⟩
            rw [truncCluster, Finset.mem_filter]
            exact ⟨Finset.mem_univ u, hi⟩
        · intro S₁ _ S₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
      simp_rw [hinner]
      rw [← Finset.sum_div]
      congr 1
      norm_cast
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ ⟨(ω i).2, hi, rfl⟩⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
    rw [hsum_eq, truncOcc, card_prefixTrunc (hcov u)]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact div_self hK_ne

omit [Fintype L] in
/-- Exact `1 - x_{uv}^c` expression for `clusterLPSolOfSamples K ω`. -/
theorem clusterLPSolOfSamples_one_sub_xe {M K : ℕ} (ω : Fin M → Finset V × L) (u v : V) (c : L) :
    1 - ClusterLPSol.xe (clusterLPSolOfSamples K ω) u v c =
      ((Finset.univ.filter fun i : Fin M ↦
        i ∈ truncOcc K ω u ∧ i ∈ truncOcc K ω v ∧ (ω i).2 = c).card : ℝ) / (K : ℝ) := by
  rw [ClusterLPSol.one_sub_xe]
  have hpt : ∀ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ u ∈ S ∧ v ∈ S),
      clusterLPSolOfSamples K ω S c =
      ((Finset.univ.filter fun i : Fin M ↦
        truncCluster K ω i = S ∧ (ω i).2 = c).card : ℝ) / (K : ℝ) := by
    intro S hS
    have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨u, (Finset.mem_filter.1 hS).2.1⟩
    unfold clusterLPSolOfSamples
    rw [ite_eq_right hne]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
  congr 1
  norm_cast
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, ⟨huS, hvS⟩, htr, hci⟩
      rw [← htr, truncCluster, Finset.mem_filter] at huS hvS
      exact ⟨huS.2, hvS.2, hci⟩
    · rintro ⟨hu, hv, hci⟩
      refine ⟨truncCluster K ω i, ⟨?_, ?_⟩, rfl, hci⟩
      · rw [truncCluster, Finset.mem_filter]; exact ⟨Finset.mem_univ u, hu⟩
      · rw [truncCluster, Finset.mem_filter]; exact ⟨Finset.mem_univ v, hv⟩
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)

omit [Fintype L] in
/-- Upper bound on `x_{uv}^c` after prefix truncation via Claim 21 (`main.tex:1051`). -/
theorem clusterLPSolOfSamples_xe_le {M K : ℕ} (hK1 : 1 ≤ K) (ω : Fin M → Finset V × L)
    (hcov : ∀ w : V, K ≤ (rawOcc ω w).card) (u v : V) (c : L) :
    ClusterLPSol.xe (clusterLPSolOfSamples K ω) u v c ≤
      (max (rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card
           (rawOcc ω v \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  set G := rawOccColor ω u c ∩ rawOccColor ω v c
  have hG_sub : G ⊆ rawOcc ω u ∩ rawOcc ω v := by
    intro i hi
    rcases Finset.mem_inter.1 hi with ⟨hu, hv⟩
    exact Finset.mem_inter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hu).2.1⟩,
       Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hv).2.1⟩⟩
  have hG'_eq : G ∩ truncOcc K ω u ∩ truncOcc K ω v =
      Finset.univ.filter fun i : Fin M ↦ i ∈ truncOcc K ω u ∧ i ∈ truncOcc K ω v ∧ (ω i).2 = c := by
    ext i
    simp only [G, rawOccColor, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨_, ⟨_, hc⟩⟩, hu'⟩, hv'⟩; exact ⟨hu', hv', hc⟩
    · rintro ⟨hu', hv', hc⟩
      have hu := (Finset.mem_filter.1 (prefixTrunc_subset K (rawOcc ω u) hu')).2
      have hv := (Finset.mem_filter.1 (prefixTrunc_subset K (rawOcc ω v) hv')).2
      exact ⟨⟨⟨⟨hu, hc⟩, ⟨hv, hc⟩⟩, hu'⟩, hv'⟩
  have hG'_sub : G ∩ truncOcc K ω u ∩ truncOcc K ω v ⊆ truncOcc K ω u :=
    fun _ hx ↦ (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
  have hxe_eq : ClusterLPSol.xe (clusterLPSolOfSamples K ω) u v c =
      ((truncOcc K ω u \ (G ∩ truncOcc K ω u ∩ truncOcc K ω v)).card : ℝ) / (K : ℝ) := by
    have h1 := clusterLPSolOfSamples_one_sub_xe (K := K) ω u v c
    rw [← hG'_eq] at h1
    have hcard : ((truncOcc K ω u \ (G ∩ truncOcc K ω u ∩ truncOcc K ω v)).card : ℝ) =
        (K : ℝ) - ((G ∩ truncOcc K ω u ∩ truncOcc K ω v).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hG'_sub,
        Nat.cast_sub (Finset.card_le_card hG'_sub), truncOcc, card_prefixTrunc (hcov u)]
    rw [hcard, sub_div, div_self hK_pos.ne']
    linarith
  rw [hxe_eq]
  refine div_le_div_of_nonneg_right ?_ hK_pos.le
  exact_mod_cast prefixTrunc_sdiff_inter_le (hcov u) (hcov v) hG_sub

/-- Upper bound on `∑ c, (1 - x_{uv}^c)` after prefix truncation (`main.tex:1053`). -/
theorem clusterLPSolOfSamples_sum_one_sub_xe_le {M K : ℕ} (ω : Fin M → Finset V × L)
    (u v : V) :
    ∑ c : L, (1 - ClusterLPSol.xe (clusterLPSolOfSamples K ω) u v c) ≤
      ((rawOcc ω u ∩ rawOcc ω v).card : ℝ) / (K : ℝ) := by
  simp_rw [clusterLPSolOfSamples_one_sub_xe]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K)
  norm_cast
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun i hi ↦ ?_
    rcases Finset.mem_biUnion.1 hi with ⟨_, _, hi'⟩
    rcases (Finset.mem_filter.1 hi').2 with ⟨hu', hv', _⟩
    exact Finset.mem_inter.2
      ⟨prefixTrunc_subset K (rawOcc ω u) hu', prefixTrunc_subset K (rawOcc ω v) hv'⟩
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.2.2.symm.trans (Finset.mem_filter.1 h2).2.2.2)

end SamplePool

/-! ### Lemma `lem:chernoff` (`main.tex:986-1014`) and Theorem `thm:solution` -/

section ChernoffAndSolution

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Finite union bound for `PMF.toOuterMeasure` in `ℝ`. -/
private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  have h1 : p.toOuterMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p.toOuterMeasure (E i) :=
    MeasureTheory.measure_biUnion_finset_le s E
  have hfin : ∑ i ∈ s, p.toOuterMeasure (E i) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ toOuterMeasure_ne_top p (E i)
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top p (E i)] at h2

/-- Indicator-sum identity for `Fin M` count events. -/
private theorem card_filter_eq_sum_ite {M : ℕ} (P : Fin M → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) = ∑ i : Fin M, if P i then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- **Lemma `lem:chernoff`** (`main.tex:986-1014`): for `n = |V| ≥ 2`, `0 < ε ≤ 1 / 10`,
`ε₁ = ε³`, `E2 = |Ẽ²| ≥ 1`, and an appropriately chosen pool size `M = Δ * y_∅`, an i.i.d. sample
pool `ω ~ (sampleSingleCluster)^M` satisfies all three concentration bounds simultaneously with
probability at least `1 - 1 / n`. -/
theorem chernoff_good_sample_pool [Nonempty V] {φ : CCCInstance V L}
    {Φp : ChromaticClustering V L} {ε : ℝ} (hε0 : 0 < ε) (hε10 : ε ≤ 1 / 10)
    (hn2 : 2 ≤ Fintype.card V)
    (hE2_pos : 0 < (admissibleEdges φ Φp ε).card)
    {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 3 ≤ r)
    {y : BSCLPSol V L} (hy : BSCLPFeasible φ Φp ε (ε ^ 3) r y) :
    ∃ M : ℕ, 1 ≤ M ∧
      let ε₁ : ℝ := ε ^ 3
      let Δ : ℝ := (M : ℝ) / y.emptyTotal
      let n : ℝ := (Fintype.card V : ℝ)
      let E2 : ℝ := ((admissibleEdges φ Φp ε).card : ℝ)
      let μ := sampleSingleCluster hk1 hkr hy
      let P_pool := Cslib.Probability.PMF.pi (fun _ : Fin M ↦ μ)
      let Good : Set (Fin M → Finset V × L) :=
        {ω | (∀ u : V, (1 - ε₁) * Δ < ((rawOcc ω u).card : ℝ)) ∧
          (∀ u v : V, ∀ c : L, u ≠ v → φ.edge u v = CCCLabel.color c →
            ((rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ) <
              (1 + ε₁) * Δ * (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy c u v) +
                ε₁ * Δ * E2 / n ^ 2) ∧
          (∀ u v : V, u ≠ v → φ.edge u v = CCCLabel.neg →
            ((rawOcc ω u ∩ rawOcc ω v).card : ℝ) <
              (1 + ε₁) * Δ * (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy u v) +
                ε₁ * Δ * E2 / n ^ 2)}
      (1 - ε) * Δ + 1 ≤ (1 - ε₁) * Δ ∧
      1 - 1 / n ≤ (P_pool.toOuterMeasure Good).toReal := by
  let ε₁ : ℝ := ε ^ 3
  let n : ℝ := (Fintype.card V : ℝ)
  let E2 : ℝ := ((admissibleEdges φ Φp ε).card : ℝ)
  have hε₁_pos : 0 < ε₁ := pow_pos hε0 3
  have hε₁_le : ε₁ ≤ 1 / 1000 := by
    have h1 : ε ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hε0.le hε10 3
    linarith [show (1 / 10 : ℝ) ^ 3 = 1 / 1000 by norm_num]
  have hε₁_lt_ε : ε₁ < ε := by
    have h1 : ε ^ 2 < 1 := by nlinarith
    have h2 : ε ^ 3 = ε * ε ^ 2 := by ring
    nlinarith
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hE2_rpos : (0 : ℝ) < E2 := Nat.cast_pos.2 hE2_pos
  have hy0 : (0 : ℝ) < y.emptyTotal := lt_of_lt_of_le zero_lt_one (one_le_emptyTotal (by omega) hy)
  -- `2 * E2 ≤ n²`, so `E2 / n² ≤ 1`.
  have hE2_le_n2 : E2 ≤ n ^ 2 := by
    have h1 := sum_card_admissibleN2_sdiff_eq_two_mul φ Φp ε
    have h2 : (∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ)) ≤ n ^ 2 := by
      calc (∑ u : V, ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ))
          ≤ ∑ _u : V, n := Finset.sum_le_sum fun u _ ↦ by
            dsimp only [n]
            exact_mod_cast Finset.card_le_univ (admissibleN2 φ Φp ε u \ Φp.clusterOf u)
        _ = n ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, sq]
    linarith
  -- Choose `Δ_min` large enough for both the union bound (`< 1 / n`) and ceiling slack.
  let Δ₁ : ℝ := (6 * n ^ 2 / (ε₁ ^ 3 * E2)) * Real.log (2 * n ^ 3 + 1)
  let Δ₂ : ℝ := 1 / (ε - ε₁)
  let M : ℕ := Nat.ceil (max Δ₁ Δ₂ * y.emptyTotal) + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨M, hM1, ?_⟩
  let Δ : ℝ := (M : ℝ) / y.emptyTotal
  have hΔ_ge1 : Δ₁ ≤ Δ := by
    have h1 : max Δ₁ Δ₂ * y.emptyTotal ≤ (M : ℝ) := by
      have hc : max Δ₁ Δ₂ * y.emptyTotal ≤ (Nat.ceil (max Δ₁ Δ₂ * y.emptyTotal) : ℝ) :=
        Nat.le_ceil _
      have hMcast : (M : ℝ) = (Nat.ceil (max Δ₁ Δ₂ * y.emptyTotal) : ℝ) + 1 := by
        simp [M]
      linarith
    exact (le_max_left Δ₁ Δ₂).trans ((le_div_iff₀ hy0).2 h1)
  have hΔ_ge2 : Δ₂ ≤ Δ := by
    have h1 : max Δ₁ Δ₂ * y.emptyTotal ≤ (M : ℝ) := by
      have hc : max Δ₁ Δ₂ * y.emptyTotal ≤ (Nat.ceil (max Δ₁ Δ₂ * y.emptyTotal) : ℝ) :=
        Nat.le_ceil _
      have hMcast : (M : ℝ) = (Nat.ceil (max Δ₁ Δ₂ * y.emptyTotal) : ℝ) + 1 := by
        simp [M]
      linarith
    exact (le_max_right Δ₁ Δ₂).trans ((le_div_iff₀ hy0).2 h1)
  have hΔ_pos : 0 < Δ := div_pos (Nat.cast_pos.2 (by omega)) hy0
  have hceil_slack : (1 - ε) * Δ + 1 ≤ (1 - ε₁) * Δ := by
    have h1 : 1 ≤ Δ * (ε - ε₁) := (div_le_iff₀ (sub_pos.2 hε₁_lt_ε)).1 hΔ_ge2
    linarith
  refine ⟨hceil_slack, ?_⟩
  let μ := sampleSingleCluster hk1 hkr hy
  let P_pool := Cslib.Probability.PMF.pi (fun _ : Fin M ↦ μ)
  -- Common upper bound `p_bad := exp(-log(2 n³ + 1)) = 1 / (2 n³ + 1)` for every bad event.
  have hexp_common : Real.exp (-(ε₁ ^ 3 * Δ * E2 / (6 * n ^ 2))) ≤ 1 / (2 * n ^ 3 + 1) := by
    have h2n3_pos : (0 : ℝ) < 2 * n ^ 3 + 1 := by positivity
    rw [show 1 / (2 * n ^ 3 + 1) = Real.exp (-Real.log (2 * n ^ 3 + 1)) by
      rw [Real.exp_neg, Real.exp_log h2n3_pos, one_div]]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hden_pos : (0 : ℝ) < 6 * n ^ 2 := by positivity
    have hnum_pos : (0 : ℝ) < ε₁ ^ 3 * E2 := by positivity
    have h1 : Real.log (2 * n ^ 3 + 1) = (ε₁ ^ 3 * Δ₁ * E2) / (6 * n ^ 2) := by
      dsimp only [Δ₁]
      field_simp [hden_pos.ne', hnum_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_ge1 (by positivity)) hE2_rpos.le)
      hden_pos.le
  -- Bound each of the three families of bad events.
  let Bad₁ : V → Set (Fin M → Finset V × L) :=
    fun u ↦ {ω | ((rawOcc ω u).card : ℝ) ≤ (1 - ε₁) * Δ}
  let Bad₂ : V × V → Set (Fin M → Finset V × L) := fun p ↦
    if h : p.1 ≠ p.2 then
      match φ.edge p.1 p.2 with
      | CCCLabel.color c =>
        {ω | (1 + ε₁) * Δ *
            (1 - y.sumS c {p.1, p.2} + pairErrColorWeighted hk1 hkr hy c p.1 p.2) +
            ε₁ * Δ * E2 / n ^ 2 ≤
          ((rawOcc ω p.1 \ (rawOccColor ω p.1 c ∩ rawOccColor ω p.2 c)).card : ℝ)}
      | CCCLabel.neg =>
        {ω | (1 + ε₁) * Δ *
            (y.sumSC {p.1, p.2} + y.emptyTotal * pairErrTotal hk1 hkr hy p.1 p.2) +
            ε₁ * Δ * E2 / n ^ 2 ≤
          ((rawOcc ω p.1 ∩ rawOcc ω p.2).card : ℝ)}
      | CCCLabel.diag => ∅
    else ∅
  have hBad₁_le : ∀ u : V, (P_pool.toOuterMeasure (Bad₁ u)).toReal ≤ 1 / (2 * n ^ 3 + 1) := by
    intro u
    let sc : Fin M → Finset V × L → ℝ := fun _ p ↦ if u ∈ p.1 then 1 else 0
    have hsc : ∀ (i : Fin M) (p : Finset V × L), p ∈ μ.support → sc i p ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ p _ ↦ by dsimp [sc]; split_ifs <;> norm_num
    have hmean : (∑ i : Fin M, ∑ p : Finset V × L, (μ p).toReal * sc i p) = Δ := by
      have h1 : ∀ i : Fin M, (∑ p : Finset V × L, (μ p).toReal * sc i p) = 1 / y.emptyTotal :=
        fun _ ↦ by
          rw [← pmfExpect_eq_sum]
          exact sampleSingleCluster_prob_mem hk1 hkr hy u
      simp_rw [h1]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one_div]
    have hset : Bad₁ u = {ω | ∑ i : Fin M, sc i (ω i) ≤ (1 - ε₁) * Δ} := by
      ext ω
      simp only [Bad₁, Set.mem_ofPred_eq, rawOcc, sc, card_filter_eq_sum_ite]
    rw [hset]
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin M ↦ μ) sc hsc
      (hmean.symm.le) hε₁_pos.le
    refine hch.trans ((Real.exp_le_exp.2 (neg_le_neg ?_)).trans hexp_common)
    have h1 : ε₁ ^ 3 * Δ * E2 / (6 * n ^ 2) =
        (ε₁ ^ 2 * Δ / 2) * ((ε₁ / 3) * (E2 / n ^ 2)) := by ring
    rw [h1]
    have hfac : (ε₁ / 3) * (E2 / n ^ 2) ≤ 1 := by
      have hdiv : E2 / n ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hn_pos)).2 hE2_le_n2
      have hε3 : ε₁ / 3 ≤ 1 := by linarith
      nlinarith [div_nonneg hE2_rpos.le (sq_nonneg n)]
    have hbase_nn : 0 ≤ ε₁ ^ 2 * Δ / 2 := by positivity
    nlinarith
  have hBad₂_le : ∀ p : V × V, (P_pool.toOuterMeasure (Bad₂ p)).toReal ≤ 1 / (2 * n ^ 3 + 1) := by
    intro ⟨u, v⟩
    dsimp only [Bad₂]
    by_cases huv : u ≠ v
    · rw [dite_eq_left huv]
      cases hedge : φ.edge u v with
      | diag =>
        dsimp only
        rw [MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
      | color c =>
        dsimp only
        let sc : Fin M → Finset V × L → ℝ :=
          fun _ q ↦ if u ∈ q.1 ∧ ¬(v ∈ q.1 ∧ q.2 = c) then 1 else 0
        have hsc : ∀ (i : Fin M) (q : Finset V × L), q ∈ μ.support → sc i q ∈ Set.Icc (0 : ℝ) 1 :=
          fun _ q _ ↦ by dsimp [sc]; split_ifs <;> norm_num
        let A : ℝ := Δ * (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy c u v)
        let B : ℝ := (ε₁ / (1 + ε₁)) * Δ * E2 / n ^ 2
        let μ_uv : ℝ := A + B
        have hA_nn : 0 ≤ A := by
          have hy_le : y.sumS c {u, v} ≤ 1 := by
            have h1 : y.sumS c {u, v} ≤ y.sumS c {u} :=
              hy.sumS_mono c (Finset.singleton_subset_iff.2 (Finset.mem_insert_self u {v}))
                (by have := Finset.card_le_two (a := u) (b := v); omega)
            have h2 : y.sumS c {u} ≤ y.sumSC {u} :=
              Finset.single_le_sum (fun c' _ ↦
                Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c' {u}) (Finset.mem_univ c)
            linarith [hy.vertex_one u]
          have herr_nn := pairErrColorWeighted_nonneg hk1 hkr hy c u v
          exact mul_nonneg hΔ_pos.le (by linarith)
        have hB_nn : 0 ≤ B := by positivity
        have hmean : (∑ i : Fin M, ∑ q : Finset V × L, (μ q).toReal * sc i q) ≤ μ_uv := by
          have h1 : ∀ i : Fin M, (∑ q : Finset V × L, (μ q).toReal * sc i q) ≤
              (1 - y.sumS c {u, v}) / y.emptyTotal +
                pairErrColorWeighted hk1 hkr hy c u v / y.emptyTotal := fun _ ↦ by
            rw [← pmfExpect_eq_sum]
            exact sampleSingleCluster_prob_sep_color_le hk1 hkr hy c u v
          have hsum_le : (∑ i : Fin M, ∑ q : Finset V × L, (μ q).toReal * sc i q) ≤
              (M : ℝ) * ((1 - y.sumS c {u, v}) / y.emptyTotal +
                pairErrColorWeighted hk1 hkr hy c u v / y.emptyTotal) := by
            calc _ ≤ ∑ _i : Fin M, ((1 - y.sumS c {u, v}) / y.emptyTotal +
                    pairErrColorWeighted hk1 hkr hy c u v / y.emptyTotal) :=
                  Finset.sum_le_sum fun i _ ↦ h1 i
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          have hrew : (M : ℝ) * ((1 - y.sumS c {u, v}) / y.emptyTotal +
                pairErrColorWeighted hk1 hkr hy c u v / y.emptyTotal) = A := by
            dsimp only [A, Δ]; ring
          linarith
        have hset : {ω : Fin M → Finset V × L |
              (1 + ε₁) * Δ * (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy c u v) +
                ε₁ * Δ * E2 / n ^ 2 ≤
              ((rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ)} =
            {ω | (1 + ε₁) * μ_uv ≤ ∑ i : Fin M, sc i (ω i)} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          have hlhs : (1 + ε₁) * μ_uv =
              (1 + ε₁) * Δ * (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy c u v) +
                ε₁ * Δ * E2 / n ^ 2 := by
            dsimp only [μ_uv, A, B]
            have h1p : (1 + ε₁ : ℝ) ≠ 0 := by linarith
            field_simp [h1p]
          have hrhs : ((rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ) =
              ∑ i : Fin M, sc i (ω i) := by
            have hfilt : rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c) =
                Finset.univ.filter fun i : Fin M ↦ u ∈ (ω i).1 ∧ ¬(v ∈ (ω i).1 ∧ (ω i).2 = c) := by
              ext i
              simp only [rawOcc, rawOccColor, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
                Finset.mem_univ, true_and]
              tauto
            rw [hfilt, card_filter_eq_sum_ite]
          rw [hlhs, hrhs]
        rw [hset]
        have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
          (fun _ : Fin M ↦ μ) sc hsc hmean hε₁_pos.le (by linarith)
        refine hch.trans ((Real.exp_le_exp.2 (neg_le_neg ?_)).trans hexp_common)
        have hB_ge : (ε₁ / 2) * Δ * E2 / n ^ 2 ≤ B := by
          dsimp only [B]
          have h12 : ε₁ / 2 ≤ ε₁ / (1 + ε₁) :=
            div_le_div_of_nonneg_left hε₁_pos.le (by linarith) (by linarith)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hΔ_pos.le) hE2_rpos.le)
            (sq_nonneg n)
        have hμ_ge : (ε₁ / 2) * Δ * E2 / n ^ 2 ≤ μ_uv := by dsimp [μ_uv]; linarith
        have hmul := mul_le_mul_of_nonneg_left hμ_ge (sq_nonneg ε₁)
        have hrew : ε₁ ^ 2 * ((ε₁ / 2) * Δ * E2 / n ^ 2) / 3 = ε₁ ^ 3 * Δ * E2 / (6 * n ^ 2) := by
          ring
        linarith
      | neg =>
        dsimp only
        let sc : Fin M → Finset V × L → ℝ := fun _ q ↦ if u ∈ q.1 ∧ v ∈ q.1 then 1 else 0
        have hsc : ∀ (i : Fin M) (q : Finset V × L), q ∈ μ.support → sc i q ∈ Set.Icc (0 : ℝ) 1 :=
          fun _ q _ ↦ by dsimp [sc]; split_ifs <;> norm_num
        let A : ℝ := Δ * (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy u v)
        let B : ℝ := (ε₁ / (1 + ε₁)) * Δ * E2 / n ^ 2
        let μ_uv : ℝ := A + B
        have hA_nn : 0 ≤ A := by
          have h1 : 0 ≤ y.sumSC {u, v} := Finset.sum_nonneg fun c' _ ↦
            Finset.sum_nonneg fun s' _ ↦ hy.nonneg s' c' {u, v}
          have h2 : 0 ≤ pairErrTotal hk1 hkr hy u v := by
            rw [pairErrTotal_eq]
            exact div_nonneg (Finset.sum_nonneg fun c' _ ↦
              pairErrColorWeighted_nonneg hk1 hkr hy c' u v) hy0.le
          exact mul_nonneg hΔ_pos.le (add_nonneg h1 (mul_nonneg hy0.le h2))
        have hmean : (∑ i : Fin M, ∑ q : Finset V × L, (μ q).toReal * sc i q) ≤ μ_uv := by
          have h1 : ∀ i : Fin M, (∑ q : Finset V × L, (μ q).toReal * sc i q) ≤
              y.sumSC {u, v} / y.emptyTotal + pairErrTotal hk1 hkr hy u v := fun _ ↦ by
            rw [← pmfExpect_eq_sum]
            exact sampleSingleCluster_prob_pair_le hk1 hkr hy u v
          have hsum_le : (∑ i : Fin M, ∑ q : Finset V × L, (μ q).toReal * sc i q) ≤
              (M : ℝ) * (y.sumSC {u, v} / y.emptyTotal + pairErrTotal hk1 hkr hy u v) := by
            calc _ ≤ ∑ _i : Fin M, (y.sumSC {u, v} / y.emptyTotal + pairErrTotal hk1 hkr hy u v) :=
                  Finset.sum_le_sum fun i _ ↦ h1 i
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          have hrew : (M : ℝ) *
                (y.sumSC {u, v} / y.emptyTotal + pairErrTotal hk1 hkr hy u v) = A := by
            dsimp only [A, Δ]
            field_simp [hy0.ne']
          have hB_nn : 0 ≤ B := by positivity
          linarith
        have hset : {ω : Fin M → Finset V × L |
              (1 + ε₁) * Δ * (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy u v) +
                ε₁ * Δ * E2 / n ^ 2 ≤
              ((rawOcc ω u ∩ rawOcc ω v).card : ℝ)} =
            {ω | (1 + ε₁) * μ_uv ≤ ∑ i : Fin M, sc i (ω i)} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          have hlhs : (1 + ε₁) * μ_uv =
              (1 + ε₁) * Δ * (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy u v) +
                ε₁ * Δ * E2 / n ^ 2 := by
            dsimp only [μ_uv, A, B]
            have h1p : (1 + ε₁ : ℝ) ≠ 0 := by linarith
            field_simp [h1p]
          have hrhs : ((rawOcc ω u ∩ rawOcc ω v).card : ℝ) = ∑ i : Fin M, sc i (ω i) := by
            have hfilt : rawOcc ω u ∩ rawOcc ω v =
                Finset.univ.filter fun i : Fin M ↦ u ∈ (ω i).1 ∧ v ∈ (ω i).1 := by
              ext i; simp only [rawOcc, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
                true_and]
            rw [hfilt, card_filter_eq_sum_ite]
          rw [hlhs, hrhs]
        rw [hset]
        have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
          (fun _ : Fin M ↦ μ) sc hsc hmean hε₁_pos.le (by linarith)
        refine hch.trans ((Real.exp_le_exp.2 (neg_le_neg ?_)).trans hexp_common)
        have hB_ge : (ε₁ / 2) * Δ * E2 / n ^ 2 ≤ B := by
          dsimp only [B]
          have h12 : ε₁ / 2 ≤ ε₁ / (1 + ε₁) :=
            div_le_div_of_nonneg_left hε₁_pos.le (by linarith) (by linarith)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hΔ_pos.le) hE2_rpos.le)
            (sq_nonneg n)
        have hμ_ge : (ε₁ / 2) * Δ * E2 / n ^ 2 ≤ μ_uv := by dsimp [μ_uv]; linarith
        have hmul := mul_le_mul_of_nonneg_left hμ_ge (sq_nonneg ε₁)
        have hrew : ε₁ ^ 2 * ((ε₁ / 2) * Δ * E2 / n ^ 2) / 3 = ε₁ ^ 3 * Δ * E2 / (6 * n ^ 2) := by
          ring
        linarith
    · rw [dite_eq_right huv, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  -- Combine all bad events by union bound (`(n + n²) / (2 n³ + 1) ≤ 1 / n`).
  let BadAll : Set (Fin M → Finset V × L) :=
    (⋃ u ∈ (Finset.univ : Finset V), Bad₁ u) ∪ (⋃ p ∈ (Finset.univ : Finset (V × V)), Bad₂ p)
  let Good : Set (Fin M → Finset V × L) :=
    {ω | (∀ u : V, (1 - ε₁) * Δ < ((rawOcc ω u).card : ℝ)) ∧
      (∀ u v : V, ∀ c : L, u ≠ v → φ.edge u v = CCCLabel.color c →
        ((rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ) <
          (1 + ε₁) * Δ * (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy c u v) +
            ε₁ * Δ * E2 / n ^ 2) ∧
      (∀ u v : V, u ≠ v → φ.edge u v = CCCLabel.neg →
        ((rawOcc ω u ∩ rawOcc ω v).card : ℝ) <
          (1 + ε₁) * Δ * (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy u v) +
            ε₁ * Δ * E2 / n ^ 2)}
  have hcompl_sub : BadAllᶜ ⊆ Good := by
    intro ω hω
    simp only [BadAll, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    refine ⟨fun u ↦ not_le.1 (hω.1 u (Finset.mem_univ u)),
      fun u v c huv hedge ↦ ?_, fun u v huv hedge ↦ ?_⟩
    · have hnot := hω.2 (u, v) (Finset.mem_univ (u, v))
      dsimp only [Bad₂] at hnot
      rw [dite_eq_left huv, hedge] at hnot
      exact not_le.1 hnot
    · have hnot := hω.2 (u, v) (Finset.mem_univ (u, v))
      dsimp only [Bad₂] at hnot
      rw [dite_eq_left huv, hedge] at hnot
      exact not_le.1 hnot
  have hBadAll_le : (P_pool.toOuterMeasure BadAll).toReal ≤ 1 / n := by
    have hu : (P_pool.toOuterMeasure BadAll).toReal ≤
        (P_pool.toOuterMeasure (⋃ u ∈ (Finset.univ : Finset V), Bad₁ u)).toReal +
        (P_pool.toOuterMeasure (⋃ p ∈ (Finset.univ : Finset (V × V)), Bad₂ p)).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
    have h1 : (P_pool.toOuterMeasure (⋃ u ∈ (Finset.univ : Finset V), Bad₁ u)).toReal ≤
        n * (1 / (2 * n ^ 3 + 1)) := by
      refine (toOuterMeasure_biUnion_toReal_le P_pool Finset.univ Bad₁).trans ?_
      calc ∑ u : V, (P_pool.toOuterMeasure (Bad₁ u)).toReal
          ≤ ∑ _u : V, (1 / (2 * n ^ 3 + 1)) := Finset.sum_le_sum fun u _ ↦ hBad₁_le u
        _ = n * (1 / (2 * n ^ 3 + 1)) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h2 : (P_pool.toOuterMeasure (⋃ p ∈ (Finset.univ : Finset (V × V)), Bad₂ p)).toReal ≤
        n ^ 2 * (1 / (2 * n ^ 3 + 1)) := by
      refine (toOuterMeasure_biUnion_toReal_le P_pool Finset.univ Bad₂).trans ?_
      calc ∑ p : V × V, (P_pool.toOuterMeasure (Bad₂ p)).toReal
          ≤ ∑ _p : V × V, (1 / (2 * n ^ 3 + 1)) := Finset.sum_le_sum fun p _ ↦ hBad₂_le p
        _ = n ^ 2 * (1 / (2 * n ^ 3 + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
              Nat.cast_mul, sq]
    have hcomb : n * (1 / (2 * n ^ 3 + 1)) + n ^ 2 * (1 / (2 * n ^ 3 + 1)) ≤ 1 / n := by
      have hpos : (0 : ℝ) < 2 * n ^ 3 + 1 := by positivity
      rw [← add_mul, mul_one_div, div_le_div_iff₀ hpos hn_pos]
      nlinarith
    linarith
  have hGood_ge : 1 - (P_pool.toOuterMeasure BadAll).toReal ≤
      (P_pool.toOuterMeasure Good).toReal := by
    have hcompl_eq := toOuterMeasure_toReal_add_compl P_pool BadAll
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := P_pool.toOuterMeasure) hcompl_sub)
    linarith
  change 1 - 1 / n ≤ (P_pool.toOuterMeasure Good).toReal
  linarith

/-- **Theorem `thm:solution`** (`main.tex:268-271, 1048-1062`): for every finite CCC instance `φ`
with nonempty finite color set `L` and every `ε_req > 0`, there exists a feasible Chromatic
Cluster LP solution `z` with `z.obj φ ≤ (1 + ε_req) * opt(φ)`. -/
theorem exists_near_optimal_clusterLP [Nonempty L] (φ : CCCInstance V L)
    {ε_req : ℝ} (hε_req : 0 < ε_req) :
    ∃ z : ClusterLPSol V L,
      ClusterLPSol.Feasible z ∧ z.obj φ ≤ (1 + ε_req) * (opt φ : ℝ) := by
  obtain ⟨c₀⟩ := ‹Nonempty L›
  -- Handle trivial `|V| ≤ 1` directly using an optimal integral clustering.
  by_cases hn2 : 2 ≤ Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    let ε : ℝ := min (1 / 10) (ε_req / 20000)
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε10 : ε ≤ 1 / 10 := min_le_left _ _
    have hε_scaled : 20000 * ε ≤ ε_req := by
      have h := min_le_right (1 / 10 : ℝ) (ε_req / 20000)
      linarith
    -- Step 1: Preclustering (Theorem `thm:preclustering`).
    obtain ⟨Φp, Φ₁star, _, hle1, hobj1, hadm1, hE2_le⟩ :=
      exists_preclustering φ hε0 (by linarith)
    -- If `|Ẽ²| = 0`, `Φ₁*` itself already achieves `obj(Φ₁*) ≤ (1 + ε_req) * opt(φ)`.
    by_cases hE2_pos : 0 < (admissibleEdges φ Φp ε).card
    · -- Step 2: Algorithm 6 (`conceptualSplit2`) + optimal BSCLP solution.
      let ε₁ : ℝ := ε ^ 3
      have hε₁_pos : 0 < ε₁ := pow_pos hε0 3
      have hε₁_le : ε₁ ≤ 1 / 1000 := by
        have h1 : ε ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hε0.le hε10 3
        linarith [show (1 / 10 : ℝ) ^ 3 = 1 / 1000 by norm_num]
      set Φ₂ := conceptualSplit2 φ Φp ε ε₁ Φ₁star
      rcases conceptualSplit2_properties φ Φp hε₁_pos.le Φ₁star hle1 with
        ⟨h12_le, h2p_le, _, hcost12⟩
      have hadm2 : ∀ u v c, Φ₂.val u v = CCCLabel.color c → v ∉ Φp.clusterOf u →
          isAdmissibleEdge φ Φp ε u v := by
        intro u v c hval hv
        have huv : u ≠ v := fun heq ↦ by subst heq; simp at hval
        have hle_uv := (ChromaticClustering.le_iff Φ₁star Φ₂).1 h12_le u v
        rw [hval, CCCLabel.le_color_iff] at hle_uv
        exact hadm1 u v c (hle_uv.resolve_left (Φ₁star.val_ne_diag huv)) hv
      have hgap2 : ∀ u : V, Φ₂.clusterOf u = Φp.clusterOf u ∨
          ((Φp.clusterOf u).card : ℝ) +
            ε₁ * ((admissibleN2 φ Φp ε u \ Φp.clusterOf u).card : ℝ) <
          ((Φ₂.clusterOf u).card : ℝ) :=
        fun u ↦ conceptualSplit2_size_gap φ Φp Φ₁star hε₁_pos.le hle1 u
      let k : ℕ := Nat.ceil (Real.log 2 / (2 * ε₁ ^ 4)) + 1
      let r : ℕ := k + 3
      have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
      have hkr : k + 3 ≤ r := le_rfl
      have hk_err : Real.sqrt (Real.log 2 / (2 * (k : ℝ))) ≤ ε₁ ^ 2 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hlog_le : Real.log 2 / (2 * ε₁ ^ 4) ≤ (k : ℝ) := by
          have hc := Nat.le_ceil (Real.log 2 / (2 * ε₁ ^ 4))
          have hkcast : (k : ℝ) = (Nat.ceil (Real.log 2 / (2 * ε₁ ^ 4)) : ℝ) + 1 := by simp [k]
          linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
        have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
        rw [div_le_iff₀ h2k_pos]
        have h2e_pos : (0 : ℝ) < 2 * ε₁ ^ 4 := by positivity
        have hmul := (div_le_iff₀ h2e_pos).1 hlog_le
        have hsq : (ε₁ ^ 2) ^ 2 * (2 * (k : ℝ)) = (k : ℝ) * (2 * ε₁ ^ 4) := by ring
        linarith
      obtain ⟨y, hy_feas, _, hy_obj⟩ :=
        exists_optimal_bsclp φ Φp Φ₂ (by omega : 2 ≤ r) h2p_le hadm2 hgap2
      -- Step 3: Chernoff concentration gives a good sample pool `ω`.
      obtain ⟨M, hM1, hceil_slack, hgood_prob⟩ :=
        chernoff_good_sample_pool hε0 hε10 hn2 hE2_pos hk1 hkr hy_feas
      let n : ℝ := (Fintype.card V : ℝ)
      let E2 : ℝ := ((admissibleEdges φ Φp ε).card : ℝ)
      let Δ : ℝ := (M : ℝ) / y.emptyTotal
      have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn2
      have h1m_pos : (0 : ℝ) < 1 - 1 / n := by
        have h1 : 1 / n ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2
        linarith
      have hprob_pos := lt_of_lt_of_le h1m_pos hgood_prob
      obtain ⟨ω, hω, _⟩ := (toOuterMeasure_toReal_pos_iff _ _).1 hprob_pos
      rcases hω with ⟨hω1, hω2, hω3⟩
      -- Step 4: Algorithm 8 truncation with `K = ⌈(1 - ε) Δ⌉`.
      let K : ℕ := Nat.ceil ((1 - ε) * Δ)
      have hy0 : 0 < y.emptyTotal :=
        lt_of_lt_of_le zero_lt_one (one_le_emptyTotal (by omega) hy_feas)
      have hΔ_pos : 0 < Δ := div_pos (Nat.cast_pos.2 (by omega)) hy0
      have hK_ge : (1 - ε) * Δ ≤ (K : ℝ) := Nat.le_ceil _
      have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by nlinarith) hK_ge
      have hK1 : 1 ≤ K := Nat.cast_pos.1 hK_pos
      have hcov : ∀ u : V, K ≤ (rawOcc ω u).card := by
        intro u
        have hlt1 : (K : ℝ) < (1 - ε) * Δ + 1 := Nat.ceil_lt_add_one (by nlinarith)
        have hlt2 := hω1 u
        exact_mod_cast (lt_trans hlt1 (lt_of_le_of_lt hceil_slack hlt2)).le
      let z := clusterLPSolOfSamples K ω
      refine ⟨z, clusterLPSolOfSamples_feasible hK1 ω hcov, ?_⟩
      -- Step 5: Bound `z.obj φ` edge-by-edge via `hω2`, `hω3`, and Claim 21.
      have hedge_bound : ∀ u v : V,
          lpEdgeCost φ z.xe u v ≤
            ((1 + ε₁) / (1 - ε)) *
              (if u = v then 0
               else match φ.edge u v with
                | CCCLabel.color c => 1 - y.sumS c {u, v}
                | CCCLabel.neg => y.sumSC {u, v}
                | CCCLabel.diag => 0) +
            ((1 + ε₁) / (1 - ε)) * (y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v) +
            (ε₁ / (1 - ε)) * (E2 / n ^ 2) := by
        intro u v
        have h1mε_pos : 0 < 1 - ε := by linarith only [hε10]
        have hdiv_le : ∀ {X : ℝ}, 0 ≤ X → X / (K : ℝ) ≤ X / ((1 - ε) * Δ) := fun hX ↦
          div_le_div_of_nonneg_left hX (mul_pos h1mε_pos hΔ_pos) hK_ge
        have herr_tot_nn : 0 ≤ y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v := by
          rw [pairErrTotal_eq]
          rw [mul_div_cancel₀ _ hy0.ne']
          exact Finset.sum_nonneg fun c' _ ↦
            pairErrColorWeighted_nonneg hk1 hkr hy_feas c' u v
        by_cases huv : u = v
        · subst huv
          rw [lpEdgeCost_self, ite_eq_left rfl, mul_zero, zero_add]
          positivity
        · rw [ite_eq_right huv]
          cases hedge : φ.edge u v with
          | diag => exact absurd hedge (φ.edge_ne_diag huv)
          | color c =>
            dsimp only
            rw [lpEdgeCost_of_color hedge]
            have hxe := clusterLPSolOfSamples_xe_le hK1 ω hcov u v c
            have hmax_le :
                max ((rawOcc ω u \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ)
                    ((rawOcc ω v \ (rawOccColor ω u c ∩ rawOccColor ω v c)).card : ℝ) ≤
                (1 + ε₁) * Δ *
                  (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy_feas c u v) +
                  ε₁ * Δ * E2 / n ^ 2 := by
              refine max_le (hω2 u v c huv hedge).le ?_
              have hsym := (hω2 v u c (Ne.symm huv) (by rw [φ.symm, hedge])).le
              have hGcomm : rawOccColor ω v c ∩ rawOccColor ω u c =
                  rawOccColor ω u c ∩ rawOccColor ω v c := Finset.inter_comm _ _
              have hpair_comm : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
              rw [hGcomm, hpair_comm, pairErrColorWeighted_symm hk1 hkr hy_feas c v u] at hsym
              exact hsym
            have h1 : z.xe u v c ≤
                ((1 + ε₁) * Δ *
                    (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy_feas c u v) +
                  ε₁ * Δ * E2 / n ^ 2) / (K : ℝ) :=
              hxe.trans (div_le_div_of_nonneg_right hmax_le hK_pos.le)
            have hnum_nn : 0 ≤ (1 + ε₁) * Δ *
                (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy_feas c u v) +
                ε₁ * Δ * E2 / n ^ 2 :=
              le_trans (le_max_of_le_left (Nat.cast_nonneg _)) hmax_le
            have h2 := h1.trans (hdiv_le hnum_nn)
            have h3 : ((1 + ε₁) * Δ *
                  (1 - y.sumS c {u, v} + pairErrColorWeighted hk1 hkr hy_feas c u v) +
                  ε₁ * Δ * E2 / n ^ 2) / ((1 - ε) * Δ) =
                ((1 + ε₁) / (1 - ε)) * (1 - y.sumS c {u, v}) +
                ((1 + ε₁) / (1 - ε)) * pairErrColorWeighted hk1 hkr hy_feas c u v +
                (ε₁ / (1 - ε)) * (E2 / n ^ 2) := by
              field_simp [hΔ_pos.ne', h1mε_pos.ne']
            have herr_c_le : pairErrColorWeighted hk1 hkr hy_feas c u v ≤
                y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v := by
              rw [pairErrTotal_eq]
              rw [mul_div_cancel₀ _ hy0.ne']
              exact Finset.single_le_sum (fun c' _ ↦
                pairErrColorWeighted_nonneg hk1 hkr hy_feas c' u v) (Finset.mem_univ c)
            have hfac_nn : 0 ≤ (1 + ε₁) / (1 - ε) := by positivity
            have h4 := mul_le_mul_of_nonneg_left herr_c_le hfac_nn
            linarith only [h2, h3, h4]
          | neg =>
            dsimp only
            rw [lpEdgeCost_of_neg hedge]
            have hneg := clusterLPSolOfSamples_sum_one_sub_xe_le (K := K) ω u v
            have h1 : (∑ c : L, (1 - z.xe u v c)) ≤
                ((1 + ε₁) * Δ *
                    (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v) +
                  ε₁ * Δ * E2 / n ^ 2) / (K : ℝ) :=
              hneg.trans (div_le_div_of_nonneg_right (hω3 u v huv hedge).le hK_pos.le)
            have hnum_nn : 0 ≤ (1 + ε₁) * Δ *
                (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v) +
                ε₁ * Δ * E2 / n ^ 2 :=
              le_trans (Nat.cast_nonneg _) (hω3 u v huv hedge).le
            have h2 := h1.trans (hdiv_le hnum_nn)
            have h3 : ((1 + ε₁) * Δ *
                  (y.sumSC {u, v} + y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v) +
                  ε₁ * Δ * E2 / n ^ 2) / ((1 - ε) * Δ) =
                ((1 + ε₁) / (1 - ε)) * y.sumSC {u, v} +
                ((1 + ε₁) / (1 - ε)) * (y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v) +
                (ε₁ / (1 - ε)) * (E2 / n ^ 2) := by
              field_simp [hΔ_pos.ne', h1mε_pos.ne']
            linarith only [h2, h3]
      -- Sum `hedge_bound` over all `(u, v) : V × V` and multiply by `1 / 2`.
      have hz_obj_le : z.obj φ ≤
          ((1 + ε₁) / (1 - ε)) * bsclpObj φ y +
          ((1 + ε₁) / (1 - ε)) * (ε₁ * E2) +
          (1 / 2) * (ε₁ / (1 - ε)) * E2 := by
        rw [ClusterLPSol.obj_eq_standardLPObj, standardLPObj_eq_half_sum]
        have hxe_eq : z.toStandardLPSol.xe = z.xe := by
          funext u v c; exact ClusterLPSol.toStandardLPSol_xe z u v c
        rw [hxe_eq]
        have hsum_edge : (∑ u : V, ∑ v : V, lpEdgeCost φ z.xe u v) ≤
            ((1 + ε₁) / (1 - ε)) * (2 * bsclpObj φ y) +
            ((1 + ε₁) / (1 - ε)) * (2 * ε₁ * E2) +
            (ε₁ / (1 - ε)) * E2 := by
          calc (∑ u : V, ∑ v : V, lpEdgeCost φ z.xe u v)
              ≤ ∑ u : V, ∑ v : V,
                  (((1 + ε₁) / (1 - ε)) *
                    (if u = v then 0
                     else match φ.edge u v with
                      | CCCLabel.color c => 1 - y.sumS c {u, v}
                      | CCCLabel.neg => y.sumSC {u, v}
                      | CCCLabel.diag => 0) +
                  ((1 + ε₁) / (1 - ε)) * (y.emptyTotal * pairErrTotal hk1 hkr hy_feas u v) +
                  (ε₁ / (1 - ε)) * (E2 / n ^ 2)) :=
                Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hedge_bound u v
            _ = ((1 + ε₁) / (1 - ε)) * (2 * bsclpObj φ y) +
                ((1 + ε₁) / (1 - ε)) * (y.emptyTotal * ∑ u : V, ∑ v : V,
                  pairErrTotal hk1 hkr hy_feas u v) +
                (ε₁ / (1 - ε)) * E2 := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                congr 1
                · congr 1
                  · congr 1
                    rw [bsclpObj_eq, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
                    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
                      by_cases huv : u = v
                      · simp [huv]
                      · simp only [huv, ↓reduceIte]
                        cases φ.edge u v <;> rfl
                · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
                  have hn_ne : n ≠ 0 := by positivity
                  change (ε₁ / (1 - ε)) * (n * (n * (E2 / n ^ 2))) = (ε₁ / (1 - ε)) * E2
                  field_simp [hn_ne]
            _ ≤ ((1 + ε₁) / (1 - ε)) * (2 * bsclpObj φ y) +
                ((1 + ε₁) / (1 - ε)) * (2 * ε₁ * E2) +
                (ε₁ / (1 - ε)) * E2 := by
                have hfac_nn : 0 ≤ (1 + ε₁) / (1 - ε) := by
                  have : 0 < 1 - ε := by linarith only [hε10]
                  positivity
                have herr_le := emptyTotal_mul_sum_pairErrTotal_le hε₁_pos hk1 hkr hk_err hy_feas
                have hmul := mul_le_mul_of_nonneg_left herr_le hfac_nn
                linarith only [hmul]
        linarith only [hsum_edge]
      -- Assemble all constants into `(1 + 20000 * ε) * opt φ ≤ (1 + ε_req) * opt φ`.
      have hopt_nn : (0 : ℝ) ≤ (opt φ : ℝ) := Nat.cast_nonneg _
      have hε₁_E2 : ε₁ * E2 ≤ 3606 * ε * (opt φ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hE2_le hε₁_pos.le
        have hrew : ε₁ * ((3606 / ε ^ 2) * (opt φ : ℝ)) = 3606 * ε * (opt φ : ℝ) := by
          dsimp only [ε₁]; field_simp [hε0.ne']
        linarith only [hmul, hrew]
      have h1m4 : 1 / (1 - 4 * ε) ≤ 1 + 7 * ε := by
        rw [div_le_iff₀ (by linarith only [hε10])]
        nlinarith only [hε0, hε10]
      have hratio : (1 + ε₁) / (1 - ε) ≤ 1 + 2 * ε := by
        rw [div_le_iff₀ (by linarith only [hε10])]
        have h1 : ε₁ ≤ ε / 100 := by
          have : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε0, hε10]
          have : ε₁ = ε * ε ^ 2 := by dsimp [ε₁]; ring
          nlinarith only [this, hε0, ‹ε ^ 2 ≤ 1 / 100›]
        nlinarith only [h1, hε0, hε10]
      have hy_opt : bsclpObj φ y ≤ (1 + 7219 * ε) * (opt φ : ℝ) := by
        have hobj1' : (obj φ Φ₁star : ℝ) ≤ (1 + 7 * ε) * (opt φ : ℝ) :=
          hobj1.trans (mul_le_mul_of_nonneg_right h1m4 hopt_nn)
        linarith only [hy_obj, hcost12, hobj1', hε₁_E2]
      have hinv1mε : 1 / (1 - ε) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [hε10])]; linarith only [hε10]
      have hterm1 : ((1 + ε₁) / (1 - ε)) * bsclpObj φ y ≤
          (1 + 2 * ε) * ((1 + 7219 * ε) * (opt φ : ℝ)) := by
        have hy_nn : 0 ≤ bsclpObj φ y := by
          have hsum_nn : (0 : ℝ) ≤ ∑ u : V, ∑ v : V,
              if u = v then (0 : ℝ)
              else match φ.edge u v with
                | CCCLabel.color c => 1 - y.sumS c {u, v}
                | CCCLabel.neg => y.sumSC {u, v}
                | CCCLabel.diag => 0 := by
            refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
            by_cases huv : u = v
            · simp [huv]
            · rw [ite_eq_right huv]
              cases φ.edge u v with
              | diag => exact le_rfl
              | color c =>
                have h1 : y.sumS c {u, v} ≤ y.sumS c {u} :=
                  hy_feas.sumS_mono c
                    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self u {v}))
                    (by have := Finset.card_le_two (a := u) (b := v); omega)
                have h2 : y.sumS c {u} ≤ y.sumSC {u} :=
                  Finset.single_le_sum (fun c' _ ↦
                    Finset.sum_nonneg fun s' _ ↦ hy_feas.nonneg s' c' {u}) (Finset.mem_univ c)
                linarith only [h1, h2, hy_feas.vertex_one u]
              | neg =>
                exact Finset.sum_nonneg fun c' _ ↦
                  Finset.sum_nonneg fun s' _ ↦ hy_feas.nonneg s' c' {u, v}
          rw [bsclpObj_eq]
          exact mul_nonneg (by norm_num) hsum_nn
        exact mul_le_mul hratio hy_opt hy_nn (by positivity)
      have hterm2 : ((1 + ε₁) / (1 - ε)) * (ε₁ * E2) ≤
          (1 + 2 * ε) * (3606 * ε * (opt φ : ℝ)) :=
        mul_le_mul hratio hε₁_E2 (by positivity) (by positivity)
      have hterm3 : (1 / 2) * (ε₁ / (1 - ε)) * E2 ≤ 3606 * ε * (opt φ : ℝ) := by
        have hrew : (1 / 2) * (ε₁ / (1 - ε)) * E2 =
            ((1 / 2) * (1 / (1 - ε))) * (ε₁ * E2) := by ring
        rw [hrew]
        have hfac : (1 / 2) * (1 / (1 - ε)) ≤ 1 := by linarith only [hinv1mε]
        have hnn : 0 ≤ ε₁ * E2 := mul_nonneg hε₁_pos.le (Nat.cast_nonneg _)
        nlinarith only [hfac, hnn, hε₁_E2]
      have hfinal_c : (1 + 2 * ε) * (1 + 7219 * ε) + (1 + 2 * ε) * (3606 * ε) + 3606 * ε ≤
          1 + 20000 * ε := by
        nlinarith only [hε0, hε10]
      have hfinal : z.obj φ ≤ (1 + 20000 * ε) * (opt φ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hfinal_c hopt_nn
        linarith only [hz_obj_le, hterm1, hterm2, hterm3, hmul]
      exact hfinal.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_scaled]) hopt_nn)
    · -- `|Ẽ²| = 0`: return `ClusterLPSol.ofClustering c₀ Φ₁*`.
      refine ⟨ClusterLPSol.ofClustering c₀ Φ₁star,
        ClusterLPSol.ofClustering_feasible c₀ Φ₁star, ?_⟩
      rw [ClusterLPSol.ofClustering_obj]
      have h1m4 : 1 / (1 - 4 * ε) ≤ 1 + 7 * ε := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hopt_nn : (0 : ℝ) ≤ (opt φ : ℝ) := Nat.cast_nonneg _
      calc (obj φ Φ₁star : ℝ) ≤ (1 / (1 - 4 * ε)) * (opt φ : ℝ) := hobj1
        _ ≤ (1 + 7 * ε) * (opt φ : ℝ) := mul_le_mul_of_nonneg_right h1m4 hopt_nn
        _ ≤ (1 + ε_req) * (opt φ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hopt_nn
  · -- Trivial `|V| ≤ 1`: return `ClusterLPSol.ofClustering c₀ Φopt`.
    obtain ⟨Φopt, hopt⟩ := exists_isOptimal φ
    refine ⟨ClusterLPSol.ofClustering c₀ Φopt,
      ClusterLPSol.ofClustering_feasible c₀ Φopt, ?_⟩
    rw [ClusterLPSol.ofClustering_obj, hopt.obj_eq_opt]
    have hopt_nn : (0 : ℝ) ≤ (opt φ : ℝ) := Nat.cast_nonneg _
    nlinarith

end ChernoffAndSolution

end Papers.arxiv_2507_15417
