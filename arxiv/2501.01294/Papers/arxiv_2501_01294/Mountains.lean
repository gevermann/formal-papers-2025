module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.MountainWeights
public import Papers.arxiv_2501_01294.UpperBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01294.AlphaFive
import Papers.arxiv_2501_01294.Inequalities
import Papers.arxiv_2501_01294.Katona

/-!
# Conglomerate Intersection, Averaging, Theorem 5.1, and Main Theorem 1.1

Formalization of the remaining Section 5 results (`\label{cl:conglointersection}`, and Theorem 5.1
`\label{thm:meta}`), together with the deduction of Theorem 1.1, a joint
non-vacuity and sharpness witness on `truncatedPowerComplex`, and a compiling discrepancy witness
and sharp repair for Case 2 of the `d ≥ 5` peeled-mountain degree estimate (`main.tex`, lines
2115–2120) from Christian Reiher and Bjarne Schülke (*Minimum degree in simplicial complexes*,
`arXiv:2501.01294v1`).

## Main declarations

- `Papers.arxiv_2501_01294.IsMountainTupleMinimal`: cross-tuple minimality of `#(𝔅 0).edges`
  among valid mountain tuples `(V, 𝔅', f')` violating the target average `(2 ^ (d + 1) - m) /
  (d + 1)`.
- `Papers.arxiv_2501_01294.IsConglomerate.card_inter_le_one`: any two distinct conglomerates in a
  minimal counterexample intersect in at most one vertex.
- `Papers.arxiv_2501_01294.conglomerates`, `Papers.arxiv_2501_01294.conglomerateCount`: the
  finite collection of `(d, m)`-conglomerates and the conglomerate multiplicity `λ(x)`.
- `Papers.arxiv_2501_01294.mountainVertexWeight_ge_of_two_le_conglomerateCount`: surplus bound
  for vertices belonging to `λ(x) ≥ 2` conglomerates.
- `Papers.arxiv_2501_01294.sum_mountainVertexWeight_div_conglomerateCount_ge`: normalized
  conglomerate weight lower bound.
- `Papers.arxiv_2501_01294.mountain_bound`: Theorem 5.1.
- `Papers.arxiv_2501_01294.isMountainTupleValid_truncatedPowerComplex`: joint non-vacuity and
  equality witness for `mountain_bound` on `truncatedPowerComplex d m`.
- `Papers.arxiv_2501_01294.alpha_two_pow_sub_eq`: Theorem 1.1,
  `α(2 ^ d - m) = (2 ^ (d + 1) - m) / (d + 1)` for all integers `1 ≤ m ≤ d`.
- `Papers.arxiv_2501_01294.singleton_mem_q3_and_card_lt_three`,
  `Papers.arxiv_2501_01294.peeling_case_two_counterexample`,
  `Papers.arxiv_2501_01294.peeling_case_two_repair`: discrepancy witness and sharp repair for
  lines 2115–2120 of `main.tex`.

## Formalization Notes

- In `main.tex` (Section 5, Case 2 of the unnumbered peeling claim
  preceding Claim 5.10, lines 2115–2120), the partition of `𝒬 = {L : x ∈ L ⊆ K and L ∉ 𝔅₁}`
  places `{x}` into `𝒬₃ = {L ∈ 𝒬 : A ⊈ L}`, so `{x} ∈ 𝒬₃` has cardinality `1` rather than `≥ 3`
  and `L ↦ L ∪ A` maps `{x}` to `A ∉ 𝒬₁` (`peeling_case_two_counterexample` gives a 10-vertex
  two-conglomerate witness satisfying all standing Section 5 and local peeling assumptions, with
  `#𝒬₃ = 2 > 1 = ε`). Restricting `L ↦ L ∪ A` to `𝒬₃ \ {{x}}` yields the sharp repair
  `#(𝒬₃ \ {{x}}) ≤ ε` (`peeling_case_two_repair`), preserving `δ - ε ≤ m` and the claim.
-/

public section

namespace Papers.arxiv_2501_01294

open Finset

/-- Minimality of `#(𝔅 0).edges` among valid mountain tuples on `(d, m, V)` (allowing arbitrary
tuple length `t'`): any valid mountain tuple `(𝔅', f')` on `V` with strictly fewer primary edges
satisfies `((2 ^ (d + 1) - m) / (d + 1)) * #V ≤ mountainObjective V 𝔅' f'`. -/
def IsMountainTupleMinimal {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α)
    {t : ℕ} [NeZero t] (𝔅 : Fin t → Mountain α) : Prop :=
  ∀ {t' : ℕ} [NeZero t'] (𝔅' : Fin t' → Mountain α) (f' : α → ℕ),
    #(𝔅' 0).edges < #(𝔅 0).edges → IsMountainTupleValid d m V 𝔅' f' →
      ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ) ≤ mountainObjective V 𝔅' f'

/-- Definitional unfolding of `IsMountainTupleMinimal`. -/
theorem isMountainTupleMinimal_def {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α)
    {t : ℕ} [NeZero t] (𝔅 : Fin t → Mountain α) :
    IsMountainTupleMinimal d m V 𝔅 ↔
      ∀ {t' : ℕ} [NeZero t'] (𝔅' : Fin t' → Mountain α) (f' : α → ℕ),
        #(𝔅' 0).edges < #(𝔅 0).edges → IsMountainTupleValid d m V 𝔅' f' →
          ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ) ≤
            mountainObjective V 𝔅' f' := by rfl

/-- The finite set of all `(d, m)`-conglomerates in `(V, 𝔅₁)`. -/
def conglomerates {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α) (𝔅₁ : Mountain α) :
    Finset (Finset α) :=
  (V.powersetCard (d + 1)).filter
    (fun K ↦ K ⊆ V ∧ #K = d + 1 ∧ ∃ x ∈ K, #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) ≤ m)

/-- Definitional unfolding of `conglomerates`. -/
theorem conglomerates_def {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α)
    (𝔅₁ : Mountain α) :
    conglomerates d m V 𝔅₁ = (V.powersetCard (d + 1)).filter
      (fun K ↦ K ⊆ V ∧ #K = d + 1 ∧ ∃ x ∈ K, #((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges) ≤ m) :=
  by rfl

/-- Membership in `conglomerates d m V 𝔅₁` coincides with `IsConglomerate d m V 𝔅₁`. -/
@[simp]
theorem mem_conglomerates_iff {α : Type*} [DecidableEq α] {d m : ℕ} {V : Finset α}
    {𝔅₁ : Mountain α} {K : Finset α} :
    K ∈ conglomerates d m V 𝔅₁ ↔ IsConglomerate d m V 𝔅₁ K := by
  rw [conglomerates_def, mem_filter, mem_powersetCard, isConglomerate_def]
  exact ⟨fun h ↦ h.2, fun hK ↦ ⟨⟨hK.1, hK.2.1⟩, hK⟩⟩

/-- The number `λ(x)` of `(d, m)`-conglomerates in `(V, 𝔅₁)` containing `x`. -/
def conglomerateCount {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α) (𝔅₁ : Mountain α)
    (x : α) : ℕ :=
  #((conglomerates d m V 𝔅₁).filter (x ∈ ·))

/-- Definitional unfolding of `conglomerateCount`. -/
theorem conglomerateCount_def {α : Type*} [DecidableEq α] (d m : ℕ) (V : Finset α)
    (𝔅₁ : Mountain α) (x : α) :
    conglomerateCount d m V 𝔅₁ x = #((conglomerates d m V 𝔅₁).filter (x ∈ ·)) := by rfl

section MountainProof

private lemma sum_map_ite_mt {α : Type*} {t : ℕ} (φ : Mountain α → ℕ) (𝔅 : Fin t → Mountain α)
    (τ : Fin t) (B : Mountain α) :
    (∑ σ : Fin t, φ (if σ = τ then B else 𝔅 σ)) + φ (𝔅 τ) =
      φ B + ∑ σ : Fin t, φ (𝔅 σ) := by
  rw [← add_sum_erase _ _ (mem_univ τ),
    ← add_sum_erase _ (fun σ ↦ φ (𝔅 σ)) (mem_univ τ),
    show ∑ σ ∈ univ.erase τ, φ (if σ = τ then B else 𝔅 σ) =
      ∑ σ ∈ univ.erase τ, φ (𝔅 σ) from
      sum_congr rfl fun σ hσ ↦ by simp [(mem_erase.mp hσ).1]]
  simp only [↓reduceIte]; omega

private lemma sum_fin_lastCases_mt {α : Type*} {t : ℕ} [NeZero t] (φ : Mountain α → ℕ)
    (𝔅 : Fin t → Mountain α) (B₁ B_new : Mountain α) :
    (∑ σ : Fin (t + 1), φ (Fin.lastCases B_new (fun τ ↦ if τ = 0 then B₁ else 𝔅 τ) σ)) +
      φ (𝔅 0) = φ B₁ + φ B_new + ∑ τ : Fin t, φ (𝔅 τ) := by
  rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have hup := sum_map_ite_mt φ 𝔅 0 B₁; omega

private lemma three_le_max_filter_deg {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} (hvalid : IsMountainTupleValid d m V 𝔅 f)
    (hobj : mountainObjective V 𝔅 f < ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ))
    (hmin : IsMountainTupleMinimal d m V 𝔅) :
    ∀ M ∈ (𝔅 0).edges, (∀ F ∈ (𝔅 0).edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun x ↦ (𝔅 0).degree x ≤ 2 ^ d - m)) :=
  fun _ hM hmax ↦ three_le_filter_degree_le_of_minimal hvalid hobj (fun 𝔅' f' ↦ hmin 𝔅' f') hM hmax

/-- Any two distinct `(d, m)`-conglomerates in a minimal counterexample (`4 ≤ d`, `3 ≤ m ≤ d`)
intersect in at most one vertex. -/
theorem IsConglomerate.card_inter_le_one {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ} {K K' : Finset α}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) (hmin : IsMountainTupleMinimal d m V 𝔅)
    (hobj : mountainObjective V 𝔅 f < ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ))
    (hK : IsConglomerate d m V (𝔅 0) K) (hK' : IsConglomerate d m V (𝔅 0) K') (hne : K ≠ K') :
    #(K ∩ K') ≤ 1 := by
  have hmax3 := three_le_max_filter_deg hvalid hobj hmin
  have hcard0 : ∀ F ∈ (𝔅 0).edges, #F ≤ d :=
    fun _ hF ↦ (𝔅 0).card_le_of_three_le_filter_degree_le hm hmax3 hF
  rcases eq_or_lt_of_le hd with rfl | hd5
  · exact hK.card_inter_le_one_of_four hm hmd hmax3 hK' hne
  · by_contra hgt1
    obtain ⟨A, hAK, hAge, hAle, hsplit_ne⟩ :=
      exists_subset_inter_splitMountain_nonempty hd5 hm hmd hmax3 hK hK' hne (by omega)
    let 𝔅₀' := peeledMountain (𝔅 0) A
    let 𝔅_new := splitMountain (𝔅 0) A
    let 𝔅' : Fin (t + 1) → Mountain α :=
      Fin.lastCases 𝔅_new (fun τ : Fin t ↦ if τ = 0 then 𝔅₀' else 𝔅 τ)
    have h0_cast : (0 : Fin t).castSucc = (0 : Fin (t + 1)) := Fin.ext (by simp)
    have h𝔅'_zero : 𝔅' 0 = 𝔅₀' := by
      change Fin.lastCases 𝔅_new _ 0 = 𝔅₀'; rw [← h0_cast, Fin.lastCases_castSucc]; simp
    have hvalid' : IsMountainTupleValid d m V 𝔅' f := by
      refine (isMountainTupleValid_def d m V 𝔅' f).mpr
        ⟨fun σ F hF ↦ ?_, fun x hxV ↦ ?_, fun σ hσ F hF ↦ ?_⟩
      · refine σ.lastCases (fun hFB ↦ ?_) (fun τ hFB ↦ ?_) hF
        · simp only [Fin.lastCases_last, 𝔅'] at hFB
          exact (subset_of_mem_splitMountain (fun _ hL ↦ hvalid.subset_of_mem 0 hL) hFB).1
        · simp only [Fin.lastCases_castSucc, 𝔅'] at hFB; split_ifs at hFB with hτ0
          · exact hvalid.subset_of_mem 0 (mem_peeledMountain_iff.mp hFB).1
          · exact hvalid.subset_of_mem τ hFB
      · have hsum_deg := sum_fin_lastCases_mt (fun M ↦ M.degree x) 𝔅 𝔅₀' 𝔅_new
        change (∑ σ : Fin (t + 1), (𝔅' σ).degree x) + _ = _ at hsum_deg
        by_cases hxA : x ∈ A
        · have hpeel := degree_peeledMountain_ge hd5 (by omega) hmd hK hK' hAK hAge hAle hxA
          change 2 ^ d - m ≤ 𝔅₀'.degree x at hpeel
          have h0_le : 𝔅₀'.degree x ≤ ∑ σ : Fin (t + 1), (𝔅' σ).degree x := by
            rw [← h𝔅'_zero]
            exact single_le_sum (f := fun σ : Fin (t + 1) ↦ (𝔅' σ).degree x)
              (fun _ _ ↦ Nat.zero_le _) (mem_univ (0 : Fin (t + 1)))
          omega
        · have hsplit_deg := degree_peeledMountain_add_splitMountain_of_notMem (𝔅₁ := 𝔅 0) hxA
          have hdeg_x := hvalid.degree_ge hxV
          change 𝔅₀'.degree x + 𝔅_new.degree x = (𝔅 0).degree x at hsplit_deg
          omega
      · refine σ.lastCases (fun _ hFB ↦ ?_) (fun τ hσ0 hFB ↦ ?_) hσ hF
        · simp only [Fin.lastCases_last, 𝔅'] at hFB
          exact card_lt_of_mem_splitMountain (by omega : 2 ≤ #A) hcard0 hFB
        · have hτ0 : τ ≠ 0 := fun hEq ↦ hσ0 (hEq ▸ h0_cast)
          simp only [Fin.lastCases_castSucc, hτ0, ↓reduceIte, 𝔅'] at hFB
          exact hvalid.card_lt hτ0 hFB
    have hadd_edges := card_edges_peeledMountain_add_splitMountain (𝔅 0) A
    change #𝔅₀'.edges + #𝔅_new.edges = #(𝔅 0).edges at hadd_edges
    have hsplit_pos : 0 < #𝔅_new.edges := hsplit_ne.card_pos
    have hlt_edges : #(𝔅' 0).edges < #(𝔅 0).edges := by
      rw [h𝔅'_zero]; omega
    have hmin_ge := hmin 𝔅' f hlt_edges hvalid'
    have hsum_edges := sum_fin_lastCases_mt (fun M ↦ #M.edges) 𝔅 𝔅₀' 𝔅_new
    change (∑ σ : Fin (t + 1), #(𝔅' σ).edges) + #(𝔅 0).edges =
      #𝔅₀'.edges + #𝔅_new.edges + ∑ τ : Fin t, #(𝔅 τ).edges at hsum_edges
    have heq_edges : (∑ σ : Fin (t + 1), (#(𝔅' σ).edges : ℝ)) =
        ∑ τ : Fin t, (#(𝔅 τ).edges : ℝ) := by
      exact_mod_cast (by omega : ∑ σ : Fin (t + 1), #(𝔅' σ).edges = ∑ τ : Fin t, #(𝔅 τ).edges)
    rw [mountainObjective_def] at hmin_ge hobj; rw [heq_edges] at hmin_ge; linarith

/-- If a vertex `x` lies in `λ = conglomerateCount d m V (𝔅 0) x ≥ 2` conglomerates (`4 ≤ d`,
`3 ≤ m ≤ d`) in a minimal counterexample, then
`(2 ^ (d + 1) - m) / (d + 1) + λ * ((d - 2) * (d - 3) / 4) ≤ mountainVertexWeight 𝔅 f x`. -/
theorem mountainVertexWeight_ge_of_two_le_conglomerateCount {α : Type*} [DecidableEq α]
    {d m t : ℕ} [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) (hmin : IsMountainTupleMinimal d m V 𝔅)
    (hobj : mountainObjective V 𝔅 f < ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ))
    {x : α} (hlam : 2 ≤ conglomerateCount d m V (𝔅 0) x) :
    ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) +
        (conglomerateCount d m V (𝔅 0) x : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 3) / 4) ≤
      mountainVertexWeight 𝔅 f x := by
  set 𝒞 := (conglomerates d m V (𝔅 0)).filter (x ∈ ·)
  let piece : Finset α → Finset (Finset α) := fun K ↦ (K.powerset.filter (x ∈ ·)) ∩ (𝔅 0).edges
  have hpdisj : (𝒞 : Set (Finset α)).PairwiseDisjoint piece := fun K₁ hK₁ K₂ hK₂ hne ↦
    disjoint_left.mpr fun F hF₁ hF₂ ↦ by
      rw [mem_coe, mem_filter, mem_conglomerates_iff] at hK₁ hK₂
      simp only [piece, mem_inter, mem_filter, mem_powerset] at hF₁ hF₂
      have hsub : F ⊆ K₁ ∩ K₂ := subset_inter hF₁.1.1 hF₂.1.1
      have h2 := (𝔅 0).two_le_card hF₁.2
      have h1 := hK₁.1.card_inter_le_one hd hm hmd hvalid hmin hobj hK₂.1 hne
      have hc := card_le_card hsub; omega
  have hunion_sub : 𝒞.biUnion piece ⊆ (𝔅 0).edges.filter (x ∈ ·) := fun F hF ↦ by
    obtain ⟨K, _, hFK⟩ := mem_biUnion.mp hF
    simp only [piece, mem_inter, mem_filter] at hFK
    exact mem_filter.mpr ⟨hFK.2, hFK.1.2⟩
  let c : ℝ := ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1)
  have hpiece_ge : ∀ K ∈ 𝒞, c - (2 * (d : ℝ) - 2) / 3 - 1 ≤ ∑ F ∈ piece K, (1 : ℝ) / (#F : ℝ) :=
    fun K hK ↦ by
      rw [mem_filter, mem_conglomerates_iff] at hK
      linarith [hK.1.one_add_sum_inv_card_ge hd (by omega) hmd hK.2]
  have hw_ge : (#𝒞 : ℝ) * (c - (2 * (d : ℝ) - 2) / 3 - 1) ≤ (𝔅 0).weight x := by
    calc (#𝒞 : ℝ) * (c - (2 * (d : ℝ) - 2) / 3 - 1)
        = ∑ _K ∈ 𝒞, (c - (2 * (d : ℝ) - 2) / 3 - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ K ∈ 𝒞, ∑ F ∈ piece K, (1 : ℝ) / (#F : ℝ) := sum_le_sum hpiece_ge
      _ = ∑ F ∈ 𝒞.biUnion piece, (1 : ℝ) / (#F : ℝ) := (sum_biUnion hpdisj).symm
      _ ≤ (𝔅 0).weight x := by
          rw [Mountain.weight_def]
          exact sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ ↦ by positivity)
  have h1w : 1 + (𝔅 0).weight x ≤ mountainVertexWeight 𝔅 f x := by
    rw [mountainVertexWeight_def]
    have h0 := single_le_sum (f := fun τ : Fin t ↦ (𝔅 τ).weight x)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_univ 0)
    linarith [show (0 : ℝ) ≤ (f x : ℝ) / 2 by positivity]
  have hbin := two_pow_sub_one_div_two_mul_ge hd
  have hc_half : c / 2 = ((2 : ℝ) ^ (d + 1) - 1) / (2 * ((d : ℝ) + 1)) := by
    dsimp [c]; rw [div_div, mul_comm _ 2]
  have hd_r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_ge : (6 : ℝ) ≤ c := by
    have h2 : (1 : ℝ) / 2 ≤ ((d : ℝ) - 2) * ((d : ℝ) - 3) / 4 := by nlinarith
    linarith
  have h𝒞_eq : #𝒞 = conglomerateCount d m V (𝔅 0) x := rfl
  have hlam_r : (2 : ℝ) ≤ (#𝒞 : ℝ) := by exact_mod_cast h𝒞_eq ▸ hlam
  have hc1_nonneg : (0 : ℝ) ≤ c - 1 := by linarith
  have hmul_step : (1 + (#𝒞 : ℝ) / 2) * (c - 1) ≤ (#𝒞 : ℝ) * (c - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hc1_nonneg
  have hid : 1 + (1 + (#𝒞 : ℝ) / 2) * (c - 1) - (#𝒞 : ℝ) * ((2 * (d : ℝ) - 2) / 3) =
      c + (#𝒞 : ℝ) * (c / 2 - 1 / 2 - (2 * (d : ℝ) - 2) / 3) := by ring
  have hmul_bin : (#𝒞 : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 3) / 4) ≤
      (#𝒞 : ℝ) * (c / 2 - 1 / 2 - (2 * (d : ℝ) - 2) / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hcm : ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) ≤ c :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [← h𝒞_eq]
  linarith [show (#𝒞 : ℝ) * (c - (2 * (d : ℝ) - 2) / 3 - 1) =
    (#𝒞 : ℝ) * (c - 1) - (#𝒞 : ℝ) * ((2 * (d : ℝ) - 2) / 3) by ring]

/-- Every `(d, m)`-conglomerate `K` (`4 ≤ d`, `3 ≤ m ≤ d`) in a minimal counterexample satisfies
`((2 ^ (d + 1) - m) / (d + 1)) * ∑_{x ∈ K} 1 / λ(x) ≤ ∑_{x ∈ K} k(x) / λ(x)`. -/
theorem sum_mountainVertexWeight_div_conglomerateCount_ge {α : Type*} [DecidableEq α]
    {d m t : ℕ} [NeZero t] {V : Finset α} {𝔅 : Fin t → Mountain α} {f : α → ℕ}
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (hvalid : IsMountainTupleValid d m V 𝔅 f) (hmin : IsMountainTupleMinimal d m V 𝔅)
    (hobj : mountainObjective V 𝔅 f < ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ))
    {K : Finset α} (hK : IsConglomerate d m V (𝔅 0) K) :
    ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) *
        ∑ x ∈ K, (1 : ℝ) / (conglomerateCount d m V (𝔅 0) x : ℝ) ≤
      ∑ x ∈ K, mountainVertexWeight 𝔅 f x / (conglomerateCount d m V (𝔅 0) x : ℝ) := by
  set lam := conglomerateCount d m V (𝔅 0)
  let avg : ℝ := ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1)
  let φ : α → ℝ := fun x ↦ (mountainVertexWeight 𝔅 f x - avg) / (lam x : ℝ)
  have hmax3 := three_le_max_filter_deg hvalid hobj hmin
  have hcard0 : ∀ F ∈ (𝔅 0).edges, #F ≤ d :=
    fun _ hF ↦ (𝔅 0).card_le_of_three_le_filter_degree_le hm hmax3 hF
  have hlam_pos : ∀ {x : α}, x ∈ K → 1 ≤ lam x := fun hxK ↦
    card_pos.mpr ⟨K, mem_filter.mpr ⟨mem_conglomerates_iff.mpr hK, hxK⟩⟩
  have hlam_eq1_of_mu : ∀ {x : α}, x ∈ K → mountainPairDeg V 𝔅 f x = d → lam x = 1 :=
    fun {x} hxK hmu ↦ by
      obtain ⟨_, _, _, hpair⟩ :=
        eq_zero_and_degree_ge_of_mountainPairDeg_eq hd hmd hvalid (hK.subset hxK) hmu
      have hK_eq := hK.eq_insert_neighbors hd (by omega) hmd hpair hxK
      have hsing : (conglomerates d m V (𝔅 0)).filter (x ∈ ·) = {K} :=
        eq_singleton_iff_unique_mem.mpr
          ⟨mem_filter.mpr ⟨mem_conglomerates_iff.mpr hK, hxK⟩, fun K' hK' ↦ by
            rw [mem_filter, mem_conglomerates_iff] at hK'
            exact (hK'.1.eq_insert_neighbors hd (by omega) hmd hpair hK'.2).trans hK_eq.symm⟩
      dsimp [lam]; rw [conglomerateCount_def, hsing, card_singleton]
  set Q := K.filter (fun x ↦ mountainPairDeg V 𝔅 f x = d)
  set R := K.filter (fun x ↦ d < mountainPairDeg V 𝔅 f x ∧ lam x = 1)
  set U := K.filter (fun x ↦ d < mountainPairDeg V 𝔅 f x ∧ 2 ≤ lam x)
  have hQRU_ge : 0 ≤ ∑ x ∈ K, φ x := by
    by_cases hUne : U.Nonempty
    · have hpart_K : K = Q ∪ (R ∪ U) := by
        ext x; simp only [Q, R, U, mem_union, mem_filter]
        refine ⟨fun hxK ↦ ?_, fun h ↦ ?_⟩
        · have hmu := d_le_mountainPairDeg hd hmd hvalid (hK.subset hxK)
          have hl1 := hlam_pos hxK
          rcases eq_or_lt_of_le hmu with hmu_eq | hmu_gt
          · exact Or.inl ⟨hxK, hmu_eq.symm⟩
          · rcases eq_or_lt_of_le hl1 with hl_eq | hl_gt
            · exact Or.inr (Or.inl ⟨hxK, hmu_gt, hl_eq.symm⟩)
            · exact Or.inr (Or.inr ⟨hxK, hmu_gt, hl_gt⟩)
        · rcases h with hQ | (hR | hU); exacts [hQ.1, hR.1, hU.1]
      have hdRU : Disjoint R U := disjoint_left.mpr fun x hR hU ↦ by
        rw [mem_filter] at hR hU; omega
      have hdQRU : Disjoint Q (R ∪ U) := disjoint_left.mpr fun x hQ hRU ↦ by
        rw [mem_filter] at hQ
        rcases mem_union.mp hRU with hR | hU
        · rw [mem_filter] at hR; omega
        · rw [mem_filter] at hU; omega
      have hdQU : Disjoint Q U := (disjoint_union_right.mp hdQRU).2
      have hQ_sub : ∀ x ∈ Q, -(((d : ℝ) - 2) * ((d : ℝ) - 3) / (4 * (d : ℝ))) ≤ φ x :=
        fun x hxQ ↦ by
          obtain ⟨hxK, hmu⟩ := mem_filter.mp hxQ
          obtain ⟨_, _, _, _, _, _, hcoarse⟩ :=
            exists_weight_ge_of_mountainPairDeg_eq hd hmd hvalid hcard0 (hK.subset hxK) hmu
          have hl1 : (lam x : ℝ) = 1 := by exact_mod_cast hlam_eq1_of_mu hxK hmu
          dsimp [φ, avg]; rw [hl1, div_one]; linarith
      have hR_nn : ∀ x ∈ R, 0 ≤ φ x := fun x hxR ↦ by
        obtain ⟨hxK, hmu, _⟩ := mem_filter.mp hxR
        have hk := mountainVertexWeight_ge_of_lt_mountainPairDeg hm hmd hvalid (hK.subset hxK) hmu
        exact div_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg _)
      have hU_ge : ∀ x ∈ U, ((d : ℝ) - 2) * ((d : ℝ) - 3) / 4 ≤ φ x := fun x hxU ↦ by
        obtain ⟨hxK, _, hl2⟩ := mem_filter.mp hxU
        have hk :=
          mountainVertexWeight_ge_of_two_le_conglomerateCount hd hm hmd hvalid hmin hobj hl2
        have hl_pos : (0 : ℝ) < (lam x : ℝ) := by exact_mod_cast hlam_pos hxK
        dsimp [φ, avg]; rw [le_div_iff₀ hl_pos]; linarith
      have hsumQ := sum_le_sum hQ_sub
      have hsumR : 0 ≤ ∑ x ∈ R, φ x := sum_nonneg hR_nn
      have hsumU := sum_le_sum hU_ge
      rw [sum_const, nsmul_eq_mul] at hsumQ hsumU
      have hQU_le : #Q + #U ≤ d + 1 := by
        rw [← card_union_of_disjoint hdQU, ← hK.card_eq]
        exact card_le_card (union_subset (filter_subset _ K) (filter_subset _ K))
      have hQ_le_d : (#Q : ℝ) ≤ (d : ℝ) := by
        have hU1 : 1 ≤ #U := hUne.card_pos
        exact_mod_cast (by omega : #Q ≤ d)
      have hU1_r : (1 : ℝ) ≤ (#U : ℝ) := by exact_mod_cast hUne.card_pos
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hcoeff_nn : (0 : ℝ) ≤ ((d : ℝ) - 2) * ((d : ℝ) - 3) / 4 := by
        have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hfrac_le : (#Q : ℝ) / (d : ℝ) ≤ (#U : ℝ) := by
        rw [div_le_iff₀ hd_pos]; nlinarith
      have hdiff_nn : 0 ≤ (#U : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 3) / 4) -
          (#Q : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 3) / (4 * (d : ℝ))) := by
        have heq : (#U : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 3) / 4) -
            (#Q : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 3) / (4 * (d : ℝ))) =
            (((d : ℝ) - 2) * ((d : ℝ) - 3) / 4) * ((#U : ℝ) - (#Q : ℝ) / (d : ℝ)) := by
          field_simp
        rw [heq]; exact mul_nonneg hcoeff_nn (by linarith)
      rw [hpart_K, sum_union hdQRU, sum_union hdRU]
      linarith
    · rw [not_nonempty_iff_eq_empty] at hUne
      have hall_lam1 : ∀ x ∈ K, lam x = 1 := fun x hxK ↦ by
        have hmu := d_le_mountainPairDeg hd hmd hvalid (hK.subset hxK)
        rcases eq_or_lt_of_le hmu with hmu_eq | hmu_gt
        · exact hlam_eq1_of_mu hxK hmu_eq.symm
        · by_contra hne1
          have hl1 := hlam_pos hxK
          have hxU : x ∈ U := mem_filter.mpr ⟨hxK, hmu_gt, by omega⟩
          rw [hUne] at hxU; exact notMem_empty x hxU
      have hsum_eq : ∑ x ∈ K, φ x =
          (∑ x ∈ K, mountainVertexWeight 𝔅 f x) - ((2 : ℝ) ^ (d + 1) - (m : ℝ)) := by
        have hcongr : ∑ x ∈ K, φ x = ∑ x ∈ K, (mountainVertexWeight 𝔅 f x - avg) :=
          sum_congr rfl fun x hxK ↦ by
            have hl1 : (lam x : ℝ) = 1 := by exact_mod_cast hall_lam1 x hxK
            dsimp [φ]; rw [hl1, div_one]
        rw [hcongr, sum_sub_distrib, sum_const, hK.card_eq, nsmul_eq_mul]
        have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        dsimp [avg]; push_cast; rw [mul_div_cancel₀ _ hd1_pos.ne']
      have hclm := hK.sum_mountainVertexWeight_ge hd hm hmd hvalid hmax3
      linarith
  have hsplit_φ : ∑ x ∈ K, φ x =
      (∑ x ∈ K, mountainVertexWeight 𝔅 f x / (lam x : ℝ)) -
        avg * ∑ x ∈ K, (1 : ℝ) / (lam x : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by dsimp [φ]; ring
  linarith

/-- Theorem 5.1: given `4 ≤ d`, `3 ≤ m ≤ d`, a finite vertex set `V`, a
nonempty tuple of mountains `𝔅 : Fin t → Mountain α` on `V` whose secondary mountains (`τ ≠ 0`)
only have edges of size `< d`, and `f : α → ℕ` satisfying `2 ^ d - m ≤ f(x) + ∑ τ, d_{𝔅_τ}(x)`
for all `x ∈ V`, we have `((2 ^ (d + 1) - m) / (d + 1)) * |V| ≤ ∑ τ, |𝔅_τ| + ∑_{x ∈ V}
(f(x)/2 + 1)`. -/
theorem mountain_bound {α : Type*} [DecidableEq α] {d m t : ℕ} [NeZero t]
    (hd : 4 ≤ d) (hm : 3 ≤ m) (hmd : m ≤ d)
    (V : Finset α) (𝔅 : Fin t → Mountain α) (f : α → ℕ)
    (hV : ∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V)
    (hdeg : ∀ x ∈ V, 2 ^ d - m ≤ f x + ∑ τ : Fin t, (𝔅 τ).degree x)
    (hcard : ∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F < d) :
    ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ) ≤
      (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) + ∑ x ∈ V, ((f x : ℝ) / 2 + 1) := by
  have hind : ∀ (n : ℕ) {t : ℕ} [NeZero t] (𝔅 : Fin t → Mountain α) (f : α → ℕ),
      #(𝔅 0).edges = n → IsMountainTupleValid d m V 𝔅 f →
        ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#V : ℝ) ≤ mountainObjective V 𝔅 f := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro t _ 𝔅 f hn hvalid
    by_contra hlt; push Not at hlt
    have hmin : IsMountainTupleMinimal d m V 𝔅 := fun 𝔅' f' hlt_e hvalid' ↦
      ih #(𝔅' 0).edges (hn ▸ hlt_e) 𝔅' f' rfl hvalid'
    set 𝒞 := conglomerates d m V (𝔅 0); set V' := 𝒞.biUnion id
    have hV'_sub : V' ⊆ V := fun _ hx ↦
      let ⟨_, hK, hxK⟩ := mem_biUnion.mp hx; (mem_conglomerates_iff.mp hK).subset hxK
    let avg : ℝ := ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1)
    let ψ : α → ℝ := fun x ↦ mountainVertexWeight 𝔅 f x - avg
    have hV'_nn : 0 ≤ ∑ x ∈ V', ψ x := by
      have h𝒞_nn : 0 ≤ ∑ K ∈ 𝒞, ∑ x ∈ K, ψ x / (conglomerateCount d m V (𝔅 0) x : ℝ) :=
        sum_nonneg fun K hK ↦ by
          have hge := sum_mountainVertexWeight_div_conglomerateCount_ge hd hm hmd hvalid hmin hlt
            (mem_conglomerates_iff.mp hK)
          rw [mul_sum] at hge
          linarith [show ∑ x ∈ K, ψ x / (conglomerateCount d m V (𝔅 0) x : ℝ) =
            (∑ x ∈ K, mountainVertexWeight 𝔅 f x / (conglomerateCount d m V (𝔅 0) x : ℝ)) -
              ∑ x ∈ K, avg * ((1 : ℝ) / (conglomerateCount d m V (𝔅 0) x : ℝ)) by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp [ψ, avg]; ring]
      have hswap (K) (hK : K ∈ 𝒞) : ∑ x ∈ K, ψ x / (conglomerateCount d m V (𝔅 0) x : ℝ) =
          ∑ x ∈ V', if x ∈ K then ψ x / (conglomerateCount d m V (𝔅 0) x : ℝ) else 0 := by
        rw [← sum_filter, show V'.filter (· ∈ K) = K by
          ext x; exact ⟨fun h ↦ (mem_filter.mp h).2,
            fun hxK ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨K, hK, hxK⟩, hxK⟩⟩]
      rw [sum_congr rfl hswap, sum_comm] at h𝒞_nn
      rwa [sum_congr rfl (g := ψ) fun x hx ↦ by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx
        have hpos : 1 ≤ conglomerateCount d m V (𝔅 0) x :=
          card_pos.mpr ⟨K, mem_filter.mpr ⟨hK, hxK⟩⟩
        change (#(𝒞.filter (x ∈ ·)) : ℝ) * _ = _
        rw [← conglomerateCount_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]] at h𝒞_nn
    have hrem_nn : 0 ≤ ∑ x ∈ V \ V', ψ x := sum_nonneg fun x hx ↦ by
      obtain ⟨hxV, hx_not⟩ := mem_sdiff.mp hx
      have hmu_ge := d_le_mountainPairDeg hd hmd hvalid hxV
      have hmu_ne : mountainPairDeg V 𝔅 f x ≠ d := fun hmu ↦ by
        obtain ⟨_, _, hdeg0, hpair⟩ :=
          eq_zero_and_degree_ge_of_mountainPairDeg_eq hd hmd hvalid hxV hmu
        have hK := isConglomerate_insert_neighbors (fun _ hF ↦ hvalid.subset_of_mem 0 hF)
          hxV hdeg0 hpair
        exact hx_not (mem_biUnion.mpr ⟨_, mem_conglomerates_iff.mpr hK, mem_insert_self x _⟩)
      have hk := mountainVertexWeight_ge_of_lt_mountainPairDeg hm hmd hvalid hxV (by omega)
      exact sub_nonneg.mpr hk
    have htot : ∑ x ∈ V, ψ x = mountainObjective V 𝔅 f - avg * (#V : ℝ) := by
      dsimp [ψ]
      rw [sum_sub_distrib, sum_mountainVertexWeight_eq_mountainObjective
        (fun τ _ hF ↦ hvalid.subset_of_mem τ hF), sum_const, nsmul_eq_mul, mul_comm]
    have hsplit := sum_union (f := ψ) (s₁ := V \ V') (s₂ := V') disjoint_sdiff_self_left
    rw [sdiff_union_of_subset hV'_sub, htot] at hsplit; linarith
  rw [← mountainObjective_def]
  exact hind _ 𝔅 f rfl ((isMountainTupleValid_def d m V 𝔅 f).mpr ⟨hV, hdeg, hcard⟩)

/-- Joint non-vacuity and sharpness witness for `mountain_bound`: for any `4 ≤ d` and `3 ≤ m ≤ d`,
the mountain associated with `truncatedPowerComplex d m _ hmd` satisfies all hypotheses of
`mountain_bound` (`IsMountainTupleValid`) with `t = 1` and `f = 0` and attains exact equality. -/
theorem isMountainTupleValid_truncatedPowerComplex {d m : ℕ} (hd : 4 ≤ d) (hm : 3 ≤ m)
    (hmd : m ≤ d) :
    let 𝒮 := truncatedPowerComplex d m (by omega) hmd
    IsMountainTupleValid d m 𝒮.vertices (fun _ : Fin 1 ↦ 𝒮.toMountain) 0 ∧
      mountainObjective 𝒮.vertices (fun _ : Fin 1 ↦ 𝒮.toMountain) 0 =
        ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) * (#𝒮.vertices : ℝ) := by
  set 𝒮 := truncatedPowerComplex d m (by omega) hmd
  refine ⟨(isMountainTupleValid_def d m 𝒮.vertices _ 0).mpr
    ⟨fun _ _ hF ↦ 𝒮.subset_vertices_of_mem (mem_filter.mp hF).1, fun x hx ↦ ?_,
      fun τ hτ ↦ absurd (Subsingleton.elim τ 0) hτ⟩, ?_⟩
  · have hmin : ((2 ^ d - m + 1 : ℕ) : ℕ∞) ≤ 𝒮.minDegree := by
      rw [minDegree_truncatedPowerComplex]
    have hdeg_le := FinSimplicialComplex.le_minDegree_iff.mp hmin x hx
    have hdeg_eq := 𝒮.degree_eq_toMountain_degree_add_one hx
    simp only [Pi.zero_apply]; rw [Fintype.sum_unique]; omega
  · have he := card_edges_truncatedPowerComplex d m (by omega) hmd
    have hv := card_vertices_truncatedPowerComplex d m (by omega) hmd
    have hsplit := 𝒮.card_edges_eq_card_toMountain_add_card_vertices_add_one
    have hm_le : m ≤ 2 ^ (d + 1) := (Nat.lt_two_pow_self (n := d + 1)).le.trans' (by omega)
    have hm_sub : (#𝒮.toMountain.edges : ℝ) + (#𝒮.vertices : ℝ) =
        (2 : ℝ) ^ (d + 1) - (m : ℝ) := by
      have hnat : #𝒮.toMountain.edges + #𝒮.vertices = 2 ^ (d + 1) - m := by
        change #𝒮.edges = 2 ^ (d + 1) - m + 1 at he
        change #𝒮.edges = #𝒮.toMountain.edges + #𝒮.vertices + 1 at hsplit
        omega
      have hcast : ((#𝒮.toMountain.edges + #𝒮.vertices : ℕ) : ℝ) = ((2 ^ (d + 1) - m : ℕ) : ℝ) :=
        by exact_mod_cast hnat
      rwa [Nat.cast_sub hm_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at hcast
    rw [mountainObjective_def, Fintype.sum_unique]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div, zero_add, sum_const, nsmul_eq_mul, mul_one]
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [hm_sub, hv]; push_cast; field_simp

/-- Main Theorem (Theorem 1.1): for all integers `d` and `m` with `1 ≤ m ≤ d`,
`alpha (2 ^ d - m) = (2 ^ (d + 1) - m) / (d + 1)`. -/
theorem alpha_two_pow_sub_eq (d m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    alpha (2 ^ d - m) = ((2 : ℝ) ^ (d + 1) - (m : ℝ)) / ((d : ℝ) + 1) := by
  refine le_antisymm (alpha_two_pow_sub_le d m hm hmd) ?_
  by_cases hm1 : m = 1
  · subst hm1; simpa using (alpha_two_pow_sub_one_eq d).ge
  · by_cases hm2 : m = 2
    · subst hm2; simpa using (alpha_two_pow_sub_two_eq (by omega : 1 ≤ d)).ge
    · have hm3 : 3 ≤ m := by omega
      rcases eq_or_lt_of_le (by omega : 3 ≤ d) with rfl | hd4
      · obtain rfl : m = 3 := by omega
        have h5 := alpha_five_eq; norm_num at h5 ⊢; exact h5.ge
      · rw [le_alpha_iff]
        intro 𝒮 hmin
        have hbound := mountain_bound (d := d) (m := m) (t := 1) hd4 hm3 hmd
          𝒮.vertices (fun _ ↦ 𝒮.toMountain) (fun _ ↦ 0)
          (fun _ _ hF ↦ 𝒮.subset_vertices_of_mem (mem_filter.mp hF).1)
          (fun x hx ↦ by
            have hlt := FinSimplicialComplex.lt_minDegree_iff.mp hmin x hx
            have hdeg := 𝒮.degree_eq_toMountain_degree_add_one hx
            rw [Fintype.sum_unique]; omega)
          (fun τ hτ ↦ absurd (Subsingleton.elim τ 0) hτ)
        rw [Fintype.sum_unique] at hbound
        simp only [Nat.cast_zero, zero_div, zero_add, sum_const, nsmul_eq_mul, mul_one] at hbound
        linarith [show (#𝒮.edges : ℝ) = (#𝒮.toMountain.edges : ℝ) + (#𝒮.vertices : ℝ) + 1 from by
          exact_mod_cast 𝒮.card_edges_eq_card_toMountain_add_card_vertices_add_one]

section PeelingCaseTwoErratum

/-- Universal witness for the Case 2 discrepancy (`main.tex` lines 2115–2120): for any mountain
`𝔅₁`, subset `A ⊆ K` with `#A = 2`, and `x ∈ A`, the singleton `{x}` always belongs to
`𝒬₃ = {L ∈ (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges : ¬ A ⊆ L}` and has `#({x}) = 1 < 3`. -/
theorem singleton_mem_q3_and_card_lt_three {α : Type*} [DecidableEq α] {𝔅₁ : Mountain α}
    {K A : Finset α} {x : α} (hAK : A ⊆ K) (hA2 : #A = 2) (hx : x ∈ A) :
    let 𝒬 := (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges
    let 𝒬₃ := 𝒬.filter (fun L ↦ ¬ A ⊆ L)
    ({x} : Finset α) ∈ 𝒬₃ ∧ #({x} : Finset α) = 1 := by
  refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr (hAK hx)), mem_singleton_self x⟩, fun hB ↦ by
      have := 𝔅₁.two_le_card hB; simp at this⟩, fun hsub ↦ by
    have := (card_le_card hsub).trans_eq (card_singleton x); omega⟩, card_singleton x⟩

private def cePiece (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ 5)).erase (S.erase 1)

private lemma mem_cePiece_iff {S F : Finset ℕ} :
    F ∈ cePiece S ↔ F ≠ S.erase 1 ∧ F ⊆ S ∧ 2 ≤ #F ∧ #F ≤ 5 := by
  simp only [cePiece, mem_erase, mem_filter, mem_powerset]

private lemma card_powerset_filter_mem_six {S : Finset ℕ} (hS : #S = 6) {z : ℕ} (hz : z ∈ S) :
    #(S.powerset.filter (z ∈ ·)) = 32 := by
  have himg : S.powerset.filter (z ∈ ·) = (S.erase z).powerset.image (insert z) := by
    ext F; simp only [mem_filter, mem_powerset, mem_image]
    refine ⟨fun ⟨hF, hzF⟩ ↦ ⟨F.erase z, erase_subset_erase z hF, insert_erase hzF⟩, ?_⟩
    rintro ⟨T, hT, rfl⟩
    exact ⟨insert_subset hz (hT.trans (erase_subset z S)), mem_insert_self z T⟩
  rw [himg, card_image_of_injOn]
  · rw [card_powerset, card_erase_of_mem hz, hS]; norm_num
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [mem_coe, mem_powerset] at hT₁ hT₂
    have hEr := congrArg (·.erase z) hEq
    rwa [erase_insert (fun h ↦ notMem_erase z S (hT₁ h)),
      erase_insert (fun h ↦ notMem_erase z S (hT₂ h))] at hEr

private lemma sdiff_cePiece_eq {S : Finset ℕ} (hS : #S = 6) (h1S : 1 ∈ S) {z : ℕ} (hz : z ∈ S) :
    (S.powerset.filter (z ∈ ·)) \ cePiece S =
      if z = 1 then {({1} : Finset ℕ), S} else {({z} : Finset ℕ), S.erase 1, S} := by
  split_ifs with hz1
  · subst hz1; ext L
    simp only [mem_sdiff, mem_filter, mem_powerset, mem_cePiece_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hLS, h1L⟩, hnot⟩
      by_cases hlt2 : #L < 2
      · left; obtain ⟨y, rfl⟩ := (card_eq_one (s := L)).mp
          (by have := card_pos.mpr ⟨1, h1L⟩; omega)
        rw [mem_singleton.mp h1L]
      · right; have hgt5 : 5 < #L := by
          by_contra hle5; apply hnot
          refine ⟨fun hEq ↦ notMem_erase 1 S (hEq ▸ h1L), hLS, by omega, by omega⟩
        exact eq_of_subset_of_card_le hLS (by omega)
    · rintro (rfl | rfl)
      · exact ⟨⟨singleton_subset_iff.mpr h1S, mem_singleton_self 1⟩, fun h ↦ by simp at h⟩
      · exact ⟨⟨Subset.rfl, h1S⟩, fun h ↦ by omega⟩
  · ext L
    simp only [mem_sdiff, mem_filter, mem_powerset, mem_cePiece_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hLS, hzL⟩, hnot⟩
      by_cases hlt2 : #L < 2
      · left; obtain ⟨y, rfl⟩ := (card_eq_one (s := L)).mp
          (by have := card_pos.mpr ⟨z, hzL⟩; omega)
        rw [mem_singleton.mp hzL]
      · right; by_cases h5 : #L ≤ 5
        · left; by_contra hne; exact hnot ⟨hne, hLS, by omega, h5⟩
        · right; exact eq_of_subset_of_card_le hLS (by omega)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨singleton_subset_iff.mpr hz, mem_singleton_self z⟩, fun h ↦ by simp at h⟩
      · exact ⟨⟨erase_subset 1 S, mem_erase.mpr ⟨hz1, hz⟩⟩, fun h ↦ h.1 rfl⟩
      · exact ⟨⟨Subset.rfl, hz⟩, fun h ↦ by omega⟩

private lemma card_cePiece_filter_mem {S : Finset ℕ} (hS : #S = 6) (h1S : 1 ∈ S) (z : ℕ) :
    #((cePiece S).filter (z ∈ ·)) = if z ∈ S then (if z = 1 then 30 else 29) else 0 := by
  split_ifs with hz hz1
  · subst hz1
    have hsub : (cePiece S).filter (1 ∈ ·) ⊆ S.powerset.filter (1 ∈ ·) := fun F hF ↦
      let ⟨hFc, h1F⟩ := mem_filter.mp hF
      mem_filter.mpr ⟨mem_powerset.mpr (mem_cePiece_iff.mp hFc).2.1, h1F⟩
    have hsd : (S.powerset.filter (1 ∈ ·)) \ (cePiece S).filter (1 ∈ ·) =
        {({1} : Finset ℕ), S} := by
      have hs := sdiff_cePiece_eq hS h1S h1S
      simp only [↓reduceIte] at hs
      rw [← hs]; ext F; simp only [mem_sdiff, mem_filter]; tauto
    have hne : ({1} : Finset ℕ) ≠ S := fun hEq ↦ by
      have := congrArg card hEq; rw [card_singleton, hS] at this; omega
    have hcard_sd : #((S.powerset.filter (1 ∈ ·)) \ (cePiece S).filter (1 ∈ ·)) = 2 := by
      rw [hsd, card_pair hne]
    have htot := card_sdiff_add_card_eq_card hsub
    rw [hcard_sd, card_powerset_filter_mem_six hS h1S] at htot; omega
  · have hsub : (cePiece S).filter (z ∈ ·) ⊆ S.powerset.filter (z ∈ ·) := fun F hF ↦
      let ⟨hFc, hzF⟩ := mem_filter.mp hF
      mem_filter.mpr ⟨mem_powerset.mpr (mem_cePiece_iff.mp hFc).2.1, hzF⟩
    have hsd : (S.powerset.filter (z ∈ ·)) \ (cePiece S).filter (z ∈ ·) =
        {({z} : Finset ℕ), S.erase 1, S} := by
      have hs := sdiff_cePiece_eq hS h1S hz
      simp only [hz1, ↓reduceIte] at hs
      rw [← hs]; ext F; simp only [mem_sdiff, mem_filter]; tauto
    have h5 : #(S.erase 1) = 5 := by rw [card_erase_of_mem h1S, hS]
    have hne1 : ({z} : Finset ℕ) ∉ ({S.erase 1, S} : Finset (Finset ℕ)) := by
      intro h; rcases mem_insert.mp h with hEq | hEq
      · have := congrArg card hEq; rw [card_singleton, h5] at this; omega
      · have := congrArg card (mem_singleton.mp hEq); rw [card_singleton, hS] at this; omega
    have hne2 : S.erase 1 ≠ S := fun hEq ↦ by have := congrArg card hEq; omega
    have hcard_sd : #((S.powerset.filter (z ∈ ·)) \ (cePiece S).filter (z ∈ ·)) = 3 := by
      rw [hsd, card_insert_of_notMem hne1, card_pair hne2]
    have htot := card_sdiff_add_card_eq_card hsub
    rw [hcard_sd, card_powerset_filter_mem_six hS hz] at htot; omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun F hFc hzF ↦ hz ((mem_cePiece_iff.mp hFc).2.1 hzF)

private lemma exists_mem_cePiece_strict_superset {S F : Finset ℕ} (hS : #S = 6) (h1S : 1 ∈ S)
    (hFS : F ⊆ S) (hF4 : #F ≤ 4) : ∃ G ∈ cePiece S, F ⊆ G ∧ G ≠ F := by
  have hsd := card_sdiff_add_card_eq_card hFS
  have hne : ((S \ F).erase 1).Nonempty := card_pos.mp (by
    by_cases h1 : 1 ∈ S \ F
    · have := card_erase_add_one h1; omega
    · rw [erase_eq_of_notMem h1]; omega)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hw1, hws⟩ := mem_erase.mp hw
  obtain ⟨hwS, hwF⟩ := mem_sdiff.mp hws
  refine ⟨S.erase w, mem_cePiece_iff.mpr ⟨fun hEq ↦ ?_, erase_subset w S, ?_, ?_⟩,
    subset_erase.mpr ⟨hFS, hwF⟩, fun hEq ↦ ?_⟩
  · have : 1 ∈ S.erase w := mem_erase.mpr ⟨hw1.symm, h1S⟩
    rw [hEq] at this; exact notMem_erase 1 S this
  · rw [card_erase_of_mem hwS, hS]; omega
  · rw [card_erase_of_mem hwS, hS]
  · have := congrArg card hEq; rw [card_erase_of_mem hwS, hS] at this; omega

/-- Concrete compiling counterexample satisfying **all** standing Section 5 assumptions (including
`IsMountainTupleValid 5 3 V 𝔅 0`, `∀ F ∈ 𝔅₁.edges, #F ≤ 5`, and the Claim 5.2 inclusion-maximal
degree bound `3 ≤ #(M.filter (𝔅₁.degree · ≤ 2 ^ 5 - 3))`) and **all** local hypotheses of the
Case 2 peeling estimate (`d = 5`, `m = 3`, `V = range 10`, two distinct `(5, 3)`-conglomerates
`K = range 6` and `K' = {0, 1, 6, 7, 8, 9}`, `A = {0, 1} ⊆ K ∩ K'`, `x = 0 ∈ A`): `{0} ∈ 𝒬₃` has
cardinality `1 < 3` and `#𝒬₃ = 2 > 1 = ε`. -/
theorem peeling_case_two_counterexample :
    let V := Finset.range 10
    let K := Finset.range 6
    let K' : Finset ℕ := {0, 1, 6, 7, 8, 9}
    let A : Finset ℕ := {0, 1}
    let x : ℕ := 0
    let piece (S : Finset ℕ) : Finset (Finset ℕ) :=
      (S.powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ 5)).erase (S.erase 1)
    let 𝔅₁ : Mountain ℕ :=
      { edges := piece K ∪ piece K'
        two_le_card := fun _ hF ↦ by
          rcases mem_union.mp hF with hF | hF
          · exact (mem_filter.mp (mem_erase.mp hF).2).2.1
          · exact (mem_filter.mp (mem_erase.mp hF).2).2.1
        down_closed := fun F S' hF hsub h2 ↦ by
          have step {S : Finset ℕ} (hS : #S = 6) (h1S : 1 ∈ S)
              (hFS : F ∈ (S.powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ 5)).erase (S.erase 1)) :
              S' ∈ (S.powerset.filter (fun F ↦ 2 ≤ #F ∧ #F ≤ 5)).erase (S.erase 1) := by
            obtain ⟨hne, hFf⟩ := mem_erase.mp hFS
            obtain ⟨hFp, _, hF5⟩ := mem_filter.mp hFf
            refine mem_erase.mpr ⟨fun hEq ↦ hne ?_, mem_filter.mpr ⟨mem_powerset.mpr
              (hsub.trans (mem_powerset.mp hFp)), h2, (card_le_card hsub).trans hF5⟩⟩
            have h5 : #S' = 5 := hEq ▸ (by rw [card_erase_of_mem h1S, hS])
            have hle := card_le_card hsub
            exact (eq_of_subset_of_card_le hsub (by omega)).symm.trans hEq
          rcases mem_union.mp hF with hF | hF
          · exact mem_union_left _ (step (card_range 6) (mem_range.mpr (by decide)) hF)
          · exact mem_union_right _ (step (by decide) (by decide) hF) }
    let 𝔅 : Fin 1 → Mountain ℕ := fun _ ↦ 𝔅₁
    let 𝒬 := (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges
    let 𝒬₃ := 𝒬.filter (fun L ↦ ¬ A ⊆ L)
    let ε := #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
    IsMountainTupleValid 5 3 V 𝔅 0 ∧
      (∀ F ∈ 𝔅₁.edges, #F ≤ 5) ∧
      (∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
        3 ≤ #(M.filter (fun z ↦ 𝔅₁.degree z ≤ 2 ^ 5 - 3))) ∧
      IsConglomerate 5 3 V 𝔅₁ K ∧ IsConglomerate 5 3 V 𝔅₁ K' ∧ K ≠ K' ∧
      A ⊆ K ∩ K' ∧ max 2 (#(K ∩ K') - 1) ≤ #A ∧ #A ≤ 5 - 2 ∧ x ∈ A ∧
      ({x} ∈ 𝒬₃ ∧ #({x} : Finset ℕ) < 3) ∧ ε < #𝒬₃ := by
  dsimp only
  set V := Finset.range 10; set K := Finset.range 6; set K' : Finset ℕ := {0, 1, 6, 7, 8, 9}
  set A : Finset ℕ := {0, 1}
  set 𝔅₁ : Mountain ℕ :=
    { edges := cePiece K ∪ cePiece K'
      two_le_card := fun _ hF ↦ by
        rcases mem_union.mp hF with hF | hF
        · exact (mem_cePiece_iff.mp hF).2.2.1
        · exact (mem_cePiece_iff.mp hF).2.2.1
      down_closed := fun F S' hF hsub h2 ↦ by
        have step {S : Finset ℕ} (hS : #S = 6) (h1S : 1 ∈ S) (hFS : F ∈ cePiece S) :
            S' ∈ cePiece S := by
          obtain ⟨hne, hFp, _, hF5⟩ := mem_cePiece_iff.mp hFS
          refine mem_cePiece_iff.mpr ⟨fun hEq ↦ hne ?_, hsub.trans hFp, h2,
            (card_le_card hsub).trans hF5⟩
          have h5 : #S' = 5 := hEq ▸ (by rw [card_erase_of_mem h1S, hS])
          have hle := card_le_card hsub
          exact (eq_of_subset_of_card_le hsub (by omega)).symm.trans hEq
        rcases mem_union.mp hF with hF | hF
        · exact mem_union_left _ (step (card_range 6) (mem_range.mpr (by decide)) hF)
        · exact mem_union_right _ (step (by decide) (by decide) hF) }
  have hK6 : #K = 6 := card_range 6
  have hK'6 : #K' = 6 := by decide
  have h1K : 1 ∈ K := mem_range.mpr (by decide)
  have h1K' : 1 ∈ K' := by decide
  have hKV : K ⊆ V := fun u hu ↦ mem_range.mpr (by have := mem_range.mp hu; omega)
  have hK'V : K' ⊆ V := by decide
  have hinterKK' : K ∩ K' = A := by
    ext u; simp only [K, K', A, mem_inter, mem_range, mem_insert, mem_singleton]; omega
  have hinter_ce (z : ℕ) :
      (cePiece K).filter (z ∈ ·) ∩ (cePiece K').filter (z ∈ ·) =
        if z ∈ A then {A} else ∅ := by
    split_ifs with hzA
    · refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_cePiece_iff.mpr ⟨fun hEq ↦ by
            have := congrArg card hEq; rw [card_erase_of_mem h1K, hK6] at this; revert this; decide,
          by decide, by decide, by decide⟩, hzA⟩,
         mem_filter.mpr ⟨mem_cePiece_iff.mpr ⟨fun hEq ↦ by
            have := congrArg card hEq; rw [card_erase_of_mem h1K', hK'6] at this
            revert this; decide,
          by decide, by decide, by decide⟩, hzA⟩⟩, fun F hF ↦ ?_⟩
      obtain ⟨hFK, hFK'⟩ := mem_inter.mp hF
      have hA2 : #A = 2 := by decide
      have hFA : F ⊆ A := hinterKK' ▸ subset_inter
        (mem_cePiece_iff.mp (mem_filter.mp hFK).1).2.1
        (mem_cePiece_iff.mp (mem_filter.mp hFK').1).2.1
      have := (mem_cePiece_iff.mp (mem_filter.mp hFK).1).2.2.1
      exact eq_of_subset_of_card_le hFA (by omega)
    · rw [eq_empty_iff_forall_notMem]; intro F hF
      obtain ⟨hFK, hFK'⟩ := mem_inter.mp hF
      have hzF := (mem_filter.mp hFK).2
      have hFA : F ⊆ A := hinterKK' ▸ subset_inter
        (mem_cePiece_iff.mp (mem_filter.mp hFK).1).2.1
        (mem_cePiece_iff.mp (mem_filter.mp hFK').1).2.1
      exact hzA (hFA hzF)
  have hdeg_eq (z : ℕ) :
      𝔅₁.degree z = (if z ∈ K then (if z = 1 then 30 else 29) else 0) +
        (if z ∈ K' then (if z = 1 then 30 else 29) else 0) - if z ∈ A then 1 else 0 := by
    have hu : 𝔅₁.edges.filter (z ∈ ·) = (cePiece K).filter (z ∈ ·) ∪ (cePiece K').filter (z ∈ ·) :=
      filter_union _ _ _
    have hc := card_union_add_card_inter ((cePiece K).filter (z ∈ ·)) ((cePiece K').filter (z ∈ ·))
    rw [← hu, ← Mountain.degree_def, card_cePiece_filter_mem hK6 h1K z,
      card_cePiece_filter_mem hK'6 h1K' z, hinter_ce z] at hc
    split_ifs at hc ⊢ <;> simp at hc <;> omega
  have hcard5 : ∀ F ∈ 𝔅₁.edges, #F ≤ 5 := fun F hF ↦ by
    rcases mem_union.mp hF with hF | hF
    exacts [(mem_cePiece_iff.mp hF).2.2.2, (mem_cePiece_iff.mp hF).2.2.2]
  have hvalid : IsMountainTupleValid 5 3 V (fun _ : Fin 1 ↦ 𝔅₁) 0 := by
    refine (isMountainTupleValid_def 5 3 V _ 0).mpr ⟨fun _ F hF ↦ ?_, fun z hz ↦ ?_,
      fun τ hτ ↦ absurd (Subsingleton.elim τ 0) hτ⟩
    · rcases mem_union.mp hF with hF | hF
      · exact (mem_cePiece_iff.mp hF).2.1.trans hKV
      · exact (mem_cePiece_iff.mp hF).2.1.trans hK'V
    · have hz10 := mem_range.mp hz
      have hKK' : z ∈ K ∨ z ∈ K' := by
        simp only [K, K', mem_range, mem_insert, mem_singleton]; omega
      have hmemA : z ∈ A ↔ z ∈ K ∧ z ∈ K' := by rw [← hinterKK', mem_inter]
      simp only [Pi.zero_apply]; rw [Fintype.sum_unique, zero_add, hdeg_eq z]
      by_cases hzK : z ∈ K <;> by_cases hzK' : z ∈ K'
      · have hzA : z ∈ A := hmemA.mpr ⟨hzK, hzK'⟩
        simp only [hzK, hzK', hzA, ↓reduceIte]; split_ifs <;> omega
      · have hzA : z ∉ A := fun h ↦ hzK' (hmemA.mp h).2
        simp only [hzK, hzK', hzA, ↓reduceIte]; split_ifs <;> omega
      · have hzA : z ∉ A := fun h ↦ hzK (hmemA.mp h).1
        simp only [hzK, hzK', hzA, ↓reduceIte]; split_ifs <;> omega
      · exact absurd hKK' (not_or.mpr ⟨hzK, hzK'⟩)
  have hdeg_K : ∀ z ∈ K \ A, 𝔅₁.degree z ≤ 2 ^ 5 - 3 := fun z hz ↦ by
    obtain ⟨hzK, hzA⟩ := mem_sdiff.mp hz
    have h1 : z ≠ 1 := fun hEq ↦ hzA (hEq ▸ mem_insert_of_mem (mem_singleton_self 1))
    have hnotK' : z ∉ K' := fun hzK' ↦ hzA (hinterKK' ▸ mem_inter.mpr ⟨hzK, hzK'⟩)
    rw [hdeg_eq z]; simp only [hzK, h1, hnotK', hzA, ↓reduceIte]; omega
  have hdeg_K' : ∀ z ∈ K' \ A, 𝔅₁.degree z ≤ 2 ^ 5 - 3 := fun z hz ↦ by
    obtain ⟨hzK', hzA⟩ := mem_sdiff.mp hz
    have h1 : z ≠ 1 := fun hEq ↦ hzA (hEq ▸ mem_insert_of_mem (mem_singleton_self 1))
    have hnotK : z ∉ K := fun hzK ↦ hzA (hinterKK' ▸ mem_inter.mpr ⟨hzK, hzK'⟩)
    rw [hdeg_eq z]; simp only [hnotK, hzK', h1, hzA, ↓reduceIte]; omega
  have hmax3 : ∀ M ∈ 𝔅₁.edges, (∀ F ∈ 𝔅₁.edges, M ⊆ F → F = M) →
      3 ≤ #(M.filter (fun z ↦ 𝔅₁.degree z ≤ 2 ^ 5 - 3)) := fun M hM hmax ↦ by
    have step {S : Finset ℕ} (hS : #S = 6) (h1S : 1 ∈ S) (hce : cePiece S ⊆ 𝔅₁.edges)
        (hMS : M ∈ cePiece S) (hdeg_S : ∀ z ∈ S \ A, 𝔅₁.degree z ≤ 2 ^ 5 - 3)
        (hSA : #(S \ A) = 4) :
        3 ≤ #(M.filter (fun z ↦ 𝔅₁.degree z ≤ 2 ^ 5 - 3)) := by
      have hMF_sub := (mem_cePiece_iff.mp hMS).2.1
      have hM5 : #M = 5 := by
        by_contra hne5
        have hM4 : #M ≤ 4 := by have := (mem_cePiece_iff.mp hMS).2.2.2; omega
        obtain ⟨G, hGS, hMG, hGne⟩ := exists_mem_cePiece_strict_superset hS h1S hMF_sub hM4
        exact hGne (hmax G (hce hGS) hMG)
      have hsub : M ∩ (S \ A) ⊆ M.filter (fun z ↦ 𝔅₁.degree z ≤ 2 ^ 5 - 3) := fun z hz ↦
        let ⟨hzM, hzSA⟩ := mem_inter.mp hz
        mem_filter.mpr ⟨hzM, hdeg_S z hzSA⟩
      have hU_le : #(M ∪ (S \ A)) ≤ 6 :=
        (card_le_card (union_subset hMF_sub sdiff_subset)).trans_eq hS
      have hinc := card_union_add_card_inter M (S \ A)
      exact (by omega : 3 ≤ #(M ∩ (S \ A))).trans (card_le_card hsub)
    rcases mem_union.mp hM with hMK | hMK'
    · exact step hK6 h1K subset_union_left hMK hdeg_K (by decide)
    · exact step hK'6 h1K' subset_union_right hMK' hdeg_K' (by decide)
  have hA2 : #A = 2 := by decide
  have h𝒬_eq : (K.powerset.filter (0 ∈ ·)) \ 𝔅₁.edges = {({0} : Finset ℕ), K.erase 1, K} := by
    have hs0 := sdiff_cePiece_eq (z := 0) hK6 h1K (mem_range.mpr (by decide))
    simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs0
    rw [← hs0]
    ext L; simp only [𝔅₁, mem_sdiff, mem_filter, mem_powerset, mem_union]
    refine ⟨fun ⟨⟨hLK, h0L⟩, hnot⟩ ↦ ⟨⟨hLK, h0L⟩, fun hc ↦ hnot (Or.inl hc)⟩,
      fun ⟨⟨hLK, h0L⟩, hnot⟩ ↦ ⟨⟨hLK, h0L⟩, fun hc ↦ hnot ?_⟩⟩
    rcases hc with hc | hc
    · exact hc
    · have hLA : L ⊆ A := hinterKK' ▸ subset_inter hLK (mem_cePiece_iff.mp hc).2.1
      have hLA_eq : L = A :=
        eq_of_subset_of_card_le hLA (by have := (mem_cePiece_iff.mp hc).2.2.1; omega)
      rw [hLA_eq]; exact mem_cePiece_iff.mpr ⟨fun hEq ↦ by
        have := congrArg card hEq; rw [card_erase_of_mem h1K, hK6] at this; omega,
        by decide, by decide, by decide⟩
  have h𝒬'_eq : (K'.powerset.filter (0 ∈ ·)) \ 𝔅₁.edges =
      {({0} : Finset ℕ), K'.erase 1, K'} := by
    have hs0 := sdiff_cePiece_eq (z := 0) hK'6 h1K' (by decide)
    simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs0
    rw [← hs0]
    ext L; simp only [𝔅₁, mem_sdiff, mem_filter, mem_powerset, mem_union]
    refine ⟨fun ⟨⟨hLK', h0L⟩, hnot⟩ ↦ ⟨⟨hLK', h0L⟩, fun hc ↦ hnot (Or.inr hc)⟩,
      fun ⟨⟨hLK', h0L⟩, hnot⟩ ↦ ⟨⟨hLK', h0L⟩, fun hc ↦ hnot ?_⟩⟩
    rcases hc with hc | hc
    · have hLA : L ⊆ A := hinterKK' ▸ subset_inter (mem_cePiece_iff.mp hc).2.1 hLK'
      have hLA_eq : L = A :=
        eq_of_subset_of_card_le hLA (by have := (mem_cePiece_iff.mp hc).2.2.1; omega)
      rw [hLA_eq]; exact mem_cePiece_iff.mpr ⟨fun hEq ↦ by
        have := congrArg card hEq; rw [card_erase_of_mem h1K', hK'6] at this; omega,
        by decide, by decide, by decide⟩
    · exact hc
  have hK_cong : IsConglomerate 5 3 V 𝔅₁ K := by
    refine ⟨hKV, hK6, 0, mem_range.mpr (by decide), ?_⟩
    rw [h𝒬_eq]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)) |>.trans (by decide)
  have hK'_cong : IsConglomerate 5 3 V 𝔅₁ K' := by
    refine ⟨hK'V, hK'6, 0, by decide, ?_⟩
    rw [h𝒬'_eq]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)) |>.trans (by decide)
  have h𝒬₃_eq : ((K.powerset.filter (0 ∈ ·)) \ 𝔅₁.edges).filter (fun L ↦ ¬ A ⊆ L) =
      {({0} : Finset ℕ), K.erase 1} := by
    rw [h𝒬_eq]; decide
  have hε_eq : ((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges) =
      {K \ A} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by decide⟩, fun hKB ↦ ?_⟩, fun F hF ↦ ?_⟩
    · have := hcard5 (A ∪ (K \ A)) hKB
      rw [union_sdiff_of_subset (by decide : A ⊆ K), hK6] at this; omega
    · obtain ⟨hF_sub, hnotB⟩ := mem_filter.mp hF
      obtain ⟨hFK_p, h2F⟩ := mem_filter.mp hF_sub
      have hFK_s := mem_powerset.mp hFK_p
      have h5_lt : 5 < #(A ∪ F) := by
        by_contra h5
        apply hnotB; refine mem_union_left _ (mem_cePiece_iff.mpr ⟨fun hEq ↦ ?_,
          union_subset (by decide) (hFK_s.trans sdiff_subset), ?_, by omega⟩)
        · have h1 : 1 ∈ A ∪ F := mem_union_left F (by decide)
          rw [hEq] at h1; exact notMem_erase 1 K h1
        · exact h2F.trans (card_le_card subset_union_right)
      have hF_le : #F ≤ 4 := (card_le_card hFK_s).trans (by decide)
      have hF_4 : #F = 4 := by have := card_union_le A F; omega
      exact eq_of_subset_of_card_le hFK_s (by rw [hF_4]; decide)
  have hq3_mem : ({0} : Finset ℕ) ∈
      ((K.powerset.filter (0 ∈ ·)) \ 𝔅₁.edges).filter (fun L ↦ ¬ A ⊆ L) := by
    rw [h𝒬₃_eq]; exact mem_insert_self _ _
  have hlt_q3 : #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter
      (fun F ↦ A ∪ F ∉ 𝔅₁.edges)) <
      #(((K.powerset.filter (0 ∈ ·)) \ 𝔅₁.edges).filter (fun L ↦ ¬ A ⊆ L)) := by
    rw [h𝒬₃_eq, hε_eq, card_singleton, card_pair (by decide)]; decide
  exact ⟨hvalid, hcard5, hmax3, hK_cong, hK'_cong, by decide, by decide, by decide, by decide,
    by decide, ⟨hq3_mem, by decide⟩, hlt_q3⟩

/-- Sharp repair for Case 2 (`main.tex`, lines 2115–2120): removing `{x}` from `𝒬₃` restores
`∀ L ∈ 𝒬₃.erase {x}, 3 ≤ #L`, gives `#(𝒬₃.erase {x}) ≤ ε` and `#𝒬₃ ≤ ε + 1`, and yields
`#𝒬 ≤ ε + m` from `#𝒬 ≤ 2 * ε + 2` and `#𝒬 ≤ 2 * m - 1`. -/
theorem peeling_case_two_repair {α : Type*} [DecidableEq α] {d m : ℕ} {V : Finset α}
    {𝔅₁ : Mountain α} {K A : Finset α} {x : α} (hd : 5 ≤ d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hK : IsConglomerate d m V 𝔅₁ K) (hAK : A ⊆ K) (hA2 : #A = 2) (hx : x ∈ A)
    (h𝒬₂_le : #((((K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges).filter
      (fun L ↦ A ⊆ L ∧ #L ≤ 3))) ≤ 1) :
    let 𝒬 := (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges
    let 𝒬₃ := 𝒬.filter (fun L ↦ ¬ A ⊆ L)
    let ε := #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
    (∀ L ∈ 𝒬₃.erase {x}, 3 ≤ #L) ∧ #(𝒬₃.erase {x}) ≤ ε ∧ #𝒬₃ ≤ ε + 1 ∧ #𝒬 ≤ ε + m := by
  set 𝒬 := (K.powerset.filter (x ∈ ·)) \ 𝔅₁.edges
  set 𝒬₁ := 𝒬.filter (fun L ↦ A ⊆ L ∧ 4 ≤ #L)
  set 𝒬₂ := 𝒬.filter (fun L ↦ A ⊆ L ∧ #L ≤ 3)
  set 𝒬₃ := 𝒬.filter (fun L ↦ ¬ A ⊆ L)
  set ε := #(((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges))
  have h𝒬₁_le : #𝒬₁ ≤ ε := by
    have hsub : 𝒬₁.image (· \ A) ⊆
        ((K \ A).powerset.filter (fun F ↦ 2 ≤ #F)).filter (fun F ↦ A ∪ F ∉ 𝔅₁.edges) := by
      intro F hF; obtain ⟨L, hL, rfl⟩ := mem_image.mp hF
      obtain ⟨hL𝒬, hAL, h4⟩ := mem_filter.mp hL
      obtain ⟨hLx, hLB⟩ := mem_sdiff.mp hL𝒬
      have hLK := mem_powerset.mp (mem_filter.mp hLx).1
      have hsd := card_sdiff_add_card_eq_card hAL
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hLK Subset.rfl),
        by omega⟩, ?_⟩
      rwa [union_sdiff_of_subset hAL]
    have hinj : Set.InjOn (· \ A) (𝒬₁ : Set (Finset α)) := fun L₁ h₁ L₂ h₂ hEq ↦ by
      rw [mem_coe, mem_filter] at h₁ h₂
      dsimp only at hEq
      rw [← union_sdiff_of_subset h₁.2.1, hEq, union_sdiff_of_subset h₂.2.1]
    rw [← card_image_of_injOn hinj]; exact card_le_card hsub
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hx, hA2] : #(A.erase x) = 1)
  have hy_mem := mem_erase.mp (hy_eq ▸ mem_singleton_self y)
  have hA_pair : A = {x, y} := by rw [← insert_erase hx, hy_eq]
  have hpairs := hK.powersetCard_two_subset (by omega) hm hmd
  have hcard3_er : ∀ L ∈ 𝒬₃.erase {x}, 3 ≤ #L := fun L hL ↦ by
    obtain ⟨hne_sing, hL3⟩ := mem_erase.mp hL
    obtain ⟨hL𝒬, _⟩ := mem_filter.mp hL3
    obtain ⟨hLx, hLB⟩ := mem_sdiff.mp hL𝒬
    obtain ⟨hLK, hxL⟩ := mem_filter.mp hLx
    have hpos : 1 ≤ #L := card_pos.mpr ⟨x, hxL⟩
    have h2 : 2 ≤ #L := by
      by_contra hlt2; obtain ⟨z, rfl⟩ := card_eq_one.mp (by omega : #L = 1)
      exact hne_sing (congrArg (fun u ↦ ({u} : Finset α)) (mem_singleton.mp hxL).symm)
    by_contra hlt3; exact hLB (hpairs (mem_powersetCard.mpr ⟨mem_powerset.mp hLK, by omega⟩))
  have hy_notMem : ∀ L ∈ 𝒬₃, y ∉ L := fun L hL hyL ↦ by
    obtain ⟨hL𝒬, hnotA⟩ := mem_filter.mp hL
    have hxL := (mem_filter.mp (mem_sdiff.mp hL𝒬).1).2
    apply hnotA; rw [hA_pair]; intro u hu
    rcases mem_insert.mp hu with rfl | hu; exacts [hxL, (mem_singleton.mp hu) ▸ hyL]
  have h𝒬₃_img : (𝒬₃.erase {x}).image (insert y) ⊆ 𝒬₁ := fun M hM ↦ by
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hM
    have h3 := hcard3_er L hL; obtain ⟨_, hL3⟩ := mem_erase.mp hL
    have hyL := hy_notMem L hL3; obtain ⟨hL𝒬, _⟩ := mem_filter.mp hL3
    obtain ⟨hLx, hLB⟩ := mem_sdiff.mp hL𝒬; obtain ⟨hLK, hxL⟩ := mem_filter.mp hLx
    have hA_sub : A ⊆ insert y L := by
      rw [hA_pair]; intro u hu; rcases mem_insert.mp hu with rfl | hu
      exacts [mem_insert_of_mem hxL, (mem_singleton.mp hu) ▸ mem_insert_self y L]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (hAK hy_mem.2) (mem_powerset.mp hLK)),
        mem_insert_of_mem hxL⟩, fun hinsB ↦ hLB (𝔅₁.down_closed hinsB (subset_insert y L)
          (by omega))⟩, hA_sub, by rw [card_insert_of_notMem hyL]; omega⟩
  have hinj₃ : Set.InjOn (insert y) ((𝒬₃.erase {x}) : Set (Finset α)) := fun L₁ h₁ L₂ h₂ hEq ↦ by
    rw [mem_coe, mem_erase] at h₁ h₂
    have hEr := congrArg (·.erase y) hEq
    rwa [erase_insert (hy_notMem L₁ h₁.2), erase_insert (hy_notMem L₂ h₂.2)] at hEr
  have h𝒬₃_er_le : #(𝒬₃.erase {x}) ≤ ε :=
    (card_image_of_injOn hinj₃ ▸ card_le_card h𝒬₃_img).trans h𝒬₁_le
  have h𝒬₃_le : #𝒬₃ ≤ ε + 1 := by
    by_cases hx3 : ({x} : Finset α) ∈ 𝒬₃
    · have := card_erase_add_one hx3; omega
    · rw [erase_eq_of_notMem hx3] at h𝒬₃_er_le; omega
  have h𝒬_sub : 𝒬 ⊆ 𝒬₁ ∪ (𝒬₂ ∪ 𝒬₃) := fun L hL ↦ by
    by_cases hAL : A ⊆ L
    · by_cases h4 : 4 ≤ #L
      · exact mem_union_left _ (mem_filter.mpr ⟨hL, hAL, h4⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hL, hAL, by omega⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hL, hAL⟩))
  have h𝒬_le_sum : #𝒬 ≤ #𝒬₁ + (#𝒬₂ + #𝒬₃) :=
    (card_le_card h𝒬_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h𝒬_2m := hK.card_filter_mem_sdiff_le hm (hAK hx)
  change #𝒬 ≤ 2 * m - 1 at h𝒬_2m
  exact ⟨hcard3_er, h𝒬₃_er_le, h𝒬₃_le, by omega⟩

end PeelingCaseTwoErratum

end MountainProof

end Papers.arxiv_2501_01294
