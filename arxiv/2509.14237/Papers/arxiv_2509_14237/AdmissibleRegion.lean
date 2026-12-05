module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leah Hoogstra, Katherine Slyman, Bjorn
   Sandstede, "Quantitative metrics for trait and identity distributions", arXiv:2509.14237
   (v1), https://arxiv.org/abs/2509.14237. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2509_14237.AdmissibleSegments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Trait Attainable Region Characterization (Lemma 2, Part 2)

Formalizes the bottom horizontal boundary segment $L_{35} = \overline{Q_5 P_3}$ of the two-trait
attainable region $\mathcal{A}$, the existence, uniqueness, and bounds for the vertex coordinate
$q_5$, the complete statement of Lemma 2, and an explicit equal-trait
counterexample ($v_1 = v_2 = 2$) showing that $\frac{(v_1 - 1)v_2}{C - 1} = q_5 = \frac{2}{3}$
when $v_1 = v_2$.

## Main declarations

- `Papers.arxiv_2509_14237.minSharedIdentityDists`: probability distributions attaining
  $\mathcal{S}(p) = \mathcal{S}_{\min}$.
- `Papers.arxiv_2509_14237.q5Coord`, `Papers.arxiv_2509_14237.vertexQ5`: the unique left
  endpoint $q_5$ of the bottom edge $L_{35}$ and vertex $Q_5 = (q_5, \mathcal{S}_{\min})$.
- `Papers.arxiv_2509_14237.segment_Q5_P3_subset_attainableRegion`: realization of $L_{35}$.
- `Papers.arxiv_2509_14237.lemma_admissible`: complete formalization of Lemma 2.
- `Papers.arxiv_2509_14237.counterexample_lemma_admissible_equal_traits`: counterexample at
  $v_1 = v_2 = 2$ where $q_5 = \frac{(v_1 - 1)v_2}{C - 1} = \frac{2}{3}$.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:definitions`, Lemma
  `lemma:admissible`, Figure `subfig:lemma2viz`) and Section 4 (`sec:proofs`).
-/

@[expose] public section

namespace Papers.arxiv_2509_14237

open scoped BigOperators
open Finset

/-! ### Continuity and Bottom-Edge Distributions ($\mathcal{S}(p) = \mathcal{S}_{\min}$) -/

lemma continuous_intersectionalDiversity (v : Fin 2 → ℕ) :
    Continuous (intersectionalDiversity v) := by
  have heq : intersectionalDiversity v = fun p ↦
      ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        (1 - ∑ c : AggregateIdentity v, (p c) ^ 2) :=
    funext fun p ↦ intersectionalDiversity_def v p
  rw [heq]
  fun_prop

lemma continuous_sharedIdentity (v : Fin 2 → ℕ) :
    Continuous (sharedIdentity v) := by
  have heq : sharedIdentity v = fun p ↦
      (1 / (2 : ℝ)) * ∑ t : Fin 2, ∑ w : Fin (v t),
        (∑ c : AggregateIdentity v with c t = w, p c) ^ 2 := by
    funext p
    rw [sharedIdentity_def]
    simp only [traitMarginal_def]
    norm_num
  rw [heq]
  fun_prop

/-- The set of probability distributions on $\boldsymbol{\mathcal{C}}$ attaining the minimum
shared identity $\mathcal{S}(p) = \mathcal{S}_{\min}$. -/
def minSharedIdentityDists (v : Fin 2 → ℕ) : Set (AggregateIdentity v → ℝ) :=
  {p | ProbabilityTheory.IsProbDist p ∧ sharedIdentity v p = sharedIdentityMin v}

lemma sharedIdentity_sub_min_two {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t)
    {p : AggregateIdentity v → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    sharedIdentity v p - sharedIdentityMin v =
      (1 / 2 : ℝ) *
        ((∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀ - 1 / (v 0 : ℝ)) ^ 2) +
          (∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁ - 1 / (v 1 : ℝ)) ^ 2)) := by
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv 0)
  have hv1pos : (0 : ℝ) < (v 1 : ℝ) := Nat.cast_pos.mpr (hv 1)
  have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
  have hv1ne : (v 1 : ℝ) ≠ 0 := ne_of_gt hv1pos
  have hsum0 : ∑ w₀ : Fin (v 0), traitMarginal v p 0 w₀ = 1 :=
    (sum_traitMarginal v p 0).trans hp.sum_eq_one
  have hsum1 : ∑ w₁ : Fin (v 1), traitMarginal v p 1 w₁ = 1 :=
    (sum_traitMarginal v p 1).trans hp.sum_eq_one
  have hsq0 : ∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀ - 1 / (v 0 : ℝ)) ^ 2 =
      (∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀) ^ 2) - 1 / (v 0 : ℝ) := by
    have hexp : ∀ w₀ : Fin (v 0), (traitMarginal v p 0 w₀ - 1 / (v 0 : ℝ)) ^ 2 =
        (traitMarginal v p 0 w₀) ^ 2 - 2 * (1 / (v 0 : ℝ)) * traitMarginal v p 0 w₀ +
          (1 / (v 0 : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsq1 : ∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁ - 1 / (v 1 : ℝ)) ^ 2 =
      (∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁) ^ 2) - 1 / (v 1 : ℝ) := by
    have hexp : ∀ w₁ : Fin (v 1), (traitMarginal v p 1 w₁ - 1 / (v 1 : ℝ)) ^ 2 =
        (traitMarginal v p 1 w₁) ^ 2 - 2 * (1 / (v 1 : ℝ)) * traitMarginal v p 1 w₁ +
          (1 / (v 1 : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [sharedIdentity_two_eq, sharedIdentityMin_two hv, hsq0, hsq1, numAggregateIdentities_two,
    Nat.cast_mul]
  field_simp
  ring

/-- A probability distribution $p$ achieves $\mathcal{S}(p) = \mathcal{S}_{\min}$ if and only if
both trait marginals are uniform. -/
theorem mem_minSharedIdentityDists_iff_marginals {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t)
    {p : AggregateIdentity v → ℝ} :
    p ∈ minSharedIdentityDists v ↔
      ProbabilityTheory.IsProbDist p ∧
      (∀ w₀ : Fin (v 0), traitMarginal v p 0 w₀ = 1 / (v 0 : ℝ)) ∧
      (∀ w₁ : Fin (v 1), traitMarginal v p 1 w₁ = 1 / (v 1 : ℝ)) := by
  constructor
  · rintro ⟨hp, hS⟩
    refine ⟨hp, ?_, ?_⟩
    · have hdiff := sharedIdentity_sub_min_two hv hp
      rw [hS, sub_self] at hdiff
      have h0 : 0 ≤ ∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀ - 1 / (v 0 : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : 0 ≤ ∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁ - 1 / (v 1 : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum0 : ∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀ - 1 / (v 0 : ℝ)) ^ 2 = 0 := by
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum0
      intro w₀
      have hsq := hsum0 w₀ (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · have hdiff := sharedIdentity_sub_min_two hv hp
      rw [hS, sub_self] at hdiff
      have h0 : 0 ≤ ∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀ - 1 / (v 0 : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : 0 ≤ ∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁ - 1 / (v 1 : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum1 : ∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁ - 1 / (v 1 : ℝ)) ^ 2 = 0 := by
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum1
      intro w₁
      have hsq := hsum1 w₁ (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨hp, hm0, hm1⟩
    refine ⟨hp, ?_⟩
    have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv 0)
    have hv1pos : (0 : ℝ) < (v 1 : ℝ) := Nat.cast_pos.mpr (hv 1)
    have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
    have hv1ne : (v 1 : ℝ) ≠ 0 := ne_of_gt hv1pos
    rw [sharedIdentity_two_eq, sharedIdentityMin_two hv, numAggregateIdentities_two, Nat.cast_mul]
    simp_rw [hm0, hm1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

private noncomputable def uniformDist2 (v : Fin 2 → ℕ) (_c : AggregateIdentity v) : ℝ :=
  1 / (numAggregateIdentities v : ℝ)

private lemma uniformDist2_mem_minSharedIdentityDists {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t) :
    uniformDist2 v ∈ minSharedIdentityDists v := by
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv 0)
  have hv1pos : (0 : ℝ) < (v 1 : ℝ) := Nat.cast_pos.mpr (hv 1)
  have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
  have hv1ne : (v 1 : ℝ) ≠ 0 := ne_of_gt hv1pos
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by rw [hC_eq]; positivity
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := ne_of_gt hCpos
  rw [mem_minSharedIdentityDists_iff_marginals hv]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ one_div_nonneg.mpr (le_of_lt hCpos), ?_⟩
    simp only [uniformDist2, Finset.sum_const, Finset.card_univ, card_aggregateIdentity,
      nsmul_eq_mul]
    change (numAggregateIdentities v : ℝ) * (1 / (numAggregateIdentities v : ℝ)) = 1
    field_simp
  · intro w₀
    rw [traitMarginal_two_zero]
    simp only [uniformDist2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hC_eq]
    field_simp
  · intro w₁
    rw [traitMarginal_two_one]
    simp only [uniformDist2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hC_eq]
    field_simp

private lemma intersectionalDiversity_uniformDist2 {v : Fin 2 → ℕ}
    (hC : 1 < numAggregateIdentities v) :
    intersectionalDiversity v (uniformDist2 v) = 1 := by
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := by linarith
  have hCsub : (numAggregateIdentities v : ℝ) - 1 ≠ 0 := by linarith
  rw [intersectionalDiversity_def]
  simp only [uniformDist2, Finset.sum_const, Finset.card_univ, card_aggregateIdentity, nsmul_eq_mul]
  change ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
    (1 - (numAggregateIdentities v : ℝ) * (1 / (numAggregateIdentities v : ℝ)) ^ 2) = 1
  field_simp

theorem nonempty_minSharedIdentityDists {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t) :
    (minSharedIdentityDists v).Nonempty :=
  ⟨uniformDist2 v, uniformDist2_mem_minSharedIdentityDists hv⟩

theorem convex_minSharedIdentityDists {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t) :
    Convex ℝ (minSharedIdentityDists v) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_minSharedIdentityDists_iff_marginals hv] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hp₁d, hm₁0, hm₁1⟩
  rcases hp₂ with ⟨hp₂d, hm₂0, hm₂1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp₁d.nonneg c)) (mul_nonneg hb (hp₂d.nonneg c))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp₁d.sum_eq_one, hp₂d.sum_eq_one]
      linarith
  · intro w₀
    simp only [traitMarginal_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    change a * traitMarginal v p₁ 0 w₀ + b * traitMarginal v p₂ 0 w₀ = 1 / (v 0 : ℝ)
    rw [hm₁0 w₀, hm₂0 w₀]
    calc a * (1 / (v 0 : ℝ)) + b * (1 / (v 0 : ℝ)) = (a + b) * (1 / (v 0 : ℝ)) := by ring
      _ = 1 / (v 0 : ℝ) := by rw [hab, one_mul]
  · intro w₁
    simp only [traitMarginal_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    change a * traitMarginal v p₁ 1 w₁ + b * traitMarginal v p₂ 1 w₁ = 1 / (v 1 : ℝ)
    rw [hm₁1 w₁, hm₂1 w₁]
    calc a * (1 / (v 1 : ℝ)) + b * (1 / (v 1 : ℝ)) = (a + b) * (1 / (v 1 : ℝ)) := by ring
      _ = 1 / (v 1 : ℝ) := by rw [hab, one_mul]

theorem isCompact_minSharedIdentityDists (v : Fin 2 → ℕ) :
    IsCompact (minSharedIdentityDists v) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : AggregateIdentity v ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : minSharedIdentityDists v ⊆
      Set.pi Set.univ (fun _ : AggregateIdentity v ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp c _
    exact ⟨hp.1.nonneg c, hp.1.le_one c⟩
  have hsum_cont :
      Continuous (fun p : AggregateIdentity v → ℝ ↦ ∑ c : AggregateIdentity v, p c) := by
    fun_prop
  have hclosed : IsClosed (minSharedIdentityDists v) := by
    have heq : minSharedIdentityDists v =
        (⋂ c : AggregateIdentity v, {p | 0 ≤ p c}) ∩
        {p | ∑ c : AggregateIdentity v, p c = 1} ∩
        {p | sharedIdentity v p = sharedIdentityMin v} := by
      ext p
      simp only [minSharedIdentityDists, ProbabilityTheory.isProbDist_iff, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun c ↦ isClosed_le continuous_const (continuous_apply c)
    · exact isClosed_eq hsum_cont continuous_const
    · exact isClosed_eq (continuous_sharedIdentity v) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-! ### Vertex $Q_5 = (q_5, \mathcal{S}_{\min})$ and Bottom Segment $L_{35}$ -/

/-- The minimum diversity coordinate $q_5 := \inf\{\mathcal{D}(p) : \mathcal{S}(p) =
\mathcal{S}_{\min}\}$ defining the bottom-left vertex $Q_5 = (q_5, \mathcal{S}_{\min})$ of
Lemma 2. -/
noncomputable def q5Coord (v : Fin 2 → ℕ) : ℝ :=
  sInf ((intersectionalDiversity v) '' (minSharedIdentityDists v))

/-- Vertex $Q_5 = (q_5, \mathcal{S}_{\min})$ of Lemma 2. -/
noncomputable def vertexQ5 (v : Fin 2 → ℕ) : ℝ × ℝ :=
  (q5Coord v, sharedIdentityMin v)

lemma exists_minSharedIdentityDist_q5Coord {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t) :
    ∃ p₅ ∈ minSharedIdentityDists v, intersectionalDiversity v p₅ = q5Coord v := by
  have hcomp : IsCompact ((intersectionalDiversity v) '' (minSharedIdentityDists v)) :=
    (isCompact_minSharedIdentityDists v).image (continuous_intersectionalDiversity v)
  have hne : ((intersectionalDiversity v) '' (minSharedIdentityDists v)).Nonempty :=
    (nonempty_minSharedIdentityDists hv).image _
  rcases hcomp.sInf_mem hne with ⟨p₅, hp₅, hD⟩
  exact ⟨p₅, hp₅, hD⟩

theorem vertexQ5_mem_attainableRegion {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t) :
    vertexQ5 v ∈ attainableRegion v := by
  rcases exists_minSharedIdentityDist_q5Coord hv with ⟨p₅, hp₅, hD⟩
  exact ⟨p₅, hp₅.1, hD, hp₅.2⟩

theorem q5Coord_le_one {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t)
    (hC : 1 < numAggregateIdentities v) :
    q5Coord v ≤ 1 := by
  have hcomp : IsCompact ((intersectionalDiversity v) '' (minSharedIdentityDists v)) :=
    (isCompact_minSharedIdentityDists v).image (continuous_intersectionalDiversity v)
  have hmem : (1 : ℝ) ∈ (intersectionalDiversity v) '' (minSharedIdentityDists v) :=
    ⟨uniformDist2 v, uniformDist2_mem_minSharedIdentityDists hv,
      intersectionalDiversity_uniformDist2 hC⟩
  exact csInf_le hcomp.bddBelow hmem

/-- Lower bound $q_5 \ge \frac{v_1 (v_2 - 1)}{C - 1}$ for all $1 < v_1 \le v_2$. -/
theorem q5Coord_ge_P2_fst {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1) :
    ((v 0 : ℝ) * ((v 1 : ℝ) - 1)) / ((numAggregateIdentities v : ℝ) - 1) ≤ q5Coord v := by
  have hv_pos : ∀ t, 0 < v t := by
    intro t; fin_cases t
    · exact Nat.zero_lt_of_lt hv0
    · exact Nat.zero_lt_of_lt (lt_of_lt_of_le hv0 hle)
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le hv0 hle)
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by
    have : 1 < v 0 * v 1 := by nlinarith
    rw [numAggregateIdentities_two]; exact_mod_cast this
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by positivity
  have hCsub : (numAggregateIdentities v : ℝ) - 1 ≠ 0 := by linarith
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  rcases exists_minSharedIdentityDist_q5Coord hv_pos with ⟨p₅, hp₅, hD⟩
  rw [mem_minSharedIdentityDists_iff_marginals hv_pos] at hp₅
  rcases hp₅ with ⟨hp₅d, _, hm1⟩
  have hsq_le : ∑ c : AggregateIdentity v, p₅ c ^ 2 ≤ 1 / (v 1 : ℝ) := by
    rw [sum_aggregateIdentity_two]
    have hcell : ∀ w₀ : Fin (v 0), ∀ w₁ : Fin (v 1),
        p₅ (mkIdentity2 v w₀ w₁) ^ 2 ≤ (1 / (v 1 : ℝ)) * p₅ (mkIdentity2 v w₀ w₁) := by
      intro w₀ w₁
      have h0 : 0 ≤ p₅ (mkIdentity2 v w₀ w₁) := hp₅d.nonneg _
      have hle1 : p₅ (mkIdentity2 v w₀ w₁) ≤ 1 / (v 1 : ℝ) := by
        calc p₅ (mkIdentity2 v w₀ w₁)
            ≤ ∑ w₀' : Fin (v 0), p₅ (mkIdentity2 v w₀' w₁) :=
              Finset.single_le_sum (f := fun w₀' : Fin (v 0) ↦ p₅ (mkIdentity2 v w₀' w₁))
                (fun w₀' _ ↦ hp₅d.nonneg _) (Finset.mem_univ w₀)
          _ = traitMarginal v p₅ 1 w₁ := (traitMarginal_two_one v p₅ w₁).symm
          _ = 1 / (v 1 : ℝ) := hm1 w₁
      nlinarith
    calc ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), p₅ (mkIdentity2 v w₀ w₁) ^ 2
        ≤ ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1),
            (1 / (v 1 : ℝ)) * p₅ (mkIdentity2 v w₀ w₁) :=
          Finset.sum_le_sum fun w₀ _ ↦ Finset.sum_le_sum fun w₁ _ ↦ hcell w₀ w₁
      _ = (1 / (v 1 : ℝ)) * ∑ c : AggregateIdentity v, p₅ c := by
          rw [sum_aggregateIdentity_two, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₀ _ ↦ (Finset.mul_sum ..).symm
      _ = 1 / (v 1 : ℝ) := by rw [hp₅d.sum_eq_one, mul_one]
  rw [← hD, intersectionalDiversity_def]
  have hfac : 0 ≤ (numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1) :=
    div_nonneg (le_of_lt hCpos) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hsq_le 1) hfac
  have hid :
      ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        (1 - 1 / (v 1 : ℝ)) =
      ((v 0 : ℝ) * ((v 1 : ℝ) - 1)) / ((numAggregateIdentities v : ℝ) - 1) := by
    rw [hC_eq] at hCsub ⊢
    field_simp
  linarith

/-- Non-strict lower bound $\frac{(v_1 - 1) v_2}{C - 1} \le q_5$ for all $1 < v_1 \le v_2$, and
strict lower bound $\frac{(v_1 - 1) v_2}{C - 1} < q_5$ whenever $1 < v_1 < v_2$. -/
theorem q5Coord_lower_bounds {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1) :
    (((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) ≤ q5Coord v ∧
    (v 0 < v 1 →
      (((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) < q5Coord v) := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hvle' : (v 0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast hle
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by
    have : 1 < v 0 * v 1 := by nlinarith
    rw [numAggregateIdentities_two]; exact_mod_cast this
  have hCsub_pos : 0 < (numAggregateIdentities v : ℝ) - 1 := by linarith
  have hP2 := q5Coord_ge_P2_fst hv0 hle
  have hdiff :
      ((v 0 : ℝ) * ((v 1 : ℝ) - 1)) / ((numAggregateIdentities v : ℝ) - 1) -
      (((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) =
      ((v 1 : ℝ) - (v 0 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) := by
    ring
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ ((v 1 : ℝ) - (v 0 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) :=
      div_nonneg (by linarith) (le_of_lt hCsub_pos)
    linarith
  · intro hlt
    have hvlt' : (v 0 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hlt
    have hpos : 0 < ((v 1 : ℝ) - (v 0 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) :=
      div_pos (by linarith) hCsub_pos
    linarith

private noncomputable def checkerboardPerturbDist (v : Fin 2 → ℕ)
    (c : AggregateIdentity v) : ℝ :=
  1 / (numAggregateIdentities v : ℝ) +
    if ((c 0).1 = 0 ∧ (c 1).1 = 0) ∨ ((c 0).1 = 1 ∧ (c 1).1 = 1) then
      1 / (numAggregateIdentities v : ℝ)
    else if ((c 0).1 = 0 ∧ (c 1).1 = 1) ∨ ((c 0).1 = 1 ∧ (c 1).1 = 0) then
      -(1 / (numAggregateIdentities v : ℝ))
    else 0

private lemma sum_fin_ite_zero_one {n : ℕ} (hn : 1 < n) (a b c : ℝ) :
    ∑ w : Fin n, (if w.1 = 0 then a else if w.1 = 1 then b else c) =
      a + b + ((n : ℝ) - 2) * c := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, hn⟩
  have hne : z₀ ≠ z₁ := by intro h; have := congrArg Fin.val h; simp [z₀, z₁] at this
  have hsplit : ∀ w : Fin n,
      (if w.1 = 0 then a else if w.1 = 1 then b else c) =
        (if w = z₀ then a else 0) + (if w = z₁ then b else 0) +
          (if w ≠ z₀ ∧ w ≠ z₁ then c else 0) := by
    intro w
    by_cases hw0 : w = z₀
    · subst hw0; simp [z₀, z₁]
    · by_cases hw1 : w = z₁
      · subst hw1; simp [z₀, z₁]
      · have hv0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
        have hv1 : w.1 ≠ 1 := fun h ↦ hw1 (Fin.ext h)
        simp [hw0, hw1, hv0, hv1]
  have h1 : ∑ w : Fin n, (if w = z₀ then a else 0) = a := by simp
  have h2 : ∑ w : Fin n, (if w = z₁ then b else 0) = b := by simp
  have h3 : ∑ w : Fin n, (if w ≠ z₀ ∧ w ≠ z₁ then c else 0) = ((n : ℝ) - 2) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : Finset.univ.filter (fun w : Fin n ↦ w ≠ z₀ ∧ w ≠ z₁) =
        (Finset.univ.erase z₀).erase z₁ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have hz1_mem : z₁ ∈ Finset.univ.erase z₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [hfilt, Finset.card_erase_of_mem hz1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n - 1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]

private lemma sum_fin_ite_one_zero {n : ℕ} (hn : 1 < n) (a b c : ℝ) :
    ∑ w : Fin n, (if w.1 = 1 then a else if w.1 = 0 then b else c) =
      b + a + ((n : ℝ) - 2) * c := by
  have heq : ∀ w : Fin n,
      (if w.1 = 1 then a else if w.1 = 0 then b else c) =
        (if w.1 = 0 then b else if w.1 = 1 then a else c) := by
    intro w
    by_cases h0 : w.1 = 0 <;> simp [h0]
  simp_rw [heq]
  exact sum_fin_ite_zero_one hn b a c

private lemma checkerboardPerturbDist_mem_minSharedIdentityDists {v : Fin 2 → ℕ}
    (hv0 : 1 < v 0) (hv1 : 1 < v 1) :
    checkerboardPerturbDist v ∈ minSharedIdentityDists v := by
  have hv_pos : ∀ t, 0 < v t := by
    intro t; fin_cases t
    · exact Nat.zero_lt_of_lt hv0
    · exact Nat.zero_lt_of_lt hv1
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv_pos 0)
  have hv1pos : (0 : ℝ) < (v 1 : ℝ) := Nat.cast_pos.mpr (hv_pos 1)
  have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
  have hv1ne : (v 1 : ℝ) ≠ 0 := ne_of_gt hv1pos
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by rw [hC_eq]; positivity
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := ne_of_gt hCpos
  have hrow : ∀ w₀ : Fin (v 0),
      ∑ w₁ : Fin (v 1), checkerboardPerturbDist v (mkIdentity2 v w₀ w₁) = 1 / (v 0 : ℝ) := by
    intro w₀
    by_cases hw0 : w₀.1 = 0
    · suffices h :
          (∑ w₁ : Fin (v 1),
            (1 / (numAggregateIdentities v : ℝ) +
              if w₁.1 = 0 then 1 / (numAggregateIdentities v : ℝ)
              else if w₁.1 = 1 then -(1 / (numAggregateIdentities v : ℝ))
              else 0)) = 1 / (v 0 : ℝ) by
        simpa [checkerboardPerturbDist, hw0] using h
      rw [Finset.sum_add_distrib, sum_fin_ite_zero_one hv1, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hC_eq]
      field_simp
      ring
    · by_cases hw01 : w₀.1 = 1
      · suffices h :
            (∑ w₁ : Fin (v 1),
              (1 / (numAggregateIdentities v : ℝ) +
                if w₁.1 = 1 then 1 / (numAggregateIdentities v : ℝ)
                else if w₁.1 = 0 then -(1 / (numAggregateIdentities v : ℝ))
                else 0)) = 1 / (v 0 : ℝ) by
          simpa [checkerboardPerturbDist, hw0, hw01] using h
        rw [Finset.sum_add_distrib, sum_fin_ite_one_zero hv1, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hC_eq]
        field_simp
        ring
      · suffices h :
            (∑ _w₁ : Fin (v 1), 1 / (numAggregateIdentities v : ℝ)) = 1 / (v 0 : ℝ) by
          simpa [checkerboardPerturbDist, hw0, hw01] using h
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC_eq]
        field_simp
  rw [mem_minSharedIdentityDists_iff_marginals hv_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun c ↦ ?_, ?_⟩
    · simp only [checkerboardPerturbDist]
      split_ifs <;> linarith [one_div_nonneg.mpr (le_of_lt hCpos)]
    · rw [sum_aggregateIdentity_two]
      simp_rw [hrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  · intro w₀
    rw [traitMarginal_two_zero]
    exact hrow w₀
  · intro w₁
    rw [traitMarginal_two_one]
    by_cases hw1 : w₁.1 = 0
    · suffices h :
          (∑ w₀ : Fin (v 0),
            (1 / (numAggregateIdentities v : ℝ) +
              if w₀.1 = 0 then 1 / (numAggregateIdentities v : ℝ)
              else if w₀.1 = 1 then -(1 / (numAggregateIdentities v : ℝ))
              else 0)) = 1 / (v 1 : ℝ) by
        simpa [checkerboardPerturbDist, hw1] using h
      rw [Finset.sum_add_distrib, sum_fin_ite_zero_one hv0, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hC_eq]
      field_simp
      ring
    · by_cases hw11 : w₁.1 = 1
      · suffices h :
            (∑ w₀ : Fin (v 0),
              (1 / (numAggregateIdentities v : ℝ) +
                if w₀.1 = 1 then 1 / (numAggregateIdentities v : ℝ)
                else if w₀.1 = 0 then -(1 / (numAggregateIdentities v : ℝ))
                else 0)) = 1 / (v 1 : ℝ) by
          simpa [checkerboardPerturbDist, hw1, hw11] using h
        rw [Finset.sum_add_distrib, sum_fin_ite_one_zero hv0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hC_eq]
        field_simp
        ring
      · suffices h :
            (∑ _w₀ : Fin (v 0), 1 / (numAggregateIdentities v : ℝ)) = 1 / (v 1 : ℝ) by
          simpa [checkerboardPerturbDist, hw1, hw11] using h
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC_eq]
        field_simp

/-- Strict upper bound $q_5 < 1$ for all $1 < v_1 \le v_2$. -/
theorem q5Coord_lt_one {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 1 < v 1) :
    q5Coord v < 1 := by
  have hv0_2 : (2 : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
  have hv1_2 : (2 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast hv1
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hC4 : (4 : ℝ) ≤ (numAggregateIdentities v : ℝ) := by rw [hC_eq]; nlinarith
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by linarith
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by positivity
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := ne_of_gt hCpos
  have hCsub : 0 < (numAggregateIdentities v : ℝ) - 1 := by linarith
  have hcomp : IsCompact ((intersectionalDiversity v) '' (minSharedIdentityDists v)) :=
    (isCompact_minSharedIdentityDists v).image (continuous_intersectionalDiversity v)
  have hmem := checkerboardPerturbDist_mem_minSharedIdentityDists hv0 hv1
  have hle : q5Coord v ≤ intersectionalDiversity v (checkerboardPerturbDist v) :=
    csInf_le hcomp.bddBelow ⟨checkerboardPerturbDist v, hmem, rfl⟩
  let C : ℝ := (numAggregateIdentities v : ℝ)
  let d₀ : AggregateIdentity v → ℝ := fun c ↦ checkerboardPerturbDist v c - 1 / C
  have hd₀_sum : ∑ c : AggregateIdentity v, d₀ c = 0 := by
    simp only [d₀, Finset.sum_sub_distrib, hmem.1.sum_eq_one, Finset.sum_const, Finset.card_univ,
      card_aggregateIdentity, nsmul_eq_mul]
    change 1 - C * (1 / C) = 0
    have hCne' : C ≠ 0 := hCne
    field_simp; ring
  have hsq_exp : ∑ c : AggregateIdentity v, (checkerboardPerturbDist v c) ^ 2 =
      1 / C + ∑ c : AggregateIdentity v, d₀ c ^ 2 := by
    have hcell : ∀ c : AggregateIdentity v,
        (checkerboardPerturbDist v c) ^ 2 = (1 / C) ^ 2 + 2 * (1 / C) * d₀ c + d₀ c ^ 2 := by
      intro c; simp only [d₀]; ring
    simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum, hd₀_sum, mul_zero,
      Finset.sum_const, Finset.card_univ, card_aggregateIdentity, nsmul_eq_mul]
    change C * (1 / C) ^ 2 + 0 + ∑ c : AggregateIdentity v, d₀ c ^ 2 = _
    have hCne' : C ≠ 0 := hCne
    field_simp; ring
  let z₀₀ : AggregateIdentity v := mkIdentity2 v ⟨0, by omega⟩ ⟨0, by omega⟩
  have hsq_gt : 1 / (numAggregateIdentities v : ℝ) <
      ∑ c : AggregateIdentity v, (checkerboardPerturbDist v c) ^ 2 := by
    have hsplit : ∑ c : AggregateIdentity v, d₀ c ^ 2 =
        d₀ z₀₀ ^ 2 + ∑ c ∈ Finset.univ.erase z₀₀, d₀ c ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀₀)).symm
    have hz₀₀ : d₀ z₀₀ = 1 / C := by
      simp [d₀, checkerboardPerturbDist, z₀₀, mkIdentity2_zero, mkIdentity2_one, C]
    have herase_nonneg : 0 ≤ ∑ c ∈ Finset.univ.erase z₀₀, d₀ c ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hz₀₀_pos : 0 < (1 / C) ^ 2 := sq_pos_of_pos (one_div_pos.mpr hCpos)
    change 1 / C < ∑ c : AggregateIdentity v, (checkerboardPerturbDist v c) ^ 2
    rw [hsq_exp, hsplit, hz₀₀]
    linarith
  have hD_lt : intersectionalDiversity v (checkerboardPerturbDist v) < 1 := by
    rw [intersectionalDiversity_def]
    have h1 : 1 - ∑ c : AggregateIdentity v, (checkerboardPerturbDist v c) ^ 2 <
        ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) := by
      have : ((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ) =
          1 - 1 / (numAggregateIdentities v : ℝ) := by field_simp
      linarith
    calc ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
          (1 - ∑ c : AggregateIdentity v, (checkerboardPerturbDist v c) ^ 2)
        < ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
            (((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ)) :=
          mul_lt_mul_of_pos_left h1 (div_pos hCpos hCsub)
      _ = 1 := by field_simp
  linarith

private lemma vertexP3_eq (v : Fin 2 → ℕ) :
    vertexP3 v = (1, ((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ))) := rfl

/-- Every point on the bottom segment $L_{35} = \overline{Q_5 P_3}$ is attained by a probability
distribution in `minSharedIdentityDists v`. -/
theorem segment_Q5_P3_subset_attainableRegion {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t)
    (hC : 1 < numAggregateIdentities v) :
    segment ℝ (vertexQ5 v) (vertexP3 v) ⊆ attainableRegion v := by
  rcases exists_minSharedIdentityDist_q5Coord hv with ⟨p₅, hp₅, hD₅⟩
  have hu := uniformDist2_mem_minSharedIdentityDists hv
  have hDu := intersectionalDiversity_uniformDist2 hC
  have hq5_le_1 : q5Coord v ≤ 1 := q5Coord_le_one hv hC
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  have hq1_mem : (a • vertexQ5 v + b • vertexP3 v).1 ∈ Set.Icc (q5Coord v) 1 := by
    simp only [vertexQ5, vertexP3_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one]
    constructor <;> nlinarith
  have hq2_eq : (a • vertexQ5 v + b • vertexP3 v).2 = sharedIdentityMin v := by
    simp only [vertexQ5, vertexP3_eq, sharedIdentityMin_two hv, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul]
    calc a * (((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ))) +
          b * (((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ)))
        = (a + b) * (((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ))) := by ring
      _ = ((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ)) := by rw [hab, one_mul]
  let f : ℝ → ℝ := fun t ↦ intersectionalDiversity v ((1 - t) • p₅ + t • uniformDist2 v)
  have hf_cont : Continuous f := by
    refine (continuous_intersectionalDiversity v).comp ?_
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf0 : f 0 = q5Coord v := by simp [f, hD₅]
  have hf1 : f 1 = 1 := by simp [f, hDu]
  have hivt := intermediate_value_Icc (zero_le_one (α := ℝ)) hf_cont.continuousOn
  rw [hf0, hf1] at hivt
  rcases hivt hq1_mem with ⟨t, ⟨ht0, ht1⟩, hft⟩
  have hp_mem : (1 - t) • p₅ + t • uniformDist2 v ∈ minSharedIdentityDists v :=
    convex_minSharedIdentityDists hv hp₅ hu (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  exact ⟨(1 - t) • p₅ + t • uniformDist2 v, hp_mem.1, hft, hp_mem.2.trans hq2_eq.symm⟩

/-- Exact characterization of the bottom horizontal fiber of $\mathcal{A}$ at
$\mathcal{S} = \mathcal{S}_{\min}$ and uniqueness of $q_5$. -/
theorem attainableRegion_bottom_fiber_eq {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t)
    (hC : 1 < numAggregateIdentities v) :
    attainableRegion v ∩ {q : ℝ × ℝ | q.2 = sharedIdentityMin v} =
      segment ℝ (vertexQ5 v) (vertexP3 v) := by
  have hq5_le_1 : q5Coord v ≤ 1 := q5Coord_le_one hv hC
  ext ⟨d, s⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hp, rfl, rfl⟩, hS⟩
    have hp_min : p ∈ minSharedIdentityDists v := ⟨hp, hS⟩
    have hcomp : IsCompact ((intersectionalDiversity v) '' (minSharedIdentityDists v)) :=
      (isCompact_minSharedIdentityDists v).image (continuous_intersectionalDiversity v)
    have hd_ge : q5Coord v ≤ intersectionalDiversity v p :=
      csInf_le hcomp.bddBelow ⟨p, hp_min, rfl⟩
    have hmem_poly : (intersectionalDiversity v p, sharedIdentity v p) ∈ admissiblePolygonR v :=
      attainableRegion_subset_admissiblePolygonR hv hC ⟨p, hp, rfl, rfl⟩
    have hd_le : intersectionalDiversity v p ≤ 1 := hmem_poly.1.2
    by_cases hq5_eq_1 : q5Coord v = 1
    · have hd1 : intersectionalDiversity v p = 1 := le_antisymm hd_le (hq5_eq_1 ▸ hd_ge)
      refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      simp [vertexQ5, hq5_eq_1, hd1, hS]
    · have hdenom : 0 < 1 - q5Coord v := by
        have : q5Coord v < 1 := lt_of_le_of_ne hq5_le_1 hq5_eq_1
        linarith
      have hdenom_ne : 1 - q5Coord v ≠ 0 := ne_of_gt hdenom
      let b : ℝ := (intersectionalDiversity v p - q5Coord v) / (1 - q5Coord v)
      let a : ℝ := 1 - b
      refine ⟨a, b, ?_, div_nonneg (by linarith) (le_of_lt hdenom), sub_add_cancel 1 b, ?_⟩
      · have hb_le : b ≤ 1 := by rw [div_le_one hdenom]; linarith
        linarith
      · simp only [vertexQ5, vertexP3_eq, sharedIdentityMin_two hv, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul, mul_one, a, b]
        ext
        · dsimp only
          field_simp
          ring
        · dsimp only
          rw [hS, sharedIdentityMin_two hv]
          field_simp
          ring
  · intro hmem
    refine ⟨segment_Q5_P3_subset_attainableRegion hv hC hmem, ?_⟩
    rcases hmem with ⟨a, b, _, _, hab, hq⟩
    have hsnd := congrArg Prod.snd hq
    simp only [vertexQ5, vertexP3_eq, sharedIdentityMin_two hv, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at hsnd
    calc s = a * (((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ))) +
            b * (((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ))) := hsnd.symm
      _ = (a + b) * (((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ))) := by ring
      _ = ((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ)) := by rw [hab, one_mul]
      _ = sharedIdentityMin v := (sharedIdentityMin_two hv).symm

/-- Uniqueness of the vertex coordinate $q_5$ in Lemma 2: any $q_5'$ for which the bottom
horizontal edge of $\mathcal{A}$ equals $\overline{(q_5', \mathcal{S}_{\min}) P_3}$ must equal
`q5Coord v`. -/
theorem q5Coord_unique {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t)
    (hC : 1 < numAggregateIdentities v) (q₅' : ℝ)
    (hseg : attainableRegion v ∩ {q : ℝ × ℝ | q.2 = sharedIdentityMin v} =
      segment ℝ (q₅', sharedIdentityMin v) (vertexP3 v)) :
    q₅' = q5Coord v := by
  have heq : segment ℝ (q₅', sharedIdentityMin v) (vertexP3 v) =
      segment ℝ (vertexQ5 v) (vertexP3 v) :=
    hseg.symm.trans (attainableRegion_bottom_fiber_eq hv hC)
  have hmem1 : (q₅', sharedIdentityMin v) ∈ segment ℝ (vertexQ5 v) (vertexP3 v) :=
    heq ▸ left_mem_segment ℝ (q₅', sharedIdentityMin v) (vertexP3 v)
  have hmem2 : vertexQ5 v ∈ segment ℝ (q₅', sharedIdentityMin v) (vertexP3 v) :=
    heq.symm ▸ left_mem_segment ℝ (vertexQ5 v) (vertexP3 v)
  rcases hmem1 with ⟨a₁, b₁, ha₁, hb₁, hab₁, hq₁⟩
  rcases hmem2 with ⟨a₂, b₂, ha₂, hb₂, hab₂, hq₂⟩
  have hq5_le_1 : q5Coord v ≤ 1 := q5Coord_le_one hv hC
  have h1 : q₅' = a₁ * q5Coord v + b₁ := by
    have := congrArg Prod.fst hq₁
    simpa [vertexQ5, vertexP3_eq] using this.symm
  have h2 : q5Coord v = a₂ * q₅' + b₂ := by
    have := congrArg Prod.fst hq₂
    simpa [vertexQ5, vertexP3_eq] using this.symm
  have hq5'_le_1 : q₅' ≤ 1 := by nlinarith
  have hge : q5Coord v ≤ q₅' := by nlinarith
  have hle : q₅' ≤ q5Coord v := by nlinarith
  linarith

/-! ### Complete Statement of Lemma 2 and Equal-Trait Counterexample -/

/-- **Lemma 2** (`\label{lemma:admissible}`, Section 2 & Section 4): complete characterization of
the attainable region $\mathcal{A}$ for $T = 2$ traits with $1 < v_1 \le v_2$. Every attainable
pair lies inside the Theorem 1 polygon $\mathcal{R}$ and satisfies the tight right-upper edge
bound; all four boundary segments $L_{12}, L_{23}, L_{35}, L_{14}$ lie in $\mathcal{A}$; the
bottom horizontal edge at $\mathcal{S} = \mathcal{S}_{\min}$ is uniquely
$L_{35} = \overline{Q_5 P_3}$ with $\frac{(v_1 - 1) v_2}{C - 1} \le q_5 < 1$ (and strict
inequality $\frac{(v_1 - 1) v_2}{C - 1} < q_5 < 1$ whenever $v_1 < v_2$); and $L_{12}, L_{14}$
lie on the upper and lower bound lines of Theorem 1(i). -/
theorem lemma_admissible {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1) :
    attainableRegion v ⊆ admissiblePolygonR v ∧
    (∀ q ∈ attainableRegion v,
      2 * (numAggregateIdentities v : ℝ) * q.2 ≤
        ((v 0 : ℝ) + (v 1 : ℝ)) + (v 1 : ℝ) * ((numAggregateIdentities v : ℝ) - 1) * (1 - q.1)) ∧
    segment ℝ vertexP1 (vertexP2 v) ⊆ attainableRegion v ∧
    segment ℝ (vertexP2 v) (vertexP3 v) ⊆ attainableRegion v ∧
    segment ℝ (vertexQ5 v) (vertexP3 v) ⊆ attainableRegion v ∧
    segment ℝ vertexP1 (vertexP4 v) ⊆ attainableRegion v ∧
    (attainableRegion v ∩ {q : ℝ × ℝ | q.2 = sharedIdentityMin v} =
      segment ℝ (vertexQ5 v) (vertexP3 v)) ∧
    (∀ q₅' : ℝ,
      attainableRegion v ∩ {q : ℝ × ℝ | q.2 = sharedIdentityMin v} =
        segment ℝ (q₅', sharedIdentityMin v) (vertexP3 v) → q₅' = q5Coord v) ∧
    ((((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) ≤ q5Coord v ∧
      q5Coord v < 1) ∧
    (v 0 < v 1 →
      (((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) < q5Coord v) ∧
    (∀ q ∈ segment ℝ vertexP1 (vertexP2 v),
      q.2 =
        1 - (((numAggregateIdentities v : ℝ) - 1) / (2 * (numAggregateIdentities v : ℝ))) * q.1) ∧
    (∀ q ∈ segment ℝ vertexP1 (vertexP4 v),
      q.2 = 1 - (((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ)) * q.1) := by
  have hv1 : 1 < v 1 := lt_of_lt_of_le hv0 hle
  have hv_pos : ∀ t, 0 < v t := by
    intro t; fin_cases t
    · exact Nat.zero_lt_of_lt hv0
    · exact Nat.zero_lt_of_lt hv1
  have hC : 1 < numAggregateIdentities v := by
    rw [numAggregateIdentities_two]; nlinarith
  have hq5 := q5Coord_lower_bounds hv0 hle
  exact ⟨
    attainableRegion_subset_admissiblePolygonR hv_pos hC,
    fun _ hq ↦ attainableRegion_right_upper_bound (hv_pos 0) hle hq,
    segment_P1_P2_subset_attainableRegion hv0 hv1,
    segment_P2_P3_subset_attainableRegion hv0 hv1,
    segment_Q5_P3_subset_attainableRegion hv_pos hC,
    segment_P1_P4_subset_attainableRegion hv0 hle,
    attainableRegion_bottom_fiber_eq hv_pos hC,
    fun q₅' hseg ↦ q5Coord_unique hv_pos hC q₅' hseg,
    ⟨hq5.1, q5Coord_lt_one hv0 hv1⟩,
    hq5.2,
    fun _ hq ↦ segment_P1_P2_on_upper_line (hv_pos 0) hv1 hq,
    fun _ hq ↦ segment_P1_P4_on_lower_line hv0 (hv_pos 1) hq
  ⟩

/-- **Equal-trait boundary counterexample to Lemma 2's strict inequality**:
When $v_1 = v_2 = 2$ ($C = 4$), the diagonal distribution $p(0, 0) = p(1, 1) = \frac{1}{2}$,
$p(0, 1) = p(1, 0) = 0$ has uniform marginals ($\mathcal{S}(p) = \mathcal{S}_{\min} = \frac{1}{2}$)
and $\mathcal{D}(p) = \frac{2}{3} = \frac{(v_1 - 1) v_2}{C - 1}$. Hence $q_5 = \frac{2}{3} =
\frac{(v_1 - 1) v_2}{C - 1}$, disproving the strict inequality $\frac{(v_1 - 1) v_2}{C - 1} < q_5$
in Lemma 2 when $v_1 = v_2$. -/
theorem counterexample_lemma_admissible_equal_traits :
    let v : Fin 2 → ℕ := fun _ ↦ 2
    (1 < v 0 ∧ v 0 ≤ v 1) ∧
    q5Coord v = (((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) ∧
    q5Coord v = 2 / 3 := by
  intro v
  have hv0 : 1 < v 0 := by decide
  have hle : v 0 ≤ v 1 := by decide
  have hv_pos : ∀ t, 0 < v t := by intro t; fin_cases t <;> decide
  have hC : 1 < numAggregateIdentities v := by
    rw [numAggregateIdentities_two]; decide
  let pDiag : AggregateIdentity v → ℝ :=
    fun c ↦ if (c 0).1 = (c 1).1 then 1 / 2 else 0
  have hsum_all :
      (∑ x : Fin 2, ∑ y : Fin 2, if (x : ℕ) = (y : ℕ) then (1 / 2 : ℝ) else 0) = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  have hsum_row : ∀ w₀ : Fin 2,
      (∑ y : Fin 2, if (w₀ : ℕ) = (y : ℕ) then (1 / 2 : ℝ) else 0) = 1 / 2 :=
    fun w₀ ↦ by fin_cases w₀ <;> simp [Fin.sum_univ_two]
  have hsum_col : ∀ w₁ : Fin 2,
      (∑ x : Fin 2, if (x : ℕ) = (w₁ : ℕ) then (1 / 2 : ℝ) else 0) = 1 / 2 :=
    fun w₁ ↦ by fin_cases w₁ <;> simp [Fin.sum_univ_two]
  have hsum_sq :
      (∑ x : Fin 2, ∑ y : Fin 2, if (x : ℕ) = (y : ℕ) then (1 / 4 : ℝ) else 0) = 1 / 2 := by
    simp [Fin.sum_univ_two]; norm_num
  have hpDiag_mem : pDiag ∈ minSharedIdentityDists v := by
    rw [mem_minSharedIdentityDists_iff_marginals hv_pos]
    refine ⟨?_, ?_, ?_⟩
    · rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun c ↦ ?_, ?_⟩
      · simp only [pDiag]; split_ifs <;> norm_num
      · rw [sum_aggregateIdentity_two]
        simp only [pDiag, mkIdentity2_zero, mkIdentity2_one]
        exact hsum_all
    · intro w₀
      rw [traitMarginal_two_zero]
      simp only [pDiag, mkIdentity2_zero, mkIdentity2_one]
      exact hsum_row w₀
    · intro w₁
      rw [traitMarginal_two_one]
      simp only [pDiag, mkIdentity2_zero, mkIdentity2_one]
      exact hsum_col w₁
  have hC4 : (numAggregateIdentities v : ℝ) = 4 := by
    rw [numAggregateIdentities_two]; norm_num [v]
  have hv0_2 : (v 0 : ℝ) = 2 := by norm_num [v]
  have hpDiag_D : intersectionalDiversity v pDiag = 2 / 3 := by
    rw [intersectionalDiversity_def, sum_aggregateIdentity_two, hC4]
    have hcell : ∀ w₀ : Fin 2, ∀ w₁ : Fin 2,
        pDiag (mkIdentity2 v w₀ w₁) ^ 2 = if (w₀ : ℕ) = (w₁ : ℕ) then 1 / 4 else 0 := by
      intro w₀ w₁
      simp only [pDiag, mkIdentity2_zero, mkIdentity2_one]
      split_ifs <;> simp_all ; norm_num
    simp_rw [hcell]
    rw [hsum_sq]
    norm_num
  have hcomp : IsCompact ((intersectionalDiversity v) '' (minSharedIdentityDists v)) :=
    (isCompact_minSharedIdentityDists v).image (continuous_intersectionalDiversity v)
  have hq5_le : q5Coord v ≤ 2 / 3 :=
    hpDiag_D ▸ csInf_le hcomp.bddBelow ⟨pDiag, hpDiag_mem, rfl⟩
  have hq5_ge : (2 / 3 : ℝ) ≤ q5Coord v := by
    have hlow := (q5Coord_lower_bounds hv0 hle).1
    rw [hC4, hv0_2] at hlow
    linarith
  have hq5_eq : q5Coord v = 2 / 3 := le_antisymm hq5_le hq5_ge
  have hrhs_eq : (((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1) = 2 / 3 := by
    rw [hC4, hv0_2]
    norm_num
  exact ⟨⟨hv0, hle⟩, hq5_eq.trans hrhs_eq.symm, hq5_eq⟩

end Papers.arxiv_2509_14237
