module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree

import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import Papers.arxiv_2511_14127.Binomial
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Total Variation, Symmetrization, Binomials, and Concentration (Section 2)

This module proves all facts and lemmas from Section 2 (`sec:prelim`) and Appendix B
(`sec:app_prelim`) of the paper unconditionally under standard Lean axioms:

## Main results

- `tvdist_eq_max_event`, `tvdist_eq_min_coupling`: Fact 2.1 (`fct:tvdist`).
- `dist_ge_of_product_marginals`: Lemma 2.2 (`lem:tvdist_after_product`).
- `dist_uniform_mixture_ge`: Lemma 2.3 (`lem:tvdist_after_conditioning`).
- `dist_to_sym_le`, `dist_to_sym_ge`: Lemma 2.4 (`lem:distance_to_sym`).
- `hoeffding_upper`, `hoeffding_lower`: Fact 2.8 (`fct:hoeffding`).
- `chernoff_lower`: Fact 2.9 (`fct:chernoff`).
- `lowDegree_prob_ge_expect`: Fact 2.10 (`fct:low-deg_beyond_exp`).
- `kWise_moment_tail_bound`: Fact 2.11 (`fct:k-moments`).
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Fact 2.1 (`fct:tvdist`): Equivalent characterizations of total variation distance -/

/-- For any event `E`, `P(E) - Q(E) ≤ dist P Q`. -/
theorem toOuterMeasure_sub_le_dist {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α) :
    (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal ≤ dist P Q := by
  classical
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_eq_sum_filter_lt]
  have hsub :
      (∑ a : α, if a ∈ E then (P a).toReal else 0) -
        (∑ a : α, if a ∈ E then (Q a).toReal else 0) =
      ∑ a : α, if a ∈ E then (P a).toReal - (Q a).toReal else 0 := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext a; split_ifs <;> ring
  rw [hsub]
  calc
    ∑ a : α, (if a ∈ E then (P a).toReal - (Q a).toReal else 0)
        ≤ ∑ a : α, if (Q a).toReal < (P a).toReal then (P a).toReal - (Q a).toReal else 0 := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          split_ifs with h1 h2 h2
          · exact le_rfl
          · linarith
          · linarith
          · exact le_rfl
    _ = ∑ a ∈ Finset.univ.filter (fun a => (Q a).toReal < (P a).toReal),
          ((P a).toReal - (Q a).toReal) := by
          rw [Finset.sum_filter]

/-- `abs (P(E) - Q(E)) ≤ dist P Q` for every event `E`. -/
theorem abs_toOuterMeasure_sub_le_dist {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α) :
    |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤ dist P Q := by
  rw [abs_le]
  refine ⟨?_, toOuterMeasure_sub_le_dist P Q E⟩
  have h := toOuterMeasure_sub_le_dist Q P E
  rw [dist_comm] at h
  linarith

/-- Fact 2.1 (event characterization): `dist P Q` is the maximum of `P(E) - Q(E)` over all
events `E`, attained by `E = {a | (Q a).toReal < (P a).toReal}`. -/
theorem tvdist_eq_max_event {α : Type*} [Fintype α] (P Q : PMF α) :
    (∀ E : Set α, (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal ≤ dist P Q) ∧
    ∃ E : Set α, (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal = dist P Q := by
  classical
  refine ⟨toOuterMeasure_sub_le_dist P Q, {a | (Q a).toReal < (P a).toReal}, ?_⟩
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_eq_sum_filter_lt,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- Fact 2.1 (coupling characterization): `dist P Q` is the minimum of `Pr[X ≠ Y]` over all
couplings `(X, Y)` of `P` and `Q`. -/
theorem tvdist_eq_min_coupling {α : Type*} [Fintype α] (P Q : PMF α) :
    (∀ ω : PMF (α × α), ω.map Prod.fst = P → ω.map Prod.snd = Q →
      dist P Q ≤ (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal) ∧
    ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
      (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal = dist P Q := by
  classical
  refine ⟨?_, exists_coupling_toReal_eq_dist P Q⟩
  intro ω h1 h2
  obtain ⟨_, E, hE⟩ := tvdist_eq_max_event P Q
  rw [← hE, ← h1, ← h2]
  have hmap : ∀ (f : α × α → α),
      ((ω.map f).toOuterMeasure E).toReal = (ω.toOuterMeasure (f ⁻¹' E)).toReal := by
    intro f
    rw [_root_.PMF.toOuterMeasure_map_apply]
  rw [hmap Prod.fst, hmap Prod.snd, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun p _ => ?_)
  by_cases hne : p.1 ≠ p.2
  · have hp : p ∈ ({p : α × α | p.1 ≠ p.2} : Set (α × α)) := hne
    simp only [Set.mem_preimage, hp, ↓reduceIte]
    split_ifs <;> linarith [ENNReal.toReal_nonneg (a := ω p)]
  · push Not at hne
    have hp : p ∉ ({p : α × α | p.1 ≠ p.2} : Set (α × α)) := by simp [hne]
    simp only [Set.mem_preimage, hp, hne, ↓reduceIte]
    split_ifs <;> linarith

/-! ### Lemma 2.3 (`lem:tvdist_after_conditioning`): TVD of a uniform mixture -/

/-- Lemma 2.3 (`lem:tvdist_after_conditioning`, `[viola2020sampling, Cor. 4.2]`): if every
component `P i` has `dist (P i) Q ≥ 1 - ε`, then the uniform mixture has
`dist M Q ≥ 1 - |ι| * ε`. -/
theorem dist_uniform_mixture_ge {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]
    (P : ι → PMF α) (Q : PMF α) {ε : ℝ} (h : ∀ i : ι, 1 - ε ≤ dist (P i) Q) :
    1 - (Fintype.card ι : ℝ) * ε ≤ dist ((uniformOfFintype ι).bind P) Q := by
  have ht_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  have ht_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hM_apply : ∀ a : α,
      (((uniformOfFintype ι).bind P) a).toReal =
        (∑ i : ι, (P i a).toReal) / (Fintype.card ι : ℝ) := by
    intro a
    rw [_root_.PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
        (_root_.PMF.apply_ne_top _ _))]
    have hterm : ∀ i : ι,
        (uniformOfFintype ι i * P i a).toReal =
          (P i a).toReal / (Fintype.card ι : ℝ) := by
      intro i
      rw [ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, inv_mul_eq_div]
    simp_rw [hterm, ← Finset.sum_div]
  have hmin_le : ∀ a : α,
      min (((uniformOfFintype ι).bind P) a).toReal (Q a).toReal ≤
        ∑ i : ι, min (P i a).toReal (Q a).toReal := by
    intro a
    rw [hM_apply]
    have hdiv : (∑ i : ι, (P i a).toReal) / (Fintype.card ι : ℝ) ≤ ∑ i : ι, (P i a).toReal :=
      div_le_self (Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)) ht_ge1
    calc
      min ((∑ i : ι, (P i a).toReal) / (Fintype.card ι : ℝ)) (Q a).toReal
          ≤ min (∑ i : ι, (P i a).toReal) (Q a).toReal := min_le_min_right _ hdiv
      _ ≤ ∑ i : ι, min (P i a).toReal (Q a).toReal := by
          by_cases hcase : ∃ i : ι, (Q a).toReal ≤ (P i a).toReal
          · obtain ⟨i₀, hi₀⟩ := hcase
            calc
              min (∑ i : ι, (P i a).toReal) (Q a).toReal ≤ (Q a).toReal := min_le_right _ _
              _ = min (P i₀ a).toReal (Q a).toReal := (min_eq_right hi₀).symm
              _ ≤ ∑ i : ι, min (P i a).toReal (Q a).toReal :=
                  Finset.single_le_sum (f := fun i => min (P i a).toReal (Q a).toReal)
                    (fun i _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                    (Finset.mem_univ i₀)
          · push Not at hcase
            have hmin_eq : ∀ i : ι, min (P i a).toReal (Q a).toReal = (P i a).toReal :=
              fun i => min_eq_left (le_of_lt (hcase i))
            simp_rw [hmin_eq]
            exact min_le_left _ _
  have hsum : 1 - dist ((uniformOfFintype ι).bind P) Q ≤ (Fintype.card ι : ℝ) * ε := by
    rw [← sum_min_toReal]
    calc
      ∑ a : α, min (((uniformOfFintype ι).bind P) a).toReal (Q a).toReal
          ≤ ∑ a : α, ∑ i : ι, min (P i a).toReal (Q a).toReal :=
            Finset.sum_le_sum (fun a _ => hmin_le a)
      _ = ∑ i : ι, ∑ a : α, min (P i a).toReal (Q a).toReal := Finset.sum_comm
      _ = ∑ i : ι, (1 - dist (P i) Q) := by
            congr 1; ext i; exact sum_min_toReal (P i) Q
      _ ≤ ∑ _i : ι, ε := Finset.sum_le_sum (fun i _ => by linarith [h i])
      _ = (Fintype.card ι : ℝ) * ε := by simp
  linarith

/-! ### Lemma 2.2 (`lem:tvdist_after_product`): Product-marginal separation -/

/-- Lemma 2.2 (`lem:tvdist_after_product`, `[kane2024locality, Lem. 4.2]`): if `P[S]` and `W[S]`
are product distributions differing by at least `ε` on every coordinate `i ∈ S`, and
`W(x) ≥ ν * Q(x)` pointwise, then `dist P Q ≥ 1 - 2 * exp (-ε^2 * |S| / 2) / ν`. -/
theorem dist_ge_of_product_marginals {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (P Q W : PMF (∀ i : Fin n, α i)) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hP : IsProductDist (marginal P S)) (hW : IsProductDist (marginal W S))
    {ε ν : ℝ} (hε : 0 ≤ ε) (hν : 0 < ν)
    (hdiff : ∀ i ∈ S, ε ≤ dist (coordMarginal P i) (coordMarginal W i))
    (hdom : ∀ x, ν * (Q x).toReal ≤ (W x).toReal) :
    1 - 2 * Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) / ν ≤ dist P Q := by
  classical
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  -- First note `ν ≤ 1` by summing `ν * Q x ≤ W x`.
  have hν_le_one : ν ≤ 1 := by
    have hsumQ : ∑ x : ∀ i : Fin n, α i, (Q x).toReal = 1 := by
      have h1 := _root_.PMF.tsum_coe Q
      rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum (fun x _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
    have hsumW : ∑ x : ∀ i : Fin n, α i, (W x).toReal = 1 := by
      have h1 := _root_.PMF.tsum_coe W
      rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum (fun x _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hdom x)
    rw [← Finset.mul_sum, hsumQ, hsumW, mul_one] at hle
    exact hle
  -- Define optimal separating events `E i` on each coordinate `i : S`.
  let E : ∀ i : S, Set (α i.1) := fun i =>
    {a | (coordMarginal W i.1 a).toReal < (coordMarginal P i.1 a).toReal}
  let score : ∀ i : S, α i.1 → ℝ := fun i a => if a ∈ E i then 1 else 0
  have hscore_Icc : ∀ (i : S) (a : α i.1), score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a; simp only [score]; split_ifs <;> simp
  -- Coordinate marginals of `marginal R S` match `coordMarginal R i.1`.
  have hmarg_coord : ∀ (R : PMF (∀ i : Fin n, α i)) (i : S),
      coordMarginal (marginal R S) i = coordMarginal R i.1 := by
    intro R i
    exact coordMarginal_marginal _ _ _
  let p_i : ∀ i : S, PMF (α i.1) := fun i => coordMarginal P i.1
  let w_i : ∀ i : S, PMF (α i.1) := fun i => coordMarginal W i.1
  have hP_pi : marginal P S = pi p_i := by
    rw [hP]; congr 1; funext i; exact hmarg_coord P i
  have hW_pi : marginal W S = pi w_i := by
    rw [hW]; congr 1; funext i; exact hmarg_coord W i
  let μP : ℝ := ∑ i : S, ∑ a : α i.1, (p_i i a).toReal * score i a
  let μW : ℝ := ∑ i : S, ∑ a : α i.1, (w_i i a).toReal * score i a
  have hgap : (S.card : ℝ) * ε ≤ μP - μW := by
    have hcoord_gap : ∀ i : S,
        ε ≤ (∑ a : α i.1, (p_i i a).toReal * score i a) -
            (∑ a : α i.1, (w_i i a).toReal * score i a) := by
      intro i
      have h1 : (∑ a : α i.1, (p_i i a).toReal * score i a) -
          (∑ a : α i.1, (w_i i a).toReal * score i a) =
          dist (coordMarginal P i.1) (coordMarginal W i.1) := by
        rw [dist_eq_sum_filter_lt, ← Finset.sum_sub_distrib, Finset.sum_filter]
        congr 1; ext a
        simp only [score, E, Set.mem_ofPred_eq, p_i, w_i]
        split_ifs <;> ring
      rw [h1]
      exact hdiff i.1 i.2
    calc
      (S.card : ℝ) * ε = ∑ _i : S, ε := by simp
      _ ≤ ∑ i : S, ((∑ a : α i.1, (p_i i a).toReal * score i a) -
            (∑ a : α i.1, (w_i i a).toReal * score i a)) :=
          Finset.sum_le_sum (fun i _ => hcoord_gap i)
      _ = μP - μW := Finset.sum_sub_distrib _ _
  -- Threshold `T = (μP + μW) / 2` and event `A` on the full space.
  let T : ℝ := (μP + μW) / 2
  let AS : Set (∀ i : S, α i.1) := {y | T ≤ ∑ i : S, score i (y i)}
  let A : Set (∀ i : Fin n, α i) := S.restrict ⁻¹' AS
  -- Bound `P(Aᶜ)` by Hoeffding on `marginal P S = pi p_i`.
  have hPAc : (P.toOuterMeasure Aᶜ).toReal ≤ Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) := by
    have hA_eq : P.toOuterMeasure Aᶜ = (pi p_i).toOuterMeasure ASᶜ := by
      rw [← hP_pi, marginal_toOuterMeasure]
      rfl
    rw [hA_eq]
    have hsub : ASᶜ ⊆ {y : ∀ i : S, α i.1 | ∑ i : S, score i (y i) ≤
      μP - (S.card : ℝ) * (ε / 2)} := by
      intro y hy
      simp only [AS, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
      dsimp only [T] at hy
      linarith
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((pi p_i).toOuterMeasure.mono hsub)
    have hhoeff := pi_sum_le_mean_sub_card_mul p_i score
      (fun i a _ => hscore_Icc i a) (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2))
    have hhoeff_real :
        ((pi p_i).toOuterMeasure {y | ∑ i : S, score i (y i) ≤
          μP - (S.card : ℝ) * (ε / 2)}).toReal ≤
        Real.exp (-2 * (S.card : ℝ) * (ε / 2) ^ 2) := by
      have hcard : (Fintype.card S : ℝ) = (S.card : ℝ) := by simp
      rw [hcard] at hhoeff
      exact hhoeff
    have hexp : -2 * (S.card : ℝ) * (ε / 2) ^ 2 = -(ε ^ 2 * (S.card : ℝ)) / 2 := by ring
    rw [hexp] at hhoeff_real
    exact le_trans hmono hhoeff_real
  -- Bound `W(A)` by Hoeffding on `marginal W S = pi w_i`.
  have hWA : (W.toOuterMeasure A).toReal ≤ Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) := by
    have hA_eq : W.toOuterMeasure A = (pi w_i).toOuterMeasure AS := by
      rw [← hW_pi, marginal_toOuterMeasure]
    rw [hA_eq]
    have hsub : AS ⊆ {y : ∀ i : S, α i.1 | μW + (S.card : ℝ) * (ε / 2) ≤
      ∑ i : S, score i (y i)} := by
      intro y hy
      simp only [AS, Set.mem_ofPred_eq] at hy ⊢
      dsimp only [T] at hy
      linarith
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((pi w_i).toOuterMeasure.mono hsub)
    have hhoeff := pi_sum_ge_mean_add_card_mul w_i score
      (fun i a _ => hscore_Icc i a) (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2))
    have hhoeff_real :
        ((pi w_i).toOuterMeasure {y | μW + (S.card : ℝ) * (ε / 2) ≤
          ∑ i : S, score i (y i)}).toReal ≤
        Real.exp (-2 * (S.card : ℝ) * (ε / 2) ^ 2) := by
      have hcard : (Fintype.card S : ℝ) = (S.card : ℝ) := by simp
      rw [hcard] at hhoeff
      exact hhoeff
    have hexp : -2 * (S.card : ℝ) * (ε / 2) ^ 2 = -(ε ^ 2 * (S.card : ℝ)) / 2 := by ring
    rw [hexp] at hhoeff_real
    exact le_trans hmono hhoeff_real
  -- Bound `Q(A) ≤ W(A) / ν`.
  have hQA : (Q.toOuterMeasure A).toReal ≤ Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) / ν := by
    rw [le_div_iff₀ hν, mul_comm, toOuterMeasure_apply_toReal, Finset.mul_sum]
    have hle : ∑ x : ∀ i : Fin n, α i, ν * (if x ∈ A then (Q x).toReal else 0) ≤
        ∑ x : ∀ i : Fin n, α i, if x ∈ A then (W x).toReal else 0 := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      split_ifs
      · exact hdom x
      · simp
    rw [← toOuterMeasure_apply_toReal] at hle
    exact le_trans hle hWA
  -- Combine `dist P Q ≥ P(A) - Q(A) = 1 - P(Aᶜ) - Q(A)`.
  have hPA : (P.toOuterMeasure A).toReal = 1 - (P.toOuterMeasure Aᶜ).toReal := by
    linarith [toOuterMeasure_toReal_add_compl P A]
  have h1_le_inv : 1 ≤ 1 / ν := (one_le_div hν).mpr hν_le_one
  have hexp_le : Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) ≤
      Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) / ν := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_right (Real.exp_nonneg _) (by simpa [one_div] using h1_le_inv)
  have h2div : 2 * Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) / ν =
      Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) / ν +
        Real.exp (-(ε ^ 2 * (S.card : ℝ)) / 2) / ν := by ring
  have htv := toOuterMeasure_sub_le_dist P Q A
  rw [hPA] at htv
  linarith

/-! ### Lemma 2.4 (`lem:distance_to_sym`): Distance to a symmetric distribution -/

/-- For symmetric distributions `P` and `Q`, `dist P Q = dist (weightDist P) (weightDist Q)`. -/
theorem dist_eq_dist_weightDist_of_isSymmetric {n : ℕ} {P Q : PMF (BitString n)}
    (hP : IsSymmetric P) (hQ : IsSymmetric Q) :
    dist P Q = dist (weightDist P) (weightDist Q) := by
  classical
  rw [dist_eq, dist_eq]
  congr 1
  -- Partition `BitString n` by `weightFin x = k`.
  have hpart : ∑ x : BitString n, |(P x).toReal - (Q x).toReal| =
      ∑ k : Fin (n + 1), ∑ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k),
        |(P x).toReal - (Q x).toReal| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := weightFin) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hne : (Finset.univ.filter (fun x : BitString n => weightFin x = k)).Nonempty := by
    obtain ⟨x, hx⟩ := weightLayer_nonempty (Nat.lt_succ_iff.mp k.isLt)
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    ext
    simpa [weightFin_val, weightLayer] using hx
  obtain ⟨x₀, hx₀⟩ := hne
  have hwx₀ : weight x₀ = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hx₀).2
  have hPconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k), P x = P x₀ :=
    fun x hx => (isSymmetric_iff_apply_eq_of_weight_eq P).mp hP x x₀
      ((congrArg Fin.val (Finset.mem_filter.mp hx).2).trans hwx₀.symm)
  have hQconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k), Q x = Q x₀ :=
    fun x hx => (isSymmetric_iff_apply_eq_of_weight_eq Q).mp hQ x x₀
      ((congrArg Fin.val (Finset.mem_filter.mp hx).2).trans hwx₀.symm)
  have hW_apply : ∀ (R : PMF (BitString n)), IsSymmetric R →
      (weightDist R k).toReal =
        ((Finset.univ.filter (fun x : BitString n => weightFin x =
          k)).card : ℝ) * (R x₀).toReal := by
    intro R hR
    rw [weightDist_apply,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top])]
    have hsum1 :
        ∑ x : BitString n,
          (if k = weightFin x then R x else 0).toReal =
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k), (R x).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · simp
    rw [hsum1]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k),
        (R x).toReal = (R x₀).toReal := fun x hx =>
      congrArg ENNReal.toReal ((isSymmetric_iff_apply_eq_of_weight_eq R).mp hR x x₀
        ((congrArg Fin.val (Finset.mem_filter.mp hx).2).trans hwx₀.symm))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hW_apply P hP, hW_apply Q hQ, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hlhs : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k),
      |(P x).toReal - (Q x).toReal| = |(P x₀).toReal - (Q x₀).toReal| := by
    intro x hx; rw [hPconst x hx, hQconst x hx]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_const, nsmul_eq_mul]

/-- Symmetrization is a contraction in total variation distance. -/
theorem dist_symmetrize_le {n : ℕ} (P Q : PMF (BitString n)) :
    dist (symmetrize P) (symmetrize Q) ≤ dist P Q := by
  have h1 : dist (symmetrize P) (symmetrize Q) ≤
      ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
        dist (P.map fun x => x ∘ σ) (Q.map fun x => x ∘ σ) := by
    -- Triangle inequality over the common uniform mixture on `Equiv.Perm (Fin n)`.
    rw [dist_eq]
    have hdiff : ∀ y : BitString n,
        |(symmetrize P y).toReal - (symmetrize Q y).toReal| ≤
        ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
          |((P.map fun x => x ∘ σ) y).toReal - ((Q.map fun x => x ∘ σ) y).toReal| := by
      intro y
      have hS : ∀ R : PMF (BitString n), (symmetrize R y).toReal =
          ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
            ((R.map fun x => x ∘ σ) y).toReal := by
        intro R
        rw [symmetrize_apply,
          ENNReal.toReal_sum (fun σ _ => ENNReal.mul_ne_top (_root_.PMF.apply_ne_top _ _)
            (_root_.PMF.apply_ne_top _ _))]
        congr 1; ext σ; exact ENNReal.toReal_mul
      rw [hS P, hS Q, ← Finset.sum_sub_distrib]
      calc
        |∑ σ : Equiv.Perm (Fin n),
            ((uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal * ((P.map fun x => x ∘ σ) y).toReal -
             (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal * ((Q.map fun x => x ∘ σ) y).toReal)|
            ≤ ∑ σ : Equiv.Perm (Fin n),
              |(uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
                (((P.map fun x => x ∘ σ) y).toReal - ((Q.map fun x => x ∘ σ) y).toReal)| := by
              have hle := Finset.abs_sum_le_sum_abs
                (fun σ : Equiv.Perm (Fin n) =>
                  (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
                    ((P.map fun x => x ∘ σ) y).toReal -
                  (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
                    ((Q.map fun x => x ∘ σ) y).toReal)
                Finset.univ
              refine le_trans hle (le_of_eq (Finset.sum_congr rfl (fun σ _ => ?_)))
              rw [mul_sub]
        _ = ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
              |((P.map fun x => x ∘ σ) y).toReal - ((Q.map fun x => x ∘ σ) y).toReal| := by
              congr 1; ext σ
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      (∑ y : BitString n, |(symmetrize P y).toReal - (symmetrize Q y).toReal|) / 2
          ≤ (∑ y : BitString n, ∑ σ : Equiv.Perm (Fin n),
              (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
                |((P.map fun x => x ∘ σ) y).toReal - ((Q.map fun x => x ∘ σ) y).toReal|) / 2 := by
            gcongr; exact hdiff _
      _ = ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
            dist (P.map fun x => x ∘ σ) (Q.map fun x => x ∘ σ) := by
            rw [Finset.sum_comm, Finset.sum_div]
            congr 1; ext σ
            rw [← Finset.mul_sum, dist_eq, mul_div_assoc]
  calc
    dist (symmetrize P) (symmetrize Q)
        ≤ ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal *
            dist (P.map fun x => x ∘ σ) (Q.map fun x => x ∘ σ) := h1
    _ ≤ ∑ σ : Equiv.Perm (Fin n), (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal * dist P Q := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          exact mul_le_mul_of_nonneg_left (dist_map_le P Q _) ENNReal.toReal_nonneg
    _ = dist P Q := by
          rw [← Finset.sum_mul]
          have hsum1 : ∑ σ : Equiv.Perm (Fin n),
              (uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal = 1 := by
            have h := _root_.PMF.tsum_coe (uniformOfFintype (Equiv.Perm (Fin n)))
            rw [tsum_fintype] at h
            have h' := congrArg ENNReal.toReal h
            rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _),
              ENNReal.toReal_one] at h'
          rw [hsum1, one_mul]

/-- Lemma 2.4 (`lem:distance_to_sym`, upper bound):
`dist P Q ≤ dist (weightDist P) (weightDist Q) + dist P (symmetrize P)`. -/
theorem dist_to_sym_le {n : ℕ} (P Q : PMF (BitString n)) (hQ : IsSymmetric Q) :
    dist P Q ≤ dist (weightDist P) (weightDist Q) + dist P (symmetrize P) := by
  have htri := dist_triangle P (symmetrize P) Q
  rw [dist_eq_dist_weightDist_of_isSymmetric (isSymmetric_symmetrize P) hQ,
    weightDist_symmetrize] at htri
  linarith

/-- Lemma 2.4 (`lem:distance_to_sym`, lower bound):
`dist (weightDist P) (weightDist Q) + dist P (symmetrize P) ≤ 3 * dist P Q`. -/
theorem dist_to_sym_ge {n : ℕ} (P Q : PMF (BitString n)) (hQ : IsSymmetric Q) :
    dist (weightDist P) (weightDist Q) + dist P (symmetrize P) ≤ 3 * dist P Q := by
  have h1 : dist (weightDist P) (weightDist Q) ≤ dist P Q := dist_map_le P Q weightFin
  have h2 : dist P (symmetrize P) ≤ 2 * dist P Q := by
    have htri := dist_triangle P Q (symmetrize P)
    have h3 : dist (symmetrize Q) (symmetrize P) ≤ dist Q P := dist_symmetrize_le Q P
    rw [symmetrize_eq_self_of_isSymmetric hQ, dist_comm Q P] at h3
    linarith
  linarith

/-! ### Fact 2.8 (`fct:hoeffding`) & Fact 2.9 (`fct:chernoff`) -/

/-- Fact 2.8 (`fct:hoeffding`, upper tail): Hoeffding's inequality for bounded independent
variables in `[a, b]`. -/
theorem hoeffding_upper {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ) {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    (hX : ∀ i x, X i x ∈ Set.Icc a b) :
    ((pi p).toOuterMeasure {ω | δ ≤ (∑ i, X i (ω i)) / (n : ℝ) -
        (∑ i, ∑ x, (p i x).toReal * X i x) / (n : ℝ)}).toReal ≤
      Real.exp (-(2 * (n : ℝ) * δ ^ 2) / (b - a) ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let score : ∀ i, α i → ℝ := fun i x => (X i x - a) / (b - a)
  have hscore : ∀ i x, x ∈ (p i).support → score i x ∈ Set.Icc (0 : ℝ) 1 := by
    intro i x _
    obtain ⟨h1, h2⟩ := hX i x
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hba.le, (div_le_one hba).mpr (by linarith)⟩
  have hsum1 : ∀ i, ∑ x : α i, (p i x).toReal = 1 := by
    intro i
    have h := _root_.PMF.tsum_coe (p i)
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ => _root_.PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
  have hmean : ∑ i, ∑ x, (p i x).toReal * score i x =
      ((∑ i, ∑ x, (p i x).toReal * X i x) - (n : ℝ) * a) / (b - a) := by
    have h1 : ∀ i, ∑ x, (p i x).toReal * score i x =
        ((∑ x, (p i x).toReal * X i x) - a) / (b - a) := by
      intro i
      have hterm : ∀ x, (p i x).toReal * score i x =
          ((p i x).toReal * X i x - (p i x).toReal * a) / (b - a) := fun x => by
        simp only [score]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1 i, one_mul]
    simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsub : {ω : ∀ i, α i | δ ≤ (∑ i, X i (ω i)) / (n : ℝ) -
        (∑ i, ∑ x, (p i x).toReal * X i x) / (n : ℝ)} ⊆
      {ω : ∀ i, α i | (∑ i, ∑ x, (p i x).toReal * score i x) + (Fintype.card (Fin n) : ℝ) *
        (δ / (b - a)) ≤ ∑ i, score i (ω i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hω ⊢
    have hsum_s : ∑ i, score i (ω i) = ((∑ i, X i (ω i)) - (n : ℝ) * a) / (b - a) := by
      simp only [score, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmean, hsum_s]
    have h1' : (n : ℝ) * δ ≤ (∑ i, X i (ω i)) - ∑ i, ∑ x, (p i x).toReal * X i x := by
      have := mul_le_mul_of_nonneg_left hω hn_pos.le
      field_simp at this
      linarith
    have h2' : ((∑ i, ∑ x, (p i x).toReal * X i x) - (n : ℝ) * a) / (b - a) +
        (n : ℝ) * (δ / (b - a)) =
        ((∑ i, ∑ x, (p i x).toReal * X i x) - (n : ℝ) * a + (n : ℝ) * δ) / (b - a) := by
      ring
    rw [h2']
    exact div_le_div_of_nonneg_right (by linarith) hba.le
  have hhoeff := pi_sum_ge_mean_add_card_mul p score hscore (div_nonneg hδ hba.le)
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((pi p).toOuterMeasure.mono hsub)
  rw [Fintype.card_fin] at hmono hhoeff
  have hexp : -2 * (n : ℝ) * (δ / (b - a)) ^ 2 = -(2 * (n : ℝ) * δ ^ 2) / (b - a) ^ 2 := by
    rw [div_pow]; ring
  rw [hexp] at hhoeff
  exact le_trans hmono hhoeff

/-- Fact 2.8 (`fct:hoeffding`, lower tail). -/
theorem hoeffding_lower {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ) {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    (hX : ∀ i x, X i x ∈ Set.Icc a b) :
    ((pi p).toOuterMeasure {ω | (∑ i, X i (ω i)) / (n : ℝ) -
        (∑ i, ∑ x, (p i x).toReal * X i x) / (n : ℝ) ≤ -δ}).toReal ≤
      Real.exp (-(2 * (n : ℝ) * δ ^ 2) / (b - a) ^ 2) := by
  have hneg : ∀ i x, -X i x ∈ Set.Icc (-b) (-a) := fun i x =>
    ⟨neg_le_neg (hX i x).2, neg_le_neg (hX i x).1⟩
  have hup := hoeffding_upper hn p (fun i x => -X i x) (a := -b) (b := -a) (by linarith) hδ hneg
  have hset : {ω : ∀ i, α i | (∑ i, X i (ω i)) / (n : ℝ) -
      (∑ i, ∑ x, (p i x).toReal * X i x) / (n : ℝ) ≤ -δ} =
      {ω : ∀ i, α i | δ ≤ (∑ i, -X i (ω i)) / (n : ℝ) -
        (∑ i, ∑ x, (p i x).toReal * -X i x) / (n : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg, neg_div]
    constructor <;> intro h <;> linarith
  have hba : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
  rw [hset, ← hba]
  exact hup

/-- Fact 2.9 (`fct:chernoff`, lower multiplicative Chernoff bound). -/
theorem chernoff_lower {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ) (hX : ∀ i x, X i x ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ((pi p).toOuterMeasure {ω | ∑ i, X i (ω i) ≤
        (1 - δ) * ∑ i, ∑ x, (p i x).toReal * X i x}).toReal ≤
      Real.exp (-(δ ^ 2 * ∑ i, ∑ x, (p i x).toReal * X i x) / 2) := by
  have h := pi_sum_le_one_sub_mul p X (fun i x _ => hX i x) le_rfl hδ0
  simpa [neg_mul, neg_div] using h

/-! ### Fact 2.10 (`fct:low-deg_beyond_exp`): Low-degree real polynomial probability above mean -/

/-- Fact 2.10 (`fct:low-deg_beyond_exp`, `[dinur2006fourier, Lem. 2.9]`):
if `f : BitString n → ℝ` has degree at most `k`, then
`Pr[f(x) ≥ E[f]] ≥ 1 / (4 * 9^k)`. -/
theorem lowDegree_prob_ge_expect {n k : ℕ} {f : BitString n → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin n) k) :
    (1 : ℝ) / (4 * (9 : ℝ) ^ k) ≤
      ((uniformOfFintype (BitString n)).toOuterMeasure {x | 𝔼 y, f y ≤ f x}).toReal := by
  classical
  let μ : ℝ := 𝔼 y : BitString n, f y
  let g : BitString n → ℝ := fun x => f x - μ
  have hg_deg : g ∈ lowDegree ℝ (Fin n) k := by
    change f - (fun _ => μ) ∈ lowDegree ℝ (Fin n) k
    exact Submodule.sub_mem _ hf (const_mem_lowDegree k μ)
  have hg_mean : 𝔼 x : BitString n, g x = 0 := by
    simp [g, μ, Finset.expect_sub_distrib, Finset.expect_const]
  have hprob_eq :
      ((uniformOfFintype (BitString n)).toOuterMeasure {x | μ ≤ f x}).toReal =
      𝔼 x : BitString n, if 0 ≤ g x then (1 : ℝ) else 0 := by
    rw [toOuterMeasure_uniformOfFintype_toReal, Finset.expect_eq_sum_div_card]
    have hfilt : (Finset.univ.filter (fun x : BitString n => x ∈ ({x | μ ≤ f x} : Set _))).card =
        ∑ x : BitString n, if 0 ≤ g x then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      congr 1; ext x; simp [g, sub_nonneg]
    rw [hfilt, Finset.card_univ]
    push_cast
    rfl
  rw [hprob_eq]
  let σ2 : ℝ := 𝔼 x : BitString n, g x ^ 2
  by_cases hσ : σ2 = 0
  · -- If `Var(g) = 0`, then `g ≡ 0`, so `Pr[0 ≤ g] = 1 ≥ 1 / (4 * 9^k)`.
    have hzero : ∀ x : BitString n, g x = 0 := by
      intro x
      have hsum0 : ∑ y : BitString n, g y ^ 2 = 0 := by
        have hcard : (Fintype.card (BitString n) : ℝ) ≠ 0 := by positivity
        simp only [σ2, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_zero_iff] at hσ
        exact hσ.resolve_right hcard
      have hx0 : g x ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (g y))).mp
          hsum0 x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hx0
    have hone : (𝔼 x : BitString n, if 0 ≤ g x then (1 : ℝ) else 0) = 1 := by
      simp [hzero]
    rw [hone]
    have h49 : (1 : ℝ) ≤ 4 * (9 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    exact (div_le_one (by positivity)).mpr h49
  · have hσ_pos : 0 < σ2 := lt_of_le_of_ne
      (Finset.expect_nonneg (fun x _ => sq_nonneg (g x))) (Ne.symm hσ)
    -- Bonami hypercontractivity: `E[g^4] ≤ 9^k * σ2^2`.
    have hbonami : 𝔼 x : BitString n, g x ^ 4 ≤ (9 : ℝ) ^ k * σ2 ^ 2 :=
      expect_pow_four_le hg_deg
    -- Helper Cauchy–Schwarz for `𝔼`: `(𝔼 a b)^2 ≤ (𝔼 a^2) * (𝔼 b^2)`.
    have hcs : ∀ (u v : BitString n → ℝ),
        (𝔼 x : BitString n, u x * v x) ^ 2 ≤
          (𝔼 x : BitString n, u x ^ 2) * (𝔼 x : BitString n, v x ^ 2) := by
      intro u v
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have hcard_pos : (0 : ℝ) < (Fintype.card (BitString n) : ℝ) := by positivity
      calc
        ((∑ x, u x * v x) / (Fintype.card (BitString n) : ℝ)) ^ 2
            = (∑ x, u x * v x) ^ 2 / (Fintype.card (BitString n) : ℝ) ^ 2 := by ring
        _ ≤ ((∑ x, u x ^ 2) * (∑ x, v x ^ 2)) / (Fintype.card (BitString n) : ℝ) ^ 2 := by gcongr
        _ = ((∑ x, u x ^ 2) / (Fintype.card (BitString n) : ℝ)) *
              ((∑ x, v x ^ 2) / (Fintype.card (BitString n) : ℝ)) := by ring
    -- First: `σ2^3 ≤ (𝔼 |g|)^2 * 𝔼[g^4]` via two applications of Cauchy–Schwarz.
    have h1 : σ2 ^ 2 ≤ (𝔼 x : BitString n, |g x|) * (𝔼 x : BitString n, |g x| ^ 3) := by
      have hsq : ∀ x : BitString n, g x ^ 2 = Real.sqrt |g x| * (|g x| * Real.sqrt |g x|) := by
        intro x
        rw [← sq_abs (g x)]
        have h := Real.mul_self_sqrt (abs_nonneg (g x))
        nlinarith
      have hcs1 := hcs (fun x => Real.sqrt |g x|) (fun x => |g x| * Real.sqrt |g x|)
      have ha : (𝔼 x : BitString n, (Real.sqrt |g x|) ^ 2) = 𝔼 x : BitString n, |g x| := by
        congr 1; ext x; exact Real.sq_sqrt (abs_nonneg _)
      have hb : (𝔼 x : BitString n, (|g x| * Real.sqrt |g x|) ^ 2) =
          𝔼 x : BitString n, |g x| ^ 3 := by
        congr 1; ext x
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
        ring
      simpa [σ2, hsq, ha, hb] using hcs1
    have h2 : (𝔼 x : BitString n, |g x| ^ 3) ^ 2 ≤ σ2 * (𝔼 x : BitString n, g x ^ 4) := by
      have hcs2 := hcs (fun x => |g x|) (fun x => g x ^ 2)
      have hmul : ∀ x : BitString n, |g x| * g x ^ 2 = |g x| ^ 3 := by
        intro x; rw [← sq_abs (g x)]; ring
      have ha : (𝔼 x : BitString n, |g x| ^ 2) = σ2 := by
        congr 1; ext x; exact sq_abs (g x)
      have hb : (𝔼 x : BitString n, (g x ^ 2) ^ 2) = 𝔼 x : BitString n, g x ^ 4 := by
        congr 1; ext x; ring
      simpa [hmul, ha, hb] using hcs2
    have hL1_sq : σ2 ≤ (9 : ℝ) ^ k * (𝔼 x : BitString n, |g x|) ^ 2 := by
      have hE3_nonneg : 0 ≤ 𝔼 x : BitString n, |g x| ^ 3 :=
        Finset.expect_nonneg (fun x _ => pow_nonneg (abs_nonneg _) 3)
      have h4 : σ2 ^ 4 ≤ (𝔼 x : BitString n, |g x|) ^ 2 * (σ2 * (𝔼 x : BitString n, g x ^ 4)) := by
        calc
          σ2 ^ 4 = (σ2 ^ 2) ^ 2 := by ring
          _ ≤ ((𝔼 x : BitString n, |g x|) * (𝔼 x : BitString n, |g x| ^ 3)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
          _ = (𝔼 x : BitString n, |g x|) ^ 2 * (𝔼 x : BitString n, |g x| ^ 3) ^ 2 := by ring
          _ ≤ (𝔼 x : BitString n, |g x|) ^ 2 * (σ2 * (𝔼 x : BitString n, g x ^ 4)) := by gcongr
      have h5 : σ2 ^ 4 ≤ (𝔼 x : BitString n, |g x|) ^ 2 * (σ2 * ((9 : ℝ) ^ k * σ2 ^ 2)) :=
        le_trans h4 (by gcongr)
      have h6 : σ2 * σ2 ^ 3 ≤ ((9 : ℝ) ^ k * (𝔼 x : BitString n, |g x|) ^ 2) * σ2 ^ 3 := by
        linarith
      exact le_of_mul_le_mul_right h6 (pow_pos hσ_pos 3)
    -- Second: `𝔼[g_+] = (1/2) 𝔼[|g|]` since `𝔼[g] = 0`, and `(𝔼[g_+])^2 ≤ Pr[g ≥ 0] * σ2`.
    let gpos : BitString n → ℝ := fun x => if 0 ≤ g x then g x else 0
    have hgpos_mean : 𝔼 x : BitString n, gpos x = (𝔼 x : BitString n, |g x|) / 2 := by
      have hpt : ∀ x : BitString n, 2 * gpos x = |g x| + g x := by
        intro x
        by_cases h : 0 ≤ g x
        · simp [gpos, h, abs_of_nonneg h]; ring
        · push Not at h
          simp [gpos, not_le.mpr h, abs_of_neg h]
      have hsum : 2 * (𝔼 x : BitString n, gpos x) =
          (𝔼 x : BitString n, |g x|) + 𝔼 x : BitString n, g x := by
        rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
          Finset.expect_eq_sum_div_card, ← add_div, ← Finset.sum_add_distrib,
          ← mul_div_assoc, Finset.mul_sum]
        congr 1; congr 1; ext x; exact hpt x
      rw [hg_mean, add_zero] at hsum
      linarith
    have hcs_pos := hcs (fun x => if 0 ≤ g x then (1 : ℝ) else 0) gpos
    have hmul_pos : ∀ x : BitString n, (if 0 ≤ g x then (1 : ℝ) else 0) * gpos x = gpos x := by
      intro x; by_cases h : 0 ≤ g x <;> simp [gpos, h]
    have hind_sq : ∀ x : BitString n, (if 0 ≤ g x then (1 : ℝ) else 0) ^ 2 =
        if 0 ≤ g x then (1 : ℝ) else 0 := by
      intro x; by_cases h : 0 ≤ g x <;> simp [h]
    have hgpos_sq_le : 𝔼 x : BitString n, gpos x ^ 2 ≤ σ2 := by
      refine Finset.expect_le_expect (fun x _ => ?_)
      by_cases h : 0 ≤ g x
      · simp [gpos, h]
      · simp [gpos, h, sq_nonneg]
    simp_rw [hmul_pos, hind_sq] at hcs_pos
    have hcs_pos' : (𝔼 x : BitString n, gpos x) ^ 2 ≤
        (𝔼 x : BitString n, if 0 ≤ g x then (1 : ℝ) else 0) * σ2 :=
      le_trans hcs_pos (mul_le_mul_of_nonneg_left hgpos_sq_le
        (Finset.expect_nonneg (fun x _ => by split_ifs <;> norm_num)))
    rw [hgpos_mean] at hcs_pos'
    have hfinal : σ2 / (4 * (9 : ℝ) ^ k) ≤
        (𝔼 x : BitString n, if 0 ≤ g x then (1 : ℝ) else 0) * σ2 := by
      calc
        σ2 / (4 * (9 : ℝ) ^ k)
            ≤ ((9 : ℝ) ^ k * (𝔼 x : BitString n, |g x|) ^ 2) / (4 * (9 : ℝ) ^ k) := by gcongr
        _ = ((𝔼 x : BitString n, |g x|) / 2) ^ 2 := by
              have h9 : (9 : ℝ) ^ k ≠ 0 := by positivity
              field_simp
              ring
        _ ≤ (𝔼 x : BitString n, if 0 ≤ g x then (1 : ℝ) else 0) * σ2 := hcs_pos'
    have hfinal' : (1 / (4 * (9 : ℝ) ^ k)) * σ2 ≤
        (𝔼 x : BitString n, if 0 ≤ g x then (1 : ℝ) else 0) * σ2 := by
      linarith [show (1 / (4 * (9 : ℝ) ^ k)) * σ2 = σ2 / (4 * (9 : ℝ) ^ k) by ring]
    exact le_of_mul_le_mul_right hfinal' hσ_pos

/-! ### Fact 2.11 (`fct:k-moments`): Moment tail bound for k-wise independent variables -/

/-- A distribution `P` on `∀ i : Fin n, α i` is `k`-wise independent if every subset `S` of at most
`k` coordinates has product marginal distribution. -/
def IsKWiseIndep {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i : Fin n, α i)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k → IsProductDist (marginal P S)

theorem isKWiseIndep_iff {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i : Fin n, α i)) (k : ℕ) :
    IsKWiseIndep P k ↔ ∀ S : Finset (Fin n), S.card ≤ k → IsProductDist (marginal P S) :=
  Iff.rfl

/-- Constant `C_k = 2 √(π k) * exp (1 / (6 k)) * exp (-k / 2)` from Fact 2.11. -/
noncomputable def bellareRompelConst (k : ℕ) : ℝ :=
  2 * Real.sqrt (Real.pi * (k : ℝ)) * Real.exp (1 / (6 * (k : ℝ))) * Real.exp (-(k : ℝ) / 2)

/-- For all `k ≥ 4`, `bellareRompelConst k ≤ 1.0004`. -/
theorem bellareRompelConst_le {k : ℕ} (hk : 4 ≤ k) :
    bellareRompelConst k ≤ 1.0004 := by
  -- First show `bellareRompelConst (m + 1) ≤ bellareRompelConst m` for `m ≥ 4`.
  have hdec : ∀ m : ℕ, 4 ≤ m → bellareRompelConst (m + 1) ≤ bellareRompelConst m := by
    intro m hm
    simp only [bellareRompelConst]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hratio : Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ)) / 2) ≤
        Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (-(m : ℝ) / 2) := by
      have h1 : Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) =
          Real.sqrt (Real.pi * (m : ℝ)) * Real.sqrt (1 + 1 / (m : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; push_cast; field_simp
      have h2 : Real.exp (-(((m + 1 : ℕ) : ℝ)) / 2) =
          Real.exp (-(m : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [h1, h2]
      have h3 : Real.sqrt (1 + 1 / (m : ℝ)) * Real.exp (-(1 / 2 : ℝ)) ≤ 1 := by
        have hsqrt : Real.sqrt (1 + 1 / (m : ℝ)) ≤ 5 / 4 := by
          rw [Real.sqrt_le_left (by norm_num)]
          have : 1 / (m : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm4
          linarith
        have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
          rw [Real.exp_neg]
          have h1' := Real.add_one_le_exp (1 / 2 : ℝ)
          have h2' : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith
          simpa using inv_anti₀ (by norm_num) h2'
        nlinarith [Real.sqrt_nonneg (1 + 1 / (m : ℝ)), Real.exp_nonneg (-(1 / 2 : ℝ))]
      calc
        Real.sqrt (Real.pi * (m : ℝ)) * Real.sqrt (1 + 1 / (m : ℝ)) *
            (Real.exp (-(m : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)))
            = (Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (-(m : ℝ) / 2)) *
              (Real.sqrt (1 + 1 / (m : ℝ)) * Real.exp (-(1 / 2 : ℝ))) := by ring
        _ ≤ (Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (-(m : ℝ) / 2)) * 1 := by gcongr
        _ = Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (-(m : ℝ) / 2) := mul_one _
    have hexp_dec : Real.exp (1 / (6 * ((m + 1 : ℕ) : ℝ))) ≤ Real.exp (1 / (6 * (m : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    calc
      2 * Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) * Real.exp (1 / (6 * ((m + 1 : ℕ) : ℝ))) *
          Real.exp (-(((m + 1 : ℕ) : ℝ)) / 2)
          = 2 * (Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) * Real.exp (-(((m + 1 : ℕ) : ℝ)) / 2)) *
              Real.exp (1 / (6 * ((m + 1 : ℕ) : ℝ))) := by ring
      _ ≤ 2 * (Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (-(m : ℝ) / 2)) *
              Real.exp (1 / (6 * (m : ℝ))) := by gcongr
      _ = 2 * Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (1 / (6 * (m : ℝ))) *
            Real.exp (-(m : ℝ) / 2) := by ring
  have hle4 : bellareRompelConst k ≤ bellareRompelConst 4 := by
    have hstep : ∀ s : ℕ, bellareRompelConst (4 + s) ≤ bellareRompelConst 4 := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => exact le_trans (hdec (4 + s) (by omega)) ih
    simpa [Nat.add_sub_of_le hk] using hstep (k - 4)
  refine le_trans hle4 ?_
  -- Numerically verify `bellareRompelConst 4 = 4 √π * exp (-47/24) ≤ 1.0004`
  -- using `π < 3.1416` (`Real.pi_lt_d4`) and `exp (47/24) ≥ ∑_{j=0}^7 (47/24)^j / j!`.
  simp only [bellareRompelConst]
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsqrt : Real.sqrt (Real.pi * 4) ≤ 3.54491 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hexp_comb : Real.exp (1 / (6 * (4 : ℝ))) * Real.exp (-(4 : ℝ) / 2) =
      (Real.exp (47 / 24 : ℝ))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1; norm_num
  have hexp_lb : (7.0873 : ℝ) ≤ Real.exp (47 / 24 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (47 / 24 : ℝ)) (by norm_num) 11
    have hval : (7.0873 : ℝ) ≤ ∑ i ∈ Finset.range 11, (47 / 24 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans hval hsum
  have hinv_ub : (Real.exp (47 / 24 : ℝ))⁻¹ ≤ (7.0873 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hexp_lb
  have hprod : 2 * Real.sqrt (Real.pi * (4 : ℝ)) * Real.exp (1 / (6 * (4 : ℝ))) *
      Real.exp (-(4 : ℝ) / 2) =
      2 * Real.sqrt (Real.pi * (4 : ℝ)) * (Real.exp (47 / 24 : ℝ))⁻¹ := by
    rw [← hexp_comb]; ring
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num, hprod]
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2))
    hinv_ub (by positivity) (by norm_num)
  linarith

/-- Moment equality: `k`-wise independent variables have the same `k`-th central moment as fully
independent copies with the same marginals. -/
private theorem kWise_sum_pow_eq_pi {n k : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (P : PMF (∀ i : Fin n, α i)) (hP : IsKWiseIndep P k) (Y : ∀ i, α i → ℝ) :
    ∑ ω : ∀ i : Fin n, α i, (P ω).toReal * (∑ i : Fin n, Y i (ω i)) ^ k =
      ∑ ω : ∀ i : Fin n, α i, (pi (fun i => coordMarginal P i) ω).toReal *
        (∑ i : Fin n, Y i (ω i)) ^ k := by
  classical
  -- Expand `(∑ i, Y i (ω i))^k = ∑ f : Fin k → Fin n, ∏ r, Y (f r) (ω (f r))`.
  have hexp : ∀ ω : ∀ i : Fin n, α i,
      (∑ i : Fin n, Y i (ω i)) ^ k = ∑ f : Fin k → Fin n, ∏ r : Fin k, Y (f r) (ω (f r)) := by
    intro ω
    simpa using Fintype.sum_pow (fun i : Fin n => Y i (ω i)) k
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl (fun f _ => ?_)
  -- Each tuple `f : Fin k → Fin n` depends only on `S = Finset.univ.image f` with `S.card ≤ k`.
  let S : Finset (Fin n) := Finset.univ.image f
  have hScard : S.card ≤ k := le_trans Finset.card_image_le (by simp)
  have hmarg : marginal P S = marginal (pi (fun i => coordMarginal P i)) S := by
    have h1 := hP S hScard
    rw [isProductDist_iff] at h1
    have h2 : marginal (pi (fun i => coordMarginal P i)) S =
        pi (fun i : S => coordMarginal P i.1) := by
      -- Marginal of a product distribution on `S` is the product over `S`.
      ext y
      have hcoord : ∀ R : PMF (∀ i : Fin n, α i), ∀ i : S,
          coordMarginal (marginal R S) i = coordMarginal R i.1 := by
        intro R i; exact coordMarginal_marginal _ _ _
      -- Compute directly via `map_apply` and `Fintype.prod_sum`.
      rw [marginal_apply, pi_apply]
      let e : (∀ i : Fin n, α i) ≃ (∀ i : S, α i.1) × (∀ i : {j : Fin n // j ∉ S}, α i.1) :=
        { toFun := fun ω => (S.restrict ω, fun j => ω j.1)
          invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
          left_inv := fun ω => by ext i; by_cases hi : i ∈ S <;> simp [Finset.restrict, hi]
          right_inv := fun ⟨y₁, y₂⟩ => by
            ext ⟨i, hi⟩ <;> simp [Finset.restrict, hi] }
      have hsum_e : ∑ ω : ∀ i : Fin n, α i,
            (@ite ℝ≥0∞ (y = S.restrict ω) (Classical.propDecidable _)
              (pi (fun i => coordMarginal P i) ω) 0) =
          ∑ p : (∀ i : S, α i.1) × (∀ i : {j : Fin n // j ∉ S}, α i.1),
            if y = p.1 then pi (fun i => coordMarginal P i) (e.symm p) else 0 := by
        refine Fintype.sum_equiv e _ _ (fun ω => ?_)
        have hleft : e.symm (e ω) = ω := e.symm_apply_apply ω
        have hfst : (e ω).1 = S.restrict ω := rfl
        rw [hleft, hfst]
        split_ifs <;> rfl
      rw [hsum_e, Fintype.sum_prod_type, Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        have hsplit : ∀ z : ∀ i : {j : Fin n // j ∉ S}, α i.1,
            pi (fun i => coordMarginal P i) (e.symm (y, z)) =
            (∏ i : S, coordMarginal P i.1 (y i)) *
              (∏ j : {j : Fin n // j ∉ S}, coordMarginal P j.1 (z j)) := by
          intro z
          rw [pi_apply,
            ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
          congr 1
          · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
            · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
            · intro i hi; simp [e, (Finset.mem_filter.mp hi).2]
          · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
            · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
            · intro i hi; simp [e, (Finset.mem_filter.mp hi).2]
        simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum]
        have hone : ∀ j : {j : Fin n // j ∉ S}, ∑ a : α j.1, coordMarginal P j.1 a = 1 := by
          intro j
          simpa [tsum_fintype] using _root_.PMF.tsum_coe (coordMarginal P j.1)
        simp [hone]
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    congr 1; funext i
    exact coordMarginal_marginal _ _ _
  -- Define `g : (∀ i : S, α i.1) → ℝ` so that `∏ r, Y (f r) (ω (f r)) = g (S.restrict ω)`.
  let g : (∀ i : S, α i.1) → ℝ := fun y =>
    ∏ r : Fin k, Y (f r) (y ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
  have hpush : ∀ R : PMF (∀ i : Fin n, α i),
      ∑ ω : ∀ i : Fin n, α i, (R ω).toReal * ∏ r : Fin k, Y (f r) (ω (f r)) =
      ∑ y : ∀ i : S, α i.1, (marginal R S y).toReal * g y := by
    intro R
    rw [← Finset.sum_fiberwise_of_maps_to (g := S.restrict) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hm : (marginal R S y).toReal =
        ∑ ω ∈ Finset.univ.filter (fun ω : ∀ i : Fin n, α i => S.restrict ω = y), (R ω).toReal := by
      rw [marginal_apply,
        ENNReal.toReal_sum (fun ω _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
        Finset.sum_filter]
      congr 1; ext ω
      by_cases h : S.restrict ω = y <;> simp [h, Ne.symm]
    rw [hm, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    have hrest : S.restrict ω = y := (Finset.mem_filter.mp hω).2
    congr 1
    simp only [g]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    have hpt : y ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩ = ω (f r) := by
      rw [← hrest]; rfl
    rw [hpt]
  rw [hpush P, hpush (pi (fun i => coordMarginal P i)), hmarg]

/-- Fact 2.11 (`fct:k-moments`, `[bellare1994randomness, Lem. 2.2]`):
for even `k ≥ 4`, `k`-wise independent variables `X_i ∈ [0, 1]`, and `t > 0`,
`Pr[|∑ X_i - E[∑ X_i]| ≥ t] ≤ bellareRompelConst k * (n * k / t^2)^(k / 2)`. -/
theorem kWise_moment_tail_bound {n k : ℕ} (hk4 : 4 ≤ k) (hkeven : Even k)
    {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (P : PMF (∀ i : Fin n, α i)) (hP : IsKWiseIndep P k)
    (X : ∀ i, α i → ℝ) (hX : ∀ i a, X i a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    (P.toOuterMeasure {ω | t ≤ |(∑ i, X i (ω i)) -
        ∑ i, ∑ a, (coordMarginal P i a).toReal * X i a|}).toReal ≤
      bellareRompelConst k * (((n : ℝ) * (k : ℝ)) / t ^ 2) ^ (k / 2) := by
  classical
  rcases hkeven with ⟨m, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_eq : (m + m) / 2 = m := by omega
  rw [hk_eq]
  -- Case `n = 0`: the deviation is `0 < t`, so probability is `0`.
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : {ω : ∀ i : Fin 0, α i | t ≤ |(∑ i, X i (ω i)) -
        ∑ i, ∑ a, (coordMarginal P i a).toReal * X i a|} = ∅ := by
      ext ω; simp [not_le.mpr ht]
    rw [hempty, toOuterMeasure_apply_toReal]
    simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
    have hC : 0 ≤ bellareRompelConst (m + m) := by simp only [bellareRompelConst]; positivity
    exact mul_nonneg hC (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let μ : Fin n → ℝ := fun i => ∑ a, (coordMarginal P i a).toReal * X i a
  let Y : ∀ i, α i → ℝ := fun i a => X i a - μ i
  have hsub_eq : ∀ ω : ∀ i : Fin n, α i, (∑ i, X i (ω i)) - ∑ i, μ i = ∑ i, Y i (ω i) :=
    fun ω => by simp [Y, Finset.sum_sub_distrib]
  -- Step 1: Markov's inequality on `(∑ Y_i)^(2m)`.
  have hmarkov : (P.toOuterMeasure {ω | t ≤ |∑ i, Y i (ω i)|}).toReal ≤
      (∑ ω, (P ω).toReal * (∑ i, Y i (ω i)) ^ (m + m)) / t ^ (m + m) := by
    rw [le_div_iff₀ (pow_pos ht _), toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum (fun ω _ => ?_)
    by_cases h : ω ∈ ({ω | t ≤ |∑ i, Y i (ω i)|} : Set _)
    · simp only [h, ↓reduceIte]
      have hge : t ≤ |∑ i, Y i (ω i)| := h
      have hpow : t ^ (m + m) ≤ (∑ i, Y i (ω i)) ^ (m + m) := by
        have h1 := pow_le_pow_left₀ ht.le hge (m + m)
        have hev : Even (m + m) := ⟨m, rfl⟩
        simpa [hev.pow_abs] using h1
      exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
    · simp only [h, ↓reduceIte, zero_mul]
      have hev : Even (m + m) := ⟨m, rfl⟩
      exact mul_nonneg ENNReal.toReal_nonneg (hev.pow_nonneg _)
  -- Step 2: Replace `P` by the product distribution `Q = pi (coordMarginal P)` via `k`-wise indep.
  let Q := pi (fun i => coordMarginal P i)
  have hmom_eq := kWise_sum_pow_eq_pi P hP Y
  -- Step 3: Bound `E_Q[(∑ Y_i)^(2m)]` using `(λ x)^(2m) / (2m)! ≤ (e^(λ x) + e^(-λ x)) / 2`
  -- and Hoeffding's MGF lemma `E_Q[e^(± λ ∑ Y_i)] ≤ e^(n λ^2 / 8)`.
  let lam : ℝ := Real.sqrt (8 * (m : ℝ) / (n : ℝ))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hmgf_bound : ∀ s : ℝ,
      ∑ ω, (Q ω).toReal * Real.exp (s * ∑ i, Y i (ω i)) ≤ Real.exp ((n : ℝ) * s ^ 2 / 8) := by
    intro s
    -- Factor `E_Q[exp(s ∑ Y_i)] = ∏_i E_{coordMarginal P i}[exp(s Y_i)]`.
    have hfactor : ∀ ω, (Q ω).toReal * Real.exp (s * ∑ i, Y i (ω i)) =
        ∏ i : Fin n, (coordMarginal P i (ω i)).toReal * Real.exp (s * Y i (ω i)) := by
      intro ω
      dsimp only [Q]
      rw [pi_apply, ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun i a => (coordMarginal P i a).toReal * Real.exp (s * Y i a))]
    have hcoord : ∀ i : Fin n,
        ∑ a : α i, (coordMarginal P i a).toReal * Real.exp (s * Y i a) ≤
          Real.exp (s ^ 2 / 8) := by
      intro i
      simpa [Y, μ] using sum_mul_exp_sub_mean_le (coordMarginal P i) (X i)
        (fun a _ => hX i a) s
    calc
      ∏ i : Fin n, ∑ a : α i, (coordMarginal P i a).toReal * Real.exp (s * Y i a)
          ≤ ∏ _i : Fin n, Real.exp (s ^ 2 / 8) := by
            gcongr with i _
            exact hcoord i
      _ = (Real.exp (s ^ 2 / 8)) ^ n := by simp
      _ = Real.exp ((n : ℝ) * s ^ 2 / 8) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_le : ∀ x : ℝ, x ^ (m + m) / ((m + m).factorial : ℝ) ≤
      Real.exp x + Real.exp (-x) := by
    intro x
    have hnonneg : ∀ y : ℝ, 0 ≤ y → y ^ (m + m) / ((m + m).factorial : ℝ) ≤ Real.exp y := by
      intro y hy
      have hsum := Real.sum_le_exp_of_nonneg hy (m + m + 1)
      have hterm : y ^ (m + m) / ((m + m).factorial : ℝ) ≤
          ∑ j ∈ Finset.range (m + m + 1), y ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j => y ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self _))
      exact le_trans hterm hsum
    rcases le_or_gt 0 x with hx | hx
    · linarith [hnonneg x hx, Real.exp_nonneg (-x)]
    · have hev : Even (m + m) := ⟨m, rfl⟩
      have hneg : (-x) ^ (m + m) = x ^ (m + m) := hev.neg_pow x
      have h1 := hnonneg (-x) (by linarith)
      rw [hneg] at h1
      linarith [Real.exp_nonneg x]
  have hmom_bound :
      ∑ ω, (Q ω).toReal * (∑ i, Y i (ω i)) ^ (m + m) ≤
        2 * ((m + m).factorial : ℝ) / lam ^ (m + m) * Real.exp ((n : ℝ) * lam ^ 2 / 8) := by
    have hfac_pos : (0 : ℝ) < ((m + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hlam_pow_pos : (0 : ℝ) < lam ^ (m + m) := pow_pos hlam_pos _
    have hpt : ∀ ω : ∀ i : Fin n, α i, (∑ i, Y i (ω i)) ^ (m + m) ≤
        ((m + m).factorial : ℝ) / lam ^ (m + m) *
          (Real.exp (lam * ∑ i, Y i (ω i)) + Real.exp ((-lam) * ∑ i, Y i (ω i))) := by
      intro ω
      have h1 := hexp_le (lam * ∑ i, Y i (ω i))
      rw [mul_pow, ← neg_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hfac_pos.le
      rw [mul_div_cancel₀ _ hfac_pos.ne'] at h2
      have h3 := div_le_div_of_nonneg_right h2 hlam_pow_pos.le
      rw [mul_div_cancel_left₀ _ hlam_pow_pos.ne'] at h3
      simpa [div_mul_eq_mul_div, mul_div_assoc] using h3
    calc
      ∑ ω, (Q ω).toReal * (∑ i, Y i (ω i)) ^ (m + m)
          ≤ ∑ ω, (Q ω).toReal * (((m + m).factorial : ℝ) / lam ^ (m + m) *
              (Real.exp (lam * ∑ i, Y i (ω i)) + Real.exp ((-lam) * ∑ i, Y i (ω i)))) :=
            Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg)
      _ = ((m + m).factorial : ℝ) / lam ^ (m + m) *
            ((∑ ω, (Q ω).toReal * Real.exp (lam * ∑ i, Y i (ω i))) +
             (∑ ω, (Q ω).toReal * Real.exp ((-lam) * ∑ i, Y i (ω i)))) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ω _ => ?_); ring
      _ ≤ ((m + m).factorial : ℝ) / lam ^ (m + m) *
            (Real.exp ((n : ℝ) * lam ^ 2 / 8) + Real.exp ((n : ℝ) * (-lam) ^ 2 / 8)) := by
            gcongr
            · exact hmgf_bound lam
            · exact hmgf_bound (-lam)
      _ = 2 * ((m + m).factorial : ℝ) / lam ^ (m + m) * Real.exp ((n : ℝ) * lam ^ 2 / 8) := by
            rw [neg_sq]; ring
  -- Step 4: Substitute `lam = √(8m / n)` and apply Stirling's upper bound to `(2m)!`.
  have hlam_sq : lam ^ 2 = 8 * (m : ℝ) / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hlam_pow : lam ^ (m + m) = (8 * (m : ℝ) / (n : ℝ)) ^ m := by
    rw [show m + m = 2 * m by omega, pow_mul, hlam_sq]
  have hexp_arg : (n : ℝ) * lam ^ 2 / 8 = (m : ℝ) := by
    rw [hlam_sq]; field_simp
  have hstir := factorial_le_stirling (m := m + m) (by omega)
  have hmom_final :
      ∑ ω, (Q ω).toReal * (∑ i, Y i (ω i)) ^ (m + m) ≤
        bellareRompelConst (m + m) * ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m := by
    refine le_trans hmom_bound ?_
    rw [hlam_pow, hexp_arg]
    have h1 : 2 * ((m + m).factorial : ℝ) / (8 * (m : ℝ) / (n : ℝ)) ^ m * Real.exp (m : ℝ) ≤
        2 * (Real.sqrt (2 * Real.pi * ((m + m : ℕ) : ℝ)) *
            (((m + m : ℕ) : ℝ) / Real.exp 1) ^ (m + m) *
            Real.exp (1 / (12 * ((m + m : ℕ) : ℝ)))) /
          (8 * (m : ℝ) / (n : ℝ)) ^ m * Real.exp (m : ℝ) := by
      gcongr
    refine le_trans h1 ?_
    -- Simplify powers of `2m`, `e`, `n`, and `8m`.
    have hpow_alg :
        (((m + m : ℕ) : ℝ) / Real.exp 1) ^ (m +
          m) / (8 * (m : ℝ) / (n : ℝ)) ^ m * Real.exp (m : ℝ) =
        Real.exp (-((m + m : ℕ) : ℝ) / 2) *
          ((1 / 4 : ℝ) ^ m * ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m) := by
      have hcast : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      have he1 : (Real.exp 1) ^ (m + m) = Real.exp (2 * (m : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have he2 : Real.exp (-((m + m : ℕ) : ℝ) / 2) = Real.exp (-(m : ℝ)) := by
        rw [hcast]; congr 1; ring
      have he3 : Real.exp (m : ℝ) / Real.exp (2 * (m : ℝ)) = Real.exp (-(m : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hnum : (2 * (m : ℝ)) ^ (m + m) = (4 * (m : ℝ) ^ 2) ^ m := by
        rw [show m + m = 2 * m by omega, pow_mul]; congr 1; ring
      rw [div_pow, he2, hcast, he1, hnum, ← he3]
      have hprod : (4 * (m : ℝ) ^ 2) ^ m / (8 * (m : ℝ) / (n : ℝ)) ^ m =
          (1 / 4 : ℝ) ^ m * ((n : ℝ) * (2 * (m : ℝ))) ^ m := by
        rw [← div_pow, ← mul_pow]
        congr 1
        field_simp
        ring
      calc
        (4 * (m : ℝ) ^ 2) ^ m / Real.exp (2 * (m : ℝ)) / (8 * (m : ℝ) / (n : ℝ)) ^ m *
            Real.exp (m : ℝ)
            = (Real.exp (m : ℝ) / Real.exp (2 * (m : ℝ))) *
                ((4 * (m : ℝ) ^ 2) ^ m / (8 * (m : ℝ) / (n : ℝ)) ^ m) := by ring
        _ = (Real.exp (m : ℝ) / Real.exp (2 * (m : ℝ))) *
              ((1 / 4 : ℝ) ^ m * ((n : ℝ) * (2 * (m : ℝ))) ^ m) := by rw [hprod]
    have hsqrt2 : Real.sqrt (2 * Real.pi * ((m + m : ℕ) : ℝ)) =
        Real.sqrt 2 * Real.sqrt (Real.pi * ((m + m : ℕ) : ℝ)) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    have hsqrt2_quarter : Real.sqrt 2 * (1 / 4 : ℝ) ^ m ≤ 1 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hq : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
      nlinarith [Real.sqrt_nonneg 2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]
    have hexp12 : Real.exp (1 / (12 * ((m + m : ℕ) : ℝ))) ≤
        Real.exp (1 / (6 * ((m + m : ℕ) : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hkm : (0 : ℝ) < ((m + m : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hrew :
        2 * (Real.sqrt (2 * Real.pi * ((m + m : ℕ) : ℝ)) *
            (((m + m : ℕ) : ℝ) / Real.exp 1) ^ (m + m) *
            Real.exp (1 / (12 * ((m + m : ℕ) : ℝ)))) /
          (8 * (m : ℝ) / (n : ℝ)) ^ m * Real.exp (m : ℝ) =
        2 * Real.sqrt (2 * Real.pi * ((m + m : ℕ) : ℝ)) *
          Real.exp (1 / (12 * ((m + m : ℕ) : ℝ))) *
          ((((m + m : ℕ) : ℝ) / Real.exp 1) ^ (m + m) / (8 * (m : ℝ) / (n : ℝ)) ^ m *
            Real.exp (m : ℝ)) := by ring
    rw [hrew, hpow_alg, hsqrt2]
    simp only [bellareRompelConst]
    calc
      2 * (Real.sqrt 2 * Real.sqrt (Real.pi * ((m + m : ℕ) : ℝ))) *
          Real.exp (1 / (12 * ((m + m : ℕ) : ℝ))) *
          (Real.exp (-((m + m : ℕ) : ℝ) / 2) *
            ((1 / 4 : ℝ) ^ m * ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m))
          = (Real.sqrt 2 * (1 / 4 : ℝ) ^ m) *
              (2 * Real.sqrt (Real.pi * ((m + m : ℕ) : ℝ)) *
                Real.exp (1 / (12 * ((m + m : ℕ) : ℝ))) *
                Real.exp (-((m + m : ℕ) : ℝ) / 2) *
                ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m) := by ring
      _ ≤ 1 * (2 * Real.sqrt (Real.pi * ((m + m : ℕ) : ℝ)) *
                Real.exp (1 / (6 * ((m + m : ℕ) : ℝ))) *
                Real.exp (-((m + m : ℕ) : ℝ) / 2) *
                ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m) := by gcongr
      _ = 2 * Real.sqrt (Real.pi * ((m + m : ℕ) : ℝ)) *
            Real.exp (1 / (6 * ((m + m : ℕ) : ℝ))) *
            Real.exp (-((m + m : ℕ) : ℝ) / 2) *
            ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m := one_mul _
  -- Step 5: Divide by `t^(2m) = (t^2)^m`.
  have hset_eq : {ω : ∀ i : Fin n, α i |
        t ≤ |(∑ i, X i (ω i)) - ∑ i, ∑ a, (coordMarginal P i a).toReal * X i a|} =
      {ω : ∀ i : Fin n, α i | t ≤ |∑ i, Y i (ω i)|} := by
    ext ω; simp [hsub_eq, μ]
  rw [hset_eq]
  refine le_trans hmarkov ?_
  rw [hmom_eq]
  have ht_pow : t ^ (m + m) = (t ^ 2) ^ m := by
    rw [show m + m = 2 * m by omega, pow_mul]
  calc
    (∑ ω, (Q ω).toReal * (∑ i, Y i (ω i)) ^ (m + m)) / t ^ (m + m)
        ≤ (bellareRompelConst (m + m) * ((n : ℝ) * ((m + m : ℕ) : ℝ)) ^ m) / t ^ (m + m) := by
          gcongr
    _ = bellareRompelConst (m + m) * (((n : ℝ) * ((m + m : ℕ) : ℝ)) / t ^ 2) ^ m := by
          rw [ht_pow, div_pow, mul_div_assoc]

end

end Papers.arxiv_2511_14127

