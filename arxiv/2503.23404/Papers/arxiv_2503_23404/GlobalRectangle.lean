module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_23404.NormRegimes
import CslibFrontier.Foundations.Analysis.LpNorm
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy of Global Rectangles (Lemmas 3.2, 3.3, and 2.11)

This module formalizes Section 3.1 and Section 3.3 of *Multi-Pass Streaming Lower Bounds for
Approximating Max-Cut* (`arXiv:2503.23404`, `global_rectangle.tex:50-151, 473-571` and
`structure_vs_randomness.tex:294-308`):

* **Lemma 3.2** (`global_set_norm_bound`, `lem:norm`), proved unconditionally for all `K ≥ 1` and
  `γ, η ∈ (0, 1/10)` via the stronger `L^K`-vanishing theorem `global_set_norm_tendsto_zero`.
* **Lemma 3.3** (`relation_between_yes_no`, `lem:relation_between_yes_no`).
* **Lemma 2.11** (`discrepancy_bound`, `lem:main`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

section Lemma32

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Stronger vanishing form of **Lemma 3.2** (`global_rectangle.tex:50-151`, `lem:norm`):
for every `α > 0`, `K ≥ 1`, `γ, η ∈ (0, 1/10)`, and `ε > 0`, for all sufficiently large `|U|`,
whenever `A ⊆ Ω_{z'}` is a `z'`-global set of relative density at least `2^{-η |U|^{1/3}}`
and `z` is an acyclic constraint subsuming `z'` with `|supp(z)| ≤ γ |U|^{1/3}`, the normalized
density `h(x) = 2^{|U| - |supp(z')|} Pr[x | A] - 1` on `L(z)` satisfies `‖h‖_K ≤ ε`. -/
theorem global_set_norm_tendsto_zero {α : ℝ} (hα0 : 0 < α)
    {K : ℕ} (hK : 1 ≤ K) {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 10)
    (hη0 : 0 < η) (hη1 : η < 1 / 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (U : Type*) [Fintype U] [DecidableEq U],
      N₀ ≤ Fintype.card U →
      ∀ (m : ℕ), (α / 2) * (Fintype.card U : ℝ) ≤ (m : ℝ) → 10 ^ 7 * m ≤ Fintype.card U →
      ∀ (z' z : SignedGraph U), IsRestriction m z' → Subsumes z z' →
        (toSimpleGraph (supp z)).IsAcyclic →
        ((supp z).card : ℝ) ≤ γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) →
      ∀ (A : Finset (LabeledMatching U m)), IsGlobalSet z' A →
        (2 : ℝ) ^ (-(η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))) ≤
          (A.card : ℝ) / ((restrictedSpace m z').card : ℝ) →
        Cslib.lpNorm (K : ℝ) (fun x : {x : U → Bool // x ∈ affineSubspace z} =>
          (2 : ℝ) ^ (Fintype.card U - (supp z').card) * condProb A x.1 - 1) ≤ ε := by
  -- Reduce `K = 1` to `K' = max 2 K` and `ε` to `ε₁ = min ε 1 ≤ 1`
  set K' : ℕ := max 2 K
  have hK'2 : 2 ≤ K' := le_max_left 2 K
  set ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  have hε₁_le : ε₁ ≤ ε := min_le_left ε 1
  -- Compute explicit constant `C_low` for Regimes 1 & 2 and threshold `N₀`
  set D_K : ℕ := 4 * (K' - 1) ^ 2
  set C_low : ℝ := (4 + 6 * ((K' : ℝ) - 1) ^ 2) +
    (8 * (D_K : ℝ) ^ 2 * ((K' : ℝ) - 1) ^ (2 * D_K) + 16 * ((K' : ℝ) - 1) ^ 2 + 1)
  set C_mid : ℝ := 4 * ((K' : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η)
  set C_tail : ℝ := max 1 (Real.logb 2 (2 / ε₁))
  -- Choose `U₀ ≥ 4` large enough for all 4 regimes simultaneously
  set U₀ : ℝ := max (max 100 (4 * ((K' : ℝ) - 1) ^ 2))
    (max (max (8 * C_low / ε₁ ^ 2 + 2) ((8 * C_mid / ε₁ ^ 2 + 2) ^ (2 / 3 : ℝ)))
      (max (max ((2 * (K' : ℝ)) ^ 2) (2 * C_tail))
        (max ((20 / α) ^ (1 / 2 : ℝ)) ((40 / α) ^ (1 / 3 : ℝ)))))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (U₀ ^ 3 + 100)
  refine ⟨max N₀ 1000, fun U _ _ hn m hm_lb hnm z' z hz' hSub hAcyc hz_card A hA hAdens => ?_⟩
  classical
  -- Monotonicity reduces `K` to `K' = max 2 K` and target `ε` to `ε₁`
  have hKK' : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_right 2 K
  refine ((Cslib.lpNorm_le_lpNorm_of_exponent_le (by exact_mod_cast hK)
    hKK' _).trans ?_).trans hε₁_le
  set n := Fintype.card U
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hn1000 : 1000 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_gt_U0 : U₀ ≤ u := by
    have hU0_pos : 0 ≤ U₀ := by
      have : (100 : ℝ) ≤ max 100 (4 * ((K' : ℝ) - 1) ^ 2) := le_max_left _ _
      exact le_trans (by norm_num) (le_trans this (le_max_left _ _))
    have h1 : U₀ ^ 3 ≤ (n : ℝ) := by
      have hN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
      linarith
    calc U₀ = (U₀ ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast U₀ 3, ← Real.rpow_mul hU0_pos]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (pow_nonneg hU0_pos 3) h1 (by norm_num)
  have hu100 : 100 ≤ u := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hu_gt_U0
  have hKu4 : 4 * ((K' : ℝ) - 1) ^ 2 ≤ u :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hu_gt_U0
  have hKu2 : 2 * ((K' : ℝ) - 1) ≤ u := by
    have hK'1 : (1 : ℝ) ≤ (K' : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'2
      linarith
    nlinarith
  have hu3 : u ^ 3 = (n : ℝ) := by
    simp only [u]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]; norm_num
  have hsqrt_eq : Real.sqrt (n : ℝ) = u ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← hu3, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]
    congr 1; norm_num
  -- Set up restriction `z'`, free set `U'`, `A' = restrictSet hz' A`, and partitions `B'`, `B`
  have hzm : IsMatching (supp z') := (isMatching_and_card_le_of_isRestriction hz').1
  have hzc : (supp z').card ≤ m := (isMatching_and_card_le_of_isRestriction hz').2
  have hmn : 2 * m ≤ n := by omega
  set U' := {v : U // v ∉ incidentVertices (supp z')}
  set m' := m - (supp z').card
  set A' := restrictSet hz' A
  have hAsub : A ⊆ restrictedSpace m z' := (isGlobalSet_iff.mp hA).1
  have hA'_card : A'.card = A.card := card_restrictSet hz' hAsub
  have hA'_glob : IsGlobal A' := isGlobal_restrictSet hz' hA
  have hsp_pos : (0 : ℝ) < ((restrictedSpace m z').card : ℝ) := Nat.cast_pos.mpr hz'.card_pos
  have hAne : A.Nonempty := by
    rw [← card_pos]
    have hpos : (0 : ℝ) < (A.card : ℝ) := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(η * u)) := Real.rpow_pos_of_pos (by norm_num) _
      have := (le_div_iff₀ hsp_pos).mp hAdens
      nlinarith
    exact_mod_cast hpos
  have hA'ne : A'.Nonempty := card_pos.mp (hA'_card ▸ hAne.card_pos)
  have hU'_card : Fintype.card U' = n - 2 * (supp z').card := card_compl_incidentVertices hzm
  have ht_le_z : (supp z').card ≤ (supp z).card := card_le_card hSub.supp_subset
  have hz_le_u : ((supp z).card : ℝ) ≤ (1 / 10 : ℝ) * u := by nlinarith
  have ht_le_u : ((supp z').card : ℝ) ≤ (1 / 10 : ℝ) * u :=
    (Nat.cast_le.mpr ht_le_z).trans hz_le_u
  have hKm1 : (0 : ℝ) ≤ (K' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'2
    linarith
  have hu_le_n : u ≤ (n : ℝ) := by
    have h1 : 1 ≤ u ^ 2 := by nlinarith only [hu100]
    nlinarith only [h1, hu3, hu_pos]
  have hU'_half : (n : ℝ) / 2 ≤ (Fintype.card U' : ℝ) := by
    have h2t : 2 * (supp z').card ≤ n := by
      have hle : (2 * ((supp z').card : ℝ)) ≤ (n : ℝ) / 2 := by linarith only [ht_le_u, hu_le_n]
      have : ((2 * (supp z').card : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith only [hle, hn_pos]
      exact_mod_cast this
    rw [hU'_card, Nat.cast_sub h2t]; push_cast; linarith only [ht_le_u, hu_le_n]
  have hnm' : 10 ^ 7 * m' ≤ Fintype.card U' := by
    rw [hU'_card]; omega
  -- Define `f : (U' → Bool) → ℝ`, `g : (U → Bool) → ℝ`, and `h : (Fin k → Bool) → ℝ`
  let k := forestNumBlocks z
  let k' := forestNumBlocks z'
  let B := forestPartition z
  let B' := forestPartition z'
  let b := forestShift z
  have hRef : B'.Refines B := forestPartition_refines_of_subsumes hSub
  set g : (U → Bool) → ℝ := fun x => (2 : ℝ) ^ (n - (supp z').card) * condProb A x - 1
  set f : (U' → Bool) → ℝ := fun x => (2 : ℝ) ^ Fintype.card U' * condProb A' x - 1
  set h : (Fin k → Bool) → ℝ := fun w => g (fromCube B b w)
  set g' : (Fin k' → Bool) → ℝ := fun w => g (fromCube B' b w)
  -- Identify `L(z)` with `Fin k → Bool` via `fromCube B b`
  have hLz_eq : affineSubspace z = partitionSubspace B b :=
    affineSubspace_eq_partitionSubspace_forest hAcyc (Subsumes.refl z)
  let eqvLz : (Fin k → Bool) ≃ {x : U → Bool // x ∈ affineSubspace z} :=
    { toFun := fun w => ⟨fromCube B b w, hLz_eq ▸ fromCube_mem_partitionSubspace B b w⟩
      invFun := fun x => toCube B b x.1
      left_inv := fun w => toCube_fromCube B b w
      right_inv := fun x => Subtype.ext (fromCube_toCube B b (hLz_eq ▸ x.2)) }
  have hnorm_eq : Cslib.lpNorm (K' : ℝ) (fun x : {x : U → Bool // x ∈ affineSubspace z} => g x.1) =
      Cslib.lpNorm (K' : ℝ) h :=
    (Cslib.lpNorm_equiv eqvLz (K' : ℝ) (fun x => g x.1)).symm
  rw [hnorm_eq]
  -- Verify `g x = f (fun u => x u.1)` on `partitionSubspace B' b = L(z')`
  have hgf : ∀ x ∈ partitionSubspace B' b, g x = f (fun v : U' => x v.1) := by
    intro x hx
    have hx' : x ∈ affineSubspace z' :=
      (affineSubspace_eq_partitionSubspace_forest hAcyc hSub).symm ▸ hx
    have hcr := condProb_eq_restrict hz' hmn hAsub hx'
    simp only [g, f, n, U', A'] at hcr ⊢
    rw [hcr]
  -- Show `g'` is `(η u / 2, 0, 1)`-decaying via Lemma 3.4 + `isDecaying_lift_matching`
  set w_A : ℝ := Real.logb 2 ((Fintype.card (RestrictedMatching U m (supp z')) : ℝ) / (A'.card : ℝ))
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'ne.card_pos
  have hOm'_eq : (Fintype.card (RestrictedMatching U m (supp z')) : ℝ) =
      ((restrictedSpace m z').card : ℝ) := by exact_mod_cast (card_restrictedSpace hz').symm
  have hOm'_pos : (0 : ℝ) < (Fintype.card (RestrictedMatching U m (supp z')) : ℝ) := by
    rw [hOm'_eq]; exact hsp_pos
  have hA'_eq_pow : (A'.card : ℝ) =
      (2 : ℝ) ^ (-w_A) * (Fintype.card (RestrictedMatching U m (supp z')) : ℝ) := by
    have hpos : (0 : ℝ) < (Fintype.card (RestrictedMatching U m (supp z')) : ℝ) / (A'.card : ℝ) :=
      div_pos hOm'_pos hA'_pos
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos, inv_div]
    field_simp
  have hwA_le : w_A ≤ η * u := by
    have hratio_le : (Fintype.card (RestrictedMatching U m (supp z')) : ℝ) / (A'.card : ℝ) ≤
        (2 : ℝ) ^ (η * u) := by
      rw [hOm'_eq, hA'_card]
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hAdens
      rw [inv_div, ← Real.rpow_neg (by norm_num), neg_neg] at hinv
      exact hinv
    have hpos : (0 : ℝ) < (Fintype.card (RestrictedMatching U m (supp z')) : ℝ) / (A'.card : ℝ) :=
      div_pos hOm'_pos hA'_pos
    calc w_A ≤ Real.logb 2 ((2 : ℝ) ^ (η * u)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hratio_le
      _ = η * u := Real.logb_rpow (by norm_num) (by norm_num)
  have hwA_nonneg : 0 ≤ w_A := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [one_le_div hA'_pos]; exact_mod_cast Finset.card_le_univ A'
  have hm'w : 10 * (w_A + 1) ≤ (m' : ℝ) := by
    have hu_alpha1 : (20 / α) ^ (1 / 2 : ℝ) ≤ u :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hu_gt_U0
    have hu_alpha2 : (40 / α) ^ (1 / 3 : ℝ) ≤ u :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hu_gt_U0
    have hu2_ge : 20 / α ≤ u ^ 2 := by
      calc 20 / α = ((20 / α) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_alpha1 2
    have hu3_ge : 40 / α ≤ u ^ 3 := by
      calc 40 / α = ((40 / α) ^ (1 / 3 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu_alpha2 3
    have h1 : 10 * (η * u + 1) + (1 / 10 : ℝ) * u ≤ (α / 2) * (n : ℝ) := by
      have ha1 : 20 * u ≤ α * u ^ 3 := by
        have hdiv := (div_le_iff₀ hα0).mp hu2_ge
        nlinarith only [hdiv, hu_pos]
      have ha2 : 40 ≤ α * u ^ 3 := by rw [mul_comm]; exact (div_le_iff₀ hα0).mp hu3_ge
      rw [← hu3]; nlinarith only [ha1, ha2, hη1, hu_pos]
    rw [Nat.cast_sub hzc]; linarith only [hm_lb, h1, ht_le_u, hwA_le]
  have hf_dec_wA := global_implies_decay hnm' hm'w hA'_glob hA'ne hA'_eq_pow
  have hf_dec : IsDecaying (η * u / 2) 0 2 f := by
    rcases isDecaying_iff.mp hf_dec_wA with ⟨h1, h2, h3⟩
    rw [isDecaying_iff]
    refine ⟨h1, h2, fun d hd1 h2d => (h3 d hd1 h2d).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hwA0 : 0 < w_A
    · exact decayBoundF_mono_w (by linarith) (by linarith)
    · have hwA_eq : w_A = 0 := le_antisymm (not_lt.mp hwA0) hwA_nonneg
      rw [hwA_eq, zero_div, decayBoundF_of_gt (by positivity : (0 : ℝ) < (d : ℝ)) (by omega)]
      simp only [mul_zero, Real.rpow_zero, mul_one]
      by_cases hdw : (d : ℝ) ≤ η * u / 2
      · rw [decayBoundF_of_le hdw]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h4 : (d : ℝ) / (4 * (Fintype.card U' : ℝ)) ≤ (d : ℝ) / (Fintype.card U' : ℝ) := by
          have hcard_pos : (0 : ℝ) < (Fintype.card U' : ℝ) := by linarith only [hU'_half, hn_pos]
          rw [div_le_div_iff₀ (by positivity) hcard_pos]
          nlinarith only [hcard_pos, show (0 : ℝ) ≤ (d : ℝ) by positivity]
        exact h4.trans (div_le_div_of_nonneg_right hdw (Nat.cast_nonneg _))
      · rw [decayBoundF_of_gt (not_le.mp hdw) (by omega)]
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have h3t : 3 * (supp z').card ≤ n := by
    have hR : (3 : ℝ) * ((supp z').card : ℝ) ≤ (n : ℝ) := by linarith only [ht_le_u, hu_le_n]
    exact_mod_cast hR
  have hg'_dec : IsDecaying (η * u / 2) 0 1 g' :=
    isDecaying_lift_matching hzm h3t b g f hgf (by positivity) hf_dec
  -- `L^∞` bound on `h`: `|h w| ≤ 2^{η u}`
  have hLinf : ∀ w : Fin k → Bool, |h w| ≤ (2 : ℝ) ^ (η * u) := by
    intro w
    have hmemB' : fromCube B b w ∈ partitionSubspace B' b := by
      have h1 : fromCube B b w ∈ affineSubspace z :=
        hLz_eq ▸ fromCube_mem_partitionSubspace B b w
      exact (affineSubspace_eq_partitionSubspace_forest hAcyc hSub) ▸
        affineSubspace_antitone hSub h1
    change |g (fromCube B b w)| ≤ (2 : ℝ) ^ (η * u)
    rw [hgf _ hmemB']
    have hbd := abs_normCondProb_le (by omega : 2 * m' ≤ Fintype.card U') hA'ne
      (fun v : U' => fromCube B b w v.1)
    refine hbd.trans ?_
    rw [hOm'_eq, hA'_card]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hAdens
    rwa [inv_div, ← Real.rpow_neg (by norm_num), neg_neg] at hinv
  -- Degree cutoff `D₀ = Nat.sqrt n + 1`
  set D₀ : ℕ := Nat.sqrt n + 1
  set D_low : ℕ := Nat.floor (η * u / 2)
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
    exact_mod_cast Nat.sqrt_le n
  have hsqrt_lt : Real.sqrt (n : ℝ) < (D₀ : ℝ) := by
    have hlt : n < D₀ * D₀ := Nat.lt_succ_sqrt n
    have hR : (n : ℝ) < (D₀ : ℝ) * (D₀ : ℝ) := by exact_mod_cast hlt
    rw [Real.sqrt_lt' (by positivity), sq]; exact hR
  have hD0_le : (D₀ : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn1
    push_cast [D₀]; linarith
  have hm_ns_le : (nonSingletonMass B : ℝ) ≤ 2 * γ * u := by
    have h1 : (nonSingletonMass B : ℝ) ≤ 2 * ((supp z).card : ℝ) := by
      exact_mod_cast nonSingletonMass_forestPartition_le hAcyc
    linarith
  have hk_ge : (n : ℝ) / 2 ≤ (k : ℝ) := by
    have hks : k + (supp z).card = n := forestNumBlocks_add_supp hAcyc
    have hR : (k : ℝ) + ((supp z).card : ℝ) = (n : ℝ) := by exact_mod_cast hks
    linarith only [hR, hz_le_u, hu_le_n]
  have h2D0_le_k : 2 * D₀ ≤ k := by
    have h1 : (2 * D₀ : ℝ) ≤ (n : ℝ) / 2 := by
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 8 := by
        have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
        have hsq2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hsq0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg (n : ℝ)
        nlinarith only [h64, hsq2, hsq0]
      linarith only [hD0_le, hsq]
    have hR : ((2 * D₀ : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [h1, hk_ge]
    exact_mod_cast hR
  -- Apply degree split at `2 * D₀`
  refine (lpNorm_le_of_degree_split hK'2 (2 * D₀) h
    (A := ε₁ / 2) (B := (2 : ℝ) ^ (u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ)))
    (by positivity) (by positivity) (by positivity) hLinf ?_ ?_).trans ?_
  · -- Low-degree `‖h^{≤ 2 D₀}‖_{K'} ≤ ε / 2`
    refine (lpNorm_lowDegree_le (by exact_mod_cast hK'2) (2 * D₀) h).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    -- Keep only even levels `2d` (`d ≤ D₀`), since odd levels of `h` vanish
    have hodd_h (j : ℕ) (hj : Odd j) : Cslib.BitString.levelWeight j h = 0 := by
      rw [Cslib.BitString.levelWeight]
      refine sum_eq_zero fun S hS => ?_
      have hSc : Odd S.card := (mem_filter.mp hS).2 ▸ hj
      have hr : Cslib.BitString.fourierCoeff h S =
          ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
        simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
      have h0 : Cslib.BitString.fourierCoeff h S = 0 := by
        rw [hr]
        refine sum_eq_zero fun T hT => ?_
        have hST := (compatSubsets_card_sub hRef hT).1
        rcases (compatSubsets_card_sub hRef hT).2.1 with ⟨r, hr'⟩
        rcases hSc with ⟨s, hs⟩
        have hlv := (isDecaying_iff.mp hg'_dec).2.1 (s + r + 1) (by omega)
        have hfc := Cslib.BitString.fourierCoeff_levelPart (2 * (s + r + 1) - 1) g' T
        rw [hlv] at hfc
        have hz0 : Cslib.BitString.fourierCoeff (0 : (Fin k' → Bool) → ℝ) T = 0 := by
          simp [Cslib.BitString.fourierCoeff]
        rw [hz0] at hfc
        simpa [show T.card = 2 * (s + r + 1) - 1 by omega] using hfc.symm
      rw [h0, zero_pow two_ne_zero]
    have heven_sum : ∑ j ∈ range (2 * D₀ + 1), ((K' : ℝ) - 1) ^ j *
          Cslib.BitString.levelWeight j h =
        ∑ d ∈ range (D₀ + 1), ((K' : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h := by
      rw [← Finset.sum_filter_of_ne (p := Even) fun j _ hne => by
        by_contra hnot; exact hne (by rw [hodd_h j (Nat.not_even_iff_odd.mp hnot), mul_zero])]
      refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
      · intro j hj
        rcases mem_filter.mp hj with ⟨hjR, ⟨d, hd⟩⟩
        exact mem_range.mpr (by have := mem_range.mp hjR; omega)
      · intro j₁ h1 j₂ h2 heq
        rcases (mem_filter.mp h1).2 with ⟨d₁, hd₁⟩
        rcases (mem_filter.mp h2).2 with ⟨d₂, hd₂⟩
        omega
      · intro d hd
        exact ⟨2 * d, mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hd; omega),
          ⟨d, by omega⟩⟩, by omega⟩
      · intro j hj
        rcases (mem_filter.mp hj).2 with ⟨d, hd⟩
        have : 2 * (j / 2) = j := by omega
        rw [this]
    rw [heven_sum]
    -- Split `range (D₀ + 1)` into `d ≤ D_low` and `D_low < d ≤ D₀`, and `W^{2d}` into NS vs ¬NS
    have hDlow_le_D0 : D_low ≤ D₀ := by
      have h1 : (D_low : ℝ) ≤ η * u / 2 := Nat.floor_le (by positivity)
      have h2 : η * u / 2 ≤ Real.sqrt (n : ℝ) := by
        rw [hsqrt_eq]
        have hu1 : u ≤ u ^ (3 / 2 : ℝ) := by
          calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
            _ ≤ u ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        nlinarith only [hu1, hη1, hu_pos]
      have : (D_low : ℝ) < (D₀ : ℝ) := (h1.trans h2).trans_lt hsqrt_lt
      exact_mod_cast this.le
    have hsplit_W (d : ℕ) : Cslib.BitString.levelWeight (2 * d) h =
        (∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
          Cslib.BitString.fourierCoeff h S ^ 2) +
        (∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B)),
          Cslib.BitString.fourierCoeff h S ^ 2) := by
      rw [Cslib.BitString.levelWeight,
        ← Finset.sum_filter_add_sum_filter_not _ (· ⊆ nonSingletonSet B)]
      congr 1 <;> (congr 1; ext S; simp)
    have hdecomp : ∑ d ∈ range (D₀ + 1), ((K' : ℝ) - 1) ^ (2 * d) *
          Cslib.BitString.levelWeight (2 * d) h ≤
        (∑ d ∈ range (D₀ + 1), ((K' : ℝ) - 1) ^ (2 * d) *
          ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
            Cslib.BitString.fourierCoeff h S ^ 2) +
        (∑ d ∈ Icc 1 D_low, ((K' : ℝ) - 1) ^ (2 * d) *
          ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B)),
            Cslib.BitString.fourierCoeff h S ^ 2) +
        (∑ d ∈ Icc (D_low + 1) D₀, ((K' : ℝ) - 1) ^ (2 * d) *
          Cslib.BitString.levelWeight (2 * d) h) := by
      have hsp1 : range (D₀ + 1) = range (D_low + 1) ∪ Icc (D_low + 1) D₀ := by
        ext d; simp only [mem_range, mem_union, mem_Icc]; omega
      have hdj1 : Disjoint (range (D_low + 1)) (Icc (D_low + 1) D₀) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        have := mem_range.mp h1; have := (mem_Icc.mp h2).1; omega
      rw [hsp1, sum_union hdj1]
      refine add_le_add ?_ le_rfl
      simp_rw [hsplit_W, mul_add, sum_add_distrib]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => mem_union_left _ hd) fun _ _ _ =>
          mul_nonneg (pow_nonneg hKm1 _) (sum_nonneg fun _ _ => sq_nonneg _)
      · have hsp0 : range (D_low + 1) = insert 0 (Icc 1 D_low) := by
          ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hsp0, sum_insert (by simp)]
        have h0_emp : univ.filter (fun S : Finset (Fin k) =>
            S.card = 2 * 0 ∧ ¬(S ⊆ nonSingletonSet B)) = ∅ := by
          ext S; simp only [mem_filter, mem_univ, true_and, mul_zero, card_eq_zero, notMem_empty,
            iff_false, not_and]
          intro hS; subst hS; simp
        rw [h0_emp, sum_empty, mul_zero, zero_add]
    -- Apply Regimes 1, 2, 3
    have hR1 : ∑ d ∈ range (D₀ + 1), ((K' : ℝ) - 1) ^ (2 * d) *
        ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
          Cslib.BitString.fourierCoeff h S ^ 2 ≤ (4 + 6 * ((K' : ℝ) - 1) ^ 2) / u ^ 2 := by
      refine all_nonSingleton_level_sum_le hRef b (by linarith only [hu100])
        (by nlinarith only [hm_ns_le, hγ1, hu_pos]) ?_ ?_ ?_ hK'2 hKu2
      · have h0 := (isDecaying_iff.mp hg'_dec).1
        exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
      · intro T hT
        rcases hT with ⟨r, hr⟩
        have hlv := (isDecaying_iff.mp hg'_dec).2.1 (r + 1) (by omega)
        have hfc := Cslib.BitString.fourierCoeff_levelPart (2 * (r + 1) - 1) g' T
        rw [hlv] at hfc
        have hz0 : Cslib.BitString.fourierCoeff (0 : (Fin k' → Bool) → ℝ) T = 0 := by
          simp [Cslib.BitString.fourierCoeff]
        rw [hz0] at hfc
        simpa [show T.card = 2 * (r + 1) - 1 by omega] using hfc.symm
      · intro T r hr hTcard
        have hc := partFourierCoeff_lift_matching z' b g f hgf T
        rw [partFourierCoeff_eq] at hc
        change |Cslib.BitString.fourierCoeff g' T| ≤ _
        rw [hc]
        by_cases hTf : T ⊆ freeBlockSet z'
        · simp only [hTf, ↓reduceIte, abs_mul]
          have hsign1 : |∏ v ∈ pullbackFree z' T, Cslib.BitString.signVal (b v.1)| = 1 := by
            rw [Finset.abs_prod]
            refine prod_eq_one fun v _ => by cases b v.1 <;> norm_num [Cslib.BitString.signVal]
          rw [hsign1, one_mul]
          have hfb := abs_fourierCoeff_normCondProb_le (by omega : 2 * m' ≤ Fintype.card U')
            hA'_glob hA'ne hr (by rw [card_pullbackFree hTf, hTcard])
          refine hfb.trans (pow_le_pow_left₀ (by positivity) ?_ r)
          have hU'_pos : (0 : ℝ) < (Fintype.card U' : ℝ) := by linarith
          have hm'_ratio : (m' : ℝ) / (Fintype.card U' : ℝ) ≤ (10 : ℝ) ^ (-(7 : ℤ)) := by
            rw [div_le_iff₀ hU'_pos]
            have hR : (10 ^ 7 : ℝ) * (m' : ℝ) ≤ (Fintype.card U' : ℝ) := by exact_mod_cast hnm'
            norm_num; linarith
          calc (24 * (m' : ℝ) * (r : ℝ)) / ((Fintype.card U' : ℝ) ^ 2)
              = 24 * ((m' : ℝ) / (Fintype.card U' : ℝ)) * ((r : ℝ) / (Fintype.card U' : ℝ)) := by
                field_simp
            _ ≤ 24 * (10 : ℝ) ^ (-(7 : ℤ)) * ((r : ℝ) / ((n : ℝ) / 2)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hm'_ratio (by norm_num))
                  (div_le_div_of_nonneg_left (Nat.cast_nonneg r) (by positivity) hU'_half)
                  (by positivity) (by positivity)
            _ = (48 * (10 : ℝ) ^ (-(7 : ℤ)) * (r : ℝ)) / (u ^ 3) := by rw [hu3]; ring
        · simp only [hTf, ↓reduceIte, abs_zero]; positivity
    have hR2 : ∑ d ∈ Icc 1 D_low, ((K' : ℝ) - 1) ^ (2 * d) *
        ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B)),
          Cslib.BitString.fourierCoeff h S ^ 2 ≤
        (8 * (D_K : ℝ) ^ 2 * ((K' : ℝ) - 1) ^ (2 * D_K) + 16 * ((K' : ℝ) - 1) ^ 2 + 1) / u :=
      partial_nonSingleton_level_sum_le hRef b hγ0 hγ1 hη0 hη1 hn1
        (hk_ge.trans (by exact_mod_cast card_le_of_refines hRef)) hm_ns_le hg'_dec hK'2
        (Nat.floor_le (by positivity)) hKu4
    have hmid_bd : C_mid / Real.sqrt (n : ℝ) ≤ ε₁ ^ 2 / 8 := by
      have hU_mid : (8 * C_mid / ε₁ ^ 2 + 2) ^ (2 / 3 : ℝ) ≤ u :=
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hu_gt_U0
      have hsqrt_ge : 8 * C_mid / ε₁ ^ 2 + 2 ≤ Real.sqrt (n : ℝ) := by
        rw [hsqrt_eq]
        calc 8 * C_mid / ε₁ ^ 2 + 2
            = ((8 * C_mid / ε₁ ^ 2 + 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ u ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hU_mid (by norm_num)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have h1 : 8 * C_mid ≤ ε₁ ^ 2 * Real.sqrt (n : ℝ) := by
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε₁ ^ 2)).mp
          (by linarith only [hsqrt_ge] : 8 * C_mid / ε₁ ^ 2 ≤ Real.sqrt (n : ℝ))
        linarith only [h2]
      linarith only [h1]
    have hmid_half : ((K' : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
      have hε2 : ε₁ ^ 2 / 8 ≤ 1 / 2 := by nlinarith only [hε₁_pos, hε₁_le1]
      have hC4 : C_mid / Real.sqrt (n : ℝ) ≤ 1 / 2 := hmid_bd.trans hε2
      have hC4' : 4 * (((K' : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (n : ℝ)) =
          C_mid / Real.sqrt (n : ℝ) := by simp only [C_mid]; ring
      have hnn : 0 ≤ ((K' : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (n : ℝ) := by positivity
      linarith only [hC4, hC4', hnn]
    have hDlow_gt : η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2 < ((D_low + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (η * u / 2)
    have hR3 : ∑ d ∈ Icc (D_low + 1) D₀, ((K' : ℝ) - 1) ^ (2 * d) *
        Cslib.BitString.levelWeight (2 * d) h ≤
        4 * (((K' : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (n : ℝ)) :=
      mid_degree_level_sum_le hRef b hγ1 hη0 hη1 hn1 hk_ge hm_ns_le hg'_dec hK'2
        hDlow_gt hD0_le h2D0_le_k hmid_half
    have hR1_le : (4 + 6 * ((K' : ℝ) - 1) ^ 2) / u ^ 2 ≤ (4 + 6 * ((K' : ℝ) - 1) ^ 2) / u := by
      refine div_le_div_of_nonneg_left (by positivity) hu_pos ?_
      nlinarith only [hu100]
    have hlow_bd : C_low / u ≤ ε₁ ^ 2 / 8 := by
      have hU_low : 8 * C_low / ε₁ ^ 2 + 2 ≤ u :=
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hu_gt_U0
      rw [div_le_iff₀ hu_pos]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε₁ ^ 2)).mp
        (by linarith only [hU_low] : 8 * C_low / ε₁ ^ 2 ≤ u)
      linarith only [h1]
    calc ∑ d ∈ range (D₀ + 1), ((K' : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h
        ≤ (4 + 6 * ((K' : ℝ) - 1) ^ 2) / u +
            (8 * (D_K : ℝ) ^ 2 * ((K' : ℝ) - 1) ^ (2 * D_K) +
              16 * ((K' : ℝ) - 1) ^ 2 + 1) / u +
            C_mid / Real.sqrt (n : ℝ) := by
          have h1 := hR1.trans hR1_le
          have h3 : 4 * (((K' : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (n : ℝ)) =
              C_mid / Real.sqrt (n : ℝ) := by simp only [C_mid]; ring
          linarith only [hdecomp, h1, hR2, hR3, h3]
      _ = C_low / u + C_mid / Real.sqrt (n : ℝ) := by simp only [C_low]; ring
      _ ≤ ε₁ ^ 2 / 8 + ε₁ ^ 2 / 8 := add_le_add hlow_bd hmid_bd
      _ = (ε₁ / 2) ^ 2 := by ring
  · -- High-degree tail `‖h^{> 2 D₀}‖₂ ≤ 2^{u/2 - (3/2) D₀}`
    have hD0_gt : η * u / 2 < (D₀ : ℝ) := by
      have hu1 : u ≤ Real.sqrt (n : ℝ) := by
        rw [hsqrt_eq]
        calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
          _ ≤ u ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hu100]) (by norm_num)
      nlinarith only [hu1, hsqrt_lt, hη1, hu_pos]
    exact high_degree_tail_le hRef b hγ1 hη0 hη1 hn1 hm_ns_le hg'_dec hD0_gt
  · -- Combine low + tail: `ε₁ / 2 + (2^{u/2 - (3/2) D₀} * (2^{η u})^{K' - 1})^{1 / K'} ≤ ε₁`
    have htail_le : ((2 : ℝ) ^ (u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ)) *
        ((2 : ℝ) ^ (η * u)) ^ (K' - 1)) ^ ((K' : ℝ)⁻¹) ≤ ε₁ / 2 := by
      have hU_k : (2 * (K' : ℝ)) ^ 2 ≤ u :=
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hu_gt_U0
      have hU_c : 2 * C_tail ≤ u :=
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hu_gt_U0
      have hsqrt_u : 2 * (K' : ℝ) * u ≤ Real.sqrt (n : ℝ) := by
        rw [hsqrt_eq]
        have h1 : 2 * (K' : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hu_pos.le]
          exact hU_k
        calc 2 * (K' : ℝ) * u ≤ u ^ (1 / 2 : ℝ) * u :=
              mul_le_mul_of_nonneg_right h1 hu_pos.le
          _ = u ^ (3 / 2 : ℝ) := by
              conv_lhs => arg 2; rw [← Real.rpow_one u]
              rw [← Real.rpow_add hu_pos]; congr 1; norm_num
      have hexp_le : (u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ) + ((K' - 1 : ℕ) : ℝ) * (η * u)) *
          (K' : ℝ)⁻¹ ≤ -C_tail := by
        have hK'_pos : (0 : ℝ) < (K' : ℝ) := by positivity
        rw [mul_inv_le_iff₀ hK'_pos]
        have hKm1_eq : ((K' - 1 : ℕ) : ℝ) = (K' : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ K' by omega), Nat.cast_one]
        rw [hKm1_eq]
        have hK'R : (2 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'2
        have h1 : (u / 2) + ((K' : ℝ) - 1) * (η * u) ≤ (K' : ℝ) * u := by
          have hηu : η * u ≤ u / 2 := by nlinarith only [hη1, hu_pos]
          nlinarith only [hK'R, hηu, hu_pos]
        have h2 : (K' : ℝ) * C_tail ≤ (K' : ℝ) * u / 2 := by nlinarith only [hK'_pos, hU_c]
        nlinarith only [h1, h2, hsqrt_lt, hsqrt_u]
      calc ((2 : ℝ) ^ (u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ)) *
              ((2 : ℝ) ^ (η * u)) ^ (K' - 1)) ^ ((K' : ℝ)⁻¹)
          = ((2 : ℝ) ^ (u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ) +
              ((K' - 1 : ℕ) : ℝ) * (η * u))) ^ ((K' : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (η * u)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num), mul_comm (η * u)]
        _ = (2 : ℝ) ^ ((u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ) +
              ((K' - 1 : ℕ) : ℝ) * (η * u)) * (K' : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-C_tail) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ ≤ (2 : ℝ) ^ (-Real.logb 2 (2 / ε₁)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (le_max_right _ _))
        _ = ε₁ / 2 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
              (by positivity), inv_div]
    linarith only [htail_le]

/-- **Lemma 3.2** (`global_rectangle.tex:50-62`, `lem:norm`):
under the hypotheses of Lemma 3.2, for every `ε > 0` and sufficiently large `n = |U|`,
`‖h‖_K ≤ √(4 η γ² K² + 4 η + 2 γ) + ε` on `L(z)`. -/
theorem global_set_norm_bound {α : ℝ} (hα0 : 0 < α)
    {K : ℕ} (hK : 1 ≤ K) {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 10)
    (hη0 : 0 < η) (hη1 : η < 1 / 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (U : Type*) [Fintype U] [DecidableEq U],
      N₀ ≤ Fintype.card U →
      ∀ (m : ℕ), (α / 2) * (Fintype.card U : ℝ) ≤ (m : ℝ) → 10 ^ 7 * m ≤ Fintype.card U →
      ∀ (z' z : SignedGraph U), IsRestriction m z' → Subsumes z z' →
        (toSimpleGraph (supp z)).IsAcyclic →
        ((supp z).card : ℝ) ≤ γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) →
      ∀ (A : Finset (LabeledMatching U m)), IsGlobalSet z' A →
        (2 : ℝ) ^ (-(η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))) ≤
          (A.card : ℝ) / ((restrictedSpace m z').card : ℝ) →
        Cslib.lpNorm (K : ℝ) (fun x : {x : U → Bool // x ∈ affineSubspace z} =>
          (2 : ℝ) ^ (Fintype.card U - (supp z').card) * condProb A x.1 - 1) ≤
          Real.sqrt (4 * η * γ ^ 2 * (K : ℝ) ^ 2 + 4 * η + 2 * γ) + ε := by
  obtain ⟨N₀, hN₀⟩ := global_set_norm_tendsto_zero hα0 hK hγ0 hγ1 hη0 hη1 hε
  refine ⟨N₀, fun U _ _ hn m hm_lb hnm z' z hz' hSub hAcyc hz_card A hA hAdens => ?_⟩
  have h0 := hN₀ U hn m hm_lb hnm z' z hz' hSub hAcyc hz_card A hA hAdens
  linarith [Real.sqrt_nonneg (4 * η * γ ^ 2 * (K : ℝ) ^ 2 + 4 * η + 2 * γ)]

end Lemma32

/-! ### Lemma 3.3 and Lemma 2.11 (`global_rectangle.tex:72-150`) -/

section DiscrepancyBound

/-- Explicit formula for `𝒟_no(R)` as the fraction `|rectSet R| / |Ω|^K`. -/
theorem distNo_rectSet {n m K : ℕ}
    (R : Fin K → Finset (LabeledMatching (Fin n) m)) [Nonempty (LabeledMatching (Fin n) m)] :
    ((distNo n m K).toOuterMeasure (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal =
      ∏ i : Fin K, ((R i).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ) := by
  rw [distNo_eq]
  have hsum : ((Cslib.Probability.PMF.uniformOfFintype (Fin K →
    LabeledMatching (Fin n) m)).toOuterMeasure
        (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal =
      ((rectSet R).card : ℝ) / (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ) := by
    rw [PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [hsum, card_rectSet, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

/-- **Lemma 3.3** (`global_rectangle.tex:72-90`, `lem:relation_between_yes_no`):
for `K ≥ 1`, `2m ≤ n`, and any rectangle `R = A^{(1)} × ⋯ × A^{(K)} ⊆ (Ω^{[n], m})^K`,
`𝒟_yes(R) = 𝒟_no(R) * 2^{(K - 1) n} * ∑_{x ∈ 𝔽₂^n} ∏_{i=1}^K Pr[x | A^{(i)}]`. -/
theorem relation_between_yes_no {n m K : ℕ} (hK : 1 ≤ K) (hmn : 2 * m ≤ n)
    [Nonempty (LabeledMatching (Fin n) m)]
    [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}]
    (R : Fin K → Finset (LabeledMatching (Fin n) m)) :
    ((distYes n m K).toOuterMeasure (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal =
      ((distNo n m K).toOuterMeasure
        (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal *
        (2 : ℝ) ^ ((K - 1) * n) *
        ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x := by
  classical
  -- Evaluate `distYes(rectSet R)` directly by expanding `bind` and `map`
  set ℳ := {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}
  have hM_card : Fintype.card ℳ = (matchings (Fin n) m).card := Fintype.card_coe _
  have hM_pos : 0 < Fintype.card ℳ := by rw [hM_card]; exact card_matchings_pos hmn
  have hOm_card : (Fintype.card (LabeledMatching (Fin n) m) : ℝ) =
      (2 : ℝ) ^ m * (Fintype.card ℳ : ℝ) := by
    rw [card_labeledMatching, hM_card]; push_cast; rfl
  -- Count matchings `M ∈ ℳ` whose `x`-labeling lands in `A`
  have hcount_x (x : Fin n → Bool) (A : Finset (LabeledMatching (Fin n) m)) :
      ((univ.filter fun M : ℳ =>
          labelByBipartition x M.1 (mem_matchings.mp M.2).1
            (mem_matchings.mp M.2).2 ∈ A).card : ℝ) =
        ((A.filter fun y => x ∈ affineSubspace y.toFun).card : ℝ) := by
    exact_mod_cast Finset.card_bij
      (fun (M : ℳ) _ => labelByBipartition x M.1 (mem_matchings.mp M.2).1 (mem_matchings.mp M.2).2)
      (fun (M : ℳ) hM => mem_filter.mpr ⟨(mem_filter.mp hM).2,
        mem_affineSubspace_labelByBipartition x M.1 _ _⟩)
      (fun (M₁ : ℳ) _ (M₂ : ℳ) _ hEq => by
        have hsupp := congrArg (fun y : LabeledMatching (Fin n) m => supp y.toFun) hEq
        rw [supp_labelByBipartition, supp_labelByBipartition] at hsupp
        exact Subtype.ext hsupp)
      (fun y hy => by
        rcases mem_filter.mp hy with ⟨hyA, hx⟩
        have hy_eq : labelByBipartition x (supp y.toFun) y.isMatching_supp y.card_supp = y := by
          let y₁ := labelByBipartition x (supp y.toFun) y.isMatching_supp y.card_supp
          have hy₁_supp : supp y₁.toFun = supp y.toFun := supp_labelByBipartition x _ _ _
          have hy₁_aff : x ∈ affineSubspace y₁.toFun :=
            mem_affineSubspace_labelByBipartition x _ _ _
          ext e
          by_cases he : e ∈ supp y.toFun
          · have he1 : e ∈ supp y₁.toFun := hy₁_supp.symm ▸ he
            rcases e with ⟨e', he'⟩
            induction e' using Sym2.ind with
            | _ u v =>
              have hc1 := (mem_affineSubspace.mp hy₁_aff) ⟨s(u, v), he'⟩ u v rfl
              have hc2 := (mem_affineSubspace.mp hx) ⟨s(u, v), he'⟩ u v rfl
              have hne1 : y₁.toFun ⟨s(u, v), he'⟩ ≠ .zero := mem_supp.mp he1
              have hne2 : y.toFun ⟨s(u, v), he'⟩ ≠ .zero := mem_supp.mp he
              cases h1 : y₁.toFun ⟨s(u, v), he'⟩ <;> cases h2 : y.toFun ⟨s(u, v), he'⟩
              · rfl
              · exact absurd h2 hne2
              · exact absurd (hc2.1 h2) (hc1.2 h1)
              · exact absurd h1 hne1
              · exact absurd h1 hne1
              · exact absurd h1 hne1
              · exact absurd (hc1.1 h1) (hc2.2 h2)
              · exact absurd h2 hne2
              · rfl
          · have hz1 : y₁.toFun e = .zero := by
              by_contra h; exact he (hy₁_supp ▸ mem_supp.mpr h)
            have hz2 : y.toFun e = .zero := by by_contra h; exact he (mem_supp.mpr h)
            rw [hz1, hz2]
        refine ⟨(⟨supp y.toFun, mem_matchings.mpr ⟨y.isMatching_supp, y.card_supp⟩⟩ : ℳ),
          mem_filter.mpr ⟨mem_univ _, hy_eq.symm ▸ hyA⟩, hy_eq⟩)
  -- Compute `(distYes n m K).toOuterMeasure (rectSet R)`
  have hyes_eval :
      ((distYes n m K).toOuterMeasure (rectSet R : Set (Fin K →
        LabeledMatching (Fin n) m))).toReal =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
          ∏ i : Fin K,
            ((R i).filter fun y => x ∈ affineSubspace y.toFun).card / (Fintype.card ℳ : ℝ) := by
    rw [distYes_eq, PMF.toOuterMeasure_bind_apply]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype,
      PMF.toOuterMeasure_map_apply]
    have hinner (x : Fin n → Bool) :
        (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
            ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
              (mem_matchings.mp (M i).2).2) ⁻¹' (rectSet R : Set _)) =
          ((∏ i : Fin K, ((R i).filter fun y => x ∈ affineSubspace y.toFun).card : ℕ) : ENNReal) *
            ((Fintype.card (Fin K → ℳ) : ENNReal))⁻¹ := by
      let Sx : Finset (Fin K → ℳ) := Fintype.piFinset fun i =>
        univ.filter fun M : ℳ =>
          labelByBipartition x M.1 (mem_matchings.mp M.2).1 (mem_matchings.mp M.2).2 ∈ R i
      have hset : ((fun M : Fin K → ℳ => fun i =>
            labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
              (mem_matchings.mp (M i).2).2) ⁻¹' (rectSet R : Set _)) = (Sx : Set (Fin K → ℳ)) := by
        ext M
        simp only [Set.mem_preimage, Finset.mem_coe, mem_rectSet, Sx, Fintype.mem_piFinset,
          mem_filter, mem_univ, true_and]
      rw [hset, PMF.toOuterMeasure_apply_finset]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul, Sx,
        Fintype.card_piFinset]
      congr 2
      refine prod_congr rfl fun i _ => ?_
      exact_mod_cast hcount_x x (R i)
    have hsum_inner :
        ∑ x : Fin n → Bool,
          ((Fintype.card (Fin n → Bool) : ENNReal))⁻¹ *
            (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹' (rectSet R : Set _)) =
        ∑ x : Fin n → Bool,
          ((Fintype.card (Fin n → Bool) : ENNReal))⁻¹ *
            (((∏ i : Fin K,
              ((R i).filter fun y => x ∈ affineSubspace y.toFun).card : ℕ) : ENNReal) *
              ((Fintype.card (Fin K → ℳ) : ENNReal))⁻¹) :=
      sum_congr rfl fun x _ => congrArg _ (hinner x)
    rw [hsum_inner]
    rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← div_eq_mul_inv]
    push_cast
    rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  -- Match the RHS
  by_cases hne : ∀ i : Fin K, (R i).Nonempty
  · rw [hyes_eval, distNo_rectSet]
    have hfactor (x : Fin n → Bool) (i : Fin K) :
        (((R i).filter fun y => x ∈ affineSubspace y.toFun).card : ℝ) / (Fintype.card ℳ : ℝ) =
          (2 : ℝ) ^ n * (((R i).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ)) *
            condProb (R i) x := by
      have hRi_pos : (0 : ℝ) < ((R i).card : ℝ) := Nat.cast_pos.mpr (hne i).card_pos
      have hcond : condProb (R i) x =
          ((R i).card : ℝ)⁻¹ *
            ((((R i).filter fun y => x ∈ affineSubspace y.toFun).card : ℝ) /
              ((2 : ℝ) ^ (n - m))) := by
        rw [condProb_eq]
        congr 1
        have hconst : ∑ y ∈ R i, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
              (affineSubspace y.toFun).card =
            ∑ y ∈ R i, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
              ((2 : ℝ) ^ (n - m)) :=
          sum_congr rfl fun y _ => by
            rw [card_affineSubspace_labeledMatching, Fintype.card_fin]; push_cast; rfl
        rw [hconst, ← Finset.sum_div, Finset.sum_boole]
      rw [hcond, hOm_card]
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hM_ne : (Fintype.card ℳ : ℝ) ≠ 0 := by positivity
      rw [hpow]; field_simp
    simp_rw [hfactor, Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
    have hpowK : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ K = (2 : ℝ) ^ ((K - 1) * n) := by
      rw [← pow_mul, mul_comm n K]
      have hKeq : K * n = n + (K - 1) * n := by
        have : K = 1 + (K - 1) := by omega
        conv_lhs => rw [this]
        ring
      rw [hKeq, pow_add, inv_mul_cancel_left₀ (by positivity)]
    calc ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n) ^ K *
            (∏ i : Fin K, ((R i).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ)) *
            ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x)
        = (∏ i : Fin K, ((R i).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ)) *
            (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ K) *
            ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x := by ring
      _ = _ := by rw [hpowK]
  · -- If some `R i = ∅`, both sides are `0`
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    rw [hyes_eval, distNo_rectSet]
    have hlhs : ∑ x : Fin n → Bool,
        ∏ i : Fin K, (((R i).filter fun y => x ∈ affineSubspace y.toFun).card : ℝ) /
          (Fintype.card ℳ : ℝ) = 0 := by
      refine sum_eq_zero fun x _ => Finset.prod_eq_zero (mem_univ i₀) ?_
      simp [hi₀]
    have hrhs : ∏ i : Fin K, ((R i).card : ℝ) / (Fintype.card (LabeledMatching (Fin n) m) : ℝ) =
      0 :=
      Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    rw [hlhs, hrhs]; ring

/-- **Lemma 2.11** (`structure_vs_randomness.tex:294-305`, `lem:main`, proved at
`global_rectangle.tex:94-150`):
for every `α ∈ (0, 10⁻⁷]`, `K ≥ 1`, `γ, η ∈ (0, 1/10)`, and `ε > 0`, there exists `N₀` such that
for all `n ≥ N₀` and `m` with `(α/2) n ≤ m` and `10⁷ m ≤ n`, every `ζ`-global rectangle `R`
whose restriction supports are pairwise disjoint, acyclic in union, of total size `≤ γ n^{1/3}`,
and of relative density `≥ 2^{-η n^{1/3}}` in each coordinate satisfies
`|𝒟_no(R) - 𝒟_yes(R)| / 𝒟_no(R) ≤ exp(K √(4 η γ² K² + 4 η + 2 γ) + ε) - 1`. -/
theorem discrepancy_bound {α : ℝ} (hα0 : 0 < α)
    {K : ℕ} (hK : 1 ≤ K) {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 10)
    (hη0 : 0 < η) (hη1 : η < 1 / 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n m : ℕ), N₀ ≤ n →
      (α / 2) * (n : ℝ) ≤ (m : ℝ) → 10 ^ 7 * m ≤ n →
      ∀ [Nonempty (LabeledMatching (Fin n) m)]
        [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}]
        (ζ : Fin K → SignedGraph (Fin n)) (R : Fin K → Finset (LabeledMatching (Fin n) m)),
        IsGlobalRect ζ R →
        (∀ i, IsRestriction m (ζ i)) →
        Pairwise (fun i j => Disjoint (supp (ζ i)) (supp (ζ j))) →
        (toSimpleGraph (univ.biUnion fun i => supp (ζ i))).IsAcyclic →
        (restrictionSize ζ : ℝ) ≤ γ * (n : ℝ) ^ (1 / 3 : ℝ) →
        (∀ i, (2 : ℝ) ^ (-(η * (n : ℝ) ^ (1 / 3 : ℝ))) ≤
          ((R i).card : ℝ) / ((restrictedSpace m (ζ i)).card : ℝ)) →
        |((distNo n m K).toOuterMeasure
            (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal -
          ((distYes n m K).toOuterMeasure
            (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal| /
          ((distNo n m K).toOuterMeasure
            (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal ≤
          Real.exp ((K : ℝ) * Real.sqrt (4 * η * γ ^ 2 * (K : ℝ) ^ 2 + 4 * η + 2 * γ) + ε) - 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  obtain ⟨N₀, hN₀⟩ := global_set_norm_bound hα0 hK hγ0 hγ1 hη0 hη1 (div_pos hε hKpos)
  refine ⟨N₀, fun n m hn hm_lb hnm _ _ ζ R hglob hrest hdisj hAcyc_u hsz hdens => ?_⟩
  classical
  have hmn : 2 * m ≤ n := by omega
  -- Combine `ζ` into a single constraint `z` (`global_rectangle.tex:100-106`)
  let z : SignedGraph (Fin n) := fun e =>
    if h : ∃ i : Fin K, e ∈ supp (ζ i) then ζ h.choose e else .zero
  have hSub (i : Fin K) : Subsumes z (ζ i) := by
    intro e he
    have hex : ∃ j : Fin K, e ∈ supp (ζ j) := ⟨i, mem_supp.mpr he⟩
    simp only [z, dite_eq_left hex]
    have heq : hex.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec (mem_supp.mpr he)
    rw [heq]
  have hsupp_z : supp z = univ.biUnion fun i => supp (ζ i) := by
    ext e
    simp only [mem_supp, mem_biUnion, mem_univ, true_and, z]
    split_ifs with hex
    · exact ⟨fun _ => hex, fun _ => hex.choose_spec⟩
    · exact ⟨fun h => absurd rfl h, fun h => absurd h hex⟩
  have hAcyc : (toSimpleGraph (supp z)).IsAcyclic := hsupp_z ▸ hAcyc_u
  have hcard_z : (supp z).card = restrictionSize ζ := by
    rw [hsupp_z, restrictionSize_eq, Finset.card_biUnion (fun i _ j _ hne => hdisj hne)]
  have hz_card : ((supp z).card : ℝ) ≤ γ * (Fintype.card (Fin n) : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hcard_z, Fintype.card_fin]; exact hsz
  -- `L(z) = ⋂_i L(ζ i)` and `|L(z)| = 2^{n - ∑ |supp(ζ i)|}`
  have hLz_inter (x : Fin n → Bool) :
      x ∈ affineSubspace z ↔ ∀ i : Fin K, x ∈ affineSubspace (ζ i) := by
    constructor
    · intro hx i; exact affineSubspace_antitone (hSub i) hx
    · intro hx
      rw [mem_affineSubspace]
      intro e u v huv
      by_cases hex : ∃ i : Fin K, e ∈ supp (ζ i)
      · simp only [z, dite_eq_left hex]
        exact (mem_affineSubspace.mp (hx hex.choose)) e u v huv
      · simp only [z, dite_eq_right hex]; simp
  have hLz_card : (affineSubspace z).card = 2 ^ (n - (supp z).card) := by
    simpa only [Fintype.card_fin] using card_affineSubspace_of_isAcyclic hAcyc
  have hLz_ne : (affineSubspace z).Nonempty := by
    rw [← card_pos, hLz_card]; positivity
  have : Nonempty {x : Fin n → Bool // x ∈ affineSubspace z} :=
    ⟨⟨hLz_ne.choose, hLz_ne.choose_spec⟩⟩
  -- `𝒟_no(R) > 0` because every `R i` is nonempty
  have hR_ne (i : Fin K) : (R i).Nonempty := by
    rw [← card_pos]
    have hsp_pos : (0 : ℝ) < ((restrictedSpace m (ζ i)).card : ℝ) :=
      Nat.cast_pos.mpr (hrest i).card_pos
    have hpos : (0 : ℝ) < ((R i).card : ℝ) := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(η * (n : ℝ) ^ (1 / 3 : ℝ))) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have := (le_div_iff₀ hsp_pos).mp (hdens i)
      nlinarith
    exact_mod_cast hpos
  have hDno_pos : 0 < ((distNo n m K).toOuterMeasure
      (rectSet R : Set (Fin K → LabeledMatching (Fin n) m))).toReal := by
    rw [distNo_rectSet]
    refine Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (hR_ne i).card_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)
  -- Express `|𝒟_no(R) - 𝒟_yes(R)| / 𝒟_no(R)` via `h_i(x) = 2^{n - |supp(ζ i)|} Pr[x | R i] - 1`
  rw [relation_between_yes_no hK hmn R]
  have hsimp_ratio :
      |((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal -
          ((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal * (2 : ℝ) ^ ((K - 1) * n) *
            ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x| /
        ((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal =
      |1 - (2 : ℝ) ^ ((K - 1) * n) * ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x| := by
    have hfac : ((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal -
          ((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal * (2 : ℝ) ^ ((K - 1) * n) *
            ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x =
        ((distNo n m K).toOuterMeasure (rectSet R : Set _)).toReal *
          (1 - (2 : ℝ) ^ ((K - 1) * n) * ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x) := by
      ring
    rw [hfac, abs_mul, abs_of_pos hDno_pos, mul_div_cancel_left₀ _ hDno_pos.ne']
  rw [hsimp_ratio]
  -- Restrict the sum to `x ∈ affineSubspace z` (`eq:yes-no-support-property`)
  have hsum_Lz : ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x =
      ∑ x ∈ affineSubspace z, ∏ i : Fin K, condProb (R i) x := by
    rw [← Finset.sum_filter_of_ne (p := fun x => x ∈ affineSubspace z) fun x _ hne => by
      by_contra hnot
      apply hne
      rw [hLz_inter] at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.prod_eq_zero (mem_univ i)
        (condProb_eq_zero_of_not_mem_affineSubspace
          (isGlobalSet_iff.mp ((isGlobalRect_iff.mp hglob) i)).1 hi)]
    congr 1; ext; simp
  -- Normalize factors by `2^{n - |supp(ζ i)|}` (`eq:yes-no-dim-relation`)
  let hfn (i : Fin K) (x : {x : Fin n → Bool // x ∈ affineSubspace z}) : ℝ :=
    (2 : ℝ) ^ (Fintype.card (Fin n) - (supp (ζ i)).card) * condProb (R i) x.1 - 1
  have hpow_dim : (2 : ℝ) ^ ((K - 1) * n) =
      ((affineSubspace z).card : ℝ)⁻¹ *
        ∏ i : Fin K, (2 : ℝ) ^ (Fintype.card (Fin n) - (supp (ζ i)).card) := by
    rw [hLz_card, Fintype.card_fin]
    have hle_i (i : Fin K) : (supp (ζ i)).card ≤ n := by
      have := (isMatching_and_card_le_of_isRestriction (hrest i)).2; omega
    have hsum_sub : ∑ i : Fin K, (n - (supp (ζ i)).card) = K * n - (supp z).card := by
      have hadd : (∑ i : Fin K, (n - (supp (ζ i)).card)) + (supp z).card = K * n := by
        rw [hcard_z, restrictionSize_eq, ← sum_add_distrib]
        have hterm (i : Fin K) : (n - (supp (ζ i)).card) + (supp (ζ i)).card = n :=
          Nat.sub_add_cancel (hle_i i)
        simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hsupp_le_n : (supp z).card ≤ n := by
      have := forestNumBlocks_add_supp hAcyc; rw [Fintype.card_fin] at this; omega
    rw [Finset.prod_pow_eq_pow_sum, hsum_sub]
    push_cast
    rw [inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add]
    congr 1
    have hKn : (K - 1) * n + n = K * n := by
      have : (K - 1) + 1 = K := Nat.sub_add_cancel hK
      calc (K - 1) * n + n = ((K - 1) + 1) * n := by ring
        _ = K * n := by rw [this]
    omega
  have hexp_prod : (2 : ℝ) ^ ((K - 1) * n) * ∑ x : Fin n → Bool, ∏ i : Fin K, condProb (R i) x =
      𝔼 x : {x : Fin n → Bool // x ∈ affineSubspace z}, ∏ i : Fin K, (1 + hfn i x) := by
    rw [hsum_Lz, hpow_dim, Fintype.expect_eq_sum_div_card, Fintype.card_coe, div_eq_inv_mul,
      mul_assoc, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_coe_sort (affineSubspace z)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => by simp only [hfn]; ring
  -- Expand `∏_{i} (1 + h_i(x)) = 1 + ∑_{T ≠ ∅} ∏_{i ∈ T} h_i(x)`
  have h1_sub : 1 - 𝔼 x : {x : Fin n → Bool // x ∈ affineSubspace z},
        ∏ i : Fin K, (1 + hfn i x) =
      -(∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠ ∅),
        𝔼 x : {x : Fin n → Bool // x ∈ affineSubspace z}, ∏ i ∈ T, hfn i x) := by
    have hexpand (x : {x : Fin n → Bool // x ∈ affineSubspace z}) :
        ∏ i : Fin K, (1 + hfn i x) =
          1 + ∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠ ∅), ∏ i ∈ T, hfn i x := by
      rw [Finset.prod_one_add]
      have hsp : (univ : Finset (Fin K)).powerset =
          insert ∅ (univ.filter fun T : Finset (Fin K) => T ≠ ∅) := by
        ext T; simp only [mem_powerset, subset_univ, mem_insert, mem_filter, mem_univ, true_and]
        tauto
      rw [hsp, sum_insert (by simp), prod_empty]
    simp_rw [hexpand, expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm]
    ring
  -- Bound each `‖h_i‖_K ≤ √(4 η γ² K² + 4 η + 2 γ) + ε / K` via Lemma 3.2
  set B : ℝ := Real.sqrt (4 * η * γ ^ 2 * (K : ℝ) ^ 2 + 4 * η + 2 * γ) + ε / (K : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hnorm_i (i : Fin K) : Cslib.lpNorm (K : ℝ) (hfn i) ≤ B :=
    hN₀ (Fin n) (by rwa [Fintype.card_fin]) m (by rwa [Fintype.card_fin])
      (by rwa [Fintype.card_fin]) (ζ i) z (hrest i) (hSub i) hAcyc hz_card (R i)
      ((isGlobalRect_iff.mp hglob) i) (by simpa only [Fintype.card_fin] using hdens i)
  -- Apply multi-factor Hölder + `L^p` monotonicity + `1 + B ≤ exp B`
  rw [hexp_prod, h1_sub, abs_neg]
  calc |∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠ ∅),
          𝔼 x : {x : Fin n → Bool // x ∈ affineSubspace z}, ∏ i ∈ T, hfn i x|
      ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠ ∅),
          |𝔼 x : {x : Fin n → Bool // x ∈ affineSubspace z}, ∏ i ∈ T, hfn i x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠ ∅),
          𝔼 x : {x : Fin n → Bool // x ∈ affineSubspace z}, |∏ i ∈ T, hfn i x| :=
        sum_le_sum fun T _ => Finset.abs_expect_le _ _
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠
      ∅), ∏ i ∈ T, Cslib.lpNorm (K : ℝ) (hfn i) := by
        refine sum_le_sum fun T hT => ?_
        have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr (mem_filter.mp hT).2
        refine (expect_abs_prod_le_prod_lpNorm T hTne hfn).trans ?_
        refine Finset.prod_le_prod₀ (fun i _ => Cslib.lpNorm_nonneg _ _) fun i _ => ?_
        refine Cslib.lpNorm_le_lpNorm_of_exponent_le (by exact_mod_cast hTne.card_pos) ?_ _
        have hTK : T.card ≤ K := by
          have := Finset.card_le_univ T; rwa [Fintype.card_fin] at this
        exact_mod_cast hTK
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin K) => T ≠ ∅), ∏ _i ∈ T, B :=
        sum_le_sum fun T _ => Finset.prod_le_prod₀ (fun i _ => Cslib.lpNorm_nonneg _ _)
          fun i _ => hnorm_i i
    _ = (∏ _i : Fin K, (1 + B)) - 1 := by
        rw [Finset.prod_one_add]
        have hsp : (univ : Finset (Fin K)).powerset =
            insert ∅ (univ.filter fun T : Finset (Fin K) => T ≠ ∅) := by
          ext T; simp only [mem_powerset, subset_univ, mem_insert, mem_filter, mem_univ, true_and]
          tauto
        rw [hsp, sum_insert (by simp), prod_empty]; ring
    _ = (1 + B) ^ K - 1 := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ (Real.exp B) ^ K - 1 := by
        have h1 : (1 + B) ^ K ≤ (Real.exp B) ^ K :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp B]) K
        linarith
    _ = Real.exp ((K : ℝ) * B) - 1 := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((K : ℝ) * Real.sqrt (4 * η * γ ^ 2 * (K : ℝ) ^ 2 + 4 * η + 2 * γ) + ε) - 1 := by
        congr 2; simp only [B]; field_simp

end DiscrepancyBound

end Papers.arxiv_2503_23404
