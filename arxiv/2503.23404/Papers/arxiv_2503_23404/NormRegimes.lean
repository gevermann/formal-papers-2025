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


public import Papers.arxiv_2503_23404.RestrictionTransfer
public import Papers.arxiv_2503_23404.ForestPartition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Regime Fourier Estimates for Lemma 3.2

This module isolates the four degree/support regimes used to prove Lemma 3.2 (`lem:norm`)
unconditionally for all `K ≥ 1` and `γ, η ∈ (0, 1/10)`:

* `all_nonSingleton_level_sum_le`: all-non-singleton frequencies `S ⊆ nonSingletonSet B`.
* `partial_nonSingleton_level_sum_le`: partially-non-singleton low-degree frequencies.
* `mid_degree_level_sum_le`: medium degrees `η n^{1/3} / 2 < d ≤ ⌊√n⌋ + 1`.
* `high_degree_tail_le`: exponential `L²` tail for degrees `d > ⌊√n⌋ + 1`.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Unconditional Proof of Lemma 3.2 (`lem:norm`) -/

section Lemma32

variable {U : Type*} [Fintype U]

/-- Elementary geometric series bound `∑ j ∈ Icc 1 N, r^j ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
private theorem sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Icc 1 N, r ^ j ≤ r / (1 - r) := by
  have htel (n : ℕ) : (1 - r) * ∑ j ∈ Icc 1 n, r ^ j = r - r ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ t iht =>
      have hsp : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), mul_add, iht, pow_succ]; ring
  rw [le_div_iff₀ (by linarith), mul_comm, htel N]
  linarith [pow_nonneg hr0 (N + 1)]

/-- Elementary geometric series bound `∑ j ∈ range N, r^j ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private theorem sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ range N, r ^ j ≤ 1 / (1 - r) := by
  have htel (n : ℕ) : (1 - r) * ∑ j ∈ range n, r ^ j = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ t iht => rw [sum_range_succ, mul_add, iht, pow_succ]; ring
  rw [le_div_iff₀ (by linarith), mul_comm, htel N]
  linarith [pow_nonneg hr0 N]

/-- Regime 1 of Lemma 3.2: all-non-singleton frequencies `S ⊆ nonSingletonSet B` across all
even degrees `0 ≤ d ≤ D₀` contribute at most `(4 + 6 (K - 1)²) / u²`. -/
theorem all_nonSingleton_level_sum_le {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {g : (U → Bool) → ℝ} {u : ℝ} (hu2 : 2 ≤ u) (hm_le : (nonSingletonMass B : ℝ) ≤ (1 / 5) * u)
    (hg0 : Cslib.BitString.fourierCoeff (fun w => g (fromCube B' b w)) ∅ = 0)
    (hg_odd : ∀ T : Finset (Fin k'), Odd T.card →
      Cslib.BitString.fourierCoeff (fun w => g (fromCube B' b w)) T = 0)
    (hg_even : ∀ (T : Finset (Fin k')) (r : ℕ), 1 ≤ r → T.card = 2 * r →
      |Cslib.BitString.fourierCoeff (fun w => g (fromCube B' b w)) T| ≤
        ((48 * (10 : ℝ) ^ (-(7 : ℤ)) * (r : ℝ)) / (u ^ 3)) ^ r)
    {K D₀ : ℕ} (hK : 2 ≤ K) (hKu : 2 * ((K : ℝ) - 1) ≤ u) :
    ∑ d ∈ range (D₀ + 1), ((K : ℝ) - 1) ^ (2 * d) *
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
        Cslib.BitString.fourierCoeff (fun w => g (fromCube B b w)) S ^ 2 ≤
      (4 + 6 * ((K : ℝ) - 1) ^ 2) / u ^ 2 := by
  classical
  set h : (Fin k → Bool) → ℝ := fun w => g (fromCube B b w)
  set g' : (Fin k' → Bool) → ℝ := fun w => g (fromCube B' b w)
  set Q := nonSingletonChildren hRef
  set m_ns := nonSingletonMass B
  have hu_pos : 0 < u := by linarith
  -- Sum of `|ĝ(T)|` over `T ⊆ Q` of size `2r` (`r ≥ 1`) is at most `u^{-r}`
  have hQ_level (r : ℕ) (hr : 1 ≤ r) :
      ∑ T ∈ Q.powersetCard (2 * r), |Cslib.BitString.fourierCoeff g' T| ≤ (u⁻¹) ^ r := by
    by_cases h2rm : m_ns < 2 * r
    · have hQlt : Q.card < 2 * r := lt_of_le_of_lt (card_nonSingletonChildren_le_mass hRef) h2rm
      have hempty : Q.powersetCard (2 * r) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro T hT
        have hsub := card_le_card (mem_powersetCard.mp hT).1
        rw [(mem_powersetCard.mp hT).2] at hsub; omega
      rw [hempty, sum_empty]; positivity
    have hcard_le : (Q.card.choose (2 * r) : ℝ) ≤ (9 * (m_ns : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2)) ^ r := by
      have h1 : (Q.card.choose (2 * r) : ℝ) ≤ (m_ns.choose (2 * r) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose (2 * r) (card_nonSingletonChildren_le_mass hRef)
      refine h1.trans ((choose_le_three_div_pow m_ns (2 * r) (by omega)).trans_eq ?_)
      rw [pow_mul]; congr 1; push_cast; field_simp; ring
    have hterm_le : ∑ T ∈ Q.powersetCard (2 * r), |Cslib.BitString.fourierCoeff g' T| ≤
        (Q.card.choose (2 * r) : ℝ) * ((48 * (10 : ℝ) ^ (-(7 : ℤ)) * (r : ℝ)) / (u ^ 3)) ^ r := by
      calc ∑ T ∈ Q.powersetCard (2 * r), |Cslib.BitString.fourierCoeff g' T|
          ≤ ∑ _T ∈ Q.powersetCard (2 * r),
              ((48 * (10 : ℝ) ^ (-(7 : ℤ)) * (r : ℝ)) / (u ^ 3)) ^ r :=
            sum_le_sum fun T hT => hg_even T r hr (mem_powersetCard.mp hT).2
        _ = (Q.card.choose (2 * r) : ℝ) *
              ((48 * (10 : ℝ) ^ (-(7 : ℤ)) * (r : ℝ)) / (u ^ 3)) ^ r := by
            rw [sum_const, card_powersetCard, nsmul_eq_mul]
    calc ∑ T ∈ Q.powersetCard (2 * r), |Cslib.BitString.fourierCoeff g' T|
        ≤ (9 * (m_ns : ℝ) ^ 2 / (4 * (r : ℝ) ^ 2)) ^ r *
            ((48 * (10 : ℝ) ^ (-(7 : ℤ)) * (r : ℝ)) / (u ^ 3)) ^ r :=
          hterm_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = (108 * (10 : ℝ) ^ (-(7 : ℤ)) * ((m_ns : ℝ) ^ 2 / ((r : ℝ) * u ^ 3))) ^ r := by
          rw [← mul_pow]; congr 1
          have hrpos : (r : ℝ) ≠ 0 := by positivity
          field_simp; ring
      _ ≤ (u⁻¹) ^ r := by
          refine pow_le_pow_left₀ (by positivity) ?_ r
          have hm2 : (m_ns : ℝ) ^ 2 ≤ (1 / 25 : ℝ) * u ^ 2 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg m_ns) hm_le 2
            linarith [show ((1 / 5 : ℝ) * u) ^ 2 = (1 / 25 : ℝ) * u ^ 2 by ring]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hdiv : (m_ns : ℝ) ^ 2 / ((r : ℝ) * u ^ 3) ≤ u⁻¹ := by
            rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hu_pos]
            have h1 : (m_ns : ℝ) ^ 2 * u ≤ (1 / 25 : ℝ) * u ^ 3 := by
              nlinarith [pow_pos hu_pos 2]
            have h2 : u ^ 3 ≤ (r : ℝ) * u ^ 3 := le_mul_of_one_le_left (by positivity) hr1
            nlinarith [pow_pos hu_pos 3]
          have hc : 108 * (10 : ℝ) ^ (-(7 : ℤ)) ≤ 1 := by norm_num
          calc 108 * (10 : ℝ) ^ (-(7 : ℤ)) * ((m_ns : ℝ) ^ 2 / ((r : ℝ) * u ^ 3))
              ≤ 1 * u⁻¹ := mul_le_mul hc hdiv (by positivity) (by norm_num)
            _ = u⁻¹ := one_mul _
  -- For any `d : ℕ`, `∑_{S ⊆ nonSingletonSet B, |S| = 2d} ĥ(S)² ≤ 4 * (u⁻¹)^{2 * max 1 d}`
  have hlevel_bd (d : ℕ) :
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤ 4 * (u⁻¹) ^ (2 * max 1 d) := by
    set 𝒮 := univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B)
    have hsq_le_sum_sq : ∑ S ∈ 𝒮, Cslib.BitString.fourierCoeff h S ^ 2 ≤
        (∑ S ∈ 𝒮, |Cslib.BitString.fourierCoeff h S|) ^ 2 := by
      have h1 : ∑ S ∈ 𝒮, |Cslib.BitString.fourierCoeff h S| ^ 2 ≤
          (∑ S ∈ 𝒮, |Cslib.BitString.fourierCoeff h S|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      simpa only [sq_abs] using h1
    have hsum_abs : ∑ S ∈ 𝒮, |Cslib.BitString.fourierCoeff h S| ≤ 2 * (u⁻¹) ^ max 1 d := by
      have htri : ∑ S ∈ 𝒮, |Cslib.BitString.fourierCoeff h S| ≤
          ∑ S ∈ 𝒮, ∑ T ∈ compatSubsets hRef S, |Cslib.BitString.fourierCoeff g' T| := by
        refine sum_le_sum fun S _ => ?_
        have hr : Cslib.BitString.fourierCoeff h S =
            ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
          simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
        rw [hr]; exact Finset.abs_sum_le_sum_abs _ _
      have hdisjS : Set.PairwiseDisjoint (𝒮 : Set (Finset (Fin k))) (compatSubsets hRef) :=
        fun _ _ _ _ hne => disjoint_compatSubsets hRef hne
      rw [← Finset.sum_biUnion hdisjS] at htri
      set R := m_ns / 2
      have hdisjR : Set.PairwiseDisjoint (Icc (max 1 d) R : Set ℕ)
          (fun r => Q.powersetCard (2 * r)) := by
        intro a _ b _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro T h1 h2
        have ha := (mem_powersetCard.mp h1).2; have hb := (mem_powersetCard.mp h2).2; omega
      have hsub_union : (𝒮.biUnion (compatSubsets hRef)).filter (fun T => T ≠ ∅ ∧ Even T.card) ⊆
          (Icc (max 1 d) R).biUnion (fun r => Q.powersetCard (2 * r)) := by
        intro T hT
        rcases mem_filter.mp hT with ⟨hTbi, hTne, hTev⟩
        rcases mem_biUnion.mp hTbi with ⟨S, hS, hTS⟩
        rcases (mem_filter.mp hS).2 with ⟨hScard, hSsub⟩
        have hprop := compatSubsets_card_sub hRef hTS
        have hTQ : T ⊆ Q := by
          have hcardQ : (T ∩ Q).card = T.card := by
            have h1 : T.card - S.card + (S ∩ nonSingletonSet B).card = (T ∩ Q).card := hprop.2.2.1
            have h2 : S.card ≤ T.card := hprop.1
            rw [inter_eq_left.mpr hSsub] at h1
            omega
          exact Finset.eq_of_subset_of_card_le inter_subset_left hcardQ.ge ▸ inter_subset_right
        rcases hTev with ⟨r, hr⟩
        have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr (nonempty_iff_ne_empty.mpr hTne)
        have hTQcard : T.card ≤ m_ns :=
          (card_le_card hTQ).trans (card_nonSingletonChildren_le_mass hRef)
        refine mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨by omega, by omega⟩,
          mem_powersetCard.mpr ⟨hTQ, by omega⟩⟩
      have hfilt_eq : ∑ T ∈ 𝒮.biUnion (compatSubsets hRef), |Cslib.BitString.fourierCoeff g' T| =
          ∑ T ∈ (𝒮.biUnion (compatSubsets hRef)).filter (fun T => T ≠ ∅ ∧ Even T.card),
            |Cslib.BitString.fourierCoeff g' T| := by
        symm
        refine Finset.sum_filter_of_ne fun T _ hne => ?_
        constructor
        · intro h0; subst h0; exact hne (by simp [hg0])
        · by_contra hnot
          exact hne (by rw [hg_odd T (Nat.not_even_iff_odd.mp hnot), abs_zero])
      have hgeom : ∑ r ∈ Icc (max 1 d) R, (u⁻¹) ^ r ≤ 2 * (u⁻¹) ^ max 1 d := by
        by_cases hle : max 1 d ≤ R
        · have hbij : ∑ r ∈ Icc (max 1 d) R, (u⁻¹) ^ r =
              (u⁻¹) ^ max 1 d * ∑ j ∈ range (R - max 1 d + 1), (u⁻¹) ^ j := by
            rw [Finset.mul_sum]
            refine (Finset.sum_bij (fun j _ => j + max 1 d) ?_ ?_ ?_ ?_).symm
            · intro j hj; exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
            · intro _ _ _ _ h; omega
            · intro r hr
              rcases mem_Icc.mp hr with ⟨h1, h2⟩
              exact ⟨r - max 1 d, mem_range.mpr (by omega), by omega⟩
            · intro j _; rw [pow_add, mul_comm]
          rw [hbij, mul_comm 2]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h12 : u⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hu_pos (by norm_num)]; linarith
          calc ∑ j ∈ range (R - max 1 d + 1), (u⁻¹) ^ j
              ≤ 1 / (1 - u⁻¹) := sum_range_pow_le (by positivity) (by linarith) _
            _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        · have hempty : Icc (max 1 d) R = ∅ := by
            ext r; simp only [mem_Icc, notMem_empty, iff_false]; omega
          rw [hempty, sum_empty]; positivity
      calc ∑ S ∈ 𝒮, |Cslib.BitString.fourierCoeff h S|
          ≤ ∑ T ∈ (𝒮.biUnion (compatSubsets hRef)).filter (fun T => T ≠ ∅ ∧ Even T.card),
              |Cslib.BitString.fourierCoeff g' T| := by rwa [← hfilt_eq]
        _ ≤ ∑ T ∈ (Icc (max 1 d) R).biUnion (fun r => Q.powersetCard (2 * r)),
              |Cslib.BitString.fourierCoeff g' T| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ => abs_nonneg _
        _ = ∑ r ∈ Icc (max 1 d) R, ∑ T ∈ Q.powersetCard (2 * r),
              |Cslib.BitString.fourierCoeff g' T| := Finset.sum_biUnion hdisjR
        _ ≤ ∑ r ∈ Icc (max 1 d) R, (u⁻¹) ^ r :=
            sum_le_sum fun r hr => hQ_level r (le_trans (le_max_left 1 d) (mem_Icc.mp hr).1)
        _ ≤ 2 * (u⁻¹) ^ max 1 d := hgeom
    calc ∑ S ∈ 𝒮, Cslib.BitString.fourierCoeff h S ^ 2
        ≤ (2 * (u⁻¹) ^ max 1 d) ^ 2 :=
          hsq_le_sum_sq.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hsum_abs 2)
      _ = 4 * (u⁻¹) ^ (2 * max 1 d) := by rw [mul_pow, ← pow_mul, mul_comm (max 1 d) 2]; norm_num
  have hsp : range (D₀ + 1) = insert 0 (Icc 1 D₀) := by
    ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsp, sum_insert (by simp)]
  have h0_bd : ((K : ℝ) - 1) ^ (2 * 0) *
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * 0 ∧ S ⊆ nonSingletonSet B),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤ 4 / u ^ 2 := by
    have h0 := hlevel_bd 0
    simp only [mul_zero, pow_zero, one_mul, max_eq_left (Nat.zero_le 1), mul_one, inv_pow,
      div_eq_mul_inv] at h0 ⊢
    exact h0
  set q : ℝ := (((K : ℝ) - 1) / u) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hq14 : q ≤ 1 / 4 := by
    have hdiv : ((K : ℝ) - 1) / u ≤ 1 / 2 := by rw [div_le_iff₀ hu_pos]; linarith
    have := pow_le_pow_left₀ (div_nonneg hK0 hu_pos.le) hdiv 2
    linarith [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  have hpos_bd : ∑ d ∈ Icc 1 D₀, ((K : ℝ) - 1) ^ (2 * d) *
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤ 6 * ((K : ℝ) - 1) ^ 2 / u ^ 2 := by
    have hterm (d : ℕ) (hd : d ∈ Icc 1 D₀) :
        ((K : ℝ) - 1) ^ (2 * d) *
          ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ S ⊆ nonSingletonSet B),
            Cslib.BitString.fourierCoeff h S ^ 2 ≤ 4 * q ^ d := by
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hbd := hlevel_bd d
      rw [max_eq_right hd1] at hbd
      calc ((K : ℝ) - 1) ^ (2 * d) * _
          ≤ ((K : ℝ) - 1) ^ (2 * d) * (4 * (u⁻¹) ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hbd (pow_nonneg hK0 _)
        _ = 4 * q ^ d := by
            simp only [q, div_eq_mul_inv, pow_mul, mul_pow]; ring
    calc ∑ d ∈ Icc 1 D₀, ((K : ℝ) - 1) ^ (2 * d) * _
        ≤ ∑ d ∈ Icc 1 D₀, 4 * q ^ d := sum_le_sum hterm
      _ = 4 * ∑ d ∈ Icc 1 D₀, q ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (q / (1 - q)) := mul_le_mul_of_nonneg_left (sum_Icc_pow_le hq0 (by linarith) D₀)
          (by norm_num)
      _ ≤ 6 * q := by
          have h1 : 4 * (q / (1 - q)) ≤ (16 / 3 : ℝ) * q := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
          linarith
      _ = 6 * ((K : ℝ) - 1) ^ 2 / u ^ 2 := by simp only [q, div_pow]; ring
  linarith [show 4 / u ^ 2 + 6 * ((K : ℝ) - 1) ^ 2 / u ^ 2 =
    (4 + 6 * ((K : ℝ) - 1) ^ 2) / u ^ 2 by ring]

/-- Regime 2 of Lemma 3.2: partially-non-singleton frequencies (`¬(S ⊆ nonSingletonSet B)`) across
low even degrees `1 ≤ d ≤ ⌊η u / 2⌋` contribute `O_K(u⁻¹)`. -/
theorem partial_nonSingleton_level_sum_le {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 10) (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hn1 : 1 ≤ Fintype.card U) (hk'_ge : (Fintype.card U : ℝ) / 2 ≤ (k' : ℝ))
    (hm : (nonSingletonMass B : ℝ) ≤ 2 * γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))
    {g : (U → Bool) → ℝ}
    (hg : IsDecaying (η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2) 0 1
      (fun w => g (fromCube B' b w)))
    {K D_low : ℕ} (hK : 2 ≤ K)
    (hDlow : (D_low : ℝ) ≤ η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2)
    (hKu : 4 * ((K : ℝ) - 1) ^ 2 ≤ (Fintype.card U : ℝ) ^ (1 / 3 : ℝ)) :
    ∑ d ∈ Icc 1 D_low, ((K : ℝ) - 1) ^ (2 * d) *
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B)),
        Cslib.BitString.fourierCoeff (fun w => g (fromCube B b w)) S ^ 2 ≤
      (8 * ((4 * (K - 1) ^ 2 : ℕ) : ℝ) ^ 2 * ((K : ℝ) - 1) ^ (2 * (4 * (K - 1) ^ 2)) +
        16 * ((K : ℝ) - 1) ^ 2 + 1) / ((Fintype.card U : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  set n := Fintype.card U
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  set w₀ : ℝ := η * u / 2
  set m_ns := nonSingletonMass B
  set M := m_ns / 2
  set h : (Fin k → Bool) → ℝ := fun w => g (fromCube B b w)
  set g' : (Fin k' → Bool) → ℝ := fun w => g (fromCube B' b w)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hKm1_ge1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hu_ge4 : (4 : ℝ) ≤ u := by nlinarith
  have hk'_pos : 0 < k' := by
    by_contra h0; have hk0 : k' = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk'_ge; linarith
  have hexp2g : Real.exp (2 * γ) ≤ 2 := by
    have h1 : Real.exp (2 * γ) ≤ (1 - 2 * γ)⁻¹ := by
      have hle := Real.add_one_le_exp (-(2 * γ))
      rw [Real.exp_neg] at hle
      rw [le_inv_comm₀ (Real.exp_pos _) (by linarith)]
      linarith
    exact h1.trans (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  rcases isDecaying_iff.mp hg with ⟨_, _, hgeven⟩
  -- For a fixed `(d, s)` with `1 ≤ d ≤ D_low` and `s < 2d`, bound `∑_{|S|=2d, |S∩NS|=s} ĥ(S)²`
  have hds_bd (d s : ℕ) (hd1 : 1 ≤ d) (hdL : d ≤ D_low) (hs : s < 2 * d) :
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) =>
          S.card = 2 * d ∧ (S ∩ nonSingletonSet B).card = s),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤
      4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) := by
    have hdw₀ : (d : ℝ) ≤ w₀ := (Nat.cast_le.mpr hdL).trans hDlow
    -- Per-set CS bound using `card_compatSubsets_diff_le_block_prod` + AM-GM
    have hS_bd (S : Finset (Fin k)) (hScard : S.card = 2 * d)
        (hSns : (S ∩ nonSingletonSet B).card = s) :
        Cslib.BitString.fourierCoeff h S ^ 2 ≤
          2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s *
            ∑ T ∈ compatSubsets hRef S,
              Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) := by
      have heq : Cslib.BitString.fourierCoeff h S =
          ∑ T ∈ compatSubsets hRef S,
            (u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2))) *
              (Cslib.BitString.fourierCoeff g' T * u ^ (((T.card - S.card : ℕ) : ℝ) / 2)) := by
        have hr : Cslib.BitString.fourierCoeff h S =
            ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
          simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
        rw [hr]
        refine sum_congr rfl fun T _ => ?_
        have hc : u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2)) *
            u ^ (((T.card - S.card : ℕ) : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
        calc Cslib.BitString.fourierCoeff g' T
            = 1 * Cslib.BitString.fourierCoeff g' T := (one_mul _).symm
          _ = (u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2)) *
                u ^ (((T.card - S.card : ℕ) : ℝ) / 2)) * Cslib.BitString.fourierCoeff g' T := by
              rw [← hc]
          _ = _ := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (compatSubsets hRef S)
        (fun T => u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2)))
        (fun T => Cslib.BitString.fourierCoeff g' T * u ^ (((T.card - S.card : ℕ) : ℝ) / 2))
      rw [← heq] at hcs
      have hsq_pos (T : Finset (Fin k')) :
          (Cslib.BitString.fourierCoeff g' T * u ^ (((T.card - S.card : ℕ) : ℝ) / 2)) ^ 2 =
            Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) := by
        rw [mul_pow, hScard]; congr 1
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le,
          show ((T.card - 2 * d : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((T.card - 2 * d : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast]
      have hsq_neg (T : Finset (Fin k')) :
          (u ^ (-(((T.card - S.card : ℕ) : ℝ) / 2))) ^ 2 = (u⁻¹) ^ (T.card - S.card) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le,
          show -(((T.card - S.card : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) =
              -((T.card - S.card : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hu_pos.le, Real.rpow_natCast, inv_pow]
      simp_rw [hsq_pos, hsq_neg] at hcs
      refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
      -- Bound `∑_{T ∈ 𝒯(S)} (u⁻¹)^{|T| - |S|}` using block-product + AM-GM
      have hfib : ∑ T ∈ compatSubsets hRef S, (u⁻¹) ^ (T.card - S.card) =
          ∑ j ∈ range (M + 1),
            (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) *
              (u⁻¹) ^ (2 * j) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T.card - S.card) / 2)
          (t := range (M + 1)) fun T hT => by
            have hle := (compatSubsets_card_sub hRef hT).2.2.2.trans
              (card_nonSingletonChildren_le_mass hRef)
            exact mem_range.mpr (by omega)]
        refine sum_congr rfl fun j _ => ?_
        have hfeq : (compatSubsets hRef S).filter (fun T => (T.card - S.card) / 2 = j) =
            (compatSubsets hRef S).filter (fun T => T.card - S.card = 2 * j) := by
          ext T; simp only [mem_filter]
          refine and_congr_right fun hT => ?_
          rcases (compatSubsets_card_sub hRef hT).2.1 with ⟨r, hr⟩; omega
        rw [hfeq, ← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]
      have hprod_le : (∏ ℓ ∈ S ∩ nonSingletonSet B, ((childBlocks hRef ℓ).card : ℝ)) ≤
          (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s := by
        have h1 : ∏ ℓ ∈ S ∩ nonSingletonSet B, ((childBlocks hRef ℓ).card : ℝ) ≤
            ∏ ℓ ∈ S ∩ nonSingletonSet B, ((B.block ℓ).card : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ℓ _ => by
            exact_mod_cast card_childBlocks_le_card_block hRef ℓ
        refine h1.trans ?_
        by_cases hs0 : s = 0
        · subst hs0
          have hempty : S ∩ nonSingletonSet B = ∅ := card_eq_zero.mp hSns
          rw [hempty, prod_empty, pow_zero]
        · have hsne : (S ∩ nonSingletonSet B).Nonempty :=
            card_pos.mp (by omega)
          have hsum_blk : ∑ ℓ ∈ S ∩ nonSingletonSet B, ((B.block ℓ).card : ℝ) ≤ 2 * γ * u := by
            have hle_ns : ∑ ℓ ∈ S ∩ nonSingletonSet B, (B.block ℓ).card ≤ m_ns := by
              rw [show m_ns = ∑ ℓ ∈ nonSingletonSet B, (B.block ℓ).card from nonSingletonMass_eq B]
              exact Finset.sum_le_sum_of_subset inter_subset_right
            have hle_R : ∑ ℓ ∈ S ∩ nonSingletonSet B, ((B.block ℓ).card : ℝ) ≤ (m_ns : ℝ) := by
              exact_mod_cast hle_ns
            exact hle_R.trans hm
          have ham := prod_le_div_pow_of_sum_le hsne (fun _ _ => Nat.cast_nonneg _) hsum_blk
          rw [hSns] at ham
          rwa [show max 1 s = s by omega]
      have hbin_exp : ∑ j ∈ range (M + 1), (m_ns.choose (2 * j) : ℝ) * (u⁻¹) ^ (2 * j) ≤ 2 := by
        calc ∑ j ∈ range (M + 1), (m_ns.choose (2 * j) : ℝ) * (u⁻¹) ^ (2 * j)
            ≤ (1 + u⁻¹) ^ m_ns := by
              rw [add_comm 1 _, add_pow]
              have hinj : ∑ j ∈ range (M + 1), (m_ns.choose (2 * j) : ℝ) * (u⁻¹) ^ (2 * j) =
                  ∑ i ∈ (range (M + 1)).image (fun j => 2 * j),
                    (u⁻¹) ^ i * (1 : ℝ) ^ (m_ns - i) * (m_ns.choose i : ℝ) := by
                rw [Finset.sum_image (fun _ _ _ _ heq => by omega)]
                refine sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
              rw [hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
                rcases mem_image.mp hi with ⟨j, hj, rfl⟩
                exact mem_range.mpr (by have := mem_range.mp hj; omega))
                fun _ _ _ => by positivity
          _ ≤ (Real.exp (u⁻¹)) ^ m_ns :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u⁻¹)]) m_ns
          _ = Real.exp ((m_ns : ℝ) * u⁻¹) := (Real.exp_nat_mul _ m_ns).symm
          _ ≤ Real.exp (2 * γ) := by
              refine Real.exp_le_exp.mpr ?_
              rw [← div_eq_mul_inv, div_le_iff₀ hu_pos]; exact hm
          _ ≤ 2 := hexp2g
      rw [hfib]
      have hcard_bd (j : ℕ) :
          (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) ≤
            (m_ns.choose (2 * j) : ℝ) *
              ∏ ℓ ∈ S ∩ nonSingletonSet B, ((childBlocks hRef ℓ).card : ℝ) := by
        have hnat := (card_compatSubsets_diff_le_block_prod hRef S j).trans
          (Nat.mul_le_mul_right _ (Nat.choose_le_choose (2 * j)
            (card_nonSingletonChildren_le_mass hRef)))
        exact_mod_cast hnat
      calc ∑ j ∈ range (M + 1),
              (((compatSubsets hRef S).filter fun T => T.card - S.card = 2 * j).card : ℝ) *
                (u⁻¹) ^ (2 * j)
          ≤ ∑ j ∈ range (M + 1),
              ((m_ns.choose (2 * j) : ℝ) *
                ∏ ℓ ∈ S ∩ nonSingletonSet B, ((childBlocks hRef ℓ).card : ℝ)) * (u⁻¹) ^ (2 * j) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcard_bd j) (by positivity)
        _ = (∏ ℓ ∈ S ∩ nonSingletonSet B, ((childBlocks hRef ℓ).card : ℝ)) *
              ∑ j ∈ range (M + 1), (m_ns.choose (2 * j) : ℝ) * (u⁻¹) ^ (2 * j) := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by ring
        _ ≤ (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s * 2 :=
            mul_le_mul hprod_le hbin_exp (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s := by ring
    -- Aggregate over `S` with `|S| = 2d` and `|S ∩ NS| = s`
    set 𝒮 := univ.filter (fun S : Finset (Fin k) =>
      S.card = 2 * d ∧ (S ∩ nonSingletonSet B).card = s)
    have hagg : ∑ S ∈ 𝒮, Cslib.BitString.fourierCoeff h S ^ 2 ≤
        2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s *
          ∑ j ∈ range (M + 1), u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' := by
      calc ∑ S ∈ 𝒮, Cslib.BitString.fourierCoeff h S ^ 2
          ≤ ∑ S ∈ 𝒮, 2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s *
              ∑ T ∈ compatSubsets hRef S,
                Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) :=
            sum_le_sum fun S hS => hS_bd S (mem_filter.mp hS).2.1 (mem_filter.mp hS).2.2
        _ = 2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s *
              ∑ S ∈ 𝒮, ∑ T ∈ compatSubsets hRef S,
                Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s *
              ∑ j ∈ range (M + 1), u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdisjS : Set.PairwiseDisjoint (𝒮 : Set (Finset (Fin k))) (compatSubsets hRef) :=
              fun _ _ _ _ hne => disjoint_compatSubsets hRef hne
            rw [← Finset.sum_biUnion hdisjS]
            have hdisj2 : Set.PairwiseDisjoint (range (M + 1) : Set ℕ)
                (fun j => univ.filter fun T : Finset (Fin k') => T.card = 2 * (d + j)) := by
              intro a _ b _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro T h1 h2
              have ha := (mem_filter.mp h1).2; have hb := (mem_filter.mp h2).2; omega
            have hrhs_rew : ∑ j ∈ range (M + 1),
                  u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' =
                ∑ T ∈ (range (M + 1)).biUnion
                    (fun j => univ.filter fun T : Finset (Fin k') => T.card = 2 * (d + j)),
                  Cslib.BitString.fourierCoeff g' T ^ 2 * u ^ (T.card - 2 * d) := by
              rw [Finset.sum_biUnion hdisj2]
              refine sum_congr rfl fun j _ => ?_
              rw [Cslib.BitString.levelWeight, Finset.mul_sum]
              refine sum_congr rfl fun T hT => by
                rw [show T.card - 2 * d = 2 * j by have := (mem_filter.mp hT).2; omega, mul_comm]
            rw [hrhs_rew]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro T hT
            rcases mem_biUnion.mp hT with ⟨S, hS, hTS⟩
            have hScard := (mem_filter.mp hS).2.1
            have hprop := compatSubsets_card_sub hRef hTS
            rcases hprop.2.1 with ⟨j, hj⟩
            have hj_le : j ≤ M := by
              have := hprop.2.2.2.trans (card_nonSingletonChildren_le_mass hRef); omega
            refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            omega
    -- Bound the `j`-sum by `2 * η^d * (u⁻¹)^{2d}` using `decayBoundF_add_le`
    have hjsum : ∑ j ∈ range (M + 1), u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' ≤
        2 * η ^ d * (u⁻¹) ^ (2 * d) := by
      have hn23 : u / (n : ℝ) = u ^ (-(2 : ℝ)) := by
        simp only [u]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_mul hn_pos.le]
        congr 1; norm_num
      have hterm_j (j : ℕ) (hj : j ∈ range (M + 1)) :
          u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g' ≤
            (1 / 2 : ℝ) ^ j * decayBoundF k' d w₀ := by
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
        by_cases hle : 2 * (d + j) ≤ k'
        · have hW := hgeven (d + j) (by omega) (by rwa [Fintype.card_fin])
          rw [Fintype.card_fin, inv_one, one_pow, one_mul] at hW
          have hFstep : decayBoundF k' (d + j) w₀ ≤
              ((1 / 2 : ℝ) * u ^ (-(2 : ℝ))) ^ j * decayBoundF k' d w₀ :=
            decayBoundF_add_le hk'_pos (by positivity : 0 < w₀) (by positivity) fun i hi => by
              have hi_bd : ((i + 1 : ℕ) : ℝ) ≤ γ * u := by
                have : 2 * (i + 1) ≤ m_ns := by omega
                have hR : (2 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (m_ns : ℝ) := by exact_mod_cast this
                linarith
              have hmax : max ((d + i + 1 : ℕ) : ℝ) w₀ ≤ (1 / 4 : ℝ) * u := by
                refine max_le ?_ (by simp only [w₀]; nlinarith)
                simp only [w₀] at hdw₀
                push_cast at hi_bd ⊢; nlinarith
              calc max ((d + i + 1 : ℕ) : ℝ) w₀ / (k' : ℝ)
                  ≤ ((1 / 4 : ℝ) * u) / ((n : ℝ) / 2) :=
                    div_le_div₀ (by positivity) hmax (by positivity) hk'_ge
                _ = (1 / 2 : ℝ) * (u / (n : ℝ)) := by ring
                _ = (1 / 2 : ℝ) * u ^ (-(2 : ℝ)) := by rw [hn23]
          have hcancel : u ^ (2 * j) * (u ^ (-(2 : ℝ))) ^ j = 1 := by
            rw [pow_mul, ← mul_pow]
            have : u ^ 2 * u ^ (-(2 : ℝ)) = 1 := by
              rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; norm_num
            rw [this, one_pow]
          calc u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g'
              ≤ u ^ (2 * j) * (((1 / 2 : ℝ) * u ^ (-(2 : ℝ))) ^ j * decayBoundF k' d w₀) :=
                mul_le_mul_of_nonneg_left (hW.trans hFstep) (by positivity)
            _ = (1 / 2 : ℝ) ^ j * (u ^ (2 * j) * (u ^ (-(2 : ℝ))) ^ j) * decayBoundF k' d w₀ := by
                rw [mul_pow]; ring
            _ = (1 / 2 : ℝ) ^ j * decayBoundF k' d w₀ := by rw [hcancel, mul_one]
        · rw [Cslib.BitString.levelWeight_eq_zero_of_card_lt (by rw [Fintype.card_fin]; omega),
            mul_zero]
          exact mul_nonneg (by positivity) (decayBoundF_nonneg (by positivity))
      have hF_bd : decayBoundF k' d w₀ ≤ η ^ d * (u⁻¹) ^ (2 * d) := by
        rw [decayBoundF_of_le hdw₀]
        have hu3 : u ^ 3 = (n : ℝ) := by
          simp only [u]
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]; norm_num
        have hstep : w₀ / (k' : ℝ) ≤ η * (u⁻¹) ^ 2 := by
          calc w₀ / (k' : ℝ)
              ≤ (η * u / 2) / ((n : ℝ) / 2) :=
                div_le_div₀ (by positivity) le_rfl (by positivity) hk'_ge
            _ = η * (u / u ^ 3) := by rw [hu3]; ring
            _ = η * (u⁻¹) ^ 2 := by field_simp
        calc (w₀ / (k' : ℝ)) ^ d ≤ (η * (u⁻¹) ^ 2) ^ d :=
              pow_le_pow_left₀ (by positivity) hstep d
          _ = η ^ d * (u⁻¹) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
      calc ∑ j ∈ range (M + 1), u ^ (2 * j) * Cslib.BitString.levelWeight (2 * (d + j)) g'
          ≤ ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j * decayBoundF k' d w₀ := sum_le_sum hterm_j
        _ = (∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j) * decayBoundF k' d w₀ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * decayBoundF k' d w₀ := by
            refine mul_le_mul_of_nonneg_right ?_ (decayBoundF_nonneg (by positivity))
            exact (sum_range_pow_le (by norm_num) (by norm_num) _).trans (by norm_num)
        _ ≤ 2 * (η ^ d * (u⁻¹) ^ (2 * d)) := mul_le_mul_of_nonneg_left hF_bd (by norm_num)
        _ = 2 * η ^ d * (u⁻¹) ^ (2 * d) := by ring
    have hu_exp : u ^ s * (u⁻¹) ^ (2 * d) = (u⁻¹) ^ (2 * d - s) := by
      have hsplit : 2 * d = s + (2 * d - s) := by omega
      conv_lhs => arg 2; arg 2; rw [hsplit]
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_pos.ne', one_pow, one_mul]
    calc ∑ S ∈ 𝒮, Cslib.BitString.fourierCoeff h S ^ 2
        ≤ 2 * (2 * γ * u / ((max 1 s : ℕ) : ℝ)) ^ s * (2 * η ^ d * (u⁻¹) ^ (2 * d)) :=
          hagg.trans (mul_le_mul_of_nonneg_left hjsum (by positivity))
      _ = 4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u ^ s * (u⁻¹) ^ (2 * d)) := by
          rw [show 2 * γ * u / ((max 1 s : ℕ) : ℝ) = (2 * γ / ((max 1 s : ℕ) : ℝ)) * u by ring,
            mul_pow]
          ring
      _ = 4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) := by rw [hu_exp]
  -- Rewrite inner sum fiberwise over `s ∈ range (2 * d)`
  have hfib_d (d : ℕ) (hd1 : 1 ≤ d) (hdL : d ≤ D_low) :
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B)),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤
      ∑ s ∈ range (2 * d), 4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g :=
      fun S : Finset (Fin k) => (S ∩ nonSingletonSet B).card)
      (t := range (2 * d)) fun S hS => by
        rcases (mem_filter.mp hS).2 with ⟨hSc, hSn⟩
        have hlt : (S ∩ nonSingletonSet B).card < S.card := by
          by_contra hge
          have heq := Finset.eq_of_subset_of_card_le inter_subset_left (not_lt.mp hge)
          exact hSn (heq ▸ inter_subset_right)
        exact mem_range.mpr (by omega)]
    refine sum_le_sum fun s hs => ?_
    have hfeq : (univ.filter (fun S : Finset (Fin k) =>
          S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B))).filter
          (fun S => (S ∩ nonSingletonSet B).card = s) =
        univ.filter (fun S : Finset (Fin k) =>
          S.card = 2 * d ∧ (S ∩ nonSingletonSet B).card = s) := by
      ext S; simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hc, hsc⟩ => ⟨⟨hc, fun hsub => ?_⟩, hsc⟩⟩
      rw [inter_eq_left.mpr hsub, hc] at hsc
      have := mem_range.mp hs; omega
    rw [hfeq]
    exact hds_bd d s hd1 hdL (mem_range.mp hs)
  -- Split `d ∈ Icc 1 D_low` at `D_K = 4 * (K - 1)^2`
  set D_K : ℕ := 4 * (K - 1) ^ 2
  have h1leDK : 1 ≤ D_K := by
    have : 1 ≤ K - 1 := by omega
    have : 1 ≤ (K - 1) ^ 2 := one_le_pow₀ this
    omega
  have hpart_le (d : ℕ) (hd : d ∈ Icc 1 D_low) :
      ((K : ℝ) - 1) ^ (2 * d) *
        ∑ s ∈ range (2 * d),
          4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) ≤
      (if d ≤ D_K then
          8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹
        else
          4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d + 4 * (1 / 10 : ℝ) ^ d * u⁻¹) := by
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have h2g_le1 (s : ℕ) : 2 * γ / ((max 1 s : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < max 1 s by omega))]
      have : (1 : ℝ) ≤ ((max 1 s : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 s)
      linarith
    have hu_inv_le1 : u⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
    by_cases hdK : d ≤ D_K
    · simp only [hdK, ↓reduceIte]
      have hterm_s (s : ℕ) (hs : s ∈ range (2 * d)) :
          4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) ≤ 4 * u⁻¹ := by
        have h1 : (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s ≤ 1 :=
          pow_le_one₀ (by positivity) (h2g_le1 s)
        have h2 : η ^ d ≤ 1 := pow_le_one₀ hη0.le (by linarith)
        have h3 : (u⁻¹) ^ (2 * d - s) ≤ u⁻¹ := by
          calc (u⁻¹) ^ (2 * d - s) ≤ (u⁻¹) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) hu_inv_le1 (by have := mem_range.mp hs; omega)
            _ = u⁻¹ := pow_one _
        calc 4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s)
            ≤ 4 * 1 * 1 * u⁻¹ := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
          _ = 4 * u⁻¹ := by ring
      have hKpow : ((K : ℝ) - 1) ^ (2 * d) ≤ ((K : ℝ) - 1) ^ (2 * D_K) :=
        pow_le_pow_right₀ hKm1_ge1 (by omega)
      calc ((K : ℝ) - 1) ^ (2 * d) * ∑ s ∈ range (2 * d), _
          ≤ ((K : ℝ) - 1) ^ (2 * d) * ∑ _s ∈ range (2 * d), (4 * u⁻¹) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm_s) (by positivity)
        _ = ((K : ℝ) - 1) ^ (2 * d) * (2 * (d : ℝ) * (4 * u⁻¹)) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ((K : ℝ) - 1) ^ (2 * D_K) * (2 * (D_K : ℝ) * (4 * u⁻¹)) :=
            mul_le_mul hKpow
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdK)
                (by norm_num)) (by positivity))
              (by positivity) (by positivity)
        _ = 8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹ := by ring
    · simp only [hdK, ↓reduceIte]
      have hd_gt : D_K < d := not_le.mp hdK
      have hsplit_s : range (2 * d) = range (d + 1) ∪ Ico (d + 1) (2 * d) := by
        ext s; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj_s : Disjoint (range (d + 1)) (Ico (d + 1) (2 * d)) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
      rw [hsplit_s, sum_union hdisj_s, mul_add]
      have hd1_le2d : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast (show d + 1 ≤ 2 ^ d from Nat.lt_pow_self (by norm_num : 1 < 2))
      refine add_le_add ?_ ?_
      · -- Subcase (b): `0 ≤ s ≤ d`
        have hterm_b (s : ℕ) (hs : s ∈ range (d + 1)) :
            4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) ≤
              4 * (u⁻¹) ^ d := by
          have h1 : (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s ≤ 1 :=
            pow_le_one₀ (by positivity) (h2g_le1 s)
          have h2 : η ^ d ≤ 1 := pow_le_one₀ hη0.le (by linarith)
          have h3 : (u⁻¹) ^ (2 * d - s) ≤ (u⁻¹) ^ d :=
            pow_le_pow_of_le_one (by positivity) hu_inv_le1 (by have := mem_range.mp hs; omega)
          calc 4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s)
              ≤ 4 * 1 * 1 * (u⁻¹) ^ d := by
                refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                  (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
            _ = 4 * (u⁻¹) ^ d := by ring
        calc ((K : ℝ) - 1) ^ (2 * d) * ∑ s ∈ range (d + 1), _
            ≤ ((K : ℝ) - 1) ^ (2 * d) * ∑ _s ∈ range (d + 1), (4 * (u⁻¹) ^ d) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hterm_b) (by positivity)
          _ = ((K : ℝ) - 1) ^ (2 * d) * (((d + 1 : ℕ) : ℝ) * (4 * (u⁻¹) ^ d)) := by
              rw [sum_const, card_range, nsmul_eq_mul]
          _ ≤ ((K : ℝ) - 1) ^ (2 * d) * ((2 : ℝ) ^ d * (4 * (u⁻¹) ^ d)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hd1_le2d (by positivity)) (by positivity)
          _ = 4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d := by
              rw [pow_mul, mul_pow, mul_pow]; ring
      · -- Subcase (c): `d + 1 ≤ s < 2d`
        have hterm_c (s : ℕ) (hs : s ∈ Ico (d + 1) (2 * d)) :
            4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s) ≤
              4 * (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d * u⁻¹ := by
          rcases mem_Ico.mp hs with ⟨hs1, hs2⟩
          have hs_gt : D_K < s := by omega
          have hmax_s : max 1 s = s := by omega
          have hbase_c : 2 * γ / ((max 1 s : ℕ) : ℝ) ≤ (20 * ((K : ℝ) - 1) ^ 2)⁻¹ := by
            rw [hmax_s, div_le_iff₀ (by exact_mod_cast (show 0 < s by omega)), inv_mul_eq_div,
              le_div_iff₀ (by positivity)]
            have hs_ge : (4 * ((K : ℝ) - 1) ^ 2) ≤ (s : ℝ) := by
              have hcast : (D_K : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_gt.le
              have hDKR : (D_K : ℝ) = 4 * ((K : ℝ) - 1) ^ 2 := by
                have h1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
                  rw [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]
                simp only [D_K]; push_cast; rw [h1]
              linarith
            nlinarith
          have h1 : (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s ≤ (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d := by
            calc (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s
                ≤ (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ d :=
                  pow_le_pow_of_le_one (by positivity) (h2g_le1 s) (by omega)
              _ ≤ (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d :=
                  pow_le_pow_left₀ (by positivity) hbase_c d
          have h2 : η ^ d ≤ 1 := pow_le_one₀ hη0.le (by linarith)
          have h3 : (u⁻¹) ^ (2 * d - s) ≤ u⁻¹ := by
            calc (u⁻¹) ^ (2 * d - s) ≤ (u⁻¹) ^ 1 :=
                  pow_le_pow_of_le_one (by positivity) hu_inv_le1 (by omega)
              _ = u⁻¹ := pow_one _
          calc 4 * (2 * γ / ((max 1 s : ℕ) : ℝ)) ^ s * η ^ d * (u⁻¹) ^ (2 * d - s)
              ≤ 4 * (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d * 1 * u⁻¹ := by
                refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                  (by positivity) (by positivity)) h3 (by positivity) (by positivity)
            _ = 4 * (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d * u⁻¹ := by ring
        have hcard_c : ((Ico (d + 1) (2 * d)).card : ℝ) ≤ (2 : ℝ) ^ d := by
          have : (Ico (d + 1) (2 * d)).card ≤ d + 1 := by rw [Nat.card_Ico]; omega
          exact (Nat.cast_le.mpr this).trans hd1_le2d
        calc ((K : ℝ) - 1) ^ (2 * d) * ∑ s ∈ Ico (d + 1) (2 * d), _
            ≤ ((K : ℝ) - 1) ^ (2 * d) *
                ∑ _s ∈ Ico (d + 1) (2 * d), (4 * (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d * u⁻¹) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hterm_c) (by positivity)
          _ = ((K : ℝ) - 1) ^ (2 * d) *
                (((Ico (d + 1) (2 * d)).card : ℝ) * (4 * (20 * ((K : ℝ) -
                  1) ^ 2)⁻¹ ^ d * u⁻¹)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((K : ℝ) - 1) ^ (2 * d) *
                ((2 : ℝ) ^ d * (4 * (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d * u⁻¹)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_c (by positivity)) (by positivity)
          _ = 4 * (1 / 10 : ℝ) ^ d * u⁻¹ := by
              have hcancel : ((K : ℝ) - 1) ^ (2 * d) * (2 : ℝ) ^ d *
                  (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d = (1 / 10 : ℝ) ^ d := by
                rw [pow_mul, ← mul_pow, ← mul_pow]
                congr 1
                have hne : ((K : ℝ) - 1) ^ 2 ≠ 0 := by positivity
                field_simp; ring
              calc ((K : ℝ) - 1) ^ (2 * d) *
                    ((2 : ℝ) ^ d * (4 * (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d * u⁻¹))
                  = 4 * (((K : ℝ) - 1) ^ (2 * d) * (2 : ℝ) ^ d *
                      (20 * ((K : ℝ) - 1) ^ 2)⁻¹ ^ d) * u⁻¹ := by ring
                _ = 4 * (1 / 10 : ℝ) ^ d * u⁻¹ := by rw [hcancel]
  -- Sum over `d ∈ Icc 1 D_low`
  have hsum_step : ∑ d ∈ Icc 1 D_low, ((K : ℝ) - 1) ^ (2 * d) *
      ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d ∧ ¬(S ⊆ nonSingletonSet B)),
        Cslib.BitString.fourierCoeff h S ^ 2 ≤
      ∑ d ∈ Icc 1 D_low, (if d ≤ D_K then
          8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹
        else
          4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d + 4 * (1 / 10 : ℝ) ^ d * u⁻¹) :=
    sum_le_sum fun d hd => (mul_le_mul_of_nonneg_left
      (hfib_d d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) (by positivity)).trans (hpart_le d hd)
  have hsum_split :
      ∑ d ∈ Icc 1 D_low, (if d ≤ D_K then
          8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹
        else
          4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d + 4 * (1 / 10 : ℝ) ^ d * u⁻¹) ≤
      (∑ _d ∈ Icc 1 D_K, 8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹) +
        (∑ d ∈ Icc 1 D_low, 4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d) +
        (∑ d ∈ Icc 1 D_low, 4 * (1 / 10 : ℝ) ^ d * u⁻¹) := by
    have hpt (d : ℕ) : (if d ≤ D_K then
          8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹
        else
          4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d + 4 * (1 / 10 : ℝ) ^ d * u⁻¹) ≤
        (if d ≤ D_K then 8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹ else 0) +
          4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d + 4 * (1 / 10 : ℝ) ^ d * u⁻¹ := by
      split_ifs <;> linarith [show 0 ≤ 4 * (2 * ((K : ℝ) - 1) ^ 2 * u⁻¹) ^ d by positivity,
        show 0 ≤ 4 * (1 / 10 : ℝ) ^ d * u⁻¹ by positivity]
    refine (sum_le_sum fun d _ => hpt d).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
    rcases mem_filter.mp hd with ⟨hd1, hd2⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd1).1, hd2⟩
  have hpart1 : ∑ _d ∈ Icc 1 D_K, 8 * (D_K : ℝ) * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹ =
      8 * (D_K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹ := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show D_K + 1 - 1 = D_K by omega]; ring
  set rb : ℝ := 2 * ((K : ℝ) - 1) ^ 2 * u⁻¹
  have hrb0 : 0 ≤ rb := by positivity
  have hrb_half : rb ≤ 1 / 2 := by
    simp only [rb, ← div_eq_mul_inv]; rw [div_le_iff₀ hu_pos]; linarith
  have hpart2 : ∑ d ∈ Icc 1 D_low, 4 * rb ^ d ≤ 16 * ((K : ℝ) - 1) ^ 2 * u⁻¹ := by
    calc ∑ d ∈ Icc 1 D_low, 4 * rb ^ d
        = 4 * ∑ d ∈ Icc 1 D_low, rb ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (rb / (1 - rb)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le hrb0 (by linarith) D_low) (by norm_num)
      _ ≤ 8 * rb := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      _ = 16 * ((K : ℝ) - 1) ^ 2 * u⁻¹ := by simp only [rb]; ring
  have hpart3 : ∑ d ∈ Icc 1 D_low, 4 * (1 / 10 : ℝ) ^ d * u⁻¹ ≤ u⁻¹ := by
    have hrw : ∑ d ∈ Icc 1 D_low, 4 * (1 / 10 : ℝ) ^ d * u⁻¹ =
        (4 * u⁻¹) * ∑ d ∈ Icc 1 D_low, (1 / 10 : ℝ) ^ d := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun d _ => by ring
    rw [hrw]
    have hg10 : ∑ d ∈ Icc 1 D_low, (1 / 10 : ℝ) ^ d ≤ 1 / 9 :=
      (sum_Icc_pow_le (by norm_num) (by norm_num) D_low).trans (by norm_num)
    calc (4 * u⁻¹) * ∑ d ∈ Icc 1 D_low, (1 / 10 : ℝ) ^ d
        ≤ (4 * u⁻¹) * (1 / 9) := mul_le_mul_of_nonneg_left hg10 (by positivity)
      _ ≤ u⁻¹ := by linarith [inv_pos.mpr hu_pos]
  calc _ ≤ (8 * (D_K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ (2 * D_K) * u⁻¹) +
          (16 * ((K : ℝ) - 1) ^ 2 * u⁻¹) + u⁻¹ :=
        hsum_step.trans (hsum_split.trans (by linarith [hpart1, hpart2, hpart3]))
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Regime 3 of Lemma 3.2: medium even degrees `w₀ < d ≤ D₀ = ⌊√n⌋ + 1` decay geometrically in
`(K - 1)² 2^{2/η} n^{-1/2}`. -/
theorem mid_degree_level_sum_le {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {γ η : ℝ} (hγ1 : γ < 1 / 10) (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hn1 : 1 ≤ Fintype.card U) (hk_ge : (Fintype.card U : ℝ) / 2 ≤ (k : ℝ))
    (hm : (nonSingletonMass B : ℝ) ≤ 2 * γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))
    {g : (U → Bool) → ℝ}
    (hg : IsDecaying (η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2) 0 1
      (fun w => g (fromCube B' b w)))
    {K D_low D₀ : ℕ} (hK : 2 ≤ K)
    (hDlow_gt : η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2 < ((D_low + 1 : ℕ) : ℝ))
    (hD0_le : (D₀ : ℝ) ≤ 2 * Real.sqrt (Fintype.card U : ℝ))
    (h2D0 : 2 * D₀ ≤ k)
    (hmid_small : ((K : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (Fintype.card U : ℝ) ≤ 1 / 2) :
    ∑ d ∈ Icc (D_low + 1) D₀, ((K : ℝ) - 1) ^ (2 * d) *
      Cslib.BitString.levelWeight (2 * d) (fun w => g (fromCube B b w)) ≤
      4 * (((K : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (Fintype.card U : ℝ)) := by
  classical
  set n := Fintype.card U
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  set w₀ : ℝ := η * u / 2
  set h : (Fin k → Bool) → ℝ := fun w => g (fromCube B b w)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hKm1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hkk' : k ≤ k' := card_le_of_refines hRef
  have hk'_ge : (n : ℝ) / 2 ≤ (k' : ℝ) := hk_ge.trans (by exact_mod_cast hkk')
  set r : ℝ := ((K : ℝ) - 1) ^ 2 * (2 : ℝ) ^ (2 / η) / Real.sqrt (n : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hterm (d : ℕ) (hd : d ∈ Icc (D_low + 1) D₀) :
      ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h ≤ 2 * r ^ d := by
    rcases mem_Icc.mp hd with ⟨hd1, hd2⟩
    have hdw₀ : w₀ < (d : ℝ) := hDlow_gt.trans_le (by exact_mod_cast hd1)
    have hhi := levelWeight_restrict_high_degree_le hRef b (by positivity) hg hdw₀ (by omega)
    rw [decayBoundF_of_gt hdw₀ (by omega)] at hhi
    have hpow2_le : (2 : ℝ) ^ (nonSingletonMass B + 1) * (2 : ℝ) ^ (2 * w₀) ≤
        2 * ((2 : ℝ) ^ (2 / η)) ^ d := by
      have hexp_le : (nonSingletonMass B : ℝ) + 2 * w₀ ≤ (2 / η) * (d : ℝ) := by
        have h1 : (nonSingletonMass B : ℝ) + 2 * w₀ ≤ u := by simp only [w₀]; nlinarith
        have h2 : u < (2 / η) * (d : ℝ) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hη0]
          simp only [w₀] at hdw₀
          linarith
        linarith
      calc (2 : ℝ) ^ (nonSingletonMass B + 1) * (2 : ℝ) ^ (2 * w₀)
          = 2 * ((2 : ℝ) ^ (nonSingletonMass B : ℝ) * (2 : ℝ) ^ (2 * w₀)) := by
            rw [pow_succ, ← Real.rpow_natCast]; ring
        _ = 2 * (2 : ℝ) ^ ((nonSingletonMass B : ℝ) + 2 * w₀) := by
            rw [← Real.rpow_add (by norm_num)]
        _ ≤ 2 * (2 : ℝ) ^ ((2 / η) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by norm_num)
        _ = 2 * ((2 : ℝ) ^ (2 / η)) ^ d := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hbase : (d : ℝ) / (4 * (k' : ℝ)) ≤ (Real.sqrt (n : ℝ))⁻¹ := by
      have hd_le : (d : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := (Nat.cast_le.mpr hd2).trans hD0_le
      calc (d : ℝ) / (4 * (k' : ℝ))
          ≤ (2 * Real.sqrt (n : ℝ)) / (2 * (n : ℝ)) :=
            div_le_div₀ (by positivity) hd_le (by positivity) (by linarith)
        _ = (Real.sqrt (n : ℝ))⁻¹ := by
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            field_simp; linarith
    calc ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h
        ≤ ((K : ℝ) - 1) ^ (2 * d) *
            ((2 : ℝ) ^ (nonSingletonMass B + 1) * (((d : ℝ) / (4 * (k' : ℝ))) ^ d *
              (2 : ℝ) ^ (2 * w₀))) := mul_le_mul_of_nonneg_left hhi (pow_nonneg hKm1 _)
      _ = ((K : ℝ) - 1) ^ (2 * d) * ((d : ℝ) / (4 * (k' : ℝ))) ^ d *
            ((2 : ℝ) ^ (nonSingletonMass B + 1) * (2 : ℝ) ^ (2 * w₀)) := by ring
      _ ≤ ((K : ℝ) - 1) ^ (2 * d) * ((Real.sqrt (n : ℝ))⁻¹) ^ d *
            (2 * ((2 : ℝ) ^ (2 / η)) ^ d) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hbase d) (pow_nonneg hKm1 _)) hpow2_le
            (by positivity) (mul_nonneg (pow_nonneg hKm1 _) (by positivity))
      _ = 2 * r ^ d := by
          simp only [r, div_eq_mul_inv, pow_mul, mul_pow]; ring
  calc ∑ d ∈ Icc (D_low + 1) D₀, ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h
      ≤ ∑ d ∈ Icc (D_low + 1) D₀, 2 * r ^ d := sum_le_sum hterm
    _ = 2 * ∑ d ∈ Icc (D_low + 1) D₀, r ^ d := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑ d ∈ Icc 1 D₀, r ^ d := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => by positivity) (by norm_num)
        intro d hd; rcases mem_Icc.mp hd with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, h2⟩
    _ ≤ 2 * (r / (1 - r)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_le hr0 (by linarith) D₀) (by norm_num)
    _ ≤ 4 * r := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

/-- Regime 4 of Lemma 3.2: high-degree tail `d > D₀` has exponentially small `L²`-norm
`‖h^{> 2 D₀}‖₂ ≤ 2^{u / 2} * 2^{-(3 / 2) D₀}`. -/
theorem high_degree_tail_le {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} (hRef : B'.Refines B) (b : U → Bool)
    {γ η : ℝ} (hγ1 : γ < 1 / 10) (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hn1 : 1 ≤ Fintype.card U)
    (hm : (nonSingletonMass B : ℝ) ≤ 2 * γ * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ))
    {g : (U → Bool) → ℝ}
    (hg : IsDecaying (η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2) 0 1
      (fun w => g (fromCube B' b w)))
    {D₀ : ℕ} (hD0_gt : η * (Fintype.card U : ℝ) ^ (1 / 3 : ℝ) / 2 < (D₀ : ℝ)) :
    Cslib.lpNorm 2 (fun x : Fin k → Bool => g (fromCube B b x) -
        ∑ j ∈ range (2 * D₀ + 1), Cslib.BitString.levelPart j (fun w => g (fromCube B b w)) x) ≤
      (2 : ℝ) ^ (((Fintype.card U : ℝ) ^ (1 / 3 : ℝ)) / 2 - (3 / 2 : ℝ) * (D₀ : ℝ)) := by
  classical
  set n := Fintype.card U
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  set w₀ : ℝ := η * u / 2
  set h : (Fin k → Bool) → ℝ := fun w => g (fromCube B b w)
  set g' : (Fin k' → Bool) → ℝ := fun w => g (fromCube B' b w)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hkk' : k ≤ k' := card_le_of_refines hRef
  rcases isDecaying_iff.mp hg with ⟨_, hgodd, _⟩
  have hodd_h (j : ℕ) (hj : Odd j) : Cslib.BitString.levelWeight j h = 0 := by
    rw [Cslib.BitString.levelWeight]
    refine sum_eq_zero fun S hS => ?_
    have hSc : Odd S.card := (mem_filter.mp hS).2 ▸ hj
    have hcoeff : Cslib.BitString.fourierCoeff h S = 0 := by
      have hr : Cslib.BitString.fourierCoeff h S =
          ∑ T ∈ compatSubsets hRef S, Cslib.BitString.fourierCoeff g' T := by
        simpa only [partFourierCoeff_eq] using partFourierCoeff_restrict hRef b g S
      rw [hr]
      refine sum_eq_zero fun T hT => ?_
      have hST := (compatSubsets_card_sub hRef hT).1
      rcases (compatSubsets_card_sub hRef hT).2.1 with ⟨r, hr'⟩
      rcases hSc with ⟨s, hs⟩
      have hoddT : T.card = 2 * (s + r + 1) - 1 := by omega
      have hlv := hgodd (s + r + 1) (by omega)
      have hfc := Cslib.BitString.fourierCoeff_levelPart (2 * (s + r + 1) - 1) g' T
      rw [hlv] at hfc
      have h0 : Cslib.BitString.fourierCoeff (0 : (Fin k' → Bool) → ℝ) T = 0 := by
        simp [Cslib.BitString.fourierCoeff]
      rw [h0] at hfc
      simpa [hoddT] using hfc.symm
    rw [hcoeff, zero_pow two_ne_zero]
  rw [lpNorm_two_highDegree_eq, Fintype.card_fin]
  have hsq_bd : ∑ j ∈ Ioc (2 * D₀) k, Cslib.BitString.levelWeight j h ≤
      (2 : ℝ) ^ (u - 3 * (D₀ : ℝ)) := by
    have hsum_even : ∑ j ∈ Ioc (2 * D₀) k, Cslib.BitString.levelWeight j h ≤
        ∑ d ∈ Ioc D₀ (k / 2), Cslib.BitString.levelWeight (2 * d) h := by
      rw [← Finset.sum_filter_of_ne (p := Even) fun j _ hne => by
        by_contra hnot; exact hne (hodd_h j (Nat.not_even_iff_odd.mp hnot))]
      refine le_of_eq (Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_)
      · intro j hj
        rcases mem_filter.mp hj with ⟨hjI, ⟨d, hd⟩⟩
        rcases mem_Ioc.mp hjI with ⟨h1, h2⟩
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro j₁ h1 j₂ h2 heq
        rcases (mem_filter.mp h1).2 with ⟨d₁, hd₁⟩
        rcases (mem_filter.mp h2).2 with ⟨d₂, hd₂⟩
        omega
      · intro d hd
        rcases mem_Ioc.mp hd with ⟨h1, h2⟩
        exact ⟨2 * d, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨d, by omega⟩⟩, by omega⟩
      · intro j hj
        rcases (mem_filter.mp hj).2 with ⟨d, hd⟩
        congr 1; omega
    have hterm (d : ℕ) (hd : d ∈ Ioc D₀ (k / 2)) :
        Cslib.BitString.levelWeight (2 * d) h ≤ 2 * (2 : ℝ) ^ u * ((1 / 8 : ℝ) ^ d) := by
      rcases mem_Ioc.mp hd with ⟨h1, h2⟩
      have hdw₀ : w₀ < (d : ℝ) := hD0_gt.trans (by exact_mod_cast h1)
      have hhi := levelWeight_restrict_high_degree_le hRef b (by positivity) hg hdw₀ (by omega)
      rw [decayBoundF_of_gt hdw₀ (by omega)] at hhi
      have hpow2 : (2 : ℝ) ^ (nonSingletonMass B + 1) * (2 : ℝ) ^ (2 * w₀) ≤ 2 * (2 : ℝ) ^ u := by
        have hexp : (nonSingletonMass B : ℝ) + 2 * w₀ ≤ u := by simp only [w₀]; nlinarith
        calc (2 : ℝ) ^ (nonSingletonMass B + 1) * (2 : ℝ) ^ (2 * w₀)
            = 2 * ((2 : ℝ) ^ (nonSingletonMass B : ℝ) * (2 : ℝ) ^ (2 * w₀)) := by
              rw [pow_succ, ← Real.rpow_natCast]; ring
          _ = 2 * (2 : ℝ) ^ ((nonSingletonMass B : ℝ) + 2 * w₀) := by
              rw [← Real.rpow_add (by norm_num)]
          _ ≤ 2 * (2 : ℝ) ^ u :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
      have hratio : (d : ℝ) / (4 * (k' : ℝ)) ≤ 1 / 8 := by
        have h2dk' : 2 * d ≤ k' := by omega
        have hpos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 0 < k' by omega)
        rw [div_le_iff₀ (by positivity)]
        have hR : (2 : ℝ) * (d : ℝ) ≤ (k' : ℝ) := by exact_mod_cast h2dk'
        linarith
      calc Cslib.BitString.levelWeight (2 * d) h
          ≤ (2 : ℝ) ^ (nonSingletonMass B + 1) * (2 : ℝ) ^ (2 * w₀) *
              ((d : ℝ) / (4 * (k' : ℝ))) ^ d := by linarith
        _ ≤ (2 * (2 : ℝ) ^ u) * (1 / 8 : ℝ) ^ d :=
            mul_le_mul hpow2 (pow_le_pow_left₀ (by positivity) hratio d)
              (by positivity) (by positivity)
    have hgeom : ∑ d ∈ Ioc D₀ (k / 2), (1 / 8 : ℝ) ^ d ≤ (1 / 7 : ℝ) * (1 / 8 : ℝ) ^ D₀ := by
      by_cases hle : D₀ < k / 2
      · have hbij : ∑ d ∈ Ioc D₀ (k / 2), (1 / 8 : ℝ) ^ d =
            (1 / 8 : ℝ) ^ D₀ * ∑ j ∈ Icc 1 (k / 2 - D₀), (1 / 8 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine (Finset.sum_bij (fun j _ => D₀ + j) ?_ ?_ ?_ ?_).symm
          · intro j hj; rcases mem_Icc.mp hj with ⟨h1, h2⟩; exact mem_Ioc.mpr ⟨by omega, by omega⟩
          · intro _ _ _ _ h; omega
          · intro d hd; rcases mem_Ioc.mp hd with ⟨h1, h2⟩
            exact ⟨d - D₀, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rw [pow_add]
        rw [hbij, mul_comm (1 / 7 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (sum_Icc_pow_le (by norm_num) (by norm_num) _).trans (by norm_num)
      · have hempty : Ioc D₀ (k / 2) = ∅ := by
          ext d; simp only [mem_Ioc, notMem_empty, iff_false]; omega
        rw [hempty, sum_empty]; positivity
    have h8 : (1 / 8 : ℝ) ^ D₀ = (2 : ℝ) ^ (-(3 * (D₀ : ℝ))) := by
      rw [Real.rpow_neg (by norm_num),
        show 3 * (D₀ : ℝ) = ((3 * D₀ : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, ← inv_pow]; norm_num
    calc ∑ j ∈ Ioc (2 * D₀) k, Cslib.BitString.levelWeight j h
        ≤ ∑ d ∈ Ioc D₀ (k / 2), (2 * (2 : ℝ) ^ u * (1 / 8 : ℝ) ^ d) :=
          hsum_even.trans (sum_le_sum hterm)
      _ = 2 * (2 : ℝ) ^ u * ∑ d ∈ Ioc D₀ (k / 2), (1 / 8 : ℝ) ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 : ℝ) ^ u * ((1 / 7 : ℝ) * (1 / 8 : ℝ) ^ D₀) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (2 : ℝ) ^ u * (1 / 8 : ℝ) ^ D₀ := by
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ u * (1 / 8 : ℝ) ^ D₀ := by positivity
          linarith
      _ = (2 : ℝ) ^ (u - 3 * (D₀ : ℝ)) := by
          rw [h8, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
  calc Real.sqrt (∑ j ∈ Ioc (2 * D₀) k, Cslib.BitString.levelWeight j h)
      ≤ Real.sqrt ((2 : ℝ) ^ (u - 3 * (D₀ : ℝ))) := Real.sqrt_le_sqrt hsq_bd
    _ = (2 : ℝ) ^ (u / 2 - (3 / 2 : ℝ) * (D₀ : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring

end Lemma32

end Papers.arxiv_2503_23404
