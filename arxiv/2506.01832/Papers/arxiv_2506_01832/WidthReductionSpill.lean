module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.ForbesKelley
public import Papers.arxiv_2506_01832.WidthReductionCore
public import Papers.arxiv_2506_01832.WidthReductionShort
public import Papers.arxiv_2506_01832.WidthReductionLongHelpers
import Cslib.Probability.StatisticalDistance
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spill conditioning, `lem:sbpnfp`, and block-product transforms (Section 7)

This module provides the four building blocks linking `forbes_kelley_block_product`,
`lem_reduce_short_prod`, and `thm_width_reduction` into `thm_one_iter`:

1. **Spill conditioning (`forbes_kelley_block_product_with_spill`)**: lifts
   `forbes_kelley_block_product` from spill-free `(ℓ, w, 0)`-block products to general
   `(ℓ, w, q)`-block products by conditioning `(D, T)` on `B.spill` and resampling `B.spill`
   independently.
2. **Lemma `lem:sbpnfp` with spill (`lem_sbpnfp_with_spill` and `lem_sbpnfp`)**: explicit
   generators `(gD, gT)` with seed length `O_m((L + w) * log(w + 2) + log log n)` and
   `p = 2 ^ (-22)` that simultaneously fool `(ℓ, 3 * w, 2 * L)`-block products (in statistical
   distance) and satisfy `lem_reduce_short_prod` (width reduction `3 * w → 2 * w` with
   failure probability `≤ (1 / 2) ^ L`).
3. **Block-product shift (`BlockProduct.shift`) and constant-block folding
   (`BlockProduct.foldConstBlocks`)**: shifting by `y : BitString n` preserves block structure
   and non-constant count under any irrep; folding blocks constant under `irrepMatrix c.model`
   into `spillPrefix` / `spillAfter` reduces the block count to `#NC_c` without increasing width
   or spill.
4. **Representation-level fooling (`FoolsBlockProductsRep`)**: operator-norm fooling across all
   irreducible unitary representations `c : IrrepClass ℂ G`, used as the additive recursion
   invariant in `thm_one_iter_rep` and `thm_reduction` (avoiding `√|G|` blowup across iterations).
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Conditional resampling on a coordinate subset `S` -/

/-- Conditional distribution of `P` on `BitString n` given `S.restrict x = y`, defined whenever
the event `{x | S.restrict x = y}` has positive probability. -/
noncomputable def condDist {n : ℕ} (S : Finset (Fin n)) (y : S → Bool) (P : PMF (BitString n))
    (hpos : 0 < ∑ x : BitString n with S.restrict x = y, (P x).toReal) : PMF (BitString n) :=
  let Z : ENNReal := ENNReal.ofReal (∑ x : BitString n with S.restrict x = y, (P x).toReal)
  PMF.ofFintype (fun x => if S.restrict x = y then P x / Z else 0) (by
    have hZ_ne0 : Z ≠ 0 := by dsimp [Z]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
    have hZ_top : Z ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsum_eq : ∑ x : BitString n, (if S.restrict x = y then P x else 0) = Z := by
      have h1 : (∑ x : BitString n with S.restrict x = y, P x) = Z := by
        dsimp [Z]
        rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top P x)]
        exact (ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun x _ => PMF.apply_ne_top P x)).symm
      rw [← h1, Finset.sum_filter]
    calc ∑ x : BitString n, (if S.restrict x = y then P x / Z else 0)
        = (∑ x : BitString n, (if S.restrict x = y then P x else 0)) / Z := by
            simp_rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = Z / Z := by rw [hsum_eq]
      _ = 1 := ENNReal.div_self hZ_ne0 hZ_top)

/-- Pointwise mass of `condDist`. -/
theorem condDist_apply_toReal {n : ℕ} (S : Finset (Fin n)) (y : S → Bool) (P : PMF (BitString n))
    (hpos : 0 < ∑ x : BitString n with S.restrict x = y, (P x).toReal) (x : BitString n) :
    ((condDist S y P hpos) x).toReal =
      if S.restrict x = y then
        (P x).toReal / (∑ z : BitString n with S.restrict z = y, (P z).toReal)
      else 0 := by
  dsimp only [condDist]
  rw [PMF.ofFintype_apply]
  split_ifs with h
  · rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hpos.le]
  · simp

/-- Condition `P` on `S.restrict x = y` and overwrite coordinates in `S` with an independent draw
from `R`. -/
noncomputable def condResample {n : ℕ} (S : Finset (Fin n)) (y : S → Bool)
    (P R : PMF (BitString n))
    (hpos : 0 < ∑ x : BitString n with S.restrict x = y, (P x).toReal) : PMF (BitString n) :=
  (condDist S y P hpos).bind fun x =>
    R.map fun r i => if i ∈ S then r i else x i

/-- Expectation of any function `f` under `condResample S y P R hpos`. -/
theorem expect_condResample {n : ℕ} (S : Finset (Fin n)) (y : S → Bool)
    (P R : PMF (BitString n))
    (hpos : 0 < ∑ x : BitString n with S.restrict x = y, (P x).toReal)
    (f : BitString n → ℝ) :
    ∑ z : BitString n, ((condResample S y P R hpos) z).toReal * f z =
      ∑ x : BitString n, ((condDist S y P hpos) x).toReal *
        ∑ r : BitString n, (R r).toReal * f (fun i => if i ∈ S then r i else x i) := by
  have hmass : ∀ z : BitString n,
      ((condResample S y P R hpos) z).toReal =
      ∑ x : BitString n, ((condDist S y P hpos) x).toReal *
        ∑ r : BitString n,
          if z = (fun i => if i ∈ S then r i else x i) then (R r).toReal else 0 := by
    intro z
    simp only [condResample, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun r _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun r _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  simp_rw [hmass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (fun i => if i ∈ S then r i else x i)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma indicator_restrict_eq_walsh {n : ℕ} (S : Finset (Fin n)) (y : S → Bool)
    (x : BitString n) :
    let yExt : BitString n := fun i => if h : i ∈ S then y ⟨i, h⟩ else false
    (if S.restrict x = y then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ S.card)⁻¹ * ∑ R ∈ S.powerset, chi ℝ R yExt * chi ℝ R x := by
  intro yExt
  have hprod : ∏ i ∈ S, (1 + signVal (yExt i) * signVal (x i)) =
      ∑ R ∈ S.powerset, chi ℝ R yExt * chi ℝ R x := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.prod_mul_distrib, chi_eq_prod_signVal, chi_eq_prod_signVal]
  rw [← hprod]
  by_cases hxy : S.restrict x = y
  · simp only [hxy, ↓reduceIte]
    have hterm : ∀ i ∈ S, (1 : ℝ) + signVal (yExt i) * signVal (x i) = 2 := by
      intro i hi
      have hx : x i = y ⟨i, hi⟩ := congrFun hxy ⟨i, hi⟩
      simp only [yExt, hi, ↓reduceDIte, hx]
      cases y ⟨i, hi⟩ <;> norm_num [signVal]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, inv_mul_cancel₀ (by positivity)]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, ∃ hi : i ∈ S, x i ≠ y ⟨i, hi⟩ := by
      by_contra hall; push Not at hall
      exact hxy (funext fun ⟨i, hi⟩ => hall i hi)
    rcases hex with ⟨i, hiS, hne⟩
    have hzero : (1 : ℝ) + signVal (yExt i) * signVal (x i) = 0 := by
      simp only [yExt, hiS, ↓reduceDIte]
      cases h1 : y ⟨i, hiS⟩ <;> cases h2 : x i <;>
        simp [h1, h2] at hne <;> norm_num [signVal]
    rw [Finset.prod_eq_zero hiS hzero, mul_zero]

/-- Marginal probability of `S.restrict x = y` under a `(K + #S)`-wise `γ`-biased distribution
differs from `2 ^ (-#S)` by at most `γ`. -/
theorem abs_prob_restrict_sub_inv_pow_le {n K : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (S : Finset (Fin n)) {D : PMF (BitString n)} (hD : IsKWiseSmallBias (K + S.card) γ D)
    (y : S → Bool) :
    |(∑ x : BitString n with S.restrict x = y, (D x).toReal) - ((2 : ℝ) ^ S.card)⁻¹| ≤ γ := by
  let yExt : BitString n := fun i => if h : i ∈ S then y ⟨i, h⟩ else false
  have hexp : (∑ x : BitString n with S.restrict x = y, (D x).toReal) =
      ((2 : ℝ) ^ S.card)⁻¹ * ∑ R ∈ S.powerset, chi ℝ R yExt * bias D R := by
    rw [Finset.sum_filter]
    trans ∑ x : BitString n, (D x).toReal * (if S.restrict x = y then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    simp_rw [indicator_restrict_eq_walsh S y]
    trans ∑ x : BitString n, ∑ R ∈ S.powerset,
        ((2 : ℝ) ^ S.card)⁻¹ * (chi ℝ R yExt * ((D x).toReal * chi ℝ R x))
    · refine Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => by ring
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hexp]
  have hempty : (∅ : Finset (Fin n)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hempty]
  have hb0 : chi ℝ (∅ : Finset (Fin n)) yExt * bias D ∅ = 1 := by
    simp [bias, chi, Cslib.Probability.PMF.sum_toReal]
  rw [hb0, mul_add, mul_one, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))]
  calc ((2 : ℝ) ^ S.card)⁻¹ * |∑ R ∈ S.powerset.erase ∅, chi ℝ R yExt * bias D R|
      ≤ ((2 : ℝ) ^ S.card)⁻¹ * ∑ R ∈ S.powerset.erase ∅, |chi ℝ R yExt * bias D R| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * ∑ _R ∈ S.powerset.erase ∅, γ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hR => ?_) (by positivity)
        have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hR).1
        have hRsub : R ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hR).2
        have hRcard : R.card ≤ K + S.card := (Finset.card_le_card hRsub).trans (by omega)
        rw [abs_mul, abs_chi, one_mul]
        exact hD R hRne hRcard
    _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * ((2 : ℝ) ^ S.card * γ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hγ) (by positivity)
        have hc : (S.powerset.erase ∅).card ≤ S.powerset.card := Finset.card_erase_le
        rw [Finset.card_powerset] at hc
        exact_mod_cast hc
    _ = γ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Conditioning a `(K + #S)`-wise `γ`-biased distribution `D` on `S.restrict x = y` and resampling
`S` uniformly produces a `K`-wise `(2 ^ (#S + 1) * γ)`-biased distribution whenever
`2 ^ #S * γ ≤ 1 / 4`. -/
theorem isKWiseSmallBias_condResample {n K : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (S : Finset (Fin n)) {D : PMF (BitString n)} (hD : IsKWiseSmallBias (K + S.card) γ D)
    (hsmall : (2 : ℝ) ^ S.card * γ ≤ 1 / 4) (y : S → Bool) :
    ∃ hpos : 0 < ∑ x : BitString n with S.restrict x = y, (D x).toReal,
      IsKWiseSmallBias K ((2 : ℝ) ^ (S.card + 1) * γ)
        (condResample S y D (uniformBits n) hpos) := by
  have habs := abs_prob_restrict_sub_inv_pow_le hγ S hD y
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  have hγ_le : γ ≤ ((2 : ℝ) ^ S.card)⁻¹ / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    calc 4 * γ = ((2 : ℝ) ^ S.card)⁻¹ * (4 * ((2 : ℝ) ^ S.card * γ)) := by field_simp
      _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * (4 * (1 / 4)) := by gcongr
      _ = ((2 : ℝ) ^ S.card)⁻¹ := by ring
  have hprob_ge : ((2 : ℝ) ^ (S.card + 1))⁻¹ ≤
      ∑ x : BitString n with S.restrict x = y, (D x).toReal := by
    have hlow := (abs_le.mp habs).1
    have hhalf : ((2 : ℝ) ^ (S.card + 1))⁻¹ = ((2 : ℝ) ^ S.card)⁻¹ / 2 := by
      rw [pow_succ, mul_inv, div_eq_mul_inv]
    linarith
  have hpos : 0 < ∑ x : BitString n with S.restrict x = y, (D x).toReal :=
    lt_of_lt_of_le (by positivity) hprob_ge
  refine ⟨hpos, fun T hTne hTK => ?_⟩
  change |∑ z : BitString n, ((condResample S y D (uniformBits n) hpos) z).toReal *
    chi ℝ T z| ≤ _
  rw [expect_condResample]
  by_cases hdisj : Disjoint T S
  · -- `T ⊆ Sᶜ`: the resampled coordinates in `S` do not affect `chi ℝ T`!
    have hchi_eq : ∀ x r : BitString n,
        chi ℝ T (fun i => if i ∈ S then r i else x i) = chi ℝ T x := by
      intro x r
      simp only [chi_eq_prod_signVal]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ S := Finset.disjoint_left.mp hdisj hi
      simp [hnot]
    have hinner : ∀ x : BitString n,
        ∑ r : BitString n, ((uniformBits n) r).toReal *
          chi ℝ T (fun i => if i ∈ S then r i else x i) = chi ℝ T x := fun x => by
      simp_rw [hchi_eq x, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    simp_rw [hinner, condDist_apply_toReal]
    set probY : ℝ := ∑ z : BitString n with S.restrict z = y, (D z).toReal
    have hsum_eq :
        ∑ x : BitString n, (if S.restrict x = y then (D x).toReal / probY else 0) * chi ℝ T x =
        (∑ x : BitString n with S.restrict x = y, (D x).toReal * chi ℝ T x) / probY := by
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hsum_eq, abs_div, abs_of_pos hpos]
    let yExt : BitString n := fun i => if h : i ∈ S then y ⟨i, h⟩ else false
    have hnum_eq :
        (∑ x : BitString n with S.restrict x = y, (D x).toReal * chi ℝ T x) =
        ((2 : ℝ) ^ S.card)⁻¹ * ∑ R ∈ S.powerset, chi ℝ R yExt * bias D (R ∪ T) := by
      rw [Finset.sum_filter]
      trans ∑ x : BitString n,
          (D x).toReal * chi ℝ T x * (if S.restrict x = y then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      simp_rw [indicator_restrict_eq_walsh S y]
      trans ∑ x : BitString n, ∑ R ∈ S.powerset,
          ((2 : ℝ) ^ S.card)⁻¹ * (chi ℝ R yExt * ((D x).toReal * chi ℝ (R ∪ T) x))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hdisjRT : Disjoint R T :=
          Disjoint.mono_left (Finset.mem_powerset.mp hR) hdisj.symm
        have hchi_u : chi ℝ (R ∪ T) x = chi ℝ R x * chi ℝ T x := by
          simp only [chi_eq_prod_signVal, Finset.prod_union hdisjRT]
        rw [hchi_u]; ring
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]; rfl
    have hnum_le : |∑ x : BitString n with S.restrict x = y, (D x).toReal * chi ℝ T x| ≤ γ := by
      rw [hnum_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))]
      calc ((2 : ℝ) ^ S.card)⁻¹ * |∑ R ∈ S.powerset, chi ℝ R yExt * bias D (R ∪ T)|
          ≤ ((2 : ℝ) ^ S.card)⁻¹ * ∑ R ∈ S.powerset, |chi ℝ R yExt * bias D (R ∪ T)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * ∑ _R ∈ S.powerset, γ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hR => ?_) (by positivity)
            have hRTne : (R ∪ T).Nonempty := hTne.mono Finset.subset_union_right
            have hRTcard : (R ∪ T).card ≤ K + S.card := by
              have h1 := Finset.card_union_le R T
              have h2 := Finset.card_le_card (Finset.mem_powerset.mp hR)
              omega
            rw [abs_mul, abs_chi, one_mul]
            exact hD (R ∪ T) hRTne hRTcard
        _ = γ := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [div_le_iff₀ hpos]
    calc |∑ x : BitString n with S.restrict x = y, (D x).toReal * chi ℝ T x|
        ≤ γ := hnum_le
      _ = (2 : ℝ) ^ (S.card + 1) * γ * ((2 : ℝ) ^ (S.card + 1))⁻¹ := by
          rw [mul_comm ((2 : ℝ) ^ (S.card + 1)) γ, mul_assoc, mul_inv_cancel₀ (by positivity),
            mul_one]
      _ ≤ (2 : ℝ) ^ (S.card + 1) * γ * probY :=
          mul_le_mul_of_nonneg_left hprob_ge (by positivity)
  · -- `T ∩ S ≠ ∅`: the fresh uniform bits on `S` kill the character expectation!
    have hTS_ne : (T ∩ S).Nonempty := by
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨i, hiT, hiS⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨hiT, hiS⟩⟩
    have hinner : ∀ x : BitString n,
        ∑ r : BitString n, ((uniformBits n) r).toReal *
          chi ℝ T (fun i => if i ∈ S then r i else x i) = 0 := by
      intro x
      have hfac : ∀ r : BitString n,
          chi ℝ T (fun i => if i ∈ S then r i else x i) =
            chi ℝ (T ∩ S) r * chi ℝ (T \ S) x := by
        intro r
        have hpart : T = (T ∩ S) ∪ (T \ S) := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdis : Disjoint (T ∩ S) (T \ S) :=
          Finset.disjoint_left.mpr fun i hi1 hi2 =>
            (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
        conv_lhs => rw [hpart]
        simp only [chi_eq_prod_signVal, Finset.prod_union hdis]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
        · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      simp_rw [hfac, ← mul_assoc, ← Finset.sum_mul]
      have hzero : ∑ r : BitString n, ((uniformBits n) r).toReal * chi ℝ (T ∩ S) r = 0 := by
        have h := Cslib.BitString.expect_chi (ι := Fin n) (T ∩ S)
        have hne : T ∩ S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hTS_ne
        simp only [hne, ↓reduceIte] at h
        rw [Fintype.expect_eq_sum_div_card] at h
        have hcast : ∑ r : BitString n, ((uniformBits n) r).toReal * chi ℝ (T ∩ S) r =
            (∑ r : BitString n, chi ℝ (T ∩ S) r) / (Fintype.card (BitString n) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => by
            simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, div_eq_inv_mul]
        rw [hcast, h]
      rw [hzero, zero_mul]
    simp_rw [hinner, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity

/-- Exact marginal mass of `bernoulliBits n p` restricted to any subset `S : Finset (Fin n)`. -/
theorem bernoulliBits_map_restrict_apply {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (y : S → Bool) :
    (((bernoulliBits n p).map S.restrict) y).toReal =
      ∏ i : S, if y i = true then p else 1 - p := by
  have hber : ∀ x : BitString n, ((bernoulliBits n p) x).toReal =
      ∏ j : Fin n, if x j = true then p else 1 - p := fun x => by
    rw [bernoulliBits_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hp' : min 1 (max 0 p) = p := by rw [max_eq_right hp0, min_eq_right hp1]
    cases x j
    · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_toReal]
      let q : NNReal := ⟨min 1 (max 0 p), le_min zero_le_one (le_max_left 0 p)⟩
      have hq1 : q ≤ 1 := NNReal.coe_le_coe.mp (min_le_left 1 (max 0 p))
      change (((1 : NNReal) - q : NNReal) : ℝ) = 1 - p
      rw [NNReal.coe_sub hq1, NNReal.coe_one]
      exact congrArg (1 - ·) hp'
    · simp only [↓reduceIte]
      change ((⟨min 1 (max 0 p), le_min zero_le_one (le_max_left 0 p)⟩ : NNReal) : ℝ) = p
      exact hp'
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
  trans ∑ x : BitString n, ∏ j : Fin n,
      if hj : j ∈ S then
        (if x j = y ⟨j, hj⟩ then (if x j = true then p else 1 - p) else 0)
      else (if x j = true then p else 1 - p)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : y = S.restrict x
    · simp only [hxy, ↓reduceIte, hber x]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · have heq : x j = y ⟨j, hj⟩ := (congrFun hxy ⟨j, hj⟩).symm
        simp [hj, heq]
      · simp [hj]
    · simp only [hxy, ↓reduceIte, ENNReal.toReal_zero]
      have hex : ∃ j : Fin n, ∃ hj : j ∈ S, x j ≠ y ⟨j, hj⟩ := by
        by_contra hall; push Not at hall
        exact hxy (funext fun ⟨j, hj⟩ => (hall j hj).symm)
      rcases hex with ⟨j, hj, hne⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_; simp [hj, hne]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if hj : j ∈ S then
      (if b = y ⟨j, hj⟩ then (if b = true then p else 1 - p) else 0)
    else (if b = true then p else 1 - p))]
  have hterm : ∀ j : Fin n,
      (∑ b : Bool, if hj : j ∈ S then
        (if b = y ⟨j, hj⟩ then (if b = true then p else 1 - p) else 0)
      else (if b = true then p else 1 - p)) =
      if hj : j ∈ S then (if y ⟨j, hj⟩ = true then p else 1 - p) else 1 := by
    intro j; rw [Fintype.sum_bool]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte]; cases y ⟨j, hj⟩ <;> simp
    · simp only [hj, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]; ring
  simp_rw [hterm]
  rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun j _ => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : S → Fin n) h))
    (fun j _ =>
      ⟨⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ => rfl)

/-- Under `bernoulliBits n p` with `0 < p ≤ 1 / 2`, every restriction pattern `y : S → Bool` has
probability `∏ i : S, if y i then p else 1 - p ≥ p ^ #S`. -/
theorem bernoulliBits_restrict_ge_pow {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (S : Finset (Fin n)) (y : S → Bool) :
    p ^ S.card ≤ (((bernoulliBits n p).map S.restrict) y).toReal := by
  have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
  rw [bernoulliBits_map_restrict_apply hp0.le hp1 S y]
  have hle : ∀ (s : Finset S),
      p ^ s.card ≤ ∏ i ∈ s, if y i = true then p else 1 - p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.prod_insert ha]
      have hfa : p ≤ if y a = true then p else 1 - p := by split_ifs <;> linarith
      rw [mul_comm]
      exact mul_le_mul hfa ih (pow_nonneg hp0.le _) (le_trans hp0.le hfa)
  simpa using hle Finset.univ

/-- Conditioning a `δ`-almost `(K + #S)`-wise `Ber(p)` distribution `T` on `S.restrict t = y`
and resampling `S` from `bernoulliBits n p` produces a `(4 * δ / p ^ #S)`-almost `K`-wise
`Ber(p)` distribution whenever `0 < p ≤ 1 / 2` and `4 * δ ≤ p ^ #S`. -/
theorem isAlmostKWiseBernoulli_condResample {n K : ℕ} {p δ : ℝ}
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hδ : 0 ≤ δ)
    (S : Finset (Fin n)) {T : PMF (BitString n)} (hT : IsAlmostKWiseBernoulli (K + S.card) p δ T)
    (hsmall : 4 * δ ≤ p ^ S.card) (y : S → Bool) :
    ∃ hpos : 0 < ∑ t : BitString n with S.restrict t = y, (T t).toReal,
      IsAlmostKWiseBernoulli K p (4 * δ / p ^ S.card)
        (condResample S y T (bernoulliBits n p) hpos) := by
  have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
  have hS_le : S.card ≤ K + S.card := by omega
  have hdistS := hT S hS_le
  set probT : ℝ := ∑ t : BitString n with S.restrict t = y, (T t).toReal
  set prob0 : ℝ := (((bernoulliBits n p).map S.restrict) y).toReal
  have hprobT_eq : (((T.map S.restrict) y).toReal) = probT := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    dsimp only [probT]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => by
      by_cases h : S.restrict t = y
      · simp [h]
      · have h' : y ≠ S.restrict t := fun he => h he.symm
        simp [h, h']
  have habs_y : |probT - prob0| ≤ 2 * δ := by
    rw [Cslib.Probability.PMF.dist_eq] at hdistS
    have hsingle : |(((T.map S.restrict) y).toReal) - prob0| ≤
        ∑ v : S → Bool, |(((T.map S.restrict) v).toReal) -
          (((bernoulliBits n p).map S.restrict) v).toReal| :=
      Finset.single_le_sum
        (f := fun v : S → Bool => |(((T.map S.restrict) v).toReal) -
          (((bernoulliBits n p).map S.restrict) v).toReal|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    rw [hprobT_eq] at hsingle
    linarith
  have hprob0_ge : p ^ S.card ≤ prob0 := bernoulliBits_restrict_ge_pow hp0 hp_half S y
  have hprobT_ge : p ^ S.card / 2 ≤ probT := by
    have hlow := (abs_le.mp habs_y).1
    linarith
  have hpos : 0 < probT := lt_of_lt_of_le (by positivity) hprobT_ge
  refine ⟨hpos, fun A hAK => ?_⟩
  -- Let `A' = A \ S` and `A0 = A ∩ S`. Since `condResample` draws `S` from `bernoulliBits n p`
  -- independently of `Sᶜ`, it suffices to bound the TV distance on `A' = A \ S`!
  let A' : Finset (Fin n) := A \ S
  let A0 : Finset (Fin n) := A ∩ S
  have hA'_disj : Disjoint A' S := Finset.sdiff_disjoint
  have hSA'_card : (S ∪ A').card ≤ K + S.card := by
    have h1 := Finset.card_union_le S A'
    have h2 : A'.card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hdistSA' := hT (S ∪ A') hSA'_card
  -- Compute exact `A.restrict` mass under `condResample` vs `bernoulliBits n p`.
  let projS (v : A → Bool) : A0 → Bool := fun ⟨i, hi⟩ => v ⟨i, (Finset.mem_inter.mp hi).1⟩
  let projC (v : A → Bool) : A' → Bool := fun ⟨i, hi⟩ => v ⟨i, (Finset.mem_sdiff.mp hi).1⟩
  have hsplit_cond : ∀ v : A → Bool,
      (((condResample S y T (bernoulliBits n p) hpos).map A.restrict) v).toReal =
      (((bernoulliBits n p).map A0.restrict) (projS v)).toReal *
        (((condDist S y T hpos).map A'.restrict) (projC v)).toReal := by
    intro v
    have hmap_ind : ∀ (P : PMF (BitString n)) (B : Finset (Fin n)) (w : B → Bool),
        ((P.map B.restrict) w).toReal =
          ∑ x : BitString n, (P x).toReal * (if B.restrict x = w then (1 : ℝ) else 0) := by
      intro P B w
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      refine Finset.sum_congr rfl fun x _ => by
        by_cases h : B.restrict x = w
        · simp [h]
        · have h' : w ≠ B.restrict x := fun he => h he.symm
          simp [h, h']
    rw [hmap_ind, expect_condResample, hmap_ind, hmap_ind]
    have hfac : ∀ x r : BitString n,
        (if A.restrict (fun i => if i ∈ S then r i else x i) = v then (1 : ℝ) else 0) =
        (if A'.restrict x = projC v then (1 : ℝ) else 0) *
          (if A0.restrict r = projS v then (1 : ℝ) else 0) := by
      intro x r
      by_cases h1 : A.restrict (fun i => if i ∈ S then r i else x i) = v
      · have hC : A'.restrict x = projC v := by
          funext ⟨i, hi⟩
          have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
          have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
          have h := congrFun h1 ⟨i, hiA⟩
          simpa [Finset.restrict, projC, hiS] using h
        have hS : A0.restrict r = projS v := by
          funext ⟨i, hi⟩
          have hiA : i ∈ A := (Finset.mem_inter.mp hi).1
          have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
          have h := congrFun h1 ⟨i, hiA⟩
          simpa [Finset.restrict, projS, hiS] using h
        simp [h1, hC, hS]
      · have hnot : ¬ (A'.restrict x = projC v ∧ A0.restrict r = projS v) := by
          rintro ⟨hC, hS⟩
          apply h1
          funext ⟨i, hiA⟩
          by_cases hiS : i ∈ S
          · have h := congrFun hS ⟨i, Finset.mem_inter.mpr ⟨hiA, hiS⟩⟩
            simpa [Finset.restrict, projS, hiS] using h
          · have h := congrFun hC ⟨i, Finset.mem_sdiff.mpr ⟨hiA, hiS⟩⟩
            simpa [Finset.restrict, projC, hiS] using h
        simp only [h1, ↓reduceIte]
        by_cases hC : A'.restrict x = projC v
        · have hS : A0.restrict r ≠ projS v := fun hS => hnot ⟨hC, hS⟩
          simp [hC, hS]
        · simp [hC]
    simp_rw [hfac]
    trans ∑ x : BitString n,
        (((condDist S y T hpos) x).toReal * (if A'.restrict x = projC v then (1 : ℝ) else 0)) *
          (∑ r : BitString n, ((bernoulliBits n p) r).toReal *
            (if A0.restrict r = projS v then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [← Finset.sum_mul, mul_comm]
  have hsplit_ber : ∀ v : A → Bool,
      (((bernoulliBits n p).map A.restrict) v).toReal =
      (((bernoulliBits n p).map A0.restrict) (projS v)).toReal *
        (((bernoulliBits n p).map A'.restrict) (projC v)).toReal := by
    intro v
    rw [bernoulliBits_map_restrict_apply hp0.le hp1 A v,
      bernoulliBits_map_restrict_apply hp0.le hp1 A0 (projS v),
      bernoulliBits_map_restrict_apply hp0.le hp1 A' (projC v)]
    let ePart : A ≃ A0 ⊕ A' :=
      { toFun := fun ⟨i, hi⟩ =>
          if hS : i ∈ S then Sum.inl ⟨i, Finset.mem_inter.mpr ⟨hi, hS⟩⟩
          else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hS⟩⟩
        invFun := fun s => match s with
          | Sum.inl ⟨i, hi⟩ => ⟨i, (Finset.mem_inter.mp hi).1⟩
          | Sum.inr ⟨i, hi⟩ => ⟨i, (Finset.mem_sdiff.mp hi).1⟩
        left_inv := fun ⟨i, hi⟩ => by by_cases hS : i ∈ S <;> simp [hS]
        right_inv := fun s => by
          cases s with
          | inl x => simp [(Finset.mem_inter.mp x.2).2]
          | inr x => simp [(Finset.mem_sdiff.mp x.2).2] }
    rw [Fintype.prod_equiv ePart _ (fun s => match s with
      | Sum.inl x => if projS v x = true then p else 1 - p
      | Sum.inr x => if projC v x = true then p else 1 - p) (fun ⟨i, hi⟩ => by
        by_cases hS : i ∈ S <;> simp [ePart, projS, projC, hS])]
    exact Fintype.prod_sum_type _
  -- Reduce TV distance on `A` to TV distance on `A' = A \ S`!
  let eFun : (A → Bool) ≃ (A0 → Bool) × (A' → Bool) :=
    { toFun := fun v => (projS v, projC v)
      invFun := fun pq ⟨i, hiA⟩ =>
        if hS : i ∈ S then pq.1 ⟨i, Finset.mem_inter.mpr ⟨hiA, hS⟩⟩
        else pq.2 ⟨i, Finset.mem_sdiff.mpr ⟨hiA, hS⟩⟩
      left_inv := fun v => by
        funext ⟨i, hiA⟩; by_cases hS : i ∈ S <;> simp [projS, projC, hS]
      right_inv := fun ⟨v1, v2⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩; simp [projS, (Finset.mem_inter.mp hi).2]
        · funext ⟨i, hi⟩; simp [projC, (Finset.mem_sdiff.mp hi).2] }
  rw [Cslib.Probability.PMF.dist_eq]
  have hred :
      (∑ v : A → Bool, |(((condResample S y T (bernoulliBits n p) hpos).map A.restrict) v).toReal -
        (((bernoulliBits n p).map A.restrict) v).toReal|) / 2 =
      (∑ w : A' → Bool, |(((condDist S y T hpos).map A'.restrict) w).toReal -
        (((bernoulliBits n p).map A'.restrict) w).toReal|) / 2 := by
    congr 1
    rw [Fintype.sum_equiv eFun _ (fun pq =>
      (((bernoulliBits n p).map A0.restrict) pq.1).toReal *
        |(((condDist S y T hpos).map A'.restrict) pq.2).toReal -
          (((bernoulliBits n p).map A'.restrict) pq.2).toReal|) (fun v => by
        rw [hsplit_cond v, hsplit_ber v, ← mul_sub, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg]; rfl)]
    rw [Fintype.sum_prod_type]
    trans ∑ x : A0 → Bool, (((bernoulliBits n p).map A0.restrict) x).toReal *
        ∑ w : A' → Bool, |(((condDist S y T hpos).map A'.restrict) w).toReal -
          (((bernoulliBits n p).map A'.restrict) w).toReal|
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      exact (Finset.mul_sum _ _ _).symm
    · rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [hred]
  -- Now bound `∑ w : A' → Bool, |Pr[T|_{A'} = w | T|_S = y] - p₀(w)|`.
  let combine (w : A' → Bool) : (S ∪ A' : Finset (Fin n)) → Bool := fun ⟨i, hi⟩ =>
    if hS : i ∈ S then y ⟨i, hS⟩
    else w ⟨i, (Finset.mem_union.mp hi).resolve_left hS⟩
  have hcond_eq : ∀ w : A' → Bool,
      (((condDist S y T hpos).map A'.restrict) w).toReal =
      (((T.map (S ∪ A').restrict) (combine w)).toReal) / probT := by
    intro w
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    rw [Finset.sum_div]
    have hcomb_iff : ∀ t : BitString n,
        (w = A'.restrict t ∧ S.restrict t = y) ↔ combine w = (S ∪ A').restrict t := by
      intro t
      constructor
      · rintro ⟨hA', hS⟩
        funext ⟨i, hi⟩
        by_cases hiS : i ∈ S
        · have h := congrFun hS ⟨i, hiS⟩
          simpa [combine, Finset.restrict, hiS] using h.symm
        · have hiA' : i ∈ A' := (Finset.mem_union.mp hi).resolve_left hiS
          have h := congrFun hA' ⟨i, hiA'⟩
          simpa [combine, Finset.restrict, hiS] using h
      · intro hcomb
        constructor
        · funext ⟨i, hiA'⟩
          have hiS : i ∉ S := Finset.disjoint_left.mp hA'_disj hiA'
          have h := congrFun hcomb ⟨i, Finset.mem_union_right S hiA'⟩
          simpa [combine, Finset.restrict, hiS] using h
        · funext ⟨i, hiS⟩
          have h := congrFun hcomb ⟨i, Finset.mem_union_left A' hiS⟩
          simpa [combine, Finset.restrict, hiS] using h.symm
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with hA' hcomb hcomb
    · rw [condDist_apply_toReal]
      have hS := ((hcomb_iff t).mpr hcomb).2
      simp only [hS, ↓reduceIte]
      rfl
    · rw [condDist_apply_toReal]
      have hnotS : S.restrict t ≠ y := fun hS => hcomb ((hcomb_iff t).mp ⟨hA', hS⟩)
      simp only [hnotS, ↓reduceIte, ENNReal.toReal_zero, zero_div]
    · exact absurd ((hcomb_iff t).mpr hcomb).1 hA'
    · simp
  have hber_comb : ∀ w : A' → Bool,
      (((bernoulliBits n p).map (S ∪ A').restrict) (combine w)).toReal =
      prob0 * (((bernoulliBits n p).map A'.restrict) w).toReal := by
    intro w
    dsimp only [prob0]
    rw [bernoulliBits_map_restrict_apply hp0.le hp1 (S ∪ A') (combine w),
      bernoulliBits_map_restrict_apply hp0.le hp1 S y,
      bernoulliBits_map_restrict_apply hp0.le hp1 A' w]
    let eU : (S ∪ A' : Finset (Fin n)) ≃ S ⊕ A' :=
      { toFun := fun ⟨i, hi⟩ =>
          if hS : i ∈ S then Sum.inl ⟨i, hS⟩
          else Sum.inr ⟨i, (Finset.mem_union.mp hi).resolve_left hS⟩
        invFun := fun s => match s with
          | Sum.inl ⟨i, hi⟩ => ⟨i, Finset.mem_union_left A' hi⟩
          | Sum.inr ⟨i, hi⟩ => ⟨i, Finset.mem_union_right S hi⟩
        left_inv := fun ⟨i, hi⟩ => by by_cases hS : i ∈ S <;> simp [hS]
        right_inv := fun s => by
          cases s with
          | inl x => simp [x.2]
          | inr x => simp [Finset.disjoint_left.mp hA'_disj x.2] }
    rw [Fintype.prod_equiv eU _ (fun s => match s with
      | Sum.inl x => if y x = true then p else 1 - p
      | Sum.inr x => if w x = true then p else 1 - p) (fun ⟨i, hi⟩ => by
        by_cases hS : i ∈ S <;> simp [eU, combine, hS])]
    exact Fintype.prod_sum_type _
  have hsum_comb :
      ∑ w : A' → Bool, |(((T.map (S ∪ A').restrict) (combine w)).toReal) -
        (((bernoulliBits n p).map (S ∪ A').restrict) (combine w)).toReal| ≤ 2 * δ := by
    rw [Cslib.Probability.PMF.dist_eq] at hdistSA'
    have hinj : Function.Injective combine := by
      intro w₁ w₂ heq
      funext ⟨i, hiA'⟩
      have hiS : i ∉ S := Finset.disjoint_left.mp hA'_disj hiA'
      have h := congrFun heq ⟨i, Finset.mem_union_right S hiA'⟩
      simpa [combine, hiS] using h
    have hle :
        ∑ w : A' → Bool, |(((T.map (S ∪ A').restrict) (combine w)).toReal) -
          (((bernoulliBits n p).map (S ∪ A').restrict) (combine w)).toReal| ≤
        ∑ u : (S ∪ A' : Finset (Fin n)) → Bool,
          |(((T.map (S ∪ A').restrict) u).toReal) -
           (((bernoulliBits n p).map (S ∪ A').restrict) u).toReal| := by
      rw [← Finset.sum_image (f := fun u : (S ∪ A' : Finset (Fin n)) → Bool =>
        |(((T.map (S ∪ A').restrict) u).toReal) -
         (((bernoulliBits n p).map (S ∪ A').restrict) u).toReal|)
        (g := combine) (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    linarith
  have hnum_bound :
      ∑ w : A' → Bool, |(((condDist S y T hpos).map A'.restrict) w).toReal -
        (((bernoulliBits n p).map A'.restrict) w).toReal| ≤ 4 * δ / probT := by
    calc ∑ w : A' → Bool, |(((condDist S y T hpos).map A'.restrict) w).toReal -
            (((bernoulliBits n p).map A'.restrict) w).toReal|
        = (∑ w : A' → Bool, |(((T.map (S ∪ A').restrict) (combine w)).toReal) -
            probT * (((bernoulliBits n p).map A'.restrict) w).toReal|) / probT := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hcond_eq w]
          have hdiv : (((T.map (S ∪ A').restrict) (combine w)).toReal) / probT -
              (((bernoulliBits n p).map A'.restrict) w).toReal =
              ((((T.map (S ∪ A').restrict) (combine w)).toReal) -
                probT * (((bernoulliBits n p).map A'.restrict) w).toReal) / probT := by
            field_simp [hpos.ne']
          rw [hdiv, abs_div, abs_of_pos hpos]
      _ ≤ (∑ w : A' → Bool, (|(((T.map (S ∪ A').restrict) (combine w)).toReal) -
            prob0 * (((bernoulliBits n p).map A'.restrict) w).toReal| +
            |prob0 - probT| * (((bernoulliBits n p).map A'.restrict) w).toReal)) / probT := by
          gcongr with w
          have htri := abs_add_le
            ((((T.map (S ∪ A').restrict) (combine w)).toReal) -
              prob0 * (((bernoulliBits n p).map A'.restrict) w).toReal)
            ((prob0 - probT) * (((bernoulliBits n p).map A'.restrict) w).toReal)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at htri
          convert htri using 2; ring
      _ ≤ (2 * δ + 2 * δ) / probT := by
          gcongr
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
          have h1 : ∑ w : A' → Bool, |(((T.map (S ∪ A').restrict) (combine w)).toReal) -
              prob0 * (((bernoulliBits n p).map A'.restrict) w).toReal| ≤ 2 * δ := by
            simpa only [← hber_comb] using hsum_comb
          have h2 : |prob0 - probT| ≤ 2 * δ := by rw [abs_sub_comm]; exact habs_y
          linarith
      _ = 4 * δ / probT := by ring
  calc (∑ w : A' → Bool, |(((condDist S y T hpos).map A'.restrict) w).toReal -
          (((bernoulliBits n p).map A'.restrict) w).toReal|) / 2
      ≤ (4 * δ / probT) / 2 := div_le_div_of_nonneg_right hnum_bound (by norm_num)
    _ = 2 * δ / probT := by ring
    _ ≤ 2 * δ / (p ^ S.card / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          hprobT_ge
    _ = 4 * δ / p ^ S.card := by ring

/-! ### Forbes–Kelley with spill -/

/-- Helper: partition a sum over `BitString n` by the restriction `S.restrict`. -/
private lemma sum_restrict_fiber {n : ℕ} (S : Finset (Fin n)) (F : BitString n → ℝ) :
    ∑ yS : S → Bool, ∑ x : BitString n with S.restrict x = yS, F x = ∑ x : BitString n, F x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (S.restrict x)]
  · simp
  · intro yS _ hy; simp [hy.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: expand `(((pmfRestrict P Q U).map f) y).toReal` as a triple expectation over
`(d, t, u)`. -/
private lemma pmfRestrict_map_apply_toReal {n : ℕ} {α : Type*} [DecidableEq α]
    (P Q : PMF (BitString n)) (f : BitString n → α) (y : α) :
    (((pmfRestrict P Q (uniformBits n)).map f) y).toReal =
      ∑ d : BitString n, (P d).toReal * ∑ t : BitString n, (Q t).toReal *
        ∑ u : BitString n, ((uniformBits n) u).toReal *
          (if y = f (restrictAssign d t u) then (1 : ℝ) else 0) := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
  have hpmf : ∀ x : BitString n, ((pmfRestrict P Q (uniformBits n)) x).toReal =
      ∑ d : BitString n, (P d).toReal * ∑ t : BitString n, (Q t).toReal *
        ∑ u : BitString n, if x = restrictAssign d t u then ((uniformBits n) u).toReal
          else 0 := by
    intro x
    simp only [pmfRestrict_eq_bind, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun d _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun t _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun u _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun t _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun u _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]))]
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun u _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    congr 1; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  trans ∑ x : BitString n,
      (if y = f x then ((pmfRestrict P Q (uniformBits n)) x).toReal else 0)
  · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  simp_rw [hpmf]
  trans ∑ x : BitString n, ∑ d : BitString n, ∑ t : BitString n, ∑ u : BitString n,
      if x = restrictAssign d t u ∧ y = f x then
        (P d).toReal * (Q t).toReal * ((uniformBits n) u).toReal
      else 0
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hgf : y = f x
    · simp only [hgf, ↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · simp only [hgf, ↓reduceIte, and_false]
      symm; refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun t _ =>
        Finset.sum_eq_zero fun u _ => rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (restrictAssign d t u)]
  · simp only [true_and]; split_ifs <;> ring
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dist_pmfRestrict_restrict_le {n K : ℕ} {γD : ℝ} (hγD : 0 ≤ γD)
    (S : Finset (Fin n)) {D T : PMF (BitString n)}
    (hD : IsKWiseSmallBias (K + S.card) γD D) :
    dist ((pmfRestrict D T (uniformBits n)).map S.restrict)
      ((uniformBits n).map S.restrict) ≤ (2 : ℝ) ^ S.card * γD := by
  let pD (dS : S → Bool) : ℝ := ∑ d : BitString n with S.restrict d = dS, (D d).toReal
  let pT (tS : S → Bool) : ℝ := ∑ t : BitString n with S.restrict t = tS, (T t).toReal
  have hpT_sum : ∑ tS : S → Bool, pT tS = 1 :=
    (sum_restrict_fiber S (fun t => (T t).toReal)).trans (Cslib.Probability.PMF.sum_toReal T)
  have hcard_S : (Fintype.card (S → Bool) : ℝ) = (2 : ℝ) ^ S.card := by simp [Fintype.card_bool]
  have hpD_diff : ∑ dS : S → Bool, |pD dS - ((2 : ℝ) ^ S.card)⁻¹| ≤ (2 : ℝ) ^ S.card * γD :=
    (Finset.sum_le_sum fun dS _ => abs_prob_restrict_sub_inv_pow_le hγD S hD dS).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S])
  have hU_S : ∀ v : S →
    Bool, (((uniformBits n).map S.restrict) v).toReal = ((2 : ℝ) ^ S.card)⁻¹ := by
    intro v
    have hU0 : IsKWiseSmallBias (0 + S.card) 0 (uniformBits n) := by
      intro A hAne _
      have h := Cslib.BitString.expect_chi (ι := Fin n) A
      have hne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hAne
      simp only [hne, ↓reduceIte] at h
      rw [Fintype.expect_eq_sum_div_card] at h
      have hcast : bias (uniformBits n) A =
          (∑ x : BitString n, chi ℝ A x) / (Fintype.card (BitString n) : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by
          simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, div_eq_inv_mul]
      rw [hcast, h, abs_zero]
    have h0 := abs_prob_restrict_sub_inv_pow_le le_rfl S hU0 v
    have hsub : (∑ x : BitString n with S.restrict x = v, ((uniformBits n) x).toReal) =
        ((2 : ℝ) ^ S.card)⁻¹ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      ← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by
      by_cases h : S.restrict x = v
      · simp [h]
      · have h' : v ≠ S.restrict x := fun he => h he.symm
        simp [h, h']
  have hR_S : ∀ v : S → Bool,
      (((pmfRestrict D T (uniformBits n)).map S.restrict) v).toReal =
      ∑ tS : S → Bool, pT tS * ∑ uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
        pD (fun i => xor (v i) (tS i && uS i)) := by
    intro v
    rw [pmfRestrict_map_apply_toReal D T S.restrict v]
    have hcond_iff : ∀ (d t u : BitString n),
        v = S.restrict (restrictAssign d t u) ↔
        S.restrict d = fun i => xor (v i) (S.restrict t i && S.restrict u i) := by
      intro d t u; rw [eq_comm]; constructor
      · intro h; funext i; have hi := congrFun h i
        simp only [Finset.restrict, restrictAssign_apply] at hi ⊢
        rw [← hi]; cases d i.1 <;> cases t i.1 <;> cases u i.1 <;> rfl
      · intro h; funext i; have hi := congrFun h i
        simp only [Finset.restrict, restrictAssign_apply] at hi ⊢
        rw [hi]; cases v i <;> cases t i.1 <;> cases u i.1 <;> rfl
    simp_rw [hcond_iff]
    trans ∑ t : BitString n, (T t).toReal * ∑ u : BitString n, ((uniformBits n) u).toReal *
        pD (fun i => xor (v i) (S.restrict t i && S.restrict u i))
    · trans ∑ d : BitString n, ∑ t : BitString n, ∑ u : BitString n,
          (T t).toReal * ((uniformBits n) u).toReal *
            (if S.restrict d = fun i => xor (v i) (S.restrict t i && S.restrict u i)
              then (D d).toReal else 0)
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    have hgrp : ∀ (P : PMF (BitString n)) (g : (S → Bool) → ℝ),
        ∑ x : BitString n, (P x).toReal * g (S.restrict x) =
        ∑ yS : S → Bool, (∑ x : BitString n with S.restrict x = yS, (P x).toReal) * g yS := by
      intro P g
      trans ∑ yS : S → Bool, ∑ x : BitString n with S.restrict x = yS, (P x).toReal * g yS
      · simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (S.restrict x)]
        · simp
        · intro yS _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun yS _ => by rw [← Finset.sum_mul]
    rw [hgrp T (fun tS => ∑ u : BitString n, ((uniformBits n) u).toReal *
      pD (fun i => xor (v i) (tS i && S.restrict u i)))]
    refine Finset.sum_congr rfl fun tS _ => ?_; congr 1
    rw [hgrp (uniformBits n) (fun uS => pD (fun i => xor (v i) (tS i && uS i)))]
    refine Finset.sum_congr rfl fun uS _ => ?_
    have hU_eq : (∑ u : BitString n with S.restrict u = uS, ((uniformBits n) u).toReal) =
        ((2 : ℝ) ^ S.card)⁻¹ := by
      rw [← hU_S uS, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by
        by_cases h : S.restrict u = uS
        · simp [h]
        · have h' : uS ≠ S.restrict u := fun he => h he.symm
          simp [h, h']
    rw [hU_eq]
  rw [Cslib.Probability.PMF.dist_eq]
  calc (∑ v : S → Bool, |(((pmfRestrict D T (uniformBits n)).map S.restrict) v).toReal -
          (((uniformBits n).map S.restrict) v).toReal|) / 2
      = (∑ v : S → Bool, |∑ tS : S → Bool, pT tS * ∑ uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
          (pD (fun i => xor (v i) (tS i && uS i)) - ((2 : ℝ) ^ S.card)⁻¹)|) / 2 := by
        congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        rw [hR_S v, hU_S v]
        have hconst_id : ((2 : ℝ) ^ S.card)⁻¹ =
            ∑ tS : S → Bool, pT tS * ∑ _uS : S → Bool,
              ((2 : ℝ) ^ S.card)⁻¹ * ((2 : ℝ) ^ S.card)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S,
            ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← Finset.sum_mul,
            hpT_sum, one_mul]
        congr 1; conv_lhs => arg 2; rw [hconst_id]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun tS _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun uS _ => by ring
    _ ≤ (∑ v : S → Bool, ∑ tS : S → Bool, pT tS * ∑ uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
          |pD (fun i => xor (v i) (tS i && uS i)) - ((2 : ℝ) ^ S.card)⁻¹|) / 2 := by
        gcongr with v
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun tS _ => ?_)
        have hpT_nn : 0 ≤ pT tS := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        rw [abs_mul, abs_of_nonneg hpT_nn]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hpT_nn
        refine Finset.sum_le_sum fun uS _ => ?_
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))]
    _ = (∑ tS : S → Bool, pT tS * ∑ uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
          ∑ dS : S → Bool, |pD dS - ((2 : ℝ) ^ S.card)⁻¹|) / 2 := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun tS _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun uS _ => ?_; rw [← Finset.mul_sum]; congr 1
        let eXor : (S → Bool) ≃ (S → Bool) :=
          { toFun := fun v i => xor (v i) (tS i && uS i)
            invFun := fun d i => xor (d i) (tS i && uS i)
            left_inv := fun v => by
              funext i; dsimp only; cases v i <;> cases tS i <;> cases uS i <;> rfl
            right_inv := fun d => by
              funext i; dsimp only; cases d i <;> cases tS i <;> cases uS i <;> rfl }
        exact Fintype.sum_equiv eXor _ _ fun _ => rfl
    _ ≤ (2 : ℝ) ^ S.card * γD := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul, ← Finset.sum_mul, hpT_sum, one_mul]
        have hnn : 0 ≤ (2 : ℝ) ^ S.card * γD := by positivity
        linarith [hpD_diff]

private lemma uniformBits_sum_filter_restrict {n : ℕ} (S : Finset (Fin n)) (f : BitString n → ℝ)
    (hf : ∀ x y : BitString n, (∀ i, i ∉ S → x i = y i) → f x = f y) (uS : S → Bool) :
    ∑ u : BitString n with S.restrict u = uS, ((uniformBits n) u).toReal * f u =
    ((2 : ℝ) ^ S.card)⁻¹ * ∑ u : BitString n, ((uniformBits n) u).toReal * f u := by
  let eSplit : BitString n ≃ (S → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
    { toFun := fun x => (S.restrict x, fun i => x i.1)
      invFun := fun pq i => if hi : i ∈ S then pq.1 ⟨i, hi⟩ else pq.2 ⟨i, hi⟩
      left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩; simp [hi] }
  have hcard_S : (Fintype.card (S → Bool) : ℝ) = (2 : ℝ) ^ S.card := by simp [Fintype.card_bool]
  have hconst_u : ∀ x : BitString n, ((uniformBits n) x).toReal = ((2 : ℝ) ^ n)⁻¹ := fun x => by
    simp [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply]
  have hLHS : ∑ u : BitString n with S.restrict u = uS, ((uniformBits n) u).toReal * f u =
      ((2 : ℝ) ^ n)⁻¹ * ∑ b : ({i : Fin n // i ∉ S} → Bool), f (eSplit.symm (uS, b)) := by
    rw [Finset.sum_filter]
    trans ∑ p : (S → Bool) × ({i : Fin n // i ∉ S} → Bool),
        if p.1 = uS then ((2 : ℝ) ^ n)⁻¹ * f (eSplit.symm p) else 0
    · refine (Fintype.sum_equiv eSplit.symm _ _ fun p => ?_).symm
      have hrest : S.restrict (eSplit.symm p) = p.1 := by
        funext ⟨i, hi⟩; simp [eSplit, Finset.restrict, hi]
      rw [hrest, hconst_u]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single uS]
    · simp [Finset.mul_sum]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS : ∑ u : BitString n, ((uniformBits n) u).toReal * f u =
      (2 : ℝ) ^ S.card *
        (((2 : ℝ) ^ n)⁻¹ * ∑ b : ({i : Fin n // i ∉ S} → Bool), f (eSplit.symm (uS, b))) := by
    trans ∑ p : (S → Bool) × ({i : Fin n // i ∉ S} → Bool), ((2 : ℝ) ^ n)⁻¹ * f (eSplit.symm p)
    · refine (Fintype.sum_equiv eSplit.symm _ _ fun p => ?_).symm; rw [hconst_u]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : S → Bool,
        ∑ b : {i : Fin n // i ∉ S} → Bool, ((2 : ℝ) ^ n)⁻¹ * f (eSplit.symm (a, b)) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ b : {i : Fin n // i ∉ S} → Bool, f (eSplit.symm (uS, b)) := by
      intro a; rw [← Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun b _ => hf _ _ fun i hi => by simp [eSplit, hi]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S]
  rw [hLHS, hRHS, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Forbes–Kelley Lemma 7.2 for `(ℓ, w, q)`-block products with spill**:
lifts `forbes_kelley_block_product` to arbitrary spill `q` by conditioning `(D, T)` on `B.spill`.
When `2 ^ q * γD ≤ 1 / 4` and `4 * δT ≤ p ^ q`, the statistical distance
`dist ((pmfRestrict D T (uniformBits n)).map B.eval) ((uniformBits n).map B.eval)` is at most
`2 ^ q * γD + m * (2 m (2^(q+1) γD) (2 C)^k + ℓ * ((1 - p)^(k/2) + 4 m² 2^w C^k √(2^(q+1) γD +
  4 δT / p^q)))`. -/
theorem forbes_kelley_block_product_with_spill {n ℓ w q : ℕ} {G : Type*} [Group G] [Fintype G]
    (B : BlockProduct n ℓ w q G) (k : ℕ) {p γD δT : ℝ}
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hγD : 0 ≤ γD) (hδT : 0 ≤ δT)
    (hγ_small : (2 : ℝ) ^ q * γD ≤ 1 / 4) (hδ_small : 4 * δT ≤ p ^ q)
    {D T : PMF (BitString n)}
    (hD : IsKWiseSmallBias (2 * (k + w) + q) γD D)
    (hT : IsAlmostKWiseBernoulli (2 * (k + w) + q) p δT T) :
    let m : ℝ := (Fintype.card G : ℝ)
    let C : ℝ := 2 * m ^ 2 * (max 1 w : ℝ)
    dist ((pmfRestrict D T (uniformBits n)).map B.eval) ((uniformBits n).map B.eval) ≤
      (2 : ℝ) ^ q * γD +
        m * (2 * m * ((2 : ℝ) ^ (q + 1) * γD) * (2 * C) ^ k +
          (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
            4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k *
              Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q))) := by
  intro m C
  classical
  set S : Finset (Fin n) := B.spill
  have hSq : S.card ≤ q := B.card_spill
  have hp1 : p ≤ 1 := hp_half.trans (by norm_num)
  have h2S_le : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hSq
  have hpS_ge : p ^ q ≤ p ^ S.card := pow_le_pow_of_le_one hp0.le hp1 hSq
  have hD_sub : IsKWiseSmallBias (2 * (k + w) + S.card) γD D := fun A hAne hAc =>
    hD A hAne (hAc.trans (by omega))
  have hT_sub : IsAlmostKWiseBernoulli (2 * (k + w) + S.card) p δT T := fun A hAc =>
    hT A (hAc.trans (by omega))
  have hγ_S : (2 : ℝ) ^ S.card * γD ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right h2S_le hγD).trans hγ_small
  have hδ_S : 4 * δT ≤ p ^ S.card := hδ_small.trans hpS_ge
  have hcard_S : (Fintype.card (S → Bool) : ℝ) = (2 : ℝ) ^ S.card := by simp [Fintype.card_bool]
  -- Case split on `ℓ = 0` vs `ℓ ≥ 1`.
  by_cases hℓ0 : ℓ = 0
  · have hBeval0 : B.eval = B.spillPrefix ∘ S.restrict := funext fun x => by
      subst hℓ0; simp [BlockProduct.eval_eq_prod, S]
    have hFK_nn : 0 ≤ m * (2 * m * ((2 : ℝ) ^ (q + 1) * γD) * (2 * C) ^ k +
        (ℓ : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k *
            Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q))) := by
      have h1p : 0 ≤ 1 - p := by linarith
      have hC_nn : 0 ≤ C := by dsimp [C, m]; positivity
      positivity
    have hcomp_dist :
        dist ((pmfRestrict D T (uniformBits n)).map B.eval) ((uniformBits n).map B.eval) ≤
        dist ((pmfRestrict D T (uniformBits n)).map S.restrict)
          ((uniformBits n).map S.restrict) := by
      rw [hBeval0, ← PMF.map_comp, ← PMF.map_comp]
      exact Cslib.Probability.PMF.dist_map_le _ _ B.spillPrefix
    calc dist ((pmfRestrict D T (uniformBits n)).map B.eval) ((uniformBits n).map B.eval)
        ≤ (2 : ℝ) ^ S.card * γD := hcomp_dist.trans (dist_pmfRestrict_restrict_le hγD S hD_sub)
      _ ≤ (2 : ℝ) ^ q * γD := mul_le_mul_of_nonneg_right h2S_le hγD
      _ ≤ _ := le_add_of_nonneg_right hFK_nn
  · -- Main case `ℓ ≥ 1`: condition on `(dS, tS, uS)` on `S = B.spill`!
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ0
    let pD (dS : S → Bool) : ℝ := ∑ d : BitString n with S.restrict d = dS, (D d).toReal
    let pT (tS : S → Bool) : ℝ := ∑ t : BitString n with S.restrict t = tS, (T t).toReal
    have hpD_sum : ∑ dS : S → Bool, pD dS = 1 :=
      (sum_restrict_fiber S (fun d => (D d).toReal)).trans (Cslib.Probability.PMF.sum_toReal D)
    have hpT_sum : ∑ tS : S → Bool, pT tS = 1 :=
      (sum_restrict_fiber S (fun t => (T t).toReal)).trans (Cslib.Probability.PMF.sum_toReal T)
    have hpD_diff : ∑ dS : S → Bool, |pD dS - ((2 : ℝ) ^ S.card)⁻¹| ≤ (2 : ℝ) ^ S.card * γD :=
      (Finset.sum_le_sum fun dS _ => abs_prob_restrict_sub_inv_pow_le hγD S hD_sub dS).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S])
    let Bv (vS : S → Bool) : BlockProduct n (ℓ' + 1) w 0 G :=
      { blocks := B.blocks
        card_blocks := B.card_blocks
        pairwise_disjoint := B.pairwise_disjoint
        spill := ∅
        card_spill := by simp
        disjoint_spill := fun _ => Finset.disjoint_empty_left _
        spillPrefix := fun _ => 1
        spillAfter := fun _ _ => 1
        blockFn := fun i a =>
          (if i.1 = 0 then B.spillPrefix vS else 1) * B.blockFn i a * B.spillAfter i vS }
    have hBv_const : ∀ (vS : S → Bool) (a : (∅ : Finset (Fin n)) → Bool),
        (Bv vS).spillPrefix a = 1 ∧ ∀ i, (Bv vS).spillAfter i a = 1 :=
      fun _ _ => ⟨rfl, fun _ => rfl⟩
    have hBv_eval : ∀ (vS : S → Bool) (x : BitString n),
        S.restrict x = vS → (Bv vS).eval x = B.eval x := by
      intro vS x hxS; simp only [BlockProduct.eval_eq_prod]; rw [show B.spill.restrict x =
        vS from hxS]
      simp only [Bv, one_mul, mul_one, List.finRange_succ, List.map_cons, List.prod_cons,
        Fin.val_zero, ↓reduceIte, List.map_map, Function.comp_def, Fin.val_succ,
        Nat.succ_ne_zero, mul_assoc]
    have hBv_indep : ∀ (vS : S → Bool) (x y : BitString n),
        (∀ i : Fin n, i ∉ S → x i = y i) → (Bv vS).eval x = (Bv vS).eval y := by
      intro vS x y hxy; simp only [BlockProduct.eval_eq_prod]; simp only [Bv, one_mul, mul_one]
      congr 1; refine List.map_congr_left fun j _ => ?_; congr 2; congr 1
      funext ⟨i, hi⟩; exact hxy i (Finset.disjoint_left.mp (B.disjoint_spill j).symm hi)
    have hD_cond : ∀ dS : S → Bool, ∃ hpos : 0 < pD dS,
        IsKWiseSmallBias (2 * (k + w)) ((2 : ℝ) ^ (S.card + 1) * γD)
          (condResample S dS D (uniformBits n) hpos) := fun dS =>
      isKWiseSmallBias_condResample hγD S hD_sub hγ_S dS
    choose hD_pos hD_bias using hD_cond
    have hT_cond : ∀ tS : S → Bool, ∃ hpos : 0 < pT tS,
        IsAlmostKWiseBernoulli (2 * (k + w)) p (4 * δT / p ^ S.card)
          (condResample S tS T (bernoulliBits n p) hpos) := fun tS =>
      isAlmostKWiseBernoulli_condResample hp0 hp_half hδT S hT_sub hδ_S tS
    choose hT_pos hT_ber using hT_cond
    let D' (dS : S → Bool) : PMF (BitString n) := condResample S dS D (uniformBits n) (hD_pos dS)
    let T' (tS : S → Bool) : PMF (BitString n) :=
      condResample S tS T (bernoulliBits n p) (hT_pos tS)
    let combineV (dS tS uS : S → Bool) : S → Bool := fun i => xor (dS i) (tS i && uS i)
    let εFK : ℝ :=
      m * (2 * m * ((2 : ℝ) ^ (q + 1) * γD) * (2 * C) ^ k +
        ((ℓ' + 1 : ℕ) : ℝ) * ((1 - p) ^ ((k : ℝ) / 2) +
          4 * m ^ 2 * (2 : ℝ) ^ w * C ^ k *
            Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q)))
    have hFK_each : ∀ dS tS uS : S → Bool,
        dist ((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map (Bv (combineV dS tS uS)).eval)
          ((uniformBits n).map (Bv (combineV dS tS uS)).eval) ≤ εFK := by
      intro dS tS uS
      have hraw := forbes_kelley_block_product (Bv (combineV dS tS uS)) (hBv_const _) k
        hp0.le hp1 (by positivity) (by positivity) (hD_bias dS) (hT_ber tS)
      have h2_mono : (2 : ℝ) ^ (S.card + 1) * γD ≤ (2 : ℝ) ^ (q + 1) * γD :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hγD
      have h4_mono : 4 * δT / p ^ S.card ≤ 4 * δT / p ^ q :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hp0 q) hpS_ge
      have hsqrt_mono :
          Real.sqrt ((2 : ℝ) ^ (S.card + 1) * γD + 4 * δT / p ^ S.card) ≤
          Real.sqrt ((2 : ℝ) ^ (q + 1) * γD + 4 * δT / p ^ q) :=
        Real.sqrt_le_sqrt (add_le_add h2_mono h4_mono)
      have hm_nn : 0 ≤ m := Nat.cast_nonneg _
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      refine hraw.trans ?_; dsimp only [εFK]; gcongr
    have hdecomp_R : ∀ g : G,
        (((pmfRestrict D T (uniformBits n)).map B.eval) g).toReal =
        ∑ dS : S → Bool, ∑ tS : S → Bool, ∑ uS : S → Bool,
          pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
            (((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
              (Bv (combineV dS tS uS)).eval) g).toReal := by
      intro g
      have hmul_aux : ∀ (a b c dVal : ℝ) (gT hU : BitString n → ℝ),
          a * b * c * (dVal * ∑ t : BitString n, gT t * hU t) =
          (a * dVal) * ∑ t : BitString n, (b * gT t) * (c * hU t) := by
        intro a b c dVal gT hU
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hcond_term : ∀ dS tS uS : S → Bool,
          pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
            (((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
              (Bv (combineV dS tS uS)).eval) g).toReal =
          ∑ d : BitString n with S.restrict d = dS, (D d).toReal *
            ∑ t : BitString n with S.restrict t = tS, (T t).toReal *
              ∑ u : BitString n with S.restrict u = uS, ((uniformBits n) u).toReal *
                (if g = B.eval (restrictAssign d t u) then (1 : ℝ) else 0) := by
        intro dS tS uS
        rw [pmfRestrict_map_apply_toReal (D' dS) (T' tS) (Bv (combineV dS tS uS)).eval g]
        have hstep1 :
            ∑ d : BitString n, ((D' dS) d).toReal * ∑ t : BitString n, ((T' tS) t).toReal *
              ∑ u : BitString n, ((uniformBits n) u).toReal *
                (if g = (Bv (combineV dS tS uS)).eval (restrictAssign d t u) then (1 : ℝ) else 0) =
            ∑ d : BitString n, ((condDist S dS D (hD_pos dS)) d).toReal *
              ∑ t : BitString n, ((condDist S tS T (hT_pos tS)) t).toReal *
                ∑ u : BitString n, ((uniformBits n) u).toReal *
                  (if g = (Bv (combineV dS tS uS)).eval (restrictAssign d t u)
                    then (1 : ℝ) else 0) := by
          rw [expect_condResample S dS D (uniformBits n) (hD_pos dS)]
          refine Finset.sum_congr rfl fun d _ => ?_; congr 1
          have hrD : ∀ rD : BitString n,
              ∑ t : BitString n, ((T' tS) t).toReal *
                ∑ u : BitString n, ((uniformBits n) u).toReal *
                  (if g = (Bv (combineV dS tS uS)).eval
                    (restrictAssign (fun i => if i ∈ S then rD i else d i) t u)
                    then (1 : ℝ) else 0) =
              ∑ t : BitString n, ((condDist S tS T (hT_pos tS)) t).toReal *
                ∑ u : BitString n, ((uniformBits n) u).toReal *
                  (if g = (Bv (combineV dS tS uS)).eval (restrictAssign d t u)
                    then (1 : ℝ) else 0) := by
            intro rD
            rw [expect_condResample S tS T (bernoulliBits n p) (hT_pos tS)]
            refine Finset.sum_congr rfl fun t _ => ?_; congr 1
            have hrT : ∀ rT : BitString n,
                ∑ u : BitString n, ((uniformBits n) u).toReal *
                  (if g = (Bv (combineV dS tS uS)).eval
                    (restrictAssign (fun i => if i ∈ S then rD i else d i)
                      (fun i => if i ∈ S then rT i else t i) u)
                    then (1 : ℝ) else 0) =
                ∑ u : BitString n, ((uniformBits n) u).toReal *
                  (if g = (Bv (combineV dS tS uS)).eval (restrictAssign d t u)
                    then (1 : ℝ) else 0) := fun rT =>
              Finset.sum_congr rfl fun u _ => by
                have heq : (Bv (combineV dS tS uS)).eval
                    (restrictAssign (fun i => if i ∈ S then rD i else d i)
                      (fun i => if i ∈ S then rT i else t i) u) =
                    (Bv (combineV dS tS uS)).eval (restrictAssign d t u) :=
                  hBv_indep _ _ _ fun i hi => by
                    simp [restrictAssign_apply, hi]
                rw [heq]
            simp_rw [hrT, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          simp_rw [hrD, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [hstep1]
        have hD_cancel : ∀ d : BitString n,
            pD dS * ((condDist S dS D (hD_pos dS)) d).toReal =
              if S.restrict d = dS then (D d).toReal else 0 := fun d => by
          rw [condDist_apply_toReal]; split_ifs
          · exact mul_div_cancel₀ _ (hD_pos dS).ne'
          · simp
        have hT_cancel : ∀ t : BitString n,
            pT tS * ((condDist S tS T (hT_pos tS)) t).toReal =
              if S.restrict t = tS then (T t).toReal else 0 := fun t => by
          rw [condDist_apply_toReal]; split_ifs
          · exact mul_div_cancel₀ _ (hT_pos tS).ne'
          · simp
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hmul_aux (pD dS) (pT tS) ((2 : ℝ) ^ S.card)⁻¹, hD_cancel d]
        split_ifs with hd
        · congr 1; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hT_cancel t]; split_ifs with ht
          · congr 1
            rw [← uniformBits_sum_filter_restrict S
              (fun u => if g = (Bv (combineV dS tS uS)).eval (restrictAssign d t u)
                then (1 : ℝ) else 0)
              (fun u₁ u₂ hu => by
                have heq : (Bv (combineV dS tS uS)).eval (restrictAssign d t u₁) =
                    (Bv (combineV dS tS uS)).eval (restrictAssign d t u₂) :=
                  hBv_indep _ _ _ fun i hi => by
                    simp [restrictAssign_apply, hu i hi]
                rw [heq])
              uS]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' : S.restrict u = uS := (Finset.mem_filter.mp hu).2
            have hrest : S.restrict (restrictAssign d t u) = combineV dS tS uS := by
              funext ⟨i, hi⟩
              have hd_i := congrFun hd ⟨i, hi⟩; have ht_i := congrFun ht ⟨i, hi⟩
              have hu_i := congrFun hu' ⟨i, hi⟩
              simp only [Finset.restrict, restrictAssign_apply, combineV]
                at hd_i ht_i hu_i ⊢
              rw [hd_i, ht_i, hu_i]
            rw [hBv_eval _ _ hrest]
          · simp
        · simp
      simp_rw [hcond_term]; rw [pmfRestrict_map_apply_toReal D T B.eval g]; symm
      have hcol_u : ∀ dS tS : S → Bool,
          ∑ uS : S → Bool, ∑ d : BitString n with S.restrict d = dS, (D d).toReal *
            ∑ t : BitString n with S.restrict t = tS, (T t).toReal *
              ∑ u : BitString n with S.restrict u = uS, ((uniformBits n) u).toReal *
                (if g = B.eval (restrictAssign d t u) then (1 : ℝ) else 0) =
          ∑ d : BitString n with S.restrict d = dS, (D d).toReal *
            ∑ t : BitString n with S.restrict t = tS, (T t).toReal *
              ∑ u : BitString n, ((uniformBits n) u).toReal *
                (if g = B.eval (restrictAssign d t u) then (1 : ℝ) else 0) := by
        intro dS tS; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun t _ => ?_; rw [← Finset.mul_sum, sum_restrict_fiber S]
      simp_rw [hcol_u]
      have hcol_t : ∀ dS : S → Bool,
          ∑ tS : S → Bool, ∑ d : BitString n with S.restrict d = dS, (D d).toReal *
            ∑ t : BitString n with S.restrict t = tS, (T t).toReal *
              ∑ u : BitString n, ((uniformBits n) u).toReal *
                (if g = B.eval (restrictAssign d t u) then (1 : ℝ) else 0) =
          ∑ d : BitString n with S.restrict d = dS, (D d).toReal *
            ∑ t : BitString n, (T t).toReal *
              ∑ u : BitString n, ((uniformBits n) u).toReal *
                (if g = B.eval (restrictAssign d t u) then (1 : ℝ) else 0) := by
        intro dS; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, sum_restrict_fiber S]
      simp_rw [hcol_t]; exact sum_restrict_fiber S _
    have hdecomp_U : ∀ g : G,
        (((uniformBits n).map B.eval) g).toReal =
        ∑ dS : S → Bool, ∑ tS : S → Bool, ∑ uS : S → Bool,
          ((2 : ℝ) ^ S.card)⁻¹ * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
            (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal := by
      intro g
      have hU_vS : (((uniformBits n).map B.eval) g).toReal =
          ∑ vS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            (((uniformBits n).map (Bv vS).eval) g).toReal := by
        have hmap_f : ∀ (f : BitString n → G),
            (((uniformBits n).map f) g).toReal =
            ∑ x : BitString n, ((uniformBits n) x).toReal * (if g = f x then (1 : ℝ) else 0) := by
          intro f
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [hmap_f B.eval, ← sum_restrict_fiber S]
        refine Finset.sum_congr rfl fun vS _ => ?_
        rw [hmap_f (Bv vS).eval, ← uniformBits_sum_filter_restrict S
          (fun x => if g = (Bv vS).eval x then (1 : ℝ) else 0)
          (fun x y hxy => by rw [hBv_indep vS x y hxy]) vS]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hBv_eval vS x (Finset.mem_filter.mp hx).2]
      rw [hU_vS]; symm
      have hswap_aux : ∀ (c : ℝ) (f : (S → Bool) → (S → Bool) → ℝ),
          ∑ dS : S → Bool, ∑ uS : S → Bool,
            ((2 : ℝ) ^ S.card)⁻¹ * c * ((2 : ℝ) ^ S.card)⁻¹ * f dS uS =
          c * ∑ uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            ∑ dS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ * f dS uS := by
        intro c f
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun uS _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun dS _ => by ring
      trans ∑ tS : S → Bool, pT tS * ∑ uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
          ∑ dS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun tS _ => hswap_aux (pT tS) (fun dS uS => _)
      have hreidx : ∀ tS uS : S → Bool,
          ∑ dS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal =
          ∑ vS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            (((uniformBits n).map (Bv vS).eval) g).toReal := by
        intro tS uS
        let eXor : (S → Bool) ≃ (S → Bool) :=
          { toFun := fun dS => combineV dS tS uS
            invFun := fun vS => combineV vS tS uS
            left_inv := fun dS => by
              funext i; dsimp only [combineV]; cases dS i <;> cases tS i <;> cases uS i <;> rfl
            right_inv := fun vS => by
              funext i; dsimp only [combineV]; cases vS i <;> cases tS i <;> cases uS i <;> rfl }
        exact Fintype.sum_equiv eXor _ _ fun _ => rfl
      simp_rw [hreidx]
      have hinner_u :
          ∑ _uS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            ∑ vS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
              (((uniformBits n).map (Bv vS).eval) g).toReal =
          ∑ vS : S → Bool, ((2 : ℝ) ^ S.card)⁻¹ *
            (((uniformBits n).map (Bv vS).eval) g).toReal := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
      simp_rw [hinner_u]
      rw [← Finset.sum_mul, hpT_sum, one_mul]
    -- Final triangle inequality!
    rw [Cslib.Probability.PMF.dist_eq]
    have hpD_nn : ∀ dS : S → Bool, 0 ≤ pD dS := fun _ =>
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hpT_nn : ∀ tS : S → Bool, 0 ≤ pT tS := fun _ =>
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ S.card)⁻¹ := by positivity
    calc (∑ g : G, |(((pmfRestrict D T (uniformBits n)).map B.eval) g).toReal -
            (((uniformBits n).map B.eval) g).toReal|) / 2
        ≤ (∑ g : G, ∑ dS : S → Bool, ∑ tS : S → Bool, ∑ uS : S → Bool,
            (pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              |(((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
                  (Bv (combineV dS tS uS)).eval) g).toReal -
                (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal| +
             |pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal)) / 2 := by
          gcongr with g
          rw [hdecomp_R g, hdecomp_U g, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun dS _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun tS _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun uS _ => ?_)
          have htri := abs_add_le
            (pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              ((((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
                  (Bv (combineV dS tS uS)).eval) g).toReal -
                (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal))
            ((pD dS - ((2 : ℝ) ^ S.card)⁻¹) * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal)
          have h1 : |pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              ((((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
                  (Bv (combineV dS tS uS)).eval) g).toReal -
                (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal)| =
              pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              |(((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
                  (Bv (combineV dS tS uS)).eval) g).toReal -
                (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (hpD_nn dS) (hpT_nn tS)) hinv_nn)]
          have h2 : |(pD dS - ((2 : ℝ) ^ S.card)⁻¹) * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal| =
              |pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hpT_nn tS),
              abs_of_nonneg hinv_nn, abs_of_nonneg ENNReal.toReal_nonneg]
          rw [h1, h2] at htri; convert htri using 2; ring
      _ = (∑ dS : S → Bool, ∑ tS : S → Bool, ∑ uS : S → Bool,
            pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
              dist ((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
                  (Bv (combineV dS tS uS)).eval)
                ((uniformBits n).map (Bv (combineV dS tS uS)).eval)) +
          (∑ dS : S → Bool, |pD dS - ((2 : ℝ) ^ S.card)⁻¹|) / 2 := by
          simp_rw [Finset.sum_add_distrib, add_div]; congr 1
          · rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun dS _ => ?_
            rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun tS _ => ?_
            rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun uS _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]
          · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun dS _ => ?_
            rw [Finset.sum_comm]
            trans ∑ tS : S → Bool, ∑ uS : S → Bool,
                |pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
                  ∑ g : G, (((uniformBits n).map (Bv (combineV dS tS uS)).eval) g).toReal
            · refine Finset.sum_congr rfl fun tS _ => ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun uS _ => by rw [← Finset.mul_sum]
            simp_rw [Cslib.Probability.PMF.sum_toReal, mul_one,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S]
            have hcancel : ∀ tS : S → Bool,
                (2 : ℝ) ^ S.card * (|pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS *
                  ((2 : ℝ) ^ S.card)⁻¹) = |pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS := fun tS => by
              calc (2 : ℝ) ^ S.card * (|pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS *
                      ((2 : ℝ) ^ S.card)⁻¹)
                  = ((2 : ℝ) ^ S.card * ((2 : ℝ) ^ S.card)⁻¹) *
                      (|pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS) := by ring
                _ = |pD dS - ((2 : ℝ) ^ S.card)⁻¹| * pT tS := by
                    rw [mul_inv_cancel₀ (by positivity), one_mul]
            simp_rw [hcancel, ← Finset.mul_sum, hpT_sum, mul_one]
      _ ≤ εFK + ((2 : ℝ) ^ S.card * γD) / 2 := by
          refine add_le_add ?_ (div_le_div_of_nonneg_right hpD_diff (by norm_num))
          have hw_sum : ∑ dS : S → Bool, ∑ tS : S → Bool, ∑ _uS : S → Bool,
              pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ = 1 := by
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S]
            have h1 : ∀ dS tS : S → Bool,
                (2 : ℝ) ^ S.card * (pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹) = pD dS * pT tS := by
              intro dS tS
              calc (2 : ℝ) ^ S.card * (pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹)
                  = ((2 : ℝ) ^ S.card * ((2 : ℝ) ^ S.card)⁻¹) * (pD dS * pT tS) := by ring
                _ = pD dS * pT tS := by rw [mul_inv_cancel₀ (by positivity), one_mul]
            simp_rw [h1, ← Finset.mul_sum, hpT_sum, mul_one, hpD_sum]
          calc ∑ dS : S → Bool, ∑ tS : S → Bool, ∑ uS : S → Bool,
                pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ *
                  dist ((pmfRestrict (D' dS) (T' tS) (uniformBits n)).map
                      (Bv (combineV dS tS uS)).eval)
                    ((uniformBits n).map (Bv (combineV dS tS uS)).eval)
              ≤ ∑ dS : S → Bool, ∑ tS : S → Bool, ∑ _uS : S → Bool,
                  pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹ * εFK :=
                Finset.sum_le_sum fun dS _ => Finset.sum_le_sum fun tS _ =>
                  Finset.sum_le_sum fun uS _ =>
                    mul_le_mul_of_nonneg_left (hFK_each dS tS uS)
                      (mul_nonneg (mul_nonneg (hpD_nn dS) (hpT_nn tS)) hinv_nn)
            _ = (∑ dS : S → Bool, ∑ tS : S → Bool, ∑ _uS : S → Bool,
                  pD dS * pT tS * ((2 : ℝ) ^ S.card)⁻¹) * εFK := by simp_rw [← Finset.sum_mul]
            _ = εFK := by rw [hw_sum, one_mul]
      _ ≤ (2 : ℝ) ^ q * γD + εFK := by
          have h1 : (2 : ℝ) ^ S.card * γD ≤ (2 : ℝ) ^ q * γD :=
            mul_le_mul_of_nonneg_right h2S_le hγD
          have hnn : 0 ≤ (2 : ℝ) ^ S.card * γD := by positivity
          linarith

end Papers.arxiv_2506_01832

