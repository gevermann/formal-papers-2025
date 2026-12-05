module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.KnapsackWord
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Row Rank of the Word-Knapsack Matrix (Lemma 22)

Formalizes Lemma 22 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025,
doi:10.4230/LIPIcs.ICALP.2025.22) in both characteristic `0` and positive characteristic.

## Main results

* `coeff_top_linearInversePoly_ne_zero_charZero`: exact finite-difference identity in
  characteristic `0` showing the multilinear inverse of `∑ xᵢ - β` has full degree.
* `lemma_22_rank_lower_bound_core`: unified full row rank and relative-rank lower bound for
  `M_w(f) = relMatrix Sigma.fst (wordPos w) (wordNeg w) f`.
* `lemma_22_rank_lower_bound_charZero`: characteristic-`0` specialization
  (Lemma 22 / [14, Lemma 6]).
* `lemma_22_rank_lower_bound_posChar`: positive-characteristic specialization using Lemma 23.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Lemma 22: Full Row Rank of `M_w(f)` (Weighted Positive-Char and Characteristic 0) -/

/-- Exact finite-difference identity in characteristic 0:
`∑_{k=0}^n C(n, k) * (-1)^(n - k) * (k - β)⁻¹ = (-1)^n * n! / ∏_{k=0}^n (k - β)`. -/
private theorem sum_choose_neg_one_inv_eq {F : Type*} [Field F] (n : ℕ) :
    ∀ β : F, (∀ k ≤ n, (k : F) ≠ β) →
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - β)⁻¹ =
      (-1 : F) ^ n * (n.factorial : F) / ∏ k ∈ Finset.range (n + 1), ((k : F) - β) := by
  induction n with
  | zero =>
    intro β _
    simp [div_eq_mul_inv]
  | succ n ih =>
    intro β hβ
    have hβ0 : ∀ k ≤ n, (k : F) ≠ β := fun k hk => hβ k (by omega)
    have hβ1 : ∀ k ≤ n, (k : F) ≠ β - 1 := fun k hk hEq => by
      have h1 : ((k + 1 : ℕ) : F) = β := by push_cast; linear_combination hEq
      exact hβ (k + 1) (by omega) h1
    have ih0 := ih β hβ0
    have ih1 := ih (β - 1) hβ1
    -- Split `range (n + 2)` via Pascal's identity `C(n+1, k) = C(n, k) + C(n, k-1)`.
    have hsplit : ∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : F) * (-1 : F) ^ (n + 1 - k) * ((k : F) - β)⁻¹ =
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - (β - 1))⁻¹) -
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - β)⁻¹) := by
      rw [Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : F) * (-1 : F) ^ (n + 1 - (k + 1)) *
            (((k + 1 : ℕ) : F) - β)⁻¹ =
          (∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - (β - 1))⁻¹) +
          (∑ k ∈ Finset.range (n + 1),
            (Nat.choose n (k + 1) : F) * (-1 : F) ^ (n - k) * (((k + 1 : ℕ) : F) - β)⁻¹) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
        have hk1 : (((k + 1 : ℕ) : F) - β) = ((k : F) - (β - 1)) := by push_cast; ring
        rw [hk1]
        ring
      rw [hmid]
      -- Combine the second sum with the `k = 0` term!
      have hsec : (∑ k ∈ Finset.range (n + 1),
            (Nat.choose n (k + 1) : F) * (-1 : F) ^ (n - k) * (((k + 1 : ℕ) : F) - β)⁻¹) +
          (Nat.choose (n + 1) 0 : F) * (-1 : F) ^ (n + 1 - 0) * ((0 : F) - β)⁻¹ =
          -(∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - β)⁻¹) := by
        rw [Finset.sum_range_succ' (f := fun k =>
          (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - β)⁻¹),
          Finset.sum_range_succ (f := fun k =>
            (Nat.choose n (k + 1) : F) * (-1 : F) ^ (n - k) * (((k + 1 : ℕ) : F) - β)⁻¹)]
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, zero_mul,
          add_zero, neg_add, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k < n := Finset.mem_range.1 hk
          have hpow : (-1 : F) ^ (n - k) = -((-1 : F) ^ (n - (k + 1))) := by
            have : n - k = (n - (k + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [hpow]; ring
        · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ]
          ring
      linear_combination hsec
    rw [hsplit, ih1, ih0]
    have hprod_ne : ∀ k ∈ Finset.range (n + 2), ((k : F) - β) ≠ 0 := fun k hk =>
      sub_ne_zero.2 (hβ k (by have := Finset.mem_range.1 hk; omega))
    have hP0_ne : (∏ k ∈ Finset.range (n + 1), ((k : F) - β)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k hk => hprod_ne k (Finset.mem_range.2 (by
        have := Finset.mem_range.1 hk; omega))
    have hP1_eq : (∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) =
        ∏ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : F) - β) :=
      Finset.prod_congr rfl fun k _ => by push_cast; ring
    have hP_full_lo : (∏ k ∈ Finset.range (n + 2), ((k : F) - β)) =
        ((0 : F) - β) * ∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1)) := by
      rw [hP1_eq, Finset.prod_range_succ', mul_comm]; simp
    have hP_full_hi : (∏ k ∈ Finset.range (n + 2), ((k : F) - β)) =
        (∏ k ∈ Finset.range (n + 1), ((k : F) - β)) * (((n + 1 : ℕ) : F) - β) :=
      Finset.prod_range_succ _ _
    have hP1_ne : (∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) ≠ 0 := by
      rw [hP1_eq]
      exact Finset.prod_ne_zero_iff.2 fun k hk => hprod_ne (k + 1) (Finset.mem_range.2 (by
        have := Finset.mem_range.1 hk; omega))
    have hPfull_ne : (∏ k ∈ Finset.range (n + 2), ((k : F) - β)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 hprod_ne
    rw [div_sub_div _ _ hP1_ne hP0_ne, eq_div_iff hPfull_ne, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hP1_ne hP0_ne)]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hnum : (((0 : F) - β) - (((n + 1 : ℕ) : F) - β)) = -((n + 1 : ℕ) : F) := by ring
    calc ((-1 : F) ^ n * (n.factorial : F) * ∏ k ∈ Finset.range (n + 1), ((k : F) - β) -
            (∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) *
              ((-1 : F) ^ n * (n.factorial : F))) *
          ∏ k ∈ Finset.range (n + 2), ((k : F) - β)
        = (-1 : F) ^ n * (n.factorial : F) *
            ((∏ k ∈ Finset.range (n + 1), ((k : F) - β)) *
              (((0 : F) - β) * ∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) -
             (∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) *
              ((∏ k ∈ Finset.range (n + 1), ((k : F) - β)) * (((n + 1 : ℕ) : F) - β))) := by
          rw [sub_mul, ← hP_full_lo, ← hP_full_hi]; ring
      _ = (-1 : F) ^ n * (n.factorial : F) * (((0 : F) - β) - (((n + 1 : ℕ) : F) - β)) *
            ((∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) *
             ∏ k ∈ Finset.range (n + 1), ((k : F) - β)) := by ring
      _ = (-1 : F) ^ n * (-1 : F) * (((n + 1 : ℕ) : F) * (n.factorial : F)) *
            ((∏ k ∈ Finset.range (n + 1), ((k : F) - (β - 1))) *
             ∏ k ∈ Finset.range (n + 1), ((k : F) - β)) := by
          rw [hnum]; ring

/-- In characteristic 0, the top coefficient of `linearInversePoly (fun _ => 1) β` is nonzero. -/
theorem coeff_top_linearInversePoly_ne_zero_charZero {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {β : F} (hβ : ∀ k ≤ n, (k : F) ≠ β) :
    (linearInversePoly (F := F) (F' := F) (fun _ : Fin n => (1 : F)) β).coeff
      (subsetDeg (Finset.univ : Finset (Fin n))) ≠ 0 := by
  classical
  have htop := fact_16_top_coeff_multilinear
    (f := linearInversePoly (F := F) (F' := F) (fun _ : Fin n => (1 : F)) β)
    (isMultilinear_linearInversePoly _ _)
  rw [htop]
  -- Group `BitString n` by Hamming weight `k ∈ range (n + 1)`.
  have hgrp : (∑ a : BitString n, (-1 : F) ^ (n - weight a) *
      MvPolynomial.eval (bitPoint a)
        (linearInversePoly (F := F) (F' := F) (fun _ : Fin n => (1 : F)) β)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : F) * (-1 : F) ^ (n - k) * ((k : F) - β)⁻¹ := by
    have hfib : (∑ a : BitString n, (-1 : F) ^ (n - weight a) *
        MvPolynomial.eval (bitPoint a)
          (linearInversePoly (F := F) (F' := F) (fun _ : Fin n => (1 : F)) β)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ a ∈ (Finset.univ : Finset (BitString n)).filter (fun a => weight a = k),
            (-1 : F) ^ (n - weight a) *
              MvPolynomial.eval (bitPoint a)
                (linearInversePoly (F := F) (F' := F) (fun _ : Fin n => (1 : F)) β) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := weight)
        (fun a _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
          rw [weight]; exact (Finset.card_le_univ _).trans (by simp))))]
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ a ∈ (Finset.univ : Finset (BitString n)).filter (fun a => weight a = k),
        (-1 : F) ^ (n - weight a) *
          MvPolynomial.eval (bitPoint a)
            (linearInversePoly (F := F) (F' := F) (fun _ : Fin n => (1 : F)) β) =
        (-1 : F) ^ (n - k) * ((k : F) - β)⁻¹ := fun a ha => by
      have hwa : weight a = k := (Finset.mem_filter.1 ha).2
      rw [hwa, eval_bitPoint_linearInversePoly]
      congr 2; congr 1
      have hsum : (∑ i : Fin n, (1 : F) * bitPoint (R := F) a i) = (weight a : F) := by
        simp only [one_mul, weight_eq_sum_toNat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by cases h : a i <;> simp [bitPoint, bitVal, h]
      simpa [hwa] using hsum
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : #((Finset.univ : Finset (BitString n)).filter (fun a => weight a = k)) =
        Nat.choose n k := by
      have hbij : #((Finset.univ : Finset (BitString n)).filter (fun a => weight a = k)) =
          #(powersetCard k (Finset.univ : Finset (Fin n))) := by
        refine Finset.card_bij (fun a _ => Finset.univ.filter fun i => a i = true) ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_powersetCard.2 ⟨subset_univ _, (Finset.mem_filter.1 ha).2⟩
        · intro a₁ _ a₂ _ hEq
          funext i
          have := Finset.ext_iff.1 hEq i
          simp only [Finset.mem_filter, mem_univ, true_and] at this
          cases h1 : a₁ i <;> cases h2 : a₂ i <;> simp_all
        · intro s hs
          refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · simp [weight, (Finset.mem_powersetCard.1 hs).2]
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard, mul_assoc]
  rw [hgrp, sum_choose_neg_one_inv_eq n β hβ]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))) ?_
  exact Finset.prod_ne_zero_iff.2 fun k hk =>
    sub_ne_zero.2 (hβ k (by have := Finset.mem_range.1 hk; omega))

/-- Core rank lower bound for `M_w(f) = relMatrix Sigma.fst (wordPos w) (wordNeg w) f`
(**Lemma 22, unified char-0 and positive-char form**, `paper.md:458`):
given any balanced word `w`, weights `α : Fin d → F'`, `β : F'`, a multilinear polynomial `f`
agreeing with `1 / ks_{w, α}` on `{0, 1}^{WordVar w}`, if the top-degree coefficient of
`linearInversePoly (fun i : wordPos w => α i.1) β` is nonzero, then every column `c` of `M_w(f)`
has a single nonzero entry at row `r*(c)` and `r*` is surjective, so:
1. `(relMatrix Sigma.fst (wordPos w) (wordNeg w) f).rank =`
   `Fintype.card (BlockChoice Sigma.fst (wordPos w))`,
2. `relRank Sigma.fst (wordPos w) (wordNeg w) f = 2 ^ (-(|∑ i, (w i : ℝ)| / 2))`. -/
theorem lemma_22_rank_lower_bound_core {d : ℕ} {F' : Type*} [Field F'] {w : Fin d → ℤ}
    (hw : IsBalancedWord w) (α : Fin d → F') (β : F')
    (f : MvPolynomial (WordVar w) F') (hf_ml : IsMultilinear f)
    (hf_inv : ∀ x : WordVar w → Bool,
      MvPolynomial.eval (bitPoint x) f =
        (MvPolynomial.eval (bitPoint x) (knapsackPolyWeighted w α β))⁻¹)
    (htop_ne : (restrictedLinearInversePoly (F := F') (F' := F') α β (wordPos w)).coeff
      (subsetDeg (wordPos w)) ≠ 0) :
    Matrix.rank (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f) =
      Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w)) ∧
    relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f =
      (2 : ℝ) ^ (-(|∑ i : Fin d, (w i : ℝ)| / 2)) := by
  classical
  -- Step 1: Define the consistent positive-block row `rStar c` for each negative-block column `c`.
  let rStar (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) :
      BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w) :=
    fun i => ⟨⟨i.1, consistentPosIndex w c i.1⟩, rfl⟩
  let cTop : F' :=
    (restrictedLinearInversePoly (F := F') (F' := F') α β (wordPos w)).coeff
      (subsetDeg (wordPos w))
  -- Step 2: Prove `relMatrix ... f r c = if r = rStar c then cTop else 0` via Boolean Möbius
  -- inversion over the `|N_w|` negative variables of `c`!
  have hentry : ∀ (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w))
      (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)),
      relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f r c =
        if r = rStar c then cTop else 0 := by
    intro r c
    rw [relMatrix_apply]
    let tauFrom (T : Finset (Fin d)) : WordVar w → MvPolynomial (WordVar w) F' := fun v =>
      if v.1 ∈ wordPos w then X v
      else if h : v.1 ∈ T ∧ v.1 ∈ wordNeg w then if (c ⟨v.1, h.2⟩).1 = v then 1 else 0
      else 0
    have htau_eq : ∀ (T : Finset (Fin d)) (hT : T ⊆ wordNeg w),
        tauFrom T = tauSubst (R := F') w T (BlockChoice.restrict hT c) := fun T hT => by
      funext v
      rw [tauSubst_apply]
      dsimp only [tauFrom, BlockChoice.restrict]
      by_cases h1 : v.1 ∈ wordPos w
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v.1 ∈ T
        · simp only [h2, hT h2, and_self, ↓reduceDIte]
          rfl
        · simp only [h2, false_and, ↓reduceDIte]
    -- Step 2a: Monomial-by-monomial Boolean Möbius inversion on `𝒫(N_w)`.
    have hmono : ∀ (e : WordVar w →₀ ℕ), (∀ v, e v ≤ 1) →
        (monomial e (1 : F')).coeff (blockMonomial Sigma.fst (wordPos w) r +
          blockMonomial Sigma.fst (wordNeg w) c) =
        ∑ T ∈ (wordNeg w).powerset,
          (-1 : F') ^ ((wordNeg w).card - T.card) *
            (aeval (tauFrom T) (monomial e (1 : F'))).coeff
              (blockMonomial Sigma.fst (wordPos w) r) := by
      intro e he
      let ePos : WordVar w →₀ ℕ := e.filter (fun v => v.1 ∈ wordPos w)
      let eNegSupp : Finset (WordVar w) := e.support.filter (fun v => v.1 ∉ wordPos w)
      have haeval_e : ∀ T ∈ (wordNeg w).powerset,
          aeval (tauFrom T) (monomial e (1 : F')) =
            if ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v then
              monomial ePos (1 : F')
            else 0 := by
        intro T hT
        rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
        by_cases hall : ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v
        · split_ifs
          rw [monomial_eq, map_one, one_mul, Finsupp.prod]
          have hsplit : e.support = ePos.support ∪ eNegSupp := by
            ext v
            simp only [Finset.mem_union, Finsupp.mem_support_iff, ePos, Finsupp.filter_apply,
              eNegSupp, Finset.mem_filter]
            by_cases hv : v.1 ∈ wordPos w <;> simp [hv]
          have hdisj : Disjoint ePos.support eNegSupp := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            have h1 : v.1 ∈ wordPos w := by
              have := Finsupp.mem_support_iff.1 hv1
              simp only [ePos, Finsupp.filter_apply] at this
              by_contra hnot; simp [hnot] at this
            exact (Finset.mem_filter.1 hv2).2 h1
          rw [hsplit, Finset.prod_union hdisj]
          have hneg1 : ∏ v ∈ eNegSupp, (tauFrom T v) ^ e v = 1 := by
            refine Finset.prod_eq_one fun v hv => ?_
            obtain ⟨h, hc⟩ := hall v hv
            have hnotP : v.1 ∉ wordPos w := (Finset.mem_filter.1 hv).2
            simp only [tauFrom, hnotP, ↓reduceIte, h.1, h.2, and_self, ↓reduceDIte, hc, one_pow]
          rw [hneg1, mul_one]
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvP : v.1 ∈ wordPos w := by
            have := Finsupp.mem_support_iff.1 hv
            simp only [ePos, Finsupp.filter_apply] at this
            by_contra hnot; simp [hnot] at this
          simp only [tauFrom, hvP, ↓reduceIte, ePos, Finsupp.filter_apply]
        · simp only [hall, ↓reduceIte]
          push Not at hall
          obtain ⟨v, hv, hbad⟩ := hall
          have hv_supp : v ∈ e.support := (Finset.mem_filter.1 hv).1
          have hnotP : v.1 ∉ wordPos w := (Finset.mem_filter.1 hv).2
          have hv_pos : e v ≠ 0 := Finsupp.mem_support_iff.1 hv_supp
          refine Finset.prod_eq_zero hv_supp ?_
          have htau0 : tauFrom T v = 0 := by
            simp only [tauFrom, hnotP, ↓reduceIte]
            split_ifs with h1 h2
            · exact absurd h2 (hbad h1)
            · rfl
            · rfl
          rw [htau0, zero_pow hv_pos]
      have hterm : ∀ T ∈ (wordNeg w).powerset,
          (-1 : F') ^ ((wordNeg w).card - T.card) *
            (aeval (tauFrom T) (monomial e (1 : F'))).coeff
              (blockMonomial Sigma.fst (wordPos w) r) =
          if ePos = blockMonomial Sigma.fst (wordPos w) r ∧
              (∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v)
          then (-1 : F') ^ ((wordNeg w).card - T.card) else 0 := fun T hT => by
        rw [haeval_e T hT]
        split_ifs with h1 h2 h3
        · rw [coeff_monomial]; simp [h2.1]
        · rw [coeff_monomial]; have hne : ePos ≠ blockMonomial Sigma.fst (wordPos w) r :=
            fun h => h2 ⟨h, h1⟩; simp [hne]
        · exact absurd h3.2 h1
        · simp
      rw [Finset.sum_congr rfl hterm]
      -- Case-split on whether `ePos = bP` and `eNegSupp ⊆ {(c j).1 | j ∈ N_w}`.
      by_cases hcond : ePos = blockMonomial Sigma.fst (wordPos w) r ∧
          ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ wordNeg w, (c ⟨v.1, h⟩).1 = v
      · obtain ⟨hePos, heNeg⟩ := hcond
        let S : Finset (Fin d) := eNegSupp.image Sigma.fst
        have hSN : S ⊆ wordNeg w := by
          intro j hj
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
          exact (heNeg v hv).1
        have hiff : ∀ T ∈ (wordNeg w).powerset,
            (ePos = blockMonomial Sigma.fst (wordPos w) r ∧
              ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v) ↔ S ⊆ T := by
          intro T _
          simp only [hePos, true_and, S, Finset.image_subset_iff]
          constructor
          · intro h v hv; exact (h v hv).1.1
          · intro h v hv
            obtain ⟨hN, hc⟩ := heNeg v hv
            exact ⟨⟨h v hv, hN⟩, hc⟩
        have hsum_filt : (∑ T ∈ (wordNeg w).powerset,
            if ePos = blockMonomial Sigma.fst (wordPos w) r ∧
                ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v
            then (-1 : F') ^ ((wordNeg w).card - T.card) else 0) =
            ∑ U ∈ (wordNeg w \ S).powerset, (-1 : F') ^ ((wordNeg w \ S).card - U.card) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_bij (fun U _ => S ∪ U) ?_ ?_ ?_ ?_).symm
          · intro U hU
            have hUsub : U ⊆ wordNeg w \ S := Finset.mem_powerset.1 hU
            have hSUN : S ∪ U ⊆ wordNeg w :=
              Finset.union_subset hSN (hUsub.trans Finset.sdiff_subset)
            refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSUN,
              (hiff _ (Finset.mem_powerset.2 hSUN)).2 Finset.subset_union_left⟩
          · intro U₁ hU₁ U₂ hU₂ hEq
            have h1 : Disjoint S U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hU₁)
            have h2 : Disjoint S U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hU₂)
            have := congrArg (fun X => X \ S) hEq
            simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using this
          · intro T hT
            obtain ⟨hTN, hcondT⟩ := Finset.mem_filter.1 hT
            have hST : S ⊆ T := (hiff T hTN).1 hcondT
            refine ⟨T \ S, Finset.mem_powerset.2
              (Finset.sdiff_subset_sdiff (Finset.mem_powerset.1 hTN) Finset.Subset.rfl),
              Finset.union_sdiff_of_subset hST⟩
          · intro U hU
            have hUsub : U ⊆ wordNeg w \ S := Finset.mem_powerset.1 hU
            have hdisj : Disjoint S U := Finset.disjoint_sdiff.mono_right hUsub
            have hcard_sd : (wordNeg w \ S).card = (wordNeg w).card - S.card :=
              Finset.card_sdiff_of_subset hSN
            rw [Finset.card_union_of_disjoint hdisj, hcard_sd, Nat.sub_sub]
        rw [hsum_filt]
        -- Alternating sum over `(wordNeg w \ S).powerset` is `1` iff `S = wordNeg w`, else `0`.
        have halt : ∀ A : Finset (Fin d),
            (∑ U ∈ A.powerset, (-1 : F') ^ (A.card - U.card)) = if A = ∅ then 1 else 0 := by
          intro A
          by_cases hA : A = ∅
          · subst hA; simp
          · simp only [hA, ↓reduceIte]
            have hpos : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA)
            have hbin : (1 + (-1 : F')) ^ A.card =
                ∑ U ∈ A.powerset, (-1 : F') ^ (A.card - U.card) := by
              have h1 := (add_pow (1 : F') (-1 : F') A.card)
              rw [h1]
              have hfib : (∑ U ∈ A.powerset, (-1 : F') ^ (A.card - U.card)) =
                  ∑ k ∈ Finset.range (A.card + 1),
                    ∑ U ∈ powersetCard k A, (-1 : F') ^ (A.card - U.card) := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
                  (fun U hU => Finset.mem_range.2 (Nat.lt_succ_of_le
                    (Finset.card_le_card (Finset.mem_powerset.1 hU))))]
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1; ext U; simp [Finset.mem_powersetCard, Finset.mem_powerset]
              rw [hfib]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hterm' : ∀ U ∈ powersetCard k A,
                  (-1 : F') ^ (A.card - U.card) = (-1 : F') ^ (A.card - k) := fun U hU => by
                rw [(Finset.mem_powersetCard.1 hU).2]
              rw [Finset.sum_congr rfl hterm', Finset.sum_const, Finset.card_powersetCard,
                nsmul_eq_mul, one_pow, one_mul, mul_comm]
            have hz : (1 + (-1 : F')) ^ A.card = 0 := by rw [add_neg_cancel, zero_pow hpos.ne']
            exact hbin.symm.trans hz
        rw [halt]
        have hEq_iff : wordNeg w \ S = ∅ ↔ e = blockMonomial Sigma.fst (wordPos w) r +
            blockMonomial Sigma.fst (wordNeg w) c := by
          constructor
          · intro h0
            have hSN_eq : S = wordNeg w :=
              Finset.Subset.antisymm hSN (Finset.sdiff_eq_empty_iff_subset.1 h0)
            ext v
            rw [Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply]
            by_cases hvP : v.1 ∈ wordPos w
            · have hvnotN : v.1 ∉ wordNeg w := by
                rw [← compl_wordPos, Finset.mem_compl]; exact not_not.2 hvP
              simp only [hvP, hvnotN, ↓reduceDIte, add_zero]
              have := DFunLike.congr_fun hePos v
              simp only [ePos, Finsupp.filter_apply, hvP, ↓reduceIte, blockMonomial_apply,
                ↓reduceDIte] at this
              exact this
            · have hvN : v.1 ∈ wordNeg w := by rw [← compl_wordPos, Finset.mem_compl]; exact hvP
              simp only [hvP, hvN, ↓reduceDIte, zero_add]
              by_cases hcv : (c ⟨v.1, hvN⟩).1 = v
              · simp only [hcv, ↓reduceIte]
                have hjS : v.1 ∈ S := hSN_eq.symm ▸ hvN
                obtain ⟨v', hv', hv'1⟩ := Finset.mem_image.1 hjS
                obtain ⟨hN', hc'⟩ := heNeg v' hv'
                have hv'eq : v' = v := by
                  have hsub : (⟨v'.1, hN'⟩ : wordNeg w) = ⟨v.1, hvN⟩ := Subtype.ext hv'1
                  rw [← hc', ← hcv, hsub]
                have hv_supp : v ∈ e.support := hv'eq ▸ (Finset.mem_filter.1 hv').1
                have hge1 : 1 ≤ e v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv_supp)
                have hle1 : e v ≤ 1 := he v
                omega
              · simp only [hcv, ↓reduceIte]
                by_contra hne0
                have hv_mem : v ∈ eNegSupp :=
                  Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne0, hvP⟩
                exact hcv (heNeg v hv_mem).2
          · intro heEq
            rw [Finset.sdiff_eq_empty_iff_subset]
            intro j hjN
            refine Finset.mem_image.2 ⟨(c ⟨j, hjN⟩).1, ?_, (c ⟨j, hjN⟩).2⟩
            have hnotP : (c ⟨j, hjN⟩).1.1 ∉ wordPos w := by
              rw [(c ⟨j, hjN⟩).2, ← Finset.mem_compl, compl_wordPos]; exact hjN
            refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 ?_, hnotP⟩
            have hvN : (c ⟨j, hjN⟩).1.1 ∈ wordNeg w := (c ⟨j, hjN⟩).2.symm ▸ hjN
            rw [heEq, Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply]
            simp only [hnotP, hvN, ↓reduceDIte, zero_add]
            have hval : (c ⟨(c ⟨j, hjN⟩).1.1, hvN⟩).1 = (c ⟨j, hjN⟩).1 :=
              congrArg (fun x : wordNeg w => (c x).1) (Subtype.ext (c ⟨j, hjN⟩).2)
            simp [hval]
        rw [coeff_monomial]
        by_cases hEq : e = blockMonomial Sigma.fst (wordPos w) r +
            blockMonomial Sigma.fst (wordNeg w) c
        · have hS0 : wordNeg w \ S = ∅ := hEq_iff.2 hEq
          simp only [hEq, hS0, ↓reduceIte]
        · have hSne : wordNeg w \ S ≠ ∅ := mt hEq_iff.1 hEq
          simp only [hEq, hSne, ↓reduceIte]
      · -- `hcond` fails: both LHS and RHS are `0`.
        have hrhs0 : (∑ T ∈ (wordNeg w).powerset,
            if ePos = blockMonomial Sigma.fst (wordPos w) r ∧
                ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v
            then (-1 : F') ^ ((wordNeg w).card - T.card) else 0) = 0 := by
          refine Finset.sum_eq_zero fun T _ => ?_
          have hnot : ¬ (ePos = blockMonomial Sigma.fst (wordPos w) r ∧
              ∀ v ∈ eNegSupp, ∃ h : v.1 ∈ T ∧ v.1 ∈ wordNeg w, (c ⟨v.1, h.2⟩).1 = v) :=
            fun ⟨h1, h2⟩ => hcond ⟨h1, fun v hv => ⟨(h2 v hv).1.2, (h2 v hv).2⟩⟩
          simp only [hnot, ↓reduceIte]
        have heNe : e ≠ blockMonomial Sigma.fst (wordPos w) r +
            blockMonomial Sigma.fst (wordNeg w) c := by
          intro heEq
          apply hcond
          refine ⟨?_, ?_⟩
          · ext v
            dsimp only [ePos]
            rw [Finsupp.filter_apply, heEq, Finsupp.add_apply, blockMonomial_apply,
              blockMonomial_apply]
            by_cases hvP : v.1 ∈ wordPos w
            · have hvnotN : v.1 ∉ wordNeg w := by
                rw [← compl_wordPos, Finset.mem_compl]; exact not_not.2 hvP
              simp [hvP, hvnotN]
            · simp [hvP]
          · intro v hv
            have hvN : v.1 ∈ wordNeg w := by
              rw [← compl_wordPos, Finset.mem_compl]; exact (Finset.mem_filter.1 hv).2
            have hvne : e v ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hv).1
            rw [heEq, Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply] at hvne
            simp only [(Finset.mem_filter.1 hv).2, hvN, ↓reduceDIte, zero_add] at hvne
            refine ⟨hvN, ?_⟩
            by_contra hne
            simp [hne] at hvne
        rw [hrhs0, coeff_monomial]; simp only [heNe, ↓reduceIte]
    -- Step 2b: Lift `hmono` to `f` by linearity (`as_sum`).
    have hmobius : f.coeff (blockMonomial Sigma.fst (wordPos w) r +
        blockMonomial Sigma.fst (wordNeg w) c) =
        ∑ T ∈ (wordNeg w).powerset,
          (-1 : F') ^ ((wordNeg w).card - T.card) *
            (aeval (tauFrom T) f).coeff (blockMonomial Sigma.fst (wordPos w) r) := by
      conv_lhs => rw [as_sum f]
      conv_rhs =>
        arg 2; ext T; rw [as_sum f, map_sum, coeff_sum]
      rw [coeff_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have he1 : ∀ v, e v ≤ 1 := fun v => by
        have hdeg := hf_ml v
        have hle := MvPolynomial.le_degreeOf_of_mem_support v he
        omega
      have hsm : monomial e (f.coeff e) = MvPolynomial.C (f.coeff e) * monomial e 1 := by
        rw [C_mul_monomial, mul_one]
      have hterm_eq : ∀ T ∈ (wordNeg w).powerset,
          (-1 : F') ^ ((wordNeg w).card - T.card) *
            (aeval (tauFrom T) (monomial e (f.coeff e))).coeff
              (blockMonomial Sigma.fst (wordPos w) r) =
          f.coeff e * ((-1 : F') ^ ((wordNeg w).card - T.card) *
            (aeval (tauFrom T) (monomial e (1 : F'))).coeff
              (blockMonomial Sigma.fst (wordPos w) r)) := fun T _ => by
        rw [hsm, map_mul, aeval_C, algebraMap_eq, coeff_C_mul]
        ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← hmono e he1, hsm, coeff_C_mul]
    rw [hmobius]
    -- Step 2c: Identify `aeval (tauFrom T) f` for every `T ⊆ wordNeg w`.
    have htau_f : ∀ (T : Finset (Fin d)) (hT : T ∈ (wordNeg w).powerset),
        aeval (tauFrom T) f =
          rename (fun i : Fin d =>
            (⟨i, consistentPosIndex w (BlockChoice.restrict (Finset.mem_powerset.1 hT) c) i⟩
              : WordVar w))
            (restrictedLinearInversePoly (F := F') (F' := F') α β (coveredPos w T)) := by
      intro T hT
      have hTN : T ⊆ wordNeg w := Finset.mem_powerset.1 hT
      let mT := BlockChoice.restrict hTN c
      have hml_lhs : IsMultilinear (aeval (tauFrom T) f) := by
        intro v
        rw [as_sum f, map_sum]
        refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun e he => ?_)
        rw [aeval_monomial, algebraMap_eq]
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        have hprod : (∏ u ∈ e.support, (tauFrom T u) ^ e u).degreeOf v ≤
            ∑ u ∈ e.support, ((tauFrom T u) ^ e u).degreeOf v := by
          induction e.support using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons]
            exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left ih _)
        refine hprod.trans ?_
        have hterm_le : ∀ u ∈ e.support, ((tauFrom T u) ^ e u).degreeOf v ≤
            if u = v then 1 else 0 := fun u hu => by
          have heu : e u ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support u he).trans (hf_ml u)
          refine (degreeOf_pow_le _ _ _).trans ?_
          dsimp only [tauFrom]
          by_cases h1 : u.1 ∈ wordPos w
          · simp only [h1, ↓reduceIte, degreeOf_X]
            by_cases huv : u = v
            · subst huv; simp [heu]
            · simp [huv, Ne.symm huv]
          · simp only [h1, ↓reduceIte]
            have hdeg0 : (if h : u.1 ∈ T ∧ u.1 ∈ wordNeg w then
                if (c ⟨u.1, h.2⟩).1 = u then (1 : MvPolynomial (WordVar w) F') else 0 else 0
                ).degreeOf v = 0 := by
              split_ifs
              · simp
              · simp
              · simp
            rw [hdeg0, mul_zero]
            exact Nat.zero_le _
        calc _ ≤ ∑ u ∈ e.support, (if u = v then 1 else 0) := Finset.sum_le_sum hterm_le
          _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
      have hinj : Function.Injective (fun i : Fin d =>
          (⟨i, consistentPosIndex w mT i⟩ : WordVar w)) :=
        fun i₁ i₂ h => congrArg Sigma.fst h
      have hml_rhs : IsMultilinear (rename (fun i : Fin d =>
          (⟨i, consistentPosIndex w mT i⟩ : WordVar w))
          (restrictedLinearInversePoly (F := F') (F' := F') α β (coveredPos w T))) :=
        isMultilinear_rename_of_injective hinj
          (isMultilinear_restrictedLinearInversePoly α β (coveredPos w T))
      refine eq_of_isMultilinear_of_eval_bitPoint_eq hml_lhs hml_rhs fun x => ?_
      -- Evaluate LHS at `bitPoint x`: it equals `eval (bitPoint x') f` where `x'` matches `tauFrom
      -- T`!
      let x' : WordVar w → Bool := fun v =>
        if v.1 ∈ wordPos w then x v
        else if h : v.1 ∈ T ∧ v.1 ∈ wordNeg w then decide ((c ⟨v.1, h.2⟩).1 = v)
        else false
      have hbit_tau : ∀ v : WordVar w,
          MvPolynomial.eval (bitPoint x) (tauFrom T v) = bitPoint x' v := fun v => by
        simp only [tauFrom, x', bitPoint]
        split_ifs with h1 h2 h3 <;> simp_all [bitVal]
      have hlhs_ev : MvPolynomial.eval (bitPoint x) (aeval (tauFrom T) f) =
          MvPolynomial.eval (bitPoint x') f := by
        rw [eval_aeval_eq]
        change eval₂ (RingHom.id F') _ f = eval₂ (RingHom.id F') _ f
        congr 1; exact funext hbit_tau
      rw [hlhs_ev, hf_inv x']
      have hks_ev : MvPolynomial.eval (bitPoint x') (knapsackPolyWeighted w α β) =
          MvPolynomial.eval (bitPoint x) (aeval (tauFrom T) (knapsackPolyWeighted w α β)) := by
        rw [eval_aeval_eq]
        change eval₂ (RingHom.id F') _ _ = eval₂ (RingHom.id F') _ _
        congr 1; exact (funext hbit_tau).symm
      rw [hks_ev, htau_eq T hTN, aeval_tauSubst_knapsackPolyWeighted hw hTN mT α β]
      rw [eval_rename]
      have hcomp : bitPoint (R := F') x ∘
          (fun i : Fin d => (⟨i, consistentPosIndex w mT i⟩ : WordVar w)) =
          bitPoint (R := F') (fun i : Fin d => x ⟨i, consistentPosIndex w mT i⟩) := by
        funext i; rfl
      rw [hcomp, eval_bitPoint_restrictedLinearInversePoly]
      simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Algebra.algebraMap_self,
        RingHom.id_apply, bitPoint]
    -- Step 2d: Only `T = wordNeg w` survives in `hmobius`!
    rw [Finset.sum_eq_single (wordNeg w)]
    · rw [Nat.sub_self, pow_zero, one_mul,
      htau_f (wordNeg w) (Finset.mem_powerset.2 Finset.Subset.rfl)]
      have hm_eq : BlockChoice.restrict (Finset.Subset.rfl : wordNeg w ⊆ wordNeg w) c = c := rfl
      rw [hm_eq, coveredPos_wordNeg_eq hw]
      let emb : Fin d → WordVar w := fun i => ⟨i, consistentPosIndex w c i⟩
      have hemb_inj : Function.Injective emb := fun i₁ i₂ h => congrArg Sigma.fst h
      -- `blockMonomial ... r` is in the image of `Finsupp.mapDomain emb` iff `r = rStar c`!
      by_cases hrr : r = rStar c
      · subst hrr
        simp only [↓reduceIte]
        have hcoeff_ren : (rename emb
            (restrictedLinearInversePoly (F := F') (F' := F') α β (wordPos w))).coeff
            (Finsupp.mapDomain emb (subsetDeg (wordPos w))) =
            (restrictedLinearInversePoly (F := F') (F' := F') α β (wordPos w)).coeff
              (subsetDeg (wordPos w)) := by
          rw [MvPolynomial.coeff_rename_mapDomain emb hemb_inj]
        have hdom2 : blockMonomial Sigma.fst (wordPos w) (rStar c) =
            Finsupp.mapDomain emb (subsetDeg (wordPos w)) := by
          ext v
          rw [blockMonomial_apply]
          by_cases hv : ∃ i : Fin d, emb i = v
          · obtain ⟨i, rfl⟩ := hv
            rw [Finsupp.mapDomain_apply_of_injective hemb_inj, subsetDeg_apply]
            by_cases hi : i ∈ wordPos w
            · simp [emb, hi, rStar]
            · simp [emb, hi]
          · rw [Finsupp.mapDomain_of_notMem_range _ _ hv]
            by_cases hvP : v.1 ∈ wordPos w
            · have hne : (rStar c ⟨v.1, hvP⟩).1 ≠ v := fun hEq => hv ⟨v.1, hEq⟩
              simp only [hvP, hne, ↓reduceDIte, ↓reduceIte]
            · simp only [hvP, ↓reduceDIte]
        rw [hdom2, hcoeff_ren]
      · simp only [hrr, ↓reduceIte]
        -- Some `i ∈ wordPos w` has `r i ≠ rStar c i`, so `(r i).1 ∉ Set.range emb` while
        -- `blockMonomial ... r ((r i).1) = 1`, hence `coeff = 0`!
        have hex : ∃ i : wordPos w, r i ≠ rStar c i := by
          by_contra hall; push Not at hall; exact hrr (funext hall)
        obtain ⟨i, hne⟩ := hex
        have hv_not : (r i).1 ∉ Set.range emb := by
          rintro ⟨i', hi'⟩
          have hi_eq : i' = i.1 := by
            have := congrArg Sigma.fst hi'
            simpa [emb] using this.trans (r i).2
          subst hi_eq
          exact hne (Subtype.ext hi'.symm)
        have hmem_supp : (r i).1 ∈ (blockMonomial Sigma.fst (wordPos w) r).support := by
          have hvP : (r i).1.1 ∈ wordPos w := (r i).2.symm ▸ i.2
          rw [Finsupp.mem_support_iff, blockMonomial_apply]
          simp only [hvP, ↓reduceDIte]
          have hval : (r ⟨(r i).1.1, hvP⟩).1 = (r i).1 :=
            congrArg (fun x : wordPos w => (r x).1) (Subtype.ext (r i).2)
          simp [hval]
        refine coeff_rename_eq_zero _ _ _ fun e he => ?_
        exfalso
        have hv_in : (r i).1 ∈ (Finsupp.mapDomain emb e).support := he.symm ▸ hmem_supp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv_in)
        exact hv_not ⟨j, hj⟩
    · -- Proper subsets `T ⊂ wordNeg w` have `totalDegree < (wordPos w).card`, so coeff = `0`!
      intro T hT hne
      rw [htau_f T hT]
      have hssub : T ⊂ wordNeg w :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hT, hne⟩
      have hlt_card : (coveredPos w T).card < (wordPos w).card :=
        card_coveredPos_lt_of_ssubset hw hssub
      let emb : Fin d → WordVar w :=
        fun i => ⟨i, consistentPosIndex w (BlockChoice.restrict (Finset.mem_powerset.1 hT) c) i⟩
      have hemb_inj : Function.Injective emb := fun i₁ i₂ h => congrArg Sigma.fst h
      have hdeg_le : (rename emb
          (restrictedLinearInversePoly (F := F') (F' := F') α β (coveredPos w T))).totalDegree ≤
          (coveredPos w T).card := by
        let eCov : Fin (coveredPos w T).card ≃ coveredPos w T :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        rw [totalDegree_rename_of_injective hemb_inj,
          totalDegree_restrictedLinearInversePoly _ β (coveredPos w T) eCov]
        exact totalDegree_linearInversePoly_le _ _
      have hmon_deg : (blockMonomial Sigma.fst (wordPos w) r).sum (fun _ k => k) =
          (wordPos w).card := by
        rw [blockMonomial, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        have hsum : ∀ v : WordVar w, (∑ i : wordPos w, Finsupp.single (r i).1 1) v =
            ∑ i : wordPos w, if (r i).1 = v then 1 else 0 := fun v => by
          rw [finsupp_sum_apply]
          refine Finset.sum_congr rfl fun i _ => by simp [Finsupp.single_apply]
        simp_rw [hsum]
        rw [Finset.sum_comm]
        simp
      have hcoeff0 : (rename emb
          (restrictedLinearInversePoly (F := F') (F' := F') α β (coveredPos w T))).coeff
          (blockMonomial Sigma.fst (wordPos w) r) = 0 := by
        by_contra hne0
        have hle := MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.2 hne0)
        rw [hmon_deg] at hle
        omega
      rw [hcoeff0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_powerset.2 Finset.Subset.rfl) hnot
  -- Step 3: `rStar` is surjective (pack bits of `r` into `[0, ∑_{P_w} |w_i|)` and pad with `0`s).
  have hsurj : Function.Surjective rStar := by
    intro r
    -- Bit at position `t < ∑_{P_w} |w_i|` is determined by the unique `i ∈ P_w` with `t ∈ A_w^(i)`.
    let bitAt (t : ℕ) : Bool :=
      if h : ∃ i : wordPos w, t ∈ posIndexSet w i.1 then
        let i := Classical.choose h
        Nat.testBit (r i).1.2.1 (t - posOffset w i.1)
      else false
    let c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w) := fun j =>
      ⟨⟨j.1, ⟨bitsToNat (w j.1).natAbs (fun s => bitAt (negOffset w j.1 + s)),
        bitsToNat_lt _ _⟩⟩, rfl⟩
    refine ⟨c, ?_⟩
    funext i
    apply Subtype.ext
    have hr1 : (r i).1.1 = i.1 := (r i).2
    rcases hr_eq : (r i) with ⟨⟨i', σr⟩, hi'⟩
    dsimp at hi'
    subst hi'
    dsimp [rStar]
    congr 1
    apply Fin.ext
    refine eq_of_testBit_eq_lt (consistentPosIndex w c i.1).2 σr.2 fun s hs => ?_
    have hiU : i.1 ∈ coveredPos w (wordNeg w) := by rw [coveredPos_wordNeg_eq hw]; exact i.2
    have htA : posOffset w i.1 + s ∈ posIndexSet w i.1 := by
      rw [posIndexSet_eq_Ico, Finset.mem_Ico]; omega
    obtain ⟨j, hjN, htB⟩ := Finset.mem_biUnion.1 ((Finset.mem_filter.1 hiU).2 htA)
    have hcons := (consistentPosIndex_iff Finset.Subset.rfl c hiU
      (consistentPosIndex w c i.1)).2 rfl ⟨j, hjN⟩ (posOffset w i.1 + s)
      (Finset.mem_inter.2 ⟨htA, htB⟩)
    simp only [Nat.add_sub_cancel_left] at hcons
    rw [hcons]
    have hbounds := Finset.mem_Ico.1 htB
    have hsj : posOffset w i.1 + s - negOffset w j < (w j).natAbs := by omega
    simp only [c, testBit_bitsToNat _ _ _ hsj]
    have hadd : negOffset w j + (posOffset w i.1 + s - negOffset w j) = posOffset w i.1 + s := by
      omega
    rw [hadd]
    have hex : ∃ i'' : wordPos w, posOffset w i.1 + s ∈ posIndexSet w i''.1 := ⟨i, htA⟩
    simp only [bitAt, hex, ↓reduceDIte]
    have hch : Classical.choose hex = i := by
      have htA' := Classical.choose_spec hex
      by_contra hne
      have hne' : (Classical.choose hex).1 ≠ i.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.1
        (pairwiseDisjoint_posIndexSet w (Classical.choose hex).2 i.2 hne') htA' htA
    rw [hch, hr_eq, Nat.add_sub_cancel_left]
  -- Step 4: Since `M = relMatrix ...` has `M.mulVec (Pi.single c 1) = cTop • Pi.single (rStar c) 1`
  -- with `cTop ≠ 0` and `rStar` surjective, `M.mulVecLin` is surjective, so `M.rank = card rows`.
  have hrank : Matrix.rank (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f) =
      Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w)) := by
    set M := relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f
    have hrange : LinearMap.range M.mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w),
          v r • Pi.single r (1 : F') := by
        ext r'
        simp [Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
      obtain ⟨c, rfl⟩ := hsurj r
      refine ⟨cTop⁻¹ • Pi.single c (1 : F'), ?_⟩
      ext r'
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
        M, hentry]
      split_ifs with hEq
      · exact mul_inv_cancel₀ htop_ne
      · simp
    rw [Matrix.rank, hrange, finrank_top, Module.finrank_pi]
  refine ⟨hrank, ?_⟩
  -- Step 5: Compute `relRank = rows / √(rows * cols) = 2 ^ (-|∑ w| / 2)`.
  rw [relRank, hrank]
  have hfib : ∀ i : Fin d, Fintype.card {x : WordVar w // x.1 = i} = 2 ^ (w i).natAbs := fun i => by
    have heq : Fintype.card {x : WordVar w // x.1 = i} = Fintype.card (Fin (2 ^ (w i).natAbs)) :=
      Fintype.card_congr
        { toFun := fun x =>
            ⟨x.1.2.1, Nat.lt_of_lt_of_eq x.1.2.2 (congrArg (fun t => 2 ^ (w t).natAbs) x.2)⟩
          invFun := fun σ => ⟨⟨i, σ⟩, rfl⟩
          left_inv := fun ⟨⟨j', σ⟩, hj⟩ => by dsimp at hj; subst hj; rfl
          right_inv := fun _ => rfl }
    simpa using heq
  have hPcard : Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w)) =
      2 ^ (∑ i ∈ wordPos w, (w i).natAbs) := by
    rw [MvPolynomial.card_blockChoice]
    simp_rw [hfib, Finset.prod_pow_eq_pow_sum]
  have hNcard : Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) =
      2 ^ (∑ j ∈ wordNeg w, (w j).natAbs) := by
    rw [MvPolynomial.card_blockChoice]
    simp_rw [hfib, Finset.prod_pow_eq_pow_sum]
  rw [hPcard, hNcard]
  set Psum := ∑ i ∈ wordPos w, (w i).natAbs
  set Nsum := ∑ j ∈ wordNeg w, (w j).natAbs
  have hPN : Psum ≤ Nsum := by
    have := sum_word_eq_pos_sub_neg w; have := hw.sum_nonpos; omega
  have habs : |∑ i : Fin d, (w i : ℝ)| = ((Nsum - Psum : ℕ) : ℝ) := by
    have hsumZ : (∑ i : Fin d, (w i : ℝ)) = ((Psum : ℝ) - (Nsum : ℝ)) := by
      have h := sum_word_eq_pos_sub_neg w
      have hR : ((∑ i : Fin d, w i : ℤ) : ℝ) = ((Psum : ℤ) - (Nsum : ℤ) : ℤ) := by exact_mod_cast h
      simpa [Int.cast_sum] using hR
    rw [hsumZ, abs_of_nonpos (by exact_mod_cast (by omega : (Psum : ℤ) - (Nsum : ℤ) ≤ 0))]
    rw [Nat.cast_sub hPN]; ring
  rw [habs]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlhs : ((2 ^ Psum : ℕ) : ℝ) / √(((2 ^ Psum : ℕ) : ℝ) * ((2 ^ Nsum : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(↑(Nsum - Psum) / 2 : ℝ)) := by
    push_cast
    rw [← Real.rpow_natCast 2 Psum, ← Real.rpow_natCast 2 Nsum, ← Real.rpow_add h2pos,
      Real.sqrt_eq_rpow, ← Real.rpow_mul h2pos.le, ← Real.rpow_sub h2pos]
    congr 1
    rw [Nat.cast_sub hPN]
    ring
  simpa [Nat.cast_mul] using hlhs


/-- **Lemma 22 (characteristic `0`, `paper.md:458`)**: for any balanced word `w : Fin d → ℤ` over a
characteristic-`0` field `F` and `β ∈ F` such that `ks_w` has no Boolean solution and
`∀ k ≤ |P_w|, (k : F) ≠ β`, the multilinear inverse `f` of `ks_w` has full row rank in `M_w(f)`
and relative rank `2 ^ (-|∑ w| / 2)`. -/
theorem lemma_22_rank_lower_bound_charZero {d : ℕ} {F : Type*} [Field F] [CharZero F]
    {w : Fin d → ℤ} (hw : IsBalancedWord w) {β : F}
    (hβ : ∀ k ≤ (wordPos w).card, (k : F) ≠ β)
    (f : MvPolynomial (WordVar w) F) (hf_ml : IsMultilinear f)
    (hf_inv : ∀ x : WordVar w → Bool,
      MvPolynomial.eval (bitPoint x) f =
        (MvPolynomial.eval (bitPoint x) (knapsackPoly w β))⁻¹) :
    Matrix.rank (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f) =
      Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w)) ∧
    relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f =
      (2 : ℝ) ^ (-(|∑ i : Fin d, (w i : ℝ)| / 2)) := by
  classical
  let eP : Fin (wordPos w).card ≃ wordPos w :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (wordPos w))).symm
  have htop_ne : (restrictedLinearInversePoly (F := F) (F' := F)
      (fun _ => (1 : F)) β (wordPos w)).coeff (subsetDeg (wordPos w)) ≠ 0 := by
    rw [coeff_subsetDeg_restrictedLinearInversePoly _ β (wordPos w) eP]
    exact coeff_top_linearInversePoly_ne_zero_charZero hβ
  exact lemma_22_rank_lower_bound_core hw (fun _ => 1) β f hf_ml hf_inv htop_ne

/-- **Lemma 22 (positive characteristic via Lemma 23, `paper.md:458, 485-508`)**:
for any balanced word `w : Fin d → ℤ`, any finite field `F` with
`2 ^ (|N_w| + ∑_{j ∈ N_w} |w_j| + |P_w|) ≤ |F|`, and any extension `F'/F` with
`β ∈ F' \ range (algebraMap F F')`, there exists `α : Fin d → F` such that `ks_{w, α}` has no
Boolean solution and its multilinear inverse `f` has full row rank in `M_w(f)` and relative rank
`2 ^ (-|∑ w| / 2)`. -/
theorem lemma_22_rank_lower_bound_posChar {d : ℕ} {F F' : Type*} [Field F] [Field F'] [Fintype F]
    [Algebra F F'] {w : Fin d → ℤ} (hw : IsBalancedWord w)
    {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (hcard : 2 ^ ((wordNeg w).card + (∑ j ∈ wordNeg w, (w j).natAbs) + (wordPos w).card) ≤
      Fintype.card F) :
    ∃ α : Fin d → F,
      (∀ x : WordVar w → Bool,
        MvPolynomial.eval (bitPoint x)
          (knapsackPolyWeighted w (fun i => algebraMap F F' (α i)) β) ≠ 0) ∧
      ∀ f : MvPolynomial (WordVar w) F', IsMultilinear f →
        (∀ x : WordVar w → Bool,
          MvPolynomial.eval (bitPoint x) f =
            (MvPolynomial.eval (bitPoint x)
              (knapsackPolyWeighted w (fun i => algebraMap F F' (α i)) β))⁻¹) →
        Matrix.rank (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f) =
          Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w)) ∧
        relRank (Sigma.fst : WordVar w → Fin d) (wordPos w) (wordNeg w) f =
          (2 : ℝ) ^ (-(|∑ i : Fin d, (w i : ℝ)| / 2)) := by
  classical
  set m := (wordPos w).card
  set γ := (wordNeg w).card + ∑ j ∈ wordNeg w, (w j).natAbs
  have h23 := lemma_23_knapsack_random_restrictions (w := w) hβ (Finset.univ : Finset F)
    Finset.univ_nonempty
  have hbad_lt : ((Fintype.piFinset fun _ : wordPos w => (Finset.univ : Finset F)).filter
      fun α : wordPos w → F =>
        ∃ (T : Finset (Fin d)) (_hT : T ⊆ wordNeg w)
          (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
          (restrictedKnapsackInv w T mT
            (fun i => if hi : i ∈ wordPos w then α ⟨i, hi⟩ else 0) β).totalDegree <
            (coveredPos w T).card).card <
      (Fintype.piFinset fun _ : wordPos w => (Finset.univ : Finset F)).card := by
    have htot : (Fintype.piFinset fun _ : wordPos w => (Finset.univ : Finset F)).card =
        (Fintype.card F) ^ m := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_coe]
    rw [htot]
    have hFpos : 0 < Fintype.card F := Fintype.card_pos
    have hmul_lt : ((Fintype.piFinset fun _ : wordPos w => (Finset.univ : Finset F)).filter
        fun α : wordPos w → F =>
          ∃ (T : Finset (Fin d)) (_hT : T ⊆ wordNeg w)
            (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
            (restrictedKnapsackInv w T mT
              (fun i => if hi : i ∈ wordPos w then α ⟨i, hi⟩ else 0) β).totalDegree <
              (coveredPos w T).card).card * Fintype.card F <
        (Fintype.card F) ^ m * Fintype.card F := by
      have h1 : 2 ^ (γ + m) * (Fintype.card F) ^ m ≤ (Fintype.card F) * (Fintype.card F) ^ m :=
        Nat.mul_le_mul_right _ hcard
      rw [mul_comm (Fintype.card F) ((Fintype.card F) ^ m)] at h1
      simpa only [Finset.card_univ] using lt_of_lt_of_le h23 h1
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hex : ∃ α0 ∈ Fintype.piFinset (fun _ : wordPos w => (Finset.univ : Finset F)),
      ¬ ∃ (T : Finset (Fin d)) (_hT : T ⊆ wordNeg w)
        (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
        (restrictedKnapsackInv w T mT
          (fun i => if hi : i ∈ wordPos w then α0 ⟨i, hi⟩ else 0) β).totalDegree <
          (coveredPos w T).card := by
    by_contra hall
    push Not at hall
    have heq : ((Fintype.piFinset fun _ : wordPos w => (Finset.univ : Finset F)).filter
        fun α : wordPos w → F =>
          ∃ (T : Finset (Fin d)) (_hT : T ⊆ wordNeg w)
            (mT : BlockChoice (Sigma.fst : WordVar w → Fin d) T),
            (restrictedKnapsackInv w T mT
              (fun i => if hi : i ∈ wordPos w then α ⟨i, hi⟩ else 0) β).totalDegree <
              (coveredPos w T).card) =
        Fintype.piFinset (fun _ : wordPos w => (Finset.univ : Finset F)) :=
      Finset.filter_true_of_mem hall
    rw [heq] at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨α0, _, hgood⟩ := hex
  let α : Fin d → F := fun i => if hi : i ∈ wordPos w then α0 ⟨i, hi⟩ else 0
  have hno : ∀ x : WordVar w → Bool,
      MvPolynomial.eval (bitPoint x)
        (knapsackPolyWeighted w (fun i => algebraMap F F' (α i)) β) ≠ 0 := by
    intro x hzero
    have hks_eq := knapsackPolyWeighted_map (F := F) (F' := F') w α β
    rw [hks_eq, map_sub, eval_C, sub_eq_zero, eval_map] at hzero
    have hev_in : eval₂ (algebraMap F F') (bitPoint x)
        (∑ i ∈ wordPos w, MvPolynomial.C (α i) *
          ∑ σ : Fin (2 ^ (w i).natAbs), X ⟨i, σ⟩ * knapsackFactor w i σ) =
        algebraMap F F' (MvPolynomial.eval (bitPoint x)
          (∑ i ∈ wordPos w, MvPolynomial.C (α i) *
            ∑ σ : Fin (2 ^ (w i).natAbs), X ⟨i, σ⟩ * knapsackFactor w i σ)) := by
      change eval₂ (algebraMap F F') (bitPoint x) _ =
        (algebraMap F F') (eval₂ (RingHom.id F) (bitPoint x) _)
      rw [hom_eval₂]
      have hhom : (algebraMap F F').comp (RingHom.id F) = algebraMap F F' := rfl
      rw [hhom]
      congr 1; funext v
      cases x v <;> simp [bitPoint, bitVal]
    rw [hev_in] at hzero
    exact hβ ⟨_, hzero⟩
  refine ⟨α, hno, fun f hf_ml hf_inv => ?_⟩
  -- Pick any `mN : BlockChoice Sigma.fst (wordNeg w)` to extract `totalDegree ≥ |P_w|`.
  let mN : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w) :=
    fun j => ⟨⟨j.1, ⟨0, by positivity⟩⟩, rfl⟩
  have hnotlt : ¬ (restrictedKnapsackInv w (wordNeg w) mN α β).totalDegree <
      (coveredPos w (wordNeg w)).card := fun hlt =>
    hgood ⟨wordNeg w, Finset.Subset.rfl, mN, hlt⟩
  have hge : (wordPos w).card ≤ (restrictedKnapsackInv w (wordNeg w) mN α β).totalDegree := by
    rw [coveredPos_wordNeg_eq hw] at hnotlt; omega
  let eP : Fin (wordPos w).card ≃ wordPos w :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (wordPos w))).symm
  have hdeg_lin : (linearInversePoly (F := F) (F' := F')
      (fun j => α (eP j).1) β).totalDegree = (wordPos w).card := by
    have hinj : Function.Injective
        (fun i : Fin d => (⟨i, consistentPosIndex w mN i⟩ : WordVar w)) :=
      fun i₁ i₂ h => congrArg Sigma.fst h
    rw [restrictedKnapsackInv_eq_rename, totalDegree_rename_of_injective hinj,
      coveredPos_wordNeg_eq hw, totalDegree_restrictedLinearInversePoly _ β (wordPos w) eP] at hge
    exact le_antisymm (totalDegree_linearInversePoly_le _ _) hge
  have hrest_eq : restrictedLinearInversePoly (F := F') (F' := F')
      (fun i => algebraMap F F' (α i)) β (wordPos w) =
      restrictedLinearInversePoly (F := F) (F' := F') α β (wordPos w) := by
    refine eq_of_isMultilinear_of_eval_bitPoint_eq
      (isMultilinear_restrictedLinearInversePoly _ _ _)
      (isMultilinear_restrictedLinearInversePoly _ _ _) fun a => ?_
    simp [eval_bitPoint_restrictedLinearInversePoly]
  have htop_ne : (restrictedLinearInversePoly (F := F') (F' := F')
      (fun i => algebraMap F F' (α i)) β (wordPos w)).coeff (subsetDeg (wordPos w)) ≠ 0 := by
    rw [hrest_eq, coeff_subsetDeg_restrictedLinearInversePoly _ β (wordPos w) eP,
      ← totalDegree_linearInversePoly_eq_iff _ hβ]
    exact hdeg_lin
  exact lemma_22_rank_lower_bound_core hw (fun i => algebraMap F F' (α i)) β f hf_ml hf_inv
    htop_ne

end Papers.lipics_icalp_2025_22
