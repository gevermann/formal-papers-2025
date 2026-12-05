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
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.WidthReductionCore
import Cslib.Probability.StatisticalDistance
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width reduction for short block products (Section 7)

This module proves `lem_reduce_short_prod` (`lem:reduce-short-prod`, Section 7 of Lee–Viola,
arXiv:2506.01832) together with its two constituent claims and reusable almost `k`-wise Bernoulli
union-bound lemmas:
- `prob_all_true_almostKWiseBernoulli`: for any `δ`-almost `k`-wise independent `Ber(p)`
  distribution `T` and any set `A` of size `≤ k`, `Pr[∀ j ∈ A, T_j = 1] ≤ p ^ #A + δ`.
- `prob_many_heavy_blocks_le`: union bound for the event that the union `Q(t)` of all blocks
  receiving at least `r` free coordinates has size `> w_blk * (u - 1)`.
- `claim_reduce_junta_size` (`claim:reduce-junta-size`): the spill `I₀` of size `≤ 2 * L` retains
  at most `L` free coordinates with high probability.
- `claim_reduce_input_length` (`claim:reduce-input-length`): blocks receiving `≥ 2 * w` free
  coordinates contribute at most `L` free coordinates in total with high probability.
- `lem_reduce_short_prod` (`lem:reduce-short-prod`): combining both claims with
  `BlockProduct.restrictWithSpill`, a short `(ℓ, 3 * w, 2 * L)`-block product restricts with
  probability `≥ 1 - (1 / 2) ^ L` to an `(ℓ', 2 * w, 2 * L)`-block product with `ℓ' ≤ ℓ`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Almost `k`-wise independent Bernoulli union bounds -/

/-- Under `bernoulliBits n p`, the probability that every coordinate in `A : Finset (Fin n)` equals
`true` is `p ^ A.card`. -/
theorem prob_all_true_bernoulliBits {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin n)) :
    (((bernoulliBits n p).map A.restrict) (fun _ => true)).toReal = p ^ A.card := by
  classical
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
  have hiff : ∀ x : BitString n, ((fun _ : A => true) = A.restrict x) ↔ ∀ j ∈ A, x j = true := by
    intro x
    constructor
    · intro h j hj; exact (congrFun h ⟨j, hj⟩).symm
    · intro h; funext ⟨j, hj⟩; exact (h j hj).symm
  trans ∑ x : BitString n, ∏ j : Fin n,
      if j ∈ A then (if x j = true then p else 0) else (if x j = true then p else 1 - p)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ j ∈ A, x j = true
    · have h1 : (fun _ : A => true) = A.restrict x := (hiff x).mpr hx
      simp only [h1, ↓reduceIte]
      rw [hber x]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A
      · simp [hj, hx j hj]
      · simp [hj]
    · have h1 : ¬ ((fun _ : A => true) = A.restrict x) := mt (hiff x).mp hx
      simp only [h1, ↓reduceIte, ENNReal.toReal_zero]
      push Not at hx
      rcases hx with ⟨j, hjA, hxj⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hjA, hxj]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if j ∈ A then (if b = true then p else 0) else (if b = true then p else 1 - p))]
  have hterm : ∀ j : Fin n,
      (∑ b : Bool, if j ∈ A then (if b = true then p else 0) else (if b = true then p else 1 - p)) =
      if j ∈ A then p else 1 := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hj : j ∈ A <;> simp [hj]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- For any `δ`-almost `k`-wise independent `Ber(p)` distribution `T` and any set `A` with
`A.card ≤ k`, the probability that all coordinates in `A` equal `true` is at most `p ^ A.card +
  δ`. -/
theorem prob_all_true_almostKWiseBernoulli {n k : ℕ} {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {T : PMF (BitString n)}
    (hT : IsAlmostKWiseBernoulli k p δ T)
    (A : Finset (Fin n)) (hAk : A.card ≤ k) :
    (∑ t : BitString n with ∀ j ∈ A, t j = true, (T t).toReal) ≤ p ^ A.card + δ := by
  classical
  have hdist := hT A hAk
  have hpt :
      |((T.map A.restrict) (fun _ => true)).toReal -
        (((bernoulliBits n p).map A.restrict) (fun _ => true)).toReal| ≤
      dist (T.map A.restrict) ((bernoulliBits n p).map A.restrict) := by
    rw [Cslib.Probability.PMF.dist_eq]
    have hsum_ge :
        2 * |((T.map A.restrict) (fun _ => true)).toReal -
              (((bernoulliBits n p).map A.restrict) (fun _ => true)).toReal| ≤
        ∑ v : A → Bool, |((T.map A.restrict) v).toReal -
            (((bernoulliBits n p).map A.restrict) v).toReal| := by
      let u0 : A → Bool := fun _ => true
      have hdiff_sum :
          ∑ v : A → Bool, (((T.map A.restrict) v).toReal -
            (((bernoulliBits n p).map A.restrict) v).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
          Cslib.Probability.PMF.sum_toReal, sub_self]
      have hsplit :
          (((T.map A.restrict) u0).toReal - (((bernoulliBits n p).map A.restrict) u0).toReal) +
          ∑ v ∈ Finset.univ.erase u0,
            (((T.map A.restrict) v).toReal - (((bernoulliBits n p).map A.restrict) v).toReal) =
              0 := by
        rw [Finset.add_sum_erase Finset.univ
          (fun v => ((T.map A.restrict) v).toReal -
            (((bernoulliBits n p).map A.restrict) v).toReal)
          (Finset.mem_univ u0)]
        exact hdiff_sum
      have hrest_ge :
          |((T.map A.restrict) u0).toReal - (((bernoulliBits n p).map A.restrict) u0).toReal| ≤
          ∑ v ∈ Finset.univ.erase u0,
            |((T.map A.restrict) v).toReal - (((bernoulliBits n p).map A.restrict) v).toReal| := by
        have hneg :
            -((T.map A.restrict) u0).toReal + (((bernoulliBits n p).map A.restrict) u0).toReal =
            ∑ v ∈ Finset.univ.erase u0,
              (((T.map A.restrict) v).toReal -
                (((bernoulliBits n p).map A.restrict) v).toReal) := by
          linarith
        calc |((T.map A.restrict) u0).toReal - (((bernoulliBits n p).map A.restrict) u0).toReal|
            = |-(((T.map A.restrict) u0).toReal -
              (((bernoulliBits n p).map A.restrict) u0).toReal)| :=
                (abs_neg _).symm
          _ = |∑ v ∈ Finset.univ.erase u0,
                (((T.map A.restrict) v).toReal -
                  (((bernoulliBits n p).map A.restrict) v).toReal)| := by
                congr 1; linarith
          _ ≤ ∑ v ∈ Finset.univ.erase u0,
                |((T.map A.restrict) v).toReal - (((bernoulliBits n p).map A.restrict) v).toReal| :=
                Finset.abs_sum_le_sum_abs _ _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
      linarith
    linarith
  have hlhs :
      ((T.map A.restrict) (fun _ => true)).toReal =
      ∑ t : BitString n with ∀ j ∈ A, t j = true, (T t).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : ((fun _ : A => true) = A.restrict t) ↔ ∀ j ∈ A, t j = true :=
      ⟨fun h j hj => (congrFun h ⟨j, hj⟩).symm, fun h => funext fun ⟨j, hj⟩ => (h j hj).symm⟩
    by_cases ht : ∀ j ∈ A, t j = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ht)),
        ite_eq_left_of_eq_true _ _ (eq_true ht)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp ht)),
        ite_eq_right_of_eq_false _ _ (eq_false ht), ENNReal.toReal_zero]
  rw [hlhs, prob_all_true_bernoulliBits hp0 hp1 A] at hpt
  have hle := (le_abs_self _).trans (hpt.trans hdist)
  linarith

/-- Reusable union bound for heavy blocks under a `δ`-almost `k`-wise independent `Ber(p)`
distribution `T`: if `B` is an `(ℓ, w_blk, q)`-block product and `heavy t` is the set of blocks
receiving at least `r` free coordinates, then the event that
`Q t := ⋃_{i ∈ heavy t} (B.blocks i ∩ t)` has size strictly larger than `w_blk * (u - 1)` has
probability at most `(ℓ.choose u) * (w_blk.choose r) ^ u * (p ^ (r * u) + δ)` whenever
`r * u ≤ k`. -/
theorem prob_many_heavy_blocks_le {n ℓ w_blk q r u k : ℕ} {G : Type*} [Group G]
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {T : PMF (BitString n)} (hT : IsAlmostKWiseBernoulli k p δ T)
    (B : BlockProduct n ℓ w_blk q G) (hru : r * u ≤ k) :
    (∑ t : BitString n with
        w_blk * (u - 1) <
          ((Finset.univ.filter fun i : Fin ℓ =>
              r ≤ ((B.blocks i).filter fun j => t j = true).card).biUnion
            fun i => (B.blocks i).filter fun j => t j = true).card,
      (T t).toReal) ≤
      (Nat.choose ℓ u : ℝ) * ((Nat.choose w_blk r : ℝ) ^ u) * (p ^ (r * u) + δ) := by
  classical
  let heavy (t : BitString n) : Finset (Fin ℓ) :=
    Finset.univ.filter fun i : Fin ℓ => r ≤ ((B.blocks i).filter fun j => t j = true).card
  let Q (t : BitString n) : Finset (Fin n) :=
    (heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true
  -- Step 1: Any `t` with `w_blk * (u - 1) < (Q t).card` has at least `u` heavy blocks.
  have hheavy_ge : ∀ t : BitString n, w_blk * (u - 1) < (Q t).card → u ≤ (heavy t).card := by
    intro t hQ
    have hcard_Q : (Q t).card ≤ (heavy t).card * w_blk := by
      calc (Q t).card ≤ ∑ i ∈ heavy t, ((B.blocks i).filter fun j => t j = true).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ heavy t, w_blk :=
            Finset.sum_le_sum fun i _ => (Finset.card_filter_le _ _).trans (B.card_blocks i)
        _ = (heavy t).card * w_blk := by simp
    by_contra hlt
    push Not at hlt
    have hle1 : (heavy t).card ≤ u - 1 := by omega
    have hle2 : (heavy t).card * w_blk ≤ (u - 1) * w_blk := Nat.mul_le_mul_right w_blk hle1
    rw [mul_comm (u - 1) w_blk] at hle2
    omega
  -- Step 2: For any `t` with `u ≤ (heavy t).card`, there exist `U ∈ univ.powersetCard u` and
  -- `f : Π i : U, (B.blocks i.1).powersetCard r` whose disjoint union is all-`true` in `t`.
  have hex_witness : ∀ t : BitString n, w_blk * (u - 1) < (Q t).card →
      ∃ U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
        ∃ f : ∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r},
          ∀ i : U, ∀ j ∈ (f i).1, t j = true := by
    intro t hQ
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq (hheavy_ge t hQ)
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU_card⟩, ?_⟩
    have hex_i : ∀ i : U, ∃ S ∈ (B.blocks i.1).powersetCard r, ∀ j ∈ S, t j = true := by
      intro i
      have hi_h : i.1 ∈ heavy t := hU_sub i.2
      have hge : r ≤ ((B.blocks i.1).filter fun j => t j = true).card :=
        (Finset.mem_filter.mp hi_h).2
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub.trans (Finset.filter_subset _ _), hS_card⟩,
        fun j hj => (Finset.mem_filter.mp (hS_sub hj)).2⟩
    choose f hf_mem hf_true using hex_i
    exact ⟨fun i => ⟨f i, hf_mem i⟩, fun i => hf_true i⟩
  -- Step 3: Union bound over `U ∈ univ.powersetCard u` and `f : ∀ i : U, (B.blocks
  -- i.1).powersetCard r`.
  let candSet (U : Finset (Fin ℓ))
      (f : ∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}) : Finset (Fin n) :=
    U.attach.biUnion fun i => (f i).1
  have hcand_card : ∀ (U : Finset (Fin ℓ)) (_hU : U.card = u)
      (f : ∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
      (candSet U f).card = r * u := by
    intro U hU f
    rw [Finset.card_biUnion]
    · have hconst : ∀ i ∈ U.attach, ((f i).1).card = r := fun i _ =>
        (Finset.mem_powersetCard.mp (f i).2).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, hU, smul_eq_mul,
        mul_comm]
    · intro i₁ _ i₂ _ hne
      have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Subtype.ext h)
      exact (B.pairwise_disjoint hne').mono
        (Finset.mem_powersetCard.mp (f i₁).2).1 (Finset.mem_powersetCard.mp (f i₂).2).1
  have hind_le : ∀ t : BitString n,
      (if w_blk * (u - 1) < (Q t).card then (T t).toReal else 0) ≤
      ∑ U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
        ∑ f : (∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
          if ∀ j ∈ candSet U f, t j = true then (T t).toReal else 0 := by
    intro t
    by_cases hQ : w_blk * (u - 1) < (Q t).card
    · simp only [hQ, ↓reduceIte]
      obtain ⟨U, hU, f, hf⟩ := hex_witness t hQ
      have hall : ∀ j ∈ candSet U f, t j = true := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨i, _, hji⟩
        exact hf i j hji
      calc (T t).toReal
          = if ∀ j ∈ candSet U f, t j = true then (T t).toReal else 0 :=
              (ite_eq_left_of_eq_true _ _ (eq_true hall)).symm
        _ ≤ ∑ f' : (∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
              if ∀ j ∈ candSet U f', t j = true then (T t).toReal else 0 :=
              Finset.single_le_sum (f := fun f' =>
                if ∀ j ∈ candSet U f', t j = true then (T t).toReal else 0)
                (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                (Finset.mem_univ f)
        _ ≤ ∑ U' ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
              ∑ f' : (∀ i : U', {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
                if ∀ j ∈ candSet U' f', t j = true then (T t).toReal else 0 :=
              Finset.single_le_sum (f := fun (U' : Finset (Fin ℓ)) =>
                ∑ f' : (∀ i : U', {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
                  if ∀ j ∈ candSet U' f', t j = true then (T t).toReal else 0)
                (fun U' _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hU
    · simp only [hQ, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc (∑ t : BitString n with w_blk * (u - 1) < (Q t).card, (T t).toReal)
      = ∑ t : BitString n, if w_blk * (u - 1) < (Q t).card then (T t).toReal else 0 :=
          Finset.sum_filter _ _
    _ ≤ ∑ t : BitString n, ∑ U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
          ∑ f : (∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
            if ∀ j ∈ candSet U f, t j = true then (T t).toReal else 0 :=
          Finset.sum_le_sum fun t _ => hind_le t
    _ = ∑ U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
          ∑ f : (∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
            ∑ t : BitString n with ∀ j ∈ candSet U f, t j = true, (T t).toReal := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
          ∑ _f : (∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}),
            (p ^ (r * u) + δ) := by
          refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun f _ => ?_
          have hcard : (candSet U f).card = r * u :=
            hcand_card U (Finset.mem_powersetCard.mp hU).2 f
          have hprob := prob_all_true_almostKWiseBernoulli hp0 hp1 hT (candSet U f) (hcard ▸ hru)
          rwa [hcard] at hprob
    _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard u,
          ((Nat.choose w_blk r : ℝ) ^ u) * (p ^ (r * u) + δ) := by
          refine Finset.sum_le_sum fun U hU => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hnn : 0 ≤ p ^ (r * u) + δ := by
            have h0 : 0 ≤ (∑ t : BitString n with ∀ j ∈ (∅ : Finset (Fin n)), t j =
              true, (T t).toReal) :=
              Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
            have hdist := hT ∅ (by simp)
            have hδ0 : 0 ≤ δ := dist_nonneg.trans hdist
            positivity
          refine mul_le_mul_of_nonneg_right ?_ hnn
          have hcard_f :
              Fintype.card (∀ i : U, {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}) ≤
              (Nat.choose w_blk r) ^ u := by
            rw [Fintype.card_pi]
            have hUcard : U.card = u := (Finset.mem_powersetCard.mp hU).2
            calc ∏ i : U, Fintype.card {S : Finset (Fin n) // S ∈ (B.blocks i.1).powersetCard r}
                = ∏ i : U, ((B.blocks i.1).card).choose r := by
                    refine Finset.prod_congr rfl fun i _ => ?_
                    rw [Fintype.card_coe, Finset.card_powersetCard]
              _ ≤ ∏ _i : U, w_blk.choose r :=
                    Finset.prod_le_prod (fun i _ => Nat.choose_le_choose r (B.card_blocks i.1))
              _ = (w_blk.choose r) ^ u := by simp [hUcard]
          exact_mod_cast hcard_f
    _ = (Nat.choose ℓ u : ℝ) * ((Nat.choose w_blk r : ℝ) ^ u) * (p ^ (r * u) + δ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]

/-! ### Section 7: `claim:reduce-junta-size`, `claim:reduce-input-length`,
  `lem:reduce-short-prod` -/

/-- **Claim `claim:reduce-junta-size`** (Section 7): under a `δ`-almost `k`-wise independent
`Ber(p)` distribution `T` with `p ≤ 2 ^ (-22)`, `L ≤ k`, and `δ ≤ p ^ L`, a spill set `I₀` of size
at most `2 * L` retains at most `L` free coordinates except with probability at most
`(1 / 2) * (1 / 2) ^ L`. -/
theorem claim_reduce_junta_size {n L k : ℕ} {p δ : ℝ}
    (hL : 1 ≤ L) (hLk : L ≤ k)
    (hp0 : 0 ≤ p) (hp : p ≤ (2 : ℝ) ^ (-(22 : ℤ))) (hδ : δ ≤ p ^ L)
    {T : PMF (BitString n)} (hT : IsAlmostKWiseBernoulli k p δ T)
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card ≤ 2 * L) :
    (∑ t : BitString n with L < (I₀.filter fun j => t j = true).card, (T t).toReal) ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
  classical
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hind_le : ∀ t : BitString n,
      (if L < (I₀.filter fun j => t j = true).card then (T t).toReal else 0) ≤
      ∑ A ∈ I₀.powersetCard L, if ∀ j ∈ A, t j = true then (T t).toReal else 0 := by
    intro t
    by_cases hgt : L < (I₀.filter fun j => t j = true).card
    · simp only [hgt, ↓reduceIte]
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt)
      have hA_mem : A ∈ I₀.powersetCard L :=
        Finset.mem_powersetCard.mpr ⟨hA_sub.trans (Finset.filter_subset _ _), hA_card⟩
      have hall : ∀ j ∈ A, t j = true := fun j hj => (Finset.mem_filter.mp (hA_sub hj)).2
      calc (T t).toReal
          = if ∀ j ∈ A, t j = true then (T t).toReal else 0 :=
              (ite_eq_left_of_eq_true _ _ (eq_true hall)).symm
        _ ≤ ∑ A' ∈ I₀.powersetCard L, if ∀ j ∈ A', t j = true then (T t).toReal else 0 :=
              Finset.single_le_sum (f := fun A' =>
                if ∀ j ∈ A', t j = true then (T t).toReal else 0)
                (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hA_mem
    · simp only [hgt, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hunion :
      (∑ t : BitString n with L < (I₀.filter fun j => t j = true).card, (T t).toReal) ≤
      (Nat.choose I₀.card L : ℝ) * (p ^ L + δ) := by
    calc (∑ t : BitString n with L < (I₀.filter fun j => t j = true).card, (T t).toReal)
        = ∑ t : BitString n, if L < (I₀.filter fun j => t j = true).card then (T t).toReal else 0 :=
            Finset.sum_filter _ _
      _ ≤ ∑ t : BitString n, ∑ A ∈ I₀.powersetCard L,
            if ∀ j ∈ A, t j = true then (T t).toReal else 0 :=
            Finset.sum_le_sum fun t _ => hind_le t
      _ = ∑ A ∈ I₀.powersetCard L, ∑ t : BitString n with ∀ j ∈ A, t j = true, (T t).toReal := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _A ∈ I₀.powersetCard L, (p ^ L + δ) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAc : A.card = L := (Finset.mem_powersetCard.mp hA).2
            have hprob := prob_all_true_almostKWiseBernoulli hp0 hp1 hT A (hAc ▸ hLk)
            rwa [hAc] at hprob
      _ = (Nat.choose I₀.card L : ℝ) * (p ^ L + δ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  refine hunion.trans ?_
  have hchoose : (Nat.choose I₀.card L : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
    have h1 : I₀.card.choose L ≤ 2 ^ I₀.card := by
      have := Nat.sum_range_choose I₀.card
      by_cases hle : L ≤ I₀.card
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans_eq this
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle)]; exact Nat.zero_le _
    have h2 : 2 ^ I₀.card ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) hI₀
    exact_mod_cast h1.trans h2
  have hpL : p ^ L ≤ ((2 : ℝ) ^ (-(22 : ℤ))) ^ L := pow_le_pow_left₀ hp0 hp L
  have hsum_le : p ^ L + δ ≤ 2 * ((2 : ℝ) ^ (-(22 : ℤ))) ^ L := by linarith
  have hnn : 0 ≤ p ^ L + δ := by
    have hδ0 : 0 ≤ δ := dist_nonneg.trans (hT ∅ (by simp))
    positivity
  calc (Nat.choose I₀.card L : ℝ) * (p ^ L + δ)
      ≤ (2 : ℝ) ^ (2 * L) * (2 * ((2 : ℝ) ^ (-(22 : ℤ))) ^ L) :=
          mul_le_mul hchoose hsum_le hnn (by positivity)
    _ = 2 * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (-(22 : ℤ))) ^ L := by rw [pow_mul, mul_pow]; ring
    _ = 2 * ((2 : ℝ) ^ (-(20 : ℤ))) ^ L := by congr 2; norm_num
    _ ≤ 2 * ((1 / 2 : ℝ) ^ 3) ^ L := by gcongr; norm_num
    _ = 2 * ((1 / 2 : ℝ) ^ 2) ^ L * (1 / 2 : ℝ) ^ L := by
          rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, show 2 * L + L = 3 * L by ring]
    _ ≤ 2 * ((1 / 2 : ℝ) ^ 2) ^ 1 * (1 / 2 : ℝ) ^ L := by
          have h1 : ((1 / 2 : ℝ) ^ 2) ^ L ≤ ((1 / 2 : ℝ) ^ 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (by positivity)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by norm_num

/-- **Claim `claim:reduce-input-length`** (Section 7): for any `(ℓ, 3 * w, q)`-block product `B`
with `ℓ ≤ m ^ 5 * 2 ^ (30 * w)` and `m ≤ 2 ^ w`, under a `δ`-almost `k`-wise independent `Ber(p)`
distribution `T` with `p ≤ 2 ^ (-22)`, `u := L / (3 * w) + 1`, `2 * w * u ≤ k`, and
`δ ≤ p ^ (2 * w * u)`, the union `Q(t)` of all blocks receiving at least `2 * w` free coordinates
has size at most `L` except with probability at most `(1 / 2) * (1 / 2) ^ L`. -/
theorem claim_reduce_input_length {n ℓ w q m L k : ℕ} {G : Type*} [Group G]
    {p δ : ℝ} (hw : 1 ≤ w) (hL : 1 ≤ L)
    (hm : m ≤ 2 ^ w) (hℓ : ℓ ≤ m ^ 5 * 2 ^ (30 * w))
    (hk : 2 * w * (L / (3 * w) + 1) ≤ k)
    (hp0 : 0 ≤ p) (hp : p ≤ (2 : ℝ) ^ (-(22 : ℤ)))
    (hδ : δ ≤ p ^ (2 * w * (L / (3 * w) + 1)))
    {T : PMF (BitString n)} (hT : IsAlmostKWiseBernoulli k p δ T)
    (B : BlockProduct n ℓ (3 * w) q G) :
    (∑ t : BitString n with
        L < ((Finset.univ.filter fun i : Fin ℓ =>
              2 * w ≤ ((B.blocks i).filter fun j => t j = true).card).biUnion
            fun i => (B.blocks i).filter fun j => t j = true).card,
      (T t).toReal) ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by
  classical
  let u : ℕ := L / (3 * w) + 1
  have hu_pos : 1 ≤ u := Nat.succ_le_succ (Nat.zero_le _)
  have hdiv_le : 3 * w * (u - 1) ≤ L := by
    dsimp [u]
    exact Nat.mul_div_le L (3 * w)
  have hdiv_gt : L < 3 * w * u := by
    dsimp [u]
    have hpos : 0 < 3 * w := by omega
    have h1 := Nat.div_add_mod L (3 * w)
    have h2 := Nat.mod_lt L hpos
    rw [Nat.mul_add, mul_one]; omega
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hsub :
      (∑ t : BitString n with
          L < ((Finset.univ.filter fun i : Fin ℓ =>
                2 * w ≤ ((B.blocks i).filter fun j => t j = true).card).biUnion
              fun i => (B.blocks i).filter fun j => t j = true).card,
        (T t).toReal) ≤
      ∑ t : BitString n with
          3 * w * (u - 1) < ((Finset.univ.filter fun i : Fin ℓ =>
                2 * w ≤ ((B.blocks i).filter fun j => t j = true).card).biUnion
              fun i => (B.blocks i).filter fun j => t j = true).card,
        (T t).toReal := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, lt_of_le_of_lt hdiv_le ht.2⟩
  refine hsub.trans ((prob_many_heavy_blocks_le (r := 2 * w) (u := u) hp0 hp1 hT B hk).trans ?_)
  have hℓ_bound : (ℓ : ℝ) ≤ (2 : ℝ) ^ (35 * w) := by
    have h1 : m ^ 5 ≤ (2 ^ w) ^ 5 := Nat.pow_le_pow_left hm 5
    have h2 : ℓ ≤ 2 ^ (35 * w) := calc
      ℓ ≤ m ^ 5 * 2 ^ (30 * w) := hℓ
      _ ≤ (2 ^ w) ^ 5 * 2 ^ (30 * w) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (35 * w) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast h2
  have hchoose_ℓ : (Nat.choose ℓ u : ℝ) ≤ ((2 : ℝ) ^ (35 * w)) ^ u := by
    have h1 : (Nat.choose ℓ u : ℝ) ≤ (ℓ : ℝ) ^ u := by
      have hf : (1 : ℝ) ≤ (u.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u
      exact (Nat.choose_le_pow_div u ℓ).trans (div_le_self (by positivity) hf)
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_bound u)
  have hchoose_w : ((Nat.choose (3 * w) (2 * w) : ℝ) ^ u) ≤ ((2 : ℝ) ^ (3 * w)) ^ u := by
    have h1 : Nat.choose (3 * w) (2 * w) ≤ 2 ^ (3 * w) := by
      have := Nat.sum_range_choose (3 * w)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))).trans_eq this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) u
  have hδ_nn : 0 ≤ p ^ (2 * w * u) + δ := by
    have hδ0 : 0 ≤ δ := dist_nonneg.trans (hT ∅ (by simp))
    positivity
  have hp_bound : p ^ (2 * w * u) + δ ≤ 2 * ((2 : ℝ) ^ (-(22 : ℤ))) ^ (2 * w * u) := by
    have hp1' : p ^ (2 * w * u) ≤ ((2 : ℝ) ^ (-(22 : ℤ))) ^ (2 * w * u) :=
      pow_le_pow_left₀ hp0 hp _
    linarith
  have hprod_le :
      (Nat.choose ℓ u : ℝ) * ((Nat.choose (3 * w) (2 * w) : ℝ) ^ u) * (p ^ (2 * w * u) + δ) ≤
      ((2 : ℝ) ^ (35 * w)) ^ u * ((2 : ℝ) ^ (3 * w)) ^ u *
        (2 * ((2 : ℝ) ^ (-(22 : ℤ))) ^ (2 * w * u)) := by
    have hmul1 :
        (Nat.choose ℓ u : ℝ) * ((Nat.choose (3 * w) (2 * w) : ℝ) ^ u) ≤
        ((2 : ℝ) ^ (35 * w)) ^ u * ((2 : ℝ) ^ (3 * w)) ^ u :=
      mul_le_mul hchoose_ℓ hchoose_w (by positivity) (by positivity)
    exact mul_le_mul hmul1 hp_bound hδ_nn (by positivity)
  refine hprod_le.trans ?_
  have hbase :
      ((2 : ℝ) ^ (35 * w)) ^ u * ((2 : ℝ) ^ (3 * w)) ^ u *
        (2 * ((2 : ℝ) ^ (-(22 : ℤ))) ^ (2 * w * u)) =
      2 * ((1 / 2 : ℝ) ^ (6 * w * u)) := by
    have h2 : ((2 : ℝ) ^ (-(22 : ℤ))) ^ (2 * w * u) = ((2 : ℝ) ^ (-(44 : ℤ))) ^ (w * u) := by
      rw [show 2 * w * u = 2 * (w * u) by ring, pow_mul]
      congr 1; norm_num
    have h35 : ((2 : ℝ) ^ (35 * w)) ^ u = ((2 : ℝ) ^ 35) ^ (w * u) := by
      rw [← pow_mul, mul_assoc, pow_mul]
    have h3 : ((2 : ℝ) ^ (3 * w)) ^ u = ((2 : ℝ) ^ 3) ^ (w * u) := by
      rw [← pow_mul, mul_assoc, pow_mul]
    have h6 : (1 / 2 : ℝ) ^ (6 * w * u) = ((1 / 2 : ℝ) ^ 6) ^ (w * u) := by
      rw [mul_assoc, pow_mul]
    rw [h2, h35, h3, h6]
    calc ((2 : ℝ) ^ 35) ^ (w * u) * ((2 : ℝ) ^ 3) ^ (w * u) *
          (2 * ((2 : ℝ) ^ (-(44 : ℤ))) ^ (w * u))
        = 2 * (((2 : ℝ) ^ 35 * (2 : ℝ) ^ 3 * (2 : ℝ) ^ (-(44 : ℤ))) ^ (w * u)) := by
            rw [mul_pow, mul_pow]; ring
      _ = 2 * ((1 / 2 : ℝ) ^ 6) ^ (w * u) := by congr 2; norm_num
  rw [hbase]
  have hexp : L + 2 ≤ 6 * w * u := by
    have hwu : 1 ≤ w * u := Nat.mul_pos hw hu_pos
    have : 3 * w * u + 3 * w * u = 6 * w * u := by ring
    omega
  calc 2 * ((1 / 2 : ℝ) ^ (6 * w * u))
      ≤ 2 * ((1 / 2 : ℝ) ^ (L + 2)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp) (by norm_num)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L := by rw [pow_add]; norm_num; ring

/-- **Lemma `lem:reduce-short-prod`** (Section 7, width reduction for short block products):
under a `δ`-almost `k`-wise independent `Ber(p)` distribution `T` with `p ≤ 2 ^ (-22)`,
`max L (2 * w * (L / (3 * w) + 1)) ≤ k`, and `δ ≤ p ^ max L (2 * w * (L / (3 * w) + 1))`,
any `(ℓ, 3 * w, 2 * L)`-block product `B` with `ℓ ≤ m ^ 5 * 2 ^ (30 * w)` and `m ≤ 2 ^ w`
restricts with probability at least `1 - (1 / 2) ^ L` over `T` (for EVERY shift `d`) to a
`(keep.card, 2 * w, 2 * L)`-block product with `keep.card ≤ ℓ`. -/
theorem lem_reduce_short_prod {n ℓ w m L k : ℕ} {G : Type*} [Group G]
    {p δ : ℝ} (hw : 1 ≤ w) (hL : 1 ≤ L)
    (hm : m ≤ 2 ^ w) (hℓ : ℓ ≤ m ^ 5 * 2 ^ (30 * w))
    (hk : max L (2 * w * (L / (3 * w) + 1)) ≤ k)
    (hp0 : 0 ≤ p) (hp : p ≤ (2 : ℝ) ^ (-(22 : ℤ)))
    (hδ : δ ≤ p ^ max L (2 * w * (L / (3 * w) + 1)))
    {T : PMF (BitString n)} (hT : IsAlmostKWiseBernoulli k p δ T)
    (B : BlockProduct n ℓ (3 * w) (2 * L) G) :
    let heavy (t : BitString n) : Finset (Fin ℓ) :=
      Finset.univ.filter fun i : Fin ℓ => 2 * w ≤ ((B.blocks i).filter fun j => t j = true).card
    let good (t : BitString n) : Prop :=
      (B.spill.filter fun j => t j = true).card ≤ L ∧
      ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card ≤ L
    (∑ t : BitString n with ¬ good t, (T t).toReal) ≤ (1 / 2 : ℝ) ^ L ∧
    ∀ (d t : BitString n), good t →
      ∃ (ℓ' : ℕ) (B' : BlockProduct n ℓ' (2 * w) (2 * L) G),
        ℓ' ≤ ℓ ∧ ∀ x : BitString n, B'.eval x = B.eval (restrictAssign d t x) := by
  classical
  intro heavy good
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hLk : L ≤ k := (le_max_left _ _).trans hk
  have huk : 2 * w * (L / (3 * w) + 1) ≤ k := (le_max_right _ _).trans hk
  have hδL : δ ≤ p ^ L := hδ.trans (pow_le_pow_of_le_one hp0 hp1 (le_max_left _ _))
  have hδu : δ ≤ p ^ (2 * w * (L / (3 * w) + 1)) :=
    hδ.trans (pow_le_pow_of_le_one hp0 hp1 (le_max_right _ _))
  constructor
  · have hsp := claim_reduce_junta_size hL hLk hp0 hp hδL hT B.spill B.card_spill
    have hbl := claim_reduce_input_length hw hL hm hℓ huk hp0 hp hδu hT B
    have hbad_le :
        (∑ t : BitString n with ¬ good t, (T t).toReal) ≤
        (∑ t : BitString n with L < (B.spill.filter fun j => t j = true).card, (T t).toReal) +
        (∑ t : BitString n with
          L < ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card,
          (T t).toReal) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases h1 : (B.spill.filter fun j => t j = true).card ≤ L
      · by_cases h2 :
            ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card ≤ L
        · have hg : good t := ⟨h1, h2⟩
          simp only [hg, not_true_eq_false, ↓reduceIte]
          have : 0 ≤ (if L < (B.spill.filter fun j => t j = true).card then (T t).toReal else 0) +
              (if L < ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card
                then (T t).toReal else 0) := by
            apply add_nonneg <;> (split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          exact this
        · have hng : ¬ good t := fun hg => h2 hg.2
          have h2' : L < ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j =
            true).card :=
            not_le.mp h2
          simp only [hng, not_false_eq_true, h2', ↓reduceIte]
          have : 0 ≤ if L < (B.spill.filter fun j => t j = true).card then (T t).toReal else 0 := by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          linarith
      · have hng : ¬ good t := fun hg => h1 hg.1
        have h1' : L < (B.spill.filter fun j => t j = true).card := not_le.mp h1
        simp only [hng, not_false_eq_true, h1', ↓reduceIte]
        have : 0 ≤ if L < ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card
            then (T t).toReal else 0 := by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        linarith
    linarith
  · intro d t ⟨hsp_le, hQ_le⟩
    let keep : Finset (Fin ℓ) := Finset.univ \ heavy t
    have hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ 2 * w := by
      intro i hi
      have hnot : i ∉ heavy t := (Finset.mem_sdiff.mp hi).2
      have hlt : ((B.blocks i).filter fun j => t j = true).card < 2 * w := by
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      exact Nat.le_of_lt hlt
    have hsdiff_eq : Finset.univ \ keep = heavy t := by
      ext i; simp [keep]
    have hspill_q :
        (((B.spill.filter fun j => t j = true) ∪
          (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤
        2 * L := by
      rw [hsdiff_eq]
      exact (Finset.card_union_le _ _).trans (by omega)
    refine ⟨keep.card, B.restrictWithSpill d t keep hkeep_w hspill_q, ?_, fun x =>
      B.eval_restrictWithSpill d t keep hkeep_w hspill_q x⟩
    exact (Finset.card_le_univ keep).trans (by simp)

/-- Strengthened form of `lem_reduce_short_prod` additionally tracking `spillDepCount`:
on every good restriction `t`, each dropped heavy block contributes at least `2 * w` disjoint
free bits to the `≤ L`-bit union `Q`, so at most `L / (2 * w)` blocks are dropped and
`B'.spillDepCount ≤ B.spillDepCount + L / (2 * w)`. -/
theorem lem_reduce_short_prod_spillDep {n ℓ w m L k : ℕ} {G : Type*} [Group G]
    {p δ : ℝ} (hw : 1 ≤ w) (hL : 1 ≤ L)
    (hm : m ≤ 2 ^ w) (hℓ : ℓ ≤ m ^ 5 * 2 ^ (30 * w))
    (hk : max L (2 * w * (L / (3 * w) + 1)) ≤ k)
    (hp0 : 0 ≤ p) (hp : p ≤ (2 : ℝ) ^ (-(22 : ℤ)))
    (hδ : δ ≤ p ^ max L (2 * w * (L / (3 * w) + 1)))
    {T : PMF (BitString n)} (hT : IsAlmostKWiseBernoulli k p δ T)
    (B : BlockProduct n ℓ (3 * w) (2 * L) G) :
    let heavy (t : BitString n) : Finset (Fin ℓ) :=
      Finset.univ.filter fun i : Fin ℓ => 2 * w ≤ ((B.blocks i).filter fun j => t j = true).card
    let good (t : BitString n) : Prop :=
      (B.spill.filter fun j => t j = true).card ≤ L ∧
      ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card ≤ L
    (∑ t : BitString n with ¬ good t, (T t).toReal) ≤ (1 / 2 : ℝ) ^ L ∧
    ∀ (d t : BitString n), good t →
      ∃ (ℓ' : ℕ) (B' : BlockProduct n ℓ' (2 * w) (2 * L) G),
        ℓ' ≤ ℓ ∧ B'.spillDepCount ≤ B.spillDepCount + L / (2 * w) ∧
        ∀ x : BitString n, B'.eval x = B.eval (restrictAssign d t x) := by
  classical
  intro heavy good
  refine ⟨(lem_reduce_short_prod hw hL hm hℓ hk hp0 hp hδ hT B).1, fun d t ⟨hsp_le, hQ_le⟩ => ?_⟩
  let keep : Finset (Fin ℓ) := Finset.univ \ heavy t
  have hkeep_w : ∀ i ∈ keep, ((B.blocks i).filter fun j => t j = true).card ≤ 2 * w := by
    intro i hi
    have hnot : i ∉ heavy t := (Finset.mem_sdiff.mp hi).2
    have hlt : ((B.blocks i).filter fun j => t j = true).card < 2 * w := by
      by_contra hge; push Not at hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact Nat.le_of_lt hlt
  have hsdiff_eq : Finset.univ \ keep = heavy t := by ext i; simp [keep]
  have hspill_q :
      (((B.spill.filter fun j => t j = true) ∪
        (Finset.univ \ keep).biUnion fun i => (B.blocks i).filter fun j => t j = true).card) ≤
      2 * L := by
    rw [hsdiff_eq]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hheavy_card : (heavy t).card ≤ L / (2 * w) := by
    have hdisj : Set.PairwiseDisjoint (heavy t : Set (Fin ℓ))
        (fun i => (B.blocks i).filter fun j => t j = true) := fun i₁ _ i₂ _ hne =>
      (B.pairwise_disjoint hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum : (heavy t).card * (2 * w) ≤
        ((heavy t).biUnion fun i => (B.blocks i).filter fun j => t j = true).card := by
      rw [Finset.card_biUnion hdisj]
      calc (heavy t).card * (2 * w)
          = ∑ _i ∈ heavy t, 2 * w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ heavy t, ((B.blocks i).filter fun j => t j = true).card :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (hsum.trans hQ_le)
  have hsd : (B.restrictWithSpill d t keep hkeep_w hspill_q).spillDepCount ≤
      B.spillDepCount + L / (2 * w) := by
    have h1 := B.spillDepCount_restrictWithSpill_le d t keep hkeep_w hspill_q
    have h2 : ((Finset.univ \ keep).filter fun i =>
        ((B.blocks i).filter fun j => t j = true).Nonempty).card ≤ (heavy t).card := by
      rw [hsdiff_eq]; exact Finset.card_filter_le _ _
    omega
  exact ⟨keep.card, B.restrictWithSpill d t keep hkeep_w hspill_q,
    (Finset.card_le_univ keep).trans (by simp), hsd,
    fun x => B.eval_restrictWithSpill d t keep hkeep_w hspill_q x⟩

end Papers.arxiv_2506_01832
