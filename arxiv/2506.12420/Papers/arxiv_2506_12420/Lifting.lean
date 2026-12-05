module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Deterministic
   Lifting Theorems for One-Way Number-on-Forehead Communication", arXiv:2506.12420,
   https://arxiv.org/abs/2506.12420. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12420.Bipartite
public import Papers.arxiv_2506_12420.Defs
public import Papers.arxiv_2506_12420.Disperser
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic one-way NOF lifting theorem and separation applications

This module formalizes the main lifting theorem and its two communication separations from
arXiv:2506.12420:

- **Main Lifting Theorem (`Introduction.tex:42-47`, `proof.tex:12-70`, Theorem `main_theorem`)**:
  - `occ_le_two_mul_occNOF_add_two` and `main_theorem_universal`: for prime `q`, `k ≥ 1`,
    `r ≥ 2 ^ (k + 1)`, and `(k - 1) ^ 2 < q` (in particular `4 * k ^ 2 < q`), every Boolean
    function `f : ZMod q → ZMod q → Bool` satisfies
    `occ f ≤ 2 * occNOF (liftNOF f (gipField q r k)) + 2`,
    `occ f ≤ 4 * occNOF (liftNOF f (gipField q r k))`, and
    `occNOF (liftNOF f (gipField q r k)) ≤ occ f`.
  - `main_theorem_all_primes`: for every prime `q`, `k ≥ 1`, `r ≥ 2 ^ (k + 1)`,
    `occ f ≤ max 4 (Nat.clog 2 ((k - 1) ^ 2)) * occNOF (liftNOF f (gipField q r k))` and
    `occNOF (liftNOF f (gipField q r k)) ≤ occ f`.
- **Application 1 (`Introduction.tex:62-64`): Deterministic vs. Randomized One-Way NOF Separation**:
  `det_vs_rand_oneWayNOF_separation`: `EQ ∘ GIP_{q,r}^k` has deterministic one-way NOF complexity
  `Ω(log q)` (`Nat.clog 2 q ≤ 4 * occNOF` for `(k - 1) ^ 2 < q`, and `Ω_k(log q)` for all primes
  `q`) and public-coin randomized one-way NOF complexity at most `2` bits at error `1 / 3`
  (in fact `t` bits at one-sided error `(1 / 2) ^ t`).
- **Application 2 (`Introduction.tex:82-84`): One-Round vs. Two-Round Deterministic NOF
  Separation**: `oneRound_vs_twoRound_NOF_separation`: `Ind ∘ GIP_{q,r}^k` has deterministic
  one-way NOF complexity `Ω(log q)` (`Nat.log 2 q ≤ 4 * occNOF` for `(k - 1) ^ 2 < q`, and
  `Ω_k(log q)` for all primes `q`) and deterministic two-round NOF complexity at most
  `Nat.clog 2 (Nat.log 2 q) + 1`.
-/

public section

namespace Papers.arxiv_2506_12420

open Finset
open Cslib (BitString RandomizedCost)
open Cslib.Communication
open Cslib.Probability

/-! ## Theorem `main_theorem` (`Introduction.tex:42-47`, `proof.tex:12-70`) -/

section MainLiftingTheorem

variable {q r k : ℕ} [Fact (Nat.Prime q)]

/-- Core lower bound of Theorem `main_theorem` on any single protocol:
if `q` is prime, `k ≥ 1`, `r ≥ 2 ^ (k + 1)`, `(k - 1) ^ 2 < q`, and `p` computes
`liftNOF f (gipField q r k)`, then `numDistinctRows f < 2 ^ (2 * p.depth + 2)`. -/
private theorem numDistinctRows_lt_of_oneWayNOF (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r)
    (hkq2 : (k - 1) ^ 2 < q) (f : ZMod q → ZMod q → Bool)
    (p : OneWayNOF (LiftedInput k (Fin r → ZMod q) (ZMod q)) Bool 0)
    (hp : p.run = liftNOF f (gipField q r k)) :
    numDistinctRows f < 2 ^ (2 * p.depth + 2) := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  by_contra hge
  push Not at hge
  set c := p.depth
  obtain ⟨Zset, hZcard, hZdist⟩ := exists_pairwiseDistinctRows_card_eq f
  have hZ_ge4 : 4 ≤ #Zset := by
    have h4 : 4 ≤ 2 ^ (2 * c + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * c + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hZ_ge2 : 2 ≤ #Zset := by omega
  have hZ_le_q : #Zset ≤ q := (Finset.card_le_univ Zset).trans_eq (ZMod.card q)
  -- Step 1: pigeonhole over leaves `t : Fin p.leafCount` on `(Fin k → Fin r → ZMod q) × Zset`.
  let Xdom := (Finset.univ : Finset (Fin k → Fin r → ZMod q))
  let Ω := Xdom ×ˢ Zset
  have hΩcard : #Ω = Fintype.card (Fin k → Fin r → ZMod q) * #Zset := by
    rw [Finset.card_product, Finset.card_univ]
  have hlc_pos : 0 < p.leafCount := p.leafCount_pos
  have hlc_le : p.leafCount ≤ 2 ^ c := p.leafCount_le_two_pow_depth
  have hsum_fib : ∑ t : Fin p.leafCount,
      #(Ω.filter fun u => p.leaf (mkLiftedInput u.1 u.2) = t) = #Ω := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨p.leaf (mkLiftedInput u.1 u.2), hu, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex_leaf : ∃ t : Fin p.leafCount,
      #Ω ≤ p.leafCount * #(Ω.filter fun u => p.leaf (mkLiftedInput u.1 u.2) = t) := by
    by_contra hno
    push Not at hno
    have hlt_sum : ∑ t : Fin p.leafCount,
        (p.leafCount * #(Ω.filter fun u => p.leaf (mkLiftedInput u.1 u.2) = t)) <
        ∑ _t : Fin p.leafCount, #Ω :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlc_pos⟩⟩) fun t _ => hno t
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt_sum
    omega
  obtain ⟨t, ht_card⟩ := hex_leaf
  let A : Finset ((Fin k → Fin r → ZMod q) × ZMod q) :=
    Ω.filter fun u => p.leaf (mkLiftedInput u.1 u.2) = t
  have hA_sub : A ⊆ Finset.univ ×ˢ Zset := Finset.filter_subset _ _
  have hA_size : 2 * (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) * Real.sqrt (#Zset : ℝ) ≤
      (#A : ℝ) := by
    have h2c : 2 * (2 : ℝ) ^ c ≤ Real.sqrt (#Zset : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow_eq : (2 * (2 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ (2 * c + 2) := by
        rw [mul_pow, ← pow_mul, mul_comm c 2, pow_add]
        norm_num
        ring
      rw [hpow_eq]
      exact_mod_cast (hZcard.symm ▸ hge)
    have hnat : Fintype.card (Fin k → Fin r → ZMod q) * #Zset ≤ 2 ^ c * #A := by
      rw [← hΩcard]
      exact ht_card.trans (Nat.mul_le_mul_right _ hlc_le)
    have hreal : (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) * (#Zset : ℝ) ≤
        (2 : ℝ) ^ c * (#A : ℝ) := by exact_mod_cast hnat
    have hsqrt_sq : Real.sqrt (#Zset : ℝ) * Real.sqrt (#Zset : ℝ) = (#Zset : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hmul : (2 : ℝ) ^ c * (2 * (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) *
        Real.sqrt (#Zset : ℝ)) ≤ (2 : ℝ) ^ c * (#A : ℝ) := by
      calc (2 : ℝ) ^ c * (2 * (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) *
            Real.sqrt (#Zset : ℝ))
          = (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) *
              ((2 * (2 : ℝ) ^ c) * Real.sqrt (#Zset : ℝ)) := by ring
        _ ≤ (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) *
              (Real.sqrt (#Zset : ℝ) * Real.sqrt (#Zset : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2c (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
        _ = (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) * (#Zset : ℝ) := by rw [hsqrt_sq]
        _ ≤ (2 : ℝ) ^ c * (#A : ℝ) := hreal
    exact le_of_mul_le_mul_left hmul (by positivity)
  -- Step 2: apply Lemma `lemma:large_intersection` to obtain distinct `z₀, z₁ ∈ Zset`.
  obtain ⟨z₀, hz₀, z₁, hz₁, hne, hS_real⟩ := exists_large_intersection hA_sub hZ_ge2 hA_size
  let S : Finset (Fin k → Fin r → ZMod q) :=
    Finset.univ.filter fun x => (x, z₀) ∈ A ∧ (x, z₁) ∈ A
  have hcardX : Fintype.card (Fin k → Fin r → ZMod q) = q ^ (r * k) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul]
  have hrk_pos : 1 ≤ r * k := Nat.mul_pos (le_trans Nat.one_le_two_pow hr) hk
  have hS_size : q ^ (r * k - 1) ≤ #S := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
    have hZ_pos : (0 : ℝ) < (#Zset : ℝ) := by exact_mod_cast (by omega : 0 < #Zset)
    have hle_q : (q : ℝ) ^ (r * k - 1) ≤
        (Fintype.card (Fin k → Fin r → ZMod q) : ℝ) / (#Zset : ℝ) := by
      rw [hcardX, Nat.cast_pow, le_div_iff₀ hZ_pos]
      have hpow : (q : ℝ) ^ (r * k) = (q : ℝ) ^ (r * k - 1) * (q : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hrk_pos]
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hZ_le_q) (by positivity)
    exact_mod_cast (hle_q.trans hS_real)
  -- Step 3: verify `(S : Set _)` is a cylinder intersection.
  have hS_eq : (S : Set (Fin k → Fin r → ZMod q)) =
      {x | p.leaf (mkLiftedInput x z₀) = t} ∩ {x | p.leaf (mkLiftedInput x z₁) = t} := by
    ext x
    simp only [Finset.mem_coe, S, A, Ω, Xdom, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Set.mem_inter_iff, Set.mem_ofPred_eq, hz₀, hz₁]
  have hS_cyl : NOF.IsCylinderIntersection (X := fun _ : Fin k => Fin r → ZMod q) (S : Set _) := by
    rw [hS_eq]
    exact OneWayNOF.isCylinderIntersection_inter
      (p.isCylinderIntersection_mkLiftedInput_leaf t z₀)
      (p.isCylinderIntersection_mkLiftedInput_leaf t z₁)
  -- Step 4: pick `v` separating `z₀, z₁` and invoke Lemma `disperser` (`gip_disperser_sharp`).
  obtain ⟨v, hv⟩ := (pairwiseDistinctRows_iff.mp hZdist) z₀ hz₀ z₁ hz₁ hne
  have hdisp := gip_disperser_sharp hk hr hS_cyl hS_size v
  have hdisp_pos : 0 < (1 : ℝ) / (q : ℝ) - (q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
    have hlt2 : (((k - 1 : ℕ) : ℝ)) ^ 2 < (q : ℝ) := by exact_mod_cast hkq2
    have hlt4 : (((k - 1 : ℕ) : ℝ)) ^ 4 < (q : ℝ) ^ 2 := by
      have : (((k - 1 : ℕ) : ℝ)) ^ 4 = ((((k - 1 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_lt_pow_left₀ hlt2 (sq_nonneg _) (by norm_num)
    rw [sub_pos, div_pow, mul_div_assoc', div_lt_div_iff₀ (by positivity) hq_pos]
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hq_pos
    have hq4 : (q : ℝ) ^ 4 = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
    nlinarith
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (Fact.out : Nat.Prime q).pos _) hS_size
  have hhit_pos : 0 < #(S.filter fun x => gipField q r k x = v) := by
    have hpos_real : (0 : ℝ) < (#(S.filter fun x => gipField q r k x = v) : ℝ) := by
      have := lt_of_lt_of_le hdisp_pos hdisp
      exact (div_pos_iff_of_pos_right hS_pos).mp this
    exact_mod_cast hpos_real
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hhit_pos
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have hgx : gipField q r k x = v := (Finset.mem_filter.mp hx).2
  have hl0 : p.leaf (mkLiftedInput x z₀) = t :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hxS).2.1).2
  have hl1 : p.leaf (mkLiftedInput x z₁) = t :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hxS).2.2).2
  -- Step 5: `p.run` must agree on `(x, z₀)` and `(x, z₁)`, contradicting `f z₀ v ≠ f z₁ v`.
  have hrun_eq : p.run (mkLiftedInput x z₀) = p.run (mkLiftedInput x z₁) := by
    rw [p.run_eq_leafOut_leaf, p.run_eq_leafOut_leaf, hl0, hl1, view_last_mkLiftedInput]
  rw [hp, liftNOF_mkLiftedInput, liftNOF_mkLiftedInput, hgx] at hrun_eq
  exact hv hrun_eq

/-- **Theorem `main_theorem` (additive form)**:
for prime `q`, `k ≥ 1`, `r ≥ 2 ^ (k + 1)`, `(k - 1) ^ 2 < q`, and any Boolean function
`f : ZMod q → ZMod q → Bool`, `occ f ≤ 2 * occNOF (liftNOF f (gipField q r k)) + 2`. -/
theorem occ_le_two_mul_occNOF_add_two (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r)
    (hkq2 : (k - 1) ^ 2 < q) (f : ZMod q → ZMod q → Bool) :
    occ f ≤ 2 * occNOF (liftNOF f (gipField q r k)) + 2 := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  by_cases htop : occNOF (liftNOF f (gipField q r k)) = ⊤
  · rw [htop]; simp
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨p, hp, hpc⟩ := occNOF_le_iff.mp (le_of_eq hc.symm)
    have hlt := numDistinctRows_lt_of_oneWayNOF hk hr hkq2 f p hp
    have hclog : Nat.clog 2 (numDistinctRows f) ≤ 2 * p.depth + 2 :=
      Nat.clog_le_of_le_pow hlt.le
    rw [occ_eq_clog_numDistinctRows, ← hc]
    exact_mod_cast (by omega : Nat.clog 2 (numDistinctRows f) ≤ 2 * c + 2)

/-- **Theorem `main_theorem` (`Introduction.tex:42-47`, universal-constant form)**:
for prime `q`, `k ≥ 1`, `r ≥ 2 ^ (k + 1)`, `(k - 1) ^ 2 < q` (in particular whenever
`4 * k ^ 2 < q`), and any `f : ZMod q → ZMod q → Bool`:
`occ f ≤ 4 * occNOF (liftNOF f (gipField q r k))` and
`occNOF (liftNOF f (gipField q r k)) ≤ occ f`. -/
theorem main_theorem_universal (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r) (hkq2 : (k - 1) ^ 2 < q)
    (f : ZMod q → ZMod q → Bool) :
    occ f ≤ 4 * occNOF (liftNOF f (gipField q r k)) ∧
      occNOF (liftNOF f (gipField q r k)) ≤ occ f := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  refine ⟨?_, occNOF_liftNOF_le_occ hk f (gipField q r k)⟩
  by_cases h0 : occ f = 0
  · rw [h0]; exact zero_le
  · have hf1 : 1 ≤ occ f := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
    have hr1 : 0 < r := lt_of_lt_of_le Nat.one_le_two_pow hr
    have hnof1 : 1 ≤ occNOF (liftNOF f (gipField q r k)) :=
      one_le_occNOF_liftNOF_of_surjective (surjective_gipField hk hr1) hf1
    have hadd := occ_le_two_mul_occNOF_add_two hk hr hkq2 f
    by_cases htop : occNOF (liftNOF f (gipField q r k)) = ⊤
    · rw [htop]; simp
    · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hc] at hadd hnof1 ⊢
      have hc1 : 1 ≤ c := by exact_mod_cast hnof1
      have h2le4 : ((2 * c + 2 : ℕ) : ℕ∞) ≤ ((4 * c : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : 2 * c + 2 ≤ 4 * c)
      calc occ f ≤ 2 * (c : ℕ∞) + 2 := hadd
        _ = ((2 * c + 2 : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ ((4 * c : ℕ) : ℕ∞) := h2le4
        _ = 4 * (c : ℕ∞) := by push_cast; rfl

/-- **Theorem `main_theorem` (`Introduction.tex:42-47`, all-primes fixed-`k` form)**:
for EVERY prime `q`, every `k ≥ 1`, every `r ≥ 2 ^ (k + 1)`, and every `f : ZMod q → ZMod q → Bool`:
`occ f ≤ max 4 (Nat.clog 2 ((k - 1) ^ 2)) * occNOF (liftNOF f (gipField q r k))` and
`occNOF (liftNOF f (gipField q r k)) ≤ occ f`. -/
theorem main_theorem_all_primes (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r) (f : ZMod q → ZMod q → Bool) :
    occ f ≤ (max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) * occNOF (liftNOF f (gipField q r k)) ∧
      occNOF (liftNOF f (gipField q r k)) ≤ occ f := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  refine ⟨?_, occNOF_liftNOF_le_occ hk f (gipField q r k)⟩
  by_cases hq : (k - 1) ^ 2 < q
  · have h := (main_theorem_universal hk hr hq f).1
    refine h.trans ?_
    have h4 : (4 : ℕ∞) ≤ ((max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) : ℕ∞) := by
      exact_mod_cast le_max_left 4 _
    exact mul_le_mul_of_nonneg_right h4 zero_le
  · push Not at hq
    by_cases h0 : occ f = 0
    · rw [h0]; exact zero_le
    · have hf1 : 1 ≤ occ f := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
      have hr1 : 0 < r := lt_of_lt_of_le Nat.one_le_two_pow hr
      have hnof1 : 1 ≤ occNOF (liftNOF f (gipField q r k)) :=
        one_le_occNOF_liftNOF_of_surjective (surjective_gipField hk hr1) hf1
      have hrows_le : numDistinctRows f ≤ (k - 1) ^ 2 :=
        ((numDistinctRows_le_card f).trans_eq (ZMod.card q)).trans hq
      have hocc_le : occ f ≤ ((max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) : ℕ∞) := by
        rw [occ_eq_clog_numDistinctRows]
        exact_mod_cast (Nat.clog_mono_right 2 hrows_le).trans (le_max_right 4 _)
      calc occ f ≤ ((max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) : ℕ∞) := hocc_le
        _ = ((max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) : ℕ∞) * 1 := (mul_one _).symm
        _ ≤ ((max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) : ℕ∞) * occNOF (liftNOF f (gipField q r k)) :=
          mul_le_mul_of_nonneg_left hnof1 zero_le

end MainLiftingTheorem

/-! ## Application 1 (`Introduction.tex:62-64`): Deterministic vs. Randomized One-Way NOF -/

section DetVsRandSeparation

variable {q r k : ℕ} [Fact (Nat.Prime q)]

/-- Two-party one-way deterministic complexity of equality on `ZMod q` is `⌈log₂ q⌉`. -/
theorem occ_equality_zmod : occ (equality : ZMod q → ZMod q → Bool) = (Nat.clog 2 q : ℕ∞) := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  rw [occ_eq_clog_numDistinctRows]
  have hinj : Function.Injective (equality : ZMod q → ZMod q → Bool) := by
    intro x y h
    have h' := congrFun h x
    simp only [equality, decide_true] at h'
    exact (of_decide_eq_true h'.symm).symm
  rw [numDistinctRows_eq_card_of_injective hinj, ZMod.card]

/-- Public-coin one-way NOF protocol for `EQ ∘ g` sending `t` bits with one-sided error at most
`(1 / 2) ^ t`: player `0` sends a shared random `t`-bit hash `h(z)` and player `k` compares
`h(z)` with `h(g(x₁, …, xₖ))`. -/
theorem orccNOF_liftNOF_equality_le {A : Type} (hk : 1 ≤ k) (g : (Fin k → A) → ZMod q) (t : ℕ) :
    orccNOF ((1 / 2 : ℝ) ^ t) (liftNOF (equality : ZMod q → ZMod q → Bool) g) ≤ t := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  -- For each hash `h : ZMod q → BitString t`, construct the `t`-bit one-way NOF protocol.
  let proto (h : ZMod q → BitString t) :
      OneWayNOF (LiftedInput k A (ZMod q)) Bool 0 :=
    OneWayNOF.sendBits ⟨0, hk⟩ (Nat.zero_le 0) t (fun v => h (viewZeroToLast hk v)) fun m =>
      OneWayNOF.output fun v => decide (m = h (g (viewLastToFirst v)))
  have hrun (h : ZMod q → BitString t) (x : ∀ i, LiftedInput k A (ZMod q) i) :
      (proto h).run x = decide (h (liftedLast x) = h (g (liftedFirst x))) := by
    dsimp only [proto]
    rw [OneWayNOF.run_sendBits, OneWayNOF.run_output, viewZeroToLast_view, viewLastToFirst_view]
  have hdepth (h : ZMod q → BitString t) : (proto h).depth ≤ t :=
    (OneWayNOF.depth_sendBits_le ⟨0, hk⟩ (Nat.zero_le 0) (d := 0) (fun _ => le_rfl)).trans (by simp)
  let μ : PMF (OneWayNOF (LiftedInput k A (ZMod q)) Bool 0) :=
    (PMF.uniformOfFintype (ZMod q → BitString t)).map proto
  have herr : ∀ x, PMF.errorProb (fun (p : OneWayNOF (LiftedInput k A (ZMod q)) Bool 0) y =>
      liftNOF (equality : ZMod q → ZMod q → Bool) g y = p.run y) μ x ≤ (1 / 2 : ℝ) ^ t := by
    intro x
    simp only [μ, PMF.errorProb, PMF.toOuterMeasure_map_apply]
    -- Rewrite the error probability as the uniform fraction of colliding hashes.
    set z := liftedLast x
    set v := g (liftedFirst x)
    by_cases hzv : z = v
    · have hempty : proto ⁻¹' {p | ¬liftNOF equality g x = p.run x} = ∅ := by
        ext h
        simp [hrun, liftNOF_apply, equality, z, v, hzv]
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · have herr_set : proto ⁻¹' {p | ¬liftNOF equality g x = p.run x} =
          {h : ZMod q → BitString t | h z = h v} := by
        ext h
        simp [hrun, liftNOF_apply, equality, z, v, hzv]
      rw [herr_set, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hcard_all : Fintype.card (ZMod q → BitString t) = (2 ^ t) ^ q := by
        simp [ZMod.card]
      have hpmf : ∀ h : ZMod q → BitString t,
          ((PMF.uniformOfFintype (ZMod q → BitString t)) h).toReal = 1 / ((2 ^ t : ℝ) ^ q) := by
        intro h
        simp [PMF.uniformOfFintype_apply, hcard_all, one_div]
      refine le_of_eq_of_le
        (b := ∑ h : ZMod q → BitString t, if h z = h v then (1 / ((2 ^ t : ℝ) ^ q)) else 0)
        (Finset.sum_congr rfl fun h _ => ?_) (le_of_eq ?_)
      · by_cases hh : h z = h v
        · simp only [Set.mem_ofPred_eq, hh, ↓reduceIte]; exact hpmf h
        · simp only [Set.mem_ofPred_eq, hh, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      -- Count `{h : ZMod q → BitString t | h z = h v}` via bijection with
      -- `({w // w ≠ v} → BitString t)`.
      let rest : (ZMod q → BitString t) → ({w : ZMod q // w ≠ v} → BitString t) :=
        fun h w => h w.1
      let extH : ({w : ZMod q // w ≠ v} → BitString t) → (ZMod q → BitString t) :=
        fun f w => if hw : w = v then f ⟨z, hzv⟩ else f ⟨w, hw⟩
      have hcard_eq : #(Finset.univ.filter fun h : ZMod q → BitString t => h z = h v) =
          Fintype.card ({w : ZMod q // w ≠ v} → BitString t) := by
        rw [← Finset.card_univ]
        refine Finset.card_nbij' rest extH
          (fun _ _ => Finset.mem_univ _) (fun f _ => ?_) (fun h hh => ?_) (fun f _ => ?_)
        · simp [extH, hzv]
        · funext w
          by_cases hw : w = v
          · rw [hw]
            have hhzv : h z = h v := (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2
            simp [extH, rest, hhzv]
          · simp [extH, rest, hw]
        · funext ⟨w, hw⟩
          simp [rest, extH, hw]
      have hcard_sub : Fintype.card ({w : ZMod q // w ≠ v} → BitString t) = (2 ^ t) ^ (q - 1) := by
        rw [Fintype.card_fun, BitString.card, Fintype.card_subtype_compl, ZMod.card,
          Fintype.card_unique]
      rw [hcard_eq, hcard_sub, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hq1 : 1 ≤ q := (Fact.out : Nat.Prime q).one_lt.le
      have hpow : ((2 : ℝ) ^ t) ^ q = (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq1]
      rw [hpow, one_div, div_pow, one_pow]
      field_simp
  have hmax : PMF.maxCost OneWayNOF.depth μ ≤ t := by
    rw [PMF.maxCost_le_iff]
    intro p hp
    obtain ⟨h, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact_mod_cast hdepth h
  exact orccNOF_le_of_errorProb_le herr hmax

/-- **Application 1 (`Introduction.tex:62-64`) — Deterministic vs. Randomized One-Way NOF
Separation**: for any prime `q`, `k ≥ 2`, `r ≥ 2 ^ (k + 1)`, the lifted equality function
`EQ ∘ GIP_{q,r}^k` has:
1. deterministic one-way NOF complexity `Ω(log q)`: `Nat.clog 2 q ≤ 4 * occNOF` whenever
   `(k - 1) ^ 2 < q` (and `Nat.clog 2 q ≤ max 4 (Nat.clog 2 ((k - 1) ^ 2)) * occNOF` for all
   primes `q`),
2. public-coin randomized one-way NOF complexity at most `2` bits at error `1 / 3`. -/
theorem det_vs_rand_oneWayNOF_separation (hk : 2 ≤ k) (hr : 2 ^ (k + 1) ≤ r) :
    ((k - 1) ^ 2 < q →
      (Nat.clog 2 q : ℕ∞) ≤ 4 * occNOF (liftNOF (equality : ZMod q → ZMod q → Bool)
        (gipField q r k))) ∧
    (Nat.clog 2 q : ℕ∞) ≤ (max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) *
      occNOF (liftNOF (equality : ZMod q → ZMod q → Bool) (gipField q r k)) ∧
    orccNOF (1 / 3) (liftNOF (equality : ZMod q → ZMod q → Bool) (gipField q r k)) ≤ 2 := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun hq => ?_, ?_, ?_⟩
  · rw [← occ_equality_zmod]
    exact (main_theorem_universal hk1 hr hq equality).1
  · rw [← occ_equality_zmod]
    exact (main_theorem_all_primes hk1 hr equality).1
  · have h2 := orccNOF_liftNOF_equality_le hk1 (gipField q r k) 2
    have hanti : orccNOF (1 / 3) (liftNOF (equality : ZMod q → ZMod q → Bool) (gipField q r k)) ≤
        orccNOF ((1 / 2 : ℝ) ^ 2)
          (liftNOF (equality : ZMod q → ZMod q → Bool) (gipField q r k)) :=
      orccNOF_anti (by norm_num : ((1 / 2 : ℝ) ^ 2) ≤ 1 / 3) _
    exact hanti.trans h2

end DetVsRandSeparation

/-! ## Application 2 (`Introduction.tex:82-84`): One-Round vs. Two-Round Deterministic NOF -/

section OneRoundVsTwoRoundSeparation

variable {q r k : ℕ} [Fact (Nat.Prime q)]

/-- Two-party one-way deterministic complexity of `modifiedIndex q` is at least `⌊log₂ q⌋`. -/
theorem occ_modifiedIndex_ge : (Nat.log 2 q : ℕ∞) ≤ occ (modifiedIndex q) := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  set m := Nat.log 2 q
  set b := Nat.clog 2 m
  have hm_pow : 2 ^ m ≤ q := Nat.pow_log_le_self 2 (Fact.out : Nat.Prime q).ne_zero
  have hm_le_2b : m ≤ 2 ^ b := Nat.le_pow_clog Nat.one_lt_two m
  have h2b_le_q : 2 ^ b ≤ q := by
    have hb_le_m : b ≤ m := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
    exact (Nat.pow_le_pow_right (by norm_num) hb_le_m).trans hm_pow
  -- The `2 ^ m` elements `{0, …, 2 ^ m - 1} ⊆ ZMod q` have pairwise distinct rows.
  let S : Finset (ZMod q) := (Finset.range (2 ^ m)).image (Nat.cast : ℕ → ZMod q)
  have hScard : #S = 2 ^ m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b' hb' hab
    have ha_lt : a < q := lt_of_lt_of_le (Finset.mem_range.mp ha) hm_pow
    have hb_lt : b' < q := lt_of_lt_of_le (Finset.mem_range.mp hb') hm_pow
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  have hdist : PairwiseDistinctRows (modifiedIndex q) S := by
    rw [pairwiseDistinctRows_iff]
    intro z₀ hz₀ z₁ hz₁ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz₀
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hz₁
    have ha_lt : a < 2 ^ m := Finset.mem_range.mp ha
    have ha'_lt : a' < 2 ^ m := Finset.mem_range.mp ha'
    have hne_nat : a ≠ a' := fun h => hne (by subst h; rfl)
    have hex_bit : ∃ i, a.testBit i ≠ a'.testBit i := by
      by_contra hno
      push Not at hno
      exact hne_nat (Nat.eq_of_testBit_eq hno)
    obtain ⟨i, hi⟩ := hex_bit
    have hi_lt_m : i < m := by
      by_contra hge
      push Not at hge
      have h2m_le : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
      have hb0 : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha_lt h2m_le)
      have hb1 : a'.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha'_lt h2m_le)
      exact hi (hb0.trans hb1.symm)
    have hi_lt_2b : i < 2 ^ b := lt_of_lt_of_le hi_lt_m hm_le_2b
    have hi_lt_q : i < q := lt_of_lt_of_le hi_lt_2b h2b_le_q
    refine ⟨(i : ZMod q), ?_⟩
    dsimp only [b, m] at hi_lt_2b
    rw [modifiedIndex_apply, modifiedIndex_apply,
      ZMod.val_natCast_of_lt (lt_of_lt_of_le ha_lt hm_pow),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le ha'_lt hm_pow),
      ZMod.val_natCast_of_lt hi_lt_q, Nat.mod_eq_of_lt hi_lt_2b]
    exact hi
  have hrows : 2 ^ m ≤ numDistinctRows (modifiedIndex q) :=
    hScard ▸ card_le_numDistinctRows hdist
  rw [occ_eq_clog_numDistinctRows]
  have hclog : m ≤ Nat.clog 2 (numDistinctRows (modifiedIndex q)) := by
    have := Nat.clog_mono_right 2 hrows
    rwa [Nat.clog_pow 2 m Nat.one_lt_two] at this
  exact_mod_cast hclog

omit [Fact (Nat.Prime q)] in
/-- Deterministic two-round NOF upper bound for `Ind ∘ g`:
in Round 1 player `k` sends the `b = ⌈log₂ ⌊log₂ q⌋⌉` bits of `i_y`, and in Round 2 player `0`
(who sees `z`) sends the 1-bit answer `z.val.testBit i_y` which player `k` outputs.
Total cost: `Nat.clog 2 (Nat.log 2 q) + 1` bits. -/
theorem twoRoundNOF_liftNOF_modifiedIndex_le {A : Type} (hk : 1 ≤ k) (g : (Fin k → A) → ZMod q) :
    twoRoundNOF (liftNOF (modifiedIndex q) g) ≤ (Nat.clog 2 (Nat.log 2 q) + 1 : ℕ) := by
  set b := Nat.clog 2 (Nat.log 2 q)
  let msgLast (v : NOF.View (LiftedInput k A (ZMod q)) (Fin.last k)) : BitString b :=
    (BitString.equivFin b).symm
      ⟨(g (viewLastToFirst v)).val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  let round2 (m : BitString b) : OneWayNOF (LiftedInput k A (ZMod q)) Bool 0 :=
    OneWayNOF.speak ⟨0, hk⟩ (Nat.zero_le 0)
      (fun v => (viewZeroToLast hk v).val.testBit (BitString.equivFin b m).val)
      (OneWayNOF.output fun _ => false)
      (OneWayNOF.output fun _ => true)
  let proto : TwoRoundNOF (LiftedInput k A (ZMod q)) Bool 0 :=
    TwoRoundNOF.sendBits (Fin.last k) (Nat.zero_le k) b msgLast fun m =>
      TwoRoundNOF.roundTwo (round2 m)
  have hrun : proto.run = liftNOF (modifiedIndex q) g := by
    funext x
    simp only [proto, TwoRoundNOF.run_sendBits, TwoRoundNOF.run_roundTwo, round2,
      OneWayNOF.run_speak, OneWayNOF.run_output, viewZeroToLast_view, msgLast,
      Equiv.apply_symm_apply, viewLastToFirst_view, liftNOF_apply, modifiedIndex_apply]
    cases (liftedLast x).val.testBit ((g (liftedFirst x)).val % 2 ^ b) <;> rfl
  have hdepth : proto.depth ≤ b + 1 :=
    TwoRoundNOF.depth_sendBits_le (Fin.last k) (Nat.zero_le k) (d := 1) fun _ => by
      dsimp only [round2]
      rw [TwoRoundNOF.depth_roundTwo, OneWayNOF.depth_speak, OneWayNOF.depth_output,
        OneWayNOF.depth_output]
      decide
  exact (twoRoundNOF_le_depth hrun).trans (by exact_mod_cast hdepth)

/-- **Application 2 (`Introduction.tex:82-84`) — One-Round vs. Two-Round Deterministic NOF
Separation**: for any prime `q`, `k ≥ 2`, and `r = 2 ^ (k + 1)` (in fact any `r ≥ 2 ^ (k + 1)`),
the lifted modified index function `Ind ∘ GIP_{q,r}^k` has:
1. deterministic one-way NOF complexity `Ω(log q)`: `Nat.log 2 q ≤ 4 * occNOF` whenever
   `(k - 1) ^ 2 < q` (and `Nat.log 2 q ≤ max 4 (Nat.clog 2 ((k - 1) ^ 2)) * occNOF` for all
   primes `q`),
2. deterministic two-round NOF complexity at most `Nat.clog 2 (Nat.log 2 q) + 1 = O(log log q)`. -/
theorem oneRound_vs_twoRound_NOF_separation (hk : 2 ≤ k) (hr : 2 ^ (k + 1) ≤ r) :
    ((k - 1) ^ 2 < q →
      (Nat.log 2 q : ℕ∞) ≤ 4 * occNOF (liftNOF (modifiedIndex q) (gipField q r k))) ∧
    (Nat.log 2 q : ℕ∞) ≤ (max 4 (Nat.clog 2 ((k - 1) ^ 2)) : ℕ) *
      occNOF (liftNOF (modifiedIndex q) (gipField q r k)) ∧
    twoRoundNOF (liftNOF (modifiedIndex q) (gipField q r k)) ≤
      (Nat.clog 2 (Nat.log 2 q) + 1 : ℕ) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun hq =>
      occ_modifiedIndex_ge.trans (main_theorem_universal hk1 hr hq (modifiedIndex q)).1,
    occ_modifiedIndex_ge.trans (main_theorem_all_primes hk1 hr (modifiedIndex q)).1,
    twoRoundNOF_liftNOF_modifiedIndex_le hk1 (gipField q r k)⟩

end OneRoundVsTwoRoundSeparation

/-! ## Non-vacuity witness on concrete intended-domain parameters -/

/-- Joint-hypothesis non-vacuity witness: for `q = 5`, `k = 2`, `r = 8 = 2 ^ 3`, all standing
hypotheses (`Nat.Prime q`, `q % 2 = 1`, `2 ≤ k`, `2 ^ (k + 1) ≤ r`, `(k - 1) ^ 2 < q`) hold
simultaneously on a non-degenerate instance, and `EQ ∘ GIP_{5,8}^2` has `1 ≤ occNOF ≤ 3` and
`orccNOF (1 / 3) ≤ 2`. -/
theorem nonvacuity_witness_prime5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (5 % 2 = 1) ∧ (2 ≤ 2) ∧ (2 ^ (2 + 1) ≤ 8) ∧ ((2 - 1) ^ 2 < 5) ∧
      (3 : ℕ∞) ≤ 4 * occNOF (liftNOF (equality : ZMod 5 → ZMod 5 → Bool) (gipField 5 8 2)) ∧
      occNOF (liftNOF (equality : ZMod 5 → ZMod 5 → Bool) (gipField 5 8 2)) ≤ 3 ∧
      orccNOF (1 / 3) (liftNOF (equality : ZMod 5 → ZMod 5 → Bool) (gipField 5 8 2)) ≤ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsep := det_vs_rand_oneWayNOF_separation (q := 5) (r := 8) (k := 2) le_rfl (by decide)
  have hub := (main_theorem_universal (q := 5) (r := 8) (k := 2) (by decide) (by decide)
    (by decide) (equality : ZMod 5 → ZMod 5 → Bool)).2
  rw [occ_equality_zmod] at hub
  have hclog5 : Nat.clog 2 5 = 3 := by decide
  rw [hclog5] at hub hsep
  exact ⟨by decide, le_rfl, by decide, by decide, hsep.1 (by decide), hub, hsep.2.2⟩

end Papers.arxiv_2506_12420
