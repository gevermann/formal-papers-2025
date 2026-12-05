module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11246.Basic
public import Papers.arxiv_2509_11246.SubleadingExamples

import Mathlib.Tactic.IntervalCases

/-!
# Subleading Asymptotics and Discriminants for Example 3 (2) and (3)

Second-order asymptotic expansions for $p_{E, \ell}(n)$ and strict log-concavity / log-convexity
transitions for $n \ge 6$ in Example 3 (2) ($1, 3, 7 \notin E$, $2, 4, 5, 6, 8, 9 \in E$) and
Example 3 (3) ($1, 3, 8 \notin E$, $2, 4, 5, 6, 7, 9, 10 \in E$), under standard Lean axioms.

## Main declarations

- Leading and subleading asymptotic expansions (`exampleThreeLeading`,
  `exampleThreePartTwoSubleading`, `exampleThreePartTwoPaperSubleading`, `exampleThreePartTwoBeta`,
  `exampleThreePartTwoPaperBeta`, `exampleThreePartThreeSubleading`,
  `exampleThreePartThreePaperSubleading`, `exampleThreePartThreeBeta`,
  `exampleThreePartThreePaperBeta`).
- Example 3 (2): `restrictedPartitionCount_subleading_exampleThreePartTwo_isEquivalent`,
  `restrictedPartitionCount_exampleThreePartTwo_isEquivalent`,
  `restrictedPartitionCount_exampleThreePartTwo_paperBeta_isEquivalent`,
  `restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one`,
  `eventually_restrictedDiscr_pos_exampleThreePartTwo_mod_one`,
  `eventually_isStrictLogConcaveAt_exampleThreePartTwo_mod_one`.
- Example 3 (3): `restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent`,
  `restrictedPartitionCount_exampleThreePartThree_isEquivalent`,
  `restrictedPartitionCount_exampleThreePartThree_paperBeta_isEquivalent`,
  `restrictedDiscr_exampleThreePartThree_isEquivalent_mod_one`,
  `eventually_restrictedDiscr_neg_exampleThreePartThree_mod_one`,
  `eventually_isStrictLogConvexAt_exampleThreePartThree_mod_one`.

## Source correspondence (`GHN14092025.tex`)

- Section 2.3, Example 3 (2) (`\label{example13}`, lines 516--610): `exampleThreeLeading`,
  `exampleThreePartTwo*`, `restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one`.
- Section 2.3, Example 3 (3) (`\label{example13}`, lines 612--670):
  `exampleThreePartThree*`, `restrictedDiscr_exampleThreePartThree_isEquivalent_mod_one`.

## Formalization Notes

See `README.md#formalization-notes` (and `Papers/arxiv_2509_11246/Witnesses.lean` for formal
counterexamples) regarding:
- the $g_{E, \ell}(7) / 3$ vs $g_{E, \ell}(7) / 7$ (and $g_{E, \ell}(n) / 3$ vs $g_{E, \ell}(3) /
  3$) discriminant expressions in Example 3 (2) (lines 583, 607), and
- the subleading coefficient $2 / 3$ vs $(3 \lfloor m / 3 \rfloor + 1) / 6$ for $m \ge 6$ with
  $m \equiv 0 \pmod 3$ in Example 3 (2)--(3) and $m \equiv 1 \pmod 3$ in Example 3 (3) (lines
  560, 627, 632).
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Finset Nat Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Binomial expansions, subleading asymptotics, and discriminant helpers -/

private lemma factorial_mul_choose_add (q m : ℕ) :
    q.factorial * Nat.choose (q + m) q = ∏ i ∈ Finset.range q, (m + i + 1) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose (q + m) q, Nat.descFactorial_eq_prod_range,
    ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < q := Finset.mem_range.mp hi
  omega

private lemma choose_add_eq_prod_div_factorial (q m : ℕ) :
    (Nat.choose (q + m) q : ℝ) =
      (1 / (q.factorial : ℝ)) * ∏ i ∈ Finset.range q, ((m : ℝ) + (i : ℝ) + 1) := by
  have hnat : ((q.factorial * Nat.choose (q + m) q : ℕ) : ℝ) =
      ((∏ i ∈ Finset.range q, (m + i + 1) : ℕ) : ℝ) :=
    congrArg Nat.cast (factorial_mul_choose_add q m)
  push_cast at hnat
  have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  field_simp; linarith

private lemma prod_range_add_nonneg_le {q : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (∏ i ∈ Finset.range q, (x + (i : ℝ) + 1)) ∧
      (∏ i ∈ Finset.range q, (x + (i : ℝ) + 1)) ≤ (x + (q : ℝ)) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, pow_succ]
    refine ⟨mul_nonneg ih.1 (by positivity), ?_⟩
    exact mul_le_mul (ih.2.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) q))
      (by push_cast; linarith) (by positivity) (by positivity)

private lemma pow_div_factorial_le_choose_add (q m : ℕ) :
    (m : ℝ) ^ q / (q.factorial : ℝ) ≤ (Nat.choose (q + m) q : ℝ) := by
  rw [choose_add_eq_prod_div_factorial, one_div, mul_comm, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) q]) (Nat.cast_nonneg m)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma choose_add_le_pow_div_factorial (q m : ℕ) :
    (Nat.choose (q + m) q : ℝ) ≤ ((m : ℝ) + (q : ℝ)) ^ q / (q.factorial : ℝ) := by
  rw [choose_add_eq_prod_div_factorial, one_div, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (prod_range_add_nonneg_le (Nat.cast_nonneg m)).2 (by positivity)

private lemma prod_range_add_sub_pow_bound (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      |∏ i ∈ Finset.range q, (x + (i : ℝ) + 1) - x ^ q| ≤ C * (x + (q : ℝ)) ^ (q - 1) := by
  induction q with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | succ q ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C + (q : ℝ) + 1, by positivity, fun x hx ↦ ?_⟩
    set P := ∏ i ∈ Finset.range q, (x + (i : ℝ) + 1)
    have hP := prod_range_add_nonneg_le (q := q) hx
    have hsucc : ∏ i ∈ Finset.range (q + 1), (x + (i : ℝ) + 1) = P * (x + (q : ℝ) + 1) := by
      rw [Finset.prod_range_succ]
    have hid : P * (x + (q : ℝ) + 1) - x ^ (q + 1) =
        x * (P - x ^ q) + ((q : ℝ) + 1) * P := by rw [pow_succ]; ring
    rw [hsucc, hid]
    have hxq : x + (q : ℝ) ≤ x + ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hxpow : (x + (q : ℝ)) ^ (q - 1) ≤ (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) :=
      pow_le_pow_left₀ (by positivity) hxq _
    have h1 : |x * (P - x ^ q)| ≤ C * (x + ((q + 1 : ℕ) : ℝ)) ^ q := by
      rw [abs_mul, abs_of_nonneg hx]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have hP0 : |P - x ^ 0| = 0 := by simp [P]
        rw [hP0, mul_zero]; positivity
      · have hpq : ∀ y : ℝ, y ^ q = y * y ^ (q - 1) := fun y ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
          simp [pow_succ']
        calc x * |P - x ^ q| ≤ x * (C * (x + (q : ℝ)) ^ (q - 1)) :=
              mul_le_mul_of_nonneg_left (hC x hx) hx
          _ ≤ (x + ((q + 1 : ℕ) : ℝ)) * (C * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1)) :=
              mul_le_mul (by push_cast; linarith) (mul_le_mul_of_nonneg_left hxpow hC0)
                (by positivity) (by positivity)
          _ = C * (x + ((q + 1 : ℕ) : ℝ)) ^ q := by rw [hpq]; ring
    have h2 : |((q : ℝ) + 1) * P| ≤ ((q : ℝ) + 1) * (x + ((q + 1 : ℕ) : ℝ)) ^ q := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hP.1)]
      exact mul_le_mul_of_nonneg_left
        (hP.2.trans (pow_le_pow_left₀ (by positivity) hxq q)) (by positivity)
    calc |x * (P - x ^ q) + ((q : ℝ) + 1) * P|
        ≤ |x * (P - x ^ q)| + |((q : ℝ) + 1) * P| := abs_add_le _ _
      _ ≤ C * (x + ((q + 1 : ℕ) : ℝ)) ^ q + ((q : ℝ) + 1) * (x + ((q + 1 : ℕ) : ℝ)) ^ q :=
          add_le_add h1 h2
      _ = (C + (q : ℝ) + 1) * (x + ((q + 1 : ℕ) : ℝ)) ^ ((q + 1) - 1) := by
          simp only [Nat.add_sub_cancel]; ring

private lemma prod_range_add_sub_add_third_bound :
    ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      |∏ i ∈ Finset.range q, (x + (i : ℝ) + 1) - (x + 1 / 3) ^ q -
          ((q : ℝ) * (3 * (q : ℝ) + 1) / 6) * x ^ (q - 1)| ≤
        C * (x + (q : ℝ)) ^ (q - 2) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
    rw [Finset.prod_range_one]; norm_num
  | @succ q hq ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'0, hC'⟩ := prod_range_add_sub_pow_bound q
    let c : ℝ := (q : ℝ) * (3 * (q : ℝ) + 1) / 6
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    refine ⟨C + c / 3 + ((q : ℝ) + 2 / 3) * C', by positivity, fun x hx ↦ ?_⟩
    set P := ∏ i ∈ Finset.range q, (x + (i : ℝ) + 1)
    have hsucc : ∏ i ∈ Finset.range (q + 1), (x + (i : ℝ) + 1) = P * (x + (q : ℝ) + 1) := by
      rw [Finset.prod_range_succ]
    have hxpow : x ^ q = x * x ^ (q - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      simp [pow_succ']
    have hc_next : ((q + 1 : ℕ) : ℝ) * (3 * ((q + 1 : ℕ) : ℝ) + 1) / 6 = c + ((q : ℝ) + 2 / 3) := by
      dsimp only [c]; push_cast; ring
    have hid : P * (x + (q : ℝ) + 1) - (x + 1 / 3) ^ (q + 1) -
        ((c + ((q : ℝ) + 2 / 3)) * x ^ q) =
        (x + 1 / 3) * (P - (x + 1 / 3) ^ q - c * x ^ (q - 1)) +
          (1 / 3) * c * x ^ (q - 1) + ((q : ℝ) + 2 / 3) * (P - x ^ q) := by
      rw [pow_succ' (x + 1 / 3) q, hxpow]; ring
    simp only [Nat.add_sub_cancel]
    rw [hsucc, hc_next, hid]
    have hxq : x + (q : ℝ) ≤ x + ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hsub1 : (q + 1) - 2 = q - 1 := by omega
    have h1 : |(x + 1 / 3) * (P - (x + 1 / 3) ^ q - c * x ^ (q - 1))| ≤
        C * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) := by
      rcases eq_or_lt_of_le hq with rfl | hq2
      · have h0' : P - (x + 1 / 3) ^ 1 - c * x ^ (1 - 1) = 0 := by
          simp only [P, Finset.prod_range_one, c]; norm_num
        rw [h0', mul_zero, abs_zero]; positivity
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        have hxp : (x + (q : ℝ)) ^ (q - 2) ≤ (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 2) :=
          pow_le_pow_left₀ (by positivity) hxq _
        have hpqm : ∀ y : ℝ, y ^ (q - 1) = y * y ^ (q - 2) := fun y ↦ by
          have hk' : q - 1 = (q - 2) + 1 := by omega
          rw [hk', pow_succ']
        calc (x + 1 / 3) * |P - (x + 1 / 3) ^ q - c * x ^ (q - 1)|
            ≤ (x + ((q + 1 : ℕ) : ℝ)) * (C * (x + (q : ℝ)) ^ (q - 2)) :=
              mul_le_mul (by push_cast; linarith) (hC x hx) (abs_nonneg _) (by positivity)
          _ ≤ (x + ((q + 1 : ℕ) : ℝ)) * (C * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxp hC0) (by positivity)
          _ = C * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) := by rw [hpqm]; ring
    have h2 : |(1 / 3 : ℝ) * c * x ^ (q - 1)| ≤ (c / 3) * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) := by
      rw [abs_of_nonneg (by positivity)]
      calc (1 / 3 : ℝ) * c * x ^ (q - 1) = (c / 3) * x ^ (q - 1) := by ring
        _ ≤ (c / 3) * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) _) (by positivity)
    have h3 : |((q : ℝ) + 2 / 3) * (P - x ^ q)| ≤
        ((q : ℝ) + 2 / 3) * C' * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hC' x hx).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxq _) hC'0
    calc |(x + 1 / 3) * (P - (x + 1 / 3) ^ q - c * x ^ (q - 1)) +
            (1 / 3) * c * x ^ (q - 1) + ((q : ℝ) + 2 / 3) * (P - x ^ q)|
        ≤ |(x + 1 / 3) * (P - (x + 1 / 3) ^ q - c * x ^ (q - 1)) +
            (1 / 3) * c * x ^ (q - 1)| + |((q : ℝ) + 2 / 3) * (P - x ^ q)| := abs_add_le _ _
      _ ≤ (|(x + 1 / 3) * (P - (x + 1 / 3) ^ q - c * x ^ (q - 1))| +
            |(1 / 3) * c * x ^ (q - 1)|) + |((q : ℝ) + 2 / 3) * (P - x ^ q)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) +
            (c / 3) * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1)) +
            ((q : ℝ) + 2 / 3) * C' * (x + ((q + 1 : ℕ) : ℝ)) ^ (q - 1) :=
          add_le_add (add_le_add h1 h2) h3
      _ = (C + c / 3 + ((q : ℝ) + 2 / 3) * C') *
            (x + ((q + 1 : ℕ) : ℝ)) ^ ((q + 1) - 2) := by rw [hsub1]; ring

private lemma isEquivalent_pow {u v : ℕ → ℝ} (h : u ~[atTop] v) :
    ∀ k : ℕ, (fun ℓ ↦ u ℓ ^ k) ~[atTop] (fun ℓ ↦ v ℓ ^ k)
  | 0 => by simp only [pow_zero]; exact Asymptotics.IsEquivalent.refl
  | k + 1 => ((isEquivalent_pow h k).mul h).congr_left
      (Eventually.of_forall fun _ ↦ (pow_succ _ _).symm) |>.congr_right
      (Eventually.of_forall fun _ ↦ (pow_succ _ _).symm)

private lemma isEquivalent_add_const_of_atTop {f : ℕ → ℕ}
    (hf : Tendsto (fun ℓ ↦ (f ℓ : ℝ)) atTop atTop) (c : ℝ) :
    (fun ℓ ↦ (f ℓ : ℝ)) ~[atTop] (fun ℓ ↦ (f ℓ : ℝ) + c) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    (by filter_upwards [hf.eventually_gt_atTop (-c)] with ℓ hℓ; linarith)).mpr ?_
  have hinv : Tendsto (fun ℓ ↦ c / ((f ℓ : ℝ) + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hf.atTop_add tendsto_const_nhds)
  refine (by simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hinv :
    Tendsto (fun ℓ ↦ 1 - c / ((f ℓ : ℝ) + c)) atTop (𝓝 1)).congr' ?_
  filter_upwards [hf.eventually_gt_atTop (-c)] with ℓ hℓ
  rw [Pi.div_apply]; have : (f ℓ : ℝ) + c ≠ 0 := by linarith
  field_simp; ring

private lemma isEquivalent_choose_add_of_equiv {f : ℕ → ℕ} {G : ℕ → ℝ}
    (hf : Tendsto (fun ℓ ↦ (f ℓ : ℝ)) atTop atTop)
    (hG : (fun ℓ ↦ (f ℓ : ℝ)) ~[atTop] G) (q : ℕ) :
    (fun ℓ ↦ (Nat.choose (q + f ℓ) q : ℝ)) ~[atTop]
      (fun ℓ ↦ (1 / (q.factorial : ℝ)) * G ℓ ^ q) := by
  have hprod : (fun ℓ ↦ ∏ i ∈ Finset.range q, ((f ℓ : ℝ) + (i : ℝ) + 1)) ~[atTop]
      (fun ℓ ↦ G ℓ ^ q) := by
    induction q with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, pow_zero]
      exact Asymptotics.IsEquivalent.refl
    | succ q ih =>
      have hlin : (fun ℓ ↦ (f ℓ : ℝ) + (q : ℝ) + 1) ~[atTop] G :=
        ((isEquivalent_add_const_of_atTop hf ((q : ℝ) + 1)).symm.congr_left
          (Eventually.of_forall fun _ ↦ (add_assoc _ _ _).symm)).trans hG
      exact ((ih.mul hlin).congr_left (Eventually.of_forall fun _ ↦
        (Finset.prod_range_succ _ _).symm)).congr_right
        (Eventually.of_forall fun _ ↦ (pow_succ _ _).symm)
  exact ((Asymptotics.IsEquivalent.refl (l := atTop) (u := fun _ ↦ 1 / (q.factorial : ℝ))).mul
    hprod).congr_left (Eventually.of_forall fun _ ↦ (choose_add_eq_prod_div_factorial q _).symm)

private lemma isEquivalent_rpow_sum_small {L : ℕ} {Φ Ψ : ℕ → ℝ}
    (hfΦ : Tendsto Φ atTop atTop)
    (hB : ∃ B : ℝ, 0 < B ∧ ∀ ℓ, 1 ≤ ℓ → 0 ≤ Ψ ℓ - Φ ℓ ∧ Ψ ℓ - Φ ℓ ≤ B)
    {U V : ℕ → ℝ} (hU : ∀ ℓ, 1 ≤ ℓ → 0 ≤ U ℓ)
    {B_nat : ℕ} (hBU : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ → U ℓ ≤ C * (B_nat : ℝ) ^ Ψ ℓ)
    {c_L : ℝ} (hc_L : 0 < c_L) (hLV : ∀ ℓ, 1 ≤ ℓ → c_L * (L : ℝ) ^ Φ ℓ ≤ V ℓ)
    (hlt : B_nat < L) :
    Tendsto (fun ℓ ↦ U ℓ / V ℓ) atTop (𝓝 0) := by
  obtain ⟨B, _, hB'⟩ := hB
  obtain ⟨C, hC0, hUbd⟩ := hBU
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  rcases Nat.eq_zero_or_pos B_nat with rfl | hBpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hfΦ.eventually_ge_atTop 1] with ℓ hℓ hΦ1
    have hVpos : 0 < V ℓ :=
      lt_of_lt_of_le (mul_pos hc_L (Real.rpow_pos_of_pos hLpos _)) (hLV ℓ hℓ)
    have hψ : Ψ ℓ ≠ 0 := by linarith [(hB' ℓ hℓ).1]
    have hU0 : U ℓ = 0 :=
      le_antisymm (by simpa [Real.zero_rpow hψ] using hUbd ℓ hℓ) (hU ℓ hℓ)
    simp [hU0]
  · have hBposR : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast hBpos
    have hB1 : (1 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hBpos
    have hratio_lt : (B_nat : ℝ) / (L : ℝ) < 1 :=
      (div_lt_one hLpos).mpr (by exact_mod_cast hlt)
    have ht0 : Tendsto (fun ℓ ↦ (C * (B_nat : ℝ) ^ B / c_L) *
        ((B_nat : ℝ) / (L : ℝ)) ^ Φ ℓ) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_atTop_of_base_lt_one ((B_nat : ℝ) / (L : ℝ))
          (by linarith [div_pos hBposR hLpos]) hratio_lt).comp hfΦ).const_mul
          (C * (B_nat : ℝ) ^ B / c_L)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      exact div_nonneg (hU ℓ hℓ)
        ((mul_pos hc_L (Real.rpow_pos_of_pos hLpos _)).le.trans (hLV ℓ hℓ))
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hBV : (B_nat : ℝ) ^ Ψ ℓ ≤ (B_nat : ℝ) ^ (Φ ℓ + B) :=
        Real.rpow_le_rpow_of_exponent_le hB1 (by linarith [(hB' ℓ hℓ).2])
      rw [Real.rpow_add hBposR] at hBV
      calc U ℓ / V ℓ
          ≤ (C * ((B_nat : ℝ) ^ Φ ℓ * (B_nat : ℝ) ^ B)) / (c_L * (L : ℝ) ^ Φ ℓ) :=
            div_le_div₀ (by positivity)
              ((hUbd ℓ hℓ).trans (mul_le_mul_of_nonneg_left hBV hC0))
              (mul_pos hc_L (Real.rpow_pos_of_pos hLpos _)) (hLV ℓ hℓ)
        _ = (C * (B_nat : ℝ) ^ B / c_L) * ((B_nat : ℝ) / (L : ℝ)) ^ Φ ℓ := by
            rw [Real.div_rpow hBposR.le hLpos.le]; ring

private lemma sum_range_succ_eq_zero_add_Icc {T : ℕ → ℝ} {m j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (hzero : ∀ j, 1 ≤ j → j < j₀ → T j = 0) :
    ∑ j ∈ Finset.range (m + 1), T j = T 0 + ∑ j ∈ Finset.Icc j₀ m, T j := by
  have hr : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp)]
  congr 1
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hj₀) fun j hj hnot ↦ ?_).symm
  simp only [Finset.mem_Icc, not_and, not_le] at hj hnot
  exact hzero j hj.1 (by by_contra hj_ge; exact absurd (hnot (by omega)) (by omega))

private lemma sum_range_succ_eq_zero_add_single_add_Icc {T : ℕ → ℝ} {m a j₀ : ℕ}
    (ha : 1 ≤ a) (haj : a < j₀) (ham : a ≤ m)
    (hzero : ∀ j, 1 ≤ j → j < j₀ → j ≠ a → T j = 0) :
    ∑ j ∈ Finset.range (m + 1), T j = T 0 + T a + ∑ j ∈ Finset.Icc j₀ m, T j := by
  have hr : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsub : insert a (Finset.Icc j₀ m) ⊆ Finset.Icc 1 m := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_Icc] at hj ⊢
    rcases hj with rfl | ⟨hj1, hj2⟩ <;> omega
  have ha_not : a ∉ Finset.Icc j₀ m := by simp only [Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert (by simp), add_assoc]
  congr 1
  rw [← Finset.sum_insert ha_not]
  refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
  simp only [Finset.mem_Icc, Finset.mem_insert, not_or, not_and, not_le] at hj hnot
  exact hzero j hj.1 (by by_contra h; exact absurd (hnot.2 (by omega)) (by omega)) hnot.1

private lemma restrictedDivisorSum_three_eq {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    {f : ℕ → ℕ → ℕ} {ℓ : ℕ} (hf1 : f ℓ 1 = 1) :
    (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 = (f ℓ 3 : ℝ) + 1 / 3 := by
  classical
  have hnat : restrictedDivisorSum E f ℓ 3 = 1 + 3 * f ℓ 3 := by
    rw [restrictedDivisorSum_eq_sum_filter, show Nat.divisors 3 = {1, 3} by decide,
      Finset.filter_insert, ite_eq_left h1, Finset.filter_singleton, ite_eq_left h3,
      Finset.sum_insert (by decide), Finset.sum_singleton, hf1]
  rw [hnat]; push_cast; ring

private lemma restrictedDivisorSum_seven_eq {E : Set ℕ} (h1 : 1 ∉ E) (h7 : 7 ∉ E)
    {f : ℕ → ℕ → ℕ} {ℓ : ℕ} (hf1 : f ℓ 1 = 1) :
    (restrictedDivisorSum E f ℓ 7 : ℝ) / 7 = (f ℓ 7 : ℝ) + 1 / 7 := by
  classical
  have hnat : restrictedDivisorSum E f ℓ 7 = 1 + 7 * f ℓ 7 := by
    rw [restrictedDivisorSum_eq_sum_filter, show Nat.divisors 7 = {1, 7} by decide,
      Finset.filter_insert, ite_eq_left h1, Finset.filter_singleton, ite_eq_left h7,
      Finset.sum_insert (by decide), Finset.sum_singleton, hf1]
  rw [hnat]; push_cast; ring

private lemma restrictedDivisorSum_eight_eq {E : Set ℕ} (h1 : 1 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) {f : ℕ → ℕ → ℕ} {ℓ : ℕ} (hf1 : f ℓ 1 = 1) :
    (restrictedDivisorSum E f ℓ 8 : ℝ) / 8 = (f ℓ 8 : ℝ) + 1 / 8 := by
  classical
  have hnat : restrictedDivisorSum E f ℓ 8 = 1 + 8 * f ℓ 8 := by
    rw [restrictedDivisorSum_eq_sum_filter, show Nat.divisors 8 = {1, 2, 4, 8} by decide,
      Finset.filter_insert, ite_eq_left h1, Finset.filter_insert, ite_eq_right (not_not.mpr h2),
      Finset.filter_insert, ite_eq_right (not_not.mpr h4), Finset.filter_singleton,
      ite_eq_left h8, Finset.sum_insert (by decide), Finset.sum_singleton, hf1]
  rw [hnat]; push_cast; ring

private lemma tendsto_weight_atTop {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {a : ℕ} (ha : 2 ≤ a) :
    Tendsto (fun ℓ ↦ (f ℓ a : ℝ)) atTop atTop := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hpow : Tendsto (fun ℓ ↦ (a : ℝ) ^ Φ ℓ) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (a : ℝ) ha1).comp hf.tendsto_atTop
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact hf.rpow_le hℓ (by omega)

private lemma three_rpow_natCast_eq (k : ℕ) (x : ℝ) :
    ((3 : ℝ) ^ x) ^ k = ((3 ^ k : ℕ) : ℝ) ^ x := by
  rw [← Real.rpow_natCast ((3 : ℝ) ^ x), ← Real.rpow_mul (by norm_num),
    mul_comm x, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  norm_cast

private lemma rpow_le_choose_add_three {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    (1 / (k.factorial : ℝ)) * ((3 ^ k : ℕ) : ℝ) ^ Φ ℓ ≤
      (Nat.choose (k + f ℓ 3) k : ℝ) := by
  have hf3 : (3 : ℝ) ^ Φ ℓ ≤ (f ℓ 3 : ℝ) := by simpa using hf.rpow_le hℓ (by decide : 1 ≤ 3)
  calc (1 / (k.factorial : ℝ)) * ((3 ^ k : ℕ) : ℝ) ^ Φ ℓ
      = ((3 : ℝ) ^ Φ ℓ) ^ k / (k.factorial : ℝ) := by rw [← three_rpow_natCast_eq]; ring
    _ ≤ (f ℓ 3 : ℝ) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf3 k) (by positivity)
    _ ≤ (Nat.choose (k + f ℓ 3) k : ℝ) := pow_div_factorial_le_choose_add k (f ℓ 3)

private lemma choose_add_three_le_rpow {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    (Nat.choose (k + f ℓ 3) k : ℝ) ≤
      ((1 + (k : ℝ)) ^ k / (k.factorial : ℝ)) * ((3 ^ k : ℕ) : ℝ) ^ Ψ ℓ := by
  have hψ : 0 ≤ Ψ ℓ := hf.psi_nonneg hℓ
  have h3_1 : (1 : ℝ) ≤ (3 : ℝ) ^ Ψ ℓ := Real.one_le_rpow (by norm_num) hψ
  have hf3 : (f ℓ 3 : ℝ) ≤ (3 : ℝ) ^ Ψ ℓ := by simpa using hf.le_rpow hℓ (by decide : 1 ≤ 3)
  have hk_le : (k : ℝ) ≤ (k : ℝ) * (3 : ℝ) ^ Ψ ℓ := le_mul_of_one_le_right (Nat.cast_nonneg k) h3_1
  calc (Nat.choose (k + f ℓ 3) k : ℝ)
      ≤ ((f ℓ 3 : ℝ) + (k : ℝ)) ^ k / (k.factorial : ℝ) := choose_add_le_pow_div_factorial k (f ℓ 3)
    _ ≤ ((1 + (k : ℝ)) * (3 : ℝ) ^ Ψ ℓ) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)
    _ = ((1 + (k : ℝ)) ^ k / (k.factorial : ℝ)) * ((3 ^ k : ℕ) : ℝ) ^ Ψ ℓ := by
        rw [mul_pow, three_rpow_natCast_eq]; ring


private lemma subleading_zero_tail_isEquivalent {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {m j₀ : ℕ} (hq : 2 ≤ m / 3) (hj₀ : 1 ≤ j₀)
    (htail0 : ∀ ℓ, 1 ≤ ℓ → ∀ j, 1 ≤ j → j < j₀ → tailPartitionCount E f ℓ j = 0)
    (hRbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc j₀ m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤
        C * ((3 ^ (m / 3 - 1) - 1 : ℕ) : ℝ) ^ Ψ ℓ) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ m : ℝ) -
        (1 / ((m / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (m / 3)) ~[atTop]
      (fun ℓ ↦ ((3 * ((m / 3 : ℕ) : ℝ) + 1) / 6 / (((m / 3) - 1).factorial : ℝ)) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (m / 3 - 1)) := by
  set q := m / 3
  let L : ℕ → ℝ := fun ℓ ↦
    (1 / (q.factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q
  let S : ℕ → ℝ := fun ℓ ↦
    ((3 * (q : ℝ) + 1) / 6 / ((q - 1).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 1)
  let R : ℕ → ℝ := fun ℓ ↦
    ∑ j ∈ Finset.Icc j₀ m,
      (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
        (tailPartitionCount E f ℓ j : ℝ)
  have hf3_atTop : Tendsto (fun ℓ ↦ (f ℓ 3 : ℝ)) atTop atTop :=
    tendsto_weight_atTop hf (by decide)
  have hg3_pos : ∀ ℓ, 1 ≤ ℓ → 0 < (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := fun ℓ hℓ ↦ by
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    have : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    linarith
  have hS_pos : ∀ᶠ ℓ in atTop, S ℓ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hcoeff : 0 < (3 * (q : ℝ) + 1) / 6 / ((q - 1).factorial : ℝ) := by positivity
    exact ne_of_gt (mul_pos hcoeff (pow_pos (hg3_pos ℓ hℓ) _))
  refine (Asymptotics.isEquivalent_iff_tendsto_one hS_pos).mpr ?_
  have hR_tendsto : Tendsto (fun ℓ ↦ R ℓ / S ℓ) atTop (𝓝 0) := by
    refine isEquivalent_rpow_sum_small (L := 3 ^ (q - 1)) hf.tendsto_atTop hf.exists_gap_bound
      (fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) hRbd
      (c_L := (3 * (q : ℝ) + 1) / 6 / ((q - 1).factorial : ℝ)) (by positivity) (fun ℓ hℓ ↦ ?_)
      (Nat.sub_lt (pow_pos (by decide) _) zero_lt_one)
    have hf3_rpow : (3 : ℝ) ^ Φ ℓ ≤ (f ℓ 3 : ℝ) := by
      simpa using hf.rpow_le hℓ (by decide : 1 ≤ 3)
    have hf3 : (3 : ℝ) ^ Φ ℓ ≤ (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := by
      rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]; linarith
    rw [← three_rpow_natCast_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf3 _) (by positivity)
  obtain ⟨C₀, hC₀0, hC₀⟩ := prod_range_add_sub_add_third_bound q (by omega)
  let c : ℝ := (q : ℝ) * (3 * (q : ℝ) + 1) / 6
  let M : ℕ → ℝ := fun ℓ ↦ (c / (q.factorial : ℝ)) * (f ℓ 3 : ℝ) ^ (q - 1)
  have hM_equiv : M ~[atTop] S := by
    have hcoeff : c / (q.factorial : ℝ) = (3 * (q : ℝ) + 1) / 6 / ((q - 1).factorial : ℝ) := by
      have hqf : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
        rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hq1 : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [c]; rw [hqf]; field_simp
    have hpow := isEquivalent_pow (isEquivalent_add_const_of_atTop hf3_atTop (1 / 3)) (q - 1)
    have hpow' : (fun ℓ ↦ (f ℓ 3 : ℝ) ^ (q - 1)) ~[atTop]
        (fun ℓ ↦ ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 1)) := by
      refine hpow.congr_right ?_
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    exact ((Asymptotics.IsEquivalent.refl (l := atTop) (u := fun _ ↦ c / (q.factorial : ℝ))).mul
      hpow').congr_right (Eventually.of_forall fun ℓ ↦ by dsimp only [S]; rw [hcoeff]; rfl)
  have hM_tendsto : Tendsto (fun ℓ ↦ M ℓ / S ℓ) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hS_pos).mp hM_equiv
  let E_err : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q + f ℓ 3) q : ℝ) - L ℓ - M ℓ
  have hE_tendsto : Tendsto (fun ℓ ↦ E_err ℓ / S ℓ) atTop (𝓝 0) := by
    have hbound : Tendsto (fun ℓ ↦ (C₀ / (q.factorial : ℝ)) *
        ((f ℓ 3 : ℝ) + (q : ℝ)) ^ (q - 2) / M ℓ) atTop (𝓝 0) := by
      have hlim : Tendsto (fun ℓ ↦ (C₀ / c) * (1 / (f ℓ 3 : ℝ)) *
          (1 + (q : ℝ) / (f ℓ 3 : ℝ)) ^ (q - 2)) atTop (𝓝 0) := by
        have h1' : Tendsto (fun ℓ ↦ 1 / (f ℓ 3 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hf3_atTop
        have h2' : Tendsto (fun ℓ ↦ (1 + (q : ℝ) / (f ℓ 3 : ℝ)) ^ (q - 2)) atTop
            (𝓝 ((1 + 0) ^ (q - 2))) :=
          ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hf3_atTop)).pow (q - 2))
        simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds.mul h1').mul h2')
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hx0 : (0 : ℝ) < (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
      have hqf0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hc0 : c ≠ 0 := by dsimp only [c]; positivity
      have hpow_split : (f ℓ 3 : ℝ) ^ (q - 1) = (f ℓ 3 : ℝ) * (f ℓ 3 : ℝ) ^ (q - 2) := by
        rw [show q - 1 = (q - 2) + 1 by omega, pow_succ']
      have hadd_split : ((f ℓ 3 : ℝ) + (q : ℝ)) ^ (q - 2) =
          (f ℓ 3 : ℝ) ^ (q - 2) * (1 + (q : ℝ) / (f ℓ 3 : ℝ)) ^ (q - 2) := by
        rw [← mul_pow]; congr 1; field_simp
      dsimp only [M]
      rw [hpow_split, hadd_split]
      field_simp
    have hEM : Tendsto (fun ℓ ↦ |E_err ℓ| / M ℓ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
        have hx0 : (0 : ℝ) < (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
        exact div_nonneg (abs_nonneg _) (mul_nonneg (by dsimp only [c]; positivity) (by positivity))
      · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
        have hx0 : (0 : ℝ) < (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
        have hMpos : 0 < M ℓ := mul_pos (by dsimp only [c]; positivity) (pow_pos hx0 _)
        refine div_le_div_of_nonneg_right ?_ hMpos.le
        have hg3 := restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)
        dsimp only [E_err, L, M]
        rw [choose_add_eq_prod_div_factorial, hg3, show (1 / (q.factorial : ℝ)) *
            (∏ i ∈ Finset.range q, ((f ℓ 3 : ℝ) + (i : ℝ) + 1)) -
            (1 / (q.factorial : ℝ)) * ((f ℓ 3 : ℝ) + 1 / 3) ^ q -
            (c / (q.factorial : ℝ)) * (f ℓ 3 : ℝ) ^ (q - 1) =
            (1 / (q.factorial : ℝ)) * (∏ i ∈ Finset.range q, ((f ℓ 3 : ℝ) + (i : ℝ) + 1) -
              ((f ℓ 3 : ℝ) + 1 / 3) ^ q - c * (f ℓ 3 : ℝ) ^ (q - 1)) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / (q.factorial : ℝ)) *
              |∏ i ∈ Finset.range q, ((f ℓ 3 : ℝ) + (i : ℝ) + 1) -
                ((f ℓ 3 : ℝ) + 1 / 3) ^ q - c * (f ℓ 3 : ℝ) ^ (q - 1)|
            ≤ (1 / (q.factorial : ℝ)) * (C₀ * ((f ℓ 3 : ℝ) + (q : ℝ)) ^ (q - 2)) :=
              mul_le_mul_of_nonneg_left (hC₀ (f ℓ 3 : ℝ) hx0.le) (by positivity)
          _ = (C₀ / (q.factorial : ℝ)) * ((f ℓ 3 : ℝ) + (q : ℝ)) ^ (q - 2) := by ring
    have hE_abs : Tendsto (fun ℓ ↦ |E_err ℓ / S ℓ|) atTop (𝓝 0) := by
      have hprod : Tendsto (fun ℓ ↦ (|E_err ℓ| / M ℓ) * (M ℓ / S ℓ)) atTop (𝓝 (0 * 1)) :=
        hEM.mul hM_tendsto
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hS_pos] with ℓ hℓ hS0
      have hx0 : (0 : ℝ) < (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
      have hSpos : 0 < S ℓ :=
        mul_pos (by positivity) (pow_pos (hg3_pos ℓ hℓ) _)
      have hMne : M ℓ ≠ 0 := ne_of_gt (mul_pos (by dsimp only [c]; positivity) (pow_pos hx0 _))
      rw [abs_div, abs_of_pos hSpos]
      field_simp
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hE_abs)
  have hsum_lim : Tendsto (fun ℓ ↦ M ℓ / S ℓ + E_err ℓ / S ℓ + R ℓ / S ℓ) atTop (𝓝 (1 + 0 + 0)) :=
    (hM_tendsto.add hE_tendsto).add hR_tendsto
  rw [add_zero, add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hp : (restrictedPartitionCount E f ℓ m : ℝ) = (Nat.choose (q + f ℓ 3) q : ℝ) + R ℓ := by
    rw [restrictedPartitionCount_eq_sum_choose_mul_tail h1 h3 f ℓ (hf.apply_one_eq_one hℓ) m]
    push_cast
    rw [sum_range_succ_eq_zero_add_Icc hj₀ fun j hj1 hjj ↦ by
      rw [htail0 ℓ hℓ j hj1 hjj, Nat.cast_zero, mul_zero]]
    simp [q, R]
  rw [Pi.div_apply, hp]
  dsimp only [E_err]
  ring

private lemma subleading_single_part_isEquivalent {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {m a j₀ : ℕ} (ha4 : 4 ≤ a) (hq : 2 ≤ m / 3) (hsub_a : (m - a) / 3 = m / 3 - 2)
    (ham : a ≤ m) (haj : a < j₀)
    (htail_a : ∀ ℓ, 1 ≤ ℓ → ∀ j, 1 ≤ j → j < j₀ →
      tailPartitionCount E f ℓ j = if j = a then f ℓ a else 0)
    (hdiv_a : ∀ ℓ, 1 ≤ ℓ →
      (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ) = (f ℓ a : ℝ) + 1 / (a : ℝ))
    (hRbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc j₀ m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤
        C * ((a * 3 ^ (m / 3 - 2) - 1 : ℕ) : ℝ) ^ Ψ ℓ) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ m : ℝ) -
        (1 / ((m / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (m / 3)) ~[atTop]
      (fun ℓ ↦ (1 / (((m / 3) - 2).factorial : ℝ)) *
        ((restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (m / 3 - 2)) := by
  set q := m / 3
  let L : ℕ → ℝ := fun ℓ ↦
    (1 / (q.factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q
  let S : ℕ → ℝ := fun ℓ ↦
    (1 / ((q - 2).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 2)
  let M : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ a : ℝ)
  let R : ℕ → ℝ := fun ℓ ↦
    ∑ j ∈ Finset.Icc j₀ m,
      (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
        (tailPartitionCount E f ℓ j : ℝ)
  have hf3_atTop : Tendsto (fun ℓ ↦ (f ℓ 3 : ℝ)) atTop atTop :=
    tendsto_weight_atTop hf (by decide)
  have hfa_atTop : Tendsto (fun ℓ ↦ (f ℓ a : ℝ)) atTop atTop :=
    tendsto_weight_atTop hf (by omega)
  have hg3_pos : ∀ ℓ, 1 ≤ ℓ → 0 < (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := fun ℓ hℓ ↦ by
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    have : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    linarith
  have hga_pos : ∀ ℓ, 1 ≤ ℓ → 0 < (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ) := fun ℓ hℓ ↦ by
    rw [hdiv_a ℓ hℓ]
    have : (1 : ℝ) ≤ (f ℓ a : ℝ) := by exact_mod_cast hf.one_le hℓ (by omega)
    positivity
  have hS_pos : ∀ᶠ ℓ in atTop, S ℓ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact ne_of_gt (mul_pos (mul_pos (by positivity) (hga_pos ℓ hℓ)) (pow_pos (hg3_pos ℓ hℓ) _))
  have hS_lb : ∀ ℓ, 1 ≤ ℓ →
      (1 / ((q - 2).factorial : ℝ)) * ((a * 3 ^ (q - 2) : ℕ) : ℝ) ^ Φ ℓ ≤ S ℓ := fun ℓ hℓ ↦ by
    have hfa_r : (a : ℝ) ^ Φ ℓ ≤ (f ℓ a : ℝ) := hf.rpow_le hℓ (by omega)
    have hfa : (a : ℝ) ^ Φ ℓ ≤ (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ) := by
      rw [hdiv_a ℓ hℓ]; linarith [show (0 : ℝ) < 1 / (a : ℝ) by positivity]
    have hf3_r : (3 : ℝ) ^ Φ ℓ ≤ (f ℓ 3 : ℝ) := by simpa using hf.rpow_le hℓ (by decide : 1 ≤ 3)
    have hf3 : (3 : ℝ) ^ Φ ℓ ≤ (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := by
      rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]; linarith
    have hmul : ((a * 3 ^ (q - 2) : ℕ) : ℝ) ^ Φ ℓ =
        (a : ℝ) ^ Φ ℓ * ((3 : ℝ) ^ Φ ℓ) ^ (q - 2) := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        three_rpow_natCast_eq]
    rw [hmul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfa (by positivity))
      (pow_le_pow_left₀ (by positivity) hf3 _) (by positivity) (by positivity)
  have hM_equiv : M ~[atTop] S := by
    have hg3_equiv : (fun ℓ ↦ (f ℓ 3 : ℝ)) ~[atTop]
        (fun ℓ ↦ (restrictedDivisorSum E f ℓ 3 : ℝ) / 3) :=
      (isEquivalent_add_const_of_atTop hf3_atTop (1 / 3)).congr_right
        (by filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
            rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)])
    have hga_equiv : (fun ℓ ↦ (f ℓ a : ℝ)) ~[atTop]
        (fun ℓ ↦ (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) :=
      (isEquivalent_add_const_of_atTop hfa_atTop (1 / (a : ℝ))).congr_right
        (by filter_upwards [eventually_ge_atTop 1] with ℓ hℓ; rw [hdiv_a ℓ hℓ])
    have hch := isEquivalent_choose_add_of_equiv hf3_atTop hg3_equiv (q - 2)
    exact (hch.mul hga_equiv).congr_right (Eventually.of_forall fun ℓ ↦ by
      dsimp only [S]; simp only [Pi.mul_apply]; ring)
  have hM_tendsto : Tendsto (fun ℓ ↦ M ℓ / S ℓ) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hS_pos).mp hM_equiv
  have hR_tendsto : Tendsto (fun ℓ ↦ R ℓ / S ℓ) atTop (𝓝 0) :=
    isEquivalent_rpow_sum_small (L := a * 3 ^ (q - 2)) hf.tendsto_atTop hf.exists_gap_bound
      (fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) hRbd
      (c_L := 1 / ((q - 2).factorial : ℝ)) (by positivity) hS_lb
      (Nat.sub_lt (Nat.mul_pos (by omega) (pow_pos (by decide) _)) zero_lt_one)
  obtain ⟨C₀, hC₀0, hC₀⟩ := prod_range_add_sub_add_third_bound q (by omega)
  let c : ℝ := (q : ℝ) * (3 * (q : ℝ) + 1) / 6
  let C₁ : ℝ := (c + C₀ * (1 + (q : ℝ)) ^ (q - 2)) / (q.factorial : ℝ)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hC₁0 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hE_abs : Tendsto (fun ℓ ↦ |(Nat.choose (q + f ℓ 3) q : ℝ) - L ℓ| / S ℓ) atTop (𝓝 0) := by
    refine isEquivalent_rpow_sum_small (L := a * 3 ^ (q - 2)) (B_nat := 3 ^ (q - 1))
      hf.tendsto_atTop hf.exists_gap_bound (fun _ _ ↦ abs_nonneg _) ⟨C₁, hC₁0, fun ℓ hℓ ↦ ?_⟩
      (c_L := 1 / ((q - 2).factorial : ℝ)) (by positivity) hS_lb ?_
    · have hf3_1 : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
      have hf3_le : (f ℓ 3 : ℝ) ≤ (3 : ℝ) ^ Ψ ℓ := by
        simpa using hf.le_rpow hℓ (by decide : 1 ≤ 3)
      set x : ℝ := (f ℓ 3 : ℝ)
      have hxq : x + (q : ℝ) ≤ (1 + (q : ℝ)) * x := by nlinarith
      have hxpow : x ^ (q - 2) ≤ x ^ (q - 1) := pow_le_pow_right₀ hf3_1 (by omega)
      have hxp : (x + (q : ℝ)) ^ (q - 2) ≤ (1 + (q : ℝ)) ^ (q - 2) * x ^ (q - 1) :=
        (pow_le_pow_left₀ (by positivity) hxq _).trans
          ((mul_pow (1 + (q : ℝ)) x (q - 2)).symm ▸ mul_le_mul_of_nonneg_left hxpow (by positivity))
      have htri := abs_add_le
        (∏ i ∈ Finset.range q, (x + (i : ℝ) + 1) - (x + 1 / 3) ^ q - c * x ^ (q - 1))
        (c * x ^ (q - 1))
      rw [sub_add_cancel] at htri
      have hbd : |∏ i ∈ Finset.range q, (x + (i : ℝ) + 1) - (x + 1 / 3) ^ q| ≤
          (c + C₀ * (1 + (q : ℝ)) ^ (q - 2)) * x ^ (q - 1) := by
        calc |∏ i ∈ Finset.range q, (x + (i : ℝ) + 1) - (x + 1 / 3) ^ q|
            ≤ _ := htri
          _ ≤ C₀ * (x + (q : ℝ)) ^ (q - 2) + c * x ^ (q - 1) := by
              rw [abs_of_nonneg (mul_nonneg hc0 (by positivity))]
              exact add_le_add (hC₀ x (by linarith)) le_rfl
          _ ≤ C₀ * ((1 + (q : ℝ)) ^ (q - 2) * x ^ (q - 1)) + c * x ^ (q - 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hxp hC₀0) le_rfl
          _ = (c + C₀ * (1 + (q : ℝ)) ^ (q - 2)) * x ^ (q - 1) := by ring
      have hdiff : |(Nat.choose (q + f ℓ 3) q : ℝ) - L ℓ| ≤ C₁ * x ^ (q - 1) := by
        dsimp only [L, C₁]
        rw [choose_add_eq_prod_div_factorial, restrictedDivisorSum_three_eq h1 h3
          (hf.apply_one_eq_one hℓ), ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / (q.factorial : ℝ)) *
              |∏ i ∈ Finset.range q, (x + (i : ℝ) + 1) - (x + 1 / 3) ^ q|
            ≤ (1 / (q.factorial : ℝ)) * ((c + C₀ * (1 + (q : ℝ)) ^ (q - 2)) * x ^ (q - 1)) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = _ := by ring
      exact hdiff.trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hf3_le _).trans_eq (three_rpow_natCast_eq _ _)) hC₁0)
    · rw [show q - 1 = (q - 2) + 1 by omega, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide : 0 < 3) _)
  have hE_tendsto : Tendsto (fun ℓ ↦ ((Nat.choose (q + f ℓ 3) q : ℝ) - L ℓ) / S ℓ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hE_abs.congr' (by
        filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
        rw [abs_div, abs_of_pos (mul_pos (mul_pos (by positivity) (hga_pos ℓ hℓ))
          (pow_pos (hg3_pos ℓ hℓ) _))]))
  refine (Asymptotics.isEquivalent_iff_tendsto_one hS_pos).mpr ?_
  have hsum_lim : Tendsto (fun ℓ ↦
      ((Nat.choose (q + f ℓ 3) q : ℝ) - L ℓ) / S ℓ + M ℓ / S ℓ + R ℓ / S ℓ) atTop
      (𝓝 (0 + 1 + 0)) :=
    (hE_tendsto.add hM_tendsto).add hR_tendsto
  rw [zero_add, add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hp : (restrictedPartitionCount E f ℓ m : ℝ) =
      (Nat.choose (q + f ℓ 3) q : ℝ) + M ℓ + R ℓ := by
    rw [restrictedPartitionCount_eq_sum_choose_mul_tail h1 h3 f ℓ (hf.apply_one_eq_one hℓ) m]
    push_cast
    rw [sum_range_succ_eq_zero_add_single_add_Icc (a := a) (by omega) haj ham
      fun j hj1 hjj hjne ↦ by rw [htail_a ℓ hℓ j hj1 hjj, ite_eq_right hjne, Nat.cast_zero,
        mul_zero]]
    rw [tailPartitionCount_zero, Nat.cast_one, mul_one,
      htail_a ℓ hℓ a (by omega) haj, ite_eq_left rfl, Nat.sub_zero, hsub_a]
  rw [Pi.div_apply, hp]
  ring

private lemma isEquivalent_betas_of_subleading {u L S S_paper : ℕ → ℝ}
    (hsub : (fun ℓ ↦ u ℓ - L ℓ) ~[atTop] S) (hL_ne : ∀ᶠ ℓ in atTop, L ℓ ≠ 0)
    (hSL : Tendsto (fun ℓ ↦ S ℓ / L ℓ) atTop (𝓝 0))
    (hSpL : Tendsto (fun ℓ ↦ S_paper ℓ / L ℓ) atTop (𝓝 0)) :
    u ~[atTop] (fun ℓ ↦ L ℓ + S ℓ) ∧ u ~[atTop] (fun ℓ ↦ L ℓ + S_paper ℓ) := by
  have huL : u ~[atTop] L :=
    hsub.trans_isLittleO ((Asymptotics.isLittleO_iff_tendsto'
      (by filter_upwards [hL_ne] with ℓ hℓ h0; exact absurd h0 hℓ)).mpr hSL)
  have hadd : ∀ {T : ℕ → ℝ}, Tendsto (fun ℓ ↦ T ℓ / L ℓ) atTop (𝓝 0) →
      u ~[atTop] (fun ℓ ↦ L ℓ + T ℓ) := fun {T} hTL ↦ by
    have hLT : (fun ℓ ↦ L ℓ + T ℓ) ~[atTop] L :=
      Asymptotics.IsEquivalent.refl.add_isLittleO
        ((Asymptotics.isLittleO_iff_tendsto'
          (by filter_upwards [hL_ne] with ℓ hℓ h0; exact absurd h0 hℓ)).mpr hTL)
    exact huL.trans hLT.symm
  exact ⟨hadd hSL, hadd hSpL⟩

private lemma ratio_const_pow_pred_tendsto_zero {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    (q : ℕ) (hq : 1 ≤ q) (c : ℝ) :
    Tendsto (fun ℓ ↦
      (c / ((q - 1).factorial : ℝ) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 1)) /
        (1 / (q.factorial : ℝ) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q)) atTop (𝓝 0) := by
  have hf3_atTop : Tendsto (fun ℓ ↦ (f ℓ 3 : ℝ)) atTop atTop := tendsto_weight_atTop hf (by decide)
  have hg3_atTop : Tendsto (fun ℓ ↦ (restrictedDivisorSum E f ℓ 3 : ℝ) / 3) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hf3_atTop
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]; linarith
  have hlim : Tendsto (fun ℓ ↦ (c * (q : ℝ)) / ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg3_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hg3_pos : 0 < (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := by
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    have : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    linarith
  have hpow : ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q =
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
  have hqf : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, Nat.factorial_succ, Nat.cast_mul,
      Nat.sub_add_cancel hq]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hgpow : ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 1) ≠ 0 := pow_ne_zero _ hg3_pos.ne'
  rw [hpow, hqf]; field_simp

private lemma ratio_single_part_tendsto_zero {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {a q : ℕ} (ha2 : 2 ≤ a) (ha9 : a < 9) (hq : 2 ≤ q)
    (hdiv_a : ∀ ℓ, 1 ≤ ℓ →
      (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ) = (f ℓ a : ℝ) + 1 / (a : ℝ)) :
    Tendsto (fun ℓ ↦
      (1 / ((q - 2).factorial : ℝ) * ((restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 2)) /
        (1 / (q.factorial : ℝ) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun ℓ ↦
      ((restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) /
        (((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ 2)) atTop (𝓝 0) := by
    refine isEquivalent_rpow_sum_small (L := 9) hf.tendsto_atTop hf.exists_gap_bound
      (fun ℓ hℓ ↦ by rw [hdiv_a ℓ hℓ]; positivity)
      ⟨2, by positivity, fun ℓ hℓ ↦ ?_⟩ (c_L := 1) (by positivity) (fun ℓ hℓ ↦ ?_) ha9
    · have hψ : 0 ≤ Ψ ℓ := hf.psi_nonneg hℓ
      have ha_pos : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ Ψ ℓ := Real.one_le_rpow ha_pos hψ
      have hfa : (f ℓ a : ℝ) ≤ (a : ℝ) ^ Ψ ℓ := hf.le_rpow hℓ (by omega)
      have h1a : 1 / (a : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ a))
        (Nat.cast_nonneg a)
      rw [hdiv_a ℓ hℓ]; linarith
    · have hf3 : (3 : ℝ) ^ Φ ℓ ≤ (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := by
        have h3' : (3 : ℝ) ^ Φ ℓ ≤ (f ℓ 3 : ℝ) := by simpa using hf.rpow_le hℓ (by decide : 1 ≤ 3)
        rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]; linarith
      have h9 : ((9 : ℕ) : ℝ) ^ Φ ℓ = ((3 : ℝ) ^ Φ ℓ) ^ 2 := by
        simpa [show (3 ^ 2 : ℕ) = 9 by decide] using (three_rpow_natCast_eq 2 (Φ ℓ)).symm
      rw [one_mul, h9]
      exact pow_le_pow_left₀ (by positivity) hf3 2
  have hmul := hbase.const_mul ((q.factorial : ℝ) / ((q - 2).factorial : ℝ))
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hg3_pos : 0 < (restrictedDivisorSum E f ℓ 3 : ℝ) / 3 := by
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    have : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    linarith
  have hpow : ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q =
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ 2 *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 2) := by
    rw [← pow_add, show 2 + (q - 2) = q by omega]
  have hqf0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq20 : ((q - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow0 : ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 2) ≠ 0 :=
    pow_ne_zero _ hg3_pos.ne'
  have hsq0 : ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ 2 ≠ 0 := pow_ne_zero _ hg3_pos.ne'
  rw [hpow]; field_simp

private lemma choose_mul_choose_isEquivalent {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {a q : ℕ} (ha2 : 2 ≤ a)
    (hdiv_a : ∀ ℓ, 1 ≤ ℓ →
      (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ) = (f ℓ a : ℝ) + 1 / (a : ℝ))
    (hq : 2 ≤ q) :
    (fun ℓ ↦ (Nat.choose (q + f ℓ 3) q : ℝ) *
        ((Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ a : ℝ))) ~[atTop]
      (fun ℓ ↦ (1 / ((q.factorial : ℝ) * ((q - 2).factorial : ℝ))) *
        ((restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (2 * q - 2)) := by
  have hf3_atTop : Tendsto (fun ℓ ↦ (f ℓ 3 : ℝ)) atTop atTop :=
    tendsto_weight_atTop hf (by decide)
  have hfa_atTop : Tendsto (fun ℓ ↦ (f ℓ a : ℝ)) atTop atTop :=
    tendsto_weight_atTop hf ha2
  have hg3_equiv : (fun ℓ ↦ (f ℓ 3 : ℝ)) ~[atTop]
      (fun ℓ ↦ (restrictedDivisorSum E f ℓ 3 : ℝ) / 3) :=
    (isEquivalent_add_const_of_atTop hf3_atTop (1 / 3)).congr_right
      (by filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
          rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)])
  have hga_equiv : (fun ℓ ↦ (f ℓ a : ℝ)) ~[atTop]
      (fun ℓ ↦ (restrictedDivisorSum E f ℓ a : ℝ) / (a : ℝ)) :=
    (isEquivalent_add_const_of_atTop hfa_atTop (1 / (a : ℝ))).congr_right
      (by filter_upwards [eventually_ge_atTop 1] with ℓ hℓ; rw [hdiv_a ℓ hℓ])
  have hA := isEquivalent_choose_add_of_equiv hf3_atTop hg3_equiv q
  have hC := (isEquivalent_choose_add_of_equiv hf3_atTop hg3_equiv (q - 2)).mul hga_equiv
  refine (hA.mul hC).congr_right (Eventually.of_forall fun ℓ ↦ ?_)
  have hpow : ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ q *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (q - 2) =
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (2 * q - 2) := by
    rw [← pow_add, show q + (q - 2) = 2 * q - 2 by omega]
  simp only [Pi.mul_apply]
  rw [← hpow]; ring

private lemma exampleThree_discr_AC_helpers {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {a q : ℕ} (ha : 2 ≤ a) (ha9 : a < 9) (hq : 2 ≤ q) :
    Tendsto (fun ℓ ↦ ((Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ a : ℝ)) /
        (Nat.choose (q + f ℓ 3) q : ℝ)) atTop (𝓝 0) ∧
      (∀ R : ℕ → ℝ, (∀ ℓ, 0 ≤ R ℓ) →
        (∃ K, 0 ≤ K ∧ ∀ ℓ, 1 ≤ ℓ → R ℓ ≤ K * ((a * 3 ^ (q - 2) - 1 : ℕ) : ℝ) ^ Ψ ℓ) →
        Tendsto (fun ℓ ↦ R ℓ / ((Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ a : ℝ)))
          atTop (𝓝 0)) ∧
      (∀ R : ℕ → ℝ, (∀ ℓ, 0 ≤ R ℓ) →
        (∃ K, 0 ≤ K ∧ ∀ ℓ, 1 ≤ ℓ → R ℓ ≤ K * ((a * 3 ^ (q - 2) - 1 : ℕ) : ℝ) ^ Ψ ℓ) →
        Tendsto (fun ℓ ↦ R ℓ / (Nat.choose (q + f ℓ 3) q : ℝ)) atTop (𝓝 0)) ∧
      (∀ᶠ ℓ in atTop,
        (Nat.choose (q + f ℓ 3) q : ℝ) *
          ((Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ a : ℝ)) ≠ 0) := by
  let A : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q + f ℓ 3) q : ℝ)
  let C : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ a : ℝ)
  have hA_lb : ∀ ℓ, 1 ≤ ℓ → (1 / (q.factorial : ℝ)) * ((3 ^ q : ℕ) : ℝ) ^ Φ ℓ ≤ A ℓ :=
    fun ℓ hℓ ↦ rpow_le_choose_add_three hf hℓ q
  have hC_lb : ∀ ℓ, 1 ≤ ℓ →
      (1 / ((q - 2).factorial : ℝ)) * ((a * 3 ^ (q - 2) : ℕ) : ℝ) ^ Φ ℓ ≤ C ℓ := fun ℓ hℓ ↦ by
    have ha_r : (a : ℝ) ^ Φ ℓ ≤ (f ℓ a : ℝ) := hf.rpow_le hℓ (by omega)
    have hch := rpow_le_choose_add_three hf hℓ (q - 2)
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm ((a : ℝ) ^ _),
      ← mul_assoc]
    exact mul_le_mul hch ha_r (by positivity) (by positivity)
  have hC_ub : ∀ ℓ, 1 ≤ ℓ →
      C ℓ ≤ ((1 + ((q - 2 : ℕ) : ℝ)) ^ (q - 2) / ((q - 2).factorial : ℝ)) *
        ((a * 3 ^ (q - 2) : ℕ) : ℝ) ^ Ψ ℓ := fun ℓ hℓ ↦ by
    have ha_r : (f ℓ a : ℝ) ≤ (a : ℝ) ^ Ψ ℓ := hf.le_rpow hℓ (by omega)
    have hch := choose_add_three_le_rpow hf hℓ (q - 2)
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm ((a : ℝ) ^ _),
      ← mul_assoc]
    exact mul_le_mul hch ha_r (by positivity) (by positivity)
  have halt : a * 3 ^ (q - 2) < 3 ^ q :=
    (Nat.mul_lt_mul_of_pos_right (ha9.trans_eq (by decide : 9 = 3 ^ 2))
      (pow_pos (by decide : 0 < 3) _)).trans_eq
      (by rw [← pow_add, show 2 + (q - 2) = q by omega])
  have hasub : a * 3 ^ (q - 2) - 1 < a * 3 ^ (q - 2) :=
    Nat.sub_lt (Nat.mul_pos (by omega) (pow_pos (by decide) _)) zero_lt_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isEquivalent_rpow_sum_small hf.tendsto_atTop hf.exists_gap_bound
      (fun ℓ _ ↦ by positivity) ⟨_, by positivity, hC_ub⟩ (by positivity) hA_lb halt
  · exact fun R hRn hRb ↦ isEquivalent_rpow_sum_small hf.tendsto_atTop hf.exists_gap_bound
      (fun ℓ _ ↦ hRn ℓ) hRb (by positivity) hC_lb hasub
  · exact fun R hRn hRb ↦ isEquivalent_rpow_sum_small hf.tendsto_atTop hf.exists_gap_bound
      (fun ℓ _ ↦ hRn ℓ) hRb (by positivity) hA_lb (hasub.trans halt)
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hApos : 0 < A ℓ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hCpos : 0 < C ℓ :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (hf.one_le hℓ (by omega)))
    exact (mul_pos hApos hCpos).ne'

/-! ### 2. Example 3 (2): $1, 3, 7 \notin E$ and $2, 4, 5, 6, 8, 9 \in E$ -/

/-- Leading asymptotic growth term $\frac{1}{\lfloor n / 3 \rfloor !}
\left(\frac{g_{E, \ell}(3)}{3}\right)^{\lfloor n / 3 \rfloor}$ for Example 3 (2) and (3). -/
noncomputable def exampleThreeLeading (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  (1 / ((n / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (n / 3)

@[simp, grind =]
theorem exampleThreeLeading_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreeLeading E f ℓ n =
      (1 / ((n / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ (n / 3) := rfl

/-- Exact subleading growth term for $p_{E, \ell}(n)$ in Example 3 (2) ($n \ge 6$), using the
repaired binomial-expansion coefficient $\frac{3 \lfloor n / 3 \rfloor + 1}{6}$ when
$n \equiv 0 \pmod 3$. -/
noncomputable def exampleThreePartTwoSubleading (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  if n % 3 = 0 then
    ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6 / (((n - 3) / 3).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
  else if n % 3 = 1 then
    (1 / (((n - 7) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 7 : ℝ) / 7) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 7) / 3)
  else
    (1 / (((n - 8) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 7 : ℝ) / 7) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 8) / 3)

theorem exampleThreePartTwoSubleading_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartTwoSubleading E f ℓ n =
      if n % 3 = 0 then
        ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6 / (((n - 3) / 3).factorial : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
      else if n % 3 = 1 then
        (1 / (((n - 7) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 7 : ℝ) / 7) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 7) / 3)
      else
        (1 / (((n - 8) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 7 : ℝ) / 7) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 8) / 3) := rfl

/-- Printed subleading term in Example 3 (2) with coefficient $2 / 3$ for $n \equiv 0 \pmod 3$. -/
noncomputable def exampleThreePartTwoPaperSubleading (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  if n % 3 = 0 then
    ((2 / 3 : ℝ) / (((n - 3) / 3).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
  else exampleThreePartTwoSubleading E f ℓ n

theorem exampleThreePartTwoPaperSubleading_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartTwoPaperSubleading E f ℓ n =
      if n % 3 = 0 then
        ((2 / 3 : ℝ) / (((n - 3) / 3).factorial : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
      else exampleThreePartTwoSubleading E f ℓ n := rfl

/-- Repaired leading-plus-subleading expansion $\beta_n(\ell)$ for Example 3 (2). -/
noncomputable def exampleThreePartTwoBeta (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  exampleThreeLeading E f ℓ n + exampleThreePartTwoSubleading E f ℓ n

theorem exampleThreePartTwoBeta_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartTwoBeta E f ℓ n =
      exampleThreeLeading E f ℓ n + exampleThreePartTwoSubleading E f ℓ n := rfl

/-- Printed leading-plus-subleading expansion $\beta_n(\ell)$ for Example 3 (2). -/
noncomputable def exampleThreePartTwoPaperBeta (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  exampleThreeLeading E f ℓ n + exampleThreePartTwoPaperSubleading E f ℓ n

theorem exampleThreePartTwoPaperBeta_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartTwoPaperBeta E f ℓ n =
      exampleThreeLeading E f ℓ n + exampleThreePartTwoPaperSubleading E f ℓ n := rfl

/-- Exact second-order asymptotic equivalence for $p_{E, \ell}(n)$ in Example 3 (2) ($n \ge 6$). -/
theorem restrictedPartitionCount_subleading_exampleThreePartTwo_isEquivalent {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ) - exampleThreeLeading E f ℓ n) ~[atTop]
      (fun ℓ ↦ exampleThreePartTwoSubleading E f ℓ n) := by
  rcases eq_or_ne (n % 3) 0 with hmod | hne
  · have hsub := subleading_zero_tail_isEquivalent h1 h3 hf (m := n) (j₀ := 7) (by omega)
      (by decide) (fun ℓ _ j hj1 hj7 ↦ by
        rw [tailPartitionCount_eq_of_seven h7 h2 h4 h5 h6 h8 h9 f ℓ j (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)])
      (tail_sum_exampleThreePartTwo_mod_zero_bound hf h2 h4 h5 h6 h8 h9 hn hmod)
    refine hsub.congr_right (Eventually.of_forall fun ℓ ↦ ?_)
    dsimp only [exampleThreePartTwoSubleading]
    rw [ite_eq_left hmod, show n / 3 - 1 = (n - 3) / 3 by omega]
  · have hsub := subleading_single_part_isEquivalent h1 h3 hf (m := n) (a := 7) (j₀ := 10)
      (by decide) (by omega) (by omega) (by omega) (by decide)
      (fun ℓ _ j hj1 hj10 ↦ by
        rw [tailPartitionCount_eq_of_seven h7 h2 h4 h5 h6 h8 h9 f ℓ j (by omega),
          ite_eq_right (by omega)])
      (fun ℓ hℓ ↦ restrictedDivisorSum_seven_eq h1 h7 (hf.apply_one_eq_one hℓ))
      (tail_sum_exampleThreePartTwo_subleading_bound hf h2 h4 h5 h6 h8 h9
        (q := n / 3) (m := n) (j₀ := 10) (by omega) (by omega) (Or.inl le_rfl))
    refine hsub.congr_right (Eventually.of_forall fun ℓ ↦ ?_)
    dsimp only [exampleThreePartTwoSubleading]
    rw [ite_eq_right hne]
    split_ifs <;> [rw [show n / 3 - 2 = (n - 7) / 3 by omega];
      rw [show n / 3 - 2 = (n - 8) / 3 by omega]] <;> simp only [Nat.cast_ofNat]

private lemma exampleThreePartTwo_subleading_ratios {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (∀ᶠ ℓ in atTop, exampleThreeLeading E f ℓ n ≠ 0) ∧
      Tendsto (fun ℓ ↦ exampleThreePartTwoSubleading E f ℓ n / exampleThreeLeading E f ℓ n)
        atTop (𝓝 0) ∧
      Tendsto (fun ℓ ↦ exampleThreePartTwoPaperSubleading E f ℓ n / exampleThreeLeading E f ℓ n)
        atTop (𝓝 0) := by
  have hL_ne : ∀ᶠ ℓ in atTop, exampleThreeLeading E f ℓ n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    dsimp only [exampleThreeLeading]
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    have : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    positivity
  have hSub : Tendsto (fun ℓ ↦
      exampleThreePartTwoSubleading E f ℓ n / exampleThreeLeading E f ℓ n) atTop (𝓝 0) := by
    rcases eq_or_ne (n % 3) 0 with hmod | hne
    · refine (ratio_const_pow_pred_tendsto_zero h1 h3 hf (n / 3) (by omega)
        ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6)).congr fun ℓ ↦ ?_
      dsimp only [exampleThreePartTwoSubleading, exampleThreeLeading]
      rw [ite_eq_left hmod, show n / 3 - 1 = (n - 3) / 3 by omega]
    · refine (ratio_single_part_tendsto_zero h1 h3 hf (a := 7) (q := n / 3)
        (by decide) (by decide) (by omega)
        fun ℓ hℓ ↦ restrictedDivisorSum_seven_eq h1 h7 (hf.apply_one_eq_one hℓ)).congr fun ℓ ↦ ?_
      dsimp only [exampleThreePartTwoSubleading, exampleThreeLeading]
      rw [ite_eq_right hne]
      split_ifs <;> [rw [show n / 3 - 2 = (n - 7) / 3 by omega];
        rw [show n / 3 - 2 = (n - 8) / 3 by omega]] <;> simp only [Nat.cast_ofNat]
  refine ⟨hL_ne, hSub, ?_⟩
  rcases eq_or_ne (n % 3) 0 with h0 | hne
  · refine (ratio_const_pow_pred_tendsto_zero h1 h3 hf (n / 3) (by omega) (2 / 3)).congr fun ℓ ↦ ?_
    dsimp only [exampleThreePartTwoPaperSubleading, exampleThreeLeading]
    rw [ite_eq_left h0, show n / 3 - 1 = (n - 3) / 3 by omega]
  · exact hSub.congr fun ℓ ↦ by
      dsimp only [exampleThreePartTwoPaperSubleading]; rw [ite_eq_right hne]

/-- First-order asymptotic equivalence $p_{E, \ell}(n) \sim \beta_n(\ell)$ for Example 3 (2) with
the repaired subleading expansion ($n \ge 6$). -/
theorem restrictedPartitionCount_exampleThreePartTwo_isEquivalent {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ exampleThreePartTwoBeta E f ℓ n) :=
  (isEquivalent_betas_of_subleading
    (restrictedPartitionCount_subleading_exampleThreePartTwo_isEquivalent
      h1 h3 h7 h2 h4 h5 h6 h8 h9 hf hn)
    (exampleThreePartTwo_subleading_ratios h1 h3 h7 hf hn).1
    (exampleThreePartTwo_subleading_ratios h1 h3 h7 hf hn).2.1
    (exampleThreePartTwo_subleading_ratios h1 h3 h7 hf hn).2.2).1

/-- First-order asymptotic equivalence $p_{E, \ell}(n) \sim \beta_n^{\mathrm{paper}}(\ell)$ for
Example 3 (2) ($n \ge 6$). -/
theorem restrictedPartitionCount_exampleThreePartTwo_paperBeta_isEquivalent {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ exampleThreePartTwoPaperBeta E f ℓ n) :=
  (isEquivalent_betas_of_subleading
    (restrictedPartitionCount_subleading_exampleThreePartTwo_isEquivalent
      h1 h3 h7 h2 h4 h5 h6 h8 h9 hf hn)
    (exampleThreePartTwo_subleading_ratios h1 h3 h7 hf hn).1
    (exampleThreePartTwo_subleading_ratios h1 h3 h7 hf hn).2.1
    (exampleThreePartTwo_subleading_ratios h1 h3 h7 hf hn).2.2).2

/-- Asymptotic expansion of $\Delta_{E, \ell}(n)$ in Example 3 (2) for $n \ge 6$,
$n \equiv 1 \pmod 3$:
$\Delta_{E, \ell}(n) \sim \frac{1}{\left(\frac{n - 1}{3}\right)! \left(\frac{n - 7}{3}\right)!}
\frac{g_{E, \ell}(7)}{7} \left(\frac{g_{E, \ell}(3)}{3}\right)^{\frac{2n - 8}{3}}$. -/
theorem restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) :
    (fun ℓ ↦ (restrictedDiscr E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ (1 / ((((n - 1) / 3).factorial : ℝ) * (((n - 7) / 3).factorial : ℝ))) *
        ((restrictedDivisorSum E f ℓ 7 : ℝ) / 7) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((2 * n - 8) / 3)) := by
  set q := (n - 1) / 3
  have hq : 2 ≤ q := by omega
  let A : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q + f ℓ 3) q : ℝ)
  let C : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ 7 : ℝ)
  let R₀ : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.Icc 7 (n - 1),
    (Nat.choose (((n - 1) - j) / 3 + f ℓ 3) (((n - 1) - j) / 3) : ℝ) *
      (tailPartitionCount E f ℓ j : ℝ)
  let R₁ : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.Icc 10 n,
    (Nat.choose ((n - j) / 3 + f ℓ 3) ((n - j) / 3) : ℝ) * (tailPartitionCount E f ℓ j : ℝ)
  let R₂ : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.Icc 10 (n + 1),
    (Nat.choose (((n + 1) - j) / 3 + f ℓ 3) (((n + 1) - j) / 3) : ℝ) *
      (tailPartitionCount E f ℓ j : ℝ)
  obtain ⟨K₀, hK₀0, hR₀_bd⟩ := tail_sum_exampleThreePartTwo_subleading_bound hf h2 h4 h5 h6 h8 h9
    hq (by omega : n - 1 ≤ 3 * q + 2) (Or.inr ⟨rfl, by omega⟩)
  obtain ⟨K₁, hK₁0, hR₁_bd⟩ := tail_sum_exampleThreePartTwo_subleading_bound hf h2 h4 h5 h6 h8 h9
    hq (by omega : n ≤ 3 * q + 2) (Or.inl le_rfl)
  obtain ⟨K₂, hK₂0, hR₂_bd⟩ := tail_sum_exampleThreePartTwo_subleading_bound hf h2 h4 h5 h6 h8 h9
    hq (by omega : n + 1 ≤ 3 * q + 2) (Or.inl le_rfl)
  obtain ⟨hCA, hR_C, hR_A, hAC_ne⟩ :=
    exampleThree_discr_AC_helpers hf (a := 7) (q := q) (by decide) (by decide) hq
  have hR₀C := hR_C R₀ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₀, hK₀0, hR₀_bd⟩
  have hR₁C := hR_C R₁ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₁, hK₁0, hR₁_bd⟩
  have hR₂C := hR_C R₂ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₂, hK₂0, hR₂_bd⟩
  have hR₀A := hR_A R₀ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₀, hK₀0, hR₀_bd⟩
  have hR₁A := hR_A R₁ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₁, hK₁0, hR₁_bd⟩
  have hAC_ne' : ∀ᶠ ℓ in atTop, A ℓ * C ℓ ≠ 0 := hAC_ne
  have hdisc_AC : (fun ℓ ↦ (restrictedDiscr E f ℓ n : ℝ)) ~[atTop] (fun ℓ ↦ A ℓ * C ℓ) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one hAC_ne').mpr ?_
    have hlim : Tendsto (fun ℓ ↦ 1 + C ℓ / A ℓ + 2 * (R₁ ℓ / C ℓ) + 2 * (R₁ ℓ / A ℓ) -
        R₂ ℓ / C ℓ - R₀ ℓ / C ℓ - R₀ ℓ / A ℓ + (R₁ ℓ / A ℓ) * (R₁ ℓ / C ℓ) -
        (R₀ ℓ / A ℓ) * (R₂ ℓ / C ℓ)) atTop (𝓝 1) := by
      simpa only [add_zero, sub_zero, mul_zero] using
        ((((((((tendsto_const_nhds.add hCA).add (hR₁C.const_mul 2)).add (hR₁A.const_mul 2)).sub
          hR₂C).sub hR₀C).sub hR₀A).add (hR₁A.mul hR₁C)).sub (hR₀A.mul hR₂C))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hAC_ne'] with ℓ hℓ hne
    have hp0 : (restrictedPartitionCount E f ℓ (n - 1) : ℝ) = A ℓ + R₀ ℓ := by
      rw [restrictedPartitionCount_eq_sum_choose_mul_tail h1 h3 f ℓ
        (hf.apply_one_eq_one hℓ) (n - 1)]
      push_cast
      rw [sum_range_succ_eq_zero_add_Icc (j₀ := 7) (by decide) fun j hj1 hj7 ↦ by
        rw [tailPartitionCount_eq_of_seven h7 h2 h4 h5 h6 h8 h9 f ℓ j (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_zero, mul_zero]]
      simp [A, R₀, show (n - 1) / 3 = q by omega]
    have hp_single : ∀ {m : ℕ}, 7 ≤ m → m / 3 = q → (m - 7) / 3 = q - 2 →
        (restrictedPartitionCount E f ℓ m : ℝ) = A ℓ + C ℓ +
          ∑ j ∈ Finset.Icc 10 m, (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
            (tailPartitionCount E f ℓ j : ℝ) := fun {m} hm hmq hmq2 ↦ by
      rw [restrictedPartitionCount_eq_sum_choose_mul_tail h1 h3 f ℓ (hf.apply_one_eq_one hℓ) m]
      push_cast
      rw [sum_range_succ_eq_zero_add_single_add_Icc (a := 7) (j₀ := 10) (by decide) (by decide)
        hm fun j hj1 hj10 hj7 ↦ by
          rw [tailPartitionCount_eq_of_seven h7 h2 h4 h5 h6 h8 h9 f ℓ j (by omega),
            ite_eq_right (by omega), ite_eq_right hj7, Nat.cast_zero, mul_zero]]
      rw [tailPartitionCount_zero, Nat.cast_one, mul_one,
        tailPartitionCount_eq_of_seven h7 h2 h4 h5 h6 h8 h9 f ℓ 7 (by decide),
        ite_eq_right (by decide), ite_eq_left rfl, Nat.sub_zero, hmq, hmq2]
    have hp1 : (restrictedPartitionCount E f ℓ n : ℝ) = A ℓ + C ℓ + R₁ ℓ :=
      hp_single (by omega) (by omega) (by omega)
    have hp2 : (restrictedPartitionCount E f ℓ (n + 1) : ℝ) = A ℓ + C ℓ + R₂ ℓ :=
      hp_single (by omega) (by omega) (by omega)
    have hA0 : A ℓ ≠ 0 := left_ne_zero_of_mul hne
    have hC0 : C ℓ ≠ 0 := right_ne_zero_of_mul hne
    rw [Pi.div_apply, restrictedDiscr_of_one_le _ _ _ (by omega)]
    push_cast
    rw [hp0, hp1, hp2]
    field_simp; ring
  have hAC_equiv := choose_mul_choose_isEquivalent h1 h3 hf (a := 7) (q := q) (by decide)
    (fun ℓ hℓ ↦ restrictedDivisorSum_seven_eq h1 h7 (hf.apply_one_eq_one hℓ)) hq
  refine hdisc_AC.trans (hAC_equiv.congr_right (Eventually.of_forall fun ℓ ↦ ?_))
  rw [show q - 2 = (n - 7) / 3 by omega, show 2 * q - 2 = (2 * n - 8) / 3 by omega]
  simp only [Nat.cast_ofNat]

/-- For $n \ge 6$ and $n \equiv 1 \pmod 3$, $\Delta_{E, \ell}(n) > 0$ for all sufficiently large
$\ell$ in Example 3 (2). -/
theorem eventually_restrictedDiscr_pos_exampleThreePartTwo_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  have heq := restrictedDiscr_exampleThreePartTwo_isEquivalent_mod_one
    h1 h3 h7 h2 h4 h5 h6 h8 h9 hf hn hmod
  have hpos : ∀ᶠ ℓ in atTop, 0 <
      (1 / ((((n - 1) / 3).factorial : ℝ) * (((n - 7) / 3).factorial : ℝ))) *
        ((restrictedDivisorSum E f ℓ 7 : ℝ) / 7) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((2 * n - 8) / 3) := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hf3 : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    have hf7 : (1 : ℝ) ≤ (f ℓ 7 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ),
      restrictedDivisorSum_seven_eq h1 h7 (hf.apply_one_eq_one hℓ)]
    positivity
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun _ h ↦ h.ne')).mp heq)
  filter_upwards [hpos, hlim.eventually (Ioi_mem_nhds zero_lt_one)] with ℓ hℓp hℓq
  rw [Pi.div_apply] at hℓq
  rcases div_pos_iff.mp hℓq with ⟨h1', _⟩ | ⟨_, h2'⟩
  · exact Int.cast_pos.mp h1'
  · linarith

/-- Strict log-concavity variant of `eventually_restrictedDiscr_pos_exampleThreePartTwo_mod_one`. -/
theorem eventually_isStrictLogConcaveAt_exampleThreePartTwo_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (eventually_restrictedDiscr_pos_exampleThreePartTwo_mod_one
    h1 h3 h7 h2 h4 h5 h6 h8 h9 hf hn hmod).mono fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-! ### 3. Example 3 (3): $1, 3, 8 \notin E$ and $2, 4, 5, 6, 7, 9, 10 \in E$ -/

/-- Exact subleading growth term for $p_{E, \ell}(n)$ in Example 3 (3) ($n \ge 6$), using the
repaired binomial-expansion coefficient $\frac{3 \lfloor n / 3 \rfloor + 1}{6}$ when
$n \not\equiv 2 \pmod 3$. -/
noncomputable def exampleThreePartThreeSubleading (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  if n % 3 = 0 then
    ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6 / (((n - 3) / 3).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
  else if n % 3 = 1 then
    ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6 / (((n - 4) / 3).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 4) / 3)
  else
    (1 / (((n - 8) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 8 : ℝ) / 8) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 8) / 3)

theorem exampleThreePartThreeSubleading_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartThreeSubleading E f ℓ n =
      if n % 3 = 0 then
        ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6 / (((n - 3) / 3).factorial : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
      else if n % 3 = 1 then
        ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6 / (((n - 4) / 3).factorial : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 4) / 3)
      else
        (1 / (((n - 8) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 8 : ℝ) / 8) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 8) / 3) := rfl

/-- Printed subleading term in Example 3 (3) with coefficient $2 / 3$ for $n \not\equiv 2 \pmod 3$.
-/
noncomputable def exampleThreePartThreePaperSubleading (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    ℝ :=
  if n % 3 = 0 then
    ((2 / 3 : ℝ) / (((n - 3) / 3).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
  else if n % 3 = 1 then
    ((2 / 3 : ℝ) / (((n - 4) / 3).factorial : ℝ)) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 4) / 3)
  else exampleThreePartThreeSubleading E f ℓ n

theorem exampleThreePartThreePaperSubleading_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartThreePaperSubleading E f ℓ n =
      if n % 3 = 0 then
        ((2 / 3 : ℝ) / (((n - 3) / 3).factorial : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 3) / 3)
      else if n % 3 = 1 then
        ((2 / 3 : ℝ) / (((n - 4) / 3).factorial : ℝ)) *
          ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((n - 4) / 3)
      else exampleThreePartThreeSubleading E f ℓ n := rfl

/-- Repaired leading-plus-subleading expansion $\beta_n(\ell)$ for Example 3 (3). -/
noncomputable def exampleThreePartThreeBeta (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  exampleThreeLeading E f ℓ n + exampleThreePartThreeSubleading E f ℓ n

theorem exampleThreePartThreeBeta_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartThreeBeta E f ℓ n =
      exampleThreeLeading E f ℓ n + exampleThreePartThreeSubleading E f ℓ n := rfl

/-- Printed leading-plus-subleading expansion $\beta_n(\ell)$ for Example 3 (3). -/
noncomputable def exampleThreePartThreePaperBeta (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℝ :=
  exampleThreeLeading E f ℓ n + exampleThreePartThreePaperSubleading E f ℓ n

theorem exampleThreePartThreePaperBeta_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    exampleThreePartThreePaperBeta E f ℓ n =
      exampleThreeLeading E f ℓ n + exampleThreePartThreePaperSubleading E f ℓ n := rfl

/-- Exact second-order asymptotic equivalence for $p_{E, \ell}(n)$ in Example 3 (3) ($n \ge 6$).
-/
theorem restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ) - exampleThreeLeading E f ℓ n) ~[atTop]
      (fun ℓ ↦ exampleThreePartThreeSubleading E f ℓ n) := by
  rcases eq_or_ne (n % 3) 2 with hmod2 | hne
  · have hsub := subleading_single_part_isEquivalent h1 h3 hf (m := n) (a := 8) (j₀ := 11)
      (by decide) (by omega) (by omega) (by omega) (by decide)
      (fun ℓ _ j hj1 hj11 ↦ by
        rw [tailPartitionCount_eq_of_eight h8 h2 h4 h5 h6 h7 h9 h10 f ℓ j (by omega),
          ite_eq_right (by omega)])
      (fun ℓ hℓ ↦ restrictedDivisorSum_eight_eq h1 h8 h2 h4 (hf.apply_one_eq_one hℓ))
      (tail_sum_exampleThreePartThree_subleading_bound hf h2 h4 h5 h6 h7 h9 h10
        (q := n / 3) (m := n) (j₀ := 11) (by omega) (by omega) (Or.inl le_rfl))
    refine hsub.congr_right (Eventually.of_forall fun ℓ ↦ ?_)
    dsimp only [exampleThreePartThreeSubleading]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show n / 3 - 2 = (n - 8) / 3 by omega]
    simp only [Nat.cast_ofNat]
  · have h01 : n % 3 = 0 ∨ n % 3 = 1 := by omega
    have hsub := subleading_zero_tail_isEquivalent h1 h3 hf (m := n) (j₀ := 8) (by omega)
      (by decide) (fun ℓ _ j hj1 hj8 ↦ by
        rw [tailPartitionCount_eq_of_eight h8 h2 h4 h5 h6 h7 h9 h10 f ℓ j (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)])
      (tail_sum_exampleThreePartThree_mod_zero_bound hf h2 h4 h5 h6 h7 h9 h10 hn h01)
    refine hsub.congr_right (Eventually.of_forall fun ℓ ↦ ?_)
    dsimp only [exampleThreePartThreeSubleading]
    split_ifs <;> [rw [show n / 3 - 1 = (n - 3) / 3 by omega];
      rw [show n / 3 - 1 = (n - 4) / 3 by omega]; omega]

private lemma exampleThreePartThree_subleading_ratios {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (∀ᶠ ℓ in atTop, exampleThreeLeading E f ℓ n ≠ 0) ∧
      Tendsto (fun ℓ ↦ exampleThreePartThreeSubleading E f ℓ n / exampleThreeLeading E f ℓ n)
        atTop (𝓝 0) ∧
      Tendsto (fun ℓ ↦ exampleThreePartThreePaperSubleading E f ℓ n / exampleThreeLeading E f ℓ n)
        atTop (𝓝 0) := by
  have hL_ne : ∀ᶠ ℓ in atTop, exampleThreeLeading E f ℓ n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    dsimp only [exampleThreeLeading]
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ)]
    have : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    positivity
  have hSub : Tendsto (fun ℓ ↦
      exampleThreePartThreeSubleading E f ℓ n / exampleThreeLeading E f ℓ n) atTop (𝓝 0) := by
    rcases eq_or_ne (n % 3) 2 with hmod2 | hne
    · refine (ratio_single_part_tendsto_zero h1 h3 hf (a := 8) (q := n / 3)
        (by decide) (by decide) (by omega)
        fun ℓ hℓ ↦ restrictedDivisorSum_eight_eq h1 h8 h2 h4
          (hf.apply_one_eq_one hℓ)).congr fun ℓ ↦ ?_
      dsimp only [exampleThreePartThreeSubleading, exampleThreeLeading]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show n / 3 - 2 = (n - 8) / 3 by omega]
      simp only [Nat.cast_ofNat]
    · refine (ratio_const_pow_pred_tendsto_zero h1 h3 hf (n / 3) (by omega)
        ((3 * ((n / 3 : ℕ) : ℝ) + 1) / 6)).congr fun ℓ ↦ ?_
      dsimp only [exampleThreePartThreeSubleading, exampleThreeLeading]
      split_ifs <;> [rw [show n / 3 - 1 = (n - 3) / 3 by omega];
        rw [show n / 3 - 1 = (n - 4) / 3 by omega]; omega]
  refine ⟨hL_ne, hSub, ?_⟩
  rcases eq_or_ne (n % 3) 2 with hmod2 | hne
  · exact hSub.congr fun ℓ ↦ by
      dsimp only [exampleThreePartThreePaperSubleading]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine (ratio_const_pow_pred_tendsto_zero h1 h3 hf (n / 3) (by omega) (2 / 3)).congr fun ℓ ↦ ?_
    dsimp only [exampleThreePartThreePaperSubleading, exampleThreeLeading]
    split_ifs <;> [rw [show n / 3 - 1 = (n - 3) / 3 by omega];
      rw [show n / 3 - 1 = (n - 4) / 3 by omega]; omega]

/-- First-order asymptotic equivalence $p_{E, \ell}(n) \sim \beta_n(\ell)$ for Example 3 (3) with
the repaired subleading expansion ($n \ge 6$). -/
theorem restrictedPartitionCount_exampleThreePartThree_isEquivalent {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ exampleThreePartThreeBeta E f ℓ n) :=
  (isEquivalent_betas_of_subleading
    (restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent
      h1 h3 h8 h2 h4 h5 h6 h7 h9 h10 hf hn)
    (exampleThreePartThree_subleading_ratios h1 h3 h8 h2 h4 hf hn).1
    (exampleThreePartThree_subleading_ratios h1 h3 h8 h2 h4 hf hn).2.1
    (exampleThreePartThree_subleading_ratios h1 h3 h8 h2 h4 hf hn).2.2).1

/-- First-order asymptotic equivalence $p_{E, \ell}(n) \sim \beta_n^{\mathrm{paper}}(\ell)$ for
Example 3 (3) ($n \ge 6$). -/
theorem restrictedPartitionCount_exampleThreePartThree_paperBeta_isEquivalent {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) :
    (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ exampleThreePartThreePaperBeta E f ℓ n) :=
  (isEquivalent_betas_of_subleading
    (restrictedPartitionCount_subleading_exampleThreePartThree_isEquivalent
      h1 h3 h8 h2 h4 h5 h6 h7 h9 h10 hf hn)
    (exampleThreePartThree_subleading_ratios h1 h3 h8 h2 h4 hf hn).1
    (exampleThreePartThree_subleading_ratios h1 h3 h8 h2 h4 hf hn).2.1
    (exampleThreePartThree_subleading_ratios h1 h3 h8 h2 h4 hf hn).2.2).2

/-- Asymptotic expansion of $\Delta_{E, \ell}(n)$ in Example 3 (3) for $n \ge 6$,
$n \equiv 1 \pmod 3$:
$\Delta_{E, \ell}(n) \sim -\frac{1}{\left(\frac{n - 1}{3}\right)! \left(\frac{n - 7}{3}\right)!}
\frac{g_{E, \ell}(8)}{8} \left(\frac{g_{E, \ell}(3)}{3}\right)^{\frac{2n - 8}{3}}$. -/
theorem restrictedDiscr_exampleThreePartThree_isEquivalent_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) :
    (fun ℓ ↦ (restrictedDiscr E f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ -(1 / ((((n - 1) / 3).factorial : ℝ) * (((n - 7) / 3).factorial : ℝ)) *
        ((restrictedDivisorSum E f ℓ 8 : ℝ) / 8) *
        ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((2 * n - 8) / 3))) := by
  set q := (n - 1) / 3
  have hq : 2 ≤ q := by omega
  let A : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q + f ℓ 3) q : ℝ)
  let C : ℕ → ℝ := fun ℓ ↦ (Nat.choose (q - 2 + f ℓ 3) (q - 2) : ℝ) * (f ℓ 8 : ℝ)
  let R₀ : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.Icc 8 (n - 1),
    (Nat.choose (((n - 1) - j) / 3 + f ℓ 3) (((n - 1) - j) / 3) : ℝ) *
      (tailPartitionCount E f ℓ j : ℝ)
  let R₁ : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.Icc 8 n,
    (Nat.choose ((n - j) / 3 + f ℓ 3) ((n - j) / 3) : ℝ) * (tailPartitionCount E f ℓ j : ℝ)
  let R₂ : ℕ → ℝ := fun ℓ ↦ ∑ j ∈ Finset.Icc 11 (n + 1),
    (Nat.choose (((n + 1) - j) / 3 + f ℓ 3) (((n + 1) - j) / 3) : ℝ) *
      (tailPartitionCount E f ℓ j : ℝ)
  obtain ⟨K₀, hK₀0, hR₀_bd⟩ := tail_sum_exampleThreePartThree_subleading_bound hf h2 h4 h5 h6 h7 h9
    h10 hq (by omega : n - 1 ≤ 3 * q + 2) (Or.inr ⟨rfl, by omega⟩)
  obtain ⟨K₁, hK₁0, hR₁_bd⟩ := tail_sum_exampleThreePartThree_subleading_bound hf h2 h4 h5 h6 h7 h9
    h10 hq (by omega : n ≤ 3 * q + 2) (Or.inr ⟨rfl, by omega⟩)
  obtain ⟨K₂, hK₂0, hR₂_bd⟩ := tail_sum_exampleThreePartThree_subleading_bound hf h2 h4 h5 h6 h7 h9
    h10 hq (by omega : n + 1 ≤ 3 * q + 2) (Or.inl le_rfl)
  obtain ⟨_, hR_C, hR_A, hAC_ne⟩ :=
    exampleThree_discr_AC_helpers hf (a := 8) (q := q) (by decide) (by decide) hq
  have hR₀C := hR_C R₀ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₀, hK₀0, hR₀_bd⟩
  have hR₁C := hR_C R₁ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₁, hK₁0, hR₁_bd⟩
  have hR₂C := hR_C R₂ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₂, hK₂0, hR₂_bd⟩
  have hR₀A := hR_A R₀ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₀, hK₀0, hR₀_bd⟩
  have hR₁A := hR_A R₁ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ⟨K₁, hK₁0, hR₁_bd⟩
  have hnegAC_ne : ∀ᶠ ℓ in atTop, -(A ℓ * C ℓ) ≠ 0 := hAC_ne.mono fun _ h ↦ neg_ne_zero.mpr h
  have hdisc_negAC : (fun ℓ ↦ (restrictedDiscr E f ℓ n : ℝ)) ~[atTop] (fun ℓ ↦ -(A ℓ * C ℓ)) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one hnegAC_ne).mpr ?_
    have hlim : Tendsto (fun ℓ ↦ 1 - 2 * (R₁ ℓ / C ℓ) + R₂ ℓ / C ℓ + R₀ ℓ / C ℓ +
        R₀ ℓ / A ℓ - (R₁ ℓ / A ℓ) * (R₁ ℓ / C ℓ) + (R₀ ℓ / A ℓ) * (R₂ ℓ / C ℓ)) atTop (𝓝 1) := by
      simpa only [add_zero, sub_zero, mul_zero] using
        ((((((tendsto_const_nhds.sub (hR₁C.const_mul 2)).add hR₂C).add hR₀C).add hR₀A).sub
          (hR₁A.mul hR₁C)).add (hR₀A.mul hR₂C))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hnegAC_ne] with ℓ hℓ hne
    have hp_zero : ∀ {m : ℕ}, m / 3 = q →
        (restrictedPartitionCount E f ℓ m : ℝ) = A ℓ +
          ∑ j ∈ Finset.Icc 8 m, (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
            (tailPartitionCount E f ℓ j : ℝ) := fun {m} hmq ↦ by
      rw [restrictedPartitionCount_eq_sum_choose_mul_tail h1 h3 f ℓ (hf.apply_one_eq_one hℓ) m]
      push_cast
      rw [sum_range_succ_eq_zero_add_Icc (j₀ := 8) (by decide) fun j hj1 hj8 ↦ by
        rw [tailPartitionCount_eq_of_eight h8 h2 h4 h5 h6 h7 h9 h10 f ℓ j (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_zero, mul_zero]]
      simp [A, hmq]
    have hp0 : (restrictedPartitionCount E f ℓ (n - 1) : ℝ) = A ℓ + R₀ ℓ := hp_zero (by omega)
    have hp1 : (restrictedPartitionCount E f ℓ n : ℝ) = A ℓ + R₁ ℓ := hp_zero (by omega)
    have hp2 : (restrictedPartitionCount E f ℓ (n + 1) : ℝ) = A ℓ + C ℓ + R₂ ℓ := by
      rw [restrictedPartitionCount_eq_sum_choose_mul_tail h1 h3 f ℓ
        (hf.apply_one_eq_one hℓ) (n + 1)]
      push_cast
      rw [sum_range_succ_eq_zero_add_single_add_Icc (a := 8) (j₀ := 11) (by decide) (by decide)
        (by omega) fun j hj1 hj11 hj8 ↦ by
          rw [tailPartitionCount_eq_of_eight h8 h2 h4 h5 h6 h7 h9 h10 f ℓ j (by omega),
            ite_eq_right (by omega), ite_eq_right hj8, Nat.cast_zero, mul_zero]]
      rw [tailPartitionCount_zero, Nat.cast_one, mul_one,
        tailPartitionCount_eq_of_eight h8 h2 h4 h5 h6 h7 h9 h10 f ℓ 8 (by decide),
        ite_eq_right (by decide), ite_eq_left rfl, Nat.sub_zero,
        show (n + 1) / 3 = q by omega, show (n + 1 - 8) / 3 = q - 2 by omega]
    have hAC0 : A ℓ * C ℓ ≠ 0 := neg_ne_zero.mp hne
    have hA0 : A ℓ ≠ 0 := left_ne_zero_of_mul hAC0
    have hC0 : C ℓ ≠ 0 := right_ne_zero_of_mul hAC0
    rw [Pi.div_apply, restrictedDiscr_of_one_le _ _ _ (by omega)]
    push_cast
    rw [hp0, hp1, hp2]
    field_simp; ring
  have hAC_equiv := (choose_mul_choose_isEquivalent h1 h3 hf (a := 8) (q := q) (by decide)
    (fun ℓ hℓ ↦ restrictedDivisorSum_eight_eq h1 h8 h2 h4 (hf.apply_one_eq_one hℓ)) hq).neg
  refine hdisc_negAC.trans (hAC_equiv.congr_right (Eventually.of_forall fun ℓ ↦ ?_))
  rw [show q - 2 = (n - 7) / 3 by omega, show 2 * q - 2 = (2 * n - 8) / 3 by omega]
  simp only [Nat.cast_ofNat]

/-- For $n \ge 6$ and $n \equiv 1 \pmod 3$, $\Delta_{E, \ell}(n) < 0$ for all sufficiently large
$\ell$ in Example 3 (3). -/
theorem eventually_restrictedDiscr_neg_exampleThreePartThree_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 := by
  have heq := restrictedDiscr_exampleThreePartThree_isEquivalent_mod_one
    h1 h3 h8 h2 h4 h5 h6 h7 h9 h10 hf hn hmod
  have hneg : ∀ᶠ ℓ in atTop, -(1 / ((((n - 1) / 3).factorial : ℝ) *
      (((n - 7) / 3).factorial : ℝ)) * ((restrictedDivisorSum E f ℓ 8 : ℝ) / 8) *
      ((restrictedDivisorSum E f ℓ 3 : ℝ) / 3) ^ ((2 * n - 8) / 3)) < 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hf3 : (1 : ℝ) ≤ (f ℓ 3 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    have hf8 : (1 : ℝ) ≤ (f ℓ 8 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
    rw [restrictedDivisorSum_three_eq h1 h3 (hf.apply_one_eq_one hℓ),
      restrictedDivisorSum_eight_eq h1 h8 h2 h4 (hf.apply_one_eq_one hℓ)]
    have hpos : 0 < 1 / ((((n - 1) / 3).factorial : ℝ) * (((n - 7) / 3).factorial : ℝ)) *
        ((f ℓ 8 : ℝ) + 1 / 8) * ((f ℓ 3 : ℝ) + 1 / 3) ^ ((2 * n - 8) / 3) := by positivity
    linarith
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one (hneg.mono fun _ h ↦ h.ne)).mp heq)
  filter_upwards [hneg, hlim.eventually (Ioi_mem_nhds zero_lt_one)] with ℓ hℓn hℓq
  rw [Pi.div_apply] at hℓq
  rcases div_pos_iff.mp hℓq with ⟨_, h1'⟩ | ⟨h2', _⟩
  · linarith
  · exact Int.cast_lt_zero.mp h2'

/-- Strict log-convexity variant of `eventually_restrictedDiscr_neg_exampleThreePartThree_mod_one`.
-/
theorem eventually_isStrictLogConvexAt_exampleThreePartThree_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (eventually_restrictedDiscr_neg_exampleThreePartThree_mod_one
    h1 h3 h8 h2 h4 h5 h6 h7 h9 h10 hf hn hmod).mono fun _ h ↦ restrictedDiscr_neg_iff.mp h

end Papers.arxiv_2509_11246
