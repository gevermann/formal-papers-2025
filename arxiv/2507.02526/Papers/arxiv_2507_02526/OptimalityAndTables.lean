module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.PeriodUpperBounds
public import Papers.arxiv_2507_02526.DifferenceBoundaryAndExamples
public import Papers.arxiv_2507_02526.LempelConnectivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality of Period Bounds and Dynamic Programming Table Verification

Tightness of Theorem 2.22 for small orders under both constructions and exact dynamic-programming
verification of Tables 3, 6, and 7 (`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild,
*New orientable sequences*, Lean with standard axioms):

1. **Tightness of $A_k(n)$ and Table 3 (`table:OS_periods`)**:
   $A_k(2)$ achieves `osPeriodBound k 2` for every $k \ge 3$
   (`exists_optimal_isOrientableSequence_two_diffRange`), $A_k(3)$ achieves `osPeriodBound k 3`
   for every odd $k \ge 5$ (`exists_optimal_isOrientableSequence_three_diffRange`), and
   `table3_diffRange_verified` checks all 35 period/bound entries of Table 3.
2. **Exact level-set counts $r_{k, n, nk/2}$ and tightness of Corollary 5.12**:
   exact formulas `pseudoweightCount_two_eq` and `pseudoweightCount_three_odd_eq` yield
   orientable sequences meeting Theorem 2.22 for all $k \ge 3$ at order $3$
   (`exists_optimal_isOrientableSequence_three_pseudoweight`) and for all odd $k \ge 3$ at order
   $4$ (`exists_optimal_isOrientableSequence_four_odd_pseudoweight`).
3. **Computable dynamic program `pwDP` and Table 6 / Table 7 verification**:
   soundness theorem `pseudoweightCount_eq_pwDP` together with `table6_verified` and
   `table7_bounds_verified`.

## Main declarations

- `diffRangeSubgraph_period_eq_osPeriodBound_two`,
  `exists_optimal_isOrientableSequence_two_diffRange`,
  `diffRangeSubgraph_period_eq_osPeriodBound_three_odd`,
  `exists_optimal_isOrientableSequence_three_diffRange`, `table3Row`, `table3_diffRange_verified`
- `symbolPseudoweight_injective_of_odd`, `pseudoweightCount_two_eq`,
  `pseudoweight_period_two_eq_osPeriodBound_three`,
  `exists_optimal_isOrientableSequence_three_pseudoweight`, `pseudoweightCount_three_odd_eq`,
  `pseudoweight_period_three_odd_eq_osPeriodBound_four`,
  `exists_optimal_isOrientableSequence_four_odd_pseudoweight`
- `pwStep`, `pwDP`, `pwDP_getD_eq_card_filter`, `pseudoweightCount_eq_pwDP`, `table6Period`,
  `table6Period_eq`, `table6Row`, `table6_verified`, `table7_bounds_verified`

## Source correspondence

Formalizes Section 4.1 optimality and Table 3 (`table:OS_periods`, lines 1059–1090), Section 5.4
optimality and Table 6 (`table:OS_antineg_periods_bounds`, lines 1454–1483), and Section 6 Table 7
(`table:OS_periods_bounds`, lines 1486–1542) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

See `Papers/arxiv_2507_02526/README.md` (`## Formalization Notes`) for Table 6 (`line 1472`,
row $n = 5$, column $k = 3$).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Optimality of Section 4.1 (`diffRangeSubgraph`) and Table 3 -/

section Section4Optimality

/-- For every `3 ≤ k`, the period `k ^ (2 - 1) * ((k - 1) / 2)` of the order-`2`
endpoint-difference construction equals `osPeriodBound k 2`. -/
theorem diffRangeSubgraph_period_eq_osPeriodBound_two {k : ℕ} (hk : 3 ≤ k) :
    k ^ (2 - 1) * ((k - 1) / 2) = osPeriodBound k 2 := by
  have h2b := two_mul_osPeriodBound (by omega : 2 ≤ k) (by decide : 2 ≤ 2)
  have heq_int : ((2 * (k ^ (2 - 1) * ((k - 1) / 2)) : ℕ) : ℤ) = (osPeriodBoundNum k 2 : ℤ) := by
    rw [intCast_osPeriodBoundNum (by omega) (by decide)]
    simp only [↓reduceIte]
    have hpow : (2 - 1 : ℕ) = 1 := by decide
    rw [hpow, pow_one]
    by_cases hok : Odd k
    · have hhalf : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨q, rfl⟩ := hok; omega
      have hnat : 2 * (k * ((k - 1) / 2)) = k ^ 2 - k := by
        calc 2 * (k * ((k - 1) / 2)) = k * (2 * ((k - 1) / 2)) := by ring
          _ = k * (k - 1) := by rw [hhalf]
          _ = k ^ 2 - k := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
      simp only [hok, ↓reduceIte]
      rw [hnat, Nat.cast_sub (by nlinarith : k ≤ k ^ 2)]; push_cast; ring
    · have hek : Even k := Nat.not_odd_iff_even.mp hok
      have hhalf : 2 * ((k - 1) / 2) = k - 2 := by obtain ⟨q, rfl⟩ := hek; omega
      have hnat : 2 * (k * ((k - 1) / 2)) = k ^ 2 - 2 * k := by
        calc 2 * (k * ((k - 1) / 2)) = k * (2 * ((k - 1) / 2)) := by ring
          _ = k * (k - 2) := by rw [hhalf]
          _ = k ^ 2 - 2 * k := by rw [Nat.mul_sub_left_distrib, sq, mul_comm k 2]
      simp only [hok, ↓reduceIte]
      rw [hnat, Nat.cast_sub (by nlinarith : 2 * k ≤ k ^ 2)]; push_cast; ring
  have heq : 2 * (k ^ (2 - 1) * ((k - 1) / 2)) = osPeriodBoundNum k 2 := by exact_mod_cast heq_int
  omega

/-- For every `3 ≤ k`, there exists a `k`-ary orientable sequence of order `2` achieving the
period upper bound `osPeriodBound k 2`. -/
theorem exists_optimal_isOrientableSequence_two_diffRange {k : ℕ} (hk : 3 ≤ k) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k 2 (osPeriodBound k 2) S := by
  have : NeZero k := ⟨by omega⟩
  rw [← diffRangeSubgraph_period_eq_osPeriodBound_two hk]
  obtain ⟨S, hS, -⟩ := exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph
    (isAntisymmetricSubgraph_diffRangeSubgraph (by decide) hk)
    (isEulerianDigraph_diffRangeSubgraph_two hk)
    (arcCount_diffRangeSubgraph (by decide))
  exact ⟨S, hS⟩

/-- For every odd `k ≥ 2`, `k ^ (3 - 1) * ((k - 1) / 2)` equals `osPeriodBound k 3`. -/
theorem diffRangeSubgraph_period_eq_osPeriodBound_three_odd {k : ℕ} (hk : 2 ≤ k) (hok : Odd k) :
    k ^ (3 - 1) * ((k - 1) / 2) = osPeriodBound k 3 := by
  have h2b := two_mul_osPeriodBound hk (by decide : 2 ≤ 3)
  have heq_int : ((2 * (k ^ (3 - 1) * ((k - 1) / 2)) : ℕ) : ℤ) = (osPeriodBoundNum k 3 : ℤ) := by
    rw [intCast_osPeriodBoundNum hk (by decide)]
    simp only [show (3 : ℕ) ≠ 2 by decide, hok, ↓reduceIte]
    have hpow : (3 - 1 : ℕ) = 2 := by decide
    have hhalf : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨q, rfl⟩ := hok; omega
    have hnat : 2 * (k ^ 2 * ((k - 1) / 2)) = k ^ 3 - k ^ 2 := by
      calc 2 * (k ^ 2 * ((k - 1) / 2)) = k ^ 2 * (2 * ((k - 1) / 2)) := by ring
        _ = k ^ 2 * (k - 1) := by rw [hhalf]
        _ = k ^ 3 - k ^ 2 := by
            rw [Nat.mul_sub_left_distrib, mul_one, show k ^ 2 * k = k ^ 3 by ring]
    rw [hpow, hnat, Nat.cast_sub (by nlinarith : k ^ 2 ≤ k ^ 3)]
    push_cast; ring
  have heq : 2 * (k ^ (3 - 1) * ((k - 1) / 2)) = osPeriodBoundNum k 3 := by exact_mod_cast heq_int
  omega

/-- For every odd `k ≥ 5`, there exists a `k`-ary orientable sequence of order `3` constructed
from `diffRangeSubgraph k 3` achieving `osPeriodBound k 3`. -/
theorem exists_optimal_isOrientableSequence_three_diffRange {k : ℕ} (hk : 5 ≤ k) (hok : Odd k) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k 3 (osPeriodBound k 3) S := by
  rw [← diffRangeSubgraph_period_eq_osPeriodBound_three_odd (by omega) hok]
  exact exists_isOrientableSequence_diffRange (by decide) hk

/-- Row of `(period, osPeriodBound)` pairs for `k ∈ {5, 6, 7, 8, 9}` in the endpoint-difference
construction. -/
def table3Row (n : ℕ) : List (ℕ × ℕ) :=
  (List.range 5).map fun i ↦
    let k := i + 5
    (k ^ (n - 1) * ((k - 1) / 2), osPeriodBound k n)

/-- Verification of all 35 period/bound entries (`2 ≤ n ≤ 8`, `5 ≤ k ≤ 9`) for `diffRangeSubgraph`
versus `osPeriodBound`. -/
theorem table3_diffRange_verified :
    table3Row 2 = [(10, 10), (12, 12), (21, 21), (24, 24), (36, 36)] ∧
    table3Row 3 = [(50, 50), (72, 84), (147, 147), (192, 216), (324, 324)] ∧
    table3Row 4 = [(250, 280), (432, 612), (1029, 1134), (1536, 1984), (2916, 3168)] ∧
    table3Row 5 = [(1250, 1450), (2592, 3684), (7203, 8085), (12288, 15896), (26244, 28836)] ∧
    table3Row 6 =
      [(6250, 7550), (15552, 23019), (50421, 58065), (98304, 130332), (236196, 264060)] ∧
    table3Row 7 =
      [(31250, 38100), (93312, 138144), (352947, 408072), (786432, 1042712),
       (2125764, 2381400)] ∧
    table3Row 8 =
      [(156250, 193800), (559872, 837879), (2470629, 2876496), (6291456, 8382492),
       (19131876, 21507120)] := by
  decide

end Section4Optimality

/-! ### 2. Exact `pseudoweightCount` Formulas and Section 5.4 Optimality -/

section Section5Optimality

/-- When `k ≥ 2` is odd, `symbolPseudoweight k` is injective on `ZMod k`. -/
theorem symbolPseudoweight_injective_of_odd {k : ℕ} (hk : 2 ≤ k) (hok : Odd k) :
    Injective (symbolPseudoweight k) := by
  have : NeZero k := ⟨by omega⟩
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · rw [hx, symbolPseudoweight_zero, symbolPseudoweight_of_ne_zero hy] at hxy
    have hq : (k : ℚ) = 2 * (y.val : ℚ) := by linarith
    have hn : k = 2 * y.val := by exact_mod_cast hq
    exact absurd (even_iff_two_dvd.mpr ⟨y.val, hn⟩) (Nat.not_even_iff_odd.mpr hok)
  · rw [hy, symbolPseudoweight_zero, symbolPseudoweight_of_ne_zero hx] at hxy
    have hq : (k : ℚ) = 2 * (x.val : ℚ) := by linarith
    have hn : k = 2 * x.val := by exact_mod_cast hq
    exact absurd (even_iff_two_dvd.mpr ⟨x.val, hn⟩) (Nat.not_even_iff_odd.mpr hok)
  · rw [symbolPseudoweight_of_ne_zero hx, symbolPseudoweight_of_ne_zero hy] at hxy
    exact ZMod.val_injective k (by exact_mod_cast hxy)

private lemma half_cast_props {k : ℕ} (hk : 2 ≤ k) (hek : Even k) :
    let h : ZMod k := ((k / 2 : ℕ) : ZMod k)
    h ≠ 0 ∧ -h = h ∧ symbolPseudoweight k h = (k : ℚ) / 2 := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨q, rfl⟩ := hek
  have hq : 1 ≤ q := by omega
  have hdiv : (q + q) / 2 = q := by omega
  let h : ZMod (q + q) := ((q : ℕ) : ZMod (q + q))
  have hval : h.val = q := ZMod.val_natCast_of_lt (by omega : q < q + q)
  have hne : h ≠ 0 := fun hz ↦ by
    have := congrArg ZMod.val hz
    rw [hval, ZMod.val_zero] at this
    omega
  have hneg : -h = h := by
    rw [neg_eq_iff_add_eq_zero]
    change ((q : ZMod (q + q)) + (q : ZMod (q + q))) = 0
    rw [← Nat.cast_add, ZMod.natCast_self]
  have hpw : symbolPseudoweight (q + q) h = ((q + q : ℕ) : ℚ) / 2 := by
    rw [symbolPseudoweight_of_ne_zero hne, hval]
    push_cast; ring
  simpa only [hdiv] using ⟨hne, hneg, hpw⟩

private lemma symbolPseudoweight_eq_iff_of_even {k : ℕ} (hk : 2 ≤ k) (hek : Even k)
    (x y : ZMod k) :
    symbolPseudoweight k x = symbolPseudoweight k y ↔
      x = y ∨ (x = 0 ∧ y = ((k / 2 : ℕ) : ZMod k)) ∨
        (x = ((k / 2 : ℕ) : ZMod k) ∧ y = 0) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hne, _, hpw⟩ := half_cast_props hk hek
  constructor
  · intro hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact .inl (hx.trans hy.symm)
    · rw [hx, symbolPseudoweight_zero, symbolPseudoweight_of_ne_zero hy] at hxy
      have hq : (k : ℚ) = 2 * (y.val : ℚ) := by linarith
      have hn : k = 2 * y.val := by exact_mod_cast hq
      have hdiv : y.val = k / 2 := by omega
      refine .inr (.inl ⟨hx, ?_⟩)
      rw [← ZMod.natCast_zmod_val y, hdiv]
    · rw [hy, symbolPseudoweight_zero, symbolPseudoweight_of_ne_zero hx] at hxy
      have hq : (k : ℚ) = 2 * (x.val : ℚ) := by linarith
      have hn : k = 2 * x.val := by exact_mod_cast hq
      have hdiv : x.val = k / 2 := by omega
      refine .inr (.inr ⟨?_, hy⟩)
      rw [← ZMod.natCast_zmod_val x, hdiv]
    · rw [symbolPseudoweight_of_ne_zero hx, symbolPseudoweight_of_ne_zero hy] at hxy
      exact .inl (ZMod.val_injective k (by exact_mod_cast hxy))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [symbolPseudoweight_zero, hpw]
    · rw [hpw, symbolPseudoweight_zero]

private lemma pseudoweight_fin2_eq_iff {k : ℕ} (hk : 2 ≤ k) (u : Fin 2 → ZMod k) :
    pseudoweight k u = (k : ℚ) ↔ symbolPseudoweight k (u 1) = symbolPseudoweight k (-(u 0)) := by
  have hsum : pseudoweight k u = symbolPseudoweight k (u 0) + symbolPseudoweight k (u 1) := by
    rw [pseudoweight_def, Fin.sum_univ_two]
  rw [hsum, symbolPseudoweight_neg hk (u 0)]
  constructor <;> intro h <;> linarith

/-- Exact count `r_{k, 2, k}` for all `2 ≤ k`: `k` if `k` is odd, and `k + 2` if `k` is even. -/
theorem pseudoweightCount_two_eq {k : ℕ} (hk : 2 ≤ k) :
    pseudoweightCount k 2 k = if Even k then k + 2 else k := by
  have : NeZero k := ⟨by omega⟩
  classical
  rw [pseudoweightCount_eq_card_filter]
  by_cases hek : Even k
  · simp only [hek, ↓reduceIte]
    let h : ZMod k := ((k / 2 : ℕ) : ZMod k)
    obtain ⟨hne, hneg, _⟩ := half_cast_props hk hek
    let A : Finset (Fin 2 → ZMod k) := univ.image fun x : ZMod k ↦ ![x, -x]
    let B : Finset (Fin 2 → ZMod k) := {![0, h], ![h, 0]}
    have hfilter : (univ.filter fun u : Fin 2 → ZMod k ↦ pseudoweight k u = (k : ℚ)) = A ∪ B := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_insert,
        mem_singleton, A, B]
      rw [pseudoweight_fin2_eq_iff hk u, symbolPseudoweight_eq_iff_of_even hk hek]
      constructor
      · rintro (h1 | ⟨h10, hneg0⟩ | ⟨h1h, h00⟩)
        · refine .inl ⟨u 0, ?_⟩
          ext i; fin_cases i <;> simp [h1]
        · have hu0 : u 0 = h := by rw [← neg_neg (u 0), hneg0, hneg]
          refine .inr (.inr ?_)
          ext i; fin_cases i <;> simp [hu0, h10]
        · have hu0 : u 0 = 0 := by rw [← neg_neg (u 0), h00, neg_zero]
          refine .inr (.inl ?_)
          ext i; fin_cases i <;> simp [hu0, h1h]; rfl
      · rintro (⟨x, rfl⟩ | rfl | rfl)
        · exact .inl rfl
        · exact .inr (.inr ⟨rfl, neg_zero⟩)
        · exact .inr (.inl ⟨rfl, hneg⟩)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro u huA huB
      simp only [A, mem_image, mem_univ, true_and] at huA
      simp only [B, mem_insert, mem_singleton] at huB
      obtain ⟨x, rfl⟩ := huA
      rcases huB with hEq | hEq
      · have h0 : x = 0 := by simpa using congrFun hEq 0
        have h1 : -x = h := by simpa using congrFun hEq 1
        rw [h0, neg_zero] at h1
        exact hne h1.symm
      · have h0 : x = h := by simpa using congrFun hEq 0
        have h1 : -x = 0 := by simpa using congrFun hEq 1
        rw [h0, hneg] at h1
        exact hne h1
    have hinj : Injective (fun x : ZMod k ↦ (![x, -x] : Fin 2 → ZMod k)) := fun x₁ x₂ hEq ↦ by
      simpa using congrFun hEq 0
    have hAB : (![0, h] : Fin 2 → ZMod k) ≠ ![h, 0] := fun hEq ↦
      hne (by simpa using (congrFun hEq 0).symm)
    rw [hfilter, card_union_of_disjoint hdisj, card_image_of_injective _ hinj, card_univ,
      ZMod.card, card_pair hAB]
  · simp only [hek, ↓reduceIte]
    have hok : Odd k := Nat.not_even_iff_odd.mp hek
    calc #{u : Fin 2 → ZMod k | pseudoweight k u = (k : ℚ)}
        = #(univ : Finset (ZMod k)) := by
          refine Finset.card_bij (fun u _ ↦ u 0) (fun _ _ ↦ mem_univ _) ?_ ?_
          · intro u₁ hu₁ u₂ hu₂ h0
            simp only [mem_filter, mem_univ, true_and] at hu₁ hu₂
            rw [pseudoweight_fin2_eq_iff hk] at hu₁ hu₂
            have hu1₁ := symbolPseudoweight_injective_of_odd hk hok hu₁
            have hu1₂ := symbolPseudoweight_injective_of_odd hk hok hu₂
            ext i; fin_cases i
            · exact h0
            · exact hu1₁.trans ((congrArg Neg.neg h0).trans hu1₂.symm)
          · intro x _
            refine ⟨![x, -x], ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and, pseudoweight_fin2_eq_iff hk]
            rfl
      _ = k := by rw [card_univ, ZMod.card]

/-- For every `3 ≤ k`, the period `k * ((k ^ 2 - pseudoweightCount k 2 k) / 2)` of the order-`3`
Lempel-pseudoweight construction equals `osPeriodBound k 3`. -/
theorem pseudoweight_period_two_eq_osPeriodBound_three {k : ℕ} (hk : 3 ≤ k) :
    k * ((k ^ 2 - pseudoweightCount k 2 ((2 : ℚ) * k / 2)) / 2) = osPeriodBound k 3 := by
  have : NeZero k := ⟨by omega⟩
  have htwo : ((2 : ℕ) : ℚ) * (k : ℚ) / 2 = (k : ℚ) := by push_cast; ring
  have harc := two_mul_arcCount_pseudoweightSubgraph (by omega : 2 ≤ k) (by decide : 2 ≤ 2)
  rw [htwo] at harc
  have htwo' : (2 : ℚ) * k / 2 = (k : ℚ) := by ring
  rw [htwo']
  have heven_diff : 2 ∣ (k ^ 2 - pseudoweightCount k 2 k) :=
    ⟨(pseudoweightSubgraph k 2).arcCount, by omega⟩
  have h2m : 2 * (k * ((k ^ 2 - pseudoweightCount k 2 k) / 2)) =
      k * (k ^ 2 - pseudoweightCount k 2 k) := by
    obtain ⟨q, hq⟩ := heven_diff
    have hq_div : 2 * q / 2 = q := by omega
    rw [hq, hq_div]; ring
  have h2b := two_mul_osPeriodBound (by omega : 2 ≤ k) (by decide : 2 ≤ 3)
  have hcnt := pseudoweightCount_two_eq (by omega : 2 ≤ k)
  have heq : (2 : ℤ) * (k * ((k ^ 2 - pseudoweightCount k 2 (k : ℚ)) / 2) : ℕ) =
      (osPeriodBoundNum k 3 : ℤ) := by
    have h2mZ : (2 : ℤ) * (k * ((k ^ 2 - pseudoweightCount k 2 (k : ℚ)) / 2) : ℕ) =
        (k : ℤ) * ((k : ℤ) ^ 2 - (pseudoweightCount k 2 (k : ℚ) : ℤ)) := by
      have hle : pseudoweightCount k 2 (k : ℚ) ≤ k ^ 2 := by omega
      have hc : ((2 * (k * ((k ^ 2 - pseudoweightCount k 2 (k : ℚ)) / 2)) : ℕ) : ℤ) =
          ((k * (k ^ 2 - pseudoweightCount k 2 (k : ℚ)) : ℕ) : ℤ) := congrArg Nat.cast h2m
      push_cast [hle] at hc ⊢; exact hc
    rw [h2mZ, hcnt, intCast_osPeriodBoundNum (by omega) (by decide)]
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    by_cases hok : Odd k
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hok
      simp only [hok, hne, ↓reduceIte]
      ring
    · have hek : Even k := Nat.not_odd_iff_even.mp hok
      simp only [hok, hek, ↓reduceIte]
      push_cast; ring
  omega

/-- For every `3 ≤ k`, the Lempel-pseudoweight construction produces a `k`-ary orientable sequence
of order `3` meeting the upper bound `osPeriodBound k 3`. -/
theorem exists_optimal_isOrientableSequence_three_pseudoweight {k : ℕ} (hk : 3 ≤ k) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k 3 (osPeriodBound k 3) S := by
  rw [← pseudoweight_period_two_eq_osPeriodBound_three hk]
  exact exists_isOrientableSequence_from_pseudoweight hk (by decide)

private lemma doublePseudoweight_eq_sum {k n : ℕ} (u : Fin n → ZMod k) :
    doublePseudoweight k u = ∑ i : Fin n, (if u i = 0 then k else 2 * (u i).val) := by
  have h1 : (doublePseudoweight k u : ℚ) =
      ((∑ i : Fin n, (if u i = 0 then k else 2 * (u i).val) : ℕ) : ℚ) := by
    have hmul : (doublePseudoweight k u : ℚ) = 2 * pseudoweight k u := by
      rw [pseudoweight_eq_doublePseudoweight_div_two]; ring
    rw [hmul, pseudoweight_def, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [symbolPseudoweight_def]
    split_ifs <;> ring
  exact_mod_cast h1

private lemma doublePseudoweight_fin3_eq {k : ℕ} (u : Fin 3 → ZMod k) :
    doublePseudoweight k u =
      (if u 0 = 0 then k else 2 * (u 0).val) +
      (if u 1 = 0 then k else 2 * (u 1).val) +
      (if u 2 = 0 then k else 2 * (u 2).val) := by
  rw [doublePseudoweight_eq_sum, Fin.sum_univ_three]

private lemma zmod_add_val_eq_implies_neg {k : ℕ} [NeZero k] {a b : ZMod k}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a.val + b.val = k) : b = -a := by
  have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)
  have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero b).mp hb)
  have hneg : (-a).val = k - a.val := by rw [ZMod.neg_val]; simp only [ha, ↓reduceIte]
  apply ZMod.val_injective k
  omega

/-- Exact count `r_{k, 3, 3k/2} = 3k - 2` for every odd `k ≥ 3`. -/
theorem pseudoweightCount_three_odd_eq {k : ℕ} (hk : 3 ≤ k) (hok : Odd k) :
    pseudoweightCount k 3 ((3 : ℚ) * k / 2) = 3 * k - 2 := by
  have : NeZero k := ⟨by omega⟩
  have hdp_iff : ∀ u : Fin 3 → ZMod k,
      pseudoweight k u = (3 : ℚ) * k / 2 ↔ doublePseudoweight k u = 3 * k := fun u ↦ by
    rw [pseudoweight_eq_doublePseudoweight_div_two]
    constructor
    · intro h
      have hq : (doublePseudoweight k u : ℚ) = ((3 * k : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
    · intro h; rw [h]; push_cast; ring
  have hk_odd_mod : k % 2 = 1 := Nat.odd_iff.mp hok
  have hparity : ∀ (a b c : ZMod k),
      doublePseudoweight k ![a, b, c] = 3 * k →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
      (a = 0 ∧ b ≠ 0 ∧ c = -b) ∨
      (a ≠ 0 ∧ b = 0 ∧ c = -a) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ b = -a ∧ c = 0) := by
    intro a b c habc
    rw [doublePseudoweight_fin3_eq] at habc
    change (if a = 0 then k else 2 * a.val) + (if b = 0 then k else 2 * b.val) +
      (if c = 0 then k else 2 * c.val) = 3 * k at habc
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    · exact .inl ⟨ha, hb, hc⟩
    · simp only [ha, hb, hc, ↓reduceIte] at habc; omega
    · simp only [ha, hb, hc, ↓reduceIte] at habc; omega
    · simp only [ha, hb, hc, ↓reduceIte] at habc
      exact .inr (.inl ⟨ha, hb, zmod_add_val_eq_implies_neg hb hc (by omega)⟩)
    · simp only [ha, hb, hc, ↓reduceIte] at habc; omega
    · simp only [ha, hb, hc, ↓reduceIte] at habc
      exact .inr (.inr (.inl ⟨ha, hb, zmod_add_val_eq_implies_neg ha hc (by omega)⟩))
    · simp only [ha, hb, hc, ↓reduceIte] at habc
      exact .inr (.inr (.inr ⟨ha, hb, zmod_add_val_eq_implies_neg ha hb (by omega), hc⟩))
    · simp only [ha, hb, hc, ↓reduceIte] at habc; omega
  let toF : {u : Fin 3 → ZMod k // pseudoweight k u = (3 : ℚ) * k / 2} →
      Option (Fin 3 × {x : ZMod k // x ≠ 0}) := fun ⟨u, _⟩ ↦
    if h0 : u 0 = 0 then
      if h1 : u 1 = 0 then none else some (0, ⟨u 1, h1⟩)
    else if h1 : u 1 = 0 then some (1, ⟨u 0, h0⟩) else some (2, ⟨u 0, h0⟩)
  let basis3 (i : Fin 3) (x : ZMod k) : Fin 3 → ZMod k :=
    if i = 0 then ![0, x, -x] else if i = 1 then ![x, 0, -x] else ![x, -x, 0]
  let fromF : Option (Fin 3 × {x : ZMod k // x ≠ 0}) →
      {u : Fin 3 → ZMod k // pseudoweight k u = (3 : ℚ) * k / 2}
    | none => ⟨0, by rw [hdp_iff, doublePseudoweight_fin3_eq]; simp; ring⟩
    | some (i, ⟨x, hx⟩) => ⟨basis3 i x, by
        rw [hdp_iff, doublePseudoweight_fin3_eq]
        have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
        have hx_lt : x.val < k := ZMod.val_lt x
        have hneg_val : (-x).val = k - x.val := by rw [ZMod.neg_val]; simp only [hx, ↓reduceIte]
        fin_cases i <;> simp [basis3, hx, hnx, hneg_val] <;> omega⟩
  have heqv : {u : Fin 3 → ZMod k // pseudoweight k u = (3 : ℚ) * k / 2} ≃
      Option (Fin 3 × {x : ZMod k // x ≠ 0}) :=
    { toFun := toF
      invFun := fromF
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        have hu' : doublePseudoweight k ![u 0, u 1, u 2] = 3 * k := by
          have hvec : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
          rw [hvec]; exact (hdp_iff u).mp hu
        rcases hparity (u 0) (u 1) (u 2) hu' with
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3⟩
        · simp only [toF, h0, h1, ↓reduceDIte, fromF]
          ext i; fin_cases i <;> simp [h0, h1, h2]
        · simp only [toF, h0, h1, ↓reduceDIte, fromF, basis3]
          ext i; fin_cases i <;> simp [h0, h2]
        · simp only [toF, h0, h1, ↓reduceDIte, fromF, basis3]
          ext i; fin_cases i <;> simp [h1, h2]
        · simp only [toF, h0, h1, ↓reduceDIte, fromF, basis3]
          ext i; fin_cases i <;> simp [h2, h3]
      right_inv := fun opt ↦ by
        rcases opt with _ | ⟨i, ⟨x, hx⟩⟩
        · simp [fromF, toF]
        · fin_cases i <;> simp [fromF, basis3, toF, hx] }
  rw [pseudoweightCount_def, Nat.card_eq_fintype_card, Fintype.card_congr heqv,
    Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have hne0 : Fintype.card {x : ZMod k // x ≠ 0} = k - 1 := by
    classical
    rw [Fintype.card_subtype, show (univ.filter fun x : ZMod k ↦ x ≠ 0) = univ.erase 0 by
      ext x; simp [ne_eq], card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  rw [hne0]
  omega

/-- For every odd `k ≥ 3`, the period `k * ((k ^ 3 - r_{k, 3, 3k/2}) / 2)` of the order-`4`
Lempel-pseudoweight construction equals `osPeriodBound k 4`. -/
theorem pseudoweight_period_three_odd_eq_osPeriodBound_four {k : ℕ} (hk : 3 ≤ k) (hok : Odd k) :
    k * ((k ^ 3 - pseudoweightCount k 3 ((3 : ℚ) * k / 2)) / 2) = osPeriodBound k 4 := by
  have : NeZero k := ⟨by omega⟩
  have harc := two_mul_arcCount_pseudoweightSubgraph (by omega : 2 ≤ k) (by decide : 2 ≤ 3)
  have h3_eq : ((3 : ℕ) : ℚ) * (k : ℚ) / 2 = (3 : ℚ) * k / 2 := by push_cast; ring
  rw [h3_eq] at harc
  have hdiv : 2 ∣ (k ^ 3 - pseudoweightCount k 3 ((3 : ℚ) * k / 2)) :=
    ⟨(pseudoweightSubgraph k 3).arcCount, by omega⟩
  have h2m : 2 * (k * ((k ^ 3 - pseudoweightCount k 3 ((3 : ℚ) * k / 2)) / 2)) =
      k * (k ^ 3 - (3 * k - 2)) := by
    obtain ⟨q, hq⟩ := hdiv
    have hq_div : 2 * q / 2 = q := by omega
    rw [hq, hq_div, ← pseudoweightCount_three_odd_eq hk hok, hq]
    ring
  have heq_int : ((2 * (k * ((k ^ 3 - pseudoweightCount k 3 ((3 : ℚ) * k / 2)) / 2)) : ℕ) : ℤ) =
      (osPeriodBoundNum k 4 : ℤ) := by
    have hk2 : 9 ≤ k ^ 2 := by nlinarith
    have hk_pow : 3 * k ≤ k ^ 3 := by nlinarith
    have hle1 : 3 * k - 2 ≤ k ^ 3 := by omega
    rw [h2m, Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_sub (show 2 ≤ 3 * k by omega),
      intCast_osPeriodBoundNum (by omega) (by decide)]
    simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, hok, ↓reduceIte]
    push_cast; ring
  have heq : 2 * (k * ((k ^ 3 - pseudoweightCount k 3 ((3 : ℚ) * k / 2)) / 2)) =
      osPeriodBoundNum k 4 := by exact_mod_cast heq_int
  have h2b := two_mul_osPeriodBound (by omega : 2 ≤ k) (by decide : 2 ≤ 4)
  omega

/-- For every odd `k ≥ 3`, the Lempel-pseudoweight construction produces a `k`-ary orientable
sequence of order `4` meeting the upper bound `osPeriodBound k 4`. -/
theorem exists_optimal_isOrientableSequence_four_odd_pseudoweight {k : ℕ} (hk : 3 ≤ k)
    (hok : Odd k) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k 4 (osPeriodBound k 4) S := by
  rw [← pseudoweight_period_three_odd_eq_osPeriodBound_four hk hok]
  exact exists_isOrientableSequence_from_pseudoweight hk (by decide)

end Section5Optimality

/-! ### 3. Dynamic Programming Computation and Verification of Tables 6 and 7 -/

section DynamicProgrammingTables

/-- Single DP transition step updating doubled-pseudoweight histograms over `ZMod k`. -/
def pwStep (k : ℕ) (dp : List ℕ) : List ℕ :=
  (List.range (dp.length + 2 * k)).map fun s ↦
    ((List.range k).map fun x ↦
      let w := if x = 0 then k else 2 * x
      if w ≤ s then dp.getD (s - w) 0 else 0).sum

/-- Exact doubled-pseudoweight histogram `pwDP k n`, where entry `s` equals the number of
`k`-ary `n`-tuples `u : Fin n → ZMod k` with `doublePseudoweight k u = s`. -/
def pwDP (k : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pwStep k (pwDP k n)

private lemma length_pwDP (k n : ℕ) : (pwDP k n).length = 1 + n * (2 * k) := by
  induction n with
  | zero => simp [pwDP]
  | succ n ih => simp [pwDP, pwStep, ih, Nat.succ_mul]; omega

private lemma doublePseudoweight_lt_length_pwDP {k n : ℕ} [NeZero k] (u : Fin n → ZMod k) :
    doublePseudoweight k u < (pwDP k n).length := by
  rw [length_pwDP, doublePseudoweight_eq_sum]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hle : ∑ i : Fin n, (if u i = 0 then k else 2 * (u i).val) ≤ n * (2 * k) := by
    calc ∑ i : Fin n, (if u i = 0 then k else 2 * (u i).val)
        ≤ ∑ _ : Fin n, (2 * k) := Finset.sum_le_sum fun i _ ↦ by
          split_ifs
          · omega
          · have := ZMod.val_lt (u i); omega
      _ = n * (2 * k) := by simp
  omega

private lemma list_sum_map_range (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).map f).sum = ∑ x ∈ Finset.range m, f x
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      list_sum_map_range f m]
    simp

/-- Soundness of the dynamic program `pwDP`: for all `n, s : ℕ` (`[NeZero k]`),
`(pwDP k n).getD s 0 = #{u : Fin n → ZMod k | doublePseudoweight k u = s}`. -/
theorem pwDP_getD_eq_card_filter (k : ℕ) [NeZero k] (n s : ℕ) :
    (pwDP k n).getD s 0 =
      #{u : Fin n → ZMod k | doublePseudoweight k u = s} := by
  classical
  induction n generalizing s with
  | zero =>
    have h0 : ∀ u : Fin 0 → ZMod k, doublePseudoweight k u = 0 := fun u ↦ by
      simp [doublePseudoweight_eq_sum]
    rcases s with _ | s'
    · simp [pwDP, h0]
    · have hemp : (univ.filter fun u : Fin 0 → ZMod k ↦ doublePseudoweight k u = s' + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _
        rw [h0 u]
        exact Nat.zero_ne_add_one s'
      rw [hemp, Finset.card_empty]
      simp [pwDP]
  | succ n ih =>
    by_cases hs : s < (pwDP k (n + 1)).length
    · have hlen : (pwDP k (n + 1)).length = (pwDP k n).length + 2 * k := by
        simp [pwDP, pwStep]
      have hget : (pwDP k (n + 1)).getD s 0 =
          ((List.range k).map fun x ↦
            let w := if x = 0 then k else 2 * x
            if w ≤ s then (pwDP k n).getD (s - w) 0 else 0).sum := by
        have hlt : s < (pwDP k n).length + 2 * k := hlen ▸ hs
        simp [pwDP, pwStep, List.getD_eq_getElem?_getD, hlt]
      rw [hget, list_sum_map_range]
      let F := univ.filter fun u : Fin (n + 1) → ZMod k ↦ doublePseudoweight k u = s
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun u : Fin (n + 1) → ZMod k ↦ (u 0).val)
        (s := F) (t := Finset.range k) fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt (u 0))
      rw [hfib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      let w : ℕ := if x = 0 then k else 2 * x
      have hw_zmod : (if ((x : ZMod k)) = 0 then k else 2 * ((x : ZMod k)).val) = w := by
        have hx_val : ((x : ZMod k)).val = x := ZMod.val_natCast_of_lt hx
        have hx0 : ((x : ZMod k) = 0) ↔ x = 0 := by rw [← ZMod.val_eq_zero, hx_val]
        simp only [w, hx_val, hx0]
      by_cases hws : w ≤ s
      · have hws' : (if x = 0 then k else 2 * x) ≤ s := hws
        simp only [hws', ↓reduceIte, ih (s - (if x = 0 then k else 2 * x))]
        symm
        refine Finset.card_bij (fun u _ ↦ wordSuffix u) (fun u hu ↦ ?_)
          (fun u₁ hu₁ u₂ hu₂ htl ↦ ?_) (fun v hv ↦ ?_)
        · simp only [F, mem_filter, mem_univ, true_and] at hu ⊢
          have hu0 : u 0 = (x : ZMod k) := by rw [← hu.2, ZMod.natCast_zmod_val]
          have hcons : doublePseudoweight k u = w + doublePseudoweight k (wordSuffix u) := by
            rw [doublePseudoweight_eq_sum, Fin.sum_univ_succ, hu0, hw_zmod,
              doublePseudoweight_eq_sum]
            rfl
          change doublePseudoweight k (wordSuffix u) = s - w
          omega
        · simp only [F, mem_filter, mem_univ, true_and] at hu₁ hu₂
          have h0 : u₁ 0 = u₂ 0 := ZMod.val_injective k (hu₁.2.trans hu₂.2.symm)
          ext ⟨i, hi⟩
          rcases i with _ | i'
          · exact h0
          · exact congrFun htl ⟨i', by omega⟩
        · simp only [mem_filter, mem_univ, true_and] at hv
          refine ⟨consWord (n := n + 1) (x : ZMod k) v, ?_, wordSuffix_consWord _ _⟩
          simp only [F, mem_filter, mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · have hcons : doublePseudoweight k (consWord (n := n + 1) (x : ZMod k) v) =
                w + doublePseudoweight k v := by
              rw [doublePseudoweight_eq_sum, Fin.sum_univ_succ, consWord_zero, hw_zmod]
              congr 1
            change doublePseudoweight k (consWord (n := n + 1) (x : ZMod k) v) = s
            omega
          · simpa only [consWord_zero] using ZMod.val_natCast_of_lt hx
      · have hws' : ¬ ((if x = 0 then k else 2 * x) ≤ s) := hws
        simp only [hws', ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro u hu
        simp only [F, mem_filter, mem_univ, true_and] at hu
        intro hu0_val
        have hu0 : u 0 = (x : ZMod k) := by rw [← hu0_val, ZMod.natCast_zmod_val]
        have hcons : w ≤ doublePseudoweight k u := by
          rw [doublePseudoweight_eq_sum, Fin.sum_univ_succ, hu0, hw_zmod]
          omega
        omega
    · have hget : (pwDP k (n + 1)).getD s 0 = 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (pwDP k (n + 1)).length ≤ s)]
      have hemp : (univ.filter fun u : Fin (n + 1) → ZMod k ↦ doublePseudoweight k u = s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _
        have hlt := doublePseudoweight_lt_length_pwDP (k := k) u
        omega
      rw [hget, hemp, Finset.card_empty]

/-- Exact dynamic-programming evaluation of `pseudoweightCount k n ((s : ℚ) / 2)`. -/
theorem pseudoweightCount_eq_pwDP {k : ℕ} [NeZero k] (n s : ℕ) :
    pseudoweightCount k n ((s : ℚ) / 2) = (pwDP k n).getD s 0 := by
  classical
  rw [pseudoweightCount_eq_card_filter, pwDP_getD_eq_card_filter]
  congr 1; ext u
  simp only [mem_filter, mem_univ, true_and]
  rw [pseudoweight_eq_doublePseudoweight_div_two]
  constructor
  · intro h
    have hq : (doublePseudoweight k u : ℚ) = (s : ℚ) := by linarith
    exact_mod_cast hq
  · intro h; rw [h]

/-- Lempel-pseudoweight period `k * ((k ^ (n - 1) - r_{k, n - 1, (n - 1)k/2}) / 2)` for order `n`,
computed via `pwDP`. -/
def table6Period (k n : ℕ) : ℕ :=
  k * ((k ^ (n - 1) - (pwDP k (n - 1)).getD ((n - 1) * k) 0) / 2)

/-- Agreement between `table6Period k n` and the Lempel-pseudoweight period formula for every
`[NeZero k]` and `n : ℕ`. -/
theorem table6Period_eq {k n : ℕ} [NeZero k] :
    table6Period k n =
      k * ((k ^ (n - 1) - pseudoweightCount k (n - 1) (((n - 1 : ℕ) : ℚ) * k / 2)) / 2) := by
  rw [table6Period, ← pseudoweightCount_eq_pwDP (n - 1) ((n - 1) * k)]
  push_cast; rfl

/-- Row of `(period, osPeriodBound)` pairs for `k ∈ {3, 4, 5, 6, 7, 8}` in the
Lempel-pseudoweight construction. -/
def table6Row (n : ℕ) : List (ℕ × ℕ) :=
  (List.range 6).map fun i ↦
    let k := i + 3
    (table6Period k n, osPeriodBound k n)

/-- Verification of all 36 period/bound entries (`3 ≤ n ≤ 8`, `3 ≤ k ≤ 8`) for the
Lempel-pseudoweight construction (`osPeriodBound 3 5 = 99`). -/
theorem table6_verified :
    table6Row 3 = [(9, 9), (20, 20), (50, 50), (84, 84), (147, 147), (216, 216)] ∧
    table6Row 4 = [(30, 30), (88, 112), (280, 280), (534, 612), (1134, 1134), (1800, 1984)] ∧
    table6Row 5 = [(93, 99), (372, 452), (1390, 1450), (3300, 3684), (7763, 8085),
      (14680, 15896)] ∧
    table6Row 6 = [(288, 315), (1544, 1958), (7160, 7550), (20172, 23019), (56056, 58065),
      (118864, 130332)] ∧
    table6Row 7 = [(882, 972), (6344, 7844), (35810, 38100), (122646, 138144),
      (388626, 408072), (959160, 1042712)] ∧
    table6Row 8 = [(2691, 3096), (25904, 32390), (181100, 193800), (743370, 837879),
      (2757937, 2876496), (7724552, 8382492)] := by
  decide

/-- Consistency of the tabulated orientable period upper bounds (`3 ≤ k ≤ 8`, `2 ≤ n ≤ 8`) with
`osPeriodBound k n`. -/
theorem table7_bounds_verified :
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 2) = [3, 4, 10, 12, 21, 24] ∧
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 3) = [9, 20, 50, 84, 147, 216] ∧
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 4) = [30, 112, 280, 612, 1134, 1984] ∧
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 5) = [99, 452, 1450, 3684, 8085, 15896] ∧
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 6) =
      [315, 1958, 7550, 23019, 58065, 130332] ∧
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 7) =
      [972, 7844, 38100, 138144, 408072, 1042712] ∧
    ((List.range 6).map fun i ↦ osPeriodBound (i + 3) 8) =
      [3096, 32390, 193800, 837879, 2876496, 8382492] := by
  decide

end DynamicProgrammingTables

end Papers.arxiv_2507_02526
