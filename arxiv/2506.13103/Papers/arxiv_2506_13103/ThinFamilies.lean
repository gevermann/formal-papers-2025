module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103,
   https://arxiv.org/abs/2506.13103, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13103.QAryExpansion
public import Papers.arxiv_2506_13103.Representations

import Mathlib.Basic.Real.Basic

/-!
# Explicit Set-Theoretic Formulas for Thin Cantor Families

This module formalizes Sections 3.1 and 3.2 of Mohsen
Soltanifar, *Descriptions of Cantor Sets: A Set-Theoretic Survey and Open Problems*
(`arXiv:2506.13103`):

1. **Thin Family #1 (`\label{3.1.TF1}`, Theorem 1 `\label{thm1}`)**:
   For odd $q \ge 3$, the base-$q$ expansion set
   $\Gamma_1(\frac{1}{q}, \frac{q+1}{2}) = \{x \in [0, 1] \mid x = \sum_{n=1}^\infty a_n / q^n,\;
   a_n \in \{0, 2, \dots, q - 1\}\}$ equals $[0, 1]$ minus the countable union of excised open
   intervals $\left(\frac{qk + (2r - 1)}{q^n}, \frac{qk + 2r}{q^n}\right)$ ($n \ge 1$,
   $0 \le k < q^{n-1}$, $1 \le r \le \frac{q-1}{2}$), and specializes at $q = 3$ to the
   middle-third Cantor set.
2. **Thin Family #2 (`\label{3.2.TF2}`, Theorem 2 `\label{thm2}`)**:
   For $q \ge 3$, the base-$q$ expansion set
   $\Gamma_2(\frac{q-2}{q}, 2) = \{x \in [0, 1] \mid x = \sum_{n=1}^\infty a_n / q^n,\;
   a_n \in \{0, q - 1\}\}$ equals $[0, 1]$ minus the union of open middle intervals
   $\left(\frac{qk + 1}{q^n}, \frac{qk + (q - 1)}{q^n}\right)$ ($n \ge 1$, $0 \le k < q^{n-1}$).
   We also record a concrete counterexample at $q = 4$, $x = 1/2$ to the printed upper endpoint
   $\frac{qk + 2}{q^n}$ in `preprintarticle.tex:362`.

## Main declarations

- `thinFamily1Digits`, `thinFamily1`, `thinFamily1_eq_sdiff_iUnion`,
  `thinFamily1_isQAryCantorSet`, `thinFamily1_three_eq_middleThird`: Thin Family #1 (Theorem 1).
- `thinFamily2Digits`, `thinFamily2`, `thinFamily2_eq_sdiff_iUnion`,
  `thinFamily2_printed_rhs_counterexample`, `thinFamily2_isQAryCantorSet`,
  `thinFamily2_three_eq_middleThird`: Thin Family #2 (repaired Theorem 2 and source erratum).

## Source correspondence

- `preprintarticle.tex`:
  - Section 3.1 (`\label{3.1.TF1}`, Theorem 1 `\label{thm1}`): `thinFamily1Digits`,
    `thinFamily1`, `thinFamily1_eq_sdiff_iUnion`, `thinFamily1_isQAryCantorSet`,
    `thinFamily1_three_eq_middleThird`.
  - Section 3.2 (`\label{3.2.TF2}`, Theorem 2 `\label{thm2}`): `thinFamily2Digits`,
    `thinFamily2`, `thinFamily2_eq_sdiff_iUnion`, `thinFamily2_printed_rhs_counterexample`,
    `thinFamily2_isQAryCantorSet`, `thinFamily2_three_eq_middleThird`.
-/

public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology

/-! ### Auxiliary Base-`q` Prefix Arithmetic -/

section PrefixHelpers

private def qAryPrefixNum (q n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, a j * q ^ (n - 1 - j)

private lemma qAryPrefixNum_succ (q n : ℕ) (a : ℕ → ℕ) :
    qAryPrefixNum q (n + 1) a = q * qAryPrefixNum q n a + a n := by
  simp only [qAryPrefixNum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hexp : n - j = (n - 1 - j) + 1 := by omega
  rw [hexp, pow_succ]
  ring

private lemma qAryPrefixNum_lt {q n : ℕ} {a : ℕ → ℕ} (ha : ∀ j < n, a j < q) :
    qAryPrefixNum q n a < q ^ n := by
  induction n with
  | zero =>
    simp [qAryPrefixNum]
  | succ n ih =>
    rw [qAryPrefixNum_succ, pow_succ']
    have hih : qAryPrefixNum q n a < q ^ n := ih fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have han : a n < q := ha n (Nat.lt_succ_self n)
    nlinarith

private lemma qAry_prefix_sum_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ Finset.range n, (a j : ℝ) / (q : ℝ) ^ (j + 1)) =
      (qAryPrefixNum q n a : ℝ) / (q : ℝ) ^ n := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  induction n with
  | zero =>
    simp [qAryPrefixNum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, qAryPrefixNum_succ]
    push_cast
    rw [pow_succ']
    field_simp [hqpos.ne']

private lemma mem_qAryCylinder_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (a : ℕ → ℕ) (x : ℝ) :
    x ∈ qAryCylinder q n a ↔
      ((qAryPrefixNum q n a : ℝ) / (q : ℝ) ^ n ≤ x ∧
        x ≤ ((qAryPrefixNum q n a + 1 : ℕ) : ℝ) / (q : ℝ) ^ n) := by
  simp only [qAryCylinder_def, mem_Icc, qAry_prefix_sum_eq hq, ← add_div, Nat.cast_add_one]

private lemma mem_qAryCylinder_succ_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (a : ℕ → ℕ) (x : ℝ) :
    x ∈ qAryCylinder q (n + 1) a ↔
      (((q * qAryPrefixNum q n a + a n : ℕ) : ℝ) / (q : ℝ) ^ (n + 1) ≤ x ∧
        x ≤ ((q * qAryPrefixNum q n a + a n + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := by
  rw [mem_qAryCylinder_iff hq, qAryPrefixNum_succ]

private lemma eq_of_mul_add_eq {q M k a b : ℕ} (ha : a < q) (hb : b < q)
    (heq : q * M + a = q * k + b) : a = b := by
  have hmod : (q * M + a) % q = (q * k + b) % q := congrArg (· % q) heq
  simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

private lemma hasSum_of_forall_mem_qAryCylinder {q : ℕ} (hq : 2 ≤ q) {a : ℕ → ℕ}
    (ha : ∀ n, a n < q) {x : ℝ} (hx : ∀ n, x ∈ qAryCylinder q n a) :
    HasSum (fun n ↦ (a n : ℝ) / (q : ℝ) ^ (n + 1)) x := by
  obtain ⟨hsum, _, _⟩ := qAry_hasSum_mem_cylinder hq ha
  have hx_eq : (∑' n, (a n : ℝ) / (q : ℝ) ^ (n + 1)) = x := by
    refine tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hinv1 : (1 / (q : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hq1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv1
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hxn := hx n
    simp only [qAryCylinder_def, mem_Icc] at hxn
    rw [Real.dist_eq, abs_lt]
    have hpow_le : 1 / (q : ℝ) ^ n ≤ (1 / (q : ℝ)) ^ N := by
      rw [← one_div_pow]
      exact pow_le_pow_of_le_one (by positivity) hinv1.le hn
    refine ⟨by linarith [hxn.2, hpow_le], by linarith [hxn.1]⟩
  rw [← hx_eq]
  exact hsum.hasSum

end PrefixHelpers

/-! ### Section 3.1: Thin Family #1 -/

section ThinFamily1

/-- Allowed even digit set $\{0, 2, 4, \dots, q - 1\}$ for Thin Family #1 in odd base
$q \ge 3$. -/
@[expose] def thinFamily1Digits (q : ℕ) : Finset ℕ :=
  (Finset.range ((q + 1) / 2)).image (fun r ↦ 2 * r)

lemma thinFamily1Digits_def (q : ℕ) :
    thinFamily1Digits q = (Finset.range ((q + 1) / 2)).image (fun r ↦ 2 * r) :=
  rfl

private lemma mem_thinFamily1Digits {q d : ℕ} (hq_odd : Odd q) :
    d ∈ thinFamily1Digits q ↔ Even d ∧ d < q := by
  rcases hq_odd with ⟨m, rfl⟩
  simp only [thinFamily1Digits_def, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨even_two_mul r, by omega⟩
  · rintro ⟨⟨r, rfl⟩, hd⟩
    exact ⟨r, by omega, by omega⟩

private lemma thinFamily1Digits_sub {q : ℕ} (hq_odd : Odd q) :
    ∀ d ∈ thinFamily1Digits q, d < q :=
  fun _ hd ↦ ((mem_thinFamily1Digits hq_odd).mp hd).2

private lemma thinFamily1Digits_card {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    2 ≤ (thinFamily1Digits q).card := by
  rw [thinFamily1Digits_def, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)),
    Finset.card_range]
  rcases hq_odd with ⟨m, rfl⟩
  omega

/-- Thin Family #1 $\Gamma_1(\frac{1}{q}, \frac{q+1}{2}) = \{x \in [0, 1] \mid x =
\sum_{n=1}^\infty a_n / q^n,\; a_n \in \{0, 2, \dots, q - 1\}\}$ for odd $q \ge 3$. -/
@[expose] def thinFamily1 (q : ℕ) : Set ℝ :=
  qArySet q (thinFamily1Digits q : Set ℕ)

lemma thinFamily1_def (q : ℕ) :
    thinFamily1 q = qArySet q (thinFamily1Digits q : Set ℕ) :=
  rfl

/-- **Theorem 1 (`\label{thm1}`, Section 3.1)**: for odd $q \ge 3$, Thin Family #1 equals
$[0, 1]$ minus the countable union of open intervals
$\left(\frac{qk + (2r - 1)}{q^{n+1}}, \frac{qk + 2r}{q^{n+1}}\right)$ over $n \ge 0$,
$0 \le k < q^n$, and $1 \le r \le (q - 1) / 2$. -/
theorem thinFamily1_eq_sdiff_iUnion {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    thinFamily1 q =
      Icc (0 : ℝ) 1 \
        ⋃ (n : ℕ) (k ∈ Finset.range (q ^ n)) (r ∈ Finset.Icc 1 ((q - 1) / 2)),
          Ioo (((q * k + (2 * r - 1) : ℕ) : ℝ) / (q : ℝ) ^ (n + 1))
              (((q * k + 2 * r : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := by
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  ext x
  simp only [thinFamily1_def, qArySet_def, mem_ofPred_eq, Finset.mem_coe, Set.mem_sdiff, mem_iUnion,
    Finset.mem_range, Finset.mem_Icc, mem_Ioo, exists_prop, not_exists, not_and, not_lt]
  constructor
  · rintro ⟨hxIcc, a, ha_mem, hsum⟩
    refine ⟨hxIcc, fun n k _ r hr hlt_l ↦ ?_⟩
    by_contra hlt_r
    push Not at hlt_r
    have ha_props : ∀ j, Even (a j) ∧ a j < q :=
      fun j ↦ (mem_thinFamily1Digits hq_odd).mp (ha_mem j)
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder hq2 (fun j ↦ (ha_props j).2)
    rw [hsum.tsum_eq] at hcyl
    have hcyl_n := (mem_qAryCylinder_succ_iff hq2 n a x).mp (hcyl (n + 1))
    set M := qAryPrefixNum q n a
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (n + 1) := by positivity
    have hlt1 : (((q * k + (2 * r - 1) : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) <
        (((q * M + a n + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := lt_of_lt_of_le hlt_l hcyl_n.2
    have hlt2 : (((q * M + a n : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) <
        (((q * k + 2 * r : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := lt_of_le_of_lt hcyl_n.1 hlt_r
    have hnat1 : q * k + (2 * r - 1) < q * M + a n + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hpow_pos).mp hlt1
    have hnat2 : q * M + a n < q * k + 2 * r := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hpow_pos).mp hlt2
    have heq : q * M + a n = q * k + (2 * r - 1) := by omega
    have hr_lt : 2 * r - 1 < q := by
      rcases hq_odd with ⟨m, rfl⟩
      omega
    have hdig : a n = 2 * r - 1 := eq_of_mul_add_eq (ha_props n).2 hr_lt heq
    obtain ⟨t, ht⟩ := (ha_props n).1
    omega
  · rintro ⟨hxIcc, havoid⟩
    refine ⟨hxIcc, ?_⟩
    let GoodPrefix : ∀ n : ℕ, (Fin n → ℕ) → Prop := fun n u ↦
      (∀ j, u j ∈ thinFamily1Digits q) ∧
      x ∈ qAryCylinder q n (fun j ↦ if hj : j < n then u ⟨j, hj⟩ else 0)
    have hgood0 : GoodPrefix 0 Fin.elim0 := by
      refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
      simpa [qAryCylinder_def] using hxIcc
    have hex_step : ∀ (n : ℕ) (u : Fin n → ℕ), GoodPrefix n u →
        ∃ d ∈ thinFamily1Digits q, GoodPrefix (n + 1) (Fin.snoc u d) := by
      intro n u ⟨hu_mem, hcyl_u⟩
      let uExt : ℕ → ℕ := fun j ↦ if hj : j < n then u ⟨j, hj⟩ else 0
      have huExt_lt : ∀ j < n, uExt j < q := by
        intro j hj
        simp only [uExt, hj, ↓reduceDIte]
        exact thinFamily1Digits_sub hq_odd _ (hu_mem ⟨j, hj⟩)
      let k := qAryPrefixNum q n uExt
      have hk_lt : k < q ^ n := qAryPrefixNum_lt huExt_lt
      have hcyl_bounds := (mem_qAryCylinder_iff hq2 n uExt x).mp hcyl_u
      have hpown_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      have hpown1_pos : (0 : ℝ) < (q : ℝ) ^ (n + 1) := by positivity
      let y : ℝ := x * (q : ℝ) ^ (n + 1) - ((q * k : ℕ) : ℝ)
      have hy0 : 0 ≤ y := by
        have hx1 : (k : ℝ) ≤ x * (q : ℝ) ^ n := (div_le_iff₀ hpown_pos).mp hcyl_bounds.1
        have hmul : (q : ℝ) * (k : ℝ) ≤ (q : ℝ) * (x * (q : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hx1 hqpos.le
        dsimp only [y]
        push_cast
        rw [pow_succ']
        linarith
      have hyq : y ≤ (q : ℝ) := by
        have hx2 : x * (q : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hpown_pos).mp hcyl_bounds.2
        have hmul : (q : ℝ) * (x * (q : ℝ) ^ n) ≤ (q : ℝ) * ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hx2 hqpos.le
        dsimp only [y]
        push_cast at hmul ⊢
        rw [pow_succ']
        linarith
      let m := Nat.floor y
      have hm_le : (m : ℝ) ≤ y := Nat.floor_le hy0
      have hy_lt : y < (m + 1 : ℕ) := by
        push_cast
        exact Nat.lt_floor_add_one y
      have hm_le_q : m ≤ q := by exact_mod_cast le_trans hm_le hyq
      have hchoose : ∃ d ∈ thinFamily1Digits q,
          (((q * k + d : ℕ) : ℝ) / (q : ℝ) ^ (n + 1) ≤ x ∧
            x ≤ ((q * k + d + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := by
        by_cases hmq : m = q
        · refine ⟨q - 1, (mem_thinFamily1Digits hq_odd).mpr ⟨?_, by omega⟩, ?_, ?_⟩
          · rcases hq_odd with ⟨t, rfl⟩
            exact ⟨t, by omega⟩
          · rw [div_le_iff₀ hpown1_pos]
            have hle : ((q * k + (q - 1) : ℕ) : ℝ) ≤ ((q * k + q : ℕ) : ℝ) := by
              exact_mod_cast (by omega : q * k + (q - 1) ≤ q * k + q)
            have hqm : ((q : ℕ) : ℝ) ≤ y := by simpa [hmq] using hm_le
            dsimp only [y] at hqm
            push_cast at hle hqm ⊢
            linarith
          · rw [le_div_iff₀ hpown1_pos]
            have heq_q : q * k + (q - 1) + 1 = q * k + q := by omega
            rw [heq_q]
            dsimp only [y] at hyq
            push_cast at hyq ⊢
            linarith
        · have hm_lt_q : m < q := by omega
          by_cases hmeven : Even m
          · refine ⟨m, (mem_thinFamily1Digits hq_odd).mpr ⟨hmeven, hm_lt_q⟩, ?_, ?_⟩
            · rw [div_le_iff₀ hpown1_pos]
              dsimp only [y] at hm_le
              push_cast at hm_le ⊢
              linarith
            · rw [le_div_iff₀ hpown1_pos]
              dsimp only [y] at hy_lt
              push_cast at hy_lt ⊢
              linarith
          · rcases hq_odd with ⟨t, rfl⟩
            have hm_odd : ∃ s, m = 2 * s + 1 := by
              rcases Nat.even_or_odd m with hev | hodd
              · exact False.elim (hmeven hev)
              · exact hodd
            rcases hm_odd with ⟨s, hs⟩
            have hm_le' : ((2 * s + 1 : ℕ) : ℝ) ≤ y := by simpa [hs] using hm_le
            have hy_lt' : y < ((2 * s + 2 : ℕ) : ℝ) := by
              have h1 : y < ((2 * s + 1 + 1 : ℕ) : ℝ) := by simpa [hs] using hy_lt
              simpa [Nat.add_assoc] using h1
            by_cases hy_eq : y = ((2 * s + 1 : ℕ) : ℝ)
            · refine ⟨2 * s, (mem_thinFamily1Digits ⟨t, rfl⟩).mpr
                ⟨even_two_mul s, by omega⟩, ?_, ?_⟩
              · rw [div_le_iff₀ hpown1_pos]
                dsimp only [y] at hy_eq
                push_cast at hy_eq ⊢
                linarith
              · rw [le_div_iff₀ hpown1_pos]
                dsimp only [y] at hy_eq
                push_cast at hy_eq ⊢
                linarith
            · exfalso
              have hlt_y : ((2 * s + 1 : ℕ) : ℝ) < y := lt_of_le_of_ne hm_le' (Ne.symm hy_eq)
              have hsub1 : ((2 * (s + 1) - 1 : ℕ) : ℝ) = 2 * (s : ℝ) + 1 := by
                have hnat : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
                rw [hnat]
                push_cast
                ring
              have h1 : (((2 * t + 1) * k + (2 * (s + 1) - 1) : ℕ) : ℝ) /
                  ((2 * t + 1 : ℕ) : ℝ) ^ (n + 1) < x := by
                rw [div_lt_iff₀ hpown1_pos]
                dsimp only [y] at hlt_y
                push_cast at hlt_y ⊢
                rw [hsub1]
                linarith
              have h2 : (((2 * t + 1) * k + 2 * (s + 1) : ℕ) : ℝ) /
                  ((2 * t + 1 : ℕ) : ℝ) ^ (n + 1) ≤ x :=
                havoid n k hk_lt (s + 1) ⟨by omega, by omega⟩ h1
              rw [div_le_iff₀ hpown1_pos] at h2
              dsimp only [y] at hy_lt'
              push_cast at hy_lt' h2 ⊢
              linarith
      obtain ⟨d, hd_mem, hd_bounds⟩ := hchoose
      refine ⟨d, hd_mem, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hd_mem
        · simpa using hu_mem i
      · let snocExt : ℕ → ℕ :=
          fun j ↦ if hj : j < n + 1 then (Fin.snoc u d : Fin (n + 1) → ℕ) ⟨j, hj⟩ else 0
        have hpref_eq : qAryPrefixNum q n snocExt = k := by
          dsimp only [k, qAryPrefixNum, snocExt, uExt]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          have hjn1 : j < n + 1 := Nat.lt_succ_of_lt hjn
          simp only [hjn, hjn1, ↓reduceDIte]
          congr 1
          exact Fin.snoc_castSucc _ _ (⟨j, hjn⟩ : Fin n)
        have hsnoc_last : (Fin.snoc u d : Fin (n + 1) → ℕ) ⟨n, Nat.lt_succ_self n⟩ = d :=
          Fin.snoc_last _ _
        rw [mem_qAryCylinder_succ_iff hq2, hpref_eq]
        simp only [Nat.lt_succ_self, ↓reduceDIte, hsnoc_last]
        exact hd_bounds
    let tower : ∀ n : ℕ, {u : Fin n → ℕ // GoodPrefix n u} :=
      Nat.rec ⟨Fin.elim0, hgood0⟩ fun n prev ↦
        let h := hex_step n prev.1 prev.2
        ⟨Fin.snoc prev.1 h.choose, h.choose_spec.2⟩
    let a : ℕ → ℕ := fun n ↦ (tower (n + 1)).1 (Fin.last n)
    have ha_mem : ∀ n, a n ∈ thinFamily1Digits q := fun n ↦ (tower (n + 1)).2.1 (Fin.last n)
    have ha_lt : ∀ n, a n < q := fun n ↦ thinFamily1Digits_sub hq_odd _ (ha_mem n)
    have htower_eq : ∀ (n j : ℕ) (hjn : j < n), (tower n).1 ⟨j, hjn⟩ = a j := by
      intro n
      induction n with
      | zero => intro j hjn; omega
      | succ n ihn =>
        intro j hjn
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn) with hlt | rfl
        · have hsnoc : (tower (n + 1)).1 ⟨j, hjn⟩ = (tower n).1 ⟨j, hlt⟩ := by
            dsimp only [tower]
            exact Fin.snoc_castSucc _ _ (⟨j, hlt⟩ : Fin n)
          exact hsnoc.trans (ihn j hlt)
        · rfl
    have hcyl_a : ∀ n : ℕ, x ∈ qAryCylinder q n a := by
      intro n
      have hxn := (tower n).2.2
      have hcongr : (∑ j ∈ Finset.range n,
          ((if hj : j < n then (tower n).1 ⟨j, hj⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (j + 1)) =
          ∑ j ∈ Finset.range n, (a j : ℝ) / (q : ℝ) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        simp only [hjn, ↓reduceDIte, htower_eq n j hjn]
      simpa only [qAryCylinder_def, hcongr] using hxn
    exact ⟨a, ha_mem, hasSum_of_forall_mem_qAryCylinder hq2 ha_lt hcyl_a⟩

/-- Every Thin Family #1 set $\Gamma_1(\frac{1}{q}, \frac{q+1}{2})$ ($q \ge 3$ odd) is a $q$-ary
Cantor set. -/
theorem thinFamily1_isQAryCantorSet {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    IsQAryCantorSet (thinFamily1 q) :=
  ⟨q, thinFamily1Digits q, by omega, thinFamily1Digits_sub hq_odd,
    thinFamily1Digits_card hq_odd hq3, thinFamily1_def q⟩

/-- Specializing Thin Family #1 at $q = 3$ recovers the middle-third Cantor set
$C = \Gamma_1(\frac{1}{3}, 2)$ (Section 3.1). -/
theorem thinFamily1_three_eq_middleThird : thinFamily1 3 = middleThirdCantor := by
  have hdig : thinFamily1Digits 3 = ({0, 2} : Finset ℕ) := by decide
  rw [thinFamily1_def, hdig, Finset.coe_pair, middleThirdCantor_def]

end ThinFamily1

/-! ### Section 3.2: Thin Family #2 and Source Erratum -/

section ThinFamily2

/-- Allowed extreme digit set $\{0, q - 1\}$ for Thin Family #2 in base $q \ge 3$. -/
@[expose] def thinFamily2Digits (q : ℕ) : Finset ℕ :=
  {0, q - 1}

lemma thinFamily2Digits_def (q : ℕ) :
    thinFamily2Digits q = {0, q - 1} :=
  rfl

private lemma mem_thinFamily2Digits {q d : ℕ} :
    d ∈ thinFamily2Digits q ↔ d = 0 ∨ d = q - 1 := by
  simp [thinFamily2Digits_def]

private lemma thinFamily2Digits_sub {q : ℕ} (hq3 : 3 ≤ q) :
    ∀ d ∈ thinFamily2Digits q, d < q := by
  intro d hd
  rw [mem_thinFamily2Digits] at hd
  omega

private lemma thinFamily2Digits_card {q : ℕ} (hq3 : 3 ≤ q) :
    2 ≤ (thinFamily2Digits q).card := by
  rw [thinFamily2Digits_def, Finset.card_pair (by omega)]

/-- Thin Family #2 $\Gamma_2(\frac{q-2}{q}, 2) = \{x \in [0, 1] \mid x =
\sum_{n=1}^\infty a_n / q^n,\; a_n \in \{0, q - 1\}\}$ for $q \ge 3$. -/
@[expose] def thinFamily2 (q : ℕ) : Set ℝ :=
  qArySet q (thinFamily2Digits q : Set ℕ)

lemma thinFamily2_def (q : ℕ) :
    thinFamily2 q = qArySet q (thinFamily2Digits q : Set ℕ) :=
  rfl

/-- **Repaired Theorem 2 (`\label{thm2}`, Section 3.2)**: for $q \ge 3$, Thin Family #2 equals
$[0, 1]$ minus the countable union of open middle intervals
$\left(\frac{qk + 1}{q^{n+1}}, \frac{qk + (q - 1)}{q^{n+1}}\right)$ over $n \ge 0$ and
$0 \le k < q^n$. -/
theorem thinFamily2_eq_sdiff_iUnion {q : ℕ} (hq3 : 3 ≤ q) :
    thinFamily2 q =
      Icc (0 : ℝ) 1 \
        ⋃ (n : ℕ) (k ∈ Finset.range (q ^ n)),
          Ioo (((q * k + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1))
              (((q * k + (q - 1) : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := by
  have hq2 : 2 ≤ q := by omega
  ext x
  simp only [thinFamily2_def, qArySet_def, mem_ofPred_eq, Finset.mem_coe, Set.mem_sdiff, mem_iUnion,
    Finset.mem_range, mem_Ioo, exists_prop, not_exists, not_and, not_lt]
  constructor
  · rintro ⟨hxIcc, a, ha_mem, hsum⟩
    refine ⟨hxIcc, fun n k _ hlt_l ↦ ?_⟩
    by_contra hlt_r
    push Not at hlt_r
    have ha_eq : ∀ j, a j = 0 ∨ a j = q - 1 := fun j ↦ mem_thinFamily2Digits.mp (ha_mem j)
    have ha_lt : ∀ j, a j < q := fun j ↦ thinFamily2Digits_sub hq3 _ (ha_mem j)
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder hq2 ha_lt
    rw [hsum.tsum_eq] at hcyl
    have hcyl_n := (mem_qAryCylinder_succ_iff hq2 n a x).mp (hcyl (n + 1))
    set M := qAryPrefixNum q n a
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (n + 1) := by positivity
    have hlt1 : (((q * k + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) <
        (((q * M + a n + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := lt_of_lt_of_le hlt_l hcyl_n.2
    have hlt2 : (((q * M + a n : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) <
        (((q * k + (q - 1) : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := lt_of_le_of_lt hcyl_n.1 hlt_r
    have hnat1 : q * k + 1 < q * M + a n + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hpow_pos).mp hlt1
    have hnat2 : q * M + a n < q * k + (q - 1) := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hpow_pos).mp hlt2
    rcases ha_eq n with ha0 | haq
    · rw [ha0] at hnat1 hnat2
      have hkM : k + 1 ≤ M := Nat.lt_of_mul_lt_mul_left (by omega : q * k < q * M)
      have hmul : q * k + q ≤ q * M := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left q hkM
      omega
    · rw [haq] at hnat1 hnat2
      have hMk : M + 1 ≤ k := Nat.lt_of_mul_lt_mul_left (by omega : q * M < q * k)
      have hmul : q * M + q ≤ q * k := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left q hMk
      omega
  · rintro ⟨hxIcc, havoid⟩
    refine ⟨hxIcc, ?_⟩
    let GoodPrefix : ∀ n : ℕ, (Fin n → ℕ) → Prop := fun n u ↦
      (∀ j, u j ∈ thinFamily2Digits q) ∧
      x ∈ qAryCylinder q n (fun j ↦ if hj : j < n then u ⟨j, hj⟩ else 0)
    have hgood0 : GoodPrefix 0 Fin.elim0 := by
      refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
      simpa [qAryCylinder_def] using hxIcc
    have hex_step : ∀ (n : ℕ) (u : Fin n → ℕ), GoodPrefix n u →
        ∃ d ∈ thinFamily2Digits q, GoodPrefix (n + 1) (Fin.snoc u d) := by
      intro n u ⟨hu_mem, hcyl_u⟩
      let uExt : ℕ → ℕ := fun j ↦ if hj : j < n then u ⟨j, hj⟩ else 0
      have huExt_lt : ∀ j < n, uExt j < q := by
        intro j hj
        simp only [uExt, hj, ↓reduceDIte]
        exact thinFamily2Digits_sub hq3 _ (hu_mem ⟨j, hj⟩)
      let k := qAryPrefixNum q n uExt
      have hk_lt : k < q ^ n := qAryPrefixNum_lt huExt_lt
      have hcyl_bounds := (mem_qAryCylinder_iff hq2 n uExt x).mp hcyl_u
      have hpown_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      have hpown1_pos : (0 : ℝ) < (q : ℝ) ^ (n + 1) := by positivity
      have hlow : (((q * k : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) ≤ x := by
        rw [div_le_iff₀ hpown1_pos]
        have hx1 : (k : ℝ) ≤ x * (q : ℝ) ^ n := (div_le_iff₀ hpown_pos).mp hcyl_bounds.1
        have hmul : (q : ℝ) * (k : ℝ) ≤ (q : ℝ) * (x * (q : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hx1 (by positivity)
        push_cast
        rw [pow_succ']
        linarith
      have hhigh : x ≤ (((q * k + q : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := by
        rw [le_div_iff₀ hpown1_pos]
        have hx2 : x * (q : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hpown_pos).mp hcyl_bounds.2
        have hmul : (q : ℝ) * (x * (q : ℝ) ^ n) ≤ (q : ℝ) * ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
        push_cast at hmul ⊢
        rw [pow_succ']
        linarith
      have hchoose : ∃ d ∈ thinFamily2Digits q,
          (((q * k + d : ℕ) : ℝ) / (q : ℝ) ^ (n + 1) ≤ x ∧
            x ≤ ((q * k + d + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) := by
        by_cases hx_left : x ≤ (((q * k + 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1))
        · refine ⟨0, mem_thinFamily2Digits.mpr (Or.inl rfl), ?_, hx_left⟩
          simpa using hlow
        · push Not at hx_left
          have hx_right : (((q * k + (q - 1) : ℕ) : ℝ) / (q : ℝ) ^ (n + 1)) ≤ x :=
            havoid n k hk_lt hx_left
          refine ⟨q - 1, mem_thinFamily2Digits.mpr (Or.inr rfl), hx_right, ?_⟩
          have heq_q : q * k + (q - 1) + 1 = q * k + q := by omega
          rw [heq_q]
          exact hhigh
      obtain ⟨d, hd_mem, hd_bounds⟩ := hchoose
      refine ⟨d, hd_mem, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hd_mem
        · simpa using hu_mem i
      · let snocExt : ℕ → ℕ :=
          fun j ↦ if hj : j < n + 1 then (Fin.snoc u d : Fin (n + 1) → ℕ) ⟨j, hj⟩ else 0
        have hpref_eq : qAryPrefixNum q n snocExt = k := by
          dsimp only [k, qAryPrefixNum, snocExt, uExt]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          have hjn1 : j < n + 1 := Nat.lt_succ_of_lt hjn
          simp only [hjn, hjn1, ↓reduceDIte]
          congr 1
          exact Fin.snoc_castSucc _ _ (⟨j, hjn⟩ : Fin n)
        have hsnoc_last : (Fin.snoc u d : Fin (n + 1) → ℕ) ⟨n, Nat.lt_succ_self n⟩ = d :=
          Fin.snoc_last _ _
        rw [mem_qAryCylinder_succ_iff hq2, hpref_eq]
        simp only [Nat.lt_succ_self, ↓reduceDIte, hsnoc_last]
        exact hd_bounds
    let tower : ∀ n : ℕ, {u : Fin n → ℕ // GoodPrefix n u} :=
      Nat.rec ⟨Fin.elim0, hgood0⟩ fun n prev ↦
        let h := hex_step n prev.1 prev.2
        ⟨Fin.snoc prev.1 h.choose, h.choose_spec.2⟩
    let a : ℕ → ℕ := fun n ↦ (tower (n + 1)).1 (Fin.last n)
    have ha_mem : ∀ n, a n ∈ thinFamily2Digits q := fun n ↦ (tower (n + 1)).2.1 (Fin.last n)
    have ha_lt : ∀ n, a n < q := fun n ↦ thinFamily2Digits_sub hq3 _ (ha_mem n)
    have htower_eq : ∀ (n j : ℕ) (hjn : j < n), (tower n).1 ⟨j, hjn⟩ = a j := by
      intro n
      induction n with
      | zero => intro j hjn; omega
      | succ n ihn =>
        intro j hjn
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn) with hlt | rfl
        · have hsnoc : (tower (n + 1)).1 ⟨j, hjn⟩ = (tower n).1 ⟨j, hlt⟩ := by
            dsimp only [tower]
            exact Fin.snoc_castSucc _ _ (⟨j, hlt⟩ : Fin n)
          exact hsnoc.trans (ihn j hlt)
        · rfl
    have hcyl_a : ∀ n : ℕ, x ∈ qAryCylinder q n a := by
      intro n
      have hxn := (tower n).2.2
      have hcongr : (∑ j ∈ Finset.range n,
          ((if hj : j < n then (tower n).1 ⟨j, hj⟩ else 0 : ℕ) : ℝ) / (q : ℝ) ^ (j + 1)) =
          ∑ j ∈ Finset.range n, (a j : ℝ) / (q : ℝ) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        simp only [hjn, ↓reduceDIte, htower_eq n j hjn]
      simpa only [qAryCylinder_def, hcongr] using hxn
    exact ⟨a, ha_mem, hasSum_of_forall_mem_qAryCylinder hq2 ha_lt hcyl_a⟩

/-- **Counterexample to the printed upper endpoint in Theorem 2 (`preprintarticle.tex:362`)**:
for $q = 4$, $x = 1/2$ lies in $[0, 1] \setminus \bigcup_{n, k}
\left(\frac{4k + 1}{4^{n+1}}, \frac{4k + 2}{4^{n+1}}\right)$ because $2 \cdot 4^n$ is even and
cannot lie strictly between $4k + 1$ and $4k + 2$, whereas $1/2 \notin \Gamma_2(1/2, 2)$ since any
base-$4$ expansion with digits in $\{0, 3\}$ lies in $[0, 1/4] \cup [3/4, 1]$. -/
theorem thinFamily2_printed_rhs_counterexample :
    (1 / 2 : ℝ) ∈
      Icc (0 : ℝ) 1 \
        ⋃ (n : ℕ) (k ∈ Finset.range (4 ^ n)),
          Ioo (((4 * k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1))
              (((4 * k + 2 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)) ∧
    (1 / 2 : ℝ) ∉ thinFamily2 4 := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · simp only [mem_iUnion, Finset.mem_range, mem_Ioo, exists_prop, not_exists, not_and, not_lt]
    intro n k _ hlt
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
    have hpow_eq : (4 : ℝ) ^ (n + 1) = 2 * ((2 * 4 ^ n : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ']
      ring
    have h1 : (((4 * k + 1 : ℕ) : ℝ)) < ((2 * 4 ^ n : ℕ) : ℝ) := by
      have hdiv := (div_lt_iff₀ hpow_pos).mp hlt
      linarith
    have h1_nat : 4 * k + 1 < 2 * 4 ^ n := by exact_mod_cast h1
    rw [div_le_iff₀ hpow_pos]
    have h2_nat : 4 * k + 2 ≤ 2 * 4 ^ n := by omega
    have h2 : (((4 * k + 2 : ℕ) : ℝ)) ≤ ((2 * 4 ^ n : ℕ) : ℝ) := by exact_mod_cast h2_nat
    linarith
  · simp only [thinFamily2_def, qArySet_def, mem_ofPred_eq, Finset.mem_coe, not_and, not_exists]
    intro _ a ha_mem hsum
    have ha_lt : ∀ j, a j < 4 := fun j ↦ thinFamily2Digits_sub (by decide) _ (ha_mem j)
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder (by decide : 2 ≤ 4) ha_lt
    rw [hsum.tsum_eq] at hcyl
    have hcyl1 := hcyl 1
    simp only [qAryCylinder_def, Finset.sum_range_one, zero_add, pow_one, mem_Icc] at hcyl1
    rcases mem_thinFamily2Digits.mp (ha_mem 0) with ha0 | ha3
    · rw [ha0] at hcyl1
      norm_num at hcyl1
    · rw [ha3] at hcyl1
      norm_num at hcyl1

/-- Every Thin Family #2 set $\Gamma_2(\frac{q-2}{q}, 2)$ ($q \ge 3$) is a $q$-ary Cantor set. -/
theorem thinFamily2_isQAryCantorSet {q : ℕ} (hq3 : 3 ≤ q) :
    IsQAryCantorSet (thinFamily2 q) :=
  ⟨q, thinFamily2Digits q, by omega, thinFamily2Digits_sub hq3,
    thinFamily2Digits_card hq3, thinFamily2_def q⟩

/-- Specializing Thin Family #2 at $q = 3$ recovers the middle-third Cantor set
$C = \Gamma_2(\frac{1}{3}, 2)$ (Section 3.2). -/
theorem thinFamily2_three_eq_middleThird : thinFamily2 3 = middleThirdCantor := by
  have hdig : thinFamily2Digits 3 = ({0, 2} : Finset ℕ) := by decide
  rw [thinFamily2_def, hdig, Finset.coe_pair, middleThirdCantor_def]

end ThinFamily2

end Papers.arxiv_2506_13103
