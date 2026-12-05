module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis, "Towards
   Language Model Guided TLA+ Proof Automation", arXiv:2512.09758,
   https://arxiv.org/abs/2512.09758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Foundations.Logic.Operators
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_09758.Algorithms
public import Papers.arxiv_2512_09758.Defs
public import Papers.arxiv_2512_09758.ProofTreeSoundness
public import Papers.arxiv_2512_09758.Retrieval

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Concrete TLA+ Benchmark Examples and Non-Degenerate Framework Instantiations

Formalizes every concrete mathematical theorem and hierarchical proof decomposition printed in
`main.tex` (Figures 1–5, Appendices A.2, A.4, and C) together with
non-degenerate intended-domain instantiations of the Section 2–3 proof-tree, algorithm,
falsification, and Appendix A.2 retrieval frameworks.

## Main results

- Figure 1 & 2 (`sums_even`, `main.tex:294-326`): `sumsEven_L0`, `sumsEven_L1`, `sumsEven_T1`.
- Figure 3 & 5 (`amc12a_2015_p10`, `main.tex:377-422`): `amc12a_2015_p10_factorForm`,
  `amc12a_2015_p10_solveFactors`, `amc12a_2015_p10_main`.
- Figure 4 (`exercise_18_4`, `main.tex:790-800`): `exercise_18_4_L1`,
  `exercise_18_4_decomp_valid`, `exercise_18_4_int_counterexample`,
  `exercise_18_4_int_pos_counterexample`, `exercise_18_4_L2_nat`, `exercise_18_4_nat`.
- Appendix A.2 (`FS_SameCardinalityBij`, `main.tex:946-950`): `fs_sameCardinalityBij`.
- Appendix A.4 (`exercise_1_27`, `main.tex:1024-1033`; `mathd_numbertheory_559`,
  `main.tex:1062-1064`): `exercise_1_27`, `mathd_numbertheory_559`.
- Appendix C (`main.tex:1265-1375`): `mathd_numbertheory_234` (`cube_implies_n97`,
  `n97_implies_sum16`), `amc12a_2002_p6` (`amc12a_2002_p6_existenceOfM`,
  `amc12a_2002_p6_l1_2_1`, `amc12a_2002_p6_existenceOfP`), `exercise_1_1_4`
  (`exercise_1_1_4_differenceZero`, `exercise_1_1_4_zeroMultiple`), and `amc12_2000_p12`
  (`amc12_2000_p12_identity`, `amc12_2000_p12_maxProduct`).
- Intended-domain non-degenerate instantiations: `exists_nontrivial_lmgpa_completeProof`,
  `exists_nontrivial_directLLM_retry_run`, `exists_nontrivial_falsification_rejection`,
  `exists_nontrivial_topKSimilar_retrieval`.
-/

public section

namespace Papers.arxiv_2512_09758

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open InnerProductSpace InnerProductGeometry

/-! ## Concrete TLA+ Examples from Figures 1–5 and Appendices A & C -/

section BenchmarkExamples

/-- `Even(x) == x % 2 = 0` from Figure 1 (`MODULE sums_even`, `main.tex:297`). -/
def tlaEven (x : ℕ) : Prop := x % 2 = 0

/-- Sub-claim `L0` of Figure 1 (`main.tex:299`): `Even(x + x) ↔ Even(x * 2)`. -/
theorem sumsEven_L0 (x : ℕ) : tlaEven (x + x) ↔ tlaEven (x * 2) := by
  have h : x + x = x * 2 := by omega
  rw [h]

/-- Sub-claim `L1` of Figure 1 (`main.tex:302`): `Even(x * 2) ↔ (x * 2) % 2 = 0`. -/
theorem sumsEven_L1 (x : ℕ) : tlaEven (x * 2) ↔ (x * 2) % 2 = 0 := Iff.rfl

/-- Theorem `T1` of Figures 1 and 2 (`main.tex:305, 322`): `∀ x : ℕ, Even (x + x)`. -/
theorem sumsEven_T1 (x : ℕ) : tlaEven (x + x) := by
  rw [sumsEven_L0, sumsEven_L1]
  omega

/-- Sub-claim `FactorForm` of Figure 5 (`MODULE amc12a_2015_p10`, `main.tex:405-410`),
generalized by dropping the unnecessary order hypotheses `0 < y < x`. -/
theorem amc12a_2015_p10_factorForm (x y : ℤ) (heq : x + y + x * y = 80) :
    (x + 1) * (y + 1) = 81 := by
  linarith

/-- Sub-claim `SolveFactors` of Figure 5 (`MODULE amc12a_2015_p10`, `main.tex:412-417`). -/
theorem amc12a_2015_p10_solveFactors (x y : ℤ) (hy : 0 < y) (hyx : y < x)
    (hfac : (x + 1) * (y + 1) = 81) : x = 26 := by
  have hy1 : 2 ≤ y + 1 := by omega
  have hlt : y + 1 < x + 1 := by omega
  have hsq : (y + 1) * (y + 1) < 81 := by nlinarith
  have hy_ub : y ≤ 7 := by nlinarith
  interval_cases y <;> omega

/-- Theorem `Main` of Figures 3 and 5 (`MODULE amc12a_2015_p10`, `main.tex:380-381, 419-421`),
proved hierarchically via `FactorForm` and `SolveFactors`. -/
theorem amc12a_2015_p10_main (x y : ℤ) (h : 0 < y ∧ y < x ∧ x + y + x * y = 80) : x = 26 :=
  amc12a_2015_p10_solveFactors x y h.1 h.2.1 (amc12a_2015_p10_factorForm x y h.2.2)

/-- `Cube(x) == x * x * x` over `ℤ` from Figure 4 (`main.tex:793`). -/
def tlaCube (x : ℤ) : ℤ := x * x * x

/-- `Cube(x) == x * x * x` over `ℕ` for the nonnegative-integer Hardy–Ramanujan statement. -/
def tlaCubeNat (x : ℕ) : ℕ := x * x * x

/-- Existence of two distinct representations of `n` as a sum of two integer cubes
(literal predicate of Figure 4, `main.tex:795-798`). -/
def HasTwoCubeSumsInt (n : ℤ) : Prop :=
  ∃ x y z w : ℤ, tlaCube x + tlaCube y = n ∧ tlaCube z + tlaCube w = n ∧
    x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w

/-- Existence of two distinct representations of `n` as a sum of two nonnegative-integer cubes. -/
def HasTwoCubeSumsNat (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, tlaCubeNat x + tlaCubeNat y = n ∧ tlaCubeNat z + tlaCubeNat w = n ∧
    x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w

/-- Sub-claim `L1` of Figure 4 (`main.tex:795`): `1729 = 1^3 + 12^3 = 9^3 + 10^3` over `ℤ`. -/
theorem exercise_18_4_L1 : HasTwoCubeSumsInt 1729 :=
  ⟨1, 12, 9, 10, by norm_num [tlaCube], by norm_num [tlaCube],
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Nonnegative-integer version of `L1` (`1729 = 1^3 + 12^3 = 9^3 + 10^3`). -/
theorem exercise_18_4_L1_nat : HasTwoCubeSumsNat 1729 :=
  ⟨1, 12, 9, 10, by norm_num [tlaCubeNat], by norm_num [tlaCubeNat],
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Validity of the contrapositive decomposition in Figure 4 (`main.tex:799-807`):
for any predicate `P : ℕ → Prop`, `L2` alone implies `∀ n, P n → 1729 ≤ n`. -/
theorem exercise_18_4_decomp_valid (P : ℕ → Prop)
    (hL2 : ∀ n : ℕ, n < 1729 → ¬ P n) :
    ∀ n : ℕ, P n → 1729 ≤ n := by
  intro n hPn
  by_contra hlt
  exact hL2 n (Nat.lt_of_not_ge hlt) hPn

/-- Discrepancy in the Figure 4 listing (`main.tex:796-798`): quantifying `x, y, z, w ∈ Int`
rather than `Nat` admits counterexample `n = 0 = 1^3 + (-1)^3 = 2^3 + (-2)^3`, refuting the
literal `Int`-quantified statement. -/
theorem exercise_18_4_int_counterexample :
    ¬ (∀ n : ℕ, HasTwoCubeSumsInt n → 1729 ≤ n) := by
  intro hAll
  have h0 : HasTwoCubeSumsInt 0 :=
    ⟨1, -1, 2, -2, by norm_num [tlaCube], by norm_num [tlaCube],
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hle := hAll 0 h0
  omega

/-- Positive-integer counterexample (`n = 91 = 6^3 + (-5)^3 = 4^3 + 3^3`) to the literal
`Int`-quantified listing in Figure 4 (`main.tex:796-798`). -/
theorem exercise_18_4_int_pos_counterexample :
    HasTwoCubeSumsInt 91 ∧ (91 : ℕ) < 1729 := by
  refine ⟨⟨6, -5, 4, 3, by norm_num [tlaCube], by norm_num [tlaCube],
    by norm_num, by norm_num, by norm_num, by norm_num⟩, by omega⟩

/-- Finite list of all ordered pairs `(a, b)` with `0 ≤ a ≤ b ≤ 12` and `a^3 + b^3 < 1729`
(at most 91 pairs). -/
private def smallCubePairs : List (ℕ × ℕ) :=
  (List.range 13).flatMap fun a ↦
    ((List.range 13).filter fun b ↦ a ≤ b ∧ a * a * a + b * b * b < 1729).map fun b ↦ (a, b)

private theorem smallCubePairs_mem {a b : ℕ} (hab : a ≤ b) (hsum : a * a * a + b * b * b < 1729) :
    (a, b) ∈ smallCubePairs := by
  have hb13 : b < 13 := by
    by_contra hge
    have h13 : 13 ≤ b := Nat.le_of_not_lt hge
    have hcube : 13 * 13 * 13 ≤ b * b * b := Nat.mul_le_mul (Nat.mul_le_mul h13 h13) h13
    omega
  have ha13 : a < 13 := lt_of_le_of_lt hab hb13
  simp only [smallCubePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨a, ha13, b, ⟨hb13, hab, hsum⟩, rfl⟩

private theorem smallCubePairs_sums_nodup :
    (smallCubePairs.map fun p ↦ p.1 * p.1 * p.1 + p.2 * p.2 * p.2).Nodup := by
  decide

private theorem smallCubePairs_inj {p q : ℕ × ℕ}
    (hp : p ∈ smallCubePairs) (hq : q ∈ smallCubePairs)
    (heq : p.1 * p.1 * p.1 + p.2 * p.2 * p.2 = q.1 * q.1 * q.1 + q.2 * q.2 * q.2) :
    p = q := by
  have hnodup := smallCubePairs_sums_nodup
  have hp_idx := List.getElem_of_mem hp
  have hq_idx := List.getElem_of_mem hq
  rcases hp_idx with ⟨i, hi, rfl⟩
  rcases hq_idx with ⟨j, hj, rfl⟩
  have hmap_eq :
      (smallCubePairs.map fun r ↦ r.1 * r.1 * r.1 + r.2 * r.2 * r.2)[i]'(by simpa using hi) =
      (smallCubePairs.map fun r ↦ r.1 * r.1 * r.1 + r.2 * r.2 * r.2)[j]'(by simpa using hj) := by
    simpa only [List.getElem_map] using heq
  have hij : i = j := by
    have hfin : (⟨i, by simpa using hi⟩ : Fin _) = ⟨j, by simpa using hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hmap_eq
    exact congrArg Fin.val hfin
  subst hij
  rfl

/-- Hardy–Ramanujan sub-claim `L2` over `ℕ`: no natural number `n < 1729` admits two distinct
representations as a sum of two cubes of natural numbers. -/
theorem exercise_18_4_L2_nat (n : ℕ) (hn : n < 1729) : ¬ HasTwoCubeSumsNat n := by
  rintro ⟨x, y, z, w, hxy, hzw, hxz, hxw, hyz, hyw⟩
  simp only [tlaCubeNat] at hxy hzw
  have hsort_sum : ∀ u v : ℕ,
      min u v * min u v * min u v + max u v * max u v * max u v = u * u * u + v * v * v := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hp_sum : min x y * min x y * min x y + max x y * max x y * max x y = n := by
    rw [hsort_sum, hxy]
  have hq_sum : min z w * min z w * min z w + max z w * max z w * max z w = n := by
    rw [hsort_sum, hzw]
  have hp_mem : (min x y, max x y) ∈ smallCubePairs :=
    smallCubePairs_mem min_le_max (hp_sum.symm ▸ hn)
  have hq_mem : (min z w, max z w) ∈ smallCubePairs :=
    smallCubePairs_mem min_le_max (hq_sum.symm ▸ hn)
  have hpair := smallCubePairs_inj hp_mem hq_mem (by rw [hp_sum, hq_sum])
  have hmin : min x y = min z w := congrArg Prod.fst hpair
  rcases min_choice x y with hx_min | hy_min <;> rcases min_choice z w with hz_min | hw_min
  · exact hxz (hx_min.symm.trans (hmin.trans hz_min))
  · exact hxw (hx_min.symm.trans (hmin.trans hw_min))
  · exact hyz (hy_min.symm.trans (hmin.trans hz_min))
  · exact hyw (hy_min.symm.trans (hmin.trans hw_min))

/-- Corrected nonnegative-integer theorem `exercise_18_4` (Figure 4, `main.tex:797-799`), proved
via `exercise_18_4_L2_nat`. -/
theorem exercise_18_4_nat (n : ℕ) (h : HasTwoCubeSumsNat n) : 1729 ≤ n :=
  exercise_18_4_decomp_valid HasTwoCubeSumsNat exercise_18_4_L2_nat n h

/-- Standard-library example `FS_SameCardinalityBij` from Appendix A.2 (`main.tex:946-950`):
two finite sets of equal cardinality admit a bijection. -/
theorem fs_sameCardinalityBij {α β : Type*} (S : Finset α) (T : Finset β)
    (hcard : S.card = T.card) : Nonempty (S ≃ T) := by
  rw [← Fintype.card_eq]
  simpa only [Fintype.card_coe] using hcard

/-- Benchmark example `exercise_1_27` from Appendix A.4 (`main.tex:1024-1033`):
for every odd natural number `n`, `8` divides `n * n - 1`. -/
theorem exercise_1_27 (n : ℕ) (hn : Odd n) : 8 ∣ (n * n - 1) := by
  rcases hn with ⟨k, rfl⟩
  have hsq : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
  have heq : (2 * k + 1) * (2 * k + 1) - 1 = 4 * (k * (k + 1)) := by omega
  rw [heq]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m * (m + m + 1), ?_⟩
    ring
  · refine ⟨(2 * m + 1) * (m + 1), ?_⟩
    ring

/-- Benchmark example `mathd_numbertheory_559` from Appendix A.4 (`main.tex:1062-1064`). -/
theorem mathd_numbertheory_559 (x y : ℕ) (h0 : x % 3 = 2) (h1 : y % 5 = 4)
    (h2 : x % 10 = y % 10) : 14 ≤ x := by
  omega

/-- Sub-claim `Cube_Implies_N97_1` of Appendix C (`main.tex:1268-1270`). -/
theorem cube_implies_n97 (N : ℕ) (h : N * N * N = 912673) : N = 97 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : N ≤ 96 := Nat.le_of_lt_succ hlt
    have hcube : N * N * N ≤ 96 * 96 * 96 := Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
    omega
  · have hge : 98 ≤ N := hgt
    have hcube : 98 * 98 * 98 ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge
    omega

/-- Sub-claim `N97_Implies_Sum16_2` of Appendix C (`main.tex:1272-1275`), generalized by dropping
the redundant digit bounds on `a`. -/
theorem n97_implies_sum16 (a b : ℕ) (hb9 : b ≤ 9) (hval : 10 * a + b = 97) : a + b = 16 := by
  omega

/-- Theorem `mathd_numbertheory_234` of Appendix C (`main.tex:1277-1282`), proved via
`cube_implies_n97` and `n97_implies_sum16`. -/
theorem mathd_numbertheory_234 (a b : ℕ)
    (h : 1 ≤ a ∧ a ≤ 9 ∧ b ≤ 9 ∧
      (10 * a + b) * (10 * a + b) * (10 * a + b) = 912673) : a + b = 16 :=
  n97_implies_sum16 a b h.2.2.1 (cube_implies_n97 (10 * a + b) h.2.2.2)

/-- Sub-claim `ExistenceOfM_1` of Appendix C (`main.tex:1293-1296`), holding for all `n : ℕ`. -/
theorem amc12a_2002_p6_existenceOfM (n : ℕ) : ∃ m : ℕ, m > n :=
  ⟨n + 1, Nat.lt_succ_self n⟩

/-- Sub-claim `L1_2_1` of Appendix C (`main.tex:1298-1301`). -/
theorem amc12a_2002_p6_l1_2_1 (m : ℤ) : m * 1 ≤ m + 1 := by
  linarith

/-- Sub-claim `ExistenceOfP_2` of Appendix C (`main.tex:1303-1306`). -/
theorem amc12a_2002_p6_existenceOfP (m : ℕ) : ∃ p : ℕ, m * p ≤ m + p := by
  refine ⟨1, ?_⟩
  rw [← Int.ofNat_le, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact amc12a_2002_p6_l1_2_1 (m : ℤ)

/-- Theorem `amc12a_2002_p6` of Appendix C (`main.tex:1308-1311`), proved hierarchically via
`ExistenceOfM_1` and `ExistenceOfP_2` (generalized to all `n : ℕ`, including `n ≠ 0`). -/
theorem amc12a_2002_p6 (n : ℕ) :
    ∃ m : ℕ, m > n ∧ ∃ p : ℕ, m * p ≤ m + p := by
  rcases amc12a_2002_p6_existenceOfM n with ⟨m, hm⟩
  exact ⟨m, hm, amc12a_2002_p6_existenceOfP m⟩

/-- Sub-claim `DifferenceZero_1` of Appendix C (`main.tex:1326-1329`). -/
theorem exercise_1_1_4_differenceZero (a b c : ℕ) : a * b * c - a * (b * c) = 0 := by
  rw [Nat.mul_assoc, Nat.sub_self]

/-- Sub-claim `ZeroMultiple_2` of Appendix C (`main.tex:1340-1343`). -/
theorem exercise_1_1_4_zeroMultiple (n : ℕ) : ∃ k : ℕ, 0 = k * n :=
  ⟨0, by simp⟩

/-- Theorem `exercise_1_1_4` of Appendix C (`main.tex:1345-1349`), proved via
`DifferenceZero_1` and `ZeroMultiple_2`. -/
theorem exercise_1_1_4 (a b c n : ℕ) : ∃ k : ℕ, a * b * c - a * (b * c) = k * n := by
  rw [exercise_1_1_4_differenceZero]
  exact exercise_1_1_4_zeroMultiple n

/-- Sub-claim `Identity_1` of Appendix C (`main.tex:1360-1363`). -/
theorem amc12_2000_p12_identity (a m c : ℕ) :
    (a + 1) * (m + 1) * (c + 1) = a * m * c + a * m + a * c + m * c + a + m + c + 1 := by
  ring

/-- Sub-claim `MaxProduct_2` of Appendix C (`main.tex:1365-1368`). -/
theorem amc12_2000_p12_maxProduct (a m c : ℕ) (hsum : a + m + c = 12) :
    (a + 1) * (m + 1) * (c + 1) ≤ 125 := by
  have ha : a ≤ 12 := by omega
  have hm : m ≤ 12 := by omega
  interval_cases a <;> interval_cases m <;> omega

/-- Theorem `amc12_2000_p12` of Appendix C (`main.tex:1370-1374`), proved via
`Identity_1` and `MaxProduct_2`. -/
theorem amc12_2000_p12 (a m c : ℕ) (hsum : a + m + c = 12) :
    a * m * c + a * m + m * c + a * c ≤ 112 := by
  have hid := amc12_2000_p12_identity a m c
  have hmax := amc12_2000_p12_maxProduct a m c hsum
  omega

end BenchmarkExamples

/-! ## Non-Degenerate Intended-Domain Instantiations of the Formal Framework -/

section NonDegenerateInstantiations

/-- First propositional atom `p₀` of the 3-atom transitive instantiation. -/
@[expose]
def demoAtom0 : Proposition (Fin 3) := .atom 0

/-- Second propositional atom `p₁` of the 3-atom transitive instantiation. -/
@[expose]
def demoAtom1 : Proposition (Fin 3) := .atom 1

/-- Third propositional atom `p₂` of the 3-atom transitive instantiation. -/
@[expose]
def demoAtom2 : Proposition (Fin 3) := .atom 2

/-- Transitive two-axiom context `{p₀ → p₁, p₁ → p₂}` modeling the structure of Figure 3/5. -/
@[expose]
def demoCtx : Ctx (Fin 3) := {demoAtom0 → demoAtom1, demoAtom1 → demoAtom2}

/-- Target goal `p₀ → p₂` requiring two intermediate sub-claims under `demoVerifyAuto`. -/
@[expose]
def demoGoal : Proposition (Fin 3) := demoAtom0 → demoAtom2

/-- Two-branch sub-claim decomposition `[p₀ → p₁, p₁ → p₂]` of `demoGoal`. -/
@[expose]
def demoSubclaims : List (Proposition (Fin 3)) :=
  [demoAtom0 → demoAtom1, demoAtom1 → demoAtom2]

/-- Sound computable auto-proof checker for the 3-atom instantiation: accepts a claim `c` with
`OBVIOUS` iff `c ∈ Γ`. -/
@[expose]
def demoVerifyAuto (Γ : Ctx (Fin 3)) (c : Proposition (Fin 3))
    (d : ProofDirective (Fin 3) Unit) : Bool :=
  match d with
  | .obvious => decide (c ∈ Γ)
  | .byDef _ _ => false

/-- Sound computable decomposition checker for the 3-atom instantiation: accepts transitive
implication splitting `(p₀ → p₂)` into `[p₀ → p₁, p₁ → p₂]`. -/
@[expose]
def demoVerifyDecomp (_Γ : Ctx (Fin 3)) (c : Proposition (Fin 3))
    (subs : List (Proposition (Fin 3))) : Bool :=
  decide (c = demoGoal ∧ subs = demoSubclaims)

private theorem demoVerifyAuto_sound (Γ : Ctx (Fin 3)) (c : Proposition (Fin 3))
    (d : ProofDirective (Fin 3) Unit) (h : demoVerifyAuto Γ c d = true) :
    DerivableIn (ND (CPL (Fin 3))) (Γ ⊢ c) := by
  cases d with
  | obvious =>
    simp only [demoVerifyAuto, decide_eq_true_eq] at h
    exact ⟨Derivation.ass h⟩
  | byDef _ _ =>
    simp [demoVerifyAuto] at h

private theorem demoVerifyDecomp_sound (Γ : Ctx (Fin 3)) (c : Proposition (Fin 3))
    (subs : List (Proposition (Fin 3))) (h : demoVerifyDecomp Γ c subs = true) :
    DerivableIn (ND (CPL (Fin 3))) (Γ ⊢ ((⋀subs) → c)) := by
  simp only [demoVerifyDecomp, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩
  rw [derivableIn_finiteAnd_imp_iff, demoGoal, derivableIn_imp_iff_insert]
  have hp0 : Derivation (CPL (Fin 3)) (insert demoAtom0 (Γ ∪ demoSubclaims.toFinset)) demoAtom0 :=
    Derivation.ass (Finset.mem_insert_self _ _)
  have hp01 : Derivation (CPL (Fin 3)) (insert demoAtom0 (Γ ∪ demoSubclaims.toFinset))
      (demoAtom0 → demoAtom1) :=
    Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_union_right Γ (by simp [demoSubclaims])))
  have hp12 : Derivation (CPL (Fin 3)) (insert demoAtom0 (Γ ∪ demoSubclaims.toFinset))
      (demoAtom1 → demoAtom2) :=
    Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_union_right Γ (by simp [demoSubclaims])))
  exact ⟨Derivation.impE hp12 (Derivation.impE hp01 hp0)⟩

/-- Non-degenerate intended-domain joint instantiation of Section 2 and Algorithm 2 (LMGPA):
on the 3-atom transitive obligation `({p₀ → p₁, p₁ → p₂}, p₀ → p₂)`, symbolic auto proof (SAPG)
fails (`demoVerifyAuto = false`), whereas `proveObligation` discovers the 2-branch decomposition
`[p₀ → p₁, p₁ → p₂]` after one retry with feedback (2 LLM queries), constructs a 3-node depth-1
complete proof tree, and yields a sound `CPL` natural-deduction derivation and semantic validity. -/
theorem exists_nontrivial_lmgpa_completeProof :
    ∃ (t : ProofTree (Fin 3) Unit),
      demoVerifyAuto demoCtx demoGoal .obvious = false ∧
      (proveObligation 4 (fun _ _ ↦ .obvious) demoVerifyAuto
        (fun _ _ _ attempt ↦ if attempt = 0 then [demoAtom1] else demoSubclaims)
        (fun _ _ _ ↦ some "retry")
        demoVerifyDecomp 2 demoCtx demoGoal) = ⟨some t, 2⟩ ∧
      IsCompleteProof demoVerifyAuto demoVerifyDecomp ⟨demoCtx, demoGoal⟩ t ∧
      t.depth = 1 ∧ t.nodeCount = 3 ∧
      DerivableIn (ND (CPL (Fin 3))) (demoCtx ⊢ demoGoal) ∧
      ValidInCtx demoCtx demoGoal := by
  let decomp : Ctx (Fin 3) → Proposition (Fin 3) → Option String → ℕ → List (Proposition (Fin 3)) :=
    fun _ _ _ attempt ↦ if attempt = 0 then [demoAtom1] else demoSubclaims
  let fb : Ctx (Fin 3) → Proposition (Fin 3) → List (Proposition (Fin 3)) → Option String :=
    fun _ _ _ ↦ some "retry"
  let t : ProofTree (Fin 3) Unit :=
    .bySubclaims demoGoal
      [.auto (demoAtom0 → demoAtom1) .obvious, .auto (demoAtom1 → demoAtom2) .obvious]
  have hSapgFail : demoVerifyAuto demoCtx demoGoal .obvious = false := by decide
  have hAuto1 : demoVerifyAuto demoCtx (demoAtom0 → demoAtom1) .obvious = true := by decide
  have hAuto2 : demoVerifyAuto demoCtx (demoAtom1 → demoAtom2) .obvious = true := by decide
  have hFail0 : demoVerifyDecomp demoCtx demoGoal (decomp demoCtx demoGoal none 0) = false := by
    decide
  have hOk1 :
      demoVerifyDecomp demoCtx demoGoal
        (decomp demoCtx demoGoal (fb demoCtx demoGoal (decomp demoCtx demoGoal none 0)) 1) =
        true := by
    decide
  have hDec :
      findValidDecomposition 4 decomp fb demoVerifyDecomp demoCtx demoGoal =
        ⟨some demoSubclaims, 2⟩ := by
    simpa [decomp] using findValidDecomposition_second_try (by omega) decomp fb demoVerifyDecomp
      demoCtx demoGoal hFail0 hOk1
  have hChild1 :
      proveObligation 4 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb demoVerifyDecomp 1
        demoCtx (demoAtom0 → demoAtom1) = ⟨some (.auto (demoAtom0 → demoAtom1) .obvious), 0⟩ :=
    proveObligation_auto_zero_queries 4 0 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb
      demoVerifyDecomp demoCtx (demoAtom0 → demoAtom1) hAuto1
  have hChild2 :
      proveObligation 4 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb demoVerifyDecomp 1
        demoCtx (demoAtom1 → demoAtom2) = ⟨some (.auto (demoAtom1 → demoAtom2) .obvious), 0⟩ :=
    proveObligation_auto_zero_queries 4 0 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb
      demoVerifyDecomp demoCtx (demoAtom1 → demoAtom2) hAuto2
  have hRec :
      proveSubclaims
        (proveObligation 4 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb demoVerifyDecomp 1 demoCtx)
        demoSubclaims =
        (some [.auto (demoAtom0 → demoAtom1) .obvious, .auto (demoAtom1 → demoAtom2) .obvious],
          0) := by
    rw [demoSubclaims]
    exact proveSubclaims_cons_some _ _ _ hChild1
      (proveSubclaims_cons_some _ _ _ hChild2 (proveSubclaims_nil _))
  have hRun :
      proveObligation 4 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb demoVerifyDecomp 2
        demoCtx demoGoal = ⟨some t, 2⟩ :=
    proveObligation_decomp_step 4 1 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb
      demoVerifyDecomp demoCtx demoGoal hSapgFail hDec hRec
  have hComp : IsCompleteProof demoVerifyAuto demoVerifyDecomp ⟨demoCtx, demoGoal⟩ t :=
    proveObligation_isCompleteProof 4 (fun _ _ ↦ .obvious) demoVerifyAuto decomp fb
      demoVerifyDecomp 2 demoCtx demoGoal (by rw [hRun])
  have hDer : DerivableIn (ND (CPL (Fin 3))) (demoCtx ⊢ demoGoal) :=
    hComp.derivableIn (demoVerifyAuto_sound demoCtx) (demoVerifyDecomp_sound demoCtx)
  have hVal : ValidInCtx demoCtx demoGoal := derivableIn_cpl_sound hDer
  refine ⟨t, hSapgFail, hRun, hComp, ?_, ?_, hDer, hVal⟩
  · simp [t]
  · simp [t]

/-- Non-degenerate intended-domain instantiation of Algorithm 1 (`DirectLLM-ProveObligation`):
attempt 0 produces an unproved candidate triggering verifier feedback, and attempt 1 produces a
verified complete proof in 2 queries (`≤ 4`). -/
theorem exists_nontrivial_directLLM_retry_run :
    ∃ (t : ProofTree (Fin 3) Unit),
      directLLMProveObligation 4
        (fun _ _ fb _ ↦ match fb with
          | none => .unproved demoGoal
          | some _ =>
              .bySubclaims demoGoal
                [.auto (demoAtom0 → demoAtom1) .obvious,
                 .auto (demoAtom1 → demoAtom2) .obvious])
        (fun Γ g cand ↦
          if checkCompleteProof demoVerifyAuto demoVerifyDecomp ⟨Γ, g⟩ cand then (true, none)
          else (false, some "invalid proof"))
        demoCtx demoGoal = ⟨true, t, 2⟩ ∧
      IsCompleteProof demoVerifyAuto demoVerifyDecomp ⟨demoCtx, demoGoal⟩ t := by
  let t : ProofTree (Fin 3) Unit :=
    .bySubclaims demoGoal
      [.auto (demoAtom0 → demoAtom1) .obvious, .auto (demoAtom1 → demoAtom2) .obvious]
  let gen : Ctx (Fin 3) → Proposition (Fin 3) → Option String → ℕ → ProofTree (Fin 3) Unit :=
    fun _ _ fb _ ↦ match fb with
      | none => .unproved demoGoal
      | some _ => t
  let ver : Ctx (Fin 3) → Proposition (Fin 3) → ProofTree (Fin 3) Unit → Bool × Option String :=
    fun Γ g cand ↦
      if checkCompleteProof demoVerifyAuto demoVerifyDecomp ⟨Γ, g⟩ cand then (true, none)
      else (false, some "invalid proof")
  have hCheckUnproved :
      checkCompleteProof demoVerifyAuto demoVerifyDecomp ⟨demoCtx, demoGoal⟩
        (.unproved demoGoal) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have hComp := (checkCompleteProof_eq_true_iff demoVerifyAuto demoVerifyDecomp
      ⟨demoCtx, demoGoal⟩ (.unproved demoGoal)).mp htrue
    exact not_isProved_unproved demoVerifyAuto demoVerifyDecomp demoCtx demoGoal hComp.isProved
  have hCompT : IsCompleteProof demoVerifyAuto demoVerifyDecomp ⟨demoCtx, demoGoal⟩ t := by
    refine IsCompleteProof.mk rfl (IsProved.bySubclaims ?_ (by decide))
    intro child hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact IsProved.auto (by decide)
    · exact IsProved.auto (by decide)
  have hCheckT :
      checkCompleteProof demoVerifyAuto demoVerifyDecomp ⟨demoCtx, demoGoal⟩ t = true :=
    (checkCompleteProof_eq_true_iff demoVerifyAuto demoVerifyDecomp
      ⟨demoCtx, demoGoal⟩ t).mpr hCompT
  have hFail0 : (ver demoCtx demoGoal (gen demoCtx demoGoal none 0)).1 = false := by
    simp [ver, gen, hCheckUnproved]
  have hFb0 : (ver demoCtx demoGoal (gen demoCtx demoGoal none 0)).2 = some "invalid proof" := by
    simp [ver, gen, hCheckUnproved]
  have hOk1 : (ver demoCtx demoGoal (gen demoCtx demoGoal (some "invalid proof") 1)).1 = true := by
    simp [ver, gen, hCheckT]
  have hRun : directLLMProveObligation 4 gen ver demoCtx demoGoal = ⟨true, t, 2⟩ := by
    rw [directLLMProveObligation_eq_loop,
      directLLMLoop_succ_of_false gen ver demoCtx demoGoal 3 0 none (.unproved demoGoal) hFail0]
    dsimp only
    rw [hFb0,
      directLLMLoop_succ_of_true gen ver demoCtx demoGoal 2 1 (some "invalid proof") _ hOk1]
  exact ⟨t, hRun, hCompT⟩

/-- Non-degenerate intended-domain instantiation of Appendix A.6 falsification: under the
consistent context `{p₀}`, sub-claim `¬p₀` is provably falsified (`{p₀} ⊢ ¬¬p₀`), so `[¬p₀]`
vacuously establishes any goal `p₂`, yet no sound backend can verify a proof tree containing a
sub-claim node for `¬p₀`. -/
theorem exists_nontrivial_falsification_rejection :
    let Γ : Ctx (Fin 3) := {demoAtom0}
    (¬ DerivableIn (ND (CPL (Fin 3))) (Γ ⊢ ⊥)) ∧
    DerivableIn (ND (CPL (Fin 3))) (Γ ⊢ (¬(¬demoAtom0))) ∧
    DerivableIn (ND (CPL (Fin 3))) (Γ ⊢ ((⋀[¬demoAtom0]) → demoAtom2)) ∧
    ∀ (child : ProofTree (Fin 3) Unit), child.rootClaim = (¬demoAtom0) →
      ¬ IsProved demoVerifyAuto demoVerifyDecomp Γ (.bySubclaims demoAtom2 [child]) := by
  dsimp only
  have hCons : ¬ DerivableIn (ND (CPL (Fin 3))) ({demoAtom0} ⊢ ⊥) := by
    intro hBot
    have hVal := derivableIn_cpl_sound hBot
    have hEval := (validInCtx_iff {demoAtom0} ⊥).mp hVal (fun _ ↦ true) (by
      rw [modelsCtx_iff]
      intro A hA
      have hEq : A = demoAtom0 := Finset.mem_singleton.mp hA
      subst hEq
      rfl)
    simp at hEval
  have hFals : DerivableIn (ND (CPL (Fin 3))) ({demoAtom0} ⊢ (¬(¬demoAtom0))) := by
    refine ⟨Derivation.impI {demoAtom0} ?_⟩
    have hNot : Derivation (CPL (Fin 3)) (insert (¬demoAtom0) {demoAtom0}) (¬demoAtom0) :=
      Derivation.ass (Finset.mem_insert_self _ _)
    have hp0 : Derivation (CPL (Fin 3)) (insert (¬demoAtom0) {demoAtom0}) demoAtom0 :=
      Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Derivation.impE hNot hp0
  have hVac : DerivableIn (ND (CPL (Fin 3))) ({demoAtom0} ⊢ ((⋀[¬demoAtom0]) → demoAtom2)) :=
    derivableIn_vacuous_decomp_of_refutable List.mem_cons_self hFals
  refine ⟨hCons, hFals, hVac, fun child hRoot ↦ ?_⟩
  exact not_isProved_bySubclaims_of_refutable_subclaim hCons
    (demoVerifyAuto_sound {demoAtom0}) (demoVerifyDecomp_sound {demoAtom0})
    List.mem_cons_self (hRoot.symm ▸ hFals)

/-- Non-degenerate intended-domain instantiation of Appendix A.2 RAG retrieval in
`EuclideanSpace ℝ (Fin 3)`: on three nonzero embeddings `e₀ = (1, 0, 0)`, `e₁ = (0, 1, 0)`, and
`e₂ = (1, 1, 0)` with query `e₀`, cosine similarities are `1`, `0`, and `1 / √2` respectively,
and top-2 retrieval returns two entries bounded below by every unselected entry. -/
theorem exists_nontrivial_topKSimilar_retrieval :
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let embed : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e0, e1, e2]
    let db : List (Fin 3) := [0, 1, 2]
    cosineSimilarity e0 (embed 0) = 1 ∧
    cosineSimilarity e0 (embed 1) = 0 ∧
    0 < cosineSimilarity e0 (embed 2) ∧
    cosineSimilarity e0 (embed 2) < 1 ∧
    (topKSimilar db embed e0 2).length = 2 ∧
    (∀ x ∈ topKSimilar db embed e0 2, ∀ y ∈ db, y ∉ topKSimilar db embed e0 2 →
      cosineSimilarity e0 (embed y) ≤ cosineSimilarity e0 (embed x)) := by
  intro e0 e1 e2 embed db
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [e0] at h0
  have hsim0 : cosineSimilarity e0 (embed 0) = 1 := cosineSimilarity_self he0_ne
  have hinner01 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hsim1 : cosineSimilarity e0 (embed 1) = 0 := by
    change cosineSimilarity e0 e1 = 0
    rw [cosineSimilarity_eq_cos_angle, cos_angle, hinner01, zero_div]
  have hinner02 : ⟪e0, e2⟫_ℝ = 1 := by
    simp [e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hnorm0 : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_three]
  have hnorm2_sq : ‖e2‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e2, Fin.sum_univ_three]
    norm_num
  have hnorm2_pos : 0 < ‖e2‖ := by
    have hne : ‖e2‖ ≠ 0 := by
      intro hz
      rw [hz] at hnorm2_sq
      norm_num at hnorm2_sq
    exact lt_of_le_of_ne (norm_nonneg e2) hne.symm
  have hnorm2_gt_one : 1 < ‖e2‖ := by
    nlinarith
  have hsim2_pos : 0 < cosineSimilarity e0 (embed 2) := by
    change 0 < cosineSimilarity e0 e2
    rw [cosineSimilarity_eq_cos_angle, cos_angle, hinner02, hnorm0, one_mul]
    exact div_pos zero_lt_one hnorm2_pos
  have hsim2_lt_one : cosineSimilarity e0 (embed 2) < 1 := by
    change cosineSimilarity e0 e2 < 1
    rw [cosineSimilarity_eq_cos_angle, cos_angle, hinner02, hnorm0, one_mul, div_lt_one hnorm2_pos]
    exact hnorm2_gt_one
  refine ⟨hsim0, hsim1, hsim2_pos, hsim2_lt_one, ?_, ?_⟩
  · rw [topKSimilar_length]
    rfl
  · intro x hx y hy hy_not
    exact topKSimilar_ge_unselected db embed e0 2 hx hy hy_not

end NonDegenerateInstantiations

end Papers.arxiv_2512_09758

end
