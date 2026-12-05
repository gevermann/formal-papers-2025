/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batoul S. Mortazavi-Samarin, Mehdi Rostami,
   "Non-reflexivity of the Banach space $\Lambda\mathrm{BV}^{(p)}$", arXiv:2504.19781v4,
   https://arxiv.org/abs/2504.19781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2504_19781.WitnessFunction

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Biorthogonal Bounded Linear Functionals and Tent Sequence in `ΛBV^{(p)}`

For any strictly increasing sequence `(n_k)_{k ≥ 0}` in `ℕ`, this module constructs:

1. The bounded linear functional `L_{(n_k)} ∈ (ΛBV^{(p)})^*` (`witnessFunctional`), defined via
   `L_{(n_k)}(f) = f(J') + ∑' j, p_{(n_k)}(j) ∑_{i < 2} (-1)^{i+1} f(J_{2j+i}) |h(J_{2j+i})|`
   `/ Λ(2j+i)`, proved well-defined via Hölder's inequality (`‖L_{(n_k)}‖ ≤ 2`).
2. The sequence `(f_l)_{l ≥ 0}` (`tentBasisElement`) combining a piecewise linear tent on
   `(r_{2l+2}, r_{2l})` with height `1` at `r_{2l+1}` and the constant step `p_{(n_k)}(l)` on
   `J' = (3/8, 3/8 + 2^{-8}]`, proved uniformly bounded (`‖f_l‖_{Λ, p} ≤ 3 · 2^{1/p}`).
3. The pairing identity
   `L_{(n_k)}(f_{n_s}) = (-1)^s (1 + ∑_{i < 2} |h(J_{2 n_s + i})| / Λ(2 n_s + i))`,
   yielding `L_{(n_k)}(f_{n_s}) > 1` for even `s` and `< -1` for odd `s` (0-indexed).

## Main declarations

* `Papers.arxiv_2504_19781.signSelector`: sign selector `p_{(n_k)}(j) ∈ {-1, 0, 1}`.
* `Papers.arxiv_2504_19781.witnessFunctional`: continuous linear functional `L_{(n_k)}`.
* `Papers.arxiv_2504_19781.tentBasisElement`: uniformly bounded sequence `(f_l)_{l ≥ 0}` in
  `WatermanShibaSpace Λ p ℝ`.
* `Papers.arxiv_2504_19781.witnessFunctional_tentBasisElement_even_gt_one`,
  `Papers.arxiv_2504_19781.witnessFunctional_tentBasisElement_odd_lt_neg_one`: alternating
  evaluation bounds along `(f_{n_s})_{s ≥ 0}`.

## Source correspondence

* `Main_Document-LaTeX.tex` (Section 2, lines 174–320,
  including Figure 1): `signSelector`, `witnessFunctional`, `tentBasisElement`,
  `norm_tentBasisElement_le`, `witnessFunctional_tentBasisElement_apply`,
  `witnessFunctional_tentBasisElement_even_gt_one`,
  `witnessFunctional_tentBasisElement_odd_lt_neg_one`.

## Formalization notes

* Section 2, lines 278–281 of `arXiv:2504.19781v4` state `‖f_l‖_{Λ, p} ≤ 6^{1/p}` by writing
  `|2|^p = 2 · λ_1` and summing over three intervals; for `p > 1` and `l = n_1` (where
  `p_{(n_k)}(l) = -1`), taking `[r_{2l+1}, 3/8 + 2^{-8}]` gives `‖f_l‖_{Λ, p} ≥ 2 > 6^{1/p}`
  when `2^p > 6` (e.g. `p = 3`). We prove the sharp uniform bound `‖f_l‖_{Λ, p} ≤ 3 · 2^{1/p}`
  (`norm_tentBasisElement_le`) and include the counterexample
  `eWatermanShibaVariation_tentBasisFun_counterexample` (see `README.md`, Formalization Notes).
-/

public section

noncomputable section

open Filter Set Topology WatermanShiba
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19781

/-! ### Sign selector `p_{(n_k)}` and bounded functional `L_{(n_k)}` -/

/-- Sign selector `p_{(n_k)}(j)`: equals `(-1)^s` when `j = n_s`, and `0` otherwise. -/
def signSelector (nk : ℕ → ℕ) (j : ℕ) : ℝ :=
  have := Classical.propDecidable (∃ s : ℕ, nk s = j)
  if h : ∃ s : ℕ, nk s = j then (-1 : ℝ) ^ (Nat.find h) else 0

theorem abs_signSelector_le_one (nk : ℕ → ℕ) (j : ℕ) : |signSelector nk j| ≤ 1 := by
  dsimp only [signSelector]
  split_ifs with h
  · simp
  · norm_num

theorem signSelector_apply_of_strictMono {nk : ℕ → ℕ} (hnk : StrictMono nk) (s : ℕ) :
    signSelector nk (nk s) = (-1 : ℝ) ^ s := by
  have hex : ∃ s', nk s' = nk s := ⟨s, rfl⟩
  dsimp only [signSelector]
  split_ifs
  congr 1
  exact hnk.injective (Nat.find_spec hex)

theorem signSelector_eq_zero_of_forall_ne {nk : ℕ → ℕ} {j : ℕ} (hj : ∀ s, nk s ≠ j) :
    signSelector nk j = 0 := by
  dsimp only [signSelector]
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (hj s hs).elim
  · rfl

/-- Weighted witness increment `|h(J_{m+1})| / Λ(m)` on `J_{m+1} = [r_{m+1}, r_m]`. -/
def intervalCoeff (Λ : ℕ → ℝ) (q : ℝ) (m : ℕ) : ℝ :=
  |witnessFun Λ q (seqPt m) - witnessFun Λ q (seqPt (m + 1))| / Λ m

theorem intervalCoeff_nonneg {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (q : ℝ) (m : ℕ) :
    0 ≤ intervalCoeff Λ q m :=
  div_nonneg (abs_nonneg _) (hΛ.pos m).le

theorem intervalCoeff_pos {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (q : ℝ) (m : ℕ) :
    0 < intervalCoeff Λ q m :=
  div_pos (abs_witnessFun_sub_seqPt_pos hΛ q m) (hΛ.pos m)

/-- The `j`-th block summand in `L_{(n_k)}(f)`. -/
def blockTerm (Λ : ℕ → ℝ) (q : ℝ) (nk : ℕ → ℕ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  signSelector nk j *
    ((f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))) * intervalCoeff Λ q (2 * j + 1) -
      (f (seqPt (2 * j)) - f (seqPt (2 * j + 1))) * intervalCoeff Λ q (2 * j))

theorem abs_blockTerm_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (q : ℝ) (nk : ℕ → ℕ)
    (f : ℝ → ℝ) (j : ℕ) :
    |blockTerm Λ q nk f j| ≤
      |f (seqPt (2 * j)) - f (seqPt (2 * j + 1))| * intervalCoeff Λ q (2 * j) +
        |f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))| * intervalCoeff Λ q (2 * j + 1) := by
  dsimp only [blockTerm]
  rw [abs_mul]
  have hs : |signSelector nk j| ≤ 1 := abs_signSelector_le_one nk j
  have htri :
      |(f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))) * intervalCoeff Λ q (2 * j + 1) -
        (f (seqPt (2 * j)) - f (seqPt (2 * j + 1))) * intervalCoeff Λ q (2 * j)| ≤
      |f (seqPt (2 * j)) - f (seqPt (2 * j + 1))| * intervalCoeff Λ q (2 * j) +
        |f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))| * intervalCoeff Λ q (2 * j + 1) := by
    calc
      |(f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))) * intervalCoeff Λ q (2 * j + 1) -
          (f (seqPt (2 * j)) - f (seqPt (2 * j + 1))) * intervalCoeff Λ q (2 * j)|
          ≤ |(f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))) * intervalCoeff Λ q (2 * j + 1)| +
              |(f (seqPt (2 * j)) - f (seqPt (2 * j + 1))) * intervalCoeff Λ q (2 * j)| :=
            abs_sub _ _
      _ = |f (seqPt (2 * j)) - f (seqPt (2 * j + 1))| * intervalCoeff Λ q (2 * j) +
            |f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))| * intervalCoeff Λ q (2 * j + 1) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (intervalCoeff_nonneg hΛ q _),
              abs_of_nonneg (intervalCoeff_nonneg hΛ q _), add_comm]
  calc
    |signSelector nk j| *
        |(f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))) * intervalCoeff Λ q (2 * j + 1) -
          (f (seqPt (2 * j)) - f (seqPt (2 * j + 1))) * intervalCoeff Λ q (2 * j)|
        ≤ 1 * (|f (seqPt (2 * j)) - f (seqPt (2 * j + 1))| * intervalCoeff Λ q (2 * j) +
            |f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))| * intervalCoeff Λ q (2 * j + 1)) :=
          mul_le_mul hs htri (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Non-overlapping intervals `[r_{m+1}, r_m]` for `m < M`. -/
def seqIntervals (M : ℕ) : NonOverlappingIntervals M where
  lo i := seqPt (i + 1)
  hi i := seqPt i
  lo_nonneg i := (seqPt_pos (i + 1)).le
  le_hi i := (seqPt_strictAnti (Nat.lt_succ_self i)).le
  hi_le_one i := by linarith [seqPt_lt_three_eighths i]
  nonoverlapping {i j} hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inr (seqPt_strictAnti.antitone (by omega))
    · exact Or.inl (seqPt_strictAnti.antitone (by omega))

theorem sum_range_abs_blockTerm_le_variation {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q) (nk : ℕ → ℕ)
    (f : WatermanShibaSpace Λ p ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, |blockTerm Λ q nk f j| ≤ f.variation := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 ≤ q := by
    have hinv : 1 / p + 1 / q = 1 := by
      rw [one_div, one_div]
      exact hpq.inv_add_inv_eq_one
    have hp_inv : 0 < 1 / p := one_div_pos.mpr hp0
    have hq_inv : 1 / q < 1 := by linarith
    rw [div_lt_one hq0] at hq_inv
    exact hq_inv.le
  have hpair :
      ∑ j ∈ Finset.range N, |blockTerm Λ q nk f j| ≤
        ∑ m ∈ Finset.range (2 * N),
          |f (seqPt m) - f (seqPt (m + 1))| * intervalCoeff Λ q m := by
    calc
      ∑ j ∈ Finset.range N, |blockTerm Λ q nk f j|
          ≤ ∑ j ∈ Finset.range N,
              (|f (seqPt (2 * j)) - f (seqPt (2 * j + 1))| * intervalCoeff Λ q (2 * j) +
                |f (seqPt (2 * j + 1)) - f (seqPt (2 * j + 2))| * intervalCoeff Λ q (2 * j + 1)) :=
            Finset.sum_le_sum fun j _ ↦ abs_blockTerm_le hΛ q nk f j
      _ = ∑ m ∈ Finset.range (2 * N),
            |f (seqPt m) - f (seqPt (m + 1))| * intervalCoeff Λ q m := by
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
                Finset.sum_range_succ, Finset.sum_range_succ]
              ring
  let a : ℕ → ℝ := fun m ↦ |f (seqPt m) - f (seqPt (m + 1))| / (Λ m) ^ (1 / p)
  let b : ℕ → ℝ := fun m ↦
    |witnessFun Λ q (seqPt m) - witnessFun Λ q (seqPt (m + 1))| / (Λ m) ^ (1 / q)
  have h_prod : ∀ m : ℕ, |f (seqPt m) - f (seqPt (m + 1))| * intervalCoeff Λ q m = a m * b m := by
    intro m
    dsimp only [a, b, intervalCoeff]
    have hΛpos : 0 < Λ m := hΛ.pos m
    have hpow_mul : (Λ m) ^ (1 / p) * (Λ m) ^ (1 / q) = Λ m := by
      rw [← Real.rpow_add hΛpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    calc
      |f (seqPt m) - f (seqPt (m + 1))| *
          (|witnessFun Λ q (seqPt m) - witnessFun Λ q (seqPt (m + 1))| / Λ m)
          = (|f (seqPt m) - f (seqPt (m + 1))| *
              |witnessFun Λ q (seqPt m) - witnessFun Λ q (seqPt (m + 1))|) /
              ((Λ m) ^ (1 / p) * (Λ m) ^ (1 / q)) := by
            rw [hpow_mul, mul_div_assoc]
      _ = (|f (seqPt m) - f (seqPt (m + 1))| / (Λ m) ^ (1 / p)) *
            (|witnessFun Λ q (seqPt m) - witnessFun Λ q (seqPt (m + 1))| / (Λ m) ^ (1 / q)) :=
            (div_mul_div_comm _ _ _ _).symm
  have h_holder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range (2 * N)) hpq
    (fun m _ ↦ by
      have := (hΛ.pos m).le
      change 0 ≤ |f (seqPt m) - f (seqPt (m + 1))| / (Λ m) ^ (1 / p)
      positivity)
    (fun m _ ↦ by
      have := (hΛ.pos m).le
      change 0 ≤ |witnessFun Λ q (seqPt m) - witnessFun Λ q (seqPt (m + 1))| / (Λ m) ^ (1 / q)
      positivity)
  have ha_bound : (∑ m ∈ Finset.range (2 * N), a m ^ p) ^ (1 / p) ≤ f.variation := by
    have h_eq : (∑ m ∈ Finset.range (2 * N), a m ^ p) =
        ∑ i : Fin (2 * N),
          ‖f ((seqIntervals (2 * N)).hi i) - f ((seqIntervals (2 * N)).lo i)‖ ^ p / Λ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [a, seqIntervals]
      have hΛpos : 0 < Λ i := hΛ.pos i
      rw [Real.norm_eq_abs, Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hΛpos.le _),
        ← Real.rpow_mul hΛpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [h_eq, f.variation_def]
    have h1 := interval_sum_le_eWatermanShibaVariation Λ p f (seqIntervals (2 * N))
    rw [← WatermanShibaSpace.ofReal_variation f] at h1
    exact (ENNReal.ofReal_le_ofReal_iff f.variation_nonneg).mp h1
  have hb_bound : (∑ m ∈ Finset.range (2 * N), b m ^ q) ^ (1 / q) ≤ 1 := by
    have h_eq : (∑ m ∈ Finset.range (2 * N), b m ^ q) =
        ∑ i : Fin (2 * N),
          ‖witnessFun Λ q ((seqIntervals (2 * N)).hi i) -
            witnessFun Λ q ((seqIntervals (2 * N)).lo i)‖ ^ q / Λ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b, seqIntervals]
      have hΛpos : 0 < Λ i := hΛ.pos i
      rw [Real.norm_eq_abs, Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hΛpos.le _),
        ← Real.rpow_mul hΛpos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    rw [h_eq]
    have h1 := le_trans
      (interval_sum_le_eWatermanShibaVariation Λ q (witnessFun Λ q) (seqIntervals (2 * N)))
      (eWatermanShibaVariation_witnessFun_le_one hΛ hq1)
    rw [← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  calc
    ∑ j ∈ Finset.range N, |blockTerm Λ q nk f j|
        ≤ ∑ m ∈ Finset.range (2 * N), a m * b m := by
          refine hpair.trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun m _ ↦ h_prod m
    _ ≤ (∑ m ∈ Finset.range (2 * N), a m ^ p) ^ (1 / p) *
          (∑ m ∈ Finset.range (2 * N), b m ^ q) ^ (1 / q) := h_holder
    _ ≤ f.variation * 1 :=
          mul_le_mul ha_bound hb_bound
            (Real.rpow_nonneg (Finset.sum_nonneg fun m _ ↦ by
              have := (hΛ.pos m).le
              dsimp only [b]
              positivity) _)
            f.variation_nonneg
    _ = f.variation := mul_one _

theorem summable_blockTerm {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q) (nk : ℕ → ℕ)
    (f : WatermanShibaSpace Λ p ℝ) :
    Summable (blockTerm Λ q nk f) := by
  have habs : Summable (fun j ↦ |blockTerm Λ q nk f j|) :=
    summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
      (sum_range_abs_blockTerm_le_variation hΛ hp hpq nk f)
  exact Summable.of_abs habs

/-- The underlying linear map of `L_{(n_k)}` on `WatermanShibaSpace Λ p ℝ`. -/
def witnessFunctionalLM {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] (nk : ℕ → ℕ) :
    WatermanShibaSpace Λ p ℝ →ₗ[ℝ] ℝ where
  toFun f := (f ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - f ((3 : ℝ) / 8)) +
    ∑' j : ℕ, blockTerm Λ q nk f j
  map_add' f g := by
    have h_pt : ∀ j : ℕ, blockTerm Λ q nk (f + g) j =
        blockTerm Λ q nk f j + blockTerm Λ q nk g j := by
      intro j
      dsimp only [blockTerm]
      simp only [Pi.add_apply]
      ring
    simp only [WatermanShibaSpace.coe_add, Pi.add_apply, h_pt]
    rw [Summable.tsum_add (summable_blockTerm hΛ hp hpq nk f)
      (summable_blockTerm hΛ hp hpq nk g)]
    ring
  map_smul' c f := by
    have h_pt : ∀ j : ℕ, blockTerm Λ q nk (c • f) j = c * blockTerm Λ q nk f j := by
      intro j
      dsimp only [blockTerm]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [WatermanShibaSpace.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h_pt]
    rw [tsum_mul_left]
    ring

/-- The bounded linear functional `L_{(n_k)} ∈ (ΛBV^{(p)})^*` with `‖L_{(n_k)}‖ ≤ 2`. -/
def witnessFunctional {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (hΛ0 : Λ 0 = 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] (nk : ℕ → ℕ) :
    StrongDual ℝ (WatermanShibaSpace Λ p ℝ) :=
  LinearMap.mkContinuous (witnessFunctionalLM hΛ hp hpq nk) 2 fun f ↦ by
    have hp0 : 0 < p := zero_lt_one.trans hp
    change |(f ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - f ((3 : ℝ) / 8)) +
      ∑' j : ℕ, blockTerm Λ q nk f j| ≤ 2 * ‖f‖
    have h_first : |f ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - f ((3 : ℝ) / 8)| ≤ f.variation := by
      have hsingle := norm_sub_le_toReal (E := ℝ) (hΛ.pos 0) hp0 f.eVariation_ne_top
        (a := (3 : ℝ) / 8) (b := (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8)
        (by norm_num) (by norm_num) (by norm_num) (f := (f : ℝ → ℝ))
      rw [hΛ0, Real.one_rpow, one_mul, Real.norm_eq_abs] at hsingle
      exact hsingle
    have h_series : |∑' j : ℕ, blockTerm Λ q nk f j| ≤ f.variation := by
      have habs : Summable (fun j ↦ |blockTerm Λ q nk f j|) :=
        summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
          (sum_range_abs_blockTerm_le_variation hΛ hp hpq nk f)
      have habs_norm : Summable (fun j ↦ ‖blockTerm Λ q nk f j‖) := by
        simpa [Real.norm_eq_abs] using habs
      calc
        |∑' j : ℕ, blockTerm Λ q nk f j| ≤ ∑' j : ℕ, |blockTerm Λ q nk f j| := by
          rw [← Real.norm_eq_abs]
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_norm
        _ ≤ f.variation :=
          Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _)
            (sum_range_abs_blockTerm_le_variation hΛ hp hpq nk f)
    calc
      |(f ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - f ((3 : ℝ) / 8)) +
          ∑' j : ℕ, blockTerm Λ q nk f j|
          ≤ |f ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - f ((3 : ℝ) / 8)| +
              |∑' j : ℕ, blockTerm Λ q nk f j| := abs_add_le _ _
      _ ≤ f.variation + f.variation := add_le_add h_first h_series
      _ ≤ ‖f‖ + ‖f‖ := add_le_add f.variation_le_norm f.variation_le_norm
      _ = 2 * ‖f‖ := by ring

theorem witnessFunctional_apply {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (hΛ0 : Λ 0 = 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] (nk : ℕ → ℕ)
    (f : WatermanShibaSpace Λ p ℝ) :
    witnessFunctional hΛ hΛ0 hp hpq nk f =
      (f ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - f ((3 : ℝ) / 8)) +
        ∑' j : ℕ, blockTerm Λ q nk f j := by
  rw [witnessFunctional, LinearMap.mkContinuous_apply]
  rfl

/-! ### Tent-plus-step sequence `(f_l)_{l ≥ 0}` and uniform norm bound -/

/-- Left linear ramp of `f_l` on `(r_{2l+2}, r_{2l+1}]`. -/
def tentLeftPiece (l : ℕ) (x : ℝ) : ℝ :=
  if seqPt (2 * l + 2) < x ∧ x ≤ seqPt (2 * l + 1) then
    (x - seqPt (2 * l + 2)) / (seqPt (2 * l + 1) - seqPt (2 * l + 2))
  else 0

/-- Right linear ramp of `f_l` on `(r_{2l+1}, r_{2l})`. -/
def tentRightPiece (l : ℕ) (x : ℝ) : ℝ :=
  if seqPt (2 * l + 1) < x ∧ x < seqPt (2 * l) then
    (seqPt (2 * l) - x) / (seqPt (2 * l) - seqPt (2 * l + 1))
  else 0

/-- Constant step of `f_l` on `(3/8, 3/8 + 2^{-8}]` with value `p_{(n_k)}(l)`. -/
def tentJumpPiece (nk : ℕ → ℕ) (l : ℕ) (x : ℝ) : ℝ :=
  if (3 : ℝ) / 8 < x ∧ x ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 then
    signSelector nk l
  else 0

/-- The tent-plus-step function `f_l : ℝ → ℝ`. -/
def tentBasisFun (nk : ℕ → ℕ) (l : ℕ) (x : ℝ) : ℝ :=
  tentLeftPiece l x + tentRightPiece l x + tentJumpPiece nk l x

private theorem sum_sub_le_of_monotone {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_nonneg : ∀ x, 0 ≤ g x) {m : ℕ} (I : NonOverlappingIntervals m)
    (B : ℝ) (S : Finset (Fin m)) (hB : ∀ i ∈ S, I.hi i ≤ B) :
    ∑ i ∈ S, (g (I.hi i) - g (I.lo i)) ≤ g B := by
  induction hn : S.card using Nat.strong_induction_on generalizing B S with
  | ind n ih =>
    by_cases hS : S = ∅
    · subst hS; simp [hg_nonneg B]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨imax, himax_mem, himax_max⟩ := Finset.exists_max_image S I.hi hne
      let S' := S.erase imax
      let S'' := S'.filter fun j ↦ I.lo j < I.hi j
      have hcard_lt : S''.card < n := by
        calc
          S''.card ≤ S'.card := Finset.card_filter_le _ _
          _ < S.card := Finset.card_erase_lt_of_mem himax_mem
          _ = n := hn
      have h_prev : ∀ j ∈ S'', I.hi j ≤ I.lo imax := by
        intro j hj
        have hj_mem' : j ∈ S' := (Finset.mem_filter.mp hj).1
        have hj_lt : I.lo j < I.hi j := (Finset.mem_filter.mp hj).2
        have hj_ne : j ≠ imax := (Finset.mem_erase.mp hj_mem').1
        have hj_mem : j ∈ S := (Finset.mem_erase.mp hj_mem').2
        rcases I.nonoverlapping hj_ne with h1 | h2
        · exact h1
        · have hle : I.hi j ≤ I.hi imax := himax_max j hj_mem
          linarith
      have h_filter_sum :
          ∑ j ∈ S', (g (I.hi j) - g (I.lo j)) = ∑ j ∈ S'', (g (I.hi j) - g (I.lo j)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : I.lo j < I.hi j
        · simp [hlt]
        · have heq : I.lo j = I.hi j := le_antisymm (I.le_hi j) (le_of_not_gt hlt)
          simp [heq]
      have h_sub : ∑ j ∈ S'', (g (I.hi j) - g (I.lo j)) ≤ g (I.lo imax) :=
        ih S''.card hcard_lt (I.lo imax) S'' h_prev rfl
      rw [← Finset.add_sum_erase S (fun i ↦ g (I.hi i) - g (I.lo i)) himax_mem, h_filter_sum]
      have hB_imax : g (I.hi imax) ≤ g B := hg_mono (hB imax himax_mem)
      linarith

private theorem sum_sub_le_one_of_monotone {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le_one : ∀ x, g x ≤ 1) {m : ℕ}
    (I : NonOverlappingIntervals m) (S : Finset (Fin m)) :
    ∑ i ∈ S, (g (I.hi i) - g (I.lo i)) ≤ 1 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨imax, _, himax_max⟩ := Finset.exists_max_image S I.hi hne
    exact (sum_sub_le_of_monotone hg_mono hg_nonneg I (I.hi imax) S himax_max).trans
      (hg_le_one _)

private theorem sum_sub_le_one_of_antitone {g : ℝ → ℝ} (hg_anti : Antitone g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le_one : ∀ x, g x ≤ 1) {m : ℕ}
    (I : NonOverlappingIntervals m) (S : Finset (Fin m)) :
    ∑ i ∈ S, (g (I.lo i) - g (I.hi i)) ≤ 1 := by
  let g' : ℝ → ℝ := fun x ↦ 1 - g x
  have hg'_mono : Monotone g' := fun x y hxy ↦ sub_le_sub_left (hg_anti hxy) 1
  have h_eq : ∑ i ∈ S, (g (I.lo i) - g (I.hi i)) = ∑ i ∈ S, (g' (I.hi i) - g' (I.lo i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g']
    ring
  rw [h_eq]
  exact sum_sub_le_one_of_monotone hg'_mono (fun x ↦ sub_nonneg.mpr (hg_le_one x))
    (fun x ↦ sub_le_self 1 (hg_nonneg x)) I S

private theorem tentLeftPiece_nonneg (l : ℕ) (x : ℝ) : 0 ≤ tentLeftPiece l x := by
  dsimp only [tentLeftPiece]
  split_ifs with h
  · have hlt := seqPt_strictAnti (show 2 * l + 1 < 2 * l + 2 by omega)
    exact div_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr hlt.le)
  · exact le_rfl

private theorem tentLeftPiece_le_one (l : ℕ) (x : ℝ) : tentLeftPiece l x ≤ 1 := by
  dsimp only [tentLeftPiece]
  split_ifs with h
  · have hlt : seqPt (2 * l + 2) < seqPt (2 * l + 1) :=
      seqPt_strictAnti (show 2 * l + 1 < 2 * l + 2 by omega)
    rw [div_le_one (sub_pos.mpr hlt)]
    linarith [h.2]
  · exact zero_le_one

private theorem tentLeftPiece_eq_zero_of_gt {l : ℕ} {x : ℝ} (hx : seqPt (2 * l + 1) < x) :
    tentLeftPiece l x = 0 := by
  dsimp only [tentLeftPiece]
  simp only [not_le.mpr hx, and_false, ↓reduceIte]

private theorem tentLeftPiece_monotoneOn (l : ℕ) :
    MonotoneOn (tentLeftPiece l) (Set.Iic (seqPt (2 * l + 1))) := by
  intro x hx y hy hxy
  have hlt : seqPt (2 * l + 2) < seqPt (2 * l + 1) :=
    seqPt_strictAnti (show 2 * l + 1 < 2 * l + 2 by omega)
  dsimp only [tentLeftPiece]
  by_cases h1 : seqPt (2 * l + 2) < x ∧ x ≤ seqPt (2 * l + 1) <;>
  by_cases h2 : seqPt (2 * l + 2) < y ∧ y ≤ seqPt (2 * l + 1)
  · simp only [h1, h2]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (sub_nonneg.mpr hlt.le)
  · exfalso; exact h2 ⟨lt_of_lt_of_le h1.1 hxy, hy⟩
  · simp only [h1, h2, ↓reduceIte]
    exact div_nonneg (sub_nonneg.mpr h2.1.le) (sub_nonneg.mpr hlt.le)
  · simp only [h1, h2, ↓reduceIte, le_rfl]

private theorem eWatermanShibaVariation_tentLeftPiece_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p : ℝ} (hp : 1 < p) (l : ℕ) :
    eWatermanShibaVariation Λ p (tentLeftPiece l) ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [eWatermanShibaVariation_le_ofReal_iff (by positivity)]
  intro m I
  let c := seqPt (2 * l + 1)
  let S_le := Finset.univ.filter fun i : Fin m ↦ I.hi i ≤ c
  let S_cr := Finset.univ.filter fun i : Fin m ↦ I.lo i ≤ c ∧ c < I.hi i
  have hpart : ∀ i : Fin m,
      ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i =
        (if i ∈ S_le then
          ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i else 0) +
        (if i ∈ S_cr then
          ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i else 0) := by
    intro i
    simp only [S_le, S_cr, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_or_gt (I.hi i) c with hhi | hhi
    · have hnot : ¬ (I.lo i ≤ c ∧ c < I.hi i) := fun h ↦ not_lt.mpr hhi h.2
      simp [hhi, hnot]
    · rcases le_or_gt (I.lo i) c with hlo | hlo
      · simp [not_le.mpr hhi, hlo, hhi]
      · have h0_hi := tentLeftPiece_eq_zero_of_gt hhi
        have h0_lo := tentLeftPiece_eq_zero_of_gt hlo
        simp [not_le.mpr hhi, not_le.mpr hlo, h0_hi, h0_lo, hp0.ne']
  have hsum_split :
      (∑ i : Fin m, ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i) =
        (∑ i ∈ S_le, ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i) +
          (∑ i ∈ S_cr, ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hpart i, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1 <;> exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have h_le_bound :
      (∑ i ∈ S_le, ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i) ≤ 1 := by
    let g_clamp : ℝ → ℝ := fun x ↦ if x ≤ c then tentLeftPiece l x else 1
    have hg_mono : Monotone g_clamp := by
      intro x y hxy
      dsimp only [g_clamp]
      by_cases hx : x ≤ c <;> by_cases hy : y ≤ c
      · simp only [hx, hy, ↓reduceIte]
        exact tentLeftPiece_monotoneOn l hx hy hxy
      · simp only [hx, hy, ↓reduceIte]
        exact tentLeftPiece_le_one l x
      · exfalso; exact hx (hxy.trans hy)
      · simp only [hx, hy, ↓reduceIte, le_rfl]
    have h_term : ∀ i ∈ S_le,
        ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i ≤
          g_clamp (I.hi i) - g_clamp (I.lo i) := by
      intro i hi
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlo : I.lo i ≤ c := (I.le_hi i).trans hi
      have hdiff_nn : 0 ≤ tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i) :=
        sub_nonneg.mpr (tentLeftPiece_monotoneOn l hlo hi (I.le_hi i))
      have hdiff_le1 : tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i) ≤ 1 := by
        linarith [tentLeftPiece_le_one l (I.hi i), tentLeftPiece_nonneg l (I.lo i)]
      have hΛ1 : 1 ≤ Λ i := by rw [← hΛ0]; exact hΛ.monotone (Nat.zero_le i)
      rw [Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
      calc
        (tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)) ^ p / Λ i
            ≤ (tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)) ^ p :=
              div_le_self (Real.rpow_nonneg hdiff_nn _) hΛ1
        _ ≤ tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i) :=
              Real.rpow_le_self_of_le_one hdiff_nn hdiff_le1 hp.le
        _ = g_clamp (I.hi i) - g_clamp (I.lo i) := by
              dsimp only [g_clamp]
              simp [hi, hlo]
    refine (Finset.sum_le_sum h_term).trans
      (sum_sub_le_one_of_monotone hg_mono ?_ ?_ I S_le)
    · intro x
      dsimp only [g_clamp]
      split_ifs
      · exact tentLeftPiece_nonneg l x
      · exact zero_le_one
    · intro x
      dsimp only [g_clamp]
      split_ifs
      · exact tentLeftPiece_le_one l x
      · exact le_rfl
  have h_cr_card : S_cr.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S_cr, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    rcases I.nonoverlapping hne with h1 | h2 <;> linarith [hi.1, hi.2, hj.1, hj.2]
  have h_cr_bound :
      (∑ i ∈ S_cr, ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i) ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h_cr_card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
      rw [hi_eq, Finset.sum_singleton]
      have habs : |tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [tentLeftPiece_nonneg l (I.hi i), tentLeftPiece_le_one l (I.hi i),
          tentLeftPiece_nonneg l (I.lo i), tentLeftPiece_le_one l (I.lo i)]
      have hΛ1 : 1 ≤ Λ i := by rw [← hΛ0]; exact hΛ.monotone (Nat.zero_le i)
      rw [Real.norm_eq_abs]
      calc
        |tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)| ^ p / Λ i
            ≤ |tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)| ^ p :=
              div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hΛ1
        _ ≤ 1 ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
        _ = 1 := Real.one_rpow p
  have htot :
      (∑ i : Fin m, ‖tentLeftPiece l (I.hi i) - tentLeftPiece l (I.lo i)‖ ^ p / Λ i) ≤ 2 := by
    linarith [hsum_split, h_le_bound, h_cr_bound]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ by have := (hΛ.pos i).le; positivity)
    htot (one_div_nonneg.mpr hp0.le)

private theorem tentRightPiece_nonneg (l : ℕ) (x : ℝ) : 0 ≤ tentRightPiece l x := by
  dsimp only [tentRightPiece]
  split_ifs with h
  · have hlt := seqPt_strictAnti (show 2 * l < 2 * l + 1 by omega)
    exact div_nonneg (sub_nonneg.mpr h.2.le) (sub_nonneg.mpr hlt.le)
  · exact le_rfl

private theorem tentRightPiece_le_one (l : ℕ) (x : ℝ) : tentRightPiece l x ≤ 1 := by
  dsimp only [tentRightPiece]
  split_ifs with h
  · have hlt : seqPt (2 * l + 1) < seqPt (2 * l) :=
      seqPt_strictAnti (show 2 * l < 2 * l + 1 by omega)
    rw [div_le_one (sub_pos.mpr hlt)]
    linarith [h.1]
  · exact zero_le_one

private theorem tentRightPiece_eq_zero_of_le {l : ℕ} {x : ℝ} (hx : x ≤ seqPt (2 * l + 1)) :
    tentRightPiece l x = 0 := by
  dsimp only [tentRightPiece]
  simp only [not_lt.mpr hx, false_and, ↓reduceIte]

private theorem tentRightPiece_antitoneOn (l : ℕ) :
    AntitoneOn (tentRightPiece l) (Set.Ioi (seqPt (2 * l + 1))) := by
  intro x hx y hy hxy
  have hlt : seqPt (2 * l + 1) < seqPt (2 * l) :=
    seqPt_strictAnti (show 2 * l < 2 * l + 1 by omega)
  dsimp only [tentRightPiece]
  by_cases h1 : seqPt (2 * l + 1) < x ∧ x < seqPt (2 * l) <;>
  by_cases h2 : seqPt (2 * l + 1) < y ∧ y < seqPt (2 * l)
  · simp only [h1, h2]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hxy _) (sub_nonneg.mpr hlt.le)
  · simp only [h1, h2, ↓reduceIte]
    exact div_nonneg (sub_nonneg.mpr h1.2.le) (sub_nonneg.mpr hlt.le)
  · exfalso; exact h1 ⟨hx, lt_of_le_of_lt hxy h2.2⟩
  · simp only [h1, h2, ↓reduceIte, le_rfl]

private theorem eWatermanShibaVariation_tentRightPiece_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p : ℝ} (hp : 1 < p) (l : ℕ) :
    eWatermanShibaVariation Λ p (tentRightPiece l) ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [eWatermanShibaVariation_le_ofReal_iff (by positivity)]
  intro m I
  let c := seqPt (2 * l + 1)
  let S_gt := Finset.univ.filter fun i : Fin m ↦ c < I.lo i
  let S_cr := Finset.univ.filter fun i : Fin m ↦ I.lo i ≤ c ∧ c < I.hi i
  have hpart : ∀ i : Fin m,
      ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i =
        (if i ∈ S_gt then
          ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i else 0) +
        (if i ∈ S_cr then
          ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i else 0) := by
    intro i
    simp only [S_gt, S_cr, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_ge c (I.lo i) with hlo | hlo
    · have hnot : ¬ (I.lo i ≤ c ∧ c < I.hi i) := fun h ↦ not_lt.mpr h.1 hlo
      simp [hlo, hnot]
    · rcases lt_or_ge c (I.hi i) with hhi | hhi
      · simp [not_lt.mpr hlo, hlo, hhi]
      · have h0_hi := tentRightPiece_eq_zero_of_le hhi
        have h0_lo := tentRightPiece_eq_zero_of_le hlo
        simp [not_lt.mpr hlo, not_lt.mpr hhi, h0_hi, h0_lo, hp0.ne']
  have hsum_split :
      (∑ i : Fin m, ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i) =
        (∑ i ∈ S_gt, ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i) +
          (∑ i ∈ S_cr, ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hpart i, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1 <;> exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have h_gt_bound :
      (∑ i ∈ S_gt, ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i) ≤ 1 := by
    let g_clamp : ℝ → ℝ := fun x ↦ if c < x then tentRightPiece l x else 1
    have hg_anti : Antitone g_clamp := by
      intro x y hxy
      dsimp only [g_clamp]
      by_cases hx : c < x <;> by_cases hy : c < y
      · simp only [hx, hy, ↓reduceIte]
        exact tentRightPiece_antitoneOn l hx hy hxy
      · exfalso; exact hy (lt_of_lt_of_le hx hxy)
      · simp only [hx, hy, ↓reduceIte]
        exact tentRightPiece_le_one l y
      · simp only [hx, hy, ↓reduceIte, le_rfl]
    have h_term : ∀ i ∈ S_gt,
        ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i ≤
          g_clamp (I.lo i) - g_clamp (I.hi i) := by
      intro i hi
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hhi : c < I.hi i := lt_of_lt_of_le hi (I.le_hi i)
      have hdiff_nn : 0 ≤ tentRightPiece l (I.lo i) - tentRightPiece l (I.hi i) :=
        sub_nonneg.mpr (tentRightPiece_antitoneOn l hi hhi (I.le_hi i))
      have hdiff_le1 : tentRightPiece l (I.lo i) - tentRightPiece l (I.hi i) ≤ 1 := by
        linarith [tentRightPiece_le_one l (I.lo i), tentRightPiece_nonneg l (I.hi i)]
      have hΛ1 : 1 ≤ Λ i := by rw [← hΛ0]; exact hΛ.monotone (Nat.zero_le i)
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hdiff_nn]
      calc
        (tentRightPiece l (I.lo i) - tentRightPiece l (I.hi i)) ^ p / Λ i
            ≤ (tentRightPiece l (I.lo i) - tentRightPiece l (I.hi i)) ^ p :=
              div_le_self (Real.rpow_nonneg hdiff_nn _) hΛ1
        _ ≤ tentRightPiece l (I.lo i) - tentRightPiece l (I.hi i) :=
              Real.rpow_le_self_of_le_one hdiff_nn hdiff_le1 hp.le
        _ = g_clamp (I.lo i) - g_clamp (I.hi i) := by
              dsimp only [g_clamp]
              simp [hi, hhi]
    refine (Finset.sum_le_sum h_term).trans
      (sum_sub_le_one_of_antitone hg_anti ?_ ?_ I S_gt)
    · intro x
      dsimp only [g_clamp]
      split_ifs
      · exact tentRightPiece_nonneg l x
      · exact zero_le_one
    · intro x
      dsimp only [g_clamp]
      split_ifs
      · exact tentRightPiece_le_one l x
      · exact le_rfl
  have h_cr_card : S_cr.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S_cr, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    rcases I.nonoverlapping hne with h1 | h2 <;> linarith [hi.1, hi.2, hj.1, hj.2]
  have h_cr_bound :
      (∑ i ∈ S_cr, ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i) ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h_cr_card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
      rw [hi_eq, Finset.sum_singleton]
      have habs : |tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [tentRightPiece_nonneg l (I.hi i),
          tentRightPiece_le_one l (I.hi i), tentRightPiece_nonneg l (I.lo i),
          tentRightPiece_le_one l (I.lo i)]
      have hΛ1 : 1 ≤ Λ i := by rw [← hΛ0]; exact hΛ.monotone (Nat.zero_le i)
      rw [Real.norm_eq_abs]
      calc
        |tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)| ^ p / Λ i
            ≤ |tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)| ^ p :=
              div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hΛ1
        _ ≤ 1 ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
        _ = 1 := Real.one_rpow p
  have htot :
      (∑ i : Fin m, ‖tentRightPiece l (I.hi i) - tentRightPiece l (I.lo i)‖ ^ p / Λ i) ≤ 2 := by
    linarith [hsum_split, h_gt_bound, h_cr_bound]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ by have := (hΛ.pos i).le; positivity)
    htot (one_div_nonneg.mpr hp0.le)

private theorem eWatermanShibaVariation_tentJumpPiece_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p : ℝ} (hp : 1 < p) (nk : ℕ → ℕ) (l : ℕ) :
    eWatermanShibaVariation Λ p (tentJumpPiece nk l) ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [eWatermanShibaVariation_le_ofReal_iff (by positivity)]
  intro m I
  let c₁ : ℝ := (3 : ℝ) / 8
  let c₂ : ℝ := (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8
  let S₁ := Finset.univ.filter fun i : Fin m ↦ I.lo i ≤ c₁ ∧ c₁ < I.hi i
  let S₂ := Finset.univ.filter fun i : Fin m ↦ I.lo i ≤ c₂ ∧ c₂ < I.hi i
  have hS₁_card : S₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    rcases I.nonoverlapping hne with h1 | h2 <;> linarith [hi.1, hi.2, hj.1, hj.2]
  have hS₂_card : S₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    rcases I.nonoverlapping hne with h1 | h2 <;> linarith [hi.1, hi.2, hj.1, hj.2]
  have hzero_out : ∀ i ∉ S₁ ∪ S₂,
      ‖tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)‖ ^ p / Λ i = 0 := by
    intro i hi
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and_or, not_le, not_lt] at hi
    obtain ⟨h1, h2⟩ := hi
    dsimp only [c₁, c₂] at h1 h2
    have heq : tentJumpPiece nk l (I.hi i) = tentJumpPiece nk l (I.lo i) := by
      dsimp only [tentJumpPiece]
      by_cases hlo_in : (3 : ℝ) / 8 < I.lo i ∧ I.lo i ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8
      · have hhi_gt : (3 : ℝ) / 8 < I.hi i := lt_of_lt_of_le hlo_in.1 (I.le_hi i)
        have hhi_le : I.hi i ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 := by
          rcases h2 with h2' | h2'
          · linarith [hlo_in.2]
          · exact h2'
        have h_hi_cond : (3 : ℝ) / 8 < I.hi i ∧ I.hi i ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 :=
          ⟨hhi_gt, hhi_le⟩
        simp only [h_hi_cond, hlo_in]
      · have hhi_out : ¬ ((3 : ℝ) / 8 < I.hi i ∧ I.hi i ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) := by
          rintro ⟨hhi1, hhi2⟩
          rcases h1 with h1' | h1'
          · rcases h2 with h2' | h2'
            · linarith [I.le_hi i]
            · exact hlo_in ⟨h1', le_trans (I.le_hi i) h2'⟩
          · linarith
        simp only [hhi_out, hlo_in, ↓reduceIte]
    rw [heq, sub_self, norm_zero, Real.zero_rpow hp0.ne', zero_div]
  have hterm_le_one : ∀ i : Fin m,
      ‖tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)‖ ^ p / Λ i ≤ 1 := by
    intro i
    have habs : |tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)| ≤ 1 := by
      dsimp only [tentJumpPiece]
      split_ifs with h1 h2 h2
      · simp
      · simpa using abs_signSelector_le_one nk l
      · simpa using abs_signSelector_le_one nk l
      · norm_num
    have hΛ1 : 1 ≤ Λ i := by rw [← hΛ0]; exact hΛ.monotone (Nat.zero_le i)
    rw [Real.norm_eq_abs]
    calc
      |tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)| ^ p / Λ i
          ≤ |tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)| ^ p :=
            div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hΛ1
      _ ≤ 1 ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
      _ = 1 := Real.one_rpow p
  have htot :
      (∑ i : Fin m, ‖tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)‖ ^ p / Λ i) ≤ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) (fun i _ hi ↦ hzero_out i hi)]
    calc
      ∑ i ∈ S₁ ∪ S₂, ‖tentJumpPiece nk l (I.hi i) - tentJumpPiece nk l (I.lo i)‖ ^ p / Λ i
          ≤ ∑ _ ∈ S₁ ∪ S₂, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm_le_one i
      _ = ((S₁ ∪ S₂).card : ℝ) := by simp
      _ ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast Finset.card_union_le S₁ S₂
      _ ≤ 1 + 1 := by
            have h1 : (S₁.card : ℝ) ≤ 1 := by exact_mod_cast hS₁_card
            have h2 : (S₂.card : ℝ) ≤ 1 := by exact_mod_cast hS₂_card
            linarith
      _ = 2 := by norm_num
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ by have := (hΛ.pos i).le; positivity)
    htot (one_div_nonneg.mpr hp0.le)

theorem eWatermanShibaVariation_tentBasisFun_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p : ℝ} (hp : 1 < p) (nk : ℕ → ℕ) (l : ℕ) :
    eWatermanShibaVariation Λ p (tentBasisFun nk l) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (1 / p)) := by
  have hp1 : 1 ≤ p := hp.le
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := by positivity
  have hfun : tentBasisFun nk l =
      (tentLeftPiece l + tentRightPiece l) + tentJumpPiece nk l := by
    ext x
    dsimp only [tentBasisFun]
    simp only [Pi.add_apply]
  rw [hfun, show (3 : ℝ) * (2 : ℝ) ^ (1 / p) =
      ((2 : ℝ) ^ (1 / p) + (2 : ℝ) ^ (1 / p)) + (2 : ℝ) ^ (1 / p) by ring,
    ENNReal.ofReal_add (add_nonneg h2pos h2pos) h2pos, ENNReal.ofReal_add h2pos h2pos]
  refine le_trans (eWatermanShibaVariation_add_le hΛ.pos hp1 _ _) (add_le_add ?_ ?_)
  · refine le_trans (eWatermanShibaVariation_add_le hΛ.pos hp1 _ _) (add_le_add ?_ ?_)
    · exact eWatermanShibaVariation_tentLeftPiece_le hΛ hΛ0 hp l
    · exact eWatermanShibaVariation_tentRightPiece_le hΛ hΛ0 hp l
  · exact eWatermanShibaVariation_tentJumpPiece_le hΛ hΛ0 hp nk l

theorem tentBasisFun_zero (nk : ℕ → ℕ) (l : ℕ) : tentBasisFun nk l 0 = 0 := by
  dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
  have h1 : ¬ (seqPt (2 * l + 2) < 0 ∧ (0 : ℝ) ≤ seqPt (2 * l + 1)) :=
    fun h ↦ not_lt.mpr h.1.le (seqPt_pos _)
  have h2 : ¬ (seqPt (2 * l + 1) < 0 ∧ (0 : ℝ) < seqPt (2 * l)) :=
    fun h ↦ not_lt.mpr h.1.le (seqPt_pos _)
  have h3 : ¬ ((3 : ℝ) / 8 < 0 ∧ (0 : ℝ) ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) := by norm_num
  simp only [h1, h2, h3, ↓reduceIte, add_zero]

theorem tentBasisFun_eq_zero_of_not_mem_Icc (nk : ℕ → ℕ) (l : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : tentBasisFun nk l x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
  rcases hx with hlt | hgt
  · have h1 : ¬ (seqPt (2 * l + 2) < x ∧ x ≤ seqPt (2 * l + 1)) :=
      fun h ↦ by linarith [seqPt_pos (2 * l + 2)]
    have h2 : ¬ (seqPt (2 * l + 1) < x ∧ x < seqPt (2 * l)) :=
      fun h ↦ by linarith [seqPt_pos (2 * l + 1)]
    have h3 : ¬ ((3 : ℝ) / 8 < x ∧ x ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) := fun h ↦ by linarith
    simp only [h1, h2, h3, ↓reduceIte, add_zero]
  · have h1 : ¬ (seqPt (2 * l + 2) < x ∧ x ≤ seqPt (2 * l + 1)) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l + 1)]
    have h2 : ¬ (seqPt (2 * l + 1) < x ∧ x < seqPt (2 * l)) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l)]
    have h3 : ¬ ((3 : ℝ) / 8 < x ∧ x ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) := fun h ↦ by linarith
    simp only [h1, h2, h3, ↓reduceIte, add_zero]

/-- The element `f_l ∈ WatermanShibaSpace Λ p ℝ`. -/
def tentBasisElement {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (hΛ0 : Λ 0 = 1)
    {p : ℝ} (hp : 1 < p) (nk : ℕ → ℕ) (l : ℕ) :
    WatermanShibaSpace Λ p ℝ where
  toFun := tentBasisFun nk l
  eq_zero_of_not_mem _ hx := tentBasisFun_eq_zero_of_not_mem_Icc nk l hx
  eVariation_lt_top' := lt_of_le_of_lt
    (eWatermanShibaVariation_tentBasisFun_le hΛ hΛ0 hp nk l) ENNReal.ofReal_lt_top

theorem tentBasisElement_apply {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (hΛ0 : Λ 0 = 1)
    {p : ℝ} (hp : 1 < p) (nk : ℕ → ℕ) (l : ℕ) (x : ℝ) :
    tentBasisElement hΛ hΛ0 hp nk l x = tentBasisFun nk l x := by
  rw [← WatermanShibaSpace.toFun_apply]
  rfl

/-- Uniform norm bound `‖f_l‖_{Λ, p} ≤ 3 · 2^{1/p}` for all `l ∈ ℕ`. -/
theorem norm_tentBasisElement_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (hΛ0 : Λ 0 = 1)
    {p : ℝ} (hp : 1 < p) (nk : ℕ → ℕ) (l : ℕ) :
    ‖tentBasisElement hΛ hΛ0 hp nk l‖ ≤ 3 * (2 : ℝ) ^ (1 / p) := by
  rw [WatermanShibaSpace.norm_def, tentBasisElement_apply, tentBasisFun_zero,
    norm_zero, zero_add]
  have hvar := eWatermanShibaVariation_tentBasisFun_le hΛ hΛ0 hp nk l
  change eWatermanShibaVariation Λ p (tentBasisElement hΛ hΛ0 hp nk l) ≤ _ at hvar
  rw [← WatermanShibaSpace.ofReal_variation] at hvar
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvar

/-! ### Genuine-carrier counterexample to the intermediate `6^{1/p}` bound -/

/-- For `p = 3`, `Λ = (1)`, `n_k = k`, and `l = 1` (`p_{(n_k)}(1) = -1`), the single interval
`[r_3, 3/8 + 2^{-8}]` witnesses `V_{Λ, 3}(f_1) ≥ 2 > 6^{1/3}`. -/
theorem eWatermanShibaVariation_tentBasisFun_counterexample :
    ENNReal.ofReal ((6 : ℝ) ^ ((1 : ℝ) / 3)) <
      eWatermanShibaVariation (fun _ ↦ 1) 3 (tentBasisFun id 1) := by
  have h_mid : tentBasisFun id 1 (seqPt 3) = 1 := by
    dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
    have hlt1 : seqPt 4 < seqPt 3 := seqPt_strictAnti (by omega)
    have hnot2 : ¬ (seqPt 3 < seqPt 3 ∧ seqPt 3 < seqPt 2) := fun h ↦ lt_irrefl _ h.1
    have hnot3 : ¬ ((3 : ℝ) / 8 < seqPt 3 ∧ seqPt 3 ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths 3]
    simp only [hlt1, le_refl, and_self, ↓reduceIte, hnot2, hnot3, add_zero]
    exact div_self (sub_ne_zero.mpr hlt1.ne')
  have h_right : tentBasisFun id 1 ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) = -1 := by
    dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
    have hnot1 : ¬ (seqPt 4 < (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ∧
        (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ≤ seqPt 3) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths 3]
    have hnot2 : ¬ (seqPt 3 < (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ∧
        (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 < seqPt 2) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths 2]
    have hin3 : (3 : ℝ) / 8 < (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ∧
        (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 := by norm_num
    simp only [hnot1, hnot2, hin3, and_self, ↓reduceIte, zero_add]
    have hs1 : signSelector id (id 1) = (-1 : ℝ) ^ (1 : ℕ) :=
      signSelector_apply_of_strictMono strictMono_id 1
    simpa using hs1
  have hle : seqPt 3 ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 := by
    linarith [seqPt_lt_three_eighths 3]
  have hsingle := single_interval_le (Λ := fun _ ↦ (1 : ℝ)) (E := ℝ) (p := 3)
    zero_lt_one (by norm_num) (seqPt_pos 3).le hle (by norm_num) (tentBasisFun id 1)
  simp only [Real.one_rpow, div_one, Real.norm_eq_abs] at hsingle
  rw [h_right, h_mid] at hsingle
  have h2 : ENNReal.ofReal 2 ≤ eWatermanShibaVariation (fun _ ↦ 1) 3 (tentBasisFun id 1) := by
    have habs : |(-1 : ℝ) - 1| = 2 := by norm_num
    rwa [habs] at hsingle
  have h6 : (6 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
    have hpow : ((6 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) < (2 : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by norm_num), Real.rpow_one]
      norm_num
    by_contra hge
    push Not at hge
    have hmono := Real.rpow_le_rpow (by norm_num) hge (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h6) h2

/-! ### Pairing `L_{(n_k)}(f_{n_s})` along the extracted subsequence -/

theorem tentBasisFun_seqPt_eq_zero_of_ne (nk : ℕ → ℕ) {l j : ℕ} (hlj : l ≠ j) (m : ℕ)
    (hm : m = 2 * j ∨ m = 2 * j + 1 ∨ m = 2 * j + 2) :
    tentBasisFun nk l (seqPt m) = 0 := by
  dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
  have hnot3 : ¬ ((3 : ℝ) / 8 < seqPt m ∧ seqPt m ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) :=
    fun h ↦ by linarith [seqPt_lt_three_eighths m]
  simp only [hnot3, ↓reduceIte, add_zero]
  rcases Nat.lt_or_gt_of_ne hlj with hlt | hgt
  · have hm_ge : 2 * l + 2 ≤ m := by omega
    have hpt_le : seqPt m ≤ seqPt (2 * l + 2) := seqPt_strictAnti.antitone hm_ge
    have hpt_lt1 : seqPt m < seqPt (2 * l + 1) :=
      lt_of_le_of_lt hpt_le (seqPt_strictAnti (by omega))
    have hnot1 : ¬ (seqPt (2 * l + 2) < seqPt m ∧ seqPt m ≤ seqPt (2 * l + 1)) :=
      fun h ↦ not_lt.mpr hpt_le h.1
    have hnot2 : ¬ (seqPt (2 * l + 1) < seqPt m ∧ seqPt m < seqPt (2 * l)) :=
      fun h ↦ not_lt.mpr hpt_lt1.le h.1
    simp only [hnot1, hnot2, ↓reduceIte, add_zero]
  · have hm_le : m ≤ 2 * l := by omega
    have hpt_ge : seqPt (2 * l) ≤ seqPt m := seqPt_strictAnti.antitone hm_le
    have hpt_gt1 : seqPt (2 * l + 1) < seqPt m :=
      lt_of_lt_of_le (seqPt_strictAnti (by omega)) hpt_ge
    have hnot1 : ¬ (seqPt (2 * l + 2) < seqPt m ∧ seqPt m ≤ seqPt (2 * l + 1)) :=
      fun h ↦ not_lt.mpr h.2 hpt_gt1
    have hnot2 : ¬ (seqPt (2 * l + 1) < seqPt m ∧ seqPt m < seqPt (2 * l)) :=
      fun h ↦ not_lt.mpr hpt_ge h.2
    simp only [hnot1, hnot2, ↓reduceIte, add_zero]

theorem tentBasisFun_seqPt_self_zero (nk : ℕ → ℕ) (l : ℕ) :
    tentBasisFun nk l (seqPt (2 * l)) = 0 := by
  dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
  have hlt1 : seqPt (2 * l + 1) < seqPt (2 * l) := seqPt_strictAnti (by omega)
  have hnot1 : ¬ (seqPt (2 * l + 2) < seqPt (2 * l) ∧ seqPt (2 * l) ≤ seqPt (2 * l + 1)) :=
    fun h ↦ not_lt.mpr h.2 hlt1
  have hnot2 : ¬ (seqPt (2 * l + 1) < seqPt (2 * l) ∧ seqPt (2 * l) < seqPt (2 * l)) :=
    fun h ↦ lt_irrefl _ h.2
  have hnot3 : ¬ ((3 : ℝ) / 8 < seqPt (2 * l) ∧ seqPt (2 * l) ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) :=
    fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l)]
  simp only [hnot1, hnot2, hnot3, ↓reduceIte, add_zero]

theorem tentBasisFun_seqPt_self_one (nk : ℕ → ℕ) (l : ℕ) :
    tentBasisFun nk l (seqPt (2 * l + 1)) = 1 := by
  dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
  have hlt1 : seqPt (2 * l + 2) < seqPt (2 * l + 1) := seqPt_strictAnti (by omega)
  have hnot2 : ¬ (seqPt (2 * l + 1) < seqPt (2 * l + 1) ∧ seqPt (2 * l + 1) < seqPt (2 * l)) :=
    fun h ↦ lt_irrefl _ h.1
  have hnot3 : ¬ ((3 : ℝ) / 8 < seqPt (2 * l + 1) ∧
      seqPt (2 * l + 1) ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) :=
    fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l + 1)]
  simp only [hlt1, le_refl, and_self, ↓reduceIte, hnot2, hnot3, add_zero]
  exact div_self (sub_ne_zero.mpr hlt1.ne')

theorem tentBasisFun_seqPt_self_two (nk : ℕ → ℕ) (l : ℕ) :
    tentBasisFun nk l (seqPt (2 * l + 2)) = 0 := by
  dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
  have hlt1 : seqPt (2 * l + 2) < seqPt (2 * l + 1) := seqPt_strictAnti (by omega)
  have hnot1 : ¬ (seqPt (2 * l + 2) < seqPt (2 * l + 2) ∧
      seqPt (2 * l + 2) ≤ seqPt (2 * l + 1)) :=
    fun h ↦ lt_irrefl _ h.1
  have hnot2 : ¬ (seqPt (2 * l + 1) < seqPt (2 * l + 2) ∧ seqPt (2 * l + 2) < seqPt (2 * l)) :=
    fun h ↦ not_lt.mpr h.1.le hlt1
  have hnot3 : ¬ ((3 : ℝ) / 8 < seqPt (2 * l + 2) ∧
      seqPt (2 * l + 2) ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) :=
    fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l + 2)]
  simp only [hnot1, hnot2, hnot3, ↓reduceIte, add_zero]

theorem tentBasisFun_jump_diff (nk : ℕ → ℕ) (l : ℕ) :
    tentBasisFun nk l ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) - tentBasisFun nk l ((3 : ℝ) / 8) =
      signSelector nk l := by
  have h_hi : tentBasisFun nk l ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) = signSelector nk l := by
    dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
    have hnot1 : ¬ (seqPt (2 * l + 2) < (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ∧
        (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ≤ seqPt (2 * l + 1)) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l + 1)]
    have hnot2 : ¬ (seqPt (2 * l + 1) < (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ∧
        (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 < seqPt (2 * l)) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l)]
    have hin3 : (3 : ℝ) / 8 < (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ∧
        (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8 := by norm_num
    simp only [hnot1, hnot2, hin3, and_self, ↓reduceIte, zero_add]
  have h_lo : tentBasisFun nk l ((3 : ℝ) / 8) = 0 := by
    dsimp only [tentBasisFun, tentLeftPiece, tentRightPiece, tentJumpPiece]
    have hnot1 : ¬ (seqPt (2 * l + 2) < (3 : ℝ) / 8 ∧ (3 : ℝ) / 8 ≤ seqPt (2 * l + 1)) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l + 1)]
    have hnot2 : ¬ (seqPt (2 * l + 1) < (3 : ℝ) / 8 ∧ (3 : ℝ) / 8 < seqPt (2 * l)) :=
      fun h ↦ by linarith [seqPt_lt_three_eighths (2 * l)]
    have hnot3 : ¬ ((3 : ℝ) / 8 < (3 : ℝ) / 8 ∧ (3 : ℝ) / 8 ≤ (3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) :=
      fun h ↦ lt_irrefl _ h.1
    simp only [hnot1, hnot2, hnot3, ↓reduceIte, add_zero]
  rw [h_hi, h_lo, sub_zero]

/-- Exact evaluation formula for `L_{(n_k)}(f_{n_s})`. -/
theorem witnessFunctional_tentBasisElement_apply {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)]
    {nk : ℕ → ℕ} (hnk : StrictMono nk) (s : ℕ) :
    witnessFunctional hΛ hΛ0 hp hpq nk (tentBasisElement hΛ hΛ0 hp nk (nk s)) =
      (-1 : ℝ) ^ s * (1 + intervalCoeff Λ q (2 * nk s) + intervalCoeff Λ q (2 * nk s + 1)) := by
  rw [witnessFunctional_apply hΛ hΛ0 hp hpq nk]
  have h_first :
      (tentBasisElement hΛ hΛ0 hp nk (nk s)) ((3 : ℝ) / 8 + (2 : ℝ)⁻¹ ^ 8) -
        (tentBasisElement hΛ hΛ0 hp nk (nk s)) ((3 : ℝ) / 8) = signSelector nk (nk s) := by
    rw [tentBasisElement_apply, tentBasisElement_apply, tentBasisFun_jump_diff]
  rw [h_first]
  have hsum :
      (∑' j : ℕ, blockTerm Λ q nk (tentBasisElement hΛ hΛ0 hp nk (nk s)) j) =
        blockTerm Λ q nk (tentBasisElement hΛ hΛ0 hp nk (nk s)) (nk s) := by
    refine tsum_eq_single (nk s) fun j hj ↦ ?_
    dsimp only [blockTerm]
    simp only [tentBasisElement_apply]
    rw [tentBasisFun_seqPt_eq_zero_of_ne nk hj.symm (2 * j) (Or.inl rfl),
      tentBasisFun_seqPt_eq_zero_of_ne nk hj.symm (2 * j + 1) (Or.inr (Or.inl rfl)),
      tentBasisFun_seqPt_eq_zero_of_ne nk hj.symm (2 * j + 2) (Or.inr (Or.inr rfl))]
    ring
  rw [hsum]
  dsimp only [blockTerm]
  simp only [tentBasisElement_apply]
  rw [tentBasisFun_seqPt_self_zero, tentBasisFun_seqPt_self_one, tentBasisFun_seqPt_self_two,
    signSelector_apply_of_strictMono hnk s]
  ring

theorem witnessFunctional_tentBasisElement_even_gt_one {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)]
    {nk : ℕ → ℕ} (hnk : StrictMono nk) {s : ℕ} (hs : Even s) :
    1 < witnessFunctional hΛ hΛ0 hp hpq nk (tentBasisElement hΛ hΛ0 hp nk (nk s)) := by
  rw [witnessFunctional_tentBasisElement_apply hΛ hΛ0 hp hpq hnk s, hs.neg_one_pow, one_mul]
  linarith [intervalCoeff_pos hΛ q (2 * nk s), intervalCoeff_pos hΛ q (2 * nk s + 1)]

theorem witnessFunctional_tentBasisElement_odd_lt_neg_one {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    (hΛ0 : Λ 0 = 1) {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)]
    {nk : ℕ → ℕ} (hnk : StrictMono nk) {s : ℕ} (hs : Odd s) :
    witnessFunctional hΛ hΛ0 hp hpq nk (tentBasisElement hΛ hΛ0 hp nk (nk s)) < -1 := by
  rw [witnessFunctional_tentBasisElement_apply hΛ hΛ0 hp hpq hnk s, hs.neg_one_pow]
  linarith [intervalCoeff_pos hΛ q (2 * nk s), intervalCoeff_pos hΛ q (2 * nk s + 1)]

end Papers.arxiv_2504_19781
