module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2507_18612.Algorithm
public import Papers.arxiv_2507_18612.Defs
public import Papers.arxiv_2507_18612.HashFamilies
public import Papers.arxiv_2507_18612.Ladder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Iteration Accuracy Analysis for `ℋ_xor`, `ℋ_shift`, and `ℋ_prime`

This module combines the real-valued Cantelli, shifted-Markov, and ladder-inclusion bounds from
`Papers.arxiv_2507_18612.Ladder` with a self-contained, kernel-verified rational
interval-arithmetic certificate (`by decide`, zero `native_decide`, standard Lean axioms) to prove
the single-iteration failure probability bounds for all three pairwise-independent hash families:

* `ℋ_xor`: failure probability `≤ 9 / 25 = 0.36`, justifying `iters = ⌈17 log₂(3/δ)⌉` in
  Algorithm 3 (`main.tex:469`).
* `ℋ_shift`: failure probability `≤ 189 / 500 = 0.378`, justifying `iters = ⌈23 log₂(3/δ)⌉` in
  Algorithm 3 (`main.tex:471`).
* `ℋ_prime`: failure probability `≤ 189 / 500 = 0.378`, justifying `iters = ⌈23 log₂(3/δ)⌉` in
  Algorithm 3 (`main.tex:471`).

## Main results

* `Papers.arxiv_2507_18612.singleIter_fail_prob_xor`: single-iteration failure probability
  `≤ 9 / 25` for `ℋ_xor`.
* `Papers.arxiv_2507_18612.singleIter_fail_prob_shift`: single-iteration failure probability
  `≤ 189 / 500` for `ℋ_shift`.
* `Papers.arxiv_2507_18612.singleIter_fail_prob_prime`: single-iteration failure probability
  `≤ 189 / 500` for `ℋ_prime`.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset
open scoped BigOperators

section SingleIterCertificates

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Kernel-Reducible Rational Arithmetic (`Frac`) -/

/-- Kernel-reducible reduced rational `n / (d1 + 1)` used exclusively inside the private
interval-arithmetic verifier so `by decide` reduces completely under Lean `v4.36.0`'s module
system without `native_decide`. -/
private structure Frac where
  n : ℤ
  d1 : ℕ
  deriving DecidableEq

private def Frac.den (x : Frac) : ℕ := x.d1 + 1

private theorem Frac.den_pos (x : Frac) : 0 < x.den := Nat.succ_pos _

private noncomputable def Frac.toReal (x : Frac) : ℝ := (x.n : ℝ) / (x.den : ℝ)

private def Frac.mkQ (n : ℤ) (d : ℕ) : Frac :=
  if d = 0 then ⟨0, 0⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : ℤ), d / g - 1⟩

private def q (n : ℤ) (d : ℕ) : Frac := Frac.mkQ n d

private def Frac.add (a b : Frac) : Frac :=
  Frac.mkQ (a.n * b.den + b.n * a.den) (a.den * b.den)

private def Frac.sub (a b : Frac) : Frac :=
  Frac.mkQ (a.n * b.den - b.n * a.den) (a.den * b.den)

private def Frac.mul (a b : Frac) : Frac :=
  Frac.mkQ (a.n * b.n) (a.den * b.den)

private def Frac.div (a b : Frac) : Frac :=
  if b.n = 0 then ⟨0, 0⟩
  else if 0 < b.n then Frac.mkQ (a.n * b.den) (a.den * b.n.natAbs)
  else Frac.mkQ (-(a.n * b.den)) (a.den * b.n.natAbs)

private def Frac.pow (a : Frac) : ℕ → Frac
  | 0 => ⟨1, 0⟩
  | k + 1 => (a.pow k).mul a

private def Frac.le (a b : Frac) : Bool := decide (a.n * b.den ≤ b.n * a.den)

private def Frac.lt (a b : Frac) : Bool := decide (a.n * b.den < b.n * a.den)

private def Frac.min (a b : Frac) : Frac := if a.le b then a else b

private def Frac.sumList (l : List Frac) : Frac := l.foldr Frac.add ⟨0, 0⟩

private theorem Frac.toReal_mkQ (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (Frac.mkQ n d).toReal = (n : ℝ) / (d : ℝ) := by
  simp only [Frac.mkQ, Nat.ne_of_gt hd, ↓reduceIte, Frac.toReal, Frac.den]
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hgn : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos
  rw [Nat.sub_add_cancel hdg_pos]
  have hm_n : n / (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hgn
  have hm_d : (d / g) * g = d := Nat.div_mul_cancel hgd
  have hm_nR : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hm_n
  have hm_dR : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hm_d
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdgR : ((d / g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdg_pos.ne'
  rw [div_eq_div_iff hdgR hdR]
  calc ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ)
      = ((n / (g : ℤ) : ℤ) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hm_dR]
    _ = (((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
    _ = (n : ℝ) * ((d / g : ℕ) : ℝ) := by rw [hm_nR]

private theorem Frac.toReal_zero : (⟨0, 0⟩ : Frac).toReal = 0 := by
  simp [Frac.toReal, Frac.den]

private theorem Frac.toReal_one : (⟨1, 0⟩ : Frac).toReal = 1 := by
  simp [Frac.toReal, Frac.den]

private theorem Frac.toReal_neg_one : (⟨-1, 0⟩ : Frac).toReal = -1 := by
  simp [Frac.toReal, Frac.den]

private theorem Frac.toReal_add (a b : Frac) : (a.add b).toReal = a.toReal + b.toReal := by
  unfold Frac.add
  rw [Frac.toReal_mkQ _ (Nat.mul_pos a.den_pos b.den_pos)]
  have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hb : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
  simp only [Frac.toReal, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [ha, hb]

private theorem Frac.toReal_sub (a b : Frac) : (a.sub b).toReal = a.toReal - b.toReal := by
  unfold Frac.sub
  rw [Frac.toReal_mkQ _ (Nat.mul_pos a.den_pos b.den_pos)]
  have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hb : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
  simp only [Frac.toReal, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [ha, hb]

private theorem Frac.toReal_mul (a b : Frac) : (a.mul b).toReal = a.toReal * b.toReal := by
  unfold Frac.mul
  rw [Frac.toReal_mkQ _ (Nat.mul_pos a.den_pos b.den_pos)]
  have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hb : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
  simp only [Frac.toReal, Int.cast_mul, Nat.cast_mul]
  field_simp [ha, hb]

private theorem Frac.toReal_div (a b : Frac) : (a.div b).toReal = a.toReal / b.toReal := by
  unfold Frac.div
  by_cases h0 : b.n = 0
  · simp [h0, Frac.toReal, Frac.den]
  · simp only [h0, ↓reduceIte]
    have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
    have hb : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
    have hbn : (b.n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
    have hpos : 0 < a.den * b.n.natAbs := Nat.mul_pos a.den_pos (Int.natAbs_pos.mpr h0)
    by_cases hp : 0 < b.n
    · simp only [hp, ↓reduceIte]
      rw [Frac.toReal_mkQ _ hpos]
      have hnat : ((b.n.natAbs : ℕ) : ℝ) = (b.n : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le]
      simp only [Frac.toReal, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnat]
      field_simp [ha, hb, hbn]
    · simp only [hp, ↓reduceIte]
      rw [Frac.toReal_mkQ _ hpos]
      have hneg : b.n ≤ 0 := by omega
      have hnat : ((b.n.natAbs : ℕ) : ℝ) = -(b.n : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
      simp only [Frac.toReal, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnat]
      field_simp [ha, hb, hbn]

private theorem Frac.toReal_pow (a : Frac) (k : ℕ) : (a.pow k).toReal = a.toReal ^ k := by
  induction k with
  | zero => simp [Frac.pow, Frac.toReal_one]
  | succ k ih => simp [Frac.pow, Frac.toReal_mul, ih, pow_succ]

private theorem Frac.le_iff_toReal (a b : Frac) : a.le b = true ↔ a.toReal ≤ b.toReal := by
  simp only [Frac.le, decide_eq_true_eq, Frac.toReal]
  have ha : (0 : ℝ) < a.den := Nat.cast_pos.mpr a.den_pos
  have hb : (0 : ℝ) < b.den := Nat.cast_pos.mpr b.den_pos
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

private theorem Frac.lt_iff_toReal (a b : Frac) : a.lt b = true ↔ a.toReal < b.toReal := by
  simp only [Frac.lt, decide_eq_true_eq, Frac.toReal]
  have ha : (0 : ℝ) < a.den := Nat.cast_pos.mpr a.den_pos
  have hb : (0 : ℝ) < b.den := Nat.cast_pos.mpr b.den_pos
  rw [div_lt_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

private theorem Frac.toReal_min (a b : Frac) : (a.min b).toReal = Min.min a.toReal b.toReal := by
  unfold Frac.min
  by_cases h : a.le b = true
  · simp only [h, ↓reduceIte]
    exact (min_eq_left ((Frac.le_iff_toReal a b).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := lt_of_not_ge (fun hle => h ((Frac.le_iff_toReal a b).mpr hle))
    exact (min_eq_right hgt.le).symm

private theorem Frac.toReal_sumList (l : List Frac) :
    (Frac.sumList l).toReal = (l.map Frac.toReal).sum := by
  induction l with
  | nil => simp [Frac.sumList, Frac.toReal_zero]
  | cons a rest ih =>
    change (a.add (Frac.sumList rest)).toReal = _
    rw [Frac.toReal_add, ih]
    rfl

private theorem list_sumList_range_toReal {k : ℕ} (f : ℕ → Frac) :
    (Frac.sumList ((List.range k).map f)).toReal = ∑ j ∈ Finset.range k, (f j).toReal := by
  rw [Frac.toReal_sumList]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]

/-! ### Computable Rational Interval-Arithmetic Verifier -/

private def c984 : Frac := Frac.mkQ 984 100
private def f0 : Frac := ⟨0, 0⟩
private def f1 : Frac := ⟨1, 0⟩

private theorem c984_toReal : c984.toReal = (984 / 100 : ℝ) := by
  unfold c984
  rw [Frac.toReal_mkQ 984 (by decide)]
  norm_num

/-- Computable rational bound for `p_T(r, tHi)` (`Pr[X < thresh]`), valid for `t ≤ tHi`,
`r ≥ rLo ≥ 1`. -/
private def pTQ (r tHi : Frac) : Frac :=
  let g := (((r.sub f1).div tHi).sub f1).sub (tHi.div c984)
  if g.le f0 then f1 else r.div (r.add (c984.mul (g.mul g)))

/-- Computable rational gap lower bound for `Pr[X ≥ thresh]` on `t ∈ (tLo, tHi]`. -/
private def gapNotTQ (r tLo tHi : Frac) : Frac :=
  if r.le f1 then ((f1.sub r).div tHi).add f1
  else if tLo.le f0 then ⟨-1, 0⟩ else f1.sub ((r.sub f1).div tLo)

/-- Computable rational bound for `p_notT(r, tLo, tHi)` (`Pr[X ≥ thresh]`). -/
private def pNotTQ (r tLo tHi : Frac) : Frac :=
  let g := gapNotTQ r tLo tHi
  if g.le f0 then f1 else r.div (r.add (c984.mul (g.mul g)))

/-- Computable rational bound for `Pr[T ∧ (L ∨ U)]` at levels with `r ≥ 1`. -/
private def pTLUQ (r tHi : Frac) : Frac :=
  (pTQ r tHi).min (f1.div (f1.add (c984.mul r)))

/-- Computable rational bound for `Pr[L ∨ U ∨ ¬T]` using shifted Markov with shift `u`. -/
private def pMergeUQ (rl rh tLo tHi u : Frac) : Frac :=
  let gLo := gapNotTQ rh tLo tHi
  if gLo.le f0 then f1
  else
    let R := (rl.add u).min (((rl.div (f1.sub tLo)).sub u).min (gLo.sub u))
    if R.le f0 then f1 else f1.min (((rh.div c984).add (u.mul u)).div (R.mul R))

/-- Sub-level divisor list `[p_0, p_1, ..., p_{k-1}]` for each hash family. -/
private def subDivQ (fam : HashFamilyKind) (j : ℕ) : Frac :=
  match fam with
  | .xor => ⟨2, 0⟩
  | .shift => match j with | 0 => ⟨2, 0⟩ | 1 => ⟨4, 0⟩ | 2 => ⟨8, 0⟩ | _ => ⟨16, 0⟩
  | .prime => match j with
    | 0 => ⟨2, 0⟩ | 1 => ⟨3, 0⟩ | 2 => ⟨5, 0⟩ | 3 => ⟨11, 0⟩ | _ => ⟨17, 0⟩

/-- Outer step factor `P`. -/
private def outerDivQ (fam : HashFamilyKind) : Frac :=
  match fam with
  | .xor => ⟨2, 0⟩
  | .shift => ⟨16, 0⟩
  | .prime => ⟨17, 0⟩

/-- Previous divisor ratio `p_{j-1} / p_j` (with `p_{-1} = 1`), giving the lower endpoint of
`r*` for sub-index `j`. -/
private def subPrevRatioQ (fam : HashFamilyKind) (j : ℕ) : Frac :=
  if j = 0 then f1.div (subDivQ fam 0)
  else (subDivQ fam (j - 1)).div (subDivQ fam j)

private theorem subDivQ_toReal_eq (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) :
    (subDivQ fam j.val).toReal = (hashRangeCard fam (subEll fam j) : ℝ) := by
  cases fam with
  | xor =>
    fin_cases j
    simp [subDivQ, Frac.toReal, Frac.den, hashRangeCard_subEll_xor]
  | shift =>
    fin_cases j <;> simp [subDivQ, Frac.toReal, Frac.den, hashRangeCard_subEll_shift]
  | prime =>
    fin_cases j <;>
      simp [subDivQ, Frac.toReal, Frac.den, hashRangeCard_subEll_prime, smallestPrimeGtPow_zero,
        smallestPrimeGtPow_one, smallestPrimeGtPow_two, smallestPrimeGtPow_three,
        smallestPrimeGtPow_four]

private theorem outerDivQ_toReal_eq (fam : HashFamilyKind) :
    (outerDivQ fam).toReal = (outerRangeCard fam : ℝ) := by
  cases fam with
  | xor => simp [outerDivQ, Frac.toReal, Frac.den, outerRangeCard_xor]
  | shift => simp [outerDivQ, Frac.toReal, Frac.den, outerRangeCard_shift]
  | prime => simp [outerDivQ, Frac.toReal, Frac.den, outerRangeCard_prime]

private theorem subPrevRatioQ_toReal_eq (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) :
    (subPrevRatioQ fam j.val).toReal =
      if j.val = 0 then
        (1 : ℝ) / hashRangeCard fam (subEll fam j)
      else
        (hashRangeCard fam (subEll fam ⟨j.val - 1, by omega⟩) : ℝ) /
          hashRangeCard fam (subEll fam j) := by
  by_cases hj : j.val = 0
  · simp only [subPrevRatioQ, hj, ↓reduceIte, Frac.toReal_div, f1, Frac.toReal_one]
    rw [← subDivQ_toReal_eq fam j, hj]
  · simp only [subPrevRatioQ, hj, ↓reduceIte, Frac.toReal_div]
    let jp : Fin (numSubLevels fam) := ⟨j.val - 1, by omega⟩
    rw [← subDivQ_toReal_eq fam jp, ← subDivQ_toReal_eq fam j]

private theorem subDivQ_toReal_pos (fam : HashFamilyKind) (j : ℕ) :
    0 < (subDivQ fam j).toReal := by
  cases fam with
  | xor => simp [subDivQ, Frac.toReal, Frac.den]
  | shift => rcases j with _ | _ | _ | _ <;> simp [subDivQ, Frac.toReal, Frac.den]
  | prime => rcases j with _ | _ | _ | _ | _ <;> simp [subDivQ, Frac.toReal, Frac.den]

private theorem outerDivQ_toReal_ge_two (fam : HashFamilyKind) :
    2 ≤ (outerDivQ fam).toReal := by
  cases fam <;> simp [outerDivQ, Frac.toReal, Frac.den] <;> norm_num

private theorem subDivQ_toReal_ge_two (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) :
    2 ≤ (subDivQ fam j.val).toReal := by
  cases fam with
  | xor => fin_cases j; simp only [subDivQ, Frac.toReal, Frac.den]; norm_num
  | shift => fin_cases j <;> (simp only [subDivQ, Frac.toReal, Frac.den]; norm_num)
  | prime => fin_cases j <;> (simp only [subDivQ, Frac.toReal, Frac.den]; norm_num)

private theorem subDivQ_toReal_le_outer (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) :
    (subDivQ fam j.val).toReal ≤ (outerDivQ fam).toReal := by
  cases fam with
  | xor => fin_cases j; simp only [subDivQ, outerDivQ, Frac.toReal, Frac.den]; norm_num
  | shift => fin_cases j <;> (simp only [subDivQ, outerDivQ, Frac.toReal, Frac.den]; norm_num)
  | prime => fin_cases j <;> (simp only [subDivQ, outerDivQ, Frac.toReal, Frac.den]; norm_num)

private theorem subDivQ_toReal_mono (fam : HashFamilyKind) {j₁ j₂ : Fin (numSubLevels fam)}
    (h : j₁.val ≤ j₂.val) : (subDivQ fam j₁.val).toReal ≤ (subDivQ fam j₂.val).toReal := by
  cases fam with
  | xor => fin_cases j₁; fin_cases j₂; simp [subDivQ, Frac.toReal, Frac.den]
  | shift =>
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp_all [subDivQ, Frac.toReal, Frac.den] <;> norm_num
  | prime =>
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp_all [subDivQ, Frac.toReal, Frac.den] <;> norm_num

private theorem subPrevRatioQ_toReal_lt_one (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) :
    (subPrevRatioQ fam j.val).toReal < 1 := by
  rw [← Frac.toReal_one, ← Frac.lt_iff_toReal]
  cases fam <;> fin_cases j <;> decide

/-- A single rational verification box for the single-iteration failure probability bound. -/
private structure RatBox where
  jStar : ℕ
  tLo : Frac
  tHi : Frac
  rl : Frac
  rh : Frac
  isPrev : Bool
  d : ℕ
  u : Frac

/-- Total rational upper bound of the merged ladder union bound for a single `RatBox`. -/
private def evalBoxQ (fam : HashFamilyKind) (jM d : ℕ) (tLo tHi rl rh u : Frac) : Frac :=
  let k := numSubLevels fam
  let P := outerDivQ fam
  let pm := subDivQ fam jM
  let termLo := pTQ ((rl.mul pm).mul (P.pow (d - 1))) tHi
  let termShift := Frac.sumList ((List.range (d - 1)).map fun s =>
    Frac.sumList ((List.range k).map fun j =>
      pTLUQ ((rl.mul (pm.div (subDivQ fam j))).mul (P.pow (s + 1))) tHi))
  let termBefore := Frac.sumList ((List.range jM).map fun j =>
    pTLUQ (rl.mul (pm.div (subDivQ fam j))) tHi)
  let termMerge := pMergeUQ rl rh tLo tHi u
  let termAfter := Frac.sumList ((List.range (k - (jM + 1))).map fun offset =>
    pNotTQ (rh.mul (pm.div (subDivQ fam (jM + 1 + offset)))) tLo tHi)
  (((termLo.add termShift).add termBefore).add termMerge).add termAfter

/-- Effective merge sub-index `jM` and rescaled mean bounds `(rl', rh')` when shifting to the
previous ladder level (`isPrev = true`) or merging at `(b*, j*)` (`isPrev = false`). -/
private def boxEffective (fam : HashFamilyKind) (b : RatBox) : ℕ × Frac × Frac :=
  if b.isPrev then
    if b.jStar = 0 then
      let s := subDivQ fam 0
      (numSubLevels fam - 1, b.rl.mul s, b.rh.mul s)
    else
      let s := (subDivQ fam b.jStar).div (subDivQ fam (b.jStar - 1))
      (b.jStar - 1, b.rl.mul s, b.rh.mul s)
  else
    (b.jStar, b.rl, b.rh)

/-- Soundness predicate checked for each individual `RatBox` against `target`. -/
private def checkBoxQ (fam : HashFamilyKind) (target : Frac) (b : RatBox) : Bool :=
  let (jM, rl', rh') := boxEffective fam b
  f0.le b.tLo && b.tLo.lt b.tHi && b.tHi.le f1 &&
  f0.lt b.rl && (subPrevRatioQ fam b.jStar).le b.rl &&
  b.rl.le b.rh && b.rh.le f1 &&
  decide (b.jStar < numSubLevels fam) && decide (1 ≤ b.d) &&
  b.tLo.lt f1 &&
  (if b.isPrev then rh'.lt (f1.add b.tLo) else true) &&
  (evalBoxQ fam jM b.d b.tLo b.tHi rl' rh' b.u).le target

/-- Checks that a list of boxes forms a contiguous cover of `[cur, 1]` for a fixed `(jStar, tLo,
tHi)`. -/
private def checkRChain (cur : Frac) (jStar : ℕ) (tLo tHi : Frac) : List RatBox → Bool
  | [] => f1.le cur
  | b :: rest =>
      decide (b.jStar = jStar) && decide (b.tLo = tLo) && decide (b.tHi = tHi) &&
      b.rl.le cur && checkRChain b.rh jStar tLo tHi rest

/-- Checks that every sub-index `j < numSubLevels fam` is covered across all `t`-segments. -/
private def checkTSeg (fam : HashFamilyKind) (boxes : List RatBox) : Frac → List Frac → Bool
  | prev, [] => decide (prev = f1)
  | prev, nxt :: more =>
      prev.lt nxt &&
      (List.range (numSubLevels fam)).all (fun j =>
        checkRChain (subPrevRatioQ fam j) j prev nxt
          (boxes.filter fun b =>
            decide (b.jStar = j) && decide (b.tLo = prev) && decide (b.tHi = nxt))) &&
      checkTSeg fam boxes nxt more

/-- Full cover-and-bound checker for a hash family `fam`. -/
private def checkCoverQ (fam : HashFamilyKind) (target : Frac) (tSplits : List Frac)
    (boxes : List RatBox) : Bool :=
  boxes.all (checkBoxQ fam target) &&
  match tSplits with
  | [] => false
  | t0 :: ts => decide (t0 = f0) && checkTSeg fam boxes t0 ts

/-! ### Bridging `Frac` Rational Bounds to Real-Valued Ladder Bounds -/

private theorem gapNotTQ_toReal (r tLo tHi : Frac) :
    (gapNotTQ r tLo tHi).toReal =
      if r.toReal ≤ 1 then (1 - r.toReal) / tHi.toReal + 1
      else if tLo.toReal ≤ 0 then -1
      else 1 - (r.toReal - 1) / tLo.toReal := by
  unfold gapNotTQ
  by_cases h1 : r.le f1 = true
  · have h1R : r.toReal ≤ 1 := by
      simpa [f1, Frac.toReal_one] using (Frac.le_iff_toReal r f1).mp h1
    simp only [h1, h1R, ↓reduceIte]
    simp only [Frac.toReal_add, Frac.toReal_div, Frac.toReal_sub, f1, Frac.toReal_one]
  · have h1R : ¬ r.toReal ≤ 1 := fun hc =>
      h1 ((Frac.le_iff_toReal r f1).mpr (by simpa [f1, Frac.toReal_one] using hc))
    by_cases h2 : tLo.le f0 = true
    · have h2R : tLo.toReal ≤ 0 := by
        simpa [f0, Frac.toReal_zero] using (Frac.le_iff_toReal tLo f0).mp h2
      simp only [h1, h2, h1R, h2R, Bool.false_eq_true, ↓reduceIte, Frac.toReal_neg_one]
    · have h2R : ¬ tLo.toReal ≤ 0 := fun hc =>
        h2 ((Frac.le_iff_toReal tLo f0).mpr (by simpa [f0, Frac.toReal_zero] using hc))
      simp only [h1, h2, h1R, h2R, Bool.false_eq_true, ↓reduceIte]
      simp only [Frac.toReal_sub, Frac.toReal_div, f1, Frac.toReal_one]

private theorem dens_le_one_real {α : Type*} [Fintype α] (s : Finset α) :
    (dens s : ℝ) ≤ 1 := by
  have h : (dens s : ℝ) ≤ ((1 : ℚ≥0) : ℝ) := NNRat.cast_le.mpr Finset.dens_le_one
  exact h.trans_eq (by simp)

private theorem dens_small_bound {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rLo tHi : Frac} (htHi_pos : 0 < tHi.toReal) (ht_le : ε / (1 + ε) ≤ tHi.toReal)
    (hr_ge : rLo.toReal ≤ ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε)
    (hrLo_ge1 : 1 ≤ rLo.toReal) :
    (dens {seed : IterSeed w fam mMax | levelCellCard F seed i j < pactThreshNat ε} : ℝ) ≤
      (pTQ rLo tHi).toReal := by
  classical
  unfold pTQ
  set gF : Frac := (((rLo.sub f1).div tHi).sub f1).sub (tHi.div c984)
  have hgF_eq : gF.toReal = (rLo.toReal - 1) / tHi.toReal - 1 - tHi.toReal / (984 / 100) := by
    simp only [gF, Frac.toReal_sub, Frac.toReal_div, f1, Frac.toReal_one, c984_toReal]
  by_cases hg : gF.le f0 = true
  · simp only [hg, ↓reduceIte, f1, Frac.toReal_one]
    exact dens_le_one_real _
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hgR : 0 < (rLo.toReal - 1) / tHi.toReal - 1 - tHi.toReal / (984 / 100) := by
      rw [← hgF_eq]
      exact lt_of_not_ge fun hle =>
        hg ((Frac.le_iff_toReal gF f0).mpr (by simpa [f0, Frac.toReal_zero] using hle))
    have h := dens_small_bound_real F hε hi1 him j htHi_pos ht_le hr_ge hrLo_ge1 hgR
    refine h.trans_eq ?_
    simp only [Frac.toReal_div, Frac.toReal_add, Frac.toReal_mul, c984_toReal, hgF_eq]
    ring

private theorem dens_not_small_bound {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rHi tLo tHi : Frac} (ht_lo : tLo.toReal ≤ ε / (1 + ε)) (ht_hi : ε / (1 + ε) ≤ tHi.toReal)
    (hr_le : ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε ≤ rHi.toReal) :
    (dens {seed : IterSeed w fam mMax | ¬ levelCellCard F seed i j < pactThreshNat ε} : ℝ) ≤
      (pNotTQ rHi tLo tHi).toReal := by
  classical
  unfold pNotTQ
  set gF : Frac := gapNotTQ rHi tLo tHi
  by_cases hg : gF.le f0 = true
  · simp only [hg, ↓reduceIte, f1, Frac.toReal_one]
    exact dens_le_one_real _
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hgR : 0 < gF.toReal := lt_of_not_ge fun hle =>
      hg ((Frac.le_iff_toReal gF f0).mpr (by simpa [f0, Frac.toReal_zero] using hle))
    have h := dens_not_small_bound_real F hε hi1 him j ht_lo ht_hi hr_le hgR
      (gapNotTQ_toReal rHi tLo tHi)
    refine h.trans_eq ?_
    simp only [Frac.toReal_div, Frac.toReal_add, Frac.toReal_mul, c984_toReal]
    ring

private theorem dens_small_and_badEst_bound {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rLo tHi : Frac} (htHi_pos : 0 < tHi.toReal) (ht_le : ε / (1 + ε) ≤ tHi.toReal)
    (hr_ge : rLo.toReal ≤ ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε)
    (hrLo_ge1 : 1 ≤ rLo.toReal) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam mMax)).toOuterMeasure
      {seed : IterSeed w fam mMax |
        levelCellCard F seed i j < pactThreshNat ε ∧
        ¬ IsApproxCount F.projectedCount ε
          ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ)}).toReal ≤
      (pTLUQ rLo tHi).toReal := by
  classical
  have h1 : ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam mMax)).toOuterMeasure
      {seed : IterSeed w fam mMax |
        levelCellCard F seed i j < pactThreshNat ε ∧
        ¬ IsApproxCount F.projectedCount ε
          ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ)}).toReal ≤
      (pTQ rLo tHi).toReal := by
    rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
    have hsub : (univ.filter fun seed : IterSeed w fam mMax =>
        levelCellCard F seed i j < pactThreshNat ε ∧
        ¬ IsApproxCount F.projectedCount ε
          ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ)) ⊆
        (univ.filter fun seed : IterSeed w fam mMax =>
          levelCellCard F seed i j < pactThreshNat ε) :=
      fun s hs => by simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.1
    have hd := NNRat.cast_le (K := ℝ).mpr (Finset.dens_le_dens hsub)
    exact hd.trans (dens_small_bound F hε hi1 him j htHi_pos ht_le hr_ge hrLo_ge1)
  have h2 := dens_small_and_badEst_bound_real F hε hi1 him j hr_ge hrLo_ge1
  unfold pTLUQ
  rw [Frac.toReal_min, Frac.toReal_div, Frac.toReal_add, Frac.toReal_mul, f1, Frac.toReal_one,
    c984_toReal]
  exact le_min h1 h2

private theorem dens_merge_bound {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rl rh tLo tHi u : Frac} (htLo_lt1 : tLo.toReal < 1)
    (ht_lo : tLo.toReal ≤ ε / (1 + ε)) (ht_hi : ε / (1 + ε) ≤ tHi.toReal)
    (hr_lo : rl.toReal ≤ ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε)
    (hr_hi : ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε ≤ rh.toReal) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam mMax)).toOuterMeasure
      {seed : IterSeed w fam mMax |
        ¬ IsApproxCount F.projectedCount ε
            ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) ∨
          ¬ levelCellCard F seed i j < pactThreshNat ε}).toReal ≤
      (pMergeUQ rl rh tLo tHi u).toReal := by
  classical
  unfold pMergeUQ
  set gLo : Frac := gapNotTQ rh tLo tHi
  by_cases hg : gLo.le f0 = true
  · simp only [hg, ↓reduceIte, f1, Frac.toReal_one]
    rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
    exact dens_le_one_real _
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    set R : Frac := (rl.add u).min (((rl.div (f1.sub tLo)).sub u).min (gLo.sub u))
    by_cases hR : R.le f0 = true
    · simp only [hR, ↓reduceIte, f1, Frac.toReal_one]
      rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
      exact dens_le_one_real _
    · simp only [hR, Bool.false_eq_true, ↓reduceIte]
      simp only [Frac.toReal_min, f1, Frac.toReal_one]
      refine le_min (by
        rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]; exact dens_le_one_real _) ?_
      have hgPos : 0 < gLo.toReal := lt_of_not_ge fun hle =>
        hg ((Frac.le_iff_toReal gLo f0).mpr (by simpa [f0, Frac.toReal_zero] using hle))
      have hRPos : 0 < R.toReal := lt_of_not_ge fun hle =>
        hR ((Frac.le_iff_toReal R f0).mpr (by simpa [f0, Frac.toReal_zero] using hle))
      have hR_eq : R.toReal = min (rl.toReal + u.toReal)
          (min (rl.toReal / (1 - tLo.toReal) - u.toReal) (gLo.toReal - u.toReal)) := by
        simp only [R, Frac.toReal_min, Frac.toReal_add, Frac.toReal_sub, Frac.toReal_div, f1,
          Frac.toReal_one]
      have hR_le_A : R.toReal ≤ rl.toReal + u.toReal := by rw [hR_eq]; exact min_le_left _ _
      have hR_le_U : R.toReal ≤ rl.toReal / (1 - tLo.toReal) - u.toReal := by
        rw [hR_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
      have hR_le_T : R.toReal ≤ gLo.toReal - u.toReal := by
        rw [hR_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
      have h := dens_merge_bound_real F hε hi1 him j htLo_lt1 ht_lo ht_hi hr_lo hr_hi hgPos
        (gapNotTQ_toReal rh tLo tHi) hRPos hR_le_A hR_le_U hR_le_T
      refine h.trans_eq ?_
      simp only [Frac.toReal_div, Frac.toReal_add, Frac.toReal_mul, c984_toReal]

/-! ### Soundness of `evalBoxQ` and `checkCoverQ` -/

private theorem dens_biUnion_le_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (I : Finset β) (f : β → Finset α) :
    (dens (I.biUnion f) : ℝ) ≤ ∑ x ∈ I, (dens (f x) : ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : (dens (f a ∪ s.biUnion f) : ℝ) ≤ (dens (f a) : ℝ) + (dens (s.biUnion f) : ℝ) := by
      simpa [NNRat.cast_add] using
        NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le (f a) (s.biUnion f))
    linarith

private theorem dens_le_sum5 {α : Type*} [Fintype α] [DecidableEq α]
    {E A B C D G : Finset α} (hsub : E ⊆ (((A ∪ B) ∪ C) ∪ D) ∪ G) :
    (dens E : ℝ) ≤ (dens A : ℝ) + (dens B : ℝ) + (dens C : ℝ) + (dens D : ℝ) + (dens G : ℝ) := by
  have h0 : (dens E : ℝ) ≤ (dens ((((A ∪ B) ∪ C) ∪ D) ∪ G) : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
  have h1 : (dens ((((A ∪ B) ∪ C) ∪ D) ∪ G) : ℝ) ≤
      (dens (((A ∪ B) ∪ C) ∪ D) : ℝ) + (dens G : ℝ) := by
    simpa [NNRat.cast_add] using
      NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le (((A ∪ B) ∪ C) ∪ D) G)
  have h2 : (dens (((A ∪ B) ∪ C) ∪ D) : ℝ) ≤ (dens ((A ∪ B) ∪ C) : ℝ) + (dens D : ℝ) := by
    simpa [NNRat.cast_add] using
      NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le ((A ∪ B) ∪ C) D)
  have h3 : (dens ((A ∪ B) ∪ C) : ℝ) ≤ (dens (A ∪ B) : ℝ) + (dens C : ℝ) := by
    simpa [NNRat.cast_add] using
      NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le (A ∪ B) C)
  have h4 : (dens (A ∪ B) : ℝ) ≤ (dens A : ℝ) + (dens B : ℝ) := by
    simpa [NNRat.cast_add] using
      NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le A B)
  linarith

private theorem pTQ_toReal_nonneg {r tHi : Frac} (hr : 0 ≤ r.toReal) :
    0 ≤ (pTQ r tHi).toReal := by
  unfold pTQ
  set gF := (((r.sub f1).div tHi).sub f1).sub (tHi.div c984)
  by_cases hg : gF.le f0 = true
  · simp [hg, f1, Frac.toReal_one]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, Frac.toReal_div, Frac.toReal_add,
    Frac.toReal_mul,
      c984_toReal]
    have hg2 : 0 ≤ gF.toReal * gF.toReal := mul_self_nonneg _
    positivity

private theorem pTLUQ_toReal_nonneg {r tHi : Frac} (hr : 0 ≤ r.toReal) :
    0 ≤ (pTLUQ r tHi).toReal := by
  unfold pTLUQ
  rw [Frac.toReal_min, Frac.toReal_div, Frac.toReal_add, Frac.toReal_mul, f1, Frac.toReal_one,
    c984_toReal]
  exact le_min (pTQ_toReal_nonneg hr) (by positivity)

private theorem evalBoxQ_sound {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) {ε : ℝ} (hε : 0 < ε)
    (hlarge : pactThreshNat ε ≤ F.projectedCount)
    {bM : ℕ} (hbM1 : 1 ≤ bM) (hbMm : bM ≤ mMax) (jM : Fin (numSubLevels fam))
    {d : ℕ} (hd : 1 ≤ d) {tLo tHi rl rh u : Frac}
    (htHi_pos : 0 < tHi.toReal) (htLo_lt1 : tLo.toReal < 1)
    (ht_lo : tLo.toReal ≤ ε / (1 + ε)) (ht_hi : ε / (1 + ε) ≤ tHi.toReal)
    (hrl_pos : 0 < rl.toReal)
    (hr_lo : rl.toReal ≤ ((F.projectedCount : ℝ) / levelPartitions fam bM jM) / pactPivot ε)
    (hr_hi : ((F.projectedCount : ℝ) / levelPartitions fam bM jM) / pactPivot ε ≤ rh.toReal)
    (hbefore_ge1 : ∀ j : Fin (numSubLevels fam), j.val < jM.val →
      1 ≤ (rl.mul ((subDivQ fam jM.val).div (subDivQ fam j.val))).toReal)
    (hshift_ge1 : ∀ s < d - 1, ∀ j : Fin (numSubLevels fam),
      1 ≤ ((rl.mul ((subDivQ fam jM.val).div (subDivQ fam j.val))).mul
        ((outerDivQ fam).pow (s + 1))).toReal)
    (hlo_ge1 : 1 ≤ ((rl.mul (subDivQ fam jM.val)).mul ((outerDivQ fam).pow (d - 1))).toReal) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam mMax)).toOuterMeasure
      {seed : IterSeed w fam mMax |
        ¬ IsApproxCount F.projectedCount ε
          ((pactSingleIter F oracle ε fam mMax seed).1 : ℝ)}).toReal ≤
      (evalBoxQ fam jM.val d tLo tHi rl rh u).toReal := by
  classical
  rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  set c : ℝ := (F.projectedCount : ℝ)
  set f : ℝ := pactPivot ε
  set P : ℝ := (outerRangeCard fam : ℝ)
  set jLast : Fin (numSubLevels fam) := ⟨numSubLevels fam - 1, by cases fam <;> decide⟩
  have hP_pos : 0 < P := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (two_le_outerRangeCard fam))
  have hf_pos : 0 < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have hratio : ∀ (b : ℕ) (j : Fin (numSubLevels fam)), 1 ≤ b → b ≤ bM →
      (c / levelPartitions fam b j) / f =
        ((c / levelPartitions fam bM jM) / f) *
          ((hashRangeCard fam (subEll fam jM) : ℝ) / (hashRangeCard fam (subEll fam j) : ℝ)) *
          P ^ (bM - b) := by
    intro b j hb1 hbbM
    have hDj : (0 : ℝ) < hashRangeCard fam (subEll fam j) :=
      Nat.cast_pos.mpr (hashRangeCard_pos fam _)
    have hDm : (0 : ℝ) < hashRangeCard fam (subEll fam jM) :=
      Nat.cast_pos.mpr (hashRangeCard_pos fam _)
    have hpow : P ^ (bM - 1) = P ^ (b - 1) * P ^ (bM - b) := by
      rw [← pow_add]; congr 1; omega
    rw [levelPartitions_eq_mul, levelPartitions_eq_mul]
    simp only [Nat.cast_mul, Nat.cast_pow]
    change (c / (P ^ (b - 1) * (hashRangeCard fam (subEll fam j) : ℝ))) / f =
      ((c / (P ^ (bM - 1) * (hashRangeCard fam (subEll fam jM) : ℝ))) / f) *
        ((hashRangeCard fam (subEll fam jM) : ℝ) / (hashRangeCard fam (subEll fam j) : ℝ)) *
        P ^ (bM - b)
    rw [hpow]
    field_simp [hf_pos.ne', hP_pos.ne', hDj.ne', hDm.ne']
  let E1 : Finset (IterSeed w fam mMax) := univ.filter fun seed =>
    d < bM ∧ levelCellCard F seed (bM - d) jLast < pactThreshNat ε
  let E2 : Finset (IterSeed w fam mMax) :=
    (Finset.Ico (bM - d + 1) bM).biUnion fun b =>
      (univ : Finset (Fin (numSubLevels fam))).biUnion fun j =>
        univ.filter fun seed =>
          1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
          ¬ IsApproxCount F.projectedCount ε
            ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)
  let E3 : Finset (IterSeed w fam mMax) :=
    (univ.filter fun j : Fin (numSubLevels fam) => j.val < jM.val).biUnion fun j =>
      univ.filter fun seed =>
        levelCellCard F seed bM j < pactThreshNat ε ∧
        ¬ IsApproxCount F.projectedCount ε
          ((levelCellCard F seed bM j * levelPartitions fam bM j : ℕ) : ℝ)
  let E4 : Finset (IterSeed w fam mMax) := univ.filter fun seed =>
    ¬ IsApproxCount F.projectedCount ε
      ((levelCellCard F seed bM jM * levelPartitions fam bM jM : ℕ) : ℝ) ∨
    ¬ levelCellCard F seed bM jM < pactThreshNat ε
  let E5 : Finset (IterSeed w fam mMax) :=
    (univ.filter fun m : Fin (numSubLevels fam) => jM.val < m.val).biUnion fun m =>
      univ.filter fun seed => ¬ levelCellCard F seed bM m < pactThreshNat ε
  have hsub : (univ.filter fun seed : IterSeed w fam mMax =>
      ¬ IsApproxCount F.projectedCount ε
        ((pactSingleIter F oracle ε fam mMax seed).1 : ℝ)) ⊆
      (((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5 := by
    intro seed hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have hdisj := singleIter_fail_subset_ladder F oracle hlarge hbM1 hbMm jM d seed hs
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and, E1, E2, E3, E4, E5]
    rcases hdisj with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · rcases h2 with ⟨b, hb, j, h⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨b, hb, j, h⟩)))
    · rcases h3 with ⟨j, hj, h⟩
      exact Or.inl (Or.inl (Or.inr ⟨j, hj, h⟩))
    · exact Or.inl (Or.inr h4)
    · rcases h5 with ⟨m, hm, h⟩
      exact Or.inr ⟨m, hm, h⟩
  have hunion : (dens {seed : IterSeed w fam mMax |
      ¬ IsApproxCount F.projectedCount ε
        ((pactSingleIter F oracle ε fam mMax seed).1 : ℝ)} : ℝ) ≤
      (dens E1 : ℝ) + (dens E2 : ℝ) + (dens E3 : ℝ) + (dens E4 : ℝ) + (dens E5 : ℝ) :=
    dens_le_sum5 hsub
  have hE1 : (dens E1 : ℝ) ≤
      (pTQ ((rl.mul (subDivQ fam jM.val)).mul ((outerDivQ fam).pow (d - 1))) tHi).toReal := by
    by_cases hdb : d < bM
    · have hb_ge1 : 1 ≤ bM - d := by omega
      have hb_le : bM - d ≤ mMax := by omega
      have hr_lo_eq : ((rl.mul (subDivQ fam jM.val)).mul ((outerDivQ fam).pow (d - 1))).toReal ≤
          ((F.projectedCount : ℝ) / levelPartitions fam (bM - d) jLast) / pactPivot ε := by
        have hrat := hratio (bM - d) jLast hb_ge1 (by omega)
        have hlast_eq : (hashRangeCard fam (subEll fam jLast) : ℝ) = P := by
          dsimp only [jLast, P]
          rw [subEll_last, ← outerRangeCard_eq_hashRangeCard]
        rw [hrat, hlast_eq]
        have hpow_eq : P ^ (bM - (bM - d)) = P * P ^ (d - 1) := by
          rw [show bM - (bM - d) = d by omega, ← pow_succ', Nat.sub_add_cancel hd]
        rw [hpow_eq, Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_pow, subDivQ_toReal_eq,
          outerDivQ_toReal_eq]
        have hcancel : ((c / levelPartitions fam bM jM) / f) *
            ((hashRangeCard fam (subEll fam jM) : ℝ) / P) * (P * P ^ (d - 1)) =
            ((c / levelPartitions fam bM jM) / f) *
              (hashRangeCard fam (subEll fam jM) : ℝ) * P ^ (d - 1) := by
          field_simp [hP_pos.ne']
        rw [hcancel]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr_lo (Nat.cast_nonneg _)) (pow_nonneg hP_pos.le _)
      have hE1_eq : E1 = univ.filter fun seed =>
          levelCellCard F seed (bM - d) jLast < pactThreshNat ε := by
        ext s; simp [E1, hdb]
      rw [hE1_eq]
      exact dens_small_bound F hε hb_ge1 hb_le jLast htHi_pos ht_hi hr_lo_eq hlo_ge1
    · have hE1_emp : E1 = ∅ := by ext s; simp [E1, hdb]
      rw [hE1_emp, Finset.dens_empty, NNRat.cast_zero]
      exact pTQ_toReal_nonneg (by linarith)
  have hE2 : (dens E2 : ℝ) ≤
      (Frac.sumList ((List.range (d - 1)).map fun s =>
        Frac.sumList ((List.range (numSubLevels fam)).map fun j =>
          pTLUQ ((rl.mul ((subDivQ fam jM.val).div (subDivQ fam j))).mul
            ((outerDivQ fam).pow (s + 1))) tHi))).toReal := by
    have hstep1 := dens_biUnion_le_sum (Finset.Ico (bM - d + 1) bM) fun b =>
      (univ : Finset (Fin (numSubLevels fam))).biUnion fun j =>
        univ.filter fun seed : IterSeed w fam mMax =>
          1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
          ¬ IsApproxCount F.projectedCount ε
            ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)
    rw [list_sumList_range_toReal]
    let H : ℕ → ℝ := fun s =>
      (Frac.sumList ((List.range (numSubLevels fam)).map fun j =>
        pTLUQ ((rl.mul ((subDivQ fam jM.val).div (subDivQ fam j))).mul
          ((outerDivQ fam).pow (s + 1))) tHi)).toReal
    have hterm_le : ∀ b ∈ Finset.Ico (bM - d + 1) bM,
        (dens ((univ : Finset (Fin (numSubLevels fam))).biUnion fun j =>
          univ.filter fun seed : IterSeed w fam mMax =>
            1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
            ¬ IsApproxCount F.projectedCount ε
              ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)) : ℝ) ≤
          H (bM - b - 1) := by
      intro b hb
      rw [mem_Ico] at hb
      set s := bM - b - 1
      have hs : s < d - 1 := by omega
      have hbM_sub : bM - b = s + 1 := by omega
      dsimp only [H]
      rw [list_sumList_range_toReal]
      refine (dens_biUnion_le_sum univ _).trans ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hb1 : 1 ≤ b
      · have hf_eq : univ.filter (fun seed : IterSeed w fam mMax =>
            1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
            ¬ IsApproxCount F.projectedCount ε
              ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)) =
            univ.filter (fun seed =>
              levelCellCard F seed b j < pactThreshNat ε ∧
              ¬ IsApproxCount F.projectedCount ε
                ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)) := by
          ext seed; simp [hb1]
        rw [hf_eq]
        have hr_ge : ((rl.mul ((subDivQ fam jM.val).div (subDivQ fam j.val))).mul
            ((outerDivQ fam).pow (s + 1))).toReal ≤
            ((F.projectedCount : ℝ) / levelPartitions fam b j) / pactPivot ε := by
          rw [hratio b j hb1 hb.2.le, hbM_sub, Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_div,
            Frac.toReal_pow, subDivQ_toReal_eq, subDivQ_toReal_eq, outerDivQ_toReal_eq]
          have hfac : 0 ≤ (hashRangeCard fam (subEll fam jM) : ℝ) /
              (hashRangeCard fam (subEll fam j) : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr_lo hfac) (pow_nonneg hP_pos.le _)
        rw [← uniformOfFintype_toOuterMeasure_toReal_eq_dens]
        exact dens_small_and_badEst_bound F hε hb1 (by omega) j htHi_pos ht_hi hr_ge
          (hshift_ge1 s hs j)
      · have hemp : univ.filter (fun seed : IterSeed w fam mMax =>
            1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
            ¬ IsApproxCount F.projectedCount ε
              ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)) = ∅ := by
          ext seed; simp [hb1]
        rw [hemp, Finset.dens_empty, NNRat.cast_zero]
        exact pTLUQ_toReal_nonneg (by linarith [hshift_ge1 s hs j])
    have hH_nonneg : ∀ s, 0 ≤ H s := by
      intro s
      dsimp only [H]
      rw [list_sumList_range_toReal]
      refine Finset.sum_nonneg fun j _ => pTLUQ_toReal_nonneg ?_
      rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_div, Frac.toReal_pow]
      have h1 := subDivQ_toReal_pos fam jM.val
      have h2 := subDivQ_toReal_pos fam j
      have h3 : 0 < (outerDivQ fam).toReal := lt_of_lt_of_le (by norm_num)
        (outerDivQ_toReal_ge_two fam)
      positivity
    have himg_sub : (Finset.Ico (bM - d + 1) bM).image (fun b => bM - b - 1) ⊆
        Finset.range (d - 1) := by
      intro s hs
      rw [mem_image] at hs
      rcases hs with ⟨b, hb, rfl⟩
      rw [mem_Ico] at hb
      exact mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun b => bM - b - 1) (Finset.Ico (bM - d + 1) bM : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ h
      dsimp only at h
      rw [mem_coe, mem_Ico] at hb₁ hb₂
      omega
    have hsum_le : ∑ b ∈ Finset.Ico (bM - d + 1) bM,
        (dens ((univ : Finset (Fin (numSubLevels fam))).biUnion fun j =>
          univ.filter fun seed : IterSeed w fam mMax =>
            1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
            ¬ IsApproxCount F.projectedCount ε
              ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)) : ℝ) ≤
        ∑ s ∈ Finset.range (d - 1), H s := by
      calc ∑ b ∈ Finset.Ico (bM - d + 1) bM, _
          ≤ ∑ b ∈ Finset.Ico (bM - d + 1) bM, H (bM - b - 1) := Finset.sum_le_sum hterm_le
        _ = ∑ s ∈ (Finset.Ico (bM - d + 1) bM).image (fun b => bM - b - 1), H s :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ s ∈ Finset.range (d - 1), H s :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun s _ _ => hH_nonneg s)
    exact hstep1.trans hsum_le
  have hE3 : (dens E3 : ℝ) ≤
      (Frac.sumList ((List.range jM.val).map fun j =>
        pTLUQ (rl.mul ((subDivQ fam jM.val).div (subDivQ fam j))) tHi)).toReal := by
    rw [list_sumList_range_toReal]
    refine (dens_biUnion_le_sum _ _).trans ?_
    have hterm : ∑ j ∈ univ.filter (fun j : Fin (numSubLevels fam) => j.val < jM.val),
        (dens (univ.filter fun seed : IterSeed w fam mMax =>
          levelCellCard F seed bM j < pactThreshNat ε ∧
          ¬ IsApproxCount F.projectedCount ε
            ((levelCellCard F seed bM j * levelPartitions fam bM j : ℕ) : ℝ)) : ℝ) ≤
        ∑ j ∈ univ.filter (fun j : Fin (numSubLevels fam) => j.val < jM.val),
          (pTLUQ (rl.mul ((subDivQ fam jM.val).div (subDivQ fam j.val))) tHi).toReal := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [mem_filter] at hj
      have hr_ge : (rl.mul ((subDivQ fam jM.val).div (subDivQ fam j.val))).toReal ≤
          ((F.projectedCount : ℝ) / levelPartitions fam bM j) / pactPivot ε := by
        have hrat := hratio bM j hbM1 le_rfl
        rw [Nat.sub_self, pow_zero, mul_one] at hrat
        rw [hrat, Frac.toReal_mul, Frac.toReal_div, subDivQ_toReal_eq, subDivQ_toReal_eq]
        exact mul_le_mul_of_nonneg_right hr_lo (by positivity)
      rw [← uniformOfFintype_toOuterMeasure_toReal_eq_dens]
      exact dens_small_and_badEst_bound F hε hbM1 hbMm j htHi_pos ht_hi hr_ge
        (hbefore_ge1 j hj.2)
    refine hterm.trans_eq ?_
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      have hklt : k < numSubLevels fam := lt_trans (mem_range.mp hk) jM.isLt
      exact ⟨⟨k, hklt⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩
    · intro _ _; rfl
  have hE4 : (dens E4 : ℝ) ≤ (pMergeUQ rl rh tLo tHi u).toReal := by
    rw [← uniformOfFintype_toOuterMeasure_toReal_eq_dens]
    exact dens_merge_bound F hε hbM1 hbMm jM htLo_lt1 ht_lo ht_hi hr_lo hr_hi
  have hE5 : (dens E5 : ℝ) ≤
      (Frac.sumList ((List.range (numSubLevels fam - (jM.val + 1))).map fun offset =>
        pNotTQ (rh.mul ((subDivQ fam jM.val).div (subDivQ fam (jM.val + 1 + offset))))
          tLo tHi)).toReal := by
    rw [list_sumList_range_toReal]
    refine (dens_biUnion_le_sum _ _).trans ?_
    have hterm : ∑ m ∈ univ.filter (fun m : Fin (numSubLevels fam) => jM.val < m.val),
        (dens (univ.filter fun seed : IterSeed w fam mMax =>
          ¬ levelCellCard F seed bM m < pactThreshNat ε) : ℝ) ≤
        ∑ m ∈ univ.filter (fun m : Fin (numSubLevels fam) => jM.val < m.val),
          (pNotTQ (rh.mul ((subDivQ fam jM.val).div (subDivQ fam m.val))) tLo tHi).toReal := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hr_le : ((F.projectedCount : ℝ) / levelPartitions fam bM m) / pactPivot ε ≤
          (rh.mul ((subDivQ fam jM.val).div (subDivQ fam m.val))).toReal := by
        have hrat := hratio bM m hbM1 le_rfl
        rw [Nat.sub_self, pow_zero, mul_one] at hrat
        rw [hrat, Frac.toReal_mul, Frac.toReal_div, subDivQ_toReal_eq, subDivQ_toReal_eq]
        exact mul_le_mul_of_nonneg_right hr_hi (by positivity)
      exact dens_not_small_bound F hε hbM1 hbMm m ht_lo ht_hi hr_le
    refine hterm.trans_eq ?_
    refine Finset.sum_bij (fun m _ => m.val - (jM.val + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      have hmlt := m.isLt
      have hgt := (mem_filter.mp hm).2
      exact mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 := (mem_filter.mp hm₁).2
      have h2 := (mem_filter.mp hm₂).2
      exact Fin.ext (by omega)
    · intro off hoff
      have hlt := mem_range.mp hoff
      refine ⟨⟨jM.val + 1 + off, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
    · intro m hm
      have hgt := (mem_filter.mp hm).2
      have hidx : jM.val + 1 + (m.val - (jM.val + 1)) = m.val := by omega
      rw [hidx]
  unfold evalBoxQ
  simp only [Frac.toReal_add]
  linarith

private theorem rChain_mem_Icc {jStar : ℕ} {tLo tHi : Frac} :
    ∀ (cur : Frac) (boxes : List RatBox),
      checkRChain cur jStar tLo tHi boxes = true →
      cur.toReal < 1 →
      ∀ {r : ℝ}, cur.toReal ≤ r → r ≤ 1 →
        ∃ b ∈ boxes, b.jStar = jStar ∧ b.tLo = tLo ∧ b.tHi = tHi ∧
          b.rl.toReal ≤ r ∧ r ≤ b.rh.toReal := by
  intro cur boxes
  induction boxes generalizing cur with
  | nil =>
    intro hchk hlt
    simp only [checkRChain, Frac.le_iff_toReal, f1, Frac.toReal_one] at hchk
    linarith
  | cons b rest ih =>
    intro hchk _ r hcur hr1
    simp only [checkRChain, Bool.and_eq_true, decide_eq_true_eq, Frac.le_iff_toReal] at hchk
    obtain ⟨⟨⟨⟨hj, htl⟩, hth⟩, hrl⟩, hrest⟩ := hchk
    by_cases hle : r ≤ b.rh.toReal
    · exact ⟨b, List.mem_cons_self, hj, htl, hth, hrl.trans hcur, hle⟩
    · push Not at hle
      have hrh_lt1 : b.rh.toReal < 1 := lt_of_lt_of_le hle hr1
      obtain ⟨b', hb', h1, h2, h3, h4, h5⟩ := ih b.rh hrest hrh_lt1 hle.le hr1
      exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2, h3, h4, h5⟩

private theorem checkTSeg_find (fam : HashFamilyKind) (boxes : List RatBox)
    (jStar : Fin (numSubLevels fam)) {t : ℝ} (ht1 : t < 1) :
    ∀ (prev : Frac) (l : List Frac), prev.toReal ≤ t → checkTSeg fam boxes prev l = true →
      ∃ p n : Frac, p.toReal ≤ t ∧ t ≤ n.toReal ∧
        checkRChain (subPrevRatioQ fam jStar.val) jStar.val p n
          (boxes.filter fun b =>
            decide (b.jStar = jStar.val) && decide (b.tLo = p) && decide (b.tHi = n)) = true := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro hpt hchk
    simp only [checkTSeg, decide_eq_true_eq] at hchk
    rw [hchk, f1, Frac.toReal_one] at hpt
    linarith
  | cons nxt more ih =>
    intro hpt hchk
    simp only [checkTSeg, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
    obtain ⟨⟨_, hchains⟩, hmore⟩ := hchk
    by_cases htn : t ≤ nxt.toReal
    · exact ⟨prev, nxt, hpt, htn, hchains jStar.val jStar.isLt⟩
    · push Not at htn
      exact ih nxt htn.le hmore

private theorem cover_exists_box (fam : HashFamilyKind) (target : Frac) (tSplits : List Frac)
    (boxes : List RatBox) (hcov : checkCoverQ fam target tSplits boxes = true)
    (jStar : Fin (numSubLevels fam)) {t r : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hr_lo : (subPrevRatioQ fam jStar.val).toReal ≤ r) (hr_hi : r ≤ 1) :
    ∃ b ∈ boxes, checkBoxQ fam target b = true ∧ b.jStar = jStar.val ∧
      b.tLo.toReal ≤ t ∧ t ≤ b.tHi.toReal ∧ b.rl.toReal ≤ r ∧ r ≤ b.rh.toReal := by
  simp only [checkCoverQ, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨hall, hts⟩ := hcov
  cases tSplits with
  | nil => simp at hts
  | cons t0 ts =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hts
    obtain ⟨ht0_eq, hseg⟩ := hts
    obtain ⟨p, n, hpt, htn, hchain⟩ :=
      checkTSeg_find fam boxes jStar ht1 t0 ts
        (by rw [ht0_eq, f0, Frac.toReal_zero]; exact ht0.le) hseg
    obtain ⟨b, hb_mem, hj, htl, hth, hrl, hrh⟩ :=
      rChain_mem_Icc (subPrevRatioQ fam jStar.val) _ hchain (subPrevRatioQ_toReal_lt_one fam jStar)
        hr_lo hr_hi
    have hb_in : b ∈ boxes := (List.mem_filter.mp hb_mem).1
    exact ⟨b, hb_in, hall b hb_in, hj, htl ▸ hpt, hth ▸ htn, hrl, hrh⟩

private theorem singleIter_fail_prob_le_of_cover {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) {ε : ℝ} (hε : 0 < ε)
    (hlarge : pactThreshNat ε ≤ F.projectedCount)
    {target : Frac} {tSplits : List Frac} {boxes : List RatBox}
    (hcov : checkCoverQ fam target tSplits boxes = true) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam (pactMaxDepth w))).toOuterMeasure
      {seed : IterSeed w fam (pactMaxDepth w) |
        ¬ IsApproxCount F.projectedCount ε
          ((pactSingleIter F oracle ε fam (pactMaxDepth w) seed).1 : ℝ)}).toReal ≤
      target.toReal := by
  obtain ⟨bStar, jStar, hb1, hbm, hr_le1, hr_gt⟩ := exists_target_level F hε hlarge
  rw [← subPrevRatioQ_toReal_eq fam jStar] at hr_gt
  set t : ℝ := ε / (1 + ε)
  have ht0 : 0 < t := div_pos hε (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨b, _, hbox, hjEq, htl, hth, hrl, hrh⟩ :=
    cover_exists_box fam target tSplits boxes hcov jStar ht0 ht1 hr_gt.le hr_le1
  simp only [checkBoxQ, Bool.and_eq_true, decide_eq_true_eq, Frac.le_iff_toReal, Frac.lt_iff_toReal,
    f0, f1, Frac.toReal_zero, Frac.toReal_one] at hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htLo0, htLo_lt⟩, _⟩, hrl0⟩, hrl_ge_prev⟩, _⟩, _⟩, _⟩, hd1⟩, htLo1⟩,
    hprev_ok⟩, hval⟩ := hbox
  rw [hjEq] at hrl_ge_prev
  have htHi_pos : 0 < b.tHi.toReal := lt_of_le_of_lt htLo0 htLo_lt
  have hP_ge2 : 2 ≤ (outerDivQ fam).toReal := outerDivQ_toReal_ge_two fam
  have hsub_ge2 : ∀ j : Fin (numSubLevels fam), 2 ≤ (subDivQ fam j.val).toReal :=
    subDivQ_toReal_ge_two fam
  by_cases hisPrev : b.isPrev = true
  · simp only [hisPrev, ↓reduceIte, Frac.lt_iff_toReal, Frac.toReal_add,
      Frac.toReal_one] at hprev_ok
    by_cases hj0 : jStar.val = 0
    · have heff : boxEffective fam b =
          (numSubLevels fam - 1, b.rl.mul (subDivQ fam 0), b.rh.mul (subDivQ fam 0)) := by
        simp [boxEffective, hisPrev, hjEq, hj0]
      rw [heff] at hprev_ok hval
      dsimp only at hprev_ok hval
      have hbStar2 : 2 ≤ bStar := by
        by_contra hlt2
        have hb1_eq : bStar = 1 := by omega
        have hpart : levelPartitions fam bStar jStar = hashRangeCard fam (subEll fam jStar) := by
          rw [hb1_eq, levelPartitions_one]
        have hcf_le : (F.projectedCount : ℝ) / pactPivot ε ≤
            (b.rh.mul (subDivQ fam 0)).toReal := by
          have hDj_pos : (0 : ℝ) < hashRangeCard fam (subEll fam jStar) :=
            Nat.cast_pos.mpr (hashRangeCard_pos fam _)
          have h1 := mul_le_mul_of_nonneg_right hrh hDj_pos.le
          rw [hpart] at h1
          have h2 : (hashRangeCard fam (subEll fam jStar) : ℝ) = (subDivQ fam 0).toReal := by
            rw [← subDivQ_toReal_eq fam jStar, hj0]
          have h3 : (F.projectedCount : ℝ) / (hashRangeCard fam (subEll fam jStar) : ℝ) /
              pactPivot ε * (hashRangeCard fam (subEll fam jStar) : ℝ) =
              (F.projectedCount : ℝ) / pactPivot ε := by
            field_simp [hDj_pos.ne']
          rw [h3, h2, ← Frac.toReal_mul] at h1
          exact h1
        have hcf_gt : 1 + t < (F.projectedCount : ℝ) / pactPivot ε := by
          have hf0 : 0 < pactPivot ε :=
            lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
          rw [lt_div_iff₀ hf0]
          have h1 : pactThresh ε ≤ (F.projectedCount : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge)
          have hth_def : pactThresh ε = 1 + (1 + t) * pactPivot ε :=
            pactThresh_eq_add_mul_pactPivot ε
          linarith
        linarith
      set jLast : Fin (numSubLevels fam) := ⟨numSubLevels fam - 1, by cases fam <;> decide⟩
      have hD0_pos : 0 < (subDivQ fam 0).toReal := subDivQ_toReal_pos fam 0
      have hpart_rel : (levelPartitions fam (bStar - 1) jLast : ℝ) * (subDivQ fam 0).toReal =
          (levelPartitions fam bStar jStar : ℝ) := by
        rw [levelPartitions_last fam (by omega : 1 ≤ bStar - 1), levelPartitions_eq_mul]
        simp only [Nat.cast_mul, Nat.cast_pow, ← subDivQ_toReal_eq fam jStar, hj0]
      have hmean_eq :
          ((F.projectedCount : ℝ) / levelPartitions fam (bStar - 1) jLast) / pactPivot ε =
          (((F.projectedCount : ℝ) / levelPartitions fam bStar jStar) / pactPivot ε) *
            (subDivQ fam 0).toReal := by
        rw [← hpart_rel]; field_simp [hD0_pos.ne']
      have hr'_lo : (b.rl.mul (subDivQ fam 0)).toReal ≤
          ((F.projectedCount : ℝ) / levelPartitions fam (bStar - 1) jLast) / pactPivot ε := by
        rw [hmean_eq, Frac.toReal_mul]
        exact mul_le_mul_of_nonneg_right hrl hD0_pos.le
      have hr'_hi :
          ((F.projectedCount : ℝ) / levelPartitions fam (bStar - 1) jLast) / pactPivot ε ≤
          (b.rh.mul (subDivQ fam 0)).toReal := by
        rw [hmean_eq, Frac.toReal_mul]
        exact mul_le_mul_of_nonneg_right hrh hD0_pos.le
      have hrl'_ge1 : 1 ≤ (b.rl.mul (subDivQ fam 0)).toReal := by
        simp only [subPrevRatioQ, hj0, ↓reduceIte, Frac.toReal_div, f1,
          Frac.toReal_one] at hrl_ge_prev
        rw [Frac.toReal_mul, ← div_le_iff₀ hD0_pos]
        exact hrl_ge_prev
      have hsub_jLast : (subDivQ fam jLast.val).toReal = (outerDivQ fam).toReal := by
        rw [subDivQ_toReal_eq, outerDivQ_toReal_eq]
        dsimp only [jLast]
        rw [subEll_last, ← outerRangeCard_eq_hashRangeCard]
      exact (evalBoxQ_sound F oracle hε hlarge (by omega : 1 ≤ bStar - 1) (by omega) jLast hd1
        htHi_pos htLo1 htl hth (by linarith) hr'_lo hr'_hi
        (fun j _ => by
          rw [Frac.toReal_mul, Frac.toReal_div, hsub_jLast]
          have h1 : 1 ≤ (outerDivQ fam).toReal / (subDivQ fam j.val).toReal :=
            (one_le_div (subDivQ_toReal_pos fam j.val)).mpr (subDivQ_toReal_le_outer fam j)
          exact one_le_mul_of_one_le_of_one_le hrl'_ge1 h1)
        (fun s _ j => by
          rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_div, Frac.toReal_pow, hsub_jLast]
          have h1 : 1 ≤ (outerDivQ fam).toReal / (subDivQ fam j.val).toReal :=
            (one_le_div (subDivQ_toReal_pos fam j.val)).mpr (subDivQ_toReal_le_outer fam j)
          have h2 : 1 ≤ (outerDivQ fam).toReal ^ (s + 1) := one_le_pow₀ (by linarith)
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hrl'_ge1 h1) h2)
        (by
          rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_pow, hsub_jLast]
          have h1 : 1 ≤ (outerDivQ fam).toReal ^ (b.d - 1) := one_le_pow₀ (by linarith)
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hrl'_ge1 (by linarith)) h1)).trans hval
    · set jPrev : Fin (numSubLevels fam) := ⟨jStar.val - 1, by omega⟩
      set sRat : Frac := (subDivQ fam jStar.val).div (subDivQ fam (jStar.val - 1))
      have heff : boxEffective fam b = (jStar.val - 1, b.rl.mul sRat, b.rh.mul sRat) := by
        simp [boxEffective, hisPrev, hjEq, hj0, sRat]
      rw [heff] at hprev_ok hval
      dsimp only at hprev_ok hval
      have hDj_pos : 0 < (subDivQ fam jStar.val).toReal := subDivQ_toReal_pos fam jStar.val
      have hDp_pos : 0 < (subDivQ fam (jStar.val - 1)).toReal :=
        subDivQ_toReal_pos fam (jStar.val - 1)
      have hs_pos : 0 < sRat.toReal := by
        rw [Frac.toReal_div]; exact div_pos hDj_pos hDp_pos
      have hpart_rel : (levelPartitions fam bStar jPrev : ℝ) * sRat.toReal =
          (levelPartitions fam bStar jStar : ℝ) := by
        rw [levelPartitions_eq_mul, levelPartitions_eq_mul]
        simp only [sRat, Frac.toReal_div, Nat.cast_mul, Nat.cast_pow,
          ← subDivQ_toReal_eq fam jStar, ← subDivQ_toReal_eq fam jPrev]
        change ((outerRangeCard fam : ℝ) ^ (bStar - 1) * (subDivQ fam (jStar.val - 1)).toReal) *
          ((subDivQ fam jStar.val).toReal / (subDivQ fam (jStar.val - 1)).toReal) =
          (outerRangeCard fam : ℝ) ^ (bStar - 1) * (subDivQ fam jStar.val).toReal
        field_simp [hDp_pos.ne']
      have hmean_eq :
          ((F.projectedCount : ℝ) / levelPartitions fam bStar jPrev) / pactPivot ε =
          (((F.projectedCount : ℝ) / levelPartitions fam bStar jStar) / pactPivot ε) *
            sRat.toReal := by
        rw [← hpart_rel]; field_simp [hs_pos.ne']
      have hr'_lo : (b.rl.mul sRat).toReal ≤
          ((F.projectedCount : ℝ) / levelPartitions fam bStar jPrev) / pactPivot ε := by
        rw [hmean_eq, Frac.toReal_mul]; exact mul_le_mul_of_nonneg_right hrl hs_pos.le
      have hr'_hi :
          ((F.projectedCount : ℝ) / levelPartitions fam bStar jPrev) / pactPivot ε ≤
          (b.rh.mul sRat).toReal := by
        rw [hmean_eq, Frac.toReal_mul]; exact mul_le_mul_of_nonneg_right hrh hs_pos.le
      have hrl'_ge1 : 1 ≤ (b.rl.mul sRat).toReal := by
        simp only [subPrevRatioQ, hj0, ↓reduceIte, Frac.toReal_div] at hrl_ge_prev
        rw [Frac.toReal_mul, Frac.toReal_div]
        have h1 := mul_le_mul_of_nonneg_right hrl_ge_prev (div_nonneg hDj_pos.le hDp_pos.le)
        have h2 : (subDivQ fam (jStar.val - 1)).toReal / (subDivQ fam jStar.val).toReal *
            ((subDivQ fam jStar.val).toReal / (subDivQ fam (jStar.val - 1)).toReal) = 1 := by
          field_simp [hDj_pos.ne', hDp_pos.ne']
        linarith
      exact (evalBoxQ_sound F oracle hε hlarge hb1 hbm jPrev hd1 htHi_pos htLo1 htl hth
        (by linarith) hr'_lo hr'_hi
        (fun j hj => by
          rw [Frac.toReal_mul, Frac.toReal_div]
          have hj_le : j.val ≤ jPrev.val := by dsimp [jPrev] at hj ⊢; omega
          have h1 : 1 ≤ (subDivQ fam jPrev.val).toReal / (subDivQ fam j.val).toReal :=
            (one_le_div (subDivQ_toReal_pos fam j.val)).mpr (subDivQ_toReal_mono fam hj_le)
          exact one_le_mul_of_one_le_of_one_le hrl'_ge1 h1)
        (fun s _ j => by
          rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_div, Frac.toReal_pow]
          have h1 : (subDivQ fam j.val).toReal ≤ (outerDivQ fam).toReal :=
            subDivQ_toReal_le_outer fam j
          have h2 : (outerDivQ fam).toReal ≤ (outerDivQ fam).toReal ^ (s + 1) := by
            calc (outerDivQ fam).toReal = (outerDivQ fam).toReal ^ 1 := (pow_one _).symm
              _ ≤ (outerDivQ fam).toReal ^ (s + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          have h3 : 1 ≤ (outerDivQ fam).toReal ^ (s + 1) / (subDivQ fam j.val).toReal :=
            (one_le_div (subDivQ_toReal_pos fam j.val)).mpr (h1.trans h2)
          have h4 : 2 ≤ (subDivQ fam jPrev.val).toReal := hsub_ge2 jPrev
          have h5 : (b.rl.mul sRat).toReal *
              ((subDivQ fam jPrev.val).toReal / (subDivQ fam j.val).toReal) *
              (outerDivQ fam).toReal ^ (s + 1) =
              (b.rl.mul sRat).toReal * (subDivQ fam jPrev.val).toReal *
                ((outerDivQ fam).toReal ^ (s + 1) / (subDivQ fam j.val).toReal) := by ring
          rw [h5]
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hrl'_ge1 (by linarith)) h3)
        (by
          rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_pow]
          have h1 : 2 ≤ (subDivQ fam jPrev.val).toReal := hsub_ge2 jPrev
          have h2 : 1 ≤ (outerDivQ fam).toReal ^ (b.d - 1) := one_le_pow₀ (by linarith)
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hrl'_ge1 (by linarith)) h2)).trans hval
  · have heff : boxEffective fam b = (jStar.val, b.rl, b.rh) := by
      simp [boxEffective, hisPrev, hjEq]
    rw [heff] at hval
    dsimp only at hval
    have h1_mul : 1 ≤ b.rl.toReal * (subDivQ fam jStar.val).toReal := by
      by_cases hj0 : jStar.val = 0
      · simp only [subPrevRatioQ, hj0, ↓reduceIte, Frac.toReal_div, f1,
          Frac.toReal_one] at hrl_ge_prev
        rw [hj0]
        exact (div_le_iff₀ (subDivQ_toReal_pos fam 0)).mp hrl_ge_prev
      · simp only [subPrevRatioQ, hj0, ↓reduceIte, Frac.toReal_div] at hrl_ge_prev
        have hstep := (div_le_iff₀ (subDivQ_toReal_pos fam jStar.val)).mp hrl_ge_prev
        have hge2 : 2 ≤ (subDivQ fam (jStar.val - 1)).toReal :=
          hsub_ge2 ⟨jStar.val - 1, by omega⟩
        linarith
    exact (evalBoxQ_sound F oracle hε hlarge hb1 hbm jStar hd1 htHi_pos htLo1 htl hth hrl0
      hrl hrh
      (fun j hj => by
        rw [Frac.toReal_mul, Frac.toReal_div]
        have hj0 : jStar.val ≠ 0 := by omega
        simp only [subPrevRatioQ, hj0, ↓reduceIte, Frac.toReal_div] at hrl_ge_prev
        have hDj := subDivQ_toReal_pos fam j.val
        have hDs := subDivQ_toReal_pos fam jStar.val
        have hj_le : j.val ≤ (⟨jStar.val - 1, by omega⟩ : Fin (numSubLevels fam)).val := by
          dsimp; omega
        have hmono : (subDivQ fam j.val).toReal ≤ (subDivQ fam (jStar.val - 1)).toReal :=
          subDivQ_toReal_mono fam (j₁ := j) (j₂ := ⟨jStar.val - 1, by omega⟩) hj_le
        have hstep : 1 ≤ (subDivQ fam (jStar.val - 1)).toReal / (subDivQ fam jStar.val).toReal *
            ((subDivQ fam jStar.val).toReal / (subDivQ fam j.val).toReal) := by
          have hcancel : (subDivQ fam (jStar.val - 1)).toReal / (subDivQ fam jStar.val).toReal *
              ((subDivQ fam jStar.val).toReal / (subDivQ fam j.val).toReal) =
              (subDivQ fam (jStar.val - 1)).toReal / (subDivQ fam j.val).toReal := by
            field_simp [hDs.ne', hDj.ne']
          rw [hcancel, one_le_div hDj]
          exact hmono
        have hfac_pos : 0 ≤ (subDivQ fam jStar.val).toReal / (subDivQ fam j.val).toReal :=
          div_nonneg hDs.le hDj.le
        exact hstep.trans (mul_le_mul_of_nonneg_right hrl_ge_prev hfac_pos))
      (fun s _ j => by
        rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_div, Frac.toReal_pow]
        have hle := subDivQ_toReal_le_outer fam j
        have h3 : (outerDivQ fam).toReal ≤ (outerDivQ fam).toReal ^ (s + 1) := by
          calc (outerDivQ fam).toReal = (outerDivQ fam).toReal ^ 1 := (pow_one _).symm
            _ ≤ (outerDivQ fam).toReal ^ (s + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have h4 : 1 ≤ (outerDivQ fam).toReal ^ (s + 1) / (subDivQ fam j.val).toReal :=
          (one_le_div (subDivQ_toReal_pos fam j.val)).mpr (hle.trans h3)
        have h5 : b.rl.toReal * ((subDivQ fam jStar.val).toReal / (subDivQ fam j.val).toReal) *
            (outerDivQ fam).toReal ^ (s + 1) =
            (b.rl.toReal * (subDivQ fam jStar.val).toReal) *
              ((outerDivQ fam).toReal ^ (s + 1) / (subDivQ fam j.val).toReal) := by ring
        rw [h5]
        exact one_le_mul_of_one_le_of_one_le h1_mul h4)
      (by
        rw [Frac.toReal_mul, Frac.toReal_mul, Frac.toReal_pow]
        have h2 : 1 ≤ (outerDivQ fam).toReal ^ (b.d - 1) := one_le_pow₀ (by linarith)
        exact one_le_mul_of_one_le_of_one_le h1_mul h2)).trans hval

/-! ### Verified Box Certificates for `ℋ_xor`, `ℋ_shift`, and `ℋ_prime` -/

private def xorTSplits : List Frac := [q 0 1, q 3 10, q 1 1]

private def xorBoxes : List RatBox :=
  [ ⟨0, q 0 1, q 3 10, q 1 2, q 14 25, false, 2, q 0 1⟩,
    ⟨0, q 0 1, q 3 10, q 14 25, q 39 50, false, 2, q 0 1⟩,
    ⟨0, q 0 1, q 3 10, q 39 50, q 1 1, false, 2, q 0 1⟩,
    ⟨0, q 3 10, q 1 1, q 1 2, q 14 25, true, 3, q (-9) 50⟩,
    ⟨0, q 3 10, q 1 1, q 14 25, q 29 50, false, 3, q 1 10⟩,
    ⟨0, q 3 10, q 1 1, q 29 50, q 33 50, false, 3, q 3 25⟩,
    ⟨0, q 3 10, q 1 1, q 33 50, q 1 1, false, 3, q 7 50⟩ ]

private def shiftTSplits : List Frac := [q 0 1, q 3 10, q 1 1]

private def shiftBoxesA : List RatBox :=
  [ ⟨0, q 0 1, q 3 10, q 1 2, q 29 50, false, 2, q 0 1⟩,
    ⟨0, q 0 1, q 3 10, q 29 50, q 43 50, false, 2, q 0 1⟩,
    ⟨0, q 0 1, q 3 10, q 43 50, q 1 1, false, 2, q 0 1⟩,
    ⟨1, q 0 1, q 3 10, q 1 2, q 3 5, false, 1, q 0 1⟩,
    ⟨1, q 0 1, q 3 10, q 3 5, q 24 25, false, 1, q 0 1⟩,
    ⟨1, q 0 1, q 3 10, q 24 25, q 1 1, false, 1, q 0 1⟩,
    ⟨2, q 0 1, q 3 10, q 1 2, q 29 50, false, 1, q 0 1⟩,
    ⟨2, q 0 1, q 3 10, q 29 50, q 22 25, false, 1, q 0 1⟩,
    ⟨2, q 0 1, q 3 10, q 22 25, q 1 1, false, 1, q 0 1⟩,
    ⟨3, q 0 1, q 3 10, q 1 2, q 29 50, false, 1, q 0 1⟩,
    ⟨3, q 0 1, q 3 10, q 29 50, q 9 10, false, 1, q 0 1⟩,
    ⟨3, q 0 1, q 3 10, q 9 10, q 1 1, false, 1, q 0 1⟩ ]

private def shiftBoxesB : List RatBox :=
  [ ⟨0, q 3 10, q 1 1, q 1 2, q 14 25, true, 1, q (-9) 50⟩,
    ⟨0, q 3 10, q 1 1, q 14 25, q 7 10, false, 2, q 3 25⟩,
    ⟨0, q 3 10, q 1 1, q 7 10, q 1 1, false, 2, q 7 50⟩,
    ⟨1, q 3 10, q 1 1, q 1 2, q 14 25, true, 2, q (-9) 50⟩,
    ⟨1, q 3 10, q 1 1, q 14 25, q 18 25, false, 2, q 3 25⟩,
    ⟨1, q 3 10, q 1 1, q 18 25, q 1 1, false, 2, q 7 50⟩,
    ⟨2, q 3 10, q 1 1, q 1 2, q 14 25, true, 2, q (-9) 50⟩,
    ⟨2, q 3 10, q 1 1, q 14 25, q 37 50, false, 2, q 3 25⟩,
    ⟨2, q 3 10, q 1 1, q 37 50, q 1 1, false, 2, q 3 25⟩,
    ⟨3, q 3 10, q 1 1, q 1 2, q 14 25, true, 1, q (-9) 50⟩,
    ⟨3, q 3 10, q 1 1, q 14 25, q 4 5, false, 1, q 3 25⟩,
    ⟨3, q 3 10, q 1 1, q 4 5, q 1 1, false, 1, q 1 10⟩ ]

private def shiftBoxes : List RatBox := shiftBoxesA ++ shiftBoxesB

private def primeTSplits : List Frac := [q 0 1, q 3 20, q 7 20, q 13 20, q 1 1]

private def primeBoxes1 : List RatBox :=
  [ ⟨0, q 0 1, q 3 20, q 1 2, q 31 50, false, 2, q 0 1⟩,
    ⟨0, q 0 1, q 3 20, q 31 50, q 1 1, false, 2, q 0 1⟩,
    ⟨1, q 0 1, q 3 20, q 2 3, q 1 1, false, 1, q 0 1⟩,
    ⟨2, q 0 1, q 3 20, q 3 5, q 22 25, false, 1, q 0 1⟩,
    ⟨2, q 0 1, q 3 20, q 22 25, q 1 1, false, 1, q 0 1⟩,
    ⟨3, q 0 1, q 3 20, q 5 11, q 27 50, false, 1, q 0 1⟩,
    ⟨3, q 0 1, q 3 20, q 27 50, q 41 50, false, 1, q 0 1⟩,
    ⟨3, q 0 1, q 3 20, q 41 50, q 1 1, false, 1, q 0 1⟩,
    ⟨4, q 0 1, q 3 20, q 11 17, q 1 1, false, 1, q 0 1⟩ ]

private def primeBoxes2 : List RatBox :=
  [ ⟨0, q 3 20, q 7 20, q 1 2, q 27 50, false, 2, q 1 25⟩,
    ⟨0, q 3 20, q 7 20, q 27 50, q 33 50, false, 2, q 1 25⟩,
    ⟨0, q 3 20, q 7 20, q 33 50, q 1 1, false, 2, q 3 50⟩,
    ⟨1, q 3 20, q 7 20, q 2 3, q 1 1, false, 1, q 3 50⟩,
    ⟨2, q 3 20, q 7 20, q 3 5, q 39 50, false, 1, q 1 25⟩,
    ⟨2, q 3 20, q 7 20, q 39 50, q 1 1, false, 1, q 3 50⟩,
    ⟨3, q 3 20, q 7 20, q 5 11, q 12 25, true, 1, q (-9) 50⟩,
    ⟨3, q 3 20, q 7 20, q 12 25, q 13 25, false, 1, q 1 25⟩,
    ⟨3, q 3 20, q 7 20, q 13 25, q 33 50, false, 1, q 1 25⟩,
    ⟨3, q 3 20, q 7 20, q 33 50, q 1 1, false, 1, q 3 50⟩,
    ⟨4, q 3 20, q 7 20, q 11 17, q 1 1, false, 1, q 3 50⟩ ]

private def primeBoxes3 : List RatBox :=
  [ ⟨0, q 7 20, q 13 20, q 1 2, q 14 25, true, 1, q (-4) 25⟩,
    ⟨0, q 7 20, q 13 20, q 14 25, q 31 50, false, 2, q 3 25⟩,
    ⟨0, q 7 20, q 13 20, q 31 50, q 41 50, false, 2, q 7 50⟩,
    ⟨0, q 7 20, q 13 20, q 41 50, q 1 1, false, 2, q 2 25⟩,
    ⟨1, q 7 20, q 13 20, q 2 3, q 41 50, false, 2, q 3 25⟩,
    ⟨1, q 7 20, q 13 20, q 41 50, q 1 1, false, 2, q 2 25⟩,
    ⟨2, q 7 20, q 13 20, q 3 5, q 33 50, true, 2, q (-7) 50⟩,
    ⟨2, q 7 20, q 13 20, q 33 50, q 43 50, false, 1, q 7 50⟩,
    ⟨2, q 7 20, q 13 20, q 43 50, q 1 1, false, 1, q 3 50⟩ ]

private def primeBoxes4 : List RatBox :=
  [ ⟨3, q 7 20, q 13 20, q 5 11, q 1 2, true, 1, q (-7) 50⟩,
    ⟨3, q 7 20, q 13 20, q 1 2, q 27 50, false, 1, q 1 10⟩,
    ⟨3, q 7 20, q 13 20, q 27 50, q 33 50, false, 1, q 3 25⟩,
    ⟨3, q 7 20, q 13 20, q 33 50, q 1 1, false, 1, q 4 25⟩,
    ⟨4, q 7 20, q 13 20, q 11 17, q 49 50, false, 1, q 4 25⟩,
    ⟨4, q 7 20, q 13 20, q 49 50, q 1 1, false, 1, q 0 1⟩ ]

private def primeBoxes5 : List RatBox :=
  [ ⟨0, q 13 20, q 1 1, q 1 2, q 31 50, true, 1, q (-9) 50⟩,
    ⟨0, q 13 20, q 1 1, q 31 50, q 18 25, false, 2, q 3 25⟩,
    ⟨0, q 13 20, q 1 1, q 18 25, q 49 50, false, 2, q 7 50⟩,
    ⟨0, q 13 20, q 1 1, q 49 50, q 1 1, false, 2, q 0 1⟩,
    ⟨1, q 13 20, q 1 1, q 2 3, q 39 50, true, 2, q (-3) 25⟩,
    ⟨1, q 13 20, q 1 1, q 39 50, q 1 1, false, 2, q 1 10⟩,
    ⟨2, q 13 20, q 1 1, q 3 5, q 7 10, true, 2, q (-3) 25⟩,
    ⟨2, q 13 20, q 1 1, q 7 10, q 43 50, false, 2, q 3 25⟩,
    ⟨2, q 13 20, q 1 1, q 43 50, q 1 1, false, 2, q 3 50⟩ ]

private def primeBoxes6 : List RatBox :=
  [ ⟨3, q 13 20, q 1 1, q 5 11, q 27 50, true, 2, q (-7) 50⟩,
    ⟨3, q 13 20, q 1 1, q 27 50, q 14 25, false, 2, q 1 10⟩,
    ⟨3, q 13 20, q 1 1, q 14 25, q 31 50, false, 1, q 3 25⟩,
    ⟨3, q 13 20, q 1 1, q 31 50, q 41 50, false, 1, q 7 50⟩,
    ⟨3, q 13 20, q 1 1, q 41 50, q 1 1, false, 1, q 2 25⟩,
    ⟨4, q 13 20, q 1 1, q 11 17, q 9 10, false, 1, q 7 50⟩,
    ⟨4, q 13 20, q 1 1, q 9 10, q 1 1, false, 1, q 1 25⟩ ]

private def primeBoxes : List RatBox :=
  primeBoxes1 ++ primeBoxes2 ++ primeBoxes3 ++ primeBoxes4 ++ primeBoxes5 ++ primeBoxes6

private theorem xorCover_ok : checkCoverQ .xor (q 9 25) xorTSplits xorBoxes = true := by
  decide

private theorem shiftBoxesA_ok : shiftBoxesA.all (checkBoxQ .shift (q 189 500)) = true := by
  decide

private theorem shiftBoxesB_ok : shiftBoxesB.all (checkBoxQ .shift (q 189 500)) = true := by
  decide

private theorem shiftTSeg_ok : checkTSeg .shift shiftBoxes (q 0 1) [q 3 10, q 1 1] = true := by
  decide

private theorem shiftCover_ok : checkCoverQ .shift (q 189 500) shiftTSplits shiftBoxes = true := by
  have hq0 : q 0 1 = f0 := by decide
  unfold checkCoverQ shiftTSplits
  dsimp only
  rw [hq0, decide_eq_true rfl, Bool.true_and,
    show checkTSeg .shift shiftBoxes f0 [q 3 10, q 1 1] = true from hq0 ▸ shiftTSeg_ok,
    Bool.and_true, shiftBoxes, List.all_append, shiftBoxesA_ok, shiftBoxesB_ok]
  rfl

private theorem primeBoxes1_ok : primeBoxes1.all (checkBoxQ .prime (q 189 500)) = true := by
  decide

private theorem primeBoxes2_ok : primeBoxes2.all (checkBoxQ .prime (q 189 500)) = true := by
  decide

private theorem primeBoxes3_ok : primeBoxes3.all (checkBoxQ .prime (q 189 500)) = true := by
  decide

private theorem primeBoxes4_ok : primeBoxes4.all (checkBoxQ .prime (q 189 500)) = true := by
  decide

private theorem primeBoxes5_ok : primeBoxes5.all (checkBoxQ .prime (q 189 500)) = true := by
  decide

private theorem primeBoxes6_ok : primeBoxes6.all (checkBoxQ .prime (q 189 500)) = true := by
  decide

private theorem primeTSeg_ok :
    checkTSeg .prime primeBoxes (q 0 1) [q 3 20, q 7 20, q 13 20, q 1 1] = true := by
  decide

private theorem primeCover_ok : checkCoverQ .prime (q 189 500) primeTSplits primeBoxes = true := by
  have hq0 : q 0 1 = f0 := by decide
  unfold checkCoverQ primeTSplits
  dsimp only
  rw [hq0, decide_eq_true rfl, Bool.true_and,
    show checkTSeg .prime primeBoxes f0 [q 3 20, q 7 20, q 13 20, q 1 1] = true from
      hq0 ▸ primeTSeg_ok,
    Bool.and_true, primeBoxes, List.all_append, List.all_append, List.all_append, List.all_append,
    List.all_append, primeBoxes1_ok, primeBoxes2_ok, primeBoxes3_ok, primeBoxes4_ok,
    primeBoxes5_ok, primeBoxes6_ok]
  rfl

/-- **Single-iteration accuracy bound for `ℋ_xor`**: whenever `F.projectedCount ≥ pactThreshNat ε`,
a single iteration of `pact` using `ℋ_xor` fails to return a `(1 + ε)`-approximation with
probability at most `9 / 25 = 0.36`. -/
public theorem singleIter_fail_prob_xor {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) {ε : ℝ} (hε : 0 < ε)
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w .xor (pactMaxDepth w))).toOuterMeasure
      {seed : IterSeed w .xor (pactMaxDepth w) |
        ¬ IsApproxCount F.projectedCount ε
          ((pactSingleIter F oracle ε .xor (pactMaxDepth w) seed).1 : ℝ)}).toReal ≤
      (9 / 25 : ℝ) := by
  have h := singleIter_fail_prob_le_of_cover F oracle hε hlarge xorCover_ok
  refine h.trans_eq ?_
  unfold q
  rw [Frac.toReal_mkQ 9 (by decide)]
  norm_num

/-- **Single-iteration accuracy bound for `ℋ_shift`**: whenever
`F.projectedCount ≥ pactThreshNat ε`, a single iteration of `pact` using `ℋ_shift` fails to return
a `(1 + ε)`-approximation with probability at most `189 / 500 = 0.378`. -/
public theorem singleIter_fail_prob_shift {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) {ε : ℝ} (hε : 0 < ε)
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w .shift (pactMaxDepth w))).toOuterMeasure
      {seed : IterSeed w .shift (pactMaxDepth w) |
        ¬ IsApproxCount F.projectedCount ε
          ((pactSingleIter F oracle ε .shift (pactMaxDepth w) seed).1 : ℝ)}).toReal ≤
      (189 / 500 : ℝ) := by
  have h := singleIter_fail_prob_le_of_cover F oracle hε hlarge shiftCover_ok
  refine h.trans_eq ?_
  unfold q
  rw [Frac.toReal_mkQ 189 (by decide)]
  norm_num

/-- **Single-iteration accuracy bound for `ℋ_prime`**: whenever
`F.projectedCount ≥ pactThreshNat ε`, a single iteration of `pact` using `ℋ_prime` fails to return
a `(1 + ε)`-approximation with probability at most `189 / 500 = 0.378`. -/
public theorem singleIter_fail_prob_prime {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) {ε : ℝ} (hε : 0 < ε)
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w .prime (pactMaxDepth w))).toOuterMeasure
      {seed : IterSeed w .prime (pactMaxDepth w) |
        ¬ IsApproxCount F.projectedCount ε
          ((pactSingleIter F oracle ε .prime (pactMaxDepth w) seed).1 : ℝ)}).toReal ≤
      (189 / 500 : ℝ) := by
  have h := singleIter_fail_prob_le_of_cover F oracle hε hlarge primeCover_ok
  refine h.trans_eq ?_
  unfold q
  rw [Frac.toReal_mkQ 189 (by decide)]
  norm_num

end SingleIterCertificates

end Papers.arxiv_2507_18612
