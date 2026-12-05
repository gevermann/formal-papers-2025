module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Integer Square Root and Fixed-Point Natural Logarithm

This module provides the two numerical polynomial-time subroutines required to make the
Product-Partition-to-UJSSP reduction of Theorem 3 (`thm:comp`, Section 3.3 of `arXiv:2511.17105`)
strictly polynomial-time on rational Turing-machine encodings (`encNat`, `encUnary`, `encRat`):

1. **Integer square root (`natSqrt`, `computableInPolyTime_natSqrt`)**: binary search over
   `[0, n + 1]` in `n.size + 1` steps, proving `ComputableInPolyTime Nat.sqrt encNat encNat`.
2. **Fixed-point natural logarithm (`approxLn`, `computableInPolyTime_approxLn`)**: binary range
   reduction `x = 2 ^ k * (x / 2 ^ k)` followed by fixed-point evaluation of the `artanh` series
   `ln((1 + u) / (1 - u)) = 2 ∑ u^{2m+1} / (2m+1)` for `u = (p - q) / (p + q) ∈ [0, 1/3]`. The
   Mean Value Theorem gives an elementary one-sided error bound `0 ≤ Real.log x - approxLn x B ≤
   2 ^ (-B)` in time polynomial in `x.size + B`.

## Main definitions

* `Papers.arxiv_2511_17105.natSqrtStep`, `Papers.arxiv_2511_17105.natSqrt`: binary-search
  integer square root.
* `Papers.arxiv_2511_17105.approxLnRatio`: fixed-point rational lower approximation to `ln(p/q)`
  for `1 ≤ q ≤ p ≤ 2 * q`.
* `Papers.arxiv_2511_17105.approxLn`: polynomial-time rational lower approximation to `Real.log x`
  accurate to `2 ^ (-B)`.

## Main results

* `Papers.arxiv_2511_17105.natSqrt_eq`,
  `Papers.arxiv_2511_17105.computableInPolyTime_natSqrt`: `Nat.sqrt` is computable in polynomial
  time on binary naturals.
* `Papers.arxiv_2511_17105.approxLn_nonneg`, `Papers.arxiv_2511_17105.approxLn_error`,
  `Papers.arxiv_2511_17105.computableInPolyTime_approxLn`: nonnegativity, one-sided `2 ^ (-B)`
  error bound, and polynomial-time computability of `approxLn`.
-/

public section

namespace Papers.arxiv_2511_17105

open Turing.MultiTapeTM ComputableInPolyTime

private theorem length_encNat_eq (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem length_encUnary_eq (n : ℕ) : (encUnary n).length = n := by
  simp [encUnary_apply]

attribute [local irreducible] encRat encIntBin encNat encUnary

/-! ### Polynomial-time integer square root -/

/-- One binary-search step maintaining `lo ^ 2 ≤ n < hi ^ 2`. -/
def natSqrtStep (n : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  if state.1 + 1 < state.2 then
    if ((state.1 + state.2) / 2) * ((state.1 + state.2) / 2) ≤ n then
      ((state.1 + state.2) / 2, state.2)
    else
      (state.1, (state.1 + state.2) / 2)
  else
    state

/-- Integer square root computed by `n.size + 1` steps of binary search on `[0, n + 1]`. -/
def natSqrt (n : ℕ) : ℕ :=
  ((natSqrtStep n)^[n.size + 1] (0, n + 1)).1

private theorem computableInPolyTime_natSqrtStep :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => natSqrtStep p.1 p.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
  let encIn := encPair encNat (encPair encNat encNat)
  have hn : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) encIn encNat := fst _ _
  have hlo : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) encIn encNat := (snd _ _).fst'
  have hhi : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) encIn encNat := (snd _ _).snd'
  have hcond : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 + 1 < p.2.2))
      encIn encBool :=
    binary_lt' (binary_add' hlo (const 1)) hhi
  have hmid : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => (p.2.1 + p.2.2) / 2) encIn encNat :=
    binary_div' (binary_add' hlo hhi) (const 2)
  have hsq : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) =>
        decide (((p.2.1 + p.2.2) / 2) * ((p.2.1 + p.2.2) / 2) ≤ p.1))
      encIn encBool :=
    binary_le' (binary_mul' hmid hmid) hn
  have hinner : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) =>
        if ((p.2.1 + p.2.2) / 2) * ((p.2.1 + p.2.2) / 2) ≤ p.1 then
          ((p.2.1 + p.2.2) / 2, p.2.2)
        else
          (p.2.1, (p.2.1 + p.2.2) / 2))
      encIn (encPair encNat encNat) :=
    (hsq.ite' (hmid.prod hhi) (hlo.prod hmid)).of_enc_eq fun p => by
      simp only [decide_eq_true_eq]
  exact (hcond.ite' hinner (snd _ _)).of_enc_eq fun p => by
    simp only [natSqrtStep, decide_eq_true_eq]

private theorem natSqrt_loop_spec :
    ComputableInPolyTime (fun n : ℕ => (natSqrtStep n)^[n.size + 1] (0, n + 1))
      encNat (encPair encNat encNat) ∧
    ∀ n : ℕ,
      let st := (natSqrtStep n)^[n.size + 1] (0, n + 1)
      st.1 * st.1 ≤ n ∧ n < st.2 * st.2 ∧ st.1 < st.2 ∧ st.2 ≤ n + 1 ∧
        2 ^ (n.size + 1) * (st.2 - st.1 - 1) < n + 1 := by
  refine iterateWith_spec
    (par := id) (count := fun n : ℕ => n.size + 1) (init := fun n : ℕ => (0, n + 1))
    (step := natSqrtStep) id' (unary_add' binary_size (const 1))
    ((const 0).prod (binary_add' id' (const 1))) computableInPolyTime_natSqrtStep
    (fun n i st =>
      st.1 * st.1 ≤ n ∧ n < st.2 * st.2 ∧ st.1 < st.2 ∧ st.2 ≤ n + 1 ∧
        2 ^ i * (st.2 - st.1 - 1) < n + 1)
    (fun n => ⟨by simp, by nlinarith, by omega, le_rfl, by simp⟩)
    (fun n i st _ h => by
      obtain ⟨hlo2, hhi2, hlt, hle, hgap⟩ := h
      unfold natSqrtStep
      dsimp only [id_eq]
      split_ifs with hcond hsq
      · set mid := (st.1 + st.2) / 2
        have hmid_lt : mid < st.2 := by omega
        have h2 : 2 * (st.2 - mid - 1) ≤ st.2 - st.1 - 1 := by omega
        refine ⟨hsq, hhi2, hmid_lt, hle, ?_⟩
        calc
          2 ^ (i + 1) * (st.2 - mid - 1) = 2 ^ i * (2 * (st.2 - mid - 1)) := by ring
          _ ≤ 2 ^ i * (st.2 - st.1 - 1) := Nat.mul_le_mul_left _ h2
          _ < n + 1 := hgap
      · set mid := (st.1 + st.2) / 2
        have hlo_lt : st.1 < mid := by omega
        have hmid_le : mid ≤ n + 1 := by omega
        have h2 : 2 * (mid - st.1 - 1) ≤ st.2 - st.1 - 1 := by omega
        refine ⟨hlo2, Nat.lt_of_not_ge hsq, hlo_lt, hmid_le, ?_⟩
        calc
          2 ^ (i + 1) * (mid - st.1 - 1) = 2 ^ i * (2 * (mid - st.1 - 1)) := by ring
          _ ≤ 2 ^ i * (st.2 - st.1 - 1) := Nat.mul_le_mul_left _ h2
          _ < n + 1 := hgap
      · have hzero : st.2 - st.1 - 1 = 0 := by omega
        exact ⟨hlo2, hhi2, hlt, hle, by simp [hzero]⟩)
    (size := fun n => 3 * (n.size + 2) + 1)
    (by
      refine PolyBounded.of_forall_le 7 1 fun n => ?_
      rw [length_encNat_eq]
      ring_nf
      omega)
    (fun n i st _ h => by
      obtain ⟨_, _, hlt, hle, _⟩ := h
      have h1sz : (1 : ℕ).size = 1 := by decide
      have h1 : st.1.size ≤ n.size + 2 := by
        have := (Nat.size_le_size (by omega : st.1 ≤ n + 1)).trans (Nat.size_add_le n 1)
        omega
      have h2 : st.2.size ≤ n.size + 2 := by
        have := (Nat.size_le_size hle).trans (Nat.size_add_le n 1)
        omega
      simp only [length_encPair, length_encNat_eq]
      omega)

/-- `natSqrt` agrees with `Nat.sqrt` on every natural number. -/
theorem natSqrt_eq (n : ℕ) : natSqrt n = Nat.sqrt n := by
  have hspec := natSqrt_loop_spec.2 n
  dsimp only at hspec
  obtain ⟨hlo2, hhi2, hlt, _, hgap⟩ := hspec
  set st := (natSqrtStep n)^[n.size + 1] (0, n + 1)
  have hpow : n + 1 ≤ 2 ^ (n.size + 1) := by
    have hlt' : n < 2 ^ n.size := Nat.lt_size_self n
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    omega
  have hdiff : st.2 - st.1 - 1 = 0 := by
    by_contra hne
    have h1 : 1 ≤ st.2 - st.1 - 1 := Nat.pos_of_ne_zero hne
    have := Nat.mul_le_mul_left (2 ^ (n.size + 1)) h1
    omega
  have hhi_eq : st.2 = st.1 + 1 := by omega
  rw [hhi_eq] at hhi2
  have hle_sqrt : st.1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo2
  have hsqrt_lt : Nat.sqrt n < st.1 + 1 := Nat.sqrt_lt.mpr hhi2
  change st.1 = Nat.sqrt n
  omega

/-- `Nat.sqrt` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_natSqrt : ComputableInPolyTime Nat.sqrt encNat encNat := by
  have h : ComputableInPolyTime natSqrt encNat encNat := natSqrt_loop_spec.1.fst'
  exact h.of_enc_eq fun n => congrArg encNat (natSqrt_eq n).symm

/-! ### Elementary `artanh` Taylor remainder bound via Mean Value Theorem -/

/-- Partial sum of `(1 - t^2) * ∑_{m < K} t^(2m) = 1 - t^(2K)`. -/
private theorem geom_sum_sq (t : ℝ) (K : ℕ) :
    (1 - t ^ 2) * ∑ m ∈ Finset.range K, t ^ (2 * m) = 1 - t ^ (2 * K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Truncation error of `2 ∑_{m < K} u^(2m+1)/(2m+1)` for `Real.log ((1 + u)/(1 - u))` on
`u ∈ [0, 1/3]`. -/
private theorem log_artanh_truncation_bound {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) (K : ℕ) :
    0 ≤ Real.log ((1 + u) / (1 - u)) -
        2 * ∑ m ∈ Finset.range K, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ∧
      Real.log ((1 + u) / (1 - u)) -
        2 * ∑ m ∈ Finset.range K, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ≤
        ((1 : ℝ) / 9) ^ K := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp only [add_zero, sub_zero, div_one, Real.log_one, zero_pow (Nat.succ_ne_zero _),
      zero_div, Finset.sum_const_zero, mul_zero, sub_self, le_refl, true_and]
    positivity
  · let g : ℝ → ℝ := fun t =>
      Real.log (1 + t) - Real.log (1 - t) -
        2 * ∑ m ∈ Finset.range K, t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g (2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht3 : t ≤ 1 / 3 := ht.2.trans hu3
      have h1pt : 1 + t ≠ 0 := by linarith
      have h1mt : 1 - t ≠ 0 := by linarith
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
      have hlog1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1pt
      have hlog2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).log h1mt
      have hterm : ∀ m ∈ Finset.range K,
          HasDerivAt (fun s : ℝ => s ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) (t ^ (2 * m)) t := by
        intro m _
        have hpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hpow := (hasDerivAt_pow (2 * m + 1) t).div_const ((2 * m + 1 : ℕ) : ℝ)
        convert hpow using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hpos]
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ m ∈ Finset.range K, s ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
          (∑ m ∈ Finset.range K, t ^ (2 * m)) t :=
        HasDerivAt.fun_sum hterm
      have hcomb := (hlog1.sub hlog2).sub (hsum.const_mul 2)
      convert hcomb using 1
      have hgeom := geom_sum_sq t K
      field_simp [h1pt, h1mt, h1mt2]
      nlinarith [hgeom]
    have hcont : ContinuousOn g (Set.Icc 0 u) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    have hmvt := exists_hasDerivAt_eq_slope g (fun t => 2 * t ^ (2 * K) / (1 - t ^ 2)) hupos
      hcont (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hg0 : g 0 = 0 := by
      simp [g]
    have hgu : g u = u * (2 * c ^ (2 * K) / (1 - c ^ 2)) := by
      rw [hg0, sub_zero, sub_zero] at hslope
      have hu_ne : u ≠ 0 := hupos.ne'
      field_simp [hu_ne] at hslope
      rw [← hslope]
      ring
    have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
      Real.log_div (by linarith) (by linarith)
    change 0 ≤ Real.log ((1 + u) / (1 - u)) -
        2 * ∑ m ∈ Finset.range K, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ∧ _
    rw [hlog_eq]
    change 0 ≤ g u ∧ g u ≤ ((1 : ℝ) / 9) ^ K
    rw [hgu]
    have hc0 : 0 ≤ c := hc.1.le
    have hc3 : c ≤ 1 / 3 := hc.2.le.trans hu3
    have hden_ge : (8 : ℝ) / 9 ≤ 1 - c ^ 2 := by nlinarith
    have hden_pos : (0 : ℝ) < 1 - c ^ 2 := by linarith
    have hcpow : c ^ (2 * K) ≤ ((1 : ℝ) / 9) ^ K := by
      calc
        c ^ (2 * K) = (c ^ 2) ^ K := by rw [pow_mul]
        _ ≤ ((1 : ℝ) / 9) ^ K := pow_le_pow_left₀ (sq_nonneg c) (by nlinarith) K
    have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 9) ^ K := by positivity
    constructor
    · positivity
    · have hfrac : 2 * c ^ (2 * K) / (1 - c ^ 2) ≤ (9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ K := by
        rw [div_le_iff₀ hden_pos]
        have hstep1 : 2 * c ^ (2 * K) ≤ 2 * ((1 : ℝ) / 9) ^ K := by linarith
        have hstep2 : 2 * ((1 : ℝ) / 9) ^ K ≤ (9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ K * (1 - c ^ 2) := by
          have : (8 / 9 : ℝ) * ((9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ K) ≤
              (1 - c ^ 2) * ((9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ K) :=
            mul_le_mul_of_nonneg_right hden_ge (by positivity)
          linarith
        linarith
      have hmul : u * (2 * c ^ (2 * K) / (1 - c ^ 2)) ≤
          (1 / 3 : ℝ) * ((9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ K) :=
        mul_le_mul hu3 hfrac (by positivity) (by norm_num)
      linarith

/-! ### Polynomial-time fixed-point natural logarithm -/

/-- One fixed-point iteration of the `artanh` series. State is `(m, acc, cur)` where `m` is the
unary term index, `acc` accumulates `⌊2^P * u^(2m+1) / (2m+1)⌋`, and `cur` tracks
`⌊2^P * u^(2m+1)⌋`. -/
def lnRatioStep (numSq denSq : ℕ) (state : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (state.1 + 1, state.2.1 + state.2.2 / (2 * state.1 + 1), (state.2.2 * numSq) / denSq)

/-- Fixed-point rational lower approximation to `Real.log (p / q)` for `1 ≤ q ≤ p ≤ 2 * q`,
accurate to `2 ^ (-B)`. -/
def approxLnRatio (p q B : ℕ) : ℚ :=
  let P := 2 * B + 6
  let scale := 2 ^ P
  let num := p - q
  let den := p + q
  let init : ℕ × (ℕ × ℕ) := (0, (0, (scale * num) / den))
  let fin := (lnRatioStep (num * num) (den * den))^[B + 2] init
  ((2 * fin.2.1 : ℕ) : ℚ) / (scale : ℚ)

/-- Fixed-point rational lower approximation to `Real.log x` accurate to `2 ^ (-B)`. -/
def approxLn (x B : ℕ) : ℚ :=
  if x = 0 then 0
  else
    let k := Nat.log 2 x
    let B' := B + k + 2
    (k : ℚ) * approxLnRatio 2 1 B' + approxLnRatio x (2 ^ k) B'

/-- `approxLnRatio` is always nonnegative. -/
theorem approxLnRatio_nonneg (p q B : ℕ) : 0 ≤ approxLnRatio p q B := by
  unfold approxLnRatio
  positivity

/-- `approxLn` is always nonnegative. -/
theorem approxLn_nonneg (x B : ℕ) : 0 ≤ approxLn x B := by
  unfold approxLn
  split_ifs
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (approxLnRatio_nonneg _ _ _))
      (approxLnRatio_nonneg _ _ _)

private theorem computableInPolyTime_lnRatioStep :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => lnRatioStep x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) (encPair encUnary (encPair encNat encNat)))
      (encPair encUnary (encPair encNat encNat)) := by
  let encIn := encPair (encPair encNat encNat) (encPair encUnary (encPair encNat encNat))
  have hnumSq : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.1.1) encIn encNat :=
    (fst _ _).fst'
  have hdenSq : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.1.2) encIn encNat :=
    (fst _ _).snd'
  have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.2.1) encIn encUnary :=
    (snd _ _).fst'
  have hacc : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.2.2.1) encIn encNat :=
    (snd _ _).snd'.fst'
  have hcur : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.2.2.2) encIn encNat :=
    (snd _ _).snd'.snd'
  have hm1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.2.1 + 1)
      encIn encUnary :=
    unary_add' hm (const 1)
  have h2m1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => 2 * x.2.1 + 1)
      encIn encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 2) hm) (const 1))
  have hacc' : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => x.2.2.1 + x.2.2.2 / (2 * x.2.1 + 1)) encIn encNat :=
    binary_add' hacc (binary_div' hcur h2m1)
  have hcur' : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => (x.2.2.2 * x.1.1) / x.1.2) encIn encNat :=
    binary_div' (binary_mul' hcur hnumSq) hdenSq
  unfold lnRatioStep
  exact hm1.prod (hacc'.prod hcur')

private theorem approxLnRatio_loop_spec :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let num := x.1.1 - x.1.2
        let den := x.1.1 + x.1.2
        let scale := 2 ^ (2 * x.2 + 6)
        (lnRatioStep (num * num) (den * den))^[x.2 + 2] (0, (0, (scale * num) / den)))
      (encPair (encPair encNat encNat) encUnary)
      (encPair encUnary (encPair encNat encNat)) := by
  let encIn := encPair (encPair encNat encNat) encUnary
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) encIn encNat := (fst _ _).fst'
  have hq : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) encIn encNat := (fst _ _).snd'
  have hB : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encIn encUnary := snd _ _
  have hnum : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1 - x.1.2) encIn encNat :=
    binary_sub' hp hq
  have hden : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2) encIn encNat :=
    binary_add' hp hq
  have hpar : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => ((x.1.1 - x.1.2) * (x.1.1 - x.1.2),
        (x.1.1 + x.1.2) * (x.1.1 + x.1.2)))
      encIn (encPair encNat encNat) :=
    (binary_mul' hnum hnum).prod (binary_mul' hden hden)
  have hP : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => 2 * x.2 + 6) encIn encUnary :=
    unary_add' (unary_mul' (const 2) hB) (const 6)
  have hscale : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => 2 ^ (2 * x.2 + 6)) encIn encNat :=
    binary_two_pow.comp hP
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        (0, (0, (2 ^ (2 * x.2 + 6) * (x.1.1 - x.1.2)) / (x.1.1 + x.1.2))))
      encIn (encPair encUnary (encPair encNat encNat)) :=
    (const 0).prod ((const 0).prod (binary_div' (binary_mul' hscale hnum) hden))
  have hcount : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2 + 2) encIn encUnary :=
    unary_add' hB (const 2)
  refine (iterateWith_spec
    (par := fun x : (ℕ × ℕ) × ℕ =>
      ((x.1.1 - x.1.2) * (x.1.1 - x.1.2), (x.1.1 + x.1.2) * (x.1.1 + x.1.2)))
    (count := fun x : (ℕ × ℕ) × ℕ => x.2 + 2)
    (init := fun x : (ℕ × ℕ) × ℕ =>
      (0, (0, (2 ^ (2 * x.2 + 6) * (x.1.1 - x.1.2)) / (x.1.1 + x.1.2))))
    (step := fun par st => lnRatioStep par.1 par.2 st)
    hpar hcount hinit computableInPolyTime_lnRatioStep
    (fun x i st =>
      st.1 = i ∧ st.2.2 ≤ 2 ^ (2 * x.2 + 6) ∧ st.2.1 ≤ i * 2 ^ (2 * x.2 + 6))
    (fun x => by
      refine ⟨rfl, ?_, by simp⟩
      by_cases hd : x.1.1 + x.1.2 = 0
      · simp [hd]
      · refine Nat.div_le_of_le_mul ?_
        have hle : x.1.1 - x.1.2 ≤ x.1.1 + x.1.2 := by omega
        calc
          2 ^ (2 * x.2 + 6) * (x.1.1 - x.1.2) ≤ 2 ^ (2 * x.2 + 6) * (x.1.1 + x.1.2) :=
            Nat.mul_le_mul_left _ hle
          _ = (x.1.1 + x.1.2) * 2 ^ (2 * x.2 + 6) := Nat.mul_comm _ _)
    (fun x i st _ h => by
      obtain ⟨hm, hcur, hacc⟩ := h
      unfold lnRatioStep
      dsimp only
      refine ⟨by omega, ?_, ?_⟩
      · by_cases hd : (x.1.1 + x.1.2) * (x.1.1 + x.1.2) = 0
        · simp [hd]
        · refine Nat.div_le_of_le_mul ?_
          have hle : (x.1.1 - x.1.2) * (x.1.1 - x.1.2) ≤ (x.1.1 + x.1.2) * (x.1.1 + x.1.2) :=
            Nat.mul_le_mul (by omega) (by omega)
          calc
            st.2.2 * ((x.1.1 - x.1.2) * (x.1.1 - x.1.2))
                ≤ 2 ^ (2 * x.2 + 6) * ((x.1.1 + x.1.2) * (x.1.1 + x.1.2)) :=
              Nat.mul_le_mul hcur hle
            _ = (x.1.1 + x.1.2) * (x.1.1 + x.1.2) * 2 ^ (2 * x.2 + 6) := Nat.mul_comm _ _
      · have hdiv : st.2.2 / (2 * st.1 + 1) ≤ st.2.2 := Nat.div_le_self _ _
        have h1 : st.2.1 + st.2.2 / (2 * st.1 + 1) ≤
            i * 2 ^ (2 * x.2 + 6) + 2 ^ (2 * x.2 + 6) := by omega
        simpa only [Nat.succ_mul] using h1)
    (size := fun x => 16 * (x.2 + 10))
    (by
      have hBle : ∀ x : (ℕ × ℕ) × ℕ, x.2 ≤ (encIn x).length := fun x => by
        simpa only [length_encUnary_eq] using
          length_le_encPair_right (encPair encNat encNat) encUnary x
      refine PolyBounded.of_forall_le 160 1 fun x => ?_
      have := hBle x
      ring_nf
      omega)
    (fun x i st hi h => by
      obtain ⟨hm, hcur, hacc⟩ := h
      have hcur_sz : st.2.2.size ≤ 2 * x.2 + 7 := by
        refine Nat.size_le.mpr ?_
        have hlt : 2 ^ (2 * x.2 + 6) < 2 ^ (2 * x.2 + 7) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact lt_of_le_of_lt hcur hlt
      have hacc_sz : st.2.1.size ≤ (x.2 + 2) + (2 * x.2 + 7) := by
        refine Nat.size_le.mpr ?_
        have h1 : st.2.1 ≤ (x.2 + 2) * 2 ^ (2 * x.2 + 6) :=
          hacc.trans (Nat.mul_le_mul_right _ hi)
        have h2 : x.2 + 2 < 2 ^ (x.2 + 2) := Nat.lt_two_pow_self
        calc
          st.2.1 ≤ (x.2 + 2) * 2 ^ (2 * x.2 + 6) := h1
          _ < 2 ^ (x.2 + 2) * 2 ^ (2 * x.2 + 7) :=
            Nat.mul_lt_mul_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
              (by positivity)
          _ = 2 ^ ((x.2 + 2) + (2 * x.2 + 7)) := (pow_add 2 _ _).symm
      simp only [length_encPair, length_encUnary_eq, length_encNat_eq]
      omega)).1

/-- `approxLnRatio` is computable in polynomial time. -/
theorem computableInPolyTime_approxLnRatio :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => approxLnRatio x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) encUnary) encRat := by
  let encIn := encPair (encPair encNat encNat) encUnary
  have hB : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encIn encUnary := snd _ _
  have hacc : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let num := x.1.1 - x.1.2
        let den := x.1.1 + x.1.2
        let scale := 2 ^ (2 * x.2 + 6)
        ((lnRatioStep (num * num) (den * den))^[x.2 + 2] (0, (0, (scale * num) / den))).2.1)
      encIn encNat :=
    approxLnRatio_loop_spec.snd'.fst'
  have h2acc : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ =>
        let num := x.1.1 - x.1.2
        let den := x.1.1 + x.1.2
        let scale := 2 ^ (2 * x.2 + 6)
        2 * ((lnRatioStep (num * num) (den * den))^[x.2 + 2] (0, (0, (scale * num) / den))).2.1)
      encIn encNat :=
    binary_mul' (const 2) hacc
  have hscale : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => 2 ^ (2 * x.2 + 6)) encIn encNat :=
    binary_two_pow.comp (unary_add' (unary_mul' (const 2) hB) (const 6))
  unfold approxLnRatio
  exact rat_div' (rat_natCast.comp h2acc) (rat_natCast.comp hscale)

/-- `approxLn` is computable in polynomial time in `(x, B)` with `x` in binary and `B` in unary. -/
theorem computableInPolyTime_approxLn :
    ComputableInPolyTime (fun p : ℕ × ℕ => approxLn p.1 p.2)
      (encPair encNat encUnary) encRat := by
  let encIn := encPair encNat encUnary
  have hx : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encNat := fst _ _
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encUnary := snd _ _
  have hzero : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = 0)) encIn encBool :=
    decide_eq' hx (const 0)
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 p.1) encIn encUnary :=
    binary_log_two.comp hx
  have hk_bin : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 p.1) encIn encNat :=
    unary_to_binary.comp hk
  have hk_rat : ComputableInPolyTime (fun p : ℕ × ℕ => ((Nat.log 2 p.1 : ℕ) : ℚ)) encIn encRat :=
    rat_natCast.comp hk_bin
  have hB' : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + Nat.log 2 p.1 + 2) encIn encUnary :=
    unary_add' (unary_add' hB hk) (const 2)
  have h2k : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ Nat.log 2 p.1) encIn encNat :=
    binary_two_pow.comp hk
  have h21 : ComputableInPolyTime (fun _ : ℕ × ℕ => (2, 1)) encIn (encPair encNat encNat) :=
    (const 2).prod (const 1)
  have hln2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => approxLnRatio 2 1 (p.2 + Nat.log 2 p.1 + 2)) encIn encRat :=
    (computableInPolyTime_approxLnRatio.comp (h21.prod hB')).of_enc_eq fun _ => rfl
  have hlnrem : ComputableInPolyTime
      (fun p : ℕ × ℕ => approxLnRatio p.1 (2 ^ Nat.log 2 p.1) (p.2 + Nat.log 2 p.1 + 2))
      encIn encRat :=
    (computableInPolyTime_approxLnRatio.comp ((hx.prod h2k).prod hB')).of_enc_eq fun _ => rfl
  have hbranch : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((Nat.log 2 p.1 : ℕ) : ℚ) * approxLnRatio 2 1 (p.2 + Nat.log 2 p.1 + 2) +
          approxLnRatio p.1 (2 ^ Nat.log 2 p.1) (p.2 + Nat.log 2 p.1 + 2))
      encIn encRat :=
    rat_add' (rat_mul' hk_rat hln2) hlnrem
  exact (hzero.ite' (const 0) hbranch).of_enc_eq fun p => by
    simp only [approxLn, decide_eq_true_eq]

/-- Fixed-point loop error invariant for `lnRatioStep`. -/
private theorem lnRatioStep_error_invariant {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (P : ℕ) :
    let num := p - q
    let den := p + q
    let scale := 2 ^ P
    let u : ℝ := (num : ℝ) / (den : ℝ)
    ∀ i : ℕ,
      let st := (lnRatioStep (num * num) (den * den))^[i] (0, (0, (scale * num) / den))
      st.1 = i ∧
      0 ≤ (scale : ℝ) * u ^ (2 * i + 1) - (st.2.2 : ℝ) ∧
      (scale : ℝ) * u ^ (2 * i + 1) - (st.2.2 : ℝ) ≤ (i + 1 : ℝ) ∧
      0 ≤ (scale : ℝ) *
          (∑ m ∈ Finset.range i, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) - (st.2.1 : ℝ) ∧
      (scale : ℝ) *
          (∑ m ∈ Finset.range i, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) - (st.2.1 : ℝ) ≤
        2 * (i : ℝ) := by
  intro num den scale u i
  have hden_pos : (0 : ℝ) < (den : ℝ) := by
    have : 0 < den := by omega
    exact Nat.cast_pos.mpr this
  have hden2_pos : (0 : ℝ) < ((den * den : ℕ) : ℝ) := by
    have : 0 < den * den := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr this
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hu1 : u ≤ 1 := by
    rw [div_le_one hden_pos]
    exact_mod_cast (by omega : num ≤ den)
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, pow_one, Finset.range_zero,
      Finset.sum_empty, mul_zero, Nat.cast_zero, sub_self, le_refl, true_and, and_true]
    have hdiv_le : (((scale * num) / den : ℕ) : ℝ) ≤ ((scale * num : ℕ) : ℝ) / (den : ℝ) := by
      rw [le_div_iff₀ hden_pos]
      exact_mod_cast Nat.div_mul_le_self (scale * num) den
    have hdiv_gt : ((scale * num : ℕ) : ℝ) / (den : ℝ) - 1 <
        (((scale * num) / den : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos]
      have hmod := Nat.lt_div_mul_add (a := scale * num) (b := den) (by omega)
      have hcast : ((scale * num : ℕ) : ℝ) <
          ((((scale * num) / den : ℕ) : ℝ) + 1) * (den : ℝ) := by
        exact_mod_cast (by linarith : scale * num < ((scale * num) / den + 1) * den)
      exact hcast
    have hmul : (scale : ℝ) * u = ((scale * num : ℕ) : ℝ) / (den : ℝ) := by
      push_cast [u]
      ring
    rw [hmul]
    constructor <;> linarith
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (lnRatioStep (num * num) (den * den))^[i] (0, (0, (scale * num) / den))
    obtain ⟨hm, hcur_lo, hcur_hi, hacc_lo, hacc_hi⟩ := ih
    unfold lnRatioStep
    dsimp only
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · -- `0 ≤ scale * u^(2(i+1)+1) - cur'`
      have hdiv_le : (((st.2.2 * (num * num)) / (den * den) : ℕ) : ℝ) ≤
          (st.2.2 : ℝ) * u ^ 2 := by
        have h1 : (((st.2.2 * (num * num)) / (den * den) : ℕ) : ℝ) ≤
            ((st.2.2 * (num * num) : ℕ) : ℝ) / ((den * den : ℕ) : ℝ) := by
          rw [le_div_iff₀ hden2_pos]
          exact_mod_cast Nat.div_mul_le_self _ _
        have h2 : ((st.2.2 * (num * num) : ℕ) : ℝ) / ((den * den : ℕ) : ℝ) =
            (st.2.2 : ℝ) * u ^ 2 := by
          push_cast [u]
          field_simp [hden_pos.ne']
        rw [← h2]
        exact h1
      have hpow : (scale : ℝ) * u ^ (2 * (i + 1) + 1) =
          ((scale : ℝ) * u ^ (2 * i + 1)) * u ^ 2 := by
        rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
        ring
      rw [hpow]
      nlinarith [sq_nonneg u]
    · -- `scale * u^(2(i+1)+1) - cur' ≤ i + 2`
      have hdiv_gt : (st.2.2 : ℝ) * u ^ 2 - 1 <
          (((st.2.2 * (num * num)) / (den * den) : ℕ) : ℝ) := by
        have h1 : ((st.2.2 * (num * num) : ℕ) : ℝ) / ((den * den : ℕ) : ℝ) - 1 <
            (((st.2.2 * (num * num)) / (den * den) : ℕ) : ℝ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hden2_pos]
          have hmod := Nat.lt_div_mul_add (a := st.2.2 * (num * num)) (b := den * den)
            (Nat.mul_pos (by omega) (by omega))
          exact_mod_cast (by linarith :
            st.2.2 * (num * num) < ((st.2.2 * (num * num)) / (den * den) + 1) * (den * den))
        have h2 : ((st.2.2 * (num * num) : ℕ) : ℝ) / ((den * den : ℕ) : ℝ) =
            (st.2.2 : ℝ) * u ^ 2 := by
          push_cast [u]
          field_simp [hden_pos.ne']
        rwa [h2] at h1
      have hpow : (scale : ℝ) * u ^ (2 * (i + 1) + 1) =
          ((scale : ℝ) * u ^ (2 * i + 1)) * u ^ 2 := by
        rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
        ring
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      rw [hpow]
      push_cast
      nlinarith [sq_nonneg u]
    · -- `0 ≤ scale * ∑_{m < i+1} ... - acc'`
      rw [Finset.sum_range_succ, mul_add, hm, Nat.cast_add st.2.1]
      have h2i1_pos : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le : ((st.2.2 / (2 * i + 1) : ℕ) : ℝ) ≤ (st.2.2 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ h2i1_pos]
        exact_mod_cast Nat.div_mul_le_self st.2.2 (2 * i + 1)
      have hterm_le : (st.2.2 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) ≤
          (scale : ℝ) * (u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) h2i1_pos.le
      linarith
    · -- `scale * ∑_{m < i+1} ... - acc' ≤ 2 * (i + 1)`
      rw [Finset.sum_range_succ, mul_add, hm, Nat.cast_add st.2.1, Nat.cast_add i 1, Nat.cast_one]
      have h2i1_pos : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_gt : (st.2.2 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) - 1 <
          ((st.2.2 / (2 * i + 1) : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ h2i1_pos]
        have hmod := Nat.lt_div_mul_add (a := st.2.2) (b := 2 * i + 1) (by omega)
        exact_mod_cast (by linarith : st.2.2 < (st.2.2 / (2 * i + 1) + 1) * (2 * i + 1))
      have hratio_le : ((i : ℝ) + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one h2i1_pos]
        push_cast
        linarith
      have hstep_err :
          (scale : ℝ) * (u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) -
            (st.2.2 : ℝ) / ((2 * i + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [← mul_div_assoc, ← sub_div]
        exact (div_le_div_of_nonneg_right hcur_hi h2i1_pos.le).trans hratio_le
      linarith

/-- One-sided accuracy of `approxLnRatio`: for `1 ≤ q ≤ p ≤ 2 * q`,
`0 ≤ Real.log (p / q) - approxLnRatio p q B ≤ 2 ^ (-B)`. -/
theorem approxLnRatio_error {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp2q : p ≤ 2 * q) (B : ℕ) :
    0 ≤ Real.log ((p : ℝ) / (q : ℝ)) - (approxLnRatio p q B : ℝ) ∧
      Real.log ((p : ℝ) / (q : ℝ)) - (approxLnRatio p q B : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ B := by
  set num := p - q
  set den := p + q
  set P := 2 * B + 6
  set scale := 2 ^ P
  set u : ℝ := (num : ℝ) / (den : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := by positivity
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hu3 : u ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    have hnum_cast : (num : ℝ) = (p : ℝ) - (q : ℝ) := Nat.cast_sub hqp
    have hden_cast : (den : ℝ) = (p : ℝ) + (q : ℝ) := Nat.cast_add p q
    have hle : (p : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hp2q
    linarith
  have hratio : (1 + u) / (1 - u) = (p : ℝ) / (q : ℝ) := by
    have hnum_cast : (num : ℝ) = (p : ℝ) - (q : ℝ) := Nat.cast_sub hqp
    have hden_cast : (den : ℝ) = (p : ℝ) + (q : ℝ) := Nat.cast_add p q
    have h1mu : 1 - u ≠ 0 := by linarith
    dsimp only [u]
    rw [hnum_cast, hden_cast]
    field_simp [hden_pos.ne', hq_pos.ne', h1mu]
    ring
  have htrunc := log_artanh_truncation_bound hu0 hu3 (B + 2)
  rw [hratio] at htrunc
  have hinv := lnRatioStep_error_invariant hq hqp P (B + 2)
  dsimp only at hinv
  obtain ⟨_, _, _, hacc_lo, hacc_hi⟩ := hinv
  set fin := (lnRatioStep (num * num) (den * den))^[B + 2] (0, (0, (scale * num) / den))
  have hval : (approxLnRatio p q B : ℝ) = 2 * (fin.2.1 : ℝ) / (scale : ℝ) := by
    change ((((2 * fin.2.1 : ℕ) : ℚ) / (scale : ℚ) : ℚ) : ℝ) = 2 * (fin.2.1 : ℝ) / (scale : ℝ)
    simp only [Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, Rat.cast_mul,
      Rat.cast_ofNat]
  rw [hval]
  have hround_lo :
      0 ≤ 2 * ∑ m ∈ Finset.range (B + 2), u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) -
        2 * (fin.2.1 : ℝ) / (scale : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hscale_pos]
    linarith
  have hround_hi :
      2 * ∑ m ∈ Finset.range (B + 2), u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) -
        2 * (fin.2.1 : ℝ) / (scale : ℝ) ≤ 4 * ((B + 2 : ℕ) : ℝ) / (scale : ℝ) := by
    rw [le_div_iff₀ hscale_pos]
    have h1 : (2 * ∑ m ∈ Finset.range (B + 2), u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) -
        2 * (fin.2.1 : ℝ) / (scale : ℝ)) * (scale : ℝ) =
        2 * ((scale : ℝ) * ∑ m ∈ Finset.range (B + 2), u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) -
          (fin.2.1 : ℝ)) := by
      field_simp [hscale_pos.ne']
    rw [h1]
    linarith
  have h9_bound : ((1 : ℝ) / 9) ^ (B + 2) ≤ (1 : ℝ) / (2 * (2 : ℝ) ^ B) := by
    have h2le9 : (2 : ℝ) ^ B ≤ (9 : ℝ) ^ B := pow_le_pow_left₀ (by norm_num) (by norm_num) B
    have h9B : (0 : ℝ) < (9 : ℝ) ^ B := by positivity
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_add]
    norm_num
    nlinarith
  have hround_bound : 4 * ((B + 2 : ℕ) : ℝ) / (scale : ℝ) ≤ (1 : ℝ) / (2 * (2 : ℝ) ^ B) := by
    have hlt : (B + 2 : ℕ) < 2 ^ (B + 2) := Nat.lt_two_pow_self
    have hltR : ((B + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B + 2) := by exact_mod_cast hlt.le
    rw [div_le_div_iff₀ hscale_pos (by positivity)]
    have hscale_eq : (scale : ℝ) = 16 * (2 : ℝ) ^ B * (2 : ℝ) ^ (B + 2) := by
      dsimp only [scale, P]
      push_cast
      rw [show 2 * B + 6 = 4 + B + (B + 2) by omega, pow_add, pow_add]
      norm_num
    rw [hscale_eq]
    have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    nlinarith
  have hhalf :
      (1 : ℝ) / (2 * (2 : ℝ) ^ B) + (1 : ℝ) / (2 * (2 : ℝ) ^ B) = (1 : ℝ) / (2 : ℝ) ^ B := by
    ring
  constructor
  · linarith [htrunc.1, hround_lo]
  · linarith [htrunc.2, hround_hi, h9_bound, hround_bound, hhalf]

/-- One-sided accuracy of `approxLn`: for every positive integer `x ≥ 1` and precision `B`,
`0 ≤ Real.log x - approxLn x B ≤ 2 ^ (-B)`. -/
theorem approxLn_error {x : ℕ} (hx : 1 ≤ x) (B : ℕ) :
    0 ≤ Real.log (x : ℝ) - (approxLn x B : ℝ) ∧
      Real.log (x : ℝ) - (approxLn x B : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ B := by
  have hx0 : x ≠ 0 := by omega
  unfold approxLn
  simp only [hx0, ↓reduceIte]
  set k := Nat.log 2 x
  set B' := B + k + 2
  have h2k_ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2k_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 hx0
  have hx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hx_le : x ≤ 2 * 2 ^ k := by rw [pow_succ'] at hx_lt; omega
  have hlog2 := approxLnRatio_error (p := 2) (q := 1) (by omega) (by omega) (by omega) B'
  have hlogrem := approxLnRatio_error h2k_ge h2k_le hx_le B'
  have hsplit : Real.log (x : ℝ) =
      (k : ℝ) * Real.log ((2 : ℕ) / (1 : ℕ) : ℝ) +
        Real.log ((x : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div hx_pos.ne' h2k_pos.ne']
    push_cast
    rw [div_one, Real.log_pow]
    ring
  push_cast
  rw [hsplit]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have herr_k :
      (k : ℝ) * (Real.log ((2 : ℕ) / (1 : ℕ) : ℝ) - (approxLnRatio 2 1 B' : ℝ)) ≤
        (k : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ B') :=
    mul_le_mul_of_nonneg_left hlog2.2 hk_nonneg
  have herr_k_lo :
      0 ≤ (k : ℝ) * (Real.log ((2 : ℕ) / (1 : ℕ) : ℝ) - (approxLnRatio 2 1 B' : ℝ)) :=
    mul_nonneg hk_nonneg hlog2.1
  have hsum_bound : ((k : ℝ) + 1) * ((1 : ℝ) / (2 : ℝ) ^ B') ≤ (1 : ℝ) / (2 : ℝ) ^ B := by
    have hk_lt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 2) := by
      have : k + 1 ≤ 2 ^ (k + 2) := hk_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hB'_eq : (2 : ℝ) ^ B' = (2 : ℝ) ^ B * (2 : ℝ) ^ (k + 2) := by
      dsimp only [B']
      rw [show B + k + 2 = B + (k + 2) by omega, pow_add]
    rw [mul_one_div, hB'_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ B by positivity]
  constructor
  · linarith [herr_k_lo, hlogrem.1]
  · linarith [herr_k, hlogrem.2, hsum_bound]

end Papers.arxiv_2511_17105
