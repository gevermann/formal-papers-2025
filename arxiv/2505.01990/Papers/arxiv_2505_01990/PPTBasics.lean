module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Defs
public import Papers.arxiv_2505_01990.Prelims
public import Papers.arxiv_2505_01990.Reduction
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Strict PPT Arithmetic and Dense Graph Primitives

Foundational polynomial-time arithmetic and dense graph bitstring primitives used across our
uniform strict PPT reductions and samplers:
1. Exact integer $k$-th roots (`iroot`) via binary search in `O(log n)` steps.
2. `PolyTimeApproximable`: dyadic polynomial-time approximability of real parameter sequences,
   proved for every negative rational power $n \mapsto n^{-a/b}$.
3. Dense adjacency-matrix bitstring operations (`extractBlockBits`, `symmetrizeSquareBits`,
   `sampleErdosRenyiBits`) together with exact distributional laws for disjoint induced subgraphs
   of `erdosRenyi` and `plantedClique`, plus total variation bounds.

## Main definitions

* `Papers.arxiv_2505_01990.iroot`: exact integer $k$-th root.
* `Papers.arxiv_2505_01990.PolyTimeApproximable`: dyadic polynomial-time approximability.
* `Papers.arxiv_2505_01990.extractBlockBits`: disjoint induced subgraph bitstring extraction.
* `Papers.arxiv_2505_01990.sampleErdosRenyiBits`: exact uniform strict PPT $G(n, 1/2)$ sampler.

## Main results

* `Papers.arxiv_2505_01990.iroot_spec`, `iroot_polyTime_binary`, `iroot_scale_exact`.
* `Papers.arxiv_2505_01990.polyTimeApproximable_rpow_neg_div`.
* `Papers.arxiv_2505_01990.eval_sampleErdosRenyiBits`, `isPPTOn_sampleErdosRenyiBits`.
* `Papers.arxiv_2505_01990.erdosRenyi_map_extractBlocks`, `plantedClique_map_extractBlocks`.
* `Papers.arxiv_2505_01990.dist_plantedClique_le`.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Integer $k$-th Roots and `PolyTimeApproximable` -/

section IntegerRoot

/-- Single binary-search step for the integer $k$-th root of `n`. -/
@[expose] def irootStep (k n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (st.1 + st.2) >>> 1
  if mid ^ k ≤ n then (mid, st.2) else (st.1, mid)

/-- Exact integer $k$-th root $\lfloor n^{1/k} \rfloor$ computed in `n.size` binary-search steps. -/
@[expose] def iroot (k n : ℕ) : ℕ :=
  ((irootStep k n)^[n.size] (0, n + 1)).1

/-- Exact arithmetic specification of `iroot k n` for `0 < k`:
`(iroot k n) ^ k ≤ n < (iroot k n + 1) ^ k`. -/
theorem iroot_spec {k : ℕ} (hk : 0 < k) (n : ℕ) :
    iroot k n ^ k ≤ n ∧ n < (iroot k n + 1) ^ k := by
  have hinv : ∀ i : ℕ,
      let st := (irootStep k n)^[i] (0, n + 1)
      st.1 < st.2 ∧ st.1 ^ k ≤ n ∧ n < st.2 ^ k ∧ st.2 ≤ n + 1 ∧
        2 ^ i * (st.2 - st.1 - 1) ≤ n := by
    intro i
    induction i with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
      refine ⟨Nat.zero_lt_succ n, ?_, ?_, le_rfl, le_rfl⟩
      · rw [zero_pow hk.ne']; exact Nat.zero_le n
      · calc n < n + 1 := Nat.lt_succ_self n
          _ ≤ (n + 1) ^ k := Nat.le_self_pow hk.ne' (n + 1)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set st := (irootStep k n)^[i] (0, n + 1)
      rcases ih with ⟨hlt, hlo, hhi, hle, hgap⟩
      dsimp only [irootStep]
      have hmid_eq : (st.1 + st.2) >>> 1 = (st.1 + st.2) / 2 := Nat.shiftRight_one _
      set mid := (st.1 + st.2) >>> 1
      have hmid_ge : st.1 ≤ mid := by omega
      have hmid_lt : mid < st.2 := by omega
      split_ifs with htest
      · refine ⟨hmid_lt, htest, hhi, hle, ?_⟩
        have hstep_gap : 2 * (st.2 - mid - 1) ≤ st.2 - st.1 - 1 := by omega
        calc 2 ^ (i + 1) * (st.2 - mid - 1)
            = 2 ^ i * (2 * (st.2 - mid - 1)) := by ring
          _ ≤ 2 ^ i * (st.2 - st.1 - 1) := Nat.mul_le_mul_left _ hstep_gap
          _ ≤ n := hgap
      · have hgt : n < mid ^ k := Nat.lt_of_not_ge htest
        have hmid_gt : st.1 < mid := by
          by_contra hle_mid
          have heq : mid = st.1 := by omega
          rw [heq] at hgt
          omega
        refine ⟨hmid_gt, hlo, hgt, le_trans hmid_lt.le hle, ?_⟩
        have hstep_gap : 2 * (mid - st.1 - 1) ≤ st.2 - st.1 - 1 := by omega
        calc 2 ^ (i + 1) * (mid - st.1 - 1)
            = 2 ^ i * (2 * (mid - st.1 - 1)) := by ring
          _ ≤ 2 ^ i * (st.2 - st.1 - 1) := Nat.mul_le_mul_left _ hstep_gap
          _ ≤ n := hgap
  have hfin := hinv n.size
  set st := (irootStep k n)^[n.size] (0, n + 1)
  rcases hfin with ⟨hlt, hlo, hhi, _, hgap⟩
  have hlt2 : n < 2 ^ n.size := Nat.lt_size_self n
  have hdiff0 : st.2 - st.1 - 1 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ st.2 - st.1 - 1 := Nat.pos_of_ne_zero hne
    have : 2 ^ n.size ≤ 2 ^ n.size * (st.2 - st.1 - 1) := Nat.le_mul_of_pos_right _ hge1
    omega
  have hst2 : st.2 = st.1 + 1 := by omega
  rw [hst2] at hhi
  exact ⟨hlo, hhi⟩

/-- `iroot k n ≤ n` for all `0 < k`. -/
theorem iroot_le {k : ℕ} (hk : 0 < k) (n : ℕ) : iroot k n ≤ n := by
  have hlo := (iroot_spec hk n).1
  calc iroot k n ≤ iroot k n ^ k := Nat.le_self_pow hk.ne' _
    _ ≤ n := hlo

/-- Uniqueness characterization of `iroot k n`. -/
theorem iroot_eq_of_bounds {k n m : ℕ} (hk : 0 < k) (hlo : m ^ k ≤ n) (hhi : n < (m + 1) ^ k) :
    iroot k n = m := by
  obtain ⟨rlo, rhi⟩ := iroot_spec hk n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : iroot k n + 1 ≤ m := hlt
    have h2 : (iroot k n + 1) ^ k ≤ m ^ k := Nat.pow_le_pow_left h1 k
    omega
  · have h1 : m + 1 ≤ iroot k n := hgt
    have h2 : (m + 1) ^ k ≤ iroot k n ^ k := Nat.pow_le_pow_left h1 k
    omega

/-- Exact inverse scaling identity: for every `s ≥ 1` and `n ≥ 1`, setting
`N = iroot s (n ^ (s + 1)) + 1` gives `iroot (s + 1) (N ^ s) = n` identically. -/
theorem iroot_scale_exact {s n : ℕ} (hs : 0 < s) (hn : 1 ≤ n) :
    iroot (s + 1) ((iroot s (n ^ (s + 1)) + 1) ^ s) = n := by
  set M := iroot s (n ^ (s + 1))
  set N := M + 1
  obtain ⟨hMlo, hMhi⟩ := iroot_spec hs (n ^ (s + 1))
  refine iroot_eq_of_bounds (Nat.succ_pos s) hMhi.le ?_
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_rpow : (M : ℝ) ≤ (n : ℝ) ^ ((s + 1 : ℝ) / (s : ℝ)) := by
    have h1 : (M : ℝ) ^ s ≤ ((n : ℝ) ^ ((s + 1 : ℝ) / (s : ℝ))) ^ s := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        div_mul_cancel₀ _ hsR.ne', show ((s : ℝ) + 1) = ((s + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact_mod_cast hMlo
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) hs.ne'
    linarith
  have hpow1s_gt : (1 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / (s : ℝ)) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hpow1s_lt : (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) < ((n : ℝ) + 1) ^ ((1 : ℝ) / (s : ℝ)) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)
  have hN_lt : (N : ℝ) < ((n : ℝ) + 1) ^ ((s + 1 : ℝ) / (s : ℝ)) := by
    have hsplit_n : (n : ℝ) ^ ((s + 1 : ℝ) / (s : ℝ)) =
        (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
      rw [show (s + 1 : ℝ) / (s : ℝ) = 1 + (1 : ℝ) / (s : ℝ) by field_simp [hsR.ne'],
        Real.rpow_add (by positivity), Real.rpow_one]
    have hsplit_n1 : ((n : ℝ) + 1) ^ ((s + 1 : ℝ) / (s : ℝ)) =
        ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((1 : ℝ) / (s : ℝ)) := by
      rw [show (s + 1 : ℝ) / (s : ℝ) = 1 + (1 : ℝ) / (s : ℝ) by field_simp [hsR.ne'],
        Real.rpow_add (by positivity), Real.rpow_one]
    have hN_cast : (N : ℝ) = (M : ℝ) + 1 := by push_cast [N]; ring
    rw [hN_cast, hsplit_n1]
    have h1 : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) <
        (n : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / (s : ℝ)) :=
      mul_lt_mul_of_pos_left hpow1s_lt (by positivity)
    linarith
  have hpow_lt : (N : ℝ) ^ s < ((n + 1 : ℕ) : ℝ) ^ (s + 1) := by
    have h1 := pow_lt_pow_left₀ hN_lt (by positivity) hs.ne'
    rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ _), ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hsR.ne', show ((s : ℝ) + 1) = ((s + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  exact_mod_cast hpow_lt

/-- Binary-encoded integer $k$-th root `iroot k` is computable in polynomial time. -/
theorem iroot_polyTime_binary (k : ℕ) :
    ComputableInPolyTime (iroot k) encNat encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ irootStep k p.1 p.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
    let inp := encPair encNat (encPair encNat encNat)
    have hn : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ p.1) inp encNat :=
      ComputableInPolyTime.fst _ _
    have hlo : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ p.2.1) inp encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hhi : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2) inp encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hmid : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ (p.2.1 + p.2.2) >>> 1) inp encNat :=
      ComputableInPolyTime.binary_shiftRight'
        (ComputableInPolyTime.binary_add' hlo hhi) (ComputableInPolyTime.const 1)
    have hpow : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ ((p.2.1 + p.2.2) >>> 1) ^ k)
        inp encNat :=
      ComputableInPolyTime.binary_pow' hmid (ComputableInPolyTime.const k)
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) ↦ decide (((p.2.1 + p.2.2) >>> 1) ^ k ≤ p.1)) inp encBool :=
      ComputableInPolyTime.binary_le' hpow hn
    have hres := hcond.ite (hmid.prod hhi) (hlo.prod hmid)
    convert hres using 1
    funext p
    simp [irootStep, decide_eq_true_eq]
  have hinit : ComputableInPolyTime (fun n : ℕ ↦ (0, n + 1)) encNat (encPair encNat encNat) :=
    (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  obtain ⟨heff, _⟩ := ComputableInPolyTime.iterateWith_spec
    (par := id) (count := Nat.size) (init := fun n ↦ (0, n + 1))
    (encIn := encNat) (encPar := encNat) (encState := encPair encNat encNat)
    ComputableInPolyTime.id' ComputableInPolyTime.binary_size hinit hstep
    (fun n _ st ↦ st.1 ≤ n + 1 ∧ st.2 ≤ n + 1)
    (fun n ↦ ⟨Nat.zero_le _, le_rfl⟩)
    (fun n _ st _ h ↦ by
      dsimp only [irootStep]
      have hmid_le : (st.1 + st.2) >>> 1 ≤ n + 1 := by
        rw [Nat.shiftRight_one]; omega
      split_ifs <;> exact ⟨by omega, by omega⟩)
    (size := fun n ↦ 3 * (encNat n).length + 4)
    (((PolyBounded.const 3).mul .self).add (.const 4))
    (fun n _ st _ h ↦ by
      simp only [length_encPair, encNat_apply, Nat.size_eq_bits_len]
      have hs1 : st.1.size ≤ (n + 1).size := Nat.size_le_size h.1
      have hs2 : st.2.size ≤ (n + 1).size := Nat.size_le_size h.2
      have hsn1 : (n + 1).size ≤ n.size + 1 := by
        refine Nat.size_le.2 ?_
        have := Nat.lt_size_self n
        rw [Nat.pow_succ]
        omega
      omega)
  exact heff.fst'

/-- Unary-to-unary polynomial-time computability of `N ↦ iroot (s + 1) (N ^ s)`. -/
theorem iroot_pow_polyTime_unary (s : ℕ) :
    ComputableInPolyTime (fun N : ℕ ↦ iroot (s + 1) (N ^ s)) encUnary encUnary := by
  have hpow : ComputableInPolyTime (fun N : ℕ ↦ N ^ s) encUnary encNat :=
    ComputableInPolyTime.binary_pow' ComputableInPolyTime.unary_to_binary
      (ComputableInPolyTime.const s)
  have hbin : ComputableInPolyTime (fun N : ℕ ↦ iroot (s + 1) (N ^ s)) encUnary encNat :=
    (iroot_polyTime_binary (s + 1)).comp hpow
  have hbound : ComputableInPolyTime (fun N : ℕ ↦ N + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.binary_to_unary_bounded hbin hbound fun N ↦ ?_
  have hs1 : 0 < s + 1 := by omega
  have hlo : iroot (s + 1) (N ^ s) ^ (s + 1) ≤ N ^ s := (iroot_spec hs1 (N ^ s)).1
  by_cases hN0 : N = 0
  · subst hN0
    by_cases hs0 : s = 0
    · subst hs0
      simpa using hlo
    · rw [zero_pow hs0] at hlo ⊢
      have h0 : iroot (s + 1) 0 = 0 := by
        by_contra hne
        have : 1 ≤ iroot (s + 1) 0 ^ (s + 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hne)
        omega
      omega
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hpow_le : N ^ s ≤ N ^ (s + 1) := Nat.pow_le_pow_right hN1 (Nat.le_succ s)
    have hle_N : iroot (s + 1) (N ^ s) ≤ N := by
      by_contra hgt
      push Not at hgt
      have hlt : N ^ (s + 1) < iroot (s + 1) (N ^ s) ^ (s + 1) :=
        Nat.pow_lt_pow_left hgt hs1.ne'
      omega
    omega

/-- A real sequence `r : ℕ → ℝ` is `PolyTimeApproximable` if a uniform polynomial-time algorithm
on unary `(n, w)` outputs a binary integer numerator approximating `r n` within `2^(-w)`. -/
@[expose] def PolyTimeApproximable (r : ℕ → ℝ) : Prop :=
  ∃ num : ℕ → ℕ → ℕ,
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ num p.1 p.2) (encPair encUnary encUnary) encNat ∧
    ∀ n w : ℕ, |(num n w : ℝ) / (2 : ℝ) ^ w - r n| ≤ 1 / (2 : ℝ) ^ w

/-- Every negative rational power `n ↦ (n : ℝ) ^ (-(a : ℝ) / b)` (`b > 0`) is
`PolyTimeApproximable`, via `iroot b (2 ^ (b * w) / n ^ a)`. -/
theorem polyTimeApproximable_rpow_neg_div (a b : ℕ) (hb : 0 < b) :
    PolyTimeApproximable (fun n : ℕ ↦ (n : ℝ) ^ (-(a : ℝ) / (b : ℝ))) := by
  let num : ℕ → ℕ → ℕ := fun n w ↦
    if n = 0 then (if a = 0 then 2 ^ w else 0)
    else iroot b (2 ^ (b * w) / n ^ a)
  refine ⟨num, ?_, ?_⟩
  · let inp := encPair encUnary encUnary
    have hnU : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) inp encUnary :=
      ComputableInPolyTime.fst _ _
    have hwU : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) inp encUnary :=
      ComputableInPolyTime.snd _ _
    have hnB : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) inp encNat :=
      ComputableInPolyTime.unary_to_binary.comp hnU
    have hcond0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 = 0)) inp encBool :=
      ComputableInPolyTime.unary_le.comp (hnU.prod (ComputableInPolyTime.const 0)) |>.of_enc_eq
        fun p ↦ by simp
    have h2w : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 ^ p.2) inp encNat :=
      ComputableInPolyTime.binary_two_pow.comp hwU
    have hzeroBranch : ComputableInPolyTime (fun p : ℕ × ℕ ↦ if a = 0 then 2 ^ p.2 else 0)
        inp encNat := by
      by_cases ha : a = 0
      · simpa [ha] using h2w
      · simpa [ha] using ComputableInPolyTime.const (encIn := inp) (encOut := encNat) 0
    have hbw : ComputableInPolyTime (fun p : ℕ × ℕ ↦ b * p.2) inp encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const b) hwU
    have h2bw : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 ^ (b * p.2)) inp encNat :=
      ComputableInPolyTime.binary_two_pow.comp hbw
    have hna : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 ^ a) inp encNat :=
      ComputableInPolyTime.binary_pow' hnB (ComputableInPolyTime.const a)
    have hdiv : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 ^ (b * p.2) / p.1 ^ a) inp encNat :=
      ComputableInPolyTime.binary_div.comp (h2bw.prod hna)
    have hposBranch : ComputableInPolyTime (fun p : ℕ × ℕ ↦ iroot b (2 ^ (b * p.2) / p.1 ^ a))
        inp encNat :=
      (iroot_polyTime_binary b).comp hdiv
    simpa [num, decide_eq_true_eq] using hcond0.ite hzeroBranch hposBranch
  · intro n w
    by_cases hn0 : n = 0
    · subst hn0
      by_cases ha0 : a = 0
      · subst ha0
        simp only [num, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity :
          (2 : ℝ) ^ w ≠ 0), Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, sub_self, abs_zero]
        positivity
      · have hne : -(a : ℝ) / (b : ℝ) ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha0)) (Nat.cast_ne_zero.mpr hb.ne')
        simp only [num, ↓reduceIte, ha0, Nat.cast_zero, zero_div, Real.zero_rpow hne, sub_self,
          abs_zero]
        positivity
    · simp only [num, hn0, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have h2w : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      set qN := 2 ^ (b * w) / n ^ a
      set m := iroot b qN
      obtain ⟨hmlo, hmhi⟩ := iroot_spec hb qN
      have hqN_le : (qN : ℝ) ≤ (2 : ℝ) ^ (b * w) / (n : ℝ) ^ a := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ (b * w)) (n ^ a)
      have hqN_gt : (2 : ℝ) ^ (b * w) / (n : ℝ) ^ a < (qN : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt : 2 ^ (b * w) < (qN + 1) * n ^ a := by
          have hmod := Nat.div_add_mod (2 ^ (b * w)) (n ^ a)
          have hltm := Nat.mod_lt (2 ^ (b * w)) (Nat.pos_of_ne_zero (pow_ne_zero a hn0))
          dsimp only [qN]
          nlinarith
        exact_mod_cast hlt
      have hrpow_pow : ((n : ℝ) ^ (-(a : ℝ) / (b : ℝ))) ^ b = 1 / (n : ℝ) ^ a := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          div_mul_cancel₀ _ hbR.ne', Real.rpow_neg hn_pos.le, Real.rpow_natCast, one_div]
      have hlo_r : (m : ℝ) / (2 : ℝ) ^ w ≤ (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) := by
        by_contra hgt
        push Not at hgt
        have hpow := pow_lt_pow_left₀ hgt (by positivity) hb.ne'
        rw [div_pow, ← pow_mul, mul_comm w b, hrpow_pow] at hpow
        have hmul := mul_lt_mul_of_pos_right hpow (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b * w))
        rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ (b * w) ≠ 0)] at hmul
        have hmR : (m : ℝ) ^ b ≤ (qN : ℝ) := by exact_mod_cast hmlo
        have h2 : 1 / (n : ℝ) ^ a * (2 : ℝ) ^ (b * w) = (2 : ℝ) ^ (b * w) / (n : ℝ) ^ a := by
          ring
        linarith
      have hhi_r : (n : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ w := by
        by_contra hgt
        push Not at hgt
        have hpow := pow_lt_pow_left₀ hgt (by positivity) hb.ne'
        rw [div_pow, ← pow_mul, mul_comm w b, hrpow_pow] at hpow
        have hmul := mul_lt_mul_of_pos_right hpow (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b * w))
        rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ (b * w) ≠ 0)] at hmul
        have hm1R : (qN : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ b := by
          have : qN + 1 ≤ (m + 1) ^ b := hmhi
          exact_mod_cast this
        have h2 : 1 / (n : ℝ) ^ a * (2 : ℝ) ^ (b * w) = (2 : ℝ) ^ (b * w) / (n : ℝ) ^ a := by
          ring
        linarith
      have h12w : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ w := by positivity
      rw [abs_le]
      constructor
      · have : ((m : ℝ) + 1) / (2 : ℝ) ^ w = (m : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ w := by ring
        linarith
      · linarith

end IntegerRoot

/-! ### Dense Graph Extraction and Exact Uniform PPT $G(n, 1/2)$ Sampling -/

section GraphBitOps

/-- Extract the row-major `n * n` adjacency bitstring of the `j`-th disjoint `n`-vertex block
`{j * n, ..., j * n + n - 1}` from an `N * N` adjacency bitstring `bits`. -/
@[expose] def extractBlockBits (N n j : ℕ) (bits : List Bool) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      bits.getD ((j * n + u) * N + (j * n + v)) false

/-- Induced `n`-vertex graph on the `j`-th disjoint block `{j * n, ..., j * n + n - 1}` of an
`N`-vertex graph `G`. -/
@[expose] def extractBlockGraph {N n j : ℕ} (hle : (j + 1) * n ≤ N) (G : GraphBits N) :
    GraphBits n :=
  fun e ↦ G ⟨(⟨j * n + e.1.1.val, by have := e.1.1.isLt; nlinarith⟩,
    ⟨j * n + e.1.2.val, by have := e.1.2.isLt; nlinarith⟩), by
      change j * n + e.1.1.val < j * n + e.1.2.val; exact Nat.add_lt_add_left e.2 _⟩

/-- Indexing into `encodeGraphBits N G` at `(u, v)` (`u, v < N`). -/
theorem encodeGraphBits_getD {N : ℕ} (G : GraphBits N) (u v : Fin N) :
    (encodeGraphBits N G).getD (u.val * N + v.val) false =
      if h : u < v then G ⟨(u, v), h⟩
      else if h' : v < u then G ⟨(v, u), h'⟩
      else false := by
  rw [List.getD_eq_getElem?_getD]
  have hflat : ∀ (m : ℕ) (f : Fin m → List Bool) (hf : ∀ a, (f a).length = N),
      ∀ (a : Fin m) (b : Fin N),
        ((List.finRange m).flatMap f)[a.val * N + b.val]? =
          some ((f a)[b.val]'(by rw [hf a]; exact b.isLt)) := by
    intro m
    induction m with
    | zero => intro _ _ a; exact Fin.elim0 a
    | succ m ih =>
      intro f hf a b
      rw [List.finRange_succ, List.flatMap_cons]
      cases a using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hf 0]; exact b.isLt),
          List.getElem?_eq_getElem (by rw [hf 0]; exact b.isLt)]
      | succ a' =>
        simp only [Fin.val_succ, Nat.add_mul, one_mul]
        rw [List.getElem?_append_right (by rw [hf 0]; omega)]
        have hsub : a'.val * N + N + b.val - (f 0).length = a'.val * N + b.val := by
          rw [hf 0]; omega
        rw [hsub, List.flatMap_map]
        exact ih (fun x ↦ f x.succ) (fun x ↦ hf x.succ) a' b
  have h1 := hflat N (fun a ↦ (List.finRange N).map fun b ↦
      if h : a < b then G ⟨(a, b), h⟩
      else if h' : b < a then G ⟨(b, a), h'⟩
      else false) (fun a ↦ by simp) u v
  rw [encodeGraphBits_eq_flatMap, h1]
  simp

/-- `extractBlockBits` on `encodeGraphBits N G` equals `encodeGraphBits n (extractBlockGraph G)`. -/
theorem extractBlockBits_encodeGraphBits {N n j : ℕ} (hle : (j + 1) * n ≤ N) (G : GraphBits N) :
    extractBlockBits N n j (encodeGraphBits N G) =
      encodeGraphBits n (extractBlockGraph hle G) := by
  unfold extractBlockBits; rw [encodeGraphBits_eq_flatMap]
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hrange, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  dsimp only [Function.comp_def]
  let uN : Fin N := ⟨j * n + u.val, by have := u.isLt; nlinarith⟩
  let vN : Fin N := ⟨j * n + v.val, by have := v.isLt; nlinarith⟩
  have hget := encodeGraphBits_getD G uN vN
  change (encodeGraphBits N G).getD (uN.val * N + vN.val) false = _
  rw [hget]
  by_cases huv : u < v
  · have huvN : uN < vN := by change j * n + u.val < j * n + v.val; omega
    simp only [huv, huvN, ↓reduceDIte, extractBlockGraph]
    rfl
  · by_cases hvu : v < u
    · have hvuN : vN < uN := by change j * n + v.val < j * n + u.val; omega
      have hnotN : ¬(uN < vN) := by change ¬(j * n + u.val < j * n + v.val); omega
      simp only [huv, hvu, hnotN, hvuN, ↓reduceDIte, extractBlockGraph]
      rfl
    · have hnot1 : ¬(uN < vN) := by change ¬(j * n + u.val < j * n + v.val); omega
      have hnot2 : ¬(vN < uN) := by change ¬(j * n + v.val < j * n + u.val); omega
      simp [huv, hvu, hnot1, hnot2]

/-- `extractBlockBits` is polynomial-time computable in `(N, n, bits)` for each fixed block `j`. -/
theorem extractBlockBits_polyTime (j : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {fN fn : α → ℕ} {fbits : α → List Bool}
    (hN : ComputableInPolyTime fN encIn encUnary)
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hbits : ComputableInPolyTime fbits encIn encBits) :
    ComputableInPolyTime (fun a ↦ extractBlockBits (fN a) (fn a) j (fbits a)) encIn encBits := by
  unfold extractBlockBits
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp hn) ?_
  let inp1 := encPair encIn encUnary
  have hf1 : ComputableInPolyTime (fun p : α × ℕ ↦ p.1) inp1 encIn :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : α × ℕ ↦ p.2) inp1 encUnary :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp (hn.comp hf1)) ?_
  let inp2 := encPair inp1 encUnary
  have hp1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1) inp2 inp1 :=
    ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1.1) inp2 encIn := hf1.comp hp1
  have hu2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.1.2) inp2 encUnary := hu.comp hp1
  have hv2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ q.2) inp2 encUnary :=
    ComputableInPolyTime.snd _ _
  have hN2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ fN q.1.1) inp2 encUnary := hN.comp ha
  have hn2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ fn q.1.1) inp2 encUnary := hn.comp ha
  have hbits2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ fbits q.1.1) inp2 encBits :=
    hbits.comp ha
  have hjn : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ j * fn q.1.1) inp2 encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const j) hn2
  have hidx : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ ↦ (j * fn q.1.1 + q.1.2) * fN q.1.1 + (j * fn q.1.1 + q.2))
      inp2 encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' hjn hu2) hN2)
      (ComputableInPolyTime.unary_add' hjn hv2)
  exact ComputableInPolyTime.bitsGetDWithInput hbits2 hidx false

/-- Symmetrize a raw `n * n` bitstring into a valid row-major undirected graph bitstring. -/
@[expose] def symmetrizeSquareBits (n : ℕ) (raw : List Bool) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      if u < v then raw.getD (u * n + v) false
      else if v < u then raw.getD (v * n + u) false
      else false

/-- `symmetrizeSquareBits n raw` equals `encodeGraphBits n (decodeGraphBits n raw)`. -/
theorem symmetrizeSquareBits_eq_encode_decode (n : ℕ) (raw : List Bool) :
    symmetrizeSquareBits n raw = encodeGraphBits n (decodeGraphBits n raw) := by
  unfold symmetrizeSquareBits; simp_rw [encodeGraphBits_eq_flatMap, decodeGraphBits_eq_getD]
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hrange, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  dsimp only [Function.comp_def]
  by_cases huv : u < v
  · have hlt : u.val < v.val := huv
    simp [huv, hlt]
  · by_cases hvu : v < u
    · have hlt : v.val < u.val := hvu
      have hnot : ¬(u.val < v.val) := huv
      simp [huv, hvu, hlt, hnot]
    · have hnot1 : ¬(u.val < v.val) := huv
      have hnot2 : ¬(v.val < u.val) := hvu
      simp [huv, hvu, hnot1, hnot2]

/-- `symmetrizeSquareBits` is computable in polynomial time. -/
theorem symmetrizeSquareBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ symmetrizeSquareBits p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold symmetrizeSquareBits
  let inp0 := encPair encUnary encBits
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) inp0 encUnary :=
    ComputableInPolyTime.fst _ _
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp hn0) ?_
  let inp1 := encPair inp0 encUnary
  have hp0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ ↦ p.1) inp1 inp0 :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ ↦ p.2) inp1 encUnary :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp (hn0.comp hp0)) ?_
  let inp2 := encPair inp1 encUnary
  have hp1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1) inp2 inp1 :=
    ComputableInPolyTime.fst _ _
  have hn2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.1) inp2 encUnary :=
    hn0.comp (hp0.comp hp1)
  have hraw2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2) inp2 encBits :=
    (ComputableInPolyTime.snd _ _).comp (hp0.comp hp1)
  have hu2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2) inp2 encUnary :=
    hu.comp hp1
  have hv2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.2) inp2 encUnary :=
    ComputableInPolyTime.snd _ _
  have huv : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
      inp2 encBool :=
    ComputableInPolyTime.unary_lt.comp (hu2.prod hv2)
  have hvu : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ decide (q.2 < q.1.2))
      inp2 encBool :=
    ComputableInPolyTime.unary_lt.comp (hv2.prod hu2)
  have hidx1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2 * q.1.1.1 + q.2) inp2 encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu2 hn2) hv2
  have hidx2 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.2 * q.1.1.1 + q.1.2) inp2 encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hv2 hn2) hu2
  have hb1 := ComputableInPolyTime.bitsGetDWithInput hraw2 hidx1 false
  have hb2 := ComputableInPolyTime.bitsGetDWithInput hraw2 hidx2 false
  simpa only [decide_eq_true_eq] using huv.ite hb1 (hvu.ite hb2 (ComputableInPolyTime.const false))

/-- Exact uniform PPT sampler for `encodeGraphBits n` of an Erdős–Rényi graph $G(n, 1/2)$. -/
@[expose] noncomputable def sampleErdosRenyiBits (n : ℕ) : ProbComp (List Bool) :=
  symmetrizeSquareBits n <$> Cslib.BitString.sampleList (n * n)

/-- `sampleErdosRenyiBits` is uniformly strict PPT. -/
theorem isPPTOn_sampleErdosRenyiBits :
    IsPPTOn encUnary encBits sampleErdosRenyiBits := by
  unfold sampleErdosRenyiBits
  have hcnt : ComputableInPolyTime (fun n : ℕ ↦ n * n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' ComputableInPolyTime.id' ComputableInPolyTime.id'
  exact (isPPTOn_sampleList.preprocess hcnt).map_with symmetrizeSquareBits_polyTime

/-- Pulling back a uniform Boolean string along an injective coordinate embedding yields the
uniform Boolean distribution on the domain. -/
theorem uniform_map_comp_embedding {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (emb : ι ↪ κ) :
    (PMF.uniformOfFintype (κ → Bool)).map (fun (w : κ → Bool) (i : ι) ↦ w (emb i)) =
      PMF.uniformOfFintype (ι → Bool) := by
  classical
  let img : Finset κ := univ.map emb
  let e : (κ → Bool) ≃ ((ι → Bool) × ({j : κ // j ∉ img} → Bool)) :=
    { toFun := fun w ↦ (fun i ↦ w (emb i), fun j ↦ w j.1)
      invFun := fun p j ↦
        if hj : j ∈ img then p.1 (Classical.choose (mem_map.mp hj)) else p.2 ⟨j, hj⟩
      left_inv := fun w ↦ by
        funext j
        by_cases hj : j ∈ img
        · simp only [hj, ↓reduceDIte]
          exact congrArg w (Classical.choose_spec (mem_map.mp hj)).2
        · simp [hj]
      right_inv := fun ⟨f, g⟩ ↦ by
        apply Prod.ext
        · funext i
          have himg : emb i ∈ img := mem_map.mpr ⟨i, mem_univ i, rfl⟩
          simp only [himg, ↓reduceDIte]
          exact congrArg f (emb.injective (Classical.choose_spec (mem_map.mp himg)).2)
        · funext j; simp [j.2] }
  have hcomp : (fun (w : κ → Bool) (i : ι) ↦ w (emb i)) = Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod,
    PMF.map_bind]
  have hconst (a : ι → Bool) :
      ((PMF.uniformOfFintype ({j : κ // j ∉ img} → Bool)).map (Prod.mk a)).map Prod.fst =
        PMF.pure a := by
    rw [PMF.map_comp]
    exact PMF.map_const _ a
  simp_rw [hconst, PMF.bind_pure]

/-- Exact distributional identity: `sampleErdosRenyiBits n` outputs `encodeGraphBits n` of an
exact $G(n, 1/2)$ random graph. -/
theorem eval_sampleErdosRenyiBits (n : ℕ) :
    ProbComp.eval (sampleErdosRenyiBits n) = (erdosRenyi n).map (encodeGraphBits n) := by
  rw [sampleErdosRenyiBits, ProbComp.eval_map, Cslib.BitString.eval_sampleList]
  have hrew : (symmetrizeSquareBits n : List Bool → List Bool) =
      encodeGraphBits n ∘ decodeGraphBits n := funext (symmetrizeSquareBits_eq_encode_decode n)
  rw [hrew, ← PMF.map_comp]
  congr 1
  rw [Cslib.BitString.uniformList, PMF.map_comp]
  let emb : Edge n ↪ Fin (n * n) :=
    ⟨fun e ↦ ⟨e.1.1.val * n + e.1.2.val, by
      have h1 := e.1.1.isLt; have h2 := e.1.2.isLt; nlinarith⟩, by
      intro e₁ e₂ heq
      have hval : e₁.1.1.val * n + e₁.1.2.val = e₂.1.1.val * n + e₂.1.2.val :=
        congrArg Fin.val heq
      have h1 := e₁.1.2.isLt
      have h2 := e₂.1.2.isLt
      have hfst : e₁.1.1.val = e₂.1.1.val := by nlinarith
      have hsnd : e₁.1.2.val = e₂.1.2.val := by nlinarith
      exact Subtype.ext (Prod.ext (Fin.ext hfst) (Fin.ext hsnd))⟩
  have hfn : decodeGraphBits n ∘ List.ofFn =
      fun (w : Fin (n * n) → Bool) (e : Edge n) ↦ w (emb e) := by
    funext w e
    have hlt : e.1.1.val * n + e.1.2.val < n * n := (emb e).isLt
    simp only [Function.comp_apply, decodeGraphBits_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
    rfl
  rw [hfn, erdosRenyi_eq_uniform]
  exact uniform_map_comp_embedding emb

end GraphBitOps

/-! ### Independence of Disjoint Vertex Blocks and TV Distance -/

section DisjointBlocks

/-- Extracting `m₀` disjoint `n`-vertex induced subgraphs from `erdosRenyi N` produces
`m₀` independent `erdosRenyi n` graphs. -/
theorem erdosRenyi_map_extractBlocks {N n m₀ : ℕ} (hle : m₀ * n ≤ N) :
    (erdosRenyi N).map (fun (G : GraphBits N) (j : Fin m₀) ↦
        extractBlockGraph (N := N) (n := n) (j := j.val)
          (by have := j.isLt; nlinarith) G) =
      iidPMF m₀ (erdosRenyi n) := by
  classical
  have hiid_unif : iidPMF m₀ (erdosRenyi n) = PMF.uniformOfFintype (Fin m₀ → GraphBits n) := by
    ext H
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
    change (∏ j : Fin m₀, erdosRenyi n (H j)) = _
    simp only [erdosRenyi_eq_uniform, PMF.uniformOfFintype_apply, prod_const, card_univ,
      Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow]
  rw [hiid_unif]
  let emb : (Fin m₀ × Edge n) ↪ Edge N :=
    ⟨fun je ↦ ⟨(⟨je.1.val * n + je.2.1.1.val,
          by have := je.1.isLt; have := je.2.1.1.isLt; nlinarith⟩,
        ⟨je.1.val * n + je.2.1.2.val,
          by have := je.1.isLt; have := je.2.1.2.isLt; nlinarith⟩), by
        change je.1.val * n + je.2.1.1.val < je.1.val * n + je.2.1.2.val
        exact Nat.add_lt_add_left je.2.2 _⟩, by
      rintro ⟨j₁, e₁⟩ ⟨j₂, e₂⟩ heq
      have h1 : j₁.val * n + e₁.1.1.val = j₂.val * n + e₂.1.1.val :=
        congrArg (fun e : Edge N ↦ e.1.1.val) heq
      have h2 : j₁.val * n + e₁.1.2.val = j₂.val * n + e₂.1.2.val :=
        congrArg (fun e : Edge N ↦ e.1.2.val) heq
      have hlt1 := e₁.1.1.isLt; have hlt2 := e₂.1.1.isLt
      have hj : j₁ = j₂ := Fin.ext (by nlinarith)
      subst hj
      have he : e₁ = e₂ := Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      exact Prod.ext rfl he⟩
  let curryEquiv : (Fin m₀ × Edge n → Bool) ≃ (Fin m₀ → GraphBits n) := Equiv.curry _ _ _
  have hcomp : (fun (G : GraphBits N) (j : Fin m₀) ↦
        extractBlockGraph (N := N) (n := n) (j := j.val) (by have := j.isLt; nlinarith) G) =
      curryEquiv ∘ (fun (G : GraphBits N) (je : Fin m₀ × Edge n) ↦ G (emb je)) := by
    funext G j e; rfl
  rw [hcomp, ← PMF.map_comp, erdosRenyi_eq_uniform, uniform_map_comp_embedding emb,
    PMF.uniformOfFintype_map_equiv curryEquiv]

/-- Extracting `m₀` disjoint vertex blocks from `bernoulliPi N q` produces
`iidPMF m₀ (bernoulliPi n q)`. -/
theorem bernoulliPi_map_extractBlocks {N n m₀ : ℕ} (hle : m₀ * n ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliPi N q hq0 hq1).map (fun (x : Fin N → Bool) (j : Fin m₀) (v : Fin n) ↦
        x ⟨j.val * n + v.val, by have := j.isLt; have := v.isLt; nlinarith⟩) =
      iidPMF m₀ (bernoulliPi n q hq0 hq1) := by
  classical
  let emb : (Fin m₀ × Fin n) ↪ Fin N :=
    ⟨fun jv ↦ ⟨jv.1.val * n + jv.2.val, by have := jv.1.isLt; have := jv.2.isLt; nlinarith⟩, by
      rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ heq
      have h : j₁.val * n + v₁.val = j₂.val * n + v₂.val := congrArg Fin.val heq
      have h1 := v₁.isLt; have h2 := v₂.isLt
      have hj : j₁ = j₂ := Fin.ext (by nlinarith)
      subst hj
      have hv : v₁ = v₂ := Fin.ext (by omega)
      exact Prod.ext rfl hv⟩
  let img : Finset (Fin N) := univ.map emb
  ext y
  rw [PMF.map_apply, tsum_fintype]
  have hbw_nn {k : ℕ} (x : Fin k → Bool) : 0 ≤ Cslib.BitString.bernoulliWeight q x :=
    prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
  have hRHS : iidPMF m₀ (bernoulliPi n q hq0 hq1) y =
      ENNReal.ofReal (∏ j : Fin m₀, Cslib.BitString.bernoulliWeight q (y j)) := by
    change (∏ j : Fin m₀, ENNReal.ofReal (Cslib.BitString.bernoulliWeight q (y j))) = _
    exact (ENNReal.ofReal_prod_of_nonneg (s := univ)
      (f := fun j : Fin m₀ ↦ Cslib.BitString.bernoulliWeight q (y j))
      fun j _ ↦ hbw_nn (y j)).symm
  rw [hRHS]
  trans ENNReal.ofReal (∑ x ∈ univ.filter (fun x : Fin N → Bool ↦ ∀ j v, x (emb (j, v)) = y j v),
      Cslib.BitString.bernoulliWeight q x)
  · rw [ENNReal.ofReal_sum_of_nonneg
      (f := fun x : Fin N → Bool ↦ Cslib.BitString.bernoulliWeight q x)
      (fun x _ ↦ hbw_nn x), sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    have hiff : (y = fun j v ↦ x ⟨j.val * n + v.val,
          by have := j.isLt; have := v.isLt; nlinarith⟩) ↔
        ∀ j v, x (emb (j, v)) = y j v := by
      constructor
      · intro h j v; exact (congrFun (congrFun h j) v).symm
      · intro h; funext j v; exact (h j v).symm
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  congr 1
  let rest := {i : Fin N // i ∉ img}
  have hbij : (∑ x ∈ univ.filter (fun x : Fin N → Bool ↦ ∀ j v, x (emb (j, v)) = y j v),
        Cslib.BitString.bernoulliWeight q x) =
      (∏ j : Fin m₀, Cslib.BitString.bernoulliWeight q (y j)) *
        ∑ z : rest → Bool, ∏ i : rest, (if z i = true then q else 1 - q) := by
    rw [mul_sum]
    refine sum_bij (fun x _ i ↦ x i.1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      funext i
      by_cases hi : i ∈ img
      · obtain ⟨⟨j, v⟩, _, rfl⟩ := mem_map.mp hi
        exact ((mem_filter.mp hx₁).2 j v).trans ((mem_filter.mp hx₂).2 j v).symm
      · exact congrFun heq ⟨i, hi⟩
    · intro z _
      let toPair : ∀ i : Fin N, i ∈ img → Fin m₀ × Fin n :=
        fun _ hi ↦ Classical.choose (mem_map.mp hi)
      refine ⟨fun i ↦ if hi : i ∈ img then y (toPair i hi).1 (toPair i hi).2 else z ⟨i, hi⟩,
        ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro j v
        have himg : emb (j, v) ∈ img := mem_map.mpr ⟨(j, v), mem_univ _, rfl⟩
        simp only [himg, ↓reduceDIte]
        have hspec : toPair (emb (j, v)) himg = (j, v) :=
          emb.injective (Classical.choose_spec (mem_map.mp himg)).2
        exact congrArg (fun p : Fin m₀ × Fin n ↦ y p.1 p.2) hspec
      · funext i; simp [i.2]
    · intro x hx
      rw [Cslib.BitString.bernoulliWeight, ← prod_mul_prod_compl img]
      congr 1
      · rw [prod_map, Fintype.prod_prod_type]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [Cslib.BitString.bernoulliWeight]
        refine prod_congr rfl fun v _ ↦ ?_
        simp [(mem_filter.mp hx).2 j v]
      · rw [← Finset.prod_attach imgᶜ]
        refine prod_bij (fun i _ ↦ ⟨i.1, mem_compl.mp i.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ heq; exact Subtype.ext (congrArg (Subtype.val : rest → Fin N) heq)
        · intro b _; exact ⟨⟨b.1, mem_compl.mpr b.2⟩, mem_attach _ _, rfl⟩
        · intro _ _; rfl
  rw [hbij, ← Fintype.prod_sum (fun (_ : rest) b ↦ if b = true then q else 1 - q)]
  have h1 : (∏ _i : rest, ∑ b : Bool, if b = true then q else 1 - q) = 1 :=
    prod_eq_one fun _ _ ↦ by rw [Fintype.sum_bool]; simp
  rw [h1, mul_one]

/-- Extracting `m₀` disjoint `n`-vertex induced subgraphs from `plantedClique N q` produces
`m₀` independent `plantedClique n q` graphs. -/
theorem plantedClique_map_extractBlocks {N n m₀ : ℕ} (hle : m₀ * n ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (plantedClique N q hq0 hq1).map (fun (G : GraphBits N) (j : Fin m₀) ↦
        extractBlockGraph (N := N) (n := n) (j := j.val)
          (by have := j.isLt; nlinarith) G) =
      iidPMF m₀ (plantedClique n q hq0 hq1) := by
  classical
  let projG : GraphBits N → (Fin m₀ → GraphBits n) := fun G j ↦
    extractBlockGraph (N := N) (n := n) (j := j.val) (by have := j.isLt; nlinarith) G
  let projX : (Fin N → Bool) → (Fin m₀ → Fin n → Bool) := fun x j v ↦
    x ⟨j.val * n + v.val, by have := j.isLt; have := v.isLt; nlinarith⟩
  have hcomm (x : Fin N → Bool) (G : GraphBits N) :
      projG (plantClique x G) = fun j ↦ plantClique (projX x j) (projG G j) := by
    funext j e; rfl
  change (plantedClique N q hq0 hq1).map projG = iidPMF m₀ (plantedClique n q hq0 hq1)
  rw [plantedClique_eq_bind, PMF.map_bind]
  have hinner (x : Fin N → Bool) :
      ((erdosRenyi N).map (plantClique x)).map projG =
        (iidPMF m₀ (erdosRenyi n)).map (fun H j ↦ plantClique (projX x j) (H j)) := by
    rw [PMF.map_comp, ← erdosRenyi_map_extractBlocks hle, PMF.map_comp]
    rfl
  simp_rw [hinner]
  have hbind : (bernoulliPi N q hq0 hq1).bind (fun x ↦
        (iidPMF m₀ (erdosRenyi n)).map (fun H j ↦ plantClique (projX x j) (H j))) =
      ((bernoulliPi N q hq0 hq1).map projX).bind (fun X ↦
        (iidPMF m₀ (erdosRenyi n)).map (fun H j ↦ plantClique (X j) (H j))) := by
    rw [PMF.bind_map]; rfl
  rw [hbind, bernoulliPi_map_extractBlocks hle hq0 hq1]
  ext G
  rw [PMF.bind_apply, tsum_fintype]
  have hterm (X : Fin m₀ → Fin n → Bool) :
      ((iidPMF m₀ (erdosRenyi n)).map (fun H j ↦ plantClique (X j) (H j))) G =
        ∏ j : Fin m₀, ((erdosRenyi n).map (plantClique (X j))) (G j) := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.map_apply, tsum_fintype]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun H _ ↦ ?_
    by_cases hH : G = fun j ↦ plantClique (X j) (H j)
    · simp only [hH, ↓reduceIte]
      rfl
    · simp only [hH, ↓reduceIte]
      have hex : ∃ j, G j ≠ plantClique (X j) (H j) := by
        by_contra hall; push Not at hall; exact hH (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      symm
      exact prod_eq_zero (mem_univ j₀) (by simp [hj₀])
  simp_rw [hterm]
  have hlhs : (∑ X : Fin m₀ → Fin n → Bool,
        iidPMF m₀ (bernoulliPi n q hq0 hq1) X *
          ∏ j : Fin m₀, ((erdosRenyi n).map (plantClique (X j))) (G j)) =
      ∑ X : Fin m₀ → Fin n → Bool, ∏ j : Fin m₀,
        (bernoulliPi n q hq0 hq1 (X j) * ((erdosRenyi n).map (plantClique (X j))) (G j)) :=
    sum_congr rfl fun X _ ↦ by
      change (∏ j, bernoulliPi n q hq0 hq1 (X j)) * _ = _
      rw [← prod_mul_distrib]
  rw [hlhs, ← Fintype.prod_sum (fun j x ↦
    bernoulliPi n q hq0 hq1 x * ((erdosRenyi n).map (plantClique x)) (G j))]
  change _ = ∏ j : Fin m₀, (plantedClique n q hq0 hq1) (G j)
  refine prod_congr rfl fun j _ ↦ ?_
  rw [plantedClique_eq_bind, PMF.bind_apply, tsum_fintype]

/-- Total variation distance between two single-bit Bernoulli PMFs equals `|q₁ - q₂|`. -/
theorem dist_bernoulliPMF_le {q₁ q₂ : ℝ} (h10 : 0 ≤ q₁) (h11 : q₁ ≤ 1)
    (h20 : 0 ≤ q₂) (h21 : q₂ ≤ 1) :
    dist (bernoulliPMF q₁ h10 h11) (bernoulliPMF q₂ h20 h21) ≤ |q₁ - q₂| := by
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
  have ht1 : (bernoulliPMF q₁ h10 h11 true).toReal = q₁ := ENNReal.toReal_ofReal h10
  have hf1 : (bernoulliPMF q₁ h10 h11 false).toReal = 1 - q₁ :=
    ENNReal.toReal_ofReal (sub_nonneg.mpr h11)
  have ht2 : (bernoulliPMF q₂ h20 h21 true).toReal = q₂ := ENNReal.toReal_ofReal h20
  have hf2 : (bernoulliPMF q₂ h20 h21 false).toReal = 1 - q₂ :=
    ENNReal.toReal_ofReal (sub_nonneg.mpr h21)
  rw [ht1, hf1, ht2, hf2, show (1 - q₁) - (1 - q₂) = -(q₁ - q₂) by ring, abs_neg]
  linarith

/-- Total variation distance between `bernoulliPi n q₁` and `bernoulliPi n q₂` is at most
`n * |q₁ - q₂|`. -/
theorem dist_bernoulliPi_le (n : ℕ) {q₁ q₂ : ℝ} (h10 : 0 ≤ q₁) (h11 : q₁ ≤ 1)
    (h20 : 0 ≤ q₂) (h21 : q₂ ≤ 1) :
    dist (bernoulliPi n q₁ h10 h11) (bernoulliPi n q₂ h20 h21) ≤ (n : ℝ) * |q₁ - q₂| := by
  have heq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
      bernoulliPi n q hq0 hq1 = iidPMF n (bernoulliPMF q hq0 hq1) := by
    ext x
    change ENNReal.ofReal (Cslib.BitString.bernoulliWeight q x) =
      ∏ i : Fin n, bernoulliPMF q hq0 hq1 (x i)
    rw [Cslib.BitString.bernoulliWeight,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by split_ifs <;> linarith]
    refine prod_congr rfl fun i _ ↦ ?_
    cases x i <;> rfl
  rw [heq q₁ h10 h11, heq q₂ h20 h21]
  exact (dist_iidPMF_le n _ _).trans
    (mul_le_mul_of_nonneg_left (dist_bernoulliPMF_le h10 h11 h20 h21) (Nat.cast_nonneg n))

/-- Total variation distance between `plantedClique n q₁` and `plantedClique n q₂` is at most
`n * |q₁ - q₂|`. -/
theorem dist_plantedClique_le (n : ℕ) {q₁ q₂ : ℝ} (h10 : 0 ≤ q₁) (h11 : q₁ ≤ 1)
    (h20 : 0 ≤ q₂) (h21 : q₂ ≤ 1) :
    dist (plantedClique n q₁ h10 h11) (plantedClique n q₂ h20 h21) ≤ (n : ℝ) * |q₁ - q₂| := by
  rw [plantedClique_eq_bind, plantedClique_eq_bind]
  exact (Cslib.Probability.PMF.dist_bind_le _ _ _).trans
    (dist_bernoulliPi_le n h10 h11 h20 h21)

end DisjointBlocks

end Papers.arxiv_2505_01990
