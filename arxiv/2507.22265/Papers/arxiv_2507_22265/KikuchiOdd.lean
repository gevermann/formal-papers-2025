module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.KikuchiEven
public import Papers.arxiv_2507_22265.KikuchiOddTrace

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Arity & Unified Semi-Random `k`-XOR Refutation (Claim 4.2, Theorems 7 & 9)

Completes Section 4 (`main.tex:427-644`) with fully self-contained, unconditional proofs under
standard Lean axioms:

- Universal descending-factorial lower bound `((r : ℝ) / 3) ^ s ≤ r.descFactorial s` for all
  `s ≤ r`, yielding the odd-arity Kikuchi average-degree lower bound
  `d_t / Δ ≥ (#H_t / (256 * 288 ^ k)) * (r / n) ^ (k / 2)` for all `k - 1 ≤ r ≤ n`.
- **Claim 4.2** (`claim: value upper bound for odd k`, `main.tex:602-616`) with deterministic
  trace-power certification and universal `c_almost` (independent of `k`).
- **Theorem 7** (`thm: refute semi random xor`, `main.tex:431-441`) and **Theorem 9**
  (`thm: refute semi random xor almost independence`, `main.tex:457-459`) unified across ALL
  arities `k ≥ 2` (even and odd) for weighted `k`-XOR schemes `w ∈ [-1, 1]^m`.
- Flexible-moment odd-arity refutation bound (`oddKikuchi_refute_flexible`) and direct
  `k = 0, 1` refutation bounds for bit-probe lower bounds (`BitProbe.lean`), plus a sharp
  satisfiability counterexample showing `m > n` is necessary when `k = 1`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Universal Descending-Factorial and Odd Kikuchi Average-Degree Bounds -/

/-- Elementary Stirling-type lower bound `((r : ℝ) / 3) ^ s ≤ (r.descFactorial s : ℝ)` valid
for ALL `s ≤ r` without any `2 * s ≤ r` gap. -/
theorem div_three_pow_le_descFactorial {r s : ℕ} (hsr : s ≤ r) :
    ((r : ℝ) / 3) ^ s ≤ (r.descFactorial s : ℝ) := by
  have hdesc : ∀ a b : ℕ, (a.descFactorial b : ℝ) = ∏ j ∈ range b, ((a - j : ℕ) : ℝ) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.descFactorial_succ, Nat.cast_mul, ih, prod_range_succ, mul_comm]
  have hterm : ∀ j ∈ range s,
      (r : ℝ) * ((s - j : ℕ) : ℝ) ≤ ((r - j : ℕ) : ℝ) * (s : ℝ) := by
    intro j hj
    have hjs : j < s := mem_range.mp hj
    have hnat : r * (s - j) ≤ (r - j) * s := by
      have h1 : j * s ≤ j * r := Nat.mul_le_mul_left j hsr
      zify [hjs.le, (hjs.le.trans hsr)]
      linarith
    exact_mod_cast hnat
  have hprod : (r : ℝ) ^ s * (s.factorial : ℝ) ≤ (r.descFactorial s : ℝ) * (s : ℝ) ^ s := by
    have hfac : (s.factorial : ℝ) = ∏ j ∈ range s, ((s - j : ℕ) : ℝ) := by
      rw [← hdesc s s, Nat.descFactorial_self]
    rw [hfac, hdesc r s]
    calc (r : ℝ) ^ s * ∏ j ∈ range s, ((s - j : ℕ) : ℝ)
        = (∏ _j ∈ range s, (r : ℝ)) * ∏ j ∈ range s, ((s - j : ℕ) : ℝ) := by simp
      _ = ∏ j ∈ range s, ((r : ℝ) * ((s - j : ℕ) : ℝ)) := (prod_mul_distrib).symm
      _ ≤ ∏ j ∈ range s, (((r - j : ℕ) : ℝ) * (s : ℝ)) := by
          have hple : ∀ T : Finset ℕ, (∀ j ∈ T, (r : ℝ) * ((s - j : ℕ) : ℝ) ≤
              ((r - j : ℕ) : ℝ) * (s : ℝ)) →
              (∏ j ∈ T, ((r : ℝ) * ((s - j : ℕ) : ℝ))) ≤
                ∏ j ∈ T, (((r - j : ℕ) : ℝ) * (s : ℝ)) := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | insert a T ha ih =>
              intro hT
              rw [prod_insert ha, prod_insert ha]
              exact mul_le_mul (hT a (mem_insert_self a T))
                (ih fun j hj ↦ hT j (mem_insert_of_mem hj))
                (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
          exact hple (range s) hterm
      _ = (∏ j ∈ range s, ((r - j : ℕ) : ℝ)) * ∏ _j ∈ range s, (s : ℝ) := prod_mul_distrib
      _ = (∏ j ∈ range s, ((r - j : ℕ) : ℝ)) * (s : ℝ) ^ s := by simp
  have hss_le : (s : ℝ) ^ s ≤ (3 : ℝ) ^ s * (s.factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
    have hfac_pos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have hexp_le : Real.exp (s : ℝ) ≤ (3 : ℝ) ^ s := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (s : ℝ) = Real.exp ((s : ℕ) * (1 : ℝ)) := by simp
        _ = (Real.exp 1) ^ s := Real.exp_nat_mul 1 s
        _ ≤ (3 : ℝ) ^ s := pow_le_pow_left₀ (Real.exp_pos 1).le h1 s
    have hdiv := hexp.trans hexp_le
    rwa [div_le_iff₀ hfac_pos] at hdiv
  have hfac_pos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hmain : (r : ℝ) ^ s * (s.factorial : ℝ) ≤
      (r.descFactorial s : ℝ) * (3 : ℝ) ^ s * (s.factorial : ℝ) := by
    calc (r : ℝ) ^ s * (s.factorial : ℝ)
        ≤ (r.descFactorial s : ℝ) * (s : ℝ) ^ s := hprod
      _ ≤ (r.descFactorial s : ℝ) * ((3 : ℝ) ^ s * (s.factorial : ℝ)) := by gcongr
      _ = (r.descFactorial s : ℝ) * (3 : ℝ) ^ s * (s.factorial : ℝ) := by ring
  have hcancel : (r : ℝ) ^ s ≤ (r.descFactorial s : ℝ) * (3 : ℝ) ^ s :=
    le_of_mul_le_mul_right hmain hfac_pos
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

private theorem choose_ge_self_of_pos_lt {a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) :
    a ≤ a.choose b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    by_cases h1 : b = 1
    · subst h1; simp
    · by_cases ha : b = a
      · subst ha; simp
      · have hpos : 1 ≤ a.choose (b - 1) := Nat.choose_pos (by omega)
        have hrec := ih (b := b) (by omega) (by omega)
        have hadd : (a + 1).choose b = a.choose (b - 1) + a.choose b := by
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          exact Nat.choose_succ_succ a b'
        omega

/-- For `1 ≤ s`, `2 ≤ r`, `s ≤ r`, and `r ≤ n` with `2 * s ≤ n`, `oddBalMult n r s ≥ 4`. -/
theorem four_le_oddBalMult {n r s : ℕ} (hs : 1 ≤ s) (hr2 : 2 ≤ r) (hsr : s ≤ r)
    (hrn : r ≤ n) (h2sn : 2 * s ≤ n) : 4 ≤ oddBalMult n r s := by
  rw [oddBalMult_eq]
  by_cases hs1 : s = 1
  · subst hs1
    have hcoeff : oddBalCoeff 1 = 2 := by rw [oddBalCoeff_eq]; decide
    rw [hcoeff, mul_one]
    have hch : 2 ≤ (2 * n - 2).choose (r - 1) := by
      have hge := choose_ge_self_of_pos_lt (a := 2 * n - 2) (b := r - 1) (by omega) (by omega)
      omega
    omega
  · have hs2 : 2 ≤ s := by omega
    have hch_pos : 1 ≤ (2 * n - 2 * s).choose (r - s) := Nat.choose_pos (by omega)
    have hcoeff4 : 4 ≤ oddBalCoeff s := by
      have h1 : 2 ≤ s.choose (s / 2) := by
        have hge := choose_ge_self_of_pos_lt (a := s) (b := s / 2) (by omega) (by omega)
        omega
      have h2 : 1 ≤ s.choose (s - s / 2) := Nat.choose_pos (by omega)
      rw [oddBalCoeff_eq]
      split_ifs
      · nlinarith
      · nlinarith
    exact (by omega : 4 ≤ 4 * 1).trans (Nat.mul_le_mul hcoeff4 hch_pos)

/-- Positivity of `oddGoodMult n r s` whenever `4 ≤ oddBalMult n r s`. -/
theorem oddGoodMult_pos {n r s : ℕ} (h4 : 4 ≤ oddBalMult n r s) : 0 < oddGoodMult n r s := by
  rw [oddGoodMult_eq]
  omega

/-- Lower bound `(oddBalMult n r s : ℝ) / 4 ≤ (oddGoodMult n r s : ℝ)` whenever `4 ≤ oddBalMult`. -/
theorem oddBalMult_div_four_le_oddGoodMult {n r s : ℕ} (h4 : 4 ≤ oddBalMult n r s) :
    (oddBalMult n r s : ℝ) / 4 ≤ (oddGoodMult n r s : ℝ) := by
  have hnat : oddBalMult n r s ≤ 4 * oddGoodMult n r s := by
    rw [oddGoodMult_eq]
    omega
  have hR : (oddBalMult n r s : ℝ) ≤ 4 * (oddGoodMult n r s : ℝ) := by exact_mod_cast hnat
  linarith

private theorem descFactorial_mul_factorial_sub_aux {a b : ℕ} (h : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hfac : (a - b) * (a - (b + 1)).factorial = (a - b).factorial := by
      have h1 : a - b = (a - (b + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    calc a.descFactorial (b + 1) * (a - (b + 1)).factorial
        = (a - b) * a.descFactorial b * (a - (b + 1)).factorial := by rw [Nat.descFactorial_succ]
      _ = a.descFactorial b * ((a - b) * (a - (b + 1)).factorial) := by ring
      _ = a.descFactorial b * (a - b).factorial := by rw [hfac]
      _ = a.factorial := ih (by omega)

/-- Factorial ratio identity for `(2n - 2s).choose (r - s) / (2n).choose r`. -/
private theorem choose_ratio_oddKikuchi_aux {n r s : ℕ} (hsr : s ≤ r) (hrn : r + s ≤ 2 * n) :
    ((2 * n - 2 * s).choose (r - s) : ℝ) * ((2 * n).descFactorial (2 * s) : ℝ) =
      ((2 * n).choose r : ℝ) * (r.descFactorial s : ℝ) * ((2 * n - r).descFactorial s : ℝ) := by
  have hnat : (2 * n - 2 * s).choose (r - s) * (2 * n).descFactorial (2 * s) =
      (2 * n).choose r * r.descFactorial s * (2 * n - r).descFactorial s := by
    have hmul : (2 * n).choose r * r.factorial * (2 * n - r).factorial = (2 * n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * n by omega)
      simpa [mul_assoc] using this
    have hmul' : (2 * n - 2 * s).choose (r - s) * (r - s).factorial * (2 * n - r - s).factorial =
        (2 * n - 2 * s).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show r - s ≤ 2 * n - 2 * s by omega)
      have hsub : 2 * n - 2 * s - (r - s) = 2 * n - r - s := by omega
      rw [hsub] at h1
      simpa [mul_assoc] using h1
    have hf1 : r.descFactorial s * (r - s).factorial = r.factorial :=
      descFactorial_mul_factorial_sub_aux hsr
    have hf2 : (2 * n - r).descFactorial s * (2 * n - r - s).factorial = (2 * n - r).factorial :=
      descFactorial_mul_factorial_sub_aux (by omega)
    have hf3 : (2 * n).descFactorial (2 * s) * (2 * n - 2 * s).factorial = (2 * n).factorial :=
      descFactorial_mul_factorial_sub_aux (by omega)
    have hpos : 0 < (r - s).factorial * (2 * n - r - s).factorial * (2 * n - 2 * s).factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (2 * n - 2 * s).choose (r - s) * (2 * n).descFactorial (2 * s) *
          ((r - s).factorial * (2 * n - r - s).factorial * (2 * n - 2 * s).factorial)
        = ((2 * n - 2 * s).choose (r - s) * (r - s).factorial * (2 * n - r - s).factorial) *
            ((2 * n).descFactorial (2 * s) * (2 * n - 2 * s).factorial) := by ring
      _ = (2 * n - 2 * s).factorial * (2 * n).factorial := by rw [hmul', hf3]
      _ = (2 * n - 2 * s).factorial *
            ((2 * n).choose r * r.factorial * (2 * n - r).factorial) := by rw [hmul]
      _ = (2 * n - 2 * s).factorial *
            ((2 * n).choose r * (r.descFactorial s * (r - s).factorial) *
              ((2 * n - r).descFactorial s * (2 * n - r - s).factorial)) := by rw [hf1, hf2]
      _ = (2 * n).choose r * r.descFactorial s * (2 * n - r).descFactorial s *
            ((r - s).factorial * (2 * n - r - s).factorial * (2 * n - 2 * s).factorial) := by ring
  exact_mod_cast hnat

/-- Universal multiplicity ratio bound: for ALL `1 ≤ s`, `2 ≤ r`, `s ≤ r`, `r ≤ n`, `2 * s ≤ n`:
`(1 / 4) * (1 / 36) ^ s * (r / n) ^ s ≤ oddGoodMult n r s / (2n).choose r`. -/
theorem oddGoodMult_div_choose_ge {n r s : ℕ} (hs : 1 ≤ s) (hr2 : 2 ≤ r) (hsr : s ≤ r)
    (hrn : r ≤ n) (h2sn : 2 * s ≤ n) :
    (1 / 4 : ℝ) * (1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s ≤
      (oddGoodMult n r s : ℝ) / ((2 * n).choose r : ℝ) := by
  have h4 := four_le_oddBalMult hs hr2 hsr hrn h2sn
  have hch_pos : (0 : ℝ) < (2 * n).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbal_ge : (1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s ≤
      (oddBalMult n r s : ℝ) / ((2 * n).choose r : ℝ) := by
    have hcoeff : (1 : ℝ) ≤ oddBalCoeff s := by exact_mod_cast oddBalCoeff_pos s
    have hdesc_r := div_three_pow_le_descFactorial hsr
    have hdesc_nr : ((n : ℝ) / 3) ^ s ≤ ((2 * n - r).descFactorial s : ℝ) := by
      have h1 := div_three_pow_le_descFactorial (r := 2 * n - r) (s := s) (by omega)
      have h2 : (n : ℝ) ≤ ((2 * n - r : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * n - r by omega)
      exact (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right h2 (by norm_num)) s).trans h1
    have hdesc_2n : ((2 * n).descFactorial (2 * s) : ℝ) ≤ (4 : ℝ) ^ s * (n : ℝ) ^ (2 * s) := by
      have hnat : (2 * n).descFactorial (2 * s) ≤ (2 * n) ^ (2 * s) :=
        Nat.descFactorial_le_pow (2 * n) (2 * s)
      have hR : ((2 * n).descFactorial (2 * s) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * s) := by
        exact_mod_cast hnat
      calc _ ≤ (2 * (n : ℝ)) ^ (2 * s) := by simpa using hR
        _ = (2 : ℝ) ^ (2 * s) * (n : ℝ) ^ (2 * s) := mul_pow _ _ _
        _ = (4 : ℝ) ^ s * (n : ℝ) ^ (2 * s) := by rw [pow_mul]; norm_num
    have hdesc_2n_pos : (0 : ℝ) < (2 * n).descFactorial (2 * s) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hid := choose_ratio_oddKikuchi_aux (n := n) hsr (by omega)
    have hratio : ((r : ℝ) / 3) ^ s * ((n : ℝ) / 3) ^ s / ((4 : ℝ) ^ s * (n : ℝ) ^ (2 * s)) ≤
        ((2 * n - 2 * s).choose (r - s) : ℝ) / ((2 * n).choose r : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hch_pos]
      calc ((r : ℝ) / 3) ^ s * ((n : ℝ) / 3) ^ s * ((2 * n).choose r : ℝ)
          ≤ (r.descFactorial s : ℝ) * ((2 * n - r).descFactorial s : ℝ) *
              ((2 * n).choose r : ℝ) := by gcongr
        _ = ((2 * n).choose r : ℝ) * (r.descFactorial s : ℝ) *
              ((2 * n - r).descFactorial s : ℝ) := by ring
        _ = ((2 * n - 2 * s).choose (r - s) : ℝ) * ((2 * n).descFactorial (2 * s) : ℝ) :=
              hid.symm
        _ ≤ ((2 * n - 2 * s).choose (r - s) : ℝ) * ((4 : ℝ) ^ s * (n : ℝ) ^ (2 * s)) := by
              gcongr
    have hlhs : ((r : ℝ) / 3) ^ s * ((n : ℝ) / 3) ^ s / ((4 : ℝ) ^ s * (n : ℝ) ^ (2 * s)) =
        (1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s := by
      rw [show (n : ℝ) ^ (2 * s) = ((n : ℝ) ^ 2) ^ s by rw [← pow_mul, mul_comm],
        ← mul_pow, ← mul_pow, ← div_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    rw [hlhs] at hratio
    rw [oddBalMult_eq, Nat.cast_mul, mul_div_assoc]
    calc (1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s
        = 1 * ((1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s) := (one_mul _).symm
      _ ≤ (oddBalCoeff s : ℝ) * (((2 * n - 2 * s).choose (r - s) : ℝ) / ((2 * n).choose r : ℝ)) :=
          mul_le_mul hcoeff hratio (by positivity) (by positivity)
  have hgood := oddBalMult_div_four_le_oddGoodMult h4
  calc (1 / 4 : ℝ) * (1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s
      = (1 / 4 : ℝ) * ((1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s) := by ring
    _ ≤ (1 / 4 : ℝ) * ((oddBalMult n r s : ℝ) / ((2 * n).choose r : ℝ)) := by gcongr
    _ = ((oddBalMult n r s : ℝ) / 4) / ((2 * n).choose r : ℝ) := by ring
    _ ≤ (oddGoodMult n r s : ℝ) / ((2 * n).choose r : ℝ) := by gcongr

/-- **Odd-Arity Average-Degree-to-Cap Lower Bound**: under `τ = oddPeelThreshold k n r τ_base`
with `2 ≤ τ_base`, `3 ≤ k`, `k - 1 ≤ r ≤ n`, `2 * k ≤ n`, `1 ≤ t ≤ k - 1`:
`(#(P.levelEdges t) / (256 * 288 ^ k)) * (r / n) ^ (k / 2) ≤ d_t / Δ`. -/
theorem oddKikuchiAvgDeg_div_cap_ge {k n m r τ_base t : ℕ}
    (hτb : 2 ≤ τ_base) (hk3 : 3 ≤ k) (hkr : k - 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    {H : UniformMultiHypergraph k n m}
    (P : OddPeelDecomp H (oddPeelThreshold k n r τ_base)) :
    let τt := oddPeelThreshold k n r τ_base t
    let s := k - t
    (#(P.levelEdges t) : ℝ) / (256 * (288 : ℝ) ^ k) * ((r : ℝ) / n) ^ ((k : ℝ) / 2) ≤
      oddKikuchiAvgDeg (P.buckets t).length τt n r s / (oddDegreeCap k τ_base : ℝ) := by
  intro τt s
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have hsr : s ≤ r := by omega
  have h2sn : 2 * s ≤ n := by omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hr1.trans hrn)
  have hτt_ge : τ_base ≤ τt := base_le_oddPeelThreshold hr1 hrn
  have hτt2 : 2 ≤ τt := hτb.trans hτt_ge
  have hτsub_ge : (τt : ℝ) / 2 ≤ ((τt - 1 : ℕ) : ℝ) := by
    have hnat : τt ≤ 2 * (τt - 1) := by omega
    have hR : (τt : ℝ) ≤ 2 * ((τt - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hτt_lb : (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - t) ≤ (τt : ℝ) :=
    le_oddPeelThreshold_real k n r τ_base t
  have hgood_ratio := oddGoodMult_div_choose_ge hs1 hr2 hsr hrn h2sn
  have hM : (#(P.levelEdges t) : ℝ) = ((P.buckets t).length : ℝ) * (τt : ℝ) := by
    exact_mod_cast P.card_levelEdges ht1 htk
  have hd_eq : oddKikuchiAvgDeg (P.buckets t).length τt n r s =
      (#(P.levelEdges t) : ℝ) * ((τt - 1 : ℕ) : ℝ) *
        ((oddGoodMult n r s : ℝ) / ((2 * n).choose r : ℝ)) := by
    rw [oddKikuchiAvgDeg_eq, hM]
    push_cast
    ring
  have hΔ_eq : (oddDegreeCap k τ_base : ℝ) = 32 * (8 : ℝ) ^ k * (τ_base : ℝ) := by
    rw [oddDegreeCap_eq]
    push_cast
    ring
  have hτb_pos : (0 : ℝ) < τ_base := by exact_mod_cast (show 0 < τ_base by omega)
  have h36 : (1 / 36 : ℝ) ^ k ≤ (1 / 36 : ℝ) ^ s :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  -- Exponent comparison: `((n / r) ^ max(0, k/2 - t)) * (r / n) ^ s ≥ (r / n) ^ (k / 2)`
  have hpow_ge : ((r : ℝ) / n) ^ ((k : ℝ) / 2) ≤
      ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - t) * ((r : ℝ) / n) ^ s := by
    have hrn_pos : (0 : ℝ) < (r : ℝ) / n := by positivity
    have hrn_le1 : (r : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hrn)
    have hinv : (n : ℝ) / r = ((r : ℝ) / n)⁻¹ := by field_simp
    rw [hinv, Real.inv_rpow hrn_pos.le, ← Real.rpow_neg hrn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_add hrn_pos]
    apply Real.rpow_le_rpow_of_exponent_ge hrn_pos hrn_le1
    have hs_eq : (s : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
    rw [hs_eq]
    by_cases hcmp : (0 : ℝ) ≤ (k : ℝ) / 2 - (t : ℝ)
    · rw [max_eq_right hcmp]; linarith
    · rw [max_eq_left (le_of_not_ge hcmp)]; linarith
  have hd_ge : (#(P.levelEdges t) : ℝ) * ((τ_base : ℝ) / 8) * (1 / 36 : ℝ) ^ k *
      ((r : ℝ) / n) ^ ((k : ℝ) / 2) ≤ oddKikuchiAvgDeg (P.buckets t).length τt n r s := by
    rw [hd_eq]
    calc (#(P.levelEdges t) : ℝ) * ((τ_base : ℝ) / 8) * (1 / 36 : ℝ) ^ k *
            ((r : ℝ) / n) ^ ((k : ℝ) / 2)
        ≤ (#(P.levelEdges t) : ℝ) * ((τ_base : ℝ) / 8) * (1 / 36 : ℝ) ^ s *
            (((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - t) * ((r : ℝ) / n) ^ s) := by gcongr
      _ = (#(P.levelEdges t) : ℝ) *
            ((τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - t) / 2) *
            ((1 / 4 : ℝ) * (1 / 36 : ℝ) ^ s * ((r : ℝ) / n) ^ s) := by ring
      _ ≤ (#(P.levelEdges t) : ℝ) * ((τt : ℝ) / 2) *
            ((oddGoodMult n r s : ℝ) / ((2 * n).choose r : ℝ)) := by gcongr
      _ ≤ (#(P.levelEdges t) : ℝ) * ((τt - 1 : ℕ) : ℝ) *
            ((oddGoodMult n r s : ℝ) / ((2 * n).choose r : ℝ)) := by gcongr
  rw [hΔ_eq, le_div_iff₀ (by positivity)]
  calc (#(P.levelEdges t) : ℝ) / (256 * (288 : ℝ) ^ k) * ((r : ℝ) / n) ^ ((k : ℝ) / 2) *
        (32 * (8 : ℝ) ^ k * (τ_base : ℝ))
      = (#(P.levelEdges t) : ℝ) * ((τ_base : ℝ) / 8) * (1 / 36 : ℝ) ^ k *
          ((r : ℝ) / n) ^ ((k : ℝ) / 2) := by
        have h288 : (288 : ℝ) ^ k = (8 : ℝ) ^ k * (36 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h288, one_div, inv_pow]
        field_simp
        ring
    _ ≤ oddKikuchiAvgDeg (P.buckets t).length τt n r s := hd_ge

/-! ### Flexible-Moment Odd-Arity Spectral Refutation Engine -/

/-- Level-`t` spectral threshold `λ_t = max (ε^2 / 64) (√(m / M_t) * ε^2 / (64 √k))` ensuring
BOTH `λ_t ≥ ε^2 / 64` (universal `c_almost` with zero `k` dependence) AND exact `M_t`
cancellation in `(d_t / Δ) * λ_t^2`. -/
noncomputable def oddLevelThresh (k m Mt : ℕ) (ε : ℝ) : ℝ :=
  max (ε ^ 2 / 64) (Real.sqrt ((m : ℝ) / Mt) * (ε ^ 2 / (64 * Real.sqrt k)))

/-- `oddLevelThresh` is always at least `ε ^ 2 / 64`. -/
theorem sq_div_64_le_oddLevelThresh (k m Mt : ℕ) (ε : ℝ) :
    ε ^ 2 / 64 ≤ oddLevelThresh k m Mt ε :=
  le_max_left _ _

/-- `oddLevelThresh` is positive whenever `0 < ε`. -/
theorem oddLevelThresh_pos {k m Mt : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < oddLevelThresh k m Mt ε :=
  lt_of_lt_of_le (by positivity) (sq_div_64_le_oddLevelThresh k m Mt ε)

/-- Exact cancellation bound `(M_t : ℝ) * oddLevelThresh k m Mt ε ^ 2 ≥ (m / k) * (ε^4 / 4096)`
for all `0 < Mt`, `1 ≤ k`, `0 < ε`. -/
theorem mul_oddLevelThresh_sq_ge {k m Mt : ℕ} (hk : 1 ≤ k) (hMt : 0 < Mt) {ε : ℝ} (hε : 0 < ε) :
    ((m : ℝ) / k) * (ε ^ 4 / 4096) ≤ (Mt : ℝ) * oddLevelThresh k m Mt ε ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hMt_pos : (0 : ℝ) < Mt := by exact_mod_cast hMt
  by_cases hheavy : (m : ℝ) / k ≤ Mt
  · have h1 := sq_div_64_le_oddLevelThresh k m Mt ε
    have hsq : ε ^ 4 / 4096 ≤ oddLevelThresh k m Mt ε ^ 2 := by
      have : (ε ^ 2 / 64) ^ 2 = ε ^ 4 / 4096 := by ring
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) h1 2
    exact mul_le_mul hheavy hsq (by positivity) hMt_pos.le
  · have h2 : Real.sqrt ((m : ℝ) / Mt) * (ε ^ 2 / (64 * Real.sqrt k)) ≤
        oddLevelThresh k m Mt ε := le_max_right _ _
    have hsq : ((m : ℝ) / Mt) * (ε ^ 4 / (4096 * k)) ≤ oddLevelThresh k m Mt ε ^ 2 := by
      have hlhs : (Real.sqrt ((m : ℝ) / Mt) * (ε ^ 2 / (64 * Real.sqrt k))) ^ 2 =
          ((m : ℝ) / Mt) * (ε ^ 4 / (4096 * k)) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]
        ring
      rw [← hlhs]
      exact pow_le_pow_left₀ (by positivity) h2 2
    calc ((m : ℝ) / k) * (ε ^ 4 / 4096)
        = (Mt : ℝ) * (((m : ℝ) / Mt) * (ε ^ 4 / (4096 * k))) := by field_simp
      _ ≤ (Mt : ℝ) * oddLevelThresh k m Mt ε ^ 2 := by gcongr

/-- **Deterministic Soundness of the Odd-Arity Multi-Level Trace Certificate**:
If `0 < ε ≤ 1`, `#P.leftover / m ≤ ε / 8`, `64 / ε^2 ≤ τ_base`, and every nonempty level
`t ∈ [1, k - 1]` with `oddLevelThresh k m (#(P.levelEdges t)) ε < 1` satisfies
`‖B^{(t)}_b‖_{2→2} ≤ oddLevelThresh k m (#(P.levelEdges t)) ε`, then `ψ.val b ≤ ε`!
(Levels with `1 ≤ oddLevelThresh` automatically satisfy `#H_t / m ≤ ε / (4 * k)`.) -/
theorem oddKikuchi_val_le_of_spectral_bounds {k n m r τ_base : ℕ}
    (hm : 0 < m) (hk3 : 3 ≤ k) (hr1 : 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n) (hkr : k - 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτb_ge : 64 / ε ^ 2 ≤ (τ_base : ℝ)) (hτb2 : 2 ≤ τ_base)
    {ψ : WeightedKXORScheme k n m}
    (P : OddPeelDecomp ψ.hypergraph (oddPeelThreshold k n r τ_base))
    (G : ∀ t ∈ Icc 1 (k - 1),
      OddLevelGoodPairs ψ.hypergraph (P.buckets t) (k - t) (oddDegreeCap k τ_base) (r := r))
    (hleft : (#P.leftover : ℝ) / m ≤ ε / 8)
    {b : Fin m → Bool}
    (hspec : ∀ (t : ℕ) (ht : t ∈ Icc 1 (k - 1)), 0 < (P.buckets t).length →
      oddLevelThresh k m #(P.levelEdges t) ε < 1 →
      symmOpNorm (oddKikuchiReweighted ψ (G t ht) (oddPeelThreshold k n r τ_base t) b)
        (oddKikuchiReweighted_isHermitian ψ (G t ht) (oddPeelThreshold k n r τ_base t) b) ≤
        oddLevelThresh k m #(P.levelEdges t) ε) :
    ψ.val b ≤ ε := by
  rw [WeightedKXORScheme.val_le_iff]
  intro x
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hτ_pos : ∀ t, 1 ≤ oddPeelThreshold k n r τ_base t := one_le_oddPeelThreshold k n r τ_base
  -- Per-level magnitude bound
  have hper_t : ∀ t ∈ Icc 1 (k - 1),
      |(∑ c ∈ P.levelEdges t,
          ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| ≤
        (#(P.levelEdges t) : ℝ) / m * (ε / 8) +
        (if (m : ℝ) / k ≤ #(P.levelEdges t) then (#(P.levelEdges t) : ℝ) / m * (ε / 4)
          else ε / (4 * k)) := by
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have htk : t ≤ k - 1 := (mem_Icc.mp ht).2
    by_cases hL : (P.buckets t).length = 0
    · have hM0 : P.levelEdges t = ∅ := by
        rw [← card_eq_zero, P.card_levelEdges ht1 htk, hL, zero_mul]
      rw [hM0, sum_empty, zero_div, abs_zero]
      split_ifs <;> positivity
    · have hLpos : 0 < (P.buckets t).length := Nat.pos_of_ne_zero hL
      have hτt_ge : τ_base ≤ oddPeelThreshold k n r τ_base t := base_le_oddPeelThreshold hr1 hrn
      have hτt2 : 2 ≤ oddPeelThreshold k n r τ_base t := hτb2.trans hτt_ge
      have hM_pos : (0 : ℝ) < #(P.levelEdges t) := by
        rw [P.card_levelEdges ht1 htk]
        have : 0 < (P.buckets t).length * oddPeelThreshold k n r τ_base t := by
          have : 0 < oddPeelThreshold k n r τ_base t := by omega
          positivity
        exact_mod_cast this
      by_cases hlam1 : 1 ≤ oddLevelThresh k m #(P.levelEdges t) ε
      · -- Tiny-level deterministic shortcut: `1 ≤ oddLevelThresh` implies `#H_t / m ≤ ε / (4 * k)`
        have hlt1 : ε ^ 2 / 64 < 1 := by nlinarith
        have hright :
            1 ≤ Real.sqrt ((m : ℝ) / #(P.levelEdges t)) * (ε ^ 2 / (64 * Real.sqrt k)) := by
          unfold oddLevelThresh at hlam1
          rcases le_max_iff.mp hlam1 with h1 | h2
          · linarith
          · exact h2
        have hsq1 : (1 : ℝ) ≤ ((m : ℝ) / #(P.levelEdges t)) * (ε ^ 4 / (4096 * k)) := by
          have hpow := pow_le_pow_left₀ zero_le_one hright 2
          rw [one_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hk_pos.le] at hpow
          have heq : (ε ^ 2) ^ 2 / (64 ^ 2 * (k : ℝ)) = ε ^ 4 / (4096 * k) := by ring
          rwa [heq] at hpow
        have hMm_le : (#(P.levelEdges t) : ℝ) / m ≤ ε ^ 4 / (4096 * k) := by
          have h1 : (#(P.levelEdges t) : ℝ) ≤ (m : ℝ) * (ε ^ 4 / (4096 * k)) := by
            have := mul_le_mul_of_nonneg_left hsq1 hM_pos.le
            field_simp at this ⊢
            linarith
          rwa [div_le_iff₀ hmR, mul_comm]
        have hnot_heavy : ¬((m : ℝ) / k ≤ (#(P.levelEdges t) : ℝ)) := by
          intro hhv
          have hge : 1 / (k : ℝ) ≤ (#(P.levelEdges t) : ℝ) / m := by
            rw [div_le_div_iff₀ hk_pos hmR]
            have := (div_le_iff₀ hk_pos).mp hhv
            linarith
          have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
          have : 1 / (k : ℝ) ≤ ε ^ 4 / (4096 * k) := hge.trans hMm_le
          rw [div_le_div_iff₀ hk_pos (by positivity)] at this
          nlinarith
        have htriv :
            |(∑ c ∈ P.levelEdges t,
              ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| ≤
            (#(P.levelEdges t) : ℝ) / m := by
          rw [abs_div, abs_of_pos hmR]
          gcongr
          calc |∑ c ∈ P.levelEdges t,
                ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x|
              ≤ ∑ c ∈ P.levelEdges t,
                  |ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ _c ∈ P.levelEdges t, (1 : ℝ) := by
                refine sum_le_sum fun c _ ↦ ?_
                rw [abs_mul, abs_mul, abs_signVal, abs_chi, mul_one, mul_one]
                exact ψ.abs_weight_le_one c
            _ = #(P.levelEdges t) := by simp
        rw [ite_eq_right hnot_heavy]
        have hε4_le : ε ^ 4 / (4096 * k) ≤ ε / (4 * k) := by
          have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
          have hε41 : ε ^ 4 ≤ ε := by
            have hmul : ε ^ 4 = ε * ε ^ 3 := by ring
            nlinarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith only [htriv, hMm_le, hε4_le,
          show (0 : ℝ) ≤ (#(P.levelEdges t) : ℝ) / m * (ε / 8) by positivity]
      · push Not at hlam1
        have hgood : 0 < oddGoodMult n r (k - t) :=
          oddGoodMult_pos (four_le_oddBalMult (by omega) (by omega) (by omega) hrn (by omega))
        have hclaim := claim_value_as_quadratic_form_odd hm (by omega) hτ_pos P ht1 htk hLpos hτt2
          hgood (G t ht) b x
        have hnorm_le := hspec t ht hLpos hlam1
        have hinv_τ : ((oddPeelThreshold k n r τ_base t : ℝ))⁻¹ ≤ ε ^ 2 / 64 := by
          have h1 : 64 / ε ^ 2 ≤ (oddPeelThreshold k n r τ_base t : ℝ) :=
            hτb_ge.trans (by exact_mod_cast hτt_ge)
          rw [inv_le_comm₀ (by positivity) (by positivity)]
          simpa [one_div, inv_div] using h1
        have hsq_le :
            ((∑ c ∈ P.levelEdges t,
              ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m) ^ 2 ≤
            (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 *
              (ε ^ 2 / 64 + 2 * oddLevelThresh k m #(P.levelEdges t) ε) :=
          hclaim.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        -- Take square root using `√(a + b) ≤ √a + √b`
        have hsqrt_le :
            |(∑ c ∈ P.levelEdges t,
              ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| ≤
            (#(P.levelEdges t) : ℝ) / m * (ε / 8) +
            (#(P.levelEdges t) : ℝ) / m *
              Real.sqrt (2 * oddLevelThresh k m #(P.levelEdges t) ε) := by
          have h1 := Real.sqrt_le_sqrt hsq_le
          rw [Real.sqrt_sq_eq_abs, ← div_pow, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)] at h1
          have h2 : Real.sqrt (ε ^ 2 / 64 + 2 * oddLevelThresh k m #(P.levelEdges t) ε) ≤
              ε / 8 + Real.sqrt (2 * oddLevelThresh k m #(P.levelEdges t) ε) := by
            have hlt_nn : 0 ≤ 2 * oddLevelThresh k m #(P.levelEdges t) ε :=
              mul_nonneg (by norm_num) (oddLevelThresh_pos hε).le
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            have hsq := Real.sq_sqrt hlt_nn
            have hnn := Real.sqrt_nonneg (2 * oddLevelThresh k m #(P.levelEdges t) ε)
            nlinarith
          calc _ ≤ (#(P.levelEdges t) : ℝ) / m *
                (ε / 8 + Real.sqrt (2 * oddLevelThresh k m #(P.levelEdges t) ε)) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ = _ := by ring
        -- Bound the second term cleanly in the heavy vs. light case
        have hsec : (#(P.levelEdges t) : ℝ) / m *
              Real.sqrt (2 * oddLevelThresh k m #(P.levelEdges t) ε) ≤
            if (m : ℝ) / k ≤ #(P.levelEdges t) then (#(P.levelEdges t) : ℝ) / m * (ε / 4)
            else ε / (4 * k) := by
          by_cases hheavy : (m : ℝ) / k ≤ #(P.levelEdges t)
          · rw [ite_eq_left hheavy]
            have hmax : oddLevelThresh k m #(P.levelEdges t) ε = ε ^ 2 / 64 := by
              unfold oddLevelThresh
              apply max_eq_left
              have hdiv_le : (m : ℝ) / #(P.levelEdges t) ≤ k := by
                rw [div_le_iff₀ hM_pos]
                have := (div_le_iff₀ hk_pos).mp hheavy
                linarith
              have hsqrt_le' : Real.sqrt ((m : ℝ) / #(P.levelEdges t)) ≤ Real.sqrt k :=
                Real.sqrt_le_sqrt hdiv_le
              have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
              calc Real.sqrt ((m : ℝ) / #(P.levelEdges t)) * (ε ^ 2 / (64 * Real.sqrt k))
                  ≤ Real.sqrt k * (ε ^ 2 / (64 * Real.sqrt k)) := by gcongr
                _ = ε ^ 2 / 64 := by field_simp
            rw [hmax]
            have hsq4 : Real.sqrt (2 * (ε ^ 2 / 64)) ≤ ε / 4 := by
              rw [← Real.sqrt_sq (show 0 ≤ ε / 4 by positivity)]
              apply Real.sqrt_le_sqrt
              nlinarith
            exact mul_le_mul_of_nonneg_left hsq4 (by positivity)
          · rw [ite_eq_right hheavy]
            push Not at hheavy
            have hmax : oddLevelThresh k m #(P.levelEdges t) ε =
                Real.sqrt ((m : ℝ) / #(P.levelEdges t)) * (ε ^ 2 / (64 * Real.sqrt k)) := by
              unfold oddLevelThresh
              apply max_eq_right
              have hdiv_ge : (k : ℝ) ≤ (m : ℝ) / #(P.levelEdges t) := by
                rw [le_div_iff₀ hM_pos]
                have := (lt_div_iff₀ hk_pos).mp hheavy
                linarith
              have hsqrt_ge : Real.sqrt k ≤ Real.sqrt ((m : ℝ) / #(P.levelEdges t)) :=
                Real.sqrt_le_sqrt hdiv_ge
              have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
              calc ε ^ 2 / 64 = Real.sqrt k * (ε ^ 2 / (64 * Real.sqrt k)) := by field_simp
                _ ≤ Real.sqrt ((m : ℝ) / #(P.levelEdges t)) * (ε ^ 2 / (64 * Real.sqrt k)) := by
                    gcongr
            rw [hmax]
            have hsq_goal :
                ((#(P.levelEdges t) : ℝ) / m *
                  Real.sqrt (2 * (Real.sqrt ((m : ℝ) / #(P.levelEdges t)) *
                    (ε ^ 2 / (64 * Real.sqrt k))))) ^ 2 ≤ (ε / (4 * k)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have hMm_le : (#(P.levelEdges t) : ℝ) / m ≤ 1 / k := by
                rw [div_le_div_iff₀ hmR hk_pos]
                have := (lt_div_iff₀ hk_pos).mp hheavy
                linarith
              have hratio_sq : ((#(P.levelEdges t) : ℝ) / m) ^ 2 *
                  Real.sqrt ((m : ℝ) / #(P.levelEdges t)) ≤
                  1 / (k * Real.sqrt k) := by
                have hinner : ((#(P.levelEdges t) : ℝ) / m) ^ 2 *
                    Real.sqrt ((m : ℝ) / #(P.levelEdges t)) =
                    ((#(P.levelEdges t) : ℝ) / m) *
                      Real.sqrt ((#(P.levelEdges t) : ℝ) / m) := by
                  have h1 : Real.sqrt ((#(P.levelEdges t) : ℝ) / m) *
                      Real.sqrt ((m : ℝ) / #(P.levelEdges t)) = 1 := by
                    rw [← Real.sqrt_mul (by positivity)]
                    have : (#(P.levelEdges t) : ℝ) / m * ((m : ℝ) / #(P.levelEdges t)) = 1 := by
                      field_simp
                    rw [this, Real.sqrt_one]
                  have h2 : (#(P.levelEdges t) : ℝ) / m *
                      Real.sqrt ((m : ℝ) / #(P.levelEdges t)) =
                      Real.sqrt ((#(P.levelEdges t) : ℝ) / m) := by
                    have hsq' : Real.sqrt ((#(P.levelEdges t) : ℝ) / m) *
                        Real.sqrt ((#(P.levelEdges t) : ℝ) / m) =
                        (#(P.levelEdges t) : ℝ) / m :=
                      Real.mul_self_sqrt (by positivity)
                    calc (#(P.levelEdges t) : ℝ) / m * Real.sqrt ((m : ℝ) / #(P.levelEdges t))
                        = Real.sqrt ((#(P.levelEdges t) : ℝ) / m) *
                            (Real.sqrt ((#(P.levelEdges t) : ℝ) / m) *
                              Real.sqrt ((m : ℝ) / #(P.levelEdges t))) := by rw [← mul_assoc, hsq']
                      _ = Real.sqrt ((#(P.levelEdges t) : ℝ) / m) := by rw [h1, mul_one]
                  calc ((#(P.levelEdges t) : ℝ) / m) ^ 2 * Real.sqrt ((m : ℝ) / #(P.levelEdges t))
                      = (#(P.levelEdges t) : ℝ) / m *
                          ((#(P.levelEdges t) : ℝ) / m *
                            Real.sqrt ((m : ℝ) / #(P.levelEdges t))) := by
                        ring
                    _ = (#(P.levelEdges t) : ℝ) / m *
                          Real.sqrt ((#(P.levelEdges t) : ℝ) / m) := by rw [h2]
                rw [hinner]
                have hsqrt_le' : Real.sqrt ((#(P.levelEdges t) : ℝ) / m) ≤ Real.sqrt (1 / k) :=
                  Real.sqrt_le_sqrt hMm_le
                rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt_le'
                calc (#(P.levelEdges t) : ℝ) / m * Real.sqrt ((#(P.levelEdges t) : ℝ) / m)
                    ≤ (1 / k) * (1 / Real.sqrt k) := by gcongr
                  _ = 1 / (k * Real.sqrt k) := by ring
              calc ((#(P.levelEdges t) : ℝ) / m) ^ 2 *
                    (2 * (Real.sqrt ((m : ℝ) / #(P.levelEdges t)) * (ε ^ 2 / (64 * Real.sqrt k))))
                  = (((#(P.levelEdges t) : ℝ) / m) ^ 2 * Real.sqrt ((m : ℝ) / #(P.levelEdges t))) *
                      (ε ^ 2 / (32 * Real.sqrt k)) := by ring
                _ ≤ (1 / (k * Real.sqrt k)) * (ε ^ 2 / (32 * Real.sqrt k)) := by gcongr
                _ = ε ^ 2 / (32 * k ^ 2) := by
                      have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
                      have hden : ((k : ℝ) * Real.sqrt k) * (32 * Real.sqrt k) = 32 * k ^ 2 := by
                        calc ((k : ℝ) * Real.sqrt k) * (32 * Real.sqrt k)
                            = 32 * (k : ℝ) * (Real.sqrt k * Real.sqrt k) := by ring
                          _ = 32 * (k : ℝ) * k := by rw [hsk]
                          _ = 32 * k ^ 2 := by ring
                      rw [div_mul_div_comm, one_mul, hden]
                _ ≤ (ε / (4 * k)) ^ 2 := by
                      rw [div_pow, mul_pow]
                      have h16 : (16 : ℝ) * (k : ℝ) ^ 2 ≤ 32 * (k : ℝ) ^ 2 := by
                        have hkp : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
                        linarith only [hkp]
                      have h4sq : (4 : ℝ) ^ 2 * (k : ℝ) ^ 2 = 16 * (k : ℝ) ^ 2 := by ring
                      rw [h4sq]
                      exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) h16
            have hle_abs := Real.sqrt_le_sqrt hsq_goal
            have hnn1 : 0 ≤ (#(P.levelEdges t) : ℝ) / m *
                Real.sqrt (2 * (Real.sqrt ((m : ℝ) / #(P.levelEdges t)) *
                  (ε ^ 2 / (64 * Real.sqrt k)))) :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) hmR.le) (Real.sqrt_nonneg _)
            have hnn2 : 0 ≤ ε / (4 * k) := div_nonneg hε.le (mul_nonneg (by norm_num) hk_pos.le)
            rw [Real.sqrt_sq hnn1, Real.sqrt_sq hnn2] at hle_abs
            exact hle_abs
        linarith only [hsqrt_le, hsec]
  -- Sum over all `t ∈ Icc 1 (k - 1)`
  have hsum_M : (∑ t ∈ Icc 1 (k - 1), (#(P.levelEdges t) : ℝ)) ≤ m := by
    have hnat : ∑ t ∈ Icc 1 (k - 1), #(P.levelEdges t) ≤ m := by
      have := P.card_leftover_add_sum_levelEdges
      omega
    exact_mod_cast hnat
  have hsum_ratio : (∑ t ∈ Icc 1 (k - 1), (#(P.levelEdges t) : ℝ) / m) ≤ 1 := by
    rw [← sum_div, div_le_one hmR]
    exact hsum_M
  have hcard_Icc : (#(Icc 1 (k - 1)) : ℝ) ≤ k := by
    have : #(Icc 1 (k - 1)) ≤ k := by simp
    exact_mod_cast this
  have hsum_levels :
      (∑ t ∈ Icc 1 (k - 1),
        |(∑ c ∈ P.levelEdges t,
          ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m|) ≤
      5 * ε / 8 := by
    calc _ ≤ ∑ t ∈ Icc 1 (k - 1),
            ((#(P.levelEdges t) : ℝ) / m * (ε / 8) +
              ((#(P.levelEdges t) : ℝ) / m * (ε / 4) + ε / (4 * k))) := by
          refine sum_le_sum fun t ht ↦ (hper_t t ht).trans ?_
          split_ifs <;> linarith [show 0 ≤ (#(P.levelEdges t) : ℝ) / m * (ε / 4) by positivity,
            show 0 ≤ ε / (4 * k) by positivity]
      _ = (∑ t ∈ Icc 1 (k - 1), (#(P.levelEdges t) : ℝ) / m) * (3 * ε / 8) +
            (#(Icc 1 (k - 1)) : ℝ) * (ε / (4 * k)) := by
          simp_rw [← add_assoc, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
          ring
      _ ≤ 1 * (3 * ε / 8) + (k : ℝ) * (ε / (4 * k)) := by gcongr
      _ = 5 * ε / 8 := by field_simp; ring
  have htri := P.abs_eval_le_leftover_add_levels hm b x
  linarith

/-- **Flexible-Moment Odd-Arity Refutation Engine**:
For ANY odd-arity scheme (`k ≥ 3`, `k - 1 ≤ r ≤ n`, `2 * k ≤ n`), ANY positive moment `p`,
and ANY `(4 * p)`-wise `η`-biased distribution `D`:
returns a deterministic trace-power certificate `cert : (Fin m → Bool) → Prop` such that
`cert b → ψ.val b ≤ ε` and `Pr[¬cert b]` satisfies the exact two-term Kikuchi trace bound. -/
theorem oddKikuchi_refute_flexible {k n m r p : ℕ}
    (hm : 0 < m) (hk3 : 3 ≤ k) (hkr : k - 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n) (hp : 0 < p)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hm_left : (n : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) ≤ (ε / 8) * (m : ℝ))
    (hm_ratio : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ (m : ℝ))
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (4 * p) η D)
    (ψ : WeightedKXORScheme k n m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      (D.toOuterMeasure {b | ¬cert b}).toReal ≤
        ((k - 1 : ℕ) : ℝ) *
          (((2 * n).choose r : ℝ) *
              ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
                ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ)) ^ p +
            η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p)) := by
  classical
  let τ_base := max 2 ⌈64 / ε ^ 2⌉₊
  have hτb2 : 2 ≤ τ_base := le_max_left _ _
  have hτb1 : 1 ≤ τ_base := by omega
  have hτb_ge : 64 / ε ^ 2 ≤ (τ_base : ℝ) := by
    have hleN : ⌈64 / ε ^ 2⌉₊ ≤ τ_base := le_max_right 2 ⌈64 / ε ^ 2⌉₊
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hleN)
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hr1.trans hrn)
  let τ := oddPeelThreshold k n r τ_base
  obtain ⟨P⟩ := exists_oddPeelDecomp ψ.hypergraph τ (one_le_oddPeelThreshold k n r τ_base)
  have hexG : ∀ t ∈ Icc 1 (k - 1),
      Nonempty (OddLevelGoodPairs ψ.hypergraph (P.buckets t) (k - t)
        (oddDegreeCap k τ_base) (r := r)) := by
    intro t ht
    exact exists_oddLevelGoodPairs hτb1 hr1 hrn h2kn (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
      (by have := (mem_Icc.mp ht).1; omega) P
  let G : ∀ t ∈ Icc 1 (k - 1),
      OddLevelGoodPairs ψ.hypergraph (P.buckets t) (k - t) (oddDegreeCap k τ_base) (r := r) :=
    fun t ht ↦ Classical.choice (hexG t ht)
  -- Deterministic trace-power certificate across all non-tiny levels
  let cert (b : Fin m → Bool) : Prop :=
    ∀ (t : ℕ) (ht : t ∈ Icc 1 (k - 1)),
      (P.buckets t).length = 0 ∨
      1 ≤ oddLevelThresh k m #(P.levelEdges t) ε ∨
      ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace ≤
        (oddLevelThresh k m #(P.levelEdges t) ε) ^ (2 * p)
  have hleft : (#P.leftover : ℝ) / m ≤ ε / 8 := by
    rw [div_le_iff₀ hmR]
    have h1 : (#P.leftover : ℝ) ≤ (n : ℝ) * (τ 1 : ℝ) := by
      exact_mod_cast P.card_leftover_le (by omega)
    have h2 : (τ 1 : ℝ) ≤ 2 * (τ_base : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by
      have hle := oddPeelThreshold_le (k := k) (w := 1) hτb1 hr1 hrn
      have hpos_exp : (0 : ℝ) ≤ (k : ℝ) / 2 - 1 := by
        have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        linarith
      have hmax : max (0 : ℝ) ((k : ℝ) / 2 - ((1 : ℕ) : ℝ)) = (k : ℝ) / 2 - 1 := by
        rw [Nat.cast_one, max_eq_right hpos_exp]
      rwa [hmax] at hle
    calc (#P.leftover : ℝ) ≤ (n : ℝ) * (τ 1 : ℝ) := h1
      _ ≤ (n : ℝ) * (2 * (τ_base : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) := by gcongr
      _ ≤ (ε / 8) * (m : ℝ) := hm_left
  refine ⟨cert, ?_, ?_⟩
  · -- Soundness
    intro b hcert
    refine oddKikuchi_val_le_of_spectral_bounds hm hk3 hr1 hrn h2kn hkr hε hε1 hτb_ge hτb2 P G
      hleft ?_
    intro t ht hLpos hlam_lt
    rcases hcert t ht with h0 | hlam_ge | htr
    · omega
    · linarith
    · have hnorm_pow := symmOpNorm_pow_le_trace_pow
        (oddKikuchiReweighted_isHermitian ψ (G t ht) (τ t) b) hp
      have hpow_le : symmOpNorm (oddKikuchiReweighted ψ (G t ht) (τ t) b)
          (oddKikuchiReweighted_isHermitian ψ (G t ht) (τ t) b) ^ (2 * p) ≤
          (oddLevelThresh k m #(P.levelEdges t) ε) ^ (2 * p) := hnorm_pow.trans htr
      exact le_of_pow_le_pow_left₀ (by omega) (oddLevelThresh_pos hε).le hpow_le
  · -- Union bound over `t ∈ Icc 1 (k - 1)`
    let Bad (t : ℕ) : Set (Fin m → Bool) :=
      {b : Fin m → Bool | ∃ ht : t ∈ Icc 1 (k - 1),
        0 < (P.buckets t).length ∧
        oddLevelThresh k m #(P.levelEdges t) ε < 1 ∧
        (oddLevelThresh k m #(P.levelEdges t) ε) ^ (2 * p) <
          ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace}
    have hsub : {b : Fin m → Bool | ¬cert b} ⊆ ⋃ t ∈ (Icc 1 (k - 1) : Finset ℕ), Bad t := by
      intro b hb
      simp only [Set.mem_ofPred_eq, cert, not_forall, not_or] at hb
      obtain ⟨t, ht, hLne, hlam_lt, hgt⟩ := hb
      exact Set.mem_biUnion ht ⟨ht, Nat.pos_of_ne_zero hLne, not_le.mp hlam_lt, not_le.mp hgt⟩
    have hunion := pmf_prob_biUnion_le D (Icc 1 (k - 1)) Bad
    have hmono : (D.toOuterMeasure {b | ¬cert b}).toReal ≤
        (D.toOuterMeasure (⋃ t ∈ (Icc 1 (k - 1) : Finset ℕ), Bad t)).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
    have hper_t : ∀ t ∈ Icc 1 (k - 1),
        (D.toOuterMeasure (Bad t)).toReal ≤
        ((2 * n).choose r : ℝ) *
            ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
              ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ)) ^ p +
          η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p) := by
      intro t ht
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      have htk : t ≤ k - 1 := (mem_Icc.mp ht).2
      by_cases hact : 0 < (P.buckets t).length ∧ oddLevelThresh k m #(P.levelEdges t) ε < 1
      · obtain ⟨hLpos, hlam_lt⟩ := hact
        have hτt2 : 2 ≤ τ t := hτb2.trans (base_le_oddPeelThreshold hr1 hrn)
        have hgood : 0 < oddGoodMult n r (k - t) :=
          oddGoodMult_pos (four_le_oddBalMult (by omega) hr2 (by omega) hrn (by omega))
        have hMt_pos : 0 < #(P.levelEdges t) := by
          rw [P.card_levelEdges ht1 htk]
          have : 0 < τ t := by omega
          positivity
        let lam := oddLevelThresh k m #(P.levelEdges t) ε
        have hlam_pos : 0 < lam := oddLevelThresh_pos hε
        have hset_eq : Bad t =
            {b : Fin m → Bool | lam ^ (2 * p) <
              ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace} := by
          ext b
          simp only [Bad, Set.mem_ofPred_eq, lam]
          exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨ht, hLpos, hlam_lt, h⟩⟩
        rw [hset_eq]
        have hmarkov := pmf_prob_gt_le_expect_div D
          (X := fun b ↦ ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace)
          (fun b ↦ trace_pow_even_nonneg (oddKikuchiReweighted_isHermitian ψ (G t ht) (τ t) b) p)
          (pow_pos hlam_pos (2 * p))
        -- Deduce `8 * p * Δ ≤ d_t` AND `32 * p * Δ / (d_t * lam^2) ≤ target` from `hm_ratio`!
        let d := oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t)
        let Δ := oddDegreeCap k τ_base
        have hd_pos : 0 < d := oddKikuchiAvgDeg_pos hLpos hτt2 hgood (by omega)
        have hΔ_pos : (0 : ℝ) < Δ := by
          dsimp only [Δ]
          rw [oddDegreeCap_eq]
          have : (0 : ℝ) < τ_base := by exact_mod_cast hτb1
          positivity
        have hratio_d := oddKikuchiAvgDeg_div_cap_ge hτb2 hk3 hkr hrn h2kn ht1 htk P
        have hMt_lam := mul_oddLevelThresh_sq_ge (m := m) (show 1 ≤ k by omega) hMt_pos hε
        have hrn_inv : ((r : ℝ) / n) ^ ((k : ℝ) / 2) = (((n : ℝ) / r) ^ ((k : ℝ) / 2))⁻¹ := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        have hd_lam_ge :
            ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
              ((r : ℝ) / n) ^ ((k : ℝ) / 2) ≤ (d / (Δ : ℝ)) * lam ^ 2 := by
          calc ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
                ((r : ℝ) / n) ^ ((k : ℝ) / 2)
              ≤ (#(P.levelEdges t) : ℝ) * lam ^ 2 / (256 * (288 : ℝ) ^ k) *
                  ((r : ℝ) / n) ^ ((k : ℝ) / 2) := by gcongr
            _ = (#(P.levelEdges t) : ℝ) / (256 * (288 : ℝ) ^ k) *
                  ((r : ℝ) / n) ^ ((k : ℝ) / 2) * lam ^ 2 := by ring
            _ ≤ (d / (Δ : ℝ)) * lam ^ 2 := by gcongr
        have hlam_sq_le1 : lam ^ 2 ≤ 1 := by nlinarith
        have h8pd : 8 * (p : ℝ) * (Δ : ℝ) ≤ d := by
          have h1 : 8 * (p : ℝ) ≤ d / (Δ : ℝ) := by
            have h2 : 8 * (p : ℝ) ≤ ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
                ((r : ℝ) / n) ^ ((k : ℝ) / 2) := by
              rw [hrn_inv]
              have hdiv : 32 * (p : ℝ) ≤
                  (m : ℝ) / ((256 * (288 : ℝ) ^ k) * (k : ℝ) *
                    ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) := by
                rw [le_div_iff₀ (by positivity)]
                linarith
              have heq : (m : ℝ) / ((256 * (288 : ℝ) ^ k) * (k : ℝ) *
                    ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) =
                  ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
                    (((n : ℝ) / r) ^ ((k : ℝ) / 2))⁻¹ := by
                field_simp
              linarith [show (0 : ℝ) ≤ (p : ℝ) by positivity]
            calc 8 * (p : ℝ) ≤ (d / (Δ : ℝ)) * lam ^ 2 := h2.trans hd_lam_ge
              _ ≤ (d / (Δ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlam_sq_le1 (by positivity)
              _ = d / (Δ : ℝ) := mul_one _
          rwa [le_div_iff₀ hΔ_pos] at h1
        have htrace := oddKikuchi_expect_trace_pow_le hLpos hτt2 hgood (by omega) hp
          (P.buckets_disjoint t) hη hD ψ (G t ht) h8pd
        have hterm1_base : 32 * (p : ℝ) * (Δ : ℝ) / d / lam ^ 2 ≤
            (32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
              ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ) := by
          have hlhs : 32 * (p : ℝ) * (Δ : ℝ) / d / lam ^ 2 =
              32 * (p : ℝ) / ((d / (Δ : ℝ)) * lam ^ 2) := by field_simp
          have hrhs : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
                ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ) =
              32 * (p : ℝ) / (((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
                ((r : ℝ) / n) ^ ((k : ℝ) / 2)) := by
            rw [hrn_inv]
            field_simp
          rw [hlhs, hrhs]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lam_ge
        have hlam_ge : ε ^ 2 / 64 ≤ lam := sq_div_64_le_oddLevelThresh k m #(P.levelEdges t) ε
        have hpow_lam : (ε ^ 2 / 64) ^ (2 * p) ≤ lam ^ (2 * p) :=
          pow_le_pow_left₀ (by positivity) hlam_ge (2 * p)
        calc (D.toOuterMeasure {b : Fin m → Bool | lam ^ (2 * p) <
                ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace}).toReal
            ≤ (∑ b : Fin m → Bool, (D b).toReal *
                ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace) / lam ^ (2 * p) :=
              hmarkov
          _ ≤ (((2 * n).choose r : ℝ) * (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p +
                η * ((2 * n).choose r : ℝ)) / lam ^ (2 * p) := by gcongr
          _ = ((2 * n).choose r : ℝ) * ((32 * (p : ℝ) * (Δ : ℝ) / d) / lam ^ 2) ^ p +
                η * ((2 * n).choose r : ℝ) / lam ^ (2 * p) := by
              rw [add_div, mul_div_assoc, pow_mul, ← div_pow]
          _ ≤ ((2 * n).choose r : ℝ) *
                ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
                  ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ)) ^ p +
                η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p) := by
              gcongr
      · have hempty : Bad t = ∅ := by
          ext b
          simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_and]
          intro _ hLpos hlam_lt _
          exact hact ⟨hLpos, hlam_lt⟩
        rw [hempty]
        have h0 : (D.toOuterMeasure ∅).toReal = 0 := by simp
        rw [h0]
        positivity
    calc (D.toOuterMeasure {b | ¬cert b}).toReal
        ≤ ∑ t ∈ Icc 1 (k - 1), (D.toOuterMeasure (Bad t)).toReal := hmono.trans hunion
      _ ≤ ∑ _t ∈ Icc 1 (k - 1), _ := sum_le_sum hper_t
      _ = ((k - 1 : ℕ) : ℝ) * _ := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show k - 1 + 1 - 1 = k - 1 by omega]

/-! ### Claim 4.2 and Unified Theorems 7 & 9 (All Arities `k ≥ 2`) -/

/-- Universal refutation base constant `c_refute = 2 ^ 200` covering BOTH even and odd arities
`k ≥ 2` across Theorems 7 and 9 (`main.tex:431`, `457`). -/
noncomputable def cRefute : ℝ := (2 : ℝ) ^ (200 : ℕ)

/-- Explicit value of `cRefute`. -/
theorem cRefute_eq : cRefute = (2 : ℝ) ^ (200 : ℕ) := by rfl

/-- Universal almost-independence bias constant `c_almost = exp (-2000)` covering BOTH even and
odd arities `k ≥ 2` (`main.tex:457`, independent of `k`). -/
noncomputable def cAlmost : ℝ := Real.exp (-2000)

/-- Explicit value of `cAlmost`. -/
theorem cAlmost_eq : cAlmost = Real.exp (-2000) := by rfl

/-- **Claim 4.2 & Odd-Arity Theorem 9 (`claim: value upper bound for odd k`, `main.tex:602-616`)**:
For odd `k ≥ 3`, `k ≤ r ≤ n` with `2 * k ≤ n`, `n ≥ 2`, `ℓ = 2 * ⌈r * log n⌉₊`, `0 < ε ≤ 1`,
`0 ≤ η ≤ n ^ (-r) * (cAlmost * ε) ^ ℓ`, any `ℓ`-wise `η`-biased distribution `D`, and
`m ≥ cRefute ^ k * n * log n * (n / r) ^ (k / 2 - 1) * ε ^ (-4)`, there is a deterministic
trace-power certificate certifying `ψ.val b ≤ ε` with probability at least `1 - 1 / n ^ 90`. -/
theorem claim_value_upper_bound_odd {k n m r : ℕ}
    (hn : 2 ≤ n) (hk3 : 3 ≤ k) (hkr : k ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hm_ge : cRefute ^ k * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4 ≤ m)
    (hη_le : η ≤ (n : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (2 * ⌈(r : ℝ) * Real.log n⌉₊))
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * ⌈(r : ℝ) * Real.log n⌉₊) η D)
    (ψ : WeightedKXORScheme k n m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      1 - 1 / (n : ℝ) ^ 90 ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  have hr1 : 1 ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (69 / 100 : ℝ) < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log n := by linarith
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) / r := (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
  have hrlog_ge2 : (2 : ℝ) < (r : ℝ) * Real.log n := by
    have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    nlinarith
  let N := ⌈(r : ℝ) * Real.log n⌉₊
  have hN_ge3 : 3 ≤ N := by
    have h1 : (2 : ℝ) < (N : ℝ) := hrlog_ge2.trans_le (Nat.le_ceil _)
    have h2 : 2 < N := by exact_mod_cast h1
    omega
  let p := N / 2
  have hp_pos : 0 < p := by omega
  have h4p_le : 4 * p ≤ 2 * N := by omega
  have hD' : IsKWiseSmallBias (4 * p) η D := fun S hS hS4 ↦ hD S hS (hS4.trans h4p_le)
  have hp_ge : (r : ℝ) * Real.log n / 3 ≤ (p : ℝ) := by
    have h1 : (r : ℝ) * Real.log n ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : N ≤ 3 * p := by omega
    have h2R : (N : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast h2
    linarith
  have hp_le : (p : ℝ) ≤ (r : ℝ) * Real.log n := by
    have hN_lt : (N : ℝ) < (r : ℝ) * Real.log n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2p : 2 * p ≤ N := by omega
    have h2pR : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2p
    linarith
  have hm_pos : 0 < m := by
    have hc_pos : 0 < cRefute ^ k := by unfold cRefute; positivity
    have hpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
    exact_mod_cast hpos
  -- Verify `hm_left` and the sharp `exp(-306)` ratio bound from `hm_ge`
  have hc_ge : (32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306 ≤ cRefute ^ k := by
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have h288_le : (288 : ℝ) ^ k ≤ (512 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hexp306 : Real.exp 306 ≤ (2 : ℝ) ^ (500 : ℕ) := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have h305 : (3 : ℝ) ^ (305 : ℕ) ≤ (2 : ℝ) ^ (488 : ℕ) := by
        calc (3 : ℝ) ^ (305 : ℕ) = ((3 : ℝ) ^ (5 : ℕ)) ^ (61 : ℕ) := by rw [← pow_mul]
          _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (61 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 61
          _ = (2 : ℝ) ^ (488 : ℕ) := by rw [← pow_mul]
      calc Real.exp 306 = Real.exp ((306 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ (306 : ℕ) := Real.exp_nat_mul 1 306
        _ ≤ (3 : ℝ) ^ (306 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 306
        _ = (3 : ℝ) ^ (305 : ℕ) * 3 := by rw [pow_succ]
        _ ≤ (2 : ℝ) ^ (488 : ℕ) * (2 : ℝ) ^ (12 : ℕ) :=
            mul_le_mul h305 (by norm_num) (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (500 : ℕ) := by rw [← pow_add]
    have hpow_comb : (32 : ℝ) * 256 * 4096 * (2 : ℝ) ^ k * (512 : ℝ) ^ k * (2 : ℝ) ^ (500 : ℕ) ≤
        cRefute ^ k := by
      unfold cRefute
      rw [show (32 : ℝ) * 256 * 4096 = (2 : ℝ) ^ (25 : ℕ) by norm_num,
        show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← pow_mul, ← pow_mul]
      have hlhs : (2 : ℝ) ^ (25 : ℕ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (9 * k) * (2 : ℝ) ^ (500 : ℕ) =
          (2 : ℝ) ^ (525 + 10 * k) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      rw [hlhs]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306
        ≤ (32 : ℝ) * 256 * 4096 * (2 : ℝ) ^ k * (512 : ℝ) ^ k * (2 : ℝ) ^ (500 : ℕ) := by gcongr
      _ ≤ cRefute ^ k := hpow_comb
  have hnum_le : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ Real.exp (-306) * (m : ℝ) := by
    have hsplit_nr : (r : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2) =
        (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by
      have h1 : ((n : ℝ) / r) ^ ((k : ℝ) / 2) =
          ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r) := by
        calc ((n : ℝ) / r) ^ ((k : ℝ) / 2)
            = ((n : ℝ) / r) ^ (((k : ℝ) / 2 - 1) + 1) := by congr 1; ring
          _ = ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r) ^ (1 : ℝ) :=
              Real.rpow_add (by positivity) _ _
          _ = ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r) := by rw [Real.rpow_one]
      rw [h1]
      have hcancel : (r : ℝ) * ((n : ℝ) / r) = (n : ℝ) := mul_div_cancel₀ _ hr_pos.ne'
      calc (r : ℝ) * (((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r))
          = ((r : ℝ) * ((n : ℝ) / r)) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by ring
        _ = (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by rw [hcancel]
    have hbound1 : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) * Real.exp 306 ≤ (m : ℝ) := by
      calc _ ≤ 32 * ((r : ℝ) * Real.log n) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
              ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) * Real.exp 306 := by gcongr
        _ = ((32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306) *
              ((r : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2)) * Real.log n / ε ^ 4 := by ring
        _ = ((32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306) *
              ((n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) * Real.log n / ε ^ 4 := by
              rw [hsplit_nr]
        _ ≤ cRefute ^ k * ((n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) * Real.log n / ε ^ 4 := by
              gcongr
        _ = cRefute ^ k * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4 := by
              ring
        _ ≤ (m : ℝ) := hm_ge
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp 306 := Real.exp_pos 306
    rw [inv_mul_eq_div, le_div_iff₀ hexp_pos]
    exact hbound1
  have hm_ratio : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ (m : ℝ) := by
    have hle1 : Real.exp (-306) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact hnum_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hle1)
  have hm_left : (n : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) ≤ (ε / 8) * (m : ℝ) := by
    have hτb_le : ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ 65 / ε ^ 2 := by
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le ?_ ?_
      · have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      · have hc := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 / ε ^ 2 by positivity)).le
        have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact pow_le_one₀ hε.le hε1
        have h65 : 64 / ε ^ 2 + 1 / ε ^ 2 = 65 / ε ^ 2 := by ring
        linarith
    have hε43 : ε ^ 4 ≤ ε ^ 3 := by
      have hmul : ε ^ 4 = ε * ε ^ 3 := by ring
      nlinarith [pow_nonneg hε.le 3]
    have h1040 : (1040 : ℝ) ≤ cRefute ^ k * Real.log n := by
      have hc1 : (2 : ℝ) ^ (200 : ℕ) ≤ cRefute ^ k := by
        unfold cRefute
        exact le_self_pow₀ (by norm_num) (by omega)
      nlinarith
    calc (n : ℝ) * (2 * ((max 2 ⌈64 / ε ^ 2⌉₊ : ℕ) : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1))
        ≤ (n : ℝ) * (2 * (65 / ε ^ 2) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) := by gcongr
      _ = (ε / 8) * (1040 * (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 3) := by
          field_simp; ring
      _ ≤ (ε / 8) * (1040 * (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε43
      _ ≤ (ε / 8) * (cRefute ^ k * Real.log n * (n : ℝ) *
            ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4) := by gcongr
      _ = (ε / 8) * (cRefute ^ k * (n : ℝ) * Real.log n *
            ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4) := by ring
      _ ≤ (ε / 8) * (m : ℝ) := by gcongr
  obtain ⟨cert, hsound, hfail⟩ := oddKikuchi_refute_flexible hm_pos hk3 (by omega) hrn h2kn
    hp_pos hε hε1 hη hm_left hm_ratio hD' ψ
  refine ⟨cert, hsound, ?_⟩
  have hcomp : (D.toOuterMeasure {b | cert b}).toReal +
      (D.toOuterMeasure {b | ¬cert b}).toReal = 1 := by
    simpa [Set.compl_def] using toOuterMeasure_toReal_add_compl D {b | cert b}
  -- Bound Term 1 `≤ 1 / n ^ 100`
  have h2n_ch : ((2 * n).choose r : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
    have h1 := choose_le_pow_real (2 * n) r
    simpa using h1
  have hterm1 : ((2 * n).choose r : ℝ) *
      ((32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ)) ^ p ≤
      1 / (n : ℝ) ^ 100 := by
    have hdiv_le : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ) ≤ Real.exp (-306) := by
      rw [div_le_iff₀ (by exact_mod_cast hm_pos)]
      exact hnum_le
    have h2n_le : (2 * (n : ℝ)) ^ r ≤ (n : ℝ) ^ (2 * r) := by
      have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      calc (2 * (n : ℝ)) ^ r ≤ ((n : ℝ) ^ 2) ^ r := pow_le_pow_left₀ (by positivity) h2n r
        _ = (n : ℝ) ^ (2 * r) := (pow_mul _ 2 r).symm
    have hexp_p : Real.exp (-306) ^ p ≤ (n : ℝ) ^ (-(102 * (r : ℝ))) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc ((2 * n).choose r : ℝ) * _ ^ p
        ≤ (n : ℝ) ^ (2 * r) * (Real.exp (-306)) ^ p := by
          exact mul_le_mul (h2n_ch.trans h2n_le)
            (pow_le_pow_left₀ (by positivity) hdiv_le p) (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ (2 * r) * (n : ℝ) ^ (-(102 * (r : ℝ))) := by gcongr
      _ = (n : ℝ) ^ ((2 * r : ℝ) + -(102 * (r : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
          push_cast; rfl
      _ ≤ (n : ℝ) ^ (-(100 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
          have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
          linarith
      _ = 1 / (n : ℝ) ^ 100 := by
          rw [Real.rpow_neg hn_pos.le, one_div,
            show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Bound Term 2 `≤ 1 / n ^ 100`
  have hterm2 : η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p) ≤ 1 / (n : ℝ) ^ 100 := by
    have hcε_le1 : cAlmost * ε ≤ 1 := by
      unfold cAlmost
      have h1 : Real.exp (-2000) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : 0 ≤ Real.exp (-2000) := (Real.exp_pos _).le
      nlinarith only [hε, hε1, h1, h2]
    have hη_4p : η ≤ (n : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (4 * p) :=
      hη_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by unfold cAlmost; positivity) hcε_le1 h4p_le) (by positivity))
    have h1 : η * ((2 * n).choose r : ℝ) ≤ (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) := by
      have hinv : (n : ℝ) ^ (-(r : ℤ)) * (n : ℝ) ^ r = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      calc η * ((2 * n).choose r : ℝ)
          ≤ ((n : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (4 * p)) * ((2 : ℝ) ^ r * (n : ℝ) ^ r) := by
            rw [← mul_pow]
            exact mul_le_mul hη_4p h2n_ch (Nat.cast_nonneg _) (by unfold cAlmost; positivity)
        _ = ((n : ℝ) ^ (-(r : ℤ)) * (n : ℝ) ^ r) * (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) := by
            ring
        _ = (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) := by rw [hinv, one_mul]
    have hden : (ε ^ 2 / 64) ^ (2 * p) = (ε / 8) ^ (4 * p) := by
      rw [show ε ^ 2 / 64 = (ε / 8) ^ 2 by ring, ← pow_mul]
      congr 1; omega
    have hquot : (cAlmost * ε) ^ (4 * p) / (ε / 8) ^ (4 * p) = (8 * cAlmost) ^ (4 * p) := by
      rw [← div_pow]
      congr 1
      field_simp
    have h8c : 8 * cAlmost ≤ Real.exp (-1000) := by
      unfold cAlmost
      rw [show (-1000 : ℝ) = 1000 + (-2000) by norm_num, Real.exp_add]
      have h8e : (8 : ℝ) ≤ Real.exp 1000 := by
        linarith only [Real.add_one_le_exp (1000 : ℝ)]
      have hexp_pos := Real.exp_pos (-2000)
      nlinarith only [h8e, hexp_pos]
    have h2r_le : (2 : ℝ) ^ r ≤ (n : ℝ) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) r
    have h4p_ge : (r : ℝ) * Real.log n ≤ ((4 * p : ℕ) : ℝ) := by
      push_cast
      linarith only [hp_ge, hrlog_ge2]
    have hexp_4p : (Real.exp (-1000)) ^ (4 * p) ≤ (n : ℝ) ^ (-(1000 * (r : ℝ))) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      nlinarith only [h4p_ge]
    calc η * ((2 * n).choose r : ℝ) / (ε ^ 2 / 64) ^ (2 * p)
        ≤ (2 : ℝ) ^ r * (cAlmost * ε) ^ (4 * p) / (ε / 8) ^ (4 * p) := by rw [hden]; gcongr
      _ = (2 : ℝ) ^ r * (8 * cAlmost) ^ (4 * p) := by rw [mul_div_assoc, hquot]
      _ ≤ (n : ℝ) ^ r * (Real.exp (-1000)) ^ (4 * p) := by
          exact mul_le_mul h2r_le (pow_le_pow_left₀ (by unfold cAlmost; positivity) h8c _)
            (by unfold cAlmost; positivity) (by positivity)
      _ ≤ (n : ℝ) ^ r * (n : ℝ) ^ (-(1000 * (r : ℝ))) := by gcongr
      _ = (n : ℝ) ^ ((r : ℝ) + -(1000 * (r : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (-(100 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
          have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
          linarith only [hr3R]
      _ = 1 / (n : ℝ) ^ 100 := by
          rw [Real.rpow_neg hn_pos.le, one_div,
            show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Combine with `k - 1 < n` and `2 * n / n^100 ≤ 1 / n^90`
  have hfail_le : (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / (n : ℝ) ^ 90 := by
    have hk_le_n : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k - 1 ≤ n by omega)
    have h2n_pow : 2 * (n : ℝ) / (n : ℝ) ^ 100 ≤ 1 / (n : ℝ) ^ 90 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : (2 : ℝ) ≤ (n : ℝ) ^ 9 := by
        calc (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          _ = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)
      have hpow : (n : ℝ) ^ 100 = (n : ℝ) * (n : ℝ) ^ 9 * (n : ℝ) ^ 90 := by ring
      rw [hpow]
      nlinarith only [h9, show (0 : ℝ) < (n : ℝ) * (n : ℝ) ^ 90 by positivity]
    calc (D.toOuterMeasure {b | ¬cert b}).toReal
        ≤ ((k - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 100 + 1 / (n : ℝ) ^ 100) :=
          hfail.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (Nat.cast_nonneg _))
      _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 100) := by
          have : (1 / (n : ℝ) ^ 100 + 1 / (n : ℝ) ^ 100) = 2 / (n : ℝ) ^ 100 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hk_le_n (by positivity)
      _ = 2 * (n : ℝ) / (n : ℝ) ^ 100 := by ring
      _ ≤ 1 / (n : ℝ) ^ 90 := h2n_pow
  linarith only [hcomp, hfail_le]

/-- **Theorem 9 (`thm: refute semi random xor almost independence`, `main.tex:457-459`)** unified
across ALL arities `k ≥ 2` (even and odd) for weighted `k`-XOR schemes `w ∈ [-1, 1]^m`!
With `ℓ = 2 * ⌈r * log n⌉₊`, `k ≤ r ≤ n / 8`, `0 < ε ≤ 1`, `0 ≤ η ≤ n ^ (-r) * (cAlmost * ε) ^ ℓ`,
any `ℓ`-wise `η`-biased distribution `D`, and
`m ≥ cRefute ^ k * n * log n * (n / r) ^ (k / 2 - 1) * ε ^ (-(2 + 2 * 1{k odd}))`,
a deterministic Kikuchi trace-power certificate certifies `ψ.val b ≤ ε` with probability at least
`1 - 1 / n ^ 90`. -/
theorem thm_refute_semi_random_xor_almost_independence {k n m r : ℕ}
    (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hrn : 8 * r ≤ n)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hm_ge : cRefute ^ k * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) /
      ε ^ (if Even k then 2 else 4) ≤ m)
    (hη_le : η ≤ (n : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε) ^ (2 * ⌈(r : ℝ) * Real.log n⌉₊))
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * ⌈(r : ℝ) * Real.log n⌉₊) η D)
    (ψ : WeightedKXORScheme k n m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      1 - 1 / (n : ℝ) ^ 90 ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  by_cases heven : Even k
  · obtain ⟨q, hkq⟩ := heven
    have hkq2 : k = 2 * q := by omega
    subst hkq2
    have hq1 : 1 ≤ q := by omega
    have hm_even : 100 * Real.exp 102 * (n : ℝ) * Real.log n *
        ((n : ℝ) / (r : ℝ)) ^ (q - 1) * ε ^ (-2 : ℤ) ≤ (m : ℝ) := by
      have hpow_le : 100 * Real.exp 102 ≤ cRefute ^ (2 * q) := by
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hexp : Real.exp 102 ≤ (3 : ℝ) ^ (102 : ℕ) := by
          calc Real.exp 102 = Real.exp ((102 : ℕ) * (1 : ℝ)) := by norm_num
            _ = (Real.exp 1) ^ (102 : ℕ) := Real.exp_nat_mul 1 102
            _ ≤ (3 : ℝ) ^ (102 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 102
        have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
        have h100 : (3 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (160 : ℕ) := by
          calc (3 : ℝ) ^ (100 : ℕ) = ((3 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 20
            _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]
        have h200 : (100 : ℝ) * (3 : ℝ) ^ (102 : ℕ) ≤ (2 : ℝ) ^ (200 : ℕ) := by
          calc (100 : ℝ) * (3 : ℝ) ^ (102 : ℕ)
              = (3 : ℝ) ^ (100 : ℕ) * (100 * 9) := by
                rw [show (102 : ℕ) = 100 + 2 by rfl, pow_add]; ring
            _ ≤ (2 : ℝ) ^ (160 : ℕ) * (2 : ℝ) ^ (40 : ℕ) :=
                mul_le_mul h100 (by norm_num) (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ (200 : ℕ) := by rw [← pow_add]
        have hc : (2 : ℝ) ^ (200 : ℕ) ≤ cRefute ^ (2 * q) := by
          unfold cRefute
          exact le_self_pow₀ (by norm_num) (by omega)
        linarith
      have hexp_eq : ((n : ℝ) / r) ^ (((2 * q : ℕ) : ℝ) / 2 - 1) = ((n : ℝ) / r) ^ (q - 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        rw [Nat.cast_sub hq1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hcond : Even (2 * q) := even_two_mul q
      rw [ite_eq_left hcond, hexp_eq] at hm_ge
      have hε_eq : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by rw [_root_.zpow_neg, zpow_two, sq]
      rw [hε_eq, ← div_eq_mul_inv]
      calc 100 * Real.exp 102 * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) / ε ^ 2
          ≤ cRefute ^ (2 * q) * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) / ε ^ 2 := by
            gcongr
        _ ≤ (m : ℝ) := hm_ge
    have hη_even : η ≤ (n : ℝ) ^ (-(r : ℤ)) *
        (Real.exp (-51) * ε) ^ (2 * ⌈(r : ℝ) * Real.log n⌉₊) := by
      have hc_le : cAlmost ≤ Real.exp (-51) := by
        unfold cAlmost
        exact Real.exp_le_exp.mpr (by norm_num)
      exact hη_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold cAlmost; positivity) (by gcongr) _) (by positivity))
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hpos : 0 < 100 * Real.exp 102 * (n : ℝ) * Real.log n *
          ((n : ℝ) / (r : ℝ)) ^ (q - 1) * ε ^ (-2 : ℤ) := by
        have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have : (0 : ℝ) < ε ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_two]; positivity
        positivity
      rw [hm_eq, Nat.cast_zero] at hm_even
      linarith
    obtain ⟨hsound, hprob⟩ := thm_refute_even_almost_independence hq1 hkr hrn hn hm_pos hε hε1 hη
      hD ψ hm_even hη_even
    refine ⟨_, hsound, ?_⟩
    have h90 : (n : ℝ) ^ 90 ≤ (n : ℝ) ^ 100 :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)
    have h2div : 2 / (n : ℝ) ^ 100 ≤ 1 / (n : ℝ) ^ 90 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : (2 : ℝ) ≤ (n : ℝ) ^ 10 := by
        calc (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          _ = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)
      have hpow : (n : ℝ) ^ 100 = (n : ℝ) ^ 10 * (n : ℝ) ^ 90 := by ring
      rw [hpow]
      nlinarith [show (0 : ℝ) < (n : ℝ) ^ 90 by positivity]
    linarith
  · have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2' : k = 2 := by omega
      exact heven ⟨1, by omega⟩
    rw [ite_eq_right heven] at hm_ge
    exact claim_value_upper_bound_odd hn hk3 hkr (by omega) (by omega) hε hε1 hη hm_ge hη_le hD ψ

/-- **Theorem 7 (`thm: refute semi random xor`, `main.tex:431-441`)** unified across ALL arities
`k ≥ 2` (even and odd) for `ℓ`-wise independent distributions (`η = 0`). -/
theorem thm_refute_semi_random_xor {k n m r : ℕ}
    (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hrn : 8 * r ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm_ge : cRefute ^ k * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) /
      ε ^ (if Even k then 2 else 4) ≤ m)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseIndependent (2 * ⌈(r : ℝ) * Real.log n⌉₊) D)
    (ψ : WeightedKXORScheme k n m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ψ.val b ≤ ε) ∧
      1 - 1 / (n : ℝ) ^ 90 ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  exact thm_refute_semi_random_xor_almost_independence hn hk2 hkr hrn hε hε1 le_rfl hm_ge
    (by unfold cAlmost; positivity) hD ψ


end Papers.arxiv_2507_22265
