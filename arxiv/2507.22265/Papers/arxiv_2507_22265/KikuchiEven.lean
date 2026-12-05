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

public import Papers.arxiv_2507_22265.KikuchiEvenMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Arity Semi-Random `k`-XOR Refutation (Lemma 4.1, Theorem 8, Even Theorems 7 & 9)

Formalizes the binomial average-degree bounds and spectral refutation theorems for even-arity
weighted `k`-XOR schemes (`main.tex:431-558`, `620-644`):

- **Lemma 4.1** (`lemma: spectral bound for random b even`, `main.tex:517-522`).
- **Theorem 8** (`thm: refute semi random xor smaller independence`, `main.tex:444-446`).
- Even-arity cases of **Theorem 7** (`thm: refute semi random xor`, `main.tex:431-441`) and
  **Theorem 9** (`thm: refute semi random xor almost independence`, `main.tex:457-459`), with
  deterministic trace-power certification.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Binomial Average-Degree Lower Bounds (`main.tex:490`) -/

/-- Elementary descending-factorial identity `a.descFactorial b * (a - b)! = a!` for `b ≤ a`. -/
private theorem descFactorial_mul_factorial_eq : ∀ {a b : ℕ}, b ≤ a →
    a.descFactorial b * (a - b).factorial = a.factorial
  | a, 0, _ => by simp
  | a, b + 1, hba => by
    have ih := descFactorial_mul_factorial_eq (a := a) (b := b) (by omega)
    rw [Nat.descFactorial_succ]
    have hsub : a - b = (a - (b + 1)) + 1 := by omega
    calc (a - b) * a.descFactorial b * (a - (b + 1)).factorial
        = a.descFactorial b * ((a - (b + 1) + 1) * (a - (b + 1)).factorial) := by
          rw [← hsub]; ring
      _ = a.descFactorial b * (a - b).factorial := by
          rw [← Nat.factorial_succ, ← hsub]
      _ = a.factorial := ih

/-- Elementary natural-number bound `n.choose r ≤ n ^ r`. -/
private theorem choose_le_pow_nat (n r : ℕ) : n.choose r ≤ n ^ r := by
  by_cases hrn : r ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hrn
    have h2 := descFactorial_mul_factorial_eq hrn
    have h3 : n.choose r * r.factorial = n.descFactorial r :=
      Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - r)) (h1.trans h2.symm)
    have h4 : n.descFactorial r ≤ n ^ r := Nat.descFactorial_le_pow n r
    have h5 : 1 ≤ r.factorial := Nat.factorial_pos r
    nlinarith
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Pointwise monotonicity of products over a `Finset` in `ℝ`. -/
private theorem prod_const_le_prod_real {α : Type*} (s : Finset α) {c : ℝ} (hc : 0 ≤ c)
    {f : α → ℝ} (hf : ∀ i ∈ s, c ≤ f i) : c ^ #s ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, pow_succ', prod_insert ha]
    have hca : c ≤ f a := hf a (mem_insert_self a s)
    have hih : c ^ #s ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact mul_le_mul hca hih (pow_nonneg hc _) (hc.trans hca)

/-- Exact binomial lower bound at minimum Kikuchi level `r = q` (`k = 2 * q`, `q ≤ n`):
`evenKikuchiAvgDeg n m q q ≥ m / n ^ q`. -/
theorem evenKikuchiAvgDeg_ge_at_min_level {n m q : ℕ} (hqn : q ≤ n) :
    (m : ℝ) / (n : ℝ) ^ q ≤ evenKikuchiAvgDeg n m q q := by
  rw [evenKikuchiAvgDeg_eq, evenKikuchiMult_eq]
  simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq0 : q = 0 := by omega
    subst hq0
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) ^ q := by positivity
    have hch_pos : (0 : ℝ) < (n.choose q : ℝ) := by exact_mod_cast Nat.choose_pos hqn
    rw [div_le_div_iff₀ hn_pos hch_pos]
    have hle : n.choose q ≤ (2 * q).choose q * n ^ q := by
      calc n.choose q ≤ n ^ q := choose_le_pow_nat n q
        _ = 1 * n ^ q := (one_mul _).symm
        _ ≤ (2 * q).choose q * n ^ q :=
            Nat.mul_le_mul_right _ (Nat.choose_pos (by omega))
    have hleR : (n.choose q : ℝ) ≤ ((2 * q).choose q : ℝ) * (n : ℝ) ^ q := by exact_mod_cast hle
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Central binomial lower bound `4 ^ q ≤ (2 * q + 1) * (2 * q).choose q`. -/
theorem four_pow_le_mul_centralBinom (q : ℕ) : 4 ^ q ≤ (2 * q + 1) * (2 * q).choose q := by
  have hsum : ∑ i ∈ range (2 * q + 1), (2 * q).choose i = 2 ^ (2 * q) :=
    Nat.sum_range_choose (2 * q)
  have hmax : ∀ i ∈ range (2 * q + 1), (2 * q).choose i ≤ (2 * q).choose q :=
    fun i _ ↦ by simpa using Nat.choose_le_middle i (2 * q)
  have hle : 2 ^ (2 * q) ≤ (2 * q + 1) * (2 * q).choose q := by
    calc 2 ^ (2 * q) = ∑ i ∈ range (2 * q + 1), (2 * q).choose i := hsum.symm
      _ ≤ ∑ _i ∈ range (2 * q + 1), (2 * q).choose q := sum_le_sum hmax
      _ = (2 * q + 1) * (2 * q).choose q := by simp
  simpa [pow_mul] using hle

/-- Elementary factorial identity for `evenKikuchiMult n r q / n.choose r`:
`(n - 2q).choose (r - q) * ∏ j < q, (n - j) * ∏ j < q, (n - q - j) =
  n.choose r * ∏ j < q, (r - j) * ∏ j < q, (n - r - j)` via `Nat.descFactorial`. -/
private theorem choose_ratio_evenKikuchi_aux {n r q : ℕ} (hqr : q ≤ r) (hrn : r + q ≤ n) :
    ((n - 2 * q).choose (r - q) : ℝ) *
        (∏ j ∈ range q, ((n - j : ℕ) : ℝ)) * (∏ j ∈ range q, ((n - q - j : ℕ) : ℝ)) =
      (n.choose r : ℝ) *
        (∏ j ∈ range q, ((r - j : ℕ) : ℝ)) * (∏ j ∈ range q, ((n - r - j : ℕ) : ℝ)) := by
  have hdesc : ∀ a b : ℕ, (a.descFactorial b : ℝ) = ∏ j ∈ range b, ((a - j : ℕ) : ℝ) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, ih, prod_range_succ, mul_comm]
  rw [← hdesc n q, ← hdesc (n - q) q, ← hdesc r q, ← hdesc (n - r) q]
  have hnat : (n - 2 * q).choose (r - q) * n.descFactorial q * (n - q).descFactorial q =
      n.choose r * r.descFactorial q * (n - r).descFactorial q := by
    -- Multiply both sides by `r! * (n - r)!` and cancel
    have hfac_pos : 0 < (r - q).factorial * (n - r - q).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have h1 : (n - 2 * q).choose (r - q) * ((r - q).factorial * (n - r - q).factorial) =
        (n - 2 * q).factorial := by
      have hsub : n - 2 * q - (r - q) = n - r - q := by omega
      rw [← hsub, mul_comm (r - q).factorial, ← mul_assoc]
      have := Nat.choose_mul_factorial_mul_factorial (show r - q ≤ n - 2 * q by omega)
      linarith
    have h2 : n.descFactorial q * (n - q).descFactorial q * (n - 2 * q).factorial =
        n.factorial := by
      have ha := descFactorial_mul_factorial_eq (a := n - q) (b := q) (by omega)
      have hsub : n - q - q = n - 2 * q := by omega
      rw [hsub] at ha
      rw [mul_assoc, ha]
      exact descFactorial_mul_factorial_eq (show q ≤ n by omega)
    have h3 : r.descFactorial q * (r - q).factorial = r.factorial :=
      descFactorial_mul_factorial_eq hqr
    have h4 : (n - r).descFactorial q * (n - r - q).factorial = (n - r).factorial :=
      descFactorial_mul_factorial_eq (show q ≤ n - r by omega)
    have h5 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial (show r ≤ n by omega)
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    calc (n - 2 * q).choose (r - q) * n.descFactorial q * (n - q).descFactorial q *
            ((r - q).factorial * (n - r - q).factorial)
        = (n - 2 * q).choose (r - q) * ((r - q).factorial * (n - r - q).factorial) *
            (n.descFactorial q * (n - q).descFactorial q) := by ring
      _ = (n - 2 * q).factorial * (n.descFactorial q * (n - q).descFactorial q) := by rw [h1]
      _ = n.factorial := by rw [mul_comm, h2]
      _ = n.choose r * r.factorial * (n - r).factorial := h5.symm
      _ = n.choose r * (r.descFactorial q * (r - q).factorial) *
            ((n - r).descFactorial q * (n - r - q).factorial) := by rw [h3, h4]
      _ = n.choose r * r.descFactorial q * (n - r).descFactorial q *
            ((r - q).factorial * (n - r - q).factorial) := by ring
  exact_mod_cast hnat

/-- **Average-degree lower bound (`main.tex:490`)**:
For any `q ≥ 1` (`k = 2 * q`) and `2 * q ≤ r ≤ n / 8`,
`evenKikuchiAvgDeg n m r q ≥ (1 / 2) * (r / n) ^ q * m`. -/
theorem evenKikuchiAvgDeg_ge {n m r q : ℕ} (hq : 1 ≤ q) (hkr : 2 * q ≤ r) (hrn : 8 * r ≤ n) :
    (1 / 2 : ℝ) * ((r : ℝ) / (n : ℝ)) ^ q * (m : ℝ) ≤ evenKikuchiAvgDeg n m r q := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hch_pos : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
  -- Show `(evenKikuchiMult n r q : ℝ) / n.choose r ≥ (1 / 2) * (r / n) ^ q`
  suffices hratio : (1 / 2 : ℝ) * ((r : ℝ) / (n : ℝ)) ^ q ≤
      (evenKikuchiMult n r q : ℝ) / (n.choose r : ℝ) by
    rw [evenKikuchiAvgDeg_eq, mul_div_assoc]
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hident := choose_ratio_evenKikuchi_aux (show q ≤ r by omega) (show r + q ≤ n by omega)
  have hden1 : 0 < ∏ j ∈ range q, ((n - j : ℕ) : ℝ) :=
    prod_pos fun j hj ↦ by
      have := mem_range.mp hj
      exact_mod_cast (show 0 < n - j by omega)
  have hden2 : 0 < ∏ j ∈ range q, ((n - q - j : ℕ) : ℝ) :=
    prod_pos fun j hj ↦ by
      have := mem_range.mp hj
      exact_mod_cast (show 0 < n - q - j by omega)
  have hfrac : ((n - 2 * q).choose (r - q) : ℝ) / (n.choose r : ℝ) =
      (∏ j ∈ range q, ((r - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
        (∏ j ∈ range q, ((n - r - j : ℕ) : ℝ) / ((n - q - j : ℕ) : ℝ)) := by
    simp only [prod_div_distrib]
    rw [div_mul_div_comm, div_eq_div_iff hch_pos.ne' (mul_pos hden1 hden2).ne']
    linarith
  have hprod1 : ((r : ℝ) / (2 * (n : ℝ))) ^ q ≤
      ∏ j ∈ range q, ((r - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) := by
    have h := prod_const_le_prod_real (range q) (c := (r : ℝ) / (2 * (n : ℝ))) (by positivity)
      (f := fun j ↦ ((r - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) fun j hj ↦ ?_
    · simpa [card_range] using h
    · have hjq : j < q := mem_range.mp hj
      have hnj_pos : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast (show 0 < n - j by omega)
      rw [div_le_div_iff₀ (by positivity) hnj_pos]
      have hnat : r * (n - j) ≤ (r - j) * (2 * n) := by
        have hr2 : r ≤ 2 * (r - j) := by omega
        have hnj : n - j ≤ n := Nat.sub_le n j
        calc r * (n - j) ≤ r * n := Nat.mul_le_mul_left r hnj
          _ ≤ 2 * (r - j) * n := Nat.mul_le_mul_right n hr2
          _ = (r - j) * (2 * n) := by ring
      exact_mod_cast hnat
  have hprod2 : (6 / 7 : ℝ) ^ q ≤
      ∏ j ∈ range q, ((n - r - j : ℕ) : ℝ) / ((n - q - j : ℕ) : ℝ) := by
    have h := prod_const_le_prod_real (range q) (c := (6 / 7 : ℝ)) (by positivity)
      (f := fun j ↦ ((n - r - j : ℕ) : ℝ) / ((n - q - j : ℕ) : ℝ)) fun j hj ↦ ?_
    · simpa [card_range] using h
    · have hjq : j < q := mem_range.mp hj
      have hnqj_pos : (0 : ℝ) < (n - q - j : ℕ) := by exact_mod_cast (show 0 < n - q - j by omega)
      rw [div_le_div_iff₀ (by norm_num) hnqj_pos]
      have hnat : 6 * (n - q - j) ≤ 7 * (n - r - j) := by omega
      have hnatR : (6 : ℝ) * ((n - q - j : ℕ) : ℝ) ≤ 7 * ((n - r - j : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
  have hcomb : (1 / 2 : ℝ) ≤ ((2 * q).choose q : ℝ) * (3 / 7 : ℝ) ^ q := by
    have h4 := four_pow_le_mul_centralBinom q
    have h4R : (4 : ℝ) ^ q ≤ (2 * (q : ℝ) + 1) * ((2 * q).choose q : ℝ) := by exact_mod_cast h4
    rcases q with _ | _ | _ | q'
    · omega
    · norm_num [Nat.choose]
    · norm_num [Nat.choose]
    · -- For `q = q' + 3 ≥ 3`, `(12/7)^q ≥ (2q + 1)/2`
      set m0 := q' + 1 + 1 + 1
      have h12 : ∀ t : ℕ, (2 * ((t + 3 : ℕ) : ℝ) + 1) / 2 ≤ (12 / 7 : ℝ) ^ (t + 3) := by
        intro t
        induction t with
        | zero => norm_num
        | succ t ih =>
          rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
          have hstep : (2 * (((t + 3) + 1 : ℕ) : ℝ) + 1) / 2 ≤
              (2 * ((t + 3 : ℕ) : ℝ) + 1) / 2 * (12 / 7) := by
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) t]
          nlinarith
      have hm0 : m0 = q' + 3 := rfl
      have hq3 : (2 * (m0 : ℝ) + 1) / 2 ≤ (4 : ℝ) ^ m0 * (3 / 7 : ℝ) ^ m0 := by
        have h := h12 q'
        have hmul : ((12 / 7 : ℝ) ^ (q' + 3)) = (4 : ℝ) ^ (q' + 3) * (3 / 7 : ℝ) ^ (q' + 3) := by
          rw [← mul_pow]; norm_num
        rw [hmul] at h
        simpa [hm0] using h
      have h2qpos : (0 : ℝ) < 2 * (m0 : ℝ) + 1 := by positivity
      have hcb : (4 : ℝ) ^ m0 / (2 * (m0 : ℝ) + 1) ≤ ((2 * m0).choose m0 : ℝ) := by
        rw [div_le_iff₀ h2qpos]
        linarith
      calc (1 / 2 : ℝ)
          = ((2 * (m0 : ℝ) + 1) / 2) / (2 * (m0 : ℝ) + 1) := by field_simp
        _ ≤ ((4 : ℝ) ^ m0 * (3 / 7 : ℝ) ^ m0) / (2 * (m0 : ℝ) + 1) := by gcongr
        _ = ((4 : ℝ) ^ m0 / (2 * (m0 : ℝ) + 1)) * (3 / 7 : ℝ) ^ m0 := by ring
        _ ≤ ((2 * m0).choose m0 : ℝ) * (3 / 7 : ℝ) ^ m0 := by gcongr
  rw [evenKikuchiMult_eq, Nat.cast_mul, mul_div_assoc, hfrac]
  have hprod_mul : ((3 / 7 : ℝ) ^ q) * ((r : ℝ) / (n : ℝ)) ^ q ≤
      (∏ j ∈ range q, ((r - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
        (∏ j ∈ range q, ((n - r - j : ℕ) : ℝ) / ((n - q - j : ℕ) : ℝ)) := by
    have heq : (3 / 7 : ℝ) ^ q * ((r : ℝ) / (n : ℝ)) ^ q =
        ((r : ℝ) / (2 * (n : ℝ))) ^ q * (6 / 7 : ℝ) ^ q := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul hprod1 hprod2 (by positivity)
      (prod_nonneg fun _ _ ↦ by positivity)
  calc (1 / 2 : ℝ) * ((r : ℝ) / (n : ℝ)) ^ q
      ≤ (((2 * q).choose q : ℝ) * (3 / 7 : ℝ) ^ q) * ((r : ℝ) / (n : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = ((2 * q).choose q : ℝ) * ((3 / 7 : ℝ) ^ q * ((r : ℝ) / (n : ℝ)) ^ q) := by ring
    _ ≤ ((2 * q).choose q : ℝ) * _ :=
        mul_le_mul_of_nonneg_left hprod_mul (Nat.cast_nonneg _)

/-! ### High-Probability Spectral Bound & Refutation Theorems (Even Arity) -/

/-- General even-arity spectral-norm tail bound from the trace method: for any `p ≥ 1`,
`λ > 0`, `q ≤ r`, `r + q ≤ n`, `p ≤ d`, and `(2p)`-wise `η`-biased `D`,
`Pr[‖B‖ ≥ λ] ≤ (n.choose r) * (4 p / (λ^2 d)) ^ p + η * (n.choose r) / λ ^ (2p)`.
Moreover, the exact trace certificate `trace (B ^ (2p)) < λ ^ (2p)` certifies `‖B‖ < λ`
and fails with at most the same probability. -/
theorem evenKikuchi_traceCert_tail {q n m r p : ℕ} (hm : 0 < m) (hqr : q ≤ r)
    (hrn : r + q ≤ n) (hp : 0 < p) {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 < lam)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * p) η D)
    (ψ : WeightedKXORScheme (2 * q) n m)
    (hpd : (p : ℝ) ≤ evenKikuchiAvgDeg n m r q) :
    (D.toOuterMeasure
      {b | lam ^ (2 * p) ≤ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace}).toReal ≤
      (n.choose r : ℝ) * (4 * (p : ℝ) / (lam ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p +
        η * (n.choose r : ℝ) / lam ^ (2 * p) := by
  have hmarkov := pmf_prob_ge_le_expect_div D
    (X := fun b ↦ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace)
    (fun b ↦ trace_pow_even_nonneg (evenKikuchiReweighted_isHermitian ψ r b) p)
    (pow_pos hlam (2 * p))
  have hexp := evenKikuchi_expect_trace_pow_le hm hqr hrn hp hη hD ψ hpd
  refine hmarkov.trans ?_
  calc (∑ b, (D b).toReal * ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace) / lam ^ (2 * p)
      ≤ ((n.choose r : ℝ) * (4 * (p : ℝ) / evenKikuchiAvgDeg n m r q) ^ p +
          η * (n.choose r : ℝ)) / lam ^ (2 * p) := by gcongr
    _ = (n.choose r : ℝ) * (4 * (p : ℝ) / (lam ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p +
          η * (n.choose r : ℝ) / lam ^ (2 * p) := by
        rw [add_div, mul_div_assoc]
        congr 1
        rw [pow_mul, ← div_pow, div_div, mul_comm (evenKikuchiAvgDeg n m r q)]

/-- Whenever the deterministic trace certificate `trace (B_b ^ (2p)) < lam ^ (2p)` holds,
we have `‖B_b‖_{2 → 2} < lam` and `ψ.val b < 2 * lam`. -/
theorem evenKikuchi_cert_sound {q n m r p : ℕ} (hm : 0 < m) (hqr : q ≤ r) (hrn : r + q ≤ n)
    (hp : 0 < p) {lam : ℝ} (hlam : 0 < lam) (ψ : WeightedKXORScheme (2 * q) n m) (b : Fin m → Bool)
    (hcert : ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace < lam ^ (2 * p)) :
    symmOpNorm (evenKikuchiReweighted ψ r b) (evenKikuchiReweighted_isHermitian ψ r b) < lam ∧
      ψ.val b < 2 * lam := by
  have hpow :=
    (symmOpNorm_pow_le_trace_pow (evenKikuchiReweighted_isHermitian ψ r b) hp).trans_lt hcert
  have hop : symmOpNorm (evenKikuchiReweighted ψ r b)
      (evenKikuchiReweighted_isHermitian ψ r b) < lam := by
    by_contra hge
    push Not at hge
    have hle : lam ^ (2 * p) ≤ symmOpNorm (evenKikuchiReweighted ψ r b)
        (evenKikuchiReweighted_isHermitian ψ r b) ^ (2 * p) :=
      pow_le_pow_left₀ hlam.le hge (2 * p)
    linarith
  have hval := evenKikuchi_val_le_two_mul_opNorm hm hqr hrn ψ b
  exact ⟨hop, by linarith⟩

/-- Elementary bound `n.choose r ≤ n ^ r` in `ℝ`. -/
theorem choose_le_pow_real (n r : ℕ) : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
  exact_mod_cast choose_le_pow_nat n r

/-- Exponential tail inequality `(1 / e ^ 101) ^ ⌈r * log n⌉ ≤ n ^ (-r - 100)` for `n ≥ 2`, `r ≥ 1`.
More generally, for `a ≥ 1`, `((1 / Real.exp a) : ℝ) ^ p ≤ (n : ℝ) ^ (-(a * r))` whenever
`r * Real.log n ≤ p`. -/
theorem exp_neg_mul_pow_le_rpow {n r p : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (hp : (r : ℝ) * Real.log n ≤ p) :
    (Real.exp (-a)) ^ p ≤ (n : ℝ) ^ (-(a * (r : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn_pos]
  apply Real.exp_le_exp.mpr
  have h1 : a * ((r : ℝ) * Real.log n) ≤ a * (p : ℝ) := mul_le_mul_of_nonneg_left hp ha
  linarith

/-- **Lemma 4.1 (`lemma: spectral bound for random b even`, `main.tex:517-522`)**:
There is an explicit universal constant `C_spec` (here `C_spec = Real.exp 51`, matching L548
"Setting `λ = O(√(ℓ / d))`") such that for even `k = 2 * q`, `q ≥ 1`, `2 * q ≤ r ≤ n / 8`,
`n ≥ 2`, `m ≥ 1`, `ℓ = 2 * ⌈r * log n⌉`, and any `ℓ`-wise independent distribution `D` over
`{0,1}^m`, assuming `⌈r * log n⌉ ≤ d`:
`Pr_{b ~ D}[‖B_b‖_{2 → 2} ≥ C_spec * √(r * log n / d)] ≤ 1 / n ^ 100`. -/
theorem lemma_spectral_bound_even {q n m r : ℕ} (hq : 1 ≤ q) (hkr : 2 * q ≤ r)
    (hrn : 8 * r ≤ n) (hn : 2 ≤ n) (hm : 0 < m)
    (ψ : WeightedKXORScheme (2 * q) n m)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseIndependent (2 * Nat.ceil ((r : ℝ) * Real.log n)) D)
    (hd_ge : (Nat.ceil ((r : ℝ) * Real.log n) : ℝ) ≤ evenKikuchiAvgDeg n m r q) :
    let lam := Real.sqrt (12 * Real.exp 101 * ((r : ℝ) * Real.log n / evenKikuchiAvgDeg n m r q))
    (D.toOuterMeasure
      {b | lam ≤ symmOpNorm (evenKikuchiReweighted ψ r b)
        (evenKikuchiReweighted_isHermitian ψ r b)}).toReal ≤ 1 / (n : ℝ) ^ 100 := by
  intro lam
  let p := Nat.ceil ((r : ℝ) * Real.log n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrlog_pos : 0 < (r : ℝ) * Real.log n := mul_pos (by linarith) hlog_pos
  have hp_pos : 0 < p := Nat.ceil_pos.mpr hrlog_pos
  have hd_pos : 0 < evenKikuchiAvgDeg n m r q := evenKikuchiAvgDeg_pos hm (by omega) (by omega)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 12 * Real.exp 101 * ((r : ℝ) * Real.log n / evenKikuchiAvgDeg n m r q) :=
    Real.sq_sqrt (by positivity)
  have hsub :
      {b | lam ≤ symmOpNorm (evenKikuchiReweighted ψ r b)
        (evenKikuchiReweighted_isHermitian ψ r b)} ⊆
      {b | lam ^ (2 * p) ≤ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace} := by
    intro b hb
    exact (pow_le_pow_left₀ hlam_pos.le (Set.mem_ofPred_eq.mp hb) (2 * p)).trans
      (symmOpNorm_pow_le_trace_pow (evenKikuchiReweighted_isHermitian ψ r b) hp_pos)
  have hmono :
      (D.toOuterMeasure
        {b | lam ≤ symmOpNorm (evenKikuchiReweighted ψ r b)
          (evenKikuchiReweighted_isHermitian ψ r b)}).toReal ≤
      (D.toOuterMeasure
        {b | lam ^ (2 * p) ≤ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
  have htail :=
    evenKikuchi_traceCert_tail hm (by omega) (by omega) hp_pos le_rfl hlam_pos hD ψ hd_ge
  rw [zero_mul, zero_div, add_zero] at htail
  refine (hmono.trans htail).trans ?_
  -- Show `4 * p / (lam^2 * d) ≤ Real.exp (-101)`
  have hp_le : (p : ℝ) ≤ 3 * ((r : ℝ) * Real.log n) := by
    have hceil := Nat.ceil_lt_add_one hrlog_pos.le
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log n := by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      exact hln2.trans (Real.log_le_log (by norm_num) h2)
    have hrlog_ge : (1 / 2 : ℝ) ≤ (r : ℝ) * Real.log n := by nlinarith
    linarith
  have hratio : 4 * (p : ℝ) / (lam ^ 2 * evenKikuchiAvgDeg n m r q) ≤ Real.exp (-101) := by
    rw [hlam_sq, mul_assoc, div_mul_cancel₀ _ hd_pos.ne', Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp_pos : (0 : ℝ) < Real.exp 101 := Real.exp_pos 101
    nlinarith
  have hpow_le : (4 * (p : ℝ) / (lam ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p ≤
      (Real.exp (-101)) ^ p :=
    pow_le_pow_left₀ (by positivity) hratio p
  have hexp_le := exp_neg_mul_pow_le_rpow (r := r) (p := p) hn (a := 101) (by norm_num)
    (Nat.le_ceil _)
  calc (n.choose r : ℝ) * (4 * (p : ℝ) / (lam ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p
      ≤ (n : ℝ) ^ r * (n : ℝ) ^ (-(101 * (r : ℝ))) :=
        mul_le_mul (choose_le_pow_real n r) (hpow_le.trans hexp_le) (by positivity) (by positivity)
    _ = (n : ℝ) ^ ((r : ℝ) + -(101 * (r : ℝ))) := by
        rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_add hn_pos]
    _ ≤ (n : ℝ) ^ (-(100 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
        linarith
      _ = 1 / (n : ℝ) ^ 100 := by
          rw [Real.rpow_neg hn_pos.le, one_div]
          norm_cast

/-- **Theorem 8 (`thm: refute semi random xor smaller independence`, `main.tex:444-446`)**:
Even-arity (`k = 2 * q`, `q ≥ 1`) semi-random `k`-XOR refutation under `ℓ`-wise independence
with `ℓ = 2 * p ≥ 2` (for any even `ℓ`), failure probability `δ ∈ (0, 1)`, and deterministic
trace-power certification at Kikuchi level `r = k = 2 * q`.
Provided `m ≥ 4 * (2 * q) * (n / (2 * q)) ^ q * (2 * p) * ε⁻² * δ⁻(2/ℓ) * n^(2k/ℓ)`
(using `r = k ≤ n / 8` and `ε ∈ (0, 1)`), with probability at least `1 - δ` over `b ~ D`,
the deterministic trace certificate certifies `ψ.val b ≤ ε`. -/
theorem thm_refute_even_smaller_independence {q n m p : ℕ} (hq : 1 ≤ q) (hn : 16 * q ≤ n)
    (hm : 0 < m) (hp : 0 < p) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseIndependent (2 * p) D)
    (ψ : WeightedKXORScheme (2 * q) n m)
    (hm_ge : 32 * ((n : ℝ) / (2 * (q : ℝ))) ^ q * (p : ℝ) * ε ^ (-2 : ℤ) *
        δ ^ (-(1 / (p : ℝ))) * (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) ≤ (m : ℝ)) :
    let r := 2 * q
    let cert : (Fin m → Bool) → Prop := fun b ↦
      ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace < (ε / 2) ^ (2 * p)
    (∀ b, cert b → ψ.val b ≤ ε) ∧
      1 - δ ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  intro r cert
  have hlam_pos : 0 < ε / 2 := by positivity
  have hqr : q ≤ r := by omega
  have hrn : 8 * r ≤ n := by omega
  have hrq : r + q ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hd_ge := evenKikuchiAvgDeg_ge (n := n) (m := m) (r := r) (q := q) hq le_rfl hrn
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hd_lb : 16 * (p : ℝ) * ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) *
      (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) ≤ evenKikuchiAvgDeg n m r q := by
    have hrn_inv : ((2 * (q : ℝ)) / (n : ℝ)) ^ q * ((n : ℝ) / (2 * (q : ℝ))) ^ q = 1 := by
      rw [← mul_pow]
      have : (2 * (q : ℝ)) / (n : ℝ) * ((n : ℝ) / (2 * (q : ℝ))) = 1 := by field_simp
      rw [this, one_pow]
    have hmul := mul_le_mul_of_nonneg_left hm_ge
      (show 0 ≤ (1 / 2 : ℝ) * ((r : ℝ) / (n : ℝ)) ^ q by positivity)
    refine le_trans ?_ (hmul.trans hd_ge)
    have hr_cast : (r : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (rfl : r = 2 * q)
    rw [hr_cast]
    apply le_of_eq
    calc 16 * (p : ℝ) * ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) *
            (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ))
        = (1 / 2 : ℝ) * (32 * (1 : ℝ) * (p : ℝ) * ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) *
            (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (((2 * (q : ℝ)) / (n : ℝ)) ^ q *
            (32 * ((n : ℝ) / (2 * (q : ℝ))) ^ q * (p : ℝ) * ε ^ (-2 : ℤ) *
              δ ^ (-(1 / (p : ℝ))) * (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)))) := by
          rw [← hrn_inv]; ring
      _ = (1 / 2 : ℝ) * ((2 * (q : ℝ)) / (n : ℝ)) ^ q *
            (32 * ((n : ℝ) / (2 * (q : ℝ))) ^ q * (p : ℝ) * ε ^ (-2 : ℤ) *
              δ ^ (-(1 / (p : ℝ))) * (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ))) := by ring
  have hε_inv : (1 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, zpow_two, one_le_inv₀ (by positivity)]
    nlinarith
  have hδ_inv : (1 : ℝ) ≤ δ ^ (-(1 / (p : ℝ))) := by
    rw [Real.rpow_neg hδ.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ _)]
    exact Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hn_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have hpd : (p : ℝ) ≤ evenKikuchiAvgDeg n m r q := by
    have h1 : (p : ℝ) ≤ 16 * (p : ℝ) * ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) *
        (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by
      have ha : (1 : ℝ) ≤ ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) := by nlinarith
      have hb : (1 : ℝ) ≤ ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) *
          (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by nlinarith
      nlinarith
    exact h1.trans hd_lb
  refine ⟨fun b hcert ↦ le_of_lt (by
    have := (evenKikuchi_cert_sound hm hqr hrq hp hlam_pos ψ b hcert).2
    linarith), ?_⟩
  have hcomp := toOuterMeasure_toReal_add_compl D {b | cert b}
  have hcompl_eq : {b | cert b}ᶜ =
      {b | (ε / 2) ^ (2 * p) ≤ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace} := by
    ext b
    simp [cert, not_lt]
  rw [hcompl_eq] at hcomp
  have htail := evenKikuchi_traceCert_tail hm hqr hrq hp le_rfl hlam_pos hD ψ hpd
  rw [zero_mul, zero_div, add_zero] at htail
  have hd_pos : 0 < evenKikuchiAvgDeg n m r q := evenKikuchiAvgDeg_pos hm hqr hrq
  have hbase : 4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q) ≤
      δ ^ (1 / (p : ℝ)) / (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2 : (ε / 2) ^ 2 * ε ^ (-2 : ℤ) = 1 / 4 := by
      rw [_root_.zpow_neg, zpow_two]
      field_simp
      norm_num
    have hδ_mul : δ ^ (-(1 / (p : ℝ))) * δ ^ (1 / (p : ℝ)) = 1 := by
      rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hd_lb (show 0 ≤ (ε / 2) ^ 2 * δ ^ (1 / (p : ℝ)) by
      positivity)
    have hrhs : (ε / 2) ^ 2 * δ ^ (1 / (p : ℝ)) *
        (16 * (p : ℝ) * ε ^ (-2 : ℤ) * δ ^ (-(1 / (p : ℝ))) *
          (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ))) =
        4 * (p : ℝ) * (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by
      calc _ = 16 * (p : ℝ) * ((ε / 2) ^ 2 * ε ^ (-2 : ℤ)) *
              (δ ^ (-(1 / (p : ℝ))) * δ ^ (1 / (p : ℝ))) *
              (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by ring
        _ = 16 * (p : ℝ) * (1 / 4) * 1 * (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by
            rw [hε2, hδ_mul]
        _ = 4 * (p : ℝ) * (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by ring
    nlinarith
  have hpow : (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p ≤
      δ / (n : ℝ) ^ r := by
    calc _ ≤ (δ ^ (1 / (p : ℝ)) / (n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ))) ^ p :=
          pow_le_pow_left₀ (by positivity) hbase p
      _ = (δ ^ (1 / (p : ℝ))) ^ p / ((n : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ))) ^ p := div_pow _ _ _
      _ = δ / (n : ℝ) ^ r := by
          rw [← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le, one_div_mul_cancel hp_pos.ne',
            Real.rpow_one]
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            div_mul_cancel₀ _ hp_pos.ne', ← Real.rpow_natCast (n : ℝ) r]
          congr 2
          exact_mod_cast (rfl : 2 * q = r)
  have hfinal : (n.choose r : ℝ) * (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p ≤
      δ := by
    calc _ ≤ (n : ℝ) ^ r * (δ / (n : ℝ) ^ r) :=
          mul_le_mul (choose_le_pow_real n r) hpow (by positivity) (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  linarith

/-- **Even-arity Semi-Random `k`-XOR Refutation under `ℓ`-wise `η`-bias**
(even-arity case of **Theorem 7** `thm: refute semi random xor` and **Theorem 9**
`thm: refute semi random xor almost independence`, `main.tex:431-459`, with deterministic
trace-power certification and arbitrary failure exponent `c_fail` when `ℓ = 2 ⌈r log n⌉`). -/
theorem thm_refute_even_almost_independence {q n m r : ℕ} (hq : 1 ≤ q) (hkr : 2 * q ≤ r)
    (hrn : 8 * r ≤ n) (hn : 2 ≤ n) (hm : 0 < m) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 ≤ η)
    {D : PMF (Fin m → Bool)}
    (hD : IsKWiseSmallBias (2 * Nat.ceil ((r : ℝ) * Real.log n)) η D)
    (ψ : WeightedKXORScheme (2 * q) n m)
    (hm_ge : 100 * Real.exp 102 * (n : ℝ) * Real.log n *
        ((n : ℝ) / (r : ℝ)) ^ (q - 1) * ε ^ (-2 : ℤ) ≤ (m : ℝ))
    (hη_le : η ≤ (n : ℝ) ^ (-(r : ℤ)) *
        ((Real.exp (-51) * ε) ^ (2 * Nat.ceil ((r : ℝ) * Real.log n)))) :
    let p := Nat.ceil ((r : ℝ) * Real.log n)
    let cert : (Fin m → Bool) → Prop := fun b ↦
      ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace < (ε / 2) ^ (2 * p)
    (∀ b, cert b → ψ.val b ≤ ε) ∧
      1 - 2 / (n : ℝ) ^ 100 ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  intro p cert
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrlog_pos : 0 < (r : ℝ) * Real.log n := mul_pos hr_pos hlog_pos
  have hp_pos : 0 < p := Nat.ceil_pos.mpr hrlog_pos
  have hlam_pos : 0 < ε / 2 := by positivity
  have hqr : q ≤ r := by omega
  have hrq : r + q ≤ n := by omega
  have hd_ge := evenKikuchiAvgDeg_ge (n := n) (m := m) (r := r) (q := q) hq hkr hrn
  have hp_le : (p : ℝ) ≤ 3 * ((r : ℝ) * Real.log n) := by
    have hceil := Nat.ceil_lt_add_one hrlog_pos.le
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log n := hln2.trans (Real.log_le_log (by norm_num) h2)
    have hrlog_ge : (1 / 2 : ℝ) ≤ (r : ℝ) * Real.log n := by nlinarith
    linarith
  have hd_lb : 50 * Real.exp 102 * ((r : ℝ) * Real.log n) * ε ^ (-2 : ℤ) ≤
      evenKikuchiAvgDeg n m r q := by
    have hmul := mul_le_mul_of_nonneg_left hm_ge
      (show 0 ≤ (1 / 2 : ℝ) * ((r : ℝ) / (n : ℝ)) ^ q by positivity)
    refine le_trans ?_ (hmul.trans hd_ge)
    have hpow_split :
        ((r : ℝ) / (n : ℝ)) ^ q * ((n : ℝ) / (r : ℝ)) ^ (q - 1) = (r : ℝ) / (n : ℝ) := by
      have hqeq : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hqeq, pow_succ]
      have hinv : ((r : ℝ) / (n : ℝ)) ^ (q - 1) * ((n : ℝ) / (r : ℝ)) ^ (q - 1) = 1 := by
        rw [← mul_pow]
        have : (r : ℝ) / (n : ℝ) * ((n : ℝ) / (r : ℝ)) = 1 := by field_simp
        rw [this, one_pow]
      calc ((r : ℝ) / (n : ℝ)) ^ (q - 1) * ((r : ℝ) / (n : ℝ)) * ((n : ℝ) / (r : ℝ)) ^ (q - 1)
          = (((r : ℝ) / (n : ℝ)) ^ (q - 1) * ((n : ℝ) / (r : ℝ)) ^ (q - 1)) *
              ((r : ℝ) / (n : ℝ)) := by ring
        _ = 1 * ((r : ℝ) / (n : ℝ)) := by rw [hinv]
        _ = (r : ℝ) / (n : ℝ) := one_mul _
    apply le_of_eq
    calc 50 * Real.exp 102 * ((r : ℝ) * Real.log n) * ε ^ (-2 : ℤ)
        = (1 / 2 : ℝ) * (100 * Real.exp 102 * (n : ℝ) * Real.log n *
            ((r : ℝ) / (n : ℝ)) * ε ^ (-2 : ℤ)) := by field_simp; ring
      _ = (1 / 2 : ℝ) * (100 * Real.exp 102 * (n : ℝ) * Real.log n *
            (((r : ℝ) / (n : ℝ)) ^ q * ((n : ℝ) / (r : ℝ)) ^ (q - 1)) * ε ^ (-2 : ℤ)) := by
          rw [hpow_split]
      _ = (1 / 2 : ℝ) * ((r : ℝ) / (n : ℝ)) ^ q *
            (100 * Real.exp 102 * (n : ℝ) * Real.log n *
              ((n : ℝ) / (r : ℝ)) ^ (q - 1) * ε ^ (-2 : ℤ)) := by ring
  have hε_inv : (1 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, zpow_two, one_le_inv₀ (by positivity)]
    nlinarith
  have hd_pos : 0 < evenKikuchiAvgDeg n m r q := evenKikuchiAvgDeg_pos hm hqr hrq
  have hpd : (p : ℝ) ≤ evenKikuchiAvgDeg n m r q := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 102 := Real.one_le_exp (by norm_num)
    have hprod1 : (1 : ℝ) ≤ Real.exp 102 * ε ^ (-2 : ℤ) := by nlinarith
    have h1 : (p : ℝ) ≤ 50 * Real.exp 102 * ((r : ℝ) * Real.log n) * ε ^ (-2 : ℤ) := by
      nlinarith
    exact h1.trans hd_lb
  refine ⟨fun b hcert ↦ le_of_lt (by
    have := (evenKikuchi_cert_sound hm hqr hrq hp_pos hlam_pos ψ b hcert).2
    linarith), ?_⟩
  have hcomp := toOuterMeasure_toReal_add_compl D {b | cert b}
  have hcompl_eq : {b | cert b}ᶜ =
      {b | (ε / 2) ^ (2 * p) ≤ ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace} := by
    ext b
    simp [cert, not_lt]
  rw [hcompl_eq] at hcomp
  have htail := evenKikuchi_traceCert_tail hm hqr hrq hp_pos hη hlam_pos hD ψ hpd
  -- Bound Term 1: `(n.choose r) * (4 p / ((ε/2)^2 d)) ^ p ≤ 1 / n ^ 100`
  have hterm1 : (n.choose r : ℝ) *
      (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p ≤ 1 / (n : ℝ) ^ 100 := by
    have hratio : 4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q) ≤ Real.exp (-101) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 101)]
      have hε2 : (ε / 2) ^ 2 * ε ^ (-2 : ℤ) = 1 / 4 := by
        rw [_root_.zpow_neg, zpow_two]; field_simp; norm_num
      have h1 : (ε / 2) ^ 2 * (50 * Real.exp 102 * ((r : ℝ) * Real.log n) * ε ^ (-2 : ℤ)) =
          (25 / 2 : ℝ) * Real.exp 102 * ((r : ℝ) * Real.log n) := by
        calc _ = 50 * Real.exp 102 * ((r : ℝ) * Real.log n) *
                ((ε / 2) ^ 2 * ε ^ (-2 : ℤ)) := by ring
          _ = 50 * Real.exp 102 * ((r : ℝ) * Real.log n) * (1 / 4) := by rw [hε2]
          _ = _ := by ring
      have h2 : (ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q ≥
          (25 / 2 : ℝ) * Real.exp 102 * ((r : ℝ) * Real.log n) := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hd_lb (by positivity)
      have hexp_split : Real.exp 102 = Real.exp 1 * Real.exp 101 := by
        rw [← Real.exp_add]; norm_num
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_pos : 0 < Real.exp 101 := Real.exp_pos 101
      have h25 : 25 * Real.exp 101 * ((r : ℝ) * Real.log n) ≤
          (25 / 2 : ℝ) * Real.exp 102 * ((r : ℝ) * Real.log n) := by
        rw [hexp_split]
        have : 2 * Real.exp 101 ≤ Real.exp 1 * Real.exp 101 := by nlinarith
        nlinarith
      nlinarith
    have hpow := (pow_le_pow_left₀ (by positivity) hratio p).trans
      (exp_neg_mul_pow_le_rpow (r := r) (p := p) hn (a := 101) (by norm_num) (Nat.le_ceil _))
    calc (n.choose r : ℝ) * (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m r q)) ^ p
        ≤ (n : ℝ) ^ r * (n : ℝ) ^ (-(101 * (r : ℝ))) :=
          mul_le_mul (choose_le_pow_real n r) hpow (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((r : ℝ) + -(101 * (r : ℝ))) := by
          rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (-(100 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
          linarith
      _ = 1 / (n : ℝ) ^ 100 := by
          rw [Real.rpow_neg hn_pos.le, one_div,
            show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Bound Term 2: `η * n.choose r / (ε/2) ^ (2 p) ≤ 1 / n ^ 100`
  have hterm2 : η * (n.choose r : ℝ) / (ε / 2) ^ (2 * p) ≤ 1 / (n : ℝ) ^ 100 := by
    have h1 : η * (n.choose r : ℝ) ≤ (Real.exp (-51) * ε) ^ (2 * p) := by
      have hch := choose_le_pow_real n r
      have hinv : (n : ℝ) ^ (-(r : ℤ)) * (n : ℝ) ^ r = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      calc η * (n.choose r : ℝ)
          ≤ ((n : ℝ) ^ (-(r : ℤ)) * (Real.exp (-51) * ε) ^ (2 * p)) * (n : ℝ) ^ r :=
            mul_le_mul hη_le hch (Nat.cast_nonneg _) (by positivity)
        _ = ((n : ℝ) ^ (-(r : ℤ)) * (n : ℝ) ^ r) * (Real.exp (-51) * ε) ^ (2 * p) := by ring
        _ = (Real.exp (-51) * ε) ^ (2 * p) := by rw [hinv, one_mul]
    have h2 : (Real.exp (-51) * ε) ^ (2 * p) / (ε / 2) ^ (2 * p) =
        (2 * Real.exp (-51)) ^ (2 * p) := by
      rw [← div_pow]
      congr 1
      field_simp
    have hbase : 2 * Real.exp (-51) ≤ Real.exp (-50) := by
      rw [show (-50 : ℝ) = 1 + (-51) by norm_num, Real.exp_add]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_pos : 0 < Real.exp (-51) := Real.exp_pos (-51)
      nlinarith
    have hpow2 : (2 * Real.exp (-51)) ^ (2 * p) ≤ (Real.exp (-100)) ^ p := by
      calc (2 * Real.exp (-51)) ^ (2 * p)
          ≤ (Real.exp (-50)) ^ (2 * p) := pow_le_pow_left₀ (by positivity) hbase (2 * p)
        _ = (Real.exp (-50) ^ 2) ^ p := pow_mul _ 2 p
        _ = (Real.exp (-100)) ^ p := by
            congr 1
            rw [sq, ← Real.exp_add]
            norm_num
    have hexp_le := exp_neg_mul_pow_le_rpow (r := r) (p := p) hn (a := 100) (by norm_num)
      (Nat.le_ceil _)
    calc η * (n.choose r : ℝ) / (ε / 2) ^ (2 * p)
        ≤ (Real.exp (-51) * ε) ^ (2 * p) / (ε / 2) ^ (2 * p) := by gcongr
      _ = (2 * Real.exp (-51)) ^ (2 * p) := h2
      _ ≤ (Real.exp (-100)) ^ p := hpow2
      _ ≤ (n : ℝ) ^ (-(100 * (r : ℝ))) := hexp_le
      _ ≤ (n : ℝ) ^ (-(100 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
          linarith only [hr_ge1]
      _ = 1 / (n : ℝ) ^ 100 := by
          rw [Real.rpow_neg hn_pos.le, one_div,
            show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsum2 : 1 / (n : ℝ) ^ 100 + 1 / (n : ℝ) ^ 100 = 2 / (n : ℝ) ^ 100 := by ring
  linarith only [hcomp, htail, hterm1, hterm2, hsum2]

/-- **Flexible Even-Arity Trace Refutation at Minimum Level `r = q`**: for any `q ≥ 1`,
`2 * q ≤ n`, `p ≥ 1`, `ε > 0`, `η ≥ 0`, `(2 * p)`-wise `η`-biased `D`, and `p * n ^ q ≤ m`,
the deterministic trace certificate at level `r = q` certifies `ψ.val b ≤ ε` with failure
probability at most `n ^ q * (16 * p * n ^ q / (ε ^ 2 * m)) ^ p + η * n ^ q / (ε / 2) ^ (2 * p)`.
Used in the nonadaptive bit-probe bound (Theorem 10) where `2 * q ≤ t - 1`. -/
theorem evenKikuchi_refute_at_min_level {q n m p : ℕ} (hq : 1 ≤ q) (h2qn : 2 * q ≤ n)
    (hm : 0 < m) (hp : 0 < p) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (2 * p) η D)
    (ψ : WeightedKXORScheme (2 * q) n m)
    (hpm : (p : ℝ) * (n : ℝ) ^ q ≤ m) :
    let cert : (Fin m → Bool) → Prop := fun b ↦
      ((evenKikuchiReweighted ψ q b) ^ (2 * p)).trace < (ε / 2) ^ (2 * p)
    (∀ b, cert b → ψ.val b ≤ ε) ∧
      (D.toOuterMeasure {b | ¬cert b}).toReal ≤
        (n : ℝ) ^ q * (16 * (p : ℝ) * (n : ℝ) ^ q / (ε ^ 2 * (m : ℝ))) ^ p +
          η * (n : ℝ) ^ q / (ε / 2) ^ (2 * p) := by
  intro cert
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam_pos : 0 < ε / 2 := by positivity
  have hd_pos : 0 < evenKikuchiAvgDeg n m q q := evenKikuchiAvgDeg_pos hm le_rfl (by omega)
  have hd_ge : (m : ℝ) / (n : ℝ) ^ q ≤ evenKikuchiAvgDeg n m q q :=
    evenKikuchiAvgDeg_ge_at_min_level (by omega)
  have hpd : (p : ℝ) ≤ evenKikuchiAvgDeg n m q q := by
    have h1 : (p : ℝ) ≤ (m : ℝ) / (n : ℝ) ^ q := by
      rw [le_div_iff₀ (by positivity)]
      exact hpm
    exact h1.trans hd_ge
  refine ⟨fun b hcert ↦ le_of_lt (by
    have := (evenKikuchi_cert_sound hm le_rfl (by omega) hp hlam_pos ψ b hcert).2
    linarith), ?_⟩
  have hcompl_eq : {b | ¬cert b} =
      {b | (ε / 2) ^ (2 * p) ≤ ((evenKikuchiReweighted ψ q b) ^ (2 * p)).trace} := by
    ext b
    simp [cert, not_lt]
  rw [hcompl_eq]
  have htail := evenKikuchi_traceCert_tail hm le_rfl (by omega) hp hη hlam_pos hD ψ hpd
  have hch := choose_le_pow_real n q
  have hratio : 4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m q q) ≤
      16 * (p : ℝ) * (n : ℝ) ^ q / (ε ^ 2 * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : 4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m q q) ≤
        4 * (p : ℝ) / ((ε / 2) ^ 2 * ((m : ℝ) / (n : ℝ) ^ q)) := by gcongr
    refine h1.trans_eq ?_
    field_simp
    ring
  calc (D.toOuterMeasure _).toReal
      ≤ (n.choose q : ℝ) * (4 * (p : ℝ) / ((ε / 2) ^ 2 * evenKikuchiAvgDeg n m q q)) ^ p +
          η * (n.choose q : ℝ) / (ε / 2) ^ (2 * p) := htail
    _ ≤ (n : ℝ) ^ q * (16 * (p : ℝ) * (n : ℝ) ^ q / (ε ^ 2 * (m : ℝ))) ^ p +
          η * (n : ℝ) ^ q / (ε / 2) ^ (2 * p) := by gcongr

end Papers.arxiv_2507_22265

