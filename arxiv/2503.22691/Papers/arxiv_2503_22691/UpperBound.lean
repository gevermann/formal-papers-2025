module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "On Erdős problem #648",
   arXiv:2503.22691, https://arxiv.org/abs/2503.22691. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_22691.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Upper Bound for Erdős Problem #648

This module formalizes the upper bound $g(n) = O(\sqrt{n / \log n})$ from Stijn Cambie,
"On Erdős problem #648" (`arXiv:2503.22691`). For an admissible sequence $a_0 < \dots < a_{t-1}$
of integers at most $n$ with strictly decreasing greatest prime factors $P(a_i)$, the prime
quotients $q(a_i) = a_i / P(a_i)$ are strictly increasing. Splitting the sequence at thresholds
$X = \sqrt{2n / \log n}$ and $Y = \sqrt{n \log n / 2}$ yields $g(n) \le \lfloor X \rfloor +
\pi(\lfloor Y \rfloor)$, which combined with Chebyshev's upper bound on $\pi$ establishes
$g(n) = O(\sqrt{n / \log n})$.

## Main declarations

- `primeQuotient`: the quotient $q(m) = m / P(m)$ by the greatest prime factor, with
  `primeQuotient_def`, `primeQuotient_mul_greatestPrimeFactor`, and `primeQuotient_pos`.
- `IsAdmissibleSeq.primeQuotient_strictMono`: strict monotonicity of $i \mapsto q(a_i)$ for an
  admissible sequence of length at least $2$.
- `erdos648G_le_add_primeCounting`: general threshold bound $g(n) \le \lfloor X \rfloor +
  \pi(\lfloor Y \rfloor)$ whenever $n \le X Y$.
- `erdos648G_le_sqrt_add_primeCounting`: specialization to $X = \sqrt{2n / \log n}$ and
  $Y = \sqrt{n \log n / 2}$ for $n \ge 3$.
- `erdos648G_isBigO`: the asymptotic upper bound $g(n) = O(\sqrt{n / \log n})$.

## Source correspondence

- `main.tex` (`arXiv:2503.22691`), upper bound proof of the main
  theorem: `primeQuotient`, `IsAdmissibleSeq.primeQuotient_strictMono`,
  `erdos648G_le_add_primeCounting`, `erdos648G_le_sqrt_add_primeCounting`, and `erdos648G_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_22691

/-- The prime quotient $q(m) = m / P(m)$ of a natural number $m$ by its greatest prime factor. -/
def primeQuotient (m : ℕ) : ℕ :=
  m / m.greatestPrimeFactor

/-- Definitional unfolding of `primeQuotient`. -/
theorem primeQuotient_def (m : ℕ) : primeQuotient m = m / m.greatestPrimeFactor :=
  rfl

/-- For `m ≥ 2`, `primeQuotient m * m.greatestPrimeFactor = m`. -/
theorem primeQuotient_mul_greatestPrimeFactor {m : ℕ} (hm : 2 ≤ m) :
    primeQuotient m * m.greatestPrimeFactor = m :=
  Nat.div_mul_cancel (Nat.greatestPrimeFactor_dvd hm)

/-- For `m ≥ 2`, `primeQuotient m` is strictly positive. -/
theorem primeQuotient_pos {m : ℕ} (hm : 2 ≤ m) : 0 < primeQuotient m :=
  Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.greatestPrimeFactor_dvd hm))
    (Nat.greatestPrimeFactor_prime hm).pos

/-- For an admissible sequence of length at least $2$, the prime quotients $i \mapsto q(a_i)$
are strictly increasing. -/
theorem IsAdmissibleSeq.primeQuotient_strictMono {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (ht : 2 ≤ t) : StrictMono fun i ↦ primeQuotient (a i) := by
  intro i j hij
  have hi2 : 2 ≤ a i := h.two_le_of_two_le ht i
  have hj2 : 2 ≤ a j := h.two_le_of_two_le ht j
  have hq_pos : 0 < primeQuotient (a i) := primeQuotient_pos hi2
  have hP : (a j).greatestPrimeFactor < (a i).greatestPrimeFactor :=
    h.greatestPrimeFactor_strictAnti hij
  have h1 :
      primeQuotient (a i) * (a j).greatestPrimeFactor <
        primeQuotient (a i) * (a i).greatestPrimeFactor :=
    Nat.mul_lt_mul_of_pos_left hP hq_pos
  rw [primeQuotient_mul_greatestPrimeFactor hi2] at h1
  have h2 :
      primeQuotient (a i) * (a j).greatestPrimeFactor <
        primeQuotient (a j) * (a j).greatestPrimeFactor := by
    calc primeQuotient (a i) * (a j).greatestPrimeFactor < a i := h1
      _ < a j := h.strictMono hij
      _ = primeQuotient (a j) * (a j).greatestPrimeFactor :=
        (primeQuotient_mul_greatestPrimeFactor hj2).symm
  exact Nat.lt_of_mul_lt_mul_right h2

/-- General threshold upper bound on $g(n)$: for $n \ge 2$ and positive reals $X, Y$ with
$n \le X Y$, $g(n) \le \lfloor X \rfloor + \pi(\lfloor Y \rfloor)$. -/
theorem erdos648G_le_add_primeCounting {n : ℕ} (hn : 2 ≤ n) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hXY : (n : ℝ) ≤ X * Y) : erdos648G n ≤ ⌊X⌋₊ + Nat.primeCounting ⌊Y⌋₊ := by
  classical
  by_cases ht : 2 ≤ erdos648G n
  · obtain ⟨a, ha⟩ := exists_isAdmissibleSeq_erdos648G n
    let S₁ : Finset (Fin (erdos648G n)) :=
      Finset.univ.filter fun i ↦ (primeQuotient (a i) : ℝ) ≤ X
    let S₂ : Finset (Fin (erdos648G n)) :=
      Finset.univ.filter fun i ↦ ((a i).greatestPrimeFactor : ℝ) ≤ Y
    have huniv : Finset.univ ⊆ S₁ ∪ S₂ := by
      intro i _
      have hi2 : 2 ≤ a i := ha.two_le_of_two_le ht i
      have hprod :
          (primeQuotient (a i) : ℝ) * ((a i).greatestPrimeFactor : ℝ) = (a i : ℝ) := by
        exact_mod_cast primeQuotient_mul_greatestPrimeFactor hi2
      have hale : (a i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (ha.le i)
      by_cases h1 : (primeQuotient (a i) : ℝ) ≤ X
      · exact Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      · refine Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
        have hgt : X < (primeQuotient (a i) : ℝ) := lt_of_not_ge h1
        have hq_pos : (0 : ℝ) < (primeQuotient (a i) : ℝ) := hX.trans hgt
        by_contra! h2
        have hmul : X * Y < (primeQuotient (a i) : ℝ) * ((a i).greatestPrimeFactor : ℝ) := by
          calc X * Y < (primeQuotient (a i) : ℝ) * Y := by gcongr
            _ < (primeQuotient (a i) : ℝ) * ((a i).greatestPrimeFactor : ℝ) := by gcongr
        linarith
    have hcard₁ : S₁.card ≤ ⌊X⌋₊ := by
      have hsub : S₁.image (fun i ↦ primeQuotient (a i)) ⊆ Finset.Icc 1 ⌊X⌋₊ := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        have hiX : (primeQuotient (a i) : ℝ) ≤ X := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Icc.mpr
          ⟨primeQuotient_pos (ha.two_le_of_two_le ht i), Nat.le_floor hiX⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (ha.primeQuotient_strictMono ht).injective,
        Nat.card_Icc] at hc
      omega
    have hcard₂ : S₂.card ≤ Nat.primeCounting ⌊Y⌋₊ := by
      have hsub : S₂.image (fun i ↦ (a i).greatestPrimeFactor) ⊆ Nat.primesLE ⌊Y⌋₊ := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        have hiY : ((a i).greatestPrimeFactor : ℝ) ≤ Y := (Finset.mem_filter.mp hi).2
        exact Nat.mem_primesLE.mpr
          ⟨Nat.le_floor hiY, ha.greatestPrimeFactor_prime_of_two_le ht i⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ ha.greatestPrimeFactor_strictAnti.injective,
        Nat.primesLE_card_eq_primeCounting] at hc
      exact hc
    have hcard := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.trans ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hcard₁ hcard₂))
  · have hn_real : (2 : ℝ) ≤ X * Y := le_trans (by exact_mod_cast hn) hXY
    by_cases h1X : 1 ≤ X
    · have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using h1X)
      omega
    · have hX1 : X < 1 := lt_of_not_ge h1X
      have h2Y : (2 : ℝ) ≤ Y := by nlinarith
      have hflY : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_cast)
      have hpi_ne : Nat.primeCounting ⌊Y⌋₊ ≠ 0 :=
        mt Nat.primeCounting_eq_zero_iff.mp (by omega)
      omega

/-- Threshold upper bound specialized to $X = \sqrt{2n / \log n}$ and $Y = \sqrt{n \log n / 2}$
for $n \ge 3$. -/
theorem erdos648G_le_sqrt_add_primeCounting {n : ℕ} (hn : 3 ≤ n) :
    erdos648G n ≤
      ⌊Real.sqrt (2 * (n : ℝ) / Real.log (n : ℝ))⌋₊ +
        Nat.primeCounting ⌊Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)⌋₊ := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hX : 0 < Real.sqrt (2 * (n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hY : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hXY :
      (n : ℝ) ≤
        Real.sqrt (2 * (n : ℝ) / Real.log (n : ℝ)) *
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul :
        (2 * (n : ℝ) / Real.log (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) / 2) =
          (n : ℝ) * (n : ℝ) := by
      field_simp
    rw [hmul, Real.sqrt_mul_self hnpos.le]
  exact erdos648G_le_add_primeCounting (by omega) hX hY hXY

private lemma eventually_log_pow_three_le :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ 3 ≤ (n : ℝ) := by
  have hlo : (fun x : ℝ ↦ Real.log x ^ (3 : ℝ)) =o[Filter.atTop] fun x ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (3 : ℝ) zero_lt_one
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ 3 ≤ x := by
    filter_upwards [hlo.eventuallyLE, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpow3 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) :=
      show Real.log x ^ ((3 : ℕ) : ℝ) = Real.log x ^ (3 : ℕ) from Real.rpow_natCast (Real.log x) 3
    have h1 : x ^ (1 : ℝ) = x := Real.rpow_one x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _), hrpow3, h1,
      Real.norm_of_nonneg (by positivity)] at hx
    exact hx
  exact tendsto_natCast_atTop_atTop.eventually hev

/-- Upper bound for Erdős Problem #648: $g(n) = O(\sqrt{n / \log n})$. -/
theorem erdos648G_isBigO :
    (fun n : ℕ ↦ (erdos648G n : ℝ)) =O[Filter.atTop]
      fun n ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 2 + 4 * Real.log 4 / Real.sqrt 2 + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (Real.exp 2)),
    eventually_log_pow_three_le] with n hn3 hexp hlog3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : 2 ≤ Real.log (n : ℝ) := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set X : ℝ := Real.sqrt (2 * (n : ℝ) / Real.log (n : ℝ))
  set Y : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)
  set B : ℝ := Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hg_le : (erdos648G n : ℝ) ≤ (⌊X⌋₊ : ℝ) + (Nat.primeCounting ⌊Y⌋₊ : ℝ) := by
    simpa [X, Y] using Nat.cast_le (α := ℝ) |>.mpr (erdos648G_le_sqrt_add_primeCounting hn3)
  have hX_le : (⌊X⌋₊ : ℝ) ≤ Real.sqrt 2 * B := by
    refine (Nat.floor_le (Real.sqrt_nonneg _)).trans_eq ?_
    rw [show 2 * (n : ℝ) / Real.log (n : ℝ) = 2 * ((n : ℝ) / Real.log (n : ℝ)) by ring,
      Real.sqrt_mul (by norm_num)]
  have h1Y_arg : 1 < (n : ℝ) * Real.log (n : ℝ) / 2 := by
    have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    nlinarith
  have h1Y : 1 < Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h1Y_arg
  have hY_pos : 0 < Y := by linarith
  have hpi_le : (Nat.primeCounting ⌊Y⌋₊ : ℝ) ≤
      Real.log 4 * Y / Real.log (Real.sqrt Y) + Real.sqrt Y :=
    Chebyshev.pi_le_log4_mul_div h1Y
  have hlog_sqrtY : Real.log (n : ℝ) / 4 ≤ Real.log (Real.sqrt Y) := by
    have hlogY : Real.log Y = (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ) / 2)) / 2 := by
      dsimp [Y]
      rw [Real.log_sqrt (by positivity),
        show (n : ℝ) * Real.log (n : ℝ) / 2 = (n : ℝ) * (Real.log (n : ℝ) / 2) by ring,
        Real.log_mul hn_pos.ne' (by positivity)]
    have hlog_half : 0 ≤ Real.log (Real.log (n : ℝ) / 2) := Real.log_nonneg (by linarith)
    rw [Real.log_sqrt hY_pos.le, hlogY]
    linarith
  have hY_id : Real.sqrt 2 * Y = B * Real.log (n : ℝ) := by
    rw [← Real.sqrt_sq hlog_pos.le]
    dsimp [Y, B]
    rw [← Real.sqrt_mul (by norm_num),
      show 2 * ((n : ℝ) * Real.log (n : ℝ) / 2) = (n : ℝ) * Real.log (n : ℝ) by ring,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hmain_term :
      Real.log 4 * Y / Real.log (Real.sqrt Y) ≤ 4 * Real.log 4 / Real.sqrt 2 * B := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc Real.log 4 * Y / Real.log (Real.sqrt Y)
        ≤ Real.log 4 * Y / (Real.log (n : ℝ) / 4) := by gcongr
      _ = 4 * Real.log 4 * (Real.sqrt 2 * Y) / (Real.sqrt 2 * Real.log (n : ℝ)) := by
          field_simp
      _ = 4 * Real.log 4 * (B * Real.log (n : ℝ)) / (Real.sqrt 2 * Real.log (n : ℝ)) := by
          rw [hY_id]
      _ = 4 * Real.log 4 / Real.sqrt 2 * B := by field_simp
  have hsqrtY_le : Real.sqrt Y ≤ B := by
    refine Real.sqrt_le_sqrt ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 :
        (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ) ^ 2 = (n : ℝ) * Real.log (n : ℝ) ^ 3 := by
      ring
    rw [h1]
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hB_nn]
  linarith

end Papers.arxiv_2503_22691
