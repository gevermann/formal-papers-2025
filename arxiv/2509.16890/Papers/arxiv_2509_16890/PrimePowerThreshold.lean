module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_16890.ArithmeticSums
public import Papers.arxiv_2509_16890.ModularLatticeQuotient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Prime and Prime-Square Threshold Asymptotics at `X = n^{1/2}`

This module completes the formalization of Section 3 of Dhanda, Haynes, and Prasala
(`arXiv:2509.16890`), proving that the uniform main term `96 σ_{-1}(n) X^2 / π^2` of Theorem 1
breaks down at the threshold `X = n^{1/2}` when `n = p` or `n = p^2` for a prime `p`, where a
smaller leading constant `4 (12 / π^2 - 1)` emerges:

1. **Quadrant reduction and boundary bound**: relates `detSupCount 2 n √n` to `4 (|Ω| - n)` up
   to an explicit `O(n^{1/2})` boundary error from `q = 0`, `r = 0`, `|q| = √n`, and `|r| = √n`.
2. **Asymptotic evaluation of `|Ω|` and Theorem 2**: evaluates
   `|Ω| = (12 / π^2) n + O(n^{1/2} log n)` using `totientRatioSum` and `coprimeIccCount`, deduces
   both explicit uniform error bounds and `Asymptotics.IsBigO` (`=O[⊤]`) asymptotics for
   `S_{2, ‖·‖_∞}(p, p^{1/2})` and `S_{2, ‖·‖_∞}(p^2, p)`, and proves
   `4 (12 / π^2 - 1) < 96 / π^2`.

## Main declarations

* `abs_detSupCount_sqrt_sub_four_mul_detPairs_le`,
  `abs_detSupCount_sqrt_sub_four_mul_card_sub_le`: four-quadrant bijection and `O(n^{1/2})`
  boundary bound.
* `card_primeThresholdOmega_eq_sum_coprimeIccCount`, `abs_card_primeThresholdOmega_sub_le`:
  asymptotic evaluation `|Ω| = (12 / π^2) n + O(n^{1/2} log n)`.
* `abs_detSupCount_sqrt_sub_main_le`, `abs_detSupCount_prime_sqrt_sub_le`,
  `abs_detSupCount_prime_sq_sub_le`, `detSupCount_prime_sqrt_isBigO`,
  `detSupCount_prime_sq_isBigO`, `zero_lt_primeThreshold_coeff`,
  `primeThreshold_coeff_lt_uniform_coeff`, `primeThreshold_coeff_ne_uniform_coeff`: Theorem 2
  and leading-constant separation from Theorem 1.

## Source correspondence

* `DetsV1.5.tex`:
  * `\label{thm.Main1}` (lines 104–115): `abs_detSupCount_prime_sqrt_sub_le`,
    `abs_detSupCount_prime_sq_sub_le`, `detSupCount_prime_sqrt_isBigO`,
    `detSupCount_prime_sq_isBigO`, `primeThreshold_coeff_lt_uniform_coeff`,
    `primeThreshold_coeff_ne_uniform_coeff`.
  * Quadrant symmetry, boundary bound, and asymptotic conclusion (lines 229–235):
    `abs_detSupCount_sqrt_sub_four_mul_detPairs_le`,
    `abs_detSupCount_sqrt_sub_four_mul_card_sub_le`,
    `card_primeThresholdOmega_eq_sum_coprimeIccCount`, `abs_card_primeThresholdOmega_sub_le`,
    `abs_detSupCount_sqrt_sub_main_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

open Matrix

private lemma two_le_of_prime_or_sq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2) :
    2 ≤ n := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hn with hn_eq | hn_eq
  · rw [hn_eq]; exact hp2
  · rw [hn_eq]; nlinarith

private lemma sqrt_le_prime_of_prime_or_sq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2) :
    Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [← Real.sqrt_sq hp0]
  refine Real.sqrt_le_sqrt ?_
  rcases hn with hn_eq | hn_eq
  · rw [hn_eq]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    nlinarith
  · rw [hn_eq]
    push_cast
    rfl

private lemma natAbs_cast_real (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp [abs_of_nonneg]
  · simp [abs_of_nonneg]

/-! ### Four-Quadrant Reduction and `O(n^{1/2})` Boundary Estimate -/

section QuadrantReduction

private lemma coprime_of_det_eq_prime_or_sq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    {a b q r : ℤ} (hdet : a * r - b * q = (n : ℤ)) (hq0 : q ≠ 0)
    (hq_lt : |(q : ℝ)| < Real.sqrt (n : ℝ)) :
    Int.gcd a q = 1 := by
  have hq_lt_p : q.natAbs < p := by
    have hreal : ((q.natAbs : ℕ) : ℝ) < (p : ℝ) := by
      rw [natAbs_cast_real q]
      exact hq_lt.trans_le (sqrt_le_prime_of_prime_or_sq hp hn)
    exact_mod_cast hreal
  have hq_nat_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
  have hdvd_int : (Int.gcd a q : ℤ) ∣ (n : ℤ) := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left a q) r)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right a q) b)
  have hdvd_nat : Int.gcd a q ∣ n := by exact_mod_cast hdvd_int
  have hnot_dvd_p : ¬ p ∣ Int.gcd a q := fun hp_dvd ↦
    Nat.not_dvd_of_pos_of_lt hq_nat_pos hq_lt_p (hp_dvd.trans (Nat.gcd_dvd_right a.natAbs q.natAbs))
  rcases hn with hn_eq | hn_eq
  · rw [hn_eq] at hdvd_nat
    rcases hp.eq_one_or_self_of_dvd _ hdvd_nat with h1 | hp_eq
    · exact h1
    · exact absurd (hp_eq ▸ dvd_rfl) hnot_dvd_p
  · rw [hn_eq] at hdvd_nat
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd_nat
    rcases i with _ | i
    · simpa using hi
    · exfalso; apply hnot_dvd_p; rw [hi, pow_succ']; exact dvd_mul_right p (p ^ i)

private lemma abs_sign_mul_real {s : ℤ} (hs : s ^ 2 = 1) (x : ℤ) :
    |((s * x : ℤ) : ℝ)| = |(x : ℝ)| := by
  have hs_cases : s = 1 ∨ s = -1 := by
    have hmul : (s - 1) * (s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2 <;> omega
  rcases hs_cases with rfl | rfl <;> simp

private lemma card_quadrant_eq_detPairs {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    (sa sq sb sr : ℤ) (hsa : sa ^ 2 = 1) (hsq : sq ^ 2 = 1) (hsb : sb ^ 2 = 1)
    (hsr : sr ^ 2 = 1) (hdet_sign : sa * sr = 1) (hcross_sign : sq * sb = 1) :
    ((detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))).filter fun A ↦
        (A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧
          |(A 1 0 : ℝ)| < Real.sqrt (n : ℝ) ∧ |(A 1 1 : ℝ)| < Real.sqrt (n : ℝ)) ∧
        0 < sq * A 1 0 ∧ 0 < sr * A 1 1).card =
      ((primeThresholdOmega n ×ˢ primeThresholdOmega n).filter fun q ↦
        q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  refine Finset.card_bij
    (fun A _ ↦ ((sa * A 0 0, sq * A 1 0), (sb * A 0 1, sr * A 1 1))) ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAM, ⟨_, _, hq_lt, hr_lt⟩, hq_pos, hr_pos⟩
    rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg] at hAM
    have hA_det : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (n : ℤ) := by
      rw [← hAM.1, Matrix.det_fin_two]
    have hdet : (sa * A 0 0) * (sr * A 1 1) - (sb * A 0 1) * (sq * A 1 0) = (n : ℤ) := by
      calc (sa * A 0 0) * (sr * A 1 1) - (sb * A 0 1) * (sq * A 1 0)
          = (sa * sr) * (A 0 0 * A 1 1) - (sq * sb) * (A 0 1 * A 1 0) := by ring
        _ = 1 * (A 0 0 * A 1 1) - 1 * (A 0 1 * A 1 0) := by rw [hdet_sign, hcross_sign]
        _ = (n : ℤ) := by linarith
    have hq_abs_lt : |((sq * A 1 0 : ℤ) : ℝ)| < Real.sqrt (n : ℝ) := by
      rwa [abs_sign_mul_real hsq]
    have hr_abs_lt : |((sr * A 1 1 : ℤ) : ℝ)| < Real.sqrt (n : ℝ) := by
      rwa [abs_sign_mul_real hsr]
    have hgcd1 : Int.gcd (sa * A 0 0) (sq * A 1 0) = 1 :=
      coprime_of_det_eq_prime_or_sq hp hn hdet hq_pos.ne' hq_abs_lt
    have hgcd2 : Int.gcd (sb * A 0 1) (sr * A 1 1) = 1 :=
      coprime_of_det_eq_prime_or_sq hp hn
        (by
          have hdet' : (sb * A 0 1) * (-(sq * A 1 0)) - (-(sa * A 0 0)) * (sr * A 1 1) =
              (sa * A 0 0) * (sr * A 1 1) - (sb * A 0 1) * (sq * A 1 0) := by ring
          exact hdet'.trans hdet)
        hr_pos.ne' hr_abs_lt
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by dsimp only; linarith⟩
    · refine mem_primeThresholdOmega.mpr ⟨?_, hq_pos, ?_, hgcd1⟩
      · rw [abs_sign_mul_real hsa]; exact hAM.2 0 0
      · have hpos : (0 : ℝ) < ((sq * A 1 0 : ℤ) : ℝ) := by exact_mod_cast hq_pos
        rwa [abs_of_pos hpos] at hq_abs_lt
    · refine mem_primeThresholdOmega.mpr ⟨?_, hr_pos, ?_, hgcd2⟩
      · rw [abs_sign_mul_real hsb]; exact hAM.2 0 1
      · have hpos : (0 : ℝ) < ((sr * A 1 1 : ℤ) : ℝ) := by exact_mod_cast hr_pos
        rwa [abs_of_pos hpos] at hr_abs_lt
  · intro A₁ _ A₂ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨h00, h10⟩, ⟨h01, h11⟩⟩
    have cancel : ∀ {s : ℤ}, s ^ 2 = 1 → ∀ x y : ℤ, s * x = s * y → x = y := by
      intro s hs x y hxy; have := congrArg (s * ·) hxy
      linear_combination this - (x - y) * hs
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [cancel hsa _ _ h00, cancel hsq _ _ h10,
      cancel hsb _ _ h01, cancel hsr _ _ h11]
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqO, hdet⟩
    rcases Finset.mem_product.mp hqO with ⟨hq1, hq2⟩
    rw [mem_primeThresholdOmega] at hq1 hq2
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then sa * q.1.1 else sb * q.2.1)
        else (if j = 0 then sq * q.1.2 else sr * q.2.2)
    have hA10_eq : sq * A 1 0 = q.1.2 := by
      simp only [A, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination q.1.2 * hsq
    have hA11_eq : sr * A 1 1 = q.2.2 := by
      simp only [A, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination q.2.2 * hsr
    have hq1_pos : (0 : ℝ) < (q.1.2 : ℝ) := by exact_mod_cast hq1.2.1
    have hq2_pos : (0 : ℝ) < (q.2.2 : ℝ) := by exact_mod_cast hq2.2.1
    refine ⟨A, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg]
        refine ⟨?_, fun i j ↦ ?_⟩
        · simp only [A, Matrix.det_fin_two, of_apply, Fin.isValue]
          calc (sa * q.1.1) * (sr * q.2.2) - (sb * q.2.1) * (sq * q.1.2)
              = (sa * sr) * (q.1.1 * q.2.2) - (sq * sb) * (q.2.1 * q.1.2) := by ring
            _ = 1 * (q.1.1 * q.2.2) - 1 * (q.2.1 * q.1.2) := by rw [hdet_sign, hcross_sign]
            _ = (n : ℤ) := by linarith
        · fin_cases i <;> fin_cases j <;>
            simp only [A, of_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
          · rw [abs_sign_mul_real hsa]; exact hq1.1
          · rw [abs_sign_mul_real hsb]; exact hq2.1
          · rw [abs_sign_mul_real hsq, abs_of_pos hq1_pos]; exact hq1.2.2.1.le
          · rw [abs_sign_mul_real hsr, abs_of_pos hq2_pos]; exact hq2.2.2.1.le
      · intro h0; rw [h0, mul_zero] at hA10_eq; omega
      · intro h0; rw [h0, mul_zero] at hA11_eq; omega
      · simp only [A, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [abs_sign_mul_real hsq, abs_of_pos hq1_pos]; exact hq1.2.2.1
      · simp only [A, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [abs_sign_mul_real hsr, abs_of_pos hq2_pos]; exact hq2.2.2.1
      · rw [hA10_eq]; exact hq1.2.1
      · rw [hA11_eq]; exact hq2.2.1
    · have mul_self_cancel : ∀ {s : ℤ}, s ^ 2 = 1 → ∀ x : ℤ, s * (s * x) = x :=
        fun hs x ↦ by linear_combination x * hs
      simp only [A, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        mul_self_cancel hsa, mul_self_cancel hsb, mul_self_cancel hsq, mul_self_cancel hsr]

private lemma card_divisors_le_three_of_prime_or_sq {p n : ℕ} (hp : p.Prime)
    (hn : n = p ∨ n = p ^ 2) : n.divisors.card ≤ 3 := by
  have hsub : n.divisors ⊆ ({1, p, p ^ 2} : Finset ℕ) := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hn with hn_eq | hn_eq
    · subst hn_eq
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
      · exact Or.inl h1
      · exact Or.inr (Or.inl hp_eq)
    · subst hn_eq
      obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      interval_cases i
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr rfl)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))

private lemma card_boundary_slice_q_eq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    (q₀ : ℤ) (hq₀_gt : 1 < q₀.natAbs) (hq₀_dvd : q₀ ∣ (n : ℤ)) :
    ((detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))).filter fun A ↦ A 1 0 = q₀).card ≤
      12 * ⌊Real.sqrt (n : ℝ)⌋₊ + 6 := by
  have hq₀_ne : q₀ ≠ 0 := by omega
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  let I := Finset.Icc (-(⌊Real.sqrt (n : ℝ)⌋₊ : ℤ)) (⌊Real.sqrt (n : ℝ)⌋₊ : ℤ)
  have hcard_I : I.card = 2 * ⌊Real.sqrt (n : ℝ)⌋₊ + 1 := by rw [Int.card_Icc]; omega
  have hprime_dvd_either : ∀ A ∈ (detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))).filter
      (fun A ↦ A 1 0 = q₀),
      (p : ℤ) ∣ A 0 0 ∨ (p : ℤ) ∣ A 1 1 := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hA_sup, hAq⟩
    rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg] at hA_sup
    have hdet : A 0 0 * A 1 1 - A 0 1 * q₀ = (n : ℤ) := by
      rw [← hAq, ← hA_sup.1, Matrix.det_fin_two]
    have hq₀_nat_dvd : q₀.natAbs ∣ n := by simpa using Int.natAbs_dvd_natAbs.mpr hq₀_dvd
    have hp_dvd_q₀ : p ∣ q₀.natAbs := by
      rcases hn with hn_eq | hn_eq
      · rw [hn_eq] at hq₀_nat_dvd
        rcases hp.eq_one_or_self_of_dvd _ hq₀_nat_dvd with h1 | hp_eq
        · omega
        · rw [hp_eq]
      · rw [hn_eq] at hq₀_nat_dvd
        obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hq₀_nat_dvd
        rcases i with _ | i
        · simp at hi; omega
        · rw [hi, pow_succ']; exact dvd_mul_right p (p ^ i)
    have hp_dvd_n : p ∣ n := by
      rcases hn with hn_eq | hn_eq
      · rw [hn_eq]
      · rw [hn_eq]; exact dvd_pow_self p (by omega)
    have hp_dvd_ar : (p : ℤ) ∣ A 0 0 * A 1 1 := by
      have heq : A 0 0 * A 1 1 = (n : ℤ) + A 0 1 * q₀ := by linarith
      rw [heq]
      exact dvd_add (Int.ofNat_dvd.mpr hp_dvd_n)
        (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hp_dvd_q₀) _)
    have hp_nat_dvd : p ∣ (A 0 0).natAbs * (A 1 1).natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hp_dvd_ar
    exact (hp.dvd_mul.mp hp_nat_dvd).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr
  have hmem_I : ∀ {m : ℤ}, |(m : ℝ)| ≤ Real.sqrt (n : ℝ) → m ∈ I := by
    intro m hm
    rw [Finset.mem_Icc]
    have hnat : m.natAbs ≤ ⌊Real.sqrt (n : ℝ)⌋₊ := by
      refine (Nat.le_floor_iff hsqrt_nonneg).mpr ?_; rwa [natAbs_cast_real m]
    omega
  have hdiv_p_I : ∀ {m : ℤ}, m ∈ I → (p : ℤ) ∣ m → m ∈ ({-(p : ℤ), 0, (p : ℤ)} : Finset ℤ) := by
    intro m hm hpm
    rcases hpm with ⟨k, rfl⟩
    rw [Finset.mem_Icc] at hm
    have hfl_le_p : (⌊Real.sqrt (n : ℝ)⌋₊ : ℤ) ≤ (p : ℤ) := by
      have hreal : ((⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (p : ℝ) :=
        (Nat.floor_le hsqrt_nonneg).trans (sqrt_le_prime_of_prime_or_sq hp hn)
      exact_mod_cast hreal
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hk_bounds : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hk_cases with rfl | rfl | rfl
    · left; ring
    · right; left; ring
    · right; right; ring
  let S := (detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))).filter fun A ↦ A 1 0 = q₀
  let S₁ := S.filter fun A ↦ (p : ℤ) ∣ A 0 0
  let S₂ := S.filter fun A ↦ (p : ℤ) ∣ A 1 1
  have hsub : S ⊆ S₁ ∪ S₂ := fun A hA ↦ Finset.mem_union.mpr <|
    (hprime_dvd_either A hA).imp (fun h1 ↦ Finset.mem_filter.mpr ⟨hA, h1⟩)
      (fun h2 ↦ Finset.mem_filter.mpr ⟨hA, h2⟩)
  have hinj_diag : Set.InjOn (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ (A 0 0, A 1 1)) S := by
    intro A₁ hA₁ A₂ hA₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA₁) with ⟨hA₁_sup, hA₁q⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA₂) with ⟨hA₂_sup, hA₂q⟩
    rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg] at hA₁_sup hA₂_sup
    simp only [Prod.mk.injEq] at heq
    have hdet₁ : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * q₀ = (n : ℤ) := by
      rw [← hA₁q, ← hA₁_sup.1, Matrix.det_fin_two]
    have hdet₂ : A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * q₀ = (n : ℤ) := by
      rw [← hA₂q, ← hA₂_sup.1, Matrix.det_fin_two]
    rw [← heq.1, ← heq.2] at hdet₂
    have hb_eq : A₁ 0 1 = A₂ 0 1 := by
      have hmul : (A₁ 0 1 - A₂ 0 1) * q₀ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hsub | hq0
      · linarith
      · exact absurd hq0 hq₀_ne
    ext i j
    fin_cases i <;> fin_cases j <;> simp [heq.1, heq.2, hb_eq, hA₁q, hA₂q]
  have hS₁_le : S₁.card ≤ (({-(p : ℤ), 0, (p : ℤ)} : Finset ℤ) ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn (fun A ↦ (A 0 0, A 1 1)) (fun A hA ↦ ?_)
      (hinj_diag.mono fun _ hA ↦ (Finset.mem_filter.mp hA).1)
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAS, hp_a⟩
    have hA_sup := (mem_detSupFinset_iff_of_nonneg hsqrt_nonneg).mp (Finset.mem_filter.mp hAS).1
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨hdiv_p_I (hmem_I (hA_sup.2 0 0)) hp_a, hmem_I (hA_sup.2 1 1)⟩)
  have hS₂_le : S₂.card ≤ (I ×ˢ ({-(p : ℤ), 0, (p : ℤ)} : Finset ℤ)).card := by
    refine Finset.card_le_card_of_injOn (fun A ↦ (A 0 0, A 1 1)) (fun A hA ↦ ?_)
      (hinj_diag.mono fun _ hA ↦ (Finset.mem_filter.mp hA).1)
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAS, hp_r⟩
    have hA_sup := (mem_detSupFinset_iff_of_nonneg hsqrt_nonneg).mp (Finset.mem_filter.mp hAS).1
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨hmem_I (hA_sup.2 0 0), hdiv_p_I (hmem_I (hA_sup.2 1 1)) hp_r⟩)
  have htriple_card : ({-(p : ℤ), 0, (p : ℤ)} : Finset ℤ).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hS₁_bound : S₁.card ≤ 3 * (2 * ⌊Real.sqrt (n : ℝ)⌋₊ + 1) :=
    hS₁_le.trans (by rw [Finset.card_product, hcard_I]; exact Nat.mul_le_mul_right _ htriple_card)
  have hS₂_bound : S₂.card ≤ 3 * (2 * ⌊Real.sqrt (n : ℝ)⌋₊ + 1) :=
    hS₂_le.trans
      (by rw [Finset.card_product, hcard_I, mul_comm]; exact Nat.mul_le_mul_right _ htriple_card)
  have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  change S.card ≤ 12 * ⌊Real.sqrt (n : ℝ)⌋₊ + 6
  omega

private lemma card_filter_swapCols_eq {n : ℕ} {P Q : Matrix (Fin 2) (Fin 2) ℤ → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ A, P (Matrix.of fun i j ↦ if i = 0 then -A i (1 - j) else A i (1 - j)) ↔ Q A)
    (hQP : ∀ A, Q (Matrix.of fun i j ↦ if i = 0 then -A i (1 - j) else A i (1 - j)) ↔ P A) :
    ((detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))).filter P).card =
      ((detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))).filter Q).card := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  let swapCols : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun A ↦
    Matrix.of fun i j ↦ if i = 0 then -A i (1 - j) else A i (1 - j)
  have hinv : ∀ A, swapCols (swapCols A) = A := by
    intro A; ext i j; fin_cases i <;> fin_cases j <;> simp [swapCols]
  have hswap_mem : ∀ {A : Matrix (Fin 2) (Fin 2) ℤ},
      A ∈ detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ)) →
      swapCols A ∈ detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ)) := by
    intro A hAM
    rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg] at hAM ⊢
    refine ⟨?_, fun i j ↦ ?_⟩
    · simp only [swapCols, Matrix.det_fin_two, of_apply, Fin.isValue, ↓reduceIte,
        sub_self, one_ne_zero, sub_zero]
      rw [← hAM.1, Matrix.det_fin_two]; ring
    · fin_cases i <;> fin_cases j <;> simpa [swapCols] using hAM.2 _ _
  refine Finset.card_bij (fun A _ ↦ swapCols A)
    (fun A hA ↦ by
      rcases Finset.mem_filter.mp hA with ⟨hAM, hPA⟩
      exact Finset.mem_filter.mpr ⟨hswap_mem hAM, (hQP A).mpr hPA⟩)
    (fun A₁ _ A₂ _ heq ↦ by rw [← hinv A₁, ← hinv A₂, heq])
    (fun C hC ↦ by
      rcases Finset.mem_filter.mp hC with ⟨hCM, hQC⟩
      exact ⟨swapCols C, Finset.mem_filter.mpr ⟨hswap_mem hCM, (hPQ C).mpr hQC⟩, hinv C⟩)

/-- Four-quadrant bijection and `O(n^{1/2})` boundary bound relating
`detSupCount 2 n √n` to `4 * #{((a, q), (b, r)) ∈ Ω × Ω : a * r - b * q = n}`. -/
theorem abs_detSupCount_sqrt_sub_four_mul_detPairs_le {p n : ℕ} (hp : p.Prime)
    (hn : n = p ∨ n = p ^ 2) :
    |(detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (((primeThresholdOmega n ×ˢ primeThresholdOmega n).filter fun q ↦
          q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card : ℝ)| ≤
      108 * Real.sqrt (n : ℝ) := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have hn_pos : 0 < n := by omega
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hone_lt_sqrt : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  let M := detSupFinset 2 (n : ℤ) (Real.sqrt (n : ℝ))
  let Ω := primeThresholdOmega n
  let detPairs := (Ω ×ˢ Ω).filter fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)
  let interior : Matrix (Fin 2) (Fin 2) ℤ → Prop := fun A ↦
    A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧
      |(A 1 0 : ℝ)| < Real.sqrt (n : ℝ) ∧ |(A 1 1 : ℝ)| < Real.sqrt (n : ℝ)
  let Qpp := M.filter fun A ↦ interior A ∧ 0 < 1 * A 1 0 ∧ 0 < 1 * A 1 1
  let Qmm := M.filter fun A ↦ interior A ∧ 0 < (-1) * A 1 0 ∧ 0 < (-1) * A 1 1
  let Qmp := M.filter fun A ↦ interior A ∧ 0 < (-1) * A 1 0 ∧ 0 < 1 * A 1 1
  let Qpm := M.filter fun A ↦ interior A ∧ 0 < 1 * A 1 0 ∧ 0 < (-1) * A 1 1
  let Bnd := M.filter fun A ↦ ¬ interior A
  have hQpp_card : Qpp.card = detPairs.card :=
    card_quadrant_eq_detPairs hp hn 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hQmm_card : Qmm.card = detPairs.card :=
    card_quadrant_eq_detPairs hp hn (-1) (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hQmp_card : Qmp.card = detPairs.card :=
    card_quadrant_eq_detPairs hp hn 1 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hQpm_card : Qpm.card = detPairs.card :=
    card_quadrant_eq_detPairs hp hn (-1) 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hM_eq : M.card = 4 * detPairs.card + Bnd.card := by
    have hunion : Qpp ∪ Qmm ∪ Qmp ∪ Qpm ∪ Bnd = M := by
      ext A
      simp only [Qpp, Qmm, Qmp, Qpm, Bnd, interior, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((((⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩) | ⟨hA, _⟩) | ⟨hA, _⟩)) <;> exact hA
      · intro hA
        by_cases hint : A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧
            |(A 1 0 : ℝ)| < Real.sqrt (n : ℝ) ∧ |(A 1 1 : ℝ)| < Real.sqrt (n : ℝ)
        · rcases lt_trichotomy (A 1 0) 0 with hq_neg | hq0 | hq_pos
          · rcases lt_trichotomy (A 1 1) 0 with hr_neg | hr0 | hr_pos
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hA, hint, by omega, by omega⟩)))
            · exact absurd hr0 hint.2.1
            · exact Or.inl (Or.inl (Or.inr ⟨hA, hint, by omega, by omega⟩))
          · exact absurd hq0 hint.1
          · rcases lt_trichotomy (A 1 1) 0 with hr_neg | hr0 | hr_pos
            · exact Or.inl (Or.inr ⟨hA, hint, by omega, by omega⟩)
            · exact absurd hr0 hint.2.1
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hA, hint, by omega, by omega⟩)))
        · exact Or.inr ⟨hA, hint⟩
    have hd1 : Disjoint Qpp Qmm := by
      simp only [Finset.disjoint_left, Qpp, Qmm, Finset.mem_filter]; intro A h1 h2; omega
    have hd2 : Disjoint (Qpp ∪ Qmm) Qmp := by
      simp only [Finset.disjoint_left, Finset.mem_union, Qpp, Qmm, Qmp, Finset.mem_filter]
      intro A h1 h2; rcases h1 with h1 | h1 <;> omega
    have hd3 : Disjoint (Qpp ∪ Qmm ∪ Qmp) Qpm := by
      simp only [Finset.disjoint_left, Finset.mem_union, Qpp, Qmm, Qmp, Qpm, Finset.mem_filter]
      intro A h1 h2; rcases h1 with (h1 | h1) | h1 <;> omega
    have hd4 : Disjoint (Qpp ∪ Qmm ∪ Qmp ∪ Qpm) Bnd := by
      simp only [Finset.disjoint_left, Finset.mem_union, Qpp, Qmm, Qmp, Qpm, Bnd, Finset.mem_filter]
      intro A h1 h2; rcases h1 with ((h1 | h1) | h1) | h1 <;> exact h2.2 h1.2.1
    rw [← hunion, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hQpp_card, hQmm_card, hQmp_card, hQpm_card]
    ring
  let B := ⌊Real.sqrt (n : ℝ)⌋₊
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hcard_I : I.card = 2 * B + 1 := by rw [Int.card_Icc]; omega
  have hmem_I : ∀ {m : ℤ}, |(m : ℝ)| ≤ Real.sqrt (n : ℝ) → m ∈ I := by
    intro m hm
    rw [Finset.mem_Icc]
    have hnat : m.natAbs ≤ B := by
      refine (Nat.le_floor_iff hsqrt_nonneg).mpr ?_; rwa [natAbs_cast_real m]
    omega
  let Bq0 := M.filter fun A ↦ A 1 0 = 0
  let Br0 := M.filter fun A ↦ A 1 1 = 0
  let Bq_eq := M.filter fun A ↦ |(A 1 0 : ℝ)| = Real.sqrt (n : ℝ)
  let Br_eq := M.filter fun A ↦ |(A 1 1 : ℝ)| = Real.sqrt (n : ℝ)
  have hBnd_sub : Bnd ⊆ Bq0 ∪ Br0 ∪ Bq_eq ∪ Br_eq := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAM, hnot⟩
    have hAM_bounds := (mem_detSupFinset_iff_of_nonneg hsqrt_nonneg).mp hAM
    simp only [Finset.mem_union, Bq0, Br0, Bq_eq, Br_eq, Finset.mem_filter]
    by_cases hq0 : A 1 0 = 0
    · exact Or.inl (Or.inl (Or.inl ⟨hAM, hq0⟩))
    · by_cases hr0 : A 1 1 = 0
      · exact Or.inl (Or.inl (Or.inr ⟨hAM, hr0⟩))
      · by_cases hq_eq : |(A 1 0 : ℝ)| = Real.sqrt (n : ℝ)
        · exact Or.inl (Or.inr ⟨hAM, hq_eq⟩)
        · refine Or.inr ⟨hAM, le_antisymm (hAM_bounds.2 1 1) ?_⟩
          by_contra hr_lt
          exact hnot ⟨hq0, hr0, lt_of_le_of_ne (hAM_bounds.2 1 0) hq_eq, not_le.mp hr_lt⟩
  have hBq0_bound : Bq0.card ≤ 6 * (2 * B + 1) := by
    let target := n.divisors ×ˢ (Finset.univ : Finset Bool) ×ˢ I
    have hle : Bq0.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn
        (fun A ↦ ((A 0 0).natAbs, decide (0 ≤ A 0 0), A 0 1)) ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAM, hAq0⟩
        rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg] at hAM
        have hdet : A 0 0 * A 1 1 = (n : ℤ) := by
          have h0 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (n : ℤ) := by
            rw [← hAM.1, Matrix.det_fin_two]
          rw [hAq0] at h0; linarith
        have hdvd_nat : (A 0 0).natAbs ∣ n := by
          simpa using Int.natAbs_dvd_natAbs.mpr (⟨A 1 1, hdet.symm⟩ : A 0 0 ∣ (n : ℤ))
        rw [Finset.mem_coe]
        simp only [target, Finset.mem_product, Nat.mem_divisors, Finset.mem_univ, true_and]
        exact ⟨⟨hdvd_nat, hn_pos.ne'⟩, hmem_I (hAM.2 0 1)⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA₁) with ⟨hA₁M, hA₁q0⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA₂) with ⟨hA₂M, hA₂q0⟩
        rw [mem_detSupFinset_iff_of_nonneg hsqrt_nonneg] at hA₁M hA₂M
        simp only [Prod.mk.injEq, decide_eq_decide] at heq
        have ha_eq : A₁ 0 0 = A₂ 0 0 := by
          by_cases h0 : 0 ≤ A₁ 0 0
          · have h0' : 0 ≤ A₂ 0 0 := heq.2.1.mp h0
            rw [← Int.natAbs_of_nonneg h0, ← Int.natAbs_of_nonneg h0', heq.1]
          · have h0' : ¬ 0 ≤ A₂ 0 0 := fun h ↦ h0 (heq.2.1.mpr h)
            have := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp h0))
            have := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp h0'))
            omega
        have hdet₁ : A₁ 0 0 * A₁ 1 1 = (n : ℤ) := by
          have h0 : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 = (n : ℤ) := by
            rw [← hA₁M.1, Matrix.det_fin_two]
          rw [hA₁q0] at h0; linarith
        have hdet₂ : A₂ 0 0 * A₂ 1 1 = (n : ℤ) := by
          have h0 : A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0 = (n : ℤ) := by
            rw [← hA₂M.1, Matrix.det_fin_two]
          rw [hA₂q0] at h0; linarith
        have ha_ne : A₁ 0 0 ≠ 0 := by intro ha0; rw [ha0, zero_mul] at hdet₁; omega
        have hr_eq : A₁ 1 1 = A₂ 1 1 := by
          rw [← ha_eq] at hdet₂
          rcases mul_eq_zero.mp (by linarith : A₁ 0 0 * (A₁ 1 1 - A₂ 1 1) = 0) with ha0 | hsub
          · exact absurd ha0 ha_ne
          · linarith
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha_eq, heq.2.2, hA₁q0, hA₂q0, hr_eq]
    refine hle.trans ?_
    simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_bool, hcard_I]
    have hdiv3 := card_divisors_le_three_of_prime_or_sq hp hn
    nlinarith
  have hBr0_bound : Br0.card ≤ 6 * (2 * B + 1) := by
    have hBr0_eq : Br0.card = Bq0.card :=
      card_filter_swapCols_eq (fun A ↦ by simp) (fun A ↦ by simp)
    rw [hBr0_eq]; exact hBq0_bound
  have hnatAbs_B : ∀ {q : ℤ}, |(q : ℝ)| = Real.sqrt (n : ℝ) → q.natAbs = B := by
    intro q hq_abs; symm; apply (Nat.floor_eq_iff hsqrt_nonneg).mpr
    rw [natAbs_cast_real q, hq_abs]; exact ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩
  have hB_pos : 1 ≤ B := Nat.le_floor (by exact_mod_cast hone_lt_sqrt.le)
  have hBq_eq_bound : Bq_eq.card ≤ 24 * B + 12 := by
    rcases eq_or_ne Bq_eq ∅ with hemp | hne
    · rw [hemp, Finset.card_empty]; omega
    · let Bpos := M.filter fun A ↦ A 1 0 = (B : ℤ)
      let Bneg := M.filter fun A ↦ A 1 0 = -(B : ℤ)
      have hsub : Bq_eq ⊆ Bpos ∪ Bneg := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAM, hq_abs⟩
        have hna := hnatAbs_B hq_abs
        simp only [Finset.mem_union, Bpos, Bneg, Finset.mem_filter]
        obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (A 1 0)
        · left; have hkB : k = B := by simpa [hk] using hna
          exact ⟨hAM, by rw [hk, hkB]⟩
        · right; have hkB : k = B := by simpa [hk] using hna
          exact ⟨hAM, by rw [hk, hkB]⟩
      obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hq_abs := (Finset.mem_filter.mp hA).2
      have hB_gt_one : 1 < B := by
        have hB_real : (1 : ℝ) < (B : ℝ) := by
          have : ((B : ℕ) : ℝ) = Real.sqrt (n : ℝ) := by
            rw [← hnatAbs_B hq_abs, natAbs_cast_real, hq_abs]
          linarith
        exact_mod_cast hB_real
      have hsq_r : ((A 1 0 : ℝ)) ^ 2 = (n : ℝ) := by
        rw [← sq_abs, hq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hsq_z : A 1 0 * A 1 0 = (n : ℤ) := by
        exact_mod_cast (by simpa [sq] using hsq_r : (A 1 0 : ℝ) * (A 1 0 : ℝ) = (n : ℝ))
      have h1 : (A 1 0).natAbs ^ 2 = n := by
        rw [sq, ← Int.natAbs_mul, hsq_z, Int.natAbs_natCast]
      have hB_sq : (B : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr
        (by rw [← hnatAbs_B hq_abs, ← h1]; exact dvd_pow_self _ (by omega))
      have h1_c := card_boundary_slice_q_eq hp hn (B : ℤ) (by simpa using hB_gt_one) hB_sq
      have h2_c := card_boundary_slice_q_eq hp hn (-(B : ℤ)) (by simpa using hB_gt_one)
        (neg_dvd.mpr hB_sq)
      have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le Bpos Bneg)
      dsimp [Bpos, Bneg, M, B] at htot h1_c h2_c
      omega
  have hBr_eq_card : Br_eq.card = Bq_eq.card :=
    card_filter_swapCols_eq (fun A ↦ by simp) (fun A ↦ by simp)
  have hBnd_bound : Bnd.card ≤ 108 * B := by
    have := Finset.card_le_card hBnd_sub
    have := Finset.card_union_le (Bq0 ∪ Br0 ∪ Bq_eq) Br_eq
    have := Finset.card_union_le (Bq0 ∪ Br0) Bq_eq
    have := Finset.card_union_le Bq0 Br0
    omega
  have hB_real_le : (B : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le hsqrt_nonneg
  have hBnd_real : (Bnd.card : ℝ) ≤ 108 * Real.sqrt (n : ℝ) := by
    have hcast : (Bnd.card : ℝ) ≤ ((108 * B : ℕ) : ℝ) := by exact_mod_cast hBnd_bound
    push_cast at hcast; nlinarith
  have hdiff : (detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) - 4 * (detPairs.card : ℝ) =
      (Bnd.card : ℝ) := by
    rw [detSupCount_eq_card_finset]
    have hcast : (M.card : ℝ) = ((4 * detPairs.card + Bnd.card : ℕ) : ℝ) := by exact_mod_cast hM_eq
    push_cast at hcast; dsimp [M, detPairs, Ω] at hcast ⊢; linarith
  rw [hdiff, abs_of_nonneg (Nat.cast_nonneg Bnd.card)]
  exact hBnd_real

/-- Boundary-reduced asymptotic identity relating `detSupCount 2 n √n` to
`4 * (|Ω| - n)` up to `108 * √n`. -/
theorem abs_detSupCount_sqrt_sub_four_mul_card_sub_le {p n : ℕ} (hp : p.Prime)
    (hn : n = p ∨ n = p ^ 2) :
    |(detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (((primeThresholdOmega n).card : ℝ) - (n : ℝ))| ≤
      108 * Real.sqrt (n : ℝ) := by
  have hcast : ((n : ℤ) : ℝ) =
      (((primeThresholdOmega n).card : ℤ) : ℝ) -
        ((((primeThresholdOmega n ×ˢ primeThresholdOmega n).filter fun q ↦
          q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card : ℤ) : ℝ) := by
    exact_mod_cast card_primeThresholdOmega_sub_detPairs hp hn
  push_cast at hcast
  have hrew :
      (detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (((primeThresholdOmega n).card : ℝ) - (n : ℝ)) =
      (detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (((primeThresholdOmega n ×ˢ primeThresholdOmega n).filter fun q ↦
          q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card : ℝ) := by linarith
  rw [hrew]
  exact abs_detSupCount_sqrt_sub_four_mul_detPairs_le hp hn

end QuadrantReduction

/-! ### Asymptotic Evaluation of `|Ω|` -/

section OmegaAsymptotic

/-- Exact decomposition of `(primeThresholdOmega n).card` into symmetric coprime interval counts
`coprimeIccCount q √n` over `1 ≤ q < √n`. -/
theorem card_primeThresholdOmega_eq_sum_coprimeIccCount {n : ℕ} (hn : 1 ≤ n) :
    ((primeThresholdOmega n).card : ℝ) =
      ∑ q ∈ Finset.Icc 1 (⌈Real.sqrt (n : ℝ)⌉₊ - 1),
        (coprimeIccCount q (Real.sqrt (n : ℝ)) : ℝ) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hceil_pos : 1 ≤ ⌈Real.sqrt (n : ℝ)⌉₊ :=
    Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let Q : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊ - 1
  have hnat : (primeThresholdOmega n).card =
      ∑ q ∈ Finset.Icc 1 Q, coprimeIccCount q (Real.sqrt (n : ℝ)) := by
    have hunion :
        primeThresholdOmega n =
          (Finset.Icc 1 Q).biUnion fun q ↦
            (coprimeIccFinset q (Real.sqrt (n : ℝ))).map
              ⟨fun a ↦ (a, (q : ℤ)), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨a, qz⟩
      simp only [mem_primeThresholdOmega, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
      constructor
      · rintro ⟨ha, hq_pos, hq_lt, hgcd⟩
        lift qz to ℕ using hq_pos.le with q
        push_cast at hq_lt
        have hqQ : q ≤ Q := by
          by_contra hgt
          have hbad : Real.sqrt (n : ℝ) ≤ (q : ℝ) := Nat.ceil_le.mp (by dsimp [Q] at hgt; omega)
          linarith
        refine ⟨q, ⟨by exact_mod_cast hq_pos, hqQ⟩, a, ?_, rfl⟩
        rw [mem_coprimeIccFinset_of_nonneg hsqrt_nonneg]; exact ⟨ha, hgcd⟩
      · rintro ⟨q, ⟨hq1, hqQ⟩, a', ha_mem, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rw [mem_coprimeIccFinset_of_nonneg hsqrt_nonneg] at ha_mem
        have hq_lt_sqrt : (q : ℝ) < Real.sqrt (n : ℝ) := by
          by_contra hge; push Not at hge
          have hceil_le : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ q := Nat.ceil_le.mpr hge
          dsimp [Q] at hqQ; omega
        exact ⟨ha_mem.1, Nat.cast_pos.mpr hq1, hq_lt_sqrt, ha_mem.2⟩
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.card_map, coprimeIccCount_def]
    · intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, _, h2⟩
      exact hne (by exact_mod_cast (Prod.mk.inj h2).2.symm)
  exact_mod_cast hnat

private lemma one_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) : 1 ≤ 2 * Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) ^ 2 := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9, (by nlinarith : (4 : ℝ) ≤ (n : ℝ) ^ 2)]
  have hlog : 1 ≤ Real.log ((n : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Explicit asymptotic evaluation of `|Ω|` for every `n ≥ 2`:
`|(primeThresholdOmega n).card - (12 / π ^ 2) * n| ≤ 16 * √n * log n`. -/
theorem abs_card_primeThresholdOmega_sub_le {n : ℕ} (hn : 2 ≤ n) :
    |((primeThresholdOmega n).card : ℝ) - 12 / Real.pi ^ 2 * (n : ℝ)| ≤
      16 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  have hceil_ge_two : 2 ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := by
    by_contra hlt
    have hbad : Real.sqrt (n : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
    push_cast at hbad; linarith
  let Q : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊ - 1
  have hQ1 : 1 ≤ Q := by dsimp [Q]; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hQ_lt_sqrt : (Q : ℝ) < Real.sqrt (n : ℝ) := by
    by_contra hge; push Not at hge
    have hceil_le : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ Q := Nat.ceil_le.mpr hge
    dsimp [Q] at hceil_le; omega
  have hsqrt_le_Q_add_one : Real.sqrt (n : ℝ) ≤ (Q : ℝ) + 1 := by
    have hceil_le : Real.sqrt (n : ℝ) ≤ (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) = (Q : ℝ) + 1 := by
      have : (⌈Real.sqrt (n : ℝ)⌉₊ : ℤ) = (Q : ℤ) + 1 := by dsimp [Q]; omega
      exact_mod_cast this
    linarith
  have hlog_Q_nonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
  have hlog_Q_le : Real.log (Q : ℝ) ≤ Real.log (Real.sqrt (n : ℝ)) :=
    Real.log_le_log hQ_pos hQ_lt_sqrt.le
  have hstep1 :
      |((primeThresholdOmega n).card : ℝ) - 2 * Real.sqrt (n : ℝ) * totientRatioSum Q| ≤
        (Q : ℝ) * (1 + Real.log (Q : ℝ)) := by
    rw [card_primeThresholdOmega_eq_sum_coprimeIccCount hn1, totientRatioSum_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (sum_Icc_two_pow_card_primeFactors_le hQ1)
    convert abs_coprimeIccCount_sub_le (Finset.mem_Icc.mp hq).1 hsqrt_nonneg using 2
    ring
  have h6_nonneg : 0 ≤ 6 / Real.pi ^ 2 := by positivity [Real.pi_pos]
  have h6_le_one : 6 / Real.pi ^ 2 ≤ 1 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact (div_le_one (by positivity [Real.pi_pos])).mpr (by nlinarith)
  have hstep2 :
      |2 * Real.sqrt (n : ℝ) * totientRatioSum Q - 12 / Real.pi ^ 2 * (n : ℝ)| ≤
        2 * Real.sqrt (n : ℝ) * (3 + Real.log (Real.sqrt (n : ℝ))) := by
    have hmain_id : 12 / Real.pi ^ 2 * (n : ℝ) =
        2 * Real.sqrt (n : ℝ) * (6 / Real.pi ^ 2 * Real.sqrt (n : ℝ)) := by
      calc 12 / Real.pi ^ 2 * (n : ℝ)
          = 12 / Real.pi ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ = 2 * Real.sqrt (n : ℝ) * (6 / Real.pi ^ 2 * Real.sqrt (n : ℝ)) := by ring
    rw [hmain_id, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htot := abs_totientRatioSum_sub_le hQ1
    have hinterp : |6 / Real.pi ^ 2 * (Q : ℝ) - 6 / Real.pi ^ 2 * Real.sqrt (n : ℝ)| ≤ 1 := by
      rw [show 6 / Real.pi ^ 2 * (Q : ℝ) - 6 / Real.pi ^ 2 * Real.sqrt (n : ℝ) =
          -(6 / Real.pi ^ 2 * (Real.sqrt (n : ℝ) - (Q : ℝ))) by ring,
        abs_neg, abs_mul, abs_of_nonneg h6_nonneg, abs_of_nonneg (by linarith)]
      nlinarith
    rw [show totientRatioSum Q - 6 / Real.pi ^ 2 * Real.sqrt (n : ℝ) =
        (totientRatioSum Q - 6 / Real.pi ^ 2 * (Q : ℝ)) +
          (6 / Real.pi ^ 2 * (Q : ℝ) - 6 / Real.pi ^ 2 * Real.sqrt (n : ℝ)) by ring]
    linarith [abs_add_le (totientRatioSum Q - 6 / Real.pi ^ 2 * (Q : ℝ))
      (6 / Real.pi ^ 2 * (Q : ℝ) - 6 / Real.pi ^ 2 * Real.sqrt (n : ℝ))]
  have hQ_term_le : (Q : ℝ) * (1 + Real.log (Q : ℝ)) ≤
      Real.sqrt (n : ℝ) * (1 + Real.log (Real.sqrt (n : ℝ))) :=
    mul_le_mul hQ_lt_sqrt.le (by linarith) (by linarith) hsqrt_nonneg
  have hsplit_all :
      ((primeThresholdOmega n).card : ℝ) - 12 / Real.pi ^ 2 * (n : ℝ) =
        (((primeThresholdOmega n).card : ℝ) - 2 * Real.sqrt (n : ℝ) * totientRatioSum Q) +
          (2 * Real.sqrt (n : ℝ) * totientRatioSum Q - 12 / Real.pi ^ 2 * (n : ℝ)) := by ring
  have hcomb :
      |((primeThresholdOmega n).card : ℝ) - 12 / Real.pi ^ 2 * (n : ℝ)| ≤
        Real.sqrt (n : ℝ) * (7 + 3 * Real.log (Real.sqrt (n : ℝ))) := by
    rw [hsplit_all]
    linarith [abs_add_le
      (((primeThresholdOmega n).card : ℝ) - 2 * Real.sqrt (n : ℝ) * totientRatioSum Q)
      (2 * Real.sqrt (n : ℝ) * totientRatioSum Q - 12 / Real.pi ^ 2 * (n : ℝ))]
  have hinner : 7 + 3 * Real.log (Real.sqrt (n : ℝ)) ≤ 16 * Real.log (n : ℝ) := by
    rw [Real.log_sqrt (Nat.cast_nonneg n)]; linarith [one_le_two_mul_log hn]
  exact hcomb.trans ((mul_le_mul_of_nonneg_left hinner hsqrt_nonneg).trans_eq (by ring))

end OmegaAsymptotic

/-! ### Theorem 2 and Leading-Constant Separation -/

section MainThresholdTheorem

/-- Unified prime and prime-square threshold estimate at `X = n^{1/2}`: for any prime `p` and
`n ∈ {p, p^2}`,
`|S_{2, ‖·‖_∞}(n, √n) - 4 (12 / π^2 - 1) n| ≤ 280 * n^{1/2} * log n`. -/
theorem abs_detSupCount_sqrt_sub_main_le {p n : ℕ} (hp : p.Prime)
    (hn : n = p ∨ n = p ^ 2) :
    |(detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (12 / Real.pi ^ 2 - 1) * (n : ℝ)| ≤
      280 * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have h1 := abs_detSupCount_sqrt_sub_four_mul_card_sub_le hp hn
  have h2 := abs_card_primeThresholdOmega_sub_le hn2
  have hsplit :
      (detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (12 / Real.pi ^ 2 - 1) * (n : ℝ) =
      ((detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
        4 * (((primeThresholdOmega n).card : ℝ) - (n : ℝ))) +
      4 * (((primeThresholdOmega n).card : ℝ) - 12 / Real.pi ^ 2 * (n : ℝ)) := by ring
  have h108 : 108 * Real.sqrt (n : ℝ) ≤ 216 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), one_le_two_mul_log hn2]
  have habs4 : |4 * (((primeThresholdOmega n).card : ℝ) - 12 / Real.pi ^ 2 * (n : ℝ))| ≤
      64 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [← Real.sqrt_eq_rpow, hsplit]
  linarith [abs_add_le
    ((detSupCount 2 (n : ℤ) (Real.sqrt (n : ℝ)) : ℝ) -
      4 * (((primeThresholdOmega n).card : ℝ) - (n : ℝ)))
    (4 * (((primeThresholdOmega n).card : ℝ) - 12 / Real.pi ^ 2 * (n : ℝ)))]

/-- **Theorem 2 (`\label{thm.Main1}`, prime case, explicit uniform form)**: for every prime `p`,
`|S_{2, ‖·‖_∞}(p, p^{1/2}) - 4 (12 / π^2 - 1) p| ≤ 280 * p^{1/2} * log p`. -/
theorem abs_detSupCount_prime_sqrt_sub_le {p : ℕ} (hp : p.Prime) :
    |(detSupCount 2 (p : ℤ) (Real.sqrt (p : ℝ)) : ℝ) -
        4 * (12 / Real.pi ^ 2 - 1) * (p : ℝ)| ≤
      280 * (p : ℝ) ^ ((1 : ℝ) / 2) * Real.log (p : ℝ) :=
  abs_detSupCount_sqrt_sub_main_le hp (Or.inl rfl)

/-- **Theorem 2 (`\label{thm.Main1}`, prime-square case, explicit uniform form)**: for every prime
`p`, `|S_{2, ‖·‖_∞}(p^2, p) - 4 (12 / π^2 - 1) p^2| ≤ 560 * p * log p`. -/
theorem abs_detSupCount_prime_sq_sub_le {p : ℕ} (hp : p.Prime) :
    |(detSupCount 2 ((p ^ 2 : ℕ) : ℤ) (p : ℝ) : ℝ) -
        4 * (12 / Real.pi ^ 2 - 1) * (p : ℝ) ^ 2| ≤
      560 * (p : ℝ) * Real.log (p : ℝ) := by
  have h := abs_detSupCount_sqrt_sub_main_le hp (Or.inr rfl)
  have hsqrt_sq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
  have hrpow_sq : ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (p : ℝ) := by
    rw [← Real.sqrt_eq_rpow, hsqrt_sq]
  have hlog_sq : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  rw [hsqrt_sq, hrpow_sq, hlog_sq] at h
  push_cast at h ⊢
  linarith

/-- **Theorem 2 (`\label{thm.Main1}`, prime case, `IsBigO` form)**:
`S_{2, ‖·‖_∞}(p, p^{1/2}) = 4 (12 / π^2 - 1) p + O(p^{1/2} log p)` over primes `p`. -/
theorem detSupCount_prime_sqrt_isBigO :
    (fun p : {p : ℕ // p.Prime} ↦
        (detSupCount 2 (p.1 : ℤ) (Real.sqrt (p.1 : ℝ)) : ℝ) -
          4 * (12 / Real.pi ^ 2 - 1) * (p.1 : ℝ)) =O[⊤]
      fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ ((1 : ℝ) / 2) * Real.log (p.1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 280 (Filter.Eventually.of_forall fun p ↦ ?_)
  have hp2 : 2 ≤ p.1 := p.2.two_le
  have hlog : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hlog),
    ← mul_assoc]
  exact abs_detSupCount_prime_sqrt_sub_le p.2

/-- **Theorem 2 (`\label{thm.Main1}`, prime-square case, `IsBigO` form)**:
`S_{2, ‖·‖_∞}(p^2, p) = 4 (12 / π^2 - 1) p^2 + O(p log p)` over primes `p`. -/
theorem detSupCount_prime_sq_isBigO :
    (fun p : {p : ℕ // p.Prime} ↦
        (detSupCount 2 ((p.1 ^ 2 : ℕ) : ℤ) (p.1 : ℝ) : ℝ) -
          4 * (12 / Real.pi ^ 2 - 1) * (p.1 : ℝ) ^ 2) =O[⊤]
      fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) * Real.log (p.1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 560 (Filter.Eventually.of_forall fun p ↦ ?_)
  have hp2 : 2 ≤ p.1 := p.2.two_le
  have hlog : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p.1) hlog), ← mul_assoc]
  exact abs_detSupCount_prime_sq_sub_le p.2

/-- The threshold leading coefficient `4 (12 / π^2 - 1)` is strictly positive. -/
theorem zero_lt_primeThreshold_coeff : 0 < 4 * (12 / Real.pi ^ 2 - 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2]
  have hdiv : 1 < 12 / Real.pi ^ 2 := (one_lt_div (by positivity)).mpr hsq
  linarith

/-- The threshold leading coefficient `4 (12 / π^2 - 1)` is strictly smaller than the
uniform-regime leading coefficient `96 / π^2`. -/
theorem primeThreshold_coeff_lt_uniform_coeff :
    4 * (12 / Real.pi ^ 2 - 1) < 96 / Real.pi ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 48 / Real.pi ^ 2 := by positivity
  linarith [show 96 / Real.pi ^ 2 - 4 * (12 / Real.pi ^ 2 - 1) = 48 / Real.pi ^ 2 + 4 by ring]

/-- Sharpness of the `X = n^{1/2 + δ}` exponent threshold: the leading coefficient
`4 (12 / π^2 - 1)` at `X = n^{1/2}` differs from `96 / π^2`. -/
theorem primeThreshold_coeff_ne_uniform_coeff :
    4 * (12 / Real.pi ^ 2 - 1) ≠ 96 / Real.pi ^ 2 :=
  primeThreshold_coeff_lt_uniform_coeff.ne

end MainThresholdTheorem

end Papers.arxiv_2509_16890
