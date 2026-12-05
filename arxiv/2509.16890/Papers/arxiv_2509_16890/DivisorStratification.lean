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

public import Papers.arxiv_2509_16890.ArithmeticSums
public import Papers.arxiv_2509_16890.Defs

/-!
# Divisor Stratification and Congruence Fiber Decomposition

This module formalizes the divisor stratification of `detLeqCount` and the congruence fiber
decomposition of `detDivisorCount` from Section 2 of Dhanda, Haynes, and Prasala
(`arXiv:2509.16890`).

## Main declarations

* `detDivisorFinset`, `detDivisorFinset_def`, `mem_detDivisorFinset`, `detDivisorCount`,
  `detDivisorCount_def`, `detDivisorCount_eq_card`, `card_detDivisorFinset`: finite set and count
  `S_d` of integer 4-tuples `(a, b, q, r)` with `|a|, |b|, |q| ≤ X`, `|r| ≤ |q|`, `Int.gcd q n = d`,
  and `a * r - b * q = n`.
* `detLeqCount_eq_sum_divisors`: divisor stratification
  `detLeqCount (n : ℤ) X = ∑ d ∈ n.divisors, detDivisorCount n X d` for `0 < n`.
* `qdFinset`, `qdFinset_def`, `mem_qdFinset`, `aeFinset`, `aeFinset_def`, `mem_aeFinset`,
  `innerMainFinset`, `innerMainFinset_def`, `mem_innerMainFinset`, `innerTruncFinset`,
  `innerTruncFinset_def`, `mem_innerTruncFinset`, `innerErrFinset`, `innerErrFinset_def`,
  `mem_innerErrFinset`: congruence fiber finsets for `q_d`, `a_e`, and `r_{d/e}`.
* `card_innerTruncFinset_add_card_innerErrFinset`, `detDivisorCount_eq_sum_innerTrunc`: exact
  decomposition of `detDivisorCount n X d` into truncated congruence fibers.
* `card_innerMainFinset_eq_two_mul_add_one`, `card_innerMainFinset_eq_two_mul`: exact cardinalities
  `2 * e + 1` (for `|q_d| = 1`) and `2 * e` (for `|q_d| ≥ 2`) of `innerMainFinset`.

## Source correspondence

* `DetsV1.5.tex`:
  * `\label{eqn.S_dSum0}` (lines 137–148): `detDivisorFinset`, `detDivisorCount`,
    `detLeqCount_eq_sum_divisors`.
  * `\label{eqn.S_dSum2}` and `\label{eqn.S_dSum3}` (lines 149–184): `qdFinset`, `aeFinset`,
    `innerMainFinset`, `innerTruncFinset`, `innerErrFinset`, `detDivisorCount_eq_sum_innerTrunc`,
    `card_innerMainFinset_eq_two_mul_add_one`, `card_innerMainFinset_eq_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

/-! ### Divisor stratification of `S_leq(n, X)` -/

section DivisorStratification

/-- Finite set `S_d` of integer 4-tuples `(a, b, q, r)` satisfying `|a|, |b|, |q| ≤ X`,
`|r| ≤ |q|`, `Int.gcd q n = d`, and `a * r - b * q = n`. -/
def detDivisorFinset (n : ℕ) (X : ℕ) (d : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (detLeqFinset (n : ℤ) X).filter fun p ↦ Int.gcd p.2.2.1 (n : ℤ) = d

/-- Definitional expansion of `detDivisorFinset`. -/
theorem detDivisorFinset_def (n : ℕ) (X : ℕ) (d : ℕ) :
    detDivisorFinset n X d =
      (detLeqFinset (n : ℤ) X).filter fun p ↦ Int.gcd p.2.2.1 (n : ℤ) = d :=
  rfl

@[simp, grind =]
theorem mem_detDivisorFinset {n : ℕ} {X : ℕ} {d : ℕ} {p : ℤ × ℤ × ℤ × ℤ} :
    p ∈ detDivisorFinset n X d ↔
      |p.1| ≤ (X : ℤ) ∧ |p.2.1| ≤ (X : ℤ) ∧ |p.2.2.1| ≤ (X : ℤ) ∧
        |p.2.2.2| ≤ |p.2.2.1| ∧ Int.gcd p.2.2.1 (n : ℤ) = d ∧
        p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = (n : ℤ) := by
  simp only [detDivisorFinset_def, Finset.mem_filter, mem_detLeqFinset]
  tauto

/-- Number `S_d` of integer 4-tuples `(a, b, q, r)` satisfying `|a|, |b|, |q| ≤ X`,
`|r| ≤ |q|`, `Int.gcd q n = d`, and `a * r - b * q = n`. -/
def detDivisorCount (n : ℕ) (X : ℕ) (d : ℕ) : ℕ :=
  (detDivisorFinset n X d).card

/-- Definitional expansion of `detDivisorCount`. -/
theorem detDivisorCount_def (n : ℕ) (X : ℕ) (d : ℕ) :
    detDivisorCount n X d = (detDivisorFinset n X d).card :=
  rfl

/-- `detDivisorCount n X d` equals the cardinality of `detDivisorFinset n X d`. -/
theorem detDivisorCount_eq_card (n : ℕ) (X : ℕ) (d : ℕ) :
    detDivisorCount n X d = (detDivisorFinset n X d).card :=
  rfl

@[simp, grind =]
theorem card_detDivisorFinset (n : ℕ) (X : ℕ) (d : ℕ) :
    (detDivisorFinset n X d).card = detDivisorCount n X d :=
  rfl

/-- Divisor stratification of `S_{\mathrm{leq}}(n, X)`: for every `n > 0` and `X : ℕ`,
`detLeqCount (n : ℤ) X = ∑ d ∈ n.divisors, detDivisorCount n X d`. -/
theorem detLeqCount_eq_sum_divisors {n : ℕ} (hn : 0 < n) (X : ℕ) :
    detLeqCount (n : ℤ) X = ∑ d ∈ n.divisors, detDivisorCount n X d := by
  have hunion : detLeqFinset (n : ℤ) X = n.divisors.biUnion (detDivisorFinset n X) := by
    ext p
    simp only [Finset.mem_biUnion, detDivisorFinset_def, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hp
      refine ⟨Int.gcd p.2.2.1 (n : ℤ), ⟨⟨?_, hn.ne'⟩, hp, rfl⟩⟩
      exact Int.ofNat_dvd.mp (Int.gcd_dvd_right p.2.2.1 (n : ℤ))
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint (detDivisorFinset n X) := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rw [mem_detDivisorFinset] at hp₁ hp₂
    rw [← hp₁.2.2.2.2.1, ← hp₂.2.2.2.2.1]
  rw [detLeqCount_eq_card, hunion, Finset.card_biUnion hdisj]
  rfl

end DivisorStratification

/-! ### Modular inversion and congruence fiber decomposition -/

section ModularDecomposition

private lemma natAbs_le_iff_abs_le (x : ℤ) (m : ℕ) : x.natAbs ≤ m ↔ |x| ≤ (m : ℤ) := by
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩ <;> simp

/-- Reduced quotient values `q_d ∈ [-X / d, X / d] \ {0}` coprime to `n / d`. -/
def qdFinset (n X d : ℕ) : Finset ℤ :=
  (Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ)).filter fun q_d ↦
    q_d ≠ 0 ∧ Int.gcd q_d ((n / d : ℕ) : ℤ) = 1

/-- Definitional expansion of `qdFinset`. -/
theorem qdFinset_def (n X d : ℕ) :
    qdFinset n X d =
      (Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ)).filter fun q_d ↦
        q_d ≠ 0 ∧ Int.gcd q_d ((n / d : ℕ) : ℤ) = 1 :=
  rfl

@[simp, grind =]
theorem mem_qdFinset {n X d : ℕ} {q_d : ℤ} :
    q_d ∈ qdFinset n X d ↔
      |q_d| ≤ ((X / d : ℕ) : ℤ) ∧ q_d ≠ 0 ∧ Int.gcd q_d ((n / d : ℕ) : ℤ) = 1 := by
  simp only [qdFinset_def, Finset.mem_filter, Finset.mem_Icc, ← abs_le]

/-- Reduced coefficients `a_e ∈ [-X / e, X / e]` coprime to `(d / e) * |q_d|`. -/
noncomputable def aeFinset (X d e : ℕ) (q_d : ℤ) : Finset ℤ :=
  coprimeIccFinset ((d / e) * q_d.natAbs) ((X / e : ℕ) : ℝ)

/-- Definitional expansion of `aeFinset`. -/
theorem aeFinset_def (X d e : ℕ) (q_d : ℤ) :
    aeFinset X d e q_d = coprimeIccFinset ((d / e) * q_d.natAbs) ((X / e : ℕ) : ℝ) :=
  rfl

@[simp, grind =]
theorem mem_aeFinset {X d e : ℕ} {q_d a_e : ℤ} :
    a_e ∈ aeFinset X d e q_d ↔
      |a_e| ≤ ((X / e : ℕ) : ℤ) ∧ Int.gcd a_e (((d / e) * q_d.natAbs : ℕ) : ℤ) = 1 := by
  have hnn : (0 : ℝ) ≤ ((X / e : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [aeFinset_def, mem_coprimeIccFinset_of_nonneg hnn]
  refine and_congr_left fun _ ↦ ?_
  rw [← Int.cast_abs]
  exact Int.cast_le

/-- Congruence fiber `|r_{d/e}| ≤ e * |q_d|` with `q_d ∣ (a_e * r_{d/e} - n / d)`. -/
def innerMainFinset (n d e : ℕ) (q_d a_e : ℤ) : Finset ℤ :=
  (Finset.Icc (-(e : ℤ) * |q_d|) ((e : ℤ) * |q_d|)).filter fun r' ↦
    q_d ∣ (a_e * r' - ((n / d : ℕ) : ℤ))

/-- Definitional expansion of `innerMainFinset`. -/
theorem innerMainFinset_def (n d e : ℕ) (q_d a_e : ℤ) :
    innerMainFinset n d e q_d a_e =
      (Finset.Icc (-(e : ℤ) * |q_d|) ((e : ℤ) * |q_d|)).filter fun r' ↦
        q_d ∣ (a_e * r' - ((n / d : ℕ) : ℤ)) :=
  rfl

@[simp, grind =]
theorem mem_innerMainFinset {n d e : ℕ} {q_d a_e r' : ℤ} :
    r' ∈ innerMainFinset n d e q_d a_e ↔
      |r'| ≤ (e : ℤ) * |q_d| ∧ q_d ∣ (a_e * r' - ((n / d : ℕ) : ℤ)) := by
  simp only [innerMainFinset_def, Finset.mem_filter, Finset.mem_Icc, ← abs_le, neg_mul]

/-- Truncated congruence fiber imposing `|(a_e * r_{d/e} - n / d) / q_d| ≤ X`. -/
def innerTruncFinset (n X d e : ℕ) (q_d a_e : ℤ) : Finset ℤ :=
  (innerMainFinset n d e q_d a_e).filter fun r' ↦
    |(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ)

/-- Definitional expansion of `innerTruncFinset`. -/
theorem innerTruncFinset_def (n X d e : ℕ) (q_d a_e : ℤ) :
    innerTruncFinset n X d e q_d a_e =
      (innerMainFinset n d e q_d a_e).filter fun r' ↦
        |(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ) :=
  rfl

@[simp, grind =]
theorem mem_innerTruncFinset {n X d e : ℕ} {q_d a_e r' : ℤ} :
    r' ∈ innerTruncFinset n X d e q_d a_e ↔
      r' ∈ innerMainFinset n d e q_d a_e ∧
        |(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ) := by
  simp only [innerTruncFinset_def, Finset.mem_filter]

/-- Truncation complement fiber where `|(a_e * r_{d/e} - n / d) / q_d| > X`. -/
def innerErrFinset (n X d e : ℕ) (q_d a_e : ℤ) : Finset ℤ :=
  (innerMainFinset n d e q_d a_e).filter fun r' ↦
    ¬ (|(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ))

/-- Definitional expansion of `innerErrFinset`. -/
theorem innerErrFinset_def (n X d e : ℕ) (q_d a_e : ℤ) :
    innerErrFinset n X d e q_d a_e =
      (innerMainFinset n d e q_d a_e).filter fun r' ↦
        ¬ (|(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ)) :=
  rfl

@[simp, grind =]
theorem mem_innerErrFinset {n X d e : ℕ} {q_d a_e r' : ℤ} :
    r' ∈ innerErrFinset n X d e q_d a_e ↔
      r' ∈ innerMainFinset n d e q_d a_e ∧
        ¬ (|(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ)) := by
  simp only [innerErrFinset_def, Finset.mem_filter]

/-- Partition of `innerMainFinset` into `innerTruncFinset` and `innerErrFinset`. -/
theorem card_innerTruncFinset_add_card_innerErrFinset (n X d e : ℕ) (q_d a_e : ℤ) :
    (innerTruncFinset n X d e q_d a_e).card + (innerErrFinset n X d e q_d a_e).card =
      (innerMainFinset n d e q_d a_e).card := by
  simpa [innerTruncFinset_def, innerErrFinset_def] using
    Finset.card_filter_add_card_filter_not
      (fun r' ↦ |(a_e * r' - ((n / d : ℕ) : ℤ)) / q_d| ≤ (X : ℤ))
      (s := innerMainFinset n d e q_d a_e)

private noncomputable def divisorTripleFinset (n X d : ℕ) :
    Finset (Σ _e : ℕ, Σ _q_d : ℤ, Σ _a_e : ℤ, ℤ) :=
  d.divisors.sigma fun e ↦
    (qdFinset n X d).sigma fun q_d ↦
      (aeFinset X d e q_d).sigma fun a_e ↦
        innerTruncFinset n X d e q_d a_e

private lemma int_gcd_mul_left_natCast (c : ℕ) (x y : ℤ) :
    Int.gcd ((c : ℤ) * x) ((c : ℤ) * y) = c * Int.gcd x y := by
  simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

private lemma int_gcd_natCast_mul_eq (c : ℕ) (a q : ℤ) :
    Int.gcd a (((c * q.natAbs : ℕ) : ℤ)) = Int.gcd a ((c : ℤ) * q) := by
  simp only [Int.gcd, Int.natAbs_natCast, Int.natAbs_mul]

/-- Exact bijection expressing `detDivisorCount n X d` as the sum of truncated congruence
fibers over `e ∣ d`, `q_d ∈ qdFinset n X d`, and `a_e ∈ aeFinset X d e q_d`. -/
theorem detDivisorCount_eq_sum_innerTrunc (X : ℕ) {n d : ℕ} (hd : d ∈ n.divisors) :
    detDivisorCount n X d =
      ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
        (innerTruncFinset n X d e q_d a_e).card := by
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hnd_eq : (d : ℤ) * ((n / d : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd_dvd
  have hcard_sigma : (divisorTripleFinset n X d).card =
      ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
        (innerTruncFinset n X d e q_d a_e).card := by
    simp only [divisorTripleFinset, Finset.card_sigma]
  rw [detDivisorCount_eq_card, ← hcard_sigma]
  symm
  refine Finset.card_bij
    (fun s _ ↦ ((s.1 : ℤ) * s.2.2.1,
      (s.2.2.1 * s.2.2.2 - ((n / d : ℕ) : ℤ)) / s.2.1,
      (d : ℤ) * s.2.1, ((d / s.1 : ℕ) : ℤ) * s.2.2.2)) ?_ ?_ ?_
  · intro s hs
    simp only [divisorTripleFinset, Finset.mem_sigma] at hs
    rcases hs with ⟨he, hqd, hae, hr'⟩
    have he_dvd : s.1 ∣ d := Nat.dvd_of_mem_divisors he
    have he_d'_eq : (s.1 : ℤ) * ((d / s.1 : ℕ) : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' he_dvd
    rw [mem_qdFinset] at hqd
    rw [mem_aeFinset] at hae
    rw [mem_innerTruncFinset, mem_innerMainFinset] at hr'
    rw [mem_detDivisorFinset]
    refine ⟨?_, hr'.2, ?_, ?_, ?_, ?_⟩
    · refine (natAbs_le_iff_abs_le _ _).mp ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hae_nat : s.2.2.1.natAbs ≤ X / s.1 := (natAbs_le_iff_abs_le _ _).mpr hae.1
      calc s.1 * s.2.2.1.natAbs ≤ s.1 * (X / s.1) := Nat.mul_le_mul_left _ hae_nat
        _ ≤ X := Nat.mul_div_le X s.1
    · refine (natAbs_le_iff_abs_le _ _).mp ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hqd_nat : s.2.1.natAbs ≤ X / d := (natAbs_le_iff_abs_le _ _).mpr hqd.1
      calc d * s.2.1.natAbs ≤ d * (X / d) := Nat.mul_le_mul_left _ hqd_nat
        _ ≤ X := Nat.mul_div_le X d
    · have hr_nat : (((d / s.1 : ℕ) : ℤ) * s.2.2.2).natAbs ≤ ((d : ℤ) * s.2.1).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        have hr'_nat : s.2.2.2.natAbs ≤ s.1 * s.2.1.natAbs := by
          have h1 : |s.2.2.2| ≤ (s.1 : ℤ) * (s.2.1.natAbs : ℤ) := by
            rw [← Int.abs_eq_natAbs]
            exact hr'.1.1
          exact (natAbs_le_iff_abs_le _ _).mpr (by exact_mod_cast h1)
        calc (d / s.1) * s.2.2.2.natAbs ≤ (d / s.1) * (s.1 * s.2.1.natAbs) :=
              Nat.mul_le_mul_left _ hr'_nat
          _ = ((d / s.1) * s.1) * s.2.1.natAbs := by ring
          _ = d * s.2.1.natAbs := by rw [Nat.div_mul_cancel he_dvd]
      have h1 := (natAbs_le_iff_abs_le (((d / s.1 : ℕ) : ℤ) * s.2.2.2)
        ((d : ℤ) * s.2.1).natAbs).mp hr_nat
      rwa [← Int.abs_eq_natAbs] at h1
    · rw [← hnd_eq, int_gcd_mul_left_natCast, hqd.2.2, mul_one]
    · have hdiv_cancel : ((s.2.2.1 * s.2.2.2 - ((n / d : ℕ) : ℤ)) / s.2.1) * s.2.1 =
          s.2.2.1 * s.2.2.2 - ((n / d : ℕ) : ℤ) := Int.ediv_mul_cancel hr'.1.2
      calc ((s.1 : ℤ) * s.2.2.1) * (((d / s.1 : ℕ) : ℤ) * s.2.2.2) -
            ((s.2.2.1 * s.2.2.2 - ((n / d : ℕ) : ℤ)) / s.2.1) * ((d : ℤ) * s.2.1)
          = ((s.1 : ℤ) * ((d / s.1 : ℕ) : ℤ)) * (s.2.2.1 * s.2.2.2) -
              (d : ℤ) * (((s.2.2.1 * s.2.2.2 - ((n / d : ℕ) : ℤ)) / s.2.1) * s.2.1) := by ring
        _ = (d : ℤ) * (s.2.2.1 * s.2.2.2) -
              (d : ℤ) * (s.2.2.1 * s.2.2.2 - ((n / d : ℕ) : ℤ)) := by
            rw [he_d'_eq, hdiv_cancel]
        _ = (d : ℤ) * ((n / d : ℕ) : ℤ) := by ring
        _ = (n : ℤ) := hnd_eq
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [divisorTripleFinset, Finset.mem_sigma] at hs₁ hs₂
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨ha_eq, _, hq_eq, hr_eq⟩
    have hqd_eq : s₁.2.1 = s₂.2.1 := Int.eq_of_mul_eq_mul_left hd_ne hq_eq
    have he₁_dvd : s₁.1 ∣ d := Nat.dvd_of_mem_divisors hs₁.1
    have he₂_dvd : s₂.1 ∣ d := Nat.dvd_of_mem_divisors hs₂.1
    have hae₁ := (mem_aeFinset.mp hs₁.2.2.1).2
    have hae₂ := (mem_aeFinset.mp hs₂.2.2.1).2
    rw [int_gcd_natCast_mul_eq] at hae₁ hae₂
    have he₁_gcd : Int.gcd ((s₁.1 : ℤ) * s₁.2.2.1) ((d : ℤ) * s₁.2.1) = s₁.1 := by
      have hd₁ : (d : ℤ) * s₁.2.1 = (s₁.1 : ℤ) * (((d / s₁.1 : ℕ) : ℤ) * s₁.2.1) := by
        have hmul_d : (s₁.1 : ℤ) * ((d / s₁.1 : ℕ) : ℤ) = (d : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' he₁_dvd
        rw [← hmul_d]
        ring
      rw [hd₁, int_gcd_mul_left_natCast, hae₁, mul_one]
    have he₂_gcd : Int.gcd ((s₂.1 : ℤ) * s₂.2.2.1) ((d : ℤ) * s₂.2.1) = s₂.1 := by
      have hd₂ : (d : ℤ) * s₂.2.1 = (s₂.1 : ℤ) * (((d / s₂.1 : ℕ) : ℤ) * s₂.2.1) := by
        have hmul_d : (s₂.1 : ℤ) * ((d / s₂.1 : ℕ) : ℤ) = (d : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' he₂_dvd
        rw [← hmul_d]
        ring
      rw [hd₂, int_gcd_mul_left_natCast, hae₂, mul_one]
    have he_eq : s₁.1 = s₂.1 := by
      rw [← he₁_gcd, ha_eq, hq_eq, he₂_gcd]
    have he₁_ne : (s₁.1 : ℤ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hs₁.1
      omega
    have hae_eq : s₁.2.2.1 = s₂.2.2.1 := by
      rw [← he_eq] at ha_eq
      exact Int.eq_of_mul_eq_mul_left he₁_ne ha_eq
    have hd'_ne : ((d / s₁.1 : ℕ) : ℤ) ≠ 0 := by
      have : 0 < d / s₁.1 := Nat.div_pos (Nat.divisor_le hs₁.1) (Nat.pos_of_mem_divisors hs₁.1)
      omega
    have hr'_eq : s₁.2.2.2 = s₂.2.2.2 := by
      rw [← he_eq] at hr_eq
      exact Int.eq_of_mul_eq_mul_left hd'_ne hr_eq
    rcases s₁ with ⟨e₁, qd₁, ae₁, r₁⟩
    rcases s₂ with ⟨e₂, qd₂, ae₂, r₂⟩
    dsimp only at he_eq hqd_eq hae_eq hr'_eq
    subst he_eq hqd_eq hae_eq hr'_eq
    rfl
  · intro p hp
    rw [mem_detDivisorFinset] at hp
    rcases hp with ⟨haX, hbX, hqX, hrq, hgcd_qn, hdet⟩
    have hq_ne : p.2.2.1 ≠ 0 := by
      intro hq0
      have hr0 : p.2.2.2 = 0 := by
        rw [hq0, abs_zero, abs_nonpos_iff] at hrq
        exact hrq
      rw [hq0] at hgcd_qn
      simp only [Int.gcd, Int.natAbs_zero, Nat.gcd_zero_left, Int.natAbs_natCast] at hgcd_qn
      subst hgcd_qn
      simp only [hq0, hr0, mul_zero, sub_self] at hdet
      have hn0 : n = 0 := Int.ofNat_eq_zero.mp hdet.symm
      omega
    have hd_dvd_q : (d : ℤ) ∣ p.2.2.1 := by
      rw [← hgcd_qn]
      exact Int.gcd_dvd_left p.2.2.1 (n : ℤ)
    set q_d : ℤ := p.2.2.1 / (d : ℤ)
    have hq_factor : (d : ℤ) * q_d = p.2.2.1 := Int.mul_ediv_cancel' hd_dvd_q
    have hqd_ne : q_d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq_factor
      exact hq_ne hq_factor.symm
    have hqd_gcd : Int.gcd q_d ((n / d : ℕ) : ℤ) = 1 := by
      have hg : d * Int.gcd q_d ((n / d : ℕ) : ℤ) = d * 1 := by
        rw [← int_gcd_mul_left_natCast, hq_factor, hnd_eq, hgcd_qn, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hg
    have hqd_abs : |q_d| ≤ ((X / d : ℕ) : ℤ) := by
      refine (natAbs_le_iff_abs_le _ _).mp ?_
      refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
      have hmul : d * q_d.natAbs ≤ X := by
        have hq_nat : p.2.2.1.natAbs ≤ X := (natAbs_le_iff_abs_le _ _).mpr hqX
        rw [← hq_factor, Int.natAbs_mul, Int.natAbs_natCast] at hq_nat
        exact hq_nat
      linarith
    set e : ℕ := Int.gcd p.1 p.2.2.1
    have he_dvd_a : (e : ℤ) ∣ p.1 := Int.gcd_dvd_left p.1 p.2.2.1
    have he_dvd_q : (e : ℤ) ∣ p.2.2.1 := Int.gcd_dvd_right p.1 p.2.2.1
    have he_dvd_n : (e : ℤ) ∣ (n : ℤ) := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left he_dvd_a p.2.2.2) (dvd_mul_of_dvd_right he_dvd_q p.2.1)
    have he_dvd_d : e ∣ d := by
      rw [← hgcd_qn]
      exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp he_dvd_q) (Int.ofNat_dvd_left.mp he_dvd_n)
    have he_mem : e ∈ d.divisors := Nat.mem_divisors.mpr ⟨he_dvd_d, hd_pos.ne'⟩
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he_mem
    have he_ne : (e : ℤ) ≠ 0 := by omega
    set a_e : ℤ := p.1 / (e : ℤ)
    have ha_factor : (e : ℤ) * a_e = p.1 := Int.mul_ediv_cancel' he_dvd_a
    have he_d'_eq : (e : ℤ) * ((d / e : ℕ) : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' he_dvd_d
    have hae_gcd : Int.gcd a_e (((d / e) * q_d.natAbs : ℕ) : ℤ) = 1 := by
      rw [int_gcd_natCast_mul_eq]
      have hg : e * Int.gcd a_e (((d / e : ℕ) : ℤ) * q_d) = e * 1 := by
        rw [← int_gcd_mul_left_natCast, ha_factor]
        have hq_rewrite : (e : ℤ) * (((d / e : ℕ) : ℤ) * q_d) = p.2.2.1 := by
          calc (e : ℤ) * (((d / e : ℕ) : ℤ) * q_d)
              = ((e : ℤ) * ((d / e : ℕ) : ℤ)) * q_d := by ring
            _ = (d : ℤ) * q_d := by rw [he_d'_eq]
            _ = p.2.2.1 := hq_factor
        rw [hq_rewrite, mul_one]
      exact Nat.eq_of_mul_eq_mul_left he_pos hg
    have hae_abs : |a_e| ≤ ((X / e : ℕ) : ℤ) := by
      refine (natAbs_le_iff_abs_le _ _).mp ?_
      refine (Nat.le_div_iff_mul_le he_pos).mpr ?_
      have hmul : e * a_e.natAbs ≤ X := by
        have ha_nat : p.1.natAbs ≤ X := (natAbs_le_iff_abs_le _ _).mpr haX
        rw [← ha_factor, Int.natAbs_mul, Int.natAbs_natCast] at ha_nat
        exact ha_nat
      linarith
    have hd'_pos : 0 < d / e := Nat.div_pos (Nat.divisor_le he_mem) he_pos
    have hd'_ne : ((d / e : ℕ) : ℤ) ≠ 0 := by omega
    have hdet_e : a_e * p.2.2.2 - p.2.1 * (((d / e : ℕ) : ℤ) * q_d) =
        ((d / e : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) := by
      apply Int.eq_of_mul_eq_mul_left he_ne
      calc (e : ℤ) * (a_e * p.2.2.2 - p.2.1 * (((d / e : ℕ) : ℤ) * q_d))
          = ((e : ℤ) * a_e) * p.2.2.2 - p.2.1 * (((e : ℤ) * ((d / e : ℕ) : ℤ)) * q_d) := by ring
        _ = p.1 * p.2.2.2 - p.2.1 * ((d : ℤ) * q_d) := by rw [ha_factor, he_d'_eq]
        _ = (n : ℤ) := by rw [hq_factor, hdet]
        _ = ((e : ℤ) * ((d / e : ℕ) : ℤ)) * ((n / d : ℕ) : ℤ) := by rw [he_d'_eq, hnd_eq]
        _ = (e : ℤ) * (((d / e : ℕ) : ℤ) * ((n / d : ℕ) : ℤ)) := by ring
    have hd'_dvd_aer : ((d / e : ℕ) : ℤ) ∣ a_e * p.2.2.2 := by
      refine ⟨((n / d : ℕ) : ℤ) + p.2.1 * q_d, ?_⟩
      linarith
    have hcop_ae_d' : IsCoprime a_e ((d / e : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hg_dvd : Int.gcd a_e ((d / e : ℕ) : ℤ) ∣
          Int.gcd a_e (((d / e) * q_d.natAbs : ℕ) : ℤ) := by
        simp only [Int.gcd, Int.natAbs_natCast]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
      rw [hae_gcd] at hg_dvd
      exact Nat.dvd_one.mp hg_dvd
    have hd'_dvd_r : ((d / e : ℕ) : ℤ) ∣ p.2.2.2 :=
      hcop_ae_d'.symm.dvd_of_dvd_mul_left hd'_dvd_aer
    set r' : ℤ := p.2.2.2 / ((d / e : ℕ) : ℤ)
    have hr_factor : ((d / e : ℕ) : ℤ) * r' = p.2.2.2 := Int.mul_ediv_cancel' hd'_dvd_r
    have hdet_final : a_e * r' - p.2.1 * q_d = ((n / d : ℕ) : ℤ) := by
      apply Int.eq_of_mul_eq_mul_left hd'_ne
      calc ((d / e : ℕ) : ℤ) * (a_e * r' - p.2.1 * q_d)
          = a_e * (((d / e : ℕ) : ℤ) * r') - p.2.1 * (((d / e : ℕ) : ℤ) * q_d) := by ring
        _ = a_e * p.2.2.2 - p.2.1 * (((d / e : ℕ) : ℤ) * q_d) := by rw [hr_factor]
        _ = ((d / e : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) := hdet_e
    have hqd_dvd_num : q_d ∣ (a_e * r' - ((n / d : ℕ) : ℤ)) :=
      ⟨p.2.1, by linarith⟩
    have hb_eq : (a_e * r' - ((n / d : ℕ) : ℤ)) / q_d = p.2.1 := by
      have hnum : a_e * r' - ((n / d : ℕ) : ℤ) = p.2.1 * q_d := by linarith
      rw [hnum, Int.mul_ediv_cancel _ hqd_ne]
    have hr'_abs : |r'| ≤ (e : ℤ) * |q_d| := by
      have hnat : r'.natAbs ≤ e * q_d.natAbs := by
        have h1 : (d / e) * r'.natAbs ≤ (d / e) * (e * q_d.natAbs) := by
          have hr_nat : (((d / e : ℕ) : ℤ) * r').natAbs ≤ ((d : ℤ) * q_d).natAbs := by
            rw [hr_factor, hq_factor]
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hrq
            exact Int.ofNat_le.mp hrq
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hr_nat
          calc (d / e) * r'.natAbs ≤ d * q_d.natAbs := hr_nat
            _ = ((d / e) * e) * q_d.natAbs := by rw [Nat.div_mul_cancel he_dvd_d]
            _ = (d / e) * (e * q_d.natAbs) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hd'_pos
      have h2 := (natAbs_le_iff_abs_le r' (e * q_d.natAbs)).mp hnat
      push_cast at h2
      exact h2
    refine ⟨⟨e, q_d, a_e, r'⟩, ?_, ?_⟩
    · simp only [divisorTripleFinset, Finset.mem_sigma, mem_qdFinset, mem_aeFinset,
        mem_innerTruncFinset, mem_innerMainFinset]
      refine ⟨he_mem, ⟨hqd_abs, hqd_ne, hqd_gcd⟩, ⟨hae_abs, hae_gcd⟩,
        ⟨hr'_abs, hqd_dvd_num⟩, ?_⟩
      rw [hb_eq]
      exact hbX
    · simp only [ha_factor, hb_eq, hq_factor, hr_factor]

/-- When `q_d = ±1`, the congruence condition holds trivially and `innerMainFinset` has size
`2 * e + 1`. -/
theorem card_innerMainFinset_eq_two_mul_add_one {n d e : ℕ} {q_d a_e : ℤ}
    (hq : q_d.natAbs = 1) :
    (innerMainFinset n d e q_d a_e).card = 2 * e + 1 := by
  have heq : innerMainFinset n d e q_d a_e = Finset.Icc (-(e : ℤ)) (e : ℤ) := by
    ext r'
    simp only [mem_innerMainFinset, Finset.mem_Icc, ← abs_le]
    have habs1 : |q_d| = 1 := (Int.abs_eq_natAbs q_d).trans (by exact_mod_cast hq)
    have hdvd1 : q_d ∣ (a_e * r' - ((n / d : ℕ) : ℤ)) := by
      rcases Int.natAbs_eq_iff.mp hq with rfl | rfl <;> simp
    rw [habs1, mul_one]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdvd1⟩⟩
  rw [heq, Int.card_Icc]
  omega

/-- When `|q_d| ≥ 2` and `(q_d, n / d) = (a_e, (d / e) |q_d|) = 1`, `innerMainFinset` contains
exact residues modulo `|q_d|` in `[-e |q_d|, e |q_d|]` (excluding the left endpoint) and has size
`2 * e`. -/
theorem card_innerMainFinset_eq_two_mul {n d e : ℕ} {q_d a_e : ℤ}
    (hq2 : 2 ≤ q_d.natAbs) (hgq : Int.gcd q_d ((n / d : ℕ) : ℤ) = 1)
    (hga : Int.gcd a_e (((d / e) * q_d.natAbs : ℕ) : ℤ) = 1) :
    (innerMainFinset n d e q_d a_e).card = 2 * e := by
  set Q : ℕ := q_d.natAbs
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr (by omega)
  have habs_qd : |q_d| = (Q : ℤ) := Int.abs_eq_natAbs q_d
  have hdvd_qd_iff : ∀ x : ℤ, q_d ∣ x ↔ (Q : ℤ) ∣ x := by
    intro x
    rcases Int.natAbs_eq_iff.mp (rfl : q_d.natAbs = Q) with hpos | hneg
    · rw [hpos]
    · rw [hneg, neg_dvd]
  have hga_Q : Int.gcd a_e (Q : ℤ) = 1 := by
    have hg_dvd : Int.gcd a_e (Q : ℤ) ∣ Int.gcd a_e (((d / e) * Q : ℕ) : ℤ) := by
      simp only [Int.gcd, Int.natAbs_natCast]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
    rw [hga] at hg_dvd
    exact Nat.dvd_one.mp hg_dvd
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hga_Q
  set nd : ℤ := ((n / d : ℕ) : ℤ)
  set r0 : ℤ := u * nd
  set rem : ℤ := (r0 - 1) % (Q : ℤ)
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg _ hQ_pos.ne'
  have hrem_lt : rem < (Q : ℤ) := Int.emod_lt_of_pos _ hQ_pos
  have hr0_sol : (Q : ℤ) ∣ (a_e * r0 - nd) := by
    refine ⟨-v * nd, ?_⟩
    calc a_e * r0 - nd = (u * a_e + v * (Q : ℤ) - 1 - v * (Q : ℤ)) * nd := by
          dsimp [r0]; ring
      _ = (1 - 1 - v * (Q : ℤ)) * nd := by rw [huv]
      _ = (Q : ℤ) * (-v * nd) := by ring
  have hshift_sol : ∀ k : ℤ, (Q : ℤ) ∣ (a_e * (k * (Q : ℤ) + 1 + rem) - nd) := by
    intro k
    have hdiff : (k * (Q : ℤ) + 1 + rem) - r0 =
        (k - (r0 - 1) / (Q : ℤ)) * (Q : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (r0 - 1) (Q : ℤ)
      dsimp [rem]
      linarith
    have hmul : a_e * (k * (Q : ℤ) + 1 + rem) - nd =
        (a_e * r0 - nd) + (Q : ℤ) * (a_e * (k - (r0 - 1) / (Q : ℤ))) := by
      calc a_e * (k * (Q : ℤ) + 1 + rem) - nd
          = (a_e * r0 - nd) + a_e * ((k * (Q : ℤ) + 1 + rem) - r0) := by ring
        _ = (a_e * r0 - nd) + (Q : ℤ) * (a_e * (k - (r0 - 1) / (Q : ℤ))) := by
            rw [hdiff]; ring
    rw [hmul]
    exact dvd_add hr0_sol (dvd_mul_right _ _)
  have hcard_Icc : (Finset.Icc (-(e : ℤ)) ((e : ℤ) - 1)).card = 2 * e := by
    rw [Int.card_Icc]
    omega
  rw [← hcard_Icc]
  symm
  refine Finset.card_bij (fun k _ ↦ k * (Q : ℤ) + 1 + rem) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [mem_innerMainFinset, habs_qd, hdvd_qd_iff]
    refine ⟨?_, hshift_sol k⟩
    have hlo : -((e : ℤ) * (Q : ℤ)) ≤ k * (Q : ℤ) + 1 + rem := by
      have : -(e : ℤ) * (Q : ℤ) ≤ k * (Q : ℤ) := mul_le_mul_of_nonneg_right hk.1 hQ_pos.le
      linarith
    have hhi : k * (Q : ℤ) + 1 + rem ≤ (e : ℤ) * (Q : ℤ) := by
      have : k * (Q : ℤ) ≤ ((e : ℤ) - 1) * (Q : ℤ) := mul_le_mul_of_nonneg_right hk.2 hQ_pos.le
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  · intro k₁ _ k₂ _ hEq
    have hmul : (k₁ - k₂) * (Q : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hQ0
    · linarith
    · omega
  · intro r' hr'
    rw [mem_innerMainFinset, habs_qd, hdvd_qd_iff] at hr'
    rcases hr' with ⟨hr'_abs, hr'_dvd⟩
    have hr'_ne_left : r' ≠ -(e : ℤ) * (Q : ℤ) := by
      intro hleft
      have hQdvd_nd : (Q : ℤ) ∣ nd := by
        have h1 : (Q : ℤ) ∣ a_e * (-(e : ℤ) * (Q : ℤ)) := ⟨a_e * (-(e : ℤ)), by ring⟩
        rw [hleft] at hr'_dvd
        have hsub := dvd_sub h1 hr'_dvd
        dsimp [nd]
        simpa using hsub
      have hQ_dvd_nat : Q ∣ n / d := by
        dsimp [nd] at hQdvd_nd
        exact Int.ofNat_dvd.mp hQdvd_nd
      have hg_nat : Nat.gcd Q (n / d) = 1 := hgq
      have hQ_dvd_one : Q ∣ 1 := hg_nat ▸ Nat.dvd_gcd dvd_rfl hQ_dvd_nat
      have := Nat.le_of_dvd zero_lt_one hQ_dvd_one
      omega
    have hr'_bounds := abs_le.mp hr'_abs
    have hlo1 : -(e : ℤ) * (Q : ℤ) ≤ r' - 1 := by
      have h1 := hr'_bounds.1
      have hneg : -(e : ℤ) * (Q : ℤ) = -((e : ℤ) * (Q : ℤ)) := by ring
      omega
    have hhi1 : r' - 1 ≤ ((e : ℤ) - 1) * (Q : ℤ) + ((Q : ℤ) - 1) := by linarith
    set k : ℤ := (r' - 1) / (Q : ℤ)
    have hk_lo : -(e : ℤ) ≤ k := by
      have hdiv_eq : (-(e : ℤ) * (Q : ℤ)) / (Q : ℤ) = -(e : ℤ) :=
        Int.mul_ediv_cancel _ hQ_pos.ne'
      rw [← hdiv_eq]
      exact Int.ediv_le_ediv hQ_pos hlo1
    have hk_hi : k ≤ (e : ℤ) - 1 := by
      have hlt : r' - 1 < (e : ℤ) * (Q : ℤ) := by linarith
      have hdiv_lt : k < (e : ℤ) := Int.ediv_lt_of_lt_mul hQ_pos hlt
      omega
    have hr'_diff_dvd : (Q : ℤ) ∣ (r' - (k * (Q : ℤ) + 1 + rem)) := by
      have hae_diff : (Q : ℤ) ∣ a_e * (r' - (k * (Q : ℤ) + 1 + rem)) := by
        have heq : a_e * (r' - (k * (Q : ℤ) + 1 + rem)) =
            (a_e * r' - nd) - (a_e * (k * (Q : ℤ) + 1 + rem) - nd) := by ring
        rw [heq]
        exact dvd_sub hr'_dvd (hshift_sol k)
      rcases hae_diff with ⟨w, hw⟩
      refine ⟨u * w + v * (r' - (k * (Q : ℤ) + 1 + rem)), ?_⟩
      calc r' - (k * (Q : ℤ) + 1 + rem)
          = (u * a_e + v * (Q : ℤ)) * (r' - (k * (Q : ℤ) + 1 + rem)) := by rw [huv, one_mul]
        _ = u * (a_e * (r' - (k * (Q : ℤ) + 1 + rem))) +
              (Q : ℤ) * (v * (r' - (k * (Q : ℤ) + 1 + rem))) := by ring
        _ = u * ((Q : ℤ) * w) + (Q : ℤ) * (v * (r' - (k * (Q : ℤ) + 1 + rem))) := by rw [hw]
        _ = (Q : ℤ) * (u * w + v * (r' - (k * (Q : ℤ) + 1 + rem))) := by ring
    have hr'_diff_small : -(Q : ℤ) < r' - (k * (Q : ℤ) + 1 + rem) ∧
        r' - (k * (Q : ℤ) + 1 + rem) < (Q : ℤ) := by
      have hdiv_mod := Int.mul_ediv_add_emod (r' - 1) (Q : ℤ)
      have hmod_nn : 0 ≤ (r' - 1) % (Q : ℤ) := Int.emod_nonneg _ hQ_pos.ne'
      have hmod_lt : (r' - 1) % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQ_pos
      have heq : r' - (k * (Q : ℤ) + 1 + rem) = (r' - 1) % (Q : ℤ) - rem := by
        dsimp [k]
        linarith
      rw [heq]
      exact ⟨by linarith, by linarith⟩
    have hr'_eq : k * (Q : ℤ) + 1 + rem = r' := by
      rcases hr'_diff_dvd with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      subst ht0
      linarith
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, hr'_eq⟩

end ModularDecomposition

end Papers.arxiv_2509_16890
