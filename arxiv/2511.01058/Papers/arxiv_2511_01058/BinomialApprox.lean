module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Absorbing Binomial Chain Approximation and Finite-Time Mixing Formula

This module formalizes the absorbing binomial transition matrix $Q$ on $[k, 2k]$, its exact
$t$-step powers, and its total-variation distance from the point mass $\delta_{2k}$
(Section 4.1, `\label{eq:Q}` and `\label{lem:Qmix}` of Howes, `arXiv:2511.01058v1`).

## Main declarations

In `Papers.arxiv_2511_01058`:
* `maxCosetLogIcc`, `coe_maxCosetLogIcc`: absorbing top state $2k$ in `Finset.Icc k (2 * k)`.
* `binomialAbsorbingMatrix`, `binomialAbsorbingMatrix_nonneg`, `binomialAbsorbingMatrix_pos_iff`,
  `sum_binomialAbsorbingMatrix_row`, `isStochasticMatrix_binomialAbsorbingMatrix`,
  `binomialAbsorbingMatrix_maxCosetLogIcc`, `isStationaryMeasure_binomialAbsorbingMatrix_single`.
* `binomialAbsorbingMatrix_pow_apply`, `binomialAbsorbingMatrix_pow_maxCosetLogIcc`,
  `tvDistVec_pi_single_of_isProbDist`, `tvDistVec_binomialAbsorbingMatrix_pow`,
  `tvDistVec_binomialAbsorbingMatrix_pow_eq`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{eq:Q}`: `maxCosetLogIcc`, `binomialAbsorbingMatrix`, `binomialAbsorbingMatrix_nonneg`,
  `sum_binomialAbsorbingMatrix_row`, `isStochasticMatrix_binomialAbsorbingMatrix`,
  `binomialAbsorbingMatrix_maxCosetLogIcc`, `isStationaryMeasure_binomialAbsorbingMatrix_single`.
* `\label{ques:monotone}`: `binomialAbsorbingMatrix_pos_iff`.
* `\label{lem:Qmix}`: `binomialAbsorbingMatrix_pow_apply`,
  `binomialAbsorbingMatrix_pow_maxCosetLogIcc`, `tvDistVec_pi_single_of_isProbDist`,
  `tvDistVec_binomialAbsorbingMatrix_pow`, `tvDistVec_binomialAbsorbingMatrix_pow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Papers.arxiv_2511_01058

/-! ### 1. Absorbing binomial transition matrix `Q` -/

section AbsorbingMatrix

/-- The absorbing maximal-coset log-size state $2k$ in `↥(Finset.Icc k (2 * k))`. -/
def maxCosetLogIcc (k : ℕ) : ↥(Finset.Icc k (2 * k)) :=
  ⟨2 * k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩

/-- Definitional equality for `maxCosetLogIcc`. -/
theorem maxCosetLogIcc_def (k : ℕ) :
    maxCosetLogIcc k = ⟨2 * k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ := rfl

/-- The underlying natural-number value of `maxCosetLogIcc k` is `2 * k`. -/
@[simp, grind =]
theorem coe_maxCosetLogIcc (k : ℕ) : ((maxCosetLogIcc k : ↥(Finset.Icc k (2 * k))) : ℕ) = 2 * k :=
  rfl

variable (p k : ℕ)

/-- The upper-triangular binomial transition matrix $Q$ on $[k, 2k]$ approximating the lumped
Sylow--Burnside process: from $a$, flip $2k - a$ independent coins with heads probability $1 / p$
and advance by the number of heads. -/
noncomputable def binomialAbsorbingMatrix :
    Matrix ↥(Finset.Icc k (2 * k)) ↥(Finset.Icc k (2 * k)) ℝ :=
  fun a b ↦
    if a.1 ≤ b.1 then
      ((2 * k - a.1).choose (2 * k - b.1) : ℝ) * (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
        (1 / (p : ℝ)) ^ (b.1 - a.1)
    else 0

/-- Definitional equality for `binomialAbsorbingMatrix`. -/
theorem binomialAbsorbingMatrix_def :
    binomialAbsorbingMatrix p k = fun a b ↦
      if a.1 ≤ b.1 then
        ((2 * k - a.1).choose (2 * k - b.1) : ℝ) * (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
          (1 / (p : ℝ)) ^ (b.1 - a.1)
      else 0 := rfl

/-- Entrywise evaluation of `binomialAbsorbingMatrix`. -/
@[simp, grind =]
theorem binomialAbsorbingMatrix_apply (a b : ↥(Finset.Icc k (2 * k))) :
    binomialAbsorbingMatrix p k a b =
      if a.1 ≤ b.1 then
        ((2 * k - a.1).choose (2 * k - b.1) : ℝ) * (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
          (1 / (p : ℝ)) ^ (b.1 - a.1)
      else 0 := rfl

/-- Below the diagonal (`b < a`), `binomialAbsorbingMatrix p k a b` vanishes. -/
theorem binomialAbsorbingMatrix_of_gt {a b : ↥(Finset.Icc k (2 * k))} (h : b.1 < a.1) :
    binomialAbsorbingMatrix p k a b = 0 := by
  rw [binomialAbsorbingMatrix_apply]
  simp [not_le.mpr h]

/-- Above or on the diagonal (`a ≤ b`), `binomialAbsorbingMatrix p k a b` evaluates to the
binomial transition probability. -/
theorem binomialAbsorbingMatrix_of_le {a b : ↥(Finset.Icc k (2 * k))} (h : a.1 ≤ b.1) :
    binomialAbsorbingMatrix p k a b =
      ((2 * k - a.1).choose (2 * k - b.1) : ℝ) * (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
        (1 / (p : ℝ)) ^ (b.1 - a.1) := by
  rw [binomialAbsorbingMatrix_apply]
  simp [h]

/-- For `1 ≤ p`, every entry of `binomialAbsorbingMatrix p k` is nonnegative. -/
theorem binomialAbsorbingMatrix_nonneg (hp : 1 ≤ p) (a b : ↥(Finset.Icc k (2 * k))) :
    0 ≤ binomialAbsorbingMatrix p k a b := by
  rw [binomialAbsorbingMatrix_apply]
  split_ifs with hab
  · have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp)
    have hq : (0 : ℝ) ≤ ((p : ℝ) - 1) / p := div_nonneg hp1 (Nat.cast_nonneg p)
    have hr : (0 : ℝ) ≤ 1 / (p : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg p)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (pow_nonneg hr _)
  · exact le_rfl

/-- Prime specialization: every entry of `binomialAbsorbingMatrix p k` is nonnegative when `p` is
prime. -/
theorem binomialAbsorbingMatrix_nonneg_of_prime [hp : Fact p.Prime]
    (a b : ↥(Finset.Icc k (2 * k))) : 0 ≤ binomialAbsorbingMatrix p k a b :=
  binomialAbsorbingMatrix_nonneg p k hp.out.one_le a b

/-- Monotonicity characterization: when `p` is prime, `0 < binomialAbsorbingMatrix p k a b` if
and only if `a.1 ≤ b.1`. -/
theorem binomialAbsorbingMatrix_pos_iff [hp : Fact p.Prime]
    (a b : ↥(Finset.Icc k (2 * k))) :
    0 < binomialAbsorbingMatrix p k a b ↔ a.1 ≤ b.1 := by
  constructor
  · intro hpos
    by_contra hlt
    rw [binomialAbsorbingMatrix_of_gt p k (not_le.mp hlt)] at hpos
    exact lt_irrefl 0 hpos
  · intro hab
    rw [binomialAbsorbingMatrix_of_le p k hab]
    have hb2k : b.1 ≤ 2 * k := (Finset.mem_Icc.mp b.2).2
    have hch : 0 < (2 * k - a.1).choose (2 * k - b.1) := Nat.choose_pos (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
    have hq_pos : (0 : ℝ) < ((p : ℝ) - 1) / p := div_pos hp_sub hp_pos
    have hr_pos : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hch) (pow_pos hq_pos _)) (pow_pos hr_pos _)

/-- For `p ≠ 0`, each row of `binomialAbsorbingMatrix p k` sums to `1`. -/
theorem sum_binomialAbsorbingMatrix_row (hp : p ≠ 0) (a : ↥(Finset.Icc k (2 * k))) :
    ∑ b : ↥(Finset.Icc k (2 * k)), binomialAbsorbingMatrix p k a b = 1 := by
  have ha2k : a.1 ≤ 2 * k := (Finset.mem_Icc.mp a.2).2
  have ha_ge : k ≤ a.1 := (Finset.mem_Icc.mp a.2).1
  have hsub : ∑ b : ↥(Finset.Icc k (2 * k)), binomialAbsorbingMatrix p k a b =
      ∑ b ∈ Finset.univ.filter (fun b : ↥(Finset.Icc k (2 * k)) ↦ a.1 ≤ b.1),
        binomialAbsorbingMatrix p k a b := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b ↦ a.1 ≤ b.1)]
    have hzero : ∑ b ∈ Finset.univ.filter (fun b : ↥(Finset.Icc k (2 * k)) ↦ ¬ a.1 ≤ b.1),
        binomialAbsorbingMatrix p k a b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      exact binomialAbsorbingMatrix_of_gt p k (not_le.mp (Finset.mem_filter.mp hb).2)
    rw [hzero, add_zero]
  rw [hsub]
  have hbij : ∑ b ∈ Finset.univ.filter (fun b : ↥(Finset.Icc k (2 * k)) ↦ a.1 ≤ b.1),
        binomialAbsorbingMatrix p k a b =
      ∑ j ∈ Finset.range (2 * k - a.1 + 1),
        ((2 * k - a.1).choose j : ℝ) * (((p : ℝ) - 1) / p) ^ j *
          (1 / (p : ℝ)) ^ (2 * k - a.1 - j) := by
    refine Finset.sum_bij (fun b _ ↦ 2 * k - b.1) ?_ ?_ ?_ ?_
    · intro b hb
      have hb1 : a.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
      have hb2 : b.1 ≤ 2 * k := (Finset.mem_Icc.mp b.2).2
      exact Finset.mem_range.mpr (by omega)
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁.1 ≤ 2 * k := (Finset.mem_Icc.mp b₁.2).2
      have h2 : b₂.1 ≤ 2 * k := (Finset.mem_Icc.mp b₂.2).2
      exact Subtype.ext (by omega)
    · intro j hj
      have hj_le : j ≤ 2 * k - a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine ⟨⟨2 * k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a.1 ≤ 2 * k - j by omega⟩
      · exact show 2 * k - (2 * k - j) = j by omega
    · intro b hb
      have hb1 : a.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
      have hb2 : b.1 ≤ 2 * k := (Finset.mem_Icc.mp b.2).2
      rw [binomialAbsorbingMatrix_of_le p k hb1, show b.1 - a.1 = 2 * k - a.1 - (2 * k - b.1) by
        omega]
  rw [hbij]
  have hpow : (((p : ℝ) - 1) / p + 1 / (p : ℝ)) ^ (2 * k - a.1) =
      ∑ j ∈ Finset.range (2 * k - a.1 + 1),
        (((p : ℝ) - 1) / p) ^ j * (1 / (p : ℝ)) ^ (2 * k - a.1 - j) *
          ((2 * k - a.1).choose j : ℝ) :=
    add_pow (((p : ℝ) - 1) / p) (1 / (p : ℝ)) (2 * k - a.1)
  have hsum_one : ((p : ℝ) - 1) / p + 1 / (p : ℝ) = 1 := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    field_simp [hp0]
    ring
  rw [hsum_one, one_pow] at hpow
  calc ∑ j ∈ Finset.range (2 * k - a.1 + 1),
        ((2 * k - a.1).choose j : ℝ) * (((p : ℝ) - 1) / p) ^ j *
          (1 / (p : ℝ)) ^ (2 * k - a.1 - j)
      = ∑ j ∈ Finset.range (2 * k - a.1 + 1),
          (((p : ℝ) - 1) / p) ^ j * (1 / (p : ℝ)) ^ (2 * k - a.1 - j) *
            ((2 * k - a.1).choose j : ℝ) := Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 1 := hpow.symm

/-- Prime specialization: each row of `binomialAbsorbingMatrix p k` sums to `1`. -/
theorem sum_binomialAbsorbingMatrix_row_of_prime [hp : Fact p.Prime]
    (a : ↥(Finset.Icc k (2 * k))) :
    ∑ b : ↥(Finset.Icc k (2 * k)), binomialAbsorbingMatrix p k a b = 1 :=
  sum_binomialAbsorbingMatrix_row p k hp.out.ne_zero a

/-- For `1 ≤ p`, `binomialAbsorbingMatrix p k` is row-stochastic. -/
theorem isStochasticMatrix_binomialAbsorbingMatrix (hp : 1 ≤ p) :
    ProbabilityTheory.IsStochasticMatrix (binomialAbsorbingMatrix p k) :=
  (ProbabilityTheory.isStochasticMatrix_iff _).mpr
    ⟨binomialAbsorbingMatrix_nonneg p k hp,
      sum_binomialAbsorbingMatrix_row p k (by omega)⟩

/-- Prime specialization: `binomialAbsorbingMatrix p k` is row-stochastic when `p` is prime. -/
theorem isStochasticMatrix_binomialAbsorbingMatrix_of_prime [hp : Fact p.Prime] :
    ProbabilityTheory.IsStochasticMatrix (binomialAbsorbingMatrix p k) :=
  isStochasticMatrix_binomialAbsorbingMatrix p k hp.out.one_le

/-- The state `maxCosetLogIcc k` (`2 * k`) is absorbing for `binomialAbsorbingMatrix p k`. -/
theorem binomialAbsorbingMatrix_maxCosetLogIcc (b : ↥(Finset.Icc k (2 * k))) :
    binomialAbsorbingMatrix p k (maxCosetLogIcc k) b =
      if b = maxCosetLogIcc k then 1 else 0 := by
  by_cases hb : b = maxCosetLogIcc k
  · subst hb
    simp
  · have hb_lt : b.1 < (maxCosetLogIcc k).1 := by
      have hb2k : b.1 ≤ 2 * k := (Finset.mem_Icc.mp b.2).2
      rw [coe_maxCosetLogIcc]
      have hne : b.1 ≠ 2 * k := fun h ↦ hb (Subtype.ext h)
      omega
    rw [binomialAbsorbingMatrix_of_gt p k hb_lt]
    simp [hb]

/-- The point mass at `maxCosetLogIcc k` is a stationary distribution for
`binomialAbsorbingMatrix p k`. -/
theorem isStationaryMeasure_binomialAbsorbingMatrix_single :
    ProbabilityTheory.IsStationaryMeasure (binomialAbsorbingMatrix p k)
      (Pi.single (maxCosetLogIcc k) (1 : ℝ)) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext b
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single (maxCosetLogIcc k)
    (fun a ha ↦ by rw [Pi.single_eq_of_ne ha, zero_mul])]
  rw [Pi.single_eq_same, one_mul, binomialAbsorbingMatrix_maxCosetLogIcc, Pi.single_apply]

end AbsorbingMatrix

/-! ### 2. Exact `t`-step powers of `Q` and Lemma 4.5 -/

section PowersAndQmix

variable (p k : ℕ)

/-- Exact $t$-step entry formula for `binomialAbsorbingMatrix p k ^ t` when `p ≠ 0`. -/
theorem binomialAbsorbingMatrix_pow_apply (hp : p ≠ 0) (t : ℕ)
    (a b : ↥(Finset.Icc k (2 * k))) :
    (binomialAbsorbingMatrix p k ^ t) a b =
      if a.1 ≤ b.1 then
        ((2 * k - a.1).choose (2 * k - b.1) : ℝ) *
          ((1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - b.1) *
          (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (b.1 - a.1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  set q : ℝ := 1 - 1 / (p : ℝ)
  have hq_eq : ((p : ℝ) - 1) / p = q := by
    simp only [q]
    field_simp [hp0]
  induction t generalizing a b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · have hval : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp only [hab, ↓reduceIte]
      split_ifs with hle
      · have hpos : 0 < b.1 - a.1 := by omega
        simp [pow_zero, zero_pow hpos.ne']
      · rfl
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hac : a.1 ≤ b.1
    · simp only [hac, ↓reduceIte]
      have ha2k : a.1 ≤ 2 * k := (Finset.mem_Icc.mp a.2).2
      have hb2k : b.1 ≤ 2 * k := (Finset.mem_Icc.mp b.2).2
      have hfil : ∑ x : ↥(Finset.Icc k (2 * k)),
            (binomialAbsorbingMatrix p k ^ t) a x * binomialAbsorbingMatrix p k x b =
          ∑ x ∈ Finset.univ.filter (fun x : ↥(Finset.Icc k (2 * k)) ↦ a.1 ≤ x.1 ∧ x.1 ≤ b.1),
            (binomialAbsorbingMatrix p k ^ t) a x * binomialAbsorbingMatrix p k x b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ a.1 ≤ x.1 ∧ x.1 ≤ b.1)]
        have hzero : ∑ x ∈ Finset.univ.filter
              (fun x : ↥(Finset.Icc k (2 * k)) ↦ ¬ (a.1 ≤ x.1 ∧ x.1 ≤ b.1)),
            (binomialAbsorbingMatrix p k ^ t) a x * binomialAbsorbingMatrix p k x b = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hnot := (Finset.mem_filter.mp hx).2
          by_cases hax : a.1 ≤ x.1
          · have hxb : ¬ x.1 ≤ b.1 := fun h ↦ hnot ⟨hax, h⟩
            rw [binomialAbsorbingMatrix_of_gt p k (not_le.mp hxb), mul_zero]
          · rw [ih a x]
            simp [hax]
        rw [hzero, add_zero]
      rw [hfil]
      set n : ℕ := 2 * k - a.1
      set r : ℕ := 2 * k - b.1
      have hrn : r ≤ n := by omega
      have hbij : ∑ x ∈ Finset.univ.filter
              (fun x : ↥(Finset.Icc k (2 * k)) ↦ a.1 ≤ x.1 ∧ x.1 ≤ b.1),
            (binomialAbsorbingMatrix p k ^ t) a x * binomialAbsorbingMatrix p k x b =
          ∑ i ∈ Finset.range (n - r + 1),
            ((n.choose (r + i) : ℝ) * (q ^ t) ^ (r + i) * (1 - q ^ t) ^ (n - r - i)) *
              (((r + i).choose r : ℝ) * q ^ r * (1 - q) ^ i) := by
        refine Finset.sum_bij (fun x _ ↦ 2 * k - x.1 - r) ?_ ?_ ?_ ?_
        · intro x hx
          have hax := (Finset.mem_filter.mp hx).2.1
          have hxb := (Finset.mem_filter.mp hx).2.2
          exact Finset.mem_range.mpr (by omega)
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_Icc.mp x₁.2).2
          have h2 := (Finset.mem_Icc.mp x₂.2).2
          have hx1b := (Finset.mem_filter.mp hx₁).2.2
          have hx2b := (Finset.mem_filter.mp hx₂).2.2
          exact Subtype.ext (by omega)
        · intro i hi
          have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hage : k ≤ a.1 := (Finset.mem_Icc.mp a.2).1
          refine ⟨⟨2 * k - (r + i), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              show a.1 ≤ 2 * k - (r + i) ∧ 2 * k - (r + i) ≤ b.1 by omega⟩
          · exact show 2 * k - (2 * k - (r + i)) - r = i by omega
        · intro x hx
          have hax := (Finset.mem_filter.mp hx).2.1
          have hxb := (Finset.mem_filter.mp hx).2.2
          have hx2k : x.1 ≤ 2 * k := (Finset.mem_Icc.mp x.2).2
          rw [ih a x, binomialAbsorbingMatrix_of_le p k hxb, hq_eq,
            show 1 - q = 1 / (p : ℝ) by simp [q]]
          simp only [hax, ↓reduceIte]
          have hri : r + (2 * k - x.1 - r) = 2 * k - x.1 := by omega
          have hxa : x.1 - a.1 = n - r - (2 * k - x.1 - r) := by omega
          have hbx : b.1 - x.1 = 2 * k - x.1 - r := by omega
          rw [hri, hxa, hbx]
      rw [hbij]
      have hterm : ∀ i ∈ Finset.range (n - r + 1),
          ((n.choose (r + i) : ℝ) * (q ^ t) ^ (r + i) * (1 - q ^ t) ^ (n - r - i)) *
              (((r + i).choose r : ℝ) * q ^ r * (1 - q) ^ i) =
            ((n.choose r : ℝ) * (q ^ (t + 1)) ^ r) *
              ((q ^ t * (1 - q)) ^ i * (1 - q ^ t) ^ (n - r - i) * ((n - r).choose i : ℝ)) := by
        intro i hi
        have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch : n.choose (r + i) * (r + i).choose r = n.choose r * (n - r).choose i := by
          simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := n) (k := r + i) (s := r)
            (Nat.le_add_right r i)
        have hchR : (n.choose (r + i) : ℝ) * ((r + i).choose r : ℝ) =
            (n.choose r : ℝ) * ((n - r).choose i : ℝ) := by exact_mod_cast hch
        calc ((n.choose (r + i) : ℝ) * (q ^ t) ^ (r + i) * (1 - q ^ t) ^ (n - r - i)) *
              (((r + i).choose r : ℝ) * q ^ r * (1 - q) ^ i)
            = ((n.choose (r + i) : ℝ) * ((r + i).choose r : ℝ)) *
                ((q ^ t) ^ r * q ^ r) * ((q ^ t) ^ i * (1 - q) ^ i) *
                (1 - q ^ t) ^ (n - r - i) := by rw [pow_add]; ring
          _ = ((n.choose r : ℝ) * ((n - r).choose i : ℝ)) *
                ((q ^ (t + 1)) ^ r) * ((q ^ t * (1 - q)) ^ i) *
                (1 - q ^ t) ^ (n - r - i) := by
              rw [hchR, ← mul_pow, ← mul_pow, ← pow_succ]
          _ = ((n.choose r : ℝ) * (q ^ (t + 1)) ^ r) *
                ((q ^ t * (1 - q)) ^ i * (1 - q ^ t) ^ (n - r - i) *
                  ((n - r).choose i : ℝ)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ← add_pow (q ^ t * (1 - q)) (1 - q ^ t) (n - r)]
      have hbase : q ^ t * (1 - q) + (1 - q ^ t) = 1 - q ^ (t + 1) := by
        rw [pow_succ]
        ring
      rw [hbase, show n - r = b.1 - a.1 by omega]
    · simp only [hac, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hax : a.1 ≤ x.1
      · have hxb : b.1 < x.1 := by omega
        rw [binomialAbsorbingMatrix_of_gt p k hxb, mul_zero]
      · rw [ih a x]
        simp [hax]

/-- Prime specialization of `binomialAbsorbingMatrix_pow_apply`. -/
theorem binomialAbsorbingMatrix_pow_apply_of_prime [hp : Fact p.Prime] (t : ℕ)
    (a b : ↥(Finset.Icc k (2 * k))) :
    (binomialAbsorbingMatrix p k ^ t) a b =
      if a.1 ≤ b.1 then
        ((2 * k - a.1).choose (2 * k - b.1) : ℝ) *
          ((1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - b.1) *
          (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (b.1 - a.1)
      else 0 :=
  binomialAbsorbingMatrix_pow_apply p k hp.out.ne_zero t a b

/-- Exact absorption probability at time `t` for `binomialAbsorbingMatrix p k` when `p ≠ 0`. -/
theorem binomialAbsorbingMatrix_pow_maxCosetLogIcc (hp : p ≠ 0) (t : ℕ)
    (a : ↥(Finset.Icc k (2 * k))) :
    (binomialAbsorbingMatrix p k ^ t) a (maxCosetLogIcc k) =
      (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1) := by
  have ha2k : a.1 ≤ 2 * k := (Finset.mem_Icc.mp a.2).2
  rw [binomialAbsorbingMatrix_pow_apply p k hp t a (maxCosetLogIcc k)]
  simp [ha2k]

/-- Prime specialization of `binomialAbsorbingMatrix_pow_maxCosetLogIcc`. -/
theorem binomialAbsorbingMatrix_pow_maxCosetLogIcc_of_prime [hp : Fact p.Prime] (t : ℕ)
    (a : ↥(Finset.Icc k (2 * k))) :
    (binomialAbsorbingMatrix p k ^ t) a (maxCosetLogIcc k) =
      (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1) :=
  binomialAbsorbingMatrix_pow_maxCosetLogIcc p k hp.out.ne_zero t a

/-- Total variation distance between a finite probability distribution `μ` and a Dirac point mass
`Pi.single z 1` equals `1 - μ z`. -/
theorem tvDistVec_pi_single_of_isProbDist {S : Type*} [Fintype S] [DecidableEq S]
    {μ : S → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (z : S) :
    ProbabilityTheory.tvDistVec μ (Pi.single z (1 : ℝ)) = 1 - μ z := by
  rw [ProbabilityTheory.tvDistVec_apply]
  have hsplit : ∑ x : S, |μ x - (Pi.single z (1 : ℝ) : S → ℝ) x| =
      |μ z - 1| + ∑ x ∈ Finset.univ.erase z, |μ x| := by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ |μ x - (Pi.single z (1 : ℝ) : S → ℝ) x|)
      (Finset.mem_univ z)]
    simp only [Pi.single_eq_same]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx), sub_zero]
  have hz : |μ z - 1| = 1 - μ z := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hμ.le_one z)), neg_sub]
  have herase : ∑ x ∈ Finset.univ.erase z, |μ x| = 1 - μ z := by
    calc ∑ x ∈ Finset.univ.erase z, |μ x|
        = ∑ x ∈ Finset.univ.erase z, μ x :=
          Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hμ.nonneg x)
      _ = (∑ x : S, μ x) - μ z := by
          rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ z), add_sub_cancel_left]
      _ = 1 - μ z := by rw [hμ.sum_eq_one]
  rw [hsplit, hz, herase]
  ring

/-- Total variation distance from `Pi.single (maxCosetLogIcc k) 1` at step `t` for `Q` equals
`1 - (Q ^ t) a (maxCosetLogIcc k)`. -/
theorem tvDistVec_binomialAbsorbingMatrix_pow (hp : 1 ≤ p) (t : ℕ)
    (a : ↥(Finset.Icc k (2 * k))) :
    ProbabilityTheory.tvDistVec ((binomialAbsorbingMatrix p k ^ t) a)
        (Pi.single (maxCosetLogIcc k) 1) =
      1 - (binomialAbsorbingMatrix p k ^ t) a (maxCosetLogIcc k) := by
  have hQt := (isStochasticMatrix_binomialAbsorbingMatrix p k hp).pow t
  have hrow : ProbabilityTheory.IsProbDist ((binomialAbsorbingMatrix p k ^ t) a) :=
    (ProbabilityTheory.isProbDist_iff).mpr ⟨hQt.nonneg a, hQt.row_sum a⟩
  exact tvDistVec_pi_single_of_isProbDist hrow (maxCosetLogIcc k)

/-- Prime specialization of `tvDistVec_binomialAbsorbingMatrix_pow`. -/
theorem tvDistVec_binomialAbsorbingMatrix_pow_of_prime [hp : Fact p.Prime] (t : ℕ)
    (a : ↥(Finset.Icc k (2 * k))) :
    ProbabilityTheory.tvDistVec ((binomialAbsorbingMatrix p k ^ t) a)
        (Pi.single (maxCosetLogIcc k) 1) =
      1 - (binomialAbsorbingMatrix p k ^ t) a (maxCosetLogIcc k) :=
  tvDistVec_binomialAbsorbingMatrix_pow p k hp.out.one_le t a

/-- Closed-form total variation distance for $Q^t$: for `1 ≤ p`, `t : ℕ`,
and `a ∈ [k, 2k]`,
`tvDistVec ((Q ^ t) a) (Pi.single (maxCosetLogIcc k) 1) = 1 - (1 - (1 - 1 / p) ^ t) ^ (2 * k - a)`.
-/
theorem tvDistVec_binomialAbsorbingMatrix_pow_eq (hp : 1 ≤ p) (t : ℕ)
    (a : ↥(Finset.Icc k (2 * k))) :
    ProbabilityTheory.tvDistVec ((binomialAbsorbingMatrix p k ^ t) a)
        (Pi.single (maxCosetLogIcc k) 1) =
      1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1) := by
  rw [tvDistVec_binomialAbsorbingMatrix_pow p k hp t a,
    binomialAbsorbingMatrix_pow_maxCosetLogIcc p k (by omega) t a]

/-- Prime specialization of `tvDistVec_binomialAbsorbingMatrix_pow_eq`. -/
theorem tvDistVec_binomialAbsorbingMatrix_pow_eq_of_prime [hp : Fact p.Prime] (t : ℕ)
    (a : ↥(Finset.Icc k (2 * k))) :
    ProbabilityTheory.tvDistVec ((binomialAbsorbingMatrix p k ^ t) a)
        (Pi.single (maxCosetLogIcc k) 1) =
      1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1) :=
  tvDistVec_binomialAbsorbingMatrix_pow_eq p k hp.out.one_le t a

end PowersAndQmix

end Papers.arxiv_2511_01058
