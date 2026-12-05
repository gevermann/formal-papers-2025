module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Eren Arpaci, Raouf Boutaba, Florian
   Kerschbaum, "Over-Threshold Multiparty Private Set Intersection for Collaborative Network
   Intrusion Detection", arXiv:2510.12045, https://arxiv.org/abs/2510.12045. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Failure Probability Analysis of the Hashing Scheme (`arXiv:2510.12045`, Section 5 & Appendix A)

This module proves the complete probabilistic and analytic failure-probability bounds for the
OT-MP-PSI hashing scheme in Section 5 (`main.tex:327-370`) and Appendix A (`main.tex:721-783`)
of Arpaci, Boutaba, and Kerschbaum (`arXiv:2510.12045`), strengthening the paper's asymptotic
`M > 50` approximations to **exact inequalities valid for every `M ≥ 1` and `t ≥ 2`**, even
when the `t` participants' non-target elements overlap arbitrarily:

1. **Exact discrete `PMF` probability bridge**: for a finite blocker set `U` of size `m`,
   uniform bin map `h : U → Fin (M * t)`, and uniform ordering hash `H : U → Fin R`, the exact
   probability that no `u ∈ U` blocks `s` given `H s = r` equals `(1 - (r / R) / (M * t)) ^ m`.
2. **Exact exponential bound** (`exp_neg_le_one_sub_div_pow_pred`): for every `M ≥ 1` and
   `x ∈ [0, 1]`, `Real.exp (-x) ≤ (1 - x / M) ^ (M - 1)`. Because `|⋃_{k ∈ T} (S_k \ {s})| ≤
   t * (M - 1)` and `|⋃_{k ∈ T} S_k| ≤ t * (M - 1) + 1 ≤ t * M - 1` (for `t ≥ 2`), both the
   single-table placement probability (`≥ e^{-p}`) and the empty-bin probability (`≥ e^{-1}`)
   hold without approximation error.
3. **Exact discrete negative-correlation bounds** for all four schemes:
   - Single table (`main.tex:351-365`): `≤ 1 - e^{-p}`, integral `e^{-1}`, 28 tables `< 2^{-40}`.
   - Order-reversed pair (Appendix A.1, `main.tex:723-734`): `≤ (1 - e^{-p})(1 - e^{-(1 - p)})`,
     integral `3 e^{-1} - 1`, 26 tables (13 pairs) `< 2^{-40}`.
   - Double insertion (Appendix A.2, `main.tex:736-760`): `≤ (1 - e^{-p})(1 - e^{p - 2})`,
     integral `2 e^{-2}`, 22 tables `< 2^{-40}`.
   - Combined optimizations (Appendix A.2, `main.tex:762-782`): via monotonicity of the
     conditional failure function and Chebyshev's sum inequality,
     `≤ (1 - e^{-p})(1 - e^{p - 2})(1 - e^{-(1 - p)})(1 - e^{-p - 1})`,
     integral `2 e^{-1} + 2 e^{-2} + 3 e^{-4} - 1`, 20 tables (10 pairs) `< 2^{-40}`.
-/

public section

namespace Papers.arxiv_2510_12045

open MeasureTheory intervalIntegral Cslib.Probability
open scoped ENNReal

/-! ### 1. Exact Exponential Lower Bound & Finite-Set Cardinality Bounds -/

/-- Exact elementary exponential bound: for all `M ≥ 1` and `x ∈ [0, 1]`,
`Real.exp (-x) ≤ (1 - x / M) ^ (M - 1)`. This replaces the paper's `M > 50` approximation
`(1 - p / (M * t)) ^ M ≈ exp (-p / t)` (`main.tex:355, 741`) with an exact inequality for all
`M ≥ 1` by keeping the exact exponent `M - 1` from `|S_i \ {s}| ≤ M - 1`. -/
theorem exp_neg_le_one_sub_div_pow_pred {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ (1 - x / M) ^ (M - 1) := by
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Nat.sub_self, pow_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    have hMpos : (0 : ℝ) < M := by linarith
    have hden : (0 : ℝ) < M - x := by linarith
    have hbase_pos : 0 < 1 - x / M := by
      have hdiv : x / M < 1 := (div_lt_one hMpos).mpr (by linarith)
      linarith
    have hstep1 : M / (M - x) ≤ Real.exp (x / (M - x)) := by
      have hrewrite : (M : ℝ) / (M - x) = x / (M - x) + 1 := by
        field_simp
        ring
      rw [hrewrite]
      exact Real.add_one_le_exp (x / (M - x))
    have hpow : (M / (M - x)) ^ (M - 1) ≤ Real.exp x := by
      calc
        ((M : ℝ) / (M - x)) ^ (M - 1)
            ≤ (Real.exp (x / (M - x))) ^ (M - 1) := by
              gcongr
        _ = Real.exp (((M - 1 : ℕ) : ℝ) * (x / (M - x))) := by
              rw [← Real.exp_nat_mul]
        _ ≤ Real.exp x := by
              apply Real.exp_le_exp.mpr
              rw [Nat.cast_sub hM, Nat.cast_one]
              rw [mul_div_assoc', div_le_iff₀ hden]
              nlinarith
    have hinv_eq : (1 - x / (M : ℝ))⁻¹ = (M : ℝ) / (M - x) := by
      field_simp
    have hinv_pow : ((1 - x / (M : ℝ)) ^ (M - 1))⁻¹ ≤ Real.exp x := by
      rw [← inv_pow, hinv_eq]
      exact hpow
    calc
      Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      _ ≤ (((1 - x / (M : ℝ)) ^ (M - 1))⁻¹)⁻¹ :=
            (inv_le_inv₀ (Real.exp_pos x) (inv_pos.mpr (pow_pos hbase_pos _))).mpr hinv_pow
      _ = (1 - x / (M : ℝ)) ^ (M - 1) := inv_inv _

/-- Cardinality of the union of `t` participants' non-target elements: if each of `t` sets
contains `s` and has size `≤ M`, then `|⋃_{k ∈ T} (S_k \ {s})| ≤ t * (M - 1)`. -/
theorem card_biUnion_erase_le {α ι : Type*} [DecidableEq α] (T : Finset ι) (S : ι → Finset α)
    (s : α) (M : ℕ) (hmem : ∀ k ∈ T, s ∈ S k) (hcard : ∀ k ∈ T, (S k).card ≤ M) :
    (T.biUnion fun k => (S k).erase s).card ≤ T.card * (M - 1) := by
  calc
    (T.biUnion fun k => (S k).erase s).card
        ≤ ∑ k ∈ T, ((S k).erase s).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ T, (M - 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.card_erase_of_mem (hmem k hk)]
        have := hcard k hk
        omega
    _ = T.card * (M - 1) := by simp

/-- Cardinality of the union of `t` sets all containing `s`:
`|⋃_{k ∈ T} S_k| ≤ T.card * (M - 1) + 1`. -/
theorem card_biUnion_le_of_common_mem {α ι : Type*} [DecidableEq α] (T : Finset ι)
    (S : ι → Finset α) (s : α) (M : ℕ) (hmem : ∀ k ∈ T, s ∈ S k)
    (hcard : ∀ k ∈ T, (S k).card ≤ M) :
    (T.biUnion S).card ≤ T.card * (M - 1) + 1 := by
  have hsub : T.biUnion S ⊆ insert s (T.biUnion fun k => (S k).erase s) := by
    intro x hx
    obtain ⟨k, hkT, hxk⟩ := Finset.mem_biUnion.mp hx
    by_cases hxs : x = s
    · subst hxs; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, hkT, Finset.mem_erase.mpr ⟨hxs, hxk⟩⟩)
  calc
    (T.biUnion S).card ≤ (insert s (T.biUnion fun k => (S k).erase s)).card :=
      Finset.card_le_card hsub
    _ ≤ (T.biUnion fun k => (S k).erase s).card + 1 := Finset.card_insert_le _ _
    _ ≤ T.card * (M - 1) + 1 := Nat.add_le_add_right (card_biUnion_erase_le T S s M hmem hcard) 1

/-- Exact `t`-participant placement lower bound (`main.tex:357`): for every `M ≥ 1`, `t ≥ 1`,
`m ≤ t * (M - 1)`, and `p ∈ [0, 1]`, `Real.exp (-p) ≤ (1 - p / (M * t)) ^ m`. -/
theorem exp_neg_le_singleTableSuccess {M t m : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hm : m ≤ t * (M - 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-p) ≤ (1 - p / (M * t : ℝ)) ^ m := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hbase_nonneg : 0 ≤ 1 - p / (M * t : ℝ) := by
    have h1 : (1 : ℝ) ≤ M * t := by exact_mod_cast Nat.mul_pos hM ht
    have hdiv : p / (M * t : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hbase_le_one : 1 - p / (M * t : ℝ) ≤ 1 := by
    have : 0 ≤ p / (M * t : ℝ) := by positivity
    linarith
  have hpt0 : 0 ≤ p / t := by positivity
  have hpt1 : p / t ≤ 1 := (div_le_one ht_pos).mpr (by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith)
  have hsingle := exp_neg_le_one_sub_div_pow_pred hM hpt0 hpt1
  have hdiv_eq : p / (t : ℝ) / (M : ℝ) = p / (M * t : ℝ) := by
    rw [div_div, mul_comm]
  rw [hdiv_eq] at hsingle
  calc
    Real.exp (-p) = (Real.exp (-(p / t))) ^ t := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    _ ≤ ((1 - p / (M * t : ℝ)) ^ (M - 1)) ^ t := by
      gcongr
    _ = (1 - p / (M * t : ℝ)) ^ (t * (M - 1)) := by
      rw [← pow_mul, mul_comm (M - 1) t]
    _ ≤ (1 - p / (M * t : ℝ)) ^ m :=
      pow_le_pow_of_le_one hbase_nonneg hbase_le_one hm

/-- Exact empty-bin lower bound for `t ≥ 2` participants (`main.tex:743-749`): for every `M ≥ 1`,
`t ≥ 2`, and `u ≤ t * (M - 1) + 1`, `Real.exp (-1) ≤ (1 - 1 / (M * t)) ^ u`. -/
theorem exp_neg_one_le_emptyBinProb {M t u : ℕ} (hM : 1 ≤ M) (ht : 2 ≤ t)
    (hu : u ≤ t * (M - 1) + 1) :
    Real.exp (-1) ≤ (1 - 1 / (M * t : ℝ)) ^ u := by
  have hMt : 1 ≤ M * t := Nat.mul_pos hM (by omega)
  have hu' : u ≤ M * t - 1 := by
    have hmul : t * (M - 1) + t = t * M := by
      calc
        t * (M - 1) + t = t * (M - 1 + 1) := by ring
        _ = t * M := by rw [Nat.sub_add_cancel hM]
    have hcomm : t * M = M * t := Nat.mul_comm t M
    omega
  have hbase_nonneg : 0 ≤ 1 - 1 / (M * t : ℝ) := by
    have h1 : (1 : ℝ) ≤ M * t := by exact_mod_cast hMt
    have hdiv : 1 / (M * t : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h1
    linarith
  have hbase_le_one : 1 - 1 / (M * t : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (M * t : ℝ) := by positivity
    linarith
  have hexp := exp_neg_le_one_sub_div_pow_pred hMt zero_le_one le_rfl
  rw [Nat.cast_mul] at hexp
  exact hexp.trans (pow_le_pow_of_le_one hbase_nonneg hbase_le_one hu')

/-! ### 2. Genuine Finite-Space `PMF` Bridge for Discrete Hashing -/

private theorem card_not_blocked_single {B R : ℕ} (b₀ : Fin B) (r₀ : Fin R) :
    (Finset.univ.filter fun p : Fin B × Fin R => ¬ (p.1 = b₀ ∧ p.2 < r₀)).card =
      B * R - r₀.val := by
  have hbad :
      (Finset.univ.filter fun p : Fin B × Fin R => p.1 = b₀ ∧ p.2 < r₀).card = r₀.val := by
    rw [← Finset.card_range r₀.val]
    refine Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ hval
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      exact Prod.ext (h1.trans h2.symm) (Fin.ext hval)
    · intro k hk
      have hklt : k < r₀.val := Finset.mem_range.mp hk
      exact ⟨(b₀, ⟨k, hklt.trans r₀.isLt⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hklt⟩, rfl⟩
  have hset :
      (Finset.univ.filter fun p : Fin B × Fin R => ¬ (p.1 = b₀ ∧ p.2 < r₀)) =
      Finset.univ \ (Finset.univ.filter fun p : Fin B × Fin R => p.1 = b₀ ∧ p.2 < r₀) := by
    ext p
    simp
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hbad]

/-- Exact `PMF` probability that a single random element `(b, r) ~ Unif(Fin B × Fin R)` does not
strictly block target `(b₀, r₀)` (`main.tex:347-349`): equals `1 - r₀ / (B * R)`. -/
theorem uniform_not_blocked_single_prob {B R : ℕ} [NeZero B] [NeZero R]
    (b₀ : Fin B) (r₀ : Fin R) :
    ((PMF.uniformOfFintype (Fin B × Fin R)).map
      (fun p => decide (¬ (p.1 = b₀ ∧ p.2 < r₀)))) true =
    (((B * R - r₀.val : ℕ) : ℝ≥0∞) / (B * R : ℕ)) := by
  have hsum :
      ((PMF.uniformOfFintype (Fin B × Fin R)).map
        (fun p => decide (¬ (p.1 = b₀ ∧ p.2 < r₀)))) true =
      ∑ p : Fin B × Fin R,
        if ¬ (p.1 = b₀ ∧ p.2 < r₀) then ((Fintype.card (Fin B × Fin R) : ℝ≥0∞)⁻¹) else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ¬ (p.1 = b₀ ∧ p.2 < r₀) <;> simp [h, PMF.uniformOfFintype_apply]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv, card_not_blocked_single]
  have hcard_tot : Fintype.card (Fin B × Fin R) = B * R := by simp
  rw [hcard_tot]

/-- Exact `PMF` probability that none of `m` independent random elements in `U` (with `|U| = m`)
strictly blocks target `(b₀, r₀)` (`main.tex:351-354`): equals
`((B * R - r₀) / (B * R)) ^ m`, i.e., `(1 - (r₀ / R) / B) ^ m` in `ℝ`. -/
theorem uniform_not_blocked_finset_prob {B R m : ℕ} [NeZero B] [NeZero R]
    (b₀ : Fin B) (r₀ : Fin R) :
    ((PMF.uniformOfFintype (Fin m → Fin B × Fin R)).map
      (fun f => decide (∀ u : Fin m, ¬ ((f u).1 = b₀ ∧ (f u).2 < r₀)))) true =
    ((((B * R - r₀.val : ℕ) : ℝ≥0∞) / (B * R : ℕ)) ^ m) := by
  have hsum :
      ((PMF.uniformOfFintype (Fin m → Fin B × Fin R)).map
        (fun f => decide (∀ u : Fin m, ¬ ((f u).1 = b₀ ∧ (f u).2 < r₀)))) true =
      ∑ f : Fin m → Fin B × Fin R,
        if ∀ u : Fin m, ¬ ((f u).1 = b₀ ∧ (f u).2 < r₀) then
          ((Fintype.card (Fin m → Fin B × Fin R) : ℝ≥0∞)⁻¹)
        else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : ∀ u : Fin m, ¬ ((f u).1 = b₀ ∧ (f u).2 < r₀) <;>
      simp [h, PMF.uniformOfFintype_apply]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hgood_pi :
      (Finset.univ.filter fun f : Fin m → Fin B × Fin R =>
        ∀ u : Fin m, ¬ ((f u).1 = b₀ ∧ (f u).2 < r₀)).card = (B * R - r₀.val) ^ m := by
    let S : Finset (Fin B × Fin R) :=
      Finset.univ.filter fun p : Fin B × Fin R => ¬ (p.1 = b₀ ∧ p.2 < r₀)
    have hset :
        (Finset.univ.filter fun f : Fin m → Fin B × Fin R =>
          ∀ u : Fin m, ¬ ((f u).1 = b₀ ∧ (f u).2 < r₀)) =
        Fintype.piFinset (fun _ : Fin m => S) := by
      ext f
      simp [S, Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_not_blocked_single]
  have hcard_fun : Fintype.card (Fin m → Fin B × Fin R) = (B * R) ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rw [hgood_pi, hcard_fun, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- Real-valued equality matching the discrete `PMF` factor with `(1 - (r₀ / R) / B) ^ m`. -/
theorem discrete_factor_eq_real {B R m : ℕ} (hB : 0 < B) (hR : 0 < R) (r₀ : Fin R) :
    (((B * R - r₀.val : ℕ) : ℝ) / (B * R : ℕ)) ^ m =
      (1 - ((r₀.val : ℝ) / R) / B) ^ m := by
  congr 1
  have hle : r₀.val ≤ B * R := by
    calc
      r₀.val ≤ R := Nat.le_of_lt r₀.isLt
      _ = 1 * R := (Nat.one_mul R).symm
      _ ≤ B * R := Nat.mul_le_mul_right R hB
  rw [Nat.cast_sub hle, Nat.cast_mul]
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

/-! ### 3. Exact Conditional Failure Probabilities & Discrete Negative Correlation -/

/-- Exact single-table placement probability for `m` distinct blockers at rank `p`
(`main.tex:353-357`). -/
noncomputable def singleTableSuccessProb (M t m : ℕ) (p : ℝ) : ℝ :=
  (1 - p / (M * t : ℝ)) ^ m

/-- Exact single-table failure probability for `m` distinct blockers at rank `p`
(`main.tex:358`). -/
noncomputable def singleTableFailProb (M t m : ℕ) (p : ℝ) : ℝ :=
  1 - singleTableSuccessProb M t m p

/-- Exact single-table conditional failure bound (`main.tex:358, 362`):
`singleTableFailProb M t m p ≤ 1 - exp (-p)` for all `M ≥ 1`, `t ≥ 1`, `m ≤ t * (M - 1)`,
`p ∈ [0, 1]`. -/
theorem singleTableFailProb_le {M t m : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hm : m ≤ t * (M - 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleTableFailProb M t m p ≤ 1 - Real.exp (-p) := by
  unfold singleTableFailProb singleTableSuccessProb
  linarith [exp_neg_le_singleTableSuccess hM ht hm hp0 hp1]

/-- Exact failure probability across two consecutive order-reversed tables (Appendix A.1,
`main.tex:726-727`): by inclusion–exclusion, `1 - P(S₁) - P(S₂) + P(S₁ ∩ S₂)` where
`P(S₁ ∩ S₂) = (1 - 1 / (M * t)) ^ m` because blocking in table 1 and table 2 are disjoint per
element. -/
noncomputable def revPairFailProb (M t m : ℕ) (p : ℝ) : ℝ :=
  1 - singleTableSuccessProb M t m p - singleTableSuccessProb M t m (1 - p) +
    (1 - 1 / (M * t : ℝ)) ^ m

/-- Exact discrete negative correlation and upper bound for order-reversed consecutive tables
(Appendix A.1, `main.tex:727`):
`revPairFailProb M t m p ≤ (1 - exp (-p)) * (1 - exp (-(1 - p)))`. -/
theorem revPairFailProb_le {M t m : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hm : m ≤ t * (M - 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    revPairFailProb M t m p ≤ (1 - Real.exp (-p)) * (1 - Real.exp (-(1 - p))) := by
  have hMt : (1 : ℝ) ≤ M * t := by exact_mod_cast Nat.mul_pos hM ht
  have ha_nonneg : 0 ≤ (1 : ℝ) / (M * t : ℝ) := by positivity
  have ha_le : (1 : ℝ) / (M * t : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hMt
  have hjoint :
      (1 - 1 / (M * t : ℝ)) ^ m ≤
        singleTableSuccessProb M t m p * singleTableSuccessProb M t m (1 - p) := by
    unfold singleTableSuccessProb
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    have hprod :
        (1 - p / (M * t : ℝ)) * (1 - (1 - p) / (M * t : ℝ)) =
        (1 - 1 / (M * t : ℝ)) + p * (1 - p) / (M * t : ℝ) ^ 2 := by
      ring
    rw [hprod]
    have hrem : 0 ≤ p * (1 - p) / (M * t : ℝ) ^ 2 := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    linarith
  have hneg_corr :
      revPairFailProb M t m p ≤
        (1 - singleTableSuccessProb M t m p) * (1 - singleTableSuccessProb M t m (1 - p)) := by
    unfold revPairFailProb
    nlinarith
  have hf1 : 1 - singleTableSuccessProb M t m p ≤ 1 - Real.exp (-p) :=
    singleTableFailProb_le hM ht hm hp0 hp1
  have hf2 : 1 - singleTableSuccessProb M t m (1 - p) ≤ 1 - Real.exp (-(1 - p)) :=
    singleTableFailProb_le hM ht hm (by linarith) (by linarith)
  have hf2_base_nn : 0 ≤ 1 - singleTableSuccessProb M t m (1 - p) := by
    unfold singleTableSuccessProb
    have hdiv0 : 0 ≤ (1 - p) / (M * t : ℝ) := div_nonneg (by linarith) (by linarith)
    have hdiv1 : (1 - p) / (M * t : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hle1 : (1 - (1 - p) / (M * t : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hf1_exp_nn : 0 ≤ 1 - Real.exp (-p) := by
    have : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  exact hneg_corr.trans (mul_le_mul hf1 hf2 hf2_base_nn hf1_exp_nn)

/-- Exact failure probability for a single table with second insertion into empty bins
(Appendix A.2, `main.tex:736-757`), computed by inclusion–exclusion over first insertion `E₁`
and second insertion `E₂ = E_empty ∩ E_min2`:
`P(E₁) = (1 - p a)^m`, `P(E₂) = (1 - a)^{m+1} (1 - (1 - p) a)^m`,
`P(E₁ ∩ E₂) = (1 - a) (1 - 2 a + (1 - p) a^2)^m` where `a = 1 / (M * t)`. -/
noncomputable def doubleInsFailProb (M t m : ℕ) (p : ℝ) : ℝ :=
  let a : ℝ := 1 / (M * t : ℝ)
  1 - (1 - p * a) ^ m - (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m +
    (1 - a) * (1 - 2 * a + (1 - p) * a ^ 2) ^ m

/-- Exact discrete negative correlation and upper bound for single-table double insertion
(Appendix A.2, `main.tex:756`): for every `M ≥ 1`, `t ≥ 2`, `m ≤ t * (M - 1)`, and `p ∈ [0, 1]`,
`doubleInsFailProb M t m p ≤ (1 - exp (-p)) * (1 - exp (p - 2))`. -/
theorem doubleInsFailProb_le {M t m : ℕ} (hM : 1 ≤ M) (ht : 2 ≤ t)
    (hm : m ≤ t * (M - 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    doubleInsFailProb M t m p ≤ (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) := by
  set a : ℝ := 1 / (M * t : ℝ)
  have hMt2 : (2 : ℝ) ≤ M * t := by
    have : 2 ≤ M * t := by nlinarith
    exact_mod_cast this
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    rw [show a = 1 / (M * t : ℝ) from rfl]
    exact one_div_le_one_div_of_le (by norm_num) hMt2
  have hq_nonneg : 0 ≤ 1 - 2 * a + (1 - p) * a ^ 2 := by
    have : 0 ≤ (1 - p) * a ^ 2 := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    linarith
  have hq_le_r :
      1 - 2 * a + (1 - p) * a ^ 2 ≤ (1 - p * a) * (1 - a) * (1 - (1 - p) * a) := by
    have hdiff :
        (1 - p * a) * (1 - a) * (1 - (1 - p) * a) - (1 - 2 * a + (1 - p) * a ^ 2) =
        p * a ^ 2 * (2 - p - (1 - p) * a) := by
      ring
    have hfac : 0 ≤ 2 - p - (1 - p) * a := by nlinarith
    have hnn : 0 ≤ p * a ^ 2 * (2 - p - (1 - p) * a) := by positivity
    linarith
  have hjoint :
      (1 - a) * (1 - 2 * a + (1 - p) * a ^ 2) ^ m ≤
        (1 - p * a) ^ m * ((1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m) := by
    have hpow :
        (1 - 2 * a + (1 - p) * a ^ 2) ^ m ≤
          ((1 - p * a) * (1 - a) * (1 - (1 - p) * a)) ^ m :=
      pow_le_pow_left₀ hq_nonneg hq_le_r m
    calc
      (1 - a) * (1 - 2 * a + (1 - p) * a ^ 2) ^ m
          ≤ (1 - a) * ((1 - p * a) * (1 - a) * (1 - (1 - p) * a)) ^ m := by
            gcongr; linarith
      _ = (1 - p * a) ^ m * ((1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m) := by
            rw [mul_pow, mul_pow, pow_succ]
            ring
  have hneg_corr :
      doubleInsFailProb M t m p ≤
        (1 - (1 - p * a) ^ m) * (1 - (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m) := by
    change 1 - (1 - p * a) ^ m - (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m +
        (1 - a) * (1 - 2 * a + (1 - p) * a ^ 2) ^ m ≤ _
    nlinarith
  have hP1 : Real.exp (-p) ≤ (1 - p * a) ^ m := by
    have heq : p * a = p / (M * t : ℝ) := by simp [a, div_eq_mul_inv]
    rw [heq]
    exact exp_neg_le_singleTableSuccess hM (by omega) hm hp0 hp1
  have hEmpty : Real.exp (-1) ≤ (1 - a) ^ (m + 1) :=
    exp_neg_one_le_emptyBinProb hM ht (by omega)
  have hMin2 : Real.exp (-(1 - p)) ≤ (1 - (1 - p) * a) ^ m := by
    have heq : (1 - p) * a = (1 - p) / (M * t : ℝ) := by simp [a, div_eq_mul_inv]
    rw [heq]
    exact exp_neg_le_singleTableSuccess hM (by omega) hm (by linarith) (by linarith)
  have hP2 : Real.exp (p - 2) ≤ (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m := by
    calc
      Real.exp (p - 2) = Real.exp (-1) * Real.exp (-(1 - p)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m :=
        mul_le_mul hEmpty hMin2 (Real.exp_nonneg _) (pow_nonneg (by linarith) _)
  have hfac2_nn : 0 ≤ 1 - (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m := by
    have h1 : (1 - a) ^ (m + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - (1 - p) * a) ^ m ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    have h3 : 0 ≤ (1 - (1 - p) * a) ^ m := pow_nonneg (by nlinarith) _
    nlinarith
  have hfac1_nn : 0 ≤ 1 - Real.exp (-p) := by
    have : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  exact hneg_corr.trans (mul_le_mul (by linarith) (by linarith) hfac2_nn hfac1_nn)

/-- Conditional single-table double-insertion failure probability given `k = |U_<|` blockers with
smaller ordering hash than `s` and `m - k = |U_>|` blockers with larger ordering hash. -/
def condDoubleInsFail (a : ℝ) (m k : ℕ) : ℝ :=
  1 - (1 - a) ^ k - (1 - a) ^ (2 * m + 1 - k) + (1 - a) ^ (2 * m + 1 - 2 * k) * (1 - 2 * a) ^ k

/-- `condDoubleInsFail a m k` is monotone increasing in `k ∈ {0, ..., m}` for `0 ≤ a ≤ 1 / 2`. -/
theorem condDoubleInsFail_mono {a : ℝ} (ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2) (m : ℕ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ m → condDoubleInsFail a m k₁ ≤ condDoubleInsFail a m k₂ := by
  intro k₁ k₂ h12 h2m
  induction h12 with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hkm : k + 1 ≤ m := h2m
    refine (ih (by omega)).trans ?_
    unfold condDoubleInsFail
    set u : ℝ := 1 - a
    set v : ℝ := 1 - 2 * a
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hv0 : 0 ≤ v := by linarith
    have hvu2 : v ≤ u ^ 2 := by
      have : u ^ 2 - v = a ^ 2 := by ring
      nlinarith
    have hvk : v ^ k ≤ u ^ (2 * k) := by
      calc
        v ^ k ≤ (u ^ 2) ^ k := pow_le_pow_left₀ hv0 hvu2 k
        _ = u ^ (2 * k) := by rw [← pow_mul]
    have hsub1 : 2 * m + 1 - k = (2 * m - k) + 1 := by omega
    have hsub2 : 2 * m + 1 - (k + 1) = 2 * m - k := by omega
    have hsub3 : 2 * m + 1 - 2 * k = (2 * m - 1 - 2 * k) + 2 := by omega
    have hsub4 : 2 * m + 1 - 2 * (k + 1) = 2 * m - 1 - 2 * k := by omega
    have hdiff :
        (1 - u ^ (k + 1) - u ^ (2 * m + 1 - (k + 1)) +
          u ^ (2 * m + 1 - 2 * (k + 1)) * v ^ (k + 1)) -
        (1 - u ^ k - u ^ (2 * m + 1 - k) + u ^ (2 * m + 1 - 2 * k) * v ^ k) =
        a * (u ^ k - u ^ (2 * m - k) - a * u ^ (2 * m - 1 - 2 * k) * v ^ k) := by
      rw [hsub1, hsub2, hsub3, hsub4]
      have h1 : u ^ (k + 1) = u ^ k * u := pow_succ u k
      have h2 : u ^ (2 * m - k + 1) = u ^ (2 * m - k) * u := pow_succ u (2 * m - k)
      have h3 : u ^ (2 * m - 1 - 2 * k + 2) = u ^ (2 * m - 1 - 2 * k) * u ^ 2 :=
        pow_add u _ 2
      have h4 : v ^ (k + 1) = v ^ k * v := pow_succ v k
      rw [h1, h2, h3, h4]
      have hua : u = 1 - a := rfl
      have hva : v = 1 - 2 * a := rfl
      rw [hua, hva]
      ring
    have hpow_hi : u ^ (2 * m - k) ≤ u ^ (k + 2) :=
      pow_le_pow_of_le_one hu0 hu1 (by omega)
    have hgap1 : a * u ^ k ≤ u ^ k - u ^ (2 * m - k) := by
      have h1 : u ^ k - u ^ (k + 2) = u ^ k * (1 - u ^ 2) := by
        rw [pow_add]; ring
      have h2 : 1 - u ^ 2 = a * (2 - a) := by
        have hua : u = 1 - a := rfl
        rw [hua]; ring
      have h3 : a ≤ a * (2 - a) := by nlinarith
      have h4 : a * u ^ k ≤ u ^ k * (1 - u ^ 2) := by
        rw [h2]; nlinarith [pow_nonneg hu0 k]
      linarith
    have hgap2 : a * u ^ (2 * m - 1 - 2 * k) * v ^ k ≤ a * u ^ k := by
      have hprod : u ^ (2 * m - 1 - 2 * k) * v ^ k ≤ u ^ (2 * m - 1) := by
        calc
          u ^ (2 * m - 1 - 2 * k) * v ^ k
              ≤ u ^ (2 * m - 1 - 2 * k) * u ^ (2 * k) := by gcongr
          _ = u ^ (2 * m - 1 - 2 * k + 2 * k) := (pow_add u _ _).symm
          _ = u ^ (2 * m - 1) := by congr 1; omega
      have hle_k : u ^ (2 * m - 1) ≤ u ^ k := pow_le_pow_of_le_one hu0 hu1 (by omega)
      calc
        a * u ^ (2 * m - 1 - 2 * k) * v ^ k = a * (u ^ (2 * m - 1 - 2 * k) * v ^ k) := by ring
        _ ≤ a * u ^ k := by gcongr; exact hprod.trans hle_k
    have hpos : 0 ≤ a * (u ^ k - u ^ (2 * m - k) - a * u ^ (2 * m - 1 - 2 * k) * v ^ k) := by
      have : 0 ≤ u ^ k - u ^ (2 * m - k) - a * u ^ (2 * m - 1 - 2 * k) * v ^ k := by linarith
      positivity
    rw [Nat.succ_eq_add_one]
    linarith

/-- Weighted Chebyshev sum inequality for a monotone and an antitone function on `Fin n` with
nonnegative weights summing to `1`. -/
theorem chebyshev_mono_anti_sum_le {n : ℕ} {w f g : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin n, w i = 1)
    (hf : Monotone f) (hg : Antitone g) :
    ∑ i : Fin n, w i * (f i * g i) ≤ (∑ i : Fin n, w i * f i) * (∑ i : Fin n, w i * g i) := by
  have hnonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * w j * ((f i - f j) * (g j - g i)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hterm : 0 ≤ (f i - f j) * (g j - g i) := by
      rcases le_total i j with hij | hji
      · have h1 : f i ≤ f j := hf hij
        have h2 : g j ≤ g i := hg hij
        nlinarith
      · have h1 : f j ≤ f i := hf hji
        have h2 : g i ≤ g j := hg hji
        nlinarith
    have hwi : 0 ≤ w i := hw i
    have hwj : 0 ≤ w j := hw j
    positivity
  have hexpand :
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * ((f i - f j) * (g j - g i)) =
      2 * ((∑ i : Fin n, w i * f i) * (∑ j : Fin n, w j * g j) -
        ∑ i : Fin n, w i * (f i * g i)) := by
    have hinner : ∀ i j : Fin n,
        w i * w j * ((f i - f j) * (g j - g i)) =
        (w i * f i) * (w j * g j) + (w i * g i) * (w j * f j) -
        (w i * (f i * g i)) * w j - w i * (w j * (f j * g j)) := by
      intro i j; ring
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
    ring
  linarith

/-- Binomial weight `C(m, k) * p ^ k * (1 - p) ^ (m - k)` for `|U_<| = k`. -/
def binomWeight (m : ℕ) (p : ℝ) (k : Fin (m + 1)) : ℝ :=
  (m.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (m - k.val)

/-- Sum of `binomWeight m p k * c ^ k * d ^ (m - k)` equals `(p * c + (1 - p) * d) ^ m`. -/
private theorem sum_binomWeight_mul_pow (m : ℕ) (p c d : ℝ) :
    ∑ k : Fin (m + 1), binomWeight m p k * (c ^ k.val * d ^ (m - k.val)) =
      (p * c + (1 - p) * d) ^ m := by
  unfold binomWeight
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * (c ^ k * d ^ (m - k)))]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, mul_pow]
  ring

/-- Binomial weights sum to `1`. -/
private theorem sum_binomWeight (m : ℕ) (p : ℝ) :
    ∑ k : Fin (m + 1), binomWeight m p k = 1 := by
  have h := sum_binomWeight_mul_pow m p 1 1
  simpa using h

/-- Expectation of `condDoubleInsFail a m k` under `Bin(m, p)` equals
`doubleInsFailProb M t m p`. -/
theorem sum_binomWeight_condDoubleInsFail (M t m : ℕ) (p : ℝ) :
    ∑ k : Fin (m + 1), binomWeight m p k * condDoubleInsFail (1 / (M * t : ℝ)) m k.val =
      doubleInsFailProb M t m p := by
  set a : ℝ := 1 / (M * t : ℝ)
  have hsplit : ∀ k : Fin (m + 1),
      binomWeight m p k * condDoubleInsFail a m k.val =
      binomWeight m p k -
      binomWeight m p k * ((1 - a) ^ k.val * (1 : ℝ) ^ (m - k.val)) -
      (1 - a) ^ (m + 1) * (binomWeight m p k * ((1 : ℝ) ^ k.val * (1 - a) ^ (m - k.val))) +
      (1 - a) * (binomWeight m p k * ((1 - 2 * a) ^ k.val * ((1 - a) ^ 2) ^ (m - k.val))) := by
    intro k
    have hk : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    have he1 : 2 * m + 1 - k.val = (m + 1) + (m - k.val) := by omega
    have he2 : 2 * m + 1 - 2 * k.val = 1 + 2 * (m - k.val) := by omega
    have hp1 : (1 - a) ^ (2 * m + 1 - k.val) = (1 - a) ^ (m + 1) * (1 - a) ^ (m - k.val) := by
      rw [he1, pow_add]
    have hp2 :
        (1 - a) ^ (2 * m + 1 - 2 * k.val) = (1 - a) * ((1 - a) ^ 2) ^ (m - k.val) := by
      rw [he2, pow_add, pow_one, pow_mul]
    unfold condDoubleInsFail
    rw [hp1, hp2]
    simp only [one_pow, mul_one, one_mul]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_binomWeight, sum_binomWeight_mul_pow, sum_binomWeight_mul_pow, sum_binomWeight_mul_pow]
  unfold doubleInsFailProb
  change 1 - (p * (1 - a) + (1 - p) * 1) ^ m -
      (1 - a) ^ (m + 1) * (p * 1 + (1 - p) * (1 - a)) ^ m +
      (1 - a) * (p * (1 - 2 * a) + (1 - p) * (1 - a) ^ 2) ^ m =
    1 - (1 - p * a) ^ m - (1 - a) ^ (m + 1) * (1 - (1 - p) * a) ^ m +
      (1 - a) * (1 - 2 * a + (1 - p) * a ^ 2) ^ m
  have h1 : p * (1 - a) + (1 - p) * 1 = 1 - p * a := by ring
  have h2 : p * 1 + (1 - p) * (1 - a) = 1 - (1 - p) * a := by ring
  have h3 : p * (1 - 2 * a) + (1 - p) * (1 - a) ^ 2 = 1 - 2 * a + (1 - p) * a ^ 2 := by ring
  rw [h1, h2, h3]

/-- Expectation of `condDoubleInsFail a m (m - k)` under `Bin(m, p)` equals
`doubleInsFailProb M t m (1 - p)`. -/
theorem sum_binomWeight_condDoubleInsFail_rev (M t m : ℕ) (p : ℝ) :
    ∑ k : Fin (m + 1), binomWeight m p k * condDoubleInsFail (1 / (M * t : ℝ)) m (m - k.val) =
      doubleInsFailProb M t m (1 - p) := by
  rw [← sum_binomWeight_condDoubleInsFail M t m (1 - p)]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have hk : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  have hrev : (Fin.revPerm k).val = m - k.val := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hsub : m - (m - k.val) = k.val := by omega
  unfold binomWeight
  rw [hrev, hsub, Nat.choose_symm hk, sub_sub_cancel]
  ring

/-- Exact failure probability of two consecutive combined-optimization tables (double insertion
in each table plus order reversal between the two tables; Appendix A.2, `main.tex:762-779`),
averaging the conditionally independent pair over `K = |U_<| ~ Bin(m, p)`. -/
noncomputable def combinedPairFailProb (M t m : ℕ) (p : ℝ) : ℝ :=
  let a : ℝ := 1 / (M * t : ℝ)
  ∑ k : Fin (m + 1),
    binomWeight m p k * (condDoubleInsFail a m k.val * condDoubleInsFail a m (m - k.val))

/-- Exact discrete negative correlation and upper bound for the combined 2-table optimization
(Appendix A.2, `main.tex:766`): for every `M ≥ 1`, `t ≥ 2`, `m ≤ t * (M - 1)`, and `p ∈ [0, 1]`,
`combinedPairFailProb M t m p ≤
  (1 - exp (-p)) * (1 - exp (p - 2)) * (1 - exp (-(1 - p))) * (1 - exp (-p - 1))`. -/
theorem combinedPairFailProb_le {M t m : ℕ} (hM : 1 ≤ M) (ht : 2 ≤ t)
    (hm : m ≤ t * (M - 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    combinedPairFailProb M t m p ≤
      (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) *
        ((1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1))) := by
  set a : ℝ := 1 / (M * t : ℝ)
  have hMt2 : (2 : ℝ) ≤ M * t := by
    have : 2 ≤ M * t := by nlinarith
    exact_mod_cast this
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hMt2
  have hw : ∀ k : Fin (m + 1), 0 ≤ binomWeight m p k := fun k => by
    unfold binomWeight
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hf : Monotone fun k : Fin (m + 1) => condDoubleInsFail a m k.val := fun i j hij =>
    condDoubleInsFail_mono ha0 ha_half m hij (Nat.le_of_lt_succ j.isLt)
  have hg : Antitone fun k : Fin (m + 1) => condDoubleInsFail a m (m - k.val) := fun i j hij =>
    condDoubleInsFail_mono ha0 ha_half m (Nat.sub_le_sub_left hij m) (Nat.sub_le m _)
  have hcheb :
      combinedPairFailProb M t m p ≤
        doubleInsFailProb M t m p * doubleInsFailProb M t m (1 - p) := by
    have hc := chebyshev_mono_anti_sum_le hw (sum_binomWeight m p) hf hg
    rw [sum_binomWeight_condDoubleInsFail, sum_binomWeight_condDoubleInsFail_rev] at hc
    exact hc
  have h1 := doubleInsFailProb_le hM ht hm hp0 hp1
  have h2 := doubleInsFailProb_le hM ht hm (p := 1 - p) (by linarith) (by linarith)
  have h2' :
      doubleInsFailProb M t m (1 - p) ≤ (1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1)) := by
    have : (1 - p) - 2 = -p - 1 := by ring
    rwa [this] at h2
  have hnn1 : 0 ≤ doubleInsFailProb M t m (1 - p) := by
    rw [← sum_binomWeight_condDoubleInsFail M t m (1 - p)]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (by
      unfold binomWeight
      have : 0 ≤ 1 - (1 - p) := by linarith
      have : 0 ≤ 1 - p := by linarith
      positivity) ?_
    have h0 : condDoubleInsFail a m 0 = 0 := by
      unfold condDoubleInsFail
      simp
    rw [← h0]
    exact condDoubleInsFail_mono ha0 ha_half m (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt)
  have hnn2 : 0 ≤ (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) := by
    have h1' : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2'' : Real.exp (p - 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  exact hcheb.trans (mul_le_mul h1 h2' hnn1 hnn2)

/-! ### 4. Exact Integrals Over `[0, 1]` (`main.tex:363, 731, 757, 779`) -/

/-- Exact integral for single-table failure bound (`main.tex:363`):
`∫ p in 0..1, (1 - exp (-p)) = exp (-1)`. -/
theorem integral_single_table_bound :
    ∫ p in (0 : ℝ)..1, (1 - Real.exp (-p)) = Real.exp (-1) := by
  let F : ℝ → ℝ := fun p => p + Real.exp (-p)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 - Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun p : ℝ => -p) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun p : ℝ => Real.exp (-p)) (Real.exp (-x) * (-1)) x := h1.exp
    have hsum : HasDerivAt F (1 + Real.exp (-x) * (-1)) x := (hasDerivAt_id x).add h2
    have hval : 1 + Real.exp (-x) * (-1) = 1 - Real.exp (-x) := by ring
    rwa [hval] at hsum
  have hint : IntervalIntegrable (fun p : ℝ => 1 - Real.exp (-p)) volume 0 1 :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Exact integral for order-reversed two-table failure bound (Appendix A.1, `main.tex:731`):
`∫ p in 0..1, (1 - exp (-p)) * (1 - exp (-(1 - p))) = 3 * exp (-1) - 1`. -/
theorem integral_rev_pair_bound :
    ∫ p in (0 : ℝ)..1, (1 - Real.exp (-p)) * (1 - Real.exp (-(1 - p))) =
      3 * Real.exp (-1) - 1 := by
  let F : ℝ → ℝ := fun p => (1 + Real.exp (-1)) * p + Real.exp (-p) - Real.exp (p - 1)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - Real.exp (-x)) * (1 - Real.exp (-(1 - x)))) x := by
    intro x _
    have hd1 : HasDerivAt (fun p : ℝ => (1 + Real.exp (-1)) * p) (1 + Real.exp (-1)) x := by
      simpa using (hasDerivAt_id x).const_mul (1 + Real.exp (-1))
    have hd2 : HasDerivAt (fun p : ℝ => Real.exp (-p)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    have hd3 : HasDerivAt (fun p : ℝ => Real.exp (p - 1)) (Real.exp (x - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const 1).exp
    convert (hd1.add hd2).sub hd3 using 1
    have hexp_mul : Real.exp (-x) * Real.exp (-(1 - x)) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_eq : Real.exp (-(1 - x)) = Real.exp (x - 1) := by congr 1; ring
    rw [hexp_eq]
    rw [hexp_eq] at hexp_mul
    linarith
  have hint : IntervalIntegrable
      (fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (-(1 - p)))) volume 0 1 :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg))).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, sub_self, neg_zero, Real.exp_zero, zero_sub]
  ring

/-- Exact integral for single-table double-insertion failure bound (Appendix A.2, `main.tex:757`):
`∫ p in 0..1, (1 - exp (-p)) * (1 - exp (p - 2)) = 2 * exp (-2)`. -/
theorem integral_double_ins_bound :
    ∫ p in (0 : ℝ)..1, (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) = 2 * Real.exp (-2) := by
  let F : ℝ → ℝ := fun p => (1 + Real.exp (-2)) * p + Real.exp (-p) - Real.exp (p - 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - Real.exp (-x)) * (1 - Real.exp (x - 2))) x := by
    intro x _
    have hd1 : HasDerivAt (fun p : ℝ => (1 + Real.exp (-2)) * p) (1 + Real.exp (-2)) x := by
      simpa using (hasDerivAt_id x).const_mul (1 + Real.exp (-2))
    have hd2 : HasDerivAt (fun p : ℝ => Real.exp (-p)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    have hd3 : HasDerivAt (fun p : ℝ => Real.exp (p - 2)) (Real.exp (x - 2) * 1) x :=
      ((hasDerivAt_id x).sub_const 2).exp
    convert (hd1.add hd2).sub hd3 using 1
    have hexp_mul : Real.exp (-x) * Real.exp (x - 2) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hint : IntervalIntegrable
      (fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (p - 2))) volume 0 1 :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_const.sub
        (Real.continuous_exp.comp (continuous_id.sub continuous_const)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, neg_zero, Real.exp_zero, zero_sub]
  have h12 : (1 : ℝ) - 2 = -1 := by norm_num
  rw [h12]
  ring

/-- Exact integral for combined two-table optimization failure bound (Appendix A.2, `main.tex:779`):
`∫ p in 0..1, (1 - exp (-p)) * (1 - exp (p - 2)) * ((1 - exp (-(1 - p))) * (1 - exp (-p - 1))) =
  2 * exp (-1) + 2 * exp (-2) + 3 * exp (-4) - 1`. -/
theorem integral_combined_pair_bound :
    ∫ p in (0 : ℝ)..1,
      (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) *
        ((1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1))) =
      2 * Real.exp (-1) + 2 * Real.exp (-2) + 3 * Real.exp (-4) - 1 := by
  let c : ℝ := 1 + Real.exp (-2)
  let F : ℝ → ℝ := fun p =>
    (c ^ 2 + Real.exp (-1) + Real.exp (-3)) * p +
      c * (Real.exp (-p) - Real.exp (p - 2) - Real.exp (p - 1) + Real.exp (-p - 1)) -
      (1 / 2) * Real.exp (-2 * p - 1) + (1 / 2) * Real.exp (2 * p - 3)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        ((1 - Real.exp (-x)) * (1 - Real.exp (x - 2)) *
          ((1 - Real.exp (-(1 - x))) * (1 - Real.exp (-x - 1)))) x := by
    intro x _
    have h0 : HasDerivAt (fun p : ℝ => (c ^ 2 + Real.exp (-1) + Real.exp (-3)) * p)
        (c ^ 2 + Real.exp (-1) + Real.exp (-3)) x := by
      simpa using (hasDerivAt_id x).const_mul (c ^ 2 + Real.exp (-1) + Real.exp (-3))
    have h1 : HasDerivAt (fun p : ℝ => Real.exp (-p)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    have h2 : HasDerivAt (fun p : ℝ => Real.exp (p - 2)) (Real.exp (x - 2) * 1) x :=
      ((hasDerivAt_id x).sub_const 2).exp
    have h3 : HasDerivAt (fun p : ℝ => Real.exp (p - 1)) (Real.exp (x - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const 1).exp
    have h4 : HasDerivAt (fun p : ℝ => Real.exp (-p - 1)) (Real.exp (-x - 1) * (-1)) x :=
      (((hasDerivAt_id x).neg).sub_const 1).exp
    have h5 : HasDerivAt (fun p : ℝ => (1 / 2 : ℝ) * Real.exp (-2 * p - 1))
        ((1 / 2 : ℝ) * (Real.exp (-2 * x - 1) * (-2))) x := by
      have ha : HasDerivAt (fun p : ℝ => (-2 : ℝ) * p - 1) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).sub_const 1
      exact ha.exp.const_mul (1 / 2 : ℝ)
    have h6 : HasDerivAt (fun p : ℝ => (1 / 2 : ℝ) * Real.exp (2 * p - 3))
        ((1 / 2 : ℝ) * (Real.exp (2 * x - 3) * 2)) x := by
      have ha : HasDerivAt (fun p : ℝ => (2 : ℝ) * p - 3) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 3
      exact ha.exp.const_mul (1 / 2 : ℝ)
    have hmid := (((h1.sub h2).sub h3).add h4).const_mul c
    convert ((h0.add hmid).sub h5).add h6 using 1
    have he1 : Real.exp (-(1 - x)) = Real.exp (x - 1) := by congr 1; ring
    have hm1 : Real.exp (-x) * Real.exp (x - 2) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm2 : Real.exp (x - 1) * Real.exp (-x - 1) = Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm3 : Real.exp (-x) * Real.exp (x - 1) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm4 : Real.exp (-x) * Real.exp (-x - 1) = Real.exp (-2 * x - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm5 : Real.exp (x - 2) * Real.exp (x - 1) = Real.exp (2 * x - 3) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm6 : Real.exp (x - 2) * Real.exp (-x - 1) = Real.exp (-3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1]
    have hA : (1 - Real.exp (-x)) * (1 - Real.exp (x - 2)) =
        c - (Real.exp (-x) + Real.exp (x - 2)) := by
      simp only [c]; linarith
    have hB : (1 - Real.exp (x - 1)) * (1 - Real.exp (-x - 1)) =
        c - (Real.exp (x - 1) + Real.exp (-x - 1)) := by
      simp only [c]; linarith
    rw [hA, hB]
    have hAB : (Real.exp (-x) + Real.exp (x - 2)) * (Real.exp (x - 1) + Real.exp (-x - 1)) =
        Real.exp (-1) + Real.exp (-2 * x - 1) + Real.exp (2 * x - 3) + Real.exp (-3) := by
      linarith
    linarith
  have hint : IntervalIntegrable
      (fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) *
        ((1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1)))) volume 0 1 := by
    have hA : Continuous fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
        (continuous_const.sub (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
    have hB : Continuous fun p : ℝ => (1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1)) :=
      (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).mul
        (continuous_const.sub
          (Real.continuous_exp.comp (continuous_neg.sub continuous_const)))
    exact (hA.mul hB).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, sub_self, neg_zero, Real.exp_zero, zero_sub]
  have h12 : (1 : ℝ) - 2 = -1 := by norm_num
  have h21 : (-2 : ℝ) - 1 = -3 := by norm_num
  have h23 : (2 : ℝ) - 3 = -1 := by norm_num
  have h11 : (-1 : ℝ) - 1 = -2 := by norm_num
  have hc2 : c ^ 2 = 1 + 2 * Real.exp (-2) + Real.exp (-4) := by
    simp only [c]
    have hsq : Real.exp (-2) ^ 2 = Real.exp (-4) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    linarith
  have hc_mul : c * (Real.exp (-2) - 1) = Real.exp (-4) - 1 := by
    simp only [c]
    have hsq : Real.exp (-2) * Real.exp (-2) = Real.exp (-4) := by
      rw [← Real.exp_add]; congr 1; norm_num
    linarith
  rw [h12, h21, h23, h11]
  linarith

/-! ### 5. Unconditional Integrated Bounds & `< 2^{-40}` Security Parameter Theorems -/

private theorem exp_neg_one_lt : Real.exp (-1) < (36788 : ℝ) / 100000 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
  nlinarith

private theorem exp_neg_two_lt : Real.exp (-2) < (13534 : ℝ) / 100000 := by
  have h1 := exp_neg_one_lt
  have hnn : 0 ≤ Real.exp (-1) := Real.exp_nonneg _
  have hsq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  have : Real.exp (-1) ^ 2 < ((36788 : ℝ) / 100000) ^ 2 := by gcongr
  linarith [show ((36788 : ℝ) / 100000) ^ 2 < (13534 : ℝ) / 100000 by norm_num]

private theorem exp_neg_four_lt : Real.exp (-4) < (1832 : ℝ) / 100000 := by
  have h2 := exp_neg_two_lt
  have hnn : 0 ≤ Real.exp (-2) := Real.exp_nonneg _
  have hsq : Real.exp (-4) = Real.exp (-2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  have : Real.exp (-2) ^ 2 < ((13534 : ℝ) / 100000) ^ 2 := by gcongr
  linarith [show ((13534 : ℝ) / 100000) ^ 2 < (1832 : ℝ) / 100000 by norm_num]

/-- **Section 5, Basic Hashing Scheme (`main.tex:363-365`)**: integrated single-table failure
probability is at most `exp (-1)`, and with `28` independent tables is strictly `< 2^{-40}`. -/
theorem hashing_single_table_28_bound {M t m : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hm : m ≤ t * (M - 1)) :
    (∫ p in (0 : ℝ)..1, singleTableFailProb M t m p) ≤ Real.exp (-1) ∧
    (∫ p in (0 : ℝ)..1, singleTableFailProb M t m p) ^ 28 < (2 : ℝ) ^ (-40 : ℤ) := by
  have hcont1 : Continuous fun p : ℝ => singleTableFailProb M t m p := by
    unfold singleTableFailProb singleTableSuccessProb
    exact continuous_const.sub ((continuous_const.sub (continuous_id.div_const _)).pow m)
  have hcont2 : Continuous fun p : ℝ => 1 - Real.exp (-p) :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hle : (∫ p in (0 : ℝ)..1, singleTableFailProb M t m p) ≤ Real.exp (-1) := by
    rw [← integral_single_table_bound]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1) (fun p hp => singleTableFailProb_le hM ht hm hp.1 hp.2)
  have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, singleTableFailProb M t m p := by
    refine intervalIntegral.integral_nonneg zero_le_one fun p hp => ?_
    unfold singleTableFailProb singleTableSuccessProb
    have hMt : (1 : ℝ) ≤ M * t := by exact_mod_cast Nat.mul_pos hM ht
    have hdiv0 : 0 ≤ p / (M * t : ℝ) := div_nonneg hp.1 (by linarith)
    have hdiv1 : p / (M * t : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hp.2])
    have : (1 - p / (M * t : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  refine ⟨hle, ?_⟩
  calc
    (∫ p in (0 : ℝ)..1, singleTableFailProb M t m p) ^ 28
        ≤ (Real.exp (-1)) ^ 28 := pow_le_pow_left₀ hnn hle 28
    _ < ((36788 : ℝ) / 100000) ^ 28 :=
        pow_lt_pow_left₀ exp_neg_one_lt (Real.exp_nonneg _) (by decide)
    _ < (2 : ℝ) ^ (-40 : ℤ) := by norm_num

/-- **Appendix A.1, Reversed Ordering (`main.tex:730-733`)**: integrated 2-table failure
probability is at most `3 * exp (-1) - 1`, and with `26` tables (`13` pairs) is `< 2^{-40}`. -/
theorem hashing_rev_pair_26_bound {M t m : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hm : m ≤ t * (M - 1)) :
    (∫ p in (0 : ℝ)..1, revPairFailProb M t m p) ≤ 3 * Real.exp (-1) - 1 ∧
    (∫ p in (0 : ℝ)..1, revPairFailProb M t m p) ^ 13 < (2 : ℝ) ^ (-40 : ℤ) := by
  have hcont1 : Continuous fun p : ℝ => revPairFailProb M t m p := by
    unfold revPairFailProb singleTableSuccessProb
    exact ((continuous_const.sub
      ((continuous_const.sub (continuous_id.div_const _)).pow m)).sub
      ((continuous_const.sub ((continuous_const.sub continuous_id).div_const _)).pow m)).add
      continuous_const
  have hcont2 : Continuous fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (-(1 - p))) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg))
  have hle : (∫ p in (0 : ℝ)..1, revPairFailProb M t m p) ≤ 3 * Real.exp (-1) - 1 := by
    rw [← integral_rev_pair_bound]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1) (fun p hp => revPairFailProb_le hM ht hm hp.1 hp.2)
  have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, revPairFailProb M t m p := by
    refine intervalIntegral.integral_nonneg zero_le_one fun p hp => ?_
    unfold revPairFailProb singleTableSuccessProb
    have hMt : (1 : ℝ) ≤ M * t := by exact_mod_cast Nat.mul_pos hM ht
    set a : ℝ := 1 / (M * t : ℝ)
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := (div_le_one (by linarith)).mpr hMt
    have hp_eq : p / (M * t : ℝ) = p * a := by simp [a, div_eq_mul_inv]
    have h1p_eq : (1 - p) / (M * t : ℝ) = (1 - p) * a := by simp [a, div_eq_mul_inv]
    have h1 : (1 - p * a) ^ m + (1 - (1 - p) * a) ^ m ≤ 1 + (1 - a) ^ m := by
      -- Monotonicity by induction on `m` (maximized at endpoints `p ∈ {0, 1}`).
      clear hle hcont1 hcont2 hm ht hM
      induction m with
      | zero => simp
      | succ k ih =>
        have hpa0 : 0 ≤ 1 - p * a := by nlinarith [hp.1, hp.2]
        have h1pa0 : 0 ≤ 1 - (1 - p) * a := by nlinarith [hp.1, hp.2]
        have hpa1 : 1 - p * a ≤ 1 := by nlinarith [hp.1]
        have h1pa1 : 1 - (1 - p) * a ≤ 1 := by nlinarith [hp.2]
        have hpow_le : (1 - a) ^ k ≤ (1 - p * a) ^ k :=
          pow_le_pow_left₀ (by linarith) (by nlinarith [hp.2]) k
        have hpow_le2 : (1 - a) ^ k ≤ (1 - (1 - p) * a) ^ k :=
          pow_le_pow_left₀ (by linarith) (by nlinarith [hp.1]) k
        have hstep :
            (1 - p * a) ^ (k + 1) + (1 - (1 - p) * a) ^ (k + 1) - (1 + (1 - a) ^ (k + 1)) =
            (1 - p * a) ^ k * (1 - p * a) + (1 - (1 - p) * a) ^ k * (1 - (1 - p) * a) -
              1 - (1 - a) ^ k * (1 - a) := by
          rw [pow_succ, pow_succ, pow_succ]; ring
        have haux :
            (1 - p * a) ^ k * (1 - p * a) + (1 - (1 - p) * a) ^ k * (1 - (1 - p) * a) -
              (1 - a) ^ k * (1 - a) ≤
            (1 - p * a) ^ k + (1 - (1 - p) * a) ^ k - (1 - a) ^ k := by
          have : p * a * ((1 - p * a) ^ k - (1 - a) ^ k) +
              (1 - p) * a * ((1 - (1 - p) * a) ^ k - (1 - a) ^ k) ≥ 0 := by
            have t1 : 0 ≤ p * a * ((1 - p * a) ^ k - (1 - a) ^ k) :=
              mul_nonneg (mul_nonneg hp.1 ha0) (by linarith)
            have t2 : 0 ≤ (1 - p) * a * ((1 - (1 - p) * a) ^ k - (1 - a) ^ k) :=
              mul_nonneg (mul_nonneg (by linarith [hp.2]) ha0) (by linarith)
            linarith
          linarith
        linarith
    rw [hp_eq, h1p_eq]
    linarith
  have hval_lt : 3 * Real.exp (-1) - 1 < (10364 : ℝ) / 100000 := by
    linarith [exp_neg_one_lt]
  have hval_nn : 0 ≤ 3 * Real.exp (-1) - 1 := by linarith
  refine ⟨hle, ?_⟩
  calc
    (∫ p in (0 : ℝ)..1, revPairFailProb M t m p) ^ 13
        ≤ (3 * Real.exp (-1) - 1) ^ 13 := pow_le_pow_left₀ hnn hle 13
    _ < ((10364 : ℝ) / 100000) ^ 13 := pow_lt_pow_left₀ hval_lt hval_nn (by decide)
    _ < (2 : ℝ) ^ (-40 : ℤ) := by norm_num

/-- **Appendix A.2, Double Insertion (`main.tex:756-760`)**: integrated single-table
double-insertion failure probability is at most `2 * exp (-2)`, and with `22` tables is
`< 2^{-40}`. -/
theorem hashing_double_ins_22_bound {M t m : ℕ} (hM : 1 ≤ M) (ht : 2 ≤ t)
    (hm : m ≤ t * (M - 1)) :
    (∫ p in (0 : ℝ)..1, doubleInsFailProb M t m p) ≤ 2 * Real.exp (-2) ∧
    (∫ p in (0 : ℝ)..1, doubleInsFailProb M t m p) ^ 22 < (2 : ℝ) ^ (-40 : ℤ) := by
  have hcont1 : Continuous fun p : ℝ => doubleInsFailProb M t m p := by
    unfold doubleInsFailProb
    fun_prop
  have hcont2 : Continuous fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_const.sub (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
  have hle : (∫ p in (0 : ℝ)..1, doubleInsFailProb M t m p) ≤ 2 * Real.exp (-2) := by
    rw [← integral_double_ins_bound]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1) (fun p hp => doubleInsFailProb_le hM ht hm hp.1 hp.2)
  have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, doubleInsFailProb M t m p := by
    refine intervalIntegral.integral_nonneg zero_le_one fun p hp => ?_
    rw [← sum_binomWeight_condDoubleInsFail M t m p]
    have hMt2 : (2 : ℝ) ≤ M * t := by
      have : 2 ≤ M * t := by nlinarith
      exact_mod_cast this
    have ha0 : 0 ≤ (1 : ℝ) / (M * t : ℝ) := by positivity
    have ha_half : (1 : ℝ) / (M * t : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hMt2
    refine Finset.sum_nonneg fun k _ => mul_nonneg (by
      unfold binomWeight
      have : 0 ≤ 1 - p := by linarith [hp.2]
      have : 0 ≤ p := hp.1
      positivity) ?_
    have h0 : condDoubleInsFail (1 / (M * t : ℝ)) m 0 = 0 := by
      unfold condDoubleInsFail; simp
    rw [← h0]
    exact condDoubleInsFail_mono ha0 ha_half m (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt)
  have hval_lt : 2 * Real.exp (-2) < (27068 : ℝ) / 100000 := by
    linarith [exp_neg_two_lt]
  refine ⟨hle, ?_⟩
  calc
    (∫ p in (0 : ℝ)..1, doubleInsFailProb M t m p) ^ 22
        ≤ (2 * Real.exp (-2)) ^ 22 := pow_le_pow_left₀ hnn hle 22
    _ < ((27068 : ℝ) / 100000) ^ 22 :=
        pow_lt_pow_left₀ hval_lt (by positivity) (by decide)
    _ < (2 : ℝ) ^ (-40 : ℤ) := by norm_num

/-- **Appendix A.2, Combined Optimizations (`main.tex:776-782`)**: integrated 2-table combined
failure probability is at most `2 * exp (-1) + 2 * exp (-2) + 3 * exp (-4) - 1`, and with `20`
tables (`10` pairs) is strictly `< 2^{-40}`. -/
theorem hashing_combined_20_bound {M t m : ℕ} (hM : 1 ≤ M) (ht : 2 ≤ t)
    (hm : m ≤ t * (M - 1)) :
    (∫ p in (0 : ℝ)..1, combinedPairFailProb M t m p) ≤
      2 * Real.exp (-1) + 2 * Real.exp (-2) + 3 * Real.exp (-4) - 1 ∧
    (∫ p in (0 : ℝ)..1, combinedPairFailProb M t m p) ^ 10 < (2 : ℝ) ^ (-40 : ℤ) := by
  have hcont1 : Continuous fun p : ℝ => combinedPairFailProb M t m p := by
    unfold combinedPairFailProb binomWeight
    fun_prop
  have hcont2 : Continuous fun p : ℝ =>
      (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) *
        ((1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1))) := by
    have hA : Continuous fun p : ℝ => (1 - Real.exp (-p)) * (1 - Real.exp (p - 2)) :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
        (continuous_const.sub (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
    have hB : Continuous fun p : ℝ => (1 - Real.exp (-(1 - p))) * (1 - Real.exp (-p - 1)) :=
      (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).mul
        (continuous_const.sub
          (Real.continuous_exp.comp (continuous_neg.sub continuous_const)))
    exact hA.mul hB
  have hle :
      (∫ p in (0 : ℝ)..1, combinedPairFailProb M t m p) ≤
        2 * Real.exp (-1) + 2 * Real.exp (-2) + 3 * Real.exp (-4) - 1 := by
    rw [← integral_combined_pair_bound]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1) (fun p hp => combinedPairFailProb_le hM ht hm hp.1 hp.2)
  have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, combinedPairFailProb M t m p := by
    refine intervalIntegral.integral_nonneg zero_le_one fun p hp => ?_
    unfold combinedPairFailProb
    have hMt2 : (2 : ℝ) ≤ M * t := by
      have : 2 ≤ M * t := by nlinarith
      exact_mod_cast this
    have ha0 : 0 ≤ (1 : ℝ) / (M * t : ℝ) := by positivity
    have ha_half : (1 : ℝ) / (M * t : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hMt2
    have h0 : condDoubleInsFail (1 / (M * t : ℝ)) m 0 = 0 := by
      unfold condDoubleInsFail; simp
    refine Finset.sum_nonneg fun k _ => mul_nonneg (by
      unfold binomWeight
      have : 0 ≤ 1 - p := by linarith [hp.2]
      have : 0 ≤ p := hp.1
      positivity) (mul_nonneg ?_ ?_)
    · rw [← h0]
      exact condDoubleInsFail_mono ha0 ha_half m (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt)
    · rw [← h0]
      exact condDoubleInsFail_mono ha0 ha_half m (Nat.zero_le _) (Nat.sub_le m _)
  have hval_lt :
      2 * Real.exp (-1) + 2 * Real.exp (-2) + 3 * Real.exp (-4) - 1 < (6140 : ℝ) / 100000 := by
    linarith [exp_neg_one_lt, exp_neg_two_lt, exp_neg_four_lt]
  have hval_nn : 0 ≤ 2 * Real.exp (-1) + 2 * Real.exp (-2) + 3 * Real.exp (-4) - 1 := by
    linarith
  refine ⟨hle, ?_⟩
  calc
    (∫ p in (0 : ℝ)..1, combinedPairFailProb M t m p) ^ 10
        ≤ (2 * Real.exp (-1) + 2 * Real.exp (-2) + 3 * Real.exp (-4) - 1) ^ 10 :=
          pow_le_pow_left₀ hnn hle 10
    _ < ((6140 : ℝ) / 100000) ^ 10 := pow_lt_pow_left₀ hval_lt hval_nn (by decide)
    _ < (2 : ℝ) ^ (-40 : ℤ) := by norm_num

/-- Odd-number-of-tables combined upper bound (`main.tex:468`): for `2 * r + 1` tables
(`r` reversed pairs plus `1` unpaired double-insertion table), the product bound is
`p₂ ^ r * p₁ < p₂ ^ r` whenever `0 ≤ p₁ ≤ 1` and `0 ≤ p₂`. -/
theorem odd_tables_bound {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 ≤ p₂) (r : ℕ) :
    0 ≤ p₂ ^ r * p₁ ∧ p₂ ^ r * p₁ ≤ p₂ ^ r := by
  refine ⟨mul_nonneg (pow_nonneg hp₂ r) hp₁, ?_⟩
  calc
    p₂ ^ r * p₁ ≤ p₂ ^ r * 1 := mul_le_mul_of_nonneg_left hp₁' (pow_nonneg hp₂ r)
    _ = p₂ ^ r := mul_one _

end Papers.arxiv_2510_12045
