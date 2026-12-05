module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23989.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Tight Construction of Bounded-`γ₂` Boolean Matrices (Section 6 and Theorem 1.4)

This module formalizes Section 6 and **Theorem 1.4**
(`prop:construction`) of Balla, Hambardzumyan, and Tomon (`arXiv:2506.23989`):

* `prop_construction` (**Theorem 1.4**, `prop:construction`): for every `γ ≥ 3` and every
  sufficiently large `n ≥ N₀(γ)`, there exists an `n × n` Boolean matrix `M` such that
  `gamma2 M ≤ γ` and `M` contains no `t × t` all-zeros or all-ones submatrix with
  `t > n * 2 ^ (-γ + 3)`.

The proof samples a random `ℓ`-uniform hypergraph (`ℓ = ⌊γ⌋ ≥ 3`) on `Fin k` under the exact
finite product Bernoulli distribution with parameter `p = k ^ (3 / 2 - ℓ)`, combines Chebyshev's
inequality, Markov's inequality on intersecting pairs, and the multiplicative Chernoff + union
bound over `(k / 2)`-subsets, removes one hyperedge from each pair intersecting in `≥ 2` vertices,
and forms the disjointness/single-intersection matrix `M = U * V`.
-/

public section

open scoped BigOperators
open PaperLib PaperLib.Matrix

namespace Papers.arxiv_2506_23989

/-! ### Exact finite product Bernoulli measure on `ι → Bool` -/

/-- Product Bernoulli(`p`) weight `∏ a, (if ω a then p else 1 - p)` on `ι → Bool`. -/
private def bernWeight {ι : Type*} [Fintype ι] (p : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ a : ι, if ω a then p else 1 - p

private noncomputable local instance instFintypeBoolFun {ι : Type*} [Fintype ι] :
    Fintype (ι → Bool) := by
  classical exact Pi.instFintype

private theorem bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : ι → Bool) :
    0 ≤ bernWeight p ω :=
  Finset.prod_nonneg fun a _ ↦ by cases ω a <;> simp <;> linarith

/-- Master generating-function identity for product Bernoulli(`p`):
`∑ ω, bernWeight p ω * ∏ a, (if a ∈ S ∧ ω a then c else 1) = (p * c + (1 - p)) ^ S.card`. -/
private theorem sum_bernWeight_mul_prod {ι : Type*} [Fintype ι]
    (p c : ℝ) (S : Finset ι) :
    (∑ ω : ι → Bool, bernWeight p ω * ∏ a ∈ S, (if ω a then c else 1)) =
      (p * c + (1 - p)) ^ S.card := by
  classical
  let g : ι → Bool → ℝ := fun a b ↦
    (if b then p else 1 - p) * (if a ∈ S then (if b then c else 1) else 1)
  have hterm : ∀ ω : ι → Bool,
      bernWeight p ω * (∏ a ∈ S, if ω a then c else 1) = ∏ a : ι, g a (ω a) := fun ω ↦ by
    simp only [g, Finset.prod_mul_distrib, bernWeight]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ S) fun a _ ha ↦ by simp [ha]]
    exact Finset.prod_congr rfl fun a ha ↦ by simp [ha]
  simp_rw [hterm]
  have hprod : (∑ f : ι → Bool, ∏ a : ι, g a (f a)) = ∏ a : ι, ∑ b : Bool, g a b := by
    simpa using (Fintype.prod_sum g).symm
  rw [hprod, show (∏ a : ι, ∑ b : Bool, g a b) =
      ∏ a : ι, (if a ∈ S then p * c + (1 - p) else 1) from
    Finset.prod_congr rfl fun a _ ↦ by
      rw [Fintype.sum_bool]
      by_cases ha : a ∈ S <;> simp [g, ha]]
  rw [← Finset.prod_subset (Finset.subset_univ S) fun a _ ha ↦ by simp [ha],
    show (∏ a ∈ S, if a ∈ S then p * c + (1 - p) else 1) = ∏ _a ∈ S, (p * c + (1 - p)) from
      Finset.prod_congr rfl fun a ha ↦ by simp [ha],
    Finset.prod_const]

private theorem sum_bernWeight {ι : Type*} [Fintype ι] (p : ℝ) :
    (∑ ω : ι → Bool, bernWeight p ω) = 1 := by
  classical
  simpa using sum_bernWeight_mul_prod (ι := ι) p 1 ∅

private theorem sum_bernWeight_ind {ι : Type*} [Fintype ι] (p : ℝ) (a : ι) :
    (∑ ω : ι → Bool, bernWeight p ω * (if ω a then (1 : ℝ) else 0)) = p := by
  classical
  have h0 := sum_bernWeight_mul_prod p 0 ({a} : Finset ι)
  simp only [Finset.prod_singleton, Finset.card_singleton, pow_one, mul_zero, zero_add] at h0
  have hsum : (∑ ω : ι → Bool, bernWeight p ω * (if ω a then (1 : ℝ) else 0)) +
      (∑ ω : ι → Bool, bernWeight p ω * (if ω a then (0 : ℝ) else 1)) =
      ∑ ω : ι → Bool, bernWeight p ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by cases ω a <;> simp
  rw [h0, sum_bernWeight] at hsum; linarith

private theorem sum_bernWeight_ind_pair {ι : Type*} [Fintype ι] (p : ℝ) {a b : ι} (hab : a ≠ b) :
    (∑ ω : ι → Bool, bernWeight p ω * (if ω a = true ∧ ω b = true then (1 : ℝ) else 0)) =
      p ^ 2 := by
  classical
  have h0 := sum_bernWeight_mul_prod p 0 ({a, b} : Finset ι)
  simp_rw [Finset.prod_pair hab] at h0
  rw [Finset.card_pair hab] at h0
  simp only [mul_zero, zero_add] at h0
  have ha := sum_bernWeight_ind p a
  have hb := sum_bernWeight_ind p b
  have hs := sum_bernWeight (ι := ι) p
  have hlin : (∑ ω : ι → Bool, bernWeight p ω * (if ω a = true ∧ ω b = true then (1 : ℝ) else 0)) =
      (∑ ω : ι → Bool, bernWeight p ω * ((if ω a then 0 else 1) * (if ω b then 0 else 1))) +
      (∑ ω : ι → Bool, bernWeight p ω * (if ω a then 1 else 0)) +
      (∑ ω : ι → Bool, bernWeight p ω * (if ω b then 1 else 0)) -
      (∑ ω : ι → Bool, bernWeight p ω) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    cases ω a <;> cases ω b <;> simp
  rw [hlin, h0, ha, hb, hs]; ring

/-- Markov's inequality for a nonnegative function on `ι → Bool` under `bernWeight p`. -/
private theorem bern_markov {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) (hf : ∀ ω, 0 ≤ f ω) {B : ℝ} (hB : 0 < B)
    [DecidablePred fun ω ↦ B ≤ f ω] :
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ B ≤ f ω), bernWeight p ω) ≤
      (∑ ω : ι → Bool, bernWeight p ω * f ω) / B := by
  rw [le_div_iff₀ hB, Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ B ≤ f ω), bernWeight p ω * B
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ B ≤ f ω), bernWeight p ω * f ω :=
        Finset.sum_le_sum fun ω hω ↦
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (bernWeight_nonneg hp0 hp1 ω)
    _ ≤ ∑ ω : ι → Bool, bernWeight p ω * f ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun ω _ _ ↦ mul_nonneg (bernWeight_nonneg hp0 hp1 ω) (hf ω)

/-- Variance of total count `X(ω) = |{a | ω a}|` is `|ι| * p * (1 - p) ≤ p * |ι|`. -/
private theorem bern_variance_count_le {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) :
    (∑ ω : ι → Bool, bernWeight p ω *
      (((Finset.univ.filter fun a : ι ↦ ω a = true).card : ℝ) - p * Fintype.card ι) ^ 2) ≤
      p * (Fintype.card ι : ℝ) := by
  classical
  have hX : ∀ ω : ι → Bool,
      ((Finset.univ.filter fun a : ι ↦ ω a = true).card : ℝ) - p * Fintype.card ι =
      ∑ a : ι, ((if ω a then (1 : ℝ) else 0) - p) := fun ω ↦ by
    simp [Finset.sum_boole, Finset.sum_sub_distrib, mul_comm p]
  have hcov : ∀ a b : ι,
      (∑ ω : ι → Bool, bernWeight p ω *
        (((if ω a then (1 : ℝ) else 0) - p) * ((if ω b then (1 : ℝ) else 0) - p))) =
      if a = b then p * (1 - p) else 0 := fun a b ↦ by
    have hexp : ∀ ω : ι → Bool,
        bernWeight p ω * (((if ω a then (1 : ℝ) else 0) - p) * ((if ω b then 1 else 0) - p)) =
        bernWeight p ω * (if ω a = true ∧ ω b = true then 1 else 0) -
        p * (bernWeight p ω * (if ω a then 1 else 0)) -
        p * (bernWeight p ω * (if ω b then 1 else 0)) +
        p ^ 2 * bernWeight p ω := fun ω ↦ by
      cases ω a <;> cases ω b <;> simp <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_bernWeight_ind, sum_bernWeight]
    by_cases hab : a = b
    · subst hab
      have hdiag : (∑ ω : ι → Bool, bernWeight p ω * (if ω a = true ∧ ω a = true then (1 : ℝ)
          else 0)) = p := by simpa using sum_bernWeight_ind p a
      rw [hdiag]; simp; ring
    · rw [sum_bernWeight_ind_pair p hab]; simp [hab]; ring
  have heq : (∑ ω : ι → Bool, bernWeight p ω *
      (((Finset.univ.filter fun a : ι ↦ ω a = true).card : ℝ) - p * Fintype.card ι) ^ 2) =
      (Fintype.card ι : ℝ) * (p * (1 - p)) := by
    simp_rw [hX, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ a : ι, ∑ ω : ι → Bool, ∑ b : ι, bernWeight p ω *
            (((if ω a then (1 : ℝ) else 0) - p) * ((if ω b then 1 else 0) - p))
        = ∑ a : ι, ∑ b : ι, if a = b then p * (1 - p) else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ hcov a b
      _ = (Fintype.card ι : ℝ) * (p * (1 - p)) := by simp
  rw [heq]
  have hp_sub : p * (1 - p) ≤ p := by nlinarith
  calc (Fintype.card ι : ℝ) * (p * (1 - p))
      ≤ (Fintype.card ι : ℝ) * p := mul_le_mul_of_nonneg_left hp_sub (Nat.cast_nonneg _)
    _ = p * (Fintype.card ι : ℝ) := mul_comm _ _

/-- Multiplicative Chernoff tail bound `ℙ(Z_S ≥ (3 / 2) * μ) ≤ exp (-(μ / 30))` whenever
`p * S.card ≤ μ`. -/
private theorem bern_chernoff_three_halves {ι : Type*} [Fintype ι]
    {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) (hμ0 : 0 < μ)
    (hμ : p * (S.card : ℝ) ≤ μ)
    [DecidablePred fun ω : ι → Bool ↦ (3 / 2 : ℝ) * μ ≤
      ((S.filter fun a ↦ ω a = true).card : ℝ)] :
    (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦
      (3 / 2 : ℝ) * μ ≤ ((S.filter fun a ↦ ω a = true).card : ℝ)), bernWeight p ω) ≤
      Real.exp (-(μ / 30)) := by
  classical
  let f : (ι → Bool) → ℝ := fun ω ↦ ∏ a ∈ S, if ω a then (2 : ℝ) else 1
  have hf_eq : ∀ ω, f ω = (2 : ℝ) ^ ((S.filter fun a ↦ ω a = true).card : ℝ) := fun ω ↦ by
    have h1 : f ω = ∏ a ∈ S.filter (fun a ↦ ω a = true), (2 : ℝ) :=
      (Finset.prod_subset (Finset.filter_subset _ S) fun a ha hna ↦ by
        have : ¬ ω a = true := fun h ↦ hna (Finset.mem_filter.mpr ⟨ha, h⟩)
        simp [this]).symm.trans (Finset.prod_congr rfl fun a ha ↦ by
        simp [(Finset.mem_filter.mp ha).2])
    rw [h1, Finset.prod_const, Real.rpow_natCast]
  let E₁ : Finset (ι → Bool) := Finset.univ.filter fun ω : ι → Bool ↦
    (3 / 2 : ℝ) * μ ≤ ((S.filter fun a ↦ ω a = true).card : ℝ)
  let E₂ : Finset (ι → Bool) := Finset.univ.filter fun ω ↦ (2 : ℝ) ^ ((3 / 2 : ℝ) * μ) ≤ f ω
  have h12 : (∑ ω ∈ E₁, bernWeight p ω) ≤ ∑ ω ∈ E₂, bernWeight p ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
      (hf_eq ω).symm ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (Finset.mem_filter.mp hω).2⟩)
      fun ω _ _ ↦ bernWeight_nonneg hp0 hp1 ω
  have hmgf : (∑ ω : ι → Bool, bernWeight p ω * f ω) ≤ Real.exp μ := by
    rw [sum_bernWeight_mul_prod p 2 S, show p * 2 + (1 - p) = p + 1 by ring]
    calc (p + 1) ^ S.card ≤ (Real.exp p) ^ S.card :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp p) _
      _ = Real.exp ((S.card : ℝ) * p) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp μ := Real.exp_le_exp.mpr (by linarith)
  have hlog2 : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhead : (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦
      (3 / 2 : ℝ) * μ ≤ ((S.filter fun a ↦ ω a = true).card : ℝ)), bernWeight p ω) =
      ∑ ω ∈ E₁, bernWeight p ω := Finset.sum_congr (by ext ω; simp [E₁]) fun _ _ ↦ rfl
  rw [hhead]
  calc (∑ ω ∈ E₁, bernWeight p ω)
      ≤ ∑ ω ∈ E₂, bernWeight p ω := h12
    _ ≤ (∑ ω : ι → Bool, bernWeight p ω * f ω) / (2 : ℝ) ^ ((3 / 2 : ℝ) * μ) :=
        bern_markov hp0 hp1 f (fun ω ↦ by rw [hf_eq]; positivity) (by positivity)
    _ ≤ Real.exp μ / Real.exp (Real.log 2 * ((3 / 2 : ℝ) * μ)) := by
        rw [← Real.rpow_def_of_pos two_pos]
        exact div_le_div_of_nonneg_right hmgf (by positivity)
    _ = Real.exp (μ - (3 / 2 : ℝ) * Real.log 2 * μ) := by rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(μ / 30)) := Real.exp_le_exp.mpr (by nlinarith)

/-! ### Combinatorial binomial & intersecting-pair estimates -/

private theorem choose_real_bounds {k ℓ : ℕ} (hk : 2 * ℓ ≤ k) :
    ((k : ℝ) / 2) ^ ℓ / (ℓ.factorial : ℝ) ≤ (k.choose ℓ : ℝ) ∧
      (k.choose ℓ : ℝ) ≤ (k : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
  have hfac : (0 : ℝ) < ℓ.factorial := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  have hdesc : (k.choose ℓ : ℝ) * ℓ.factorial = ∏ j ∈ Finset.range ℓ, ((k - j : ℕ) : ℝ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose k ℓ
    rw [Nat.descFactorial_eq_prod_range, mul_comm] at this
    exact_mod_cast this.symm
  refine ⟨(div_le_iff₀ hfac).mpr ?_, (le_div_iff₀ hfac).mpr ?_⟩
  · have hpow_eq : ((k : ℝ) / 2) ^ ℓ = ∏ _j ∈ Finset.range ℓ, ((k : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hdesc, hpow_eq]
    gcongr with j hj
    have hjlt : j < ℓ := Finset.mem_range.mp hj
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub (by omega)
    rw [hcast]
    have : (2 * j : ℝ) ≤ k := by exact_mod_cast (show 2 * j ≤ k by omega)
    linarith
  · rw [hdesc]
    have : (k.descFactorial ℓ : ℝ) ≤ (k : ℝ) ^ ℓ := by exact_mod_cast Nat.descFactorial_le_pow k ℓ
    rwa [Nat.descFactorial_eq_prod_range, Nat.cast_prod] at this

private theorem choose_half_le {k ℓ : ℕ} :
    ((k / 2).choose ℓ : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) * (k.choose ℓ : ℝ) := by
  by_cases hlt : k / 2 < ℓ
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]; positivity
  have hle : ℓ ≤ k / 2 := Nat.le_of_not_lt hlt
  have hfac : (0 : ℝ) < ℓ.factorial := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hd1 : (2 : ℝ) ^ ℓ * (((k / 2).choose ℓ : ℝ) * ℓ.factorial) =
      ∏ j ∈ Finset.range ℓ, (2 * ((k / 2 - j : ℕ) : ℝ)) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose (k / 2) ℓ).symm
    rw [Nat.descFactorial_eq_prod_range, mul_comm] at h
    have h' : ((k / 2).choose ℓ : ℝ) * ℓ.factorial =
        ∏ j ∈ Finset.range ℓ, ((k / 2 - j : ℕ) : ℝ) := by exact_mod_cast h
    rw [h', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hd2 : (k.choose ℓ : ℝ) * ℓ.factorial = ∏ j ∈ Finset.range ℓ, ((k - j : ℕ) : ℝ) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose k ℓ).symm
    rw [Nat.descFactorial_eq_prod_range, mul_comm] at h
    exact_mod_cast h
  have hprod : (2 : ℝ) ^ ℓ * (((k / 2).choose ℓ : ℝ) * ℓ.factorial) ≤
      (k.choose ℓ : ℝ) * ℓ.factorial := by
    rw [hd1, hd2]
    gcongr with j hj
    have hjlt : j < ℓ := Finset.mem_range.mp hj
    exact_mod_cast (show 2 * (k / 2 - j) ≤ k - j by omega)
  have h1 : (2 : ℝ) ^ ℓ * ((k / 2).choose ℓ : ℝ) ≤ (k.choose ℓ : ℝ) :=
    le_of_mul_le_mul_right (by linarith) hfac
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
  exact (le_inv_mul_iff₀ hpow).mpr h1

private theorem choose_succ_le_eleven_tenths {k ℓ : ℕ} (hk : 11 * ℓ ≤ k) :
    ((k + 1).choose ℓ : ℝ) ≤ (11 / 10 : ℝ) * (k.choose ℓ : ℝ) := by
  have hid : (k + 1).choose ℓ * (k + 1 - ℓ) = (k + 1) * k.choose ℓ := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (k + 1) ℓ
    have h2 := Nat.descFactorial_eq_factorial_mul_choose k ℓ
    have h3 : (k + 1).descFactorial ℓ * (k + 1 - ℓ) = (k + 1) * k.descFactorial ℓ := by
      rw [mul_comm, ← Nat.descFactorial_succ (k + 1) ℓ, Nat.succ_descFactorial_succ k ℓ]
    have h4 : ℓ.factorial * ((k + 1).choose ℓ * (k + 1 - ℓ)) =
        ℓ.factorial * ((k + 1) * k.choose ℓ) := by
      calc ℓ.factorial * ((k + 1).choose ℓ * (k + 1 - ℓ))
          = (k + 1).descFactorial ℓ * (k + 1 - ℓ) := by rw [← mul_assoc, ← h1]
        _ = (k + 1) * k.descFactorial ℓ := h3
        _ = ℓ.factorial * ((k + 1) * k.choose ℓ) := by rw [h2]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos ℓ) h4
  have hid' : ((k + 1).choose ℓ : ℝ) * ((k : ℝ) + 1 - ℓ) = ((k : ℝ) + 1) * (k.choose ℓ : ℝ) := by
    have hsub : ((k + 1 - ℓ : ℕ) : ℝ) = (k : ℝ) + 1 - ℓ := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hsub]; exact_mod_cast hid
  have hpos : (0 : ℝ) < (k : ℝ) + 1 - ℓ := by
    have : (ℓ : ℝ) ≤ k := by exact_mod_cast (show ℓ ≤ k by omega)
    linarith
  have hkℓ : (11 : ℝ) * ℓ ≤ k := by exact_mod_cast hk
  have hmul : ((k + 1).choose ℓ : ℝ) * ((k : ℝ) + 1 - ℓ) ≤
      ((11 / 10 : ℝ) * (k.choose ℓ : ℝ)) * ((k : ℝ) + 1 - ℓ) := by
    rw [hid']
    have hcoef : (k : ℝ) + 1 ≤ (11 / 10 : ℝ) * ((k : ℝ) + 1 - ℓ) := by linarith
    calc ((k : ℝ) + 1) * (k.choose ℓ : ℝ)
        ≤ (11 / 10 : ℝ) * ((k : ℝ) + 1 - ℓ) * (k.choose ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
      _ = (11 / 10 : ℝ) * (k.choose ℓ : ℝ) * ((k : ℝ) + 1 - ℓ) := by ring
  exact le_of_mul_le_mul_right hmul hpos

/-- Number of pairs `(A, B)` of `ℓ`-subsets of `Fin k` with `|A ∩ B| ≥ 2` is at most
`k ^ (2 * ℓ - 2)` (for `ℓ ≥ 2`). -/
private theorem card_pairs_inter_ge_two_le (k : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let U : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard ℓ
    ((U ×ˢ U).filter fun p ↦ 2 ≤ (p.1 ∩ p.2).card).card ≤ k ^ (2 * ℓ - 2) := by
  intro U
  by_cases hk0 : k = 0
  · subst hk0
    have hU0 : U = ∅ := by
      ext A; simp only [U, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
      intro ⟨_, hc⟩; have h0 := A.card_le_univ; rw [Fintype.card_fin] at h0; omega
    simp [hU0, show 2 * ℓ - 2 ≠ 0 by omega]
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0)
  let V : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard (ℓ - 2)
  let S := (U ×ˢ U).filter fun p ↦ 2 ≤ (p.1 ∩ p.2).card
  let x₁ : Finset (Fin k) × Finset (Fin k) → Fin k := fun p ↦
    if h : (p.1 ∩ p.2).Nonempty then (p.1 ∩ p.2).min' h else Classical.arbitrary (Fin k)
  let x₂ : Finset (Fin k) × Finset (Fin k) → Fin k := fun p ↦
    let J := (p.1 ∩ p.2).erase (x₁ p)
    if h : J.Nonempty then J.min' h else Classical.arbitrary (Fin k)
  let φ : Finset (Fin k) × Finset (Fin k) →
      (Fin k × Fin k) × (Finset (Fin k) × Finset (Fin k)) :=
    fun p ↦ ((x₁ p, x₂ p), ((p.1.erase (x₁ p)).erase (x₂ p), (p.2.erase (x₁ p)).erase (x₂ p)))
  have hmem : ∀ p ∈ S, x₁ p ∈ p.1 ∩ p.2 ∧ x₂ p ∈ (p.1 ∩ p.2).erase (x₁ p) := fun p hp ↦ by
    have h2 : 2 ≤ (p.1 ∩ p.2).card := (Finset.mem_filter.mp hp).2
    have hne1 : (p.1 ∩ p.2).Nonempty := Finset.card_pos.mp (by omega)
    have hx1 : x₁ p ∈ p.1 ∩ p.2 := by simp [x₁, hne1, Finset.min'_mem]
    have hne2 : ((p.1 ∩ p.2).erase (x₁ p)).Nonempty :=
      Finset.card_pos.mp (by have := Finset.card_erase_add_one hx1; omega)
    exact ⟨hx1, by simp [x₂, hne2, Finset.min'_mem]⟩
  let W : Finset ((Fin k × Fin k) × (Finset (Fin k) × Finset (Fin k))) :=
    (Finset.univ ×ˢ Finset.univ) ×ˢ (V ×ˢ V)
  have hmaps : ∀ p ∈ S, φ p ∈ W := fun p hp ↦ by
    obtain ⟨hU, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hU
    obtain ⟨hx1, hx2⟩ := hmem p hp
    have hx1A := (Finset.mem_inter.mp hx1).1
    have hx1B := (Finset.mem_inter.mp hx1).2
    have hne12 := Finset.ne_of_mem_erase hx2
    have hx2_in := Finset.mem_of_mem_erase hx2
    have hx2A : x₂ p ∈ p.1.erase (x₁ p) :=
      Finset.mem_erase.mpr ⟨hne12, (Finset.mem_inter.mp hx2_in).1⟩
    have hx2B : x₂ p ∈ p.2.erase (x₁ p) :=
      Finset.mem_erase.mpr ⟨hne12, (Finset.mem_inter.mp hx2_in).2⟩
    have hc1 : ((p.1.erase (x₁ p)).erase (x₂ p)).card = ℓ - 2 := by
      have a := Finset.card_erase_add_one hx2A
      have b := Finset.card_erase_add_one hx1A
      have c := (Finset.mem_powersetCard.mp hp1).2; omega
    have hc2 : ((p.2.erase (x₁ p)).erase (x₂ p)).card = ℓ - 2 := by
      have a := Finset.card_erase_add_one hx2B
      have b := Finset.card_erase_add_one hx1B
      have c := (Finset.mem_powersetCard.mp hp2).2; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc1⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc2⟩⟩⟩
  have hinj : Set.InjOn φ (S : Set _) := fun p hp q hq heq ↦ by
    obtain ⟨hx1p, hx2p⟩ := hmem p hp
    obtain ⟨hx1q, hx2q⟩ := hmem q hq
    have h1 : x₁ p = x₁ q := congrArg (fun z ↦ z.1.1) heq
    have h2 : x₂ p = x₂ q := congrArg (fun z ↦ z.1.2) heq
    have hA : (p.1.erase (x₁ p)).erase (x₂ p) = (q.1.erase (x₁ q)).erase (x₂ q) :=
      congrArg (fun z ↦ z.2.1) heq
    have hB : (p.2.erase (x₁ p)).erase (x₂ p) = (q.2.erase (x₁ q)).erase (x₂ q) :=
      congrArg (fun z ↦ z.2.2) heq
    have recA : ∀ (r : Finset (Fin k) × Finset (Fin k))
        (h1r : x₁ r ∈ r.1 ∩ r.2) (h2r : x₂ r ∈ (r.1 ∩ r.2).erase (x₁ r)),
        insert (x₁ r) (insert (x₂ r) ((r.1.erase (x₁ r)).erase (x₂ r))) = r.1 ∧
        insert (x₁ r) (insert (x₂ r) ((r.2.erase (x₁ r)).erase (x₂ r))) = r.2 := by
      intro r h1r h2r
      have hne := Finset.ne_of_mem_erase h2r
      have h2' := Finset.mem_of_mem_erase h2r
      exact ⟨by rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp h2').1⟩),
                  Finset.insert_erase (Finset.mem_inter.mp h1r).1],
        by rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp h2').2⟩),
               Finset.insert_erase (Finset.mem_inter.mp h1r).2]⟩
    have rp := recA p hx1p hx2p
    have rq := recA q hx1q hx2q
    exact Prod.ext (by rw [← rp.1, hA, h1, h2, rq.1]) (by rw [← rp.2, hB, h1, h2, rq.2])
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  have hVle : V.card ≤ k ^ (ℓ - 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (Nat.descFactorial_eq_factorial_mul_choose k (ℓ - 2) ▸
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans (Nat.descFactorial_le_pow k (ℓ - 2))
  simp only [W, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  calc S.card ≤ (k * k) * (V.card * V.card) := hcard
    _ ≤ (k * k) * (k ^ (ℓ - 2) * k ^ (ℓ - 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hVle hVle)
    _ = k ^ (2 * ℓ - 2) := by
        rw [← pow_two, ← pow_add, ← pow_add]; congr 1; omega

/-- Number of pairs `(A, B)` of `ℓ`-subsets of `Fin k` with `|A ∩ B| = 1` is at most
`k ^ (2 * ℓ - 1)` (for `ℓ ≥ 1`). -/
private theorem card_pairs_inter_eq_one_le (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let U : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard ℓ
    ((U ×ˢ U).filter fun p ↦ (p.1 ∩ p.2).card = 1).card ≤ k ^ (2 * ℓ - 1) := by
  intro U
  by_cases hk0 : k = 0
  · subst hk0
    have hU0 : U = ∅ := by
      ext A; simp only [U, Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
      intro ⟨_, hc⟩; have h0 := A.card_le_univ; rw [Fintype.card_fin] at h0; omega
    simp [hU0, show 2 * ℓ - 1 ≠ 0 by omega]
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0)
  let V : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard (ℓ - 1)
  let S := (U ×ˢ U).filter fun p ↦ (p.1 ∩ p.2).card = 1
  let x₀ : Finset (Fin k) × Finset (Fin k) → Fin k := fun p ↦
    if h : (p.1 ∩ p.2).Nonempty then (p.1 ∩ p.2).min' h else Classical.arbitrary (Fin k)
  let φ : Finset (Fin k) × Finset (Fin k) → Fin k × (Finset (Fin k) × Finset (Fin k)) :=
    fun p ↦ (x₀ p, (p.1.erase (x₀ p), p.2.erase (x₀ p)))
  have hmem : ∀ p ∈ S, x₀ p ∈ p.1 ∩ p.2 := fun p hp ↦ by
    have hne : (p.1 ∩ p.2).Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hp).2]; norm_num)
    simp [x₀, hne, Finset.min'_mem]
  let W : Finset (Fin k × (Finset (Fin k) × Finset (Fin k))) := Finset.univ ×ˢ (V ×ˢ V)
  have hmaps : ∀ p ∈ S, φ p ∈ W := fun p hp ↦ by
    obtain ⟨hU, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hU
    have hx := Finset.mem_inter.mp (hmem p hp)
    have hc1 : (p.1.erase (x₀ p)).card = ℓ - 1 := by
      have a := Finset.card_erase_add_one hx.1
      have b := (Finset.mem_powersetCard.mp hp1).2; omega
    have hc2 : (p.2.erase (x₀ p)).card = ℓ - 1 := by
      have a := Finset.card_erase_add_one hx.2
      have b := (Finset.mem_powersetCard.mp hp2).2; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc1⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc2⟩⟩⟩
  have hinj : Set.InjOn φ (S : Set _) := fun p hp q hq heq ↦ by
    have hxp := Finset.mem_inter.mp (hmem p hp)
    have hxq := Finset.mem_inter.mp (hmem q hq)
    have hx : x₀ p = x₀ q := congrArg Prod.fst heq
    have hA : p.1.erase (x₀ p) = q.1.erase (x₀ q) := congrArg (fun z ↦ z.2.1) heq
    have hB : p.2.erase (x₀ p) = q.2.erase (x₀ q) := congrArg (fun z ↦ z.2.2) heq
    exact Prod.ext
      (by rw [← Finset.insert_erase hxp.1, hA, hx, Finset.insert_erase hxq.1])
      (by rw [← Finset.insert_erase hxp.2, hB, hx, Finset.insert_erase hxq.2])
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  have hVle : V.card ≤ k ^ (ℓ - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (Nat.descFactorial_eq_factorial_mul_choose k (ℓ - 1) ▸
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans (Nat.descFactorial_le_pow k (ℓ - 1))
  simp only [W, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  calc S.card ≤ k * (V.card * V.card) := hcard
    _ ≤ k * (k ^ (ℓ - 1) * k ^ (ℓ - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hVle hVle)
    _ = k ^ (2 * ℓ - 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1; omega

/-- Sample-and-delete lemma: for `ℓ ≥ 3` and sufficiently large `k`, there exists a family `F'` of
`ℓ`-subsets of `Fin k` with `(9 / 10) * E(k) ≤ |F'|`, all distinct pairs in `F'` intersecting in at
most `1` element, at most `10 * k ^ 2` ordered pairs intersecting in `1` element, and at most
`(3 / 2) * 2 ^ (-ℓ) * E(k)` members inside any `(k / 2)`-subset `T ⊆ Fin k`. -/
private theorem exists_good_hypergraph {ℓ k : ℕ} (hℓ : 3 ≤ ℓ)
    (hk1 : 11 * ℓ ≤ k)
    (hk2 : (600 * 4 ^ ℓ * ℓ.factorial : ℝ) ^ 2 ≤ (k : ℝ)) :
    let E : ℝ := (k : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * (k.choose ℓ : ℝ)
    ∃ F' : Finset (Finset (Fin k)),
      (∀ A ∈ F', A.card = ℓ) ∧
      (9 / 10 : ℝ) * E ≤ (F'.card : ℝ) ∧
      (∀ A ∈ F', ∀ B ∈ F', A ≠ B → (A ∩ B).card ≤ 1) ∧
      (((F' ×ˢ F').filter fun p ↦ (p.1 ∩ p.2).card = 1).card : ℝ) ≤ 10 * (k : ℝ) ^ 2 ∧
      (∀ T : Finset (Fin k), T.card = k / 2 →
        ((F'.filter fun A ↦ A ⊆ T).card : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) * E) := by
  classical
  intro E
  have hfac_ge1 : (1 : ℝ) ≤ ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have hsqrtk_ge : (600 : ℝ) * (4 : ℝ) ^ ℓ * ℓ.factorial ≤ √(k : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ (600 : ℝ) * (4 : ℝ) ^ ℓ * ℓ.factorial by positivity)]
    exact Real.sqrt_le_sqrt hk2
  have hk_ge : (600 : ℝ) ≤ k := by
    have : (600 : ℝ) ≤ √(k : ℝ) := by nlinarith
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)]
  have hk_pos : (0 : ℝ) < k := by linarith
  have hℓ3_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  let U : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard ℓ
  set p : ℝ := (k : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hk_pos _
  have hp_le1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hp0 : 0 ≤ p := hp_pos.le
  have hp_sq : p ^ 2 = (k : ℝ) ^ 3 / (k : ℝ) ^ (2 * ℓ) := by
    rw [← Real.rpow_natCast p 2, ← Real.rpow_mul hk_pos.le,
      show ((3 : ℝ) / 2 - (ℓ : ℝ)) * ((2 : ℕ) : ℝ) = (3 : ℝ) - ((2 * ℓ : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_sub hk_pos, Real.rpow_natCast]
    norm_cast
  have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * √(k : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring,
      Real.rpow_add hk_pos, Real.rpow_one]
  -- Lower bound on `E`: `E ≥ k * √k / (2 ^ ℓ * ℓ!) ≥ 600 * 2 ^ ℓ * k`.
  have hE_ge : (k : ℝ) * √(k : ℝ) / ((2 : ℝ) ^ ℓ * ℓ.factorial) ≤ E := by
    have hcb := (choose_real_bounds (show 2 * ℓ ≤ k by omega)).1
    calc (k : ℝ) * √(k : ℝ) / ((2 : ℝ) ^ ℓ * ℓ.factorial)
        = p * (((k : ℝ) / 2) ^ ℓ / ℓ.factorial) := by
          rw [div_pow, ← hk32, show p * ((k : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ / ℓ.factorial) =
            (p * (k : ℝ) ^ ℓ) / ((2 : ℝ) ^ ℓ * ℓ.factorial) by ring]
          congr 1
          rw [← Real.rpow_natCast (k : ℝ) ℓ, ← Real.rpow_add hk_pos]; congr 1; ring
      _ ≤ p * (k.choose ℓ : ℝ) := mul_le_mul_of_nonneg_left hcb hp0
  have hE_ge_600k : 600 * (2 : ℝ) ^ ℓ * (k : ℝ) ≤ E := by
    have h1 : 600 * (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * ℓ.factorial) ≤ √(k : ℝ) := by
      have : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (4 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
      nlinarith
    have h2 : 600 * (2 : ℝ) ^ ℓ * (k : ℝ) ≤
        (k : ℝ) * √(k : ℝ) / ((2 : ℝ) ^ ℓ * ℓ.factorial) := by
      rw [le_div_iff₀ (by positivity)]
      calc 600 * (2 : ℝ) ^ ℓ * (k : ℝ) * ((2 : ℝ) ^ ℓ * ℓ.factorial)
          = (k : ℝ) * (600 * (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * ℓ.factorial)) := by ring
        _ ≤ (k : ℝ) * √(k : ℝ) := mul_le_mul_of_nonneg_left h1 hk_pos.le
    exact h2.trans hE_ge
  have hE_pos : 0 < E := lt_of_lt_of_le (by positivity) hE_ge_600k
  have hU_card : Fintype.card U = k.choose ℓ := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Define the four bad events on `Ω = (U → Bool)`.
  let X : (U → Bool) → ℝ := fun ω ↦ ((Finset.univ.filter fun a : U ↦ ω a = true).card : ℝ)
  let P2 : Finset (U × U) := Finset.univ.filter fun q ↦ q.1 ≠ q.2 ∧ 2 ≤ (q.1.1 ∩ q.2.1).card
  let P1 : Finset (U × U) := Finset.univ.filter fun q ↦ (q.1.1 ∩ q.2.1).card = 1
  let Y : (U → Bool) → ℝ := fun ω ↦ ((P2.filter fun q ↦ ω q.1 = true ∧ ω q.2 = true).card : ℝ)
  let Y' : (U → Bool) → ℝ := fun ω ↦ ((P1.filter fun q ↦ ω q.1 = true ∧ ω q.2 = true).card : ℝ)
  let bad1 : Finset (U → Bool) := Finset.univ.filter fun ω ↦ X ω < (19 / 20 : ℝ) * E
  let bad2 : Finset (U → Bool) := Finset.univ.filter fun ω ↦ 10 * (k : ℝ) ≤ Y ω
  let bad3 : Finset (U → Bool) := Finset.univ.filter fun ω ↦ 10 * (k : ℝ) ^ 2 ≤ Y' ω
  let μ : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) * E
  have hμ_pos : 0 < μ := by positivity
  let halves : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard (k / 2)
  let badT : Finset (Fin k) → Finset (U → Bool) := fun T ↦
    Finset.univ.filter fun ω ↦ (3 / 2 : ℝ) * μ ≤
      (((Finset.univ.filter fun a : U ↦ a.1 ⊆ T).filter fun a ↦ ω a = true).card : ℝ)
  let bad4 : Finset (U → Bool) := halves.biUnion badT
  -- Bad 1: Chebyshev gives `ℙ(X < 19/20 E) ≤ 400 / E ≤ 1 / 10`.
  have hbad1 : (∑ ω ∈ bad1, bernWeight p ω) ≤ 1 / 10 := by
    have hsub : bad1 ⊆ Finset.univ.filter fun ω ↦ (E / 20) ^ 2 ≤ (X ω - E) ^ 2 := fun ω hω ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by nlinarith [(Finset.mem_filter.mp hω).2]⟩
    have hvar : (∑ ω : U → Bool, bernWeight p ω * (X ω - E) ^ 2) ≤ E := by
      have hv := bern_variance_count_le (ι := U) hp0
      rwa [hU_card] at hv
    calc (∑ ω ∈ bad1, bernWeight p ω)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ (E / 20) ^ 2 ≤ (X ω - E) ^ 2), bernWeight p ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ bernWeight_nonneg hp0 hp_le1 ω
      _ ≤ (∑ ω : U → Bool, bernWeight p ω * (X ω - E) ^ 2) / (E / 20) ^ 2 :=
          bern_markov hp0 hp_le1 _ (fun _ ↦ sq_nonneg _) (by positivity)
      _ ≤ E / (E / 20) ^ 2 := div_le_div_of_nonneg_right hvar (by positivity)
      _ = 400 / E := by field_simp [hE_pos.ne']; ring
      _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ hE_pos (by norm_num)]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
          nlinarith
  -- Expectation helper for pair counts `Y` and `Y'`.
  have hexp_pairs : ∀ Q : Finset (U × U), (∀ q ∈ Q, q.1 ≠ q.2) →
      (∑ ω : U → Bool, bernWeight p ω *
        ((Q.filter fun q ↦ ω q.1 = true ∧ ω q.2 = true).card : ℝ)) =
      (Q.card : ℝ) * p ^ 2 := fun Q hQne ↦ by
    have hrw : ∀ ω : U → Bool,
        bernWeight p ω * ((Q.filter fun q ↦ ω q.1 = true ∧ ω q.2 = true).card : ℝ) =
        ∑ q ∈ Q, bernWeight p ω * (if ω q.1 = true ∧ ω q.2 = true then 1 else 0) := fun ω ↦ by
      rw [← Finset.mul_sum, Finset.sum_boole]
    simp_rw [hrw]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun q hq ↦ sum_bernWeight_ind_pair p (hQne q hq),
      Finset.sum_const, nsmul_eq_mul]
  -- Bad 2: `𝔼[Y] = |P2| * p^2 ≤ k`, so `ℙ(Y ≥ 10 k) ≤ 1 / 10`.
  have hbad2 : (∑ ω ∈ bad2, bernWeight p ω) ≤ 1 / 10 := by
    have hP2c : P2.card ≤ k ^ (2 * ℓ - 2) := by
      refine le_trans ?_ (card_pairs_inter_ge_two_le k (by omega : 2 ≤ ℓ))
      refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.1, q.2.1))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩,
          (Finset.mem_filter.mp hq).2.2⟩)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
    have hEY : (∑ ω : U → Bool, bernWeight p ω * Y ω) ≤ k := by
      rw [hexp_pairs P2 fun q hq ↦ (Finset.mem_filter.mp hq).2.1, hp_sq]
      calc (P2.card : ℝ) * ((k : ℝ) ^ 3 / (k : ℝ) ^ (2 * ℓ))
          ≤ ((k : ℝ) ^ (2 * ℓ - 2)) * ((k : ℝ) ^ 3 / (k : ℝ) ^ (2 * ℓ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hP2c) (by positivity)
        _ = (k : ℝ) ^ ((2 * ℓ - 2) + 3) / (k : ℝ) ^ (2 * ℓ) := by
            rw [← mul_div_assoc, ← pow_add]
        _ = k := by
            rw [show 2 * ℓ - 2 + 3 = 2 * ℓ + 1 by omega, pow_succ,
              mul_div_cancel_left₀ _ (pow_ne_zero _ hk_pos.ne')]
    calc (∑ ω ∈ bad2, bernWeight p ω)
        ≤ (∑ ω : U → Bool, bernWeight p ω * Y ω) / (10 * k) :=
          bern_markov hp0 hp_le1 Y (fun _ ↦ Nat.cast_nonneg _) (by positivity)
      _ ≤ (k : ℝ) / (10 * k) := div_le_div_of_nonneg_right hEY (by positivity)
      _ = 1 / 10 := by field_simp [hk_pos.ne']
  -- Bad 3: `𝔼[Y'] = |P1| * p^2 ≤ k^2`, so `ℙ(Y' ≥ 10 k^2) ≤ 1 / 10`.
  have hbad3 : (∑ ω ∈ bad3, bernWeight p ω) ≤ 1 / 10 := by
    have hP1ne : ∀ q ∈ P1, q.1 ≠ q.2 := fun q hq heq ↦ by
      have hc : (q.1.1 ∩ q.2.1).card = 1 := (Finset.mem_filter.mp hq).2
      rw [← heq, Finset.inter_self, (Finset.mem_powersetCard.mp q.1.2).2] at hc; omega
    have hP1c : P1.card ≤ k ^ (2 * ℓ - 1) := by
      refine le_trans ?_ (card_pairs_inter_eq_one_le k (by omega : 1 ≤ ℓ))
      refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.1, q.2.1))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩,
          (Finset.mem_filter.mp hq).2⟩)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
    have hEY' : (∑ ω : U → Bool, bernWeight p ω * Y' ω) ≤ (k : ℝ) ^ 2 := by
      rw [hexp_pairs P1 hP1ne, hp_sq]
      calc (P1.card : ℝ) * ((k : ℝ) ^ 3 / (k : ℝ) ^ (2 * ℓ))
          ≤ ((k : ℝ) ^ (2 * ℓ - 1)) * ((k : ℝ) ^ 3 / (k : ℝ) ^ (2 * ℓ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hP1c) (by positivity)
        _ = (k : ℝ) ^ ((2 * ℓ - 1) + 3) / (k : ℝ) ^ (2 * ℓ) := by
            rw [← mul_div_assoc, ← pow_add]
        _ = (k : ℝ) ^ 2 := by
            rw [show 2 * ℓ - 1 + 3 = 2 * ℓ + 2 by omega, pow_add,
              mul_div_cancel_left₀ _ (pow_ne_zero _ hk_pos.ne')]
    calc (∑ ω ∈ bad3, bernWeight p ω)
        ≤ (∑ ω : U → Bool, bernWeight p ω * Y' ω) / (10 * (k : ℝ) ^ 2) :=
          bern_markov hp0 hp_le1 Y' (fun _ ↦ Nat.cast_nonneg _) (by positivity)
      _ ≤ (k : ℝ) ^ 2 / (10 * (k : ℝ) ^ 2) := div_le_div_of_nonneg_right hEY' (by positivity)
      _ = 1 / 10 := by field_simp [hk_pos.ne']
  -- Bad 4: Chernoff + union bound over all `T ∈ halves` (`|halves| ≤ 2^k`).
  have hsum_union : ∀ A B : Finset (U → Bool),
      (∑ ω ∈ A ∪ B, bernWeight p ω) ≤
        (∑ ω ∈ A, bernWeight p ω) + (∑ ω ∈ B, bernWeight p ω) := fun A B ↦ by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ ω ∈ A ∩ B, bernWeight p ω :=
      Finset.sum_nonneg fun ω _ ↦ bernWeight_nonneg hp0 hp_le1 ω
    linarith
  have hsum_biUnion : ∀ (S : Finset (Finset (Fin k))),
      (∑ ω ∈ S.biUnion badT, bernWeight p ω) ≤
        ∑ T ∈ S, ∑ ω ∈ badT T, bernWeight p ω := by
    intro S; refine Finset.induction_on S (by simp) fun T R hTR ih ↦ ?_
    rw [Finset.biUnion_insert, Finset.sum_insert hTR]
    exact (hsum_union _ _).trans (add_le_add_right ih _)
  have hbad4 : (∑ ω ∈ bad4, bernWeight p ω) ≤ 1 / 10 := by
    have htail : ∀ T ∈ halves, (∑ ω ∈ badT T, bernWeight p ω) ≤ Real.exp (-(μ / 30)) := by
      intro T hT
      have hTc : T.card = k / 2 := (Finset.mem_powersetCard.mp hT).2
      let ST : Finset U := Finset.univ.filter fun a : U ↦ a.1 ⊆ T
      have hSTc : ST.card = (k / 2).choose ℓ := by
        rw [← hTc, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun a _ ↦ a.1)
          (fun a ha ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp ha).2,
            (Finset.mem_powersetCard.mp a.2).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun A hA ↦ ⟨⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A,
            (Finset.mem_powersetCard.mp hA).2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hA).1⟩, rfl⟩)
      have hpST : p * (ST.card : ℝ) ≤ μ := by
        rw [hSTc]
        calc p * ((k / 2).choose ℓ : ℝ) ≤ p * ((2 : ℝ) ^ (-(ℓ : ℝ)) * (k.choose ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_left choose_half_le hp0
          _ = μ := by simp only [μ, E, p]; ring
      exact bern_chernoff_three_halves hp0 hp_le1 ST hμ_pos hpST
    have hhalves_le : (halves.card : ℝ) ≤ (2 : ℝ) ^ k := by
      have : halves.card ≤ ((Finset.univ : Finset (Fin k)).powerset).card :=
        Finset.card_le_card fun T hT ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hμ_ge : 600 * (k : ℝ) ≤ μ := by
      calc 600 * (k : ℝ)
          = (2 : ℝ) ^ (-(ℓ : ℝ)) * (600 * (2 : ℝ) ^ ℓ * (k : ℝ)) := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
            field_simp [show (2 : ℝ) ^ ℓ ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) * E :=
            mul_le_mul_of_nonneg_left hE_ge_600k (by positivity)
    have hexp_small : (2 : ℝ) ^ k * Real.exp (-(μ / 30)) ≤ 1 / 10 := by
      have h2k : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
        calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
              pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
          _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      calc (2 : ℝ) ^ k * Real.exp (-(μ / 30))
          ≤ Real.exp k * Real.exp (-(μ / 30)) := mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = Real.exp ((k : ℝ) - μ / 30) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 10 := by
            rw [Real.exp_neg, ← one_div]
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h10
    calc (∑ ω ∈ bad4, bernWeight p ω)
        ≤ ∑ T ∈ halves, ∑ ω ∈ badT T, bernWeight p ω := hsum_biUnion halves
      _ ≤ (halves.card : ℝ) * Real.exp (-(μ / 30)) := by
          simpa using Finset.sum_le_card_nsmul halves _ (Real.exp (-(μ / 30))) htail
      _ ≤ (2 : ℝ) ^ k * Real.exp (-(μ / 30)) :=
          mul_le_mul_of_nonneg_right hhalves_le (by positivity)
      _ ≤ 1 / 10 := hexp_small
  -- Union of all 4 bad events has weight `≤ 4 / 10 < 1`, so some `ω₀` avoids all four!
  let badAll : Finset (U → Bool) := ((bad1 ∪ bad2) ∪ bad3) ∪ bad4
  have hbadAll : (∑ ω ∈ badAll, bernWeight p ω) ≤ 4 / 10 := by
    linarith [hsum_union ((bad1 ∪ bad2) ∪ bad3) bad4, hsum_union (bad1 ∪ bad2) bad3,
      hsum_union bad1 bad2]
  have hex_good : ∃ ω₀ : U → Bool, ω₀ ∉ badAll := by
    by_contra hall; push Not at hall
    have heq : badAll = Finset.univ := Finset.eq_univ_of_forall hall
    rw [heq, sum_bernWeight] at hbadAll; linarith
  obtain ⟨ω₀, hgood⟩ := hex_good
  simp only [badAll, Finset.mem_union, not_or] at hgood
  obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩ := hgood
  have hX₀ : (19 / 20 : ℝ) * E ≤ X ω₀ := by
    have : ¬ X ω₀ < (19 / 20 : ℝ) * E := fun h ↦ hg1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith
  have hY₀ : Y ω₀ < 10 * (k : ℝ) := by
    have : ¬ 10 * (k : ℝ) ≤ Y ω₀ := fun h ↦ hg2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith
  have hY'₀ : Y' ω₀ < 10 * (k : ℝ) ^ 2 := by
    have : ¬ 10 * (k : ℝ) ^ 2 ≤ Y' ω₀ := fun h ↦ hg3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith
  -- Deletion step: let `F₀ = {A ∈ U | ω₀ A}` and keep only `A ∈ F₀` isolated from `≥ 2` overlaps!
  let Fsub : Finset U := Finset.univ.filter fun a : U ↦ ω₀ a = true
  let F'sub : Finset U :=
    Fsub.filter fun a ↦ ∀ b ∈ Fsub, a ≠ b → (a.1 ∩ b.1).card ≤ 1
  let F' : Finset (Finset (Fin k)) := F'sub.image Subtype.val
  have hF'c : F'.card = F'sub.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hdel_le : (Fsub \ F'sub).card ≤ (P2.filter fun q ↦ ω₀ q.1 = true ∧ ω₀ q.2 = true).card := by
    have hmap : ∀ a ∈ Fsub \ F'sub,
        ∃ b, (a, b) ∈ P2.filter fun q ↦ ω₀ q.1 = true ∧ ω₀ q.2 = true := fun a ha ↦ by
      obtain ⟨haF, hanF'⟩ := Finset.mem_sdiff.mp ha
      have hex : ∃ b ∈ Fsub, a ≠ b ∧ 2 ≤ (a.1 ∩ b.1).card := by
        by_contra hall; push Not at hall
        exact hanF' (Finset.mem_filter.mpr ⟨haF, fun b hb hne ↦ by have := hall b hb hne; omega⟩)
      obtain ⟨b, hbF, hne, h2⟩ := hex
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h2⟩,
        (Finset.mem_filter.mp haF).2, (Finset.mem_filter.mp hbF).2⟩⟩
    choose g hg using hmap
    let ψ : U → U × U := fun a ↦ if h : a ∈ Fsub \ F'sub then (a, g a h) else (a, a)
    refine Finset.card_le_card_of_injOn ψ
      (fun a ha ↦ by
        have ha' : a ∈ Fsub \ F'sub := ha
        simp only [ψ, ha', ↓reduceDIte]; exact hg a ha')
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        have h₁ : a₁ ∈ Fsub \ F'sub := ha₁
        have h₂ : a₂ ∈ Fsub \ F'sub := ha₂
        simp only [ψ, h₁, h₂, ↓reduceDIte] at heq
        exact congrArg Prod.fst heq)
  have hdel' : ((Fsub \ F'sub).card : ℝ) ≤ Y ω₀ := Nat.cast_le.mpr hdel_le
  have hpart_nat : (Fsub \ F'sub).card + F'sub.card = Fsub.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Fsub)
  have hpart : ((Fsub \ F'sub).card : ℝ) + (F'sub.card : ℝ) = X ω₀ := by
    rw [← Nat.cast_add, hpart_nat]
  have h10k : 10 * (k : ℝ) ≤ (1 / 20 : ℝ) * E := by
    calc 10 * (k : ℝ) ≤ (1 / 20 : ℝ) * (600 * 1 * (k : ℝ)) := by linarith
      _ ≤ (1 / 20 : ℝ) * (600 * (2 : ℝ) ^ ℓ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) (by norm_num)) hk_pos.le)
            (by norm_num)
      _ ≤ (1 / 20 : ℝ) * E := mul_le_mul_of_nonneg_left hE_ge_600k (by norm_num)
  have hY_le_E : Y ω₀ ≤ (1 / 20 : ℝ) * E := hY₀.le.trans h10k
  have hF'sub_ge : (9 / 10 : ℝ) * E ≤ (F'sub.card : ℝ) := by
    linarith [hpart, hdel', hY_le_E, hX₀]
  have hF'sub_pos : 0 < F'sub.card := by
    have : (0 : ℝ) < F'sub.card := lt_of_lt_of_le (mul_pos (by norm_num) hE_pos) hF'sub_ge
    exact_mod_cast this
  obtain ⟨a₀, _⟩ := Finset.card_pos.mp hF'sub_pos
  refine ⟨F', ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    exact (Finset.mem_powersetCard.mp a.2).2
  · rwa [hF'c]
  · intro A hA B hB hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1
      fun h ↦ hne (congrArg Subtype.val h)
  · have hnat : ((F' ×ˢ F').filter fun q ↦ (q.1 ∩ q.2).card = 1).card ≤
        (P1.filter fun q ↦ ω₀ q.1 = true ∧ ω₀ q.2 = true).card := by
      have hUmem : ∀ A ∈ F', A ∈ U := fun A hA ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA; exact a.2
      have hωmem : ∀ (A : Finset (Fin k)) (hA : A ∈ F'), ω₀ ⟨A, hUmem A hA⟩ = true := by
        intro A hA; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      let ψ : Finset (Fin k) × Finset (Fin k) → U × U := fun q ↦
        if h : q.1 ∈ F' ∧ q.2 ∈ F' then (⟨q.1, hUmem q.1 h.1⟩, ⟨q.2, hUmem q.2 h.2⟩)
        else (a₀, a₀)
      refine Finset.card_le_card_of_injOn ψ
        (fun q hq ↦ by
          obtain ⟨hqF, hq1⟩ := Finset.mem_filter.mp hq
          have h12 := Finset.mem_product.mp hqF
          simp only [ψ, h12, and_self, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩,
            hωmem q.1 h12.1, hωmem q.2 h12.2⟩)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1
          have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1
          simp only [ψ, h1, h2, and_self, ↓reduceDIte] at heq
          exact Prod.ext (congrArg (fun z : U × U ↦ z.1.1) heq)
            (congrArg (fun z : U × U ↦ z.2.1) heq))
    exact (Nat.cast_le.mpr hnat).trans hY'₀.le
  · intro T hTc
    have hTh : T ∈ halves := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTc⟩
    have hnT : ω₀ ∉ badT T := fun h ↦ hg4 (Finset.mem_biUnion.mpr ⟨T, hTh, h⟩)
    have hZT : (((Finset.univ.filter fun a : U ↦ a.1 ⊆ T).filter
        fun a ↦ ω₀ a = true).card : ℝ) < (3 / 2 : ℝ) * μ := by
      have : ¬ (3 / 2 : ℝ) * μ ≤ (((Finset.univ.filter fun a : U ↦ a.1 ⊆ T).filter
          fun a ↦ ω₀ a = true).card : ℝ) :=
        fun h ↦ hnT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    have hnat : (F'.filter fun A ↦ A ⊆ T).card ≤
        ((Finset.univ.filter fun a : U ↦ a.1 ⊆ T).filter fun a ↦ ω₀ a = true).card := by
      rw [show F'.filter (fun A ↦ A ⊆ T) = (F'sub.filter fun a ↦ a.1 ⊆ T).image Subtype.val by
        ext A; simp only [F', Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨a, ha, h⟩, hT'⟩ ↦ ⟨a, ⟨ha, h ▸ hT'⟩, h⟩,
          fun ⟨a, ⟨ha, hT'⟩, h⟩ ↦ ⟨⟨a, ha, h⟩, h ▸ hT'⟩⟩,
        Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card fun a ha ↦ by
        obtain ⟨haF', haT⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, haT⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp haF').1).2⟩
    calc ((F'.filter fun A ↦ A ⊆ T).card : ℝ)
        ≤ (((Finset.univ.filter fun a : U ↦ a.1 ⊆ T).filter fun a ↦ ω₀ a = true).card : ℝ) :=
          Nat.cast_le.mpr hnat
      _ ≤ (3 / 2 : ℝ) * μ := hZT.le
      _ = (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) * E := by simp only [μ]; ring

/-! ### Theorem 1.4 (`prop:construction`) -/

/-- **Theorem 1.4 (`prop:construction`)**: for every `γ ≥ 3`, there exists `N₀ : ℕ` such that for
every `n ≥ N₀`, there exists an `n × n` Boolean matrix `M` with `gamma2 M ≤ γ` containing no
`t × t` all-zeros or all-ones submatrix with `t > n * 2 ^ (-γ + 3)`. -/
theorem prop_construction (γ : ℝ) (hγ : 3 ≤ γ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        IsBooleanMatrix M ∧
        gamma2 M ≤ γ ∧
        ∀ t : ℕ, (n : ℝ) * (2 : ℝ) ^ (-γ + 3) < (t : ℝ) →
          ¬ ∃ (A B : Finset (Fin n)),
            A.card = t ∧ B.card = t ∧ (IsConstantRect M A B 0 ∨ IsConstantRect M A B 1) := by
  classical
  let ℓ : ℕ := Nat.floor γ
  have hℓ3 : 3 ≤ ℓ := Nat.le_floor hγ
  have hℓ_le : (ℓ : ℝ) ≤ γ := Nat.floor_le (by linarith)
  have hγ_lt : γ < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one γ
  have h2pow_le : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ (2 : ℝ) ^ (-γ + 1) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  let E : ℕ → ℝ := fun k ↦ (k : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * (k.choose ℓ : ℝ)
  let K₀ : ℕ := 11 * ℓ + (600 * 4 ^ ℓ * ℓ.factorial) ^ 2 + 1
  let N₀ : ℕ := Nat.ceil ((9 / 20 : ℝ) * E K₀) + 1
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hEK₀_lt : (9 / 20 : ℝ) * E K₀ < (n : ℝ) := by
    have h1 : (Nat.ceil ((9 / 20 : ℝ) * E K₀) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil ((9 / 20 : ℝ) * E K₀)]
  -- Show `(9 / 20) * E k ≥ n` for a sufficiently large `k > K₀`, and pick the least such `k`!
  have hex_k : ∃ k : ℕ, K₀ ≤ k ∧ (n : ℝ) ≤ (9 / 20 : ℝ) * E k := by
    let c₁ : ℕ := Nat.ceil (4 * (2 : ℝ) ^ ℓ * ℓ.factorial * (n : ℝ))
    let k₁ : ℕ := max K₀ c₁
    have hk₁_ge1 : (1 : ℝ) ≤ k₁ := by
      exact_mod_cast (show 1 ≤ k₁ from le_trans (by omega : 1 ≤ K₀) (le_max_left _ _))
    have hk₁_2ℓ : 2 * ℓ ≤ k₁ := le_trans (by omega : 2 * ℓ ≤ K₀) (le_max_left _ _)
    have hk₁_pos : (0 : ℝ) < k₁ := by linarith
    have hcb := (choose_real_bounds hk₁_2ℓ).1
    have hEk₁ : (k₁ : ℝ) * √(k₁ : ℝ) / ((2 : ℝ) ^ ℓ * ℓ.factorial) ≤ E k₁ := by
      calc (k₁ : ℝ) * √(k₁ : ℝ) / ((2 : ℝ) ^ ℓ * ℓ.factorial)
          = (k₁ : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * (((k₁ : ℝ) / 2) ^ ℓ / ℓ.factorial) := by
            rw [div_pow, Real.sqrt_eq_rpow,
              show (k₁ : ℝ) * (k₁ : ℝ) ^ ((1 : ℝ) / 2) = (k₁ : ℝ) ^ ((3 : ℝ) / 2) by
                rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hk₁_pos, Real.rpow_one]]
            have hadd : (k₁ : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * (k₁ : ℝ) ^ ℓ =
                (k₁ : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (k₁ : ℝ) ℓ, ← Real.rpow_add hk₁_pos]; congr 1; ring
            rw [← hadd]; ring
        _ ≤ E k₁ := mul_le_mul_of_nonneg_left hcb (by positivity)
    have hbig : 4 * (2 : ℝ) ^ ℓ * ℓ.factorial * (n : ℝ) ≤ k₁ :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right K₀ c₁))
    have hsqrt1 : (1 : ℝ) ≤ √(k₁ : ℝ) := by
      rw [Real.le_sqrt zero_le_one hk₁_pos.le]; linarith
    have hk₁_le : (k₁ : ℝ) ≤ (k₁ : ℝ) * √(k₁ : ℝ) := le_mul_of_one_le_right hk₁_pos.le hsqrt1
    have hdiv : 4 * (n : ℝ) ≤ E k₁ :=
      ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hEk₁
    exact ⟨k₁, le_max_left _ _, by linarith⟩
  set k : ℕ := Nat.find hex_k
  have hk_spec : K₀ ≤ k ∧ (n : ℝ) ≤ (9 / 20 : ℝ) * E k := Nat.find_spec hex_k
  obtain ⟨hk_K₀, hn_le_Ek⟩ := hk_spec
  have hk_gt : K₀ < k := lt_of_le_of_ne hk_K₀ fun heq ↦ by rw [← heq] at hn_le_Ek; linarith
  have hk_pred_K₀ : K₀ ≤ k - 1 := by omega
  have hpred_lt : (9 / 20 : ℝ) * E (k - 1) < (n : ℝ) :=
    lt_of_not_ge fun hge ↦ Nat.find_min hex_k (by omega : k - 1 < k) ⟨hk_pred_K₀, hge⟩
  -- Upper bound `E k ≤ (11 / 10) * E (k - 1) < (22 / 9) * n`.
  have hℓ3_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hEk_le : E k ≤ (22 / 9 : ℝ) * (n : ℝ) := by
    have hk1_eq : k - 1 + 1 = k := by omega
    have h11ℓ : 11 * ℓ ≤ k - 1 := le_trans (by omega : 11 * ℓ ≤ K₀) hk_pred_K₀
    have hch : (k.choose ℓ : ℝ) ≤ (11 / 10 : ℝ) * ((k - 1).choose ℓ : ℝ) := by
      simpa only [hk1_eq] using choose_succ_le_eleven_tenths h11ℓ
    have hpow_le : (k : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) ≤
        ((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (show k - 1 ≤ k by omega)) (by linarith)
    have hstep : E k ≤ (11 / 10 : ℝ) * E (k - 1) := by
      calc E k ≤ ((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * ((11 / 10 : ℝ) *
              ((k - 1).choose ℓ : ℝ)) :=
            mul_le_mul hpow_le hch (Nat.cast_nonneg _) (by positivity)
        _ = (11 / 10 : ℝ) * E (k - 1) := by simp only [E]; ring
    linarith
  -- Extract the good `ℓ`-uniform hypergraph `F'` on `Fin k`.
  have hk_sq : (600 * 4 ^ ℓ * ℓ.factorial : ℝ) ^ 2 ≤ (k : ℝ) := by
    have : (600 * 4 ^ ℓ * ℓ.factorial) ^ 2 ≤ k := by omega
    exact_mod_cast this
  obtain ⟨F', hF'_unif, hF'_card, hF'_inter, hF'_ones, hF'_half⟩ :=
    exists_good_hypergraph hℓ3 (by omega) hk_sq
  have h2n_le : 2 * n ≤ F'.card := by
    have : (2 * (n : ℝ)) ≤ (F'.card : ℝ) := by linarith
    exact_mod_cast this
  -- Partition a `(2 * n)`-subset of `F'` into two disjoint `n`-element families `eA, eB : Fin n →
  -- F'`.
  obtain ⟨F₂, hF₂sub, hF₂c⟩ := Finset.exists_subset_card_eq h2n_le
  let eF : Fin (2 * n) ≃ F₂ := (Fintype.equivFinOfCardEq (by simp [hF₂c])).symm
  let eA : Fin n → Finset (Fin k) := fun i ↦ (eF ⟨i.1, by omega⟩).1
  let eB : Fin n → Finset (Fin k) := fun j ↦ (eF ⟨n + j.1, by omega⟩).1
  have heA_mem : ∀ i, eA i ∈ F' := fun i ↦ hF₂sub (eF _).2
  have heB_mem : ∀ j, eB j ∈ F' := fun j ↦ hF₂sub (eF _).2
  have heA_inj : Function.Injective eA := fun i₁ i₂ h ↦
    Fin.ext (congrArg (fun z : Fin (2 * n) ↦ z.1) (eF.injective (Subtype.ext h)))
  have heB_inj : Function.Injective eB := fun j₁ j₂ h ↦ Fin.ext <| by
    have heq : n + j₁.1 = n + j₂.1 :=
      congrArg (fun z : Fin (2 * n) ↦ z.1) (eF.injective (Subtype.ext h))
    omega
  have heAB_ne : ∀ i j, eA i ≠ eB j := fun i j h ↦ by
    have heq : i.1 = n + j.1 :=
      congrArg (fun z : Fin (2 * n) ↦ z.1) (eF.injective (Subtype.ext h))
    omega
  -- Construct `M = U * V` from characteristic vectors of `eA i` and `eB j`.
  let U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i x ↦ if x ∈ eA i then 1 else 0
  let V : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun x j ↦ if x ∈ eB j then 1 else 0
  let M : Matrix (Fin n) (Fin n) ℝ := U * V
  have hM_apply : ∀ i j, M i j = ((eA i ∩ eB j).card : ℝ) := fun i j ↦ by
    simp only [M, U, V, Matrix.mul_apply, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (eA i)) fun x _ hx ↦ by simp [hx]]
    calc (∑ x ∈ eA i, (if x ∈ eA i then (1 : ℝ) else 0) * if x ∈ eB j then 1 else 0)
        = ∑ x ∈ eA i, if x ∈ eB j then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      _ = (((eA i).filter (· ∈ eB j)).card : ℝ) := by rw [Finset.sum_boole]
      _ = ((eA i ∩ eB j).card : ℝ) := by
          rw [Finset.filter_mem_eq_inter]
  have hM_bool : IsBooleanMatrix M := fun i j ↦ by
    have hle1 : (eA i ∩ eB j).card ≤ 1 := hF'_inter _ (heA_mem i) _ (heB_mem j) (heAB_ne i j)
    rw [hM_apply]
    rcases (show (eA i ∩ eB j).card = 0 ∨ (eA i ∩ eB j).card = 1 by omega) with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  have hU_row : rowL2Norm U ≤ √(ℓ : ℝ) := (rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun i ↦
    Real.sqrt_le_sqrt <| le_of_eq <| by
      calc ∑ x : Fin k, U i x ^ 2 = ∑ x : Fin k, if x ∈ eA i then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by simp only [U, Matrix.of_apply]; split_ifs <;> norm_num
        _ = ((eA i).card : ℝ) := by simp
        _ = (ℓ : ℝ) := by rw [hF'_unif _ (heA_mem i)]
  have hV_col : colL2Norm V ≤ √(ℓ : ℝ) := (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦
    Real.sqrt_le_sqrt <| le_of_eq <| by
      calc ∑ x : Fin k, V x j ^ 2 = ∑ x : Fin k, if x ∈ eB j then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by simp only [V, Matrix.of_apply]; split_ifs <;> norm_num
        _ = ((eB j).card : ℝ) := by simp
        _ = (ℓ : ℝ) := by rw [hF'_unif _ (heB_mem j)]
  have hγM : gamma2 M ≤ γ :=
    (gamma2_le_of_factorization U V rfl).trans
      ((mul_le_mul hU_row hV_col (colL2Norm_nonneg V) (Real.sqrt_nonneg _)).trans
        ((Real.mul_self_sqrt (Nat.cast_nonneg ℓ)).trans_le hℓ_le))
  refine ⟨M, hM_bool, hγM, fun t ht ⟨A, B, hAc, hBc, hmono⟩ ↦ ?_⟩
  rcases hmono with hzero | hone
  · -- No large all-zeros `t × t` submatrix: disjoint unions force one to have card `≤ k / 2`.
    let T₁ : Finset (Fin k) := A.biUnion eA
    let T₂ : Finset (Fin k) := B.biUnion eB
    have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨i, hiA, hxi⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨j, hjB, hxj⟩ := Finset.mem_biUnion.mp hx2
      have h0 : (eA i ∩ eB j).card = 0 := by
        exact_mod_cast (hM_apply i j).symm.trans (hzero i hiA j hjB)
      exact Finset.notMem_empty x (Finset.card_eq_zero.mp h0 ▸ Finset.mem_inter.mpr ⟨hxi, hxj⟩)
    have hsum_k : T₁.card + T₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hle_ZT : ∀ (S : Finset (Fin n)) (eS : Fin n → Finset (Fin k)),
        (∀ x, eS x ∈ F') → Function.Injective eS → (S.biUnion eS).card ≤ k / 2 →
        (S.card : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) * E k := by
      intro S eS hmemS hinjS hcardS
      obtain ⟨T, hST, hTc⟩ := Finset.exists_superset_card_eq (s := S.biUnion eS)
        hcardS (by rw [Fintype.card_fin]; exact Nat.div_le_self k 2)
      refine le_trans ?_ (hF'_half T hTc)
      rw [← Finset.card_image_of_injective S hinjS]
      exact_mod_cast Finset.card_le_card fun X hX ↦ by
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hX
        exact Finset.mem_filter.mpr ⟨hmemS x,
          (Finset.subset_biUnion_of_mem eS hxS).trans hST⟩
    have ht_le : (t : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) * E k := by
      have hmin : T₁.card ≤ k / 2 ∨ T₂.card ≤ k / 2 := by
        have hdiv : ∀ m : ℕ, T₁.card + T₂.card ≤ m → T₁.card ≤ m / 2 ∨ T₂.card ≤ m / 2 := by
          intro m hm; omega
        exact hdiv k hsum_k
      rcases hmin with h1 | h2
      · exact hAc ▸ hle_ZT A eA heA_mem heA_inj h1
      · exact hBc ▸ hle_ZT B eB heB_mem heB_inj h2
    have ht_bound : (t : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-γ + 3) := by
      calc (t : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) * ((22 / 9 : ℝ) * n) :=
            ht_le.trans (mul_le_mul_of_nonneg_left hEk_le (by positivity))
        _ ≤ (n : ℝ) * ((2 : ℝ) ^ (-(ℓ : ℝ)) * 4) := by
            nlinarith [show 0 ≤ (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) by positivity]
        _ ≤ (n : ℝ) * ((2 : ℝ) ^ (-γ + 1) * 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
        _ = (n : ℝ) * (2 : ℝ) ^ (-γ + 3) := by
            congr 1
            have h4eq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
            calc (2 : ℝ) ^ (-γ + 1) * 4 = (2 : ℝ) ^ (-γ + 1) * (2 : ℝ) ^ (2 : ℝ) := by rw [h4eq]
              _ = (2 : ℝ) ^ ((-γ + 1) + 2) := (Real.rpow_add two_pos _ _).symm
              _ = (2 : ℝ) ^ (-γ + 3) := by congr 1; ring
    linarith
  · -- No large all-ones `t × t` submatrix: `t ^ 2 ≤ 10 * k ^ 2`, so `t ≤ 4 * k ≤ n * 2^(-γ + 3)`.
    have htsq : (t : ℝ) ^ 2 ≤ 10 * (k : ℝ) ^ 2 := by
      refine le_trans ?_ hF'_ones
      rw [sq, show (t : ℝ) * t = ((A.card * B.card : ℕ) : ℝ) by rw [hAc, hBc]; push_cast; rfl,
        ← Finset.card_product]
      exact_mod_cast Finset.card_le_card_of_injOn (fun q : Fin n × Fin n ↦ (eA q.1, eB q.2))
        (fun q hq ↦ by
          obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hq
          have h1 : (eA q.1 ∩ eB q.2).card = 1 := by
            exact_mod_cast (hM_apply q.1 q.2).symm.trans (hone q.1 hqA q.2 hqB)
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heA_mem q.1, heB_mem q.2⟩, h1⟩)
        (fun q₁ _ q₂ _ heq ↦ Prod.ext (heA_inj (congrArg Prod.fst heq))
          (heB_inj (congrArg Prod.snd heq)))
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ht_4k : (t : ℝ) ≤ 4 * (k : ℝ) := by nlinarith
    have hEk_low : 600 * (2 : ℝ) ^ ℓ * (k : ℝ) ≤ E k := by
      have hsqrtk : (600 : ℝ) * (4 : ℝ) ^ ℓ * ℓ.factorial ≤ √(k : ℝ) := by
        rw [← Real.sqrt_sq (show 0 ≤ (600 : ℝ) * (4 : ℝ) ^ ℓ * ℓ.factorial by positivity)]
        exact Real.sqrt_le_sqrt hk_sq
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hcb := (choose_real_bounds (show 2 * ℓ ≤ k by omega)).1
      have h1 : 600 * (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * ℓ.factorial) ≤ √(k : ℝ) := by
        have : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (4 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
        nlinarith
      calc 600 * (2 : ℝ) ^ ℓ * (k : ℝ)
          ≤ (k : ℝ) * √(k : ℝ) / ((2 : ℝ) ^ ℓ * ℓ.factorial) := by
            rw [le_div_iff₀ (by positivity)]
            calc 600 * (2 : ℝ) ^ ℓ * (k : ℝ) * ((2 : ℝ) ^ ℓ * ℓ.factorial)
                = (k : ℝ) * (600 * (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * ℓ.factorial)) := by ring
              _ ≤ (k : ℝ) * √(k : ℝ) := mul_le_mul_of_nonneg_left h1 hk_pos.le
        _ = (k : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * (((k : ℝ) / 2) ^ ℓ / ℓ.factorial) := by
            rw [div_pow, Real.sqrt_eq_rpow,
              show (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ ((3 : ℝ) / 2) by
                rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hk_pos, Real.rpow_one]]
            have hadd : (k : ℝ) ^ ((3 : ℝ) / 2 - (ℓ : ℝ)) * (k : ℝ) ^ ℓ =
                (k : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (k : ℝ) ℓ, ← Real.rpow_add hk_pos]; congr 1; ring
            rw [← hadd]; ring
        _ ≤ E k := mul_le_mul_of_nonneg_left hcb (by positivity)
    have h4k_le : 4 * (k : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-γ + 3) := by
      have h1 : 4 * (k : ℝ) * (2 : ℝ) ^ ℓ ≤ (9 / 22 : ℝ) * E k := by
        nlinarith [show 0 ≤ (k : ℝ) * (2 : ℝ) ^ ℓ by positivity]
      have h2 : 4 * (k : ℝ) * (2 : ℝ) ^ ℓ ≤ (n : ℝ) := by linarith
      calc 4 * (k : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
            exact (le_mul_inv_iff₀ (by positivity)).mpr h2
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (-γ + 1) :=
            mul_le_mul_of_nonneg_left h2pow_le (Nat.cast_nonneg n)
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (-γ + 3) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (Nat.cast_nonneg n)
    linarith

end Papers.arxiv_2506_23989
