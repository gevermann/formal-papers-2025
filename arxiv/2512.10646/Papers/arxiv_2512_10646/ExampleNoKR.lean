module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2512_10646.OrderIdeal

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Example 1: Non-Existence of Eigenfunctionals Without Order-Boundedness

This module formalizes Example 1 of Monod (`arXiv:2512.10646v5`),
demonstrating that the order-boundedness hypothesis in Theorem A cannot be
dropped: on `ℕ →₀ ℝ`, the positive operator `T(δ_n) = δ_0 + (n + 1) δ_{n+1}` with `v = δ_0`
satisfies `orbitIdeal T δ_0 = ⊤`, admits no positive eigenfunctional for any real eigenvalue
`t : ℝ`, and exhibits the super-exponential recurrence
`(T^{n+1} δ_0)(0) = ∑_{p=0}^n (n - p)! (T^p δ_0)(0)`, forcing every positive functional nonzero
at `δ_0` to be unbounded on the orbit. All results use standard Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `noKROp`: the positive linear operator `T(δ_n) = δ_0 + (n + 1) δ_{n+1}` on `ℕ →₀ ℝ`.
* `noKROp_single`, `noKROp_iterate_nonneg`, `noKROp_iterate_diag`: basis action, nonnegativity of
  iterates, and diagonal values `(Tⁿ δ_0)(n) = n!`.
* `orbitIdeal_noKROp_eq_top`: the orbit ideal `orbitIdeal noKROp δ_0` equals `⊤`.
* `noKROp_eigenfunctional_closed_form`: closed-form formula for `n! J(δ_n)` for any
  eigenfunctional `J` with `J(δ_0) = 1`.
* `no_eigenfunctional_noKROp`: non-existence of positive eigenfunctionals on
  `orbitIdeal noKROp δ_0` for any `t : ℝ`.
* `noKROp_iterate_zero_recurrence`, `noKROp_not_bddAbove_of_ne_zero`: super-exponential
  recurrence for `(T^{n+1} δ_0)(0)` and unboundedness of every positive functional `ζ` with
  `ζ(δ_0) ≠ 0` along the orbit.

## References

* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`, Section 1, Example 1
  (`\label{exam:no-Krein-Rutman}`, `eigenform_final.tex`, lines
  282–301).
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter
open scoped Topology

/-! ### Example 1: Non-existence without order-boundedness -/

section ExampleNoKR

private lemma finsupp_finset_sum_apply {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → ℕ →₀ M) (k : ℕ) :
    (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- The positive linear operator `T(δ_n) = δ_0 + (n + 1) δ_{n+1}` on `ℕ →₀ ℝ` from Example 1. -/
noncomputable def noKROp : (ℕ →₀ ℝ) →ₚ[ℝ] (ℕ →₀ ℝ) where
  toLinearMap :=
    Finsupp.lsum ℝ fun n : ℕ ↦
      LinearMap.toSpanSingleton ℝ (ℕ →₀ ℝ)
        (Finsupp.single 0 (1 : ℝ) + ((n + 1 : ℝ) • Finsupp.single (n + 1) (1 : ℝ)))
  monotone' u w huw k := by
    have hdiff : 0 ≤ w - u := sub_nonneg.mpr huw
    suffices h : 0 ≤ (Finsupp.lsum ℝ fun n : ℕ ↦
        LinearMap.toSpanSingleton ℝ (ℕ →₀ ℝ)
          (Finsupp.single 0 (1 : ℝ) + ((n + 1 : ℝ) • Finsupp.single (n + 1) (1 : ℝ))))
        (w - u) k by
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg] at h
      exact h
    rw [Finsupp.lsum_apply, Finsupp.sum, finsupp_finset_sum_apply]
    refine Finset.sum_nonneg fun n _ ↦ ?_
    simp only [LinearMap.toSpanSingleton_apply, Finsupp.coe_smul, Finsupp.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    refine mul_nonneg (hdiff n) (add_nonneg ?_ (mul_nonneg (by positivity) ?_))
    · simp only [Finsupp.single_apply]
      split_ifs <;> norm_num
    · simp only [Finsupp.single_apply]
      split_ifs <;> norm_num

@[simp, grind =]
theorem noKROp_single (n : ℕ) :
    noKROp (Finsupp.single n (1 : ℝ)) =
      Finsupp.single 0 (1 : ℝ) + ((n + 1 : ℝ) • Finsupp.single (n + 1) (1 : ℝ)) := by
  change (Finsupp.lsum ℝ fun m : ℕ ↦
      LinearMap.toSpanSingleton ℝ (ℕ →₀ ℝ)
        (Finsupp.single 0 (1 : ℝ) + ((m + 1 : ℝ) • Finsupp.single (m + 1) (1 : ℝ))))
      (Finsupp.single n (1 : ℝ)) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

private lemma noKROp_apply_zero (u : ℕ →₀ ℝ) :
    (noKROp u) 0 = ∑ k ∈ u.support, u k := by
  have hu : u = u.sum Finsupp.single := (Finsupp.sum_single u).symm
  conv_lhs => rw [hu]
  rw [Finsupp.sum, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsing : Finsupp.single k (u k) = u k • Finsupp.single k (1 : ℝ) := by
    ext j; simp [Finsupp.single_apply]
  rw [hsing, map_smul, noKROp_single]
  simp

private lemma noKROp_apply_succ (u : ℕ →₀ ℝ) (m : ℕ) :
    (noKROp u) (m + 1) = (m + 1 : ℝ) * u m := by
  have hu : u = u.sum Finsupp.single := (Finsupp.sum_single u).symm
  conv_lhs => rw [hu]
  rw [Finsupp.sum, map_sum, finsupp_finset_sum_apply]
  have hterm : ∀ k : ℕ, (noKROp (Finsupp.single k (u k))) (m + 1) =
      if k = m then (m + 1 : ℝ) * u m else 0 := by
    intro k
    have hsing : Finsupp.single k (u k) = u k • Finsupp.single k (1 : ℝ) := by
      ext j; simp [Finsupp.single_apply]
    rw [hsing, map_smul, noKROp_single]
    simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hkm : k = m
    · subst hkm; simp [mul_comm]
    · simp [hkm]
  simp_rw [hterm]
  by_cases hm : m ∈ u.support
  · rw [Finset.sum_ite_eq' u.support m (fun _ ↦ (m + 1 : ℝ) * u m),
      ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  · rw [Finset.sum_ite_eq' u.support m (fun _ ↦ (m + 1 : ℝ) * u m),
      ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      Finsupp.notMem_support_iff.mp hm, mul_zero]

theorem noKROp_iterate_nonneg (n k : ℕ) :
    0 ≤ ((noKROp^[n]) (Finsupp.single 0 1)) k :=
  orbit_nonneg (T := noKROp) (Finsupp.single_nonneg.mpr zero_le_one) ⟨n, rfl⟩ k

private lemma noKROp_iterate_support_le (n k : ℕ) (hk : n < k) :
    ((noKROp^[n]) (Finsupp.single 0 1)) k = 0 := by
  induction n generalizing k with
  | zero => simp [ne_of_gt hk]
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply', noKROp_apply_succ, ih m (by omega), mul_zero]

private lemma noKROp_iterate_coord (n k : ℕ) (hk : k ≤ n) :
    ((noKROp^[n]) (Finsupp.single 0 1)) k =
      (k.factorial : ℝ) * ((noKROp^[n - k]) (Finsupp.single 0 1)) 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Function.iterate_succ_apply', noKROp_apply_succ, ih m (by omega)]
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hfac]
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub]
    ring

theorem noKROp_iterate_diag (n : ℕ) :
    ((noKROp^[n]) (Finsupp.single 0 1)) n = (n.factorial : ℝ) := by
  rw [noKROp_iterate_coord n n le_rfl, Nat.sub_self]
  simp

/-- In Example 1, the orbit ideal `orbitIdeal noKROp δ_0` is the
entire space `ℕ →₀ ℝ`. -/
theorem orbitIdeal_noKROp_eq_top :
    orbitIdeal noKROp (Finsupp.single 0 1) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [← Finsupp.sum_single u]
  refine (orbitIdeal noKROp (Finsupp.single 0 1)).sum_mem fun n _ ↦ ?_
  have hsing : Finsupp.single n (u n) = u n • Finsupp.single n (1 : ℝ) := by
    ext j; simp [Finsupp.single_apply]
  rw [hsing]
  refine (orbitIdeal noKROp (Finsupp.single 0 1)).smul_mem (u n) ?_
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let w : ℕ →₀ ℝ := (n.factorial : ℝ)⁻¹ • ((noKROp^[n]) (Finsupp.single 0 1))
  have hw_mem : w ∈ orbitIdeal noKROp (Finsupp.single 0 1) :=
    (orbitIdeal noKROp (Finsupp.single 0 1)).smul_mem _ (mem_orderIdeal_of_mem ⟨n, rfl⟩)
  refine (ordConnected_orderIdeal _).out
    ((orbitIdeal noKROp (Finsupp.single 0 1)).neg_mem hw_mem) hw_mem ⟨?_, ?_⟩
  · intro k
    have hw_nonneg : 0 ≤ w k := mul_nonneg (inv_nonneg.mpr hfac_pos.le) (noKROp_iterate_nonneg n k)
    have hs_nonneg : 0 ≤ (Finsupp.single n (1 : ℝ)) k := Finsupp.single_nonneg.mpr zero_le_one k
    simp only [Finsupp.coe_neg, Pi.neg_apply]
    linarith
  · intro k
    by_cases hkn : k = n
    · subst hkn
      simp only [w, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, noKROp_iterate_diag,
        inv_mul_cancel₀ hfac_pos.ne', Finsupp.single_eq_same, le_rfl]
    · have hw_nonneg : 0 ≤ w k :=
        mul_nonneg (inv_nonneg.mpr hfac_pos.le) (noKROp_iterate_nonneg n k)
      simp [Ne.symm hkn, hw_nonneg]

/-- Explicit recurrence and closed-form formula for any eigenfunctional `J` of `noKROp` with
`J(δ_0) = 1` (`\label{exam:no-Krein-Rutman}`, lines 283–286). -/
theorem noKROp_eigenfunctional_closed_form
    (J : (ℕ →₀ ℝ) →ₚ[ℝ] ℝ) (t : ℝ)
    (hJ0 : J (Finsupp.single 0 1) = 1)
    (hJeig : ∀ u : ℕ →₀ ℝ, J (noKROp u) = t * J u) (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * J (Finsupp.single n 1) =
      t ^ n - ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ) * t ^ (n - k) := by
  have hrec : ∀ m : ℕ, (m + 1 : ℝ) * J (Finsupp.single (m + 1) 1) =
      t * J (Finsupp.single m 1) - 1 := by
    intro m
    have h1 := hJeig (Finsupp.single m 1)
    rw [noKROp_single, map_add, map_smul, hJ0, smul_eq_mul] at h1
    linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := hrec 0
    rw [hJ0, mul_one, Nat.cast_zero, zero_add, one_mul] at h1
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, Finset.Icc_self,
      Finset.sum_singleton, le_refl, tsub_eq_zero_of_le, Nat.factorial_zero, pow_zero, mul_one]
    linarith
  | succ m hm ih =>
    have hstep := hrec m
    have hfac : ((m + 1).factorial : ℝ) * J (Finsupp.single (m + 1) 1) =
        (m.factorial : ℝ) * ((m + 1 : ℝ) * J (Finsupp.single (m + 1) 1)) := by
      conv_lhs => rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hfac, hstep]
    have hsplit : ∑ k ∈ Finset.Icc 1 (m + 1), ((k - 1).factorial : ℝ) * t ^ (m + 1 - k) =
        (∑ k ∈ Finset.Icc 1 m, ((k - 1).factorial : ℝ) * t ^ (m + 1 - k)) +
          (m.factorial : ℝ) := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [add_comm]
    have hsum_t : ∑ k ∈ Finset.Icc 1 m, ((k - 1).factorial : ℝ) * t ^ (m + 1 - k) =
        t * ∑ k ∈ Finset.Icc 1 m, ((k - 1).factorial : ℝ) * t ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hexp : m + 1 - k = (m - k) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsplit, hsum_t, mul_sub, ← mul_assoc, mul_comm (m.factorial : ℝ) t, mul_assoc, ih,
      pow_succ']
    ring

/-- **Example 1**: regardless of `t : ℝ` (possibly `t > 1`),
there is no positive linear functional `J` on `orbitIdeal noKROp δ_0` (or `ℕ →₀ ℝ`) with
`J(δ_0) = 1` and `J(T u) = t * J(u)`. -/
theorem no_eigenfunctional_noKROp :
    ∀ (J : orbitIdeal noKROp (Finsupp.single 0 1) →ₚ[ℝ] ℝ) (t : ℝ),
      J ⟨Finsupp.single 0 1, mem_orbitIdeal_self noKROp (Finsupp.single 0 1)⟩ = 1 →
      (∀ u : orbitIdeal noKROp (Finsupp.single 0 1),
        J (restrictOrbitIdeal noKROp (Finsupp.single_nonneg.mpr zero_le_one) u) = t * J u) →
      False := by
  intro J_orb t hJ0 hJeig
  let iso : (ℕ →₀ ℝ) ≃ₗ[ℝ] orbitIdeal noKROp (Finsupp.single 0 1) :=
    (LinearEquiv.ofTop (orbitIdeal noKROp (Finsupp.single 0 1)) orbitIdeal_noKROp_eq_top).symm
  let J : (ℕ →₀ ℝ) →ₚ[ℝ] ℝ :=
    { toLinearMap := J_orb.toLinearMap.comp iso.toLinearMap
      monotone' := fun _ _ h ↦ J_orb.monotone' h }
  have hJ0' : J (Finsupp.single 0 1) = 1 := hJ0
  have hJeig' : ∀ u : ℕ →₀ ℝ, J (noKROp u) = t * J u := fun u ↦ hJeig (iso u)
  have hbound : ∀ n : ℕ, 1 ≤ n → ((n - 1).factorial : ℝ) ≤ t ^ n := by
    intro n hn
    have hclosed := noKROp_eigenfunctional_closed_form J t hJ0' hJeig' n hn
    have hnonneg : 0 ≤ (n.factorial : ℝ) * J (Finsupp.single n 1) :=
      mul_nonneg (Nat.cast_nonneg _) (J.map_nonneg (Finsupp.single_nonneg.mpr zero_le_one))
    have hterm_nonneg : ∀ k ∈ Finset.Icc 1 n,
        0 ≤ ((k - 1).factorial : ℝ) * t ^ (n - k) := by
      intro k _
      have ht0 : 0 ≤ t := by
        have h1 := hJeig' (Finsupp.single 0 1)
        rw [hJ0', mul_one] at h1
        exact h1 ▸ J.map_nonneg (noKROp.map_nonneg (Finsupp.single_nonneg.mpr zero_le_one))
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)
    have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    have hsingle_le : ((n - 1).factorial : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ) * t ^ (n - k) := by
      simpa using Finset.single_le_sum hterm_nonneg hn_mem
    linarith
  have ht0 : 0 ≤ t := by
    have h1 := hbound 1 le_rfl
    exact zero_le_one.trans (by simpa using h1)
  let B : ℝ := max 1 t
  have hB1 : 1 ≤ B := le_max_left 1 t
  obtain ⟨M, hM⟩ := exists_nat_gt B
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans (hB1.trans_lt hM)
  have hratio_lt : B / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr hM
  have hratio_nonneg : 0 ≤ B / (M : ℝ) := div_nonneg (zero_le_one.trans hB1) hM_pos.le
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  have htend : Tendsto (fun r : ℕ ↦ (B ^ (M + 1) / (M.factorial : ℝ)) * (B / (M : ℝ)) ^ r)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul
      (B ^ (M + 1) / (M.factorial : ℝ))
  obtain ⟨r, hr⟩ := ((tendsto_order.mp htend).2 1 zero_lt_one).exists
  have hfac_lower : ∀ s : ℕ, (M.factorial : ℝ) * (M : ℝ) ^ s ≤ ((M + s).factorial : ℝ) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep : (M : ℝ) ≤ ((M + s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_add_right M (s + 1))
      calc
        (M.factorial : ℝ) * (M : ℝ) ^ (s + 1)
          = ((M.factorial : ℝ) * (M : ℝ) ^ s) * (M : ℝ) := by rw [pow_succ]; ring
        _ ≤ ((M + s).factorial : ℝ) * ((M + s + 1 : ℕ) : ℝ) :=
          mul_le_mul ih hstep hM_pos.le (Nat.cast_nonneg _)
        _ = ((M + (s + 1)).factorial : ℝ) := by
          rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]; ring
  let n : ℕ := M + r + 1
  have hn1 : 1 ≤ n := by omega
  have hsub_eq : n - 1 = M + r := by omega
  have hbound_n : ((M + r).factorial : ℝ) ≤ B ^ (M + r + 1) := by
    rw [← hsub_eq]
    exact (hbound n hn1).trans (pow_le_pow_left₀ ht0 (le_max_right 1 t) n)
  have hfac_Mr_pos : (0 : ℝ) < ((M + r).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv_ge : 1 ≤ B ^ (M + r + 1) / ((M + r).factorial : ℝ) :=
    (one_le_div hfac_Mr_pos).mpr hbound_n
  have hdiv_le : B ^ (M + r + 1) / ((M + r).factorial : ℝ) ≤
      (B ^ (M + 1) / (M.factorial : ℝ)) * (B / (M : ℝ)) ^ r := by
    have hnum : B ^ (M + r + 1) = B ^ (M + 1) * B ^ r := by
      rw [← pow_add]; congr 1; omega
    have hden_pos : (0 : ℝ) < (M.factorial : ℝ) * (M : ℝ) ^ r :=
      mul_pos hfac_pos (pow_pos hM_pos r)
    rw [hnum, div_pow, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos (hfac_lower r)
  linarith

/-- Super-exponential recurrence for `(T^{n+1} δ_0)(0)` in Example 1
(`\label{exam:no-Krein-Rutman}`, lines 291–294). -/
theorem noKROp_iterate_zero_recurrence (n : ℕ) :
    ((noKROp^[n + 1]) (Finsupp.single 0 1)) 0 =
      ∑ p ∈ Finset.range (n + 1),
        ((n - p).factorial : ℝ) * ((noKROp^[p]) (Finsupp.single 0 1)) 0 := by
  rw [Function.iterate_succ_apply', noKROp_apply_zero]
  have hsupp : ((noKROp^[n]) (Finsupp.single 0 1)).support ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    rw [Finset.mem_range]
    by_contra! hle
    exact hk (noKROp_iterate_support_le n k (Nat.lt_of_succ_le hle))
  rw [Finset.sum_subset hsupp (fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk)]
  have hrew : ∑ k ∈ Finset.range (n + 1), ((noKROp^[n]) (Finsupp.single 0 1)) k =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ) * ((noKROp^[n - k]) (Finsupp.single 0 1)) 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact noKROp_iterate_coord n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hrew, ← Finset.sum_range_reflect (fun k ↦
    (k.factorial : ℝ) * ((noKROp^[n - k]) (Finsupp.single 0 1)) 0) (n + 1)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hsub : n + 1 - 1 - p = n - p := by omega
  have hsub2 : n - (n - p) = p := by omega
  rw [hsub, hsub2]

/-- In Example 1 (`\label{exam:no-Krein-Rutman}`, lines 290–299), no positive linear functional `ζ`
with `ζ(δ_0) ≠ 0` can be bounded above on the orbit `{Tⁿ(δ_0) | n ∈ ℕ}`. -/
theorem noKROp_not_bddAbove_of_ne_zero
    (ζ : (ℕ →₀ ℝ) →ₚ[ℝ] ℝ) (hζ0 : ζ (Finsupp.single 0 1) ≠ 0) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ζ ((noKROp^[n]) (Finsupp.single 0 1))) := by
  have hζ0_pos : 0 < ζ (Finsupp.single 0 1) :=
    lt_of_le_of_ne (ζ.map_nonneg (Finsupp.single_nonneg.mpr zero_le_one)) hζ0.symm
  have hzero_ge : ∀ n : ℕ, 1 ≤ n →
      ((n - 1).factorial : ℝ) ≤ ((noKROp^[n]) (Finsupp.single 0 1)) 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [noKROp_iterate_zero_recurrence m]
    have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have hterm_nonneg : ∀ p ∈ Finset.range (m + 1),
        0 ≤ ((m - p).factorial : ℝ) * ((noKROp^[p]) (Finsupp.single 0 1)) 0 :=
      fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (noKROp_iterate_nonneg p 0)
    have hle := Finset.single_le_sum hterm_nonneg h0_mem
    simpa using hle
  have hzeta_ge : ∀ n : ℕ, 1 ≤ n →
      ((n - 1).factorial : ℝ) * ζ (Finsupp.single 0 1) ≤
        ζ ((noKROp^[n]) (Finsupp.single 0 1)) := by
    intro n hn
    have hpt_le : ((noKROp^[n]) (Finsupp.single 0 1)) 0 • Finsupp.single 0 (1 : ℝ) ≤
        (noKROp^[n]) (Finsupp.single 0 1) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [Finsupp.single_eq_of_ne hk.ne', noKROp_iterate_nonneg n k]
    calc
      ((n - 1).factorial : ℝ) * ζ (Finsupp.single 0 1)
        ≤ ((noKROp^[n]) (Finsupp.single 0 1)) 0 * ζ (Finsupp.single 0 1) :=
          mul_le_mul_of_nonneg_right (hzero_ge n hn) hζ0_pos.le
      _ = ζ (((noKROp^[n]) (Finsupp.single 0 1)) 0 • Finsupp.single 0 (1 : ℝ)) := by
          rw [map_smul, smul_eq_mul]
      _ ≤ ζ ((noKROp^[n]) (Finsupp.single 0 1)) := ζ.monotone' hpt_le
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ζ (Finsupp.single 0 1))
  have hfac_ge : (N : ℝ) ≤ (N.factorial : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp
    · exact_mod_cast Nat.self_le_factorial N
  have hstep1 : M < ((N + 1 - 1).factorial : ℝ) * ζ (Finsupp.single 0 1) := by
    have h1 : M < (N : ℝ) * ζ (Finsupp.single 0 1) := (div_lt_iff₀ hζ0_pos).mp hN
    have h2 : (N : ℝ) * ζ (Finsupp.single 0 1) ≤ (N.factorial : ℝ) * ζ (Finsupp.single 0 1) :=
      mul_le_mul_of_nonneg_right hfac_ge hζ0_pos.le
    simpa using h1.trans_le h2
  have hstep2 : ((N + 1 - 1).factorial : ℝ) * ζ (Finsupp.single 0 1) ≤ M :=
    (hzeta_ge (N + 1) (Nat.succ_pos N)).trans (hM ⟨N + 1, rfl⟩)
  linarith

end ExampleNoKR

end Papers.arxiv_2512_10646
