module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.CoeffStraight

/-!
# Skew-Shape Coefficient Extractions, Part 1 (Section 8: Lemmas 19–21)

This file formalizes the shared skew-shape Laurent-series extraction engines and Lemmas 19–21
(`\TS`–`\TU`) of Section 8 of Christian Krattenthaler's *Refined enumeration of two-rowed
set-valued standard tableaux via two-coloured Motzkin paths* (`arXiv:2501.09208v2`), extracting
`[z^n]` from the first three summands in Proposition 10 over any field `K` of characteristic zero.
Lemmas 22–28 (`\TV`–`\TTB`) are formalized in `Papers.arxiv_2501_09208.CoeffSkewPart2`.

## Main declarations

* `Papers.arxiv_2501_09208.skewTriples`, `Papers.arxiv_2501_09208.mem_skewTriples`:
  index set `{(c, d, e) | c + d + 2 * e + t = n + f}`.
* `Papers.arxiv_2501_09208.coeff_binom_sub_trinom_div`,
  `Papers.arxiv_2501_09208.coeff_binom_trinom_div_one_add`: unified Lagrange-inversion
  coefficient extraction engines shared with `CoeffSkewPart2`.
* `Papers.arxiv_2501_09208.coeff_V0_pow`: Lemma 19 (`\TS`).
* `Papers.arxiv_2501_09208.coeff_skew_lt_term2`: repaired Lemma 20 (`\TT`), retaining both
  factorial-ratio summands from the partial-fraction decomposition.
* `Papers.arxiv_2501_09208.lemma20_printed_counterexample`: explicit counterexample over `ℚ`
  at `n = 7, f = 2, t = 1, x = 0, y = 0, α = 1` showing the left-hand side of Lemma 20 equals `7`
  whereas the printed single-term right-hand side evaluates to `6 ≠ 7`.
* `Papers.arxiv_2501_09208.coeff_skew_lt_term3`: Lemma 21 (`\TU`).

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`), Section 8:
* Lemma 19 (`\TS`, lines 4017–4029): `coeff_V0_pow`.
* Lemma 20 (`\TT`, lines 4031–4166): `coeff_skew_lt_term2`, `lemma20_printed_counterexample`.
* Lemma 21 (`\TU`, lines 4168–4293): `coeff_skew_lt_term3`.

## Formalization notes

* Section 8, Lemma 20 (`arXiv:2501.09208v2`, lines 4031–4166): in lines 4153–4160 of the proof,
  the second summand carries the factorial ratio `(n - c - f - 1)! / (n - c - d - e - f - 2)!`
  rather than `(n - c - 1)! / (n - c - d - e - 2)!`, so the two summands do not collapse to a
  single term with factor `f`. At `n = 7, f = 2, t = 1, x = 0, y = 0, α = 1` (within the standing
  assumptions `n ≥ 1`, `f ≥ 1`, `0 ≤ t < f`), the left-hand side equals `7` while the printed
  right-hand side evaluates to `6` (`lemma20_printed_counterexample`). The repaired two-term
  identity holds unconditionally (`coeff_skew_lt_term2`).
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Skew index set and shared Laurent-series helpers -/

/-- Finite set of triples `(c, d, e)` of natural numbers satisfying `c + d + 2 * e + t = n + f`
(equivalently `c + d + 2 * e - f + t = n` in `ℤ`). -/
@[expose] def skewTriples (n f t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + f + 1) ×ˢ (Finset.range (n + f + 1) ×ˢ Finset.range (n + f + 1))).filter
    (fun p ↦ p.1 + p.2.1 + 2 * p.2.2 + t = n + f)

/-- Membership in `skewTriples n f t` characterizes `c + d + 2 * e + t = n + f`. -/
@[simp, grind =]
theorem mem_skewTriples {n f t : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ skewTriples n f t ↔ p.1 + p.2.1 + 2 * p.2.2 + t = n + f := by
  simp only [skewTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h⟩⟩

/-- Symmetry of `motzkinGF` in its first two arguments `x` and `y`. -/
theorem motzkinGF_swap_xy {R : Type*} [CommRing R] (x y α : R) :
    motzkinGF y x α = motzkinGF x y α :=
  eq_motzkinGF_of_sq_eq x y α (by rw [add_comm x y]; exact motzkinGF_eq y x α)

/-- Power of the Laurent indeterminate `single 1 1`. -/
theorem single_one_pow {K : Type*} [Field K] (k : ℕ) :
    (single 1 (1 : K) : K⸨X⸩) ^ k = single (k : ℤ) 1 := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih => rw [pow_succ, ih, single_mul_single, mul_one, Nat.cast_succ]

private theorem one_add_C_mul_single_ne_zero {K : Type*} [Field K] (c : K) :
    (1 + HahnSeries.C c * single 1 1 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0; simp [HahnSeries.C_apply] at hc

private theorem C_add_C_mul_single_ne_zero {K : Type*} [Field K] {x α : K}
    (hxα : x ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C x + HahnSeries.C α * single 1 1 : K⸨X⸩) ≠ 0 := by
  intro h0
  rcases hxα with hx | hα
  · have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    exact hx (by simpa [HahnSeries.C_apply] using hc)
  · have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 1) h0
    exact hα (by simpa [HahnSeries.C_apply] using hc)

/-- Nonvanishing of `1 - α X^2` in `K⸨X⸩`. -/
theorem one_sub_C_mul_single_sq_ne_zero {K : Type*} [Field K] (α : K) :
    (1 - HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [HahnSeries.C_apply, pow_two, single_mul_single] at hc

/-- Nonvanishing of `1 + c X + α X^2` in `K⸨X⸩`. -/
theorem one_add_C_mul_single_add_sq_ne_zero {K : Type*} [Field K] (c α : K) :
    (1 + HahnSeries.C c * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [HahnSeries.C_apply, pow_two, single_mul_single] at hc

private theorem nat_choose_rat_eq {n k : ℕ} (h : k ≤ n) :
    (Nat.choose n k : ℚ) =
      (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have hf : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp [(by positivity : (k.factorial : ℚ) ≠ 0),
    (by positivity : ((n - k).factorial : ℚ) ≠ 0)]; linarith [hf]

private theorem fact_eq_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
  have : m = (m - 1) + 1 := by omega
  conv_lhs => rw [this, Nat.factorial_succ]
  push_cast; rw [Nat.cast_sub hm]; ring

private theorem binomialSeries_subst_coe {K : Type*} [Field K] {u : K⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) (M : ℤ) :
    (((PowerSeries.binomialSeries K M).subst u : K⟦X⟧) : K⸨X⸩) = (1 + (u : K⸨X⸩)) ^ M := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hnat (d : ℕ) :
      ((PowerSeries.binomialSeries K (d : ℤ)).subst u : K⟦X⟧) = (1 + u) ^ d := by
    rw [PowerSeries.binomialSeries_nat, PowerSeries.subst_pow hsub, PowerSeries.subst_add hsub,
      PowerSeries.subst_one, PowerSeries.subst_X hsub]
  cases M with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast, hnat d, PowerSeries.coe_pow, PowerSeries.coe_add,
      PowerSeries.coe_one, zpow_natCast]
  | negSucc d =>
    rw [Int.negSucc_eq, show -(↑d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hmul : (PowerSeries.binomialSeries K (-((d + 1 : ℕ) : ℤ))).subst u *
        (1 + u) ^ (d + 1) = 1 := by
      rw [← hnat (d + 1), ← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add,
        neg_add_cancel, PowerSeries.binomialSeries_zero, PowerSeries.subst_one]
    exact eq_inv_of_mul_eq_one_left (by
      simpa only [map_mul, map_pow, map_add, map_one] using
        congrArg (HahnSeries.ofPowerSeries ℤ K) hmul)

private theorem coeff_sub_trinom_div_neg {K : Type*} [Field K] (A B : ℤ)
    {x α : K} (hxα : x ≠ 0 ∨ α ≠ 0) {r : ℤ} (hr : r < 0) :
    ((((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ A -
      (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ B) /
      (HahnSeries.C x + HahnSeries.C α * single 1 1) : K⸨X⸩)).coeff r = 0 := by
  let L : K⟦X⟧ := PowerSeries.C x + PowerSeries.C α * PowerSeries.X
  let u : K⟦X⟧ := PowerSeries.X * L
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have h1u : (1 + (u : K⸨X⸩)) =
      1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 := by
    simp only [u, L, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, pow_two]; ring
  let P : K⟦X⟧ := PowerSeries.binomialSeries K A - PowerSeries.binomialSeries K B
  let G : K⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) P
  have hPG : P = PowerSeries.X * G := by
    ext k; cases k with
    | zero =>
      simp only [P, map_sub, PowerSeries.binomialSeries_coeff, Ring.choose_zero_right,
        zsmul_eq_mul, Int.cast_one, one_mul, sub_self, PowerSeries.coeff_zero_X_mul]
    | succ k => simp [G, PowerSeries.coeff_succ_X_mul]
  have hdiff : (PowerSeries.binomialSeries K A).subst u -
      (PowerSeries.binomialSeries K B).subst u = L * (PowerSeries.X * G.subst u) := by
    rw [← PowerSeries.subst_sub hsub, show PowerSeries.binomialSeries K A -
        PowerSeries.binomialSeries K B = P by rfl, hPG, PowerSeries.subst_mul hsub,
      PowerSeries.subst_X hsub]; simp only [u]; ring
  rw [← h1u, ← binomialSeries_subst_coe hu0 A, ← binomialSeries_subst_coe hu0 B, ← map_sub,
    hdiff, map_mul, show (L : K⸨X⸩) = HahnSeries.C x + HahnSeries.C α * single 1 1 by
      simp [L, HahnSeries.ofPowerSeries_C],
    mul_div_cancel_left₀ _ (C_add_C_mul_single_ne_zero hxα), PowerSeries.coeff_coe, ite_eq_left hr]

private theorem coeff_trinom_div_one_add_neg {K : Type*} [Field K] (M : ℤ) (x α : K)
    {r : ℤ} (hr : r < 0) :
    (((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ M /
      (1 + HahnSeries.C x * single 1 1) : K⸨X⸩)).coeff r = 0 := by
  let u : K⟦X⟧ := PowerSeries.X * (PowerSeries.C x + PowerSeries.C α * PowerSeries.X)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have h1u : (1 + (u : K⸨X⸩)) =
      1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 := by
    simp only [u, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, pow_two]; ring
  have hix : (invOneSubMulX (-x) : K⸨X⸩) = (1 + HahnSeries.C x * single 1 1)⁻¹ := by
    simpa [map_neg, neg_mul, sub_neg_eq_add, one_div] using invOneSubMulX_coe (K := K) (-x)
  rw [← h1u, ← binomialSeries_subst_coe hu0 M, div_eq_mul_inv, ← hix, ← PowerSeries.coe_mul,
    PowerSeries.coeff_coe, ite_eq_left hr]

private theorem binom_expand_motzkinDenom {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (x y α : K) :
    (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ^ (n - 1) =
      ∑ d ∈ Finset.range n,
        HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
          (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1 - d) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  rw [show (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) =
        HahnSeries.C y * single 1 1 + W by simp only [W, map_add]; ring,
    add_pow, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_pow, single_one_pow, ← map_pow HahnSeries.C y d,
    show (Nat.choose (n - 1) d : K⸨X⸩) = HahnSeries.C (Nat.choose (n - 1) d : K) by simp,
    map_mul]; ring

/-! ### Two unified coefficient-extraction engines -/

private theorem coeff_sub_trinom_div_pairs {K : Type*} [Field K] (A B : ℤ) (m : ℕ)
    {x α : K} (hxα : x ≠ 0 ∨ α ≠ 0) :
    ((((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ A -
      (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ B) /
      (HahnSeries.C x + HahnSeries.C α * single 1 1) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ ce ∈ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun p ↦ p.1 + 2 * p.2 + 1 = m)),
        x ^ ce.1 * α ^ ce.2 *
          (((zchoose A ((ce.1 + ce.2 + 1 : ℕ) : ℤ) - zchoose B ((ce.1 + ce.2 + 1 : ℕ) : ℤ)) *
            (Nat.choose (ce.1 + ce.2) ce.2 : ℤ) : ℤ) : K) := by
  rw [coeff_sub_trinom_zpow_div A B m hxα]
  have hk_coeff (k : ℕ) (hk : 1 ≤ k) :
      ((single 1 1 ^ k *
        (HahnSeries.C x + HahnSeries.C α * single 1 1) ^ (k - 1) : K⸨X⸩)).coeff (m : ℤ) =
      if k ≤ m ∧ m - k ≤ k - 1 then
        (Nat.choose (k - 1) (m - k) : K) * x ^ (2 * k - 1 - m) * α ^ (m - k)
      else 0 := by
    rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul,
      add_comm (HahnSeries.C x), add_pow, HahnSeries.coeff_sum]
    have hterm (e : ℕ) :
        ((HahnSeries.C α * single 1 1) ^ e * HahnSeries.C x ^ (k - 1 - e) *
          (Nat.choose (k - 1) e : K⸨X⸩)).coeff ((m : ℤ) - k) =
        if (e : ℤ) = (m : ℤ) - k then
          (Nat.choose (k - 1) e : K) * x ^ (k - 1 - e) * α ^ e
        else 0 := by
      rw [mul_pow, single_one_pow, ← map_pow HahnSeries.C α e,
        ← map_pow HahnSeries.C x (k - 1 - e),
        show (Nat.choose (k - 1) e : K⸨X⸩) = HahnSeries.C (Nat.choose (k - 1) e : K) by simp,
        show HahnSeries.C (α ^ e) * single (e : ℤ) 1 * HahnSeries.C (x ^ (k - 1 - e)) *
          HahnSeries.C (Nat.choose (k - 1) e : K) =
          HahnSeries.C ((Nat.choose (k - 1) e : K) * x ^ (k - 1 - e) * α ^ e) *
            single (e : ℤ) 1 by simp only [map_mul]; ring,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single]
      split_ifs <;> first | omega | simp
    simp_rw [hterm]
    split_ifs with hcond
    · rw [Finset.sum_eq_single (m - k)]
      · rw [ite_eq_left (by omega), show k - 1 - (m - k) = 2 * k - 1 - m by omega]
      · intro e _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (by have := Finset.mem_range.mp he; omega)
  rw [show ∑ k ∈ Finset.Icc 1 m, ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
      ((single 1 1 ^ k *
        (HahnSeries.C x + HahnSeries.C α * single 1 1) ^ (k - 1) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ m - k ≤ k - 1),
        ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
          ((Nat.choose (k - 1) (m - k) : K) * x ^ (2 * k - 1 - m) * α ^ (m - k)) by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ m - k ≤ k - 1) _)]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [hk_coeff k hk.1.1, ite_eq_left ⟨hk.1.2, hk.2⟩]
    · intro k hk hnot; rw [Finset.mem_filter, not_and] at hnot
      have hk' := Finset.mem_Icc.mp hk
      rw [hk_coeff k hk'.1, ite_eq_right (by have := hnot hk; omega), mul_zero]]
  refine Finset.sum_bij (fun k _ ↦ (2 * k - 1 - m, m - k))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have h2 := (Prod.mk.inj heq).2; omega)
    (fun ⟨c, e⟩ hce ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hce
      exact ⟨c + e + 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
        by simp [show 2 * (c + e + 1) - 1 - m = c by omega,
          show m - (c + e + 1) = e by omega]⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk; dsimp only
      rw [show 2 * k - 1 - m + (m - k) = k - 1 by omega, show k - 1 + 1 = k by omega]
      push_cast; ring)

private theorem coeff_trinom_div_one_add_pairs {K : Type*} [Field K] (M : ℤ) (m : ℕ) (x α : K) :
    (((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ M /
      (1 + HahnSeries.C x * single 1 1) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ ce ∈ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun p ↦ p.1 + 2 * p.2 = m)),
        x ^ ce.1 * α ^ ce.2 *
          ((zchoose M (ce.2 : ℤ) * zchoose (M - 1 - ce.2) (ce.1 : ℤ) : ℤ) : K) := by
  have hshift :
      (((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ M /
        (1 + HahnSeries.C x * single 1 1) : K⸨X⸩)).coeff (m : ℤ) =
      ((single 1 1 *
        (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ M /
        (1 + HahnSeries.C x * single 1 1) : K⸨X⸩)).coeff ((m + 1 : ℕ) : ℤ) := by
    rw [mul_div_assoc, HahnSeries.coeff_single_mul, one_mul,
      show ((m + 1 : ℕ) : ℤ) - 1 = m by omega]
  rw [hshift, coeff_X_mul_trinom_zpow_div_one_add M (m + 1) x α]
  rw [show ∑ e ∈ Finset.range (m + 1 + 1), (zchoose M (e : ℤ) : K) * α ^ e *
      ((single 1 1 ^ (2 * e + 1) *
        (1 + HahnSeries.C x * single 1 1) ^ (M - 1 - e) : K⸨X⸩)).coeff ((m + 1 : ℕ) : ℤ) =
      ∑ e ∈ (Finset.range (m + 2)).filter (fun e ↦ 2 * e ≤ m),
        (zchoose M (e : ℤ) : K) * α ^ e *
          ((zchoose (M - 1 - e) ((m - 2 * e : ℕ) : ℤ) : K) * x ^ (m - 2 * e)) by
    rw [← Finset.sum_subset (Finset.filter_subset (fun e ↦ 2 * e ≤ m) (Finset.range (m + 2)))]
    · exact Finset.sum_congr rfl fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_C_mul_X_zpow,
          ite_eq_right (by omega),
          show ((m + 1 : ℕ) : ℤ) - ((2 * e + 1 : ℕ) : ℤ) = ((m - 2 * e : ℕ) : ℤ) by omega,
          Int.toNat_natCast]
    · intro e he hnot; rw [Finset.mem_filter, not_and] at hnot
      rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_C_mul_X_zpow,
        ite_eq_left (by have := hnot he; omega), mul_zero]]
  refine Finset.sum_bij (fun e _ ↦ (m - 2 * e, e))
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at he
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)
    (fun ⟨c, e⟩ hce ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hce
      exact ⟨e, by simp only [Finset.mem_filter, Finset.mem_range]; omega,
        by simp [show m - 2 * e = c by omega]⟩)
    (fun _ _ ↦ by dsimp only; push_cast; ring)

private theorem binom_div_rat_id {n r a c d e' : ℕ}
    (h : c + d + 2 * e' + r + 2 = n) (har : a ≤ r) :
    (Nat.choose (n - 1) d : ℚ) *
        (zchoose (((n - 1 - d : ℕ) : ℤ) - a) ((c + e' + 1 : ℕ) : ℤ) : ℚ) *
        (Nat.choose (c + e') e' : ℚ) =
      ((n - 1).factorial : ℚ) * ((n - d - a - 1).factorial : ℚ) /
        ((c + e' + 1 : ℕ) : ℚ) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact e' * invFact (((e' + (r - a) : ℕ) : ℤ)) := by
  set M : ℕ := n - d - a - 1
  rw [show (((n - 1 - d : ℕ) : ℤ) - a) = (M : ℤ) by omega, zchoose_natCast_natCast,
    Int.cast_natCast, nat_choose_rat_eq (by omega : d ≤ n - 1),
    nat_choose_rat_eq (by omega : c + e' + 1 ≤ M),
    nat_choose_rat_eq (Nat.le_add_left e' c),
    show (n : ℤ) - d - 1 = ((n - 1 - d : ℕ) : ℤ) by omega,
    invFact_natCast, invFact_natCast, invFact_natCast, invFact_natCast, invFact_natCast,
    show M - (c + e' + 1) = e' + (r - a) by omega, show c + e' - e' = c by omega,
    fact_eq_mul_pred (by omega : 1 ≤ c + e' + 1), show c + e' + 1 - 1 = c + e' by omega]
  field_simp [(by positivity : (c.factorial : ℚ) ≠ 0), (by positivity : (d.factorial : ℚ) ≠ 0),
    (by positivity : (e'.factorial : ℚ) ≠ 0), (by positivity : ((n - 1 - d).factorial : ℚ) ≠ 0),
    (by positivity : ((c + e').factorial : ℚ) ≠ 0),
    (by positivity : ((e' + (r - a)).factorial : ℚ) ≠ 0),
    (by positivity : ((c + e' + 1 : ℕ) : ℚ) ≠ 0)]

private theorem binom_one_add_rat_id {n r a c d e' : ℕ}
    (h : c + d + 2 * e' + r + 2 = n) (har : a ≤ r) :
    (Nat.choose (n - 1) d : ℚ) *
        (zchoose (((n - 1 - d : ℕ) : ℤ) - a) (e' : ℤ) : ℚ) *
        (zchoose ((((n - 1 - d : ℕ) : ℤ) - a) - 1 - e') (c : ℤ) : ℚ) =
      ((n - 1).factorial : ℚ) * ((n - d - a - 1).factorial : ℚ) /
        ((c + e' + (r - a) + 1 : ℕ) : ℚ) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact e' * invFact (((e' + (r - a) : ℕ) : ℤ)) := by
  set M : ℕ := n - d - a - 1
  set K0 : ℕ := c + e' + (r - a)
  rw [show (((n - 1 - d : ℕ) : ℤ) - a) = (M : ℤ) by omega,
    show (M : ℤ) - 1 - e' = (K0 : ℤ) by omega,
    zchoose_natCast_natCast, zchoose_natCast_natCast, Int.cast_natCast, Int.cast_natCast,
    nat_choose_rat_eq (by omega : d ≤ n - 1), nat_choose_rat_eq (by omega : e' ≤ M),
    nat_choose_rat_eq (by omega : c ≤ K0),
    show (n : ℤ) - d - 1 = ((n - 1 - d : ℕ) : ℤ) by omega,
    invFact_natCast, invFact_natCast, invFact_natCast, invFact_natCast, invFact_natCast,
    show M - e' = K0 + 1 by omega, show K0 - c = e' + (r - a) by omega,
    fact_eq_mul_pred (by omega : 1 ≤ K0 + 1), show K0 + 1 - 1 = K0 by omega]
  field_simp [(by positivity : (c.factorial : ℚ) ≠ 0), (by positivity : (d.factorial : ℚ) ≠ 0),
    (by positivity : (e'.factorial : ℚ) ≠ 0), (by positivity : ((n - 1 - d).factorial : ℚ) ≠ 0),
    (by positivity : (K0.factorial : ℚ) ≠ 0),
    (by positivity : ((e' + (r - a)).factorial : ℚ) ≠ 0),
    (by positivity : ((K0 + 1 : ℕ) : ℚ) ≠ 0)]

private theorem sigma_prod_add_inj {p : ℕ} {a b : Σ _ : ℕ, ℕ × ℕ}
    (h : (a.2.1, a.1, a.2.2 + p + 1) = (b.2.1, b.1, b.2.2 + p + 1)) : a = b := by
  rcases a with ⟨d₁, c₁, e₁⟩; rcases b with ⟨d₂, c₂, e₂⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, he⟩ := h
  have : e₁ = e₂ := by omega
  subst this; rfl

/-- Unified coefficient extraction for `(1 + (x + y)X + α X^2)^(n - 1)` times a difference of
negative powers of `1 + x X + α X^2` divided by `x + α X`. -/
theorem coeff_binom_sub_trinom_div {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (f t p r a b : ℕ) (hpr : r + f = 2 * p + t) (har : a ≤ r) (hbr : b ≤ r)
    {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0) :
    ((HahnSeries.C α ^ (p + 1) * single ((r + 1 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        (((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (-(a : ℤ)) -
          (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (-(b : ℤ))) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1))) : K⸨X⸩)).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) * ((n - cde.2.1 - a - 1).factorial : ℚ) /
              ((cde.1 : ℚ) + cde.2.2 - p) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - p - 1) *
              invFact ((cde.2.2 : ℤ) - p + r - a - 1) -
            ((n - 1).factorial : ℚ) * ((n - cde.2.1 - b - 1).factorial : ℚ) /
              ((cde.1 : ℚ) + cde.2.2 - p) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - p - 1) *
              invFact ((cde.2.2 : ℤ) - p + r - b - 1)) : ℚ) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  have hWne : W ≠ 0 := one_add_C_mul_single_add_sq_ne_zero x α
  have hrew :
      (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        ((W ^ (-(a : ℤ)) - W ^ (-(b : ℤ))) / (HahnSeries.C x + HahnSeries.C α * single 1 1)) =
      ∑ d ∈ Finset.range n,
        HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
          ((W ^ (((n - 1 - d : ℕ) : ℤ) - a) - W ^ (((n - 1 - d : ℕ) : ℤ) - b)) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1)) := by
    rw [binom_expand_motzkinDenom hn x y α, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hmul (u : ℕ) : W ^ (n - 1 - d) * W ^ (-(u : ℤ)) = W ^ (((n - 1 - d : ℕ) : ℤ) - u) := by
      rw [← zpow_natCast W (n - 1 - d), ← zpow_add₀ hWne, sub_eq_add_neg]
    calc HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 * W ^ (n - 1 - d) *
          ((W ^ (-(a : ℤ)) - W ^ (-(b : ℤ))) / (HahnSeries.C x + HahnSeries.C α * single 1 1))
        = HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
            ((W ^ (n - 1 - d) * W ^ (-(a : ℤ)) - W ^ (n - 1 - d) * W ^ (-(b : ℤ))) /
              (HahnSeries.C x + HahnSeries.C α * single 1 1)) := by ring
      _ = _ := by rw [hmul a, hmul b]
  change (HahnSeries.C α ^ (p + 1) * single ((r + 1 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        ((W ^ (-(a : ℤ)) - W ^ (-(b : ℤ))) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1)))).coeff (n : ℤ) = _
  rw [show HahnSeries.C α ^ (p + 1) * single ((r + 1 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        ((W ^ (-(a : ℤ)) - W ^ (-(b : ℤ))) / (HahnSeries.C x + HahnSeries.C α * single 1 1))) =
      HahnSeries.C (α ^ (p + 1)) * (single ((r + 1 : ℕ) : ℤ) 1 *
        ∑ d ∈ Finset.range n,
          HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
            ((W ^ (((n - 1 - d : ℕ) : ℤ) - a) - W ^ (((n - 1 - d : ℕ) : ℤ) - b)) /
              (HahnSeries.C x + HahnSeries.C α * single 1 1))) by
    rw [← hrew, map_pow, mul_assoc],
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum, Finset.mul_sum]
  let Q : ℕ → ℕ → ℕ → ℚ := fun d c e' ↦
    (Nat.choose (n - 1) d : ℚ) *
      (((zchoose (((n - 1 - d : ℕ) : ℤ) - a) ((c + e' + 1 : ℕ) : ℤ) : ℚ) -
        (zchoose (((n - 1 - d : ℕ) : ℤ) - b) ((c + e' + 1 : ℕ) : ℤ) : ℚ)) *
        (Nat.choose (c + e') e' : ℚ))
  have hterm_d (d : ℕ) (_ : d ∈ Finset.range n) :
      α ^ (p + 1) * (HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
        ((W ^ (((n - 1 - d : ℕ) : ℤ) - a) - W ^ (((n - 1 - d : ℕ) : ℤ) - b)) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1))).coeff
        ((n : ℤ) - ((r + 1 : ℕ) : ℤ)) =
      if d + r + 1 ≤ n then
        ∑ ce ∈ ((Finset.range (n - d - r) ×ˢ Finset.range (n - d - r)).filter
            (fun q ↦ q.1 + 2 * q.2 + 1 = n - d - r - 1)),
          x ^ ce.1 * y ^ d * α ^ (ce.2 + p + 1) * (Q d ce.1 ce.2 : K)
      else 0 := by
    rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single_mul, one_mul]
    split_ifs with hdr
    · set m : ℕ := n - d - r - 1
      rw [show (n : ℤ) - ((r + 1 : ℕ) : ℤ) - d = (m : ℤ) by omega,
        coeff_sub_trinom_div_pairs (((n - 1 - d : ℕ) : ℤ) - a) (((n - 1 - d : ℕ) : ℤ) - b) m hxα,
        show n - d - r = m + 1 by omega, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ce _ ↦ ?_
      dsimp only [Q]; rw [show ce.2 + p + 1 = ce.2 + (p + 1) by omega, pow_add]; push_cast; ring
    · rw [coeff_sub_trinom_div_neg _ _ hxα (by omega), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm_d, ← Finset.sum_subset
      (Finset.filter_subset (fun d ↦ d + r + 1 ≤ n) (Finset.range n))]
  · rw [show (∑ d ∈ (Finset.range n).filter (fun d ↦ d + r + 1 ≤ n),
          if d + r + 1 ≤ n then
            ∑ ce ∈ ((Finset.range (n - d - r) ×ˢ Finset.range (n - d - r)).filter
                (fun q ↦ q.1 + 2 * q.2 + 1 = n - d - r - 1)),
              x ^ ce.1 * y ^ d * α ^ (ce.2 + p + 1) * (Q d ce.1 ce.2 : K)
          else 0) =
        ∑ d ∈ (Finset.range n).filter (fun d ↦ d + r + 1 ≤ n),
          ∑ ce ∈ ((Finset.range (n - d - r) ×ˢ Finset.range (n - d - r)).filter
              (fun q ↦ q.1 + 2 * q.2 + 1 = n - d - r - 1)),
            x ^ ce.1 * y ^ d * α ^ (ce.2 + p + 1) * (Q d ce.1 ce.2 : K) by
      exact Finset.sum_congr rfl fun d hd ↦ ite_eq_left (Finset.mem_filter.mp hd).2,
      Finset.sum_sigma']
    let rhsTerm : ℕ × ℕ × ℕ → K := fun cde ↦
      x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
        (((((n - 1).factorial : ℚ) * ((n - cde.2.1 - a - 1).factorial : ℚ) /
            ((cde.1 : ℚ) + cde.2.2 - p) *
            invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
            invFact ((cde.2.2 : ℤ) - p - 1) *
            invFact ((cde.2.2 : ℤ) - p + r - a - 1) -
          ((n - 1).factorial : ℚ) * ((n - cde.2.1 - b - 1).factorial : ℚ) /
            ((cde.1 : ℚ) + cde.2.2 - p) *
            invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
            invFact ((cde.2.2 : ℤ) - p - 1) *
            invFact ((cde.2.2 : ℤ) - p + r - b - 1)) : ℚ) : K)
    change _ = ∑ cde ∈ skewTriples n f t, rhsTerm cde
    rw [show ∑ cde ∈ skewTriples n f t, rhsTerm cde =
        ∑ cde ∈ (skewTriples n f t).filter (fun q ↦ p + 1 ≤ q.2.2), rhsTerm cde by
      rw [← Finset.sum_subset (Finset.filter_subset (fun q : ℕ × ℕ × ℕ ↦ p + 1 ≤ q.2.2) _)]
      intro cde hcde hnot; rw [Finset.mem_filter, not_and] at hnot
      have hlt : (cde.2.2 : ℤ) - p - 1 < 0 := by have := hnot hcde; omega
      simp [rhsTerm, invFact_of_neg hlt]]
    refine Finset.sum_bij (fun s _ ↦ (s.2.1, s.1, s.2.2 + p + 1))
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
        simp only [Finset.mem_filter, mem_skewTriples]; omega)
      (fun _ _ _ _ heq ↦ sigma_prod_add_inj heq)
      (fun ⟨c, d, e⟩ hmem ↦ by
        simp only [Finset.mem_filter, mem_skewTriples] at hmem
        refine ⟨⟨d, (c, e - p - 1)⟩, ?_, by simp [show e - p - 1 + p + 1 = e by omega]⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
        dsimp only [rhsTerm, Q]; congr 2
        have hsum : s.2.1 + s.1 + 2 * s.2.2 + r + 2 = n := by omega
        have h1 := binom_div_rat_id (n := n) (r := r) (a := a) hsum har
        have h2 := binom_div_rat_id (n := n) (r := r) (a := b) hsum hbr
        have hQ : (Nat.choose (n - 1) s.1 : ℚ) *
            (((zchoose (((n - 1 - s.1 : ℕ) : ℤ) - a) ((s.2.1 + s.2.2 + 1 : ℕ) : ℤ) : ℚ) -
              (zchoose (((n - 1 - s.1 : ℕ) : ℤ) - b) ((s.2.1 + s.2.2 + 1 : ℕ) : ℤ) : ℚ)) *
              (Nat.choose (s.2.1 + s.2.2) s.2.2 : ℚ)) =
            (Nat.choose (n - 1) s.1 : ℚ) *
              (zchoose (((n - 1 - s.1 : ℕ) : ℤ) - a) ((s.2.1 + s.2.2 + 1 : ℕ) : ℤ) : ℚ) *
              (Nat.choose (s.2.1 + s.2.2) s.2.2 : ℚ) -
            (Nat.choose (n - 1) s.1 : ℚ) *
              (zchoose (((n - 1 - s.1 : ℕ) : ℤ) - b) ((s.2.1 + s.2.2 + 1 : ℕ) : ℤ) : ℚ) *
              (Nat.choose (s.2.1 + s.2.2) s.2.2 : ℚ) := by ring
        rw [hQ, h1, h2,
          show ((s.2.1 : ℚ) + ((s.2.2 + p + 1 : ℕ) : ℚ) - p) = ((s.2.1 + s.2.2 + 1 : ℕ) : ℚ) by
            push_cast; ring,
          show (((s.2.2 + p + 1 : ℕ) : ℤ) - p - 1) = (s.2.2 : ℤ) by omega,
          show (((s.2.2 + p + 1 : ℕ) : ℤ) - p + r - a - 1) = ((s.2.2 + (r - a) : ℕ) : ℤ) by omega,
          show (((s.2.2 + p + 1 : ℕ) : ℤ) - p + r - b - 1) = ((s.2.2 + (r - b) : ℕ) : ℤ) by omega])
  · intro d hd hnot; rw [Finset.mem_filter, not_and] at hnot; exact ite_eq_right (hnot hd)

/-- Unified coefficient extraction for `(1 + (x + y)X + α X^2)^(n - 1)` times a negative power of
`1 + x X + α X^2` divided by `1 + x X`. -/
theorem coeff_binom_trinom_div_one_add {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (f t p r a : ℕ) (hpr : r + f = 2 * p + t) (har : a ≤ r) (x y α : K) :
    ((HahnSeries.C α ^ (p + 1) * single ((r + 2 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        ((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (-(a : ℤ)) /
          (1 + HahnSeries.C x * single 1 1))) : K⸨X⸩)).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) * ((n - cde.2.1 - a - 1).factorial : ℚ) /
              ((n : ℚ) - cde.2.1 - cde.2.2 + p - a) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - p - 1) *
              invFact ((cde.2.2 : ℤ) - p + r - a - 1)) : ℚ) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  have hWne : W ≠ 0 := one_add_C_mul_single_add_sq_ne_zero x α
  have hrew :
      (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        (W ^ (-(a : ℤ)) / (1 + HahnSeries.C x * single 1 1)) =
      ∑ d ∈ Finset.range n,
        HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
          (W ^ (((n - 1 - d : ℕ) : ℤ) - a) / (1 + HahnSeries.C x * single 1 1)) := by
    rw [binom_expand_motzkinDenom hn x y α, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hmul : W ^ (n - 1 - d) * W ^ (-(a : ℤ)) = W ^ (((n - 1 - d : ℕ) : ℤ) - a) := by
      rw [← zpow_natCast W (n - 1 - d), ← zpow_add₀ hWne, sub_eq_add_neg]
    calc HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 * W ^ (n - 1 - d) *
          (W ^ (-(a : ℤ)) / (1 + HahnSeries.C x * single 1 1))
        = HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
            ((W ^ (n - 1 - d) * W ^ (-(a : ℤ))) / (1 + HahnSeries.C x * single 1 1)) := by ring
      _ = _ := by rw [hmul]
  change (HahnSeries.C α ^ (p + 1) * single ((r + 2 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        (W ^ (-(a : ℤ)) / (1 + HahnSeries.C x * single 1 1)))).coeff (n : ℤ) = _
  rw [show HahnSeries.C α ^ (p + 1) * single ((r + 2 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        (W ^ (-(a : ℤ)) / (1 + HahnSeries.C x * single 1 1))) =
      HahnSeries.C (α ^ (p + 1)) * (single ((r + 2 : ℕ) : ℤ) 1 *
        ∑ d ∈ Finset.range n,
          HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
            (W ^ (((n - 1 - d : ℕ) : ℤ) - a) / (1 + HahnSeries.C x * single 1 1))) by
    rw [← hrew, map_pow, mul_assoc],
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum, Finset.mul_sum]
  let Q : ℕ → ℕ → ℕ → ℚ := fun d c e' ↦
    (Nat.choose (n - 1) d : ℚ) *
      (zchoose (((n - 1 - d : ℕ) : ℤ) - a) (e' : ℤ) : ℚ) *
      (zchoose ((((n - 1 - d : ℕ) : ℤ) - a) - 1 - e') (c : ℤ) : ℚ)
  have hterm_d (d : ℕ) (_ : d ∈ Finset.range n) :
      α ^ (p + 1) * (HahnSeries.C ((Nat.choose (n - 1) d : K) * y ^ d) * single (d : ℤ) 1 *
        (W ^ (((n - 1 - d : ℕ) : ℤ) - a) / (1 + HahnSeries.C x * single 1 1))).coeff
        ((n : ℤ) - ((r + 2 : ℕ) : ℤ)) =
      if d + r + 2 ≤ n then
        ∑ ce ∈ ((Finset.range (n - d - r - 1) ×ˢ Finset.range (n - d - r - 1)).filter
            (fun q ↦ q.1 + 2 * q.2 = n - d - r - 2)),
          x ^ ce.1 * y ^ d * α ^ (ce.2 + p + 1) * (Q d ce.1 ce.2 : K)
      else 0 := by
    rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single_mul, one_mul]
    split_ifs with hdr
    · set m : ℕ := n - d - r - 2
      rw [show (n : ℤ) - ((r + 2 : ℕ) : ℤ) - d = (m : ℤ) by omega,
        coeff_trinom_div_one_add_pairs (((n - 1 - d : ℕ) : ℤ) - a) m x α,
        show n - d - r - 1 = m + 1 by omega, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ce _ ↦ ?_
      dsimp only [Q]; rw [show ce.2 + p + 1 = ce.2 + (p + 1) by omega, pow_add]; push_cast; ring
    · rw [coeff_trinom_div_one_add_neg _ x α (by omega), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm_d, ← Finset.sum_subset
      (Finset.filter_subset (fun d ↦ d + r + 2 ≤ n) (Finset.range n))]
  · rw [show (∑ d ∈ (Finset.range n).filter (fun d ↦ d + r + 2 ≤ n),
          if d + r + 2 ≤ n then
            ∑ ce ∈ ((Finset.range (n - d - r - 1) ×ˢ Finset.range (n - d - r - 1)).filter
                (fun q ↦ q.1 + 2 * q.2 = n - d - r - 2)),
              x ^ ce.1 * y ^ d * α ^ (ce.2 + p + 1) * (Q d ce.1 ce.2 : K)
          else 0) =
        ∑ d ∈ (Finset.range n).filter (fun d ↦ d + r + 2 ≤ n),
          ∑ ce ∈ ((Finset.range (n - d - r - 1) ×ˢ Finset.range (n - d - r - 1)).filter
              (fun q ↦ q.1 + 2 * q.2 = n - d - r - 2)),
            x ^ ce.1 * y ^ d * α ^ (ce.2 + p + 1) * (Q d ce.1 ce.2 : K) by
      exact Finset.sum_congr rfl fun d hd ↦ ite_eq_left (Finset.mem_filter.mp hd).2,
      Finset.sum_sigma']
    let rhsTerm : ℕ × ℕ × ℕ → K := fun cde ↦
      x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
        (((((n - 1).factorial : ℚ) * ((n - cde.2.1 - a - 1).factorial : ℚ) /
            ((n : ℚ) - cde.2.1 - cde.2.2 + p - a) *
            invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
            invFact ((cde.2.2 : ℤ) - p - 1) *
            invFact ((cde.2.2 : ℤ) - p + r - a - 1)) : ℚ) : K)
    change _ = ∑ cde ∈ skewTriples n f t, rhsTerm cde
    rw [show ∑ cde ∈ skewTriples n f t, rhsTerm cde =
        ∑ cde ∈ (skewTriples n f t).filter (fun q ↦ p + 1 ≤ q.2.2), rhsTerm cde by
      rw [← Finset.sum_subset (Finset.filter_subset (fun q : ℕ × ℕ × ℕ ↦ p + 1 ≤ q.2.2) _)]
      intro cde hcde hnot; rw [Finset.mem_filter, not_and] at hnot
      have hlt : (cde.2.2 : ℤ) - p - 1 < 0 := by have := hnot hcde; omega
      simp [rhsTerm, invFact_of_neg hlt]]
    refine Finset.sum_bij (fun s _ ↦ (s.2.1, s.1, s.2.2 + p + 1))
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
        simp only [Finset.mem_filter, mem_skewTriples]; omega)
      (fun ⟨d₁, ⟨c₁, e₁⟩⟩ _ ⟨d₂, ⟨c₂, e₂⟩⟩ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, he⟩ := heq; have : e₁ = e₂ := by omega
        subst this; rfl)
      (fun ⟨c, d, e⟩ hmem ↦ by
        simp only [Finset.mem_filter, mem_skewTriples] at hmem
        refine ⟨⟨d, (c, e - p - 1)⟩, ?_, by simp [show e - p - 1 + p + 1 = e by omega]⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
        dsimp only [rhsTerm, Q]; congr 2
        have hsum : s.2.1 + s.1 + 2 * s.2.2 + r + 2 = n := by omega
        rw [binom_one_add_rat_id (n := n) (r := r) (a := a) hsum har,
          show ((n : ℚ) - s.1 - ((s.2.2 + p + 1 : ℕ) : ℚ) + p - a) =
            ((s.2.1 + s.2.2 + (r - a) + 1 : ℕ) : ℚ) by
              have hq : (n : ℚ) = (s.2.1 : ℚ) + s.1 + 2 * s.2.2 + r + 2 := by
                exact_mod_cast hsum.symm
              push_cast [Nat.cast_sub har]; linarith,
          show (((s.2.2 + p + 1 : ℕ) : ℤ) - p - 1) = (s.2.2 : ℤ) by omega,
          show (((s.2.2 + p + 1 : ℕ) : ℤ) - p + r - a - 1) = ((s.2.2 + (r - a) : ℕ) : ℤ) by omega])
  · intro d hd hnot; rw [Finset.mem_filter, not_and] at hnot; exact ite_eq_right (hnot hd)

private theorem fact_mul_invFact_cancel {m : ℕ} :
    (m.factorial : ℚ) * invFact (m : ℤ) = 1 := by
  rw [invFact_natCast, mul_inv_cancel₀ (by positivity)]

/-! ### Section 8, Lemma 19 (`\TS`) -/

/-- **Lemma 19 (`\TS`)**: for `n ≥ 1` and any `f : ℕ`, `y α : K`,
`[z^n] (α z / (1 - y z))^f = α^f * y^(n - f) * C(n - 1, f - 1)`. -/
theorem coeff_V0_pow {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (f : ℕ) (y α : K) :
    (((HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1) : K⸨X⸩) ^ f)).coeff
        (n : ℤ) =
      α ^ f * y ^ (n - f) * (zchoose ((n : ℤ) - 1) ((f : ℤ) - 1) : K) := by
  rw [mul_div_assoc, mul_pow, ← map_pow HahnSeries.C α f, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, coeff_U0_pow hn f y]; ring

/-! ### Section 8, Lemma 20 (`\TT`, repaired) and printed-RHS counterexample -/

/-- **Lemma 20 (`\TT`, repaired)**: for `n ≥ 1`, `f ≥ 1`, `t : ℕ`, and `x y α : K` with
`x ≠ 0 ∨ α ≠ 0` in a characteristic-zero field, extracts
`[z^n] (α^(f + 1) (z M(z))^(t + 1) / (1 + x z M(z)) * ((z M(z))^f - (z / (1 - y z))^f) /
  (x + α z M(z)))`. -/
theorem coeff_skew_lt_term2 {K : Type*} [Field K] [CharZero K] {n f : ℕ} (hn : 1 ≤ n)
    (hf : 1 ≤ f) (t : ℕ) (x y α : K) (hxα : x ≠ 0 ∨ α ≠ 0) :
    ((HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 1) /
        (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
      (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ f -
        (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ f) /
        (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)))).coeff
        (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((f + t : ℚ) * ((n - 1).factorial : ℚ) /
              (((cde.1 : ℚ) + cde.2.2 - f) * ((cde.1 : ℚ) + cde.2.2 + t)) *
              invFact cde.1 * invFact cde.2.1 *
              invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) + t - 1)) -
            ((t : ℚ) * ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
              (((cde.1 : ℚ) + cde.2.2 - f) * ((cde.1 : ℚ) + cde.2.2 - f + t)) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((cde.2.2 : ℤ) - f + t - 1))) : ℚ) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let g : K⸨X⸩ :=
    (HahnSeries.C α ^ (f + 1) * single 1 1 ^ (t + 1) / (1 + HahnSeries.C x * single 1 1)) *
      ((single 1 1 ^ f - (single 1 1 / W) ^ f) / (HahnSeries.C x + HahnSeries.C α * single 1 1))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      (HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 1) /
        (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
      (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ f -
        (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ f) /
        (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
    have hq := motzkinCoord_laurentSubst_div_one_sub_y x y α
    simp only [g, W, map_mul, map_div₀, map_sub, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, hq, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  have hpf : ((1 - HahnSeries.C α * single 1 1 ^ 2) /
      ((HahnSeries.C x + HahnSeries.C α * single 1 1) *
        (1 + HahnSeries.C x * single 1 1)) : K⸨X⸩) =
      1 / (HahnSeries.C x + HahnSeries.C α * single 1 1) -
        single 1 1 / (1 + HahnSeries.C x * single 1 1) := by
    rw [div_sub_div _ _ (C_add_C_mul_single_ne_zero hxα) (one_add_C_mul_single_ne_zero x)]
    congr 1; ring
  have hsplit : g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α ^ (f + 1) * single ((f + t + 1 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * ((W ^ (-((0 : ℕ) : ℤ)) - W ^ (-(f : ℤ))) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1))) -
      (HahnSeries.C α ^ (f + 1) * single ((f + t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * (W ^ (-((0 : ℕ) : ℤ)) / (1 + HahnSeries.C x * single 1 1))) -
       HahnSeries.C α ^ (f + 1) * single ((f + t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * (W ^ (-(f : ℤ)) / (1 + HahnSeries.C x * single 1 1)))) := by
    have hWf : (single 1 1 ^ f - (single 1 1 / W) ^ f : K⸨X⸩) =
        single 1 1 ^ f * (W ^ (-((0 : ℕ) : ℤ)) - W ^ (-(f : ℤ))) := by
      rw [div_pow, div_eq_mul_inv, ← zpow_natCast W f, ← zpow_neg, Nat.cast_zero, neg_zero,
        zpow_zero]; ring
    have hs1 : single ((f + t + 1 : ℕ) : ℤ) (1 : K) = single 1 1 ^ (t + 1) * single 1 1 ^ f := by
      rw [← pow_add, single_one_pow, show ((t + 1 + f : ℕ) : ℤ) = ((f + t + 1 : ℕ) : ℤ) by omega]
    have hs2 : single ((f + t + 2 : ℕ) : ℤ) (1 : K) =
        single ((f + t + 1 : ℕ) : ℤ) 1 * single 1 1 := by
      rw [single_mul_single, mul_one, show ((f + t + 1 : ℕ) : ℤ) + 1 = ((f + t + 2 : ℕ) : ℤ) by
        omega]
    dsimp only [g]
    calc (HahnSeries.C α ^ (f + 1) * single 1 1 ^ (t + 1) / (1 + HahnSeries.C x * single 1 1)) *
          ((single 1 1 ^ f - (single 1 1 / W) ^ f) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1)) * D ^ (n - 1) *
          (1 - HahnSeries.C α * single 1 1 ^ 2)
        = HahnSeries.C α ^ (f + 1) * (single 1 1 ^ (t + 1) * single 1 1 ^ f) * D ^ (n - 1) *
          (W ^ (-((0 : ℕ) : ℤ)) - W ^ (-(f : ℤ))) *
          ((1 - HahnSeries.C α * single 1 1 ^ 2) /
            ((HahnSeries.C x + HahnSeries.C α * single 1 1) *
              (1 + HahnSeries.C x * single 1 1))) := by
          rw [hWf, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [hpf, ← hs1, hs2]; ring
  change (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff (n : ℤ) = _
  rw [hsplit, HahnSeries.coeff_sub, HahnSeries.coeff_sub]
  dsimp only [D, W]
  rw [coeff_binom_sub_trinom_div hn f t f (f + t) 0 f (by omega) (by omega) (by omega) hxα,
    coeff_binom_trinom_div_one_add hn f t f (f + t) 0 (by omega) (by omega) x y α,
    coeff_binom_trinom_div_one_add hn f t f (f + t) f (by omega) (by omega) x y α,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun cde hcde ↦ ?_
  rw [mem_skewTriples] at hcde
  rw [← mul_sub, ← mul_sub, ← Rat.cast_sub, ← Rat.cast_sub]
  congr 2
  by_cases he : (cde.2.2 : ℤ) - f - 1 < 0
  · simp [invFact_of_neg he]
  · have hinv_cancel :
        ((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1) = 1 := by
      rw [Nat.sub_zero, show (n : ℤ) - cde.2.1 - 1 = ((n - cde.2.1 - 1 : ℕ) : ℤ) by omega]
      exact fact_mul_invFact_cancel
    have hsum_q : (n : ℚ) + f = (cde.1 : ℚ) + cde.2.1 + 2 * cde.2.2 + t := by
      exact_mod_cast hcde.symm
    have hd1 : (cde.1 : ℚ) + cde.2.2 - f ≠ 0 := by
      have : (0 : ℚ) < (cde.1 : ℚ) + cde.2.2 - f := by
        have : (f : ℚ) + 1 ≤ cde.2.2 := by exact_mod_cast (by omega : f + 1 ≤ cde.2.2)
        linarith [(by positivity : (0 : ℚ) ≤ cde.1)]
      exact ne_of_gt this
    have hd2 : (cde.1 : ℚ) + cde.2.2 + t ≠ 0 := by
      have : (0 : ℚ) < (cde.1 : ℚ) + cde.2.2 + t := by
        have : (1 : ℚ) ≤ cde.2.2 := by exact_mod_cast (by omega : 1 ≤ cde.2.2)
        linarith [(by positivity : (0 : ℚ) ≤ cde.1), (by positivity : (0 : ℚ) ≤ t)]
      exact ne_of_gt this
    have hd3 : (cde.1 : ℚ) + cde.2.2 - f + t ≠ 0 := by
      have : (0 : ℚ) < (cde.1 : ℚ) + cde.2.2 - f + t := by
        have : (f : ℚ) + 1 ≤ cde.2.2 := by exact_mod_cast (by omega : f + 1 ≤ cde.2.2)
        linarith [(by positivity : (0 : ℚ) ≤ cde.1), (by positivity : (0 : ℚ) ≤ t)]
      exact ne_of_gt this
    rw [show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - (0 : ℕ) - 1 = (cde.2.2 : ℤ) + t - 1 by omega,
      show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - f - 1 = (cde.2.2 : ℤ) - f + t - 1 by omega,
      show (n : ℚ) - cde.2.1 - cde.2.2 + f - (0 : ℕ) = (cde.1 : ℚ) + cde.2.2 + t by
        push_cast; linarith,
      show (n : ℚ) - cde.2.1 - cde.2.2 + f - f = (cde.1 : ℚ) + cde.2.2 - f + t by linarith]
    have hA :
        ((n - 1).factorial : ℚ) * ((n - cde.2.1 - 0 - 1).factorial : ℚ) /
            ((cde.1 : ℚ) + cde.2.2 - f) * invFact cde.1 * invFact cde.2.1 *
            invFact ((n : ℤ) - cde.2.1 - 1) * invFact ((cde.2.2 : ℤ) - f - 1) *
            invFact ((cde.2.2 : ℤ) + t - 1) -
        ((n - 1).factorial : ℚ) * ((n - cde.2.1 - 0 - 1).factorial : ℚ) /
            ((cde.1 : ℚ) + cde.2.2 + t) * invFact cde.1 * invFact cde.2.1 *
            invFact ((n : ℤ) - cde.2.1 - 1) * invFact ((cde.2.2 : ℤ) - f - 1) *
            invFact ((cde.2.2 : ℤ) + t - 1) =
        (f + t : ℚ) * ((n - 1).factorial : ℚ) /
            (((cde.1 : ℚ) + cde.2.2 - f) * ((cde.1 : ℚ) + cde.2.2 + t)) *
            invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
            invFact ((cde.2.2 : ℤ) + t - 1) := by
      calc _ = (((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1)) *
              ((1 / ((cde.1 : ℚ) + cde.2.2 - f) - 1 / ((cde.1 : ℚ) + cde.2.2 + t)) *
                ((n - 1).factorial : ℚ) * invFact cde.1 * invFact cde.2.1 *
                invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) + t - 1)) := by ring
        _ = _ := by rw [hinv_cancel, one_mul]; field_simp [hd1, hd2]; ring
    have hB :
        ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
            ((cde.1 : ℚ) + cde.2.2 - f) * invFact cde.1 * invFact cde.2.1 *
            invFact ((n : ℤ) - cde.2.1 - 1) * invFact ((cde.2.2 : ℤ) - f - 1) *
            invFact ((cde.2.2 : ℤ) - f + t - 1) -
        ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
            ((cde.1 : ℚ) + cde.2.2 - f + t) * invFact cde.1 * invFact cde.2.1 *
            invFact ((n : ℤ) - cde.2.1 - 1) * invFact ((cde.2.2 : ℤ) - f - 1) *
            invFact ((cde.2.2 : ℤ) - f + t - 1) =
        (t : ℚ) * ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
            (((cde.1 : ℚ) + cde.2.2 - f) * ((cde.1 : ℚ) + cde.2.2 - f + t)) *
            invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
            invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) - f + t - 1) := by
      field_simp [hd1, hd3]; ring
    linarith [hA, hB]

/-- Explicit counterexample showing the printed one-term RHS of Lemma 20 (`\TT`,
`arXiv:2501.09208v2`, lines 4031–4044) fails at `n = 7, f = 2, t = 1` (within the standing
assumptions `n ≥ 1`, `f ≥ 1`, `0 ≤ t < f`): at `x = 0, y = 0, α = 1` (selecting the unique triple
`(c, d, e) = (0, 0, 4)`), the actual LHS evaluates to `7` whereas the printed RHS evaluates to `6`.
-/
theorem lemma20_printed_counterexample :
    ((HahnSeries.C (1 : ℚ) ^ (2 + 1) * (single 1 1 * (motzkinGF (0 : ℚ) 0 1 : ℚ⸨X⸩)) ^ (1 + 1) /
        (1 + HahnSeries.C 0 * single 1 1 * (motzkinGF (0 : ℚ) 0 1 : ℚ⸨X⸩))) *
      (((single 1 1 * (motzkinGF (0 : ℚ) 0 1 : ℚ⸨X⸩)) ^ 2 -
        (single 1 1 / (1 - HahnSeries.C 0 * single 1 1)) ^ 2) /
        (HahnSeries.C 0 + HahnSeries.C 1 * single 1 1 * (motzkinGF (0 : ℚ) 0 1 : ℚ⸨X⸩)))).coeff
        (7 : ℤ) ≠
      ∑ cde ∈ skewTriples 7 2 1,
        (0 : ℚ) ^ cde.1 * (0 : ℚ) ^ cde.2.1 * (1 : ℚ) ^ cde.2.2 *
          ((2 : ℚ) * ((7 - 1).factorial : ℚ) /
            (((cde.1 : ℚ) + cde.2.2 - 2) * ((7 : ℚ) - cde.2.1 - cde.2.2 + 2)) *
            invFact ((7 : ℤ) - cde.1 - cde.2.1 - cde.2.2 + 2 - 1) *
            invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 2 - 1)) := by
  have h1 := coeff_skew_lt_term2 (K := ℚ) (n := 7) (f := 2) (by omega) (by omega) 1 0 0 1
    (Or.inr one_ne_zero)
  have hzero : ∀ (f : ℕ × ℕ × ℕ → ℚ),
      ∑ cde ∈ skewTriples 7 2 1,
        (0 : ℚ) ^ cde.1 * (0 : ℚ) ^ cde.2.1 * (1 : ℚ) ^ cde.2.2 * f cde = f (0, 0, 4) := by
    intro f
    rw [Finset.sum_eq_single (0, 0, 4)]
    · simp
    · intro cde hcde hne
      rw [mem_skewTriples] at hcde
      by_cases hc : cde.1 = 0
      · by_cases hd : cde.2.1 = 0
        · exfalso; apply hne; ext <;> dsimp <;> omega
        · simp [zero_pow hd]
      · simp [zero_pow hc]
    · intro hnot; exact absurd (mem_skewTriples.mpr (by decide)) hnot
  rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, h1]
  simp only [Rat.cast_id]
  rw [hzero, hzero]
  simp only [invFact_def]
  norm_num [Nat.factorial]

/-! ### Section 8, Lemma 21 (`\TU`) -/

/-- **Lemma 21 (`\TU`)**: for `n ≥ 1`, `t ≤ f`, and `x y α : K` with `x ≠ 0 ∨ α ≠ 0` in a
characteristic-zero field, extracts
`[z^n] (α^(f - t + 1) z M(z) ((z M(z))^(f - t) - (z / (1 - y z))^(f - t)) / (x + α z M(z)) *
  (1 - (α z^2 M(z)^2)^t) / (1 - α z^2 M(z)^2))`. -/
theorem coeff_skew_lt_term3 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (htf : t ≤ f) (x y α : K) (hxα : x ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C α ^ (f - t + 1) * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
      (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f - t) -
        (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t)) /
        (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
      ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ t) /
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((cde.1 : ℚ) + cde.2.2 - f + t) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f + t - 1) *
              invFact ((cde.2.2 : ℤ) - 1) -
            ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
              ((cde.1 : ℚ) + cde.2.2 - f + t) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f + t - 1) ^ 2 -
            ((n - 1).factorial : ℚ) / ((cde.1 : ℚ) + cde.2.2 - f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((cde.2.2 : ℤ) + t - 1) +
            ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
              ((cde.1 : ℚ) + cde.2.2 - f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) - f + 2 * t - 1)) : ℚ) :
          K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let g : K⸨X⸩ :=
    HahnSeries.C α ^ (f - t + 1) * single 1 1 *
      ((single 1 1 ^ (f - t) - (single 1 1 / W) ^ (f - t)) /
        (HahnSeries.C x + HahnSeries.C α * single 1 1)) *
      ((1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) / (1 - HahnSeries.C α * single 1 1 ^ 2))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      HahnSeries.C α ^ (f - t + 1) * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
        (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f - t) -
          (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t)) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
        ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ t) /
          (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) := by
    have hq := motzkinCoord_laurentSubst_div_one_sub_y x y α
    simp only [g, W, map_mul, map_div₀, map_sub, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, hq, mul_pow, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  have hsplit : g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α ^ (f - t + 1) * single ((f - t + 1 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * ((W ^ (-((0 : ℕ) : ℤ)) - W ^ (-((f - t : ℕ) : ℤ))) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1))) -
      HahnSeries.C α ^ (f + 1) * single ((f + t + 1 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * ((W ^ (-((0 : ℕ) : ℤ)) - W ^ (-((f - t : ℕ) : ℤ))) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1))) := by
    have hWft : (single 1 1 ^ (f - t) - (single 1 1 / W) ^ (f - t) : K⸨X⸩) =
        single 1 1 ^ (f - t) * (W ^ (-((0 : ℕ) : ℤ)) - W ^ (-((f - t : ℕ) : ℤ))) := by
      rw [div_pow, div_eq_mul_inv, ← zpow_natCast W (f - t), ← zpow_neg, Nat.cast_zero, neg_zero,
        zpow_zero]; ring
    have hs1 : single ((f - t + 1 : ℕ) : ℤ) (1 : K) = single 1 1 * single 1 1 ^ (f - t) := by
      rw [← pow_succ', single_one_pow]
    have hs2 : single ((f + t + 1 : ℕ) : ℤ) (1 : K) =
        single 1 1 * single 1 1 ^ (f - t) * (single 1 1 ^ 2) ^ t := by
      rw [← pow_mul, ← pow_succ', ← pow_add, single_one_pow,
        show ((f - t + 1 + 2 * t : ℕ) : ℤ) = ((f + t + 1 : ℕ) : ℤ) by omega]
    have hα : (HahnSeries.C α : K⸨X⸩) ^ (f + 1) =
        HahnSeries.C α ^ (f - t + 1) * HahnSeries.C α ^ t := by
      rw [← pow_add, show f - t + 1 + t = f + 1 by omega]
    have hcan : ((1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) /
        (1 - HahnSeries.C α * single 1 1 ^ 2) * (1 - HahnSeries.C α * single 1 1 ^ 2) : K⸨X⸩) =
        1 - HahnSeries.C α ^ t * (single 1 1 ^ 2) ^ t := by
      rw [div_mul_cancel₀ _ (one_sub_C_mul_single_sq_ne_zero α), mul_pow]
    dsimp only [g]
    calc HahnSeries.C α ^ (f - t + 1) * single 1 1 *
          ((single 1 1 ^ (f - t) - (single 1 1 / W) ^ (f - t)) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1)) *
          ((1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
          D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)
        = HahnSeries.C α ^ (f - t + 1) * (single 1 1 * single 1 1 ^ (f - t)) *
          (D ^ (n - 1) * ((W ^ (-((0 : ℕ) : ℤ)) - W ^ (-((f - t : ℕ) : ℤ))) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1))) *
          ((1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) /
            (1 - HahnSeries.C α * single 1 1 ^ 2) * (1 - HahnSeries.C α * single 1 1 ^ 2)) := by
          rw [hWft]; ring
      _ = _ := by rw [hcan, hs1, hs2, hα]; ring
  change (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff (n : ℤ) = _
  rw [hsplit, HahnSeries.coeff_sub]
  dsimp only [D, W]
  rw [coeff_binom_sub_trinom_div hn f t (f - t) (f - t) 0 (f - t) (by omega) (by omega) (by omega)
      hxα,
    coeff_binom_sub_trinom_div hn f t f (f + t) 0 (f - t) (by omega) (by omega) (by omega) hxα,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun cde hcde ↦ ?_
  rw [mem_skewTriples] at hcde
  rw [← mul_sub, ← Rat.cast_sub]; congr 2
  have h1 :
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - 0 - 1).factorial : ℚ) /
          ((cde.1 : ℚ) + cde.2.2 - ((f - t : ℕ) : ℚ)) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) - 1) *
          invFact ((cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - (0 : ℕ) - 1) -
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - (f - t) - 1).factorial : ℚ) /
          ((cde.1 : ℚ) + cde.2.2 - ((f - t : ℕ) : ℚ)) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) - 1) *
          invFact ((cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) -
            1) =
      ((n - 1).factorial : ℚ) / ((cde.1 : ℚ) + cde.2.2 - f + t) *
          invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f + t - 1) *
          invFact ((cde.2.2 : ℤ) - 1) -
      ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
          ((cde.1 : ℚ) + cde.2.2 - f + t) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f + t - 1) ^ 2 := by
    rw [show (cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) - 1 = (cde.2.2 : ℤ) - f + t - 1 by omega]
    by_cases he : (cde.2.2 : ℤ) - f + t - 1 < 0
    · simp [invFact_of_neg he]
    · have hinv : ((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1) = 1 := by
        rw [Nat.sub_zero, show (n : ℤ) - cde.2.1 - 1 = ((n - cde.2.1 - 1 : ℕ) : ℤ) by omega]
        exact fact_mul_invFact_cancel
      rw [show (cde.1 : ℚ) + cde.2.2 - ((f - t : ℕ) : ℚ) = (cde.1 : ℚ) + cde.2.2 - f + t by
          rw [Nat.cast_sub htf]; ring,
        show (cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - (0 : ℕ) - 1 =
          (cde.2.2 : ℤ) - 1 by omega,
        show (cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) - 1 =
          (cde.2.2 : ℤ) - f + t - 1 by omega,
        show n - cde.2.1 - (f - t) - 1 = n + t - cde.2.1 - f - 1 by omega]
      calc _ = (((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1)) *
              (((n - 1).factorial : ℚ) / ((cde.1 : ℚ) + cde.2.2 - f + t) *
                invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f + t - 1) *
                invFact ((cde.2.2 : ℤ) - 1)) -
              ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
                ((cde.1 : ℚ) + cde.2.2 - f + t) *
                invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
                invFact ((cde.2.2 : ℤ) - f + t - 1) ^ 2 := by ring
        _ = _ := by rw [hinv, one_mul]
  have h2 :
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - 0 - 1).factorial : ℚ) /
          ((cde.1 : ℚ) + cde.2.2 - f) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f - 1) *
          invFact ((cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - (0 : ℕ) - 1) -
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - (f - t) - 1).factorial : ℚ) /
          ((cde.1 : ℚ) + cde.2.2 - f) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f - 1) *
          invFact ((cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) - 1) =
      ((n - 1).factorial : ℚ) / ((cde.1 : ℚ) + cde.2.2 - f) *
          invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
          invFact ((cde.2.2 : ℤ) + t - 1) -
      ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
          ((cde.1 : ℚ) + cde.2.2 - f) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) - f + 2 * t - 1) := by
    by_cases he : (cde.2.2 : ℤ) - f - 1 < 0
    · simp [invFact_of_neg he]
    · have hinv : ((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1) = 1 := by
        rw [Nat.sub_zero, show (n : ℤ) - cde.2.1 - 1 = ((n - cde.2.1 - 1 : ℕ) : ℤ) by omega]
        exact fact_mul_invFact_cancel
      rw [show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - (0 : ℕ) - 1 = (cde.2.2 : ℤ) + t - 1 by
          omega,
        show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) - 1 =
          (cde.2.2 : ℤ) - f + 2 * t - 1 by omega,
        show n - cde.2.1 - (f - t) - 1 = n + t - cde.2.1 - f - 1 by omega]
      calc _ = (((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1)) *
              (((n - 1).factorial : ℚ) / ((cde.1 : ℚ) + cde.2.2 - f) *
                invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
                invFact ((cde.2.2 : ℤ) + t - 1)) -
              ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
                ((cde.1 : ℚ) + cde.2.2 - f) *
                invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
                invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) - f + 2 * t - 1) := by ring
        _ = _ := by rw [hinv, one_mul]
  linarith [h1, h2]

end Papers.arxiv_2501_09208
