module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Crăciun, "Linear Independence of Powers for Polynomials", arXiv:2507.10163v1,
https://arxiv.org/abs/2507.10163. Original paper copyright (c) 2025 Alexandru Crăciun, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_10163/README.md. -/

public import Papers.arxiv_2507_10163.MasonInequality

/-!
# Univariate Linear Independence of Polynomial Powers (`arXiv:2507.10163v1`, §2 & §2.1)

Formalization of the greatest-common-divisor reduction and univariate power-independence theorem in
Sections 2 and 2.1 of Alexandru Crăciun, *Linear Independence of Powers for Polynomials*
(`main.tex`, `arXiv:2507.10163v1`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_10163.linearIndependent_pow_two_of_coprime`: two-polynomial case `k = 2` for
  setwise coprime univariate polynomials in arbitrary characteristic and any exponent `1 ≤ r`.
* `Papers.arxiv_2507_10163.ideal_span_C_mul_pow_eq_top`: setwise coprimality is preserved under
  nonzero scalar multiples and powers.
* `Papers.arxiv_2507_10163.univariate_linearIndependent_pow_of_coprime`: univariate theorem for
  setwise coprime, pairwise linearly independent polynomials (`max (k * (k - 1).choose 2) 2 < r`),
  proved by strong induction on `k` via Generalized Mason's Inequality (`prop_mason_ideal_span`)
  and greatest-common-divisor extraction. In Lean, `p i ≠ 0` follows automatically from `2 ≤ k`
  and pairwise linear independence (`ne_zero_of_pairwise_polynomial_linearIndependent`).
* `Papers.arxiv_2507_10163.univariate_linearIndependent_pow`: general univariate theorem dropping
  setwise coprimality by factoring out the greatest common divisor (`exists_mul_ideal_span_eq_top`
  and `linearIndependent_mul_left_iff`).

## Source correspondence

* `main.tex`, `arXiv:2507.10163v1`:
  * Greatest-common-divisor reduction remark (lines 155–161):
    `Papers.arxiv_2507_10163.univariate_linearIndependent_pow` (building on
    `Papers.arxiv_2507_10163.linearIndependent_mul_left_iff` and
    `Papers.arxiv_2507_10163.linearIndependent_polynomial_map_algebraMap` in
    `Papers/arxiv_2507_10163/MasonInequality.lean`).
  * Univariate theorem (lines 192–249):
    `Papers.arxiv_2507_10163.linearIndependent_pow_two_of_coprime`,
    `Papers.arxiv_2507_10163.ideal_span_C_mul_pow_eq_top`,
    `Papers.arxiv_2507_10163.univariate_linearIndependent_pow_of_coprime`,
    `Papers.arxiv_2507_10163.univariate_linearIndependent_pow`.

## Formalization Notes

* None for the univariate theorem itself; for statement discrepancies in the generalized
  Mason--Stothers proposition invoked in its proof (`\label{prop:mason}`, lines 167–190), see
  `Papers/arxiv_2507_10163/MasonInequality.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10163

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

section UnivariateTheorem

private theorem ne_zero_of_pairwise_polynomial_linearIndependent {F : Type*} [Field F] {k : ℕ}
    (hk : 2 ≤ k) {p : Fin k → F[X]}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j]) (i : Fin k) :
    p i ≠ 0 := by
  let j : Fin k := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    dsimp only [j]
    split_ifs with h
    · intro heq
      have hval := congrArg Fin.val heq
      rw [h] at hval
      simp at hval
    · exact h
  exact (hp_ind hij).ne_zero 0

/-- For two linearly independent, setwise coprime univariate polynomials `p : Fin 2 → F[X]` over
an arbitrary field `F` and any exponent `1 ≤ r`, the powers `p 0 ^ r` and `p 1 ^ r` are linearly
independent over `F`. -/
theorem linearIndependent_pow_two_of_coprime {F : Type*} [Field F] {p : Fin 2 → F[X]}
    (hp_ind : LinearIndependent F p) (hcop : Ideal.span (Set.range p) = ⊤)
    {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent F (fun i ↦ (p i) ^ r) := by
  have hcop_pair : IsCoprime (p 0) (p 1) := by
    rw [Ideal.eq_top_iff_one] at hcop
    change (1 : F[X]) ∈ Submodule.span F[X] (Set.range p) at hcop
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hcop
    obtain ⟨c, hc⟩ := hcop
    refine ⟨c 0, c 1, ?_⟩
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two, smul_eq_mul] using hc
  have hcop_pow : IsCoprime ((p 0) ^ r) ((p 1) ^ r) := hcop_pair.pow
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hp0 : p 0 ≠ 0 := hp_ind.ne_zero 0
  have hp1 : p 1 ≠ 0 := hp_ind.ne_zero 1
  have hr0 : r ≠ 0 := by omega
  have hc0_eq_0 : c 0 = 0 → c 1 = 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right (pow_ne_zero r hp1)
  have hc1_eq_0 : c 1 = 0 → c 0 = 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right (pow_ne_zero r hp0)
  by_contra hc_ne
  push Not at hc_ne
  obtain ⟨j, hj⟩ := hc_ne
  have hc0 : c 0 ≠ 0 := by
    fin_cases j
    · exact hj
    · exact mt hc0_eq_0 hj
  have hc1 : c 1 ≠ 0 := by
    fin_cases j
    · exact mt hc1_eq_0 hj
    · exact hj
  have hp0_dvd : (p 0) ^ r ∣ (p 1) ^ r := by
    refine ⟨C (-c 0 / c 1), ?_⟩
    have h1 : C (c 1) * (p 1) ^ r = -(C (c 0) * (p 0) ^ r) := by
      rw [← smul_eq_C_mul, ← smul_eq_C_mul]
      exact eq_neg_of_add_eq_zero_right hc
    calc (p 1) ^ r = C (c 1)⁻¹ * (C (c 1) * (p 1) ^ r) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
      _ = (p 0) ^ r * C (-c 0 / c 1) := by
          rw [h1, div_eq_mul_inv, map_mul, map_neg]; ring
  have hp1_dvd : (p 1) ^ r ∣ (p 0) ^ r := by
    refine ⟨C (-c 1 / c 0), ?_⟩
    have h1 : C (c 0) * (p 0) ^ r = -(C (c 1) * (p 1) ^ r) := by
      rw [← smul_eq_C_mul, ← smul_eq_C_mul]
      exact eq_neg_of_add_eq_zero_left hc
    calc (p 0) ^ r = C (c 0)⁻¹ * (C (c 0) * (p 0) ^ r) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      _ = (p 1) ^ r * C (-c 1 / c 0) := by
          rw [h1, div_eq_mul_inv, map_mul, map_neg]; ring
  obtain ⟨u, v, huv⟩ := hcop_pow
  have hu0 : IsUnit (p 0) := by
    rw [← isUnit_pow_iff hr0]
    obtain ⟨w, hw⟩ := hp0_dvd
    exact isUnit_of_dvd_one ⟨u + v * w, by
      calc (1 : F[X]) = u * (p 0) ^ r + v * (p 1) ^ r := huv.symm
        _ = (p 0) ^ r * (u + v * w) := by rw [hw]; ring⟩
  have hu1 : IsUnit (p 1) := by
    rw [← isUnit_pow_iff hr0]
    obtain ⟨w, hw⟩ := hp1_dvd
    exact isUnit_of_dvd_one ⟨u * w + v, by
      calc (1 : F[X]) = u * (p 0) ^ r + v * (p 1) ^ r := huv.symm
        _ = (p 1) ^ r * (u * w + v) := by rw [hw]; ring⟩
  obtain ⟨a, _, hp0_eq⟩ := Polynomial.isUnit_iff.mp hu0
  obtain ⟨b, hb, hp1_eq⟩ := Polynomial.isUnit_iff.mp hu1
  have hrel : b • p 0 + (-a) • p 1 = 0 := by
    rw [← hp0_eq, ← hp1_eq, smul_eq_C_mul, smul_eq_C_mul, ← map_mul, ← map_mul, ← map_add]
    simp [mul_comm b a]
  have hdep := Fintype.linearIndependent_iff.mp hp_ind ![b, -a]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hrel) 0
  simp only [Matrix.cons_val_zero] at hdep
  exact hb.ne_zero hdep

/-- Setwise coprimality (`Ideal.span (Set.range p) = ⊤`) is preserved when scaling each member
by a nonzero scalar `c i ≠ 0` and raising to a power `r`. -/
theorem ideal_span_C_mul_pow_eq_top {F : Type*} [Field F] {ι : Type*} (p : ι → F[X])
    (hcop : Ideal.span (Set.range p) = ⊤) (c : ι → F) (hc : ∀ i, c i ≠ 0) (r : ℕ) :
    Ideal.span (Set.range (fun i ↦ C (c i) * (p i) ^ r)) = ⊤ := by
  by_contra hne
  let I := Ideal.span (Set.range (fun i ↦ C (c i) * (p i) ^ r))
  let g : F[X] := Submodule.IsPrincipal.generator I
  have hgen : I = Ideal.span {g} := (Ideal.span_singleton_generator I).symm
  have hg_nunit : ¬ IsUnit g := fun hu ↦ hne (hgen.trans (Ideal.span_singleton_eq_top.mpr hu))
  have hg_dvd : ∀ i, g ∣ C (c i) * (p i) ^ r := fun i ↦
    Ideal.mem_span_singleton.mp (hgen ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hg0 : g ≠ 0 := by
    intro hg_zero
    have hall0 : ∀ i, C (c i) * (p i) ^ r = 0 := fun i ↦
      zero_dvd_iff.mp (hg_zero ▸ hg_dvd i)
    have hallp0 : ∀ i, p i = 0 := fun i ↦ by
      rcases mul_eq_zero.mp (hall0 i) with hci | hpr
      · exact absurd (C_eq_zero.mp hci) (hc i)
      · exact eq_zero_of_pow_eq_zero hpr
    have hsub : Ideal.span (Set.range p) ≤ ⊥ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [hallp0 i]
    rw [hcop, top_le_iff] at hsub
    have h1_zero : (1 : F[X]) ∈ (⊥ : Ideal F[X]) := hsub ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1_zero
    exact one_ne_zero h1_zero
  obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nunit hg0
  have hf_dvd_p : ∀ i, f ∣ p i := by
    intro i
    have hf_mul : f ∣ C (c i) * (p i) ^ r := hf_dvd.trans (hg_dvd i)
    have hf_pow : f ∣ (p i) ^ r := by
      rcases hf_irr.prime.dvd_or_dvd hf_mul with hfC | hfp
      · exact absurd (isUnit_of_dvd_unit hfC (isUnit_C.mpr (hc i).isUnit)) hf_irr.not_isUnit
      · exact hfp
    exact hf_irr.prime.dvd_of_dvd_pow hf_pow
  have hsub : Ideal.span (Set.range p) ≤ Ideal.span {f} := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hf_dvd_p i)
  rw [hcop, top_le_iff] at hsub
  exact hf_irr.not_isUnit (isUnit_of_dvd_one
    (Ideal.mem_span_singleton.mp (hsub ▸ Submodule.mem_top)))

private theorem natDegree_sum_ge_one_of_pairwise_linearIndependent {F : Type*} [Field F]
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → F[X]}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j]) :
    1 ≤ ∑ j : Fin k, (p j).natDegree := by
  by_contra h0
  have hzero : ∑ j : Fin k, (p j).natDegree = 0 := by omega
  have hdeg0 : (p ⟨0, by omega⟩).natDegree = 0 := by
    have := Finset.single_le_sum (f := fun j : Fin k ↦ (p j).natDegree)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
    omega
  have hdeg1 : (p ⟨1, by omega⟩).natDegree = 0 := by
    have := Finset.single_le_sum (f := fun j : Fin k ↦ (p j).natDegree)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨1, by omega⟩)
    omega
  have hli := hp_ind (by simp : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩)
  have hp1_ne : p ⟨1, by omega⟩ ≠ 0 := hli.ne_zero 1
  have hp0_eq : p ⟨0, by omega⟩ = C ((p ⟨0, by omega⟩).coeff 0) :=
    eq_C_of_natDegree_eq_zero hdeg0
  have hp1_eq : p ⟨1, by omega⟩ = C ((p ⟨1, by omega⟩).coeff 0) :=
    eq_C_of_natDegree_eq_zero hdeg1
  let a : F := (p ⟨0, by omega⟩).coeff 0
  let b : F := (p ⟨1, by omega⟩).coeff 0
  have hb : b ≠ 0 := fun h ↦ hp1_ne <| by
    rw [hp1_eq, show (p ⟨1, by omega⟩).coeff 0 = b from rfl, h, map_zero]
  have hrel : b • (![p ⟨0, by omega⟩, p ⟨1, by omega⟩] 0) +
      (-a) • (![p ⟨0, by omega⟩, p ⟨1, by omega⟩] 1) = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp0_eq, hp1_eq, smul_eq_C_mul, smul_eq_C_mul]
    ext n
    rcases n with _ | n
    · simp only [coeff_add, coeff_mul_C, coeff_C_zero, coeff_zero]
      change b * a + (-a) * b = 0
      ring
    · simp [a, b]
  have h0' := Fintype.linearIndependent_iff.mp hli ![b, -a]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hrel) 0
  simp only [Matrix.cons_val_zero] at h0'
  exact hb h0'

/-- Auxiliary induction step for the case where the full `k`-element tuple of `r`-th powers admits
a nonvanishing linear dependence relation `∑ i, c i • (p i) ^ r = 0` whose span has dimension
`k - 1`. -/
private theorem bound_of_full_zero_sum {F : Type*} [Field F] [CharZero F] {k : ℕ} (hk : 3 ≤ k)
    {p : Fin k → F[X]} (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j])
    (hcop : Ideal.span (Set.range p) = ⊤) {r : ℕ} (hr1 : 1 ≤ r)
    {c : Fin k → F} (hc_ne : ∀ i, c i ≠ 0) (hsum : ∑ i, c i • (p i) ^ r = 0)
    (hdim : Module.finrank F (Submodule.span F (Set.range fun i ↦ C (c i) * (p i) ^ r)) = k - 1) :
    r < k * (k - 1).choose 2 := by
  let q : Fin k → F[X] := fun i ↦ C (c i) * (p i) ^ r
  have hp_ne : ∀ i, p i ≠ 0 := ne_zero_of_pairwise_polynomial_linearIndependent (by omega) hp_ind
  have hsum_q : ∑ i, q i = 0 := by simpa only [q, smul_eq_C_mul] using hsum
  have hcop_q : Ideal.span (Set.range q) = ⊤ := ideal_span_C_mul_pow_eq_top p hcop c hc_ne r
  have hrad_pos : 1 ≤ (radical (∏ j, q j)).natDegree :=
    one_le_natDegree_radical_of_sum_eq_zero hk hsum_q hdim hcop_q
  have hbound : ∀ i : Fin k,
      (q i).natDegree ≤ (k - 1).choose 2 * ((radical (∏ j, q j)).natDegree - 1) :=
    prop_mason_ideal_span hsum_q hdim hcop_q
  have hprod_q : ∏ j : Fin k, q j = C (∏ j : Fin k, c j) * (∏ j : Fin k, p j) ^ r := by
    simp only [q, Finset.prod_mul_distrib, map_prod, Finset.prod_pow]
  have hrad_eq : radical (∏ j : Fin k, q j) = radical (∏ j : Fin k, p j) := by
    rw [hprod_q, radical_mul_of_isUnit_left
      (isUnit_C.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc_ne j).isUnit),
      radical_pow _ (by omega)]
  have hP_ne : (∏ j : Fin k, p j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp_ne j
  have hrad_le_D : (radical (∏ j : Fin k, p j)).natDegree ≤ ∑ j : Fin k, (p j).natDegree :=
    (natDegree_le_of_dvd radical_dvd_self hP_ne).trans
      (by rw [natDegree_prod _ _ fun j _ ↦ hp_ne j])
  have hdeg_q : ∀ i : Fin k, (q i).natDegree = r * (p i).natDegree := fun i ↦ by
    simp only [q, natDegree_C_mul (hc_ne i), natDegree_pow]
  have hD_pos : 1 ≤ ∑ j : Fin k, (p j).natDegree :=
    natDegree_sum_ge_one_of_pairwise_linearIndependent (by omega) hp_ind
  let D : ℕ := ∑ j : Fin k, (p j).natDegree
  let R : ℕ := (radical (∏ j : Fin k, p j)).natDegree
  have hsum_ineq : r * D ≤ k * (k - 1).choose 2 * (R - 1) := by
    calc r * D = ∑ i : Fin k, r * (p i).natDegree := by rw [Finset.mul_sum]
      _ = ∑ i : Fin k, (q i).natDegree := Finset.sum_congr rfl fun i _ ↦ (hdeg_q i).symm
      _ ≤ ∑ _i : Fin k, (k - 1).choose 2 * (R - 1) :=
          Finset.sum_le_sum fun i _ ↦ by simpa [hrad_eq, R] using hbound i
      _ = k * (k - 1).choose 2 * (R - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hR_pos : 1 ≤ R := by simpa [hrad_eq, R] using hrad_pos
  have hchoose_pos : 1 ≤ k * (k - 1).choose 2 :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hlt_rhs : k * (k - 1).choose 2 * (R - 1) < k * (k - 1).choose 2 * D :=
    Nat.mul_lt_mul_of_pos_left (by omega) hchoose_pos
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum_ineq hlt_rhs)

/-- Let `2 ≤ k` and let `p : Fin k → F[X]` over a characteristic-zero field `F` be pairwise
linearly independent and setwise coprime (`Ideal.span (Set.range p) = ⊤`). For every `r : ℕ` with
`max (k * (k - 1).choose 2) 2 < r`, the powers `fun i ↦ (p i) ^ r` are linearly independent over
`F`. -/
theorem univariate_linearIndependent_pow_of_coprime {F : Type*} [Field F] [CharZero F]
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → F[X]}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j])
    (hcop : Ideal.span (Set.range p) = ⊤)
    {r : ℕ} (hr : max (k * (k - 1).choose 2) 2 < r) :
    LinearIndependent F (fun i ↦ (p i) ^ r) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hp_pair : LinearIndependent F p := by
      convert hp_ind (by decide : (0 : Fin 2) ≠ 1) using 1
      ext i; fin_cases i <;> rfl
    exact linearIndependent_pow_two_of_coprime hp_pair hcop (by omega)
  · by_contra hnot_li
    have hp_ne : ∀ i, p i ≠ 0 := ne_zero_of_pairwise_polynomial_linearIndependent hk hp_ind
    let pred : ℕ → Prop := fun m ↦ ∃ S : Finset (Fin k),
      S.card = m ∧ S.Nonempty ∧ ¬ LinearIndependent F (fun i : S ↦ (p i.1) ^ r)
    have hex_k : pred k := by
      refine ⟨Finset.univ, Finset.card_fin k, ⟨⟨0, by omega⟩, Finset.mem_univ _⟩, fun hli ↦ ?_⟩
      exact hnot_li
        (hli.comp (fun i ↦ ⟨i, Finset.mem_univ i⟩) (fun _ _ h ↦ congrArg Subtype.val h))
    classical
    have hex_nat : ∃ n, pred n := ⟨k, hex_k⟩
    let m : ℕ := Nat.find hex_nat
    obtain ⟨S, hS_card, hS_ne, hS_dep⟩ := Nat.find_spec hex_nat
    have hm_le_k : m ≤ k := Nat.find_min' hex_nat hex_k
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Finset.Nonempty.card_pos hS_ne) hS_card.le
    have hm_ge2 : 2 ≤ m := by
      by_contra hm1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      apply hS_dep
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi : i.1 = i₀ := Finset.mem_singleton.mp (hi₀ ▸ i.2)
      have hsub : ∀ j : S, j = i := fun j ↦
        Subtype.ext ((Finset.mem_singleton.mp (hi₀ ▸ j.2)).trans hi.symm)
      rw [Fintype.sum_eq_single (f := fun j : S ↦ c j • (p j.1) ^ r) i
        (fun j hj ↦ absurd (hsub j) hj), hi] at hc
      exact (smul_eq_zero.mp hc).resolve_right (pow_ne_zero r (hp_ne i₀))
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hS_dep
    have hc_ne : ∀ i : S, c i ≠ 0 := by
      intro i hci
      have hS'_ne : (S.erase i.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem i.2]; omega
      have hS'_ind : LinearIndependent F (fun j : S.erase i.1 ↦ (p j.1) ^ r) := by
        by_contra hdep
        have hlt : (S.erase i.1).card < Nat.find hex_nat := by
          rw [Finset.card_erase_of_mem i.2]; change S.card - 1 < m; omega
        exact Nat.find_min hex_nat hlt ⟨S.erase i.1, rfl, hS'_ne, hdep⟩
      let c' : S.erase i.1 → F := fun j ↦ c ⟨j.1, Finset.erase_subset _ _ j.2⟩
      have hsum' : ∑ j : S.erase i.1, c' j • (p j.1) ^ r = 0 := by
        let g : Fin k → F[X] := fun x ↦ if hx : x ∈ S then c ⟨x, hx⟩ • (p x) ^ r else 0
        have hsum_S : ∑ x ∈ S, g x = ∑ j : S, c j • (p j.1) ^ r := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
        have hsum_erase : ∑ x ∈ S.erase i.1, g x = ∑ j : S.erase i.1, c' j • (p j.1) ^ r := by
          rw [← Finset.sum_coe_sort (S.erase i.1)]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [g, c', Finset.erase_subset _ _ j.2]
        have hsplit := (Finset.add_sum_erase S g i.2).symm
        rw [hsum_S, hc_sum, hsum_erase, show g i.1 = 0 by simp [g, i.2, hci], zero_add] at hsplit
        exact hsplit.symm
      have hi₀_ne : i₀.1 ≠ i.1 := fun heq ↦ hi₀ (by rw [Subtype.ext heq]; exact hci)
      exact hi₀ (Fintype.linearIndependent_iff.mp hS'_ind c' hsum'
        ⟨i₀.1, Finset.mem_erase.mpr ⟨hi₀_ne, i₀.2⟩⟩)
    let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card, m])).symm
    let p' : Fin m → F[X] := fun j ↦ p (e j).1
    have hp'_ind : ∀ ⦃a b : Fin m⦄, a ≠ b → LinearIndependent F ![p' a, p' b] := fun a b hab ↦
      hp_ind (fun h ↦ hab (e.injective (Subtype.ext h)))
    rcases eq_or_lt_of_le hm_le_k with hm_eq_k | hm_lt_k
    · have hS_eq_k : S.card = k := hS_card.trans hm_eq_k
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hS_eq_k])
      let ek : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_eq_k])).symm
      let pk : Fin k → F[X] := fun j ↦ p (ek j).1
      let ck : Fin k → F := fun j ↦ c (ek j)
      have hck_ne : ∀ j : Fin k, ck j ≠ 0 := fun j ↦ hc_ne (ek j)
      have hpk_ind : ∀ ⦃a b : Fin k⦄, a ≠ b → LinearIndependent F ![pk a, pk b] := fun a b hab ↦
        hp_ind (fun h ↦ hab (ek.injective (Subtype.ext h)))
      have hcop' : Ideal.span (Set.range pk) = ⊤ := by
        have hrng : Set.range pk = Set.range p := by
          ext f
          refine ⟨fun ⟨j, hj⟩ ↦ ⟨(ek j).1, hj⟩, fun ⟨j, hj⟩ ↦
            ⟨ek.symm ⟨j, hS_univ ▸ Finset.mem_univ j⟩, by simpa [pk] using hj⟩⟩
        rwa [hrng]
      have hsum' : ∑ j : Fin k, ck j • (pk j) ^ r = 0 :=
        (Equiv.sum_comp ek (fun s : S ↦ c s • (p s.1) ^ r)).trans hc_sum
      let qk : Fin k → F[X] := fun j ↦ C (ck j) * (pk j) ^ r
      have hdim' : Module.finrank F (Submodule.span F (Set.range qk)) = k - 1 := by
        let j₀ : Fin k := ⟨0, by omega⟩
        let T : Finset (Fin k) := S.erase (ek j₀).1
        have hT_card : T.card = k - 1 := by
          rw [Finset.card_erase_of_mem (ek j₀).2, hS_eq_k]
        have hT_ind : LinearIndependent F (fun s : T ↦ (p s.1) ^ r) := by
          by_contra hdep
          have hne : T.Nonempty := by rw [← Finset.card_pos, hT_card]; omega
          have hlt : T.card < Nat.find hex_nat := by
            change T.card < m; rw [hT_card, hm_eq_k]; omega
          exact Nat.find_min hex_nat hlt ⟨T, rfl, hne, hdep⟩
        let eT : Fin (k - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
        let embT : Fin (k - 1) → Fin k := fun l ↦
          ek.symm ⟨(eT l).1, Finset.erase_subset _ _ (eT l).2⟩
        have hsub_ind : LinearIndependent F (qk ∘ embT) := by
          have hpow_sub : LinearIndependent F (fun l : Fin (k - 1) ↦ (pk (embT l)) ^ r) := by
            have heq_p : (fun l : Fin (k - 1) ↦ (pk (embT l)) ^ r) =
                (fun s : T ↦ (p s.1) ^ r) ∘ eT := by ext l; simp [pk, embT]
            rw [heq_p]
            exact hT_ind.comp eT eT.injective
          rw [Fintype.linearIndependent_iff]
          intro d hd l
          have hd' :
              ∑ l : Fin (k - 1), (d l * ck (embT l)) • (pk (embT l)) ^ r = 0 := by
            calc ∑ l : Fin (k - 1), (d l * ck (embT l)) • (pk (embT l)) ^ r
                = ∑ l : Fin (k - 1), d l • qk (embT l) :=
                  Finset.sum_congr rfl fun l _ ↦ by
                    simp only [qk, smul_eq_C_mul, map_mul]; ring
              _ = 0 := hd
          exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hpow_sub _ hd' l)).resolve_right
            (hck_ne (embT l))
        have hspan_eq : Submodule.span F (Set.range qk) =
            Submodule.span F (Set.range (qk ∘ embT)) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            have hmem : ∀ x ≠ j₀, qk x ∈ Submodule.span F (Set.range (qk ∘ embT)) := by
              intro x hx_ne
              have hxT : (ek x).1 ∈ T :=
                Finset.mem_erase.mpr ⟨fun h ↦ hx_ne (ek.injective (Subtype.ext h)), (ek x).2⟩
              exact Submodule.subset_span ⟨eT.symm ⟨(ek x).1, hxT⟩, by simp [embT]⟩
            rcases eq_or_ne j j₀ with rfl | hj
            · have hsum_q : ∑ l : Fin k, qk l = 0 := by
                simpa only [qk, smul_eq_C_mul] using hsum'
              have hqj₀ : qk j₀ = - ∑ x ∈ Finset.univ.erase j₀, qk x := by
                have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) qk
                  (Finset.mem_univ j₀)
                rw [hsum_q] at hsplit
                exact eq_neg_of_add_eq_zero_left hsplit
              change qk j₀ ∈ _
              rw [hqj₀]
              exact neg_mem (Submodule.sum_mem _ fun x hx ↦ hmem x (Finset.mem_erase.mp hx).1)
            · exact hmem j hj
          · rw [Submodule.span_le]
            rintro _ ⟨l, rfl⟩
            exact Submodule.subset_span ⟨embT l, rfl⟩
        rw [hspan_eq, finrank_span_eq_card hsub_ind, Fintype.card_fin]
      have hr_lt := bound_of_full_zero_sum hk3 hpk_ind hcop' (by omega) hck_ne hsum' hdim'
      omega
    · obtain ⟨g, q', hg0, hpg, hq'_cop⟩ :=
        exists_mul_ideal_span_eq_top p' ⟨⟨0, by omega⟩, hp_ne (e ⟨0, by omega⟩).1⟩
      have hq'_ind : ∀ ⦃a b : Fin m⦄, a ≠ b → LinearIndependent F ![q' a, q' b] := by
        intro a b hab
        have h1 : LinearIndependent F (fun j : Fin 2 ↦ g * ![q' a, q' b] j) := by
          convert hp'_ind hab using 1
          ext j; fin_cases j <;> simp [hpg]
        exact (linearIndependent_mul_left_iff hg0 ![q' a, q' b]).mp h1
      have hle_bound : max (m * (m - 1).choose 2) 2 ≤ max (k * (k - 1).choose 2) 2 := by
        have hm_mul : m * (m - 1).choose 2 ≤ k * (k - 1).choose 2 :=
          Nat.mul_le_mul hm_lt_k.le (Nat.choose_le_choose 2 (by omega))
        omega
      have hq'_pow_li : LinearIndependent F (fun j : Fin m ↦ (q' j) ^ r) :=
        ih m hm_lt_k hm_ge2 hq'_ind hq'_cop (lt_of_le_of_lt hle_bound hr)
      have hp'_pow_li : LinearIndependent F (fun j : Fin m ↦ (p' j) ^ r) := by
        have heq : (fun j : Fin m ↦ (p' j) ^ r) = fun j : Fin m ↦ g ^ r * (q' j) ^ r := by
          ext j; rw [hpg j, mul_pow]
        rw [heq]
        exact (linearIndependent_mul_left_iff (pow_ne_zero r hg0) _).mpr hq'_pow_li
      have hS_li : LinearIndependent F (fun s : S ↦ (p s.1) ^ r) := by
        have heq : (fun s : S ↦ (p s.1) ^ r) = (fun j : Fin m ↦ (p' j) ^ r) ∘ e.symm := by
          ext s; simp [p']
        rw [heq]
        exact hp'_pow_li.comp e.symm e.symm.injective
      exact hS_dep hS_li

/-- Let `2 ≤ k` and let `p : Fin k → F[X]` over a characteristic-zero field `F` be pairwise
linearly independent univariate polynomials. For every `r : ℕ` with
`max (k * (k - 1).choose 2) 2 < r`, the `r`-th powers `fun i ↦ (p i) ^ r` are linearly
independent over `F`. -/
theorem univariate_linearIndependent_pow {F : Type*} [Field F] [CharZero F]
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → F[X]}
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![p i, p j])
    {r : ℕ} (hr : max (k * (k - 1).choose 2) 2 < r) :
    LinearIndependent F (fun i ↦ (p i) ^ r) := by
  have hp_ne : ∀ i, p i ≠ 0 := ne_zero_of_pairwise_polynomial_linearIndependent hk hp_ind
  obtain ⟨g, q, hg0, hpg, hq_cop⟩ := exists_mul_ideal_span_eq_top p ⟨⟨0, by omega⟩, hp_ne _⟩
  have hq_ind : ∀ ⦃i j : Fin k⦄, i ≠ j → LinearIndependent F ![q i, q j] := by
    intro i j hij
    have h1 : LinearIndependent F (fun l : Fin 2 ↦ g * ![q i, q j] l) := by
      convert hp_ind hij using 1
      ext l
      fin_cases l <;> simp [hpg]
    exact (linearIndependent_mul_left_iff hg0 ![q i, q j]).mp h1
  have hq_pow := univariate_linearIndependent_pow_of_coprime hk hq_ind hq_cop hr
  have heq : (fun i : Fin k ↦ (p i) ^ r) = fun i : Fin k ↦ g ^ r * (q i) ^ r := by
    ext i
    rw [hpg i, mul_pow]
  rw [heq]
  exact (linearIndependent_mul_left_iff (pow_ne_zero r hg0) _).mpr hq_pow

end UnivariateTheorem

end Papers.arxiv_2507_10163
