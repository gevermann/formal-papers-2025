module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03345.Coefficients
public import Papers.arxiv_2502_03345.TransitionGraphs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Length-$3$ $H$-Closed Ducci Sequences ($\mathbb{Z}_m^3$)

This module formalizes Theorem 2 and Section 3 of
`main.tex` (`arXiv:2502.03345v1`), establishing $H$-closedness of
$\mathbb{Z}_m^3$ and the exact maximum length formulas $L_m(3) = l$ in the three cases:
1. $m = 2^l$ (`l : ℕ`), where $D^2(\mathbf{u}) = H(\mathbf{u})$ on $K(\mathbb{Z}_{2^l}^3)$
   and $L_{2^l}(3) = l$;
2. $m$ prime with $m \equiv 5 \pmod 6$, where $D^{m-1}(\mathbf{u}) = H^2(\mathbf{u})$ for every
   $\mathbf{u} \in \mathbb{Z}_m^3$;
3. $m = 2^l p$ with $l \ge 1$ and $p \equiv 5 \pmod 6$ prime, where
   $D^{p-1}(\mathbf{u}) = H^2(\mathbf{u})$ on $K(\mathbb{Z}_{2^l p}^3)$ and $L_{2^l p}(3) = l$.

It also formalizes a concrete counterexample at $(l, p) = (1, 5)$ in $\mathbb{Z}_{10}^3$
showing that the literal Part (3) equation $D^{p-1}(\mathbf{u}) = \mathbf{u}$ does not hold on
$K(\mathbb{Z}_{2^l p}^3)$, while the repaired equation $D^{p-1}(\mathbf{u}) = H^2(\mathbf{u})$
holds and implies $\mathbb{Z}_{2^l p}^3$ is $H$-closed.

## Main declarations

- `Papers.arxiv_2502_03345.map_iterate_add_two_basicTuple_two_pow_three`,
  `Papers.arxiv_2502_03345.map_iterate_two_eq_shift_of_mem_cycleSubgroup_two_pow_three`,
  `Papers.arxiv_2502_03345.maxLen_two_pow_three`,
  `Papers.arxiv_2502_03345.isHClosed_three_of_eq_two_pow`: Part (1) and $L_{2^l}(3) = l$.
- `Papers.arxiv_2502_03345.coeffA_pred_zmod_eq_zero_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.coeffB_pred_zmod_eq_zero_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.coeffC_pred_zmod_eq_one_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.map_iterate_pred_eq_shiftZPow_two_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.isHClosed_three_of_prime_mod_six`: Part (2).
- `Papers.arxiv_2502_03345.map_iterate_add_pred_basicTuple_two_pow_mul_prime_three`,
  `map_iterate_pred_eq_shiftZPow_two_of_mem_cycleSubgroup_two_pow_mul_prime`,
  `Papers.arxiv_2502_03345.maxLen_two_pow_mul_prime_three`,
  `Papers.arxiv_2502_03345.isHClosed_three_of_eq_two_pow_mul_prime`: repaired Part (3) and
  $L_{2^l p}(3) = l$.
- `Papers.arxiv_2502_03345.counterexamplePart3Tuple`,
  `Papers.arxiv_2502_03345.mem_cycleSubgroup_counterexamplePart3Tuple`,
  `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_ne_self`,
  `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_ne_shift`,
  `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_eq_shiftZPow_two`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosedTheorem_part3`: counterexample to the
  literal
  Part (3) identity.
- `Papers.arxiv_2502_03345.hclosedTheorem`, `Papers.arxiv_2502_03345.hclosedTheorem_explicit`:
  combined Theorem 2
  and explicit iterate identities for all three branches.

## Source correspondence

- Section 1, Theorem 2, lines 82–90:
  `Papers.arxiv_2502_03345.hclosedTheorem`, `Papers.arxiv_2502_03345.hclosedTheorem_explicit`
- Section 3, `[Paper3]` Theorem 2 ($L_{2^l}(3) = l$), line 363:
  `Papers.arxiv_2502_03345.maxLen_two_pow_three`
- Section 3, Part (1), lines 85 & 361–377:
  `Papers.arxiv_2502_03345.map_iterate_add_two_basicTuple_two_pow_three`,
  `Papers.arxiv_2502_03345.map_iterate_two_eq_shift_of_mem_cycleSubgroup_two_pow_three`,
  `Papers.arxiv_2502_03345.isHClosed_three_of_eq_two_pow`
- Section 3, Part (2), lines 86 & 379–390:
  `Papers.arxiv_2502_03345.coeffA_pred_zmod_eq_zero_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.coeffB_pred_zmod_eq_zero_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.coeffC_pred_zmod_eq_one_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.map_iterate_pred_eq_shiftZPow_two_of_prime_mod_six`,
  `Papers.arxiv_2502_03345.isHClosed_three_of_prime_mod_six`
- Section 3, `[Paper3]` Theorem 2 ($L_{2^l p}(3) = l$), line 392:
  `Papers.arxiv_2502_03345.maxLen_two_pow_mul_prime_three`
- Section 3, Part (3), lines 88 & 392–406:
  `Papers.arxiv_2502_03345.map_iterate_add_pred_basicTuple_two_pow_mul_prime_three`,
  `map_iterate_pred_eq_shiftZPow_two_of_mem_cycleSubgroup_two_pow_mul_prime`,
  `Papers.arxiv_2502_03345.isHClosed_three_of_eq_two_pow_mul_prime`,
  `Papers.arxiv_2502_03345.counterexamplePart3Tuple`,
  `Papers.arxiv_2502_03345.mem_cycleSubgroup_counterexamplePart3Tuple`,
  `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_ne_self`,
  `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_ne_shift`,
  `Papers.arxiv_2502_03345.map_iterate_four_counterexamplePart3Tuple_eq_shiftZPow_two`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosedTheorem_part3`
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section Helpers

private lemma coeffA_add_two (r : ℕ) : coeffA (r + 2) = 2 ^ r + coeffC r := by
  rw [coeffA_add, coeffA_two, coeffB_two, coeffC_two]
  have hsum := coeffA_add_coeffB_add_coeffC r
  omega

private lemma coeffB_add_two (r : ℕ) : coeffB (r + 2) = 2 ^ r + coeffA r := by
  rw [coeffB_add, coeffA_two, coeffB_two, coeffC_two]
  have hsum := coeffA_add_coeffB_add_coeffC r
  omega

private lemma coeffC_add_two (r : ℕ) : coeffC (r + 2) = 2 ^ r + coeffB r := by
  rw [coeffC_add, coeffA_two, coeffB_two, coeffC_two]
  have hsum := coeffA_add_coeffB_add_coeffC r
  omega

private lemma map_iterate_add_mul_eq_shiftZPow {m n : ℕ} (L α k : ℕ) {β : ℤ}
    (u : Fin n → ZMod m) (h : (map^[L + α]) u = shiftZPow β ((map^[L]) u)) :
    (map^[L + k * α]) u = shiftZPow ((k : ℤ) * β) ((map^[L]) u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_one_mul, ← add_assoc, add_comm (L + k * α) α, Function.iterate_add_apply, ih,
      map_iterate_shiftZPow, ← Function.iterate_add_apply, add_comm α L, h, ← shiftZPow_add,
      Nat.cast_succ, add_one_mul, add_comm ((k : ℤ) * β) β]

private lemma maxLen_le_of_dvd {m₁ m n : ℕ} [NeZero m₁] [NeZero m] (hdvd : m₁ ∣ m) :
    maxLen m₁ n ≤ maxLen m n := by
  rw [maxLen_def, maxLen_def]
  have hcyc := map_iterate_len_add_per (basicTuple m n)
  have hcast := congrArg (castTuple hdvd) hcyc
  rw [← map_iterate_castTuple, ← map_iterate_castTuple, castTuple_basicTuple] at hcast
  exact len_le_of_iterate_eq (per_pos (basicTuple m n)) hcast

end Helpers

section PartOne

/-- For every $l \in \mathbb{N}$, the basic Ducci sequence on $\mathbb{Z}_{2^l}^3$ satisfies
$D^{l + 2}(0, 0, 1) = H(D^l(0, 0, 1))$. -/
lemma map_iterate_add_two_basicTuple_two_pow_three (l : ℕ) :
    (map^[l + 2]) (basicTuple (2 ^ l) 3) = shift ((map^[l]) (basicTuple (2 ^ l) 3)) := by
  rw [map_iterate_basicTuple_three, map_iterate_basicTuple_three]
  ext i
  fin_cases i
  · simp only [shift_apply, coeffC_add_two, Nat.cast_add, ZMod.natCast_self, zero_add]
    rfl
  · simp only [shift_apply, coeffB_add_two, Nat.cast_add, ZMod.natCast_self, zero_add]
    rfl
  · simp only [shift_apply, coeffA_add_two, Nat.cast_add, ZMod.natCast_self, zero_add]
    rfl

/-- Every $\mathbf{u} \in K(\mathbb{Z}_{2^l}^3)$ satisfies $D^2(\mathbf{u}) = H(\mathbf{u})$. -/
lemma map_iterate_two_eq_shift_of_mem_cycleSubgroup_two_pow_three (l : ℕ)
    {u : Fin 3 → ZMod (2 ^ l)} (hu : u ∈ cycleSubgroup (2 ^ l) 3) :
    (map^[2]) u = shift u := by
  have hbasic : (map^[l + 2]) (basicTuple (2 ^ l) 3) =
      shiftZPow 1 ((map^[l]) (basicTuple (2 ^ l) 3)) := by
    simpa only [shiftZPow_one] using map_iterate_add_two_basicTuple_two_pow_three l
  simpa only [shiftZPow_one] using
    forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple hbasic u hu

private lemma sum_eq_zero_of_mem_cycleSubgroup_two_pow_three (l : ℕ)
    {u : Fin 3 → ZMod (2 ^ l)} (hu : u ∈ cycleSubgroup (2 ^ l) 3) :
    ∑ i : Fin 3, u i = 0 := by
  have h2 := map_iterate_two_eq_shift_of_mem_cycleSubgroup_two_pow_three l hu
  have hsum := congrArg (fun v : Fin 3 → ZMod (2 ^ l) ↦ ∑ i : Fin 3, v i) h2
  rw [sum_map_iterate, sum_shift, nsmul_eq_mul,
    show ((2 ^ 2 : ℕ) : ZMod (2 ^ l)) = 4 from by norm_num] at hsum
  have h3 : (3 : ZMod (2 ^ l)) * ∑ i : Fin 3, u i = 0 := by
    have hsub := sub_eq_zero.mpr hsum
    have hrew : (4 : ZMod (2 ^ l)) * ∑ i : Fin 3, u i - ∑ i : Fin 3, u i =
        (3 : ZMod (2 ^ l)) * ∑ i : Fin 3, u i := by ring
    rwa [hrew] at hsub
  have hcop : Nat.Coprime 3 (2 ^ l) := (by decide : Nat.Coprime 3 2).pow_right l
  have hunit : IsUnit (3 : ZMod (2 ^ l)) :=
    (ZMod.unitOfCoprime 3 hcop).isUnit
  exact hunit.mul_right_eq_zero.mp h3

/-- For every $l \in \mathbb{N}$, the maximum Ducci length of $\mathbb{Z}_{2^l}^3$ is
$L_{2^l}(3) = l$. -/
theorem maxLen_two_pow_three (l : ℕ) : maxLen (2 ^ l) 3 = l := by
  have hbasic : (map^[l + 2]) (basicTuple (2 ^ l) 3) =
      shiftZPow 1 ((map^[l]) (basicTuple (2 ^ l) 3)) := by
    simpa only [shiftZPow_one] using map_iterate_add_two_basicTuple_two_pow_three l
  have h6 : (map^[l + 6]) (basicTuple (2 ^ l) 3) = (map^[l]) (basicTuple (2 ^ l) 3) := by
    have hmul := map_iterate_add_mul_eq_shiftZPow l 2 3 (basicTuple (2 ^ l) 3) hbasic
    rw [show 3 * 2 = 6 from rfl, show ((3 : ℕ) : ℤ) * 1 = (3 : ℕ) from rfl,
      shiftZPow_self_n] at hmul
    exact hmul
  have hle : maxLen (2 ^ l) 3 ≤ l := by
    rw [maxLen_def]
    exact len_le_of_iterate_eq (by decide) h6
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact Nat.eq_zero_of_le_zero hle
  · refine le_antisymm hle ?_
    by_contra hlt
    have hlen : len (basicTuple (2 ^ l) 3) ≤ l - 1 := by
      rw [← maxLen_def]
      omega
    have hmem : (map^[l - 1]) (basicTuple (2 ^ l) 3) ∈ cycleSubgroup (2 ^ l) 3 := by
      rw [mem_cycleAddSubgroup_iff]
      refine ⟨basicTuple (2 ^ l) 3, (mem_cycle_iff_exists_ge_len _ _).mpr ⟨l - 1, hlen, rfl⟩⟩
    have hsum0 := sum_eq_zero_of_mem_cycleSubgroup_two_pow_three l hmem
    have hsum1 : ∑ i : Fin 3, (map^[l - 1] (basicTuple (2 ^ l) 3)) i =
        ((2 ^ (l - 1) : ℕ) : ZMod (2 ^ l)) := by
      rw [sum_map_iterate, basicTuple_three, Fin.sum_univ_three]
      simp [nsmul_eq_mul]
    rw [hsum1, ZMod.natCast_eq_zero_iff] at hsum0
    have hpow_le : 2 ^ l ≤ 2 ^ (l - 1) := Nat.le_of_dvd (Nat.pow_pos (by decide)) hsum0
    have hpow_lt : 2 ^ (l - 1) < 2 ^ l :=
      Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hl Nat.one_pos)
    omega

/-- If $m = 2^l$ for some $l \in \mathbb{N}$, then $\mathbb{Z}_m^3$ is $H$-closed. -/
theorem isHClosed_three_of_eq_two_pow {m : ℕ} (hm : ∃ l : ℕ, m = 2 ^ l) : IsHClosed m 3 := by
  obtain ⟨l, rfl⟩ := hm
  have hbasic : (map^[l + 2]) (basicTuple (2 ^ l) 3) =
      shiftZPow 1 ((map^[l]) (basicTuple (2 ^ l) 3)) := by
    simpa only [shiftZPow_one] using map_iterate_add_two_basicTuple_two_pow_three l
  exact isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime
    (by decide : 2 ≤ 3) hbasic (Nat.coprime_one_left 3)

end PartOne

section PartTwo

/-- For a prime $m \equiv 5 \pmod 6$, $a_{m - 1} \equiv 0 \pmod m$. -/
lemma coeffA_pred_zmod_eq_zero_of_prime_mod_six {m : ℕ} (hm : m.Prime) (hm6 : m % 6 = 5) :
    (coeffA (m - 1) : ZMod m) = 0 := by
  have hm5 : 5 ≤ m := by omega
  have hmod4 : (m - 1) % 6 = 4 := by omega
  obtain ⟨hca, hcb⟩ := coeffThree_mod_six_four hmod4
  have hsum := coeffA_add_coeffB_add_coeffC (m - 1)
  have h3a : 3 * coeffA (m - 1) + 1 = 2 ^ (m - 1) := by omega
  have hflt : ((2 : ZMod m) ^ (m - 1)) = 1 := by
    have h2 : (2 : ZMod m) ≠ 0 := by
      intro h0
      have hdvd : m ∣ 2 := by simpa using (ZMod.natCast_eq_zero_iff 2 m).mp h0
      have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact @ZMod.pow_card_sub_one_eq_one m ⟨hm⟩ 2 h2
  have hcast : ((3 * coeffA (m - 1) + 1 : ℕ) : ZMod m) = ((2 ^ (m - 1) : ℕ) : ZMod m) :=
    congrArg Nat.cast h3a
  push_cast at hcast
  rw [hflt] at hcast
  have hmul0 : ((3 * coeffA (m - 1) : ℕ) : ZMod m) = 0 := by
    push_cast
    exact add_right_cancel (by simpa only [zero_add] using hcast)
  rw [ZMod.natCast_eq_zero_iff] at hmul0
  have hdvd : m ∣ coeffA (m - 1) := by
    rcases hm.dvd_mul.mp hmul0 with h3 | ha
    · have hle : m ≤ 3 := Nat.le_of_dvd (by decide) h3
      omega
    · exact ha
  exact (ZMod.natCast_eq_zero_iff _ m).mpr hdvd

/-- For a prime $m \equiv 5 \pmod 6$, $b_{m - 1} \equiv 0 \pmod m$. -/
lemma coeffB_pred_zmod_eq_zero_of_prime_mod_six {m : ℕ} (hm : m.Prime) (hm6 : m % 6 = 5) :
    (coeffB (m - 1) : ZMod m) = 0 := by
  have hm5 : 5 ≤ m := by omega
  have hmod4 : (m - 1) % 6 = 4 := by omega
  obtain ⟨hca, hcb⟩ := coeffThree_mod_six_four hmod4
  have heq : coeffB (m - 1) = coeffA (m - 1) := by omega
  rw [heq]
  exact coeffA_pred_zmod_eq_zero_of_prime_mod_six hm hm6

/-- For a prime $m \equiv 5 \pmod 6$, $c_{m - 1} \equiv 1 \pmod m$. -/
lemma coeffC_pred_zmod_eq_one_of_prime_mod_six {m : ℕ} (hm : m.Prime) (hm6 : m % 6 = 5) :
    (coeffC (m - 1) : ZMod m) = 1 := by
  have hm5 : 5 ≤ m := by omega
  have hmod4 : (m - 1) % 6 = 4 := by omega
  obtain ⟨hca, _⟩ := coeffThree_mod_six_four hmod4
  rw [hca, Nat.cast_add, Nat.cast_one, coeffA_pred_zmod_eq_zero_of_prime_mod_six hm hm6, zero_add]

/-- For a prime $m \equiv 5 \pmod 6$ and every $\mathbf{u} \in \mathbb{Z}_m^3$,
$D^{m - 1}(\mathbf{u}) = H^2(\mathbf{u})$. -/
lemma map_iterate_pred_eq_shiftZPow_two_of_prime_mod_six {m : ℕ} (hm : m.Prime) (hm6 : m % 6 = 5)
    (u : Fin 3 → ZMod m) :
    (map^[m - 1]) u = shiftZPow 2 u := by
  have ha := coeffA_pred_zmod_eq_zero_of_prime_mod_six hm hm6
  have hb := coeffB_pred_zmod_eq_zero_of_prime_mod_six hm hm6
  have hc := coeffC_pred_zmod_eq_one_of_prime_mod_six hm hm6
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, shiftZPow_ofNat]
  ext i
  fin_cases i
  · change (map^[m - 1] u) 0 = (shift^[2] u) 0
    rw [map_iterate_three_apply_zero]
    simp only [nsmul_eq_mul, ha, hb, hc, zero_mul, one_mul, zero_add]
    rfl
  · change (map^[m - 1] u) 1 = (shift^[2] u) 1
    rw [map_iterate_three_apply_one]
    simp only [nsmul_eq_mul, ha, hb, hc, zero_mul, one_mul, add_zero]
    rfl
  · change (map^[m - 1] u) 2 = (shift^[2] u) 2
    rw [map_iterate_three_apply_two]
    simp only [nsmul_eq_mul, ha, hb, hc, zero_mul, one_mul, zero_add, add_zero]
    rfl

/-- If $m$ is prime and $m \equiv 5 \pmod 6$, then $\mathbb{Z}_m^3$ is $H$-closed. -/
theorem isHClosed_three_of_prime_mod_six {m : ℕ} (hm : m.Prime) (hm6 : m % 6 = 5) :
    IsHClosed m 3 := by
  have : NeZero m := ⟨hm.ne_zero⟩
  have hbasic : (map^[0 + (m - 1)]) (basicTuple m 3) =
      shiftZPow 2 ((map^[0]) (basicTuple m 3)) := by
    simpa only [zero_add, Function.iterate_zero, id_eq] using
      map_iterate_pred_eq_shiftZPow_two_of_prime_mod_six hm hm6 (basicTuple m 3)
  exact isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime
    (by decide : 2 ≤ 3) hbasic (by decide : Nat.Coprime (2 : ℤ).natAbs 3)

end PartTwo

section PartThree

private lemma coeffA_add_pred_eq_of_mod_six {p : ℕ} (hp6 : p % 6 = 5) (l : ℕ) :
    coeffA (l + (p - 1)) = 2 ^ l * coeffB (p - 1) + coeffB l := by
  have hp5 : 5 ≤ p := by omega
  obtain ⟨hca, hcb⟩ := coeffThree_mod_six_four (by omega : (p - 1) % 6 = 4)
  rw [coeffA_add, show coeffA (p - 1) = coeffB (p - 1) by omega, hcb]
  have hsum := coeffA_add_coeffB_add_coeffC l
  nlinarith

private lemma coeffB_add_pred_eq_of_mod_six {p : ℕ} (hp6 : p % 6 = 5) (l : ℕ) :
    coeffB (l + (p - 1)) = 2 ^ l * coeffB (p - 1) + coeffC l := by
  have hp5 : 5 ≤ p := by omega
  obtain ⟨hca, hcb⟩ := coeffThree_mod_six_four (by omega : (p - 1) % 6 = 4)
  rw [coeffB_add, show coeffA (p - 1) = coeffB (p - 1) by omega, hcb]
  have hsum := coeffA_add_coeffB_add_coeffC l
  nlinarith

private lemma coeffC_add_pred_eq_of_mod_six {p : ℕ} (hp6 : p % 6 = 5) (l : ℕ) :
    coeffC (l + (p - 1)) = 2 ^ l * coeffB (p - 1) + coeffA l := by
  have hp5 : 5 ≤ p := by omega
  obtain ⟨hca, hcb⟩ := coeffThree_mod_six_four (by omega : (p - 1) % 6 = 4)
  rw [coeffC_add, show coeffA (p - 1) = coeffB (p - 1) by omega, hcb]
  have hsum := coeffA_add_coeffB_add_coeffC l
  nlinarith

/-- For every $l \in \mathbb{N}$ and every prime $p \equiv 5 \pmod 6$, the basic Ducci sequence
on $\mathbb{Z}_{2^l p}^3$ satisfies $D^{l + p - 1}(0, 0, 1) = H^2(D^l(0, 0, 1))$. -/
lemma map_iterate_add_pred_basicTuple_two_pow_mul_prime_three (l : ℕ) {p : ℕ}
    (hp : p.Prime) (hp6 : p % 6 = 5) :
    (map^[l + (p - 1)]) (basicTuple (2 ^ l * p) 3) =
      shiftZPow 2 ((map^[l]) (basicTuple (2 ^ l * p) 3)) := by
  have hdvd_b : p ∣ coeffB (p - 1) :=
    (ZMod.natCast_eq_zero_iff _ p).mp (coeffB_pred_zmod_eq_zero_of_prime_mod_six hp hp6)
  have hzero : ((2 ^ l * coeffB (p - 1) : ℕ) : ZMod (2 ^ l * p)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.mul_dvd_mul_left (2 ^ l) hdvd_b)
  rw [map_iterate_basicTuple_three, map_iterate_basicTuple_three,
    show (2 : ℤ) = (2 : ℕ) from rfl, shiftZPow_ofNat]
  ext i
  fin_cases i
  · simp only [coeffC_add_pred_eq_of_mod_six hp6 l, Nat.cast_add, hzero, zero_add]
    rfl
  · simp only [coeffB_add_pred_eq_of_mod_six hp6 l, Nat.cast_add, hzero, zero_add]
    rfl
  · simp only [coeffA_add_pred_eq_of_mod_six hp6 l, Nat.cast_add, hzero, zero_add]
    rfl

/-- Repaired Part (3) iterate identity: for $l \in \mathbb{N}$, prime $p \equiv 5 \pmod 6$, and
every $\mathbf{u} \in K(\mathbb{Z}_{2^l p}^3)$, $D^{p - 1}(\mathbf{u}) = H^2(\mathbf{u})$. -/
lemma map_iterate_pred_eq_shiftZPow_two_of_mem_cycleSubgroup_two_pow_mul_prime {l p : ℕ}
    (hp : p.Prime) (hp6 : p % 6 = 5) {u : Fin 3 → ZMod (2 ^ l * p)}
    (hu : u ∈ @cycleSubgroup (2 ^ l * p) 3
      ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩) :
    (map^[p - 1]) u = shiftZPow 2 u := by
  have : NeZero (2 ^ l * p) := ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩
  exact forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple
    (map_iterate_add_pred_basicTuple_two_pow_mul_prime_three l hp hp6) u hu

/-- For every $l \in \mathbb{N}$ and prime $p \equiv 5 \pmod 6$, the maximum Ducci length of
$\mathbb{Z}_{2^l p}^3$ is $L_{2^l p}(3) = l$. -/
theorem maxLen_two_pow_mul_prime_three {l p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 5) :
    @maxLen (2 ^ l * p) 3 ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩ = l := by
  have : NeZero (2 ^ l * p) := ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩
  have hcyc : (map^[l + 3 * (p - 1)]) (basicTuple (2 ^ l * p) 3) =
      (map^[l]) (basicTuple (2 ^ l * p) 3) := by
    have hmul := map_iterate_add_mul_eq_shiftZPow l (p - 1) 3 (basicTuple (2 ^ l * p) 3)
      (map_iterate_add_pred_basicTuple_two_pow_mul_prime_three l hp hp6)
    have hsh : shiftZPow ((3 : ℤ) * 2) ((map^[l]) (basicTuple (2 ^ l * p) 3)) =
        (map^[l]) (basicTuple (2 ^ l * p) 3) := by
      rw [show (3 : ℤ) * 2 = 0 + 2 * (3 : ℕ) by ring, shiftZPow_add_mul_n, shiftZPow_zero]
    exact hmul.trans hsh
  have hp5 : 5 ≤ p := by omega
  have hpos : 0 < 3 * (p - 1) := by omega
  have hle : maxLen (2 ^ l * p) 3 ≤ l := by
    rw [maxLen_def]
    exact len_le_of_iterate_eq hpos hcyc
  have hge : l ≤ maxLen (2 ^ l * p) 3 := by
    calc
      l = maxLen (2 ^ l) 3 := (maxLen_two_pow_three l).symm
      _ ≤ maxLen (2 ^ l * p) 3 := maxLen_le_of_dvd (dvd_mul_right (2 ^ l) p)
  exact le_antisymm hle hge

/-- Repaired Part (3): if $m = 2^l p$ with $l \ge 1$ and $p \equiv 5 \pmod 6$ prime, then
$\mathbb{Z}_m^3$ is $H$-closed. -/
theorem isHClosed_three_of_eq_two_pow_mul_prime {m : ℕ}
    (hm : ∃ l ≥ 1, ∃ p : ℕ, p.Prime ∧ p % 6 = 5 ∧ m = 2 ^ l * p) : IsHClosed m 3 := by
  obtain ⟨l, _, p, hp, hp6, rfl⟩ := hm
  have : NeZero (2 ^ l * p) := ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩
  exact isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime (by decide : 2 ≤ 3)
    (map_iterate_add_pred_basicTuple_two_pow_mul_prime_three l hp hp6)
    (by decide : Nat.Coprime (2 : ℤ).natAbs 3)

/-- Concrete tuple $(0, 1, 1) \in \mathbb{Z}_{10}^3$ witnessing that the literal Part (3)
statement $D^{p - 1}(\mathbf{u}) = \mathbf{u}$ fails for $(l, p) = (1, 5)$. -/
def counterexamplePart3Tuple : Fin 3 → ZMod 10 :=
  ![0, 1, 1]

lemma counterexamplePart3Tuple_def : counterexamplePart3Tuple = ![0, 1, 1] :=
  rfl

/-- The counterexample tuple $(0, 1, 1)$ belongs to $K(\mathbb{Z}_{10}^3)$. -/
lemma mem_cycleSubgroup_counterexamplePart3Tuple :
    counterexamplePart3Tuple ∈ cycleSubgroup 10 3 := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨12, by decide, ?_⟩
  rw [counterexamplePart3Tuple_def]
  decide

/-- At $l = 1, p = 5$, $D^{5 - 1}(0, 1, 1) \neq (0, 1, 1)$ in $\mathbb{Z}_{10}^3$. -/
lemma map_iterate_four_counterexamplePart3Tuple_ne_self :
    (map^[5 - 1]) counterexamplePart3Tuple ≠ counterexamplePart3Tuple := by
  rw [counterexamplePart3Tuple_def]
  decide

/-- At $l = 1, p = 5$, $D^{5 - 1}(0, 1, 1) \neq H(0, 1, 1)$ in $\mathbb{Z}_{10}^3$. -/
lemma map_iterate_four_counterexamplePart3Tuple_ne_shift :
    (map^[5 - 1]) counterexamplePart3Tuple ≠ shift counterexamplePart3Tuple := by
  rw [counterexamplePart3Tuple_def]
  decide

/-- At $l = 1, p = 5$, $D^{5 - 1}(0, 1, 1) = H^2(0, 1, 1)$ in $\mathbb{Z}_{10}^3$. -/
lemma map_iterate_four_counterexamplePart3Tuple_eq_shiftZPow_two :
    (map^[5 - 1]) counterexamplePart3Tuple = shiftZPow 2 counterexamplePart3Tuple := by
  rw [counterexamplePart3Tuple_def, show (2 : ℤ) = (2 : ℕ) from rfl, shiftZPow_ofNat]
  decide

/-- Existential counterexample refuting the literal Part (3) equation
$D^{p - 1}(\mathbf{u}) = \mathbf{u}$ on $K(\mathbb{Z}_{2^l p}^3)$. -/
theorem exists_counterexample_hclosedTheorem_part3 :
    ∃ l ≥ 1, ∃ p : ℕ, ∃ hp : p.Prime, p % 6 = 5 ∧
      ∃ u ∈ @cycleSubgroup (2 ^ l * p) 3 ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩,
        (map^[p - 1]) u ≠ u := by
  refine ⟨1, le_rfl, 5, by decide, by decide, counterexamplePart3Tuple,
    mem_cycleSubgroup_counterexamplePart3Tuple,
    map_iterate_four_counterexamplePart3Tuple_ne_self⟩

end PartThree

section HclosedTheorem

/-- $\mathbb{Z}_m^3$ is $H$-closed whenever $m = 2^l$, $m \equiv 5 \pmod 6$ is prime, or
$m = 2^l p$ with $l \ge 1$ and $p \equiv 5 \pmod 6$ prime. -/
theorem hclosedTheorem {m : ℕ}
    (hm : (∃ l : ℕ, m = 2 ^ l) ∨ (m.Prime ∧ m % 6 = 5) ∨
      (∃ l ≥ 1, ∃ p : ℕ, p.Prime ∧ p % 6 = 5 ∧ m = 2 ^ l * p)) :
    IsHClosed m 3 := by
  rcases hm with h1 | h2 | h3
  · exact isHClosed_three_of_eq_two_pow h1
  · exact isHClosed_three_of_prime_mod_six h2.1 h2.2
  · exact isHClosed_three_of_eq_two_pow_mul_prime h3

/-- Combined Theorem 2 bundling `Papers.arxiv_2502_03345.IsHClosed m 3` together with the exact
(repaired)
iterate identity for each of the three parameter families. -/
theorem hclosedTheorem_explicit {m : ℕ}
    (hm : (∃ l : ℕ, m = 2 ^ l) ∨ (m.Prime ∧ m % 6 = 5) ∨
      (∃ l ≥ 1, ∃ p : ℕ, p.Prime ∧ p % 6 = 5 ∧ m = 2 ^ l * p)) :
    IsHClosed m 3 ∧
      (∃ _ : NeZero m,
        ((∃ l : ℕ, m = 2 ^ l) → ∀ u ∈ cycleSubgroup m 3, (map^[2]) u = shift u) ∧
        (m.Prime ∧ m % 6 = 5 → ∀ u : Fin 3 → ZMod m, (map^[m - 1]) u = shiftZPow 2 u) ∧
        (∀ l ≥ 1, ∀ p : ℕ, p.Prime → p % 6 = 5 → m = 2 ^ l * p →
          ∀ u ∈ cycleSubgroup m 3, (map^[p - 1]) u = shiftZPow 2 u)) := by
  have hclosed := hclosedTheorem hm
  have hm0 : NeZero m := by
    rcases hm with ⟨l, rfl⟩ | ⟨hp, _⟩ | ⟨l, _, p, hp, _, rfl⟩
    · exact inferInstance
    · exact ⟨hp.ne_zero⟩
    · exact ⟨mul_ne_zero (pow_ne_zero l two_ne_zero) hp.ne_zero⟩
  refine ⟨hclosed, hm0, ?_, ?_, ?_⟩
  · rintro ⟨l, rfl⟩ u hu
    exact map_iterate_two_eq_shift_of_mem_cycleSubgroup_two_pow_three l hu
  · rintro ⟨hp, hp6⟩ u
    exact map_iterate_pred_eq_shiftZPow_two_of_prime_mod_six hp hp6 u
  · rintro l _ p hp hp6 rfl u hu
    exact map_iterate_pred_eq_shiftZPow_two_of_mem_cycleSubgroup_two_pow_mul_prime hp hp6 hu

end HclosedTheorem

end Papers.arxiv_2502_03345
