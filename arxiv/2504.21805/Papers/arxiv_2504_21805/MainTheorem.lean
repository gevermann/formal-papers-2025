module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.SmallFactors

/-!
# Main Theorem: Carlet's Sum-Freedom Conjecture for Non-Prime $n$

This module formalizes Theorem 1.2 (`\label{T1.2}` in `main.tex`)
from Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary
Multiplicative Inverse Function"* (`arXiv:2504.21805`) completely under standard Lean axioms:

For every non-prime $n \in \mathbb{N}$ and every $k \in \mathbb{N}$ with $3 \le k \le n - 3$,
the binary multiplicative inverse function $f_{\mathrm{inv}}$ on $\mathbb{F}_{2^n}$ is not
$k$-th order sum-free (`k ∈ zeroSumDimSet n`, equivalently $\mathbb{F}_{2^n}$ contains a
$k$-dimensional zero-sum $\mathbb{F}_2$-subspace).

## Main declarations

* `Papers.arxiv_2504_21805.theorem_1_2_zeroSumDimSet`
* `Papers.arxiv_2504_21805.theorem_1_2`
* `Papers.arxiv_2504_21805.theorem_1_2_exists_zeroSumSubspace`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 1, Theorem 1.2 and Section 3 (*Proof of Theorem 1.2*):
    `theorem_1_2_zeroSumDimSet`, `theorem_1_2`, `theorem_1_2_exists_zeroSumSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21805

/-- **Theorem 1.2 ($\mathcal{K}_n$ formulation)**: if $n$ is not prime, then
$k \in \mathcal{K}_n$ for every $k$ with $3 \le k \le n - 3$. -/
theorem theorem_1_2_zeroSumDimSet {n : ℕ} (hn : ¬ Nat.Prime n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    k ∈ zeroSumDimSet n := by
  have hn6 : 6 ≤ n := by omega
  set l := n.minFac
  have hl_prime : l.Prime := Nat.minFac_prime (by omega)
  have hln : l ∣ n := Nat.minFac_dvd n
  by_cases hl5 : l ≤ 5
  · have hl235 : l = 2 ∨ l = 3 ∨ l = 5 := by
      have hge2 := hl_prime.two_le
      have h4 : l ≠ 4 := fun h ↦ by
        rw [h] at hl_prime
        exact (by decide : ¬ Nat.Prime 4) hl_prime
      omega
    have hdvd : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n := by
      rcases hl235 with h2 | h3 | h5
      · exact Or.inl (h2 ▸ hln)
      · exact Or.inr (Or.inl (h3 ▸ hln))
      · exact Or.inr (Or.inr (h5 ▸ hln))
    exact theorem_2_2 hdvd hk3 hkn
  · have hnot6 : l ≠ 6 := fun h ↦ by
      rw [h] at hl_prime
      exact (by decide : ¬ Nat.Prime 6) hl_prime
    have hl7 : 7 ≤ l := by
      have hge2 := hl_prime.two_le
      omega
    have hnot2 : ¬ 2 ∣ n := fun h2 ↦ by
      have hle2 : l ≤ 2 := Nat.minFac_le_of_dvd (by decide) h2
      omega
    have hn_odd : n % 2 = 1 := by omega
    obtain ⟨q, hlq⟩ := show l ∣ n from hln
    have hlq' : l * q = n := hlq.symm
    have hq_ne0 : q ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hlq'
      omega
    have hq_ne1 : q ≠ 1 := fun h ↦ by
      rw [h, mul_one] at hlq'
      exact hn (hlq' ▸ hl_prime)
    have hq2 : 2 ≤ q := by omega
    set p := q.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hpq : p ∣ q := Nat.minFac_dvd q
    have hpn : p ∣ n := hpq.trans ⟨l, by rw [mul_comm, hlq']⟩
    have hlp : l ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hpn
    have hpq_le : p ≤ q := Nat.minFac_le (by omega)
    have hll_n : l * l ≤ n := by nlinarith
    have hn_ge : 4 * l + 7 ≤ n := by nlinarith
    have h8l : 8 * l ≤ n + 7 := by nlinarith
    suffices h_half : ∀ m : ℕ, 3 ≤ m → m ≤ (n - 1) / 2 → m ∈ zeroSumDimSet n by
      rcases le_or_gt k ((n - 1) / 2) with hkle | hkgt
      · exact h_half k hk3 hkle
      · exact (theorem_2_1 n k).mpr (h_half (n - k) (by omega) (by omega))
    intro m hm3 hm_half
    set l' := (m - 3) % l + 1
    set t := (m - 3) / l
    have hl'1 : 1 ≤ l' := by omega
    have hl'l : l' ≤ l := by
      have hmod_lt : (m - 3) % l < l := Nat.mod_lt _ (by omega)
      omega
    have hmt : t * l + (2 + l') = m := by
      have hdiv : t * l + (m - 3) % l = m - 3 := by
        simpa [t, mul_comm] using Nat.div_add_mod (m - 3) l
      omega
    have hn_l' : 4 * l' + 7 ≤ n := by omega
    have ht : t ≤ n / l - if l' = 1 then 3 else 4 := by
      have h4le : (if l' = 1 then 3 else 4) ≤ 4 := by split_ifs <;> omega
      have htl : t * l ≤ n - 4 * l := by
        have h2m : 2 * m ≤ n - 1 := by omega
        have htl_m : t * l + 3 ≤ m := by omega
        omega
      have hn_div : (n / l - 4) * l = n - 4 * l := by
        rw [Nat.sub_mul, Nat.div_mul_cancel hln]
      have ht_le4 : t ≤ n / l - 4 := by
        by_contra! hgt
        have hmul : (n / l - 4 + 1) * l ≤ t * l := Nat.mul_le_mul_right l hgt
        rw [Nat.add_mul, one_mul, hn_div] at hmul
        omega
      omega
    rw [← hmt]
    exact mem_zeroSumDimSet_of_dvd_range (by omega) hln hl'1 hl'l hn_l' ht (by omega)

/-- **Theorem 1.2**: Conjecture 1.1 holds whenever $n$ is not prime, i.e.,
$f_{\mathrm{inv}} : \mathbb{F}_{2^n} \to \mathbb{F}_{2^n}$ is not $k$-th order sum-free for any
$3 \le k \le n - 3$. -/
theorem theorem_1_2 {n : ℕ} (hn : ¬ Nat.Prime n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    ¬ FiniteField.IsSumFreeOrder (binInv (GaloisField 2 n)) k :=
  ((mem_zeroSumDimSet n k).mp (theorem_1_2_zeroSumDimSet hn hk3 hkn)).2.2

/-- Subspace form of Theorem 1.2: if $n$ is not prime and $3 \le k \le n - 3$, then
$\mathbb{F}_{2^n}$ contains a $k$-dimensional zero-sum $\mathbb{F}_2$-subspace. -/
theorem theorem_1_2_exists_zeroSumSubspace {n : ℕ} (hn : ¬ Nat.Prime n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) E = k ∧ FiniteField.IsZeroSumSubspace E :=
  ((mem_zeroSumDimSet_iff_exists_isZeroSumSubspace n k).mp
    (theorem_1_2_zeroSumDimSet hn hk3 hkn)).2.2

end Papers.arxiv_2504_21805
