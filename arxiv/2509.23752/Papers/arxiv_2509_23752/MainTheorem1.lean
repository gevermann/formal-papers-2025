module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Spectrality of Prime Size
   Tiles", arXiv:2509.23752v7, https://arxiv.org/abs/2509.23752v7. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23752.FiniteTorusLemmas
public import Papers.arxiv_2509_23752.Periodicity

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Theorem 1 (`ThmMain`): Spectrality of Prime-Size Tiles in `ℤ^d`

Formalization of Theorem 1 of `arXiv:2509.23752v7`: every tile
$A \subset \mathbb{Z}^d$ of prime cardinality $|A| = p$ is spectral in $\mathbb{Z}^d$.

Formalization notes: None.

## Proof Overview

1. By `lmPeriodicity`, reduce $A \oplus B = \mathbb{Z}^d$ to a finite-torus tiling pair
   $A' \oplus B' = \mathbb{Z}_n^d$ with $A' = \pi_n(A)$ and $|A'| = p$.
2. Since $p \mid n^d$ and $p$ is prime, factor $n = p^k m$ with $k \ge 1$ and $p \nmid m$.
3. If some element $x \in \mathbb{Z}_n^d$ of order $p^t$ ($1 \le t \le k$) satisfies
   $\widehat{\mathbf{1}_{A'}}(x) = 0$, then by `lmEquiv` the entire cyclic-generator
   equivalence class $E$ of $x$ lies in $Z(\widehat{\mathbf{1}_{A'}})$, and by `lmDerived` $E$
   admits a derived set $S'$ of cardinality $p$ with
   $\Delta S' \subseteq E \subseteq Z(\widehat{\mathbf{1}_{A'}})$. Lifting $(A', S')$ via
   `isLatticeSpectral_of_isTorusSpectralPair` yields spectrality of $A$.
4. Otherwise $\widehat{\mathbf{1}_{B'}}$ vanishes on all elements of order $p^t$ ($1 \le t \le k$).
   Lifting every $x' \in \Delta \mathbb{Z}_{p^k}^d$ to $x = m x' \in \mathbb{Z}_n^d$ via
   `addOrderOf_mul_remEmbed` and `lmProj_of_eq` shows
   $\Delta \mathbb{Z}_{p^k}^d \subseteq Z(\widehat{\mathbf{1}_{\pi_{p^k}(B')}})$. By `lmMinimal`,
   $\mathbf{1}_{\pi_{p^k}(B')}$ is constant on $\mathbb{Z}_{p^k}^d$, so $p^{kd} \mid |B'|$,
   forcing $p \mid m$ from $p \cdot |B'| = (p^k m)^d$, a contradiction.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2509_23752

/-- Prime-size tile spectrality (`ThmMain`): let $p$ be a prime number and $A \subset \mathbb{Z}^d$
with $|A| = p$. If $A$ tiles $\mathbb{Z}^d$, then $A$ is also spectral in $\mathbb{Z}^d$. -/
theorem thmMain {d p : ℕ} (hp : Nat.Prime p) (A : Finset (Fin d → ℤ))
    (hcard : A.card = p) (htile : IsLatticeTile A) :
    IsLatticeSpectral A := by
  classical
  rcases htile with ⟨B, htileB⟩
  obtain ⟨n, hn_pos, B', hinj, htile'⟩ := lmPeriodicity hp A hcard htileB
  have : NeZero n := ⟨hn_pos.ne'⟩
  let A' : Finset (Fin d → ZMod n) := A.image (projMod n)
  have hcardA' : A'.card = p := (Finset.card_image_of_injOn hinj).trans hcard
  obtain ⟨hcard_mul, hzero_union⟩ := (isTorusTilingPair_iff A' B').mp htile'
  rw [hcardA'] at hcard_mul
  have hp_dvd_nd : p ∣ n ^ d := ⟨B'.card, hcard_mul.symm⟩
  have hp_dvd_n : p ∣ n := hp.dvd_of_dvd_pow hp_dvd_nd
  set k : ℕ := n.factorization p
  set m : ℕ := n / p ^ k
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn_pos.ne' hp_dvd_n
  have hpk_dvd_n : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd_n).symm
  have hndvd : ¬ p ∣ m := by
    rintro ⟨r, hr⟩
    have hpk1_dvd : p ^ (k + 1) ∣ n := by
      refine ⟨r, ?_⟩
      rw [hn_eq, hr, pow_succ]
      ring
    have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hpk1_dvd
    omega
  by_cases hex : ∃ x : Fin d → ZMod n,
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ addOrderOf x = p ^ t) ∧
      torusHat n (setIndC A') x = 0
  · rcases hex with ⟨x, ⟨t, ht1, htk, hord⟩, hx_zero⟩
    let E : Set (Fin d → ZMod n) := {y | cyclicGenRel x y}
    have hE : IsCyclicEquivClass E := ⟨x, rfl⟩
    have hxE : x ∈ E := rfl
    have hordE : cyclicClassOrder E = p ^ t := (cyclicClassOrder_eq hE hxE).trans hord
    have hdvdE : p ∣ cyclicClassOrder E := by
      rw [hordE]
      exact dvd_pow_self p (by omega)
    have hminE : ∀ q : ℕ, Nat.Prime q → q ∣ cyclicClassOrder E → p ≤ q := by
      intro q hq hqdvd
      rw [hordE] at hqdvd
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
      exact hqp.ge
    obtain ⟨S', hS'_card, _, hS'_diff⟩ := lmDerived E hE hp hdvdE hminE
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (hcardA' ▸ hp.pos)
    have hspec' : IsTorusSpectralPair A' S' := by
      rw [isTorusSpectralPair_iff hA'_ne]
      refine ⟨hcardA'.trans hS'_card.symm, fun y hy ↦ ?_⟩
      rw [mem_zeroSet_iff]
      exact lmEquiv E hE A' hxE (hS'_diff hy) hx_zero
    exact isLatticeSpectral_of_isTorusSpectralPair hinj hspec'
  · push Not at hex
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    let M' : Multiset (Fin d → ZMod (p ^ k)) := B'.val.map (projModDvd hpk_dvd_n)
    have hM'_zero :
        (Set.univ \ {(0 : Fin d → ZMod (p ^ k))}) ⊆
          zeroSet (torusHat (p ^ k) (multisetIndC M')) := by
      intro x' hx'
      rw [Set.mem_sdiff, Set.mem_singleton_iff] at hx'
      have hx'_ne : x' ≠ 0 := hx'.2
      have hpk_smul : (p ^ k : ℕ) • x' = 0 := by
        ext i
        simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
      have hord_dvd : addOrderOf x' ∣ p ^ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpk_smul
      obtain ⟨t, htk, hord'⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have ht_eq : t = 0 := by omega
        subst ht_eq
        rw [pow_zero] at hord'
        have h1 : (1 : ℕ) • x' = 0 := hord' ▸ addOrderOf_nsmul_eq_zero x'
        rw [one_smul] at h1
        exact hx'_ne h1
      let x : Fin d → ZMod n := m • remEmbed (p ^ k) n x'
      have hord : addOrderOf x = p ^ t :=
        (addOrderOf_mul_remEmbed hp hndvd hn_eq x').trans hord'
      have hx_ne : x ≠ 0 := by
        intro hx0
        rw [hx0, addOrderOf_zero] at hord
        have h1_lt : 1 < p ^ t := one_lt_pow₀ hp.one_lt (by omega)
        omega
      have hx_mem :
          x ∈ (diffSet (Finset.univ : Finset (Fin d → ZMod n)) : Set (Fin d → ZMod n)) :=
        (mem_diffSet_univ_iff x).mpr hx_ne
      have hx_union := hzero_union hx_mem
      have hxB : torusHat n (setIndC B') x = 0 := by
        rcases hx_union with hxA | hxB
        · rw [mem_zeroSet_iff] at hxA
          exact absurd hxA (hex x ⟨t, ht1, htk, hord⟩)
        · exact (mem_zeroSet_iff _ _).mp hxB
      rw [setIndC_eq_multisetIndC] at hxB
      obtain ⟨h12, h23⟩ := lmProj_of_eq hp hndvd hn_eq B'.val (x := x) (x' := x') rfl
      rw [mem_zeroSet_iff]
      exact (h12.trans h23).symm.trans hxB
    obtain ⟨c, hc⟩ := lmMinimal M' hM'_zero
    have hM'_eq : M' = c • (Finset.univ : Finset (Fin d → ZMod (p ^ k))).val := by
      ext x'
      have hcnt : (Finset.univ : Finset (Fin d → ZMod (p ^ k))).val.count x' = 1 :=
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x')
      rw [Multiset.count_nsmul, hcnt, mul_one, ← multisetInd_apply, hc]
    have hB'_card : B'.card = c * (p ^ k) ^ d := by
      have h1 : B'.card = M'.card := by simp [M']
      rw [h1, hM'_eq, Multiset.card_nsmul]
      simp [Finset.card_univ, ZMod.card, Fintype.card_fin]
    have hpow_eq : p * (c * (p ^ k) ^ d) = (p ^ k) ^ d * m ^ d := by
      calc p * (c * (p ^ k) ^ d)
          = p * B'.card := by rw [hB'_card]
        _ = n ^ d := hcard_mul
        _ = (p ^ k * m) ^ d := by rw [hn_eq]
        _ = (p ^ k) ^ d * m ^ d := mul_pow (p ^ k) m d
    have hpkd_pos : 0 < (p ^ k) ^ d := pow_pos (pow_pos hp.pos k) d
    have hpm_eq : p * c = m ^ d := by
      have h1 : (p ^ k) ^ d * (p * c) = (p ^ k) ^ d * m ^ d := by
        calc (p ^ k) ^ d * (p * c)
            = p * (c * (p ^ k) ^ d) := by ring
          _ = (p ^ k) ^ d * m ^ d := hpow_eq
      exact Nat.mul_left_cancel hpkd_pos h1
    have hp_dvd_md : p ∣ m ^ d := ⟨c, hpm_eq.symm⟩
    exact absurd (hp.dvd_of_dvd_pow hp_dvd_md) hndvd

end Papers.arxiv_2509_23752
