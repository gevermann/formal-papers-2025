module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Papers.arxiv_2512_24546.GroupZeta
public import Papers.arxiv_2512_24546.LiftingExponent
public import Papers.arxiv_2512_24546.Presentation
public import Papers.arxiv_2512_24546.SemidirectSubgroups

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kernel Cardinalities $|\ker(N_{i,j})|$ and Exponent Reduction for $G(p, m, n, k)$

This module formalizes Proposition 3.3, Definition 2.5, Fact 2.6, Corollary 2.8, Remark 3.4, and
the $p = 2$ exponent reduction (Equations (3.7)–(3.14)) of Nogata (`arXiv:2512.24546`).

## Main declarations

* `Papers.arxiv_2512_24546.card_kernelNormHom_ker_of_odd`: Proposition 3.3 for odd primes $p$,
  $|\ker(N_{i,j})| = p^{\min(m-i, j)}$.
* `Papers.arxiv_2512_24546.card_kernelNormHom_ker_of_two`: Proposition 3.3 for $p = 2$,
  $|\ker(N_{i,j})| = 2^{\min(m-i, j)}$ when $u_{i,j} \equiv 1 \pmod{2^{m-i}}$ and
  $2^{\min(m-i, v_2(u_{i,j} + 1) + j - 1)}$ otherwise.
* `Papers.arxiv_2512_24546.IsQuasiRegularMetacyclic` and
  `Papers.arxiv_2512_24546.isQuasiRegularMetacyclic_of_odd_prime`: Definition 2.5
  (`def:quasi-regular`) and Fact 2.6 (`fac:メタサイクル群の準正則性`), proving every finite
  metacyclic $p$-group for odd $p$ is quasi-regular.
* `Papers.arxiv_2512_24546.subgroupOrderCount_primePow_of_odd_prime`: Remark 3.4 formula for
  $a_{p^t}(M(p^m, p^n, u))$ when $p$ is odd.
* `Papers.arxiv_2512_24546.groupZeta_splitMetacyclic_eq_of_odd_prime`: Corollary 2.8
  (`cor:pge3-all-similar`) and Theorem 1.1(III)(1).
* `Papers.arxiv_2512_24546.twoExponentEij` and `Papers.arxiv_2512_24546.twoExponentEi`:
  exponents $E_{i,j}(k)$ and $E_i(k) = E_{i,n}(k)$ for $p = 2$ (Equations (3.8) and (3.11)).
* `Papers.arxiv_2512_24546.groupZeta_two_eq_iff_twoExponentEi_eq`: Equation (3.14),
  $\zeta_{G(2, m, n, k_1)} = \zeta_{G(2, m, n, k_2)} \iff \forall i < m,\ E_i(k_1) = E_i(k_2)$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Definition 2.5 & Fact 2.6
    (`\label{fac:メタサイクル群の準正則性}`, citing Mann 2010): `IsQuasiRegularMetacyclic`,
    `isQuasiRegularMetacyclic_of_odd_prime`.
  * Section 2, Fact 2.7 & Corollary 2.8: `subgroupOrderCount_primePow_berkovich_of_odd_prime`,
    `groupZeta_splitMetacyclic_eq_of_odd_prime`.
  * Section 3, Proposition 3.3:
    `card_kernelNormHom_ker_of_odd`, `card_kernelNormHom_ker_of_two`.
  * Section 3, Remark 3.4:
    `subgroupOrderCount_primePow_of_odd_prime`.
  * Section 3, Equations (3.7)–(3.14): `twoExponentEij`,
    `subgroupOrderCount_twoPow_eq_sum_twoExponentEij`, `twoExponentEij_eq_min_of_lt_n`,
    `twoExponentEi`, `twoExponentEi_eq`, `groupZeta_two_eq_iff_twoExponentEi_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Cyclic Kernel Order and Proposition 3.3 (`prop:KerNij-podd-2-case`) -/

/-- For any positive integer `N` and `s : ZMod N`, the multiplication-by-`s` kernel
`{ x : ZMod N | s * x = 0 }` has cardinality `Nat.gcd s.val N`. -/
theorem card_zmod_mul_ker_eq_gcd {N : ℕ} [NeZero N] (s : ZMod N) :
    Nat.card { x : ZMod N // s * x = 0 } = Nat.gcd s.val N := by
  have hN_pos : 0 < N := NeZero.pos N
  let g : ℕ := Nat.gcd s.val N
  let q : ℕ := N / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right s.val N
  have hg_dvd_s : g ∣ s.val := Nat.gcd_dvd_left s.val N
  have hgq : g * q = N := Nat.mul_div_cancel' hg_dvd_N
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN_pos hg_dvd_N) hg_pos
  have hcop : Nat.Coprime q (s.val / g) := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  let e : Fin g ≃ { x : ZMod N // s * x = 0 } :=
    { toFun := fun j ↦
        ⟨((j.1 * q : ℕ) : ZMod N), by
          rw [← ZMod.natCast_zmod_val s, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          have hs_eq : s.val = g * (s.val / g) := (Nat.mul_div_cancel' hg_dvd_s).symm
          refine ⟨(s.val / g) * j.1, ?_⟩
          calc s.val * (j.1 * q) = (g * (s.val / g)) * (j.1 * q) := by
                conv_lhs => rw [hs_eq]
            _ = (g * q) * ((s.val / g) * j.1) := by ring
            _ = N * ((s.val / g) * j.1) := by rw [hgq]⟩
      invFun := fun x ↦
        ⟨x.1.val / q, by
          have hlt : x.1.val < q * g := by
            rw [mul_comm, hgq]
            exact ZMod.val_lt x.1
          exact Nat.div_lt_of_lt_mul hlt⟩
      left_inv := fun j ↦ by
        ext
        have hlt : j.1 * q < N := by
          rw [← hgq]
          exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos]
      right_inv := fun x ↦ by
        apply Subtype.ext
        have hzero : s * x.1 = 0 := x.2
        have hzero' : (s.val : ZMod N) * (x.1.val : ZMod N) = 0 := by
          simpa [ZMod.natCast_zmod_val] using hzero
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hzero'
        have hdvd_prod : q ∣ (s.val / g) * x.1.val := by
          have h1 : g * q ∣ g * ((s.val / g) * x.1.val) := by
            have hs_eq : g * (s.val / g) = s.val := Nat.mul_div_cancel' hg_dvd_s
            rw [hgq, ← mul_assoc, hs_eq]
            exact hzero'
          exact Nat.dvd_of_mul_dvd_mul_left hg_pos h1
        have hq_dvd_x : q ∣ x.1.val := hcop.dvd_of_dvd_mul_left hdvd_prod
        have hmul_eq : x.1.val / q * q = x.1.val := Nat.div_mul_cancel hq_dvd_x
        dsimp only
        rw [hmul_eq, ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma extPadicVal_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    extPadicVal p ((p ^ j : ℕ) : ℤ) = (j : ℕ∞) := by
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ ?_
  · rw [← not_lt]
    intro hlt
    have hle : ((j + 1 : ℕ) : ℕ∞) ≤ extPadicVal p ((p ^ j : ℕ) : ℤ) :=
      Order.add_one_le_of_lt hlt
    have hdvd := (le_extPadicVal_iff_dvd (j + 1) ((p ^ j : ℕ) : ℤ)).mp hle
    norm_cast at hdvd
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos j)
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)) hdvd
  · rw [le_extPadicVal_iff_dvd]
    norm_cast

private lemma padicValNat_prime_pow_self {p : ℕ} (hp : p.Prime) (j : ℕ) :
    padicValNat p (p ^ j) = j := by
  set a := padicValNat p (p ^ j)
  set m := Nat.divMaxPow (p ^ j) p
  have hm_mul : m * p ^ a = p ^ j := Nat.divMaxPow_mul_pow_padicValNat p (p ^ j)
  have hndvd : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.one_lt (pow_ne_zero j hp.ne_zero)
  have hm_dvd : m ∣ p ^ j := ⟨p ^ a, hm_mul.symm⟩
  obtain ⟨k, _, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hm_dvd
  rw [hm_eq] at hm_mul hndvd
  have hk0 : k = 0 := by
    by_contra hk
    exact hndvd (dvd_pow_self p hk)
  subst hk0
  simp only [pow_zero, one_mul] at hm_mul
  exact (Nat.pow_right_injective hp.one_lt) hm_mul

/-- For a prime `p`, `r : ℕ`, and `S : ℤ`, `Nat.gcd S.natAbs (p ^ r)` equals
`p ^ (min (r : ℕ∞) (extPadicVal p S)).toNat`. -/
theorem gcd_natAbs_prime_pow_eq_pow_extPadicVal {p r : ℕ} (hp : p.Prime) (S : ℤ) :
    Nat.gcd S.natAbs (p ^ r) = p ^ (min (r : ℕ∞) (extPadicVal p S)).toNat := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hS : S = 0
  · subst hS
    simp
  · rw [extPadicVal_of_ne_zero p hS]
    have hmin_eq : min (r : ℕ∞) (padicValInt p S : ℕ∞) =
        ((min r (padicValInt p S) : ℕ) : ℕ∞) := by
      rcases le_total r (padicValInt p S) with hle | hle
      · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle]
      · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle]
    rw [hmin_eq, ENat.toNat_natCast]
    obtain ⟨k, hk_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right S.natAbs (p ^ r))
    have hk_eq : k = min r (padicValInt p S) := by
      refine le_antisymm (le_min hk_le ?_) ?_
      · have hpk_dvd_S : p ^ k ∣ S.natAbs := hgcd_eq ▸ Nat.gcd_dvd_left S.natAbs (p ^ r)
        have hpk_dvd_Z : (p : ℤ) ^ k ∣ S := Int.ofNat_dvd_left.mpr hpk_dvd_S
        have hle_ext := (le_extPadicVal_iff_dvd k S).mpr hpk_dvd_Z
        rw [extPadicVal_of_ne_zero p hS, Nat.cast_le] at hle_ext
        exact hle_ext
      · have hm_le_r : min r (padicValInt p S) ≤ r := Nat.min_le_left _ _
        have hm_le_v : ((min r (padicValInt p S) : ℕ) : ℕ∞) ≤ extPadicVal p S := by
          rw [extPadicVal_of_ne_zero p hS, Nat.cast_le]
          exact Nat.min_le_right _ _
        have hpm_dvd_S : p ^ min r (padicValInt p S) ∣ S.natAbs :=
          Int.ofNat_dvd_left.mp ((le_extPadicVal_iff_dvd _ S).mp hm_le_v)
        have hpm_dvd_pr : p ^ min r (padicValInt p S) ∣ p ^ r := pow_dvd_pow p hm_le_r
        have hpm_dvd_gcd : p ^ min r (padicValInt p S) ∣ p ^ k :=
          hgcd_eq ▸ Nat.dvd_gcd hpm_dvd_S hpm_dvd_pr
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpm_dvd_gcd
    rw [hgcd_eq, hk_eq]

/-- **Equation (3.7) (`KerNijeqgene`)**: for any integer `S : ℤ` lifting
`kernelNormSum p m n i j hi u` modulo `p ^ (m - i)`,
`|\ker(N_{i,j})| = p^{\min(m - i, v_p(S))}`. -/
theorem card_kernelNormHom_ker_eq_pow_extPadicVal {p m n i j : ℕ} (hp : p.Prime)
    (hi : i ≤ m) (u : (ZMod (p ^ m))ˣ) {S : ℤ}
    (hS : (S : ZMod (p ^ (m - i))) = kernelNormSum p m n i j hi u) :
    Nat.card (kernelNormHom p m n i j hi u).ker =
      p ^ (min ((m - i : ℕ) : ℕ∞) (extPadicVal p S)).toNat := by
  have : NeZero (p ^ (m - i)) := ⟨pow_ne_zero (m - i) hp.ne_zero⟩
  let Sij := kernelNormSum p m n i j hi u
  have hker_eq : Nat.card (kernelNormHom p m n i j hi u).ker =
      Nat.card { x : ZMod (p ^ (m - i)) // Sij * x = 0 } := rfl
  rw [hker_eq, card_zmod_mul_ker_eq_gcd]
  have hdvd_diff : (p ^ (m - i) : ℕ) ∣ Int.natAbs (S - (Sij.val : ℤ)) := by
    rw [← Int.ofNat_dvd_left]
    have hmod : (S : ZMod (p ^ (m - i))) = ((Sij.val : ℤ) : ZMod (p ^ (m - i))) := by
      rw [hS, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (ZMod.intCast_eq_intCast_iff S (Sij.val : ℤ) (p ^ (m - i))).mp hmod |>.symm.dvd
  have hgcd_eq : Nat.gcd Sij.val (p ^ (m - i)) = Nat.gcd S.natAbs (p ^ (m - i)) := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hg_dvd_val : (Nat.gcd Sij.val (p ^ (m - i)) : ℤ) ∣ (Sij.val : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hg_dvd_pr : (Nat.gcd Sij.val (p ^ (m - i)) : ℤ) ∣ ((p ^ (m - i) : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hg_dvd_S : (Nat.gcd Sij.val (p ^ (m - i)) : ℤ) ∣ S := by
        have h1 := dvd_add (dvd_trans hg_dvd_pr (Int.ofNat_dvd_left.mpr hdvd_diff)) hg_dvd_val
        rwa [sub_add_cancel] at h1
      exact Int.ofNat_dvd_left.mp hg_dvd_S
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hg_dvd_S : (Nat.gcd S.natAbs (p ^ (m - i)) : ℤ) ∣ S :=
        Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have hg_dvd_pr : (Nat.gcd S.natAbs (p ^ (m - i)) : ℤ) ∣ ((p ^ (m - i) : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hg_dvd_val : (Nat.gcd S.natAbs (p ^ (m - i)) : ℤ) ∣ (Sij.val : ℤ) := by
        have h1 := dvd_sub hg_dvd_S (dvd_trans hg_dvd_pr (Int.ofNat_dvd_left.mpr hdvd_diff))
        rwa [sub_sub_cancel] at h1
      exact Int.ofNat_dvd.mp hg_dvd_val
  rw [hgcd_eq, gcd_natAbs_prime_pow_eq_pow_extPadicVal hp S]

private lemma zmod_unit_modEq_one_of_prime_pow_eq_one {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) :
    ((u : ZMod (p ^ m)).val : ℤ) ≡ 1 [ZMOD p] := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
  have hu_pow_val : ((u : ZMod (p ^ m)) ^ (p ^ n)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hf_pow : (f (u : ZMod (p ^ m))) ^ (p ^ n) = 1 := by
    rw [← map_pow, hu_pow_val, map_one]
  have hunit_p : IsUnit (f (u : ZMod (p ^ m))) := by
    refine isUnit_iff_exists_inv.mpr ⟨(f (u : ZMod (p ^ m))) ^ (p ^ n - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos), hf_pow]
  obtain ⟨up, hup⟩ := hunit_p
  have hup_pow : up ^ (p ^ n) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hup, Units.val_one, hf_pow]
  have hup_tot : up ^ (p - 1) = 1 := by
    simpa [Nat.totient_prime hp] using ZMod.pow_totient up
  have hcop : Nat.Coprime (p ^ n) (p - 1) := by
    have hp_sub_cop : Nat.Coprime (p - 1) p := by
      have h1 : Nat.Coprime (p - 1) ((p - 1) + 1) := Nat.coprime_self_add_right.mpr (by simp)
      rwa [Nat.sub_add_cancel hp.one_lt.le] at h1
    exact hp_sub_cop.symm.pow_left n
  have hup_one : up = 1 := by
    have h1 : up ^ Nat.gcd (p ^ n) (p - 1) = 1 := by
      rw [pow_gcd_eq_one]
      exact ⟨hup_pow, hup_tot⟩
    rwa [hcop.gcd_eq_one, pow_one] at h1
  have hf_one : f (u : ZMod (p ^ m)) = 1 := by
    rw [← hup, hup_one, Units.val_one]
  have hf_val : ((u : ZMod (p ^ m)).val : ZMod p) = (1 : ℕ) := by
    have h1 := congrArg id hf_one
    dsimp only [f] at h1
    rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ m)), map_natCast] at h1
    simpa using h1
  exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ p).mp hf_val)

/-- **Proposition 3.3 (odd prime case)** (`arXiv:2512.24546`, Section 3,
`prop:KerNij-podd-2-case`): for an odd prime $p$, $0 \le i \le m$, $0 \le j \le n$, and
$u \in (\mathbb{Z}/p^m\mathbb{Z})^\times$ with $u^{p^n} = 1$,
$$|\ker(N_{i,j})| = p^{\min\{m - i,\, j\}}.$$ -/
theorem card_kernelNormHom_ker_of_odd {p m n i j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : i ≤ m) {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) :
    Nat.card (kernelNormHom p m n i j hi u).ker = p ^ min (m - i) j := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m - i)) := ⟨pow_ne_zero (m - i) hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hr0 : m - i = 0
  · simp only [hr0]
    have : Subsingleton (ZMod (p ^ (m - i))) := by
      rw [hr0, pow_zero]
      infer_instance
    exact Nat.card_unique
  · have hm : 1 ≤ m := by omega
    let uij := kernelMultiplier p m n i j hi u
    let u0 : ℤ := (uij.val : ℤ)
    let S : ℤ := ∑ ν ∈ Finset.range (p ^ j), u0 ^ ν
    have hS_cast : (S : ZMod (p ^ (m - i))) = kernelNormSum p m n i j hi u := by
      rw [kernelNormSum_def]
      dsimp only [S, u0, uij]
      push_cast
      simp
    rw [card_kernelNormHom_ker_eq_pow_extPadicVal hp hi u hS_cast]
    have hu_mod_p : ((u : ZMod (p ^ m)).val : ℤ) ≡ 1 [ZMOD p] :=
      zmod_unit_modEq_one_of_prime_pow_eq_one hp hm hu
    have hu0_mod_p : u0 ≡ 1 [ZMOD p] := by
      have hp_dvd_pr : p ∣ p ^ (m - i) := dvd_pow_self p hr0
      have hcast_eq : (uij : ZMod (p ^ (m - i))) =
          ((u : ZMod (p ^ m)).val : ZMod (p ^ (m - i))) ^ (p ^ (n - j)) := by
        dsimp only [uij]
        rw [kernelMultiplier_def, Units.val_pow_eq_pow_val, map_pow]
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ m)), map_natCast]
      have hmod_pr :
          u0 ≡ ((u : ZMod (p ^ m)).val : ℤ) ^ (p ^ (n - j)) [ZMOD (p ^ (m - i) : ℕ)] := by
        refine Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
        rw [ZMod.natCast_zmod_val, Nat.cast_pow, hcast_eq]
      have hmod_p1 : u0 ≡ ((u : ZMod (p ^ m)).val : ℤ) ^ (p ^ (n - j)) [ZMOD p] :=
        hmod_pr.of_dvd (Int.ofNat_dvd.mpr hp_dvd_pr)
      exact hmod_p1.trans (by simpa using hu_mod_p.pow (p ^ (n - j)))
    have hp_dvd_u0_sub : (p : ℤ) ∣ u0 - 1 := Int.modEq_iff_dvd.mp hu0_mod_p.symm
    have hp_ndvd_u0 : ¬ (p : ℤ) ∣ u0 := by
      intro hdvd
      have h1 : (p : ℤ) ∣ 1 := by
        have hsub := dvd_sub hdvd hp_dvd_u0_sub
        rwa [sub_sub_cancel] at hsub
      exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
    have hS_val : extPadicVal p S = (j : ℕ∞) := by
      by_cases hu0_one : u0 = 1
      · have hS_eq : S = (p ^ j : ℕ) := by
          dsimp only [S]
          simp [hu0_one]
        rw [hS_eq, extPadicVal_prime_pow hp j]
      · have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
        have hgeom : (u0 - 1) * S = u0 ^ (p ^ j) - 1 := by
          dsimp only [S]
          rw [mul_comm]
          exact geom_sum_mul u0 (p ^ j)
        have h1 : extPadicVal p (u0 ^ (p ^ j) - 1) =
            extPadicVal p (u0 - 1) + (j : ℕ∞) := by
          have hlte := extPadicVal_pow_sub_pow_of_odd hp hp2 (y := 1)
            hp_dvd_u0_sub hp_ndvd_u0 hpj_pos
          rw [one_pow, padicValNat_prime_pow_self hp j] at hlte
          exact hlte
        have hu0_ne_zero : u0 ≠ 0 := fun h0 ↦ hp_ndvd_u0 (h0 ▸ dvd_zero _)
        have hu0_gt_one : 1 < u0 := by
          dsimp only [u0] at hu0_one hu0_ne_zero ⊢
          have h0 : (0 : ℤ) ≤ (uij.val : ℤ) := Int.natCast_nonneg _
          omega
        have hS_pos : 0 < S := by
          dsimp only [S]
          refine Finset.sum_pos (fun ν _ ↦ pow_pos (by omega) ν) ?_
          exact ⟨0, Finset.mem_range.mpr hpj_pos⟩
        have h2 : extPadicVal p (u0 ^ (p ^ j) - 1) =
            extPadicVal p (u0 - 1) + extPadicVal p S := by
          rw [← hgeom]
          exact extPadicVal_mul (sub_ne_zero.mpr hu0_one) hS_pos.ne'
        rw [h1] at h2
        have hfin : extPadicVal p (u0 - 1) ≠ ⊤ := by
          rw [ne_eq, extPadicVal_eq_top_iff]
          exact sub_ne_zero.mpr hu0_one
        lift extPadicVal p (u0 - 1) to ℕ using hfin with a
        cases hS_cases : extPadicVal p S with
        | top =>
          rw [hS_cases, add_top] at h2
          exact absurd h2 (ENat.natCast_ne_top _)
        | coe b =>
          rw [hS_cases] at h2
          norm_cast at h2 ⊢
          omega
    rw [hS_val]
    rcases le_total (m - i) j with hle | hle
    · rw [min_eq_left (Nat.cast_le.mpr hle), ENat.toNat_natCast, min_eq_left hle]
    · rw [min_eq_right (Nat.cast_le.mpr hle), ENat.toNat_natCast, min_eq_right hle]

/-- **Proposition 3.3 ($p = 2$ case)** (`arXiv:2512.24546`, Section 3, `prop:KerNij-podd-2-case`):
for $p = 2$, $0 \le i \le m$, $0 \le j \le n$, and $u \in (\mathbb{Z}/2^m\mathbb{Z})^\times$
with $u^{2^n} = 1$, letting $u_{i,j} \in \{0, \dots, 2^{m-i} - 1\}$ represent the induced action
element,
$$|\ker(N_{i,j})| = \begin{cases}
  2^{\min\{m - i,\, j\}} & \text{if } u_{i,j} \equiv 1 \pmod{2^{m-i}},\\
  2^{\min\{m - i,\, v_2(u_{i,j} + 1) + j - 1\}} & \text{if } u_{i,j} \not\equiv 1 \pmod{2^{m-i}}.
\end{cases}$$ -/
theorem card_kernelNormHom_ker_of_two {m n i j : ℕ} (hi : i ≤ m) (hj : j ≤ n)
    {u : (ZMod (2 ^ m))ˣ} (hu : u ^ (2 ^ n) = 1) :
    let uij : ℕ := (kernelMultiplier 2 m n i j hi u).val
    Nat.card (kernelNormHom 2 m n i j hi u).ker =
      if uij ≡ 1 [MOD 2 ^ (m - i)] then
        2 ^ min (m - i) j
      else
        2 ^ min (m - i) (padicValInt 2 ((uij : ℤ) + 1) + j - 1) := by
  intro uij
  have hp : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (2 ^ (m - i)) := ⟨pow_ne_zero (m - i) hp.ne_zero⟩
  by_cases hr0 : m - i = 0
  · simp only [hr0, pow_zero, Nat.ModEq, Nat.mod_one, ↓reduceIte]
    have : Subsingleton (ZMod (2 ^ (m - i))) := by
      rw [hr0, pow_zero]
      infer_instance
    exact Nat.card_unique
  · have hm : 1 ≤ m := by omega
    let u0 : ℤ := (uij : ℤ)
    let S : ℤ := ∑ ν ∈ Finset.range (2 ^ j), u0 ^ ν
    have hS_cast : (S : ZMod (2 ^ (m - i))) = kernelNormSum 2 m n i j hi u := by
      rw [kernelNormSum_def]
      dsimp only [S, u0, uij]
      push_cast
      simp
    rw [card_kernelNormHom_ker_eq_pow_extPadicVal hp hi u hS_cast]
    have hu_mod_2 : ((u : ZMod (2 ^ m)).val : ℤ) ≡ 1 [ZMOD 2] :=
      zmod_unit_modEq_one_of_prime_pow_eq_one hp hm hu
    have hu0_mod_2 : u0 ≡ 1 [ZMOD 2] := by
      have h2_dvd_pr : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 hr0
      have hcast_eq : (kernelMultiplier 2 m n i j hi u : ZMod (2 ^ (m - i))) =
          ((u : ZMod (2 ^ m)).val : ZMod (2 ^ (m - i))) ^ (2 ^ (n - j)) := by
        rw [kernelMultiplier_def, Units.val_pow_eq_pow_val, map_pow]
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ m)), map_natCast]
      have hmod_pr :
          u0 ≡ ((u : ZMod (2 ^ m)).val : ℤ) ^ (2 ^ (n - j)) [ZMOD (2 ^ (m - i) : ℕ)] := by
        refine Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
        dsimp only [u0, uij]
        rw [ZMod.natCast_zmod_val, Nat.cast_pow, hcast_eq]
      have hmod_2 : u0 ≡ ((u : ZMod (2 ^ m)).val : ℤ) ^ (2 ^ (n - j)) [ZMOD 2] :=
        hmod_pr.of_dvd (Int.ofNat_dvd.mpr h2_dvd_pr)
      exact hmod_2.trans (by simpa using hu_mod_2.pow (2 ^ (n - j)))
    have hu0_odd : Odd u0 := Int.odd_iff.mpr (by
      have h := Int.ModEq.eq hu0_mod_2
      omega)
    have hlt_pr : uij < 2 ^ (m - i) := ZMod.val_lt _
    have h1_lt_pr : 1 < 2 ^ (m - i) := Nat.one_lt_pow hr0 (by decide)
    have : Fact (1 < 2 ^ (m - i)) := ⟨h1_lt_pr⟩
    by_cases hmod1 : uij ≡ 1 [MOD 2 ^ (m - i)]
    · simp only [hmod1, ↓reduceIte]
      have huij_one : uij = 1 := by
        have h : uij % 2 ^ (m - i) = 1 % 2 ^ (m - i) := hmod1
        rw [Nat.mod_eq_of_lt hlt_pr, Nat.mod_eq_of_lt h1_lt_pr] at h
        exact h
      have hu0_one : u0 = 1 := by
        dsimp only [u0]; exact_mod_cast huij_one
      have hS_eq : S = (2 ^ j : ℕ) := by
        dsimp only [S]; simp [hu0_one]
      have hS_val : extPadicVal 2 S = (j : ℕ∞) := by
        rw [hS_eq, extPadicVal_prime_pow hp j]
      rw [hS_val]
      rcases le_total (m - i) j with hle | hle
      · rw [min_eq_left (Nat.cast_le.mpr hle), ENat.toNat_natCast, min_eq_left hle]
      · rw [min_eq_right (Nat.cast_le.mpr hle), ENat.toNat_natCast, min_eq_right hle]
    · simp only [hmod1, ↓reduceIte]
      have huij_ne_one : uij ≠ 1 := fun h ↦ hmod1 (h ▸ Nat.ModEq.refl uij)
      have hu0_ne_one : u0 ≠ 1 := by
        dsimp only [u0]; exact_mod_cast huij_ne_one
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have hj_eq : j = 0 := by omega
        subst hj_eq
        have huij_val_one : kernelMultiplier 2 m n i 0 hi u = 1 := by
          rw [kernelMultiplier_def, Nat.sub_zero, hu, Units.val_one, map_one]
        have huij_one' : uij = 1 := by
          dsimp only [uij]; rw [huij_val_one, ZMod.val_one]
        exact huij_ne_one huij_one'
      have h2j_even : Even (2 ^ j : ℕ) := (even_two).pow_of_ne_zero (by omega)
      have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have hgeom : (u0 - 1) * S = u0 ^ (2 ^ j) - 1 := by
        dsimp only [S]
        rw [mul_comm]
        exact geom_sum_mul u0 (2 ^ j)
      have hlte := extPadicVal_two_pow_sub_pow_of_even_exp hu0_odd (by decide : Odd (1 : ℤ))
        h2j_pos h2j_even
      rw [one_pow, padicValNat_prime_pow_self hp j] at hlte
      have hu0_ne_zero : u0 ≠ 0 := by
        rintro h0
        rw [h0] at hu0_odd
        exact (by decide : ¬ Odd (0 : ℤ)) hu0_odd
      have hu0_pos : 0 < u0 := by
        dsimp only [u0] at hu0_ne_zero ⊢
        have h0 : (0 : ℤ) ≤ (uij : ℤ) := Int.natCast_nonneg _
        omega
      have hu0_add_pos : 0 < u0 + 1 := by omega
      have hS_pos : 0 < S := by
        dsimp only [S]
        refine Finset.sum_pos (fun ν _ ↦ pow_pos hu0_pos ν) ?_
        exact ⟨0, Finset.mem_range.mpr h2j_pos⟩
      have h2 : extPadicVal 2 (u0 ^ (2 ^ j) - 1) =
          extPadicVal 2 (u0 - 1) + extPadicVal 2 S := by
        rw [← hgeom]
        exact extPadicVal_mul (sub_ne_zero.mpr hu0_ne_one) hS_pos.ne'
      rw [hlte, extPadicVal_of_ne_zero 2 hu0_add_pos.ne'] at h2
      have hfin : extPadicVal 2 (u0 - 1) ≠ ⊤ := by
        rw [ne_eq, extPadicVal_eq_top_iff]
        exact sub_ne_zero.mpr hu0_ne_one
      have hS_val : extPadicVal 2 S = ((padicValInt 2 (u0 + 1) + j - 1 : ℕ) : ℕ∞) := by
        have h2' : extPadicVal 2 (u0 - 1) +
            ((padicValInt 2 (u0 + 1) + (j - 1) : ℕ) : ℕ∞) =
            extPadicVal 2 (u0 - 1) + extPadicVal 2 S := by
          rw [Nat.cast_add, ← add_assoc]
          exact h2
        lift extPadicVal 2 (u0 - 1) to ℕ using hfin with a
        cases hS_cases : extPadicVal 2 S with
        | top =>
          rw [hS_cases, add_top] at h2'
          exact absurd h2' (ENat.natCast_ne_top _)
        | coe b =>
          rw [hS_cases] at h2'
          norm_cast at h2' ⊢
          omega
      rw [hS_val]
      rcases le_total (m - i) (padicValInt 2 (u0 + 1) + j - 1) with hle | hle
      · rw [min_eq_left (Nat.cast_le.mpr hle), ENat.toNat_natCast, min_eq_left hle]
      · rw [min_eq_right (Nat.cast_le.mpr hle), ENat.toNat_natCast, min_eq_right hle]

/-! ### 2. Quasi-Regularity (Definition 2.5), Odd-Prime Subgroup Count & Corollary 2.8 -/

/-- **Definition 2.5** (`arXiv:2512.24546`, Section 2, `def:quasi-regular`): a finite metacyclic
$p$-group $G$ is *quasi-regular* if:
* **(QR1)**: when $p = 2$, $G$ has no non-abelian section of order $8$;
* **(QR2)**: for every section $H/N$ of $G$, the set of $p$-th powers $\{x^p \mid x \in H/N\}$
  coincides with the agemo subgroup $\mho_1(H/N)$. -/
def IsQuasiRegularMetacyclic (p : ℕ) (G : Type*) [Group G] : Prop :=
  (p = 2 → ∀ (H : Subgroup G) (N : Subgroup H) [N.Normal],
    Nat.card (H ⧸ N) = 8 → IsMulCommutative (H ⧸ N)) ∧
  ∀ (H : Subgroup G) (N : Subgroup H) [N.Normal],
    Set.range (fun x : H ⧸ N ↦ x ^ p) = SetLike.coe (Subgroup.agemo p 1 (⊤ : Subgroup (H ⧸ N)))

private lemma one_add_pow_of_sq_eq_zero_kern {R : Type*} [CommRing R] {x : R}
    (hx : x ^ 2 = 0) (j : ℕ) : (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx, mul_zero, add_zero]

private lemma odd_prime_pow_sum_mod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {k : ℕ} (hk : k ≡ 1 [MOD p]) (y : ℕ) :
    (∑ j ∈ Finset.range p, (k ^ y) ^ j) ≡ p [MOD p ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_zmod : (k : ZMod p) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff k 1 p).mpr hk
  have hky_mod : k ^ y ≡ 1 [MOD p] := by
    refine (ZMod.natCast_eq_natCast_iff (k ^ y) 1 p).mp ?_
    rw [Nat.cast_pow, hk_zmod, one_pow, Nat.cast_one]
  have hky_pos : 1 ≤ k ^ y := by
    have hmod : (k ^ y) % p = 1 := by
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
      exact Eq.trans hky_mod h1
    by_contra h0
    have hzero : k ^ y = 0 := by omega
    rw [hzero, Nat.zero_mod] at hmod
    exact one_ne_zero hmod.symm
  have hp_dvd : p ∣ k ^ y - 1 := (Nat.modEq_iff_dvd' hky_pos).mp hky_mod.symm
  obtain ⟨c, hc⟩ := hp_dvd
  have hky_eq : k ^ y = 1 + p * c := by omega
  have hsq : ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) ^ 2 = 0 := by
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    calc ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) ^ 2
        = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) ^ 2 := by push_cast; ring
      _ = 0 := by rw [h0, zero_mul]
  have hp_dvd_sum : p ∣ ∑ j ∈ Finset.range p, j := by
    have hsum2 := Finset.sum_range_id_mul_two p
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h2_dvd : 2 ∣ p - 1 := by omega
    obtain ⟨t, ht⟩ := h2_dvd
    rw [ht, show p * (2 * t) = (p * t) * 2 by ring] at hsum2
    exact ⟨t, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hsum2⟩
  obtain ⟨q, hq⟩ := hp_dvd_sum
  refine (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mp ?_
  rw [Nat.cast_sum]
  have hterm : ∀ j : ℕ, (((k ^ y) ^ j : ℕ) : ZMod (p ^ 2)) =
      1 + (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) := by
    intro j
    rw [Nat.cast_pow, hky_eq]
    push_cast
    exact one_add_pow_of_sq_eq_zero_kern hsq j
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul, ← Nat.cast_sum, hq, Nat.cast_mul]
  have hp2_zero : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
  calc (p : ZMod (p ^ 2)) + ((p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2))) *
          ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)))
      = (p : ZMod (p ^ 2)) + ((p ^ 2 : ℕ) : ZMod (p ^ 2)) *
          ((q : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) := by push_cast; ring
    _ = (p : ZMod (p ^ 2)) := by rw [hp2_zero, zero_mul, add_zero]

private lemma pow_eq_pow_of_modEq_kern {G : Type*} [Group G] {g : G} {M : ℕ}
    (hg : g ^ M = 1) {a b : ℕ} (h : a ≡ b [MOD M]) : g ^ a = g ^ b := by
  have hmod : ∀ n : ℕ, g ^ n = g ^ (n % M) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, hg, one_pow, one_mul]
  rw [hmod a, hmod b, h]

private lemma metacyclic_conj_pow_kern {G : Type*} [Group G] {a b : G} {k : ℕ}
    (hconj : b * a * b⁻¹ = a ^ k) (t : ℕ) :
    b ^ t * a * (b ^ t)⁻¹ = a ^ (k ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc b ^ (t + 1) * a * (b ^ (t + 1))⁻¹
        = b * (b ^ t * a * (b ^ t)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = b * (a ^ (k ^ t)) * b⁻¹ := by rw [ih]
      _ = (b * a * b⁻¹) ^ (k ^ t) := conj_pow.symm
      _ = (a ^ k) ^ (k ^ t) := by rw [hconj]
      _ = a ^ (k ^ (t + 1)) := by rw [← pow_mul, pow_succ']

private lemma metacyclic_pow_mul_formula {G : Type*} [Group G] {a b : G} {k : ℕ}
    (hconj : b * a * b⁻¹ = a ^ k) (t x y : ℕ) :
    (a ^ x * b ^ y) ^ t =
      a ^ (x * ∑ j ∈ Finset.range t, (k ^ y) ^ j) * b ^ (t * y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih]
    have hcomm : b ^ (t * y) * a ^ x = a ^ (k ^ (t * y) * x) * b ^ (t * y) := by
      have hc := congrArg (· ^ x) (metacyclic_conj_pow_kern hconj (t * y))
      rw [conj_pow, ← pow_mul] at hc
      calc b ^ (t * y) * a ^ x = (b ^ (t * y) * a ^ x * (b ^ (t * y))⁻¹) * b ^ (t * y) := by
            group
        _ = a ^ (k ^ (t * y) * x) * b ^ (t * y) := by rw [hc]
    calc a ^ (x * ∑ j ∈ Finset.range t, (k ^ y) ^ j) * b ^ (t * y) * (a ^ x * b ^ y)
        = a ^ (x * ∑ j ∈ Finset.range t, (k ^ y) ^ j) * (b ^ (t * y) * a ^ x) * b ^ y := by
            group
      _ = a ^ (x * ∑ j ∈ Finset.range t, (k ^ y) ^ j) *
            (a ^ (k ^ (t * y) * x) * b ^ (t * y)) * b ^ y := by rw [hcomm]
      _ = a ^ (x * ∑ j ∈ Finset.range t, (k ^ y) ^ j + x * (k ^ y) ^ t) *
            (b ^ (t * y) * b ^ y) := by
          rw [pow_mul, mul_comm (x : ℕ) ((k ^ y) ^ t), mul_assoc, ← pow_add]
          group
      _ = a ^ (x * ∑ j ∈ Finset.range (t + 1), (k ^ y) ^ j) * b ^ ((t + 1) * y) := by
          rw [Finset.sum_range_succ, mul_add, ← pow_add, add_mul, one_mul]

private lemma exists_pow_eq_pow_mul_pow_of_isMetacyclic_of_odd_prime {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {Q : Type*} [Group Q] [Group.IsMetacyclic Q]
    (hQ : IsPGroup p Q) (x y : Q) : ∃ z : Q, z ^ p = x ^ p * y ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK_norm, hK_cyc, hQK_cyc⟩ := (Group.isMetacyclic_iff (G := Q)).mp inferInstance
  obtain ⟨a₀, ha₀⟩ := @IsCyclic.exists_generator K _ hK_cyc
  let a : Q := a₀.1
  obtain ⟨q₀, hq₀⟩ := @IsCyclic.exists_generator (Q ⧸ K) _ hQK_cyc
  obtain ⟨b, hb_mk⟩ := QuotientGroup.mk_surjective q₀
  obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp hQ a
  obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.mp hQ b
  have ha_pow : a ^ (p ^ m) = 1 := hm ▸ pow_orderOf_eq_one a
  have hb_pow : b ^ (p ^ n) = 1 := hn ▸ pow_orderOf_eq_one b
  have hdecomp : ∀ g : Q, ∃ x₀ y₀ : ℕ, g = a ^ x₀ * b ^ y₀ := by
    intro g
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk g))
    let y₀ : ℕ := s.natMod (p ^ n)
    have hqb : (QuotientGroup.mk b : Q ⧸ K) ^ (p ^ n) = 1 := by
      rw [← QuotientGroup.mk_pow, hb_pow, QuotientGroup.mk_one]
    have hq_eq : (q₀ ^ s : Q ⧸ K) = QuotientGroup.mk (b ^ y₀) := by
      rw [← hb_mk, QuotientGroup.mk_pow]
      conv_lhs =>
        rw [← Int.emod_add_mul_ediv s (p ^ n : ℕ), zpow_add, zpow_mul, zpow_natCast, hqb,
          one_zpow, mul_one]
      have hnn : 0 ≤ s % (p ^ n : ℕ) :=
        Int.emod_nonneg s (Int.natCast_ne_zero.mpr (pow_ne_zero n hp.ne_zero))
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      rfl
    have hmemK : g * (b ^ y₀)⁻¹ ∈ K := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hs, ← hq_eq,
        mul_inv_cancel]
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (ha₀ ⟨g * (b ^ y₀)⁻¹, hmemK⟩)
    have hr' : a ^ r = g * (b ^ y₀)⁻¹ := congrArg Subtype.val hr
    let x₀ : ℕ := r.natMod (p ^ m)
    have ha_eq : a ^ r = a ^ x₀ := by
      conv_lhs =>
        rw [← Int.emod_add_mul_ediv r (p ^ m : ℕ), zpow_add, zpow_mul, zpow_natCast, ha_pow,
          one_zpow, mul_one]
      have hnn : 0 ≤ r % (p ^ m : ℕ) :=
        Int.emod_nonneg r (Int.natCast_ne_zero.mpr (pow_ne_zero m hp.ne_zero))
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      rfl
    exact ⟨x₀, y₀, by rw [← ha_eq, hr', inv_mul_cancel_right]⟩
  obtain ⟨r₀, hr₀⟩ :=
    Subgroup.mem_zpowers_iff.mp (ha₀ ⟨b * a * b⁻¹, hK_norm.conj_mem a a₀.2 b⟩)
  have hr₀' : a ^ r₀ = b * a * b⁻¹ := congrArg Subtype.val hr₀
  let k₀ : ℕ := r₀.natMod (p ^ m)
  have hk₀_eq : b * a * b⁻¹ = a ^ k₀ := by
    rw [← hr₀']
    conv_lhs =>
      rw [← Int.emod_add_mul_ediv r₀ (p ^ m : ℕ), zpow_add, zpow_mul, zpow_natCast, ha_pow,
        one_zpow, mul_one]
    have hnn : 0 ≤ r₀ % (p ^ m : ℕ) :=
      Int.emod_nonneg r₀ (Int.natCast_ne_zero.mpr (pow_ne_zero m hp.ne_zero))
    rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    rfl
  let k : ℕ := if m = 0 then 1 else k₀
  have hconj : b * a * b⁻¹ = a ^ k := by
    by_cases hm0 : m = 0
    · simp only [k, hm0, ↓reduceIte, pow_one]
      have ha1 : a = 1 := by simpa [hm0] using ha_pow
      simp [ha1]
    · simp only [k, hm0, ↓reduceIte]
      exact hk₀_eq
  have hk_mod : k ≡ 1 [MOD p] := by
    by_cases hm0 : m = 0
    · simp [k, hm0, Nat.ModEq.refl]
    · have hconj_bn := metacyclic_conj_pow_kern hconj (p ^ n)
      rw [hb_pow, one_mul, inv_one, mul_one] at hconj_bn
      have hmod_pm : k ^ (p ^ n) ≡ 1 [MOD p ^ m] := by
        rw [← hm]
        exact pow_eq_pow_iff_modEq.mp (by rw [pow_one]; exact hconj_bn.symm)
      have hmod_p : k ^ (p ^ n) ≡ 1 [MOD p] :=
        hmod_pm.of_dvd (dvd_pow_self p hm0)
      refine (ZMod.natCast_eq_natCast_iff k 1 p).mp ?_
      have h1 : ((k : ZMod p) ^ (p ^ n)) = 1 := by
        rw [← Nat.cast_pow]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_p
      rw [ZMod.pow_card_pow (k : ZMod p) (n := n)] at h1
      simpa using h1
  let S : ℕ → ℕ := fun t ↦ ∑ j ∈ Finset.range p, (k ^ t) ^ j
  have hS_mod : ∀ t : ℕ, S t ≡ p [MOD p ^ 2] := fun t ↦
    odd_prime_pow_sum_mod_sq hp hp2 hk_mod t
  have hS_dvd : ∀ t : ℕ, p ∣ S t := fun t ↦ by
    have h := (hS_mod t).of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h)
  let u : ℕ → ℕ := fun t ↦ S t / p
  have hS_eq : ∀ t : ℕ, S t = p * u t := fun t ↦ (Nat.mul_div_cancel' (hS_dvd t)).symm
  have hu_mod : ∀ t : ℕ, u t ≡ 1 [MOD p] := fun t ↦ by
    have h := hS_mod t
    rw [hS_eq t, pow_two] at h
    have h' : p * u t ≡ p * 1 [MOD p * p] := by simpa [mul_one] using h
    exact Nat.ModEq.mul_left_cancel' hp.ne_zero h'
  have hu_cop : ∀ t : ℕ, Nat.Coprime (u t) (p ^ m) := fun t ↦ by
    refine Nat.Coprime.pow_right m ?_
    refine Nat.coprime_of_dvd fun q hq hqu hqp ↦ ?_
    have hmod1 : u t % p = 1 := by
      have := hu_mod t
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
    have hq1 : q ∣ 1 := by
      rw [← hmod1, Nat.mod_def]
      exact Nat.dvd_sub hqu (dvd_mul_of_dvd_left hqp _)
    exact hq.not_dvd_one hq1
  obtain ⟨x₁, y₁, rfl⟩ := hdecomp x
  obtain ⟨x₂, y₂, rfl⟩ := hdecomp y
  let R : ℕ := x₁ * u y₁ + k ^ (p * y₁) * x₂ * u y₂
  let A : ℤ := Nat.gcdA (u (y₁ + y₂)) (p ^ m)
  let z₀ : ℕ := (A * (R : ℤ)).natMod (p ^ m)
  have hcong : z₀ * u (y₁ + y₂) ≡ R [MOD p ^ m] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ (p ^ m)).mp ?_
    have hz₀_cast : (z₀ : ZMod (p ^ m)) = (A : ZMod (p ^ m)) * (R : ZMod (p ^ m)) := by
      have hnn : 0 ≤ (A * (R : ℤ)) % (p ^ m : ℕ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (pow_ne_zero m hp.ne_zero))
      have h1 : ((z₀ : ℕ) : ℤ) = (A * (R : ℤ)) % (p ^ m : ℕ) := Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast z₀, h1, ZMod.intCast_mod]
      push_cast
      rfl
    have hbez : (A : ZMod (p ^ m)) * (u (y₁ + y₂) : ZMod (p ^ m)) = 1 := by
      have h := Nat.gcd_eq_gcd_ab (u (y₁ + y₂)) (p ^ m)
      rw [(hu_cop (y₁ + y₂)).gcd_eq_one, Nat.cast_one] at h
      have hcast := congrArg (fun n : ℤ ↦ (n : ZMod (p ^ m))) h
      push_cast at hcast
      rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
    rw [Nat.cast_mul, hz₀_cast, mul_assoc, mul_comm (R : ZMod (p ^ m)), ← mul_assoc, hbez,
      one_mul]
  refine ⟨a ^ z₀ * b ^ (y₁ + y₂), ?_⟩
  rw [metacyclic_pow_mul_formula hconj p z₀ (y₁ + y₂),
    metacyclic_pow_mul_formula hconj p x₁ y₁,
    metacyclic_pow_mul_formula hconj p x₂ y₂]
  have hcomm2 : b ^ (p * y₁) * a ^ (x₂ * S y₂) =
      a ^ (k ^ (p * y₁) * (x₂ * S y₂)) * b ^ (p * y₁) := by
    have hc := congrArg (· ^ (x₂ * S y₂)) (metacyclic_conj_pow_kern hconj (p * y₁))
    rw [conj_pow, ← pow_mul] at hc
    calc b ^ (p * y₁) * a ^ (x₂ * S y₂)
        = (b ^ (p * y₁) * a ^ (x₂ * S y₂) * (b ^ (p * y₁))⁻¹) * b ^ (p * y₁) := by group
      _ = a ^ (k ^ (p * y₁) * (x₂ * S y₂)) * b ^ (p * y₁) := by rw [hc]
  have ha_eq : a ^ (z₀ * S (y₁ + y₂)) =
      a ^ (x₁ * S y₁ + k ^ (p * y₁) * (x₂ * S y₂)) := by
    refine pow_eq_pow_of_modEq_kern ha_pow ?_
    rw [hS_eq (y₁ + y₂), hS_eq y₁, hS_eq y₂]
    have hmul1 : z₀ * (p * u (y₁ + y₂)) = p * (z₀ * u (y₁ + y₂)) := by ring
    have hmul2 : x₁ * (p * u y₁) + k ^ (p * y₁) * (x₂ * (p * u y₂)) = p * R := by
      dsimp only [R]; ring
    rw [hmul1, hmul2]
    exact hcong.mul_left p
  calc a ^ (z₀ * S (y₁ + y₂)) * b ^ (p * (y₁ + y₂))
      = a ^ (x₁ * S y₁ + k ^ (p * y₁) * (x₂ * S y₂)) * (b ^ (p * y₁) * b ^ (p * y₂)) := by
          rw [ha_eq, mul_add, pow_add, pow_add]
    _ = a ^ (x₁ * S y₁) * (a ^ (k ^ (p * y₁) * (x₂ * S y₂)) * b ^ (p * y₁)) * b ^ (p * y₂) := by
          rw [pow_add]; group
    _ = a ^ (x₁ * S y₁) * b ^ (p * y₁) * (a ^ (x₂ * S y₂) * b ^ (p * y₂)) := by
          rw [← hcomm2]; group

/-- **Fact 2.6** (`arXiv:2512.24546`, Section 2, `fac:メタサイクル群の準正則性`, citing Mann
2010): every finite metacyclic $p$-group for an odd prime $p$ is quasi-regular. -/
theorem isQuasiRegularMetacyclic_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (G : Type*) [Group G] [Group.IsMetacyclic G] (hG : IsPGroup p G) :
    IsQuasiRegularMetacyclic p G := by
  refine ⟨fun hp_eq ↦ absurd hp_eq hp2, fun H N _ ↦ ?_⟩
  have hQ_p : IsPGroup p (H ⧸ N) := (hG.to_subgroup H).to_quotient N
  let P : Subgroup (H ⧸ N) :=
    { carrier := Set.range (fun x : H ⧸ N ↦ x ^ p)
      one_mem' := ⟨1, one_pow p⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact exists_pow_eq_pow_mul_pow_of_isMetacyclic_of_odd_prime hp hp2 hQ_p x y
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, inv_pow x p⟩ }
  have hP_eq : P = Subgroup.agemo p 1 (⊤ : Subgroup (H ⧸ N)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      simpa only [pow_one] using
        Subgroup.pow_mem_agemo (H := (⊤ : Subgroup (H ⧸ N))) (p := p) (k := 1) trivial
    · refine Subgroup.agemo_le_iff.mpr fun x _ ↦ ?_
      rw [pow_one]
      exact ⟨x, rfl⟩
  exact congrArg SetLike.coe hP_eq

/-- **Remark 3.4** (`arXiv:2512.24546`, Section 3, `remark:podd-anotherproof`): for an odd prime
$p$, $m, n \ge 1$, $u \in (\mathbb{Z}/p^m\mathbb{Z})^\times$ with $u^{p^n} = 1$, and $t \ge 0$,
$$a_{p^t}\bigl(M(p^m, p^n, u)\bigr) =
  \sum_{i = \max\{0, t-n\}}^{\min\{t, m\}} p^{\min\{m-i, t-i\}}.$$ -/
theorem subgroupOrderCount_primePow_of_odd_prime {p m n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) (t : ℕ) :
    subgroupOrderCount (SplitMetacyclicGroup (p ^ m) (p ^ n) u hu) (p ^ t) =
      ∑ i ∈ Finset.Icc (t - n) (min t m), p ^ min (m - i) (t - i) := by
  rw [subgroupOrderCount_primePow_eq_sum_kernel hp hu t]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi_lo, hi_hi⟩ := Finset.mem_Icc.mp hi
  have hcond : i ≤ m ∧ t - i ≤ n := ⟨le_trans hi_hi (Nat.min_le_right t m), by omega⟩
  simp only [hcond, and_self, ↓reduceDIte, card_kernelNormHom_ker_of_odd hp hp2 hcond.1 hu]

private lemma sum_geom_pows_eq (p r : ℕ) :
    (p - 1) * ∑ k ∈ Finset.range (r + 1), p ^ k = p ^ (r + 1) - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
      have hpr1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (Nat.pos_of_ne_zero hp0)
      have hpr2 : 1 ≤ p ^ (r + 1 + 1) := Nat.one_le_pow (r + 1 + 1) p (Nat.pos_of_ne_zero hp0)
      zify [hp1, hpr1, hpr2]
      rw [pow_succ']
      ring

private lemma finset_icc_zero_eq_range (r : ℕ) : Finset.Icc 0 r = Finset.range (r + 1) := by
  ext x
  simp

/-- **Fact 2.7 / Remark 3.4** (`arXiv:2512.24546`, Section 2, `fac:準正則な部分群個数`):
evaluation of the odd-prime subgroup count sum on $M(p^m, p^n, u)$ of order $p^\ell$
($\ell = m + n$) and exponent $p^e$ ($e = \max\{m, n\}$), setting $f = \ell - e = \min\{m, n\}$. -/
theorem subgroupOrderCount_primePow_berkovich_of_odd_prime {p m n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) {t : ℕ} (ht : t ≤ m + n) :
    let ℓ := m + n
    let e := max m n
    let f := ℓ - e
    (p - 1) * subgroupOrderCount (SplitMetacyclicGroup (p ^ m) (p ^ n) u hu) (p ^ t) =
      if t ≤ f then p ^ (t + 1) - 1
      else if t ≤ e then p ^ (f + 1) - 1
      else p ^ (ℓ - t + 1) - 1 := by
  intro ℓ e f
  rw [subgroupOrderCount_primePow_of_odd_prime hp hp2 hu t]
  have hf_eq : f = min m n := by dsimp only [f, ℓ, e]; omega
  by_cases htf : t ≤ f
  · simp only [htf, ↓reduceIte]
    have htm : t ≤ m := by omega
    have htn : t ≤ n := by omega
    have hlo : t - n = 0 := by omega
    have hhi : min t m = t := min_eq_left htm
    rw [hlo, hhi, finset_icc_zero_eq_range]
    have hsum_eq : ∑ i ∈ Finset.range (t + 1), p ^ min (m - i) (t - i) =
        ∑ k ∈ Finset.range (t + 1), p ^ k := by
      refine Finset.sum_nbij (fun i ↦ t - i)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          dsimp only at h
          have := Finset.mem_range.mp hi₁
          have := Finset.mem_range.mp hi₂
          omega)
        (fun k hk ↦ ⟨t - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), by
          dsimp only
          have := Finset.mem_range.mp hk; omega⟩)
        (fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [min_eq_right (by omega : t - i ≤ m - i)])
    rw [hsum_eq, sum_geom_pows_eq]
  · simp only [htf, ↓reduceIte]
    by_cases hte : t ≤ e
    · simp only [hte, ↓reduceIte]
      rcases le_total m n with hmn | hnm
      · have hf_m : f = m := by dsimp only [f, ℓ, e]; omega
        have hlo : t - n = 0 := by dsimp only [e] at hte; omega
        have hhi : min t m = m := min_eq_right (by omega)
        rw [hlo, hhi, finset_icc_zero_eq_range, hf_m]
        have hsum_eq : ∑ i ∈ Finset.range (m + 1), p ^ min (m - i) (t - i) =
            ∑ k ∈ Finset.range (m + 1), p ^ k := by
          refine Finset.sum_nbij (fun i ↦ m - i)
            (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun i₁ hi₁ i₂ hi₂ h ↦ by
              dsimp only at h
              have := Finset.mem_range.mp hi₁
              have := Finset.mem_range.mp hi₂
              omega)
            (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), by
              dsimp only
              have := Finset.mem_range.mp hk; omega⟩)
            (fun i hi ↦ by
              have := Finset.mem_range.mp hi
              rw [min_eq_left (by omega : m - i ≤ t - i)])
        rw [hsum_eq, sum_geom_pows_eq]
      · have hf_n : f = n := by dsimp only [f, ℓ, e]; omega
        have htm : t ≤ m := by dsimp only [e] at hte; omega
        have hhi : min t m = t := min_eq_left htm
        rw [hhi, hf_n]
        have hsum_eq : ∑ i ∈ Finset.Icc (t - n) t, p ^ min (m - i) (t - i) =
            ∑ k ∈ Finset.range (n + 1), p ^ k := by
          refine Finset.sum_nbij (fun i ↦ t - i)
            (fun i hi ↦ Finset.mem_range.mpr (by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; omega))
            (fun i₁ hi₁ i₂ hi₂ h ↦ by
              dsimp only at h
              obtain ⟨_, h2₁⟩ := Finset.mem_Icc.mp hi₁
              obtain ⟨_, h2₂⟩ := Finset.mem_Icc.mp hi₂
              omega)
            (fun k hk ↦ ⟨t - k, Finset.mem_Icc.mpr ⟨by
              have := Finset.mem_range.mp hk; omega, by omega⟩, by
              dsimp only
              have := Finset.mem_range.mp hk; omega⟩)
            (fun i hi ↦ by
              obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hi
              rw [min_eq_right (by omega : t - i ≤ m - i)])
        rw [hsum_eq, sum_geom_pows_eq]
    · simp only [hte, ↓reduceIte]
      have htm : m < t := by dsimp only [e] at hte; omega
      have htn : n < t := by dsimp only [e] at hte; omega
      have hhi : min t m = m := min_eq_right htm.le
      rw [hhi]
      have hsum_eq : ∑ i ∈ Finset.Icc (t - n) m, p ^ min (m - i) (t - i) =
          ∑ k ∈ Finset.range (ℓ - t + 1), p ^ k := by
        refine Finset.sum_nbij (fun i ↦ m - i)
          (fun i hi ↦ Finset.mem_range.mpr (by
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; dsimp only [ℓ]; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            dsimp only at h
            obtain ⟨_, h2₁⟩ := Finset.mem_Icc.mp hi₁
            obtain ⟨_, h2₂⟩ := Finset.mem_Icc.mp hi₂
            omega)
          (fun k hk ↦ ⟨m - k, Finset.mem_Icc.mpr ⟨by
            have := Finset.mem_range.mp hk; dsimp only [ℓ] at *; omega, by omega⟩, by
            dsimp only
            have := Finset.mem_range.mp hk; omega⟩)
          (fun i hi ↦ by
            obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hi
            rw [min_eq_left (by omega : m - i ≤ t - i)])
      rw [hsum_eq, sum_geom_pows_eq]

/-- **Corollary 2.8 & Theorem 1.1(III)(1)** (`arXiv:2512.24546`, `cor:pge3-all-similar`):
for an odd prime $p$, integers $m, n \ge 1$, and any $k_1, k_2 \in \mathbb{Z}$ satisfying
$k_r^{p^n} \equiv 1 \pmod{p^m}$, we have
$$\zeta_{G(p, m, n, k_1)}(s) = \zeta_{G(p, m, n, k_2)}(s).$$ -/
theorem groupZeta_splitMetacyclic_eq_of_odd_prime {p m n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hm : 1 ≤ m) (hn : 1 ≤ n) {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1)
    (hk₂ : (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    groupZeta (SplitMetacyclicPresentation p m n k₁) =
      groupZeta (SplitMetacyclicPresentation p m n k₂) := by
  let u₁ := splitPresentationUnit hp hn hk₁
  let hu₁ := splitPresentationUnit_pow hp hn hk₁
  let u₂ := splitPresentationUnit hp hn hk₂
  let hu₂ := splitPresentationUnit_pow hp hn hk₂
  let e₁ := splitPresentationMulEquiv hp hn hk₁
  let e₂ := splitPresentationMulEquiv hp hn hk₂
  have : Finite (SplitMetacyclicPresentation p m n k₁) :=
    finite_splitMetacyclicPresentation hp hn hk₁
  have : Finite (SplitMetacyclicPresentation p m n k₂) :=
    finite_splitMetacyclicPresentation hp hn hk₂
  have : Finite (SplitMetacyclicGroup (p ^ m) (p ^ n) u₁ hu₁) :=
    Finite.of_equiv _ e₁.toEquiv
  have : Finite (SplitMetacyclicGroup (p ^ m) (p ^ n) u₂ hu₂) :=
    Finite.of_equiv _ e₂.toEquiv
  rw [groupZeta_eq_of_mulEquiv e₁,
    groupZeta_eq_of_mulEquiv e₂]
  have hcard₁ : Nat.card (SplitMetacyclicGroup (p ^ m) (p ^ n) u₁ hu₁) = p ^ (m + n) := by
    rw [← Nat.card_congr e₁.toEquiv, natCard_splitMetacyclicPresentation hp hn hk₁]
  have hcard₂ : Nat.card (SplitMetacyclicGroup (p ^ m) (p ^ n) u₂ hu₂) = p ^ (m + n) := by
    rw [← Nat.card_congr e₂.toEquiv, natCard_splitMetacyclicPresentation hp hn hk₂]
  rw [groupZeta_pgroup_eq_iff hp hcard₁ hcard₂]
  intro t _
  rw [subgroupOrderCount_primePow_of_odd_prime hp hp2 hu₁ t,
    subgroupOrderCount_primePow_of_odd_prime hp hp2 hu₂ t]

/-! ### 3. Exponent Reduction for $p = 2$ (Equations (3.7)–(3.14)) -/

/-- **Equation (3.8) (`eq:Eij-cases`)**: for $p = 2$, $0 \le i \le m$, $0 \le j \le n$, and an odd
integer $k$, let $u_{i,j} \in \{0, \dots, 2^{m-i} - 1\}$ be the remainder of $k^{2^{n-j}}$ modulo
$2^{m-i}$. Define
$$E_{i,j}(k) := \begin{cases}
  \min\{m - i,\, j\} & \text{if } u_{i,j} \equiv 1 \pmod{2^{m-i}},\\
  \min\{m - i,\, v_2(u_{i,j} + 1) + j - 1\} & \text{if } u_{i,j} \not\equiv 1 \pmod{2^{m-i}}.
\end{cases}$$ -/
noncomputable def twoExponentEij (m n i j : ℕ) (k : ℤ) : ℕ :=
  let uij : ℕ := ((k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - j))).val
  if uij ≡ 1 [MOD 2 ^ (m - i)] then
    min (m - i) j
  else
    min (m - i) (padicValInt 2 ((uij : ℤ) + 1) + j - 1)

/-- Unfolding equation for `twoExponentEij`. -/
theorem twoExponentEij_def (m n i j : ℕ) (k : ℤ) :
    twoExponentEij m n i j k =
      let uij : ℕ := ((k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - j))).val
      if uij ≡ 1 [MOD 2 ^ (m - i)] then
        min (m - i) j
      else
        min (m - i) (padicValInt 2 ((uij : ℤ) + 1) + j - 1) :=
  rfl

private lemma kernelMultiplier_two_eq {m n i j : ℕ} (hi : i ≤ m) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (2 ^ m)) ^ (2 ^ n) = 1) :
    kernelMultiplier 2 m n i j hi (splitPresentationUnit Nat.prime_two hn hk) =
      (k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - j)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero (2 ^ (m - i)) := ⟨pow_ne_zero (m - i) (by decide)⟩
  rw [kernelMultiplier_def, Units.val_pow_eq_pow_val, val_splitPresentationUnit, map_pow,
    map_intCast]

/-- **Equation (3.7) (`eq:a2t-by-Eij`)**: for $m, n \ge 1$ and $k \in \mathbb{Z}$ with
$k^{2^n} \equiv 1 \pmod{2^m}$,
$$a_{2^t}\bigl(G(2, m, n, k)\bigr) =
  \sum_{i = \max\{0, t-n\}}^{\min\{t, m\}} 2^{E_{i, t-i}(k)}.$$ -/
theorem subgroupOrderCount_twoPow_eq_sum_twoExponentEij {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n)
    {k : ℤ} (hk : (k : ZMod (2 ^ m)) ^ (2 ^ n) = 1) (t : ℕ) :
    subgroupOrderCount (SplitMetacyclicPresentation 2 m n k) (2 ^ t) =
      ∑ i ∈ Finset.Icc (t - n) (min t m),
        if i ≤ m ∧ t - i ≤ n then 2 ^ twoExponentEij m n i (t - i) k else 0 := by
  let u := splitPresentationUnit Nat.prime_two hn hk
  let hu := splitPresentationUnit_pow Nat.prime_two hn hk
  let e := splitPresentationMulEquiv Nat.prime_two hn hk
  have : Finite (SplitMetacyclicPresentation 2 m n k) :=
    finite_splitMetacyclicPresentation Nat.prime_two hn hk
  have : Finite (SplitMetacyclicGroup (2 ^ m) (2 ^ n) u hu) :=
    Finite.of_equiv _ e.toEquiv
  rw [subgroupOrderCount_congr e (2 ^ t),
    subgroupOrderCount_primePow_eq_sum_kernel Nat.prime_two hu t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hcond : i ≤ m ∧ t - i ≤ n
  · simp only [hcond, and_self, ↓reduceDIte, ↓reduceIte,
      card_kernelNormHom_ker_of_two hcond.1 hcond.2 hu]
    have hmul_eq : (kernelMultiplier 2 m n i (t - i) hcond.1 u).val =
        ((k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - (t - i)))).val := by
      rw [kernelMultiplier_two_eq hcond.1 hn hk]
    dsimp only [twoExponentEij]
    rw [hmul_eq]
    split_ifs <;> rfl
  · simp only [hcond, ↓reduceDIte, ↓reduceIte]

private lemma odd_pow_two_pow_modEq_one_mod_eight {k : ℤ} (hk : Odd k) {d : ℕ} (hd : 1 ≤ d) :
    k ^ (2 ^ d) ≡ 1 [ZMOD 8] := by
  obtain ⟨q, rfl⟩ := hk
  induction d, hd using Nat.le_induction with
  | base =>
    rw [pow_one]
    refine Int.modEq_iff_dvd.mpr ⟨-(q * (q + 1)) / 2, ?_⟩
    have heven : Even (q * (q + 1)) := by
      rcases Int.even_or_odd q with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨a * (2 * a + 1), by ring⟩
      · exact ⟨(2 * a + 1) * (a + 1), by ring⟩
    obtain ⟨c, hc⟩ := heven
    have hdiv : -(q * (q + 1)) / 2 = -c := by
      rw [show -(q * (q + 1)) = (-c) * 2 by linear_combination -hc]
      exact Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)
    rw [hdiv]
    linear_combination -4 * hc
  | succ d hd ih =>
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp ih.symm
    have hpow : (2 * q + 1) ^ (2 ^ (d + 1)) = ((2 * q + 1) ^ (2 ^ d)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    refine Int.modEq_iff_dvd.mpr ⟨-(8 * c ^ 2 + 2 * c), ?_⟩
    have hval : (2 * q + 1) ^ (2 ^ d) = 8 * c + 1 := by linear_combination hc
    rw [hval]
    ring

/-- **Case 1 of Theorem 3.6** (`arXiv:2512.24546`, Section 3): for $0 \le j \le n - 1$,
$E_{i,j}(k) = \min\{m - i, j\}$ is independent of $k$. -/
theorem twoExponentEij_eq_min_of_lt_n {m n i j : ℕ} (hm : 1 ≤ m) (_hi : i ≤ m) (hj : j < n)
    {k : ℤ} (hk : (k : ZMod (2 ^ m)) ^ (2 ^ n) = 1) :
    twoExponentEij m n i j k = min (m - i) j := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero (2 ^ (m - i)) := ⟨pow_ne_zero (m - i) (by decide)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hr0 : m - i = 0
  · simp [twoExponentEij, hr0]
  · have h1_lt_pr : 1 < 2 ^ (m - i) := Nat.one_lt_pow hr0 (by decide)
    have : Fact (1 < 2 ^ (m - i)) := ⟨h1_lt_pr⟩
    dsimp only [twoExponentEij]
    by_cases hj0 : j = 0
    · subst hj0
      have hcast : ((k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - 0))) = 1 := by
        rw [Nat.sub_zero]
        have hdvd : 2 ^ (m - i) ∣ 2 ^ m := pow_dvd_pow 2 (Nat.sub_le m i)
        have h1 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ (m - i)))) hk
        rw [map_pow, map_intCast, map_one] at h1
        exact h1
      have hmod1 : (((k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - 0))).val) ≡ 1 [MOD 2 ^ (m - i)] := by
        rw [hcast, ZMod.val_one]
      simp only [hmod1, ↓reduceIte]
    · have hk_odd : Odd k := by
        rcases Int.even_or_odd k with ⟨c, hc⟩ | hk_odd
        · exfalso
          have h2_dvd_k : (2 : ℤ) ∣ k := ⟨c, by omega⟩
          have h2_dvd_pow : (2 : ℤ) ∣ k ^ (2 ^ n) :=
            dvd_pow h2_dvd_k (pow_ne_zero n (by decide))
          have h2m_dvd : ((2 ^ m : ℕ) : ℤ) ∣ k ^ (2 ^ n) - 1 := by
            have h1 := (ZMod.intCast_eq_intCast_iff (k ^ (2 ^ n)) 1 (2 ^ m)).mp (by simpa using hk)
            exact Int.modEq_iff_dvd.mp h1.symm
          have h2_dvd_sub : (2 : ℤ) ∣ k ^ (2 ^ n) - 1 :=
            dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self 2 (by omega : m ≠ 0))) h2m_dvd
          have h2_dvd_one : (2 : ℤ) ∣ 1 := by
            have hsub := dvd_sub h2_dvd_pow h2_dvd_sub
            rwa [sub_sub_cancel] at hsub
          omega
        · exact hk_odd
      have hnd_pos : 1 ≤ n - j := by omega
      have hk8 : k ^ (2 ^ (n - j)) ≡ 1 [ZMOD 8] :=
        odd_pow_two_pow_modEq_one_mod_eight hk_odd hnd_pos
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hr0) with hr1 | hr2
      · rw [← hr1]
        have : NeZero (2 ^ 1) := ⟨by decide⟩
        have : Fact (1 < 2 ^ 1) := ⟨by decide⟩
        have h2_dvd_8 : (2 : ℤ) ∣ 8 := by decide
        have hk2 : k ^ (2 ^ (n - j)) ≡ 1 [ZMOD 2] := hk8.of_dvd h2_dvd_8
        have hcast2 : ((k : ZMod (2 ^ 1)) ^ (2 ^ (n - j))) = 1 := by
          have h1 := (ZMod.intCast_eq_intCast_iff (k ^ (2 ^ (n - j))) 1 (2 ^ 1)).mpr (by
            simpa using hk2)
          simpa using h1
        have hmod1 : (((k : ZMod (2 ^ 1)) ^ (2 ^ (n - j))).val) ≡ 1 [MOD 2 ^ 1] := by
          rw [hcast2, ZMod.val_one]
        simp only [hmod1, ↓reduceIte]
      · split_ifs with hmod1
        · rfl
        · set uij : ℕ := ((k : ZMod (2 ^ (m - i))) ^ (2 ^ (n - j))).val
          have h4_dvd_pr : 4 ∣ 2 ^ (m - i) := by
            have h4_eq : 4 = 2 ^ 2 := by decide
            rw [h4_eq]
            exact pow_dvd_pow 2 hr2
          have hmod4_nat : uij ≡ (k ^ (2 ^ (n - j))).natAbs [MOD 4] := by
            have hcast_eq : ((uij : ℤ) : ZMod (2 ^ (m - i))) =
                ((k ^ (2 ^ (n - j)) : ℤ) : ZMod (2 ^ (m - i))) := by
              dsimp only [uij]
              rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_pow]
            have hmod_pr := (ZMod.intCast_eq_intCast_iff (uij : ℤ) (k ^ (2 ^ (n - j)))
              (2 ^ (m - i))).mp hcast_eq
            have hmod4_int := hmod_pr.of_dvd (Int.ofNat_dvd.mpr h4_dvd_pr)
            have hk_nonneg : 0 ≤ k ^ (2 ^ (n - j)) := by
              have heven : Even (2 ^ (n - j)) := (even_two).pow_of_ne_zero (by omega)
              exact heven.pow_nonneg k
            rw [← Int.natAbs_of_nonneg hk_nonneg] at hmod4_int
            exact Int.natCast_modEq_iff.mp hmod4_int
          have hk4 : k ^ (2 ^ (n - j)) ≡ 1 [ZMOD 4] := hk8.of_dvd (by decide : (4 : ℤ) ∣ 8)
          have huij4 : (uij : ℤ) ≡ 1 [ZMOD 4] := by
            have hk_nonneg : 0 ≤ k ^ (2 ^ (n - j)) := by
              have heven : Even (2 ^ (n - j)) := (even_two).pow_of_ne_zero (by omega)
              exact heven.pow_nonneg k
            have h1 : (uij : ℤ) ≡ (k ^ (2 ^ (n - j)) : ℤ) [ZMOD 4] := by
              conv_rhs => rw [← Int.natAbs_of_nonneg hk_nonneg]
              exact Int.natCast_modEq_iff.mpr hmod4_nat
            exact h1.trans hk4
          have hval2 : padicValInt 2 ((uij : ℤ) + 1) = 1 := by
            obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp huij4.symm
            have hne : (uij : ℤ) + 1 ≠ 0 := by omega
            refine le_antisymm ?_ ?_
            · by_contra hgt
              have hle2 : ((2 : ℕ) : ℕ∞) ≤ extPadicVal 2 ((uij : ℤ) + 1) := by
                rw [extPadicVal_of_ne_zero 2 hne, Nat.cast_le]
                omega
              have h4_dvd := (le_extPadicVal_iff_dvd 2 ((uij : ℤ) + 1)).mp hle2
              omega
            · have h2_dvd : (2 : ℤ) ^ 1 ∣ (uij : ℤ) + 1 := ⟨2 * c + 1, by omega⟩
              have hle1 := (le_extPadicVal_iff_dvd 1 ((uij : ℤ) + 1)).mpr h2_dvd
              rw [extPadicVal_of_ne_zero 2 hne, Nat.cast_le] at hle1
              exact hle1
          rw [hval2]
          congr 1
          omega

/-- **Equation (3.11) (`eq:Eij-cases2`)**: $E_i(k) := E_{i,n}(k)$ for $0 \le i < m$. -/
noncomputable def twoExponentEi (m n i : ℕ) (k : ℤ) : ℕ :=
  twoExponentEij m n i n k

/-- Unfolding equation for `twoExponentEi`. -/
theorem twoExponentEi_def (m n i : ℕ) (k : ℤ) :
    twoExponentEi m n i k = twoExponentEij m n i n k :=
  rfl

/-- **Equation (3.11)** (`arXiv:2512.24546`, Section 3): for $0 \le i < m$, $n \ge 1$, and odd $k$
with $k + 1 \ne 0$,
$$E_i(k) = \begin{cases}
  \min\{m - i,\, n\} & \text{if } v_2(k - 1) \ge m - i,\\
  \min\{m - i,\, v_2(k + 1) + n - 1\} & \text{if } v_2(k - 1) < m - i.
\end{cases}$$ -/
theorem twoExponentEi_eq {m n i : ℕ} (_hi : i < m) (hn : 1 ≤ n) {k : ℤ} (_hk : Odd k)
    (hk1 : k + 1 ≠ 0) :
    twoExponentEi m n i k =
      if ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) then
        min (m - i) n
      else
        min (m - i) (padicValInt 2 (k + 1) + n - 1) := by
  have : NeZero (2 ^ (m - i)) := ⟨pow_ne_zero (m - i) (by decide)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only [twoExponentEi, twoExponentEij]
  rw [Nat.sub_self, pow_zero, pow_one]
  set uin : ℕ := (k : ZMod (2 ^ (m - i))).val
  have huin_mod_k : (uin : ℤ) ≡ k [ZMOD ((2 ^ (m - i) : ℕ) : ℤ)] := by
    refine (ZMod.intCast_eq_intCast_iff (uin : ℤ) k (2 ^ (m - i))).mp ?_
    dsimp only [uin]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hiff_cond : uin ≡ 1 [MOD 2 ^ (m - i)] ↔ ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) := by
    rw [le_extPadicVal_iff_dvd, ← Int.modEq_iff_dvd]
    norm_cast
    have h1 : uin ≡ 1 [MOD 2 ^ (m - i)] ↔ (uin : ℤ) ≡ 1 [ZMOD ((2 ^ (m - i) : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.symm
    rw [h1]
    exact ⟨fun h ↦ (huin_mod_k.symm.trans h).symm, fun h ↦ huin_mod_k.trans h.symm⟩
  by_cases hcond : ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1)
  · have hcond' : uin ≡ 1 [MOD 2 ^ (m - i)] := hiff_cond.mpr hcond
    simp only [hcond', hcond, ↓reduceIte]
  · have hcond' : ¬ uin ≡ 1 [MOD 2 ^ (m - i)] := fun h ↦ hcond (hiff_cond.mp h)
    simp only [hcond', hcond, ↓reduceIte]
    have huin_lt : (uin : ℤ) < (2 : ℤ) ^ (m - i) := by
      have hlt := ZMod.val_lt (k : ZMod (2 ^ (m - i)))
      exact_mod_cast hlt
    have hv2 := padicValInt_two_add_one_of_modEq (r := m - i) (u := (uin : ℤ)) (x := k)
      (Int.natCast_nonneg _) huin_lt (by simpa using huin_mod_k) hk1
    rw [hv2]
    rcases le_total (m - i) (padicValInt 2 (k + 1)) with hle | hle
    · rw [min_eq_left hle,
        min_eq_left (by omega : m - i ≤ m - i + n - 1),
        min_eq_left (by omega : m - i ≤ padicValInt 2 (k + 1) + n - 1)]
    · rw [min_eq_right hle]

/-- **Equation (3.13)** (`arXiv:2512.24546`, Section 3): in terms of $s_2(k) = v_2(k + 1)$,
$c'(k) = \min\{m, v_2(k - 1)\}$, and $\sigma(k) = s_2(k) + n - 1$, for $0 \le i < m$, $n \ge 1$,
and odd $k$ with $k + 1 \ne 0$:
* if $i \ge m - c'(k)$, then $E_i(k) = \min\{m - i, n\}$;
* if $i < m - c'(k)$, then $E_i(k) = \min\{m - i, \sigma(k)\}$. -/
theorem twoExponentEi_eq_of_ge_sub {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) {k : ℤ} (hk : Odd k)
    (hk1 : k + 1 ≠ 0) (hge : m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat ≤ i) :
    twoExponentEi m n i k = min (m - i) n := by
  have hle_mi : ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) := by
    rcases le_total (m : ℕ∞) (extPadicVal 2 (k - 1)) with hle | hle
    · rw [min_eq_left hle, ENat.toNat_natCast] at hge
      exact le_trans (Nat.cast_le.mpr (by omega)) hle
    · have hfin : extPadicVal 2 (k - 1) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
      have hcoe : ((extPadicVal 2 (k - 1)).toNat : ℕ∞) = extPadicVal 2 (k - 1) :=
        ENat.natCast_toNat hfin
      rw [min_eq_right hle] at hge
      rw [← hcoe, Nat.cast_le]
      omega
  rw [twoExponentEi_eq hi hn hk hk1]
  simp only [hle_mi, ↓reduceIte]

theorem twoExponentEi_eq_of_lt_sub {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) {k : ℤ} (hk : Odd k)
    (hk1 : k + 1 ≠ 0) (hlt : i < m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat) :
    twoExponentEi m n i k = min (m - i) (padicValInt 2 (k + 1) + n - 1) := by
  have hnle : ¬ ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) := by
    intro hle_mi
    rcases le_total (m : ℕ∞) (extPadicVal 2 (k - 1)) with hle | hle
    · rw [min_eq_left hle, ENat.toNat_natCast] at hlt
      omega
    · have hfin : extPadicVal 2 (k - 1) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
      have hcoe : ((extPadicVal 2 (k - 1)).toNat : ℕ∞) = extPadicVal 2 (k - 1) :=
        ENat.natCast_toNat hfin
      rw [min_eq_right hle] at hlt
      rw [← hcoe, Nat.cast_le] at hle_mi
      omega
  rw [twoExponentEi_eq hi hn hk hk1]
  simp only [hnle, ↓reduceIte]

/-- **Equation (3.14)** (`arXiv:2512.24546`, Section 3): for $m, n \ge 1$ and
$k_1, k_2 \in \mathbb{Z}$ satisfying $k_r^{2^n} \equiv 1 \pmod{2^m}$,
$$\zeta_{G(2, m, n, k_1)}(s) = \zeta_{G(2, m, n, k_2)}(s)
  \iff \forall\, 0 \le i < m,\quad E_i(k_1) = E_i(k_2).$$ -/
theorem groupZeta_two_eq_iff_twoExponentEi_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (2 ^ m)) ^ (2 ^ n) = 1)
    (hk₂ : (k₂ : ZMod (2 ^ m)) ^ (2 ^ n) = 1) :
    groupZeta (SplitMetacyclicPresentation 2 m n k₁) =
      groupZeta (SplitMetacyclicPresentation 2 m n k₂) ↔
      ∀ i < m, twoExponentEi m n i k₁ = twoExponentEi m n i k₂ := by
  have : Finite (SplitMetacyclicPresentation 2 m n k₁) :=
    finite_splitMetacyclicPresentation Nat.prime_two hn hk₁
  have : Finite (SplitMetacyclicPresentation 2 m n k₂) :=
    finite_splitMetacyclicPresentation Nat.prime_two hn hk₂
  have hcard₁ := natCard_splitMetacyclicPresentation Nat.prime_two hn hk₁
  have hcard₂ := natCard_splitMetacyclicPresentation Nat.prime_two hn hk₂
  rw [groupZeta_pgroup_eq_iff (p := 2) Nat.prime_two hcard₁ hcard₂]
  have ha_eq : ∀ t ≤ m + n,
      subgroupOrderCount (SplitMetacyclicPresentation 2 m n k₁) (2 ^ t) =
        subgroupOrderCount (SplitMetacyclicPresentation 2 m n k₂) (2 ^ t) ↔
        (t < n ∨ ∀ (hi : t - n < m),
          twoExponentEi m n (t - n) k₁ = twoExponentEi m n (t - n) k₂) := by
    intro t ht
    rw [subgroupOrderCount_twoPow_eq_sum_twoExponentEij hm hn hk₁ t,
      subgroupOrderCount_twoPow_eq_sum_twoExponentEij hm hn hk₂ t]
    by_cases htn : t < n
    · simp only [htn, true_or, iff_true]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨_, hi_hi⟩ := Finset.mem_Icc.mp hi
      by_cases hcond : i ≤ m ∧ t - i ≤ n
      · have hj_lt : t - i < n := by omega
        simp only [hcond, and_self, ↓reduceIte,
          twoExponentEij_eq_min_of_lt_n hm hcond.1 hj_lt hk₁,
          twoExponentEij_eq_min_of_lt_n hm hcond.1 hj_lt hk₂]
      · simp only [hcond, ↓reduceIte]
    · have hnt : n ≤ t := by omega
      by_cases htm : t - n < m
      · simp only [htn, false_or]
        have hmem_lo : t - n ∈ Finset.Icc (t - n) (min t m) :=
          Finset.mem_Icc.mpr ⟨le_rfl, le_min (by omega) (by omega)⟩
        have hcond_lo : t - n ≤ m ∧ t - (t - n) ≤ n := ⟨htm.le, by omega⟩
        have hrest_eq :
            ∑ i ∈ (Finset.Icc (t - n) (min t m)).erase (t - n),
              (if i ≤ m ∧ t - i ≤ n then 2 ^ twoExponentEij m n i (t - i) k₁ else 0) =
            ∑ i ∈ (Finset.Icc (t - n) (min t m)).erase (t - n),
              (if i ≤ m ∧ t - i ≤ n then 2 ^ twoExponentEij m n i (t - i) k₂ else 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
          obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp hmem
          by_cases hcond : i ≤ m ∧ t - i ≤ n
          · have hj_lt : t - i < n := by omega
            simp only [hcond, and_self, ↓reduceIte,
              twoExponentEij_eq_min_of_lt_n hm hcond.1 hj_lt hk₁,
              twoExponentEij_eq_min_of_lt_n hm hcond.1 hj_lt hk₂]
          · simp only [hcond, ↓reduceIte]
        rw [← Finset.add_sum_erase (Finset.Icc (t - n) (min t m)) _ hmem_lo,
          ← Finset.add_sum_erase (Finset.Icc (t - n) (min t m)) _ hmem_lo,
          hrest_eq]
        simp only [hcond_lo, and_self, ↓reduceIte]
        have hsub : t - (t - n) = n := by omega
        rw [hsub, add_right_cancel_iff]
        dsimp only [twoExponentEi]
        exact ⟨fun h ↦ fun _ ↦ Nat.pow_right_injective (by decide : 1 < 2) h,
          fun h ↦ congrArg (2 ^ ·) (h htm)⟩
      · simp only [htn, htm, false_or, IsEmpty.forall_iff, iff_true]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
        have him : i = m := by
          have h1 : i ≤ m := le_trans hhi (Nat.min_le_right t m)
          omega
        subst him
        simp [twoExponentEij]
  constructor
  · intro h i hi
    have h1 := (ha_eq (n + i) (by omega)).mp (h (n + i) (by omega))
    rcases h1 with hlt | hfor
    · omega
    · simpa [Nat.add_sub_cancel_left] using hfor (by omega)
  · intro h t ht
    refine (ha_eq t ht).mpr ?_
    by_cases htn : t < n
    · exact Or.inl htn
    · exact Or.inr fun htm ↦ h (t - n) htm

/-- Unconditional non-degenerate witness for `IsQuasiRegularMetacyclic`: the non-abelian split
metacyclic $3$-group $G(3, 2, 1, 4)$ of order $27$. -/
theorem isQuasiRegularMetacyclic_witness :
    IsQuasiRegularMetacyclic 3 (SplitMetacyclicPresentation 3 2 1 4) ∧
    Finite (SplitMetacyclicPresentation 3 2 1 4) ∧
    Group.IsMetacyclic (SplitMetacyclicPresentation 3 2 1 4) := by
  have hp3 : Nat.Prime 3 := by decide
  have hk : ((4 : ℤ) : ZMod (3 ^ 2)) ^ (3 ^ 1) = 1 := by decide
  have : Finite (SplitMetacyclicPresentation 3 2 1 4) :=
    finite_splitMetacyclicPresentation hp3 (by decide) hk
  have : Group.IsMetacyclic (SplitMetacyclicPresentation 3 2 1 4) :=
    isMetacyclic_splitMetacyclicPresentation hp3 (by decide) hk
  have hP : IsPGroup 3 (SplitMetacyclicPresentation 3 2 1 4) :=
    isPGroup_splitMetacyclicPresentation hp3 (by decide) hk
  exact ⟨isQuasiRegularMetacyclic_of_odd_prime hp3 (by decide) _ hP,
    inferInstance, inferInstance⟩

end Papers.arxiv_2512_24546
