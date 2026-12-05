module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12844.Defs

/-!
# Optimality of `k = 1` for Single-Machine Parallel Pollard Rho

This module proves the prime-agnostic divisor expansion for the expected running-time factor
$G(k_1, \dots, k_M)$, the multiplicativity and prime-power formulas for the shifted unit GCD
count $\psi(n, g)$, and the unconditional optimality of $k = 1$ in the single-machine case
$M = 1$ for every $k \ge 2$, following Section 5 of Finn Rudolph, *Choosing iteration maps for
the parallel Pollard rho method* (`arXiv:2506.12844v1`).

## Main declarations

* `Papers.«arxiv-2506.12844».shiftedUnitGcdCount_one`,
  `Papers.«arxiv-2506.12844».shiftedUnitGcdCount_mul_of_coprime`,
  `Papers.«arxiv-2506.12844».shiftedUnitGcdCount_eq_prod_primeFactors`,
  `Papers.«arxiv-2506.12844».shiftedUnitGcdCount_prime_pow`,
  `Papers.«arxiv-2506.12844».shiftedUnitGcdCount_two_pow_one`,
  `Papers.«arxiv-2506.12844».shiftedUnitGcdCount_eq_zero_of_even_of_odd`: unit-count
  $\psi(1, 1) = 1$, coprime multiplicativity, prime-power factorization product, explicit
  prime-power evaluation, and vanishing for even modulus and odd GCD.
* `Papers.«arxiv-2506.12844».avgRunningTimeFactor_eq_sum_divisors`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor_eq_sum_divisors_prod`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor_one`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor_fin_one`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor_fin_one_ge_prod`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor_fin_one_ge_half_prod`: divisor sum expansion for
  $G(k_1, \dots, k_M)$, normalization $G(1) = 1$, single-machine specialization $G(k)$, and the
  $g = 2$ product lower bounds.
* `Papers.«arxiv-2506.12844».avgRunningTimeFactor_one_lt`: strict optimality $G(1) < G(k)$ for all
  $k \ge 2$.

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 5 (`\psi(1, 1) = 1`, `\label{eq:psi-multiplicative}`):
    `shiftedUnitGcdCount_one`, `shiftedUnitGcdCount_mul_of_coprime`,
    `shiftedUnitGcdCount_eq_prod_primeFactors`, `shiftedUnitGcdCount_two_pow_one`,
    `shiftedUnitGcdCount_eq_zero_of_even_of_odd`.
  * `\label{eq:grt-over-g}`: `avgRunningTimeFactor_eq_sum_divisors`,
    `avgRunningTimeFactor_eq_sum_divisors_prod`.
  * `\label{lemma:psi-prime-power}`, `\label{eq:psi-prime-power}`, `\label{eq:bij-units}`:
    `shiftedUnitGcdCount_prime_pow`.
  * `\label{eq:grt-M1}`, `\label{eq:grt-M1-prod}`: `avgRunningTimeFactor_one`,
    `avgRunningTimeFactor_fin_one`, `avgRunningTimeFactor_fin_one_ge_prod`,
    `avgRunningTimeFactor_fin_one_ge_half_prod`.
  * `\label{th:M1}`: `avgRunningTimeFactor_one_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_12844

/-! ### 1. Shifted Unit GCD Counts: Multiplicativity and Prime Powers -/

private lemma gcd_mul_of_coprime_right {n m k : ℕ} (hnm : n.Coprime m) :
    k.gcd (n * m) = k.gcd n * k.gcd m := by
  have h1 : (k.gcd (n * m)).gcd n = k.gcd n := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right n m)]
  have h2 : (k.gcd (n * m)).gcd m = k.gcd m := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left m n)]
  have h3 := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hnm).mpr (Nat.gcd_dvd_right k (n * m))
  rw [h1, h2] at h3
  exact h3.symm

private lemma two_dvd_val_sub_one {n : ℕ} (hn : 2 ∣ n) (u : (ZMod n)ˣ) :
    2 ∣ ((u : ZMod n) - 1).val := by
  have hu2 : (Units.map (ZMod.castHom hn (ZMod 2)).toMonoidHom u : (ZMod 2)ˣ) = 1 :=
    Subsingleton.elim _ _
  have hcast : ZMod.castHom hn (ZMod 2) ((u : ZMod n) - 1) = 0 := by
    rw [map_sub, map_one]
    have hu2_val : ZMod.castHom hn (ZMod 2) (u : ZMod n) = 1 := by
      simpa using congrArg (fun v : (ZMod 2)ˣ ↦ (v : ZMod 2)) hu2
    rw [hu2_val, sub_self]
  rcases eq_or_ne n 0 with rfl | hn0
  · let uInt := Units.map (ZMod.castHom (dvd_refl 0) ℤ).toMonoidHom u
    have hu_eq : (u : ZMod 0) = 1 ∨ (u : ZMod 0) = -1 := by
      rcases Int.units_eq_one_or uInt with h | h
      · left
        have h1 : (ZMod.cast (u : ZMod 0) : ℤ) = 1 := by simpa [uInt] using congrArg Units.val h
        rw [← ZMod.intCast_zmod_cast (u : ZMod 0), h1, Int.cast_one]
      · right
        have h1 : (ZMod.cast (u : ZMod 0) : ℤ) = -1 := by simpa [uInt] using congrArg Units.val h
        rw [← ZMod.intCast_zmod_cast (u : ZMod 0), h1, Int.cast_neg, Int.cast_one]
    rcases hu_eq with hu1 | hu1
    · rw [hu1, sub_self, ZMod.val_zero]; exact dvd_zero 2
    · rw [hu1, show (-1 - 1 : ZMod 0) = -((2 : ℕ) : ZMod 0) by norm_num,
        ZMod.val_neg', ZMod.val_natCast, Nat.mod_zero]
  · have hne : NeZero n := ⟨hn0⟩
    have h2 : ((((u : ZMod n) - 1).val : ℕ) : ZMod 2) = 0 := by
      rw [← map_natCast (ZMod.castHom hn (ZMod 2)), ZMod.natCast_zmod_val]; exact hcast
    exact (ZMod.natCast_eq_zero_iff _ 2).mp h2

/-- Base convention $\psi(1, 1) = 1$. -/
theorem shiftedUnitGcdCount_one : shiftedUnitGcdCount 1 1 = 1 := by
  rw [shiftedUnitGcdCount_def]
  have huniv : {u : (ZMod 1)ˣ | ((u : ZMod 1) - 1).val.gcd 1 = 1} = Set.univ := by
    ext u; simp
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_one]

/-- Coprime multiplicativity $\psi(nm, g) = \psi(n, \gcd(g, n)) \psi(m, \gcd(g, m))$ for
positive coprime moduli $n, m$ and $g \mid nm$. -/
theorem shiftedUnitGcdCount_mul_of_coprime {n m g : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : n.Coprime m) (hg : g ∣ n * m) :
    shiftedUnitGcdCount (n * m) g =
      shiftedUnitGcdCount n (g.gcd n) * shiftedUnitGcdCount m (g.gcd m) := by
  have hn0 : NeZero n := ⟨by omega⟩
  have hm0 : NeZero m := ⟨by omega⟩
  have hnm0 : NeZero (n * m) := ⟨Nat.mul_ne_zero hn0.out hm0.out⟩
  rw [shiftedUnitGcdCount_def, shiftedUnitGcdCount_def, shiftedUnitGcdCount_def]
  let e : ZMod (n * m) ≃+* ZMod n × ZMod m := ZMod.chineseRemainder hnm
  let eU : (ZMod (n * m))ˣ ≃* (ZMod n)ˣ × (ZMod m)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans (@MulEquiv.prodUnits (ZMod n) (ZMod m) _ _)
  have hfst : ∀ x : ZMod (n * m), (e x).1 = ZMod.castHom (dvd_mul_right n m) (ZMod n) x :=
    DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.fst (ZMod n) (ZMod m)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_right n m) (ZMod n)))
  have hsnd : ∀ x : ZMod (n * m), (e x).2 = ZMod.castHom (dvd_mul_left m n) (ZMod m) x :=
    DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.snd (ZMod n) (ZMod m)).comp e.toRingHom)
      (ZMod.castHom (dvd_mul_left m n) (ZMod m)))
  have hgcd_fst : ∀ x : ZMod (n * m), (e x).1.val.gcd n = x.val.gcd n := fun x ↦ by
    rw [hfst x]; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  have hgcd_snd : ∀ x : ZMod (n * m), (e x).2.val.gcd m = x.val.gcd m := fun x ↦ by
    rw [hsnd x]; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  have hg_mul : g.gcd n * g.gcd m = g := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hnm).mpr hg
  have hmem : ∀ u : (ZMod (n * m))ˣ,
      ((u : ZMod (n * m)) - 1).val.gcd (n * m) = g ↔
        (((eU u).1 : ZMod n) - 1).val.gcd n = g.gcd n ∧
          (((eU u).2 : ZMod m) - 1).val.gcd m = g.gcd m := by
    intro u
    have h1 : ((eU u).1 : ZMod n) - 1 = (e ((u : ZMod (n * m)) - 1)).1 := by
      change (e (u : ZMod (n * m))).1 - 1 = (e ((u : ZMod (n * m)) - 1)).1
      rw [map_sub, map_one, Prod.fst_sub, Prod.fst_one]
    have h2 : ((eU u).2 : ZMod m) - 1 = (e ((u : ZMod (n * m)) - 1)).2 := by
      change (e (u : ZMod (n * m))).2 - 1 = (e ((u : ZMod (n * m)) - 1)).2
      rw [map_sub, map_one, Prod.snd_sub, Prod.snd_one]
    rw [h1, h2, hgcd_fst, hgcd_snd]
    constructor
    · intro h
      exact ⟨by rw [← h, Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right n m)],
        by rw [← h, Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left m n)]⟩
    · rintro ⟨ha, hb⟩; rw [gcd_mul_of_coprime_right hnm, ha, hb, hg_mul]
  let S := {u : (ZMod (n * m))ˣ | ((u : ZMod (n * m)) - 1).val.gcd (n * m) = g}
  let T₁ := {u : (ZMod n)ˣ | ((u : ZMod n) - 1).val.gcd n = g.gcd n}
  let T₂ := {u : (ZMod m)ˣ | ((u : ZMod m) - 1).val.gcd m = g.gcd m}
  let eqv : S ≃ (T₁ ×ˢ T₂) :=
    { toFun := fun u ↦ ⟨eU u.1, (hmem u.1).mp u.2⟩
      invFun := fun p ↦ ⟨eU.symm p.1, by
        have hp := p.2; rw [Set.mem_prod] at hp
        change ((eU.symm p.1 : ZMod (n * m)) - 1).val.gcd (n * m) = g
        rw [hmem, eU.apply_symm_apply]; exact hp⟩
      left_inv := fun u ↦ Subtype.ext (eU.symm_apply_apply u.1)
      right_inv := fun p ↦ Subtype.ext (eU.apply_symm_apply p.1) }
  rw [Set.ncard_congr' eqv, Set.ncard_prod]

/-- Prime-power product formula for $\psi(n, g)$ when $1 \le n$ and $g \mid n$. -/
theorem shiftedUnitGcdCount_eq_prod_primeFactors {n g : ℕ} (hn : 1 ≤ n) (hg : g ∣ n) :
    shiftedUnitGcdCount n g =
      ∏ p ∈ n.primeFactors,
        shiftedUnitGcdCount (p ^ (n.factorization p)) (g.gcd (p ^ (n.factorization p))) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing g with
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton,
      Nat.factorization_pow_self hp, Nat.gcd_eq_left hg]
  | zero => omega
  | one =>
    have hg1 : g = 1 := Nat.dvd_one.mp hg
    subst hg1; simp [shiftedUnitGcdCount_one]
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [shiftedUnitGcdCount_mul_of_coprime ha.le hb.le hab hg,
      iha ha.le (Nat.gcd_dvd_right g a), ihb hb.le (Nat.gcd_dvd_right g b),
      Nat.primeFactors_mul ha0 hb0, Finset.prod_union hab.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hfb : b.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hab.disjoint_primeFactors hp)
      rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfb, add_zero,
        Nat.gcd_assoc, Nat.gcd_eq_right (Nat.ordProj_dvd a p)]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hfa : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hab.disjoint_primeFactors hp)
      rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfa, zero_add,
        Nat.gcd_assoc, Nat.gcd_eq_right (Nat.ordProj_dvd b p)]

private lemma shiftedUnitGcdCount_prime_pow_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    shiftedUnitGcdCount (p ^ e) 1 = Nat.totient (p ^ e) - p ^ (e - 1) := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hne : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  rw [shiftedUnitGcdCount_def]
  let E : Set (ZMod (p ^ e))ˣ := {u : (ZMod (p ^ e))ˣ | p ∣ ((u : ZMod (p ^ e)) - 1).val}
  have hset : {u : (ZMod (p ^ e))ˣ | ((u : ZMod (p ^ e)) - 1).val.gcd (p ^ e) = 1} = Eᶜ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, E]
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, Nat.coprime_pow_left_iff he,
      hp.coprime_iff_not_dvd]
  have hpe_eq : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hlt : ∀ k < p ^ (e - 1), 1 + p * k < p ^ e := fun k hk ↦ by
    have := hp.one_lt
    have hmul : p * (k + 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p hk
    linarith
  have hcop : ∀ k, Nat.Coprime (1 + p * k) (p ^ e) := fun k ↦ by
    rw [Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hdvd ↦ hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right p k)).mp hdvd)
  let phi : Fin (p ^ (e - 1)) → E := fun k ↦
    ⟨ZMod.unitOfCoprime (1 + p * k.1) (hcop k.1), by
      change p ∣ ((ZMod.unitOfCoprime (1 + p * k.1) (hcop k.1) : ZMod (p ^ e)) - 1).val
      rw [ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        ZMod.val_cast_of_lt (by have := hlt k.1 k.2; omega)]
      exact dvd_mul_right p k.1⟩
  have hbij : Function.Bijective phi := by
    constructor
    · intro k₁ k₂ h
      have hval := congrArg (fun x : E ↦ (x.1 : ZMod (p ^ e)).val) h
      change ((1 + p * k₁.1 : ℕ) : ZMod (p ^ e)).val =
          ((1 + p * k₂.1 : ℕ) : ZMod (p ^ e)).val at hval
      rw [ZMod.val_cast_of_lt (hlt k₁.1 k₁.2), ZMod.val_cast_of_lt (hlt k₂.1 k₂.2)] at hval
      ext; exact Nat.mul_left_cancel hp.pos (by omega)
    · rintro ⟨u, hu⟩
      change p ∣ ((u : ZMod (p ^ e)) - 1).val at hu
      let a := ((u : ZMod (p ^ e)) - 1).val
      have hk_lt : a / p < p ^ (e - 1) :=
        Nat.div_lt_of_lt_mul (hpe_eq ▸ ZMod.val_lt _)
      refine ⟨⟨a / p, hk_lt⟩, Subtype.ext (Units.ext ?_)⟩
      change ((1 + p * (a / p) : ℕ) : ZMod (p ^ e)) = (u : ZMod (p ^ e))
      rw [Nat.mul_div_cancel' hu, Nat.cast_add, Nat.cast_one,
        show (a : ZMod (p ^ e)) = (u : ZMod (p ^ e)) - 1 from ZMod.natCast_zmod_val _]
      ring
  have hE_card : E.ncard = p ^ (e - 1) := by
    have eqv := Equiv.ofBijective phi hbij
    have heqv : E ≃ (Set.univ : Set (Fin (p ^ (e - 1)))) :=
      { toFun := fun y ↦ ⟨eqv.symm y, Set.mem_univ _⟩, invFun := fun x ↦ eqv x.1
        left_inv := fun y ↦ eqv.apply_symm_apply y,
        right_inv := fun x ↦ Subtype.ext (eqv.symm_apply_apply x.1) }
    rw [Set.ncard_congr' heqv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hset, Set.ncard_compl, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hE_card]

private lemma shiftedUnitGcdCount_prime_pow_gt_one {p e i : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hi : 1 ≤ i) (hg : p ^ i ∣ p ^ e) :
    shiftedUnitGcdCount (p ^ e) (p ^ i) = Nat.totient (p ^ e / p ^ i) := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hne : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have hp_dvd_g : p ∣ p ^ i := dvd_pow_self p (by omega)
  have hg_pos : 0 < p ^ i := Nat.pow_pos hp.pos
  have hg_gt1 : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
  let q := p ^ e / p ^ i
  have hq_mul : p ^ i * q = p ^ e := Nat.mul_div_cancel' hg
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hpe_pos hg) hg_pos
  have hq_ne : NeZero q := ⟨hq_pos.ne'⟩
  rw [shiftedUnitGcdCount_def]
  let S : Set (ZMod (p ^ e))ˣ :=
    {u : (ZMod (p ^ e))ˣ | ((u : ZMod (p ^ e)) - 1).val.gcd (p ^ e) = p ^ i}
  have hcop_u : ∀ y : ℕ, Nat.Coprime (1 + p ^ i * y) (p ^ e) := fun y ↦ by
    rw [Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hdvd ↦ hp.not_dvd_one
      ((Nat.dvd_add_left (dvd_trans hp_dvd_g (dvd_mul_right (p ^ i) y))).mp hdvd)
  have hlt_u : ∀ v : (ZMod q)ˣ, 1 + p ^ i * (v : ZMod q).val < p ^ e := fun v ↦ by
    have hv : (v : ZMod q).val < q := ZMod.val_lt _
    have hmul : p ^ i * ((v : ZMod q).val + 1) ≤ p ^ i * q := Nat.mul_le_mul_left _ hv
    linarith
  let fwd : S → (ZMod q)ˣ := fun ⟨u, hu⟩ ↦
    let a := ((u : ZMod (p ^ e)) - 1).val
    have hg_dvd_a : p ^ i ∣ a := by rw [← hu]; exact Nat.gcd_dvd_left _ _
    have hcop_y : (a / p ^ i).Coprime q := by
      rw [Nat.Coprime, ← Nat.mul_left_cancel_iff hg_pos, ← Nat.gcd_mul_left,
        Nat.mul_div_cancel' hg_dvd_a, hq_mul, mul_one]
      exact hu
    ZMod.unitOfCoprime (a / p ^ i) hcop_y
  let inv : (ZMod q)ˣ → S := fun v ↦
    ⟨ZMod.unitOfCoprime (1 + p ^ i * (v : ZMod q).val) (hcop_u _), by
      change ((ZMod.unitOfCoprime (1 + p ^ i * (v : ZMod q).val)
        (hcop_u _) : ZMod (p ^ e)) - 1).val.gcd (p ^ e) = p ^ i
      have hlt_gy : p ^ i * (v : ZMod q).val < p ^ e := by have := hlt_u v; omega
      rw [ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        ZMod.val_cast_of_lt hlt_gy, ← hq_mul, Nat.gcd_mul_left,
        (ZMod.val_coe_unit_coprime v).gcd_eq_one, mul_one]⟩
  have eqv : S ≃ (ZMod q)ˣ :=
    { toFun := fwd, invFun := inv
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext; apply Units.ext
        have hg_dvd_a : p ^ i ∣ ((u : ZMod (p ^ e)) - 1).val := by
          rw [← hu]; exact Nat.gcd_dvd_left _ _
        have ha_lt : ((u : ZMod (p ^ e)) - 1).val < p ^ i * q := by
          rw [hq_mul]; exact ZMod.val_lt _
        have hy_lt : ((u : ZMod (p ^ e)) - 1).val / p ^ i < q := Nat.div_lt_of_lt_mul ha_lt
        have hval : (fwd ⟨u, hu⟩ : ZMod q).val = ((u : ZMod (p ^ e)) - 1).val / p ^ i := by
          change (((((u : ZMod (p ^ e)) - 1).val / p ^ i : ℕ) : ZMod q)).val = _
          exact ZMod.val_cast_of_lt hy_lt
        change ((1 + p ^ i * (fwd ⟨u, hu⟩ : ZMod q).val : ℕ) : ZMod (p ^ e)) = (u : ZMod (p ^ e))
        rw [hval, Nat.mul_div_cancel' hg_dvd_a, Nat.cast_add, Nat.cast_one,
          show (((u : ZMod (p ^ e)) - 1).val : ZMod (p ^ e)) = (u : ZMod (p ^ e)) - 1 from
            ZMod.natCast_zmod_val _]
        ring
      right_inv := fun v ↦ by
        apply Units.ext
        have hlt_gy : p ^ i * (v : ZMod q).val < p ^ e := by have := hlt_u v; omega
        change ((((1 + p ^ i * (v : ZMod q).val : ℕ) : ZMod (p ^ e)) - 1).val / p ^ i : ZMod q) =
          (v : ZMod q)
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, ZMod.val_cast_of_lt hlt_gy,
          Nat.mul_div_cancel_left _ hg_pos, ZMod.natCast_zmod_val] }
  have heqv : S ≃ (Set.univ : Set (ZMod q)ˣ) :=
    { toFun := fun s ↦ ⟨eqv s, Set.mem_univ _⟩, invFun := fun v ↦ eqv.symm v.1
      left_inv := fun s ↦ eqv.symm_apply_apply s,
      right_inv := fun v ↦ Subtype.ext (eqv.apply_symm_apply v.1) }
  change S.ncard = Nat.totient q
  rw [Set.ncard_congr' heqv, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Explicit prime-power evaluation of $\psi(p^e, g)$ for a prime $p$, exponent $e \ge 1$,
and divisor $g \mid p^e$. -/
theorem shiftedUnitGcdCount_prime_pow {p e g : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hg : g ∣ p ^ e) :
    shiftedUnitGcdCount (p ^ e) g =
      if g = 1 then Nat.totient (p ^ e) - p ^ (e - 1) else Nat.totient (p ^ e / g) := by
  split_ifs with hg1
  · subst hg1; exact shiftedUnitGcdCount_prime_pow_one hp he
  · obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg
    have hi : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp at hg1
      · exact hpos
    exact shiftedUnitGcdCount_prime_pow_gt_one hp he hi hg

/-- For every $e \ge 1$, $\psi(2^e, 1) = 0$. -/
theorem shiftedUnitGcdCount_two_pow_one {e : ℕ} (he : 1 ≤ e) :
    shiftedUnitGcdCount (2 ^ e) 1 = 0 := by
  rw [shiftedUnitGcdCount_prime_pow Nat.prime_two he (one_dvd _)]
  simp [Nat.totient_prime_pow Nat.prime_two he]

/-- For every even modulus $n$ and odd $g$, $\psi(n, g) = 0$. -/
theorem shiftedUnitGcdCount_eq_zero_of_even_of_odd {n g : ℕ} (hn : 2 ∣ n) (hg : Odd g) :
    shiftedUnitGcdCount n g = 0 := by
  rw [shiftedUnitGcdCount_def]
  have hempty : {u : (ZMod n)ˣ | ((u : ZMod n) - 1).val.gcd n = g} = ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ hg.not_two_dvd_nat (h ▸ Nat.dvd_gcd (two_dvd_val_sub_one hn u) hn)
  rw [hempty, Set.ncard_empty]

/-! ### 2. Divisor Expansion and Lower Bound for $G(k_1, \dots, k_M)$ -/

/-- Divisor sum expansion for $G(k_1, \dots, k_M)$ over $g \mid \ell = \mathrm{lcm}\{2k_i\}$. -/
theorem avgRunningTimeFactor_eq_sum_divisors {M : ℕ} (hm : 1 ≤ M)
    (k : Fin M → ℕ) (hk : ∀ i, 1 ≤ k i) :
    avgRunningTimeFactor k =
      (Nat.totient (paramLcm k) : ℝ)⁻¹ *
        ∑ g ∈ (paramLcm k).divisors,
          (∑ i : Fin M,
            (((g.gcd (2 * k i) : ℝ) - 1) / (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ)) *
            (shiftedUnitGcdCount (paramLcm k) g : ℝ) := by
  have hl_ne : paramLcm k ≠ 0 := by
    rw [paramLcm_def, Finset.lcm_ne_zero_iff]; intro i _; have := hk i; omega
  have i0 : Fin M := ⟨0, hm⟩
  have h2_lcm : 2 ∣ paramLcm k := dvd_trans (dvd_mul_right 2 (k i0)) (by
    rw [paramLcm_def]; exact Finset.dvd_lcm (Finset.mem_univ i0))
  have hne : NeZero (paramLcm k) := ⟨hl_ne⟩
  rw [avgRunningTimeFactor_def, tsum_fintype]
  congr 1
  let f : (ZMod (paramLcm k))ˣ → ℕ := fun d ↦
    ((d : ZMod (paramLcm k)) - 1).val.gcd (paramLcm k)
  let G : ℕ → ℝ := fun g ↦
    (∑ i : Fin M,
      (((g.gcd (2 * k i) : ℝ) - 1) / (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ))
  let D_even : Finset ℕ := (paramLcm k).divisors.filter (2 ∣ ·)
  have hmaps : Set.MapsTo f (Finset.univ : Finset (ZMod (paramLcm k))ˣ) D_even := fun d _ ↦
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hl_ne⟩,
      Nat.dvd_gcd (two_dvd_val_sub_one h2_lcm d) h2_lcm⟩
  have hcongr : ∀ d : (ZMod (paramLcm k))ˣ,
      (∑ i : Fin M,
        (((((d : ZMod (paramLcm k)) - 1).val.gcd (2 * k i) : ℝ) - 1) /
          (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ)) = G (f d) := fun d ↦ by
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdvd : 2 * k i ∣ paramLcm k := paramLcm_def k ▸ Finset.dvd_lcm (Finset.mem_univ i)
    have hgcd_eq : (f d).gcd (2 * k i) = ((d : ZMod (paramLcm k)) - 1).val.gcd (2 * k i) := by
      dsimp [f]; rw [Nat.gcd_assoc, Nat.gcd_eq_right hdvd]
    rw [hgcd_eq]
  have hsum_even : ∑ g ∈ D_even, G g * (shiftedUnitGcdCount (paramLcm k) g : ℝ) =
      ∑ g ∈ (paramLcm k).divisors, G g * (shiftedUnitGcdCount (paramLcm k) g : ℝ) := by
    refine Finset.sum_filter_of_ne fun g _ hnz ↦ ?_
    by_contra hnot
    have hzero : shiftedUnitGcdCount (paramLcm k) g = 0 :=
      shiftedUnitGcdCount_eq_zero_of_even_of_odd h2_lcm
        (Nat.not_even_iff_odd.mp fun hev ↦ hnot hev.two_dvd)
    simp [hzero] at hnz
  calc
    ∑ d : (ZMod (paramLcm k))ˣ,
        (∑ i : Fin M,
          (((((d : ZMod (paramLcm k)) - 1).val.gcd (2 * k i) : ℝ) - 1) /
            (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ))
      = ∑ d : (ZMod (paramLcm k))ˣ, G (f d) := Finset.sum_congr rfl fun d _ ↦ hcongr d
    _ = ∑ g ∈ D_even, ∑ d ∈ Finset.univ with f d = g, G (f d) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    _ = ∑ g ∈ D_even, G g * (shiftedUnitGcdCount (paramLcm k) g : ℝ) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hsum : ∑ d ∈ Finset.univ with f d = g, G (f d) =
            ∑ _d ∈ Finset.univ with f _d = g, G g :=
          Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_comm, shiftedUnitGcdCount_def]
        congr 2
        have hset : ({u : (ZMod (paramLcm k))ˣ |
            ((u : ZMod (paramLcm k)) - 1).val.gcd (paramLcm k) = g} :
            Set (ZMod (paramLcm k))ˣ) =
            ((Finset.univ.filter fun u : (ZMod (paramLcm k))ˣ ↦ f u = g : Finset _) :
              Set _) := by
          ext u; simp [f]
        rw [hset, Set.ncard_coe_finset]
    _ = ∑ g ∈ (paramLcm k).divisors, G g * (shiftedUnitGcdCount (paramLcm k) g : ℝ) := hsum_even

/-- Prime-power factored divisor sum expansion for $G(k_1, \dots, k_M)$. -/
theorem avgRunningTimeFactor_eq_sum_divisors_prod {M : ℕ} (hm : 1 ≤ M)
    (k : Fin M → ℕ) (hk : ∀ i, 1 ≤ k i) :
    avgRunningTimeFactor k =
      (Nat.totient (paramLcm k) : ℝ)⁻¹ *
        ∑ g ∈ (paramLcm k).divisors,
          (∑ i : Fin M,
            (((g.gcd (2 * k i) : ℝ) - 1) / (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ)) *
            ∏ p ∈ (paramLcm k).primeFactors,
              (shiftedUnitGcdCount (p ^ ((paramLcm k).factorization p))
                (g.gcd (p ^ ((paramLcm k).factorization p))) : ℝ) := by
  rw [avgRunningTimeFactor_eq_sum_divisors hm k hk]
  have hl_pos : 1 ≤ paramLcm k := by
    rw [paramLcm_def]
    have hl_ne : Finset.univ.lcm (fun i : Fin M ↦ 2 * k i) ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]; intro i _; have := hk i; omega
    exact Nat.pos_of_ne_zero hl_ne
  congr 1
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [shiftedUnitGcdCount_eq_prod_primeFactors hl_pos (Nat.dvd_of_mem_divisors hg), Nat.cast_prod]

/-- Normalization $G(1) = 1$ for a single machine with $k_1 = 1$. -/
theorem avgRunningTimeFactor_one : avgRunningTimeFactor (fun _ : Fin 1 ↦ 1) = 1 := by
  have hl : paramLcm (fun _ : Fin 1 ↦ 1) = 2 := by
    rw [paramLcm_def]; simp [Finset.univ_unique]
  rw [avgRunningTimeFactor_def, hl]
  have huniv : ∑' d : (ZMod 2)ˣ,
      (∑ i : Fin 1,
        (((((d : ZMod 2) - 1).val.gcd (2 * 1) : ℝ) - 1) /
          (Real.logb 2 (2 * ((1 : ℕ) : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [tsum_fintype, Fintype.sum_unique]
    have hdef : (default : (ZMod 2)ˣ) = 1 := Subsingleton.elim _ _
    have hlog : Real.logb 2 (2 * ((1 : ℕ) : ℝ)) = 1 := by simp
    rw [hdef, hlog]; simp; norm_num
  rw [huniv, Nat.totient_two]; norm_num

/-- Single-machine divisor sum formula for $G(k)$ with $k \ge 1$. -/
theorem avgRunningTimeFactor_fin_one {k : ℕ} (hk : 1 ≤ k) :
    avgRunningTimeFactor (fun _ : Fin 1 ↦ k) =
      (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) *
        ∑ g ∈ (2 * k).divisors,
          ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * k) g : ℝ) := by
  have hl : paramLcm (fun _ : Fin 1 ↦ k) = 2 * k := by
    rw [paramLcm_def]; simp [Finset.univ_unique]
  rw [avgRunningTimeFactor_eq_sum_divisors (by decide) (fun _ : Fin 1 ↦ k) (fun _ ↦ hk), hl]
  have hlog_pos : 0 < Real.logb 2 (2 * (k : ℝ)) := by
    apply Real.logb_pos (by norm_num)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog_sq : ((Real.logb 2 (2 * (k : ℝ)) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) =
      Real.logb 2 (2 * (k : ℝ)) := by
    have hl0 : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := hlog_pos.le
    rw [← Real.rpow_natCast (Real.logb 2 (2 * (k : ℝ))) 2,
      ← Real.rpow_neg hl0, ← Real.rpow_mul hl0]
    norm_num
  have hsum : ∑ g ∈ (2 * k).divisors,
      (∑ i : Fin 1,
        (((g.gcd (2 * k) : ℝ) - 1) / (Real.logb 2 (2 * (k : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ)) *
        (shiftedUnitGcdCount (2 * k) g : ℝ) =
      Real.logb 2 (2 * (k : ℝ)) *
        ∑ g ∈ (2 * k).divisors,
          ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * k) g : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg_nonneg : 0 ≤ (g : ℝ) - 1 := by
      have : (1 : ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors hg
      linarith
    have hinv_nonneg : 0 ≤ (Real.logb 2 (2 * (k : ℝ)) ^ 2)⁻¹ := by positivity
    simp only [Finset.univ_unique, Finset.sum_singleton,
      Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hg)]
    rw [div_eq_mul_inv, Real.mul_rpow hg_nonneg hinv_nonneg, hlog_sq]
    ring
  rw [hsum]; ring

private lemma shiftedUnitGcdCount_two_mul_two {k : ℕ} (hk : 1 ≤ k) :
    (shiftedUnitGcdCount (2 * k) 2 : ℝ) =
      (Nat.totient k : ℝ) * ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) := by
  have hk0 : k ≠ 0 := by omega
  have h2k_pos : 1 ≤ 2 * k := by omega
  have h2k0 : 2 * k ≠ 0 := by omega
  have h2_dvd : 2 ∣ 2 * k := dvd_mul_right 2 k
  rw [shiftedUnitGcdCount_eq_prod_primeFactors h2k_pos h2_dvd, Nat.cast_prod]
  have h2_mem : 2 ∈ (2 * k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, h2k0⟩
  rw [← Finset.mul_prod_erase (2 * k).primeFactors _ h2_mem]
  have h2k_pf : (2 * k).primeFactors.erase 2 = k.primeFactors.erase 2 := by
    rw [Nat.primeFactors_mul (by decide) hk0, Nat.Prime.primeFactors Nat.prime_two]
    ext p; simp
  have he2 : 1 ≤ (2 * k).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two h2k0 h2_dvd
  have h2_term : shiftedUnitGcdCount (2 ^ (2 * k).factorization 2)
      (Nat.gcd 2 (2 ^ (2 * k).factorization 2)) = Nat.totient (2 ^ (k.factorization 2)) := by
    have hdvd2 : 2 ∣ 2 ^ (2 * k).factorization 2 := dvd_pow_self 2 (by omega)
    rw [Nat.gcd_eq_left hdvd2, shiftedUnitGcdCount_prime_pow Nat.prime_two he2 hdvd2,
      ite_eq_right (by decide), Nat.factorization_mul (by decide) hk0, Finsupp.coe_add,
      Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two, pow_add, pow_one,
      Nat.mul_div_cancel_left _ (by decide)]
  have hodd_term : ∀ p ∈ k.primeFactors.erase 2,
      (shiftedUnitGcdCount (p ^ (2 * k).factorization p)
        (Nat.gcd 2 (p ^ (2 * k).factorization p)) : ℝ) =
        (Nat.totient (p ^ k.factorization p) : ℝ) * (1 - 1 / ((p : ℝ) - 1)) := by
    intro p hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ k.primeFactors := (Finset.mem_erase.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have he_pos : 1 ≤ k.factorization p :=
      hp_prime.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hnot_dvd2 : ¬ p ∣ 2 := fun h ↦
      hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp_prime.ne_one)
    have hfac_eq : (2 * k).factorization p = k.factorization p := by
      rw [Nat.factorization_mul (by decide) hk0, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot_dvd2, zero_add]
    have hcop2 : Nat.gcd 2 (p ^ k.factorization p) = 1 := by
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_pow_right_iff he_pos,
        Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
      exact hnot_dvd2
    rw [hfac_eq, hcop2, shiftedUnitGcdCount_prime_pow hp_prime he_pos (one_dvd _)]
    have hite : (if (1 : ℕ) = 1 then
        (p ^ k.factorization p).totient - p ^ (k.factorization p - 1)
        else (p ^ k.factorization p / 1).totient) =
        (p ^ k.factorization p).totient - p ^ (k.factorization p - 1) := by simp
    rw [hite]
    have htot : Nat.totient (p ^ k.factorization p) =
        p ^ (k.factorization p - 1) * (p - 1) := Nat.totient_prime_pow hp_prime he_pos
    have hle : p ^ (k.factorization p - 1) ≤ Nat.totient (p ^ k.factorization p) := by
      rw [htot]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.cast_sub hle, htot, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3
      linarith
    field_simp [hp1_ne]
  rw [h2_term, h2k_pf]
  calc
    (Nat.totient (2 ^ k.factorization 2) : ℝ) *
        ∏ p ∈ k.primeFactors.erase 2,
          (shiftedUnitGcdCount (p ^ (2 * k).factorization p)
            (Nat.gcd 2 (p ^ (2 * k).factorization p)) : ℝ)
      = (Nat.totient (2 ^ k.factorization 2) : ℝ) *
          ∏ p ∈ k.primeFactors.erase 2,
            ((Nat.totient (p ^ k.factorization p) : ℝ) * (1 - 1 / ((p : ℝ) - 1))) := by
        congr 1; refine Finset.prod_congr rfl hodd_term
    _ = ((Nat.totient (2 ^ k.factorization 2) : ℝ) *
          ∏ p ∈ k.primeFactors.erase 2, (Nat.totient (p ^ k.factorization p) : ℝ)) *
          ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = (Nat.totient k : ℝ) * ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) := by
        congr 1; norm_cast
        have htot_k :
            Nat.totient k = ∏ p ∈ k.primeFactors, Nat.totient (p ^ k.factorization p) := by
          rw [Nat.totient_eq_prod_factorization hk0, Nat.prod_factorization_eq_prod_primeFactors]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have he_pos := hp_prime.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp)
          exact (Nat.totient_prime_pow hp_prime he_pos).symm
        rw [htot_k]
        by_cases h2k : 2 ∈ k.primeFactors
        · exact Finset.mul_prod_erase k.primeFactors
            (fun p ↦ Nat.totient (p ^ k.factorization p)) h2k
        · have hf2 : k.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2k
          rw [hf2, pow_zero, Nat.totient_one, one_mul, Finset.erase_eq_of_notMem h2k]

/-- Product lower bound on $G(k)$ from the $g = 2$ divisor summand for $k \ge 1$. -/
theorem avgRunningTimeFactor_fin_one_ge_prod {k : ℕ} (hk : 1 ≤ k) :
    (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) * (Nat.totient k : ℝ) *
      ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) ≤
      avgRunningTimeFactor (fun _ : Fin 1 ↦ k) := by
  rw [avgRunningTimeFactor_fin_one hk]
  have h2_mem : 2 ∈ (2 * k).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right 2 k, by omega⟩
  have hterm_nonneg : ∀ g ∈ (2 * k).divisors,
      0 ≤ ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * k) g : ℝ) := fun g hg ↦ by
    have hg1 : 0 ≤ (g : ℝ) - 1 := by
      have : (1 : ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors hg
      linarith
    positivity
  have hle_sum : (shiftedUnitGcdCount (2 * k) 2 : ℝ) ≤
      ∑ g ∈ (2 * k).divisors,
        ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * k) g : ℝ) := by
    have hsingle := Finset.single_le_sum hterm_nonneg h2_mem
    have h2val : (((2 : ℕ) : ℝ) - 1) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
    rw [h2val, one_mul] at hsingle; exact hsingle
  have hpref_nonneg : 0 ≤ Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ) := by
    have hlog : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := by
      refine Real.logb_nonneg (by norm_num) ?_
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    positivity
  calc
    (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) * (Nat.totient k : ℝ) *
        ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1))
      = (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) *
          (shiftedUnitGcdCount (2 * k) 2 : ℝ) := by rw [shiftedUnitGcdCount_two_mul_two hk]; ring
    _ ≤ (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) *
          ∑ g ∈ (2 * k).divisors,
            ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * k) g : ℝ) :=
        mul_le_mul_of_nonneg_left hle_sum hpref_nonneg

/-- Half-factor product lower bound on $G(k)$ for $k \ge 1$. -/
theorem avgRunningTimeFactor_fin_one_ge_half_prod {k : ℕ} (hk : 1 ≤ k) :
    (Real.logb 2 (2 * (k : ℝ)) / 2) *
      ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) ≤
      avgRunningTimeFactor (fun _ : Fin 1 ↦ k) := by
  have hprod_nonneg : 0 ≤ ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by have := hp_prime.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have : 1 / ((p : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (2 * (k : ℝ)) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have htot_pos : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hhalf : (1 / 2 : ℝ) ≤ (Nat.totient k : ℝ) / (Nat.totient (2 * k) : ℝ) := by
    rcases Nat.even_or_odd k with heven | hodd
    · rw [Nat.totient_two_mul_of_even heven, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [htot_pos.ne']; norm_num
    · rw [Nat.totient_two_mul_of_odd hodd, div_self htot_pos.ne']; norm_num
  calc
    (Real.logb 2 (2 * (k : ℝ)) / 2) * ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1))
      = Real.logb 2 (2 * (k : ℝ)) * (1 / 2 : ℝ) *
          ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) := by ring
    _ ≤ Real.logb 2 (2 * (k : ℝ)) * ((Nat.totient k : ℝ) / (Nat.totient (2 * k) : ℝ)) *
          ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hlog_nonneg) hprod_nonneg
    _ = (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) * (Nat.totient k : ℝ) *
          ∏ p ∈ k.primeFactors.erase 2, (1 - 1 / ((p : ℝ) - 1)) := by ring
    _ ≤ avgRunningTimeFactor (fun _ : Fin 1 ↦ k) := avgRunningTimeFactor_fin_one_ge_prod hk

/-! ### 3. Optimality of $k = 1$ for One Machine -/

private lemma nat_eq_logb_two_pow (n : ℕ) : (n : ℝ) = Real.logb 2 ((2 ^ n : ℕ) : ℝ) := by
  push_cast; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

private lemma nat_lt_logb_two_of_pow_lt {n : ℕ} {x : ℝ} (h : ((2 ^ n : ℕ) : ℝ) < x) :
    (n : ℝ) < Real.logb 2 x := by
  rw [nat_eq_logb_two_pow n]; exact Real.logb_lt_logb (by norm_num) (by positivity) h

private lemma nat_le_logb_two_of_pow_le {n : ℕ} {x : ℝ} (h : ((2 ^ n : ℕ) : ℝ) ≤ x) :
    (n : ℝ) ≤ Real.logb 2 x := by
  rw [nat_eq_logb_two_pow n]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h

private noncomputable def wallisProd (t : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 t, (2 * (j : ℝ)) / (2 * (j : ℝ) - 1)

private lemma wallisProd_succ (t : ℕ) :
    wallisProd (t + 1) = wallisProd t * (2 * ((t : ℝ) + 1)) / (2 * ((t : ℝ) + 1) - 1) := by
  rw [wallisProd, wallisProd, Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1)]
  push_cast; ring

private lemma wallisProd_sq_le {t : ℕ} (ht : 1 ≤ t) : wallisProd t ^ 2 ≤ 4 * (t : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base => rw [wallisProd_succ, show wallisProd 0 = 1 by simp [wallisProd]]; norm_num
  | succ t ht ih =>
    rw [wallisProd_succ, mul_div_assoc, mul_pow, div_pow]
    have ht_real : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hden_pos : 0 < (2 * ((t : ℝ) + 1) - 1) ^ 2 := by nlinarith
    calc
      wallisProd t ^ 2 * ((2 * ((t : ℝ) + 1)) ^ 2 / (2 * ((t : ℝ) + 1) - 1) ^ 2)
        ≤ (4 * (t : ℝ)) * ((2 * ((t : ℝ) + 1)) ^ 2 / (2 * ((t : ℝ) + 1) - 1) ^ 2) := by gcongr
      _ ≤ 4 * ((t : ℝ) + 1) := by rw [mul_div_assoc', div_le_iff₀ hden_pos]; nlinarith
      _ = 4 * ((t + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma wallisProd_le_two_sqrt {t : ℕ} (ht : 1 ≤ t) : wallisProd t ≤ 2 * Real.sqrt t := by
  have hsq : wallisProd t ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; linarith [wallisProd_sq_le ht]
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def oddPrimeFactorInv (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)

private lemma oddPrimeFactorInv_pos {S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p) :
    0 < oddPrimeFactorInv S := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hS p hp
  exact div_pos (by linarith) (by linarith)

private lemma oddPrimeFactorInv_mul_prod_eq_one {S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p) :
    oddPrimeFactorInv S * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) = 1 := by
  rw [oddPrimeFactorInv, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hS p hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [h1, h2]; ring

private lemma oddPrimeFactorInv_le_wallisProd {S : Finset ℕ} {t : ℕ}
    (hS : ∀ p ∈ S, Odd p ∧ 3 ≤ p ∧ p ≤ 2 * t + 1) :
    oddPrimeFactorInv S ≤ wallisProd t := by
  let f : ℕ → ℕ := fun p ↦ (p - 1) / 2
  have hinj : Set.InjOn f S := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases hS p₁ hp₁ with ⟨⟨k₁, hk₁⟩, hp1, _⟩; rcases hS p₂ hp₂ with ⟨⟨k₂, hk₂⟩, hp2, _⟩
    have hf1 : f p₁ = k₁ := by dsimp [f]; omega
    have hf2 : f p₂ = k₂ := by dsimp [f]; omega
    rw [hf1, hf2] at heq; omega
  have hsub : S.image f ⊆ Finset.Icc 1 t := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    rcases hS p hp with ⟨⟨k, hk⟩, hp_ge, hp_le⟩
    rw [Finset.mem_Icc]; dsimp [f]; omega
  have hprod_eq : oddPrimeFactorInv S =
      ∏ j ∈ S.image f, (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
    rw [oddPrimeFactorInv, Finset.prod_image (fun p₁ hp₁ p₂ hp₂ heq ↦ hinj hp₁ hp₂ heq)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rcases hS p hp with ⟨⟨k, hk⟩, hp_ge, _⟩
    have hcast : 2 * (f p : ℝ) + 1 = (p : ℝ) := by
      exact_mod_cast (by dsimp [f]; omega : 2 * f p + 1 = p)
    have hf : (f p : ℝ) = ((p : ℝ) - 1) / 2 := by linarith
    rw [hf]; ring
  rw [hprod_eq, wallisProd]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    have hj1 : (1 : ℝ) ≤ f p := by
      have := (hS p hp).2.1; exact_mod_cast (by dsimp [f]; omega : 1 ≤ f p)
    exact div_nonneg (by linarith) (by linarith)
  · intro j hj _
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [one_le_div (by linarith)]; linarith

private lemma sum_logb_two_prime_eq {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) :
    ∑ p ∈ S, Real.logb 2 (p : ℝ) = Real.logb 2 (∏ p ∈ S, (p : ℝ)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert q S' hq ih =>
    have hq_pos : (q : ℝ) ≠ 0 := by have := hS q (Finset.mem_insert_self q S'); positivity
    have hS'_ne : (∏ p ∈ S', (p : ℝ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro p hp
      have := hS p (Finset.mem_insert_of_mem hp); positivity
    rw [Finset.sum_insert hq, Finset.prod_insert hq, Real.logb_mul hq_pos hS'_ne,
      ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp))]

private lemma eq_singleton_three_of_odd_lt_five {S : Finset ℕ} (hne : S.Nonempty)
    (hodd : ∀ p ∈ S, Odd p ∧ 3 ≤ p) (hlt : ∀ p ∈ S, p < 5) : S = {3} := by
  ext p; rw [Finset.mem_singleton]
  constructor
  · intro hp; rcases hodd p hp with ⟨⟨k, hk⟩, h3⟩; have := hlt p hp; omega
  · rintro rfl; obtain ⟨p, hp⟩ := hne
    rcases hodd p hp with ⟨⟨k, hk⟩, h3⟩; have := hlt p hp
    have hp3 : p = 3 := by omega
    exact hp3 ▸ hp

private lemma two_mul_oddPrimeFactorInv_lt_two_add_sum_logb {S : Finset ℕ}
    (hS : ∀ p ∈ S, Odd p ∧ 3 ≤ p) (h5 : ∃ p ∈ S, 5 ≤ p) :
    2 * oddPrimeFactorInv S < 2 + ∑ p ∈ S, Real.logb 2 (p : ℝ) := by
  classical
  induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    have hS_ne : S.Nonempty := by rcases h5 with ⟨p, hp, _⟩; exact ⟨p, hp⟩
    let q := S.max' hS_ne
    have hq_mem : q ∈ S := Finset.max'_mem S hS_ne
    have hq_ge5 : 5 ≤ q := by rcases h5 with ⟨p, hp, hp5⟩; exact hp5.trans (Finset.le_max' S p hp)
    let S' := S.erase q
    have hS_eq : S = insert q S' := (Finset.insert_erase hq_mem).symm
    have hq_not : q ∉ S' := Finset.notMem_erase q S
    have hS'_sub : ∀ p ∈ S', Odd p ∧ 3 ≤ p := fun p hp ↦ hS p (Finset.erase_subset q S hp)
    by_cases h5' : ∃ p ∈ S', 5 ≤ p
    · rcases h5' with ⟨p0, hp0_mem, hp0_ge5⟩
      have hp0_lt_q : p0 < q := lt_of_le_of_ne
        (Finset.le_max' S p0 (Finset.erase_subset q S hp0_mem)) (Finset.mem_erase.mp hp0_mem).1
      rcases (hS q hq_mem).1 with ⟨kq, hkq⟩
      rcases (hS p0 (Finset.erase_subset q S hp0_mem)).1 with ⟨kp, hkp⟩
      have hq_ge7 : 7 ≤ q := by omega
      let t := (q - 1) / 2
      have ht_ge3 : 3 ≤ t := by dsimp [t]; omega
      have hq_eq_t : q = 2 * t + 1 := by dsimp [t]; omega
      have hS'_bound : ∀ p ∈ S', Odd p ∧ 3 ≤ p ∧ p ≤ 2 * (t - 1) + 1 := fun p hp ↦ by
        rcases hS'_sub p hp with ⟨⟨kp', hkp'⟩, hp_ge3⟩
        have hp_lt_q : p < q := lt_of_le_of_ne
          (Finset.le_max' S p (Finset.erase_subset q S hp)) (Finset.mem_erase.mp hp).1
        exact ⟨⟨kp', hkp'⟩, hp_ge3, by omega⟩
      have hB'_le : oddPrimeFactorInv S' ≤ 2 * Real.sqrt ((t - 1 : ℕ) : ℝ) :=
        (oddPrimeFactorInv_le_wallisProd hS'_bound).trans (wallisProd_le_two_sqrt (by omega))
      have hB'_ih : 2 * oddPrimeFactorInv S' < 2 + ∑ p ∈ S', Real.logb 2 (p : ℝ) :=
        ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem hq_mem) hS'_sub ⟨p0, hp0_mem, hp0_ge5⟩ rfl
      have hB_eq : oddPrimeFactorInv S =
          oddPrimeFactorInv S' * (((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
        rw [hS_eq, oddPrimeFactorInv, Finset.prod_insert hq_not, mul_comm]; rfl
      have hdiff_lt : 2 * oddPrimeFactorInv S - 2 * oddPrimeFactorInv S' < 2 := by
        have hq_real : (q : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast hq_eq_t
        have hq2_pos : 0 < (q : ℝ) - 2 := by
          have : (7 : ℝ) ≤ q := by exact_mod_cast hq_ge7
          linarith
        have ht_real : (3 : ℝ) ≤ t := by exact_mod_cast ht_ge3
        have hsqrt_lt : 2 * Real.sqrt ((t - 1 : ℕ) : ℝ) < 2 * (t : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
          have hsq : (2 * Real.sqrt ((t : ℝ) - 1)) ^ 2 < (2 * (t : ℝ) - 1) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
        have hq_id : ((q : ℝ) - 1) / ((q : ℝ) - 2) - 1 = 1 / ((q : ℝ) - 2) := by
          field_simp [hq2_pos.ne']; ring
        calc
          2 * oddPrimeFactorInv S - 2 * oddPrimeFactorInv S'
            = (2 * oddPrimeFactorInv S') * (((q : ℝ) - 1) / ((q : ℝ) - 2) - 1) := by
              rw [hB_eq]; ring
          _ = (2 * oddPrimeFactorInv S') / ((q : ℝ) - 2) := by rw [hq_id]; ring
          _ ≤ (4 * Real.sqrt ((t - 1 : ℕ) : ℝ)) / ((q : ℝ) - 2) :=
              div_le_div_of_nonneg_right (by linarith [hB'_le]) hq2_pos.le
          _ = (4 * Real.sqrt ((t - 1 : ℕ) : ℝ)) / (2 * (t : ℝ) - 1) := by rw [hq_real]; ring_nf
          _ < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hlog_q : (2 : ℝ) < Real.logb 2 (q : ℝ) :=
        nat_lt_logb_two_of_pow_lt (n := 2) (by norm_num; exact_mod_cast (by omega : 4 < q))
      nth_rw 2 [hS_eq]; rw [Finset.sum_insert hq_not]; linarith
    · push Not at h5'
      by_cases hS'_empty : S' = ∅
      · have hS_sing : S = {q} := by rw [hS_eq, hS'_empty]; simp
        rw [hS_sing, oddPrimeFactorInv, Finset.prod_singleton, Finset.sum_singleton]
        have hq_real : (5 : ℝ) ≤ q := by exact_mod_cast hq_ge5
        have hleft : 2 * (((q : ℝ) - 1) / ((q : ℝ) - 2)) ≤ 8 / 3 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h2 : (2 : ℝ) < Real.logb 2 (q : ℝ) :=
          nat_lt_logb_two_of_pow_lt (n := 2) (by norm_num; linarith)
        linarith
      · have hS'_ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'_empty
        have hS'_eq3 : S' = {3} := eq_singleton_three_of_odd_lt_five hS'_ne hS'_sub h5'
        have hq_ne3 : 3 ≠ q := by omega
        have h3_not : (3 : ℕ) ∉ ({q} : Finset ℕ) := by simp [hq_ne3]
        have hS_pair : S = {3, q} := by rw [hS_eq, hS'_eq3, Finset.pair_comm]
        rw [hS_pair, oddPrimeFactorInv, Finset.prod_insert h3_not, Finset.prod_singleton,
          Finset.sum_insert h3_not, Finset.sum_singleton,
          show (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = 2 by norm_num]
        have h2eq : (2 : ℝ) = Real.logb 2 ((2 ^ 2 : ℕ) : ℝ) := by simpa using nat_eq_logb_two_pow 2
        by_cases hq5 : q = 5
        · rw [hq5, show 2 * (2 * ((((5 : ℕ) : ℝ) - 1) / (((5 : ℕ) : ℝ) - 2))) = 16 / 3 by norm_num]
          have hsum_log : 2 + (Real.logb 2 ((3 : ℕ) : ℝ) + Real.logb 2 ((5 : ℕ) : ℝ)) =
              Real.logb 2 60 := by
            nth_rw 1 [h2eq]; push_cast
            rw [← Real.logb_mul (by norm_num) (by norm_num),
              ← Real.logb_mul (by norm_num) (by norm_num)]
            norm_num
          have h16 : (16 : ℝ) < 3 * Real.logb 2 60 := by
            have hlog := nat_lt_logb_two_of_pow_lt (by norm_num : ((2 ^ 16 : ℕ) : ℝ) < (60 ^ 3 : ℕ))
            rw [show ((60 ^ 3 : ℕ) : ℝ) = (60 : ℝ) ^ (3 : ℕ) by push_cast; norm_num,
              Real.logb_pow] at hlog
            norm_num at hlog
            linarith
          rw [hsum_log]; linarith
        · rcases (hS q hq_mem).1 with ⟨kq, hkq⟩
          have hq_ge7 : 7 ≤ q := by omega
          have hq_real : (7 : ℝ) ≤ q := by exact_mod_cast hq_ge7
          have hleft : 2 * (2 * (((q : ℝ) - 1) / ((q : ℝ) - 2))) ≤ 24 / 5 := by
            rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hsum_log : 2 + (Real.logb 2 ((3 : ℕ) : ℝ) + Real.logb 2 (q : ℝ)) =
              Real.logb 2 (12 * (q : ℝ)) := by
            nth_rw 1 [h2eq]; push_cast
            rw [← Real.logb_mul (by norm_num) (by positivity),
              ← Real.logb_mul (by norm_num) (by positivity)]
            ring_nf
          have h5lt : (5 : ℝ) < Real.logb 2 (12 * (q : ℝ)) :=
            nat_lt_logb_two_of_pow_lt (n := 5) (by norm_num; linarith)
          rw [hsum_log]; linarith

private lemma avgRunningTimeFactor_two_gt_one :
    1 < avgRunningTimeFactor (fun _ : Fin 1 ↦ 2) := by
  rw [avgRunningTimeFactor_fin_one (by decide)]
  have hdiv4 : (2 * 2 : ℕ).divisors = {1, 2, 4} := by decide
  have hlog4 : Real.logb 2 (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show 2 * ((2 : ℕ) : ℝ) = ((2 ^ 2 : ℕ) : ℝ) by norm_num, ← nat_eq_logb_two_pow 2]; norm_num
  have htot4 : Nat.totient (2 * 2) = 2 := by decide
  have hpsi4_1 : shiftedUnitGcdCount 4 1 = 0 := shiftedUnitGcdCount_two_pow_one (e := 2) (by decide)
  have hpsi4_2 : shiftedUnitGcdCount 4 2 = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      shiftedUnitGcdCount_prime_pow Nat.prime_two (by decide) (by decide)]; decide
  have hpsi4_4 : shiftedUnitGcdCount 4 4 = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      shiftedUnitGcdCount_prime_pow Nat.prime_two (by decide) (by decide)]; decide
  rw [hlog4, htot4, Nat.cast_ofNat, div_self (by norm_num), one_mul, hdiv4,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [hpsi4_1, hpsi4_2, hpsi4_4]; positivity

private lemma avgRunningTimeFactor_six_gt_one :
    1 < avgRunningTimeFactor (fun _ : Fin 1 ↦ 6) := by
  rw [avgRunningTimeFactor_fin_one (by decide)]
  have htot12 : Nat.totient (2 * 6) = 4 := by decide
  have h2_mem : 2 ∈ (2 * 6 : ℕ).divisors := by decide
  have h4_mem_erase : 4 ∈ ((2 * 6 : ℕ).divisors.erase 2) :=
    Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have hterm_nonneg : ∀ g ∈ (2 * 6 : ℕ).divisors,
      0 ≤ ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount 12 g : ℝ) := fun g hg ↦ by
    have hg1 : 0 ≤ (g : ℝ) - 1 := by
      have : (1 : ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors hg
      linarith
    positivity
  have h3_1 : shiftedUnitGcdCount 3 1 = 1 := by
    rw [show (3 : ℕ) = 3 ^ 1 by norm_num,
      shiftedUnitGcdCount_prime_pow Nat.prime_three (by decide) (by decide)]; decide
  have hpsi12_2 : shiftedUnitGcdCount 12 2 = 1 := by
    have hm := shiftedUnitGcdCount_mul_of_coprime (n := 4) (m := 3) (g := 2)
      (by decide) (by decide) (by decide) (by decide)
    have h4 : shiftedUnitGcdCount 4 2 = 1 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        shiftedUnitGcdCount_prime_pow Nat.prime_two (by decide) (by decide)]; decide
    simpa [h4, h3_1] using hm
  have hpsi12_4 : shiftedUnitGcdCount 12 4 = 1 := by
    have hm := shiftedUnitGcdCount_mul_of_coprime (n := 4) (m := 3) (g := 4)
      (by decide) (by decide) (by decide) (by decide)
    have h4 : shiftedUnitGcdCount 4 4 = 1 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        shiftedUnitGcdCount_prime_pow Nat.prime_two (by decide) (by decide)]; decide
    simpa [h4, h3_1] using hm
  have hsum_ge : 1 + ((4 : ℝ) - 1) ^ (-(1 / 2 : ℝ)) ≤
      ∑ g ∈ (2 * 6 : ℕ).divisors,
        ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * 6) g : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h2_mem]
    have h2_term : ((2 : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * 6) 2 : ℝ) = 1 := by
      norm_num [hpsi12_2]
    have h4_term : ((4 : ℝ) - 1) ^ (-(1 / 2 : ℝ)) ≤
        ∑ g ∈ (2 * 6 : ℕ).divisors.erase 2,
          ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * 6) g : ℝ) := by
      have hsingle := Finset.single_le_sum
        (fun g hg ↦ hterm_nonneg g (Finset.erase_subset 2 _ hg)) h4_mem_erase
      simpa [hpsi12_4] using hsingle
    linarith
  have hsqrt3 : (1 / 2 : ℝ) < ((4 : ℝ) - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hlog12 : (3 : ℝ) < Real.logb 2 (2 * ((6 : ℕ) : ℝ)) :=
    nat_lt_logb_two_of_pow_lt (n := 3) (by norm_num)
  rw [htot12, Nat.cast_ofNat]
  have h32 : (3 / 2 : ℝ) <
      ∑ g ∈ (2 * 6 : ℕ).divisors,
        ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * 6) g : ℝ) := by linarith
  calc
    (1 : ℝ) < (3 / 4 : ℝ) * (3 / 2 : ℝ) := by norm_num
    _ < (Real.logb 2 (2 * ((6 : ℕ) : ℝ)) / 4) *
          ∑ g ∈ (2 * 6 : ℕ).divisors,
            ((g : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (shiftedUnitGcdCount (2 * 6) g : ℝ) := by gcongr

private lemma avgRunningTimeFactor_one_lt_of_prime_ge_five {k : ℕ} (hk : 2 ≤ k)
    (h5 : ∃ p ∈ k.primeFactors.erase 2, 5 ≤ p) :
    1 < avgRunningTimeFactor (fun _ : Fin 1 ↦ k) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  let S := k.primeFactors.erase 2
  have hS_odd3 : ∀ p ∈ S, Odd p ∧ 3 ≤ p := fun p hp ↦ by
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have := hp_prime.two_le; exact ⟨hp_prime.odd_of_ne_two hp_ne2, by omega⟩
  have hS_pos : ∀ p ∈ S, 1 ≤ p := fun p hp ↦ by have := (hS_odd3 p hp).2; omega
  have hB_pos : 0 < oddPrimeFactorInv S := oddPrimeFactorInv_pos (fun p hp ↦ (hS_odd3 p hp).2)
  have hB_inv : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) = (oddPrimeFactorInv S)⁻¹ :=
    eq_inv_of_mul_eq_one_right (oddPrimeFactorInv_mul_prod_eq_one (fun p hp ↦ (hS_odd3 p hp).2))
  have hB_lt : 2 * oddPrimeFactorInv S < 2 + ∑ p ∈ S, Real.logb 2 (p : ℝ) :=
    two_mul_oddPrimeFactorInv_lt_two_add_sum_logb hS_odd3 h5
  have hsum_nonneg : 0 ≤ ∑ p ∈ S, Real.logb 2 (p : ℝ) :=
    Finset.sum_nonneg fun p hp ↦ Real.logb_nonneg (by norm_num) (by
      have : (3 : ℝ) ≤ p := by exact_mod_cast (hS_odd3 p hp).2
      linarith)
  rcases Nat.even_or_odd k with heven | hodd
  · have h2_mem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven.two_dvd, hk0⟩
    have hdvd_k : 2 * ∏ p ∈ S, p ∣ k := by
      have hprod_eq : 2 * ∏ p ∈ S, p = ∏ p ∈ k.primeFactors, p :=
        Finset.mul_prod_erase k.primeFactors (fun x ↦ x) h2_mem
      rw [hprod_eq]
      exact Nat.prod_primeFactors_dvd k
    have hlog_ge : 2 + ∑ p ∈ S, Real.logb 2 (p : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
      rw [sum_logb_two_prime_eq hS_pos]
      have h2eq : (2 : ℝ) = Real.logb 2 ((2 ^ 2 : ℕ) : ℝ) := by simpa using nat_eq_logb_two_pow 2
      have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
        Finset.prod_pos fun p hp ↦ by have := (hS_odd3 p hp).2; positivity
      nth_rw 1 [h2eq]; rw [← Real.logb_mul (by positivity) hprod_pos.ne']
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have h4le : ((4 * ∏ p ∈ S, p : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast (by have := Nat.le_of_dvd (by omega : 0 < k) hdvd_k; omega :
          4 * ∏ p ∈ S, p ≤ 2 * k)
      push_cast at h4le ⊢; exact h4le
    have h1 : 2 * oddPrimeFactorInv S < Real.logb 2 (2 * (k : ℝ)) := lt_of_lt_of_le hB_lt hlog_ge
    have hlt_one : 1 < (Real.logb 2 (2 * (k : ℝ)) / 2) * (oddPrimeFactorInv S)⁻¹ := calc
      1 = (2 * oddPrimeFactorInv S / 2) * (oddPrimeFactorInv S)⁻¹ := by field_simp [hB_pos.ne']
      _ < (Real.logb 2 (2 * (k : ℝ)) / 2) * (oddPrimeFactorInv S)⁻¹ := by gcongr
    rw [← hB_inv] at hlt_one
    exact hlt_one.trans_le (avgRunningTimeFactor_fin_one_ge_half_prod hk1)
  · have hS_eq : S = k.primeFactors := Finset.erase_eq_of_notMem fun h2 ↦
      hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h2)
    have hdvd_k : ∏ p ∈ S, p ∣ k := by rw [hS_eq]; exact Nat.prod_primeFactors_dvd k
    have hlog_ge : 1 + ∑ p ∈ S, Real.logb 2 (p : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by
      rw [sum_logb_two_prime_eq hS_pos]
      have h1eq : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
        Finset.prod_pos fun p hp ↦ by have := (hS_odd3 p hp).2; positivity
      nth_rw 1 [h1eq]; rw [← Real.logb_mul (by positivity) hprod_pos.ne']
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have h2le : ((2 * ∏ p ∈ S, p : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast (by have := Nat.le_of_dvd (by omega : 0 < k) hdvd_k; omega :
          2 * ∏ p ∈ S, p ≤ 2 * k)
      push_cast at h2le ⊢; exact h2le
    have hB_lt_log : oddPrimeFactorInv S < Real.logb 2 (2 * (k : ℝ)) := by linarith
    have htot_pos : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hlt_one : 1 <
        (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) * (Nat.totient k : ℝ) *
          ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
      rw [Nat.totient_two_mul_of_odd hodd, div_mul_cancel₀ _ htot_pos.ne', hB_inv]
      calc
        1 = oddPrimeFactorInv S * (oddPrimeFactorInv S)⁻¹ := (mul_inv_cancel₀ hB_pos.ne').symm
        _ < Real.logb 2 (2 * (k : ℝ)) * (oddPrimeFactorInv S)⁻¹ := by gcongr
    exact hlt_one.trans_le (avgRunningTimeFactor_fin_one_ge_prod hk1)

/-- Strict optimality $G(1) < G(k)$ for every $k \ge 2$. -/
theorem avgRunningTimeFactor_one_lt {k : ℕ} (hk : 2 ≤ k) :
    avgRunningTimeFactor (fun _ : Fin 1 ↦ 1) < avgRunningTimeFactor (fun _ : Fin 1 ↦ k) := by
  rw [avgRunningTimeFactor_one]
  have hk1 : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  let S := k.primeFactors.erase 2
  by_cases h5 : ∃ p ∈ S, 5 ≤ p
  · exact avgRunningTimeFactor_one_lt_of_prime_ge_five hk h5
  · push Not at h5
    by_cases hS_empty : S = ∅
    · have hk_pf : k.primeFactors = {2} := by
        obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < k)
        have hp2 : p = 2 := by
          by_contra hp_ne
          have hmem : p ∈ S := Finset.mem_erase.mpr ⟨hp_ne, hp⟩
          rw [hS_empty] at hmem; exact Finset.notMem_empty p hmem
        ext q; rw [Finset.mem_singleton]
        constructor
        · intro hq; by_contra hq_ne
          have hmem : q ∈ S := Finset.mem_erase.mpr ⟨hq_ne, hq⟩
          rw [hS_empty] at hmem; exact Finset.notMem_empty q hmem
        · rintro rfl; exact hp2 ▸ hp
      have hk_pow : k = 2 ^ k.factorization 2 := by
        nth_rw 1 [← Nat.prod_factorization_pow_eq_self hk0,
          Nat.prod_factorization_eq_prod_primeFactors, hk_pf, Finset.prod_singleton]
      have he_ge1 : 1 ≤ k.factorization 2 := by
        by_contra hlt; have he0 : k.factorization 2 = 0 := by omega
        rw [he0, pow_zero] at hk_pow; omega
      by_cases he1 : k.factorization 2 = 1
      · have hk2 : k = 2 := by rw [hk_pow, he1, pow_one]
        subst hk2; exact avgRunningTimeFactor_two_gt_one
      · have hk4 : 4 ≤ k := calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k.factorization 2 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = k := hk_pow.symm
        have hlog8 : (3 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) :=
          nat_le_logb_two_of_pow_le (n := 3) (by norm_num; exact_mod_cast (by omega : 8 ≤ 2 * k))
        have hhalf : 1 < (Real.logb 2 (2 * (k : ℝ)) / 2) *
            ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
          rw [hS_empty, Finset.prod_empty, mul_one]; linarith
        exact hhalf.trans_le (avgRunningTimeFactor_fin_one_ge_half_prod hk1)
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hS_eq3 : S = {3} := eq_singleton_three_of_odd_lt_five hS_ne (fun p hp ↦ by
        have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        have := hp_prime.two_le; exact ⟨hp_prime.odd_of_ne_two hp_ne2, by omega⟩) h5
      have hprod_half : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) = 1 / 2 := by
        rw [hS_eq3, Finset.prod_singleton]; norm_num
      have h3_dvd : 3 ∣ k := Nat.dvd_of_mem_primeFactors
        (Finset.mem_erase.mp (hS_eq3 ▸ Finset.mem_singleton_self 3)).2
      rcases Nat.even_or_odd k with heven | hodd
      · by_cases hk12 : 12 ≤ k
        · have hlog24 : (4 : ℝ) < Real.logb 2 (2 * (k : ℝ)) :=
            nat_lt_logb_two_of_pow_lt (n := 4)
              (by norm_num; exact_mod_cast (by omega : 16 < 2 * k))
          have hgt1 : 1 < (Real.logb 2 (2 * (k : ℝ)) / 2) *
              ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by rw [hprod_half]; linarith
          exact hgt1.trans_le (avgRunningTimeFactor_fin_one_ge_half_prod hk1)
        · have hk6 : k = 6 := by have h2_dvd : 2 ∣ k := heven.two_dvd; omega
          subst hk6; exact avgRunningTimeFactor_six_gt_one
      · have hk3 : 3 ≤ k := Nat.le_of_dvd (by omega) h3_dvd
        have hlog6 : (2 : ℝ) < Real.logb 2 (2 * (k : ℝ)) :=
          nat_lt_logb_two_of_pow_lt (n := 2) (by norm_num; exact_mod_cast (by omega : 4 < 2 * k))
        have htot_pos : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hgt1 : 1 <
            (Real.logb 2 (2 * (k : ℝ)) / (Nat.totient (2 * k) : ℝ)) * (Nat.totient k : ℝ) *
              ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
          rw [Nat.totient_two_mul_of_odd hodd, div_mul_cancel₀ _ htot_pos.ne', hprod_half]; linarith
        exact hgt1.trans_le (avgRunningTimeFactor_fin_one_ge_prod hk1)

end Papers.arxiv_2506_12844
