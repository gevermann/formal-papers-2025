module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Wenjing Liu, "A note on
   Frobenius quotient for prime-power divisor of the exponent of finite groups",
   arXiv:2502.06400, https://arxiv.org/abs/2502.06400. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Papers.arxiv_2502_06400.Defs

import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

/-!
# Prime-Power Frobenius Spectrum Evaluations for Canonical $p$-Group Families

This module evaluates `primePowerFrobeniusSpectrum` and `maxPrimePowerFrobeniusQuotient` across
the rank-two abelian, quaternion, dihedral, semidihedral, and modular maximal-cyclic $p$-group
families arising in Section 3 (Case 1) of Shi and Liu
(`main.tex`, `arXiv:2502.06400`), and verifies the generator-relation
presentation of `ModularMaximalCyclicGroup q (m - 3)`.

## Main declarations

* `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_multiplicative_zmod_prod`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_multiplicative_zmod_prod`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_multiplicative_zmod_pow_prod`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_multiplicative_zmod_pow_prod`.
* `Papers.arxiv_2502_06400.quaternion_primePowerFrobeniusSpectrum_two`,
  `Papers.arxiv_2502_06400.quaternion_maxPrimePowerFrobeniusQuotient_two`,
  `Papers.arxiv_2502_06400.quaternion_four_dvd_exponent_two_pow`,
  `Papers.arxiv_2502_06400.quaternion_three_le_frobeniusQuotient_two_pow_four`,
  `Papers.arxiv_2502_06400.quaternion_two_lt_maxPrimePowerFrobeniusQuotient_two_pow`.
* `Papers.arxiv_2502_06400.dihedral_two_dvd_exponent`,
  `Papers.arxiv_2502_06400.dihedral_three_le_frobeniusQuotient_two_pow_two`,
  `Papers.arxiv_2502_06400.dihedral_two_lt_maxPrimePowerFrobeniusQuotient_two_pow`.
* `Papers.arxiv_2502_06400.semidihedral_two_dvd_exponent`,
  `Papers.arxiv_2502_06400.semidihedral_exponentType_two`,
  `Papers.arxiv_2502_06400.semidihedral_three_le_frobeniusQuotient_two`,
  `Papers.arxiv_2502_06400.semidihedral_two_lt_maxPrimePowerFrobeniusQuotient`.
* `Papers.arxiv_2502_06400.modular_exists_pow_prime_eq_inl_of_ne_two_or_one_le`,
  `Papers.arxiv_2502_06400.modular_pow_prime_pow_eq_one_iff`,
  `Papers.arxiv_2502_06400.modular_exponentType_prime_pow`,
  `Papers.arxiv_2502_06400.modular_exponent_eq`,
  `Papers.arxiv_2502_06400.modular_frobeniusQuotient_prime_pow`,
  `Papers.arxiv_2502_06400.modular_primePowerFrobeniusSpectrum_eq`,
  `Papers.arxiv_2502_06400.modular_maxPrimePowerFrobeniusQuotient_eq`,
  `Papers.arxiv_2502_06400.modular_exists_generators_relations`.

## Source correspondence

Citing `main.tex` (`arXiv:2502.06400`):

* `\label{s3}` (Case 1, subcases (1)–(6)): exact prime-power Frobenius spectra and lower bounds
  for `Multiplicative (ZMod q) × Multiplicative (ZMod (q ^ (m - 1)))`, `QuaternionGroup 2`,
  `QuaternionGroup (2 ^ k)`, `DihedralGroup (2 ^ k)`, `SemidihedralGroup k`, and
  `ModularMaximalCyclicGroup q k`.
* `\label{th1}` (part (1)): generator-relation presentation for
  `ModularMaximalCyclicGroup q (m - 3)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06400

private lemma sSup_pair_one_eq {q : ℕ} (hq : 1 ≤ q) : sSup ({1, q} : Set ℕ) = q := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.insert_nonempty 1 {q}) ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact hq
    · exact le_rfl
  · refine le_csSup (Set.Finite.bddAbove (by simp)) ?_
    simp

/-! ### 1. Abelian Rank-Two $q$-Groups -/

section AbelianRankTwo

/-- For prime $q$ and $m \ge 2$, the abelian rank-two $q$-group
$C_q \times C_{q^{m-1}}$ has prime-power Frobenius spectrum $\{1, q\}$. -/
theorem primePowerFrobeniusSpectrum_multiplicative_zmod_prod {q m : ℕ} (hq : q.Prime)
    (hm : 2 ≤ m) :
    primePowerFrobeniusSpectrum
        (Multiplicative (ZMod q) × Multiplicative (ZMod (q ^ (m - 1)))) = {1, q} := by
  have hz1 : NeZero q := ⟨hq.ne_zero⟩
  have hz2 : NeZero (q ^ (m - 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hexp :
      Monoid.exponent (Multiplicative (ZMod q) × Multiplicative (ZMod (q ^ (m - 1)))) =
        q ^ (m - 1) := by
    rw [Monoid.exponent_prod, Monoid.exponent_multiplicative, Monoid.exponent_multiplicative,
      ZMod.exponent, ZMod.exponent, lcm_eq_nat_lcm, Nat.lcm_eq_right (dvd_pow_self q (by omega))]
  have hfq : ∀ {s : ℕ}, 1 ≤ s → s ≤ m - 1 →
      frobeniusQuotient (Multiplicative (ZMod q) × Multiplicative (ZMod (q ^ (m - 1))))
        (q ^ s) = q := by
    intro s hs1 hs2
    have hq_dvd : q ∣ q ^ s := dvd_pow_self q (by omega)
    have hs_dvd : q ^ s ∣ q ^ (m - 1) := Nat.pow_dvd_pow q hs2
    rw [frobeniusQuotient_def, Monoid.exponentType_prod, Monoid.exponentType_multiplicative_zmod,
      Monoid.exponentType_multiplicative_zmod, Nat.gcd_eq_right hq_dvd, Nat.gcd_eq_left hs_dvd,
      Nat.mul_div_cancel _ (pow_pos hq.pos s)]
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hdvd, rfl⟩
    rw [hexp] at hdvd
    rcases hn with rfl | hn
    · left; exact frobeniusQuotient_one _
    · obtain ⟨s, hs_le, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hs1 : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        subst hs0
        exact hn.ne_one (pow_zero q)
      right; exact hfq hs1 hs_le
  · rintro (rfl | hfq_eq)
    · exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one _⟩
    · rw [hfq_eq]
      refine ⟨q, Or.inr hq.isPrimePow, ?_, ?_⟩
      · rw [hexp]; exact dvd_pow_self q (by omega)
      · simpa only [pow_one] using hfq le_rfl (by omega)

/-- For prime $q$ and $m \ge 2$, the abelian rank-two $q$-group
$C_q \times C_{q^{m-1}}$ has maximum prime-power Frobenius quotient $q$. -/
theorem maxPrimePowerFrobeniusQuotient_multiplicative_zmod_prod {q m : ℕ} (hq : q.Prime)
    (hm : 2 ≤ m) :
    maxPrimePowerFrobeniusQuotient
        (Multiplicative (ZMod q) × Multiplicative (ZMod (q ^ (m - 1)))) = q := by
  rw [maxPrimePowerFrobeniusQuotient_def,
    primePowerFrobeniusSpectrum_multiplicative_zmod_prod hq hm, sSup_pair_one_eq hq.one_le]

/-- For prime $q$ and $m \ge 2$, the abelian rank-two $q$-group
$C_{q^{m-1}} \times C_q$ has prime-power Frobenius spectrum $\{1, q\}$. -/
theorem primePowerFrobeniusSpectrum_multiplicative_zmod_pow_prod {q m : ℕ} (hq : q.Prime)
    (hm : 2 ≤ m) :
    primePowerFrobeniusSpectrum
        (Multiplicative (ZMod (q ^ (m - 1))) × Multiplicative (ZMod q)) = {1, q} := by
  exact (mulEquiv_primePowerFrobeniusSpectrum_eq
    (MulEquiv.prodComm (M := Multiplicative (ZMod (q ^ (m - 1))))
      (N := Multiplicative (ZMod q)))).trans
    (primePowerFrobeniusSpectrum_multiplicative_zmod_prod hq hm)

/-- For prime $q$ and $m \ge 2$, the abelian rank-two $q$-group
$C_{q^{m-1}} \times C_q$ has maximum prime-power Frobenius quotient $q$. -/
theorem maxPrimePowerFrobeniusQuotient_multiplicative_zmod_pow_prod {q m : ℕ} (hq : q.Prime)
    (hm : 2 ≤ m) :
    maxPrimePowerFrobeniusQuotient
        (Multiplicative (ZMod (q ^ (m - 1))) × Multiplicative (ZMod q)) = q := by
  rw [maxPrimePowerFrobeniusQuotient_def,
    primePowerFrobeniusSpectrum_multiplicative_zmod_pow_prod hq hm, sSup_pair_one_eq hq.one_le]

end AbelianRankTwo

/-! ### 2. Quaternion, Dihedral, and Semidihedral $2$-Groups -/

section TwoGroups

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) has prime-power Frobenius spectrum
$\{1, 2\}$. -/
theorem quaternion_primePowerFrobeniusSpectrum_two :
    primePowerFrobeniusSpectrum (QuaternionGroup 2) = {1, 2} := by
  have hexp : Monoid.exponent (QuaternionGroup 2) = 4 := by
    rw [QuaternionGroup.exponent]
    decide
  have hf2 : frobeniusQuotient (QuaternionGroup 2) 2 = 1 := by
    rw [frobeniusQuotient_def, QuaternionGroup.exponentType_eq 2 2]
    decide
  have hf4 : frobeniusQuotient (QuaternionGroup 2) 4 = 2 := by
    rw [frobeniusQuotient_def, QuaternionGroup.exponentType_eq 2 4]
    decide
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hdvd, rfl⟩
    rw [hexp] at hdvd
    have hpos : 0 < n := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : n ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    rcases hn with rfl | hn
    · left; exact frobeniusQuotient_one _
    · interval_cases n
      · exact absurd rfl hn.ne_one
      · exact Or.inl hf2
      · exact absurd hdvd (by decide)
      · exact Or.inr hf4
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one _⟩
    · refine ⟨4, Or.inr ?_, hexp ▸ dvd_rfl, hf4⟩
      exact (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) has maximum prime-power Frobenius quotient
$2$. -/
theorem quaternion_maxPrimePowerFrobeniusQuotient_two :
    maxPrimePowerFrobeniusQuotient (QuaternionGroup 2) = 2 := by
  rw [maxPrimePowerFrobeniusQuotient_def, quaternion_primePowerFrobeniusSpectrum_two,
    sSup_pair_one_eq (by decide)]

/-- For every $k \ge 2$, $4$ divides the exponent of `QuaternionGroup (2 ^ k)`. -/
theorem quaternion_four_dvd_exponent_two_pow {k : ℕ} (hk : 2 ≤ k) :
    4 ∣ Monoid.exponent (QuaternionGroup (2 ^ k)) := by
  rw [QuaternionGroup.exponent, lcm_eq_nat_lcm, Nat.lcm_eq_left (dvd_pow_self 2 (by omega))]
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  exact mul_dvd_mul_left 2 h2

/-- For every $k \ge 2$, the Frobenius quotient of `QuaternionGroup (2 ^ k)` at $n = 4$ is at
least $3$. -/
theorem quaternion_three_le_frobeniusQuotient_two_pow_four {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ frobeniusQuotient (QuaternionGroup (2 ^ k)) 4 := by
  have hz : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have h4 : 4 ∣ 2 * 2 ^ k := by
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    exact mul_dvd_mul_left 2 h2
  have hpow : 4 ≤ 2 ^ k := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using Nat.pow_le_pow_right two_pos hk
  rw [frobeniusQuotient_def, QuaternionGroup.exponentType_eq (2 ^ k) 4,
    Nat.gcd_eq_left h4, ite_eq_left (dvd_refl 4)]
  omega

/-- For every $k \ge 2$, `QuaternionGroup (2 ^ k)` has maximum prime-power Frobenius quotient
strictly greater than $2$. -/
theorem quaternion_two_lt_maxPrimePowerFrobeniusQuotient_two_pow {k : ℕ} (hk : 2 ≤ k) :
    2 < maxPrimePowerFrobeniusQuotient (QuaternionGroup (2 ^ k)) := by
  have hz : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have hpp : IsPrimePow 4 := (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, rfl⟩
  have hle := frobeniusQuotient_le_maxPrimePowerFrobeniusQuotient
    (G := QuaternionGroup (2 ^ k)) (Or.inr hpp) (quaternion_four_dvd_exponent_two_pow hk)
  have h3 := quaternion_three_le_frobeniusQuotient_two_pow_four hk
  omega

/-- For every $n \in \mathbb{N}$, $2$ divides the exponent of `DihedralGroup n`. -/
theorem dihedral_two_dvd_exponent (n : ℕ) : 2 ∣ Monoid.exponent (DihedralGroup n) := by
  rw [DihedralGroup.exponent, lcm_eq_nat_lcm]
  exact Nat.dvd_lcm_right n 2

/-- For every $k \ge 2$, the Frobenius quotient of `DihedralGroup (2 ^ k)` at $n = 2$ is at
least $3$. -/
theorem dihedral_three_le_frobeniusQuotient_two_pow_two {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ frobeniusQuotient (DihedralGroup (2 ^ k)) 2 := by
  have hz : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h4 : 4 ≤ 2 ^ k := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using Nat.pow_le_pow_right two_pos hk
  rw [frobeniusQuotient_def, DihedralGroup.exponentType_eq (2 ^ k) 2,
    Nat.gcd_eq_left h2, ite_eq_left even_two]
  omega

/-- For every $k \ge 2$, `DihedralGroup (2 ^ k)` has maximum prime-power Frobenius quotient strictly
greater than $2$. -/
theorem dihedral_two_lt_maxPrimePowerFrobeniusQuotient_two_pow {k : ℕ} (hk : 2 ≤ k) :
    2 < maxPrimePowerFrobeniusQuotient (DihedralGroup (2 ^ k)) := by
  have hz : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have hle := frobeniusQuotient_le_maxPrimePowerFrobeniusQuotient
    (G := DihedralGroup (2 ^ k)) (Or.inr Nat.prime_two.isPrimePow)
    (dihedral_two_dvd_exponent (2 ^ k))
  have h3 := dihedral_three_le_frobeniusQuotient_two_pow_two hk
  omega

/-- For every $k \in \mathbb{N}$, $2$ divides the exponent of `SemidihedralGroup k`. -/
theorem semidihedral_two_dvd_exponent (k : ℕ) : 2 ∣ Monoid.exponent (SemidihedralGroup k) := by
  let s : SemidihedralGroup k := ⟨1, Multiplicative.ofAdd 1⟩
  have hs_sq : s ^ 2 = 1 := by
    have h0 : (1 : Multiplicative (ZMod (2 ^ (k + 3)))) = Multiplicative.ofAdd 0 := rfl
    dsimp only [s]
    rw [h0, SemidihedralGroup.coset_sq k 0, mul_zero, ofAdd_zero, map_one]
  have hs_ne : s ≠ 1 := by
    intro h1
    have hr := congrArg SemidirectProduct.right h1
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
  have hord : orderOf s = 2 := orderOf_eq_prime hs_sq hs_ne
  exact dvd_trans (by rw [hord]) (Monoid.order_dvd_exponent s)

/-- For every $k \in \mathbb{N}$, $e_{SD_k}(2) = 2^{k+2} + 2$. -/
theorem semidihedral_exponentType_two (k : ℕ) :
    Monoid.exponentType (SemidihedralGroup k) 2 = 2 ^ (k + 2) + 2 := by
  rw [Monoid.exponentType_def]
  exact SemidihedralGroup.natCard_sq_eq_one k

/-- For every $k \in \mathbb{N}$, the Frobenius quotient of `SemidihedralGroup k` at $n = 2$ is at
least $3$. -/
theorem semidihedral_three_le_frobeniusQuotient_two (k : ℕ) :
    3 ≤ frobeniusQuotient (SemidihedralGroup k) 2 := by
  have h4 : 4 ≤ 2 ^ (k + 2) := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using
      Nat.pow_le_pow_right two_pos (by omega : 2 ≤ k + 2)
  rw [frobeniusQuotient_def, semidihedral_exponentType_two k]
  omega

/-- For every $k \in \mathbb{N}$, `SemidihedralGroup k` has maximum prime-power Frobenius quotient
strictly greater than $2$. -/
theorem semidihedral_two_lt_maxPrimePowerFrobeniusQuotient (k : ℕ) :
    2 < maxPrimePowerFrobeniusQuotient (SemidihedralGroup k) := by
  have hfin : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  have hle := frobeniusQuotient_le_maxPrimePowerFrobeniusQuotient
    (G := SemidihedralGroup k) (Or.inr Nat.prime_two.isPrimePow) (semidihedral_two_dvd_exponent k)
  have h3 := semidihedral_three_le_frobeniusQuotient_two k
  omega

end TwoGroups

/-! ### 3. Modular Maximal-Cyclic $p$-Groups -/

section ModularGroups

/-- Under the modular quasihamiltonian condition `q ≠ 2 ∨ 1 ≤ k` for prime `q`, every element
`g : ModularMaximalCyclicGroup q k` satisfies $g^q = (q \cdot u \cdot g_{\mathrm{left}}, 0)$
for some unit $u \in (\mathbb{Z}/q^{k+2}\mathbb{Z})^\times$. -/
theorem modular_exists_pow_prime_eq_inl_of_ne_two_or_one_le {q k : ℕ} (hq : q.Prime)
    (h : q ≠ 2 ∨ 1 ≤ k) (g : ModularMaximalCyclicGroup q k) :
    ∃ u : (ZMod (q ^ (k + 2)))ˣ,
      g ^ q = SemidirectProduct.inl (Multiplicative.ofAdd
        ((q : ZMod (q ^ (k + 2))) * (u : ZMod (q ^ (k + 2))) * Multiplicative.toAdd g.left)) := by
  by_cases hq2 : q = 2
  · subst hq2
    have hk : 0 < k := h.resolve_left (by decide)
    have hu := ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow hk
      (Multiplicative.toAdd g.right)
    refine ⟨hu.unit, ?_⟩
    rw [ModularMaximalCyclicGroup.sq_two k g, IsUnit.unit_spec, Nat.cast_ofNat]
    exact congrArg (fun x ↦ SemidirectProduct.inl (Multiplicative.ofAdd x)) (by ring)
  · refine ⟨1, ?_⟩
    simpa only [Units.val_one, mul_one] using
      ModularMaximalCyclicGroup.pow_of_odd (hq.odd_of_ne_two hq2) g

/-- For prime `q` with `q ≠ 2 ∨ 1 ≤ k` and any `1 ≤ s`, an element `g` of
`ModularMaximalCyclicGroup q k` satisfies $g^{q^s} = 1$ if and only if its base coordinate
satisfies $g_{\mathrm{left}}^{q^s} = 1$. -/
theorem modular_pow_prime_pow_eq_one_iff {q k : ℕ} (hq : q.Prime) (h : q ≠ 2 ∨ 1 ≤ k)
    (g : ModularMaximalCyclicGroup q k) {s : ℕ} (hs : 1 ≤ s) :
    g ^ (q ^ s) = 1 ↔
      (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) ^ (q ^ s) = 1 := by
  obtain ⟨u, hgq⟩ := modular_exists_pow_prime_eq_inl_of_ne_two_or_one_le hq h g
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hgp : g ^ (q ^ (t + 1)) = SemidirectProduct.inl (Multiplicative.ofAdd
      ((u : ZMod (q ^ (k + 2))) *
        (((q ^ (t + 1) : ℕ) : ZMod (q ^ (k + 2))) * Multiplicative.toAdd g.left))) := by
    have hq_exp : q ^ (t + 1) = q * q ^ t := pow_succ' q t
    have hq_nat : q ^ t * q = q ^ (t + 1) := (pow_succ q t).symm
    have hq_zmod : (q : ZMod (q ^ (k + 2))) ^ t * (q : ZMod (q ^ (k + 2))) =
        ((q ^ (t + 1) : ℕ) : ZMod (q ^ (k + 2))) := by
      rw [← hq_nat, Nat.cast_mul, Nat.cast_pow]
    calc g ^ (q ^ (t + 1))
        = (g ^ q) ^ (q ^ t) := by rw [hq_exp, pow_mul]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd
            ((q : ZMod (q ^ (k + 2))) * (u : ZMod (q ^ (k + 2))) *
              Multiplicative.toAdd g.left) ^ (q ^ t)) := by
          rw [hgq, ← SemidirectProduct.inl.map_pow]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd
            ((u : ZMod (q ^ (k + 2))) *
              (((q ^ (t + 1) : ℕ) : ZMod (q ^ (k + 2))) * Multiplicative.toAdd g.left))) := by
          rw [← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow]
          refine congrArg (fun x ↦ SemidirectProduct.inl (Multiplicative.ofAdd x)) ?_
          calc ((q : ZMod (q ^ (k + 2))) ^ t) *
                ((q : ZMod (q ^ (k + 2))) * (u : ZMod (q ^ (k + 2))) *
                  Multiplicative.toAdd g.left)
              = (u : ZMod (q ^ (k + 2))) *
                  (((q : ZMod (q ^ (k + 2))) ^ t * (q : ZMod (q ^ (k + 2)))) *
                    Multiplicative.toAdd g.left) := by ring
            _ = (u : ZMod (q ^ (k + 2))) *
                  (((q ^ (t + 1) : ℕ) : ZMod (q ^ (k + 2))) * Multiplicative.toAdd g.left) := by
                  rw [hq_zmod]
  rw [hgp, map_eq_one_iff _ SemidirectProduct.inl_injective, ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff]
  have hu_mul : ∀ z : ZMod (q ^ (k + 2)), (u : ZMod (q ^ (k + 2))) * z = 0 ↔ z = 0 := fun z ↦
    ⟨fun hz ↦ by
      have h' := congrArg ((((u⁻¹ : (ZMod (q ^ (k + 2)))ˣ) : ZMod (q ^ (k + 2)))) * ·) hz
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h',
     fun hz ↦ by rw [hz, mul_zero]⟩
  rw [hu_mul]
  have hrhs : (Multiplicative.ofAdd (Multiplicative.toAdd g.left)) ^ (q ^ (t + 1)) = 1 ↔
      ((q ^ (t + 1) : ℕ) : ZMod (q ^ (k + 2))) * Multiplicative.toAdd g.left = 0 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  exact hrhs.symm

/-- For prime `q` with `q ≠ 2 ∨ 1 ≤ k` and `1 ≤ s`, the exponent type of
`ModularMaximalCyclicGroup q k` at $q^s$ equals $\gcd(q^s, q^{k+2}) \cdot q$. -/
theorem modular_exponentType_prime_pow {q k : ℕ} (hq : q.Prime) (h : q ≠ 2 ∨ 1 ≤ k)
    {s : ℕ} (hs : 1 ≤ s) :
    Monoid.exponentType (ModularMaximalCyclicGroup q k) (q ^ s) =
      (q ^ s).gcd (q ^ (k + 2)) * q := by
  have hz : NeZero (q ^ (k + 2)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let e : Monoid.powSolSet (q ^ s) (ModularMaximalCyclicGroup q k) ≃
      Monoid.powSolSet (q ^ s) (Multiplicative (ZMod (q ^ (k + 2)))) ×
        Multiplicative (ZMod q) :=
    { toFun := fun g ↦
        (⟨g.1.left, by
          rw [Monoid.mem_powSolSet_iff]
          exact (modular_pow_prime_pow_eq_one_iff hq h g.1 hs).mp
            (Monoid.mem_powSolSet_iff.mp g.2)⟩,
         g.1.right)
      invFun := fun p ↦
        ⟨⟨p.1.1, p.2⟩, by
          rw [Monoid.mem_powSolSet_iff]
          exact (modular_pow_prime_pow_eq_one_iff hq h ⟨p.1.1, p.2⟩ hs).mpr
            (Monoid.mem_powSolSet_iff.mp p.1.2)⟩
      left_inv := fun g ↦ by rcases g with ⟨⟨x, y⟩, hg⟩; rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨x, hx⟩, y⟩; rfl }
  rw [Monoid.exponentType_def, Nat.card_congr e, Nat.card_prod, ← Monoid.exponentType_def,
    Monoid.exponentType_multiplicative_zmod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For prime `q` with `q ≠ 2 ∨ 1 ≤ k`, `ModularMaximalCyclicGroup q k` has exponent $q^{k+2}$. -/
theorem modular_exponent_eq {q k : ℕ} (hq : q.Prime) (h : q ≠ 2 ∨ 1 ≤ k) :
    Monoid.exponent (ModularMaximalCyclicGroup q k) = q ^ (k + 2) := by
  have hz : NeZero (q ^ (k + 2)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  refine Nat.dvd_antisymm ?_ ?_
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    rw [modular_pow_prime_pow_eq_one_iff hq h g (by omega : 1 ≤ k + 2)]
    have hcard : Nat.card (Multiplicative (ZMod (q ^ (k + 2)))) = q ^ (k + 2) := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    simpa only [hcard] using pow_card_eq_one'
      (x := Multiplicative.ofAdd (Multiplicative.toAdd g.left))
  · let a : ModularMaximalCyclicGroup q k :=
      SplitMetacyclicGroup.a (q ^ (k + 2)) q
        (ModularMaximalCyclicGroup.scaleUnit q k) (ModularMaximalCyclicGroup.scaleUnit_pow q k)
    have hord : orderOf a = q ^ (k + 2) := by
      dsimp only [a]
      rw [SplitMetacyclicGroup.a_def,
        orderOf_injective _ SemidirectProduct.inl_injective, orderOf_ofAdd_eq_addOrderOf,
        ZMod.addOrderOf_one]
    exact dvd_trans (by rw [hord]) (Monoid.order_dvd_exponent a)

/-- For prime `q` with `q ≠ 2 ∨ 1 ≤ k` and `1 ≤ s ≤ k + 2`, the Frobenius quotient of
`ModularMaximalCyclicGroup q k` at $q^s$ equals $q$. -/
theorem modular_frobeniusQuotient_prime_pow {q k : ℕ} (hq : q.Prime) (h : q ≠ 2 ∨ 1 ≤ k)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ k + 2) :
    frobeniusQuotient (ModularMaximalCyclicGroup q k) (q ^ s) = q := by
  rw [frobeniusQuotient_def, modular_exponentType_prime_pow hq h hs1,
    Nat.gcd_eq_left (Nat.pow_dvd_pow q hs2), Nat.mul_div_cancel_left _ (pow_pos hq.pos s)]

/-- For prime `q` with `q ≠ 2 ∨ 1 ≤ k`, `ModularMaximalCyclicGroup q k` has prime-power
Frobenius spectrum $\{1, q\}$. -/
theorem modular_primePowerFrobeniusSpectrum_eq {q k : ℕ} (hq : q.Prime) (h : q ≠ 2 ∨ 1 ≤ k) :
    primePowerFrobeniusSpectrum (ModularMaximalCyclicGroup q k) = {1, q} := by
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hdvd, rfl⟩
    rw [modular_exponent_eq hq h] at hdvd
    rcases hn with rfl | hn
    · left; exact frobeniusQuotient_one _
    · obtain ⟨s, hs_le, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hs1 : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        subst hs0
        exact hn.ne_one (pow_zero q)
      right; exact modular_frobeniusQuotient_prime_pow hq h hs1 hs_le
  · rintro (rfl | hfq_eq)
    · exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one _⟩
    · rw [hfq_eq]
      refine ⟨q, Or.inr hq.isPrimePow, ?_, ?_⟩
      · rw [modular_exponent_eq hq h]; exact dvd_pow_self q (by omega)
      · simpa only [pow_one] using modular_frobeniusQuotient_prime_pow hq h le_rfl (by omega)

/-- For prime `q` with `q ≠ 2 ∨ 1 ≤ k`, `ModularMaximalCyclicGroup q k` has maximum prime-power
Frobenius quotient $q$. -/
theorem modular_maxPrimePowerFrobeniusQuotient_eq {q k : ℕ} (hq : q.Prime) (h : q ≠ 2 ∨ 1 ≤ k) :
    maxPrimePowerFrobeniusQuotient (ModularMaximalCyclicGroup q k) = q := by
  rw [maxPrimePowerFrobeniusQuotient_def, modular_primePowerFrobeniusSpectrum_eq hq h,
    sSup_pair_one_eq hq.one_le]

/-- For any prime $q$ and $m \ge 3$, `ModularMaximalCyclicGroup q (m - 3)` is generated by
elements $a, b$ satisfying $a^{q^{m-1}} = b^q = 1$, $\mathrm{ord}(a) = q^{m-1}$,
$\mathrm{ord}(b) = q$, $b \notin \langle a \rangle$, and $b^{-1} a b = a^{1 + q^{m-2}}$. -/
theorem modular_exists_generators_relations {q m : ℕ} (hq : q.Prime) (hm : 3 ≤ m) :
    ∃ a b : ModularMaximalCyclicGroup q (m - 3),
      orderOf a = q ^ (m - 1) ∧ orderOf b = q ∧
      a ^ (q ^ (m - 1)) = 1 ∧ b ^ q = 1 ∧
      b ∉ Subgroup.zpowers a ∧
      b⁻¹ * a * b = a ^ (1 + q ^ (m - 2)) ∧
      Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))) = ⊤ := by
  have hz : NeZero (q ^ (m - 3 + 2)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hzp : NeZero q := ⟨hq.ne_zero⟩
  let a : ModularMaximalCyclicGroup q (m - 3) :=
    SplitMetacyclicGroup.a (q ^ (m - 3 + 2)) q
      (ModularMaximalCyclicGroup.scaleUnit q (m - 3))
      (ModularMaximalCyclicGroup.scaleUnit_pow q (m - 3))
  let s : ModularMaximalCyclicGroup q (m - 3) :=
    SplitMetacyclicGroup.s (q ^ (m - 3 + 2)) q
      (ModularMaximalCyclicGroup.scaleUnit q (m - 3))
      (ModularMaximalCyclicGroup.scaleUnit_pow q (m - 3))
  let b : ModularMaximalCyclicGroup q (m - 3) := s⁻¹
  have ha_ord : orderOf a = q ^ (m - 1) := by
    dsimp only [a]
    rw [SplitMetacyclicGroup.a_def, orderOf_injective _ SemidirectProduct.inl_injective,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, show m - 3 + 2 = m - 1 by omega]
  have hs_ord : orderOf s = q := by
    dsimp only [s]
    rw [SplitMetacyclicGroup.s_def, orderOf_injective _ SemidirectProduct.inr_injective,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hb_ord : orderOf b = q := (orderOf_inv s).trans hs_ord
  have hb_notMem : b ∉ Subgroup.zpowers a := by
    intro hb
    have hsm : s ∈ Subgroup.zpowers a := by
      have hi := inv_mem hb
      rwa [inv_inv] at hi
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hsm
    have hr := congrArg
      (fun g : ModularMaximalCyclicGroup q (m - 3) ↦ Multiplicative.toAdd g.right) hk
    have har : (a ^ k).right = 1 := by
      simpa [a] using map_zpow SemidirectProduct.rightHom a k
    simp only [har, toAdd_one] at hr
    have : Fact q.Prime := ⟨hq⟩
    exact one_ne_zero (α := ZMod q) hr.symm
  have hconj : b⁻¹ * a * b = a ^ (1 + q ^ (m - 2)) := by
    have h1 := SplitMetacyclicGroup.conj_s_inl (q ^ (m - 3 + 2)) q
      (ModularMaximalCyclicGroup.scaleUnit q (m - 3))
      (ModularMaximalCyclicGroup.scaleUnit_pow q (m - 3)) 1
    rw [← SplitMetacyclicGroup.a_def, mul_one, ModularMaximalCyclicGroup.val_scaleUnit] at h1
    have hinv : b⁻¹ = s := inv_inv s
    have hbinv : b = s⁻¹ := rfl
    rw [hinv, hbinv, h1]
    change SemidirectProduct.inl (Multiplicative.ofAdd (1 + (q : ZMod (q ^ (m - 3 + 2))) ^
      (m - 3 + 1))) = a ^ (1 + q ^ (m - 2))
    dsimp only [a]
    rw [SplitMetacyclicGroup.a_def, ← map_pow SemidirectProduct.inl, ← ofAdd_nsmul,
      nsmul_eq_mul, mul_one]
    congr 2
    rw [show m - 3 + 1 = m - 2 by omega]
    push_cast
    rfl
  have hgen : Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))) = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_)
    have ha_mem : a ∈ Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))) :=
      Subgroup.subset_closure (by simp)
    have hb_mem : b ∈ Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))) :=
      Subgroup.subset_closure (by simp)
    have hA_le : Subgroup.zpowers a ≤
        Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))) :=
      Subgroup.zpowers_le.mpr ha_mem
    have hA_lt : Subgroup.zpowers a <
        Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))) :=
      lt_of_le_of_ne hA_le fun heq ↦ hb_notMem (heq ▸ hb_mem)
    have hcard_lt := Subgroup.card_lt_of_lt hA_lt
    rw [Nat.card_zpowers, ha_ord] at hcard_lt
    have hcard_M : Nat.card (ModularMaximalCyclicGroup q (m - 3)) = q ^ m := by
      rw [ModularMaximalCyclicGroup.nat_card]
      congr 1
      omega
    have hdvd : Nat.card (Subgroup.closure ({a, b} :
        Set (ModularMaximalCyclicGroup q (m - 3))) : Type _) ∣ q ^ m := by
      simpa only [hcard_M] using
        Subgroup.card_subgroup_dvd_card
          (Subgroup.closure ({a, b} : Set (ModularMaximalCyclicGroup q (m - 3))))
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    have hk_gt : m - 1 < k := (Nat.pow_lt_pow_iff_right hq.one_lt).mp (hk ▸ hcard_lt)
    rw [hk, show k = m by omega, hcard_M]
  exact ⟨a, b, ha_ord, hb_ord, orderOf_dvd_iff_pow_eq_one.mp (by rw [ha_ord]),
    orderOf_dvd_iff_pow_eq_one.mp (by rw [hb_ord]), hb_notMem, hconj, hgen⟩

end ModularGroups

end Papers.arxiv_2502_06400

end
