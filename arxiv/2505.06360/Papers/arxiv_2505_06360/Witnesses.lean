module

/- Source paper attribution (adapted work):
Title: Further remarks on z-ideals of semirings
Authors: Ahmed Maatallah, Amartya Goswami
Source: arXiv:2505.06360 (2025-05-09), https://arxiv.org/abs/2505.06360
Copyright: Copyright (c) 2025 Ahmed Maatallah, Amartya Goswami
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2505_06360.ZRadical

import Mathlib.RingTheory.Ideal.Int

/-!
# Concrete Intended-Domain Witnesses Over $\mathbb{Z}$, $\mathbb{N}$, and $\mathbb{Q}^2$

This module verifies that the definitions, hypotheses, and main theorems of `arXiv:2505.06360` are
jointly inhabited and non-vacuous on genuine commutative rings and non-ring commutative semirings:

1. **Integers $\mathbb{Z}$ (non-bzi integral domain)**:
   - `Int.isZPrime_span_two`, `Int.isZMaximal_span_two`, `Int.isZStronglyIrreducible_span_two`,
     `Int.isZSemiprime_span_two`, `Int.isZRadical_span_two`: `(2)` satisfies every prime-like
     $z$-ideal property even though `¬ Ring.IsBZISemiring ℤ` (`Int.not_isBZISemiring`).
   - `Int.not_isZIdeal_mul_span_two`: `(2) * (2) = (4)` fails to be a $z$-ideal.
   - `Int.isZIdeal_span_six`, `Int.isZRadical_span_six`, `Int.isZSemiprime_span_six`,
     `Int.not_isZPrime_span_six`, `Int.not_isZStronglyIrreducible_span_six`: `(6) = (2) ⊓ (3)` is
     a non-prime $z$-ideal, $z$-radical, and $z$-semiprime ideal that is neither $z$-prime nor
     $z$-strongly irreducible.
   - `Int.zClosure_span_four`, `Int.zRadical_span_twelve`: concrete values
     `zClosure (span {4}) = span {2}` and `zRadical (span {12}) = span {6}`.
   - `Int.forall_isZIdeal_inf_le_span_four`, `Int.not_isZStronglyIrreducible_span_four`: `(4)`
     satisfies the $z$-ideal intersection condition `A ⊓ B ≤ (4) → A ≤ (4) ∨ B ≤ (4)` for all
     $z$-ideals `A, B`, yet fails `IsZIdeal` and `IsZStronglyIrreducible`.
2. **Natural numbers $\mathbb{N}$ (non-ring, non-bzi commutative semiring)**:
   - `Nat.nonUnitIdeal`, `Nat.isMaximal_nonUnitIdeal`, `Nat.isZMaximal_nonUnitIdeal`,
     `Nat.isZPrime_nonUnitIdeal`, `Nat.isZStronglyIrreducible_nonUnitIdeal`,
     `Nat.eq_nonUnitIdeal_of_isMaximal`: `{n : ℕ | n ≠ 1}` is the unique maximal ideal of `ℕ`.
   - `Nat.isPrime_bot`, `Nat.not_isZIdeal_bot`, `Nat.not_isZPrime_bot`,
     `Nat.not_isZIdeal_span_two`, `Nat.zClosure_span_two`: in `ℕ`, `(0)` is prime without being a
     $z$-ideal (hence not $z$-prime), and `(2)` has $z$-closure `Nat.nonUnitIdeal`.
3. **Product ring $\mathrm{Fin}\, 2 \to \mathbb{Q}$ (non-field, non-domain bzi-ring)**:
   - `Ring.isVonNeumannRegular_pi_field`, `Ring.isBZISemiring_fin_two_rat`,
     `Ideal.isZIdeal_bot_fin_two_rat`, `Ideal.isZRadical_bot_fin_two_rat`,
     `Ideal.not_isZPrime_bot_fin_two_rat`: `Fin 2 → ℚ` is a nontrivial bzi-ring whose zero ideal
     is a non-prime $z$-radical $z$-ideal.

## Main declarations

- `Int.isZPrime_span_two`, `Int.isZMaximal_span_two`, `Int.isZStronglyIrreducible_span_two`,
  `Int.isZSemiprime_span_two`, `Int.isZRadical_span_two`, `Int.not_isZIdeal_mul_span_two`,
  `Int.isZIdeal_span_six`, `Int.isZRadical_span_six`, `Int.isZSemiprime_span_six`,
  `Int.not_isZPrime_span_six`, `Int.not_isZStronglyIrreducible_span_six`,
  `Int.zClosure_span_four`, `Int.zRadical_span_twelve`,
  `Int.forall_isZIdeal_inf_le_span_four`, `Int.not_isZStronglyIrreducible_span_four`.
- `Nat.nonUnitIdeal`, `Nat.mem_nonUnitIdeal_iff`, `Nat.isMaximal_nonUnitIdeal`,
  `Nat.eq_nonUnitIdeal_of_isMaximal`, `Nat.isZMaximal_nonUnitIdeal`, `Nat.isZPrime_nonUnitIdeal`,
  `Nat.isZStronglyIrreducible_nonUnitIdeal`, `Nat.isPrime_bot`, `Nat.not_isZIdeal_bot`,
  `Nat.not_isZPrime_bot`, `Nat.not_isZIdeal_span_two`, `Nat.zClosure_span_two`.
- `Ring.isVonNeumannRegular_pi_field`, `Ring.isBZISemiring_fin_two_rat`,
  `Ideal.isZIdeal_bot_fin_two_rat`, `Ideal.isZRadical_bot_fin_two_rat`,
  `Ideal.not_isZPrime_bot_fin_two_rat`.

## Source correspondence

Concrete realizations and hypothesis-sharpness checks for `arXiv:2505.06360`
(`paper.tex`), instantiating all predicates and theorems from
`Papers.arxiv_2505_06360.ZIdeals` and `Papers.arxiv_2505_06360.ZRadical` on non-degenerate
commutative rings (`ℤ`, `Fin 2 → ℚ`) and a non-ring commutative semiring (`ℕ`).

## Formalization Notes

None.
-/

@[expose] public section

/-! ### 1. Non-BZI Integral Domain Witnesses on $\mathbb{Z}$ -/

section IntWitnesses

/-- In $\mathbb{Z}$ (which is not a bzi-semiring), the ideal `(2)` is $z$-prime. -/
theorem Int.isZPrime_span_two : (Ideal.span {(2 : ℤ)}).IsZPrime :=
  Ideal.isZPrime_of_isPrime_and_isZIdeal
    (Ideal.isPrime_span_singleton_of_prime (by decide : Prime (2 : ℤ)))
    Int.isZIdeal_span_two

/-- In $\mathbb{Z}$, the ideal `(2)` is $z$-maximal. -/
theorem Int.isZMaximal_span_two : (Ideal.span {(2 : ℤ)}).IsZMaximal :=
  (PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (2 : ℤ))).isZMaximal

/-- In $\mathbb{Z}$, the ideal `(2)` is $z$-strongly irreducible. -/
theorem Int.isZStronglyIrreducible_span_two : (Ideal.span {(2 : ℤ)}).IsZStronglyIrreducible :=
  Int.isZPrime_span_two.isZStronglyIrreducible

/-- In $\mathbb{Z}$, the ideal `(2)` is $z$-semiprime. -/
theorem Int.isZSemiprime_span_two : (Ideal.span {(2 : ℤ)}).IsZSemiprime :=
  Int.isZIdeal_span_two.isZSemiprime Int.isZPrime_span_two.ne_top

/-- In $\mathbb{Z}$, the ideal `(2)` is $z$-radical. -/
theorem Int.isZRadical_span_two : (Ideal.span {(2 : ℤ)}).IsZRadical :=
  Int.isZIdeal_span_two.isZRadical

/-- In $\mathbb{Z}$, the product `(2) * (2) = (4)` of two $z$-ideals is not a $z$-ideal. -/
theorem Int.not_isZIdeal_mul_span_two :
    ¬ (Ideal.span {(2 : ℤ)} * Ideal.span {(2 : ℤ)}).IsZIdeal := by
  rw [Ideal.span_singleton_mul_span_singleton]
  simpa using Int.not_isZIdeal_span_four

private lemma int_span_six_eq_inf :
    Ideal.span {(6 : ℤ)} = Ideal.span {(2 : ℤ)} ⊓ Ideal.span {(3 : ℤ)} := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩))
  · intro x ⟨hx2, hx3⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx2
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hx3
    exact Ideal.mem_span_singleton.mpr ⟨a - b, by omega⟩

/-- In $\mathbb{Z}$, the ideal `(6) = (2) ⊓ (3)` is a ring $z$-ideal. -/
theorem Int.isZIdeal_span_six : (Ideal.span {(6 : ℤ)}).IsZIdeal := by
  rw [int_span_six_eq_inf]
  exact Int.isZIdeal_span_two.inf
    (PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (3 : ℤ))).isZIdeal

/-- In $\mathbb{Z}$, the ideal `(6)` is $z$-radical. -/
theorem Int.isZRadical_span_six : (Ideal.span {(6 : ℤ)}).IsZRadical :=
  Int.isZIdeal_span_six.isZRadical

/-- In $\mathbb{Z}$, the ideal `(6)` is $z$-semiprime. -/
theorem Int.isZSemiprime_span_six : (Ideal.span {(6 : ℤ)}).IsZSemiprime := by
  refine Int.isZIdeal_span_six.isZSemiprime fun htop ↦ ?_
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ Ideal.span {(6 : ℤ)})
  omega

/-- In $\mathbb{Z}$, `(6)` is not $z$-prime (hence a non-prime $z$-radical $z$-ideal). -/
theorem Int.not_isZPrime_span_six : ¬ (Ideal.span {(6 : ℤ)}).IsZPrime := by
  intro hP
  have h23 : (2 : ℤ) * 3 ∈ Ideal.span {(6 : ℤ)} := Ideal.subset_span (by norm_num)
  rcases hP.isPrime.mem_or_mem h23 with h2 | h3
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2; omega
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3; omega

/-- In $\mathbb{Z}$, `(6)` is not $z$-strongly irreducible. -/
theorem Int.not_isZStronglyIrreducible_span_six :
    ¬ (Ideal.span {(6 : ℤ)}).IsZStronglyIrreducible :=
  mt Ideal.isZPrime_iff_isZStronglyIrreducible.mpr Int.not_isZPrime_span_six

/-- In $\mathbb{Z}$, the $z$-closure of `(4)` is `(2)`. -/
theorem Int.zClosure_span_four : (Ideal.span {(4 : ℤ)}).zClosure = Ideal.span {(2 : ℤ)} := by
  refine le_antisymm ?_ ?_
  · exact (Ideal.zClosure_le_iff Int.isZIdeal_span_two).mpr
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩)))
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact (Ideal.zClosure_isZIdeal _).isRadical
      ⟨2, Ideal.le_zClosure _ (Ideal.subset_span (by norm_num))⟩

/-- In $\mathbb{Z}$, the $z$-radical of `(12)` is `(6)`. -/
theorem Int.zRadical_span_twelve :
    (Ideal.span {(12 : ℤ)}).zRadical = Ideal.span {(6 : ℤ)} := by
  refine le_antisymm ?_ ?_
  · calc
      (Ideal.span {(12 : ℤ)}).zRadical ≤ (Ideal.span {(6 : ℤ)}).zRadical :=
        Ideal.zRadical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩)))
      _ = Ideal.span {(6 : ℤ)} := Int.isZIdeal_span_six.zRadical_eq
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact (Ideal.zRadical_isZIdeal _).isRadical
      ⟨2, Ideal.le_zRadical _ (Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩)⟩

private lemma int_not_four_dvd_natAbs_of_isZIdeal {a : ℤ} (ha0 : a ≠ 0)
    (hA : (Ideal.span {a}).IsZIdeal) : ¬ (4 ∣ a.natAbs) := by
  rintro ⟨k, hk⟩
  have hsq : ((2 * (k : ℤ)) ^ 2) ∈ Ideal.span {a} := by
    refine Ideal.mem_span_singleton.mpr ?_
    have h4k : a = 4 * (k : ℤ) ∨ a = -(4 * (k : ℤ)) := by omega
    rcases h4k with rfl | rfl
    · exact ⟨k, by ring⟩
    · exact ⟨-k, by ring⟩
  have hmem : (2 * (k : ℤ)) ∈ Ideal.span {a} := hA.isRadical ⟨2, hsq⟩
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hmem
  have hnat : 2 * k = 4 * k * m.natAbs := by
    have h := congrArg Int.natAbs hm
    simpa [Int.natAbs_mul, hk] using h
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by omega)
  rcases Nat.eq_zero_or_pos m.natAbs with hm0 | hm0
  · rw [hm0, mul_zero] at hnat; omega
  · nlinarith

/-- In $\mathbb{Z}$, the ideal `(4)` satisfies `A ⊓ B ≤ (4) → A ≤ (4) ∨ B ≤ (4)` for all
$z$-ideals `A, B : Ideal ℤ`, demonstrating that the `IsZIdeal` requirement in
`Ideal.IsZStronglyIrreducible` cannot be dropped. -/
theorem Int.forall_isZIdeal_inf_le_span_four {A B : Ideal ℤ} (hA : A.IsZIdeal) (hB : B.IsZIdeal)
    (hAB : A ⊓ B ≤ Ideal.span {(4 : ℤ)}) :
    A ≤ Ideal.span {(4 : ℤ)} ∨ B ≤ Ideal.span {(4 : ℤ)} := by
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal A
  obtain ⟨b, hb⟩ := Submodule.IsPrincipal.principal B
  change A = Ideal.span {a} at ha
  change B = Ideal.span {b} at hb
  subst ha hb
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Or.inl (by simp)
  rcases eq_or_ne b 0 with rfl | hb0
  · exact Or.inr (by simp)
  exfalso
  have ha4 : a.natAbs % 4 ≠ 0 := by
    have h := int_not_four_dvd_natAbs_of_isZIdeal ha0 hA
    omega
  have hb4 : b.natAbs % 4 ≠ 0 := by
    have h := int_not_four_dvd_natAbs_of_isZIdeal hb0 hB
    omega
  have h_mod4 : ∀ {x : ℤ}, x ∈ Ideal.span {a} → x ∈ Ideal.span {b} →
      x.natAbs % 4 = 0 := fun hxa hxb ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hAB ⟨hxa, hxb⟩)
    omega
  have hab_mod : (a.natAbs * b.natAbs) % 4 = 0 := by
    have h := h_mod4 (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
      (Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩)
    rwa [Int.natAbs_mul] at h
  by_cases h22 : a.natAbs % 4 = 2 ∧ b.natAbs % 4 = 2
  · let a' : ℕ := a.natAbs / 2
    let b' : ℕ := b.natAbs / 2
    let x : ℤ := ((2 * a' * b' : ℕ) : ℤ)
    have ha_eq : a.natAbs = 2 * a' := by dsimp only [a']; omega
    have hb_eq : b.natAbs = 2 * b' := by dsimp only [b']; omega
    have hxa : x ∈ Ideal.span {a} := by
      refine Ideal.mem_span_singleton.mpr (Int.natAbs_dvd_natAbs.mp ⟨b', ?_⟩)
      simp only [x, Int.natAbs_natCast]
      rw [ha_eq]
    have hxb : x ∈ Ideal.span {b} := by
      refine Ideal.mem_span_singleton.mpr (Int.natAbs_dvd_natAbs.mp ⟨a', ?_⟩)
      simp only [x, Int.natAbs_natCast]
      rw [hb_eq, mul_right_comm 2 a' b']
    have hx4 := h_mod4 hxa hxb
    simp only [x, Int.natAbs_natCast] at hx4
    have ha'_odd : a' % 2 = 1 := by dsimp only [a']; omega
    have hb'_odd : b' % 2 = 1 := by dsimp only [b']; omega
    have hmul_odd : (a' * b') % 2 = 1 := by rw [Nat.mul_mod, ha'_odd, hb'_odd]
    rw [mul_assoc 2 a' b'] at hx4
    omega
  · rw [Nat.mul_mod] at hab_mod
    have ha_vals : a.natAbs % 4 = 1 ∨ a.natAbs % 4 = 2 ∨ a.natAbs % 4 = 3 := by omega
    have hb_vals : b.natAbs % 4 = 1 ∨ b.natAbs % 4 = 2 ∨ b.natAbs % 4 = 3 := by omega
    rcases ha_vals with ha1 | ha2 | ha3 <;> rcases hb_vals with hb1 | hb2 | hb3
    all_goals simp_all

/-- In $\mathbb{Z}$, `(4)` is not $z$-strongly irreducible (witnessed via
`Int.not_isZIdeal_span_four` despite `Int.forall_isZIdeal_inf_le_span_four`). -/
theorem Int.not_isZStronglyIrreducible_span_four :
    ¬ (Ideal.span {(4 : ℤ)}).IsZStronglyIrreducible :=
  fun h ↦ Int.not_isZIdeal_span_four h.isZIdeal

end IntWitnesses

/-! ### 2. Non-Ring Commutative Semiring Witnesses on $\mathbb{N}$ -/

section NatWitnesses

/-- The ideal `{n : ℕ | n ≠ 1}` of non-unit natural numbers in `ℕ`. -/
def Nat.nonUnitIdeal : Ideal ℕ where
  carrier := {n : ℕ | n ≠ 1}
  zero_mem' := by decide
  add_mem' {a b} ha hb := by
    change a + b ≠ 1
    change a ≠ 1 at ha
    change b ≠ 1 at hb
    omega
  smul_mem' c {a} ha := by
    change c * a ≠ 1
    change a ≠ 1 at ha
    intro h
    exact ha (Nat.eq_one_of_mul_eq_one_left h)

/-- Membership characterization for `Nat.nonUnitIdeal`. -/
@[simp, grind =]
theorem Nat.mem_nonUnitIdeal_iff {n : ℕ} : n ∈ Nat.nonUnitIdeal ↔ n ≠ 1 := Iff.rfl

/-- `Nat.nonUnitIdeal` is a maximal ideal of `ℕ`. -/
theorem Nat.isMaximal_nonUnitIdeal : Nat.nonUnitIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨by simp, fun J x _ hx hxJ ↦ ?_⟩
  have hx1 : x = 1 := not_not.mp (Nat.mem_nonUnitIdeal_iff.not.mp hx)
  exact hx1 ▸ hxJ

/-- `Nat.nonUnitIdeal` is the unique maximal ideal of the commutative semiring `ℕ`. -/
theorem Nat.eq_nonUnitIdeal_of_isMaximal {M : Ideal ℕ} (hM : M.IsMaximal) :
    M = Nat.nonUnitIdeal := by
  refine hM.eq_of_le Nat.isMaximal_nonUnitIdeal.ne_top fun x hx ↦ ?_
  rw [Nat.mem_nonUnitIdeal_iff]
  rintro rfl
  exact hM.ne_top (M.eq_top_of_isUnit_mem hx isUnit_one)

/-- `Nat.nonUnitIdeal` is $z$-maximal in `ℕ`. -/
theorem Nat.isZMaximal_nonUnitIdeal : Nat.nonUnitIdeal.IsZMaximal :=
  Nat.isMaximal_nonUnitIdeal.isZMaximal

/-- `Nat.nonUnitIdeal` is $z$-prime in `ℕ`. -/
theorem Nat.isZPrime_nonUnitIdeal : Nat.nonUnitIdeal.IsZPrime :=
  Ideal.isZPrime_of_isPrime_and_isZIdeal
    Nat.isMaximal_nonUnitIdeal.isPrime Nat.isMaximal_nonUnitIdeal.isZIdeal

/-- `Nat.nonUnitIdeal` is $z$-strongly irreducible in `ℕ`. -/
theorem Nat.isZStronglyIrreducible_nonUnitIdeal : Nat.nonUnitIdeal.IsZStronglyIrreducible :=
  Nat.isZPrime_nonUnitIdeal.isZStronglyIrreducible

/-- In `ℕ`, the zero ideal `(⊥ : Ideal ℕ)` is prime. -/
theorem Nat.isPrime_bot : (⊥ : Ideal ℕ).IsPrime := by
  refine ⟨bot_ne_top, fun {a b} hab ↦ ?_⟩
  rw [Ideal.mem_bot] at hab ⊢
  exact mul_eq_zero.mp hab

/-- In the non-ring semiring `ℕ`, the prime ideal `(⊥ : Ideal ℕ)` is not a ring $z$-ideal,
since every maximal ideal containing `0` is `Nat.nonUnitIdeal`, which also contains `2`. -/
theorem Nat.not_isZIdeal_bot : ¬ (⊥ : Ideal ℕ).IsZIdeal := by
  intro hbot
  have h2 : (2 : ℕ) ∈ (⊥ : Ideal ℕ) := by
    refine hbot (Ideal.zero_mem _) fun 𝔪 h𝔪 _ ↦ ?_
    rw [Nat.eq_nonUnitIdeal_of_isMaximal h𝔪, Nat.mem_nonUnitIdeal_iff]
    decide
  rw [Ideal.mem_bot] at h2
  omega

/-- In `ℕ`, `(⊥ : Ideal ℕ)` is prime yet not $z$-prime. -/
theorem Nat.not_isZPrime_bot : ¬ (⊥ : Ideal ℕ).IsZPrime :=
  fun h ↦ Nat.not_isZIdeal_bot h.isZIdeal

/-- In `ℕ`, the principal ideal `(2)` is not a ring $z$-ideal. -/
theorem Nat.not_isZIdeal_span_two : ¬ (Ideal.span {(2 : ℕ)}).IsZIdeal := by
  intro hZ
  have h3 : (3 : ℕ) ∈ Ideal.span {(2 : ℕ)} := by
    refine hZ (Ideal.subset_span (Set.mem_singleton (2 : ℕ))) fun 𝔪 h𝔪 _ ↦ ?_
    rw [Nat.eq_nonUnitIdeal_of_isMaximal h𝔪, Nat.mem_nonUnitIdeal_iff]
    decide
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3
  omega

/-- In `ℕ`, the $z$-closure of `(2)` is `Nat.nonUnitIdeal`. -/
theorem Nat.zClosure_span_two : (Ideal.span {(2 : ℕ)}).zClosure = Nat.nonUnitIdeal := by
  refine le_antisymm ?_ ?_
  · exact (Ideal.zClosure_le_iff Nat.isMaximal_nonUnitIdeal.isZIdeal).mpr
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simp)))
  · intro n hn
    rw [Nat.mem_nonUnitIdeal_iff] at hn
    exact Ideal.isZIdeal_iff_maximalIdealInter_le.mp (Ideal.zClosure_isZIdeal _) 2
      (Ideal.le_zClosure _ (Ideal.subset_span (Set.mem_singleton (2 : ℕ)))) <|
      Ideal.mem_maximalIdealInter_iff.mpr fun 𝔪 h𝔪 _ ↦ by
        rwa [Nat.eq_nonUnitIdeal_of_isMaximal h𝔪, Nat.mem_nonUnitIdeal_iff]

end NatWitnesses

/-! ### 3. Nontrivial Non-Domain BZI-Ring Witnesses on $\mathrm{Fin}\, 2 \to \mathbb{Q}$ -/

section FinTwoRatWitnesses

/-- Any direct product `ι → K` of copies of a field `K` is von Neumann regular. -/
theorem Ring.isVonNeumannRegular_pi_field {ι K : Type*} [Field K] :
    Ring.IsVonNeumannRegular (ι → K) := by
  refine ⟨fun f ↦ ⟨fun i ↦ (f i)⁻¹, funext fun i ↦ ?_⟩⟩
  by_cases hi : f i = 0
  · simp [hi]
  · simp [hi]

/-- The product ring `Fin 2 → ℚ` is a nontrivial non-domain bzi-ring. -/
theorem Ring.isBZISemiring_fin_two_rat : Ring.IsBZISemiring (Fin 2 → ℚ) :=
  let _ : Ring.IsVonNeumannRegular (Fin 2 → ℚ) := Ring.isVonNeumannRegular_pi_field
  Ring.IsBZISemiring.of_isVonNeumannRegular

/-- In `Fin 2 → ℚ`, the zero ideal `(⊥ : Ideal (Fin 2 → ℚ))` is a ring $z$-ideal. -/
theorem Ideal.isZIdeal_bot_fin_two_rat : (⊥ : Ideal (Fin 2 → ℚ)).IsZIdeal :=
  ((Ring.isVonNeumannRegular_comm_tfae (Fin 2 → ℚ)).out 1 4 rfl rfl).mp
    Ring.isVonNeumannRegular_pi_field _

/-- In `Fin 2 → ℚ`, the zero ideal is a $z$-radical ideal. -/
theorem Ideal.isZRadical_bot_fin_two_rat : (⊥ : Ideal (Fin 2 → ℚ)).IsZRadical :=
  Ideal.isZIdeal_bot_fin_two_rat.isZRadical

/-- In `Fin 2 → ℚ`, the zero ideal is a $z$-ideal and $z$-radical ideal that is not $z$-prime. -/
theorem Ideal.not_isZPrime_bot_fin_two_rat : ¬ (⊥ : Ideal (Fin 2 → ℚ)).IsZPrime := by
  intro hP
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
  have hmul : e₀ * e₁ ∈ (⊥ : Ideal (Fin 2 → ℚ)) := by
    rw [Ideal.mem_bot]
    ext i
    fin_cases i <;> simp [e₀, e₁]
  rcases hP.isPrime.mem_or_mem hmul with h0 | h1
  · rw [Ideal.mem_bot] at h0
    have := congrFun h0 0
    simp [e₀] at this
  · rw [Ideal.mem_bot] at h1
    have := congrFun h1 1
    simp [e₁] at this

end FinTwoRatWitnesses
