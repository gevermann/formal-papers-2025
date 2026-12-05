module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Papers.arxiv_2511_15834.PrimeSquareSymmetry

import Mathlib.GroupTheory.OrderOfElement

/-!
# Prime-Square $p$-Circular Polygons and Main Sentences (e)–(f)

Formalization under standard Lean axioms of the $2\pi / p$-rotationally invariant polygon count,
rotational orbit fiber sizes, and Main Sentences (e)–(f) for inscribed $p^{2}$-polygons
($p \ge 3$ prime):
1. Enumeration of $2\pi / p$-invariant polygons (`C_p(p^2)`):
   $|C_p(p^2)| = \frac{p - 1}{2} p^{p - 1} (p - 1)!$.
2. Rotational fiber cardinalities over `RegularPolygonClass (p ^ 2)` (`1`),
   `PAxialPolygonClass p` (`p`), and `PCircularPolygonClass p` (`p`), together with the
   sigma-partition of `C_p(p^2)` into these three categories.
3. Main Sentence (e): enumeration of $p$-circular $p^{2}$-polygons `|X_c(p^2)|` and the true
   class decomposition `|X_c(p^2)| + |X_p(p^2)| + |X_{p^2}(p^2)|` for
   `{ C : InscribedPolygonClass (p ^ 2) // C.IsPCircular ∨ p ≤ C.numSymmetryAxes }`.
4. Main Sentence (f): enumeration of asymmetric non-circular $p^{2}$-polygons `|X_a(p^2)|`.

## Main declarations

- **$2\pi/p$-invariant polygons and fibers**: `two_mul_card_r_p_fixed_prime_sq`,
  `card_r_p_fixed_prime_sq`, `card_toClass_fiber_regular_prime_sq`,
  `card_toClass_fiber_pAxial_prime_sq`, `card_rotStabilizer_pCircular_prime_sq`,
  `card_toClass_fiber_pCircular_prime_sq`, `card_r_p_fixed_partition_prime_sq`.
- **Main Sentence (e) and `X_{c+}` decomposition**:
  `two_mul_p_pow_mul_le_factorial_mul_pow`, `p_mul_card_pCircularPolygonClass_prime_sq`,
  `card_pCircularPolygonClass_prime_sq`, `card_pCircular_or_pAxialOrRegular_prime_sq`,
  `card_pCircular_or_pAxialOrRegular_three_sq`.
- **Main Sentence (f)**: `card_asymmetricNonCircularClass_add_prime_sq`,
  `card_asymmetricNonCircularClass_prime_sq`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex` Part III:
- Section 9.2(e)–(f).
- Section 10.5: count $|C_p(p^2)|$ of
  $2\pi/p$-invariant polygons, fiber sizes (`1`, `p`, `p`), Main Sentence (e) (`|X_c(p^2)|`), and
  the true class count `|X_c(p^2)| + |X_p(p^2)| + |X_{p^2}(p^2)|`.
- Section 10.6:
  Main Sentence (f) (`|X_a(p^2)|`).

## Formalization Notes

In Section 10.5 (for $p = 3$ and in the heading before the general proof), the prose denotes the
polygon count $|C_p(p^2)| = \frac{p-1}{2} p^{p-1} (p-1)!$ (which equals $18$ at $p = 3$) by
$|X_{c+}(9)|$ and describes it as a count of equivalence classes with $0$, $3$, or $9$ axes,
whereas the true class count `|X_c(p^2)| + |X_p(p^2)| + |X_{p^2}(p^2)|` equals `8` at `p = 3`
(`card_pCircular_or_pAxialOrRegular_three_sq`); Main Sentence (e) itself is unaffected because
step 2 subtracts `1 * |X_{p^2}(p^2)|` and step 3 subtracts `p * |X_p(p^2)|` before dividing by `p`.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. $2\pi/p$-Invariant Polygons (`C_p(p^2)`) and Rotational Fiber Sizes -/

section InvariantPolygonsAndFibers

private lemma orderOf_dihedral_r_eq {n : ℕ} (a : ZMod n) :
    orderOf (DihedralGroup.r a) = addOrderOf a := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, DihedralGroup.r_pow, ← DihedralGroup.r_zero,
      DihedralGroup.r.injEq, mul_comm, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_comm]
    have h := pow_orderOf_eq_one (DihedralGroup.r a)
    rw [DihedralGroup.r_pow, ← DihedralGroup.r_zero, DihedralGroup.r.injEq] at h
    exact h

private lemma orderOf_r_p_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    orderOf (DihedralGroup.r (p : ZMod (p ^ 2))) = p := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hadd : addOrderOf (p : ZMod (p ^ 2)) = p := by
    rw [ZMod.addOrderOf_coe p hp2_pos.ne', Nat.gcd_eq_right (dvd_pow_self p (by decide)),
      sq, Nat.mul_div_cancel_left p hp.pos]
  exact (orderOf_dihedral_r_eq (p : ZMod (p ^ 2))).trans hadd

/-- Twice the number of $2\pi/p$-invariant inscribed `p^2`-polygons (`|C_p(p^2)|`) equals
`(p - 1) * p ^ (p - 1) * (p - 1)!` for prime `p ≥ 3`. -/
theorem two_mul_card_r_p_fixed_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    2 * Nat.card { P : InscribedPolygon (p ^ 2) //
        DihedralGroup.r (p : ZMod (p ^ 2)) • P = P } =
      (p - 1) * p ^ (p - 1) * (p - 1).factorial := by
  have hn3 : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd : Odd (p ^ 2) := hp_odd.pow
  have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hgcd : Nat.gcd (p ^ 2) (p : ZMod (p ^ 2)).val = p := by
    rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_eq_right (dvd_pow_self p (by decide))]
  have hdiv : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel_left p hp.pos]
  rw [InscribedPolygon.two_mul_card_subtype hn3
      (fun P ↦ DihedralGroup.r (p : ZMod (p ^ 2)) • P = P),
    card_r_smul_ofEquiv_odd hn3 hodd (p : ZMod (p ^ 2)), hgcd, hdiv, Nat.totient_prime hp]
  ring

/-- The number of $2\pi/p$-invariant inscribed `p^2`-polygons (`|C_p(p^2)|`) equals
`((p - 1) / 2) * p ^ (p - 1) * (p - 1)!` for prime `p ≥ 3`. -/
theorem card_r_p_fixed_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card { P : InscribedPolygon (p ^ 2) //
        DihedralGroup.r (p : ZMod (p ^ 2)) • P = P } =
      ((p - 1) / 2) * p ^ (p - 1) * (p - 1).factorial := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have htwo : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have h := two_mul_card_r_p_fixed_prime_sq hp hp3
  have h2 : 2 * Nat.card { P : InscribedPolygon (p ^ 2) //
        DihedralGroup.r (p : ZMod (p ^ 2)) • P = P } =
      2 * (((p - 1) / 2) * p ^ (p - 1) * (p - 1).factorial) := by
    calc
      2 * Nat.card { P : InscribedPolygon (p ^ 2) //
            DihedralGroup.r (p : ZMod (p ^ 2)) • P = P }
        = (p - 1) * p ^ (p - 1) * (p - 1).factorial := h
      _ = (2 * ((p - 1) / 2)) * p ^ (p - 1) * (p - 1).factorial := by rw [htwo]
      _ = 2 * (((p - 1) / 2) * p ^ (p - 1) * (p - 1).factorial) := by ring
  omega

/-- Every regular `p^2`-polygon class has rotational fiber cardinality `1`. -/
theorem card_toClass_fiber_regular_prime_sq {p : ℕ} (hp : Nat.Prime p)
    (C : RegularPolygonClass (p ^ 2)) :
    Nat.card { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 } = 1 := by
  obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
  have hax : P₀.numSymmetryAxes = p ^ 2 := by
    rw [← InscribedPolygonClass.numSymmetryAxes_toClass, hP₀, C.2]
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hmul := P₀.card_toClass_fiber_mul_numSymmetryAxes (by omega)
  rw [hP₀, hax] at hmul
  have h1 : Nat.card { Q : InscribedPolygon (p ^ 2) // Q.toClass = C.1 } * p ^ 2 = 1 * p ^ 2 := by
    simpa [one_mul] using hmul
  exact Nat.eq_of_mul_eq_mul_right hp2_pos h1

/-- Every `p`-axial `p^2`-polygon class has rotational fiber cardinality `p`. -/
theorem card_toClass_fiber_pAxial_prime_sq {p : ℕ} (hp : Nat.Prime p)
    (C : PAxialPolygonClass p) :
    Nat.card { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 } = p := by
  obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
  have hax : P₀.numSymmetryAxes = p := by
    rw [← InscribedPolygonClass.numSymmetryAxes_toClass, hP₀, C.2]
  have hmul := P₀.card_toClass_fiber_mul_numSymmetryAxes (by rw [hax]; exact hp.one_le)
  rw [hP₀, hax] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (sq p))

/-- Every `$p$-circular` `p^2`-polygon has rotational stabilizer of cardinality `p`. -/
theorem card_rotStabilizer_pCircular_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {P : InscribedPolygon (p ^ 2)} (hP : P.IsPCircular) :
    Nat.card P.rotStabilizer = p := by
  classical
  have : NeZero (p ^ 2) := P.neZero
  have hn3 : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
  have hP' := (P.isPCircular_def).mp hP
  have hstab := P.card_toClass_fiber_mul_card_rotStabilizer
  have hdvd : Nat.card P.rotStabilizer ∣ p ^ 2 :=
    ⟨Nat.card { Q : InscribedPolygon (p ^ 2) // Q.toClass = P.toClass }, by
      rw [mul_comm, hstab]⟩
  let g : P.rotStabilizer :=
    ⟨⟨DihedralGroup.r (p : ZMod (p ^ 2)), TauCeti.r_mem_dihedralRotations _⟩,
      P.mem_rotStabilizer_iff.mpr (by rw [Subgroup.smul_def]; exact hP'.2)⟩
  let _ : Fintype P.rotStabilizer := Fintype.ofFinite _
  have hord_g : orderOf g = p := by
    have hc1 : orderOf (g.1 : DihedralGroup (p ^ 2)) = orderOf g.1 := Subgroup.orderOf_coe g.1
    have hc2 : orderOf g.1 = orderOf g := Subgroup.orderOf_coe g
    rw [← hc2, ← hc1]
    exact orderOf_r_p_prime_sq hp
  have hp_dvd : p ∣ Nat.card P.rotStabilizer := by
    rw [Nat.card_eq_fintype_card]
    conv_lhs => rw [← hord_g]
    exact orderOf_dvd_card
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rcases Nat.le_succ_iff.mp hk_le with hk1 | rfl
  · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
    · have hk : k = 0 := Nat.le_zero.mp hk0
      rw [hk, pow_zero] at hk_eq
      rw [hk_eq] at hp_dvd
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one hp_dvd) (by omega)
    · simpa using hk_eq
  · exfalso
    rw [hk_eq] at hstab
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hfib1 : Nat.card { Q : InscribedPolygon (p ^ 2) // Q.toClass = P.toClass } = 1 :=
      Nat.eq_of_mul_eq_mul_right hp2_pos (by simpa [one_mul] using hstab)
    let _ : Fintype { Q : InscribedPolygon (p ^ 2) // Q.toClass = P.toClass } :=
      Fintype.ofFinite _
    have hsub : Subsingleton { Q : InscribedPolygon (p ^ 2) // Q.toClass = P.toClass } :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hfib1])
    have hr1 : DihedralGroup.r (1 : ZMod (p ^ 2)) • P = P :=
      congrArg Subtype.val (Subsingleton.elim
        (⟨DihedralGroup.r (1 : ZMod (p ^ 2)) • P, InscribedPolygon.toClass_r_smul 1 P⟩ :
          { Q : InscribedPolygon (p ^ 2) // Q.toClass = P.toClass })
        ⟨P, rfl⟩)
    have hreg : P.numSymmetryAxes = p ^ 2 :=
      (P.numSymmetryAxes_eq_self_iff_r_one_smul hn3).mpr hr1
    rw [hP'.1] at hreg
    omega

/-- Every `$p$-circular` `p^2`-polygon class has rotational fiber cardinality `p`. -/
theorem card_toClass_fiber_pCircular_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (C : PCircularPolygonClass p) :
    Nat.card { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 } = p := by
  obtain ⟨P₀, hP₀⟩ := InscribedPolygon.toClass_surjective C.1
  have hP₀_circ : P₀.IsPCircular := by
    rw [← InscribedPolygonClass.isPCircular_toClass, hP₀]
    exact C.2
  have hmul := P₀.card_toClass_fiber_mul_card_rotStabilizer
  rw [hP₀, card_rotStabilizer_pCircular_prime_sq hp hp3 hP₀_circ] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (sq p))

private abbrev RPFixedClass (p : ℕ) : Type :=
  RegularPolygonClass (p ^ 2) ⊕ PAxialPolygonClass p ⊕ PCircularPolygonClass p

private def rpFixedClassVal {p : ℕ} : RPFixedClass p → InscribedPolygonClass (p ^ 2) :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

private lemma rpFixedClassVal_injective {p : ℕ} (hp : Nat.Prime p) :
    Function.Injective (@rpFixedClassVal p) := by
  have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  have hp_pos : 0 < p := hp.pos
  rintro (⟨C₁, hC₁⟩ | ⟨C₁, hC₁⟩ | ⟨C₁, hC₁⟩)
      (⟨C₂, hC₂⟩ | ⟨C₂, hC₂⟩ | ⟨C₂, hC₂⟩) heq <;>
    dsimp [rpFixedClassVal] at heq
  · exact congrArg Sum.inl (Subtype.ext heq)
  · exact absurd (heq ▸ hC₁) (by rw [hC₂]; omega)
  · exact absurd (heq ▸ hC₁) (by rw [hC₂.numSymmetryAxes_eq_zero]; positivity)
  · exact absurd (heq ▸ hC₁) (by rw [hC₂]; omega)
  · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Subtype.ext heq)
  · exact absurd (heq ▸ hC₁) (by rw [hC₂.numSymmetryAxes_eq_zero]; omega)
  · exact absurd (heq ▸ hC₁.numSymmetryAxes_eq_zero) (by rw [hC₂]; positivity)
  · exact absurd (heq ▸ hC₁.numSymmetryAxes_eq_zero) (by rw [hC₂]; omega)
  · exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Subtype.ext heq)

private lemma r_p_smul_eq_self_of_toClass_eq_rpFixedClass {p : ℕ} (hp : Nat.Prime p)
    {P : InscribedPolygon (p ^ 2)} {C : RPFixedClass p} (hC : P.toClass = rpFixedClassVal C) :
    DihedralGroup.r (p : ZMod (p ^ 2)) • P = P := by
  have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  rcases C with ⟨C, hreg⟩ | ⟨C, hax⟩ | ⟨C, hcirc⟩
  · have hle : p ≤ P.numSymmetryAxes := by
      dsimp [rpFixedClassVal] at hC
      rw [← InscribedPolygonClass.numSymmetryAxes_toClass, hC, hreg]
      exact hlt.le
    exact P.r_p_smul_eq_self_of_p_le_numSymmetryAxes hp hle
  · have hle : p ≤ P.numSymmetryAxes := by
      dsimp [rpFixedClassVal] at hC
      rw [← InscribedPolygonClass.numSymmetryAxes_toClass, hC, hax]
    exact P.r_p_smul_eq_self_of_p_le_numSymmetryAxes hp hle
  · have hP_circ : P.IsPCircular := by
      rw [← InscribedPolygonClass.isPCircular_toClass, hC]
      exact hcirc
    exact (P.isPCircular_def.mp hP_circ).2

private noncomputable def rpFixedClassify {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (P : { P : InscribedPolygon (p ^ 2) //
      DihedralGroup.r (p : ZMod (p ^ 2)) • P = P }) : RPFixedClass p := by
  classical
  exact if hreg : P.1.numSymmetryAxes = p ^ 2 then
    Sum.inl ⟨P.1.toClass, by rwa [InscribedPolygonClass.numSymmetryAxes_toClass]⟩
  else if hax : P.1.numSymmetryAxes = p then
    Sum.inr (Sum.inl ⟨P.1.toClass, by rwa [InscribedPolygonClass.numSymmetryAxes_toClass]⟩)
  else
    Sum.inr (Sum.inr ⟨P.1.toClass, by
      rw [InscribedPolygonClass.isPCircular_toClass, InscribedPolygon.isPCircular_def]
      refine ⟨?_, P.2⟩
      rcases P.1.numSymmetryAxes_mem_prime_sq hp with h0 | h1 | hp_eq | hp2_eq
      · exact h0
      · exfalso
        have hle : p ≤ P.1.numSymmetryAxes := by
          rw [P.1.p_le_numSymmetryAxes_iff hp]
          have hne : P.1.symmetryAxes.Nonempty := Set.nonempty_of_ncard_ne_zero (by
            rw [← P.1.numSymmetryAxes_def, h1]; decide)
          obtain ⟨s, hs⟩ := hne
          exact ⟨⟨s, P.1.mem_symmetryAxes_iff.mp hs⟩, P.2⟩
        omega
      · exact absurd hp_eq hax
      · exact absurd hp2_eq hreg⟩)

private lemma rpFixedClassVal_rpFixedClassify {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (P : { P : InscribedPolygon (p ^ 2) //
      DihedralGroup.r (p : ZMod (p ^ 2)) • P = P }) :
    rpFixedClassVal (rpFixedClassify hp hp3 P) = P.1.toClass := by
  dsimp [rpFixedClassify]
  split_ifs <;> rfl

private lemma sigma_fiber_ext {p : ℕ} {C₁ C₂ : RPFixedClass p} {P : InscribedPolygon (p ^ 2)}
    (h₁ : P.toClass = rpFixedClassVal C₁) (h₂ : P.toClass = rpFixedClassVal C₂)
    (hC : C₁ = C₂) :
    (⟨C₁, ⟨P, h₁⟩⟩ : Σ C : RPFixedClass p,
        { Q : InscribedPolygon (p ^ 2) // Q.toClass = rpFixedClassVal C }) =
      ⟨C₂, ⟨P, h₂⟩⟩ := by
  cases hC
  rfl

private noncomputable def rpFixedEquivSigma {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    { P : InscribedPolygon (p ^ 2) //
        DihedralGroup.r (p : ZMod (p ^ 2)) • P = P } ≃
      Σ C : RPFixedClass p,
        { P : InscribedPolygon (p ^ 2) // P.toClass = rpFixedClassVal C } where
  toFun P := ⟨rpFixedClassify hp hp3 P, ⟨P.1, (rpFixedClassVal_rpFixedClassify hp hp3 P).symm⟩⟩
  invFun x := ⟨x.2.1, r_p_smul_eq_self_of_toClass_eq_rpFixedClass hp x.2.2⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨C, ⟨P, hP⟩⟩
    have hC : rpFixedClassify hp hp3
        ⟨P, r_p_smul_eq_self_of_toClass_eq_rpFixedClass hp hP⟩ = C :=
      rpFixedClassVal_injective hp
        ((rpFixedClassVal_rpFixedClassify hp hp3 _).trans hP)
    exact sigma_fiber_ext _ hP hC

private def sigmaSumEquiv {A B : Type*} (F : A ⊕ B → Type*) :
    (Σ x : A ⊕ B, F x) ≃ (Σ a : A, F (Sum.inl a)) ⊕ (Σ b : B, F (Sum.inr b)) where
  toFun
    | ⟨Sum.inl a, x⟩ => Sum.inl ⟨a, x⟩
    | ⟨Sum.inr b, x⟩ => Sum.inr ⟨b, x⟩
  invFun
    | Sum.inl ⟨a, x⟩ => ⟨Sum.inl a, x⟩
    | Sum.inr ⟨b, x⟩ => ⟨Sum.inr b, x⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Partition of `C_p(p^2)` into rotational fibers over `RegularPolygonClass (p ^ 2)` (size `1`),
`PAxialPolygonClass p` (size `p`), and `PCircularPolygonClass p` (size `p`). -/
theorem card_r_p_fixed_partition_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
        p * Nat.card (PCircularPolygonClass p) =
      Nat.card { P : InscribedPolygon (p ^ 2) //
        DihedralGroup.r (p : ZMod (p ^ 2)) • P = P } := by
  classical
  let e1 := rpFixedEquivSigma hp hp3
  let e2 := sigmaSumEquiv (fun C : RPFixedClass p ↦
    { P : InscribedPolygon (p ^ 2) // P.toClass = rpFixedClassVal C })
  let e3 : (Σ C : RegularPolygonClass (p ^ 2),
        { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }) ⊕
      (Σ C : PAxialPolygonClass p ⊕ PCircularPolygonClass p,
        { P : InscribedPolygon (p ^ 2) // P.toClass = rpFixedClassVal (Sum.inr C) }) ≃
      (Σ C : RegularPolygonClass (p ^ 2),
        { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }) ⊕
      ((Σ C : PAxialPolygonClass p,
        { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }) ⊕
      (Σ C : PCircularPolygonClass p,
        { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 })) :=
    Equiv.sumCongr
      (Equiv.refl (Σ C : RegularPolygonClass (p ^ 2),
        { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }))
      (sigmaSumEquiv (fun C : PAxialPolygonClass p ⊕ PCircularPolygonClass p ↦
        { P : InscribedPolygon (p ^ 2) // P.toClass = rpFixedClassVal (Sum.inr C) }))
  rw [Nat.card_congr ((e1.trans e2).trans e3), Nat.card_sum, Nat.card_sum,
    Nat.card_sigma, Nat.card_sigma, Nat.card_sigma]
  have h1 : (∑ C : RegularPolygonClass (p ^ 2),
        Nat.card { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }) =
      Nat.card (RegularPolygonClass (p ^ 2)) := by
    simp_rw [card_toClass_fiber_regular_prime_sq hp, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have h2 : (∑ C : PAxialPolygonClass p,
        Nat.card { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }) =
      p * Nat.card (PAxialPolygonClass p) := by
    simp_rw [card_toClass_fiber_pAxial_prime_sq hp, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm _ p, Nat.card_eq_fintype_card]
  have h3 : (∑ C : PCircularPolygonClass p,
        Nat.card { P : InscribedPolygon (p ^ 2) // P.toClass = C.1 }) =
      p * Nat.card (PCircularPolygonClass p) := by
    simp_rw [card_toClass_fiber_pCircular_prime_sq hp hp3, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm _ p, Nat.card_eq_fintype_card]
  rw [h1, h2, h3, add_assoc]

end InvariantPolygonsAndFibers

/-! ### 2. Main Sentence (e): `|X_c(p^2)|` and `X_{c+}` Decomposition -/

section MainSentenceE

private lemma two_pow_mul_factorial_le_factorial_two_mul (k : ℕ) :
    2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 ^ (k + 1) * (k + 1).factorial = (2 * (k + 1)) * (2 ^ k * k.factorial) := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    have hrhs : (2 * (k + 1)).factorial = (2 * (k + 1)) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [hstep, hrhs]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- Domination inequality ensuring the subtraction inside Main Sentence (e) never underflows in `ℕ`
for prime `p ≥ 3`. -/
theorem two_mul_p_pow_mul_le_factorial_mul_pow {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial ≤ (p - 1).factorial * p ^ (p - 2) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hp_odd
  have hk_pos : 1 ≤ k := by omega
  have hdiv : (p - 1) / 2 = k := by omega
  have hp1 : p - 1 = 2 * k := by omega
  have hle_exp : k ≤ p - 2 := by omega
  have hfac : 2 ^ k * k.factorial ≤ (2 * k).factorial :=
    two_pow_mul_factorial_le_factorial_two_mul k
  have hpow : p ^ k ≤ p ^ (p - 2) := Nat.pow_le_pow_right hp.pos hle_exp
  rw [hdiv, hp1, mul_pow]
  calc
    2 ^ k * p ^ k * k.factorial = (2 ^ k * k.factorial) * p ^ k := by ring
    _ ≤ (2 * k).factorial * p ^ (p - 2) := Nat.mul_le_mul hfac hpow

/-- Cleared-`p` form of **Main Sentence (e)** for prime `p ≥ 3`:
`p * |X_c(p^2)| = p * (((p - 1) / 2) * ((p - 1)! * p^(p - 2) - (2p)^((p - 1)/2) * ((p - 1)/2)!`
`+ (p - 1)))`. -/
theorem p_mul_card_pCircularPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    p * Nat.card (PCircularPolygonClass p) =
      p * (((p - 1) / 2) * ((p - 1).factorial * p ^ (p - 2) -
        (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial + (p - 1))) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have htwo : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  let k : ℕ := (p - 1) / 2
  let A : ℕ := (p - 1).factorial * p ^ (p - 2)
  let B : ℕ := (2 * p) ^ k * k.factorial
  have hBA : B ≤ A := two_mul_p_pow_mul_le_factorial_mul_pow hp hp3
  have hreg : Nat.card (RegularPolygonClass (p ^ 2)) = p * k := by
    calc
      Nat.card (RegularPolygonClass (p ^ 2)) = p * (p - 1) / 2 :=
        card_regularPolygonClass_prime_sq hp hp3
      _ = (2 * (p * k)) / 2 := by rw [← htwo]; congr 1; ring
      _ = p * k := Nat.mul_div_cancel_left _ (by decide)
  have hpr : Nat.card (PAxialPolygonClass p) + Nat.card (RegularPolygonClass (p ^ 2)) = k * B := by
    rw [card_pAxial_add_card_regular_prime_sq hp, card_pAxialOrRegularClass_prime_sq hp hp3]
    dsimp only [k, B]
    rw [mul_assoc]
  have hpart := card_r_p_fixed_partition_prime_sq hp hp3
  rw [card_r_p_fixed_prime_sq hp hp3] at hpart
  have hpow : p ^ (p - 1) = p * p ^ (p - 2) := by
    conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]
    ring
  have heq1 : Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
      p * Nat.card (PCircularPolygonClass p) = p * k * A := by
    calc
      Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
          p * Nat.card (PCircularPolygonClass p)
        = k * p ^ (p - 1) * (p - 1).factorial := hpart
      _ = k * (p * p ^ (p - 2)) * (p - 1).factorial := by rw [hpow]
      _ = p * k * A := by dsimp [A]; ring
  have heq2 : Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
      p * k * (p - 1) = p * k * B := by
    calc
      Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
          p * k * (p - 1)
        = Nat.card (RegularPolygonClass (p ^ 2)) +
            (p - 1) * Nat.card (RegularPolygonClass (p ^ 2)) +
            p * Nat.card (PAxialPolygonClass p) := by rw [hreg]; ring
      _ = (1 + (p - 1)) * Nat.card (RegularPolygonClass (p ^ 2)) +
            p * Nat.card (PAxialPolygonClass p) := by ring
      _ = p * (Nat.card (PAxialPolygonClass p) + Nat.card (RegularPolygonClass (p ^ 2))) := by
          rw [show 1 + (p - 1) = p by omega]; ring
      _ = p * (k * B) := by rw [hpr]
      _ = p * k * B := by ring
  have hsum : p * k * B + p * Nat.card (PCircularPolygonClass p) =
      p * k * A + p * k * (p - 1) := by
    calc
      p * k * B + p * Nat.card (PCircularPolygonClass p)
        = (Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
            p * k * (p - 1)) + p * Nat.card (PCircularPolygonClass p) := by rw [heq2]
      _ = (Nat.card (RegularPolygonClass (p ^ 2)) + p * Nat.card (PAxialPolygonClass p) +
            p * Nat.card (PCircularPolygonClass p)) + p * k * (p - 1) := by ring
      _ = p * k * A + p * k * (p - 1) := by rw [heq1]
  have hrhs : p * k * A + p * k * (p - 1) =
      p * k * B + p * (k * (A - B + (p - 1))) := by
    have hAB : A = (A - B) + B := (Nat.sub_add_cancel hBA).symm
    conv_lhs => arg 1; rw [hAB]
    ring
  rw [hrhs] at hsum
  exact Nat.add_left_cancel hsum

/-- **Main Sentence (e)** for prime `p ≥ 3`:
`|X_c(p^2)| = ((p - 1) / 2) * ((p - 1)! * p^(p - 2) - (2p)^((p - 1)/2) * ((p - 1)/2)! + (p - 1))`.
-/
theorem card_pCircularPolygonClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (PCircularPolygonClass p) =
      ((p - 1) / 2) * ((p - 1).factorial * p ^ (p - 2) -
        (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial + (p - 1)) :=
  Nat.eq_of_mul_eq_mul_left hp.pos (p_mul_card_pCircularPolygonClass_prime_sq hp hp3)

/-- Exact rotational-class decomposition of
`{ C : InscribedPolygonClass (p ^ 2) // C.IsPCircular ∨ p ≤ C.numSymmetryAxes }` into
`PCircularPolygonClass p`, `PAxialPolygonClass p`, and `RegularPolygonClass (p ^ 2)` for prime
`p`, resolving the §10.5 distinction between polygon count `|C_p(p^2)|` and class count. -/
theorem card_pCircular_or_pAxialOrRegular_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    Nat.card { C : InscribedPolygonClass (p ^ 2) //
        C.IsPCircular ∨ p ≤ C.numSymmetryAxes } =
      Nat.card (PCircularPolygonClass p) + Nat.card (PAxialPolygonClass p) +
        Nat.card (RegularPolygonClass (p ^ 2)) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  let e : PCircularPolygonClass p ⊕ PAxialOrRegularClass p ≃
      { C : InscribedPolygonClass (p ^ 2) // C.IsPCircular ∨ p ≤ C.numSymmetryAxes } :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      invFun := fun x ↦
        if hc : x.1.IsPCircular then Sum.inl ⟨x.1, hc⟩
        else Sum.inr ⟨x.1, x.2.resolve_left hc⟩
      left_inv := by
        rintro (⟨C, hC⟩ | ⟨C, hC⟩)
        · simp [hC]
        · have hnc : ¬ C.IsPCircular := fun hc ↦ by
            have h0 := hc.numSymmetryAxes_eq_zero
            omega
          simp [hnc]
      right_inv := fun ⟨C, hC⟩ ↦ by by_cases hc : C.IsPCircular <;> simp [hc] }
  rw [← Nat.card_congr e, Nat.card_sum, ← card_pAxial_add_card_regular_prime_sq hp]
  omega

/-- Evaluation at `p = 3` (`n = 9`): `|C_3(9)| = 18` whereas the true class count
`|X_c(9)| + |X_3(9)| + |X_9(9)|` is `8` (`≠ 18`), confirming the §10.5 intermediate-remark
distinction between invariant polygons and rotational classes. -/
theorem card_pCircular_or_pAxialOrRegular_three_sq :
    Nat.card { P : InscribedPolygon (3 ^ 2) //
          DihedralGroup.r (3 : ZMod (3 ^ 2)) • P = P } = 18 ∧
      Nat.card (PCircularPolygonClass 3) = 2 ∧
      Nat.card { C : InscribedPolygonClass (3 ^ 2) //
          C.IsPCircular ∨ 3 ≤ C.numSymmetryAxes } = 8 := by
  have hp : Nat.Prime 3 := by decide
  have h1 : Nat.card { P : InscribedPolygon (3 ^ 2) //
      DihedralGroup.r (3 : ZMod (3 ^ 2)) • P = P } = 18 := by
    simpa using card_r_p_fixed_prime_sq hp (le_refl 3)
  have h2 : Nat.card (PCircularPolygonClass 3) = 2 := by
    rw [card_pCircularPolygonClass_prime_sq hp (le_refl 3)]
    decide
  have h3 : Nat.card (PAxialPolygonClass 3) = 3 := by
    rw [card_pAxialPolygonClass_prime_sq hp (le_refl 3)]
    decide
  have h4 : Nat.card (RegularPolygonClass (3 ^ 2)) = 3 := by
    rw [card_regularPolygonClass_prime_sq hp (le_refl 3)]
  have h5 := card_pCircular_or_pAxialOrRegular_prime_sq hp
  refine ⟨h1, h2, ?_⟩
  omega

end MainSentenceE

/-! ### 3. Main Sentence (f): `|X_a(p^2)|` -/

section MainSentenceF

/-- Partition identity for `AsymmetricNonCircularClass p` (`X_a(p^2)`),
`SymmetricPolygonClass (p ^ 2)` (`X_{1+}(p^2)`), and `PCircularPolygonClass p` (`X_c(p^2)`)
inside `InscribedPolygonClass (p ^ 2)` (`X(p^2)`). -/
theorem card_asymmetricNonCircularClass_add_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    Nat.card (AsymmetricNonCircularClass p) + Nat.card (SymmetricPolygonClass (p ^ 2)) +
        Nat.card (PCircularPolygonClass p) =
      Nat.card (InscribedPolygonClass (p ^ 2)) := by
  have h1 := card_five_categories_prime_sq hp
  have h2 := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
  have h3 := card_pAxial_add_card_regular_prime_sq hp
  omega

/-- **Main Sentence (f)** for prime `p ≥ 3`: the number `|X_a(p^2)|` of asymmetric non-circular
`p^2`-polygon classes equals `|X(p^2)| - |X_{1+}(p^2)| - |X_c(p^2)|`. -/
theorem card_asymmetricNonCircularClass_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.card (AsymmetricNonCircularClass p) =
      (p ^ 4 * (p - 1) ^ 2 + (p - 1) ^ 2 * p.factorial * p ^ p + (p ^ 2).factorial) /
          (2 * p ^ 4) -
        ((p ^ 2 - 1) / 2).factorial * 2 ^ ((p ^ 2 - 1) / 2) / 2 -
        ((p - 1) / 2) *
          ((p - 1).factorial * p ^ (p - 2) -
            (2 * p) ^ ((p - 1) / 2) * ((p - 1) / 2).factorial + (p - 1)) := by
  have hpart := card_asymmetricNonCircularClass_add_prime_sq hp
  have htot := card_inscribedPolygonClass_prime_sq hp hp3
  have hsym := card_symmetricPolygonClass_prime_sq hp hp3
  have hcirc := card_pCircularPolygonClass_prime_sq hp hp3
  omega

end MainSentenceF

end Papers.arxiv_2511_15834
