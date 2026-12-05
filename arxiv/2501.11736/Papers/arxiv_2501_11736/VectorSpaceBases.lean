module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Schmutz, Michael Tait, "Cardinalities
   of $g$-difference sets", arXiv:2501.11736 (v1), https://arxiv.org/abs/2501.11736v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2501_11736.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Difference Bases in Finite Vector Spaces, Parity Limits, and APN Graphs

Formalization of Section 3 (difference bases in $\mathbb{F}_p^n$ and finite fields), Theorem 2,
Conjecture 1, and the Section 5.2 almost perfect nonlinear (APN) characterization from Eric Schmutz
and Michael Tait, *Cardinalities of $g$-difference sets* (`arXiv:2501.11736v1`), proved under
standard Lean axioms.

## Main declarations

* `galoisFieldAddEquivPi`, `piAddEquivProd`, `piOneAddEquiv`, `etaGroup_galoisField_eq_pi`:
  additive group isomorphisms between `GaloisField p n`, `Fin n → ZMod p`, and Cartesian
  products, together with `etaGroup` transport.
* `etaGroup_zmod_one_le`, `etaGroup_zmod_one_le_three_mul_sqrt`: prime-field upper bound from
  `redeiRenyiBasis`.
* `odd_card_iff_ringChar_ne_two`, `etaGroup_prod_self_one_le`,
  `etaGroup_galoisField_prod_self_one_le`, `etaGroup_pi_prod_self_one_le`: parabolic recursive
  upper bound $\eta_1(\mathbb{F}_q \times \mathbb{F}_q) \le q + \eta_1(\mathbb{F}_q)$ in odd
  characteristic.
* `etaGroup_prod_self_one_le_two_mul_card`, `etaGroup_pi_one_le_six_mul_sqrt`,
  `etaGroup_one_le_hundred_mul_sqrt`, `etaGroup_pi_even_one_le_pow_add`: constant-factor bound
  $\eta_1(\mathbb{F}_q) \le 100 \sqrt{q}$ for all finite fields (all primes including $p = 2$).
* `two_le_diffRep_of_add_self_eq_zero`, `two_mul_pow_sub_one_le_etaGroup_galoisField_two_sq`,
  `not_tendsto_etaGroup_galoisField_two_prod_div`, `not_tendsto_etaGroup_f2_vec_prod_div`:
  characteristic-$2$ lower bound and refutation of the $p = 2$ case of the square-product
  asymptotic.
* `tendsto_etaGroup_galoisField_prod_div`, `tendsto_etaGroup_zmod_vec_prod_div`: odd-prime
  asymptotic $\eta_1(\mathbb{F}_{p^t} \times \mathbb{F}_{p^t}) / p^t \to 1$.
* `evenVectorSpaceLimit`, `oddVectorSpaceLimit`, `tendsto_etaGroup_even_div_sqrt`,
  `tendsto_etaGroup_odd_div_sqrt`, `evenVectorSpaceLimit_pos`, `oddVectorSpaceLimit_pos`,
  `vector_space_limits_exist_and_pos`: existence and positivity of the even and odd vector-space
  limits $L_e$ and $L_o$ for odd primes $p$.
* `ParityConjecture`, `VectorSpaceParityConjecture`: formalization of the parity inequality
  conjecture $L_e \neq L_o$ for odd primes $p$ and $g \ge 1$.
* `IsAPN`, `IsCharTwoSidon`, `isAPN_iff_isCharTwoSidon_graph`, `isCharTwoSidon_cube_graph`,
  `isAPN_cube_finTwo`: almost perfect nonlinear functions and characteristic-$2$ Sidon graph
  equivalence.

## Source correspondence

* Section 1 (`arXiv:2501.11736v1`, lines 122–142): `evenVectorSpaceLimit`, `oddVectorSpaceLimit`,
  `vector_space_limits_exist_and_pos`, `ParityConjecture`, `VectorSpaceParityConjecture`.
* Section 3 (`\label{eq eta Fp}`, lines 484–575):
  `etaGroup_zmod_one_le`, `etaGroup_prod_self_one_le`, `etaGroup_one_le_hundred_mul_sqrt`,
  `etaGroup_pi_even_one_le_pow_add`, `tendsto_etaGroup_galoisField_prod_div`,
  `tendsto_etaGroup_even_div_sqrt`, `tendsto_etaGroup_odd_div_sqrt`.
* Section 5.2 (lines 743, 765–768): `IsAPN`, `IsCharTwoSidon`,
  `isAPN_iff_isCharTwoSidon_graph`.

## Formalization Notes

* Section 3 (`\label{square corollary}`, lines 534–540 of `arXiv:2501.11736v1`) states
  $\eta_1(\mathbb{F}_{p^t} \times \mathbb{F}_{p^t}) = (1 + o(1)) p^t$ for all primes $p$,
  citing `\label{lem recursive}` which requires $q$ to be an odd prime power. At $p = 2$,
  $z = -z$ forces $r_{A - A}(z) \ge 2$ for every nonzero $z$, giving
  $2(2^{2t} - 1) \le \eta_1(\mathbb{F}_{2^t} \times \mathbb{F}_{2^t})^2$ and refuting
  convergence of $\eta_1(\mathbb{F}_{2^t} \times \mathbb{F}_{2^t}) / 2^t$ to $1$
  (`not_tendsto_etaGroup_galoisField_two_prod_div`, `not_tendsto_etaGroup_f2_vec_prod_div`). The
  repaired statement (`tendsto_etaGroup_galoisField_prod_div`) holds for all odd primes $p$.
* Section 3 (line 546) restates the limit theorem with "Let $p$ a prime" (omitting "odd" from line
  123); the formalization states `tendsto_etaGroup_even_div_sqrt` and
  `tendsto_etaGroup_odd_div_sqrt` for odd primes $p$.
* Conjecture 1 (`\label{parity conjecture}`, lines 137–142) takes $g \ge 1$ (standing assumption
  from line 83), as $L_e = L_o = 0$ at $g = 0$.
-/

public section

namespace Papers.arxiv_2501_11736

open Finset Filter
open scoped Topology

section AdditiveBridges

/-- Additive group isomorphism `GaloisField p n ≃+ (Fin n → ZMod p)` for `1 ≤ n`. -/
noncomputable def galoisFieldAddEquivPi (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    GaloisField p n ≃+ (Fin n → ZMod p) :=
  (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p n)
    (GaloisField.finrank p (Nat.one_le_iff_ne_zero.mp hn))).equivFun.toAddEquiv

/-- Additive group isomorphism `(Fin (m + n) → H) ≃+ (Fin m → H) × (Fin n → H)`. -/
@[expose] def piAddEquivProd (H : Type*) [AddCommGroup H] (m n : ℕ) :
    (Fin (m + n) → H) ≃+ (Fin m → H) × (Fin n → H) where
  toEquiv := (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl H)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) H)
  map_add' _ _ := rfl

/-- Evaluation formula for `piAddEquivProd`. -/
@[simp] theorem piAddEquivProd_apply (H : Type*) [AddCommGroup H] (m n : ℕ)
    (v : Fin (m + n) → H) :
    piAddEquivProd H m n v =
      (fun i ↦ v (Fin.castAdd n i), fun j ↦ v (Fin.natAdd m j)) := by
  ext i <;> simp [piAddEquivProd, finSumFinEquiv]

/-- Inverse evaluation formula for `piAddEquivProd`. -/
@[simp] theorem piAddEquivProd_symm_apply (H : Type*) [AddCommGroup H] (m n : ℕ)
    (p : (Fin m → H) × (Fin n → H)) :
    (piAddEquivProd H m n).symm p = Fin.append p.1 p.2 := by
  refine (piAddEquivProd H m n).injective ?_
  rw [AddEquiv.apply_symm_apply, piAddEquivProd_apply]
  ext <;> simp

/-- Additive group isomorphism `(Fin 1 → H) ≃+ H`. -/
@[expose] def piOneAddEquiv (H : Type*) [AddCommGroup H] : (Fin 1 → H) ≃+ H where
  toFun v := v 0
  invFun x _ := x
  left_inv v := funext fun i ↦ congrArg v (Fin.eq_zero i).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluation formula for `piOneAddEquiv`. -/
@[simp] theorem piOneAddEquiv_apply (H : Type*) [AddCommGroup H] (v : Fin 1 → H) :
    piOneAddEquiv H v = v 0 :=
  rfl

/-- Inverse evaluation formula for `piOneAddEquiv`. -/
@[simp] theorem piOneAddEquiv_symm_apply (H : Type*) [AddCommGroup H] (x : H) :
    (piOneAddEquiv H).symm x = fun _ ↦ x :=
  rfl

/-- Transport of `etaGroup` from `GaloisField p n` to `Fin n → ZMod p` for `1 ≤ n`. -/
theorem etaGroup_galoisField_eq_pi {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (g : ℕ) :
    etaGroup (GaloisField p n) g = etaGroup (Fin n → ZMod p) g :=
  etaGroup_congr_addEquiv (galoisFieldAddEquivPi p n hn) g

/-- Splitting `etaGroup (Fin (m + n) → H) g` into the product `(Fin m → H) × (Fin n → H)`. -/
theorem etaGroup_pi_add_eq_prod (H : Type*) [AddCommGroup H] (m n g : ℕ) :
    etaGroup (Fin (m + n) → H) g = etaGroup ((Fin m → H) × (Fin n → H)) g :=
  etaGroup_congr_addEquiv (piAddEquivProd H m n) g

/-- Reindexing `Fin (2 * t) → H` as `(Fin t → H) × (Fin t → H)` preserves `etaGroup`. -/
theorem etaGroup_pi_two_mul_eq_prod (H : Type*) [AddCommGroup H] (t g : ℕ) :
    etaGroup (Fin (2 * t) → H) g = etaGroup ((Fin t → H) × (Fin t → H)) g := by
  have h2t : 2 * t = t + t := Nat.two_mul t
  let e : (Fin (2 * t) → H) ≃+ (Fin (t + t) → H) :=
    { toEquiv := Equiv.arrowCongr (finCongr h2t) (Equiv.refl H)
      map_add' := fun _ _ ↦ rfl }
  exact (etaGroup_congr_addEquiv e g).trans (etaGroup_pi_add_eq_prod H t t g)

/-- Transport of `etaGroup` on `GaloisField p t × GaloisField p t` to vector products. -/
theorem etaGroup_galoisField_prod_eq_pi_prod {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (g : ℕ) :
    etaGroup (GaloisField p t × GaloisField p t) g =
      etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) g :=
  etaGroup_congr_addEquiv
    (AddEquiv.prodCongr (galoisFieldAddEquivPi p t ht) (galoisFieldAddEquivPi p t ht)) g

/-- Transport of `etaGroup` on `GaloisField p t × GaloisField p t` to `Fin (2 * t) → ZMod p`. -/
theorem etaGroup_galoisField_prod_eq_pi {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (g : ℕ) :
    etaGroup (GaloisField p t × GaloisField p t) g = etaGroup (Fin (2 * t) → ZMod p) g :=
  (etaGroup_galoisField_prod_eq_pi_prod ht g).trans
    (etaGroup_pi_two_mul_eq_prod (ZMod p) t g).symm

end AdditiveBridges

section PrimeFieldBounds

/-- Prime-field `1`-difference basis bound `etaGroup (ZMod p) 1 ≤ 2 * ⌈Real.sqrt p⌉₊` for every
prime `p`. -/
theorem etaGroup_zmod_one_le {p : ℕ} (hp : p.Prime) :
    etaGroup (ZMod p) 1 ≤ 2 * ⌈Real.sqrt (p : ℝ)⌉₊ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let f : ℤ →+ ZMod p := Int.castAddHom (ZMod p)
  let B : Finset ℤ := redeiRenyiBasis p
  let A : Finset (ZMod p) := B.image f
  have hB_basis : IsDiffBasisFor 1 (Set.Icc (1 : ℤ) p) B := isDiffBasisFor_redeiRenyiBasis p
  have hA_basis : IsDiffBasis 1 A := by
    rw [isDiffBasis_iff]; intro z
    by_cases hz : z = 0
    · subst hz
      have hpos : 0 < diffRep B (p : ℤ) :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (hB_basis p ⟨Int.ofNat_le.mpr hp.one_le, le_rfl⟩)
      have himg := diffRep_image_pos_of_pos f hpos
      have hfp : f (p : ℤ) = 0 := by simp [f]
      rw [hfp] at himg; exact Nat.succ_le_of_lt himg
    · have hz_pos : 1 ≤ z.val := by
        refine Nat.pos_of_ne_zero fun h0 ↦ hz ?_
        calc z = ((z.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val z).symm
          _ = 0 := by simp [h0]
      have hz_le : z.val ≤ p := (ZMod.val_lt z).le
      have hpos : 0 < diffRep B (z.val : ℤ) :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one
          (hB_basis (z.val : ℤ) ⟨Int.ofNat_le.mpr hz_pos, Int.ofNat_le.mpr hz_le⟩)
      have himg := diffRep_image_pos_of_pos f hpos
      have hfz : f (z.val : ℤ) = z := by simp [f]
      rw [hfz] at himg; exact Nat.succ_le_of_lt himg
  calc etaGroup (ZMod p) 1 ≤ #A := etaGroup_le_card_of_isDiffBasis hA_basis
    _ ≤ #B := Finset.card_image_le
    _ = 2 * ⌈Real.sqrt (p : ℝ)⌉₊ := by
      rw [card_redeiRenyiBasis hp.one_le, redeiRenyiStep_def]

/-- Elementary ceiling bound `2 * ⌈Real.sqrt n⌉₊ ≤ 3 * Real.sqrt n` for all `1 ≤ n`. -/
theorem two_mul_ceil_sqrt_le_three_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    2 * (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
  by_cases hn4 : 4 ≤ n
  · have h2le : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn4)
    have hceil : (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) < Real.sqrt (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg n)
    linarith
  · have hle3 : n ≤ 3 := by omega
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · norm_num
    · push_cast
      have hceil : ⌈Real.sqrt (2 : ℝ)⌉₊ ≤ 2 := by
        rw [Nat.ceil_le]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hceilR : (⌈Real.sqrt (2 : ℝ)⌉₊ : ℝ) ≤ 2 := by exact_mod_cast hceil
      have hsq : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    · push_cast
      have hceil : ⌈Real.sqrt (3 : ℝ)⌉₊ ≤ 2 := by
        rw [Nat.ceil_le]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hceilR : (⌈Real.sqrt (3 : ℝ)⌉₊ : ℝ) ≤ 2 := by exact_mod_cast hceil
      have hsq : (4 : ℝ) ≤ 3 * Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith

/-- Prime-field real upper bound `(etaGroup (ZMod p) 1 : ℝ) ≤ 3 * Real.sqrt p`. -/
theorem etaGroup_zmod_one_le_three_mul_sqrt {p : ℕ} (hp : p.Prime) :
    (etaGroup (ZMod p) 1 : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
  have h1 : (etaGroup (ZMod p) 1 : ℝ) ≤ 2 * (⌈Real.sqrt (p : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast etaGroup_zmod_one_le hp
  exact h1.trans (two_mul_ceil_sqrt_le_three_mul_sqrt hp.one_le)

end PrimeFieldBounds

section FiniteFieldRecursive

/-- For a finite field `F`, `Odd (Fintype.card F)` is equivalent to `ringChar F ≠ 2`. -/
theorem odd_card_iff_ringChar_ne_two (F : Type*) [Field F] [Fintype F] :
    Odd (Fintype.card F) ↔ ringChar F ≠ 2 := by
  rw [ne_eq, FiniteField.even_card_iff_char_two, Nat.odd_iff]
  omega

/-- Parabolic upper bound `etaGroup (F × F) 1 ≤ Fintype.card F + etaGroup F 1` when
`ringChar F ≠ 2`. -/
theorem etaGroup_prod_self_one_le_of_char_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) : etaGroup (F × F) 1 ≤ Fintype.card F + etaGroup F 1 := by
  classical
  have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  obtain ⟨B, hB, hBcard⟩ := exists_isDiffBasis_card_eq_etaGroup (G := F) (g := 1) Fintype.card_pos
  let P : Finset (F × F) := Finset.univ.image fun x : F ↦ (x, x ^ 2)
  let Q : Finset (F × F) := B.image fun b : F ↦ (0, b)
  let C : Finset (F × F) := P ∪ Q
  have hC_basis : IsDiffBasis 1 C := by
    rw [isDiffBasis_iff]; rintro ⟨a, b⟩
    refine Nat.succ_le_of_lt ((diffRep_pos_iff C (a, b)).mpr ?_)
    by_cases ha : a = 0
    · subst ha
      obtain ⟨b₁, hb₁, b₂, hb₂, hsub⟩ := (diffRep_pos_iff B b).mp (hB b (Set.mem_univ b))
      refine ⟨(0, b₁), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb₁),
        (0, b₂), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb₂), ?_⟩
      ext <;> simp [hsub]
    · let x : F := (2 : F)⁻¹ * (a + b * a⁻¹)
      let y : F := x - a
      refine ⟨(x, x ^ 2), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        (y, y ^ 2), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      ext
      · dsimp [y]; ring
      · dsimp [y, x]; field_simp; ring
  have hP_card : #P ≤ Fintype.card F := Finset.card_image_le.trans_eq Finset.card_univ
  have hQ_card : #Q ≤ etaGroup F 1 := Finset.card_image_le.trans_eq hBcard
  calc etaGroup (F × F) 1 ≤ #C := etaGroup_le_card_of_isDiffBasis hC_basis
    _ ≤ #P + #Q := Finset.card_union_le P Q
    _ ≤ Fintype.card F + etaGroup F 1 := Nat.add_le_add hP_card hQ_card

/-- Recursive parabolic bound `etaGroup (F × F) 1 ≤ Fintype.card F + etaGroup F 1` for finite
fields `F` of odd cardinality. -/
theorem etaGroup_prod_self_one_le {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : etaGroup (F × F) 1 ≤ Fintype.card F + etaGroup F 1 :=
  etaGroup_prod_self_one_le_of_char_ne_two ((odd_card_iff_ringChar_ne_two F).mp hodd)

/-- Specialization of the recursive parabolic bound to `GaloisField p t` for odd prime `p` and
`1 ≤ t`. -/
theorem etaGroup_galoisField_prod_self_one_le {p t : ℕ} [Fact p.Prime] (hodd : Odd p)
    (ht : 1 ≤ t) :
    etaGroup (GaloisField p t × GaloisField p t) 1 ≤ p ^ t + etaGroup (GaloisField p t) 1 := by
  have := Fintype.ofFinite (GaloisField p t)
  have hcard : Fintype.card (GaloisField p t) = p ^ t := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p t (by omega)]
  have hoddF : Odd (Fintype.card (GaloisField p t)) := by rw [hcard]; exact hodd.pow
  simpa [hcard] using etaGroup_prod_self_one_le hoddF

/-- Vector-space specialization of the recursive parabolic bound on
`(Fin t → ZMod p) × (Fin t → ZMod p)` for odd prime `p` and all `t : ℕ`. -/
theorem etaGroup_pi_prod_self_one_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) (t : ℕ) :
    etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 ≤
      p ^ t + etaGroup (Fin t → ZMod p) 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hbasis : IsDiffBasis 1 ({(0 : (Fin 0 → ZMod p) × (Fin 0 → ZMod p))} :
        Finset ((Fin 0 → ZMod p) × (Fin 0 → ZMod p))) := by
      rw [isDiffBasis_iff]; intro x
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx; simp [diffRep_zero]
    have hle1 : etaGroup ((Fin 0 → ZMod p) × (Fin 0 → ZMod p)) 1 ≤ 1 :=
      (etaGroup_le_card_of_isDiffBasis hbasis).trans_eq (Finset.card_singleton _)
    simpa using hle1.trans (Nat.le_add_right 1 _)
  · have : Fact p.Prime := ⟨hp⟩
    rw [← etaGroup_galoisField_prod_eq_pi_prod ht 1, ← etaGroup_galoisField_eq_pi ht 1]
    exact etaGroup_galoisField_prod_self_one_le hodd ht

/-- Even-dimension recursive bound `etaGroup (Fin (2 * t) → ZMod p) 1 ≤ p ^ t + ...` for odd
prime `p`. -/
theorem etaGroup_pi_two_mul_one_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) (t : ℕ) :
    etaGroup (Fin (2 * t) → ZMod p) 1 ≤ p ^ t + etaGroup (Fin t → ZMod p) 1 := by
  rw [etaGroup_pi_two_mul_eq_prod]
  exact etaGroup_pi_prod_self_one_le hp hodd t

end FiniteFieldRecursive

section ConstantFactorUpperBound

/-- Elementary `1`-difference basis `(univ ×ˢ {0}) ∪ ({0} ×ˢ univ)` of size `≤ 2 * #H` in
`H × H` for any finite abelian group `H`. -/
theorem etaGroup_prod_self_one_le_two_mul_card (H : Type*) [AddCommGroup H] [Fintype H] :
    etaGroup (H × H) 1 ≤ 2 * Fintype.card H := by
  classical
  let S : Finset (H × H) :=
    (Finset.univ ×ˢ ({0} : Finset H)) ∪ (({0} : Finset H) ×ˢ Finset.univ)
  have hS_basis : IsDiffBasis 1 S := by
    rw [isDiffBasis_iff]; rintro ⟨a, b⟩
    refine Nat.succ_le_of_lt ((diffRep_pos_iff S (a, b)).mpr ?_)
    refine ⟨(a, 0), Finset.mem_union_left _ (Finset.mk_mem_product (Finset.mem_univ a)
        (Finset.mem_singleton_self 0)),
      (0, -b), Finset.mem_union_right _ (Finset.mk_mem_product (Finset.mem_singleton_self 0)
        (Finset.mem_univ (-b))), ?_⟩
    ext <;> simp
  calc etaGroup (H × H) 1 ≤ #S := etaGroup_le_card_of_isDiffBasis hS_basis
    _ ≤ #(Finset.univ ×ˢ ({0} : Finset H)) + #((({0} : Finset H) ×ˢ Finset.univ)) :=
      Finset.card_union_le _ _
    _ = 2 * Fintype.card H := by simp; ring

/-- Even-dimension upper bound `etaGroup (Fin (2 * k) → ZMod p) 1 ≤ 2 * p ^ k` for all primes
`p` (including `p = 2`). -/
theorem etaGroup_pi_even_one_le_two_mul_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    etaGroup (Fin (2 * k) → ZMod p) 1 ≤ 2 * p ^ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [etaGroup_pi_two_mul_eq_prod]
  have hle := etaGroup_prod_self_one_le_two_mul_card (Fin k → ZMod p)
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card p] using hle

/-- Constant-factor upper bound `(etaGroup (Fin n → ZMod p) 1 : ℝ) ≤ 6 * Real.sqrt (p ^ n)` for
all primes `p` (including `p = 2`) and all `n : ℕ`. -/
theorem etaGroup_pi_one_le_six_mul_sqrt {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (etaGroup (Fin n → ZMod p) 1 : ℝ) ≤ 6 * Real.sqrt ((p : ℝ) ^ n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hle : (etaGroup (Fin (2 * k) → ZMod p) 1 : ℝ) ≤ 2 * (p : ℝ) ^ k := by
      exact_mod_cast etaGroup_pi_even_one_le_two_mul_pow hp k
    have hsqrt : Real.sqrt ((p : ℝ) ^ (2 * k)) = (p : ℝ) ^ k := by
      rw [mul_comm 2 k, pow_mul, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    have hpk : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
    linarith
  · have heq : etaGroup (Fin (2 * k + 1) → ZMod p) 1 =
        etaGroup ((Fin (2 * k) → ZMod p) × ZMod p) 1 := by
      rw [etaGroup_pi_add_eq_prod (ZMod p) (2 * k) 1 1]
      exact etaGroup_congr_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _) (piOneAddEquiv _)) 1
    have hprod : etaGroup (Fin (2 * k + 1) → ZMod p) 1 ≤
        etaGroup (Fin (2 * k) → ZMod p) 1 * etaGroup (ZMod p) 1 := by
      rw [heq]; exact etaGroup_prod_one_le
    have hle1 : (etaGroup (Fin (2 * k) → ZMod p) 1 : ℝ) ≤ 2 * (p : ℝ) ^ k := by
      exact_mod_cast etaGroup_pi_even_one_le_two_mul_pow hp k
    have hle2 : (etaGroup (ZMod p) 1 : ℝ) ≤ 3 * Real.sqrt (p : ℝ) :=
      etaGroup_zmod_one_le_three_mul_sqrt hp
    have hprodR : (etaGroup (Fin (2 * k + 1) → ZMod p) 1 : ℝ) ≤
        (2 * (p : ℝ) ^ k) * (3 * Real.sqrt (p : ℝ)) := by
      calc (etaGroup (Fin (2 * k + 1) → ZMod p) 1 : ℝ)
          ≤ (etaGroup (Fin (2 * k) → ZMod p) 1 : ℝ) * (etaGroup (ZMod p) 1 : ℝ) := by
            exact_mod_cast hprod
        _ ≤ (2 * (p : ℝ) ^ k) * (3 * Real.sqrt (p : ℝ)) :=
          mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (by positivity)
    have hsqrt : Real.sqrt ((p : ℝ) ^ (2 * k + 1)) = (p : ℝ) ^ k * Real.sqrt (p : ℝ) := by
      rw [pow_succ, mul_comm 2 k, pow_mul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    linarith

/-- Constant-factor upper bound `(etaGroup (Fin n → ZMod p) 1 : ℝ) ≤ 100 * Real.sqrt (p ^ n)`
for all primes `p` and all `n : ℕ`. -/
theorem etaGroup_pi_one_le_hundred_mul_sqrt {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (etaGroup (Fin n → ZMod p) 1 : ℝ) ≤ 100 * Real.sqrt ((p : ℝ) ^ n) := by
  have hsqrt : 0 ≤ Real.sqrt ((p : ℝ) ^ n) := Real.sqrt_nonneg _
  linarith [etaGroup_pi_one_le_six_mul_sqrt hp n]

/-- Constant-factor upper bound on `GaloisField p n` for `1 ≤ n`. -/
theorem etaGroup_galoisField_one_le_hundred_mul_sqrt {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    (etaGroup (GaloisField p n) 1 : ℝ) ≤ 100 * Real.sqrt ((p : ℝ) ^ n) := by
  rw [etaGroup_galoisField_eq_pi hn 1]
  exact etaGroup_pi_one_le_hundred_mul_sqrt Fact.out n

/-- Constant-factor upper bound `(etaGroup F 1 : ℝ) ≤ 100 * Real.sqrt (Fintype.card F)` for
every finite field `F` (of any characteristic, including `2`). -/
theorem etaGroup_one_le_hundred_mul_sqrt (F : Type*) [Field F] [Fintype F] :
    (etaGroup F 1 : ℝ) ≤ 100 * Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := hchar
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let e : F ≃+ GaloisField p n := (GaloisField.algEquivGaloisFieldOfFintype p n hcard).toAddEquiv
  rw [etaGroup_congr_addEquiv e 1, hcard]
  push_cast
  exact etaGroup_galoisField_one_le_hundred_mul_sqrt n.prop

/-- Tighter recursive-inductive upper bound on `Fin (2 * k) → ZMod p` for odd prime `p`. -/
theorem etaGroup_pi_even_one_le_pow_add {p : ℕ} (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    (etaGroup (Fin (2 * k) → ZMod p) 1 : ℝ) ≤ (p : ℝ) ^ k + 100 * Real.sqrt ((p : ℝ) ^ k) := by
  have h1 : (etaGroup (Fin (2 * k) → ZMod p) 1 : ℝ) ≤
      (p : ℝ) ^ k + (etaGroup (Fin k → ZMod p) 1 : ℝ) := by
    exact_mod_cast etaGroup_pi_two_mul_one_le hp hodd k
  linarith [etaGroup_pi_one_le_hundred_mul_sqrt hp k]

/-- Tighter recursive-inductive upper bound on `GaloisField p t × GaloisField p t` for odd prime
`p` and `1 ≤ t`. -/
theorem etaGroup_galoisField_prod_one_le_pow_add {p t : ℕ} [Fact p.Prime] (hodd : Odd p)
    (ht : 1 ≤ t) :
    (etaGroup (GaloisField p t × GaloisField p t) 1 : ℝ) ≤
      (p : ℝ) ^ t + 100 * Real.sqrt ((p : ℝ) ^ t) := by
  rw [etaGroup_galoisField_prod_eq_pi ht 1]
  exact etaGroup_pi_even_one_le_pow_add Fact.out hodd t

end ConstantFactorUpperBound

section SquareProductAsymptotic

/-- In an elementary abelian `2`-group (`∀ x, x + x = 0`), every nonzero element has at least `2`
difference representations from any `1`-difference basis. -/
theorem two_le_diffRep_of_add_self_eq_zero {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {A : Finset G} (hA : IsDiffBasis 1 A) {z : G} (hz : z ≠ 0) :
    2 ≤ diffRep A z := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := (diffRep_pos_iff A z).mp (hA z (Set.mem_univ z))
  have hne : a ≠ b := by
    rintro rfl
    exact hz (by simpa using hab.symm)
  have hneg : -z = z := (eq_neg_iff_add_eq_zero.mpr (h2 z)).symm
  have hba : b - a = z := by
    calc b - a = -(a - b) := by abel
      _ = -z := by rw [hab]
      _ = z := hneg
  have hsub : ({(a, b), (b, a)} : Finset (G × G)) ⊆
      (A ×ˢ A).filter fun p ↦ p.1 - p.2 = z := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha hb, hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hb ha, hba⟩
  have hpair : #({(a, b), (b, a)} : Finset (G × G)) = 2 :=
    Finset.card_pair fun h ↦ hne (Prod.mk.inj h).1
  rw [diffRep_eq_card_filter]
  exact hpair ▸ Finset.card_le_card hsub

/-- Lower bound `2 * (Fintype.card G - 1) ≤ etaGroup G 1 * (etaGroup G 1 - 1)` for finite
elementary abelian `2`-groups. -/
theorem two_mul_card_sub_one_le_etaGroup_mul_pred {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) : 2 * (Fintype.card G - 1) ≤ etaGroup G 1 * (etaGroup G 1 - 1) := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasis_card_eq_etaGroup (G := G) (g := 1) Fintype.card_pos
  calc 2 * (Fintype.card G - 1)
      = #(Finset.univ.erase (0 : G)) * 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ, mul_comm]
    _ = ∑ _ ∈ Finset.univ.erase (0 : G), 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ Finset.univ.erase (0 : G), diffRep A z :=
        Finset.sum_le_sum fun z hz ↦
          two_le_diffRep_of_add_self_eq_zero h2 hA (Finset.mem_erase.mp hz).1
    _ = #A * (#A - 1) := sum_diffRep_erase_zero A
    _ = etaGroup G 1 * (etaGroup G 1 - 1) := by rw [hcard]

/-- Square lower bound `2 * (Fintype.card G - 1) ≤ etaGroup G 1 ^ 2` for finite elementary
abelian `2`-groups. -/
theorem two_mul_card_sub_one_le_etaGroup_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) : 2 * (Fintype.card G - 1) ≤ etaGroup G 1 ^ 2 := by
  rw [sq]
  exact (two_mul_card_sub_one_le_etaGroup_mul_pred h2).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))

/-- Characteristic-`2` lower bound on `GaloisField 2 t × GaloisField 2 t` for `1 ≤ t`. -/
theorem two_mul_pow_sub_one_le_etaGroup_galoisField_two_sq {t : ℕ} (ht : 1 ≤ t) :
    2 * (2 ^ (2 * t) - 1) ≤ etaGroup (GaloisField 2 t × GaloisField 2 t) 1 ^ 2 := by
  have := Fintype.ofFinite (GaloisField 2 t)
  have h2 : ∀ x : GaloisField 2 t × GaloisField 2 t, x + x = 0 := by
    rintro ⟨x, y⟩; ext <;> exact CharTwo.add_self_eq_zero _
  have hcard : Fintype.card (GaloisField 2 t × GaloisField 2 t) = 2 ^ (2 * t) := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, GaloisField.card 2 t (by omega),
      ← pow_add, Nat.two_mul]
  simpa [hcard] using two_mul_card_sub_one_le_etaGroup_sq h2

/-- Characteristic-`2` lower bound on `(Fin t → ZMod 2) × (Fin t → ZMod 2)` for all `t : ℕ`. -/
theorem two_mul_pow_sub_one_le_etaGroup_f2_vec_prod_sq (t : ℕ) :
    2 * (2 ^ (2 * t) - 1) ≤ etaGroup ((Fin t → ZMod 2) × (Fin t → ZMod 2)) 1 ^ 2 := by
  have h2 : ∀ x : (Fin t → ZMod 2) × (Fin t → ZMod 2), x + x = 0 := by
    rintro ⟨x, y⟩; ext i <;> exact CharTwo.add_self_eq_zero _
  have hcard : Fintype.card ((Fin t → ZMod 2) × (Fin t → ZMod 2)) = 2 ^ (2 * t) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card 2, ← pow_add, Nat.two_mul]
  simpa [hcard] using two_mul_card_sub_one_le_etaGroup_sq h2

private lemma not_tendsto_div_two_pow_of_sq_bound (f : ℕ → ℕ)
    (hf : ∀ t : ℕ, 2 ≤ t → 2 * (2 ^ (2 * t) - 1) ≤ f t ^ 2) :
    ¬ Filter.Tendsto (fun t : ℕ ↦ (f t : ℝ) / (2 : ℝ) ^ t) Filter.atTop (nhds 1) := by
  intro htend
  have hev : ∀ᶠ t : ℕ in Filter.atTop, (f t : ℝ) / (2 : ℝ) ^ t < 5 / 4 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 5 / 4))
  obtain ⟨t, ht2, hlt⟩ := (Filter.eventually_ge_atTop 2 |>.and hev).exists
  have hpow16 : 16 ≤ 2 ^ (2 * t) := by
    have h4 : 2 * 2 ≤ 2 * t := Nat.mul_le_mul_left 2 ht2
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) h4
  have hsq_nat : 25 * (2 ^ t) ^ 2 ≤ 16 * f t ^ 2 := by
    have hmul : 25 * 2 ^ (2 * t) ≤ 16 * (2 * (2 ^ (2 * t) - 1)) := by omega
    calc 25 * (2 ^ t) ^ 2 = 25 * 2 ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
      _ ≤ 16 * (2 * (2 ^ (2 * t) - 1)) := hmul
      _ ≤ 16 * f t ^ 2 := Nat.mul_le_mul_left 16 (hf t ht2)
  have hsq_real : ((5 / 4 : ℝ) * (2 : ℝ) ^ t) ^ 2 ≤ (f t : ℝ) ^ 2 := by
    have hcast : (25 : ℝ) * ((2 : ℝ) ^ t) ^ 2 ≤ 16 * (f t : ℝ) ^ 2 := by
      exact_mod_cast hsq_nat
    linarith
  have hle_real : (5 / 4 : ℝ) * (2 : ℝ) ^ t ≤ (f t : ℝ) := by
    nlinarith [sq_nonneg ((f t : ℝ) - (5 / 4 : ℝ) * (2 : ℝ) ^ t),
      show (0 : ℝ) ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ t by positivity,
      show (0 : ℝ) ≤ (f t : ℝ) by positivity]
  have hdiv : (5 / 4 : ℝ) ≤ (f t : ℝ) / (2 : ℝ) ^ t :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)).mpr hle_real
  linarith

/-- Characteristic-`2` counterexample: `etaGroup (GaloisField 2 t × GaloisField 2 t) 1 / 2 ^ t`
does not converge to `1`. -/
theorem not_tendsto_etaGroup_galoisField_two_prod_div :
    ¬ Filter.Tendsto
      (fun t : ℕ ↦ (etaGroup (GaloisField 2 t × GaloisField 2 t) 1 : ℝ) / (2 : ℝ) ^ t)
      Filter.atTop (nhds 1) :=
  not_tendsto_div_two_pow_of_sq_bound
    (fun t ↦ etaGroup (GaloisField 2 t × GaloisField 2 t) 1)
    fun _ ht ↦ two_mul_pow_sub_one_le_etaGroup_galoisField_two_sq (by omega)

/-- Characteristic-`2` counterexample (vector form):
`etaGroup ((Fin t → ZMod 2) × (Fin t → ZMod 2)) 1 / 2 ^ t` does not converge to `1`. -/
theorem not_tendsto_etaGroup_f2_vec_prod_div :
    ¬ Filter.Tendsto
      (fun t : ℕ ↦
        (etaGroup ((Fin t → ZMod 2) × (Fin t → ZMod 2)) 1 : ℝ) / (2 : ℝ) ^ t)
      Filter.atTop (nhds 1) :=
  not_tendsto_div_two_pow_of_sq_bound
    (fun t ↦ etaGroup ((Fin t → ZMod 2) × (Fin t → ZMod 2)) 1)
    fun t _ ↦ two_mul_pow_sub_one_le_etaGroup_f2_vec_prod_sq t

/-- Square-product asymptotic (vector form): for every odd prime `p`,
`etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 / p ^ t → 1` as `t → ∞`. -/
theorem tendsto_etaGroup_zmod_vec_prod_div {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Filter.Tendsto
      (fun t : ℕ ↦
        (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) / (p : ℝ) ^ t)
      Filter.atTop (nhds 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlower : ∀ t : ℕ,
      (1 : ℝ) ≤ (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) / (p : ℝ) ^ t := by
    intro t
    have hcard : Fintype.card ((Fin t → ZMod p) × (Fin t → ZMod p)) = p ^ (2 * t) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card p, ← pow_add,
        Nat.two_mul]
    have hsq : p ^ (2 * t) ≤
        etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 ^ 2 := by
      simpa [hcard] using card_mul_le_etaGroup_sq
        (G := (Fin t → ZMod p) × (Fin t → ZMod p)) (g := 1) Fintype.card_pos
    have hsqR : ((p : ℝ) ^ t) ^ 2 ≤
        (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) ^ 2 := by
      have hcast : (p : ℝ) ^ (2 * t) ≤
          (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) ^ 2 := by
        exact_mod_cast hsq
      rwa [mul_comm 2 t, pow_mul] at hcast
    have hpt : (p : ℝ) ^ t ≤ (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) := by
      nlinarith [sq_nonneg ((etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) - (p : ℝ) ^ t),
        show (0 : ℝ) ≤ (p : ℝ) ^ t by positivity,
        show (0 : ℝ) ≤ (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) by positivity]
    exact (one_le_div (by positivity : (0 : ℝ) < (p : ℝ) ^ t)).mpr hpt
  have hupper : ∀ t : ℕ,
      (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) / (p : ℝ) ^ t ≤
        1 + 100 / Real.sqrt ((p : ℝ) ^ t) := by
    intro t
    have hbound : (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) ≤
        (p : ℝ) ^ t + 100 * Real.sqrt ((p : ℝ) ^ t) := by
      rw [← etaGroup_pi_two_mul_eq_prod (ZMod p) t 1]
      exact etaGroup_pi_even_one_le_pow_add hp hodd t
    have hpt_pos : (0 : ℝ) < (p : ℝ) ^ t := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((p : ℝ) ^ t) := Real.sqrt_pos.mpr hpt_pos
    have hdiv_sqrt : Real.sqrt ((p : ℝ) ^ t) / (p : ℝ) ^ t = 1 / Real.sqrt ((p : ℝ) ^ t) := by
      rw [div_eq_div_iff hpt_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hpt_pos.le]
    calc (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) / (p : ℝ) ^ t
        ≤ ((p : ℝ) ^ t + 100 * Real.sqrt ((p : ℝ) ^ t)) / (p : ℝ) ^ t :=
          div_le_div_of_nonneg_right hbound hpt_pos.le
      _ = 1 + 100 * (Real.sqrt ((p : ℝ) ^ t) / (p : ℝ) ^ t) := by
          rw [add_div, div_self hpt_pos.ne', mul_div_assoc]
      _ = 1 + 100 / Real.sqrt ((p : ℝ) ^ t) := by rw [hdiv_sqrt, mul_one_div]
  have hlim_sqrt : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt ((p : ℝ) ^ t))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hp_gt1)
  have hlim_rhs : Filter.Tendsto (fun t : ℕ ↦ (1 : ℝ) + 100 / Real.sqrt ((p : ℝ) ^ t))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlim_sqrt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hlower hupper

/-- Square-product asymptotic (`GaloisField` form): for every odd prime `p`,
`etaGroup (GaloisField p t × GaloisField p t) 1 / p ^ t → 1` as `t → ∞`. -/
theorem tendsto_etaGroup_galoisField_prod_div {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    Filter.Tendsto
      (fun t : ℕ ↦ (etaGroup (GaloisField p t × GaloisField p t) 1 : ℝ) / (p : ℝ) ^ t)
      Filter.atTop (nhds 1) := by
  refine (tendsto_etaGroup_zmod_vec_prod_div Fact.out hodd).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  rw [etaGroup_galoisField_prod_eq_pi_prod ht 1]

end SquareProductAsymptotic

section VectorSpaceLimits

/-- The even-dimension asymptotic limit `L_e(p, g)` for `etaGroup (Fin (2 * k) → ZMod p) g`. -/
@[expose] noncomputable def evenVectorSpaceLimit (p g : ℕ) : ℝ :=
  limUnder Filter.atTop
    (fun k : ℕ ↦ (etaGroup (Fin (2 * k) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k)))

/-- Definitional equality unfolding `evenVectorSpaceLimit`. -/
theorem evenVectorSpaceLimit_def (p g : ℕ) :
    evenVectorSpaceLimit p g = limUnder Filter.atTop
      (fun k : ℕ ↦ (etaGroup (Fin (2 * k) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k))) :=
  rfl

/-- The odd-dimension asymptotic limit `L_o(p, g)` for `etaGroup (Fin (2 * k + 1) → ZMod p) g`. -/
@[expose] noncomputable def oddVectorSpaceLimit (p g : ℕ) : ℝ :=
  limUnder Filter.atTop
    (fun k : ℕ ↦ (etaGroup (Fin (2 * k + 1) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + 1)))

/-- Definitional equality unfolding `oddVectorSpaceLimit`. -/
theorem oddVectorSpaceLimit_def (p g : ℕ) :
    oddVectorSpaceLimit p g = limUnder Filter.atTop
      (fun k : ℕ ↦
        (etaGroup (Fin (2 * k + 1) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + 1))) :=
  rfl

/-- At `g = 0`, `evenVectorSpaceLimit p 0 = 0`. -/
theorem evenVectorSpaceLimit_zero (p : ℕ) : evenVectorSpaceLimit p 0 = 0 := by
  rw [evenVectorSpaceLimit_def]
  simpa [etaGroup_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)).limUnder_eq

/-- At `g = 0`, `oddVectorSpaceLimit p 0 = 0`. -/
theorem oddVectorSpaceLimit_zero (p : ℕ) : oddVectorSpaceLimit p 0 = 0 := by
  rw [oddVectorSpaceLimit_def]
  simpa [etaGroup_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)).limUnder_eq

private lemma etaGroup_eq_zero_of_card_lt {G : Type*} [AddCommGroup G] [Fintype G] {g : ℕ}
    (hg : Fintype.card G < g) : etaGroup G g = 0 := by
  rw [etaGroup_def, eta_def]
  have hempty : Finset.card '' {A : Finset G | IsDiffBasisFor g Set.univ A} = ∅ := by
    ext k
    simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA _
    have hle : g ≤ Fintype.card G := by
      calc g ≤ diffRep A 0 := hA 0 (Set.mem_univ 0)
        _ = #A := diffRep_zero A
        _ ≤ Fintype.card G := Finset.card_le_univ A
    omega
  rw [hempty, Nat.sInf_empty]

private lemma tendsto_etaGroup_step_div_sqrt {p : ℕ} (hp : p.Prime) (hodd : Odd p) (g r : ℕ) :
    ∃ L : ℝ, Filter.Tendsto
      (fun k : ℕ ↦
        (etaGroup (Fin (2 * k + r) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + r)))
      Filter.atTop (nhds L) ∧ (1 ≤ g → Real.sqrt (g : ℝ) ≤ L) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let u : ℕ → ℝ := fun k ↦
    (etaGroup (Fin (2 * k + r) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + r))
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨0, ?_, fun h ↦ by omega⟩
    simp [etaGroup_zero]
  · have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun _ ↦ by positivity
    have hu_le : ∀ k : ℕ, u k ≤ 100 * (g : ℝ) := by
      intro k
      let n := 2 * k + r
      have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
      by_cases hgn : g ≤ p ^ n
      · have hmul : (etaGroup (Fin n → ZMod p) g : ℝ) ≤
            (g : ℝ) * (etaGroup (Fin n → ZMod p) 1 : ℝ) := by
          exact_mod_cast etaGroup_le_mul_etaGroup_one (G := Fin n → ZMod p) (hcard.symm ▸ hgn)
        have h1 : (etaGroup (Fin n → ZMod p) 1 : ℝ) ≤ 100 * Real.sqrt ((p : ℝ) ^ n) :=
          etaGroup_pi_one_le_hundred_mul_sqrt hp n
        have hsqrt_pos : 0 < Real.sqrt ((p : ℝ) ^ n) :=
          Real.sqrt_pos.mpr (pow_pos hp_pos n)
        have hnum : (etaGroup (Fin n → ZMod p) g : ℝ) ≤
            (100 * (g : ℝ)) * Real.sqrt ((p : ℝ) ^ n) := by
          calc (etaGroup (Fin n → ZMod p) g : ℝ)
              ≤ (g : ℝ) * (100 * Real.sqrt ((p : ℝ) ^ n)) :=
                hmul.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg g))
            _ = (100 * (g : ℝ)) * Real.sqrt ((p : ℝ) ^ n) := by ring
        exact (div_le_iff₀ hsqrt_pos).mpr hnum
      · have h0 : etaGroup (Fin n → ZMod p) g = 0 :=
          etaGroup_eq_zero_of_card_lt (by rw [hcard]; omega)
        dsimp [u, n]
        rw [h0]; simp
    have hg_pow : ∀ k : ℕ, g ≤ k → g ≤ p ^ (2 * k + r) := fun k hk ↦ by
      have hlt := Nat.lt_pow_self hp.one_lt (n := 2 * k + r)
      omega
    have hu_ge : ∀ k : ℕ, g ≤ k → Real.sqrt (g : ℝ) ≤ u k := fun k hk ↦ by
      let n := 2 * k + r
      have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
      have hsq : p ^ n * g ≤ etaGroup (Fin n → ZMod p) g ^ 2 := by
        simpa [hcard] using card_mul_le_etaGroup_sq (G := Fin n → ZMod p)
          (hcard.symm ▸ hg_pow k hk)
      have hsqR : (Real.sqrt (g : ℝ) * Real.sqrt ((p : ℝ) ^ n)) ^ 2 ≤
          (etaGroup (Fin n → ZMod p) g : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg g), Real.sq_sqrt (by positivity), mul_comm]
        exact_mod_cast hsq
      have hprod : Real.sqrt (g : ℝ) * Real.sqrt ((p : ℝ) ^ n) ≤
          (etaGroup (Fin n → ZMod p) g : ℝ) := by
        nlinarith [sq_nonneg
            ((etaGroup (Fin n → ZMod p) g : ℝ) - Real.sqrt (g : ℝ) * Real.sqrt ((p : ℝ) ^ n)),
          show (0 : ℝ) ≤ Real.sqrt (g : ℝ) * Real.sqrt ((p : ℝ) ^ n) by positivity,
          show (0 : ℝ) ≤ (etaGroup (Fin n → ZMod p) g : ℝ) by positivity]
      have hsqrt_pos : 0 < Real.sqrt ((p : ℝ) ^ n) :=
        Real.sqrt_pos.mpr (pow_pos hp_pos n)
      exact (le_div_iff₀ hsqrt_pos).mpr hprod
    let v : ℕ → ℝ := fun t ↦
      (etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 : ℝ) / (p : ℝ) ^ t
    have hsub : ∀ k₀ k : ℕ, g ≤ k₀ → k₀ ≤ k → u k ≤ u k₀ * v (k - k₀) := by
      intro k₀ k hk₀ hkk₀
      let t := k - k₀
      have hdim : 2 * k + r = (2 * k₀ + r) + 2 * t := by omega
      let eDim : (Fin (2 * k + r) → ZMod p) ≃+ (Fin ((2 * k₀ + r) + 2 * t) → ZMod p) :=
        { toEquiv := Equiv.arrowCongr (finCongr hdim) (Equiv.refl _)
          map_add' := fun _ _ ↦ rfl }
      have heta_eq : etaGroup (Fin (2 * k + r) → ZMod p) g =
          etaGroup ((Fin (2 * k₀ + r) → ZMod p) × (Fin (2 * t) → ZMod p)) g :=
        (etaGroup_congr_addEquiv eDim g).trans (etaGroup_pi_add_eq_prod (ZMod p) (2 * k₀ + r)
          (2 * t) g)
      have hcard₀ : Fintype.card (Fin (2 * k₀ + r) → ZMod p) = p ^ (2 * k₀ + r) := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
      have heta_prod : etaGroup (Fin (2 * k + r) → ZMod p) g ≤
          etaGroup (Fin (2 * k₀ + r) → ZMod p) g *
            etaGroup ((Fin t → ZMod p) × (Fin t → ZMod p)) 1 := by
        rw [heta_eq, ← etaGroup_pi_two_mul_eq_prod (ZMod p) t 1]
        exact etaGroup_prod_le_mul_etaGroup_one (hcard₀.symm ▸ hg_pow k₀ hk₀)
      have hden : Real.sqrt ((p : ℝ) ^ (2 * k + r)) =
          Real.sqrt ((p : ℝ) ^ (2 * k₀ + r)) * (p : ℝ) ^ t := by
        rw [hdim, pow_add, Real.sqrt_mul (by positivity), mul_comm 2 t, pow_mul,
          Real.sqrt_sq (by positivity)]
      have hden_pos : 0 < Real.sqrt ((p : ℝ) ^ (2 * k₀ + r)) * (p : ℝ) ^ t := by positivity
      dsimp [u, v]
      rw [hden, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (by exact_mod_cast heta_prod) hden_pos.le
    have hno_up : ∀ a ∈ (Set.univ : Set ℝ), ∀ b ∈ (Set.univ : Set ℝ), a < b →
        ¬ ((∃ᶠ k in Filter.atTop, u k < a) ∧ ∃ᶠ k in Filter.atTop, b < u k) := by
      rintro a - b - hab ⟨ha, hb⟩
      have ha_pos : 0 < a := by
        obtain ⟨k, _, hka⟩ := (Filter.frequently_atTop.mp ha 0)
        linarith [hu_nonneg k]
      have hdiv_gt : 1 < b / a := (one_lt_div ha_pos).mpr hab
      have hv_lt : ∀ᶠ t : ℕ in Filter.atTop, v t < b / a :=
        (tendsto_etaGroup_zmod_vec_prod_div hp hodd).eventually (Iio_mem_nhds hdiv_gt)
      obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hv_lt
      obtain ⟨k₀, hk₀g, hk₀a⟩ := Filter.frequently_atTop.mp ha g
      obtain ⟨k, hkk₀t, hkb⟩ := Filter.frequently_atTop.mp hb (k₀ + t₀)
      have hv_nonneg : 0 ≤ v (k - k₀) := by positivity
      have huk : u k ≤ u k₀ * v (k - k₀) := hsub k₀ k hk₀g (by omega)
      have hm1 : u k₀ * v (k - k₀) ≤ a * v (k - k₀) :=
        mul_le_mul_of_nonneg_right hk₀a.le hv_nonneg
      have hm2 : a * v (k - k₀) < a * (b / a) :=
        mul_lt_mul_of_pos_left (ht₀ (k - k₀) (by omega)) ha_pos
      have hab_eq : a * (b / a) = b := mul_div_cancel₀ b ha_pos.ne'
      linarith
    have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
      Filter.isBoundedUnder_of ⟨100 * (g : ℝ), hu_le⟩
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
      Filter.isBoundedUnder_of ⟨0, hu_nonneg⟩
    obtain ⟨L, hL⟩ := tendsto_of_no_upcrossings dense_univ hno_up hbdd_le hbdd_ge
    refine ⟨L, hL, fun _ ↦ ?_⟩
    exact ge_of_tendsto hL (Filter.eventually_atTop.mpr ⟨g, hu_ge⟩)

/-- Even-dimension convergence: for any odd prime `p` and `g : ℕ`,
`etaGroup (Fin (2 * k) → ZMod p) g / Real.sqrt (p ^ (2 * k)) → evenVectorSpaceLimit p g`. -/
theorem tendsto_etaGroup_even_div_sqrt {p : ℕ} (hp : p.Prime) (hodd : Odd p) (g : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (etaGroup (Fin (2 * k) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k)))
      Filter.atTop (nhds (evenVectorSpaceLimit p g)) := by
  obtain ⟨L, hL, _⟩ := tendsto_etaGroup_step_div_sqrt hp hodd g 0
  have hLeq : evenVectorSpaceLimit p g = L := by
    rw [evenVectorSpaceLimit_def]
    exact hL.limUnder_eq
  rwa [hLeq]

/-- Odd-dimension convergence: for any odd prime `p` and `g : ℕ`,
`etaGroup (Fin (2 * k + 1) → ZMod p) g / Real.sqrt (p ^ (2 * k + 1)) → oddVectorSpaceLimit p g`. -/
theorem tendsto_etaGroup_odd_div_sqrt {p : ℕ} (hp : p.Prime) (hodd : Odd p) (g : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (etaGroup (Fin (2 * k + 1) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + 1)))
      Filter.atTop (nhds (oddVectorSpaceLimit p g)) := by
  obtain ⟨L, hL, _⟩ := tendsto_etaGroup_step_div_sqrt hp hodd g 1
  have hLeq : oddVectorSpaceLimit p g = L := by
    rw [oddVectorSpaceLimit_def]
    exact hL.limUnder_eq
  rwa [hLeq]

/-- Even-dimension `GaloisField` convergence: for odd prime `p` and `g : ℕ`,
`etaGroup (GaloisField p (2 * k)) g / Real.sqrt (p ^ (2 * k)) → evenVectorSpaceLimit p g`. -/
theorem tendsto_etaGroup_galoisField_even_div_sqrt {p : ℕ} [Fact p.Prime] (hodd : Odd p) (g : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (etaGroup (GaloisField p (2 * k)) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k)))
      Filter.atTop (nhds (evenVectorSpaceLimit p g)) := by
  refine (tendsto_etaGroup_even_div_sqrt Fact.out hodd g).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [etaGroup_galoisField_eq_pi (by omega : 1 ≤ 2 * k) g]

/-- Odd-dimension `GaloisField` convergence: for odd prime `p` and `g : ℕ`,
`etaGroup (GaloisField p (2 * k + 1)) g / Real.sqrt (p ^ (2 * k + 1)) → oddVectorSpaceLimit p g`. -/
theorem tendsto_etaGroup_galoisField_odd_div_sqrt {p : ℕ} [Fact p.Prime] (hodd : Odd p) (g : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (etaGroup (GaloisField p (2 * k + 1)) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + 1)))
      Filter.atTop (nhds (oddVectorSpaceLimit p g)) := by
  refine (tendsto_etaGroup_odd_div_sqrt Fact.out hodd g).congr ?_
  intro k
  rw [etaGroup_galoisField_eq_pi (by omega : 1 ≤ 2 * k + 1) g]

/-- Lower bound `Real.sqrt g ≤ evenVectorSpaceLimit p g` for odd prime `p` and `1 ≤ g`. -/
theorem sqrt_le_evenVectorSpaceLimit {p g : ℕ} (hp : p.Prime) (hodd : Odd p) (hg : 1 ≤ g) :
    Real.sqrt (g : ℝ) ≤ evenVectorSpaceLimit p g := by
  obtain ⟨L, hL, hge⟩ := tendsto_etaGroup_step_div_sqrt hp hodd g 0
  have hLeq : evenVectorSpaceLimit p g = L := by
    rw [evenVectorSpaceLimit_def]
    exact hL.limUnder_eq
  rw [hLeq]
  exact hge hg

/-- Lower bound `Real.sqrt g ≤ oddVectorSpaceLimit p g` for odd prime `p` and `1 ≤ g`. -/
theorem sqrt_le_oddVectorSpaceLimit {p g : ℕ} (hp : p.Prime) (hodd : Odd p) (hg : 1 ≤ g) :
    Real.sqrt (g : ℝ) ≤ oddVectorSpaceLimit p g := by
  obtain ⟨L, hL, hge⟩ := tendsto_etaGroup_step_div_sqrt hp hodd g 1
  have hLeq : oddVectorSpaceLimit p g = L := by
    rw [oddVectorSpaceLimit_def]
    exact hL.limUnder_eq
  rw [hLeq]
  exact hge hg

/-- Positivity `0 < evenVectorSpaceLimit p g` for odd prime `p` and `1 ≤ g`. -/
theorem evenVectorSpaceLimit_pos {p g : ℕ} (hp : p.Prime) (hodd : Odd p) (hg : 1 ≤ g) :
    0 < evenVectorSpaceLimit p g :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hg))
    (sqrt_le_evenVectorSpaceLimit hp hodd hg)

/-- Positivity `0 < oddVectorSpaceLimit p g` for odd prime `p` and `1 ≤ g`. -/
theorem oddVectorSpaceLimit_pos {p g : ℕ} (hp : p.Prime) (hodd : Odd p) (hg : 1 ≤ g) :
    0 < oddVectorSpaceLimit p g :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hg))
    (sqrt_le_oddVectorSpaceLimit hp hodd hg)

/-- For any odd prime `p` and `1 ≤ g`, the even and odd vector-space limits
`evenVectorSpaceLimit p g` and `oddVectorSpaceLimit p g` both exist and are positive. -/
theorem vector_space_limits_exist_and_pos {p g : ℕ} (hp : p.Prime) (hodd : Odd p) (hg : 1 ≤ g) :
    Filter.Tendsto
      (fun k : ℕ ↦ (etaGroup (Fin (2 * k) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k)))
      Filter.atTop (nhds (evenVectorSpaceLimit p g)) ∧
    0 < evenVectorSpaceLimit p g ∧
    Filter.Tendsto
      (fun k : ℕ ↦
        (etaGroup (Fin (2 * k + 1) → ZMod p) g : ℝ) / Real.sqrt ((p : ℝ) ^ (2 * k + 1)))
      Filter.atTop (nhds (oddVectorSpaceLimit p g)) ∧
    0 < oddVectorSpaceLimit p g :=
  ⟨tendsto_etaGroup_even_div_sqrt hp hodd g, evenVectorSpaceLimit_pos hp hodd hg,
    tendsto_etaGroup_odd_div_sqrt hp hodd g, oddVectorSpaceLimit_pos hp hodd hg⟩

/-- Fixed-parameter vector-space parity conjecture: the even and odd vector-space limits are
distinct (`evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g`). -/
@[expose] def ParityConjecture (p g : ℕ) : Prop :=
  evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g

/-- Definitional equality unfolding `ParityConjecture`. -/
theorem parityConjecture_def (p g : ℕ) :
    ParityConjecture p g = (evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g) := rfl

/-- Logical characterization of `ParityConjecture`. -/
@[simp, grind =] theorem parityConjecture_iff {p g : ℕ} :
    ParityConjecture p g ↔ evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g := Iff.rfl

/-- Universal vector-space parity conjecture: for every odd prime `p` and `1 ≤ g`,
`evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g`. -/
@[expose] def VectorSpaceParityConjecture : Prop :=
  ∀ p g : ℕ, p.Prime → Odd p → 1 ≤ g → evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g

/-- Definitional equality unfolding `VectorSpaceParityConjecture`. -/
theorem vectorSpaceParityConjecture_def :
    VectorSpaceParityConjecture =
      (∀ p g : ℕ, p.Prime → Odd p → 1 ≤ g → evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g) :=
  rfl

/-- Logical characterization of `VectorSpaceParityConjecture`. -/
@[simp, grind =] theorem vectorSpaceParityConjecture_iff :
    VectorSpaceParityConjecture ↔
      ∀ p g : ℕ, p.Prime → Odd p → 1 ≤ g → evenVectorSpaceLimit p g ≠ oddVectorSpaceLimit p g :=
  Iff.rfl

/-- Equivalence between `VectorSpaceParityConjecture` and universal `ParityConjecture p g`. -/
theorem vectorSpaceParityConjecture_iff_parityConjecture :
    VectorSpaceParityConjecture ↔ ∀ p g : ℕ, p.Prime → Odd p → 1 ≤ g → ParityConjecture p g :=
  Iff.rfl

end VectorSpaceLimits

section AlmostPerfectNonlinear

/-- A function `f : (Fin n → ZMod 2) → (Fin n → ZMod 2)` is *almost perfect nonlinear* (APN) if
for every nonzero `a` and every `b`, `f (x + a) + f x = b` has at most `2` solutions `x`. -/
@[expose] def IsAPN {n : ℕ} (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ a b : Fin n → ZMod 2, a ≠ 0 → #(Finset.univ.filter fun x ↦ f (x + a) + f x = b) ≤ 2

/-- Definitional equality unfolding `IsAPN`. -/
theorem isAPN_def {n : ℕ} (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsAPN f =
      (∀ a b : Fin n → ZMod 2, a ≠ 0 → #(Finset.univ.filter fun x ↦ f (x + a) + f x = b) ≤ 2) :=
  rfl

/-- Logical characterization of `IsAPN`. -/
@[simp, grind =] theorem isAPN_iff {n : ℕ} (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsAPN f ↔
      ∀ a b : Fin n → ZMod 2, a ≠ 0 → #(Finset.univ.filter fun x ↦ f (x + a) + f x = b) ≤ 2 :=
  Iff.rfl

/-- Characteristic-`2` Sidon set property excluding trivial `u + u = v + v` solutions: every
four elements `u₁, u₂, v₁, v₂ ∈ S` with `u₁ ≠ u₂`, `v₁ ≠ v₂`, and `u₁ + u₂ = v₁ + v₂` satisfy
`{u₁, u₂} = {v₁, v₂}`. -/
@[expose] def IsCharTwoSidon {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ ⦃u₁⦄, u₁ ∈ S → ∀ ⦃u₂⦄, u₂ ∈ S → ∀ ⦃v₁⦄, v₁ ∈ S → ∀ ⦃v₂⦄, v₂ ∈ S →
    u₁ ≠ u₂ → v₁ ≠ v₂ → u₁ + u₂ = v₁ + v₂ → (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁)

/-- Definitional equality unfolding `IsCharTwoSidon`. -/
theorem isCharTwoSidon_def {G : Type*} [AddCommGroup G] (S : Set G) :
    IsCharTwoSidon S =
      (∀ ⦃u₁⦄, u₁ ∈ S → ∀ ⦃u₂⦄, u₂ ∈ S → ∀ ⦃v₁⦄, v₁ ∈ S → ∀ ⦃v₂⦄, v₂ ∈ S →
        u₁ ≠ u₂ → v₁ ≠ v₂ → u₁ + u₂ = v₁ + v₂ → (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁)) :=
  rfl

/-- Logical characterization of `IsCharTwoSidon`. -/
@[simp, grind =] theorem isCharTwoSidon_iff {G : Type*} [AddCommGroup G] (S : Set G) :
    IsCharTwoSidon S ↔
      ∀ ⦃u₁⦄, u₁ ∈ S → ∀ ⦃u₂⦄, u₂ ∈ S → ∀ ⦃v₁⦄, v₁ ∈ S → ∀ ⦃v₂⦄, v₂ ∈ S →
        u₁ ≠ u₂ → v₁ ≠ v₂ → u₁ + u₂ = v₁ + v₂ → (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) :=
  Iff.rfl

private lemma fin_vec_zmod2_add_self (n : ℕ) (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero _

/-- A function `f : (Fin n → ZMod 2) → (Fin n → ZMod 2)` is APN if and only if its graph
`{(x, f x)}` is a characteristic-`2` Sidon set. -/
theorem isAPN_iff_isCharTwoSidon_graph {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsAPN f ↔ IsCharTwoSidon {p : (Fin n → ZMod 2) × (Fin n → ZMod 2) | p.2 = f p.1} := by
  have h2 : ∀ x : Fin n → ZMod 2, x + x = 0 := fin_vec_zmod2_add_self n
  have hadd_eq : ∀ x y : Fin n → ZMod 2, x + y = 0 ↔ x = y := fun x y ↦ by
    constructor
    · intro h
      calc x = x + (y + y) := by rw [h2 y, add_zero]
        _ = (x + y) + y := (add_assoc x y y).symm
        _ = y := by rw [h, zero_add]
    · rintro rfl; exact h2 x
  rw [isAPN_iff, isCharTwoSidon_iff]
  constructor
  · rintro hf ⟨x₁, fx₁⟩ hx₁ ⟨x₂, fx₂⟩ hx₂ ⟨y₁, fy₁⟩ hy₁ ⟨y₂, fy₂⟩ hy₂ hu hv huv
    change fx₁ = f x₁ at hx₁
    change fx₂ = f x₂ at hx₂
    change fy₁ = f y₁ at hy₁
    change fy₂ = f y₂ at hy₂
    subst hx₁ hx₂ hy₁ hy₂
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hu (Prod.ext h (congrArg f h))
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
    rcases huv with ⟨hxsum, hysum⟩
    let a : Fin n → ZMod 2 := x₁ + x₂
    let b : Fin n → ZMod 2 := f x₁ + f x₂
    have ha : a ≠ 0 := fun h ↦ hx_ne ((hadd_eq x₁ x₂).mp h)
    let F := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f (x + a) + f x = b
    have hF_le : #F ≤ 2 := hf a b ha
    have hx1_mem : x₁ ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hxa : x₁ + a = x₂ := by
        calc x₁ + (x₁ + x₂) = (x₁ + x₁) + x₂ := (add_assoc x₁ x₁ x₂).symm
          _ = x₂ := by rw [h2 x₁, zero_add]
      rw [hxa, add_comm (f x₂) (f x₁)]
    have hx2_mem : x₂ ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hxa : x₂ + a = x₁ := by
        calc x₂ + (x₁ + x₂) = x₁ + (x₂ + x₂) := by abel
          _ = x₁ := by rw [h2 x₂, add_zero]
      rw [hxa]
    have hy1_mem : y₁ ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hya : y₁ + a = y₂ := by
        calc y₁ + (x₁ + x₂) = y₁ + (y₁ + y₂) := by rw [hxsum]
          _ = (y₁ + y₁) + y₂ := (add_assoc y₁ y₁ y₂).symm
          _ = y₂ := by rw [h2 y₁, zero_add]
      rw [hya, add_comm (f y₂) (f y₁), ← hysum]
    have hy1_or : y₁ = x₁ ∨ y₁ = x₂ := by
      by_contra hnot
      have hy1_not : y₁ ∉ ({x₁, x₂} : Finset (Fin n → ZMod 2)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hnot
      have hx1_not : x₁ ∉ ({x₂} : Finset (Fin n → ZMod 2)) := by
        simpa [Finset.mem_singleton] using hx_ne
      have hcard3 : #({y₁, x₁, x₂} : Finset (Fin n → ZMod 2)) = 3 := by
        rw [Finset.card_insert_of_notMem hy1_not, Finset.card_insert_of_notMem hx1_not,
          Finset.card_singleton]
      have hsub' : ({y₁, x₁, x₂} : Finset (Fin n → ZMod 2)) ⊆ F := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3le : 3 ≤ #F := hcard3 ▸ Finset.card_le_card hsub'
      omega
    rcases hy1_or with rfl | rfl
    · have hy2 : x₂ = y₂ := add_left_cancel hxsum
      subst hy2; exact Or.inl ⟨rfl, rfl⟩
    · have hy2 : x₁ = y₂ := add_left_cancel ((add_comm y₁ x₁).trans hxsum)
      subst hy2; exact Or.inr ⟨rfl, rfl⟩
  · intro hS a b ha
    let F := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f (x + a) + f x = b
    rcases F.eq_empty_or_nonempty with hF | ⟨x₁, hx₁⟩
    · simp [F, hF]
    · have hx1_eq : f (x₁ + a) + f x₁ = b := (Finset.mem_filter.mp hx₁).2
      have hsub : F ⊆ ({x₁, x₁ + a} : Finset (Fin n → ZMod 2)) := by
        intro y₁ hy₁
        have hy1_eq : f (y₁ + a) + f y₁ = b := (Finset.mem_filter.mp hy₁).2
        have hsum : (x₁, f x₁) + (x₁ + a, f (x₁ + a)) = (y₁, f y₁) + (y₁ + a, f (y₁ + a)) := by
          ext i
          · calc x₁ i + (x₁ + a) i = (x₁ + x₁ + a) i := by simp [add_assoc]
              _ = a i := by rw [h2 x₁, zero_add]
              _ = (y₁ + y₁ + a) i := by rw [h2 y₁, zero_add]
              _ = y₁ i + (y₁ + a) i := by simp [add_assoc]
          · dsimp only [Prod.snd_add, Pi.add_apply]
            have heq : f (x₁ + a) + f x₁ = f (y₁ + a) + f y₁ := hx1_eq.trans hy1_eq.symm
            simpa [add_comm] using congrFun heq i
        have hu_ne : (x₁, f x₁) ≠ (x₁ + a, f (x₁ + a)) := fun h ↦
          ha (add_eq_left.mp (Prod.mk.inj h).1.symm)
        have hv_ne : (y₁, f y₁) ≠ (y₁ + a, f (y₁ + a)) := fun h ↦
          ha (add_eq_left.mp (Prod.mk.inj h).1.symm)
        rcases hS rfl rfl rfl rfl hu_ne hv_ne hsum with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [← (Prod.mk.inj h1).1]
          exact Finset.mem_insert_self x₁ _
        · have hy1_eq' : y₁ = x₁ + a := by
            calc y₁ = y₁ + (a + a) := by rw [h2 a, add_zero]
              _ = (y₁ + a) + a := (add_assoc y₁ a a).symm
              _ = x₁ + a := by rw [← (Prod.mk.inj h1).1]
          rw [hy1_eq']
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (x₁ + a))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- The cube graph `{(x, x ^ 3)}` in `F × F` is a characteristic-`2` Sidon set for every field
`F` of characteristic `2` (in particular, every `GaloisField 2 n`). -/
theorem isCharTwoSidon_cube_graph (F : Type*) [Field F] [CharP F 2] :
    IsCharTwoSidon {p : F × F | p.2 = p.1 ^ 3} := by
  rw [isCharTwoSidon_iff]
  rintro ⟨x₁, fx₁⟩ hx₁ ⟨x₂, fx₂⟩ hx₂ ⟨y₁, fy₁⟩ hy₁ ⟨y₂, fy₂⟩ hy₂ hu hv huv
  change fx₁ = x₁ ^ 3 at hx₁
  change fx₂ = x₂ ^ 3 at hx₂
  change fy₁ = y₁ ^ 3 at hy₁
  change fy₂ = y₂ ^ 3 at hy₂
  subst hx₁ hx₂ hy₁ hy₂
  have h2 : ∀ z : F, z + z = 0 := CharTwo.add_self_eq_zero
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
  rcases huv with ⟨hsum, hcube⟩
  have hne : x₁ ≠ x₂ := fun h ↦ hu (Prod.ext h (by rw [h]))
  let a : F := x₁ + x₂
  have ha : a ≠ 0 := by
    intro h0
    apply hne
    calc x₁ = x₁ + (x₂ + x₂) := by rw [h2 x₂, add_zero]
      _ = (x₁ + x₂) + x₂ := (add_assoc x₁ x₂ x₂).symm
      _ = a + x₂ := rfl
      _ = x₂ := by rw [h0, zero_add]
  have hx2_eq : x₂ = x₁ + a := by
    calc x₂ = (x₁ + x₁) + x₂ := by rw [h2 x₁, zero_add]
      _ = x₁ + (x₁ + x₂) := add_assoc x₁ x₁ x₂
  have hy2_eq : y₂ = y₁ + a := by
    calc y₂ = (y₁ + y₁) + y₂ := by rw [h2 y₁, zero_add]
      _ = y₁ + (y₁ + y₂) := add_assoc y₁ y₁ y₂
      _ = y₁ + a := by rw [← hsum]
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hdiff : ∀ z : F, z ^ 3 + (z + a) ^ 3 = a * z ^ 2 + a ^ 2 * z + a ^ 3 := fun z ↦ by
    have hpow : z ^ 3 + (z + a) ^ 3 =
        2 * z ^ 3 + 3 * z ^ 2 * a + 3 * z * a ^ 2 + a ^ 3 := by ring
    have h3 : (3 : F) = 1 := by
      calc (3 : F) = 2 + 1 := by norm_num
        _ = 1 := by rw [htwo, zero_add]
    rw [hpow, htwo, h3]; ring
  have hpoly : a * (x₁ + y₁) * (x₁ + y₁ + a) = 0 := by
    have h1 : x₁ ^ 3 + (x₁ + a) ^ 3 = y₁ ^ 3 + (y₁ + a) ^ 3 := by
      rw [← hx2_eq, ← hy2_eq, hcube]
    rw [hdiff x₁, hdiff y₁] at h1
    have hsum0 : (a * x₁ ^ 2 + a ^ 2 * x₁ + a ^ 3) + (a * y₁ ^ 2 + a ^ 2 * y₁ + a ^ 3) = 0 := by
      rw [← h1, h2]
    have hsub : a * (x₁ ^ 2 + y₁ ^ 2) + a ^ 2 * (x₁ + y₁) = 0 := by
      calc a * (x₁ ^ 2 + y₁ ^ 2) + a ^ 2 * (x₁ + y₁)
          = (a * x₁ ^ 2 + a ^ 2 * x₁ + a ^ 3) + (a * y₁ ^ 2 + a ^ 2 * y₁ + a ^ 3) -
              2 * a ^ 3 := by ring
        _ = 0 := by rw [hsum0, htwo]; ring
    have hsq_add : x₁ ^ 2 + y₁ ^ 2 = (x₁ + y₁) ^ 2 := by
      have hexp : (x₁ + y₁) ^ 2 = x₁ ^ 2 + 2 * x₁ * y₁ + y₁ ^ 2 := by ring
      rw [hexp, htwo]; ring
    rw [hsq_add] at hsub
    have hfac : a * (x₁ + y₁) * (x₁ + y₁ + a) = a * (x₁ + y₁) ^ 2 + a ^ 2 * (x₁ + y₁) := by ring
    rw [hfac, hsub]
  rcases mul_eq_zero.mp hpoly with hax | hxy
  · rcases mul_eq_zero.mp hax with h | hxy0
    · exact (ha h).elim
    · have hy1 : y₁ = x₁ := by
        calc y₁ = (x₁ + x₁) + y₁ := by rw [h2 x₁, zero_add]
          _ = x₁ + (x₁ + y₁) := add_assoc x₁ x₁ y₁
          _ = x₁ := by rw [hxy0, add_zero]
      rw [hy1] at hsum ⊢
      have hy2 : y₂ = x₂ := add_left_cancel hsum.symm
      rw [hy2]; exact Or.inl ⟨rfl, rfl⟩
  · have hy1 : y₁ = x₂ := by
      calc y₁ = y₁ + (x₁ + y₁ + a) := by rw [hxy, add_zero]
        _ = (y₁ + y₁) + (x₁ + a) := by abel
        _ = x₁ + a := by rw [h2 y₁, zero_add]
        _ = x₂ := hx2_eq.symm
    rw [hy1] at hsum ⊢
    have hy2 : y₂ = x₁ := add_left_cancel (hsum.symm.trans (add_comm x₁ x₂))
    rw [hy2]; exact Or.inr ⟨rfl, rfl⟩

/-- Concrete APN witness on `Fin 2 → ZMod 2` (matching the cube map on `𝔽₄`). -/
theorem isAPN_cube_finTwo :
    IsAPN (fun v : Fin 2 → ZMod 2 ↦ fun i ↦ if i = 0 then v 0 + v 1 + v 0 * v 1 else 0) := by
  rw [isAPN_iff]; decide

/-- Non-tautology witness on `Fin 2 → ZMod 2`: the constant zero map is not APN. -/
theorem not_isAPN_zero_finTwo : ¬ IsAPN (fun _ : Fin 2 → ZMod 2 ↦ 0) := by
  rw [isAPN_iff]; decide

/-- Degenerate `n = 1` witness on `Fin 1 → ZMod 2`: the zero map is APN. -/
theorem isAPN_zero_finOne : IsAPN (fun _ : Fin 1 → ZMod 2 ↦ 0) := by
  rw [isAPN_iff]; decide

end AlmostPerfectNonlinear

end Papers.arxiv_2501_11736
