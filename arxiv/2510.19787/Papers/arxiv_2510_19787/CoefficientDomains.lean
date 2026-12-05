module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Isaac Wood, "Exploring the
   Meta Flip Graph for Matrix Multiplication", arXiv:2510.19787,
   https://arxiv.org/abs/2510.19787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2510_19787.Defs
public import Papers.arxiv_2510_19787.FlipGraph

import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Coefficient Domains, Localization, Mod-2 Obstructions, and Hensel Lifting

This module formalizes Section 4 (`main.tex:387-425`) and the coefficient-ring remarks of
Section 6 (`main.tex:738-755`) of Manuel Kauers and Isaac Wood, *Exploring the Meta Flip Graph
for Matrix Multiplication* (`arXiv:2510.19787`):

* **Base change and denominator localization** (`main.tex:397-399`, `749-754`): every scheme
  over `Localization.Away (d : ℤ)` specializes to every commutative ring `R` in which `(d : R)`
  is a unit; conversely, every rational scheme `S : Scheme ℚ n m p r` descends to
  `Localization.Away (d : ℤ)` for an explicit positive integer common denominator `d`.
* **Mod-2 obstruction and `ZMod 3`, `ZMod 5` domains** (`main.tex:412-425`): there is no ring
  homomorphism `Localization.Away (2 : ℤ) →+* ZMod 2` or `ℚ →+* ZMod 2`, whereas `2` is
  invertible in both `ZMod 3` and `ZMod 5`, and `ZMod 5` additionally admits a root of
  `x ^ 2 + 1` (yielding `Localization.Away (2 : GaussianInt) →+* ZMod 5`), while `ZMod 3` does
  not.
* **Hensel lifting modulo `2 ^ ℓ`** (`main.tex:401-410`): lifting an integer scheme valid modulo
  `2 ^ ℓ` (`ℓ ≥ 1`) to one valid modulo `2 ^ (ℓ + 1)` via `S + 2 ^ ℓ • Δ` is equivalent to
  solving an inhomogeneous `ZMod 2`-linear system given by the Brent Jacobian `linearizedBrentMap`.
  We prove both a genuine non-trivial positive lifting step (`ZMod 2 → ZMod 4`) and a concrete
  unsolvable obstruction (`ZMod 4 → ZMod 8`) on an 8-term perturbation of Strassen's scheme.

## Main definitions

* `Papers.arxiv_2510_19787.ringHom_localizationAway`: canonical specialization homomorphism
  `Localization.Away (d : ℤ) →+* R` whenever `IsUnit (d : R)`.
* `Papers.arxiv_2510_19787.ringHom_localizationTwo_gaussianInt_to_zmod5`: canonical
  specialization homomorphism `ℤ[1/2, i] →+* ZMod 5` (`main.tex:417-423`).
* `Papers.arxiv_2510_19787.Scheme.brentDefect`, `Scheme.IsValidMod`, `Scheme.linearizedBrent`,
  `Papers.arxiv_2510_19787.linearizedBrentMap`: Brent residual, modular validity, and the
  `ZMod 2`-linear Brent Jacobian.

## Main results

* `Papers.arxiv_2510_19787.exists_localizationAway_of_rat_scheme`: finite-denominator descent
  of any valid rational scheme to `Localization.Away (d : ℤ)` (`main.tex:397-399`).
* `Papers.arxiv_2510_19787.no_ringHom_localizationTwo_to_zmod2`,
  `exists_root_x_sq_add_one_zmod5`, `not_exists_root_x_sq_add_one_zmod3`: algebraic obstructions
  and capabilities of `ZMod 2`, `ZMod 3`, and `ZMod 5` (`main.tex:412-423`).
* `Papers.arxiv_2510_19787.hensel_lift_step_iff`: exact equivalence of a `2 ^ ℓ → 2 ^ (ℓ + 1)`
  Hensel lift with an inhomogeneous `ZMod 2`-linear system (`main.tex:401-406`).
* `Papers.arxiv_2510_19787.exists_unliftable_mod4_scheme`: concrete `(2, 2, 2)` scheme valid
  modulo `4` whose Hensel lifting linear system to modulo `8` has no solution (`main.tex:404-406`).
-/

public section

namespace Papers.arxiv_2510_19787

open Cslib

section BaseChangeAndLocalization

/-- Validity pulls back along any injective semiring homomorphism. -/
theorem Scheme.isValid_of_map_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hφ : Function.Injective φ) {n m p r : ℕ} {E : Scheme R n m p r}
    (h : (E.map φ).IsValid) : E.IsValid := by
  rw [Scheme.isValid_iff_brent] at h ⊢
  intro i a b c j d
  apply hφ
  have hb := h i a b c j d
  simp only [Scheme.map_left, Scheme.map_right, Scheme.map_out, Matrix.map_apply] at hb
  rw [map_sum]
  simp only [map_mul]
  rw [hb]
  split_ifs <;> simp

/-- Canonical ring homomorphism `ℤ[1/d] →+* R` for any commutative ring `R` in which `(d : R)` is
a unit (`main.tex:397-399`). -/
noncomputable def ringHom_localizationAway (R : Type*) [CommRing R] {d : ℤ}
    (hd : IsUnit (d : R)) : Localization.Away d →+* R :=
  IsLocalization.Away.lift (g := Int.castRingHom R) d (by simpa using hd)

/-- Any matrix multiplication rank bound over `ℤ[1/d]` specializes to every commutative ring `R`
in which `(d : R)` is invertible (`main.tex:397-399`, `749-754`). -/
theorem rank_mm_of_localizationAway (R : Type*) [CommRing R] {d : ℤ} (hd : IsUnit (d : R))
    {n m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm n m p : Tensor (Localization.Away d) _ _ _)) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) :=
  rank_mm_map (ringHom_localizationAway R hd) h

/-- Tensor rank over `R` is bounded above by tensor rank over `ℤ[1/d]` whenever `(d : R)` is a
unit (`main.tex:397-399`). -/
theorem tensorRank_le_of_localizationAway (R : Type*) [CommRing R] {d : ℤ}
    (hd : IsUnit (d : R)) (n m p : ℕ) :
    tensorRank R n m p ≤ tensorRank (Localization.Away d) n m p :=
  tensorRank_map_le (ringHom_localizationAway R hd) n m p

/-- Every odd integer is invertible in `ZMod 2`. -/
theorem isUnit_of_odd_zmod2 {d : ℤ} (hd : Odd d) : IsUnit (d : ZMod 2) := by
  obtain ⟨k, rfl⟩ := hd
  have hval : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hval]
  exact isUnit_one

/-- Schemes with coefficients in `ℤ[1/d]` for odd `d` (such as `ℤ[1/3]`, `ℤ[1/5]`,
`ℤ[1/3, 1/5, 1/7] = ℤ[1/105]`, and `ℤ[1/3, 1/5, 1/11] = ℤ[1/165]`) reduce validly modulo `2`
(`main.tex:749-754`). -/
theorem rank_mm_zmod2_of_odd_localizationAway {d : ℤ} (hd : Odd d) {n m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm n m p : Tensor (Localization.Away d) _ _ _)) :
    Tensor.Rank r (Tensor.mm n m p : Tensor (ZMod 2) _ _ _) :=
  rank_mm_of_localizationAway (ZMod 2) (isUnit_of_odd_zmod2 hd) h

/-- Specialization from `ℤ[1/3, 1/5, 1/7] = Localization.Away 105` (`main.tex:749`) to any
commutative ring where `3`, `5`, and `7` are units. -/
theorem rank_mm_of_loc_3_5_7 (R : Type*) [CommRing R]
    (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R)) (h7 : IsUnit (7 : R)) {n m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm n m p : Tensor (Localization.Away (105 : ℤ)) _ _ _)) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) := by
  have h105 : IsUnit ((105 : ℤ) : R) := by
    have heq : ((105 : ℤ) : R) = (3 : R) * (5 : R) * (7 : R) := by norm_num
    rw [heq]
    exact (h3.mul h5).mul h7
  exact rank_mm_of_localizationAway R h105 h

/-- Specialization from `ℤ[1/3, 1/5, 1/11] = Localization.Away 165` (`main.tex:750`) to any
commutative ring where `3`, `5`, and `11` are units. -/
theorem rank_mm_of_loc_3_5_11 (R : Type*) [CommRing R]
    (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R)) (h11 : IsUnit (11 : R)) {n m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm n m p : Tensor (Localization.Away (165 : ℤ)) _ _ _)) :
    Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) := by
  have h165 : IsUnit ((165 : ℤ) : R) := by
    have heq : ((165 : ℤ) : R) = (3 : R) * (5 : R) * (11 : R) := by norm_num
    rw [heq]
    exact (h3.mul h5).mul h11
  exact rank_mm_of_localizationAway R h165 h

/-- Any rational matrix multiplication scheme `S : Scheme ℚ n m p r` descends to
`Localization.Away (d : ℤ)` for a nonzero positive integer common denominator `d`, and therefore
specializes to every commutative ring `R` in which `(d : R)` is invertible (`main.tex:397-399`). -/
theorem exists_localizationAway_of_rat_scheme {n m p r : ℕ} (S : Scheme ℚ n m p r)
    (hS : S.IsValid) :
    ∃ (d : ℕ) (_ : d ≠ 0) (S' : Scheme (Localization.Away (d : ℤ)) n m p r),
      S'.IsValid ∧
      ∀ (R : Type*) [CommRing R], IsUnit ((d : ℤ) : R) →
        Tensor.Rank r (Tensor.mm n m p : Tensor R _ _ _) := by
  let dL : ℕ := ∏ l : Fin r, ∏ i : Fin n, ∏ j : Fin m, (S.left l i j).den
  let dR : ℕ := ∏ l : Fin r, ∏ j : Fin m, ∏ k : Fin p, (S.right l j k).den
  let dO : ℕ := ∏ l : Fin r, ∏ i : Fin n, ∏ k : Fin p, (S.out l i k).den
  let d : ℕ := dL * dR * dO
  have hdL : dL ≠ 0 := by
    simp only [dL, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
    exact fun l i j ↦ (S.left l i j).den_nz
  have hdR : dR ≠ 0 := by
    simp only [dR, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
    exact fun l j k ↦ (S.right l j k).den_nz
  have hdO : dO ≠ 0 := by
    simp only [dO, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
    exact fun l i k ↦ (S.out l i k).den_nz
  have hd_ne : d ≠ 0 := mul_ne_zero (mul_ne_zero hdL hdR) hdO
  have hd_rat_ne : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd_ne
  have hd_unit_rat : IsUnit ((d : ℤ) : ℚ) := isUnit_iff_ne_zero.mpr hd_rat_ne
  let ι : Localization.Away (d : ℤ) →+* ℚ := ringHom_localizationAway ℚ hd_unit_rat
  have hspec_all : ∀ (a : ℤ) (s : Submonoid.powers (d : ℤ)),
      ι (IsLocalization.mk' (Localization.Away (d : ℤ)) a s) * ((s : ℤ) : ℚ) = (a : ℚ) := by
    intro a s
    have hmul := congrArg ι (IsLocalization.mk'_spec' (Localization.Away (d : ℤ)) a s)
    rw [map_mul] at hmul
    simpa [ι, ringHom_localizationAway, IsLocalization.Away.lift_eq, mul_comm] using hmul
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (d : ℤ)) x
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (d : ℤ)) y
    have hspec_x := hspec_all a s
    have hspec_y := hspec_all b t
    have hq : (a : ℚ) * ((t : ℤ) : ℚ) = (b : ℚ) * ((s : ℤ) : ℚ) := by
      calc
        (a : ℚ) * ((t : ℤ) : ℚ)
            = ι (IsLocalization.mk' _ a s) * ((s : ℤ) : ℚ) * ((t : ℤ) : ℚ) := by rw [hspec_x]
        _ = ι (IsLocalization.mk' _ b t) * ((t : ℤ) : ℚ) * ((s : ℤ) : ℚ) := by rw [hxy]; ring
        _ = (b : ℚ) * ((s : ℤ) : ℚ) := by rw [hspec_y]
    have hz : a * (t : ℤ) = b * (s : ℤ) := by exact_mod_cast hq
    exact IsLocalization.mk'_eq_of_eq (by simpa [mul_comm] using hz.symm)
  let dMem : Submonoid.powers (d : ℤ) := ⟨(d : ℤ), 1, by simp⟩
  let liftRat : ∀ q : ℚ, q.den ∣ d → Localization.Away (d : ℤ) := fun q _ ↦
    IsLocalization.mk' (Localization.Away (d : ℤ)) (q.num * ((d / q.den : ℕ) : ℤ)) dMem
  have hliftRat : ∀ (q : ℚ) (hq : q.den ∣ d), ι (liftRat q hq) = q := by
    intro q hq
    have hspec' : ι (liftRat q hq) * ((d : ℤ) : ℚ) =
        ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) :=
      hspec_all (q.num * ((d / q.den : ℕ) : ℤ)) dMem
    apply mul_right_cancel₀ hd_rat_ne
    rw [hspec']
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hdiv : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hq
    have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by
      rw [← div_mul_cancel₀ (q.num : ℚ) hden_ne, Rat.num_div_den]
    calc
      ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ)
          = (q.num : ℚ) * ((d / q.den : ℕ) : ℚ) := by rw [Int.cast_mul, Int.cast_natCast]
      _ = (q * (q.den : ℚ)) * ((d / q.den : ℕ) : ℚ) := by rw [hq_eq]
      _ = q * (((d / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by ring
      _ = q * ((d : ℤ) : ℚ) := by rw [hdiv]; norm_cast
  have hdvdL : ∀ l i j, (S.left l i j).den ∣ d := fun l i j ↦ by
    have h1 : (S.left l i j).den ∣ ∏ j' : Fin m, (S.left l i j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 : (∏ j' : Fin m, (S.left l i j').den) ∣
        ∏ i' : Fin n, ∏ j' : Fin m, (S.left l i' j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h3 : (∏ i' : Fin n, ∏ j' : Fin m, (S.left l i' j').den) ∣ dL :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    exact ((h1.trans h2).trans h3).trans ((dvd_mul_right dL dR).trans (dvd_mul_right _ dO))
  have hdvdR : ∀ l j k, (S.right l j k).den ∣ d := fun l j k ↦ by
    have h1 : (S.right l j k).den ∣ ∏ k' : Fin p, (S.right l j k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have h2 : (∏ k' : Fin p, (S.right l j k').den) ∣
        ∏ j' : Fin m, ∏ k' : Fin p, (S.right l j' k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h3 : (∏ j' : Fin m, ∏ k' : Fin p, (S.right l j' k').den) ∣ dR :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    exact ((h1.trans h2).trans h3).trans ((dvd_mul_left dR dL).trans (dvd_mul_right _ dO))
  have hdvdO : ∀ l i k, (S.out l i k).den ∣ d := fun l i k ↦ by
    have h1 : (S.out l i k).den ∣ ∏ k' : Fin p, (S.out l i k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have h2 : (∏ k' : Fin p, (S.out l i k').den) ∣
        ∏ i' : Fin n, ∏ k' : Fin p, (S.out l i' k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h3 : (∏ i' : Fin n, ∏ k' : Fin p, (S.out l i' k').den) ∣ dO :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    exact ((h1.trans h2).trans h3).trans (dvd_mul_left dO (dL * dR))
  let S' : Scheme (Localization.Away (d : ℤ)) n m p r :=
    { left := fun l ↦ Matrix.of fun i j ↦ liftRat (S.left l i j) (hdvdL l i j)
      right := fun l ↦ Matrix.of fun j k ↦ liftRat (S.right l j k) (hdvdR l j k)
      out := fun l ↦ Matrix.of fun i k ↦ liftRat (S.out l i k) (hdvdO l i k) }
  have hmap : S'.map ι = S := by
    ext l i j
    · exact hliftRat (S.left l i j) (hdvdL l i j)
    · exact hliftRat (S.right l i j) (hdvdR l i j)
    · exact hliftRat (S.out l i j) (hdvdO l i j)
  have hS' : S'.IsValid :=
    Scheme.isValid_of_map_injective ι hι_inj (hmap.symm ▸ hS)
  refine ⟨d, hd_ne, S', hS', fun R _ hunit ↦ ?_⟩
  exact rank_mm_of_localizationAway R hunit (S'.rank_of_isValid hS')

end BaseChangeAndLocalization

section Mod2ObstructionAndSmallFields

/-- There is no ring homomorphism `ℤ[1/2] →+* ZMod 2` (`main.tex:412-414`): fractions with even
denominator have no valid homomorphic image in `ZMod 2`. -/
theorem no_ringHom_localizationTwo_to_zmod2 :
    IsEmpty (Localization.Away (2 : ℤ) →+* ZMod 2) := by
  refine ⟨fun φ ↦ ?_⟩
  have hunit : IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) 2) :=
    IsLocalization.Away.algebraMap_isUnit (2 : ℤ)
  have hmap : IsUnit (φ (algebraMap ℤ (Localization.Away (2 : ℤ)) 2)) := hunit.map φ
  have hzero : φ (algebraMap ℤ (Localization.Away (2 : ℤ)) 2) = 0 := by
    have h2 : algebraMap ℤ (Localization.Away (2 : ℤ)) 2 = (2 : Localization.Away (2 : ℤ)) := by
      simp
    rw [h2, map_ofNat]
    decide
  rw [hzero] at hmap
  exact not_isUnit_zero hmap

/-- There is no ring homomorphism `ℚ →+* ZMod 2` (`main.tex:412-414`). -/
theorem no_ringHom_rat_to_zmod2 : IsEmpty (ℚ →+* ZMod 2) := by
  refine ⟨fun φ ↦ ?_⟩
  have hunit : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hmap : IsUnit (φ 2) := hunit.map φ
  have hzero : φ 2 = 0 := by
    rw [map_ofNat]
    decide
  rw [hzero] at hmap
  exact not_isUnit_zero hmap

/-- `2` is invertible in `ZMod 3` (`main.tex:421-422`). -/
theorem isUnit_two_zmod3 : IsUnit (2 : ZMod 3) :=
  isUnit_iff_exists_inv.mpr ⟨2, by decide⟩

/-- `2` is invertible in `ZMod 5` (`main.tex:421-422`). -/
theorem isUnit_two_zmod5 : IsUnit (2 : ZMod 5) :=
  isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

/-- Canonical specialization homomorphism `ℤ[1/2] →+* ZMod 3` (`main.tex:421-422`). -/
noncomputable def ringHom_localizationTwo_to_zmod3 : Localization.Away (2 : ℤ) →+* ZMod 3 :=
  ringHom_localizationAway (ZMod 3) (by simpa using isUnit_two_zmod3)

/-- Canonical specialization homomorphism `ℤ[1/2] →+* ZMod 5` (`main.tex:421-422`). -/
noncomputable def ringHom_localizationTwo_to_zmod5 : Localization.Away (2 : ℤ) →+* ZMod 5 :=
  ringHom_localizationAway (ZMod 5) (by simpa using isUnit_two_zmod5)

/-- `ZMod 5` contains a root of `x ^ 2 + 1` (`main.tex:422-423`). -/
theorem exists_root_x_sq_add_one_zmod5 : ∃ x : ZMod 5, x ^ 2 + 1 = 0 :=
  ⟨2, by decide⟩

/-- `ZMod 3` does not contain a root of `x ^ 2 + 1` (`main.tex:422-423`). -/
theorem not_exists_root_x_sq_add_one_zmod3 : ¬ ∃ x : ZMod 3, x ^ 2 + 1 = 0 := by
  decide

/-- Canonical ring homomorphism `ℤ[i] →+* ZMod 5` sending `i ↦ 2` (`main.tex:417-423`). -/
def ringHom_gaussianInt_to_zmod5 : GaussianInt →+* ZMod 5 :=
  Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩

/-- Canonical specialization homomorphism `ℤ[1/2, i] →+* ZMod 5`, allowing schemes over
`ℤ[1/2, i]` (such as AlphaEvolve's complex schemes) to be reduced into `ZMod 5`
(`main.tex:416-423`). -/
noncomputable def ringHom_localizationTwo_gaussianInt_to_zmod5 :
    Localization.Away (2 : GaussianInt) →+* ZMod 5 :=
  IsLocalization.Away.lift (g := ringHom_gaussianInt_to_zmod5) (2 : GaussianInt)
    (by simpa [map_ofNat] using isUnit_two_zmod5)

/-- Every matrix multiplication rank bound over `ℤ[1/2, i]` specializes validly to `ZMod 5`
(`main.tex:416-423`). -/
theorem rank_mm_zmod5_of_gaussianInt_localizationTwo {n m p r : ℕ}
    (h : Tensor.Rank r (Tensor.mm n m p : Tensor (Localization.Away (2 : GaussianInt)) _ _ _)) :
    Tensor.Rank r (Tensor.mm n m p : Tensor (ZMod 5) _ _ _) :=
  rank_mm_map ringHom_localizationTwo_gaussianInt_to_zmod5 h

/-- There is no ring homomorphism `ℤ[i] →+* ZMod 3` (`main.tex:422-423`). -/
theorem no_ringHom_gaussianInt_to_zmod3 : IsEmpty (GaussianInt →+* ZMod 3) := by
  refine ⟨fun φ ↦ not_exists_root_x_sq_add_one_zmod3 ⟨φ ⟨0, 1⟩, ?_⟩⟩
  have hi : (⟨0, 1⟩ : GaussianInt) ^ 2 + 1 = 0 := by decide
  calc
    φ ⟨0, 1⟩ ^ 2 + 1 = φ ((⟨0, 1⟩ : GaussianInt) ^ 2 + 1) := by simp
    _ = φ 0 := by rw [hi]
    _ = 0 := map_zero φ

end Mod2ObstructionAndSmallFields

section HenselLifting

/-- Ambient product module of scheme factor triples, carrying a canonical `Module R` structure so
that the linearized Brent differential is a `LinearMap`. -/
abbrev SchemeSpace (R : Type*) (n m p r : ℕ) :=
  (Fin r → Matrix (Fin n) (Fin m) R) ×
  (Fin r → Matrix (Fin m) (Fin p) R) ×
  (Fin r → Matrix (Fin n) (Fin p) R)

/-- Package a `Scheme` into the ambient product space `SchemeSpace`. -/
@[expose]
def Scheme.toSpace {R : Type*} {n m p r : ℕ} (S : Scheme R n m p r) :
    SchemeSpace R n m p r :=
  (S.left, S.right, S.out)

/-- Entrywise addition of two schemes of the same format and rank. -/
@[expose, simps]
def Scheme.add {R : Type*} [Add R] {n m p r : ℕ} (S Δ : Scheme R n m p r) : Scheme R n m p r where
  left l := S.left l + Δ.left l
  right l := S.right l + Δ.right l
  out l := S.out l + Δ.out l

/-- Entrywise scalar multiplication of a scheme by a ring element. -/
@[expose, simps]
def Scheme.smul {R : Type*} [SMul R R] {n m p r : ℕ} (c : R) (S : Scheme R n m p r) :
    Scheme R n m p r where
  left l := c • S.left l
  right l := c • S.right l
  out l := c • S.out l

/-- The integer Brent residual `S.tensor a b c - Tensor.mm n m p a b c` of an integer scheme `S`
at index triple `(a, b, c)`. -/
def Scheme.brentDefect {n m p r : ℕ} (S : Scheme ℤ n m p r)
    (a : Fin n × Fin m) (b : Fin m × Fin p) (c : Fin n × Fin p) : ℤ :=
  S.tensor a b c - Tensor.mm n m p a b c

/-- Entry formula for `Scheme.brentDefect`. -/
theorem Scheme.brentDefect_apply {n m p r : ℕ} (S : Scheme ℤ n m p r)
    (a : Fin n × Fin m) (b : Fin m × Fin p) (c : Fin n × Fin p) :
    S.brentDefect a b c = S.tensor a b c - Tensor.mm n m p a b c := by
  rfl

/-- Modular validity of an integer scheme modulo `M`: its reduction `S.map (Int.castRingHom
(ZMod M))` is a valid multiplication scheme over `ZMod M` (`main.tex:401-406`). -/
def Scheme.IsValidMod {n m p r : ℕ} (S : Scheme ℤ n m p r) (M : ℕ) : Prop :=
  (S.map (Int.castRingHom (ZMod M))).IsValid

/-- An integer scheme is valid modulo `M` if and only if `M` divides every Brent residual
`S.brentDefect a b c`. -/
theorem Scheme.isValidMod_iff_dvd {n m p r : ℕ} (S : Scheme ℤ n m p r) (M : ℕ) :
    S.IsValidMod M ↔ ∀ a b c, (M : ℤ) ∣ S.brentDefect a b c := by
  rw [Scheme.IsValidMod, Scheme.isValid_iff_brent]
  constructor
  · intro h ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Scheme.brentDefect_apply, Int.cast_sub, sub_eq_zero]
    have hb := h c₁ a₁ a₂ b₁ c₂ b₂
    simp only [Scheme.map_left, Scheme.map_right, Scheme.map_out, Matrix.map_apply,
      Int.coe_castRingHom] at hb
    rw [Scheme.tensor_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    rw [hb, Tensor.mm_apply]
    split_ifs <;> simp
  · intro h i a b c j d
    have hdvd := h (a, b) (c, d) (i, j)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Scheme.brentDefect_apply, Int.cast_sub,
      sub_eq_zero] at hdvd
    simp only [Scheme.map_left, Scheme.map_right, Scheme.map_out, Matrix.map_apply,
      Int.coe_castRingHom]
    rw [Scheme.tensor_apply, Int.cast_sum] at hdvd
    simp only [Int.cast_mul] at hdvd
    rw [hdvd, Tensor.mm_apply]
    split_ifs <;> simp

/-- Every valid integer scheme is valid modulo `M` for all `M : ℕ`. -/
theorem Scheme.isValidMod_of_isValid {n m p r : ℕ} {S : Scheme ℤ n m p r} (hS : S.IsValid)
    (M : ℕ) : S.IsValidMod M :=
  S.isValid_map (Int.castRingHom (ZMod M)) hS

/-- First-order integer directional derivative (Jacobian) of the Brent equations at `S` in
direction `Δ`. -/
def Scheme.linearizedBrent {n m p r : ℕ} (S Δ : Scheme ℤ n m p r)
    (a : Fin n × Fin m) (b : Fin m × Fin p) (c : Fin n × Fin p) : ℤ :=
  ∑ l : Fin r,
    (Δ.left l a.1 a.2 * S.right l b.1 b.2 * S.out l c.1 c.2 +
     S.left l a.1 a.2 * Δ.right l b.1 b.2 * S.out l c.1 c.2 +
     S.left l a.1 a.2 * S.right l b.1 b.2 * Δ.out l c.1 c.2)

/-- Entry formula for `Scheme.linearizedBrent`. -/
theorem Scheme.linearizedBrent_apply {n m p r : ℕ} (S Δ : Scheme ℤ n m p r)
    (a : Fin n × Fin m) (b : Fin m × Fin p) (c : Fin n × Fin p) :
    S.linearizedBrent Δ a b c =
      ∑ l : Fin r,
        (Δ.left l a.1 a.2 * S.right l b.1 b.2 * S.out l c.1 c.2 +
         S.left l a.1 a.2 * Δ.right l b.1 b.2 * S.out l c.1 c.2 +
         S.left l a.1 a.2 * S.right l b.1 b.2 * Δ.out l c.1 c.2) := by
  rfl

/-- The Brent Jacobian at a scheme `S` over `R` as a genuine `R`-linear map on `SchemeSpace`
(`main.tex:403-406`). -/
def linearizedBrentMap {R : Type*} [CommRing R] {n m p r : ℕ} (S : Scheme R n m p r) :
    SchemeSpace R n m p r →ₗ[R]
      ((Fin n × Fin m) × (Fin m × Fin p) × (Fin n × Fin p) → R) where
  toFun Δ idx :=
    ∑ l : Fin r,
      (Δ.1 l idx.1.1 idx.1.2 * S.right l idx.2.1.1 idx.2.1.2 * S.out l idx.2.2.1 idx.2.2.2 +
       S.left l idx.1.1 idx.1.2 * Δ.2.1 l idx.2.1.1 idx.2.1.2 * S.out l idx.2.2.1 idx.2.2.2 +
       S.left l idx.1.1 idx.1.2 * S.right l idx.2.1.1 idx.2.1.2 * Δ.2.2 l idx.2.2.1 idx.2.2.2)
  map_add' Δ₁ Δ₂ := by
    funext ⟨a, b, c⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  map_smul' t Δ := by
    funext ⟨a, b, c⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Reduction of `Scheme.linearizedBrent` modulo `2` agrees with applying the `ZMod 2`-linear map
`linearizedBrentMap` at the reduced scheme. -/
theorem linearizedBrent_mod2_eq {n m p r : ℕ} (S Δ : Scheme ℤ n m p r)
    (a : Fin n × Fin m) (b : Fin m × Fin p) (c : Fin n × Fin p) :
    ((S.linearizedBrent Δ a b c : ℤ) : ZMod 2) =
      linearizedBrentMap (S.map (Int.castRingHom (ZMod 2)))
        (Δ.map (Int.castRingHom (ZMod 2))).toSpace (a, b, c) := by
  simp only [Scheme.linearizedBrent_apply, linearizedBrentMap, LinearMap.coe_mk, AddHom.coe_mk,
    Scheme.toSpace, Scheme.map_left, Scheme.map_right, Scheme.map_out, Matrix.map_apply,
    Int.coe_castRingHom, Int.cast_sum, Int.cast_add, Int.cast_mul]

/-- Exact Taylor expansion of the Brent residual under perturbation `S + k • Δ`: the higher-order
remainder is divisible by `k ^ 2`. -/
theorem brentDefect_add_smul {n m p r : ℕ} (S Δ : Scheme ℤ n m p r) (k : ℤ)
    (a : Fin n × Fin m) (b : Fin m × Fin p) (c : Fin n × Fin p) :
    ∃ Q : ℤ,
      (S.add (Δ.smul k)).brentDefect a b c =
        S.brentDefect a b c + k * S.linearizedBrent Δ a b c + k ^ 2 * Q := by
  refine ⟨∑ l : Fin r,
    (Δ.left l a.1 a.2 * Δ.right l b.1 b.2 * S.out l c.1 c.2 +
     Δ.left l a.1 a.2 * S.right l b.1 b.2 * Δ.out l c.1 c.2 +
     S.left l a.1 a.2 * Δ.right l b.1 b.2 * Δ.out l c.1 c.2 +
     k * (Δ.left l a.1 a.2 * Δ.right l b.1 b.2 * Δ.out l c.1 c.2)), ?_⟩
  simp only [Scheme.brentDefect_apply, Scheme.tensor_apply, Scheme.add_left, Scheme.add_right,
    Scheme.add_out, Scheme.smul_left, Scheme.smul_right, Scheme.smul_out, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Scheme.linearizedBrent_apply, Finset.mul_sum]
  have hsum :
      (∑ l : Fin r,
        (S.left l a.1 a.2 + k * Δ.left l a.1 a.2) *
        (S.right l b.1 b.2 + k * Δ.right l b.1 b.2) *
        (S.out l c.1 c.2 + k * Δ.out l c.1 c.2)) =
      (∑ l : Fin r, S.left l a.1 a.2 * S.right l b.1 b.2 * S.out l c.1 c.2) +
      (∑ l : Fin r, k *
        (Δ.left l a.1 a.2 * S.right l b.1 b.2 * S.out l c.1 c.2 +
         S.left l a.1 a.2 * Δ.right l b.1 b.2 * S.out l c.1 c.2 +
         S.left l a.1 a.2 * S.right l b.1 b.2 * Δ.out l c.1 c.2)) +
      (∑ l : Fin r, k ^ 2 *
        (Δ.left l a.1 a.2 * Δ.right l b.1 b.2 * S.out l c.1 c.2 +
         Δ.left l a.1 a.2 * S.right l b.1 b.2 * Δ.out l c.1 c.2 +
         S.left l a.1 a.2 * Δ.right l b.1 b.2 * Δ.out l c.1 c.2 +
         k * (Δ.left l a.1 a.2 * Δ.right l b.1 b.2 * Δ.out l c.1 c.2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  ring

/-- **Hensel Lifting Step Characterization (`main.tex:401-406`)**: for any `ℓ ≥ 1` and any integer
scheme `S` valid modulo `2 ^ ℓ`, the perturbed scheme `S + 2 ^ ℓ • Δ` is valid modulo
`2 ^ (ℓ + 1)` if and only if the mod-`2` reduction of `Δ` solves the inhomogeneous
`ZMod 2`-linear system
`linearizedBrentMap (S mod 2) (Δ mod 2) = - (brentDefect S / 2 ^ ℓ) mod 2`. -/
theorem hensel_lift_step_iff {n m p r ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Scheme ℤ n m p r}
    (hS : S.IsValidMod (2 ^ ℓ)) (Δ : Scheme ℤ n m p r) :
    (S.add (Δ.smul (2 ^ ℓ : ℤ))).IsValidMod (2 ^ (ℓ + 1)) ↔
      ∀ a b c,
        linearizedBrentMap (S.map (Int.castRingHom (ZMod 2)))
          (Δ.map (Int.castRingHom (ZMod 2))).toSpace (a, b, c) =
          -(((S.brentDefect a b c / (2 ^ ℓ : ℤ) : ℤ) : ZMod 2)) := by
  have hS_dvd := (S.isValidMod_iff_dvd (2 ^ ℓ)).mp hS
  rw [Scheme.isValidMod_iff_dvd]
  have hpow_ne : (2 ^ ℓ : ℤ) ≠ 0 := pow_ne_zero ℓ (by norm_num)
  have h2pow : ((2 ^ (ℓ + 1) : ℕ) : ℤ) = (2 ^ ℓ : ℤ) * 2 := by push_cast; ring
  have h2pow_sq : ((2 ^ (ℓ + 1) : ℕ) : ℤ) ∣ (2 ^ ℓ : ℤ) ^ 2 := by
    have hle : ℓ + 1 ≤ 2 * ℓ := by omega
    refine ⟨(2 : ℤ) ^ (2 * ℓ - (ℓ + 1)), ?_⟩
    push_cast
    rw [← pow_add, ← pow_mul, Nat.add_sub_cancel' hle, mul_comm]
  constructor
  · intro h a b c
    obtain ⟨Q, hQ⟩ := brentDefect_add_smul S Δ (2 ^ ℓ : ℤ) a b c
    have hdvd : ((2 ^ (ℓ + 1) : ℕ) : ℤ) ∣
        S.brentDefect a b c + (2 ^ ℓ : ℤ) * S.linearizedBrent Δ a b c := by
      have htot := h a b c
      rw [hQ] at htot
      have hq : ((2 ^ (ℓ + 1) : ℕ) : ℤ) ∣ (2 ^ ℓ : ℤ) ^ 2 * Q := dvd_mul_of_dvd_left h2pow_sq Q
      exact (dvd_add_left hq).mp htot
    have hq_eq : (2 ^ ℓ : ℤ) * (S.brentDefect a b c / (2 ^ ℓ : ℤ)) = S.brentDefect a b c :=
      Int.mul_ediv_cancel' (by simpa using hS_dvd a b c)
    have h2dvd : (2 : ℤ) ∣ S.brentDefect a b c / (2 ^ ℓ : ℤ) + S.linearizedBrent Δ a b c := by
      rw [h2pow, ← hq_eq, ← mul_add] at hdvd
      exact (mul_dvd_mul_iff_left hpow_ne).mp hdvd
    rw [← linearizedBrent_mod2_eq]
    have hz : (((S.brentDefect a b c / (2 ^ ℓ : ℤ) + S.linearizedBrent Δ a b c : ℤ) : ZMod 2)) =
        0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
    rw [Int.cast_add] at hz
    exact eq_neg_of_add_eq_zero_right hz
  · intro h a b c
    obtain ⟨Q, hQ⟩ := brentDefect_add_smul S Δ (2 ^ ℓ : ℤ) a b c
    rw [hQ]
    have hlin := h a b c
    rw [← linearizedBrent_mod2_eq] at hlin
    have hz : (((S.brentDefect a b c / (2 ^ ℓ : ℤ) + S.linearizedBrent Δ a b c : ℤ) : ZMod 2)) =
        0 := by
      rw [Int.cast_add, hlin, add_neg_cancel]
    have h2dvd : (2 : ℤ) ∣ S.brentDefect a b c / (2 ^ ℓ : ℤ) + S.linearizedBrent Δ a b c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    have hq_eq : (2 ^ ℓ : ℤ) * (S.brentDefect a b c / (2 ^ ℓ : ℤ)) = S.brentDefect a b c :=
      Int.mul_ediv_cancel' (by simpa using hS_dvd a b c)
    have h1 : ((2 ^ (ℓ + 1) : ℕ) : ℤ) ∣
        S.brentDefect a b c + (2 ^ ℓ : ℤ) * S.linearizedBrent Δ a b c := by
      rw [h2pow, ← hq_eq, ← mul_add]
      exact mul_dvd_mul_left (2 ^ ℓ : ℤ) h2dvd
    exact dvd_add h1 (dvd_mul_of_dvd_left h2pow_sq Q)

/-- **Iterated Hensel Lifting (`main.tex:401-409`)**: if every mod-`2` lifting linear system along
a tower starting from `S₀` valid modulo `2` admits a solution, then `S₀` lifts to a valid scheme
modulo `2 ^ L` for every `L ≥ 1` while remaining congruent to `S₀` modulo `2`. -/
theorem hensel_lift_iterated {n m p r : ℕ} {S₀ : Scheme ℤ n m p r} (hS₀ : S₀.IsValidMod 2)
    (hstep : ∀ (ℓ : ℕ) (_ : 1 ≤ ℓ) (S : Scheme ℤ n m p r),
      S.IsValidMod (2 ^ ℓ) →
      S.map (Int.castRingHom (ZMod 2)) = S₀.map (Int.castRingHom (ZMod 2)) →
      ∃ Δ : Scheme ℤ n m p r,
        ∀ a b c,
          linearizedBrentMap (S.map (Int.castRingHom (ZMod 2)))
            (Δ.map (Int.castRingHom (ZMod 2))).toSpace (a, b, c) =
            -(((S.brentDefect a b c / (2 ^ ℓ : ℤ) : ℤ) : ZMod 2))) :
    ∀ L : ℕ, 1 ≤ L →
      ∃ S : Scheme ℤ n m p r,
        S.IsValidMod (2 ^ L) ∧
        S.map (Int.castRingHom (ZMod 2)) = S₀.map (Int.castRingHom (ZMod 2)) := by
  intro L hL
  induction L with
  | zero => exact absurd hL (by omega)
  | succ k ih =>
    rcases k with _ | k
    · exact ⟨S₀, by simpa using hS₀, rfl⟩
    · obtain ⟨S, hS, hmod2⟩ := ih (by omega)
      obtain ⟨Δ, hΔ⟩ := hstep (k + 1) (by omega) S hS hmod2
      refine ⟨S.add (Δ.smul (2 ^ (k + 1) : ℤ)),
        (hensel_lift_step_iff (by omega) hS Δ).mpr hΔ, ?_⟩
      have h2pow0 : (((2 ^ (k + 1) : ℤ) : ZMod 2)) = 0 := by
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [Int.cast_pow, Int.cast_ofNat, h2, zero_pow (Nat.succ_ne_zero k)]
      rw [← hmod2]
      ext l i j <;>
        simp [Scheme.add, Scheme.smul, h2pow0]

/-- Concrete `(2, 2, 2)` rank-7 perturbation of Strassen's scheme that is valid modulo `2` but
not modulo `4`, used to witness a genuine non-trivial positive Hensel lifting step. -/
def perturbedStrassenMod2 : Scheme ℤ 2 2 2 7 :=
  let Δ₀ : Scheme ℤ 2 2 2 7 :=
    { left := fun l ↦ if l = 0 then Scheme.elemMat 0 0 else 0
      right := fun _ ↦ 0
      out := fun _ ↦ 0 }
  (Scheme.strassen ℤ).add (Δ₀.smul 2)

/-- **Positive Hensel Lifting Witness**: `perturbedStrassenMod2` is valid modulo `2`, is NOT valid
modulo `4`, and admits an explicit Hensel perturbation `Δ` lifting it to validity modulo `4`
(in fact recovering `Scheme.strassen ℤ`, valid over `ℤ`). -/
theorem exists_positive_hensel_lift_step :
    perturbedStrassenMod2.IsValidMod 2 ∧
    ¬ perturbedStrassenMod2.IsValidMod 4 ∧
    ∃ Δ : Scheme ℤ 2 2 2 7, (perturbedStrassenMod2.add (Δ.smul 2)).IsValidMod 4 := by
  let Δ₀ : Scheme ℤ 2 2 2 7 :=
    { left := fun l ↦ if l = 0 then Scheme.elemMat 0 0 else 0
      right := fun _ ↦ 0
      out := fun _ ↦ 0 }
  have hmod2 : perturbedStrassenMod2.map (Int.castRingHom (ZMod 2)) =
      (Scheme.strassen ℤ).map (Int.castRingHom (ZMod 2)) := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    ext l i j
    · simp only [perturbedStrassenMod2, Scheme.map_left, Scheme.add_left, Scheme.smul_left,
        Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Int.coe_castRingHom, Int.cast_add]
      split_ifs <;> simp [h2]
    · simp [perturbedStrassenMod2, Scheme.add, Scheme.smul]
    · simp [perturbedStrassenMod2, Scheme.add, Scheme.smul]
  have hv2 : perturbedStrassenMod2.IsValidMod 2 := by
    rw [Scheme.IsValidMod, hmod2]
    exact Scheme.isValid_map (Int.castRingHom (ZMod 2)) (Scheme.isValid_strassen ℤ)
  have hnv4 : ¬ perturbedStrassenMod2.IsValidMod 4 := by
    intro h4
    have hdvd := (perturbedStrassenMod2.isValidMod_iff_dvd 4).mp h4 (0, 0) (0, 0) (0, 0)
    have hdef : perturbedStrassenMod2.brentDefect (0, 0) (0, 0) (0, 0) = 2 := by
      have hstr := (Scheme.isValid_iff_brent (Scheme.strassen ℤ)).mp (Scheme.isValid_strassen ℤ)
        0 0 0 0 0 0
      simp only [Scheme.brentDefect_apply, Scheme.tensor_apply, Tensor.mm_apply, and_self,
        ↓reduceIte]
      have hdiff :
          (∑ l : Fin 7,
            perturbedStrassenMod2.left l 0 0 * perturbedStrassenMod2.right l 0 0 *
              perturbedStrassenMod2.out l 0 0) =
          (∑ l : Fin 7,
            (Scheme.strassen ℤ).left l 0 0 * (Scheme.strassen ℤ).right l 0 0 *
              (Scheme.strassen ℤ).out l 0 0) + 2 := by
        rw [Fin.sum_univ_succ]
        conv_rhs => rw [Fin.sum_univ_succ]
        have htail :
            (∑ l : Fin 6,
              perturbedStrassenMod2.left l.succ 0 0 * perturbedStrassenMod2.right l.succ 0 0 *
                perturbedStrassenMod2.out l.succ 0 0) =
            ∑ l : Fin 6,
              (Scheme.strassen ℤ).left l.succ 0 0 * (Scheme.strassen ℤ).right l.succ 0 0 *
                (Scheme.strassen ℤ).out l.succ 0 0 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [perturbedStrassenMod2, Scheme.add, Scheme.smul]
        rw [htail]
        have h0 : (Scheme.strassen ℤ).left 0 0 0 = 1 ∧
            (Scheme.strassen ℤ).right 0 0 0 = 1 ∧ (Scheme.strassen ℤ).out 0 0 0 = 1 := by
          refine ⟨?_, ?_, ?_⟩ <;> rfl
        simp only [perturbedStrassenMod2, Scheme.add_left, Scheme.add_right, Scheme.add_out,
          Scheme.smul_left, Scheme.smul_right, Scheme.smul_out, Matrix.add_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul, ↓reduceIte, Scheme.elemMat_apply, and_self,
          h0.1, h0.2.1, h0.2.2]
        ring
      rw [hdiff]
      simp only [and_self, ↓reduceIte] at hstr
      omega
    rw [hdef] at hdvd
    omega
  refine ⟨hv2, hnv4, Δ₀.smul (-1), ?_⟩
  have hrec : perturbedStrassenMod2.add ((Δ₀.smul (-1)).smul 2) = Scheme.strassen ℤ := by
    ext l i j
    · simp only [perturbedStrassenMod2, Δ₀, Scheme.add_left, Scheme.smul_left, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · ring
      · simp only [Matrix.zero_apply]; ring
    · simp [perturbedStrassenMod2, Δ₀, Scheme.add, Scheme.smul]
    · simp [perturbedStrassenMod2, Δ₀, Scheme.add, Scheme.smul]
  rw [hrec]
  exact Scheme.isValidMod_of_isValid (Scheme.isValid_strassen ℤ) 4

/-- Concrete rank-8 `(2, 2, 2)` integer scheme formed by appending the term
`(2 • E_{0,1}, E_{0,1}, 2 • E_{1,0})` to `Scheme.strassen ℤ`, witnessing an unsolvable Hensel
lifting linear system from `ZMod 4` to `ZMod 8` (`main.tex:404-406`). -/
def unliftableStrassenScheme : Scheme ℤ 2 2 2 8 :=
  (Scheme.strassen ℤ).appendTerm
    (2 • Scheme.elemMat (0 : Fin 2) (1 : Fin 2))
    (Scheme.elemMat (0 : Fin 2) (1 : Fin 2))
    (2 • Scheme.elemMat (1 : Fin 2) (0 : Fin 2))

private lemma strassen_annihilates_01_01_10 (l : Fin 7) :
    (Scheme.strassen ℤ).right l 0 1 * (Scheme.strassen ℤ).out l 1 0 = 0 ∧
    (Scheme.strassen ℤ).left l 0 1 * (Scheme.strassen ℤ).out l 1 0 = 0 ∧
    (Scheme.strassen ℤ).left l 0 1 * (Scheme.strassen ℤ).right l 0 1 = 0 := by
  fin_cases l <;>
    exact ⟨by decide, by decide, by decide⟩

/-- **Unsolvable Hensel Lifting Obstruction (`main.tex:404-406`)**: `unliftableStrassenScheme` is
valid modulo `4` (`2 ^ 2`), yet for every perturbation `Δ : Scheme ℤ 2 2 2 8`,
`unliftableStrassenScheme + 4 • Δ` fails to be valid modulo `8` (`2 ^ 3`), because the
corresponding inhomogeneous `ZMod 2`-linear system has no solution. -/
theorem exists_unliftable_mod4_scheme :
    unliftableStrassenScheme.IsValidMod (2 ^ 2) ∧
    (∀ Δ : Scheme ℤ 2 2 2 8,
      ¬ (unliftableStrassenScheme.add (Δ.smul (2 ^ 2 : ℤ))).IsValidMod (2 ^ 3)) ∧
    ¬ ∃ x : SchemeSpace (ZMod 2) 2 2 2 8,
      ∀ a b c,
        linearizedBrentMap (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))) x (a, b, c) =
          -(((unliftableStrassenScheme.brentDefect a b c / (2 ^ 2 : ℤ) : ℤ) : ZMod 2)) := by
  have hdef : ∀ a b c,
      unliftableStrassenScheme.brentDefect a b c =
        if a = (0, 1) ∧ b = (0, 1) ∧ c = (1, 0) then 4 else 0 := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    rw [Scheme.brentDefect_apply, Scheme.tensor_apply, Fin.sum_univ_castSucc]
    have hstr := (Scheme.isValid_iff_brent (Scheme.strassen ℤ)).mp (Scheme.isValid_strassen ℤ)
      c₁ a₁ a₂ b₁ c₂ b₂
    have hhead :
        (∑ l : Fin 7,
          unliftableStrassenScheme.left l.castSucc a₁ a₂ *
          unliftableStrassenScheme.right l.castSucc b₁ b₂ *
          unliftableStrassenScheme.out l.castSucc c₁ c₂) =
        Tensor.mm 2 2 2 (a₁, a₂) (b₁, b₂) (c₁, c₂) := by
      simp only [unliftableStrassenScheme, Scheme.appendTerm_left, Scheme.appendTerm_right,
        Scheme.appendTerm_out, Fin.snoc_castSucc, Tensor.mm_apply]
      exact hstr
    rw [hhead]
    have hlast :
        unliftableStrassenScheme.left (Fin.last 7) a₁ a₂ *
        unliftableStrassenScheme.right (Fin.last 7) b₁ b₂ *
        unliftableStrassenScheme.out (Fin.last 7) c₁ c₂ =
        if (a₁, a₂) = (0, 1) ∧ (b₁, b₂) = (0, 1) ∧ (c₁, c₂) = (1, 0) then 4 else 0 := by
      simp only [unliftableStrassenScheme, Scheme.appendTerm_left, Scheme.appendTerm_right,
        Scheme.appendTerm_out, Fin.snoc_last, Matrix.smul_apply, Scheme.elemMat_apply,
        Prod.mk.injEq]
      by_cases h1 : a₁ = 0 ∧ a₂ = 1 <;>
        by_cases h2 : b₁ = 0 ∧ b₂ = 1 <;>
        by_cases h3 : c₁ = 1 ∧ c₂ = 0 <;>
        simp [h1, h2, h3]
    rw [hlast]
    ring
  have hv4 : unliftableStrassenScheme.IsValidMod (2 ^ 2) := by
    rw [Scheme.isValidMod_iff_dvd]
    intro a b c
    rw [hdef a b c]
    split_ifs <;> norm_num
  have hjac_zero : ∀ x : SchemeSpace (ZMod 2) 2 2 2 8,
      linearizedBrentMap (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))) x
        ((0, 1), (0, 1), (1, 0)) = 0 := by
    intro x
    simp only [linearizedBrentMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_castSucc]
    have hhead :
        (∑ l : Fin 7,
          (x.1 l.castSucc 0 1 *
              (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).right l.castSucc 0 1 *
              (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).out l.castSucc 1 0 +
           (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).left l.castSucc 0 1 *
              x.2.1 l.castSucc 0 1 *
              (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).out l.castSucc 1 0 +
           (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).left l.castSucc 0 1 *
              (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).right l.castSucc 0 1 *
              x.2.2 l.castSucc 1 0)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      obtain ⟨hvw, huw, huv⟩ := strassen_annihilates_01_01_10 l
      have hvw' : (((Scheme.strassen ℤ).right l 0 1 : ℤ) : ZMod 2) *
          (((Scheme.strassen ℤ).out l 1 0 : ℤ) : ZMod 2) = 0 := by
        rw [← Int.cast_mul, hvw, Int.cast_zero]
      have huw' : (((Scheme.strassen ℤ).left l 0 1 : ℤ) : ZMod 2) *
          (((Scheme.strassen ℤ).out l 1 0 : ℤ) : ZMod 2) = 0 := by
        rw [← Int.cast_mul, huw, Int.cast_zero]
      have huv' : (((Scheme.strassen ℤ).left l 0 1 : ℤ) : ZMod 2) *
          (((Scheme.strassen ℤ).right l 0 1 : ℤ) : ZMod 2) = 0 := by
        rw [← Int.cast_mul, huv, Int.cast_zero]
      simp only [unliftableStrassenScheme, Scheme.map_left, Scheme.map_right, Scheme.map_out,
        Matrix.map_apply, Int.coe_castRingHom, Scheme.appendTerm_left, Scheme.appendTerm_right,
        Scheme.appendTerm_out, Fin.snoc_castSucc]
      calc
        x.1 l.castSucc 0 1 * ((Scheme.strassen ℤ).right l 0 1 : ZMod 2) *
              ((Scheme.strassen ℤ).out l 1 0 : ZMod 2) +
            ((Scheme.strassen ℤ).left l 0 1 : ZMod 2) * x.2.1 l.castSucc 0 1 *
              ((Scheme.strassen ℤ).out l 1 0 : ZMod 2) +
            ((Scheme.strassen ℤ).left l 0 1 : ZMod 2) *
              ((Scheme.strassen ℤ).right l 0 1 : ZMod 2) * x.2.2 l.castSucc 1 0
            = x.1 l.castSucc 0 1 *
                (((Scheme.strassen ℤ).right l 0 1 : ZMod 2) *
                  ((Scheme.strassen ℤ).out l 1 0 : ZMod 2)) +
              x.2.1 l.castSucc 0 1 *
                (((Scheme.strassen ℤ).left l 0 1 : ZMod 2) *
                  ((Scheme.strassen ℤ).out l 1 0 : ZMod 2)) +
              x.2.2 l.castSucc 1 0 *
                (((Scheme.strassen ℤ).left l 0 1 : ZMod 2) *
                  ((Scheme.strassen ℤ).right l 0 1 : ZMod 2)) := by ring
        _ = 0 := by rw [hvw', huw', huv']; ring
    have hlast :
        x.1 (Fin.last 7) 0 1 *
            (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).right (Fin.last 7) 0 1 *
            (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).out (Fin.last 7) 1 0 +
         (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).left (Fin.last 7) 0 1 *
            x.2.1 (Fin.last 7) 0 1 *
            (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).out (Fin.last 7) 1 0 +
         (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).left (Fin.last 7) 0 1 *
            (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))).right (Fin.last 7) 0 1 *
            x.2.2 (Fin.last 7) 1 0 = 0 := by
      have hL : (((2 • Scheme.elemMat (R := ℤ) (0 : Fin 2) (1 : Fin 2)) 0 1 : ℤ) : ZMod 2) = 0 := by
        decide
      have hO : (((2 • Scheme.elemMat (R := ℤ) (1 : Fin 2) (0 : Fin 2)) 1 0 : ℤ) : ZMod 2) = 0 := by
        decide
      simp only [unliftableStrassenScheme, Scheme.map_left, Scheme.map_right, Scheme.map_out,
        Matrix.map_apply, Int.coe_castRingHom, Scheme.appendTerm_left, Scheme.appendTerm_right,
        Scheme.appendTerm_out, Fin.snoc_last, hL, hO, zero_mul, mul_zero, add_zero]
    rw [hhead, hlast, add_zero]
  have hrhs : -(((unliftableStrassenScheme.brentDefect (0, 1) (0, 1) (1, 0) / (2 ^ 2 : ℤ) : ℤ) :
      ZMod 2)) = 1 := by
    rw [hdef]
    decide
  have hnosol : ¬ ∃ x : SchemeSpace (ZMod 2) 2 2 2 8,
      ∀ a b c,
        linearizedBrentMap (unliftableStrassenScheme.map (Int.castRingHom (ZMod 2))) x (a, b, c) =
          -(((unliftableStrassenScheme.brentDefect a b c / (2 ^ 2 : ℤ) : ℤ) : ZMod 2)) := by
    rintro ⟨x, hx⟩
    have h01 := hx (0, 1) (0, 1) (1, 0)
    rw [hjac_zero x, hrhs] at h01
    exact absurd h01 (by decide)
  refine ⟨hv4, fun Δ hlift ↦ ?_, hnosol⟩
  have hsol := (hensel_lift_step_iff (ℓ := 2) (by omega) hv4 Δ).mp hlift
  exact hnosol ⟨(Δ.map (Int.castRingHom (ZMod 2))).toSpace, hsol⟩

end HenselLifting

end Papers.arxiv_2510_19787
