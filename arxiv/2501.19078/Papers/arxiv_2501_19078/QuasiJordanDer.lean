module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.Defs
public import Papers.arxiv_2501_19078.TriangularJordanCent
public import Papers.arxiv_2501_19078.QuasiJordanCentExamples

import Mathlib.Tactic.NoncommRing

/-!
# General Criteria and Separating Example for Quasi Jordan Derivations

Formalization of Section 4 (general criteria, Lemma 4.1, Proposition 4.2, and
Proposition 4.4) of Dominik Benkovič and Mateja Grašič,
*Generalized Jordan derivations of unital algebras* (`arXiv:2501.19078`).

## Main declarations

- `Papers.arxiv_2501_19078.jordanCent_inf_jordanDer_eq_bot`: direct-sum disjointness
  `JCent(A) ⊓ JDer(A) = ⊥` when `char(F) ≠ 2`.
- `Papers.arxiv_2501_19078.quasiJordanDer_identity` and
  `Papers.arxiv_2501_19078.mem_quasiJordanDer_sup_iff_jordanMulLeft_and_sub`: the canonical
  identity `f x ∘ⱼ y + x ∘ⱼ f y = f (x ∘ⱼ y) + ((2 : F)⁻¹ • f 1) ∘ⱼ (x ∘ⱼ y)` and decomposition
  criterion `f ∈ JCent(A) ⊔ JDer(A)`.
- `Papers.arxiv_2501_19078.primerFourMapF`, `Papers.arxiv_2501_19078.primerFourMapH`,
  `Papers.arxiv_2501_19078.primerFourMapF_mem_quasiJordanDerSubmodule`,
  `Papers.arxiv_2501_19078.primerFourMapF_not_mem_jordanCentSubmodule_sup_jordanDerSubmodule`,
  `Papers.arxiv_2501_19078.quasiJordanDer_primerFourSubalgebra_ne_sup`: Section 4
  counterexample on the `4 × 4` subalgebra showing
  `QJDer(A) ≠ JCent(A) ⊔ JDer(A)`.
- `mem_quasiJordanDer_iff_one_mem_jordanCenter`: Lemma 4.1, `f ∈ JCent(A) ⊔ JDer(A) ↔ f 1 ∈
  Z_J(A)` for `f ∈ QJDer(A)`.
- `Papers.arxiv_2501_19078.quasiJordanDer_eq_cent_sup_jordanDer_of_idemSubalgebra_eq_top`:
  Proposition 4.2, `QJDer(A) = Cent(A) ⊔ JDer(A)` when `R(A) = A`.
- `Papers.arxiv_2501_19078.quasiJordanDer_eq_cent_sup_jordanDer_of_peirceAnnCond`:
  Proposition 4.4, `QJDer(A) = Cent(A) ⊔ JDer(A)` under the Peirce annihilation condition
  `(Lie0_2)`.

## Source correspondence

- `main.tex` lines 543–684 (Section 4):
  lines 552–557 (`JCent ∩ JDer = {0}`), lines 559–562 (decomposition criterion),
  lines 568–601 (Section 4 Example on `\label{Primer}`),
  lines 605–641 (Lemma 4.1 `\label{Lem}`), lines 645–661 (Proposition 4.2 `\label{Prop_idemQ}`),
  and lines 671–684 (Proposition 4.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

/-! ### 1. Characteristic-≠ 2 and Jordan Derivation Helpers -/

section JordanDerHelpers

private lemma two_nsmul_eq_two_smul (F : Type*) {A : Type*} [Field F] [Ring A] [Algebra F A]
    (x : A) : (2 : ℕ) • x = (2 : F) • x := by
  rw [two_nsmul, two_smul]

private lemma inv_two_smul_two_nsmul {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] (x : A) : (2 : F)⁻¹ • ((2 : ℕ) • x) = x := by
  rw [two_nsmul_eq_two_smul F, inv_smul_smul₀ hchar]

private lemma two_nsmul_inv_two_smul {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] (x : A) : (2 : ℕ) • ((2 : F)⁻¹ • x) = x := by
  rw [two_nsmul_eq_two_smul F, smul_inv_smul₀ hchar]

private lemma two_nsmul_injective {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {x y : A} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  have h' := congrArg (fun z : A ↦ (2 : F)⁻¹ • z) h
  simpa only [inv_two_smul_two_nsmul hchar] using h'

private lemma eq_zero_of_two_nsmul_eq_zero {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {x : A} (h : (2 : ℕ) • x = 0) : x = 0 :=
  two_nsmul_injective hchar (h.trans (nsmul_zero 2).symm)

private lemma jordanMul_self {A : Type*} [NonUnitalNonAssocSemiring A] (x : A) :
    x ∘ⱼ x = (2 : ℕ) • (x * x) := by
  simp only [jordanMul_def, two_nsmul]

/-- Every Jordan derivation of a unital algebra over a field of characteristic `≠ 2` annihilates
`1`. -/
lemma jordanDer_map_one {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {d : A →ₗ[F] A} (hd : d ∈ jordanDerSubmodule F A) : d 1 = 0 := by
  have h := mem_jordanDerSubmodule.mp hd 1 1
  simp only [jordanMul_one, one_jordanMul, map_nsmul] at h
  have h0 : (2 : ℕ) • d 1 = 0 := by
    calc (2 : ℕ) • d 1 = ((2 : ℕ) • d 1 + (2 : ℕ) • d 1) - (2 : ℕ) • d 1 :=
          (add_sub_cancel_left _ _).symm
      _ = (2 : ℕ) • d 1 - (2 : ℕ) • d 1 := by rw [← h]
      _ = 0 := sub_self _
  exact eq_zero_of_two_nsmul_eq_zero hchar h0

/-- Every Jordan derivation satisfies `d (x * x) = d x * x + x * d x` when `char(F) ≠ 2`. -/
lemma jordanDer_map_mul_self {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {d : A →ₗ[F] A} (hd : d ∈ jordanDerSubmodule F A) (x : A) :
    d (x * x) = d x * x + x * d x := by
  have h := mem_jordanDerSubmodule.mp hd x x
  simp only [jordanMul_self, map_nsmul, jordanMul_def] at h
  rw [add_comm (x * d x) (d x * x), ← two_nsmul] at h
  exact two_nsmul_injective hchar h

/-- Every Jordan derivation satisfies `d (x * y * x) = d x * y * x + x * d y * x + x * y * d x`
when `char(F) ≠ 2`. -/
lemma jordanDer_map_mul_mul_self {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {d : A →ₗ[F] A} (hd : d ∈ jordanDerSubmodule F A) (x y : A) :
    d (x * y * x) = d x * y * x + x * d y * x + x * y * d x := by
  have hdj := mem_jordanDerSubmodule.mp hd
  have hid := congrArg d (jordanMul_sandwich_identity x y)
  rw [map_sub, map_nsmul, hdj (x ∘ⱼ y) x, hdj x y, hdj (x * x) y,
    jordanDer_map_mul_self hchar hd x] at hid
  have h2 : (2 : ℕ) • d (x * y * x) =
      (2 : ℕ) • (d x * y * x + x * d y * x + x * y * d x) := by
    rw [← hid]
    simp only [jordanMul_def, two_nsmul]
    noncomm_ring
  exact two_nsmul_injective hchar h2

/-- Symmetric sandwich expansion of a Jordan derivation when `char(F) ≠ 2`. -/
lemma jordanDer_map_sandwich_symm {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {d : A →ₗ[F] A} (hd : d ∈ jordanDerSubmodule F A) (x y z : A) :
    d (x * y * z + z * y * x) =
      d x * y * z + x * d y * z + x * y * d z +
        d z * y * x + z * d y * x + z * y * d x := by
  have hxz := jordanDer_map_mul_mul_self hchar hd (x + z) y
  have hx := jordanDer_map_mul_mul_self hchar hd x y
  have hz := jordanDer_map_mul_mul_self hchar hd z y
  have hexp : (x + z) * y * (x + z) = x * y * x + z * y * z + (x * y * z + z * y * x) := by
    noncomm_ring
  rw [hexp, map_add, map_add, hx, hz] at hxz
  rw [d.map_add x z] at hxz
  have hcancel : d x * y * x + x * d y * x + x * y * d x +
      (d z * y * z + z * d y * z + z * y * d z) + d (x * y * z + z * y * x) =
      d x * y * x + x * d y * x + x * y * d x +
        (d z * y * z + z * d y * z + z * y * d z) +
        (d x * y * z + x * d y * z + x * y * d z +
          d z * y * x + z * d y * x + z * y * d x) := by
    calc _ = (d x + d z) * y * (x + z) + (x + z) * d y * (x + z) +
              (x + z) * y * (d x + d z) := hxz
      _ = _ := by noncomm_ring
  exact add_left_cancel hcancel

/-- Diagonal Peirce corners `e * d e * e` and `(1 - e) * d e * (1 - e)` vanish for any Jordan
derivation `d` and idempotent `e` when `char(F) ≠ 2`. -/
lemma jordanDer_idem_corners {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] {d : A →ₗ[F] A} (hd : d ∈ jordanDerSubmodule F A) {e : A}
    (he : IsIdempotentElem e) :
    e * d e * e = 0 ∧ (1 - e) * d e * (1 - e) = 0 := by
  have hde : d e = d e * e + e * d e := by
    simpa only [he.eq] using jordanDer_map_mul_self hchar hd e
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun z : A ↦ e * z * e) hde
    have h1' : e * d e * e = e * d e * e + e * d e * e := by
      calc e * d e * e = e * (d e * e + e * d e) * e := h1
        _ = e * d e * (e * e) + (e * e) * d e * e := by noncomm_ring
        _ = e * d e * e + e * d e * e := by rw [he.eq]
    exact left_eq_add.mp h1'
  · have h1 := congrArg (fun z : A ↦ (1 - e) * z * (1 - e)) hde
    have h1' : (1 - e) * d e * (1 - e) =
        (1 - e) * d e * (e * (1 - e)) + ((1 - e) * e) * d e * (1 - e) := by
      calc (1 - e) * d e * (1 - e) = (1 - e) * (d e * e + e * d e) * (1 - e) := h1
        _ = _ := by noncomm_ring
    have hle : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    have hre : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    simpa only [hle, hre, zero_mul, mul_zero, add_zero] using h1'

/-- Inner derivation `x ↦ m * x - x * m` as an `F`-linear endomorphism of `A`. -/
def innerDer (F : Type*) {A : Type*} [CommSemiring F] [Ring A] [Algebra F A] (m : A) :
    A →ₗ[F] A where
  toFun x := m * x - x * m
  map_add' x y := by noncomm_ring
  map_smul' c x := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

@[simp]
lemma innerDer_apply {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A] (m x : A) :
    innerDer F m x = m * x - x * m := by
  dsimp [innerDer]

/-- Every inner derivation is an associative derivation. -/
lemma innerDer_mem_derSubmodule {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (m : A) : innerDer F m ∈ derSubmodule F A :=
  mem_derSubmodule.mpr fun x y ↦ by simp only [innerDer_apply]; noncomm_ring

/-- Every inner derivation is a Jordan derivation. -/
lemma innerDer_mem_jordanDerSubmodule {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (m : A) : innerDer F m ∈ jordanDerSubmodule F A :=
  derSubmodule_le_jordanDerSubmodule (innerDer_mem_derSubmodule m)

end JordanDerHelpers

/-! ### 2. General Criteria and Lemma 4.1 (Lines 552–641) -/

section GeneralCriteria

/-- Disjointness `JCent(A) ⊓ JDer(A) = ⊥` for any unital `F`-algebra `A` over a field `F` with
`2 ≠ 0`. -/
theorem jordanCent_inf_jordanDer_eq_bot {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A]
    [Algebra F A] :
    jordanCentSubmodule F A ⊓ jordanDerSubmodule F A = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  ext y
  have h1 : f (1 ∘ⱼ y) = f 1 ∘ⱼ y + 1 ∘ⱼ f y := mem_jordanDerSubmodule.mp hf.2 1 y
  have h2 : f (1 ∘ⱼ y) = f 1 ∘ⱼ y := mem_jordanCentSubmodule.mp hf.1 1 y
  rw [h2, left_eq_add, one_jordanMul] at h1
  exact eq_zero_of_two_nsmul_eq_zero hchar h1

/-- Left Jordan multiplication `x ↦ a ∘ⱼ x` as an `F`-linear endomorphism of `A`. -/
def jordanMulLeftLinear (F : Type*) {A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (a : A) : A →ₗ[F] A where
  toFun x := a ∘ⱼ x
  map_add' x y := jordanMul_add a x y
  map_smul' c x := by simp

@[simp]
lemma jordanMulLeftLinear_apply {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (a x : A) : jordanMulLeftLinear F a x = a ∘ⱼ x := by
  dsimp [jordanMulLeftLinear]

/-- Canonical functional equation `f x ∘ⱼ y + x ∘ⱼ f y = f (x ∘ⱼ y) + ((2 : F)⁻¹ • f 1) ∘ⱼ (x ∘ⱼ y)`
satisfied by every quasi Jordan derivation `f` of a unital `F`-algebra `A` over a field `F` with
`2 ≠ 0`. -/
lemma quasiJordanDer_identity {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] {f : A →ₗ[F] A} (hf : f ∈ quasiJordanDerSubmodule F A) (x y : A) :
    f x ∘ⱼ y + x ∘ⱼ f y = f (x ∘ⱼ y) + ((2 : F)⁻¹ • f 1) ∘ⱼ (x ∘ⱼ y) := by
  obtain ⟨h, hh⟩ := mem_quasiJordanDerSubmodule.mp hf
  set α : A := (2 : F)⁻¹ • f 1
  have hα : (2 : ℕ) • α = f 1 := two_nsmul_inv_two_smul hchar (f 1)
  have hh1 : ∀ z : A, h z = f z + α ∘ⱼ z := by
    intro z
    have hstep := hh z 1
    simp only [jordanMul_one, map_nsmul, ← hα] at hstep
    rw [jordanMul_comm z ((2 : ℕ) • α), smul_jordanMul (2 : ℕ) α z,
      jordanMul_comm α z, ← nsmul_add, jordanMul_comm z α] at hstep
    exact (two_nsmul_injective hchar hstep).symm
  rw [hh x y, hh1 (x ∘ⱼ y)]

/-- For any `F`-linear endomorphism `f : A →ₗ[F] A` of a unital `F`-algebra `A` over a field `F`
with `2 ≠ 0` and `α = (2 : F)⁻¹ • f 1`, `f ∈ JCent(A) ⊔ JDer(A)` if and only if `x ↦ α ∘ⱼ x`
belongs to `JCent(A)` and `x ↦ f x - α ∘ⱼ x` belongs to `JDer(A)`. -/
theorem mem_quasiJordanDer_sup_iff_jordanMulLeft_and_sub {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] {f : A →ₗ[F] A} :
    f ∈ jordanCentSubmodule F A ⊔ jordanDerSubmodule F A ↔
      jordanMulLeftLinear F ((2 : F)⁻¹ • f 1) ∈ jordanCentSubmodule F A ∧
        f - jordanMulLeftLinear F ((2 : F)⁻¹ • f 1) ∈ jordanDerSubmodule F A := by
  refine ⟨fun hsup ↦ ?_, fun ⟨hfbar, hd⟩ ↦ ?_⟩
  · rw [Submodule.mem_sup] at hsup
    obtain ⟨fbar, hfbar, d, hd, rfl⟩ := hsup
    have hf1 : (fbar + d) 1 = fbar 1 := by
      simp only [LinearMap.add_apply, jordanDer_map_one hchar hd, add_zero]
    have hbar_eq : jordanMulLeftLinear F ((2 : F)⁻¹ • (fbar + d) 1) = fbar := by
      ext x
      simp only [jordanMulLeftLinear_apply, hf1]
      have h1x : (2 : ℕ) • fbar x = fbar 1 ∘ⱼ x := by
        simpa only [one_jordanMul, map_nsmul] using mem_jordanCentSubmodule.mp hfbar 1 x
      have h2x : (2 : ℕ) • (((2 : F)⁻¹ • fbar 1) ∘ⱼ x) = fbar 1 ∘ⱼ x := by
        rw [smul_jordanMul, two_nsmul_inv_two_smul hchar]
      exact two_nsmul_injective hchar (h2x.trans h1x.symm)
    rw [hbar_eq, add_sub_cancel_left]
    exact ⟨hfbar, hd⟩
  · have hdecomp : f = jordanMulLeftLinear F ((2 : F)⁻¹ • f 1) +
        (f - jordanMulLeftLinear F ((2 : F)⁻¹ • f 1)) :=
      (add_sub_cancel _ f).symm
    rw [hdecomp]
    exact Submodule.add_mem_sup hfbar hd

/-- The linear endomorphism `f(x) = 2 x_{0,0} e_{1,2}` on `primerFourSubalgebra F A`. -/
def primerFourMapF (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    primerFourSubalgebra F A →ₗ[F] primerFourSubalgebra F A where
  toFun x :=
    ⟨Matrix.single (1 : Fin 4) (2 : Fin 4) ((2 : ℕ) • x.1 0 0),
      mem_primerFourSubalgebra_iff.mpr
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)⟩
  map_add' x y := by
    ext i j
    simp [Matrix.single_add]
  map_smul' c x := by
    ext i j
    simp [← Matrix.smul_single]

@[simp]
lemma primerFourMapF_apply_val {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (x : primerFourSubalgebra F A) :
    (primerFourMapF F A x).1 = Matrix.single (1 : Fin 4) (2 : Fin 4) ((2 : ℕ) • x.1 0 0) := by
  dsimp [primerFourMapF]

/-- The companion linear endomorphism `h(x) = x_{0,1} e_{0,2} + 4 x_{0,0} e_{1,2} + x_{0,1} e_{1,3}`
on `primerFourSubalgebra F A`. -/
def primerFourMapH (F A : Type*) [CommRing F] [CommRing A] [Algebra F A] :
    primerFourSubalgebra F A →ₗ[F] primerFourSubalgebra F A where
  toFun x :=
    ⟨Matrix.single (0 : Fin 4) (2 : Fin 4) (x.1 0 1) +
        Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • x.1 0 0) +
        Matrix.single (1 : Fin 4) (3 : Fin 4) (x.1 0 1),
      mem_primerFourSubalgebra_iff.mpr
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)⟩
  map_add' x y := by
    ext i j
    change Matrix.single (0 : Fin 4) (2 : Fin 4) ((x.1 + y.1) 0 1) i j +
        Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • (x.1 + y.1) 0 0) i j +
        Matrix.single (1 : Fin 4) (3 : Fin 4) ((x.1 + y.1) 0 1) i j =
      (Matrix.single (0 : Fin 4) (2 : Fin 4) (x.1 0 1) +
          Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • x.1 0 0) +
          Matrix.single (1 : Fin 4) (3 : Fin 4) (x.1 0 1)) i j +
        (Matrix.single (0 : Fin 4) (2 : Fin 4) (y.1 0 1) +
          Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • y.1 0 0) +
          Matrix.single (1 : Fin 4) (3 : Fin 4) (y.1 0 1)) i j
    simp only [Matrix.add_apply, nsmul_add, Matrix.single_add]
    abel
  map_smul' c x := by
    ext i j
    change Matrix.single (0 : Fin 4) (2 : Fin 4) ((c • x.1) 0 1) i j +
        Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • (c • x.1) 0 0) i j +
        Matrix.single (1 : Fin 4) (3 : Fin 4) ((c • x.1) 0 1) i j =
      c • (Matrix.single (0 : Fin 4) (2 : Fin 4) (x.1 0 1) +
          Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • x.1 0 0) +
          Matrix.single (1 : Fin 4) (3 : Fin 4) (x.1 0 1)) i j
    simp only [Matrix.smul_apply, Matrix.add_apply, ← Matrix.smul_single,
      smul_comm c (4 : ℕ), smul_add]

@[simp]
lemma primerFourMapH_apply_val {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (x : primerFourSubalgebra F A) :
    (primerFourMapH F A x).1 =
      Matrix.single (0 : Fin 4) (2 : Fin 4) (x.1 0 1) +
        Matrix.single (1 : Fin 4) (2 : Fin 4) ((4 : ℕ) • x.1 0 0) +
        Matrix.single (1 : Fin 4) (3 : Fin 4) (x.1 0 1) := by
  dsimp [primerFourMapH]

/-- The map `primerFourMapF F A` is a quasi Jordan derivation of `primerFourSubalgebra F A`
witnessed by `primerFourMapH F A`. -/
theorem primerFourMapF_mem_quasiJordanDerSubmodule {F A : Type*} [CommRing F] [CommRing A]
    [Algebra F A] :
    primerFourMapF F A ∈ quasiJordanDerSubmodule F (primerFourSubalgebra F A) := by
  rw [mem_quasiJordanDerSubmodule]
  refine ⟨primerFourMapH F A, fun x y ↦ ?_⟩
  ext i j
  rcases x with ⟨X, hX⟩
  rcases y with ⟨Y, hY⟩
  rcases mem_primerFourSubalgebra_iff.mp hX with
    ⟨hX10, hX20, hX21, hX30, hX31, hX32, hX11, hX22, hX33, hX23⟩
  rcases mem_primerFourSubalgebra_iff.mp hY with
    ⟨hY10, hY20, hY21, hY30, hY31, hY32, hY11, hY22, hY33, hY23⟩
  change ((primerFourMapF F A ⟨X, hX⟩).1 * Y + Y * (primerFourMapF F A ⟨X, hX⟩).1 +
      (X * (primerFourMapF F A ⟨Y, hY⟩).1 + (primerFourMapF F A ⟨Y, hY⟩).1 * X)) i j =
    (primerFourMapH F A ⟨X * Y + Y * X, _⟩).1 i j
  fin_cases i <;> fin_cases j <;>
    simp_all [primerFourMapF_apply_val, primerFourMapH_apply_val, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.single_apply] <;>
    ring

/-- Over a field `F` with `2 ≠ 0` and a nontrivial commutative `F`-algebra `A`,
`primerFourMapF F A ∉ JCent(A) ⊔ JDer(A)`. -/
theorem primerFourMapF_not_mem_jordanCentSubmodule_sup_jordanDerSubmodule
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [CommRing A] [Nontrivial A] [Algebra F A] :
    primerFourMapF F A ∉
      jordanCentSubmodule F (primerFourSubalgebra F A) ⊔
        jordanDerSubmodule F (primerFourSubalgebra F A) := by
  intro hsup
  have hd_mem := ((mem_quasiJordanDer_sup_iff_jordanMulLeft_and_sub hchar).mp hsup).2
  let P4 := primerFourSubalgebra F A
  let e₂₃ : P4 := ⟨Matrix.single (1 : Fin 4) (2 : Fin 4) (1 : A),
    mem_primerFourSubalgebra_iff.mpr (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)⟩
  have hhalf : (2 : F)⁻¹ • primerFourMapF F A 1 = e₂₃ := by
    apply two_nsmul_injective hchar
    rw [two_nsmul_inv_two_smul hchar]
    ext i j
    change (primerFourMapF F A 1).1 i j = ((2 : ℕ) • e₂₃.1) i j
    simp [primerFourMapF_apply_val, e₂₃, Matrix.single_apply]
  let d : P4 →ₗ[F] P4 := primerFourMapF F A - jordanMulLeftLinear F e₂₃
  have hd : d ∈ jordanDerSubmodule F P4 := by
    simpa only [d, hhalf] using hd_mem
  let x₀ : P4 := ⟨Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : A) +
      Matrix.single (2 : Fin 4) (3 : Fin 4) (1 : A),
    mem_primerFourSubalgebra_iff.mpr (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)⟩
  have hx₀_sq : x₀ ∘ⱼ x₀ = 0 := by
    ext i j
    change (x₀.1 * x₀.1 + x₀.1 * x₀.1) i j = (0 : Matrix (Fin 4) (Fin 4) A) i j
    fin_cases i <;> fin_cases j <;>
      simp [x₀, Matrix.mul_apply, Matrix.single_apply]
  have hrel := congrFun (congrFun (congrArg Subtype.val
    (mem_jordanDerSubmodule.mp hd x₀ x₀)) 0) 3
  rw [hx₀_sq, map_zero] at hrel
  have hrhs : ((d x₀ ∘ⱼ x₀ + x₀ ∘ⱼ d x₀ : P4) : Matrix (Fin 4) (Fin 4) A) 0 3 =
      -((4 : ℕ) • (1 : A)) := by
    change (((primerFourMapF F A x₀).1 - (e₂₃.1 * x₀.1 + x₀.1 * e₂₃.1)) * x₀.1 +
        x₀.1 * ((primerFourMapF F A x₀).1 - (e₂₃.1 * x₀.1 + x₀.1 * e₂₃.1)) +
        (x₀.1 * ((primerFourMapF F A x₀).1 - (e₂₃.1 * x₀.1 + x₀.1 * e₂₃.1)) +
        ((primerFourMapF F A x₀).1 - (e₂₃.1 * x₀.1 + x₀.1 * e₂₃.1)) * x₀.1)) 0 3 =
      -((4 : ℕ) • (1 : A))
    simp only [primerFourMapF_apply_val, x₀, e₂₃, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]
    norm_num
  change (0 : Matrix (Fin 4) (Fin 4) A) 0 3 = _ at hrel
  rw [Matrix.zero_apply, hrhs, zero_eq_neg] at hrel
  have h40 : algebraMap F A (2 * 2) = 0 := by
    simp only [map_mul, map_ofNat]
    calc (2 : A) * 2 = (4 : ℕ) • (1 : A) := by norm_num
      _ = 0 := hrel
  exact mul_ne_zero hchar hchar ((injective_iff_map_eq_zero (algebraMap F A)).mp
    (RingHom.injective (algebraMap F A)) (2 * 2) h40)

/-- For the `4 × 4` algebra `primerFourSubalgebra F A` over a field `F` with `2 ≠ 0` and a
nontrivial commutative `F`-algebra `A`, `QJDer(A) ≠ JCent(A) ⊔ JDer(A)`. -/
theorem quasiJordanDer_primerFourSubalgebra_ne_sup
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [CommRing A] [Nontrivial A] [Algebra F A] :
    quasiJordanDerSubmodule F (primerFourSubalgebra F A) ≠
      jordanCentSubmodule F (primerFourSubalgebra F A) ⊔
        jordanDerSubmodule F (primerFourSubalgebra F A) := by
  intro heq
  apply primerFourMapF_not_mem_jordanCentSubmodule_sup_jordanDerSubmodule (F := F) (A := A) hchar
  rw [← heq]
  exact primerFourMapF_mem_quasiJordanDerSubmodule

/-- For `f ∈ QJDer(A)` on a unital `F`-algebra `A` over a field `F` with `2 ≠ 0`,
`f ∈ JCent(A) ⊔ JDer(A)` if and only if `f 1 ∈ Z_J(A)`. -/
theorem mem_quasiJordanDer_iff_one_mem_jordanCenter {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] {f : A →ₗ[F] A}
    (hf : f ∈ quasiJordanDerSubmodule F A) :
    f ∈ jordanCentSubmodule F A ⊔ jordanDerSubmodule F A ↔ f 1 ∈ jordanCenter F A := by
  refine ⟨fun hsup ↦ ?_, fun hf1 ↦ ?_⟩
  · rw [Submodule.mem_sup] at hsup
    obtain ⟨fbar, hfbar, d, hd, rfl⟩ := hsup
    simp only [LinearMap.add_apply, jordanDer_map_one hchar hd, add_zero]
    rw [mem_jordanCenter]
    intro y x
    have hfbar' := mem_jordanCentSubmodule.mp hfbar
    have h1xy : (2 : ℕ) • fbar (x ∘ⱼ y) = fbar 1 ∘ⱼ (x ∘ⱼ y) := by
      simpa only [one_jordanMul, map_nsmul] using hfbar' 1 (x ∘ⱼ y)
    have h1x : (2 : ℕ) • fbar x = fbar 1 ∘ⱼ x := by
      simpa only [one_jordanMul, map_nsmul] using hfbar' 1 x
    have hmul : (2 : ℕ) • fbar (x ∘ⱼ y) = (2 : ℕ) • (fbar x ∘ⱼ y) :=
      congrArg (fun z : A ↦ (2 : ℕ) • z) (hfbar' x y)
    rw [h1xy, ← smul_jordanMul (2 : ℕ) (fbar x) y, h1x] at hmul
    rw [← jordanMul_left_assoc_sub, sub_eq_zero]
    exact hmul
  · set α : A := (2 : F)⁻¹ • f 1
    have hα_mem : α ∈ jordanCenter F A := (jordanCenter F A).smul_mem (2 : F)⁻¹ hf1
    let fbar : A →ₗ[F] A := jordanMulLeftLinear F α
    have hfbar : fbar ∈ jordanCentSubmodule F A := by
      refine mem_jordanCentSubmodule.mpr fun x y ↦ ?_
      simp only [fbar, jordanMulLeftLinear_apply]
      rw [← sub_eq_zero, jordanMul_left_assoc_sub]
      exact mem_jordanCenter.mp hα_mem y x
    have hd : f - fbar ∈ jordanDerSubmodule F A := by
      refine mem_jordanDerSubmodule.mpr fun x y ↦ ?_
      have hid := quasiJordanDer_identity hchar hf x y
      have h1 : ⁅⁅α, y⁆, x⁆ = 0 := mem_jordanCenter.mp hα_mem y x
      have h2 : ⁅⁅α, x⁆, y⁆ = 0 := mem_jordanCenter.mp hα_mem x y
      rw [← jordanMul_left_assoc_sub, sub_eq_zero] at h1 h2
      simp only [LinearMap.sub_apply, fbar, jordanMulLeftLinear_apply]
      have hsub : (f (x ∘ⱼ y) - α ∘ⱼ (x ∘ⱼ y)) - ((f x - α ∘ⱼ x) ∘ⱼ y + x ∘ⱼ (f y - α ∘ⱼ y)) =
          (f (x ∘ⱼ y) + α ∘ⱼ (x ∘ⱼ y) - (f x ∘ⱼ y + x ∘ⱼ f y)) +
            ((α ∘ⱼ x) ∘ⱼ y - α ∘ⱼ (x ∘ⱼ y)) + ((α ∘ⱼ y) ∘ⱼ x - α ∘ⱼ (y ∘ⱼ x)) := by
        simp only [jordanMul_def]
        noncomm_ring
      rw [← sub_eq_zero, hsub, hid, ← h1, ← h2, jordanMul_comm x y]
      abel
    exact (mem_quasiJordanDer_sup_iff_jordanMulLeft_and_sub hchar).mpr ⟨hfbar, hd⟩

end GeneralCriteria

/-! ### 3. Propositions 4.2 and 4.4 (Lines 645–684) -/

section IdempotentAndPeirceCriteria

private lemma idempotent_mul_self_mul {A : Type*} [Semigroup A] {e : A} (he : IsIdempotentElem e)
    (x : A) : e * (e * x) = e * x := by
  rw [← mul_assoc, he.eq]

private lemma commute_idempotent_of_quasiJordanDer {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] {f : A →ₗ[F] A} (hf : f ∈ quasiJordanDerSubmodule F A) {e : A}
    (he : IsIdempotentElem e) : Commute ((2 : F)⁻¹ • f 1) e := by
  set α : A := (2 : F)⁻¹ • f 1
  have hid := quasiJordanDer_identity hchar hf e e
  rw [jordanMul_self, he.eq, map_nsmul, jordanMul_smul (2 : ℕ) α e] at hid
  have h2 : (2 : ℕ) • (f e * e + e * f e) = (2 : ℕ) • (f e + (α * e + e * α)) := by
    calc (2 : ℕ) • (f e * e + e * f e) = f e ∘ⱼ e + e ∘ⱼ f e := by
          simp only [jordanMul_def, two_nsmul]; abel
      _ = (2 : ℕ) • f e + (2 : ℕ) • (α ∘ⱼ e) := hid
      _ = (2 : ℕ) • (f e + (α * e + e * α)) := by simp only [jordanMul_def, nsmul_add]
  have heq : f e * e + e * f e = f e + (α * e + e * α) := two_nsmul_injective hchar h2
  have hleft : e * α * (1 - e) = 0 := by
    have hmul := congrArg (fun z : A ↦ e * z * (1 - e)) heq
    have hmul' : e * f e * (1 - e) + e * α * (1 - e) = e * f e * (1 - e) := by
      calc e * f e * (1 - e) + e * α * (1 - e)
          = e * (f e + (α * e + e * α)) * (1 - e) := by
            noncomm_ring
            simp only [he.eq, idempotent_mul_self_mul he]
            abel
        _ = e * (f e * e + e * f e) * (1 - e) := hmul.symm
        _ = e * f e * (1 - e) := by
            noncomm_ring
            simp only [he.eq, idempotent_mul_self_mul he]
            abel
    exact left_eq_add.mp hmul'.symm
  have hright : (1 - e) * α * e = 0 := by
    have hmul := congrArg (fun z : A ↦ (1 - e) * z * e) heq
    have hmul' : (1 - e) * f e * e + (1 - e) * α * e = (1 - e) * f e * e := by
      calc (1 - e) * f e * e + (1 - e) * α * e
          = (1 - e) * (f e + (α * e + e * α)) * e := by
            noncomm_ring
            simp only [he.eq, idempotent_mul_self_mul he]
            abel
        _ = (1 - e) * (f e * e + e * f e) * e := hmul.symm
        _ = (1 - e) * f e * e := by
            noncomm_ring
            simp only [he.eq, idempotent_mul_self_mul he]
            abel
    exact left_eq_add.mp hmul'.symm
  have h1 : e * α = e * α * e := by
    have hsub : e * α - e * α * e = 0 := by
      calc e * α - e * α * e = e * α * (1 - e) := by noncomm_ring
        _ = 0 := hleft
    exact sub_eq_zero.mp hsub
  have h2' : α * e = e * α * e := by
    have hsub : α * e - e * α * e = 0 := by
      calc α * e - e * α * e = (1 - e) * α * e := by noncomm_ring
        _ = 0 := hright
    exact sub_eq_zero.mp hsub
  exact h2'.trans h1.symm

private lemma mem_center_of_commute_idempotents_of_idemSubalgebra_eq_top {F A : Type*}
    [CommSemiring F] [Ring A] [Algebra F A] (hidem : idemSubalgebra F A = ⊤) {α : A}
    (hcomm : ∀ e : A, IsIdempotentElem e → Commute α e) : α ∈ Subalgebra.center F A := by
  rw [Subalgebra.mem_center_iff]
  intro x
  let C : Subalgebra F A :=
    { carrier := {y : A | Commute α y}
      mul_mem' := fun ha hb ↦ ha.mul_right hb
      one_mem' := Commute.one_right α
      add_mem' := fun ha hb ↦ ha.add_right hb
      zero_mem' := Commute.zero_right α
      algebraMap_mem' := fun c ↦ (Algebra.commutes c α).symm }
  have hx_adj : x ∈ Algebra.adjoin F {e : A | IsIdempotentElem e} := by
    rw [← mem_idemSubalgebra_iff, hidem]
    trivial
  have hle : Algebra.adjoin F {e : A | IsIdempotentElem e} ≤ C :=
    Algebra.adjoin_le fun e he ↦ hcomm e he
  exact (hle hx_adj).eq.symm

/-- Over a field `F` with `2 ≠ 0`, if a unital `F`-algebra `A` is generated as an `F`-algebra by
its idempotents (`R(A) = A`), then `QJDer(A) = Cent(A) ⊔ JDer(A)`. -/
theorem quasiJordanDer_eq_cent_sup_jordanDer_of_idemSubalgebra_eq_top {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] (hidem : idemSubalgebra F A = ⊤) :
    quasiJordanDerSubmodule F A = centSubmodule F A ⊔ jordanDerSubmodule F A := by
  rw [← jordanCent_eq_cent_of_idemSubalgebra_eq_top hchar hidem]
  refine le_antisymm (fun f hf ↦ ?_) sup_jordanCent_jordanDer_le_quasiJordanDer
  rw [mem_quasiJordanDer_iff_one_mem_jordanCenter hchar hf]
  have hα_center : (2 : F)⁻¹ • f 1 ∈ Subalgebra.center F A :=
    mem_center_of_commute_idempotents_of_idemSubalgebra_eq_top hidem fun _ he ↦
      commute_idempotent_of_quasiJordanDer hchar hf he
  have hf1_center : f 1 ∈ Subalgebra.center F A := by
    rw [← two_nsmul_inv_two_smul hchar (f 1), two_nsmul]
    exact (Subalgebra.center F A).add_mem hα_center hα_center
  exact center_le_jordanCenter hf1_center

private lemma mem_center_of_commute_idempotents_of_peirceAnnCond {F A : Type*}
    [CommSemiring F] [Ring A] [Algebra F A] {e : A} (heidem : IsIdempotentElem e)
    (hannL : ∀ x : A,
      (∀ y : A, (e * x * e) * (e * y * (1 - e)) = 0) →
        (∀ y : A, ((1 - e) * y * e) * (e * x * e) = 0) →
          e * x * e = 0)
    (hannR : ∀ x : A,
      (∀ y : A, (e * y * (1 - e)) * ((1 - e) * x * (1 - e)) = 0) →
        (∀ y : A, ((1 - e) * x * (1 - e)) * ((1 - e) * y * e) = 0) →
          (1 - e) * x * (1 - e) = 0)
    {α : A} (hcomm : ∀ p : A, IsIdempotentElem p → Commute α p) :
    α ∈ Subalgebra.center F A := by
  have hce : Commute α e := hcomm e heidem
  have heα : ∀ z : A, e * (α * z) = α * (e * z) := fun z ↦ by
    rw [← mul_assoc, hce.eq.symm, mul_assoc]
  have hcm : ∀ x : A, Commute α (e * x * (1 - e)) := by
    intro x
    have hid : IsIdempotentElem (e + e * x * (1 - e)) := by
      rw [IsIdempotentElem]
      noncomm_ring
      simp only [heidem.eq, idempotent_mul_self_mul heidem]
      abel
    have hsum : α * (e + e * x * (1 - e)) = (e + e * x * (1 - e)) * α := (hcomm _ hid).eq
    have hsum' : α * e + α * (e * x * (1 - e)) = α * e + (e * x * (1 - e)) * α := by
      calc α * e + α * (e * x * (1 - e)) = α * (e + e * x * (1 - e)) := by noncomm_ring
        _ = (e + e * x * (1 - e)) * α := hsum
        _ = e * α + (e * x * (1 - e)) * α := by noncomm_ring
        _ = α * e + (e * x * (1 - e)) * α := by rw [hce.eq]
    exact add_left_cancel hsum'
  have hcn : ∀ x : A, Commute α ((1 - e) * x * e) := by
    intro x
    have hid : IsIdempotentElem (e + (1 - e) * x * e) := by
      rw [IsIdempotentElem]
      noncomm_ring
      simp only [heidem.eq, idempotent_mul_self_mul heidem]
      abel
    have hsum : α * (e + (1 - e) * x * e) = (e + (1 - e) * x * e) * α := (hcomm _ hid).eq
    have hsum' : α * e + α * ((1 - e) * x * e) = α * e + ((1 - e) * x * e) * α := by
      calc α * e + α * ((1 - e) * x * e) = α * (e + (1 - e) * x * e) := by noncomm_ring
        _ = (e + (1 - e) * x * e) * α := hsum
        _ = e * α + ((1 - e) * x * e) * α := by noncomm_ring
        _ = α * e + ((1 - e) * x * e) * α := by rw [hce.eq]
    exact add_left_cancel hsum'
  rw [Subalgebra.mem_center_iff]
  intro x
  set c : A := α * x - x * α
  have hc1e : Commute α (1 - e) := (Commute.one_right α).sub_right hce
  have hc_topLeft : e * c * e = 0 := by
    refine hannL c (fun y ↦ ?_) (fun y ↦ ?_)
    · have h1 := (hcm (x * e * y)).eq
      have h2 := (hcm y).eq
      have hstep : (e * c * e) * (e * y * (1 - e)) =
          (e * (x * e * y) * (1 - e)) * α - (e * x * e) * ((e * y * (1 - e)) * α) := by
        rw [← h1, ← h2]
        simp only [c]
        noncomm_ring
        simp only [idempotent_mul_self_mul heidem, heα]
        abel
      rw [hstep]
      noncomm_ring
      simp only [idempotent_mul_self_mul heidem]
      abel
    · have h1 := (hcn (y * e * x)).eq
      have h2 := (hcn y).eq
      have hstep : ((1 - e) * y * e) * (e * c * e) =
          (α * ((1 - e) * y * e)) * (e * x * e) - α * ((1 - e) * (y * e * x) * e) := by
        rw [h1, h2]
        simp only [c]
        noncomm_ring
        simp only [idempotent_mul_self_mul heidem, heα, hce.eq]
      rw [hstep]
      noncomm_ring
      simp only [idempotent_mul_self_mul heidem]
      abel
  have hc_botRight : (1 - e) * c * (1 - e) = 0 := by
    refine hannR c (fun y ↦ ?_) (fun y ↦ ?_)
    · have h1 := (hcm (y * (1 - e) * x)).eq
      have h2 := (hcm y).eq
      have hstep : (e * y * (1 - e)) * ((1 - e) * c * (1 - e)) =
          (α * (e * y * (1 - e))) * ((1 - e) * x * (1 - e)) -
            α * (e * (y * (1 - e) * x) * (1 - e)) := by
        rw [h1, h2]
        simp only [c]
        noncomm_ring
        simp only [idempotent_mul_self_mul heidem, heα, hce.eq]
        abel
      rw [hstep]
      noncomm_ring
      simp only [idempotent_mul_self_mul heidem]
      abel
    · have h1 := (hcn (x * (1 - e) * y)).eq
      have h2 := (hcn y).eq
      have hstep : ((1 - e) * c * (1 - e)) * ((1 - e) * y * e) =
          ((1 - e) * (x * (1 - e) * y) * e) * α -
            ((1 - e) * x * (1 - e)) * (((1 - e) * y * e) * α) := by
        rw [← h1, ← h2]
        simp only [c]
        noncomm_ring
        simp only [idempotent_mul_self_mul heidem, heα]
        abel
      rw [hstep]
      noncomm_ring
      simp only [idempotent_mul_self_mul heidem]
      abel
  have hc_topRight : e * c * (1 - e) = 0 := by
    calc e * c * (1 - e) = (e * α) * x * (1 - e) - e * x * (α * (1 - e)) := by
          simp only [c]; noncomm_ring
      _ = α * (e * x * (1 - e)) - (e * x * (1 - e)) * α := by
          rw [← hce.eq, hc1e.eq]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr (hcm x).eq
  have hc_botLeft : (1 - e) * c * e = 0 := by
    calc (1 - e) * c * e = ((1 - e) * α) * x * e - (1 - e) * x * (α * e) := by
          simp only [c]; noncomm_ring
      _ = α * ((1 - e) * x * e) - ((1 - e) * x * e) * α := by
          rw [← hc1e.eq, hce.eq]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr (hcn x).eq
  have hc0 : c = 0 := by
    calc c = (e + (1 - e)) * c * (e + (1 - e)) := by simp
      _ = e * c * e + e * c * (1 - e) + (1 - e) * c * e + (1 - e) * c * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hc_topLeft, hc_topRight, hc_botLeft, hc_botRight]; simp
  exact (sub_eq_zero.mp hc0).symm

/-- Over a field `F` with `2 ≠ 0`, if a unital `F`-algebra `A` contains an idempotent `e`
satisfying the Peirce annihilation implications (without requiring `e ≠ 0, 1`), then
`QJDer(A) = Cent(A) ⊔ JDer(A)`. -/
theorem quasiJordanDer_eq_cent_sup_jordanDer_of_peirceAnnCond {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] {e : A} (heidem : IsIdempotentElem e)
    (hannL : ∀ x : A,
      (∀ y : A, (e * x * e) * (e * y * (1 - e)) = 0) →
        (∀ y : A, ((1 - e) * y * e) * (e * x * e) = 0) →
          e * x * e = 0)
    (hannR : ∀ x : A,
      (∀ y : A, (e * y * (1 - e)) * ((1 - e) * x * (1 - e)) = 0) →
        (∀ y : A, ((1 - e) * x * (1 - e)) * ((1 - e) * y * e) = 0) →
          (1 - e) * x * (1 - e) = 0) :
    quasiJordanDerSubmodule F A = centSubmodule F A ⊔ jordanDerSubmodule F A := by
  have hjcent : jordanCentSubmodule F A = centSubmodule F A := by
    refine le_antisymm (fun f hf ↦ ?_) centSubmodule_le_jordanCentSubmodule
    have hqf : f ∈ quasiJordanDerSubmodule F A :=
      sup_jordanCent_jordanDer_le_quasiJordanDer (Submodule.mem_sup_left hf)
    set α : A := (2 : F)⁻¹ • f 1
    have hα_center : α ∈ Subalgebra.center F A :=
      mem_center_of_commute_idempotents_of_peirceAnnCond heidem hannL hannR fun _ hp ↦
        commute_idempotent_of_quasiJordanDer hchar hqf hp
    have hf1_center : f 1 ∈ Subalgebra.center F A := by
      rw [← two_nsmul_inv_two_smul hchar (f 1), two_nsmul]
      exact (Subalgebra.center F A).add_mem hα_center hα_center
    rw [mem_centSubmodule_iff]
    refine ⟨f 1, hf1_center, fun x ↦ ?_⟩
    have h1x : (2 : ℕ) • f x = f 1 ∘ⱼ x := by
      simpa only [one_jordanMul, map_nsmul] using mem_jordanCentSubmodule.mp hf 1 x
    have hcomm : x * f 1 = f 1 * x := Subalgebra.mem_center_iff.mp hf1_center x
    rw [jordanMul_def, hcomm, ← two_nsmul] at h1x
    exact two_nsmul_injective hchar h1x
  rw [← hjcent]
  refine le_antisymm (fun f hf ↦ ?_) sup_jordanCent_jordanDer_le_quasiJordanDer
  rw [mem_quasiJordanDer_iff_one_mem_jordanCenter hchar hf]
  have hα_center : (2 : F)⁻¹ • f 1 ∈ Subalgebra.center F A :=
    mem_center_of_commute_idempotents_of_peirceAnnCond heidem hannL hannR fun _ hp ↦
      commute_idempotent_of_quasiJordanDer hchar hf hp
  have hf1_center : f 1 ∈ Subalgebra.center F A := by
    rw [← two_nsmul_inv_two_smul hchar (f 1), two_nsmul]
    exact (Subalgebra.center F A).add_mem hα_center hα_center
  exact center_le_jordanCenter hf1_center

end IdempotentAndPeirceCriteria

end Papers.arxiv_2501_19078
