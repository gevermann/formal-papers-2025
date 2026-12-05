module

/- Source paper attribution (adapted work): Mohsen Ben Abdallah and Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294 (https://arxiv.org/abs/2512.04294), DOI:
   10.1016/j.geomphys.2026.105833, Copyright © 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Adapted/modified into Lean 4 formalization; no endorsement implied. -/

public import Papers.arxiv_2512_04294.DerivationClassification

/-!
# First Cohomology and Non-Invertibility of Weight-Zero Rota--Baxter Operators

Explicit construction of the first Lie cohomology `Der(W) / Inn(W)` and the
$\mathbb{Z}/2\mathbb{Z}$-graded first Lie superalgebra cohomology
$H^1(W, W)_d = \mathrm{Der}_d(W) / \mathrm{Inn}_d(W)$ ($d \in \mathbb{Z}/2\mathbb{Z}$) of
`ModifiedWitt`, canonical linear isomorphisms to the base field $K$ refuting $H^1(W, W) = 0$
(`main.tex:350, 398, 563`), and universal non-invertibility of arbitrary weight-zero Rota--Baxter
operators.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.wittDerivSubmodule`,
  `Papers.arxiv_2512_04294.ModifiedWitt.innerDerivSubmodule`,
  `Papers.arxiv_2512_04294.ModifiedWitt.FirstLieCohomology`,
  `Papers.arxiv_2512_04294.ModifiedWitt.firstLieCohomologyLinearEquiv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.firstLieCohomology_nontrivial`: ordinary first Lie
  cohomology `Der(W) / Inn(W) ≃ₗ[K] K` and nontriviality over characteristic-zero fields.
- `Papers.arxiv_2512_04294.ModifiedWitt.innerSuperderivSubmodule`,
  `Papers.arxiv_2512_04294.ModifiedWitt.FirstLieSuperCohomology`,
  `Papers.arxiv_2512_04294.ModifiedWitt.firstLieSuperCohomologyZeroLinearEquiv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.firstLieSuperCohomologyOneLinearEquiv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.firstLieSuperCohomology_zero_nontrivial`,
  `Papers.arxiv_2512_04294.ModifiedWitt.firstLieSuperCohomology_one_nontrivial`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_firstLieSuperCohomology_trivial_complex`: graded first
  Lie superalgebra cohomology `H^1(W, W)_d ≃ₗ[K] K` for `d = 0, 1` and refutation of
  `H^1(W, W) = 0` over `ℂ`.
- `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_not_bijective`,
  `Papers.arxiv_2512_04294.ModifiedWitt.prop_non_invertible_complex`: non-invertibility of
  arbitrary weight-zero Rota--Baxter operators on `ModifiedWitt`.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{cor:non-invert}`, `main.tex:350`), Section 4 (`main.tex:398`), and Section 6
    (`main.tex:563`): `FirstLieCohomology`, `FirstLieSuperCohomology`,
    `firstLieCohomologyLinearEquiv`, `firstLieSuperCohomologyZeroLinearEquiv`,
    `firstLieSuperCohomologyOneLinearEquiv`, `not_firstLieSuperCohomology_trivial_complex`.
  - Section 6: `isWeightZeroRotaBaxter_not_bijective`,
    `prop_non_invertible_complex`.

## Formalization Notes

- In `\label{cor:non-invert}` (`main.tex:350`), Section 4 (`main.tex:398`), and Section 6
  (`main.tex:563`), the source claims $H^1(W, W) = 0$ as a consequence of
  `\label{prop:derivations}`; `firstLieCohomologyLinearEquiv`,
  `firstLieSuperCohomologyZeroLinearEquiv`, and `firstLieSuperCohomologyOneLinearEquiv` show
  that both ordinary and graded first cohomology spaces are 1-dimensional (`≃ₗ[K] K`), with
  `not_firstLieSuperCohomology_trivial_complex` explicitly refuting triviality over `ℂ`.
- In `\label{prop:non-invertible}`, the source proof treats only homogeneous odd Rota--Baxter
  operators $R_k$; `isWeightZeroRotaBaxter_not_bijective` proves non-invertibility for every
  weight-zero Rota--Baxter operator (homogeneous or not).
-/

public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section FirstCohomology

/-- The `R`-submodule of ordinary Witt derivations on `ModifiedWitt R`. -/
@[expose] def wittDerivSubmodule (R : Type*) [CommRing R] :
    Submodule R (ModifiedWitt R →ₗ[R] ModifiedWitt R) where
  carrier := {D | IsWittDerivation D}
  add_mem' h₁ h₂ := isWittDerivation_add h₁ h₂
  zero_mem' x y := by simp
  smul_mem' r _ h := isWittDerivation_smul r h

/-- Membership in `wittDerivSubmodule R` is equivalent to `IsWittDerivation`. -/
@[grind =] theorem mem_wittDerivSubmodule_iff {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} :
    D ∈ wittDerivSubmodule R ↔ IsWittDerivation D := Iff.rfl

private noncomputable def innerDerivHom (R : Type*) [CommRing R] :
    ModifiedWitt R →ₗ[R] wittDerivSubmodule R where
  toFun a := ⟨adMap a, isWittDerivation_ad a⟩
  map_add' a b := Subtype.ext (adMap_add a b)
  map_smul' r a := Subtype.ext (by simp [adMap_smul])

/-- The `R`-submodule of inner derivations `adMap a` inside `wittDerivSubmodule R`. -/
noncomputable def innerDerivSubmodule (R : Type*) [CommRing R] :
    Submodule R (wittDerivSubmodule R) :=
  LinearMap.range (innerDerivHom R)

/-- Membership in `innerDerivSubmodule R` means the underlying derivation equals `adMap a`
for some `a : ModifiedWitt R`. -/
@[simp, grind =] theorem mem_innerDerivSubmodule_iff {R : Type*} [CommRing R]
    {D : wittDerivSubmodule R} :
    D ∈ innerDerivSubmodule R ↔
      ∃ a : ModifiedWitt R, (D : ModifiedWitt R →ₗ[R] ModifiedWitt R) = adMap a := by
  simp only [innerDerivSubmodule, LinearMap.mem_range, innerDerivHom, LinearMap.coe_mk,
    AddHom.coe_mk, Subtype.ext_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- First Lie cohomology `Der(W) / Inn(W)` of `ModifiedWitt R` with coefficients in itself. -/
abbrev FirstLieCohomology (R : Type*) [CommRing R] :=
  wittDerivSubmodule R ⧸ innerDerivSubmodule R

private noncomputable def outerEvenDerivSub (R : Type*) [CommRing R] :
    wittDerivSubmodule R :=
  ⟨outerEvenDeriv R, isWittDerivation_outerEvenDeriv⟩

private noncomputable def firstLieCohomologyFromBase (K : Type*) [CommRing K] :
    K →ₗ[K] FirstLieCohomology K where
  toFun c := Submodule.Quotient.mk (c • outerEvenDerivSub K)
  map_add' c₁ c₂ := by rw [add_smul, Submodule.Quotient.mk_add]
  map_smul' r c := by rw [RingHom.id_apply, smul_eq_mul, mul_smul, Submodule.Quotient.mk_smul]

private lemma firstLieCohomologyFromBase_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (firstLieCohomologyFromBase K) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  change Submodule.Quotient.mk (c • outerEvenDerivSub K) = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero, mem_innerDerivSubmodule_iff] at hc
  obtain ⟨a, ha⟩ := hc
  have h1 : c • outerEvenDeriv K = adMap (0 : ModifiedWitt K) + c • outerEvenDeriv K := by
    rw [adMap_zero, zero_add]
  have h2 : c • outerEvenDeriv K = adMap a + (0 : K) • outerEvenDeriv K := by
    rw [zero_smul, add_zero]
    exact ha
  obtain ⟨_, _, huniq⟩ := (isWittDerivation_iff_existsUnique (c • outerEvenDeriv K)).mp
    ((wittDerivSubmodule K).smul_mem c isWittDerivation_outerEvenDeriv)
  have heq := (huniq (0, c) h1).trans (huniq (a, 0) h2).symm
  exact (Prod.ext_iff.mp heq).2

private lemma firstLieCohomologyFromBase_surjective (K : Type*) [Field K] [CharZero K] :
    Function.Surjective (firstLieCohomologyFromBase K) := by
  intro q
  obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨a, c⟩, hDeq, _⟩ := (isWittDerivation_iff_existsUnique D.1).mp D.2
  refine ⟨c, ?_⟩
  change Submodule.Quotient.mk (c • outerEvenDerivSub K) = Submodule.Quotient.mk D
  rw [Submodule.Quotient.eq, mem_innerDerivSubmodule_iff]
  refine ⟨-a, ?_⟩
  simp only [Submodule.coe_sub, Submodule.coe_smul, outerEvenDerivSub, adMap_neg]
  rw [hDeq]
  abel

/-- Over any characteristic-zero field `K`, the first Lie cohomology `FirstLieCohomology K`
is canonically linearly isomorphic to `K`. -/
noncomputable def firstLieCohomologyLinearEquiv (K : Type*) [Field K] [CharZero K] :
    FirstLieCohomology K ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (firstLieCohomologyFromBase K)
    ⟨firstLieCohomologyFromBase_injective K, firstLieCohomologyFromBase_surjective K⟩).symm

/-- Inverse evaluation of `firstLieCohomologyLinearEquiv K`. -/
@[simp, grind =] theorem firstLieCohomologyLinearEquiv_symm_apply (K : Type*)
    [Field K] [CharZero K] (c : K) :
    (firstLieCohomologyLinearEquiv K).symm c =
      Submodule.Quotient.mk ⟨c • outerEvenDeriv K,
        (wittDerivSubmodule K).smul_mem c isWittDerivation_outerEvenDeriv⟩ := by
  have h : (firstLieCohomologyLinearEquiv K) (firstLieCohomologyFromBase K c) = c :=
    (LinearEquiv.ofBijective (firstLieCohomologyFromBase K)
      ⟨firstLieCohomologyFromBase_injective K,
        firstLieCohomologyFromBase_surjective K⟩).symm_apply_apply c
  exact (LinearEquiv.symm_apply_eq (firstLieCohomologyLinearEquiv K)).mpr h.symm

/-- Forward evaluation of `firstLieCohomologyLinearEquiv K` on the class of
`c • outerEvenDeriv K`. -/
@[simp, grind =] theorem firstLieCohomologyLinearEquiv_apply_mk (K : Type*)
    [Field K] [CharZero K] (c : K) :
    firstLieCohomologyLinearEquiv K
      (Submodule.Quotient.mk ⟨c • outerEvenDeriv K,
        (wittDerivSubmodule K).smul_mem c isWittDerivation_outerEvenDeriv⟩) = c := by
  rw [← firstLieCohomologyLinearEquiv_symm_apply]
  exact (firstLieCohomologyLinearEquiv K).apply_symm_apply c

/-- Over any characteristic-zero field `K`, `FirstLieCohomology K` is nontrivial. -/
theorem firstLieCohomology_nontrivial (K : Type*) [Field K] [CharZero K] :
    Nontrivial (FirstLieCohomology K) :=
  (firstLieCohomologyLinearEquiv K).symm.injective.nontrivial

private noncomputable def innerSuperderivHom (R : Type*) [CommRing R] (d : ZMod 2) :
    grading R d →ₗ[R] LieSuperalgebra.lieSuperderivationSubmodule (grading R) d where
  toFun a := ⟨adMap (a : ModifiedWitt R), isLieSuperderivation_ad a.property⟩
  map_add' a b := Subtype.ext (adMap_add (a : ModifiedWitt R) (b : ModifiedWitt R))
  map_smul' r a := Subtype.ext (by simp [adMap_smul])

/-- The `R`-submodule of parity-`d` inner Lie superderivations `adMap a` (`a ∈ grading R d`)
inside `LieSuperalgebra.lieSuperderivationSubmodule (grading R) d`. -/
noncomputable def innerSuperderivSubmodule (R : Type*) [CommRing R] (d : ZMod 2) :
    Submodule R (LieSuperalgebra.lieSuperderivationSubmodule (grading R) d) :=
  LinearMap.range (innerSuperderivHom R d)

/-- Membership in `innerSuperderivSubmodule R d` means the underlying superderivation equals
`adMap a` for some homogeneous `a ∈ grading R d`. -/
@[simp, grind =] theorem mem_innerSuperderivSubmodule_iff {R : Type*} [CommRing R]
    {d : ZMod 2} {D : LieSuperalgebra.lieSuperderivationSubmodule (grading R) d} :
    D ∈ innerSuperderivSubmodule R d ↔
      ∃ a ∈ grading R d, (D : ModifiedWitt R →ₗ[R] ModifiedWitt R) = adMap a := by
  simp only [innerSuperderivSubmodule, LinearMap.mem_range, innerSuperderivHom,
    LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff, Subtype.exists, exists_prop]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Graded first Lie superalgebra cohomology `H^1(W, W)_d = Der_d(W) / Inn_d(W)` (`d : ZMod 2`)
of `(ModifiedWitt R, grading R)`. -/
abbrev FirstLieSuperCohomology (R : Type*) [CommRing R] (d : ZMod 2) :=
  LieSuperalgebra.lieSuperderivationSubmodule (grading R) d ⧸ innerSuperderivSubmodule R d

private noncomputable def outerEvenSuperderivSub (R : Type*) [CommRing R] :
    LieSuperalgebra.lieSuperderivationSubmodule (grading R) 0 :=
  ⟨outerEvenDeriv R, isLieSuperderivation_zero_outerEvenDeriv⟩

private noncomputable def firstLieSuperCohomologyZeroFromBase (K : Type*) [CommRing K] :
    K →ₗ[K] FirstLieSuperCohomology K 0 where
  toFun c := Submodule.Quotient.mk (c • outerEvenSuperderivSub K)
  map_add' c₁ c₂ := by rw [add_smul, Submodule.Quotient.mk_add]
  map_smul' r c := by rw [RingHom.id_apply, smul_eq_mul, mul_smul, Submodule.Quotient.mk_smul]

private lemma firstLieSuperCohomologyZeroFromBase_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (firstLieSuperCohomologyZeroFromBase K) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  change Submodule.Quotient.mk (c • outerEvenSuperderivSub K) = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero, mem_innerSuperderivSubmodule_iff] at hc
  obtain ⟨a, ha, hca⟩ := hc
  let z0 : ↥(grading K 0) := ⟨0, zero_mem _⟩
  let za : ↥(grading K 0) := ⟨a, ha⟩
  have h1 : c • outerEvenDeriv K = adMap (z0 : ModifiedWitt K) + c • outerEvenDeriv K := by
    simp [z0]
  have h2 : c • outerEvenDeriv K = adMap (za : ModifiedWitt K) + (0 : K) • outerEvenDeriv K := by
    rw [zero_smul, add_zero]
    exact hca
  obtain ⟨_, _, huniq⟩ := (isLieSuperderivation_zero_iff_existsUnique (c • outerEvenDeriv K)).mp
    ((LieSuperalgebra.lieSuperderivationSubmodule (grading K) 0).smul_mem c
      isLieSuperderivation_zero_outerEvenDeriv)
  have heq := (huniq (z0, c) h1).trans (huniq (za, 0) h2).symm
  exact (Prod.ext_iff.mp heq).2

private lemma firstLieSuperCohomologyZeroFromBase_surjective (K : Type*) [Field K] [CharZero K] :
    Function.Surjective (firstLieSuperCohomologyZeroFromBase K) := by
  intro q
  obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨a, c⟩, hDeq, _⟩ := (isLieSuperderivation_zero_iff_existsUnique D.1).mp D.2
  refine ⟨c, ?_⟩
  change Submodule.Quotient.mk (c • outerEvenSuperderivSub K) = Submodule.Quotient.mk D
  rw [Submodule.Quotient.eq, mem_innerSuperderivSubmodule_iff]
  refine ⟨-(a : ModifiedWitt K), neg_mem a.property, ?_⟩
  simp only [Submodule.coe_sub, Submodule.coe_smul, outerEvenSuperderivSub, adMap_neg]
  rw [hDeq]
  abel

/-- Over any characteristic-zero field `K`, the even graded first Lie superalgebra cohomology
`FirstLieSuperCohomology K 0` is canonically linearly isomorphic to `K`. -/
noncomputable def firstLieSuperCohomologyZeroLinearEquiv (K : Type*) [Field K] [CharZero K] :
    FirstLieSuperCohomology K 0 ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (firstLieSuperCohomologyZeroFromBase K)
    ⟨firstLieSuperCohomologyZeroFromBase_injective K,
      firstLieSuperCohomologyZeroFromBase_surjective K⟩).symm

/-- Inverse evaluation of `firstLieSuperCohomologyZeroLinearEquiv K`. -/
@[simp, grind =] theorem firstLieSuperCohomologyZeroLinearEquiv_symm_apply (K : Type*)
    [Field K] [CharZero K] (c : K) :
    (firstLieSuperCohomologyZeroLinearEquiv K).symm c =
      Submodule.Quotient.mk ⟨c • outerEvenDeriv K,
        (LieSuperalgebra.lieSuperderivationSubmodule (grading K) 0).smul_mem c
          isLieSuperderivation_zero_outerEvenDeriv⟩ := by
  have h : (firstLieSuperCohomologyZeroLinearEquiv K)
      (firstLieSuperCohomologyZeroFromBase K c) = c :=
    (LinearEquiv.ofBijective (firstLieSuperCohomologyZeroFromBase K)
      ⟨firstLieSuperCohomologyZeroFromBase_injective K,
        firstLieSuperCohomologyZeroFromBase_surjective K⟩).symm_apply_apply c
  exact (LinearEquiv.symm_apply_eq (firstLieSuperCohomologyZeroLinearEquiv K)).mpr h.symm

/-- Forward evaluation of `firstLieSuperCohomologyZeroLinearEquiv K` on the class of
`c • outerEvenDeriv K`. -/
@[simp, grind =] theorem firstLieSuperCohomologyZeroLinearEquiv_apply_mk (K : Type*)
    [Field K] [CharZero K] (c : K) :
    firstLieSuperCohomologyZeroLinearEquiv K
      (Submodule.Quotient.mk ⟨c • outerEvenDeriv K,
        (LieSuperalgebra.lieSuperderivationSubmodule (grading K) 0).smul_mem c
          isLieSuperderivation_zero_outerEvenDeriv⟩) = c := by
  rw [← firstLieSuperCohomologyZeroLinearEquiv_symm_apply]
  exact (firstLieSuperCohomologyZeroLinearEquiv K).apply_symm_apply c

private noncomputable def outerOddSuperderivSub (R : Type*) [CommRing R] :
    LieSuperalgebra.lieSuperderivationSubmodule (grading R) 1 :=
  ⟨outerOddSuperderiv R, isLieSuperderivation_one_outerOddSuperderiv⟩

private noncomputable def firstLieSuperCohomologyOneFromBase (K : Type*) [CommRing K] :
    K →ₗ[K] FirstLieSuperCohomology K 1 where
  toFun c := Submodule.Quotient.mk (c • outerOddSuperderivSub K)
  map_add' c₁ c₂ := by rw [add_smul, Submodule.Quotient.mk_add]
  map_smul' r c := by rw [RingHom.id_apply, smul_eq_mul, mul_smul, Submodule.Quotient.mk_smul]

private lemma firstLieSuperCohomologyOneFromBase_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (firstLieSuperCohomologyOneFromBase K) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  change Submodule.Quotient.mk (c • outerOddSuperderivSub K) = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero, mem_innerSuperderivSubmodule_iff] at hc
  obtain ⟨a, ha, hca⟩ := hc
  let z0 : ↥(grading K 1) := ⟨0, zero_mem _⟩
  let za : ↥(grading K 1) := ⟨a, ha⟩
  have h1 : c • outerOddSuperderiv K =
      adMap (z0 : ModifiedWitt K) + c • outerOddSuperderiv K := by
    simp [z0]
  have h2 : c • outerOddSuperderiv K =
      adMap (za : ModifiedWitt K) + (0 : K) • outerOddSuperderiv K := by
    rw [zero_smul, add_zero]
    exact hca
  obtain ⟨_, _, huniq⟩ := (isLieSuperderivation_one_iff_existsUnique (c • outerOddSuperderiv K)).mp
    ((LieSuperalgebra.lieSuperderivationSubmodule (grading K) 1).smul_mem c
      isLieSuperderivation_one_outerOddSuperderiv)
  have heq := (huniq (z0, c) h1).trans (huniq (za, 0) h2).symm
  exact (Prod.ext_iff.mp heq).2

private lemma firstLieSuperCohomologyOneFromBase_surjective (K : Type*) [Field K] [CharZero K] :
    Function.Surjective (firstLieSuperCohomologyOneFromBase K) := by
  intro q
  obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨a, c⟩, hDeq, _⟩ := (isLieSuperderivation_one_iff_existsUnique D.1).mp D.2
  refine ⟨c, ?_⟩
  change Submodule.Quotient.mk (c • outerOddSuperderivSub K) = Submodule.Quotient.mk D
  rw [Submodule.Quotient.eq, mem_innerSuperderivSubmodule_iff]
  refine ⟨-(a : ModifiedWitt K), neg_mem a.property, ?_⟩
  simp only [Submodule.coe_sub, Submodule.coe_smul, outerOddSuperderivSub, adMap_neg]
  rw [hDeq]
  abel

/-- Over any characteristic-zero field `K`, the odd graded first Lie superalgebra cohomology
`FirstLieSuperCohomology K 1` is canonically linearly isomorphic to `K`. -/
noncomputable def firstLieSuperCohomologyOneLinearEquiv (K : Type*) [Field K] [CharZero K] :
    FirstLieSuperCohomology K 1 ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (firstLieSuperCohomologyOneFromBase K)
    ⟨firstLieSuperCohomologyOneFromBase_injective K,
      firstLieSuperCohomologyOneFromBase_surjective K⟩).symm

/-- Inverse evaluation of `firstLieSuperCohomologyOneLinearEquiv K`. -/
@[simp, grind =] theorem firstLieSuperCohomologyOneLinearEquiv_symm_apply (K : Type*)
    [Field K] [CharZero K] (c : K) :
    (firstLieSuperCohomologyOneLinearEquiv K).symm c =
      Submodule.Quotient.mk ⟨c • outerOddSuperderiv K,
        (LieSuperalgebra.lieSuperderivationSubmodule (grading K) 1).smul_mem c
          isLieSuperderivation_one_outerOddSuperderiv⟩ := by
  have h : (firstLieSuperCohomologyOneLinearEquiv K)
      (firstLieSuperCohomologyOneFromBase K c) = c :=
    (LinearEquiv.ofBijective (firstLieSuperCohomologyOneFromBase K)
      ⟨firstLieSuperCohomologyOneFromBase_injective K,
        firstLieSuperCohomologyOneFromBase_surjective K⟩).symm_apply_apply c
  exact (LinearEquiv.symm_apply_eq (firstLieSuperCohomologyOneLinearEquiv K)).mpr h.symm

/-- Forward evaluation of `firstLieSuperCohomologyOneLinearEquiv K` on the class of
`c • outerOddSuperderiv K`. -/
@[simp, grind =] theorem firstLieSuperCohomologyOneLinearEquiv_apply_mk (K : Type*)
    [Field K] [CharZero K] (c : K) :
    firstLieSuperCohomologyOneLinearEquiv K
      (Submodule.Quotient.mk ⟨c • outerOddSuperderiv K,
        (LieSuperalgebra.lieSuperderivationSubmodule (grading K) 1).smul_mem c
          isLieSuperderivation_one_outerOddSuperderiv⟩) = c := by
  rw [← firstLieSuperCohomologyOneLinearEquiv_symm_apply]
  exact (firstLieSuperCohomologyOneLinearEquiv K).apply_symm_apply c

/-- Over any characteristic-zero field `K`, `FirstLieSuperCohomology K 0` is nontrivial. -/
theorem firstLieSuperCohomology_zero_nontrivial (K : Type*) [Field K] [CharZero K] :
    Nontrivial (FirstLieSuperCohomology K 0) :=
  (firstLieSuperCohomologyZeroLinearEquiv K).symm.injective.nontrivial

/-- Over any characteristic-zero field `K`, `FirstLieSuperCohomology K 1` is nontrivial. -/
theorem firstLieSuperCohomology_one_nontrivial (K : Type*) [Field K] [CharZero K] :
    Nontrivial (FirstLieSuperCohomology K 1) :=
  (firstLieSuperCohomologyOneLinearEquiv K).symm.injective.nontrivial

/-- Explicit refutation over `ℂ` of the claim (`main.tex:350, 398, 563`) that `H^1(W, W) = 0`:
neither the even piece `FirstLieSuperCohomology ℂ 0` nor the odd piece
`FirstLieSuperCohomology ℂ 1` is subsingleton. -/
theorem not_firstLieSuperCohomology_trivial_complex :
    ¬ Subsingleton (FirstLieSuperCohomology ℂ 0) ∧
      ¬ Subsingleton (FirstLieSuperCohomology ℂ 1) :=
  ⟨not_subsingleton_iff_nontrivial.mpr (firstLieSuperCohomology_zero_nontrivial ℂ),
    not_subsingleton_iff_nontrivial.mpr (firstLieSuperCohomology_one_nontrivial ℂ)⟩

end FirstCohomology

section NonInvertibility

private lemma lie_eq_zero_of_mem_one {R : Type*} [CommRing R] {x y : ModifiedWitt R}
    (hx : x ∈ grading R 1) (hy : y ∈ grading R 1) : ⁅x, y⁆ = 0 := by
  rw [eq_sum x, eq_sum y, mem_grading_one_iff.mp hx, mem_grading_one_iff.mp hy]
  simp [Finsupp.sum, sum_lie, lie_sum, smul_lie, lie_smul]

private lemma outerEvenDeriv_of_mem_zero {R : Type*} [CommRing R] {x : ModifiedWitt R}
    (hx : x ∈ grading R 0) : outerEvenDeriv R x = 0 := by
  rw [eq_sum x, mem_grading_zero_iff.mp hx]
  simp [Finsupp.sum]

/-- Over any characteristic-zero field `K`, no weight-zero Rota--Baxter operator on `ModifiedWitt K`
is bijective (whether homogeneous or not). -/
theorem isWeightZeroRotaBaxter_not_bijective {K : Type*} [Field K] [CharZero K]
    {P : ModifiedWitt K →ₗ[K] ModifiedWitt K} (hP : IsWeightZeroRotaBaxter P) :
    ¬ Function.Bijective P := by
  intro hbij
  let e : ModifiedWitt K ≃ₗ[K] ModifiedWitt K := LinearEquiv.ofBijective P hbij
  let D : ModifiedWitt K →ₗ[K] ModifiedWitt K := e.symm.toLinearMap
  have hPD : ∀ u : ModifiedWitt K, P (D u) = u := fun u ↦ e.apply_symm_apply u
  have hDP : ∀ u : ModifiedWitt K, D (P u) = u := fun u ↦ e.symm_apply_apply u
  have hD_deriv : IsWittDerivation D := by
    rw [isWittDerivation_iff]
    intro u v
    calc
      D ⁅u, v⁆ = D ⁅P (D u), P (D v)⁆ := by rw [hPD u, hPD v]
      _ = D (P (⁅P (D u), D v⁆ + ⁅D u, P (D v)⁆)) := by rw [hP.map_bracket]
      _ = ⁅P (D u), D v⁆ + ⁅D u, P (D v)⁆ := hDP _
      _ = ⁅u, D v⁆ + ⁅D u, v⁆ := by rw [hPD u, hPD v]
      _ = ⁅D u, v⁆ + ⁅u, D v⁆ := add_comm _ _
  obtain ⟨⟨a, c⟩, hDeq, _⟩ := (isWittDerivation_iff_existsUnique D).mp hD_deriv
  let a₀ : ModifiedWitt K := Superalgebra.proj (grading K) 0 a
  let a₁ : ModifiedWitt K := Superalgebra.proj (grading K) 1 a
  have ha₀ : a₀ ∈ grading K 0 := Superalgebra.proj_mem (grading K) 0 a
  have ha₁ : a₁ ∈ grading K 1 := Superalgebra.proj_mem (grading K) 1 a
  have hsurj : ∀ y ∈ grading K 0, ∃ x ∈ grading K 0, ⁅a₀, x⁆ = y := by
    intro y hy
    obtain ⟨z, hz⟩ := e.symm.surjective y
    let x : ModifiedWitt K := Superalgebra.proj (grading K) 0 z
    let z₁ : ModifiedWitt K := Superalgebra.proj (grading K) 1 z
    have hx : x ∈ grading K 0 := Superalgebra.proj_mem (grading K) 0 z
    have hz₁ : z₁ ∈ grading K 1 := Superalgebra.proj_mem (grading K) 1 z
    refine ⟨x, hx, ?_⟩
    have hDz : D z = y := hz
    rw [hDeq, LinearMap.add_apply, LinearMap.smul_apply, adMap_apply,
      ← Superalgebra.proj_zero_add_proj_one (grading K) a,
      ← Superalgebra.proj_zero_add_proj_one (grading K) z] at hDz
    change ⁅a₀ + a₁, x + z₁⁆ + c • outerEvenDeriv K (x + z₁) = y at hDz
    rw [add_lie, lie_add, lie_add, lie_eq_zero_of_mem_one ha₁ hz₁, add_zero, map_add,
      outerEvenDeriv_of_mem_zero hx, zero_add] at hDz
    have hproj := congrArg (Superalgebra.proj (grading K) 0) hDz
    have h00 : ⁅a₀, x⁆ ∈ grading K 0 := by
      simpa only [← lieSuperalgebra_bracket_eq, zero_add] using
        LieSuperalgebra.bracket_mem_grading ha₀ hx
    have h01 : ⁅a₀, z₁⁆ ∈ grading K 1 := by
      simpa only [← lieSuperalgebra_bracket_eq, zero_add] using
        LieSuperalgebra.bracket_mem_grading ha₀ hz₁
    have h10 : ⁅a₁, x⁆ ∈ grading K 1 := by
      simpa only [← lieSuperalgebra_bracket_eq, add_zero] using
        LieSuperalgebra.bracket_mem_grading ha₁ hx
    have hDz₁ : c • outerEvenDeriv K z₁ ∈ grading K 1 :=
      Submodule.smul_mem _ _
        (by simpa only [add_zero] using isHomogeneous_outerEvenDeriv.map_mem hz₁)
    rw [map_add, map_add, map_add, Superalgebra.proj_of_mem_same (grading K) h00,
      Superalgebra.proj_of_mem_ne (grading K) h01 (by decide),
      Superalgebra.proj_of_mem_ne (grading K) h10 (by decide),
      Superalgebra.proj_of_mem_ne (grading K) hDz₁ (by decide),
      Superalgebra.proj_of_mem_same (grading K) hy,
      add_zero, add_zero, add_zero] at hproj
    exact hproj
  exact ad_even_not_surjective ha₀ hsurj

/-- Specialization over `ℂ`: no weight-zero Rota--Baxter operator on `ModifiedWitt ℂ` is
invertible. -/
theorem prop_non_invertible_complex {P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ}
    (hP : IsWeightZeroRotaBaxter P) : ¬ Function.Bijective P :=
  isWeightZeroRotaBaxter_not_bijective hP

end NonInvertibility

end ModifiedWitt

end Papers.arxiv_2512_04294
