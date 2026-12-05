module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294, https://arxiv.org/abs/2512.04294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04294.InvariantForms

/-!
# Derivations, Superderivations, and Outer Refutations on Modified Witt Algebras

Outer derivations and $\mathbb{Z}/2\mathbb{Z}$-graded Lie superderivations on `ModifiedWitt`,
adjoint derivations `adMap`, closure properties, non-innerness proofs, and explicit
universal-negation refutations of the claim (`\label{prop:derivations}`, `main.tex:377-379`) that
every derivation is inner of the form $\mathrm{ad}_a$ with $a \in W_{\bar{0}}$:

- `outerEvenDeriv R` sends `L_m ↦ 0` and `G_n ↦ G_n`, giving a non-inner even derivation and
  Lie superderivation (`not_inner_outerEvenDeriv`, `not_prop_derivations`,
  `not_prop_derivations_lieDerivation`).
- `adMap (G ℂ 0)` is a nonzero ordinary Witt derivation that cannot be written as `adMap a` for any
  even element `a ∈ grading ℂ 0` (`not_exists_even_adMap_eq_adMap_G`).
- `outerOddSuperderiv R` sends `L_m ↦ 0` and `G_n ↦ L_{n+1}`, giving a non-inner odd Lie
  superderivation (`not_inner_outerOddSuperderiv`).
- Complete classification theorems (`isWittDerivation_iff_existsUnique`,
  `isEvenWittDerivation_iff_existsUnique`, `isLieSuperderivation_zero_iff_existsUnique`, and
  `isLieSuperderivation_one_iff_existsUnique`) are proved in
  `Papers.arxiv_2512_04294.DerivationClassification`.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.adMap`,
  `Papers.arxiv_2512_04294.ModifiedWitt.outerEvenDeriv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.outerOddSuperderiv`: adjoint map and canonical outer
  even/odd derivations and superderivations.
- `Papers.arxiv_2512_04294.ModifiedWitt.isWittDerivation_ad`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLieSuperderivation_ad`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWittDerivation_outerEvenDeriv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLieSuperderivation_zero_outerEvenDeriv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLieSuperderivation_one_outerOddSuperderiv`: derivation
  and graded superderivation properties.
- `Papers.arxiv_2512_04294.ModifiedWitt.not_inner_outerEvenDeriv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_exists_even_adMap_eq_adMap_G`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_inner_outerOddSuperderiv`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_prop_derivations`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_prop_derivations_lieDerivation`: non-innerness and
  explicit universal-negation refutations of `\label{prop:derivations}` (`main.tex:377-379`).
- `Papers.arxiv_2512_04294.ModifiedWitt.int_cast_ne_zero_of_ne_zero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.eq_zero_of_int_mul_eq_zero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.finset_sum_evenPart`,
  `Papers.arxiv_2512_04294.ModifiedWitt.finset_sum_oddPart`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lie_G_evenPart_oddPart`,
  `Papers.arxiv_2512_04294.ModifiedWitt.eq_zero_of_lie_L_eq_zero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lie_L_zero_evenPart_oddPart`: shared characteristic-zero
  and component-extraction helper theorems reused in `DerivationClassification`.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{prop:derivations}`, `main.tex:377-379`): `adMap`, `outerEvenDeriv`,
    `outerOddSuperderiv`, `not_inner_outerEvenDeriv`, `not_exists_even_adMap_eq_adMap_G`,
    `not_inner_outerOddSuperderiv`, `not_prop_derivations`, `not_prop_derivations_lieDerivation`.

## Formalization Notes

- In `\label{prop:derivations}` (`main.tex:377-379`), the source states that every derivation of $W$
  is inner of the form $\mathrm{ad}_a$ with $a \in W_{\bar{0}}$ (claiming $H^1(W, W) = 0$);
  `outerEvenDeriv` is a non-inner even derivation (`not_inner_outerEvenDeriv`), odd elements of
  $W_{\bar{1}}$ generate odd derivations via `adMap` (`not_exists_even_adMap_eq_adMap_G`), and
  `outerOddSuperderiv` is a non-inner odd Lie superderivation (`not_inner_outerOddSuperderiv`), with
  explicit universal-negation refutations `not_prop_derivations` and
  `not_prop_derivations_lieDerivation`.
-/

@[expose] public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section DerivationsAndSuperderivations

/-- Over a characteristic-zero field `K`, the cast of a nonzero integer is nonzero. -/
theorem int_cast_ne_zero_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {z : ℤ} (hz : z ≠ 0) : (z : K) ≠ 0 :=
  Int.cast_ne_zero.mpr hz

/-- Over a characteristic-zero field `K`, if `(z : K) * c = 0` with `z ≠ 0`, then `c = 0`. -/
theorem eq_zero_of_int_mul_eq_zero {K : Type*} [Field K] [CharZero K]
    {z : ℤ} (hz : z ≠ 0) {c : K} (h : (z : K) * c = 0) : c = 0 :=
  (mul_eq_zero.mp h).resolve_left (int_cast_ne_zero_of_ne_zero hz)

private def evenPartAddHom (R : Type*) [AddCommMonoid R] : ModifiedWitt R →+ (ℤ →₀ R) where
  toFun := evenPart
  map_zero' := rfl
  map_add' _ _ := rfl

private def oddPartAddHom (R : Type*) [AddCommMonoid R] : ModifiedWitt R →+ (ℤ →₀ R) where
  toFun := oddPart
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `evenPart` commutes with finite sums. -/
theorem finset_sum_evenPart {R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → ModifiedWitt R) (k : ℤ) :
    (∑ i ∈ s, f i).evenPart k = ∑ i ∈ s, (f i).evenPart k := by
  change ((evenPartAddHom R) (∑ i ∈ s, f i)) k = ∑ i ∈ s, (evenPartAddHom R (f i)) k
  rw [map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  rfl

/-- Evaluation of `oddPart` commutes with finite sums. -/
theorem finset_sum_oddPart {R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → ModifiedWitt R) (k : ℤ) :
    (∑ i ∈ s, f i).oddPart k = ∑ i ∈ s, (f i).oddPart k := by
  change ((oddPartAddHom R) (∑ i ∈ s, f i)) k = ∑ i ∈ s, (oddPartAddHom R (f i)) k
  rw [map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  rfl

/-- The adjoint linear endomorphism `x ↦ ⁅a, x⁆` on `ModifiedWitt R`. -/
noncomputable def adMap {R : Type*} [CommRing R] (a : ModifiedWitt R) :
    ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  LieAlgebra.ad R (ModifiedWitt R) a

/-- Definitional unfolding of `adMap a`. -/
theorem adMap_def {R : Type*} [CommRing R] (a : ModifiedWitt R) :
    adMap a = LieAlgebra.ad R (ModifiedWitt R) a := rfl

/-- Evaluation of `adMap a` on `x` yields `⁅a, x⁆`. -/
@[simp, grind =] theorem adMap_apply {R : Type*} [CommRing R] (a x : ModifiedWitt R) :
    adMap a x = ⁅a, x⁆ := rfl

/-- `adMap 0` is the zero linear map. -/
@[simp, grind =] theorem adMap_zero {R : Type*} [CommRing R] :
    adMap (0 : ModifiedWitt R) = 0 := by
  ext x <;> simp

/-- `adMap` is additive in the adjoint element. -/
@[simp, grind =] theorem adMap_add {R : Type*} [CommRing R] (a b : ModifiedWitt R) :
    adMap (a + b) = adMap a + adMap b := by
  ext x <;> simp [add_lie]

/-- `adMap` commutes with negation in the adjoint element. -/
@[simp, grind =] theorem adMap_neg {R : Type*} [CommRing R] (a : ModifiedWitt R) :
    adMap (-a) = -adMap a := by
  ext x <;> simp

/-- `adMap` commutes with subtraction in the adjoint element. -/
@[simp, grind =] theorem adMap_sub {R : Type*} [CommRing R] (a b : ModifiedWitt R) :
    adMap (a - b) = adMap a - adMap b := by
  ext x <;> simp [sub_lie]

/-- `adMap` is `R`-linear in the adjoint element. -/
@[simp, grind =] theorem adMap_smul {R : Type*} [CommRing R] (r : R) (a : ModifiedWitt R) :
    adMap (r • a) = r • adMap a := by
  ext x <;> simp [smul_lie]

/-- Canonical non-inner even derivation `D₀` of `ModifiedWitt R` defined by `D₀(L_m) = 0` and
`D₀(G_n) = G_n`. -/
noncomputable def outerEvenDeriv (R : Type*) [CommRing R] :
    ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  liftLG (fun _ ↦ 0) (G R)

/-- Definitional unfolding of `outerEvenDeriv R`. -/
theorem outerEvenDeriv_def (R : Type*) [CommRing R] :
    outerEvenDeriv R = liftLG (fun _ ↦ 0) (G R) := rfl

/-- Action of `outerEvenDeriv R` on the even generator `L R m`. -/
@[simp, grind =] theorem outerEvenDeriv_L {R : Type*} [CommRing R] (m : ℤ) :
    outerEvenDeriv R (L R m) = 0 := by
  simp [outerEvenDeriv_def]

/-- Action of `outerEvenDeriv R` on the odd generator `G R n`. -/
@[simp, grind =] theorem outerEvenDeriv_G {R : Type*} [CommRing R] (n : ℤ) :
    outerEvenDeriv R (G R n) = G R n := by
  simp [outerEvenDeriv_def]

/-- `outerEvenDeriv R` is homogeneous of even parity `0`. -/
theorem isHomogeneous_outerEvenDeriv {R : Type*} [CommRing R] :
    TauCeti.LinearMap.IsHomogeneous (outerEvenDeriv R) (grading R) (grading R) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · have hx1 : x.oddPart = 0 := mem_grading_zero_iff.mp hx
    rw [zero_add, eq_sum x, hx1, Finsupp.sum_zero_index, add_zero, Finsupp.sum, map_sum]
    simp only [map_smul, outerEvenDeriv_L, smul_zero, Finset.sum_const_zero]
    exact zero_mem _
  · have hx0 : x.evenPart = 0 := mem_grading_one_iff.mp hx
    rw [add_zero, eq_sum x, hx0, Finsupp.sum_zero_index, zero_add, Finsupp.sum, map_sum]
    refine sum_mem fun n _ ↦ ?_
    rw [map_smul, outerEvenDeriv_G]
    exact Submodule.smul_mem _ _ (G_mem_one n)

/-- Canonical non-inner odd Lie superderivation `D₁` of `ModifiedWitt R` defined by `D₁(L_m) = 0`
and `D₁(G_n) = L_{n + 1}`. -/
noncomputable def outerOddSuperderiv (R : Type*) [CommRing R] :
    ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  liftLG (fun _ ↦ 0) (fun n ↦ L R (n + 1))

/-- Definitional unfolding of `outerOddSuperderiv R`. -/
theorem outerOddSuperderiv_def (R : Type*) [CommRing R] :
    outerOddSuperderiv R = liftLG (fun _ ↦ 0) (fun n ↦ L R (n + 1)) := rfl

/-- Action of `outerOddSuperderiv R` on the even generator `L R m`. -/
@[simp, grind =] theorem outerOddSuperderiv_L {R : Type*} [CommRing R] (m : ℤ) :
    outerOddSuperderiv R (L R m) = 0 := by
  simp [outerOddSuperderiv_def]

/-- Action of `outerOddSuperderiv R` on the odd generator `G R n`. -/
@[simp, grind =] theorem outerOddSuperderiv_G {R : Type*} [CommRing R] (n : ℤ) :
    outerOddSuperderiv R (G R n) = L R (n + 1) := by
  simp [outerOddSuperderiv_def]

/-- `outerOddSuperderiv R` is homogeneous of odd parity `1`. -/
theorem isHomogeneous_outerOddSuperderiv {R : Type*} [CommRing R] :
    TauCeti.LinearMap.IsHomogeneous (outerOddSuperderiv R) (grading R) (grading R) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · have hx1 : x.oddPart = 0 := mem_grading_zero_iff.mp hx
    rw [zero_add, eq_sum x, hx1, Finsupp.sum_zero_index, add_zero, Finsupp.sum, map_sum]
    simp only [map_smul, outerOddSuperderiv_L, smul_zero, Finset.sum_const_zero]
    exact zero_mem _
  · have hx0 : x.evenPart = 0 := mem_grading_one_iff.mp hx
    rw [show (1 : ZMod 2) + 1 = 0 by decide, eq_sum x, hx0, Finsupp.sum_zero_index, zero_add,
      Finsupp.sum, map_sum]
    refine sum_mem fun n _ ↦ ?_
    rw [map_smul, outerOddSuperderiv_G]
    exact Submodule.smul_mem _ _ (L_mem_zero (n + 1))

/-- The sum of two Witt derivations is a Witt derivation. -/
theorem isWittDerivation_add {R : Type*} [CommRing R]
    {D₁ D₂ : ModifiedWitt R →ₗ[R] ModifiedWitt R}
    (h₁ : IsWittDerivation D₁) (h₂ : IsWittDerivation D₂) :
    IsWittDerivation (D₁ + D₂) := by
  rw [isWittDerivation_iff]
  intro x y
  simp only [LinearMap.add_apply, h₁.map_bracket, h₂.map_bracket, add_lie, lie_add]
  abel

/-- The difference of two Witt derivations is a Witt derivation. -/
theorem isWittDerivation_sub {R : Type*} [CommRing R]
    {D₁ D₂ : ModifiedWitt R →ₗ[R] ModifiedWitt R}
    (h₁ : IsWittDerivation D₁) (h₂ : IsWittDerivation D₂) :
    IsWittDerivation (D₁ - D₂) := by
  rw [isWittDerivation_iff]
  intro x y
  simp only [LinearMap.sub_apply, h₁.map_bracket, h₂.map_bracket, sub_lie, lie_sub]
  abel

/-- Any `R`-scalar multiple of a Witt derivation is a Witt derivation. -/
theorem isWittDerivation_smul {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} (r : R) (h : IsWittDerivation D) :
    IsWittDerivation (r • D) := by
  rw [isWittDerivation_iff]
  intro x y
  simp only [LinearMap.smul_apply, h.map_bracket, smul_lie, lie_smul, smul_add]

/-- Every inner endomorphism `adMap a` is a Witt derivation. -/
theorem isWittDerivation_ad {R : Type*} [CommRing R] (a : ModifiedWitt R) :
    IsWittDerivation (adMap a) := by
  rw [isWittDerivation_iff]
  intro x y
  rw [adMap_apply, adMap_apply, adMap_apply, leibniz_lie]

/-- Every inner endomorphism `adMap a` for homogeneous `a ∈ grading R d` is a parity-`d`
Lie superderivation of `(ModifiedWitt R, grading R)`. -/
theorem isLieSuperderivation_ad {R : Type*} [CommRing R] {d : ZMod 2} {a : ModifiedWitt R}
    (ha : a ∈ grading R d) :
    LieSuperalgebra.IsLieSuperderivation (grading R) d (adMap a) := by
  have hbr : LieSuperalgebra.bracket (grading R) a = adMap a :=
    LinearMap.ext fun x ↦ by simp [adMap_apply]
  rw [← hbr]
  exact LieSuperalgebra.isLieSuperderivation_bracket (grading R) ha

/-- `outerEvenDeriv R` is a Witt derivation. -/
theorem isWittDerivation_outerEvenDeriv {R : Type*} [CommRing R] :
    IsWittDerivation (outerEvenDeriv R) := by
  rw [isWittDerivation_iff_LG]
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩ <;> simp

/-- Even and odd components of `⁅a, L R m⁆` at degree `k + m`. -/
theorem lie_G_evenPart_oddPart {R : Type*} [CommRing R]
    (a : ModifiedWitt R) (m k : ℤ) :
    ⁅a, L R m⁆.evenPart (k + m) = a.evenPart k * ((k - m : ℤ) : R) ∧
      ⁅a, L R m⁆.oddPart (k + m) = a.oddPart k * ((k - m + 1 : ℤ) : R) := by
  constructor
  · conv_lhs => rw [eq_sum a]
    simp only [Finsupp.sum, add_lie, sum_lie, smul_lie, lie_L_L, lie_G_L, add_evenPart,
      Finsupp.coe_add, Pi.add_apply, finset_sum_evenPart, smul_evenPart, L_evenPart, G_evenPart,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro i _ hik
      rw [Finsupp.single_apply, ite_eq_right (fun h : i + m = k + m ↦ hik (by omega)),
        mul_zero, mul_zero]
    · intro hk
      simp [Finsupp.notMem_support_iff.mp hk]
  · conv_lhs => rw [eq_sum a]
    simp only [Finsupp.sum, add_lie, sum_lie, smul_lie, lie_L_L, lie_G_L, add_oddPart,
      Finsupp.coe_add, Pi.add_apply, finset_sum_oddPart, smul_oddPart, L_oddPart, G_oddPart,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro i _ hik
      rw [Finsupp.single_apply, ite_eq_right (fun h : i + m = k + m ↦ hik (by omega)),
        mul_zero, mul_zero]
    · intro hk
      simp [Finsupp.notMem_support_iff.mp hk]

/-- An element `a : ModifiedWitt R` satisfying `⁅a, L R m⁆ = 0` for all `m : ℤ` is zero. -/
theorem eq_zero_of_lie_L_eq_zero {R : Type*} [CommRing R] {a : ModifiedWitt R}
    (ha : ∀ m : ℤ, ⁅a, L R m⁆ = 0) : a = 0 := by
  ext k
  · have h := (lie_G_evenPart_oddPart a (k - 1) k).1
    rw [ha (k - 1), zero_evenPart, Finsupp.coe_zero, Pi.zero_apply] at h
    simpa using h.symm
  · have h := (lie_G_evenPart_oddPart a k k).2
    rw [ha k, zero_oddPart, Finsupp.coe_zero, Pi.zero_apply] at h
    simpa using h.symm

/-- Over any nontrivial commutative ring `R`, `outerEvenDeriv R` is not inner. -/
theorem not_inner_outerEvenDeriv_of_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∃ a : ModifiedWitt R, outerEvenDeriv R = adMap a := by
  rintro ⟨a, ha⟩
  have hL : ∀ m : ℤ, ⁅a, L R m⁆ = 0 := fun m ↦ by
    have hm := LinearMap.congr_fun ha (L R m)
    simpa [outerEvenDeriv_L, adMap_apply] using hm.symm
  have ha0 : a = 0 := eq_zero_of_lie_L_eq_zero hL
  have hG0 := LinearMap.congr_fun ha (G R 0)
  rw [ha0, adMap_zero, LinearMap.zero_apply, outerEvenDeriv_G] at hG0
  exact G_ne_zero 0 hG0

/-- Over `ℂ`, `outerEvenDeriv ℂ` is not an inner derivation. -/
theorem not_inner_outerEvenDeriv :
    ¬ ∃ a : ModifiedWitt ℂ, outerEvenDeriv ℂ = adMap a :=
  not_inner_outerEvenDeriv_of_nontrivial

/-- Explicit universal-negation refutation of `\label{prop:derivations}` (`main.tex:377-379`)
over `ℂ`: not every Witt derivation of `ModifiedWitt ℂ` is inner of the form `adMap a` with
`a ∈ grading ℂ 0` (witnessed by `outerEvenDeriv ℂ`). -/
theorem not_prop_derivations :
    ¬ ∀ D : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ,
        IsWittDerivation D → ∃ a ∈ grading ℂ 0, D = adMap a := by
  intro h
  obtain ⟨a, _, ha⟩ := h (outerEvenDeriv ℂ) isWittDerivation_outerEvenDeriv
  exact not_inner_outerEvenDeriv ⟨a, ha⟩

/-- Explicit universal-negation refutation of `\label{prop:derivations}` (`main.tex:377-379`)
over `ℂ` for Mathlib's `LieDerivation`: not every
`LieDerivation ℂ (ModifiedWitt ℂ) (ModifiedWitt ℂ)` is inner of the form `adMap a` with
`a ∈ grading ℂ 0`. -/
theorem not_prop_derivations_lieDerivation :
    ¬ ∀ D : LieDerivation ℂ (ModifiedWitt ℂ) (ModifiedWitt ℂ),
        ∃ a ∈ grading ℂ 0, D.toLinearMap = adMap a := by
  intro h
  obtain ⟨a, _, ha⟩ := h (isWittDerivation_outerEvenDeriv (R := ℂ)).toLieDerivation
  rw [IsWittDerivation.toLieDerivation_toLinearMap] at ha
  exact not_inner_outerEvenDeriv ⟨a, ha⟩

/-- Over `ℂ`, `adMap (G ℂ 0)` is a nonzero ordinary Witt derivation that cannot be represented
as `adMap a` for any even element `a ∈ grading ℂ 0`. -/
theorem not_exists_even_adMap_eq_adMap_G :
    IsWittDerivation (adMap (G ℂ 0)) ∧ adMap (G ℂ 0) ≠ 0 ∧
      ¬ ∃ a ∈ grading ℂ 0, adMap (G ℂ 0) = adMap a := by
  refine ⟨isWittDerivation_ad (G ℂ 0), fun h ↦ ?_, ?_⟩
  · have h0 := LinearMap.congr_fun h (L ℂ 0)
    rw [adMap_apply, lie_G_L, sub_zero, zero_add, zero_add, LinearMap.zero_apply,
      Int.cast_one, one_smul] at h0
    exact G_ne_zero 0 h0
  · rintro ⟨a, ha, had⟩
    have hL : ∀ m : ℤ, ⁅G ℂ 0 - a, L ℂ m⁆ = 0 := fun m ↦ by
      have hm := LinearMap.congr_fun had (L ℂ m)
      simpa only [adMap_apply, sub_lie, sub_eq_zero] using hm
    have heq : G ℂ 0 = a := sub_eq_zero.mp (eq_zero_of_lie_L_eq_zero hL)
    have h0 : G ℂ 0 = 0 :=
      Superalgebra.eq_zero_of_mem_of_mem_add_one (grading ℂ) (G_mem_one 0)
        (show G ℂ 0 ∈ grading ℂ (1 + 1) from by
          simpa only [show (1 : ZMod 2) + 1 = 0 by decide, heq] using ha)
    exact G_ne_zero 0 h0

/-- `outerEvenDeriv R` is an even (`0`-parity) Lie superderivation of `(ModifiedWitt R, grading R)`.
-/
theorem isLieSuperderivation_zero_outerEvenDeriv {R : Type*} [CommRing R] :
    LieSuperalgebra.IsLieSuperderivation (grading R) 0 (outerEvenDeriv R) := by
  rw [LieSuperalgebra.isLieSuperderivation_iff]
  refine ⟨isHomogeneous_outerEvenDeriv, fun i x _ y ↦ ?_⟩
  simp only [Superalgebra.koszulSign_zero_left, one_smul, lieSuperalgebra_bracket_eq]
  exact isWittDerivation_outerEvenDeriv.map_bracket x y

/-- `outerOddSuperderiv R` is an odd (`1`-parity) Lie superderivation of
`(ModifiedWitt R, grading R)`. -/
theorem isLieSuperderivation_one_outerOddSuperderiv {R : Type*} [CommRing R] :
    LieSuperalgebra.IsLieSuperderivation (grading R) 1 (outerOddSuperderiv R) := by
  rw [LieSuperalgebra.isLieSuperderivation_iff]
  refine ⟨isHomogeneous_outerOddSuperderiv, fun i x hx y ↦ ?_⟩
  simp only [lieSuperalgebra_bracket_eq]
  have hL : ∀ m n : ℤ,
      outerOddSuperderiv R ⁅L R m, L R n⁆ =
        ⁅outerOddSuperderiv R (L R m), L R n⁆ + ⁅L R m, outerOddSuperderiv R (L R n)⁆ := by
    intro m n; simp
  have hLG : ∀ m n : ℤ,
      outerOddSuperderiv R ⁅L R m, G R n⁆ =
        ⁅outerOddSuperderiv R (L R m), G R n⁆ + ⁅L R m, outerOddSuperderiv R (G R n)⁆ := by
    intro m n
    simp only [lie_L_G, map_smul, outerOddSuperderiv_G, outerOddSuperderiv_L, zero_lie,
      zero_add, lie_L_L]
    rw [show m + n + 1 = m + (n + 1) by omega, show m - n - 1 = m - (n + 1) by omega]
  have hGL : ∀ m n : ℤ,
      outerOddSuperderiv R ⁅G R m, L R n⁆ =
        ⁅outerOddSuperderiv R (G R m), L R n⁆ - ⁅G R m, outerOddSuperderiv R (L R n)⁆ := by
    intro m n
    simp only [lie_G_L, map_smul, outerOddSuperderiv_G, outerOddSuperderiv_L, lie_zero,
      sub_zero, lie_L_L]
    rw [show m + n + 1 = m + 1 + n by omega, show m - n + 1 = m + 1 - n by omega]
  have hGG : ∀ m n : ℤ,
      outerOddSuperderiv R ⁅G R m, G R n⁆ =
        ⁅outerOddSuperderiv R (G R m), G R n⁆ - ⁅G R m, outerOddSuperderiv R (G R n)⁆ := by
    intro m n
    simp only [lie_G_G, map_zero, outerOddSuperderiv_G, lie_L_G, lie_G_L]
    rw [show m + 1 + n = m + (n + 1) by omega,
      show ((m + 1 - n - 1 : ℤ) : R) = ((m - (n + 1) + 1 : ℤ) : R) by push_cast; ring,
      sub_self]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · simp only [Superalgebra.koszulSign_zero_right, one_smul]
    rw [eq_sum x, mem_grading_zero_iff.mp hx, Finsupp.sum_zero_index, add_zero, eq_sum y]
    simp only [Finsupp.sum, map_add, map_sum, map_smul, lie_add, lie_sum, sum_lie, smul_lie,
      lie_smul, hL, hLG, Finset.sum_add_distrib, smul_add]
    abel
  · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, ← sub_eq_add_neg,
      eq_sum x, mem_grading_one_iff.mp hx, Finsupp.sum_zero_index, zero_add, eq_sum y]
    simp only [Finsupp.sum, map_add, map_sum, map_smul, lie_add, lie_sum, sum_lie, smul_lie,
      lie_smul, hGL, hGG, Finset.sum_sub_distrib, smul_sub]
    abel

/-- Over any nontrivial commutative ring `R`, `outerOddSuperderiv R` is not inner. -/
theorem not_inner_outerOddSuperderiv_of_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∃ a : ModifiedWitt R, outerOddSuperderiv R = adMap a := by
  rintro ⟨a, ha⟩
  have hL : ∀ m : ℤ, ⁅a, L R m⁆ = 0 := fun m ↦ by
    have hm := LinearMap.congr_fun ha (L R m)
    simpa [outerOddSuperderiv_L, adMap_apply] using hm.symm
  have ha0 : a = 0 := eq_zero_of_lie_L_eq_zero hL
  have hG0 := LinearMap.congr_fun ha (G R 0)
  rw [ha0, adMap_zero, LinearMap.zero_apply, outerOddSuperderiv_G] at hG0
  exact L_ne_zero 1 hG0

/-- Over `ℂ`, `outerOddSuperderiv ℂ` is not inner. -/
theorem not_inner_outerOddSuperderiv :
    ¬ ∃ a : ModifiedWitt ℂ, outerOddSuperderiv ℂ = adMap a :=
  not_inner_outerOddSuperderiv_of_nontrivial

/-- Even and odd components of `⁅L R 0, x⁆` at degree `j`. -/
theorem lie_L_zero_evenPart_oddPart {R : Type*} [CommRing R]
    (x : ModifiedWitt R) (j : ℤ) :
    ⁅L R 0, x⁆.evenPart j = -((j : ℤ) : R) * x.evenPart j ∧
      ⁅L R 0, x⁆.oddPart j = -((j + 1 : ℤ) : R) * x.oddPart j := by
  constructor
  · conv_lhs => rw [eq_sum x]
    simp only [Finsupp.sum, lie_add, lie_sum, lie_smul, lie_L_L, lie_L_G, zero_add,
      add_evenPart, Finsupp.coe_add, Pi.add_apply, finset_sum_evenPart, smul_evenPart,
      L_evenPart, G_evenPart, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij
      rw [Finsupp.single_apply, ite_eq_right (fun h : i = j ↦ hij h), mul_zero, mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]
  · conv_lhs => rw [eq_sum x]
    simp only [Finsupp.sum, lie_add, lie_sum, lie_smul, lie_L_L, lie_L_G, zero_add,
      add_oddPart, Finsupp.coe_add, Pi.add_apply, finset_sum_oddPart, smul_oddPart,
      L_oddPart, G_oddPart, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp only [Finsupp.single_eq_same, zero_sub]
      push_cast; ring
    · intro i _ hij
      rw [Finsupp.single_apply, ite_eq_right (fun h : i = j ↦ hij h), mul_zero, mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]

end DerivationsAndSuperderivations

end ModifiedWitt

end Papers.arxiv_2512_04294
