module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2507_03769.BasicRepresentations
public import Papers.arxiv_2507_03769.CoadjointOrbits
public import Papers.arxiv_2507_03769.PolarizationSetup
public import Papers.arxiv_2507_03769.TwoDiagonalGroup
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace

/-!
# General Coadjoint-Orbit Representations and Product Character Formulas

For a finite field `Fq` and a nontrivial complex additive character `e : AddChar Fq ℂ`, this
module constructs the general coadjoint-orbit representations of
`TwoDiagonalGroup n Fq = TD_n(Fq)` in both coordinate-function form `orbitRep e Ω` on
`OrbitCosetSpace (orbitComposition Ω) Fq → ℂ` and indexed tensor-product form
`orbitPiTensorRep e Ω` on `⨂[ℂ] r, (BasicCosetSpace _ Fq → ℂ)`, proves their canonical equivariant
equivalence and compatibility with `basicOrbitRep` on basic orbits, computes their complex
dimensions, and establishes both the block-product and unified coordinate character formulas
under standard Lean axioms.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `orbitBlockOrbits`, `coe_orbitBlockOrbits_mkCoadjointOrbit`, `orbitYCoord_orbitBlockOrbits`,
  `orbitOddBasicInvariant_orbitBlockOrbits`
- `OrbitCosetSpace`, `orbitRep`, `orbitPiTensorRep`, `orbitPiTensorRepEquivOrbitRep`,
  `orbitComposition_of_isBasic`, `orbitRepEquivBasicOrbitRep`, `orbitRep_finrank`,
  `orbitRep_finrank_eq_pow_half_coadjointOrbitDim`, `orbitPiTensorRep_finrank`
- `orbitRep_character`, `orbitPiTensorRep_character`, `orbitOddFirstX`,
  `coadjointOrbitEquivYAndOddFirstX`, `blockOrbitAlphaCondition`, `orbitRep_character_elem`,
  `orbitRep_character_elem_symm`, `orbitRep_character_elem_zero`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 4.3, lines 1121–1125 & Section 5.4, lines 1817–1893, equation (11):
    `orbitBlockOrbits`, `orbitRep`, `orbitPiTensorRep`, `orbitPiTensorRepEquivOrbitRep`,
    `orbitRep_character`, `orbitOddFirstX`, `coadjointOrbitEquivYAndOddFirstX`,
    `blockOrbitAlphaCondition`, `orbitRep_character_elem`, `orbitRep_character_elem_symm`,
    `orbitRep_character_elem_zero`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2507_03769

/-! ### 1. Block Decomposition, `orbitRep`, and Indexed Tensor-Product Equivalence -/

section BlockDecompositionAndRep

private lemma not_mem_boundaries_iff_exists_blockBetaIndex {n : ℕ} (P : Composition n)
    (j : Fin (n - 1)) :
    (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ (compositionEquiv n P).boundaries ↔
      ∃ (r : Fin P.length) (j' : Fin (P.blocksFun r - 1)), blockBetaIndex P r j' = j := by
  have hmem_iff : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries ↔
      ∃ s : Fin (P.length + 1), P.sizeUpTo s.1 = j.1 + 1 := by
    simp [compositionEquiv, Composition.boundaries, Composition.boundary, Fin.ext_iff]
  rw [hmem_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hj : j.1 < n - 1 := j.2
    let k₀ : Fin n := ⟨j.1, by omega⟩
    obtain ⟨r, hle, hlt⟩ :
        ∃ r : Fin P.length, P.sizeUpTo r.1 ≤ j.1 ∧ j.1 < P.sizeUpTo (r.1 + 1) :=
      ⟨P.index k₀, P.sizeUpTo_index_le k₀,
        by simpa only [Fin.val_succ] using P.lt_sizeUpTo_index_succ k₀⟩
    have hne : P.sizeUpTo (r.1 + 1) ≠ j.1 + 1 := fun he ↦ hnot ⟨⟨r.1 + 1, by omega⟩, he⟩
    have hsucc : P.sizeUpTo (r.1 + 1) = P.sizeUpTo r.1 + P.blocksFun r := P.sizeUpTo_succ' r
    rw [hsucc] at hlt hne
    exact ⟨r, ⟨j.1 - P.sizeUpTo r.1, by omega⟩,
      Fin.ext (by rw [coe_blockBetaIndex]; dsimp; omega)⟩
  · rintro ⟨r, j', rfl⟩ ⟨s, hs⟩
    have hsucc : P.sizeUpTo (r.1 + 1) = P.sizeUpTo r.1 + P.blocksFun r := P.sizeUpTo_succ' r
    have hj' : j'.1 < P.blocksFun r - 1 := j'.2
    rw [coe_blockBetaIndex] at hs
    rcases le_or_gt s.1 r.1 with hsr | hrs
    · have := P.monotone_sizeUpTo hsr; omega
    · have := P.monotone_sizeUpTo (show r.1 + 1 ≤ s.1 by omega); omega

private lemma sum_blocksFun_div_two {n : ℕ} (P : Composition n) :
    (∑ r : Fin P.length, P.blocksFun r / 2) = orbitHalfDim P := by
  have hpart : ∀ r : Fin P.length,
      2 * (P.blocksFun r / 2) + (if Odd (P.blocksFun r) then 1 else 0) = P.blocksFun r :=
    fun r ↦ by
      rcases Nat.even_or_odd (P.blocksFun r) with ⟨d, hd⟩ | ⟨d, hd⟩
      · simp [hd, Nat.not_odd_iff_even.mpr ⟨d, rfl⟩]; omega
      · simp [hd, show Odd (2 * d + 1) from ⟨d, rfl⟩]; omega
  have hsum : (∑ r : Fin P.length,
      (2 * (P.blocksFun r / 2) + (if Odd (P.blocksFun r) then 1 else 0))) = n := by
    rw [Finset.sum_congr rfl fun r _ ↦ hpart r, P.sum_blocksFun]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hodd : (∑ r : Fin P.length, if Odd (P.blocksFun r) then 1 else 0) = oddPartCount P := by
    rw [oddPartCount_def, ← P.ofFn_blocksFun, List.countP_ofFn, ← Finset.card_filter]
    simp
  rw [hodd] at hsum
  have h2 := two_mul_orbitHalfDim P
  have hle := oddPartCount_le P
  omega

private lemma apply_blockBetaIndex_orbitComposition_ne_zero {n : ℕ} {K : Type*} [CommRing K]
    (Ω : CoadjointOrbit n K) (r : Fin (orbitComposition Ω).length)
    (j : Fin ((orbitComposition Ω).blocksFun r - 1)) :
    orbitYCoord Ω (blockBetaIndex (orbitComposition Ω) r j) ≠ 0 := by
  have h : ∀ {P : Composition n}, P = yZeroComposition (orbitYCoord Ω) →
      ∀ (r' : Fin P.length) (j' : Fin (P.blocksFun r' - 1)),
        orbitYCoord Ω (blockBetaIndex P r' j') ≠ 0 := by
    rintro _ rfl r' j'; exact apply_blockBetaIndex_ne_zero (orbitYCoord Ω) r' j'
  exact h (orbitComposition_def Ω) r j

/-- Tuple of basic coadjoint orbits on the blocks of `orbitComposition Ω` associated to a
coadjoint orbit `Ω : CoadjointOrbit n K`. -/
noncomputable def orbitBlockOrbits {n : ℕ} {K : Type*} [Field K] (Ω : CoadjointOrbit n K) :
    ∀ r : Fin (orbitComposition Ω).length,
      {Ω_r : CoadjointOrbit ((orbitComposition Ω).blocksFun r) K // IsBasicCoadjointOrbit Ω_r} :=
  fun r ↦
    let F := (mkCoadjointOrbit_surjective n K Ω).choose
    ⟨mkCoadjointOrbit (blockDualSlice (orbitComposition Ω) F r), by
      have hF : mkCoadjointOrbit F = Ω := (mkCoadjointOrbit_surjective n K Ω).choose_spec
      rw [isBasicCoadjointOrbit_iff, orbitYCoord_mkCoadjointOrbit]
      intro j
      rw [yCoord_blockDualSlice, ← orbitYCoord_mkCoadjointOrbit, hF]
      exact apply_blockBetaIndex_orbitComposition_ne_zero Ω r j⟩

/-- Unfolding identity for `orbitBlockOrbits`. -/
theorem orbitBlockOrbits_def {n : ℕ} {K : Type*} [Field K] (Ω : CoadjointOrbit n K)
    (r : Fin (orbitComposition Ω).length) :
    (orbitBlockOrbits Ω r).1 =
      mkCoadjointOrbit
        (blockDualSlice (orbitComposition Ω) (mkCoadjointOrbit_surjective n K Ω).choose r) := by
  rfl

/-- Every block component `(orbitBlockOrbits Ω r).1` is a basic coadjoint orbit. -/
theorem isBasicCoadjointOrbit_orbitBlockOrbits {n : ℕ} {K : Type*} [Field K]
    (Ω : CoadjointOrbit n K) (r : Fin (orbitComposition Ω).length) :
    IsBasicCoadjointOrbit (orbitBlockOrbits Ω r).1 :=
  (orbitBlockOrbits Ω r).2

/-- For any representative `F` with `mkCoadjointOrbit F = Ω`, `(orbitBlockOrbits Ω r).1` is the
coadjoint orbit of `blockDualSlice (orbitComposition Ω) F r`. -/
theorem coe_orbitBlockOrbits_of_mkCoadjointOrbit_eq {n : ℕ} {K : Type*} [Field K]
    {Ω : CoadjointOrbit n K} {F : TwoDiagonalDual n K} (hF : mkCoadjointOrbit F = Ω)
    (r : Fin (orbitComposition Ω).length) :
    (orbitBlockOrbits Ω r).1 = mkCoadjointOrbit (blockDualSlice (orbitComposition Ω) F r) := by
  let F₀ := (mkCoadjointOrbit_surjective n K Ω).choose
  have hF₀ : mkCoadjointOrbit F₀ = Ω := (mkCoadjointOrbit_surjective n K Ω).choose_spec
  rcases mkCoadjointOrbit_eq_iff.mp (hF₀.trans hF.symm) with ⟨g, rfl⟩
  have hbd : ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈
        (compositionEquiv n (orbitComposition Ω)).boundaries → yCoord F₀ j = 0 := fun j hj ↦ by
    rw [← orbitYCoord_mkCoadjointOrbit, hF₀]
    rw [orbitComposition_def] at hj
    exact (mem_boundaries_yZeroComposition_iff (orbitYCoord Ω) j).mp hj
  rw [orbitBlockOrbits_def, blockDualSlice_coadjointRep hbd, mkCoadjointOrbit_coadjointRep]

/-- Evaluating `orbitBlockOrbits` on `mkCoadjointOrbit F` slices `F` on each block. -/
theorem coe_orbitBlockOrbits_mkCoadjointOrbit {n : ℕ} {K : Type*} [Field K]
    (F : TwoDiagonalDual n K) (r : Fin (orbitComposition (mkCoadjointOrbit F)).length) :
    (orbitBlockOrbits (mkCoadjointOrbit F) r).1 =
      mkCoadjointOrbit (blockDualSlice (orbitComposition (mkCoadjointOrbit F)) F r) :=
  coe_orbitBlockOrbits_of_mkCoadjointOrbit_eq rfl r

/-- The `y`-coordinates of `(orbitBlockOrbits Ω r).1` are the `r`-th block slice of
`orbitYCoord Ω`. -/
@[simp, grind =] theorem orbitYCoord_orbitBlockOrbits {n : ℕ} {K : Type*} [Field K]
    (Ω : CoadjointOrbit n K) (r : Fin (orbitComposition Ω).length)
    (j : Fin ((orbitComposition Ω).blocksFun r - 1)) :
    orbitYCoord (orbitBlockOrbits Ω r).1 j =
      orbitYCoord Ω (blockBetaIndex (orbitComposition Ω) r j) := by
  rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩
  rw [coe_orbitBlockOrbits_mkCoadjointOrbit, orbitYCoord_mkCoadjointOrbit, yCoord_blockDualSlice,
    orbitYCoord_mkCoadjointOrbit]

/-- On any odd block `r` of `orbitComposition Ω`, `orbitOddBasicInvariant` of
`(orbitBlockOrbits Ω r).1` agrees with `blockOddInvariant (orbitComposition Ω) F r` for every
`F ∈ orbitCarrier Ω`. -/
theorem orbitOddBasicInvariant_orbitBlockOrbits {n : ℕ} {K : Type*} [Field K]
    {Ω : CoadjointOrbit n K} {F : TwoDiagonalDual n K} (hF : mkCoadjointOrbit F = Ω)
    {r : Fin (orbitComposition Ω).length} (hr : Odd ((orbitComposition Ω).blocksFun r)) :
    orbitOddBasicInvariant hr (orbitBlockOrbits Ω r).1 =
      blockOddInvariant (orbitComposition Ω) F r := by
  rw [coe_orbitBlockOrbits_of_mkCoadjointOrbit_eq hF r, orbitOddBasicInvariant_mkCoadjointOrbit,
    blockOddInvariant_def]
  congr 1
  · ext i; exact xCoord_blockDualSlice _ F r i
  · ext j; exact yCoord_blockDualSlice _ F r j

/-- Product coset space `∀ r : Fin P.length, BasicCosetSpace (P.blocksFun r) Fq` parametrizing the
tensor-`δ` basis of coadjoint-orbit representations attached to `P : Composition n`. -/
abbrev OrbitCosetSpace {n : ℕ} (P : Composition n) (Fq : Type*) : Type _ :=
  ∀ r : Fin P.length, BasicCosetSpace (P.blocksFun r) Fq

private theorem basicMasterWeight_one {m : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω_r : CoadjointOrbit m Fq) (t : BasicCosetSpace m Fq) :
    e (basicPolarizationPairing (basicCanonicalDual Ω_r) (basicMasterCocycle t 1)) = 1 := by
  have h := congrFun (DFunLike.congr_fun ((basicOrbitRep e Ω_r).map_one) (fun _ ↦ 1)) t
  rw [basicOrbitRep_apply, mul_one, one_apply_eq_self] at h
  exact h

private theorem basicMasterWeight_mul {m : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω_r : CoadjointOrbit m Fq) (g₁ g₂ : TwoDiagonalGroup m Fq) (t : BasicCosetSpace m Fq) :
    e (basicPolarizationPairing (basicCanonicalDual Ω_r) (basicMasterCocycle t (g₁ * g₂))) =
      e (basicPolarizationPairing (basicCanonicalDual Ω_r) (basicMasterCocycle t g₁)) *
        e (basicPolarizationPairing (basicCanonicalDual Ω_r)
          (basicMasterCocycle (basicMasterNextCoset t (alphaCoord g₁)) g₂)) := by
  have h := congrFun
    (DFunLike.congr_fun ((basicOrbitRep e Ω_r).map_mul g₁ g₂) (fun _ ↦ 1)) t
  rw [basicOrbitRep_apply, mul_one, mul_apply_eq_comp, basicOrbitRep_apply,
    basicOrbitRep_apply, mul_one] at h
  exact h

/-- General coadjoint-orbit representation `π_Ω` of `TwoDiagonalGroup n Fq` on
`OrbitCosetSpace (orbitComposition Ω) Fq → ℂ`, defined via `blockProjHom` and the product of the
basic Master Equation weights across the blocks of `orbitComposition Ω`. -/
noncomputable def orbitRep {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) :
    Representation ℂ (TwoDiagonalGroup n Fq) (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) where
  toFun g :=
    { toFun := fun f ts ↦
        (∏ r : Fin (orbitComposition Ω).length,
          e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
            (basicMasterCocycle (ts r) (blockProjHom (orbitComposition Ω) g r)))) *
          f (fun r ↦
            basicMasterNextCoset (ts r) (alphaCoord (blockProjHom (orbitComposition Ω) g r)))
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := LinearMap.ext fun f ↦ funext fun ts ↦ by
    have hw : (∏ r : Fin (orbitComposition Ω).length,
        e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
          (basicMasterCocycle (ts r) (blockProjHom (orbitComposition Ω) 1 r)))) = 1 := by
      refine Finset.prod_eq_one fun r _ ↦ ?_
      rw [map_one, Pi.one_apply, basicMasterWeight_one]
    have hnext : (fun r : Fin (orbitComposition Ω).length ↦
        basicMasterNextCoset (ts r)
          (alphaCoord (blockProjHom (orbitComposition Ω) 1 r))) = ts := by
      ext r s; simp
    change (∏ r : Fin (orbitComposition Ω).length, _) * f _ = f ts
    rw [hw, hnext, one_mul]
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ funext fun ts ↦ by
    let P := orbitComposition Ω
    have hw : (∏ r : Fin P.length,
        e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
          (basicMasterCocycle (ts r) (blockProjHom P (g₁ * g₂) r)))) =
        (∏ r : Fin P.length,
          e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
            (basicMasterCocycle (ts r) (blockProjHom P g₁ r)))) *
        (∏ r : Fin P.length,
          e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
            (basicMasterCocycle (basicMasterNextCoset (ts r) (alphaCoord (blockProjHom P g₁ r)))
              (blockProjHom P g₂ r)))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [map_mul, Pi.mul_apply, basicMasterWeight_mul]
    have hnext : (fun r : Fin P.length ↦
        basicMasterNextCoset (ts r) (alphaCoord (blockProjHom P (g₁ * g₂) r))) =
        (fun r : Fin P.length ↦
          basicMasterNextCoset (basicMasterNextCoset (ts r) (alphaCoord (blockProjHom P g₁ r)))
            (alphaCoord (blockProjHom P g₂ r))) := by
      ext r s; rw [map_mul, Pi.mul_apply]; simp [add_assoc]
    change (∏ r : Fin P.length, _) * f _ =
      (∏ r : Fin P.length, _) * ((∏ r : Fin P.length, _) * f _)
    rw [hw, hnext, mul_assoc]

/-- Pointwise evaluation formula for `orbitRep e Ω`. -/
@[simp, grind =] theorem orbitRep_apply {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) (g : TwoDiagonalGroup n Fq)
    (f : OrbitCosetSpace (orbitComposition Ω) Fq → ℂ)
    (ts : OrbitCosetSpace (orbitComposition Ω) Fq) :
    orbitRep e Ω g f ts =
      (∏ r : Fin (orbitComposition Ω).length,
        e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
          (basicMasterCocycle (ts r) (blockProjHom (orbitComposition Ω) g r)))) *
        f (fun r ↦
          basicMasterNextCoset (ts r) (alphaCoord (blockProjHom (orbitComposition Ω) g r))) := by
  rfl

/-- Literal indexed tensor-product representation `⨂_r π_{Ω_r}` of `TwoDiagonalGroup n Fq`, built
via `Representation.piTensorProduct` of the block basic representations pulled back along
`blockProjHom (orbitComposition Ω)`. -/
noncomputable def orbitPiTensorRep {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) :
    Representation ℂ (TwoDiagonalGroup n Fq)
      (⨂[ℂ] r : Fin (orbitComposition Ω).length,
        (BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq → ℂ)) :=
  Representation.piTensorProduct fun r ↦
    (basicOrbitRep e (orbitBlockOrbits Ω r).1).comp
      ((Pi.evalMonoidHom (fun s ↦ TwoDiagonalGroup ((orbitComposition Ω).blocksFun s) Fq) r).comp
        (blockProjHom (orbitComposition Ω)))

/-- Unfolding identity for `orbitPiTensorRep`. -/
theorem orbitPiTensorRep_def {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) :
    orbitPiTensorRep e Ω = Representation.piTensorProduct fun r ↦
      (basicOrbitRep e (orbitBlockOrbits Ω r).1).comp
        ((Pi.evalMonoidHom
          (fun s ↦ TwoDiagonalGroup ((orbitComposition Ω).blocksFun s) Fq) r).comp
          (blockProjHom (orbitComposition Ω))) := by
  rfl

/-- Action of `orbitPiTensorRep e Ω` on a pure tensor `PiTensorProduct.tprod ℂ fs`. -/
@[simp, grind =] theorem orbitPiTensorRep_apply_tprod {n : ℕ} {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) (Ω : CoadjointOrbit n Fq) (g : TwoDiagonalGroup n Fq)
    (fs : ∀ r : Fin (orbitComposition Ω).length,
      BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq → ℂ) :
    orbitPiTensorRep e Ω g (PiTensorProduct.tprod ℂ fs) =
      PiTensorProduct.tprod ℂ fun r ↦
        basicOrbitRep e (orbitBlockOrbits Ω r).1 (blockProjHom (orbitComposition Ω) g r) (fs r) :=
  Representation.piTensorProduct_apply_tprod _ g fs

/-- Canonical representation equivalence `(orbitPiTensorRep e Ω).Equiv (orbitRep e Ω)` sending a
pure tensor `PiTensorProduct.tprod ℂ fs` to the product function `fun ts ↦ ∏ r, fs r (ts r)`. -/
noncomputable def orbitPiTensorRepEquivOrbitRep {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (Ω : CoadjointOrbit n Fq) :
    (orbitPiTensorRep e Ω).Equiv (orbitRep e Ω) := by
  let P := orbitComposition Ω
  let b : ∀ r : Fin P.length, Module.Basis (BasicCosetSpace (P.blocksFun r) Fq) ℂ
      (BasicCosetSpace (P.blocksFun r) Fq → ℂ) :=
    fun r ↦ Pi.basisFun ℂ (BasicCosetSpace (P.blocksFun r) Fq)
  let B : Module.Basis (OrbitCosetSpace P Fq) ℂ
      (⨂[ℂ] r : Fin P.length, (BasicCosetSpace (P.blocksFun r) Fq → ℂ)) :=
    Basis.piTensorProduct b
  have htprod : ∀ (fs : ∀ r : Fin P.length, BasicCosetSpace (P.blocksFun r) Fq → ℂ)
      (ts : OrbitCosetSpace P Fq),
      B.equivFun (PiTensorProduct.tprod ℂ fs) ts = ∏ r : Fin P.length, fs r (ts r) := by
    intro fs ts
    let _ := Fintype.ofFinite Fq
    rw [Module.Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [b]
  refine Representation.Equiv.mk B.equivFun fun g ↦ PiTensorProduct.ext <| MultilinearMap.ext
    fun fs ↦ funext fun ts ↦ ?_
  change B.equivFun (orbitPiTensorRep e Ω g (PiTensorProduct.tprod ℂ fs)) ts =
    orbitRep e Ω g (B.equivFun (PiTensorProduct.tprod ℂ fs)) ts
  rw [orbitPiTensorRep_apply_tprod, htprod, orbitRep_apply, htprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ basicOrbitRep_apply e _ _ _ _

/-- `orbitPiTensorRepEquivOrbitRep` maps `PiTensorProduct.tprod ℂ fs` to
`fun ts ↦ ∏ r, fs r (ts r)`. -/
@[simp] theorem orbitPiTensorRepEquivOrbitRep_tprod {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (Ω : CoadjointOrbit n Fq)
    (fs : ∀ r : Fin (orbitComposition Ω).length,
      BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq → ℂ) :
    orbitPiTensorRepEquivOrbitRep e Ω (PiTensorProduct.tprod ℂ fs) =
      fun ts ↦ ∏ r : Fin (orbitComposition Ω).length, fs r (ts r) := by
  let _ := Fintype.ofFinite Fq
  ext ts
  change (Basis.piTensorProduct
    (fun r ↦ Pi.basisFun ℂ (BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq))).equivFun
      (PiTensorProduct.tprod ℂ fs) ts = _
  rw [Module.Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Pointwise evaluation of `orbitPiTensorRepEquivOrbitRep` on a pure tensor. -/
theorem orbitPiTensorRepEquivOrbitRep_tprod_apply {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (Ω : CoadjointOrbit n Fq)
    (fs : ∀ r : Fin (orbitComposition Ω).length,
      BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq → ℂ)
    (ts : OrbitCosetSpace (orbitComposition Ω) Fq) :
    orbitPiTensorRepEquivOrbitRep e Ω (PiTensorProduct.tprod ℂ fs) ts =
      ∏ r : Fin (orbitComposition Ω).length, fs r (ts r) :=
  congrFun (orbitPiTensorRepEquivOrbitRep_tprod e Ω fs) ts

/-- For `1 ≤ n`, any basic coadjoint orbit `Ω` has single-block composition
`Composition.single n hn`. -/
theorem orbitComposition_of_isBasic {n : ℕ} {K : Type*} [CommRing K] (hn : 1 ≤ n)
    {Ω : CoadjointOrbit n K} (hΩ : IsBasicCoadjointOrbit Ω) :
    orbitComposition Ω = Composition.single n hn := by
  rw [orbitComposition_def, yZeroComposition_eq_iff]
  intro j
  have hj_nz : orbitYCoord Ω j ≠ 0 := (isBasicCoadjointOrbit_iff Ω).mp hΩ j
  refine ⟨fun h0 ↦ absurd h0 hj_nz, fun hmem ↦ False.elim ?_⟩
  let P₀ := Composition.single n hn
  have hlen : P₀.length = 1 := by simp [P₀]
  let r₀ : Fin P₀.length := ⟨0, by omega⟩
  have hb0 : P₀.blocksFun r₀ = n := by
    have hs := P₀.sum_blocksFun
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ absurd (Fin.ext (by omega)) hr)
      (fun hm ↦ absurd (Finset.mem_univ r₀) hm)] at hs
    exact hs
  have hnot : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∉ (compositionEquiv n P₀).boundaries := by
    rw [not_mem_boundaries_iff_exists_blockBetaIndex]
    exact ⟨r₀, ⟨j.1, by rw [hb0]; exact j.2⟩, Fin.ext (by rw [coe_blockBetaIndex]; simp [r₀])⟩
  exact hnot hmem

private theorem coe_basicMasterCocycle {m : ℕ} {K : Type*} [CommRing K]
    (t : BasicCosetSpace m K) (g : TwoDiagonalGroup m K) :
    (basicMasterCocycle t g : TwoDiagonalGroup m K) =
      elem (basicMasterAlpha (alphaCoord g))
        (basicMasterBeta t (alphaCoord g) (betaCoord g)) := by
  have h1 := basicCosetSection_mul t g
  have h2 := basicCosetSection_mul_elem t (alphaCoord g) (betaCoord g)
  rw [elem_alphaCoord_betaCoord] at h2
  exact mul_right_cancel (h1.symm.trans h2)

private theorem xCoord_basicCanonicalDual_eq_of_single {m n : ℕ} {Fq : Type*} [Field Fq]
    (hmn : m = n) {Ω_m : CoadjointOrbit m Fq} {Ω_n : CoadjointOrbit n Fq}
    (hΩ_n : IsBasicCoadjointOrbit Ω_n)
    (hy : ∀ j : Fin (m - 1), orbitYCoord Ω_m j = orbitYCoord Ω_n ⟨j.1, by omega⟩)
    (hslice : mkCoadjointOrbit (dualElem (fun i : Fin m ↦ xCoord (basicCanonicalDual Ω_n)
        ⟨i.1, by omega⟩) (orbitYCoord Ω_m)) = Ω_m) (i : Fin m) :
    xCoord (basicCanonicalDual Ω_m) i = xCoord (basicCanonicalDual Ω_n) ⟨i.1, by omega⟩ := by
  subst hmn
  have hy_eq : orbitYCoord Ω_m = orbitYCoord Ω_n := funext hy
  have hdual : dualElem (fun k : Fin m ↦ xCoord (basicCanonicalDual Ω_n) k) (orbitYCoord Ω_m) =
      basicCanonicalDual Ω_n := by
    rw [hy_eq, ← yCoord_basicCanonicalDual Ω_n]
    exact dualElem_xCoord_yCoord (basicCanonicalDual Ω_n)
  rw [hdual, mkCoadjointOrbit_basicCanonicalDual hΩ_n] at hslice
  subst hslice; rfl

/-- Explicit representation equivalence `(orbitRep e Ω).Equiv (basicOrbitRep e Ω)` for every basic
coadjoint orbit `Ω` (`1 ≤ n`, so `orbitComposition Ω = Composition.single n hn`). -/
noncomputable def orbitRepEquivBasicOrbitRep {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (e : AddChar Fq ℂ) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω) :
    (orbitRep e Ω).Equiv (basicOrbitRep e Ω) := by
  have hP : orbitComposition Ω = Composition.single n hn := orbitComposition_of_isBasic hn hΩ
  have hlen : (orbitComposition Ω).length = 1 := by rw [hP]; rfl
  let r₀ : Fin (orbitComposition Ω).length := ⟨0, by omega⟩
  have hr_uniq : ∀ r : Fin (orbitComposition Ω).length, r = r₀ :=
    fun r ↦ Fin.ext (by have := r.2; omega)
  have hb : (orbitComposition Ω).blocksFun r₀ = n := by
    have hsum := (orbitComposition Ω).sum_blocksFun
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ absurd (hr_uniq r) hr)
      (fun hm ↦ absurd (Finset.mem_univ r₀) hm)] at hsum
    exact hsum
  have hsz : (orbitComposition Ω).sizeUpTo r₀.1 = 0 := (orbitComposition Ω).sizeUpTo_zero
  let cosetEqv : OrbitCosetSpace (orbitComposition Ω) Fq ≃ BasicCosetSpace n Fq :=
    { toFun := fun ts s ↦ ts r₀ ⟨s.1, by omega⟩
      invFun := fun t r s ↦ t ⟨s.1, by have := hr_uniq r; subst this; omega⟩
      left_inv := fun ts ↦ funext fun r ↦ funext fun _ ↦ by rcases hr_uniq r with rfl; rfl
      right_inv := fun _ ↦ funext fun _ ↦ rfl }
  refine Representation.Equiv.mk
    { toFun := fun f t ↦ f (cosetEqv.symm t)
      invFun := fun φ ts ↦ φ (cosetEqv ts)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun ts ↦ congrArg f (cosetEqv.symm_apply_apply ts)
      right_inv := fun φ ↦ funext fun t ↦ congrArg φ (cosetEqv.apply_symm_apply t) }
    fun g ↦ LinearMap.ext fun f ↦ funext fun t ↦ ?_
  change orbitRep e Ω g f (cosetEqv.symm t) =
    basicOrbitRep e Ω g (fun u ↦ f (cosetEqv.symm u)) t
  rw [orbitRep_apply, basicOrbitRep_apply, Finset.prod_eq_single r₀
    (fun r _ hr ↦ absurd (hr_uniq r) hr) (fun hm ↦ absurd (Finset.mem_univ r₀) hm)]
  have hemb : ∀ i : Fin ((orbitComposition Ω).blocksFun r₀),
      (orbitComposition Ω).embedding r₀ i = ⟨i.1, by omega⟩ :=
    fun i ↦ Fin.ext (by simp [hsz])
  have hbeta : ∀ j : Fin ((orbitComposition Ω).blocksFun r₀ - 1),
      blockBetaIndex (orbitComposition Ω) r₀ j = ⟨j.1, by omega⟩ :=
    fun j ↦ Fin.ext (by rw [coe_blockBetaIndex, hsz, zero_add])
  congr 1
  · congr 1
    have hslice : mkCoadjointOrbit
        (dualElem (fun i : Fin ((orbitComposition Ω).blocksFun r₀) ↦
          xCoord (basicCanonicalDual Ω) ⟨i.1, by omega⟩)
          (orbitYCoord (orbitBlockOrbits Ω r₀).1)) = (orbitBlockOrbits Ω r₀).1 := by
      have hc := coe_orbitBlockOrbits_of_mkCoadjointOrbit_eq
        (mkCoadjointOrbit_basicCanonicalDual hΩ) r₀
      rw [hc]; congr 1
      refine TwoDiagonalDual.ext_coord (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · rw [xCoord_dualElem, xCoord_blockDualSlice, hemb i]
      · rw [yCoord_dualElem, orbitYCoord_mkCoadjointOrbit]
    have hx := xCoord_basicCanonicalDual_eq_of_single hb hΩ
      (fun j ↦ by rw [orbitYCoord_orbitBlockOrbits, hbeta j]) hslice
    let g_r := blockProjHom (orbitComposition Ω) g r₀
    have hcoc_r : basicMasterCocycle (cosetEqv.symm t r₀) g_r =
        ⟨elem (basicMasterAlpha (alphaCoord g_r))
          (basicMasterBeta (cosetEqv.symm t r₀) (alphaCoord g_r) (betaCoord g_r)),
          elem_basicMaster_mem_polarization _ _ _⟩ :=
      Subtype.ext (coe_basicMasterCocycle _ _)
    have hcoc_n : basicMasterCocycle t g =
        ⟨elem (basicMasterAlpha (alphaCoord g)) (basicMasterBeta t (alphaCoord g) (betaCoord g)),
          elem_basicMaster_mem_polarization _ _ _⟩ :=
      Subtype.ext (coe_basicMasterCocycle _ _)
    rw [← dualElem_xCoord_yCoord (basicCanonicalDual (orbitBlockOrbits Ω r₀).1),
      ← dualElem_xCoord_yCoord (basicCanonicalDual Ω), hcoc_r, hcoc_n,
      basicPolarizationPairing_dualElem, basicPolarizationPairing_dualElem]
    congr 1
    · refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
      rw [hx i]; congr 1
      rcases Nat.even_or_odd i.1 with hev | ho
      · rw [basicMasterAlpha_even (alphaCoord g_r) (i := i) hev,
          basicMasterAlpha_even (alphaCoord g) (i := ⟨i.1, by omega⟩) hev]
        dsimp only [g_r]; rw [alphaCoord_blockProjHom, hemb i]
      · rw [basicMasterAlpha_odd (alphaCoord g_r) (i := i) ho,
          basicMasterAlpha_odd (alphaCoord g) (i := ⟨i.1, by omega⟩) ho]
    · refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ ↦ ?_
      have hyj : yCoord (basicCanonicalDual (orbitBlockOrbits Ω r₀).1) j =
          yCoord (basicCanonicalDual Ω) ⟨j.1, by omega⟩ := by
        simp [hbeta j]
      rw [hyj]; congr 1
      rcases Nat.even_or_odd j.1 with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hs1 : 2 * s < (orbitComposition Ω).blocksFun r₀ - 1 := by have := j.2; omega
        have hs2 : 2 * s < n - 1 := by omega
        rw [show j = ⟨2 * s, hs1⟩ from Fin.ext (by dsimp; omega),
          show (⟨(⟨2 * s, hs1⟩ : Fin ((orbitComposition Ω).blocksFun r₀ - 1)).1, by omega⟩ :
            Fin (n - 1)) = ⟨2 * s, hs2⟩ from Fin.ext rfl,
          basicMasterBeta_even_index _ _ _ hs1, basicMasterBeta_even_index _ _ _ hs2]
        simp [g_r, hemb, hbeta, cosetEqv]
      · have hs1 : 2 * s + 1 < (orbitComposition Ω).blocksFun r₀ - 1 := by have := j.2; omega
        have hs2 : 2 * s + 1 < n - 1 := by omega
        rw [show j = ⟨2 * s + 1, hs1⟩ from Fin.ext hs,
          show (⟨(⟨2 * s + 1, hs1⟩ : Fin ((orbitComposition Ω).blocksFun r₀ - 1)).1, by omega⟩ :
            Fin (n - 1)) = ⟨2 * s + 1, hs2⟩ from Fin.ext rfl,
          basicMasterBeta_odd_index _ _ _ hs1, basicMasterBeta_odd_index _ _ _ hs2]
        simp [g_r, hemb, hbeta, cosetEqv]
  · congr 1; ext r s
    rcases hr_uniq r with rfl
    have hs_lt : s.1 < (orbitComposition Ω).blocksFun r₀ / 2 := s.2
    have hemb_odd : (orbitComposition Ω).embedding r₀ ⟨2 * s.1 + 1, by omega⟩ =
        ⟨2 * s.1 + 1, by omega⟩ := hemb ⟨2 * s.1 + 1, by omega⟩
    dsimp [cosetEqv]
    rw [basicMasterNextCoset_apply, basicMasterNextCoset_apply, alphaCoord_blockProjHom, hemb_odd]

/-- For every basic coadjoint orbit `Ω` (`1 ≤ n`), `orbitRep e Ω` is equivalent to
`basicOrbitRep e Ω`. -/
theorem orbitRep_nonempty_equiv_basicOrbitRep {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (e : AddChar Fq ℂ) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω) :
    Nonempty ((orbitRep e Ω).Equiv (basicOrbitRep e Ω)) :=
  ⟨orbitRepEquivBasicOrbitRep hn e hΩ⟩

/-- Complex dimension of `orbitRep e Ω` equals `|Fq| ^ orbitHalfDim (orbitComposition Ω)`. -/
theorem orbitRep_finrank {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] (Ω : CoadjointOrbit n Fq) :
    Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) =
      Fintype.card Fq ^ orbitHalfDim (orbitComposition Ω) := by
  let P := orbitComposition Ω
  have hblk : ∀ r : Fin P.length,
      Fintype.card (BasicCosetSpace (P.blocksFun r) Fq) = Fintype.card Fq ^ (P.blocksFun r / 2) :=
    fun r ↦ by rw [Fintype.card_fun, Fintype.card_fin]
  rw [Module.finrank_pi, Fintype.card_pi, Finset.prod_congr rfl fun r _ ↦ hblk r,
    Finset.prod_pow_eq_pow_sum, sum_blocksFun_div_two]

/-- Complex dimension of `orbitRep e Ω` equals `|Fq| ^ (coadjointOrbitDim Ω / 2)`. -/
theorem orbitRep_finrank_eq_pow_half_coadjointOrbitDim {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (Ω : CoadjointOrbit n Fq) :
    Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) =
      Fintype.card Fq ^ (coadjointOrbitDim Ω / 2) := by
  rw [orbitRep_finrank, coadjointOrbitDim_eq_two_mul_orbitHalfDim,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Complex dimension of `orbitPiTensorRep e Ω` equals `|Fq| ^ orbitHalfDim (orbitComposition Ω)`.
-/
theorem orbitPiTensorRep_finrank {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (Ω : CoadjointOrbit n Fq) :
    Module.finrank ℂ
      (⨂[ℂ] r : Fin (orbitComposition Ω).length,
        (BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq → ℂ)) =
      Fintype.card Fq ^ orbitHalfDim (orbitComposition Ω) := by
  rw [(orbitPiTensorRepEquivOrbitRep (1 : AddChar Fq ℂ) Ω).toLinearEquiv.finrank_eq,
    orbitRep_finrank]

end BlockDecompositionAndRep

/-! ### 2. Product Character Formula and Unified Coordinate Formula -/

section CharacterFormulas

private theorem trace_weightedShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) (σ : ι → ι) :
    LinearMap.trace ℂ (ι → ℂ)
      { toFun := fun f t ↦ w t * f (σ t)
        map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] } =
      ∑ t : ι, if σ t = t then w t else 0 := by
  let L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f t ↦ w t * f (σ t)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  change LinearMap.trace ℂ (ι → ℂ) L = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι) L, Matrix.trace]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change w t * (Pi.single t (1 : ℂ) : ι → ℂ) (σ t) = if σ t = t then w t else 0
  rw [Pi.single_apply]
  split_ifs <;> simp

/-- Product character formula: `(orbitRep e Ω).character g` equals the product over the blocks of
`orbitComposition Ω` of the characters of `basicOrbitRep e (orbitBlockOrbits Ω r).1` evaluated at
`blockProjHom (orbitComposition Ω) g r`. -/
theorem orbitRep_character {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) (g : TwoDiagonalGroup n Fq) :
    (orbitRep e Ω).character g =
      ∏ r : Fin (orbitComposition Ω).length,
        (basicOrbitRep e (orbitBlockOrbits Ω r).1).character
          (blockProjHom (orbitComposition Ω) g r) := by
  classical
  let _ := Fintype.ofFinite Fq
  let w (r : Fin (orbitComposition Ω).length)
      (t : BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq) : ℂ :=
    e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
      (basicMasterCocycle t (blockProjHom (orbitComposition Ω) g r)))
  let σ (r : Fin (orbitComposition Ω).length)
      (t : BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq) :
      BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq :=
    basicMasterNextCoset t (alphaCoord (blockProjHom (orbitComposition Ω) g r))
  have hlhs : (orbitRep e Ω).character g =
      ∑ ts : OrbitCosetSpace (orbitComposition Ω) Fq,
        if (fun r ↦ σ r (ts r)) = ts then
          ∏ r : Fin (orbitComposition Ω).length, w r (ts r) else 0 := by
    rw [Representation.character]
    exact trace_weightedShift
      (fun ts ↦ ∏ r : Fin (orbitComposition Ω).length, w r (ts r)) (fun ts r ↦ σ r (ts r))
  have hrhs : ∀ r : Fin (orbitComposition Ω).length,
      (basicOrbitRep e (orbitBlockOrbits Ω r).1).character
        (blockProjHom (orbitComposition Ω) g r) =
        ∑ t : BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq,
          if σ r t = t then w r t else 0 := fun r ↦ by
    have hop : basicOrbitRep e (orbitBlockOrbits Ω r).1
        (blockProjHom (orbitComposition Ω) g r) =
        { toFun := fun f t ↦ w r t * f (σ r t)
          map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] } :=
      LinearMap.ext fun f ↦ funext fun t ↦ basicOrbitRep_apply e _ _ f t
    rw [Representation.character, hop]
    exact trace_weightedShift (w r) (σ r)
  rw [hlhs, Finset.prod_congr rfl fun r _ ↦ hrhs r,
    Fintype.prod_sum (fun r t ↦ if σ r t = t then w r t else 0)]
  refine Finset.sum_congr rfl fun ts _ ↦ ?_
  split_ifs with hfn
  · exact (Finset.prod_congr rfl fun r _ ↦ by simp [congrFun hfn r]).symm
  · have hex : ∃ r₀ : Fin (orbitComposition Ω).length, σ r₀ (ts r₀) ≠ ts r₀ := by
      by_contra hall; push Not at hall; exact hfn (funext hall)
    rcases hex with ⟨r₀, hr₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm

/-- Product character formula for the indexed tensor-product model `orbitPiTensorRep e Ω`. -/
theorem orbitPiTensorRep_character {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) (g : TwoDiagonalGroup n Fq) :
    (orbitPiTensorRep e Ω).character g =
      ∏ r : Fin (orbitComposition Ω).length,
        (basicOrbitRep e (orbitBlockOrbits Ω r).1).character
          (blockProjHom (orbitComposition Ω) g r) := by
  rw [Representation.char_iso (orbitPiTensorRepEquivOrbitRep e Ω), orbitRep_character]

/-- First `x`-coordinate `xCoord (basicCanonicalDual (orbitBlockOrbits Ω r).1) ⟨0, _⟩` of the
canonical basic representative on the `r`-th block of `orbitComposition Ω`. -/
noncomputable def orbitOddFirstX {n : ℕ} {Fq : Type*} [Field Fq] (Ω : CoadjointOrbit n Fq)
    (r : Fin (orbitComposition Ω).length) : Fq :=
  if h : 0 < (orbitComposition Ω).blocksFun r then
    xCoord (basicCanonicalDual (orbitBlockOrbits Ω r).1) ⟨0, h⟩
  else 0

/-- Unfolding identity for `orbitOddFirstX`. -/
theorem orbitOddFirstX_def {n : ℕ} {Fq : Type*} [Field Fq] (Ω : CoadjointOrbit n Fq)
    (r : Fin (orbitComposition Ω).length) :
    orbitOddFirstX Ω r = if h : 0 < (orbitComposition Ω).blocksFun r then
      xCoord (basicCanonicalDual (orbitBlockOrbits Ω r).1) ⟨0, h⟩ else 0 := by
  rfl

/-- Unconditional evaluation of `orbitOddFirstX` using `(orbitComposition Ω).one_le_blocksFun r`.
-/
theorem orbitOddFirstX_eq {n : ℕ} {Fq : Type*} [Field Fq] (Ω : CoadjointOrbit n Fq)
    (r : Fin (orbitComposition Ω).length) :
    orbitOddFirstX Ω r =
      xCoord (basicCanonicalDual (orbitBlockOrbits Ω r).1)
        ⟨0, (orbitComposition Ω).one_le_blocksFun r⟩ := by
  rw [orbitOddFirstX_def]
  split_ifs with h
  · rfl
  · exact absurd ((orbitComposition Ω).one_le_blocksFun r) h

/-- On any even block `r`, `orbitOddFirstX Ω r = 0`. -/
theorem orbitOddFirstX_of_even {n : ℕ} {Fq : Type*} [Field Fq] (Ω : CoadjointOrbit n Fq)
    {r : Fin (orbitComposition Ω).length} (hr : Even ((orbitComposition Ω).blocksFun r)) :
    orbitOddFirstX Ω r = 0 := by
  rw [orbitOddFirstX_eq, basicCanonicalDual_of_even hr, xCoord_dualElem, Pi.zero_apply]

/-- On any odd block `r`, `orbitOddFirstX Ω r` equals `I_r / ∏_t y_{r, 2t+1}`. -/
theorem orbitOddFirstX_of_odd {n : ℕ} {Fq : Type*} [Field Fq] (Ω : CoadjointOrbit n Fq)
    {r : Fin (orbitComposition Ω).length} (hr : Odd ((orbitComposition Ω).blocksFun r)) :
    orbitOddFirstX Ω r =
      orbitOddBasicInvariant hr (orbitBlockOrbits Ω r).1 /
        ∏ t : Fin (((orbitComposition Ω).blocksFun r - 1) / 2),
          orbitYCoord Ω (blockBetaIndex (orbitComposition Ω) r ⟨2 * t.1 + 1, by omega⟩) := by
  rw [orbitOddFirstX_eq, basicCanonicalDual_of_odd hr,
    xCoord_basicOddRepElem_zero ((orbitComposition Ω).one_le_blocksFun r)]
  simp

private theorem blocksFun_cast {n : ℕ} {P₁ P₂ : Composition n} (h : P₁ = P₂) (r : Fin P₂.length) :
    P₁.blocksFun (Fin.cast (congrArg Composition.length h.symm) r) = P₂.blocksFun r := by
  subst h; rfl

private theorem blockOddInvariant_cast {n : ℕ} {Fq : Type*} [CommRing Fq] {P₁ P₂ : Composition n}
    (h : P₁ = P₂) (F : TwoDiagonalDual n Fq) (r : Fin P₂.length) :
    blockOddInvariant P₁ F (Fin.cast (congrArg Composition.length h.symm) r) =
      blockOddInvariant P₂ F r := by
  subst h; rfl

private theorem prod_oddY_cast {n : ℕ} {Fq : Type*} [CommRing Fq] {P₁ P₂ : Composition n}
    (h : P₁ = P₂) (y : Fin (n - 1) → Fq) (r : Fin P₂.length) :
    (∏ t : Fin ((P₁.blocksFun (Fin.cast (congrArg Composition.length h.symm) r) - 1) / 2),
      y (blockBetaIndex P₁ (Fin.cast (congrArg Composition.length h.symm) r)
        ⟨2 * t.1 + 1, by omega⟩)) =
    (∏ t : Fin ((P₂.blocksFun r - 1) / 2),
      y (blockBetaIndex P₂ r ⟨2 * t.1 + 1, by omega⟩)) := by
  subst h; rfl

private noncomputable def dualFromYAndOddFirstX {n : ℕ} {Fq : Type*} [Field Fq]
    (y : Fin (n - 1) → Fq)
    (xs : {r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq) :
    TwoDiagonalDual n Fq :=
  dualElem
    (fun k ↦
      let p := (yZeroComposition y).blocksFinEquiv.symm k
      if hr : Odd ((yZeroComposition y).blocksFun p.1) then
        if p.2.1 = 0 then xs ⟨p.1, hr⟩ else 0
      else 0)
    y

private theorem blockOddInvariant_dualFromYAndOddFirstX {n : ℕ} {Fq : Type*} [Field Fq]
    (y : Fin (n - 1) → Fq)
    (xs : {r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq)
    (r : Fin (yZeroComposition y).length) (hr : Odd ((yZeroComposition y).blocksFun r)) :
    blockOddInvariant (yZeroComposition y) (dualFromYAndOddFirstX y xs) r =
      xs ⟨r, hr⟩ *
        ∏ t : Fin (((yZeroComposition y).blocksFun r - 1) / 2),
          y (blockBetaIndex (yZeroComposition y) r ⟨2 * t.1 + 1, by omega⟩) := by
  rw [blockOddInvariant_def, oddBasicInvariant_def]
  have hx : ∀ i : Fin ((yZeroComposition y).blocksFun r),
      xCoord (dualFromYAndOddFirstX y xs) ((yZeroComposition y).embedding r i) =
        if i.1 = 0 then xs ⟨r, hr⟩ else 0 := fun i ↦ by
    dsimp only [dualFromYAndOddFirstX]
    rw [xCoord_dualElem]
    have hp : (yZeroComposition y).blocksFinEquiv.symm ((yZeroComposition y).embedding r i) =
        ⟨r, i⟩ := (yZeroComposition y).blocksFinEquiv.symm_apply_apply ⟨r, i⟩
    rw [hp]; simp [hr]
  have hy : yCoord (dualFromYAndOddFirstX y xs) = y := yCoord_dualElem _ y
  have hs0 : 0 < ((yZeroComposition y).blocksFun r + 1) / 2 := by
    rcases hr with ⟨d, hd⟩; omega
  rw [Finset.sum_eq_single ⟨0, hs0⟩]
  · rw [hx]
    simp only [mul_zero, ↓reduceIte, hy]
    have hempty : Finset.univ.filter
        (fun t : Fin (((yZeroComposition y).blocksFun r - 1) / 2) ↦ t.1 < 0) = ∅ := by
      ext t; simp
    have huniv : Finset.univ.filter
        (fun t : Fin (((yZeroComposition y).blocksFun r - 1) / 2) ↦ 0 ≤ t.1) = Finset.univ := by
      ext t; simp
    rw [hempty, huniv, Finset.prod_empty, one_mul]
  · intro s _ hs
    have hs_ne : (⟨2 * s.1, by omega⟩ : Fin ((yZeroComposition y).blocksFun r)).1 ≠ 0 := by
      intro h0; apply hs; exact Fin.ext (by dsimp at h0 ⊢; omega)
    rw [hx ⟨2 * s.1, by omega⟩]; simp [hs_ne]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private noncomputable def orbitYCoordFiberEquiv {n : ℕ} {Fq : Type*} [Field Fq]
    (y : Fin (n - 1) → Fq) :
    {Ω : CoadjointOrbit n Fq // orbitYCoord Ω = y} ≃
      ({r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq) where
  toFun := fun ⟨Ω, hy⟩ r ↦
    orbitOddFirstX Ω
      (Fin.cast (congrArg Composition.length
        ((orbitComposition_def Ω).trans (congrArg yZeroComposition hy)).symm) r.1)
  invFun xs := ⟨mkCoadjointOrbit (dualFromYAndOddFirstX y xs),
    (orbitYCoord_mkCoadjointOrbit _).trans (yCoord_dualElem _ y)⟩
  left_inv := fun ⟨Ω, hy⟩ ↦ Subtype.ext <| by
    let xs : {r : Fin (yZeroComposition y).length //
        Odd ((yZeroComposition y).blocksFun r)} → Fq := fun r ↦
      orbitOddFirstX Ω
        (Fin.cast (congrArg Composition.length
          ((orbitComposition_def Ω).trans (congrArg yZeroComposition hy)).symm) r.1)
    change mkCoadjointOrbit (dualFromYAndOddFirstX y xs) = Ω
    rcases mkCoadjointOrbit_surjective n Fq Ω with ⟨F, rfl⟩
    have hyF : yCoord F = y := (orbitYCoord_mkCoadjointOrbit F).symm.trans hy
    have hF0_y : yCoord (dualFromYAndOddFirstX y xs) = y := yCoord_dualElem _ y
    rw [mkCoadjointOrbit_eq_iff_blockOddInvariant]
    refine ⟨hF0_y.trans hyF.symm, fun r₀ hr₀ ↦ ?_⟩
    have hP0 : yZeroComposition (yCoord (dualFromYAndOddFirstX y xs)) = yZeroComposition y :=
      congrArg yZeroComposition hF0_y
    let r : Fin (yZeroComposition y).length := Fin.cast (congrArg Composition.length hP0) r₀
    have hr : Odd ((yZeroComposition y).blocksFun r) := by
      have hbf := blocksFun_cast hP0.symm r₀
      simpa [r] using hbf.symm ▸ hr₀
    have hr₀_eq : r₀ = Fin.cast (congrArg Composition.length hP0.symm) r := rfl
    rw [hr₀_eq, blockOddInvariant_cast hP0, blockOddInvariant_cast hP0,
      blockOddInvariant_dualFromYAndOddFirstX y xs r hr]
    have hP_F : orbitComposition (mkCoadjointOrbit F) = yZeroComposition y :=
      (orbitComposition_def _).trans (congrArg yZeroComposition hy)
    let r' : Fin (orbitComposition (mkCoadjointOrbit F)).length :=
      Fin.cast (congrArg Composition.length hP_F.symm) r
    have hr' : Odd ((orbitComposition (mkCoadjointOrbit F)).blocksFun r') := by
      rw [blocksFun_cast hP_F r]; exact hr
    have hx_val : xs ⟨r, hr⟩ =
        blockOddInvariant (yZeroComposition y) F r /
          ∏ t : Fin (((yZeroComposition y).blocksFun r - 1) / 2),
            y (blockBetaIndex (yZeroComposition y) r ⟨2 * t.1 + 1, by omega⟩) := by
      dsimp only [xs]
      rw [orbitOddFirstX_of_odd _ hr', orbitOddBasicInvariant_orbitBlockOrbits rfl hr', hy,
        blockOddInvariant_cast hP_F F r, prod_oddY_cast hP_F y r]
    have hprod_nz : (∏ t : Fin (((yZeroComposition y).blocksFun r - 1) / 2),
        y (blockBetaIndex (yZeroComposition y) r ⟨2 * t.1 + 1, by omega⟩)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ apply_blockBetaIndex_ne_zero y r _
    rw [hx_val, div_mul_cancel₀ _ hprod_nz]
  right_inv xs := funext fun ⟨r, hr⟩ ↦ by
    let F₀ := dualFromYAndOddFirstX y xs
    have hy₀ : orbitYCoord (mkCoadjointOrbit F₀) = y :=
      (orbitYCoord_mkCoadjointOrbit F₀).trans (yCoord_dualElem _ y)
    have hP₀ : orbitComposition (mkCoadjointOrbit F₀) = yZeroComposition y :=
      (orbitComposition_def _).trans (congrArg yZeroComposition hy₀)
    let r' : Fin (orbitComposition (mkCoadjointOrbit F₀)).length :=
      Fin.cast (congrArg Composition.length hP₀.symm) r
    have hr' : Odd ((orbitComposition (mkCoadjointOrbit F₀)).blocksFun r') := by
      rw [blocksFun_cast hP₀ r]; exact hr
    change orbitOddFirstX (mkCoadjointOrbit F₀) r' = xs ⟨r, hr⟩
    have hprod_nz : (∏ t : Fin (((yZeroComposition y).blocksFun r - 1) / 2),
        y (blockBetaIndex (yZeroComposition y) r ⟨2 * t.1 + 1, by omega⟩)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ apply_blockBetaIndex_ne_zero y r _
    rw [orbitOddFirstX_of_odd _ hr', orbitOddBasicInvariant_orbitBlockOrbits rfl hr', hy₀,
      blockOddInvariant_cast hP₀ F₀ r, prod_oddY_cast hP₀ y r,
      blockOddInvariant_dualFromYAndOddFirstX y xs r hr, mul_div_cancel_right₀ _ hprod_nz]

/-- Explicit coordinate bijection parametrizing every coadjoint orbit `Ω : CoadjointOrbit n Fq` by
its `y`-tuple `orbitYCoord Ω : Fin (n - 1) → Fq` together with the first `x`-coordinate
`orbitOddFirstX Ω` of the canonical representative on each odd block of `yZeroComposition y`. -/
noncomputable def coadjointOrbitEquivYAndOddFirstX {n : ℕ} {Fq : Type*} [Field Fq] :
    CoadjointOrbit n Fq ≃
      Σ y : Fin (n - 1) → Fq,
        ({r : Fin (yZeroComposition y).length //
          Odd ((yZeroComposition y).blocksFun r)} → Fq) where
  toFun Ω := ⟨orbitYCoord Ω, fun r ↦
    orbitOddFirstX Ω (Fin.cast (congrArg Composition.length (orbitComposition_def Ω).symm) r.1)⟩
  invFun p := ((orbitYCoordFiberEquiv p.1).symm p.2).1
  left_inv Ω := congrArg Subtype.val ((orbitYCoordFiberEquiv (orbitYCoord Ω)).left_inv ⟨Ω, rfl⟩)
  right_inv := fun ⟨y, xs⟩ ↦ by
    have hgen : ∀ q : {Ω : CoadjointOrbit n Fq // orbitYCoord Ω = y},
        (⟨orbitYCoord q.1, fun r ↦
          orbitOddFirstX q.1
            (Fin.cast (congrArg Composition.length (orbitComposition_def q.1).symm) r.1)⟩ :
          Σ y' : Fin (n - 1) → Fq,
            ({r : Fin (yZeroComposition y').length //
              Odd ((yZeroComposition y').blocksFun r)} → Fq)) =
        ⟨y, orbitYCoordFiberEquiv y q⟩ := by
      rintro ⟨Ω₀, rfl⟩; rfl
    exact (hgen ((orbitYCoordFiberEquiv y).symm xs)).trans
      (congrArg (Sigma.mk y) ((orbitYCoordFiberEquiv y).apply_symm_apply xs))

/-- Explicit evaluation of `coadjointOrbitEquivYAndOddFirstX` on `Ω`. -/
theorem coadjointOrbitEquivYAndOddFirstX_apply {n : ℕ} {Fq : Type*} [Field Fq]
    (Ω : CoadjointOrbit n Fq) :
    coadjointOrbitEquivYAndOddFirstX Ω =
      ⟨orbitYCoord Ω, fun r ↦
        orbitOddFirstX Ω
          (Fin.cast (congrArg Composition.length (orbitComposition_def Ω).symm) r.1)⟩ := by
  rfl

/-- First projection of `coadjointOrbitEquivYAndOddFirstX Ω` is `orbitYCoord Ω`. -/
@[simp, grind =] theorem coadjointOrbitEquivYAndOddFirstX_fst {n : ℕ} {Fq : Type*} [Field Fq]
    (Ω : CoadjointOrbit n Fq) :
    (coadjointOrbitEquivYAndOddFirstX Ω).1 = orbitYCoord Ω := by
  rfl

/-- `orbitYCoord` of `coadjointOrbitEquivYAndOddFirstX.symm p` recovers `p.1`. -/
@[simp, grind =] theorem orbitYCoord_coadjointOrbitEquivYAndOddFirstX_symm {n : ℕ} {Fq : Type*}
    [Field Fq]
    (p : Σ y : Fin (n - 1) → Fq,
      ({r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq)) :
    orbitYCoord (coadjointOrbitEquivYAndOddFirstX.symm p) = p.1 :=
  ((orbitYCoordFiberEquiv p.1).symm p.2).2

/-- Evaluating `orbitOddFirstX` on `coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩` at an odd block
`r` recovers `xs ⟨r, hr⟩`. -/
theorem orbitOddFirstX_coadjointOrbitEquivYAndOddFirstX_symm {n : ℕ} {Fq : Type*} [Field Fq]
    (y : Fin (n - 1) → Fq)
    (xs : {r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq)
    (r : Fin (yZeroComposition y).length) (hr : Odd ((yZeroComposition y).blocksFun r)) :
    orbitOddFirstX (coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩)
      (Fin.cast (congrArg Composition.length
        ((orbitComposition_def (coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩)).trans
          (congrArg yZeroComposition
            (orbitYCoord_coadjointOrbitEquivYAndOddFirstX_symm ⟨y, xs⟩))).symm) r) =
      xs ⟨r, hr⟩ :=
  congrFun ((orbitYCoordFiberEquiv y).apply_symm_apply xs) ⟨r, hr⟩

/-- Blockwise `α`-support condition governing the character support of `orbitRep e Ω` on block `r`
of `P : Composition n`: vanishing on all indices of even blocks, and vanishing on odd-offset block
indices together with the adjacent ratio equations `α_{r, 2s} y_{r, 2s} = α_{r, 2s+2} y_{r, 2s+1}`
on odd blocks. -/
def blockOrbitAlphaCondition {n : ℕ} {Fq : Type*} [CommRing Fq] (P : Composition n)
    (y : Fin (n - 1) → Fq) (α : Fin n → Fq) (r : Fin P.length) : Prop :=
  if Even (P.blocksFun r) then
    ∀ i : Fin (P.blocksFun r), α (P.embedding r i) = 0
  else
    (∀ i : Fin (P.blocksFun r), Odd i.1 → α (P.embedding r i) = 0) ∧
      ∀ s : Fin ((P.blocksFun r - 1) / 2),
        α (P.embedding r ⟨2 * s.1, by omega⟩) * y (blockBetaIndex P r ⟨2 * s.1, by omega⟩) =
          α (P.embedding r ⟨2 * s.1 + 2, by omega⟩) *
            y (blockBetaIndex P r ⟨2 * s.1 + 1, by omega⟩)

/-- Unfolding identity for `blockOrbitAlphaCondition`. -/
theorem blockOrbitAlphaCondition_def {n : ℕ} {Fq : Type*} [CommRing Fq] (P : Composition n)
    (y : Fin (n - 1) → Fq) (α : Fin n → Fq) (r : Fin P.length) :
    blockOrbitAlphaCondition P y α r = if Even (P.blocksFun r) then
      ∀ i : Fin (P.blocksFun r), α (P.embedding r i) = 0
    else
      (∀ i : Fin (P.blocksFun r), Odd i.1 → α (P.embedding r i) = 0) ∧
        ∀ s : Fin ((P.blocksFun r - 1) / 2),
          α (P.embedding r ⟨2 * s.1, by omega⟩) * y (blockBetaIndex P r ⟨2 * s.1, by omega⟩) =
            α (P.embedding r ⟨2 * s.1 + 2, by omega⟩) *
              y (blockBetaIndex P r ⟨2 * s.1 + 1, by omega⟩) := by
  rfl

/-- Decidability of `blockOrbitAlphaCondition` over a ring with decidable equality. -/
instance instDecidableBlockOrbitAlphaCondition {n : ℕ} {Fq : Type*} [CommRing Fq] [DecidableEq Fq]
    (P : Composition n) (y : Fin (n - 1) → Fq) (α : Fin n → Fq) (r : Fin P.length) :
    Decidable (blockOrbitAlphaCondition P y α r) := by
  rw [blockOrbitAlphaCondition_def]; infer_instance

/-- Characterization of `blockOrbitAlphaCondition` when `Even (P.blocksFun r)`. -/
theorem blockOrbitAlphaCondition_of_even {n : ℕ} {Fq : Type*} [CommRing Fq] {P : Composition n}
    {y : Fin (n - 1) → Fq} {α : Fin n → Fq} {r : Fin P.length} (hr : Even (P.blocksFun r)) :
    blockOrbitAlphaCondition P y α r ↔ ∀ i : Fin (P.blocksFun r), α (P.embedding r i) = 0 := by
  simp [blockOrbitAlphaCondition, hr]

/-- Characterization of `blockOrbitAlphaCondition` when `Odd (P.blocksFun r)`. -/
theorem blockOrbitAlphaCondition_of_odd {n : ℕ} {Fq : Type*} [CommRing Fq] {P : Composition n}
    {y : Fin (n - 1) → Fq} {α : Fin n → Fq} {r : Fin P.length} (hr : Odd (P.blocksFun r)) :
    blockOrbitAlphaCondition P y α r ↔
      (∀ i : Fin (P.blocksFun r), Odd i.1 → α (P.embedding r i) = 0) ∧
        ∀ s : Fin ((P.blocksFun r - 1) / 2),
          α (P.embedding r ⟨2 * s.1, by omega⟩) * y (blockBetaIndex P r ⟨2 * s.1, by omega⟩) =
            α (P.embedding r ⟨2 * s.1 + 2, by omega⟩) *
              y (blockBetaIndex P r ⟨2 * s.1 + 1, by omega⟩) := by
  simp [blockOrbitAlphaCondition, Nat.not_even_iff_odd.mpr hr]

private lemma sigma_blockBetaIndex_injective {n : ℕ} (P : Composition n) :
    Function.Injective
      (fun p : Σ r : Fin P.length, Fin (P.blocksFun r - 1) ↦ blockBetaIndex P p.1 p.2) := by
  rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h
  have hval := congrArg Fin.val h
  simp only [coe_blockBetaIndex] at hval
  have hbf : P.blocksFinEquiv ⟨r₁, ⟨j₁.1, by omega⟩⟩ = P.blocksFinEquiv ⟨r₂, ⟨j₂.1, by omega⟩⟩ :=
    Fin.ext (by simpa [Composition.blocksFinEquiv] using hval)
  have hinj := P.blocksFinEquiv.injective hbf
  rcases Sigma.mk.inj_iff.mp hinj with ⟨rfl, hj⟩
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.mk.inj (eq_of_heq hj))))

private lemma prod_blocks_addChar_beta {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    {P : Composition n} {y β : Fin (n - 1) → Fq}
    (hbd : ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries → y j = 0) :
    (∏ r : Fin P.length, ∏ j' : Fin (P.blocksFun r - 1),
      e (y (blockBetaIndex P r j') * β (blockBetaIndex P r j'))) =
      ∏ j : Fin (n - 1), e (y j * β j) := by
  let emb : (Σ r : Fin P.length, Fin (P.blocksFun r - 1)) ↪ Fin (n - 1) :=
    ⟨fun p ↦ blockBetaIndex P p.1 p.2, sigma_blockBetaIndex_injective P⟩
  have hsig : (∏ r : Fin P.length, ∏ j' : Fin (P.blocksFun r - 1),
      e (y (blockBetaIndex P r j') * β (blockBetaIndex P r j'))) =
      ∏ p : Σ r : Fin P.length, Fin (P.blocksFun r - 1), e (y (emb p) * β (emb p)) := by
    rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
    rfl
  rw [hsig, ← Finset.prod_map Finset.univ emb (fun j ↦ e (y j * β j))]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
  have hmem : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries := by
    by_contra hnb
    rcases (not_mem_boundaries_iff_exists_blockBetaIndex P j).mp hnb with ⟨r, j', rfl⟩
    exact hnot (Finset.mem_map.mpr ⟨⟨r, j'⟩, Finset.mem_univ _, rfl⟩)
  rw [hbd j hmem, zero_mul, AddChar.map_zero_eq_one]

/-- Unified coordinate character formula for `orbitRep e Ω` (`e ≠ 1`): on `elem α β`, the
character equals `q^k * (∏_{r odd} e(x_{1,r} α_{i_r})) * ∏_j e(y_j β_j)` if
`blockOrbitAlphaCondition` holds on every block `r` of `orbitComposition Ω`, and `0` otherwise. -/
theorem orbitRep_character_elem {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (Ω : CoadjointOrbit n Fq)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (orbitRep e Ω).character (elem α β) =
      if ∀ r : Fin (orbitComposition Ω).length,
          blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r then
        (Fintype.card Fq : ℂ) ^ orbitHalfDim (orbitComposition Ω) *
          (∏ r ∈ Finset.univ.filter (fun r : Fin (orbitComposition Ω).length ↦
              Odd ((orbitComposition Ω).blocksFun r)),
            e (orbitOddFirstX Ω r *
              α ((orbitComposition Ω).embedding r
                ⟨0, (orbitComposition Ω).one_le_blocksFun r⟩))) *
          (∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j))
      else 0 := by
  rw [orbitRep_character]
  have hblk : ∀ r : Fin (orbitComposition Ω).length,
      (basicOrbitRep e (orbitBlockOrbits Ω r).1).character
          (blockProjHom (orbitComposition Ω) (elem α β) r) =
        if blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r then
          (Fintype.card Fq : ℂ) ^ ((orbitComposition Ω).blocksFun r / 2) *
            (if Odd ((orbitComposition Ω).blocksFun r) then
              e (orbitOddFirstX Ω r *
                α ((orbitComposition Ω).embedding r
                  ⟨0, (orbitComposition Ω).one_le_blocksFun r⟩))
            else 1) *
            (∏ j' : Fin ((orbitComposition Ω).blocksFun r - 1),
              e (orbitYCoord Ω (blockBetaIndex (orbitComposition Ω) r j') *
                β (blockBetaIndex (orbitComposition Ω) r j')))
        else 0 := fun r ↦ by
    rw [blockProjHom_apply, alphaCoord_elem, betaCoord_elem]
    rcases Nat.even_or_odd ((orbitComposition Ω).blocksFun r) with hev | hod
    · rw [basicOrbitRep_character_of_even hev he (orbitBlockOrbits Ω r).2]
      have hcond : (fun i : Fin ((orbitComposition Ω).blocksFun r) ↦
          α ((orbitComposition Ω).embedding r i)) = 0 ↔
          blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r := by
        rw [blockOrbitAlphaCondition_of_even hev, funext_iff]; rfl
      have hnot_odd : ¬ Odd ((orbitComposition Ω).blocksFun r) := Nat.not_odd_iff_even.mpr hev
      by_cases hc : blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r
      · have h0 : (fun i : Fin ((orbitComposition Ω).blocksFun r) ↦
            α ((orbitComposition Ω).embedding r i)) = 0 := hcond.mpr hc
        simp [hc, h0, hnot_odd]
      · have h0 : (fun i : Fin ((orbitComposition Ω).blocksFun r) ↦
            α ((orbitComposition Ω).embedding r i)) ≠ 0 := mt hcond.mp hc
        simp [hc, h0]
    · rw [basicOrbitRep_character_of_odd_adj hod he (orbitBlockOrbits Ω r).2]
      have hcond : ((∀ i : Fin ((orbitComposition Ω).blocksFun r),
            Odd i.1 → α ((orbitComposition Ω).embedding r i) = 0) ∧
          ∀ s : Fin (((orbitComposition Ω).blocksFun r - 1) / 2),
            α ((orbitComposition Ω).embedding r ⟨2 * s.1, by rcases hod with ⟨d, hd⟩; omega⟩) *
                orbitYCoord (orbitBlockOrbits Ω r).1 ⟨2 * s.1, by omega⟩ =
              α ((orbitComposition Ω).embedding r
                  ⟨2 * s.1 + 2, by rcases hod with ⟨d, hd⟩; omega⟩) *
                orbitYCoord (orbitBlockOrbits Ω r).1 ⟨2 * s.1 + 1, by omega⟩) ↔
          blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r := by
        rw [blockOrbitAlphaCondition_of_odd hod]; simp
      have hdiv : ((orbitComposition Ω).blocksFun r - 1) / 2 =
          (orbitComposition Ω).blocksFun r / 2 := by
        rcases hod with ⟨d, hd⟩; omega
      have hxarg : (α ((orbitComposition Ω).embedding r ⟨0, hod.pos⟩) /
          ∏ t : Fin (((orbitComposition Ω).blocksFun r - 1) / 2),
            orbitYCoord (orbitBlockOrbits Ω r).1 ⟨2 * t.1 + 1, by omega⟩) *
          orbitOddBasicInvariant hod (orbitBlockOrbits Ω r).1 =
          orbitOddFirstX Ω r *
            α ((orbitComposition Ω).embedding r
              ⟨0, (orbitComposition Ω).one_le_blocksFun r⟩) := by
        rw [orbitOddFirstX_of_odd Ω hod]
        simp only [orbitYCoord_orbitBlockOrbits]
        ring
      by_cases hc : blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r
      · have h1 := hcond.mpr hc
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hc h,
          ite_eq_left_iff.mpr fun h ↦ absurd hod h, hxarg, hdiv]
        simp only [orbitYCoord_orbitBlockOrbits]
      · have h1 := mt hcond.mp hc
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc]
  rw [Finset.prod_congr rfl fun r _ ↦ hblk r]
  split_ifs with hall
  · have htrue : (∏ r : Fin (orbitComposition Ω).length,
        if blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) α r then
          (Fintype.card Fq : ℂ) ^ ((orbitComposition Ω).blocksFun r / 2) *
            (if Odd ((orbitComposition Ω).blocksFun r) then
              e (orbitOddFirstX Ω r *
                α ((orbitComposition Ω).embedding r
                  ⟨0, (orbitComposition Ω).one_le_blocksFun r⟩))
            else 1) *
            (∏ j' : Fin ((orbitComposition Ω).blocksFun r - 1),
              e (orbitYCoord Ω (blockBetaIndex (orbitComposition Ω) r j') *
                β (blockBetaIndex (orbitComposition Ω) r j')))
        else 0) =
        ∏ r : Fin (orbitComposition Ω).length,
          ((Fintype.card Fq : ℂ) ^ ((orbitComposition Ω).blocksFun r / 2) *
            (if Odd ((orbitComposition Ω).blocksFun r) then
              e (orbitOddFirstX Ω r *
                α ((orbitComposition Ω).embedding r
                  ⟨0, (orbitComposition Ω).one_le_blocksFun r⟩))
            else 1) *
            (∏ j' : Fin ((orbitComposition Ω).blocksFun r - 1),
              e (orbitYCoord Ω (blockBetaIndex (orbitComposition Ω) r j') *
                β (blockBetaIndex (orbitComposition Ω) r j')))) :=
      Finset.prod_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall r) h
    rw [htrue, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sum_blocksFun_div_two, Finset.prod_ite, Finset.prod_const_one, mul_one,
      prod_blocks_addChar_beta e fun j hj ↦ by
        rw [orbitComposition_def] at hj
        exact (mem_boundaries_yZeroComposition_iff (orbitYCoord Ω) j).mp hj]
  · push Not at hall
    rcases hall with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hr₀)

private lemma blockOrbitAlphaCondition_cast {n : ℕ} {Fq : Type*} [CommRing Fq]
    {P₁ P₂ : Composition n} (h : P₁ = P₂) (y : Fin (n - 1) → Fq) (α : Fin n → Fq) :
    (∀ r : Fin P₁.length, blockOrbitAlphaCondition P₁ y α r) ↔
      (∀ r : Fin P₂.length, blockOrbitAlphaCondition P₂ y α r) := by
  subst h; rfl

/-- Coordinate character formula written directly in terms of the parameter tuple `(y, xs)` under
`coadjointOrbitEquivYAndOddFirstX.symm`. -/
theorem orbitRep_character_elem_symm {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (y : Fin (n - 1) → Fq)
    (xs : {r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (orbitRep e (coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩)).character (elem α β) =
      if ∀ r : Fin (yZeroComposition y).length,
          blockOrbitAlphaCondition (yZeroComposition y) y α r then
        (Fintype.card Fq : ℂ) ^ orbitHalfDim (yZeroComposition y) *
          (∏ r : {r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)},
            e (xs r *
              α ((yZeroComposition y).embedding r.1
                ⟨0, (yZeroComposition y).one_le_blocksFun r.1⟩))) *
          (∏ j : Fin (n - 1), e (y j * β j))
      else 0 := by
  let Ω := coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩
  have hy : orbitYCoord Ω = y := orbitYCoord_coadjointOrbitEquivYAndOddFirstX_symm ⟨y, xs⟩
  have hP : orbitComposition Ω = yZeroComposition y :=
    (orbitComposition_def Ω).trans (congrArg yZeroComposition hy)
  rw [orbitRep_character_elem he Ω α β, hy]
  have hiff := blockOrbitAlphaCondition_cast hP y α
  split_ifs with hc1 hc2 hc2
  · congr 2
    · rw [hP]
    · rw [Finset.prod_subtype (p := fun r ↦ Odd ((orbitComposition Ω).blocksFun r))
        (F := inferInstance) _ (fun _ ↦ by simp)]
      let eSub : {r : Fin (orbitComposition Ω).length // Odd ((orbitComposition Ω).blocksFun r)} ≃
          {r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} :=
        { toFun := fun ⟨r, hr⟩ ↦ ⟨Fin.cast (congrArg Composition.length hP) r, by
            have := blocksFun_cast hP.symm r; simpa using this.symm ▸ hr⟩
          invFun := fun ⟨r, hr⟩ ↦ ⟨Fin.cast (congrArg Composition.length hP.symm) r, by
            rw [blocksFun_cast hP]; exact hr⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← Fintype.prod_equiv eSub _ _ fun ⟨r, hr⟩ ↦ ?_]
      have hx := orbitOddFirstX_coadjointOrbitEquivYAndOddFirstX_symm y xs (eSub ⟨r, hr⟩).1
        (eSub ⟨r, hr⟩).2
      have hr_eq : Fin.cast (congrArg Composition.length hP.symm) (eSub ⟨r, hr⟩).1 = r := rfl
      rw [hr_eq] at hx; rw [hx]
      congr 2
      have hemb : ∀ {P₁ P₂ : Composition n} (h : P₁ = P₂) (s : Fin P₁.length),
          P₁.embedding s ⟨0, P₁.one_le_blocksFun s⟩ =
            P₂.embedding (Fin.cast (congrArg Composition.length h) s)
              ⟨0, P₂.one_le_blocksFun _⟩ := by
        intro P₁ P₂ h s; subst h; rfl
      exact congrArg α (hemb hP r)
  · exact absurd (hiff.mp hc1) hc2
  · exact absurd (hiff.mpr hc2) hc1
  · rfl

/-- On central elements `elem 0 β`, `(orbitRep e Ω).character` equals
`q ^ orbitHalfDim (orbitComposition Ω) * ∏_j e (orbitYCoord Ω j * β j)`. -/
theorem orbitRep_character_elem_zero {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (Ω : CoadjointOrbit n Fq) (β : Fin (n - 1) → Fq) :
    (orbitRep e Ω).character (elem 0 β) =
      (Fintype.card Fq : ℂ) ^ orbitHalfDim (orbitComposition Ω) *
        ∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j) := by
  classical
  rw [orbitRep_character_elem he Ω 0 β]
  have hall : ∀ r : Fin (orbitComposition Ω).length,
      blockOrbitAlphaCondition (orbitComposition Ω) (orbitYCoord Ω) 0 r := fun r ↦ by
    simp [blockOrbitAlphaCondition]
  simp [hall]

end CharacterFormulas

end Papers.arxiv_2507_03769
