module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "MST3
   Encryption improvement with three-parameter group of Hermitian function field",
   arXiv:2504.15391, https://arxiv.org/abs/2504.15391. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15391.ThreeParamGroup
public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic
public import TauCeti.FieldTheory.FunctionField.Hermitian.Translation
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Group.Pow
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Algebraic.Basic

/-!
# Automorphism group and decomposition group of the Hermitian function field

This module connects the algebraic three-parameter group `HermitianExtGroup.hermitianSubgroup`
(`Papers.arxiv_2504_15391.ThreeParamGroup`) to the genuine Hermitian function field
`TauCeti.IsHermitianCoordinates K (p ^ n) x y` and its translation subgroup
`TauCeti.hermitianTranslations K p n x y`, formalizing all function-field claims of
Gennady Khalimov and Yevgen Kotukh, *"MST3 Encryption improvement with three-parameter group
of Hermitian function field"* (`arXiv:2504.15391`, Section "THREE-PARAMETER AUTOMORPHISM GROUP
OF THE HERMITIAN FUNCTION FIELD").

**Coordinate convention:** `TauCeti.IsHermitianCoordinates K q x y` writes the Hermitian equation
as `y ^ q + y = x ^ (q + 1)`, whereas `arXiv:2504.15391` writes `(y, z)` with
`z ^ q + z = y ^ (q + 1)`. Thus `x` here corresponds to `y` in the paper and `y` here corresponds
to `z` in the paper; the decomposition group automorphisms act by
`ψ x = α x + β`, `ψ y = α ^ (q + 1) y + α β ^ q x + γ`, and the involution `ζ` acts by
`ζ x = x / y`, `ζ y = 1 / y`.

## Main definitions

* `Papers.arxiv_2504_15391.hermitianDecompositionGroup`: the subgroup `H(P_∞) ≤ (F ≃ₐ[K] F)` of
  three-parameter affine automorphisms of the Hermitian function field.
* `Papers.arxiv_2504_15391.hermitianTranslationsSubgroup`: the normal subgroup
  `H₁(P_∞) ≤ H(P_∞)` corresponding to `TauCeti.hermitianTranslations`.
* `Papers.arxiv_2504_15391.hermitianAffineAut`: construction of each automorphism
  `ψ_{α, β, γ} : F ≃ₐ[K] F`.
* `Papers.arxiv_2504_15391.hermitianSubgroupEquivDecompositionGroup`: group isomorphism
  `HermitianExtGroup.hermitianSubgroup K p n ≃* hermitianDecompositionGroup K p n x y`.
* `Papers.arxiv_2504_15391.hermitianInvolution`: the order-2 automorphism `ζ : F ≃ₐ[K] F`
  sending `x ↦ x / y`, `y ↦ 1 / y` (`arXiv:2504.15391`, line 81).

## Main results

* `Papers.arxiv_2504_15391.existsUnique_pole_x`: the Hermitian function field has a unique
  infinite place `P_∞` (unique pole of `x` and `y`), with `P_∞.degree = 1`, `P_∞.ord x = -q`,
  and `P_∞.ord y = -(q + 1)`.
* `Papers.arxiv_2504_15391.hermitianDecompositionGroup_eq_stabilizer`: over `K = 𝔽_{q²}`,
  `H(P_∞)` equals the full decomposition group `MulAction.stabilizer (F ≃ₐ[K] F) P_∞` of `P_∞`.
* `Papers.arxiv_2504_15391.natCard_hermitianDecompositionGroup`: `|H(P_∞)| = q³(q² - 1)`
  (`arXiv:2504.15391`, lines 39, 82), strictly exceeding `q²` (`suzuki_order_lt_hermitian`).
* `Papers.arxiv_2504_15391.natCard_aut_hermitian`: the full automorphism group
  `Aut(Herm / 𝔽_{q²})` has order `q³(q² - 1)(q³ + 1)` (`arXiv:2504.15391`, line 31).
* `Papers.arxiv_2504_15391.hermitianTranslations_sylow_and_cyclic_quotient`:
  `TauCeti.hermitianTranslations` is the unique `p`-Sylow subgroup `H₁(P_∞)` of `H(P_∞)` of
  order `q³`, with cyclic quotient `H(P_∞) / H₁(P_∞)` of order `q² - 1`
  (`arXiv:2504.15391`, lines 52–79).
-/

public section

open Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2504_15391

open TauCeti

section DecompositionSubgroup

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
variable (p n : ℕ) [ExpChar K p] (x y : F)

/-- The **three-parameter decomposition group** `H(P_∞) ≤ (F ≃ₐ[K] F)` of the Hermitian function
field (`arXiv:2504.15391`, lines 31–47): the `K`-automorphisms `ψ` of `F` acting on Hermitian
coordinates `(x, y)` (paper's `(y, z)`) by
`ψ x = α x + β`, `ψ y = α ^ (q + 1) y + α β ^ q x + γ`,
where `q = p ^ n`, `α ∈ Kˣ`, `α ^ (q²) = α`, `β ^ (q²) = β`, and `γ ^ q + γ = β ^ (q + 1)`. -/
noncomputable def hermitianDecompositionGroup : Subgroup (F ≃ₐ[K] F) where
  carrier := { σ | ∃ g : HermitianExtGroup.hermitianSubgroup K p n,
    σ x = algebraMap K F g.1.alpha * x + algebraMap K F g.1.beta ∧
    σ y = algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
      algebraMap K F ((g.1.alpha : K) * g.1.beta ^ (p ^ n)) * x + algebraMap K F g.1.gamma }
  one_mem' := by
    refine ⟨1, ?_, ?_⟩
    · simp
    · simp [zero_pow (pow_ne_zero n (expChar_pos K p).ne')]
  mul_mem' {σ τ} hσ hτ := by
    obtain ⟨g₁, hσx, hσy⟩ := hσ
    obtain ⟨g₂, hτx, hτy⟩ := hτ
    refine ⟨g₁ * g₂, ?_, ?_⟩
    · simp only [AlgEquiv.mul_apply, hτx, map_add, map_mul, AlgEquiv.commutes, hσx,
        Subgroup.coe_mul, HermitianExtGroup.mul_alpha, HermitianExtGroup.mul_beta, Units.val_mul]
      ring
    · simp only [AlgEquiv.mul_apply, hτy, map_add, map_mul, AlgEquiv.commutes, hσx, hσy,
        Subgroup.coe_mul, HermitianExtGroup.mul_alpha, HermitianExtGroup.mul_beta,
        HermitianExtGroup.mul_gamma, Units.val_mul, add_pow_expChar_pow, mul_pow, map_pow]
      ring
  inv_mem' {σ} hσ := by
    obtain ⟨g, hσx, hσy⟩ := hσ
    have ha0 : algebraMap K F (g.1.alpha : K) ≠ 0 := by simp [g.1.alpha.ne_zero]
    have hainv : algebraMap K F (g.1.alpha⁻¹ : Kˣ).val = (algebraMap K F (g.1.alpha : K))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
    refine ⟨g⁻¹, ?_, ?_⟩
    · rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
      simp only [map_add, map_mul, AlgEquiv.commutes, hσx, Subgroup.coe_inv,
        HermitianExtGroup.inv_alpha, HermitianExtGroup.inv_beta, map_neg]
      rw [hainv]
      field_simp [ha0]
      ring
    · rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
      simp only [map_add, map_mul, AlgEquiv.commutes, hσx, hσy, Subgroup.coe_inv,
        HermitianExtGroup.inv_alpha, HermitianExtGroup.inv_beta, HermitianExtGroup.inv_gamma,
        neg_mul, TauCeti.neg_pow_expChar_pow, mul_pow, map_neg, map_pow, pow_succ]
      rw [hainv, inv_pow]
      field_simp [ha0]
      ring

variable {K p n x y}

/-- Unfolded membership in `hermitianDecompositionGroup K p n x y`. -/
theorem mem_hermitianDecompositionGroup_iff {σ : F ≃ₐ[K] F} :
    σ ∈ hermitianDecompositionGroup K p n x y ↔
      ∃ g : HermitianExtGroup.hermitianSubgroup K p n,
        σ x = algebraMap K F g.1.alpha * x + algebraMap K F g.1.beta ∧
        σ y = algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
          algebraMap K F ((g.1.alpha : K) * g.1.beta ^ (p ^ n)) * x +
          algebraMap K F g.1.gamma := by
  rfl

/-- `TauCeti.hermitianTranslations` sits inside `hermitianDecompositionGroup` as the `α = 1`
subgroup `H₁(P_∞)`. -/
theorem hermitianTranslations_le_hermitianDecompositionGroup :
    hermitianTranslations K p n x y ≤ hermitianDecompositionGroup K p n x y := by
  intro σ hσ
  rw [TauCeti.mem_hermitianTranslations] at hσ
  obtain ⟨a, b, ha, hb, hσx, hσy⟩ := hσ
  refine ⟨⟨⟨1, a, b⟩, (HermitianExtGroup.mem_hermitianSubgroup_iff).mpr ⟨by simp, ha, hb⟩⟩, ?_, ?_⟩
  · simpa [add_comm] using hσx
  · simpa using hσy

variable (K p n x y)

/-- The translation subgroup `H₁(P_∞)` viewed as a subgroup of `hermitianDecompositionGroup`. -/
noncomputable def hermitianTranslationsSubgroup :
    Subgroup (hermitianDecompositionGroup K p n x y) :=
  (hermitianTranslations K p n x y).subgroupOf (hermitianDecompositionGroup K p n x y)

end DecompositionSubgroup

section AffineAutomorphism

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {p n : ℕ} [ExpChar K p] {x y : F}

/-- `α * x + β` is transcendental over `K` whenever `x` is transcendental and `α ∈ Kˣ`. -/
private theorem transcendental_affine (hx : Transcendental K x) (a : Kˣ) (b : K) :
    Transcendental K (algebraMap K F a * x + algebraMap K F b) := by
  let q : K[X] := C (a : K) * X + C b
  have hdeg : 0 < q.natDegree := by
    have hlt : (C b : K[X]).degree < (C (a : K) * X).degree := by
      rw [degree_C_mul_X a.ne_zero]
      exact degree_C_le.trans_lt (by norm_num)
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_C_mul_X _ a.ne_zero]
    exact Nat.zero_lt_one
  have heval : Polynomial.aeval x (q.map (RingHom.id K)) =
      algebraMap K F a * x + algebraMap K F b := by
    simp [q]
  rw [← heval]
  exact hx.aeval_map hdeg

/-- Helper identification `AdjoinRoot (minpoly K⟮x⟯ y) ≃ₐ[K⟮x⟯] F`. -/
private noncomputable def adjoinRootEquiv {q : ℕ} (h : IsHermitianCoordinates K q x y) :
    AdjoinRoot (minpoly K⟮x⟯ y) ≃ₐ[K⟮x⟯] F :=
  (IntermediateField.adjoinRootEquivAdjoin K⟮x⟯ h.isIntegral_adjoin_x).trans
    ((IntermediateField.equivOfEq h.adjoin_adjoin_eq_top).trans IntermediateField.topEquiv)

private theorem adjoinRootEquiv_root {q : ℕ} (h : IsHermitianCoordinates K q x y) :
    adjoinRootEquiv h (AdjoinRoot.root _) = y := by
  simp [adjoinRootEquiv, IntermediateField.adjoinRootEquivAdjoin_apply_root]

/-- `α^{q+1} y + α β^q x + γ` satisfies the Hermitian equation for `α x + β`. -/
private theorem affine_hermitian_eq (h : IsHermitianCoordinates K (p ^ n) x y)
    (g : HermitianExtGroup.hermitianSubgroup K p n) :
    (algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
        algebraMap K F ((g.1.alpha : K) * g.1.beta ^ p ^ n) * x +
        algebraMap K F g.1.gamma) ^ p ^ n +
      (algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
        algebraMap K F ((g.1.alpha : K) * g.1.beta ^ p ^ n) * x +
        algebraMap K F g.1.gamma) =
      (algebraMap K F g.1.alpha * x + algebraMap K F g.1.beta) ^ (p ^ n + 1) := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  obtain ⟨hga, hgb, hgc⟩ := HermitianExtGroup.mem_hermitianSubgroup_iff.mp g.2
  have ha_q : ((g.1.alpha : K) ^ p ^ n) ^ p ^ n = g.1.alpha :=
    TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hga
  have hb_q : (g.1.beta ^ p ^ n) ^ p ^ n = g.1.beta :=
    TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hgb
  have ha_qF : (algebraMap K F (g.1.alpha : K) ^ p ^ n) ^ p ^ n = algebraMap K F g.1.alpha := by
    rw [← map_pow, ← map_pow, ha_q]
  have hb_qF : (algebraMap K F g.1.beta ^ p ^ n) ^ p ^ n = algebraMap K F g.1.beta := by
    rw [← map_pow, ← map_pow, hb_q]
  have hgcF := congrArg (algebraMap K F) hgc
  simp only [map_add, map_mul, map_pow, add_pow_expChar_pow, mul_pow, pow_succ,
    ha_qF, hb_qF] at hgcF ⊢
  linear_combination (algebraMap K F (g.1.alpha : K) ^ p ^ n * algebraMap K F g.1.alpha) *
    h.equation + hgcF

private noncomputable def affineAlgHom (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) : F →ₐ[K] F :=
  let φ : K⟮x⟯ →ₐ[K] F :=
    h.transcendental_x.algHomAdjoin (transcendental_affine h.transcendental_x g.1.alpha g.1.beta)
  have heval : (minpoly K⟮x⟯ y).eval₂ φ
      (algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
        algebraMap K F ((g.1.alpha : K) * g.1.beta ^ p ^ n) * x +
        algebraMap K F g.1.gamma) = 0 := by
    simpa [h.minpoly_adjoin_x hq, sub_eq_zero, eval₂_pow, φ,
      Transcendental.algHomAdjoin_gen] using affine_hermitian_eq h g
  (AdjoinRoot.liftAlgHom _ φ _ heval).comp
    ((adjoinRootEquiv h).symm.restrictScalars K).toAlgHom

private theorem affineAlgHom_apply_x (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) :
    affineAlgHom h hq g x = algebraMap K F g.1.alpha * x + algebraMap K F g.1.beta := by
  have hgen : algebraMap K⟮x⟯ F (IntermediateField.AdjoinSimple.gen K x) = x :=
    IntermediateField.AdjoinSimple.algebraMap_gen K x
  have h1 : affineAlgHom h hq g (algebraMap K⟮x⟯ F (IntermediateField.AdjoinSimple.gen K x)) =
      h.transcendental_x.algHomAdjoin
        (transcendental_affine h.transcendental_x g.1.alpha g.1.beta)
        (IntermediateField.AdjoinSimple.gen K x) := by
    rw [← (adjoinRootEquiv h).commutes]
    simp [affineAlgHom, AdjoinRoot.algebraMap_eq]
  rwa [hgen, Transcendental.algHomAdjoin_gen] at h1

private theorem affineAlgHom_apply_y (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) :
    affineAlgHom h hq g y =
      algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
        algebraMap K F ((g.1.alpha : K) * g.1.beta ^ p ^ n) * x +
        algebraMap K F g.1.gamma := by
  have h1 : affineAlgHom h hq g (adjoinRootEquiv h (AdjoinRoot.root _)) =
      algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
        algebraMap K F ((g.1.alpha : K) * g.1.beta ^ p ^ n) * x +
        algebraMap K F g.1.gamma := by
    simp [affineAlgHom]
  rwa [adjoinRootEquiv_root h] at h1

/-- **The three-parameter automorphism `ψ_{α, β, γ}` of the Hermitian function field**
(`arXiv:2504.15391`, lines 33–38): the unique `K`-automorphism sending
`x ↦ α x + β`, `y ↦ α ^ (q + 1) y + α β ^ q x + γ`. -/
noncomputable def hermitianAffineAut (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) : F ≃ₐ[K] F :=
  AlgEquiv.ofBijective (affineAlgHom h hq g) ⟨(affineAlgHom h hq g).injective, by
    rw [← AlgHom.fieldRange_eq_top, eq_top_iff, ← h.adjoin_eq_top,
      IntermediateField.adjoin_le_iff]
    set R := (affineAlgHom h hq g).fieldRange
    have hinv : (g.1.alpha⁻¹ : Kˣ).val * (g.1.alpha : K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinvF : algebraMap K F (g.1.alpha⁻¹ : Kˣ).val * algebraMap K F (g.1.alpha : K) = 1 := by
      rw [← map_mul, hinv, map_one]
    have hx : x ∈ R := by
      have hsub := sub_mem (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩) (R.algebraMap_mem g.1.beta)
      have hmul := mul_mem (R.algebraMap_mem (g.1.alpha⁻¹ : Kˣ).val) hsub
      rw [affineAlgHom_apply_x, add_sub_cancel_right, ← mul_assoc, hinvF, one_mul] at hmul
      exact hmul
    have hy : y ∈ R := by
      have hsub1 := sub_mem (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩) (R.algebraMap_mem g.1.gamma)
      have hsub2 := sub_mem hsub1
        (mul_mem (R.algebraMap_mem ((g.1.alpha : K) * g.1.beta ^ p ^ n)) hx)
      have hmul := mul_mem (R.algebraMap_mem ((g.1.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1))) hsub2
      have hpowF : algebraMap K F ((g.1.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1)) *
          algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) = 1 := by
        rw [← map_mul, ← mul_pow, hinv, one_pow, map_one]
      rw [affineAlgHom_apply_y, add_sub_cancel_right, add_sub_cancel_right, ← mul_assoc,
        hpowF, one_mul] at hmul
      exact hmul
    rintro z (rfl | rfl)
    exacts [hx, hy]⟩

@[simp]
theorem hermitianAffineAut_apply_x (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) :
    hermitianAffineAut h hq g x = algebraMap K F g.1.alpha * x + algebraMap K F g.1.beta :=
  affineAlgHom_apply_x h hq g

@[simp]
theorem hermitianAffineAut_apply_y (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) :
    hermitianAffineAut h hq g y =
      algebraMap K F ((g.1.alpha : K) ^ (p ^ n + 1)) * y +
        algebraMap K F ((g.1.alpha : K) * g.1.beta ^ p ^ n) * x +
        algebraMap K F g.1.gamma :=
  affineAlgHom_apply_y h hq g

theorem hermitianAffineAut_mem (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) (g : HermitianExtGroup.hermitianSubgroup K p n) :
    hermitianAffineAut h hq g ∈ hermitianDecompositionGroup K p n x y :=
  ⟨g, hermitianAffineAut_apply_x h hq g, hermitianAffineAut_apply_y h hq g⟩

/-- **Faithfulness and isomorphism**: the three-parameter algebraic group
`HermitianExtGroup.hermitianSubgroup K p n` is canonically isomorphic to the automorphism
subgroup `hermitianDecompositionGroup K p n x y ≤ (F ≃ₐ[K] F)` (`arXiv:2504.15391`,
lines 31–47). -/
noncomputable def hermitianSubgroupEquivDecompositionGroup
    (h : IsHermitianCoordinates K (p ^ n) x y) (hq : 1 < p ^ n) :
    HermitianExtGroup.hermitianSubgroup K p n ≃* hermitianDecompositionGroup K p n x y := by
  let f : HermitianExtGroup.hermitianSubgroup K p n →* hermitianDecompositionGroup K p n x y :=
    { toFun g := ⟨hermitianAffineAut h hq g, hermitianAffineAut_mem h hq g⟩
      map_one' := by
        apply Subtype.ext
        refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
        rintro _ (rfl | rfl)
        · simp
        · simp [zero_pow (pow_ne_zero n (expChar_pos K p).ne')]
      map_mul' g₁ g₂ := by
        apply Subtype.ext
        refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
        rintro _ (rfl | rfl)
        · simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, hermitianAffineAut_apply_x,
            HermitianExtGroup.mul_alpha, HermitianExtGroup.mul_beta, Units.val_mul,
            map_add, map_mul, AlgEquiv.commutes]
          ring
        · simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, hermitianAffineAut_apply_y,
            hermitianAffineAut_apply_x, HermitianExtGroup.mul_alpha, HermitianExtGroup.mul_beta,
            HermitianExtGroup.mul_gamma, Units.val_mul, add_pow_expChar_pow, mul_pow,
            map_add, map_mul, map_pow, AlgEquiv.commutes]
          ring }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro g₁ g₂ heq
    have hx := congrArg (fun σ : hermitianDecompositionGroup K p n x y ↦ σ.1 x) heq
    have hy := congrArg (fun σ : hermitianDecompositionGroup K p n x y ↦ σ.1 y) heq
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hermitianAffineAut_apply_x,
      hermitianAffineAut_apply_y] at hx hy
    have ha : (g₁.1.alpha : K) = g₂.1.alpha := by
      by_contra hne
      have hlin : (algebraMap K F ((g₁.1.alpha : K) - g₂.1.alpha)) * x +
          algebraMap K F (g₁.1.beta - g₂.1.beta) = 0 := by
        simp only [map_sub]
        linear_combination hx
      have hzero : (g₁.1.alpha : K) - g₂.1.alpha ≠ 0 := sub_ne_zero.mpr hne
      have hx_alg : IsAlgebraic K x := by
        refine ⟨C ((g₁.1.alpha : K) - g₂.1.alpha) * X + C (g₁.1.beta - g₂.1.beta), ?_, ?_⟩
        · intro h0
          have hc := congrArg (fun P : K[X] ↦ P.coeff 1) h0
          simp [hzero] at hc
        · simpa using hlin
      exact h.transcendental_x hx_alg
    have hb : g₁.1.beta = g₂.1.beta := by
      rw [ha, add_right_inj] at hx
      exact (algebraMap K F).injective hx
    have hc : g₁.1.gamma = g₂.1.gamma := by
      rw [ha, hb, add_right_inj] at hy
      exact (algebraMap K F).injective hy
    exact Subtype.ext (HermitianExtGroup.ext (Units.ext ha) hb hc)
  · intro σ
    obtain ⟨g, hσx, hσy⟩ := σ.2
    refine ⟨g, Subtype.ext <|
      IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩
    rintro _ (rfl | rfl)
    · simp [f, hσx]
    · simp [f, hσy]

/-- Over `K = 𝔽_{q²}`, the three-parameter decomposition group `H(P_∞)` has order `q³(q² - 1)`
(`arXiv:2504.15391`, lines 39, 82). -/
theorem natCard_hermitianDecompositionGroup [Finite K]
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (hermitianDecompositionGroup K p n x y) = (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  rw [← Nat.card_congr (hermitianSubgroupEquivDecompositionGroup h hq).toEquiv,
    HermitianExtGroup.natCard_hermitianSubgroup hK]

/-- For every prime power `q > 1`, the order `q³(q² - 1)` of `H(P_∞)` strictly exceeds the
Suzuki group order `q²` (`arXiv:2504.15391`, lines 25, 82). -/
theorem suzuki_order_lt_hermitian [Finite K]
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2) :
    (p ^ n) ^ 2 < Nat.card (hermitianDecompositionGroup K p n x y) := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  rw [natCard_hermitianDecompositionGroup h hK]
  have h1 : 3 ≤ (p ^ n) ^ 2 - 1 := by
    have : 4 ≤ (p ^ n) ^ 2 := by nlinarith
    omega
  have hpos : 0 < (p ^ n) ^ 2 := pow_pos (by omega) 2
  have hpow3 : (p ^ n) ^ 3 = (p ^ n) ^ 2 * p ^ n := by ring
  rw [hpow3, mul_assoc]
  have hfac : 1 < p ^ n * ((p ^ n) ^ 2 - 1) := by nlinarith
  nlinarith

/-- The subgroup `H₁(P_∞)` inside `H(P_∞)` matches `TauCeti.hermitianTranslations` under
`hermitianSubgroupEquivDecompositionGroup`. -/
theorem map_hermitianSylowSubgroup_eq_translations (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) :
    (HermitianExtGroup.hermitianSylowSubgroup K p n).map
      (hermitianSubgroupEquivDecompositionGroup h hq).toMonoidHom =
      hermitianTranslationsSubgroup K p n x y := by
  ext σ
  simp only [Subgroup.mem_map, hermitianTranslationsSubgroup, Subgroup.mem_subgroupOf,
    MulEquiv.coe_toMonoidHom, TauCeti.mem_hermitianTranslations]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hg1 : g.1.alpha = 1 := HermitianExtGroup.mem_hermitianSylowSubgroup_iff.mp hg
    obtain ⟨_, hgb, hgc⟩ := HermitianExtGroup.mem_hermitianSubgroup_iff.mp g.2
    refine ⟨g.1.beta, g.1.gamma, hgb, hgc, ?_, ?_⟩
    · change hermitianAffineAut h hq g x = _
      simp [hg1]
    · change hermitianAffineAut h hq g y = _
      simp [hg1]
  · rintro ⟨a, b, ha, hb, hσx, hσy⟩
    let g : HermitianExtGroup.hermitianSubgroup K p n :=
      ⟨⟨1, a, b⟩, (HermitianExtGroup.mem_hermitianSubgroup_iff).mpr ⟨by simp, ha, hb⟩⟩
    refine ⟨g, HermitianExtGroup.mem_hermitianSylowSubgroup_iff.mpr rfl, Subtype.ext <|
      IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩
    rintro z (hz | hz)
    · rw [hz]
      change hermitianAffineAut h hq g x = σ.1 x
      simp [g, hσx]
    · rw [hz]
      change hermitianAffineAut h hq g y = σ.1 y
      simp [g, hσy]

/-- `hermitianTranslationsSubgroup K p n x y` is normal in
`hermitianDecompositionGroup K p n x y`. -/
theorem normal_hermitianTranslationsSubgroup (h : IsHermitianCoordinates K (p ^ n) x y)
    (hq : 1 < p ^ n) : (hermitianTranslationsSubgroup K p n x y).Normal := by
  let e := hermitianSubgroupEquivDecompositionGroup h hq
  rw [← map_hermitianSylowSubgroup_eq_translations h hq]
  refine ⟨fun g hg k ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hg
  refine ⟨e.symm k * u * (e.symm k)⁻¹,
    (inferInstance : (HermitianExtGroup.hermitianSylowSubgroup K p n).Normal).conj_mem
      u hu (e.symm k), ?_⟩
  simp [e]

/-- `TauCeti.hermitianTranslations` (inside `H(P_∞)`) is the **unique `p`-Sylow subgroup** of
`H(P_∞)`, of order `q³`, and the quotient `H(P_∞) / H₁(P_∞)` is cyclic of order `q² - 1`
(`arXiv:2504.15391`, lines 52–79). -/
theorem hermitianTranslations_sylow_and_cyclic_quotient [Finite K] [Fact p.Prime]
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2) :
    let H₁ := hermitianTranslationsSubgroup K p n x y
    have : H₁.Normal := normal_hermitianTranslationsSubgroup h
      ((Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card))
    Nat.card H₁ = (p ^ n) ^ 3 ∧
      (∀ P : Sylow p (hermitianDecompositionGroup K p n x y), (P : Subgroup _) = H₁) ∧
      IsCyclic (hermitianDecompositionGroup K p n x y ⧸ H₁) ∧
      Nat.card (hermitianDecompositionGroup K p n x y ⧸ H₁) = (p ^ n) ^ 2 - 1 := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  let H₁ := hermitianTranslationsSubgroup K p n x y
  have hH₁_norm : H₁.Normal := normal_hermitianTranslationsSubgroup h hq
  let e := hermitianSubgroupEquivDecompositionGroup h hq
  have : Finite (hermitianDecompositionGroup K p n x y) := Finite.of_equiv _ e.toEquiv
  have hmap : (HermitianExtGroup.hermitianSylowSubgroup K p n).map e.toMonoidHom = H₁ :=
    map_hermitianSylowSubgroup_eq_translations h hq
  have hcardH₁ : Nat.card H₁ = (p ^ n) ^ 3 := by
    let eSub : HermitianExtGroup.hermitianSylowSubgroup K p n ≃* H₁ :=
      (e.subgroupMap (HermitianExtGroup.hermitianSylowSubgroup K p n)).trans
        (MulEquiv.subgroupCongr hmap)
    rw [← Nat.card_congr eSub.toEquiv, HermitianExtGroup.natCard_hermitianSylowSubgroup hK]
  let qEquiv : (HermitianExtGroup.hermitianSubgroup K p n ⧸
      HermitianExtGroup.hermitianSylowSubgroup K p n) ≃*
      (hermitianDecompositionGroup K p n x y ⧸ H₁) :=
    QuotientGroup.congr (HermitianExtGroup.hermitianSylowSubgroup K p n) H₁ e hmap
  have hcyc := HermitianExtGroup.isCyclic_hermitianQuotient hK
  have : IsCyclic (HermitianExtGroup.hermitianSubgroup K p n ⧸
      HermitianExtGroup.hermitianSylowSubgroup K p n) := hcyc.1
  have hcardQ : Nat.card (hermitianDecompositionGroup K p n x y ⧸ H₁) = (p ^ n) ^ 2 - 1 := by
    rw [← Nat.card_congr qEquiv.toEquiv, hcyc.2]
  have hPgrp : IsPGroup p H₁ := by
    rw [IsPGroup.iff_card]
    refine ⟨3 * n, ?_⟩
    rw [hcardH₁, ← pow_mul]
    ring_nf
  have hnotdvd : ¬ p ∣ H₁.index := by
    rw [Subgroup.index_eq_card, hcardQ]
    have hp_dvd : p ∣ (p ^ n) ^ 2 := by
      have hn : n ≠ 0 := by rintro rfl; simp at hq
      exact dvd_pow (dvd_pow_self p hn) two_ne_zero
    intro hdiv
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_dvd hdiv
      rwa [Nat.sub_sub_self (Nat.one_le_pow 2 _ (by omega))] at hsub
    exact (Fact.out : p.Prime).not_dvd_one h1
  let S₁ : Sylow p (hermitianDecompositionGroup K p n x y) := hPgrp.toSylow hnotdvd
  have hS₁_eq : (S₁ : Subgroup _) = H₁ := rfl
  have hsylow : ∀ P : Sylow p (hermitianDecompositionGroup K p n x y), (P : Subgroup _) = H₁ := by
    intro P
    have huniq := Sylow.unique_of_normal S₁ hH₁_norm
    have hP : P = S₁ := (huniq.uniq P).trans (huniq.uniq S₁).symm
    rw [hP, hS₁_eq]
  exact ⟨hcardH₁, hsylow, isCyclic_of_surjective _ qEquiv.surjective, hcardQ⟩

end AffineAutomorphism

section InfinitePlaceAndFullAut

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Every nonzero constant `algebraMap K F c` has order `0` at any place `P` of `F / K`. -/
private theorem place_ord_algebraMap (P : Place K F) {c : K} (hc : c ≠ 0) :
    P.ord (algebraMap K F c) = 0 := by
  have hne : algebraMap K F c ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hval := P.valuation_eq_exp_neg_ord hne
  rw [P.isTrivialOn.eq_one c hc] at hval
  have h0 : WithZero.exp (0 : ℤ) = WithZero.exp (-P.ord (algebraMap K F c)) :=
    WithZero.exp_zero.trans hval
  have := WithZero.exp_inj.mp h0
  omega

/-- Ultrametric strict-dominance lemma: if `P.valuation b < P.valuation a`, then
`P.valuation (a + b) = P.valuation a`. -/
private theorem valuation_add_eq_left_of_lt (P : Place K F) {a b : F}
    (h : P.valuation b < P.valuation a) : P.valuation (a + b) = P.valuation a := by
  apply le_antisymm
  · exact (P.valuation.map_add a b).trans (max_le le_rfl h.le)
  · have ha : a = (a + b) - b := by ring
    have hle : P.valuation a ≤ max (P.valuation (a + b)) (P.valuation b) := by
      conv_lhs => rw [ha]
      exact P.valuation.map_sub (a + b) b
    rcases le_max_iff.mp hle with h1 | h2
    · exact h1
    · exact absurd (lt_of_lt_of_le h h2) (lt_irrefl _)

/-- Ultrametric sum bound: if every term in a finite sum has valuation `< B` (`0 < B`),
then the sum has valuation `< B`. -/
private theorem valuation_sum_lt {ι : Type*} (P : Place K F) (s : Finset ι) (f : ι → F)
    {B : WithZero (Multiplicative ℤ)} (hB : 0 < B) (hf : ∀ i ∈ s, P.valuation (f i) < B) :
    P.valuation (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (P.valuation.map_add _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a t)) ?_)
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Every element of `F` algebraic over `K` has order `0` at every place `P` of `F / K`. -/
private theorem place_ord_eq_zero_of_isAlgebraic (P : Place K F) {z : F}
    (halg : IsAlgebraic K z) : P.ord z = 0 := by
  have hint : IsIntegral K z := halg.isIntegral
  have hint_inv : IsIntegral K z⁻¹ := halg.inv.isIntegral
  have h1 : z ∈ P.integers :=
    P.mem_integers_of_isIntegral (fun r ↦ P.algebraMap_mem_integers r) hint
  have h2 : z⁻¹ ∈ P.integers :=
    P.mem_integers_of_isIntegral (fun r ↦ P.algebraMap_mem_integers r) hint_inv
  have ho1 : 0 ≤ P.ord z := P.mem_integers_iff_ord_nonneg.mp h1
  have ho2 : 0 ≤ P.ord z⁻¹ := P.mem_integers_iff_ord_nonneg.mp h2
  rw [P.ord_inv] at ho2
  omega

/-- **Unique place at infinity `P_∞`**: for Hermitian coordinates `y ^ q + y = x ^ (q + 1)` with
`q > 1`, `x` has a unique pole `P_∞`, which has `P_∞.degree = 1`, `P_∞.ord x = -q`, and
`P_∞.ord y = -(q + 1)`, and is also the unique pole of `y`. -/
theorem existsUnique_pole_x {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
    (hq : 1 < q) :
    ∃! P : Place K F, P.ord x < 0 := by
  classical
  have hF := h.isFunctionField
  have := h.finiteDimensional_adjoin_x
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hdeg := Divisor.degree_poles hF (Units.mk0 x hx0) h.transcendental_x
  rw [Units.val_mk0, h.finrank_adjoin_x hq] at hdeg
  have hpos_card : ∀ P ∈ (Divisor.poles hF (Units.mk0 x hx0)).support,
      (q : ℤ) ≤ (Divisor.poles hF (Units.mk0 x hx0)) P * P.degree := by
    intro P hP
    have hPord : P.ord x < 0 := by
      simpa using (Divisor.mem_support_poles_iff hF).mp hP
    have hmul := h.mul_ord_y_eq hq hPord
    have hcop : IsCoprime (q : ℤ) (q + 1) := ⟨-1, 1, by ring⟩
    have hdvd : (q : ℤ) ∣ -P.ord x := by
      rw [dvd_neg]
      exact hcop.dvd_of_dvd_mul_left ⟨P.ord y, hmul.symm⟩
    have hle_ord : (q : ℤ) ≤ -P.ord x := Int.le_of_dvd (by omega) hdvd
    have hcoeff : (Divisor.poles hF (Units.mk0 x hx0)) P = -P.ord x := by
      change (Divisor.poles hF (Units.mk0 x hx0)).coeff P = -P.ord x
      rw [Divisor.coeff_poles, Units.val_mk0, max_eq_left (by omega)]
    have hdeg1 : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
    rw [hcoeff]
    have : (1 : ℤ) ≤ P.degree := by exact_mod_cast hdeg1
    nlinarith
  have hsum : ∑ P ∈ (Divisor.poles hF (Units.mk0 x hx0)).support,
      (Divisor.poles hF (Units.mk0 x hx0)) P * P.degree = (q : ℤ) := by
    rw [← Divisor.degree_eq_sum_support, hdeg]
  have hcard_le : ((Divisor.poles hF (Units.mk0 x hx0)).support.card : ℤ) * q ≤ q := by
    calc ((Divisor.poles hF (Units.mk0 x hx0)).support.card : ℤ) * q
        = ∑ _P ∈ (Divisor.poles hF (Units.mk0 x hx0)).support, (q : ℤ) := by simp
      _ ≤ ∑ P ∈ (Divisor.poles hF (Units.mk0 x hx0)).support,
            (Divisor.poles hF (Units.mk0 x hx0)) P * P.degree := Finset.sum_le_sum hpos_card
      _ = q := hsum
  have hsupp_ne : (Divisor.poles hF (Units.mk0 x hx0)).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  have hcard_eq : (Divisor.poles hF (Units.mk0 x hx0)).support.card = 1 := by
    have h1 : 1 ≤ (Divisor.poles hF (Units.mk0 x hx0)).support.card :=
      Finset.one_le_card.mpr hsupp_ne
    have hq_pos : (0 : ℤ) < q := by omega
    have hle1 : ((Divisor.poles hF (Units.mk0 x hx0)).support.card : ℤ) ≤ 1 := by nlinarith
    omega
  obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp hcard_eq
  refine ⟨P₀, ?_, fun Q hQ ↦ ?_⟩
  · have hmem : P₀ ∈ (Divisor.poles hF (Units.mk0 x hx0)).support := by rw [hP₀]; simp
    simpa using (Divisor.mem_support_poles_iff hF).mp hmem
  · have hmem : Q ∈ (Divisor.poles hF (Units.mk0 x hx0)).support := by
      rw [Divisor.mem_support_poles_iff hF]; simpa using hQ
    rw [hP₀, Finset.mem_singleton] at hmem
    exact hmem

/-- Properties of the unique pole `P_∞` of `x`: `P_∞.degree = 1`, `P_∞.ord x = -q`,
`P_∞.ord y = -(q + 1)`, and `P_∞` is also the unique pole of `y`. -/
theorem pole_x_props {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
    (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0) :
    P.degree = 1 ∧ P.ord x = -(q : ℤ) ∧ P.ord y = -((q + 1 : ℕ) : ℤ) ∧
      ∀ Q : Place K F, Q ≠ P → 0 ≤ Q.ord x ∧ 0 ≤ Q.ord y := by
  classical
  have hF := h.isFunctionField
  have := h.finiteDimensional_adjoin_x
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have huniq := existsUnique_pole_x h hq
  have hP_only : ∀ Q : Place K F, Q ≠ P → 0 ≤ Q.ord x := by
    intro Q hQP
    by_contra hlt
    exact hQP (huniq.unique (not_le.mp hlt) hP)
  have hsupp : (Divisor.poles hF (Units.mk0 x hx0)).support = {P} := by
    ext Q
    rw [Divisor.mem_support_poles_iff hF, Finset.mem_singleton, Units.val_mk0]
    exact ⟨fun hQ ↦ huniq.unique hQ hP, fun hQP ↦ hQP ▸ hP⟩
  have hdeg := Divisor.degree_poles hF (Units.mk0 x hx0) h.transcendental_x
  rw [Units.val_mk0, h.finrank_adjoin_x hq, Divisor.degree_eq_sum_support, hsupp,
    Finset.sum_singleton] at hdeg
  have hcoeff : (Divisor.poles hF (Units.mk0 x hx0)) P = -P.ord x := by
    change (Divisor.poles hF (Units.mk0 x hx0)).coeff P = -P.ord x
    rw [Divisor.coeff_poles, Units.val_mk0, max_eq_left (by omega)]
  rw [hcoeff] at hdeg
  have hmul := h.mul_ord_y_eq hq hP
  have hcop : IsCoprime (q : ℤ) (q + 1) := ⟨-1, 1, by ring⟩
  have hdvd : (q : ℤ) ∣ -P.ord x := by
    rw [dvd_neg]
    exact hcop.dvd_of_dvd_mul_left ⟨P.ord y, hmul.symm⟩
  have hle_ord : (q : ℤ) ≤ -P.ord x := Int.le_of_dvd (by omega) hdvd
  have hdeg1 : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  have hdeg_eq : P.degree = 1 := by
    have : (1 : ℤ) ≤ P.degree := by exact_mod_cast hdeg1
    nlinarith
  have hord_x : P.ord x = -(q : ℤ) := by
    rw [hdeg_eq, Nat.cast_one, mul_one] at hdeg
    omega
  have hord_y : P.ord y = -((q + 1 : ℕ) : ℤ) := by
    rw [hord_x] at hmul
    push_cast
    nlinarith
  refine ⟨hdeg_eq, hord_x, hord_y, fun Q hQP ↦ ⟨hP_only Q hQP, ?_⟩⟩
  by_contra hlt
  have hQy : Q.ord y < 0 := not_le.mp hlt
  have hQy0 : y ≠ 0 := h.transcendental_y.ne_zero
  have hlt_pow : Q.ord (y ^ q) < Q.ord y := by
    rw [Q.ord_pow]
    have : (1 : ℤ) < q := by exact_mod_cast hq
    nlinarith
  have heq_ord : Q.ord (y ^ q + y) = Q.ord (y ^ q) := by
    rw [Q.ord_add_eq_min_of_ord_ne (pow_ne_zero q hQy0) hQy0 hlt_pow.ne, min_eq_left hlt_pow.le]
  rw [h.equation, Q.ord_pow, Q.ord_pow] at heq_ord
  have hQx := hP_only Q hQP
  nlinarith

/-- Nonzero elements of `F` with pairwise distinct orders at a place `P` are `K`-linearly
independent. -/
private theorem linearIndependent_of_distinct_ord (P : Place K F) {ι : Type*}
    {v : ι → F} (hv0 : ∀ i, v i ≠ 0) (hinj : Function.Injective (fun i ↦ P.ord (v i))) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hnot
  push Not at hnot
  let t : Finset ι := s.filter (fun i ↦ g i ≠ 0)
  have ht_ne : t.Nonempty := by
    obtain ⟨i, his, hgi⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hgi⟩⟩
  have hsum_t : ∑ i ∈ t, g i • v i = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset (fun i ↦ g i ≠ 0) s) ?_
    intro i his hnot_t
    have hg0 : g i = 0 := by
      by_contra hne
      exact hnot_t (Finset.mem_filter.mpr ⟨his, hne⟩)
    simp [hg0]
  obtain ⟨m, hm_mem, hm_min⟩ := t.exists_min_image (fun i ↦ P.ord (v i)) ht_ne
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hterm_ord : ∀ i ∈ t, P.ord (g i • v i) = P.ord (v i) := by
    intro i hi
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [Algebra.smul_def, P.ord_mul (by rwa [ne_eq, map_eq_zero]) (hv0 i),
      place_ord_algebraMap P hgi, zero_add]
  have hval_m : P.valuation (g m • v m) = WithZero.exp (-P.ord (v m)) := by
    rw [P.valuation_eq_exp_neg_ord (smul_ne_zero hgm (hv0 m)), hterm_ord m hm_mem]
  have hsum_rest_lt : P.valuation (∑ i ∈ t.erase m, g i • v i) < WithZero.exp (-P.ord (v m)) := by
    refine valuation_sum_lt P (t.erase m) (fun i ↦ g i • v i) WithZero.exp_pos fun i hi ↦ ?_
    have hit : i ∈ t := Finset.mem_of_mem_erase hi
    have hne_i : i ≠ m := Finset.ne_of_mem_erase hi
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hit).2
    rw [P.valuation_eq_exp_neg_ord (smul_ne_zero hgi (hv0 i)), hterm_ord i hit, WithZero.exp_lt_exp]
    have hle := hm_min i hit
    have hneq : P.ord (v m) ≠ P.ord (v i) := fun h ↦ hne_i (hinj h.symm)
    omega
  have heq_neg : g m • v m = -(∑ i ∈ t.erase m, g i • v i) := by
    have := Finset.add_sum_erase t (fun i ↦ g i • v i) hm_mem
    rw [hsum_t] at this
    exact eq_neg_of_add_eq_zero_left this
  have hval_eq : P.valuation (g m • v m) = P.valuation (∑ i ∈ t.erase m, g i • v i) := by
    rw [heq_neg, Valuation.map_neg]
  rw [hval_m] at hval_eq
  exact hsum_rest_lt.ne hval_eq.symm

/-- Every `f ∈ L((q² - 1) P_∞)` expands over the monomial basis `{x^i y^j | i + j < q}` with
every nonzero term having pole order bounded by `-P.ord f`. -/
private theorem exists_expand_hermitian_rr {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
    (hq : 1 < q) (hchar : (q : K) = 0) {P : Place K F} (hP : P.ord x < 0) :
    let S : Finset (Fin q × Fin q) := Finset.univ.filter (fun r ↦ r.1.1 + r.2.1 < q)
    let D : Divisor K F := ((q ^ 2 - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P
    ∀ f : F, f ≠ 0 → f ∈ riemannRochSpace D →
      ∃ c : S → K, f = ∑ r : S, c r • (x ^ r.1.1.1 * y ^ r.1.2.1) ∧
        ∀ r : S, c r ≠ 0 → P.ord f ≤ -((q * r.1.1.1 + (q + 1) * r.1.2.1 : ℕ) : ℤ) := by
  classical
  intro S D
  have hF := h.isFunctionField
  have hex : IsIntegrallyClosedIn K F := h.isIntegrallyClosedIn hq hchar
  obtain ⟨hPdeg, hPord_x, hPord_y, hQreg⟩ := pole_x_props h hq hP
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  let mon : S → F := fun r ↦ x ^ r.1.1.1 * y ^ r.1.2.1
  have hmon0 : ∀ r : S, mon r ≠ 0 := fun r ↦ mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hy0)
  have hmon_ord : ∀ r : S, P.ord (mon r) = -((q * r.1.1.1 + (q + 1) * r.1.2.1 : ℕ) : ℤ) := by
    intro r
    simp only [mon, P.ord_mul (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.ord_pow,
      hPord_x, hPord_y]
    push_cast
    ring
  have hmon_inj : Function.Injective (fun r : S ↦ P.ord (mon r)) := by
    intro r₁ r₂ heq
    dsimp only at heq
    rw [hmon_ord r₁, hmon_ord r₂] at heq
    have hnat : q * r₁.1.1.1 + (q + 1) * r₁.1.2.1 = q * r₂.1.1.1 + (q + 1) * r₂.1.2.1 := by omega
    have hmod : ∀ r : S, (q * r.1.1.1 + (q + 1) * r.1.2.1) % q = r.1.2.1 := fun r ↦ by
      have : q * r.1.1.1 + (q + 1) * r.1.2.1 = q * (r.1.1.1 + r.1.2.1) + r.1.2.1 := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt r.1.2.2]
    have hj : r₁.1.2.1 = r₂.1.2.1 := by rw [← hmod r₁, hnat, hmod r₂]
    have hi : r₁.1.1.1 = r₂.1.1.1 :=
      Nat.eq_of_mul_eq_mul_left (by omega) (by nlinarith : q * r₁.1.1.1 = q * r₂.1.1.1)
    exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
  have hmon_mem : ∀ r : S, mon r ∈ riemannRochSpace D := by
    intro r
    rw [mem_riemannRochSpace_zsmul_ofPoint_iff (hmon0 r)]
    refine ⟨?_, fun Q hQP ↦ ?_⟩
    · rw [hmon_ord r]
      have hsum_lt : r.1.1.1 + r.1.2.1 ≤ q - 1 := Nat.le_sub_one_of_lt (Finset.mem_filter.mp r.2).2
      have h1 : q * r.1.1.1 + (q + 1) * r.1.2.1 = q * (r.1.1.1 + r.1.2.1) + r.1.2.1 := by ring
      have h2 : r.1.2.1 ≤ q - 1 := Nat.le_sub_one_of_lt r.1.2.2
      have h3 : q * (q - 1) + (q - 1) = q ^ 2 - 1 := by
        zify [Nat.one_le_of_lt hq, Nat.one_le_pow 2 q (by omega)]; ring
      have hle : q * r.1.1.1 + (q + 1) * r.1.2.1 ≤ q ^ 2 - 1 := by nlinarith
      omega
    · have ⟨hQx, hQy⟩ := hQreg Q hQP
      simp only [mon, Q.ord_mul (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), Q.ord_pow]
      nlinarith
  have hS_card : 2 * S.card = q * (q + 1) := by
    have hbi : S.card = ∑ j : Fin q, (q - j.1) := by
      have hsplit : S = Finset.univ.biUnion (fun j : Fin q ↦
          (Finset.univ.filter (fun i : Fin q ↦ i.1 + j.1 < q)).map
            ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
        ext ⟨i, j⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, Prod.ext_iff]
        exact ⟨fun h ↦ ⟨j, i, h, rfl, rfl⟩, fun ⟨_, _, h, h1, h2⟩ ↦ h1 ▸ h2 ▸ h⟩
      rw [hsplit, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_map]
        have hcard_f : (Finset.univ.filter (fun i : Fin q ↦ i.1 + j.1 < q)).card =
            (Finset.range (q - j.1)).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (by omega)
          · intro _ _ _ _ h; exact Fin.ext h
          · intro k hk
            have hk' := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
        rw [hcard_f, Finset.card_range]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        obtain ⟨_, _, rfl⟩ := hr1
        obtain ⟨_, _, h2⟩ := hr2
        exact hne (Prod.mk.inj h2).2.symm
    rw [hbi, Fin.sum_univ_eq_sum_range (fun j ↦ q - j) q]
    have htri : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (m - j) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        have hshift : ∑ j ∈ Finset.range k, (k + 1 - (j + 1)) = ∑ j ∈ Finset.range k, (k - j) :=
          Finset.sum_congr rfl fun j _ ↦ by omega
        rw [hshift, Nat.sub_zero]
        nlinarith
    exact htri q
  have hdegD : Divisor.degree D = (q ^ 2 - 1 : ℕ) := by
    simp [D, Divisor.degree_ofPoint, hPdeg]
  have hgenus := h.two_mul_genus_eq hq hchar
  have hdimD : 2 * Divisor.dim D = q * (q + 1) := by
    have hle1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    have hle2 : 1 ≤ q := Nat.one_le_of_lt hq
    have hgZ : (2 * genus K F : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      zify [hle2] at hgenus
      exact hgenus
    have hhigh : 2 * (genus K F : ℤ) - 1 ≤ Divisor.degree D := by
      rw [hdegD]; zify [hle1]; nlinarith
    have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex hhigh
    rw [hdegD] at hrr
    have hrr2 : 2 * (Divisor.dim D : ℤ) = (q : ℤ) * ((q : ℤ) + 1) := by
      zify [hle1] at hrr; linarith
    exact_mod_cast hrr2
  have hli : LinearIndependent K (fun r : S ↦ (⟨mon r, hmon_mem r⟩ : riemannRochSpace D)) :=
    LinearIndependent.of_comp (riemannRochSpace D).subtype
      (linearIndependent_of_distinct_ord P hmon0 hmon_inj)
  have := finiteDimensional_riemannRochSpace hF D
  have hspan_top : Submodule.span K
      (Set.range fun r : S ↦ (⟨mon r, hmon_mem r⟩ : riemannRochSpace D)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe]
    have hdim_eq : Module.finrank K (riemannRochSpace D) = Divisor.dim D := (Divisor.dim_def D).symm
    omega
  intro f hf0 hfD
  have hmem_span : (⟨f, hfD⟩ : riemannRochSpace D) ∈
      Submodule.span K (Set.range fun r : S ↦ (⟨mon r, hmon_mem r⟩ : riemannRochSpace D)) := by
    rw [hspan_top]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  refine ⟨c, ?_, ?_⟩
  · have hval := congrArg Subtype.val hc
    simpa [Finsupp.sum_fintype, mon] using hval.symm
  · intro r hcr
    rw [← hmon_ord r]
    by_contra hlt
    push Not at hlt
    let t := Finset.univ.filter (fun u : S ↦ c u ≠ 0)
    have ht_ne : t.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩⟩
    obtain ⟨m, hm_mem, hm_min⟩ := t.exists_min_image (fun u : S ↦ P.ord (mon u)) ht_ne
    have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hmf : P.ord (mon m) < P.ord f :=
      (hm_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩)).trans_lt hlt
    have hf_eq : f = ∑ u ∈ t, c u • mon u := by
      have hval : (∑ u : S, c u • mon u) = f := by
        simpa [Finsupp.sum_fintype, mon] using congrArg Subtype.val hc
      rw [← hval]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
      have : c u = 0 := by
        by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [this]
    have hval_m : P.valuation (c m • mon m) = WithZero.exp (-P.ord (mon m)) := by
      rw [P.valuation_eq_exp_neg_ord (smul_ne_zero hcm (hmon0 m)),
        Algebra.smul_def, P.ord_mul (by simp [hcm]) (hmon0 m),
        place_ord_algebraMap P hcm, zero_add]
    have hval_rest :
        P.valuation (∑ u ∈ t.erase m, c u • mon u) < WithZero.exp (-P.ord (mon m)) := by
      refine valuation_sum_lt P (t.erase m) (fun u ↦ c u • mon u) WithZero.exp_pos fun u hu ↦ ?_
      have hut : u ∈ t := Finset.mem_of_mem_erase hu
      have hne_u : u ≠ m := Finset.ne_of_mem_erase hu
      have hcu : c u ≠ 0 := (Finset.mem_filter.mp hut).2
      rw [P.valuation_eq_exp_neg_ord (smul_ne_zero hcu (hmon0 u)),
        Algebra.smul_def, P.ord_mul (by simp [hcu]) (hmon0 u),
        place_ord_algebraMap P hcu, zero_add, WithZero.exp_lt_exp]
      have hle := hm_min u hut
      have hneq : P.ord (mon m) ≠ P.ord (mon u) := fun h ↦ hne_u (hmon_inj h.symm)
      omega
    have hval_f : P.valuation f = WithZero.exp (-P.ord (mon m)) := by
      rw [hf_eq, ← Finset.add_sum_erase t (fun u ↦ c u • mon u) hm_mem,
        valuation_add_eq_left_of_lt P (by rw [hval_m]; exact hval_rest), hval_m]
    rw [P.valuation_eq_exp_neg_ord hf0, WithZero.exp_inj] at hval_f
    omega

/-- **Decomposition group characterization**: over `K = 𝔽_{q²}`, `hermitianDecompositionGroup`
equals the full stabilizer `MulAction.stabilizer (F ≃ₐ[K] F) P_∞` of the unique infinite place
`P_∞` (`arXiv:2504.15391`, lines 31–39). -/
theorem hermitianDecompositionGroup_eq_stabilizer [Finite K]
    {p n : ℕ} [ExpChar K p] {x y : F} (h : IsHermitianCoordinates K (p ^ n) x y)
    (hK : Nat.card K = (p ^ n) ^ 2) {P : Place K F} (hP : P.ord x < 0) :
    hermitianDecompositionGroup K p n x y = MulAction.stabilizer (F ≃ₐ[K] F) P := by
  classical
  set q := p ^ n with hqdef
  have hq : 1 < q := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hchar : (q : K) = 0 := by
    rw [hqdef, Nat.cast_pow]
    cases ‹ExpChar K p› with
    | zero => simp [hqdef] at hq
    | prime _ =>
      have hn : n ≠ 0 := by rintro rfl; simp [hqdef] at hq
      rw [CharP.cast_eq_zero, zero_pow hn]
  have huniq := existsUnique_pole_x h hq
  obtain ⟨_, hPord_x, hPord_y, hQreg⟩ := pole_x_props h hq hP
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  ext σ
  constructor
  · intro hσ
    change σ • P = P
    apply huniq.unique _ hP
    obtain ⟨g, hσx, _⟩ := (hermitianDecompositionGroup K p n x y).inv_mem hσ
    rw [Place.ord_smul, ← AlgEquiv.aut_inv, hσx]
    have hlt : P.ord (algebraMap K F g.1.alpha * x) < P.ord (algebraMap K F g.1.beta) := by
      rw [P.ord_mul (by simp [g.1.alpha.ne_zero]) hx0,
        place_ord_algebraMap P g.1.alpha.ne_zero, zero_add, hPord_x]
      rcases eq_or_ne g.1.beta 0 with hb0 | hb0
      · simp [hb0]; omega
      · rw [place_ord_algebraMap P hb0]; omega
    rcases eq_or_ne g.1.beta 0 with hb0 | hb0
    · simp only [hb0, map_zero, add_zero]
      rw [P.ord_mul (by simp [g.1.alpha.ne_zero]) hx0,
        place_ord_algebraMap P g.1.alpha.ne_zero, zero_add]
      exact hP
    · rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero (by simp [g.1.alpha.ne_zero]) hx0)
        (by simp [hb0]) hlt.ne, min_eq_left hlt.le,
        P.ord_mul (by simp [g.1.alpha.ne_zero]) hx0,
        place_ord_algebraMap P g.1.alpha.ne_zero, zero_add]
      exact hP
  · intro hσ
    change σ • P = P at hσ
    have hexpand := exists_expand_hermitian_rr h hq hchar hP
    let S : Finset (Fin q × Fin q) := Finset.univ.filter (fun r ↦ r.1.1 + r.2.1 < q)
    let p00 : S := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [S]; omega⟩
    let p10 : S := ⟨(⟨1, hq⟩, ⟨0, by omega⟩), by simp [S, hq]⟩
    let p01 : S := ⟨(⟨0, by omega⟩, ⟨1, hq⟩), by simp [S, hq]⟩
    have hσx_ord_P : P.ord (σ x) = -(q : ℤ) := by
      have := Place.ord_smul_apply σ P x; rw [hσ] at this; rw [this, hPord_x]
    have hσy_ord_P : P.ord (σ y) = -((q + 1 : ℕ) : ℤ) := by
      have := Place.ord_smul_apply σ P y; rw [hσ] at this; rw [this, hPord_y]
    have hσ_reg : ∀ Q : Place K F, Q ≠ P → 0 ≤ Q.ord (σ x) ∧ 0 ≤ Q.ord (σ y) := by
      intro Q hQP
      have hne : σ⁻¹ • Q ≠ P := fun heq ↦ hQP (by
        calc Q = σ • (σ⁻¹ • Q) := by simp
          _ = σ • P := by rw [heq]
          _ = P := hσ)
      have hx' := Place.ord_smul_apply σ (σ⁻¹ • Q) x
      have hy' := Place.ord_smul_apply σ (σ⁻¹ • Q) y
      simp only [smul_inv_smul] at hx' hy'
      rw [hx', hy']
      exact hQreg _ hne
    have hσx_D : σ x ∈ riemannRochSpace
        (((q ^ 2 - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P) := by
      rw [mem_riemannRochSpace_zsmul_ofPoint_iff (by simp [hx0])]
      refine ⟨?_, fun Q hQP ↦ (hσ_reg Q hQP).1⟩
      rw [hσx_ord_P]
      have : q + 1 ≤ q ^ 2 := by nlinarith
      omega
    have hσy_D : σ y ∈ riemannRochSpace
        (((q ^ 2 - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P) := by
      rw [mem_riemannRochSpace_zsmul_ofPoint_iff (by simp [hy0])]
      refine ⟨?_, fun Q hQP ↦ (hσ_reg Q hQP).2⟩
      rw [hσy_ord_P]
      have : q + 2 ≤ q ^ 2 := by nlinarith
      omega
    obtain ⟨cx, hcx_eq, hcx_ord⟩ := hexpand (σ x) (by simp [hx0]) hσx_D
    obtain ⟨cy, hcy_eq, hcy_ord⟩ := hexpand (σ y) (by simp [hy0]) hσy_D
    have hne10_00 : p10 ≠ p00 := fun heq ↦ by
      have := congrArg (fun r : S ↦ r.1.1.1) heq; simp [p10, p00] at this
    have hne01_10 : p01 ≠ p10 := fun heq ↦ by
      have := congrArg (fun r : S ↦ r.1.1.1) heq; simp [p01, p10] at this
    have hne01_00 : p01 ≠ p00 := fun heq ↦ by
      have := congrArg (fun r : S ↦ r.1.2.1) heq; simp [p01, p00] at this
    have hσx_form : σ x = algebraMap K F (cx p10) * x + algebraMap K F (cx p00) := by
      rw [hcx_eq]
      have hpair : ∑ r : S, cx r • (x ^ r.1.1.1 * y ^ r.1.2.1) =
          cx p10 • (x ^ p10.1.1.1 * y ^ p10.1.2.1) + cx p00 • (x ^ p00.1.1.1 * y ^ p00.1.2.1) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({p10, p00} : Finset S))]
        · exact Finset.sum_pair hne10_00
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          by_cases hcr : cx r = 0
          · simp [hcr]
          · exfalso
            have hord := hcx_ord r hcr
            rw [hσx_ord_P] at hord
            have hle : q * r.1.1.1 + (q + 1) * r.1.2.1 ≤ q := by omega
            have hj0 : r.1.2.1 = 0 := by nlinarith
            have hi1 : r.1.1.1 ≤ 1 := by nlinarith
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with hi0 | hi1'
            · exact hr.2 (Subtype.ext (Prod.ext (Fin.ext hi0) (Fin.ext hj0)))
            · exact hr.1 (Subtype.ext (Prod.ext (Fin.ext hi1') (Fin.ext hj0)))
      rw [hpair]
      simp [p10, p00, Algebra.smul_def]
    have hα_ne : cx p10 ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, zero_add] at hσx_form
      have hord := hσx_ord_P
      rw [hσx_form] at hord
      rcases eq_or_ne (cx p00) 0 with hb0 | hb0
      · simp [hb0] at hord; omega
      · rw [place_ord_algebraMap P hb0] at hord; omega
    have hσy_form : σ y = algebraMap K F (cy p01) * y + algebraMap K F (cy p10) * x +
        algebraMap K F (cy p00) := by
      rw [hcy_eq]
      have htriple : ∑ r : S, cy r • (x ^ r.1.1.1 * y ^ r.1.2.1) =
          cy p01 • (x ^ p01.1.1.1 * y ^ p01.1.2.1) +
            cy p10 • (x ^ p10.1.1.1 * y ^ p10.1.2.1) +
            cy p00 • (x ^ p00.1.1.1 * y ^ p00.1.2.1) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({p01, p10, p00} : Finset S))]
        · rw [Finset.sum_insert (by simp [hne01_10, hne01_00]),
            Finset.sum_pair hne10_00, add_assoc]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          by_cases hcr : cy r = 0
          · simp [hcr]
          · exfalso
            have hord := hcy_ord r hcr
            rw [hσy_ord_P] at hord
            have hle : q * r.1.1.1 + (q + 1) * r.1.2.1 ≤ q + 1 := by omega
            have hj1 : r.1.2.1 ≤ 1 := by nlinarith
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with hj0 | hj1'
            · have hi1 : r.1.1.1 ≤ 1 := by nlinarith
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with hi0 | hi1'
              · exact hr.2.2 (Subtype.ext (Prod.ext (Fin.ext hi0) (Fin.ext hj0)))
              · exact hr.2.1 (Subtype.ext (Prod.ext (Fin.ext hi1') (Fin.ext hj0)))
            · have hi0 : r.1.1.1 = 0 := by nlinarith
              exact hr.1 (Subtype.ext (Prod.ext (Fin.ext hi0) (Fin.ext hj1')))
      rw [htriple]
      simp [p01, p10, p00, Algebra.smul_def, add_assoc]
    -- Compare coefficients in `(σ y)^q + σ y = (σ x)^{q + 1}` via distinct `P_∞`-orders.
    have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
    have heq_aut : (σ y) ^ q + σ y = (σ x) ^ (q + 1) := by
      have := congrArg σ h.equation
      simpa [map_add, map_pow] using this
    rw [hσx_form, hσy_form] at heq_aut
    set α := cx p10
    set β := cx p00
    set c := cy p01
    set d := cy p10
    set γ := cy p00
    have hbasis_li : LinearIndependent K (![1, x, y, x ^ q, x ^ (q + 1)] : Fin 5 → F) := by
      refine linearIndependent_of_distinct_ord P ?_ ?_
      · intro i; fin_cases i <;> simp [hx0, hy0]
      · have hords : ∀ k : Fin 5, -P.ord (![1, x, y, x ^ q, x ^ (q + 1)] k) =
            ![0, (q : ℤ), ((q + 1 : ℕ) : ℤ), ((q ^ 2 : ℕ) : ℤ),
              ((q * (q + 1) : ℕ) : ℤ)] k := by
          intro k
          fin_cases k
          · simp
          · simp [hPord_x]
          · simp [hPord_y]
          · simp [P.ord_pow, hPord_x, sq]
          · simp [P.ord_pow, hPord_x]; ring
        have hmono : StrictMono (fun k : Fin 5 ↦ -P.ord (![1, x, y, x ^ q, x ^ (q + 1)] k)) :=
          Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
            rw [hords, hords]
            fin_cases k <;> simp <;> nlinarith
        intro i j hij
        exact hmono.injective (by dsimp only at hij ⊢; rw [hij])
    have hcomb : ((γ ^ q + γ - β ^ (q + 1)) • (1 : F) +
        (d - α * β ^ q) • x +
        (c - c ^ q) • y +
        (d ^ q - α ^ q * β) • x ^ q +
        (c ^ q - α ^ (q + 1)) • x ^ (q + 1)) = 0 := by
      simp only [hqdef, add_pow_expChar_pow, mul_pow, pow_succ] at heq_aut ⊢
      have heq_y : y ^ p ^ n = x ^ p ^ n * x - y := by
        have := h.equation; rw [pow_succ] at this; linear_combination this
      simp only [Algebra.smul_def, map_sub, map_add, map_mul, map_pow, mul_one]
      rw [← hqdef] at heq_y ⊢
      linear_combination heq_aut - (algebraMap K F c) ^ q * heq_y
    have hcoeff : ∀ i : Fin 5,
        (![γ ^ q + γ - β ^ (q + 1), d - α * β ^ q, c - c ^ q,
          d ^ q - α ^ q * β, c ^ q - α ^ (q + 1)] : Fin 5 → K) i = 0 := by
      refine Fintype.linearIndependent_iff.mp hbasis_li _ ?_
      simpa [Fin.sum_univ_five, add_assoc] using hcomb
    have hγ_eq : γ ^ q + γ = β ^ (q + 1) := sub_eq_zero.mp (hcoeff 0)
    have hd_eq : d = α * β ^ q := sub_eq_zero.mp (hcoeff 1)
    have hc_eq : c = α ^ (q + 1) :=
      (sub_eq_zero.mp (hcoeff 2)).trans (sub_eq_zero.mp (hcoeff 4))
    refine ⟨⟨⟨Units.mk0 α hα_ne, β, γ⟩,
      (HermitianExtGroup.mem_hermitianSubgroup_iff_of_natCard hK).mpr hγ_eq⟩, ?_, ?_⟩
    · simpa using hσx_form
    · simpa [hc_eq, hd_eq] using hσy_form

/-- `x / y` is transcendental over `K` (since `P_∞.ord (x / y) = 1 ≠ 0`). -/
private theorem transcendental_div_y {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) : Transcendental K (x / y) := by
  obtain ⟨P, hP, _⟩ := existsUnique_pole_x h hq
  obtain ⟨_, hPord_x, hPord_y, _⟩ := pole_x_props h hq hP
  intro halg
  have hord := place_ord_eq_zero_of_isAlgebraic P halg
  rw [P.ord_div h.transcendental_x.ne_zero h.transcendental_y.ne_zero, hPord_x, hPord_y] at hord
  omega

private noncomputable def involutionAlgHom {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) : F →ₐ[K] F :=
  let φ : K⟮x⟯ →ₐ[K] F := h.transcendental_x.algHomAdjoin (transcendental_div_y h hq)
  have hinv_eq : (1 / y) ^ q + (1 / y) = (x / y) ^ (q + 1) := by
    have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
    have heq := h.equation
    rw [pow_succ] at heq
    rw [one_div, inv_pow, div_pow, pow_succ, pow_succ]
    field_simp [hy0]
    linear_combination heq
  have heval : (minpoly K⟮x⟯ y).eval₂ φ (1 / y) = 0 := by
    simpa [h.minpoly_adjoin_x hq, sub_eq_zero, eval₂_pow, φ,
      Transcendental.algHomAdjoin_gen] using hinv_eq
  (AdjoinRoot.liftAlgHom _ φ (1 / y) heval).comp
    ((adjoinRootEquiv h).symm.restrictScalars K).toAlgHom

private theorem involutionAlgHom_apply_x {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    involutionAlgHom h hq x = x / y := by
  have hgen : algebraMap K⟮x⟯ F (IntermediateField.AdjoinSimple.gen K x) = x :=
    IntermediateField.AdjoinSimple.algebraMap_gen K x
  have h1 : involutionAlgHom h hq (algebraMap K⟮x⟯ F (IntermediateField.AdjoinSimple.gen K x)) =
      h.transcendental_x.algHomAdjoin (transcendental_div_y h hq)
        (IntermediateField.AdjoinSimple.gen K x) := by
    rw [← (adjoinRootEquiv h).commutes]
    simp [involutionAlgHom, AdjoinRoot.algebraMap_eq]
  rwa [hgen, Transcendental.algHomAdjoin_gen] at h1

private theorem involutionAlgHom_apply_y {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    involutionAlgHom h hq y = 1 / y := by
  have h1 : involutionAlgHom h hq (adjoinRootEquiv h (AdjoinRoot.root _)) = 1 / y := by
    simp [involutionAlgHom]
  rwa [adjoinRootEquiv_root h] at h1

/-- **The involution `ζ ∈ Aut(Herm / F_{q²})`** (`arXiv:2504.15391`, line 81):
`ζ(x) = x / y`, `ζ(y) = 1 / y` (in paper notation: `ζ(y) = y / z`, `ζ(z) = 1 / z`). -/
noncomputable def hermitianInvolution {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) : F ≃ₐ[K] F :=
  AlgEquiv.ofBijective (involutionAlgHom h hq) ⟨(involutionAlgHom h hq).injective, by
    rw [← AlgHom.fieldRange_eq_top, eq_top_iff, ← h.adjoin_eq_top,
      IntermediateField.adjoin_le_iff]
    set R := (involutionAlgHom h hq).fieldRange
    have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
    have hy_mem : y ∈ R := by
      have h1 : 1 / y ∈ R :=
        involutionAlgHom_apply_y h hq ▸ AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩
      simpa using inv_mem h1
    have hx_mem : x ∈ R := by
      have h1 : x / y ∈ R :=
        involutionAlgHom_apply_x h hq ▸ AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
      have h2 := mul_mem h1 hy_mem
      rwa [div_mul_cancel₀ _ hy0] at h2
    rintro z (rfl | rfl)
    exacts [hx_mem, hy_mem]⟩

@[simp]
theorem hermitianInvolution_apply_x {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    hermitianInvolution h hq x = x / y :=
  involutionAlgHom_apply_x h hq

@[simp]
theorem hermitianInvolution_apply_y {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    hermitianInvolution h hq y = 1 / y :=
  involutionAlgHom_apply_y h hq

/-- `ζ` is an involution (`ζ * ζ = 1`). -/
theorem hermitianInvolution_sq {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    hermitianInvolution h hq * hermitianInvolution h hq = 1 := by
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro _ (rfl | rfl)
  · simp [hy0]
  · simp

/-- Any affine degree-1 place `Q ≠ P_∞` over `K = 𝔽_{q²}` translates to a place with positive
orders on both `x` and `y` via a unique Hermitian translation `σ_{a, b}`. -/
private theorem exists_translation_smul_ord_pos [Finite K] {p n : ℕ} [ExpChar K p] {x y : F}
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2)
    {Pinf Q : Place K F} (hPinf : Pinf.ord x < 0) (hQdeg : Q.degree = 1) (hQinf : Q ≠ Pinf) :
    have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
    ∃ (a b : K) (ha : a ^ (p ^ n) ^ 2 = a) (hb : b ^ p ^ n + b = a ^ (p ^ n + 1)),
      0 < (h.translation hq ha hb • Q).ord x ∧ 0 < (h.translation hq ha hb • Q).ord y := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have := Fintype.ofFinite K
  have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card a
  obtain ⟨_, _, _, hQreg⟩ := pole_x_props h hq hPinf
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  have ⟨hQx_reg, hQy_reg⟩ := hQreg Q hQinf
  have hx_int : x ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hQx_reg
  have hy_int : y ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr hQy_reg
  obtain ⟨a, ha⟩ :=
    (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one Q).mp hQdeg x hx_int
  obtain ⟨b, hb⟩ :=
    (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one Q).mp hQdeg y hy_int
  have hab : b ^ p ^ n + b = a ^ (p ^ n + 1) := by
    have hres_eq : (IsLocalRing.residue Q.integers ⟨y, hy_int⟩) ^ p ^ n +
        IsLocalRing.residue Q.integers ⟨y, hy_int⟩ =
        (IsLocalRing.residue Q.integers ⟨x, hx_int⟩) ^ (p ^ n + 1) := by
      have := congrArg (IsLocalRing.residue Q.integers)
        (Subtype.ext h.equation : (⟨y, hy_int⟩ : Q.integers) ^ p ^ n + ⟨y, hy_int⟩ =
          ⟨x, hx_int⟩ ^ (p ^ n + 1))
      simpa only [map_add, map_pow] using this
    have hrx : IsLocalRing.residue Q.integers ⟨x, hx_int⟩ = algebraMap K Q.ResidueField a := by
      rw [Q.algebraMap_residueField, ← sub_eq_zero, ← map_sub]
      exact Q.residue_eq_zero_iff_valuation_lt_one.mpr ha
    have hry : IsLocalRing.residue Q.integers ⟨y, hy_int⟩ = algebraMap K Q.ResidueField b := by
      rw [Q.algebraMap_residueField, ← sub_eq_zero, ← map_sub]
      exact Q.residue_eq_zero_iff_valuation_lt_one.mpr hb
    rw [hrx, hry, ← map_pow, ← map_pow, ← map_add] at hres_eq
    exact (algebraMap K Q.ResidueField).injective hres_eq
  refine ⟨a, b, hpow a, hab, ?_, ?_⟩
  · have hτinv : (h.translation hq (hpow a) hab).symm =
        h.translation hq (neg_pow_pow_sq_eq_neg (hpow a))
          (pow_pow_add_pow_eq_neg_pow_succ (hpow a) hab) := by
      rw [← AlgEquiv.aut_inv]
      exact h.translation_inv hq (hpow a) hab
    have hval : (h.translation hq (hpow a) hab • Q).valuation x < 1 := by
      rw [Place.valuation_smul, hτinv, h.translation_apply_x]
      simpa [map_neg, sub_eq_add_neg] using ha
    exact ((h.translation hq (hpow a) hab • Q).valuation_lt_one_iff_ord_pos hx0).mp hval
  · have hτinv : (h.translation hq (hpow a) hab).symm =
        h.translation hq (neg_pow_pow_sq_eq_neg (hpow a))
          (pow_pow_add_pow_eq_neg_pow_succ (hpow a) hab) := by
      rw [← AlgEquiv.aut_inv]
      exact h.translation_inv hq (hpow a) hab
    have hval : (h.translation hq (hpow a) hab • Q).valuation y < 1 := by
      rw [Place.valuation_smul, hτinv, h.translation_apply_y]
      have heq_y : y + algebraMap K F ((-a) ^ p ^ n) * x + algebraMap K F (b ^ p ^ n) =
          (y - algebraMap K F b) - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a) := by
        rw [TauCeti.neg_pow_expChar_pow]
        have habF := congrArg (algebraMap K F) hab
        simp only [map_add, map_mul, map_pow, map_neg, pow_succ] at habF ⊢
        linear_combination habF
      rw [heq_y]
      have hterm2 : Q.valuation (algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) < 1 := by
        rw [map_mul]
        rcases eq_or_ne (a ^ p ^ n) 0 with haq0 | haq0
        · simp [haq0]
        · rw [Q.isTrivialOn.eq_one _ haq0, one_mul]
          exact ha
      exact (Q.valuation.map_sub _ _).trans_lt (max_lt hb hterm2)
    exact ((h.translation hq (hpow a) hab • Q).valuation_lt_one_iff_ord_pos hy0).mp hval

/-- **Full automorphism group order of the Hermitian function field** (`arXiv:2504.15391`,
line 31; Stichtenoth §6.4): over `K = 𝔽_{q²}`,
`Nat.card (F ≃ₐ[K] F) = q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1)`. -/
theorem natCard_aut_hermitian [Finite K] {p n : ℕ} [ExpChar K p] {x y : F}
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (F ≃ₐ[K] F) = (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) * ((p ^ n) ^ 3 + 1) := by
  classical
  set q := p ^ n with hqdef
  have hq : 1 < q := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hF := h.isFunctionField
  have := Fintype.ofFinite K
  have hpow (a : K) : a ^ q ^ 2 = a := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card a
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  obtain ⟨Pinf, hPinf, _⟩ := existsUnique_pole_x h hq
  obtain ⟨hPdeg, hPord_x, hPord_y, hQreg⟩ := pole_x_props h hq hPinf
  let ζ := hermitianInvolution h hq
  have hζ_symm : ζ.symm = ζ := by
    rw [← AlgEquiv.aut_inv, inv_eq_iff_mul_eq_one]
    exact hermitianInvolution_sq h hq
  let P0 : Place K F := ζ • Pinf
  have hP0_deg : P0.degree = 1 := by rw [Place.degree_smul, hPdeg]
  have hP0_ord_x : P0.ord x = 1 := by
    rw [Place.ord_smul, hζ_symm, hermitianInvolution_apply_x, Pinf.ord_div hx0 hy0,
      hPord_x, hPord_y]
    omega
  have hP0_ord_y : P0.ord y = q + 1 := by
    rw [Place.ord_smul, hζ_symm, hermitianInvolution_apply_y, Pinf.ord_div one_ne_zero hy0,
      Pinf.ord_one, hPord_y]
    omega
  -- `P0` is the unique place with `Q.ord x > 0` and `Q.ord y > 0` (since `deg(zeros y) = q + 1`).
  have hP0_unique : ∀ Q : Place K F, 0 < Q.ord x → 0 < Q.ord y → Q = P0 := by
    intro Q hQx hQy
    have hdeg_zeros : Divisor.degree (Divisor.zeros hF (Units.mk0 y hy0)) = q + 1 := by
      rw [Divisor.degree_zeros_eq_degree_poles hF (Units.mk0 y hy0)]
      have hsupp_y : (Divisor.poles hF (Units.mk0 y hy0)).support = {Pinf} := by
        ext R
        rw [Divisor.mem_support_poles_iff hF, Finset.mem_singleton, Units.val_mk0]
        refine ⟨fun hR ↦ ?_, fun hR ↦ hR ▸ by omega⟩
        by_contra hne
        exact (not_le_of_gt hR) (hQreg R hne).2
      rw [Divisor.degree_eq_sum_support, hsupp_y, Finset.sum_singleton]
      change (Divisor.poles hF (Units.mk0 y hy0)).coeff Pinf * Pinf.degree = q + 1
      rw [Divisor.coeff_poles, Units.val_mk0, hPord_y, hPdeg]
      have : (0 : ℤ) ≤ q + 1 := by omega
      simp [max_eq_left this]
    have hP0_mem : P0 ∈ (Divisor.zeros hF (Units.mk0 y hy0)).support := by
      rw [Divisor.mem_support_zeros_iff hF]; simpa using (by omega : 0 < P0.ord y)
    have hQ_mem : Q ∈ (Divisor.zeros hF (Units.mk0 y hy0)).support := by
      rw [Divisor.mem_support_zeros_iff hF]; simpa using hQy
    by_contra hQP0
    have hsub : ({P0, Q} : Finset (Place K F)) ⊆
        (Divisor.zeros hF (Units.mk0 y hy0)).support := by
      intro R hR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl <;> assumption
    have hle : ∑ R ∈ ({P0, Q} : Finset (Place K F)),
        (Divisor.zeros hF (Units.mk0 y hy0)) R * R.degree ≤
        Divisor.degree (Divisor.zeros hF (Units.mk0 y hy0)) := by
      rw [Divisor.degree_eq_sum_support]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun R hR _ ↦ ?_
      change 0 ≤ (Divisor.zeros hF (Units.mk0 y hy0)).coeff R * R.degree
      rw [Divisor.coeff_zeros, Units.val_mk0]
      positivity
    rw [Finset.sum_pair (Ne.symm hQP0), hdeg_zeros] at hle
    have hc0 : (Divisor.zeros hF (Units.mk0 y hy0)) P0 = q + 1 := by
      change (Divisor.zeros hF (Units.mk0 y hy0)).coeff P0 = q + 1
      rw [Divisor.coeff_zeros, Units.val_mk0, hP0_ord_y, max_eq_left (by omega)]
    have hcQ : 0 < (Divisor.zeros hF (Units.mk0 y hy0)) Q := by
      change 0 < (Divisor.zeros hF (Units.mk0 y hy0)).coeff Q
      rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left (by omega)]
      exact hQy
    have hdegQ : 1 ≤ Q.degree := Q.one_le_degree_of_isFunctionField hF
    rw [hc0, hP0_deg, Nat.cast_one, mul_one] at hle
    have : (1 : ℤ) ≤ Q.degree := by exact_mod_cast hdegQ
    nlinarith
  let ratPlaces : Set (Place K F) := { Q | Q.degree = 1 }
  have horb_eq : MulAction.orbit (F ≃ₐ[K] F) Pinf = ratPlaces := by
    ext Q
    constructor
    · rintro ⟨σ, rfl⟩
      change (σ • Pinf).degree = 1
      rw [Place.degree_smul, hPdeg]
    · intro hQdeg
      change Q.degree = 1 at hQdeg
      by_cases hQinf : Q = Pinf
      · rw [hQinf]
        exact MulAction.mem_orbit_self Pinf
      · obtain ⟨a, b, ha, hb, hordx, hordy⟩ :=
          exists_translation_smul_ord_pos h hK hPinf hQdeg hQinf
        have hτQ_eq : h.translation hq ha hb • Q = P0 := hP0_unique _ hordx hordy
        refine ⟨(h.translation hq ha hb)⁻¹ * ζ, ?_⟩
        change ((h.translation hq ha hb)⁻¹ * ζ) • Pinf = Q
        rw [mul_smul]
        change (h.translation hq ha hb)⁻¹ • P0 = Q
        rw [← hτQ_eq, inv_smul_smul]
  -- Count `ratPlaces` via `Option (Σ a : K, { b : K // b ^ q + b = a ^ (q + 1) })`.
  let affinePairs := Σ a : K, { b : K // b ^ q + b = a ^ (q + 1) }
  let enumRat : Option affinePairs → ratPlaces
    | none => ⟨Pinf, hPdeg⟩
    | some ⟨a, ⟨b, hab⟩⟩ =>
        ⟨(h.translation hq (hpow a) hab)⁻¹ • P0, by
          change ((h.translation hq (hpow a) hab)⁻¹ • P0).degree = 1
          rw [Place.degree_smul, hP0_deg]⟩
  have henum_bij : Function.Bijective enumRat := by
    constructor
    · intro u₁ u₂ heq
      cases u₁ with
      | none =>
        cases u₂ with
        | none => rfl
        | some p₂ =>
          exfalso
          have hPeq : Pinf = (h.translation hq (hpow p₂.1) p₂.2.2)⁻¹ • P0 :=
            congrArg Subtype.val heq
          have hord : Pinf.ord x = P0.ord (x + algebraMap K F p₂.1) := by
            rw [hPeq, Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm,
              h.translation_apply_x]
          have hnonneg : 0 ≤ P0.ord (x + algebraMap K F p₂.1) :=
            P0.mem_integers_iff_ord_nonneg.mp (add_mem
              (P0.mem_integers_iff_ord_nonneg.mpr (by omega)) (P0.algebraMap_mem_integers p₂.1))
          omega
      | some p₁ =>
        cases u₂ with
        | none =>
          exfalso
          have hPeq : (h.translation hq (hpow p₁.1) p₁.2.2)⁻¹ • P0 = Pinf :=
            congrArg Subtype.val heq
          have hord : Pinf.ord x = P0.ord (x + algebraMap K F p₁.1) := by
            rw [← hPeq, Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm,
              h.translation_apply_x]
          have hnonneg : 0 ≤ P0.ord (x + algebraMap K F p₁.1) :=
            P0.mem_integers_iff_ord_nonneg.mp (add_mem
              (P0.mem_integers_iff_ord_nonneg.mpr (by omega)) (P0.algebraMap_mem_integers p₁.1))
          omega
        | some p₂ =>
          have hPeq : (h.translation hq (hpow p₁.1) p₁.2.2)⁻¹ • P0 =
              (h.translation hq (hpow p₂.1) p₂.2.2)⁻¹ • P0 := congrArg Subtype.val heq
          set Q := (h.translation hq (hpow p₁.1) p₁.2.2)⁻¹ • P0
          have hval_x : ∀ (a b : K) (hab : b ^ q + b = a ^ (q + 1)),
              ((h.translation hq (hpow a) hab)⁻¹ • P0).valuation (x - algebraMap K F a) < 1 := by
            intro a b hab
            rw [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm, map_sub,
              AlgEquiv.commutes, h.translation_apply_x, add_sub_cancel_right]
            exact (P0.valuation_lt_one_iff_ord_pos hx0).mpr (by omega)
          have hval_y : ∀ (a b : K) (hab : b ^ q + b = a ^ (q + 1)),
              ((h.translation hq (hpow a) hab)⁻¹ • P0).valuation (y - algebraMap K F b) < 1 := by
            intro a b hab
            rw [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm, map_sub,
              AlgEquiv.commutes, h.translation_apply_y, add_sub_cancel_right]
            refine (P0.valuation.map_add _ _).trans_lt (max_lt
              ((P0.valuation_lt_one_iff_ord_pos hy0).mpr (by omega)) ?_)
            rw [map_mul]
            rcases eq_or_ne (a ^ q) 0 with haq0 | haq0
            · rw [haq0]; simp
            · rw [P0.isTrivialOn.eq_one _ haq0, one_mul]
              exact (P0.valuation_lt_one_iff_ord_pos hx0).mpr (by omega)
          have ha_eq : p₁.1 = p₂.1 := by
            have h1 := hval_x p₁.1 p₁.2.1 p₁.2.2
            have h2 := hPeq ▸ hval_x p₂.1 p₂.2.1 p₂.2.2
            have hdiff : Q.valuation (algebraMap K F (p₂.1 - p₁.1)) < 1 := by
              rw [map_sub, show algebraMap K F p₂.1 - algebraMap K F p₁.1 =
                (x - algebraMap K F p₁.1) - (x - algebraMap K F p₂.1) by ring]
              exact (Q.valuation.map_sub _ _).trans_lt (max_lt h1 h2)
            by_contra hne
            rw [Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr (Ne.symm hne))] at hdiff
            exact lt_irrefl _ hdiff
          have hb_eq : p₁.2.1 = p₂.2.1 := by
            have h1 := hval_y p₁.1 p₁.2.1 p₁.2.2
            have h2 := hPeq ▸ hval_y p₂.1 p₂.2.1 p₂.2.2
            have hdiff : Q.valuation (algebraMap K F (p₂.2.1 - p₁.2.1)) < 1 := by
              rw [map_sub, show algebraMap K F p₂.2.1 - algebraMap K F p₁.2.1 =
                (y - algebraMap K F p₁.2.1) - (y - algebraMap K F p₂.2.1) by ring]
              exact (Q.valuation.map_sub _ _).trans_lt (max_lt h1 h2)
            by_contra hne
            rw [Q.isTrivialOn.eq_one _ (sub_ne_zero.mpr (Ne.symm hne))] at hdiff
            exact lt_irrefl _ hdiff
          congr 1
          rcases p₁ with ⟨a₁, ⟨b₁, hb₁⟩⟩
          rcases p₂ with ⟨a₂, ⟨b₂, hb₂⟩⟩
          simp only at ha_eq hb_eq
          subst ha_eq hb_eq
          rfl
    · intro ⟨Q, hQdeg⟩
      by_cases hQinf : Q = Pinf
      · exact ⟨none, Subtype.ext hQinf.symm⟩
      · obtain ⟨a, b, ha, hb, hordx, hordy⟩ :=
          exists_translation_smul_ord_pos h hK hPinf hQdeg hQinf
        have hτQ_eq : h.translation hq ha hb • Q = P0 := hP0_unique _ hordx hordy
        refine ⟨some ⟨a, ⟨b, hb⟩⟩, Subtype.ext ?_⟩
        change (h.translation hq (hpow a) hb)⁻¹ • P0 = Q
        rw [← hτQ_eq, inv_smul_smul]
  have hfib (a : K) : Nat.card { b : K // b ^ q + b = a ^ (q + 1) } = q := by
    refine TauCeti.FiniteField.natCard_pow_add_self_eq hK ?_
    rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ']
  have hcard_aff : Nat.card affinePairs = q ^ 3 := by
    rw [Nat.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hK]
    ring
  have hcard_orb : Nat.card (MulAction.orbit (F ≃ₐ[K] F) Pinf) = q ^ 3 + 1 := by
    rw [horb_eq, ← Nat.card_congr (Equiv.ofBijective enumRat henum_bij),
      Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard_aff]
  let H := MulAction.stabilizer (F ≃ₐ[K] F) Pinf
  have hH_eq : hermitianDecompositionGroup K p n x y = H :=
    hermitianDecompositionGroup_eq_stabilizer h hK hPinf
  have hcard_H : Nat.card H = q ^ 3 * (q ^ 2 - 1) := by
    rw [← hH_eq]
    exact natCard_hermitianDecompositionGroup h hK
  have hcard_idx : H.index = q ^ 3 + 1 := by
    rw [Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (F ≃ₐ[K] F) Pinf), hcard_orb]
  have hcard_aut : Nat.card (F ≃ₐ[K] F) = Nat.card H * H.index := by
    rw [Subgroup.card_mul_index]
  rw [hcard_aut, hcard_H, hcard_idx]

end InfinitePlaceAndFullAut

end Papers.arxiv_2504_15391
