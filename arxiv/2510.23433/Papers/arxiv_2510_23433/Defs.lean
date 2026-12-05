module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiheap.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Ternary Lie Algebras at Cube Roots of Unity and Ternary Algebra Foundations

Core algebraic definitions and group-theoretic foundations for `arXiv:2510.23433v1` (Sections 2
and 3), formalized under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- Primitive cube roots of unity `ω : ℂ` (`IsPrimitiveRoot ω 3`), the alternating group
  `alternatingGroup (Fin 3)` isomorphisms to `Multiplicative (ZMod 3)` and `rootsOfUnity 3 ℂ`,
  and the general affine group `TauCeti.AffineGroup (ZMod 5)` of order `20` together with its
  permutation generators `ga15Sigma` and `ga15Tau` in `Equiv.Perm (Fin 5)` and the `GA(1, 5)`
  quinary sum `ga15Sum`.
- Ternary `ω`-Lie algebras (`TernaryOmegaLieAlgebra`, `ComplexTernaryOmegaLieAlgebra`), the
  reflection-conjugate bracket `conjBracket`, cyclic vanishing and diagonal vanishing
  `[u, u, u] = 0`, subalgebras (`TernaryOmegaLieSubalgebra`), morphisms and isomorphisms
  (`ComplexTernaryOmegaLieHom`, `ComplexTernaryOmegaLieEquiv`), ideals (`TernaryOmegaLieIdeal`),
  and simplicity (`IsSimpleTernaryOmegaLie`).
- Ternary algebras (`ComplexTernaryAlgebra`, `ConjLinearTernaryAlgebra`, `TernaryAlgebra`),
  first-kind and second-kind ternary associativity (`IsFirstKindAssoc`, `IsSecondKindAssoc`,
  bridged to `Semiheap`), and the ternary `ω`-, `ω̄`-, and truncated `ω`-commutators
  (`omegaCommutator`, `omegaConjCommutator`, `truncatedOmegaCommutator`).

## Main declarations

- `Papers.arxiv_2510_23433.stdCubeRoot`, `Papers.arxiv_2510_23433.isPrimitiveRoot_stdCubeRoot`
- `Papers.arxiv_2510_23433.altThreeEquivZMod3`,
  `Papers.arxiv_2510_23433.altThreeEquivRootsOfUnity`
- `Papers.arxiv_2510_23433.ga15Sigma`, `Papers.arxiv_2510_23433.ga15Tau`,
  `Papers.arxiv_2510_23433.ga15ToPerm`, `Papers.arxiv_2510_23433.ga15Sum`,
  `Papers.arxiv_2510_23433.ga15Sum_eq_finsum_affineGroup`
- `Papers.arxiv_2510_23433.TernaryOmegaLieAlgebra`,
  `Papers.arxiv_2510_23433.ComplexTernaryOmegaLieAlgebra`
- `Papers.arxiv_2510_23433.TernaryOmegaLieSubalgebra`,
  `Papers.arxiv_2510_23433.ComplexTernaryOmegaLieHom`,
  `Papers.arxiv_2510_23433.ComplexTernaryOmegaLieEquiv`
- `Papers.arxiv_2510_23433.TernaryOmegaLieIdeal`,
  `Papers.arxiv_2510_23433.IsSimpleTernaryOmegaLie`
- `Papers.arxiv_2510_23433.ComplexTernaryAlgebra`,
  `Papers.arxiv_2510_23433.ConjLinearTernaryAlgebra`,
  `Papers.arxiv_2510_23433.TernaryAlgebra`
- `Papers.arxiv_2510_23433.IsFirstKindAssoc`, `Papers.arxiv_2510_23433.IsSecondKindAssoc`,
  `Papers.arxiv_2510_23433.BinaryTernary`, `Papers.arxiv_2510_23433.RevBinaryTernary`,
  `Papers.arxiv_2510_23433.omegaCommutator`, `Papers.arxiv_2510_23433.omegaConjCommutator`,
  `Papers.arxiv_2510_23433.truncatedOmegaCommutator`

## Source correspondence

`preprint.tex` (`arXiv:2510.23433v1`):
- Section 2, lines 122-157: `cubeRoot_mul_star`,
  `star_mul_cubeRoot`, `one_add_cubeRoot_add_star`, `altThreeEquivZMod3`,
  `altThreeEquivRootsOfUnity`, `card_ga15`, `zmod5UnitsEquivZMod4`, `ga15Sigma`, `ga15Tau`,
  `ga15ToPerm`, `ga15FourSum`, `ga15Sum`, `ga15Sum_eq_finsum_affineGroup`.
- Section 2, Definition 1, lines 158-175: `TernaryOmegaLieAlgebra`, `ComplexTernaryOmegaLieAlgebra`.
- Section 2, lines 176-204:
  `conjBracket`, `conjBracket_omega_conj_symm`, `conjBracket_ga15Sum_eq_zero`,
  `br_cyclic_sum_eq_zero`, `br_self_self_eq_zero`.
- Section 2, Definition 2, lines 206-208: `TernaryOmegaLieIdeal`, `IsSimpleTernaryOmegaLie`.
- Section 3, lines 248-282 and 309-331: `ComplexTernaryAlgebra`,
  `ConjLinearTernaryAlgebra`, `TernaryAlgebra`, `IsFirstKindAssoc`, `IsSecondKindAssoc`,
  `omegaCommutator`, `omegaConjCommutator`, `truncatedOmegaCommutator`.

## Formalization Notes

None in this module. See `README.md#formalization-notes` for Section 5 notes.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Section 1: Primitive Cube Roots of Unity in `ℂ` -/

/-- The standard primitive cube root of unity `exp(2πi / 3)` in `ℂ`. -/
noncomputable def stdCubeRoot : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Definitional unfolding of `stdCubeRoot`. -/
theorem stdCubeRoot_def : stdCubeRoot = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl

/-- `stdCubeRoot` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_stdCubeRoot : IsPrimitiveRoot stdCubeRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

section CubeRootProps

variable {ω : ℂ}

/-- Any primitive cube root of unity satisfies `ω ^ 3 = 1`. -/
theorem cubeRoot_pow_three (hω : IsPrimitiveRoot ω 3) : ω ^ 3 = 1 :=
  hω.pow_eq_one

/-- Any primitive cube root of unity in `ℂ` is nonzero. -/
theorem cubeRoot_ne_zero (hω : IsPrimitiveRoot ω 3) : ω ≠ 0 :=
  hω.ne_zero (by decide)

/-- Any primitive cube root of unity in `ℂ` differs from `1`. -/
theorem cubeRoot_ne_one (hω : IsPrimitiveRoot ω 3) : ω ≠ 1 :=
  hω.ne_one (by decide)

/-- `1 - ω ≠ 0` for a primitive cube root of unity `ω`. -/
theorem one_sub_cubeRoot_ne_zero (hω : IsPrimitiveRoot ω 3) : 1 - ω ≠ 0 :=
  sub_ne_zero.mpr (cubeRoot_ne_one hω).symm

/-- A primitive cube root of unity in `ℂ` has unit norm `‖ω‖ = 1`. -/
theorem norm_cubeRoot_eq_one (hω : IsPrimitiveRoot ω 3) : ‖ω‖ = 1 := by
  have hpow : ‖ω‖ ^ 3 = 1 ^ 3 := by
    rw [one_pow, ← norm_pow, hω.pow_eq_one, norm_one]
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective hpow

/-- For a primitive cube root of unity `ω : ℂ`, `ω * star ω = 1`. -/
theorem cubeRoot_mul_star (hω : IsPrimitiveRoot ω 3) : ω * star ω = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cubeRoot_eq_one hω]
  norm_num

/-- For a primitive cube root of unity `ω : ℂ`, `star ω * ω = 1`. -/
theorem star_mul_cubeRoot (hω : IsPrimitiveRoot ω 3) : star ω * ω = 1 := by
  rw [mul_comm, cubeRoot_mul_star hω]

/-- The complex conjugate `star ω` of a primitive cube root of unity equals `ω ^ 2`. -/
theorem star_cubeRoot_eq_sq (hω : IsPrimitiveRoot ω 3) : star ω = ω ^ 2 := by
  apply mul_left_cancel₀ (cubeRoot_ne_zero hω)
  calc
    ω * star ω = 1 := cubeRoot_mul_star hω
    _ = ω ^ 3 := (cubeRoot_pow_three hω).symm
    _ = ω * ω ^ 2 := by ring

/-- `(star ω) ^ 2 = ω` for a primitive cube root of unity `ω : ℂ`. -/
theorem star_cubeRoot_sq (hω : IsPrimitiveRoot ω 3) : (star ω) ^ 2 = ω := by
  rw [star_cubeRoot_eq_sq hω]
  calc
    (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
    _ = 1 * ω := by rw [cubeRoot_pow_three hω]
    _ = ω := one_mul ω

/-- `star ω` is again a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_star_cubeRoot (hω : IsPrimitiveRoot ω 3) :
    IsPrimitiveRoot (star ω) 3 := by
  rw [star_cubeRoot_eq_sq hω]
  exact hω.pow_of_coprime 2 (by decide)

/-- Cyclotomic identity `1 + ω + star ω = 0` for a primitive cube root of unity `ω : ℂ`. -/
theorem one_add_cubeRoot_add_star (hω : IsPrimitiveRoot ω 3) : 1 + ω + star ω = 0 := by
  rw [star_cubeRoot_eq_sq hω]
  have hgeom := hω.geom_sum_eq_zero (by decide)
  simpa [Finset.sum_range_succ, pow_two] using hgeom

/-- `ω + star ω = -1` for a primitive cube root of unity `ω : ℂ`. -/
theorem cubeRoot_add_star_eq_neg_one (hω : IsPrimitiveRoot ω 3) : ω + star ω = -1 := by
  linear_combination one_add_cubeRoot_add_star hω

/-- A primitive cube root of unity differs from its complex conjugate: `ω ≠ star ω`. -/
theorem cubeRoot_ne_star (hω : IsPrimitiveRoot ω 3) : ω ≠ star ω := by
  intro h
  have hsum := cubeRoot_add_star_eq_neg_one hω
  rw [← h] at hsum
  have hωhalf : ω = -1 / 2 := by linear_combination hsum / 2
  have hpow := cubeRoot_pow_three hω
  rw [hωhalf] at hpow
  norm_num at hpow

/-- `ω - star ω ≠ 0` for a primitive cube root of unity `ω : ℂ`. -/
theorem cubeRoot_sub_star_ne_zero (hω : IsPrimitiveRoot ω 3) : ω - star ω ≠ 0 :=
  sub_ne_zero.mpr (cubeRoot_ne_star hω)

end CubeRootProps

/-! ### Section 2: Alternating Group `A₃` and General Affine Group `GA(1, 5)` -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private def zmod3ToAltThree (z : ZMod 3) : alternatingGroup (Fin 3) :=
  ⟨{ toFun := fun i ↦ ⟨(i.val + z.val) % 3, Nat.mod_lt _ (by decide)⟩
     invFun := fun i ↦ ⟨(i.val + (3 - z.val % 3)) % 3, Nat.mod_lt _ (by decide)⟩
     left_inv := fun i ↦ by revert i z; decide
     right_inv := fun i ↦ by revert i z; decide },
   by
     rw [Equiv.Perm.mem_alternatingGroup]
     revert z
     decide⟩

/-- Canonical isomorphism from `alternatingGroup (Fin 3)` to `Multiplicative (ZMod 3)`. -/
def altThreeEquivZMod3 : alternatingGroup (Fin 3) ≃* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (((g : Equiv.Perm (Fin 3)) 0 : Fin 3).val : ZMod 3)
  invFun z := zmod3ToAltThree z.toAdd
  left_inv g := by revert g; decide
  right_inv z := by revert z; decide
  map_mul' g₁ g₂ := by revert g₁ g₂; decide

@[simp] theorem toAdd_altThreeEquivZMod3_apply (g : alternatingGroup (Fin 3)) :
    (altThreeEquivZMod3 g).toAdd = (((g : Equiv.Perm (Fin 3)) 0 : Fin 3).val : ZMod 3) := by rfl

/-- Isomorphism between `alternatingGroup (Fin 3)` and the multiplicative subgroup
`rootsOfUnity 3 ℂ` of complex cube roots of unity `{1, ω, ω̄}` induced by `hω`. -/
noncomputable def altThreeEquivRootsOfUnity {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    alternatingGroup (Fin 3) ≃* rootsOfUnity 3 ℂ := by
  let u : ℂˣ := Units.mk0 ω (cubeRoot_ne_zero hω)
  have hu : IsPrimitiveRoot u 3 := IsPrimitiveRoot.coe_units_iff.mp hω
  have hu3 : u ^ 3 = 1 := hu.pow_eq_one
  have h1 : ω ≠ 1 := cubeRoot_ne_one hω
  have h2 : ω ^ 2 ≠ 1 := by
    rw [← star_cubeRoot_eq_sq hω]
    exact cubeRoot_ne_one (isPrimitiveRoot_star_cubeRoot hω)
  have h3 : ω ^ 2 ≠ ω := by
    rw [← star_cubeRoot_eq_sq hω]
    exact (cubeRoot_ne_star hω).symm
  refine altThreeEquivZMod3.trans ?_
  refine
    { toFun := fun z ↦ ⟨u ^ (Multiplicative.toAdd z).val, by
        rw [_root_.mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, hu3, one_pow]⟩
      invFun := fun r ↦ Multiplicative.ofAdd <|
        if (r.1 : ℂ) = 1 then 0 else if (r.1 : ℂ) = ω then 1 else 2
      left_inv := fun z ↦ by
        apply Multiplicative.toAdd.injective
        change (if ((u ^ (Multiplicative.toAdd z).val : ℂˣ) : ℂ) = 1 then (0 : ZMod 3)
          else if ((u ^ (Multiplicative.toAdd z).val : ℂˣ) : ℂ) = ω then 1 else 2) =
            Multiplicative.toAdd z
        generalize Multiplicative.toAdd z = a
        rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl
        · simp [u, ZMod.val_zero]
        · have hv1 : (1 : ZMod 3).val = 1 := rfl
          simp [u, hv1, h1]
        · have hv2 : (2 : ZMod 3).val = 2 := rfl
          simp [u, hv2, h2, h3]
      right_inv := fun ⟨r, hr⟩ ↦ by
        have hr' : (r : ℂ) ^ 3 = 1 := by
          simpa [Units.ext_iff] using (_root_.mem_rootsOfUnity 3 r).mp hr
        have hroots : (r : ℂ) = 1 ∨ (r : ℂ) = ω ∨ (r : ℂ) = ω ^ 2 := by
          have hfac : ((r : ℂ) - 1) * ((r : ℂ) - ω) * ((r : ℂ) - ω ^ 2) = 0 := by
            have hwsum : 1 + ω + ω ^ 2 = 0 := by
              rw [← star_cubeRoot_eq_sq hω]
              exact one_add_cubeRoot_add_star hω
            linear_combination hr' - ((r : ℂ) ^ 2 - (r : ℂ)) * hwsum +
              ((r : ℂ) - 1) * cubeRoot_pow_three hω
          rcases mul_eq_zero.mp hfac with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · exact Or.inl (sub_eq_zero.mp h1')
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
        ext
        change ((u ^ (if (r : ℂ) = 1 then (0 : ZMod 3)
          else if (r : ℂ) = ω then 1 else 2).val : ℂˣ) : ℂ) = (r : ℂ)
        rcases hroots with hr1 | hrw | hrw2
        · simp [u, hr1, ZMod.val_zero]
        · have hv1 : (1 : ZMod 3).val = 1 := rfl
          simp [u, hrw, h1, hv1]
        · have hv2 : (2 : ZMod 3).val = 2 := rfl
          simp [u, hrw2, h2, h3, hv2]
      map_mul' := fun z₁ z₂ ↦ by
        ext
        let a : ZMod 3 := Multiplicative.toAdd z₁
        let b : ZMod 3 := Multiplicative.toAdd z₂
        change ((u ^ (a + b).val : ℂˣ) : ℂ) = ((u ^ a.val * u ^ b.val : ℂˣ) : ℂ)
        congr 1
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.mod_add_div (a.val + b.val) 3
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hu3, one_pow, mul_one] }

/-- The general affine group `GA(1, 5)` (`TauCeti.AffineGroup (ZMod 5)`) has order `20`. -/
theorem card_ga15 : Nat.card (TauCeti.AffineGroup (ZMod 5)) = 20 := by
  rw [TauCeti.card_affineGroup (ZMod 5), Nat.card_zmod]

/-- Explicit isomorphism `(ZMod 5)ˣ ≃* Multiplicative (ZMod 4)` generated by `2 ∈ 𝔽₅ˣ`. -/
def zmod5UnitsEquivZMod4 : (ZMod 5)ˣ ≃* Multiplicative (ZMod 4) where
  toFun u :=
    if (u : ZMod 5) = 1 then Multiplicative.ofAdd 0
    else if (u : ZMod 5) = 2 then Multiplicative.ofAdd 1
    else if (u : ZMod 5) = 4 then Multiplicative.ofAdd 2
    else Multiplicative.ofAdd 3
  invFun k :=
    if k.toAdd = 0 then 1
    else if k.toAdd = 1 then Units.mk0 (2 : ZMod 5) (by decide)
    else if k.toAdd = 2 then Units.mk0 (4 : ZMod 5) (by decide)
    else Units.mk0 (3 : ZMod 5) (by decide)
  left_inv u := by revert u; decide
  right_inv k := by revert k; decide
  map_mul' u₁ u₂ := by revert u₁ u₂; decide

/-- Equivalence between `ZMod 5 × (ZMod 5)ˣ` and `TauCeti.AffineGroup (ZMod 5)`. -/
def ga15ProdEquiv : ZMod 5 × (ZMod 5)ˣ ≃ TauCeti.AffineGroup (ZMod 5) where
  toFun p := ⟨Multiplicative.ofAdd p.1, p.2⟩
  invFun g := (g.left.toAdd, g.right)
  left_inv p := by rcases p with ⟨b, a⟩; rfl
  right_inv g := by rcases g with ⟨b, a⟩; rfl

/-- The `5`-cycle `σ = (1 2 3 4 5)` (0-indexed `(0 1 2 3 4)`) in `Equiv.Perm (Fin 5)`. -/
def ga15Sigma : Equiv.Perm (Fin 5) where
  toFun i := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- The `4`-cycle `τ = (2 4 5 3)` (0-indexed `(1 3 4 2)`, i.e. `x ↦ 3x mod 5`) in `S₅`. -/
def ga15Tau : Equiv.Perm (Fin 5) where
  toFun i := ⟨(3 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

@[simp] theorem ga15Sigma_val (i : Fin 5) : (ga15Sigma i).val = (i.val + 1) % 5 := by rfl

@[simp] theorem ga15Tau_val (i : Fin 5) : (ga15Tau i).val = (3 * i.val) % 5 := by rfl

/-- Defining relation `σ ^ 5 = 1` for `ga15Sigma`. -/
theorem ga15Sigma_pow_five : ga15Sigma ^ 5 = 1 := by decide

/-- Defining relation `τ ^ 4 = 1` for `ga15Tau`. -/
theorem ga15Tau_pow_four : ga15Tau ^ 4 = 1 := by decide

/-- Defining conjugation relation `τ⁻¹ * σ * τ = σ ^ 2` (left-to-right `τ σ τ⁻¹ = σ²`) in `S₅`. -/
theorem ga15Tau_conj_ga15Sigma : ga15Tau⁻¹ * ga15Sigma * ga15Tau = ga15Sigma ^ 2 := by decide

/-- Equivalence `Fin 5 ≃ ZMod 5` identifying indices `0..4` with residues modulo `5`. -/
def fin5EquivZMod5 : Fin 5 ≃ ZMod 5 := finCongr rfl

/-- Faithful permutation representation `GA(1, 5) →* Equiv.Perm (Fin 5)`. -/
def ga15ToPerm : TauCeti.AffineGroup (ZMod 5) →* Equiv.Perm (Fin 5) where
  toFun g :=
    { toFun := fun i ↦ fin5EquivZMod5.symm (g • fin5EquivZMod5 i)
      invFun := fun i ↦ fin5EquivZMod5.symm (g⁻¹ • fin5EquivZMod5 i)
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  map_one' := by ext i; simp
  map_mul' g₁ g₂ := by ext i; simp [mul_smul]

@[simp] theorem ga15ToPerm_apply (g : TauCeti.AffineGroup (ZMod 5)) (i : Fin 5) :
    ga15ToPerm g i = fin5EquivZMod5.symm (g • fin5EquivZMod5 i) := by rfl

/-- The permutation representation `ga15ToPerm` of `GA(1, 5)` in `S₅` is injective. -/
theorem ga15ToPerm_injective : Function.Injective ga15ToPerm := by
  intro g₁ g₂ h
  apply FaithfulSMul.eq_of_smul_eq_smul (α := ZMod 5)
  intro x
  have hx := Equiv.congr_fun h (fin5EquivZMod5.symm x)
  simpa using congrArg fin5EquivZMod5 hx

/-- The image of `GA(1, 5)` in `S₅` equals the subgroup generated by `ga15Sigma` and `ga15Tau`. -/
theorem ga15ToPerm_range_eq_closure :
    ga15ToPerm.range = Subgroup.closure ({ga15Sigma, ga15Tau} : Set (Equiv.Perm (Fin 5))) := by
  apply le_antisymm
  · rintro π ⟨g, rfl⟩
    obtain ⟨⟨b, a⟩, rfl⟩ : ∃ p, ga15ProdEquiv p = g := ga15ProdEquiv.surjective g
    have hfac : ∃ k m : Fin 5,
        ga15ToPerm (ga15ProdEquiv (b, a)) = ga15Sigma ^ k.val * ga15Tau ^ m.val := by
      revert b a
      decide
    obtain ⟨k, m, hkm⟩ := hfac
    rw [hkm]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
      (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
  · rw [Subgroup.closure_le]
    rintro π (rfl | rfl)
    · exact ⟨ga15ProdEquiv (1, 1), by decide⟩
    · exact ⟨ga15ProdEquiv (0, Units.mk0 (3 : ZMod 5) (by decide)), by decide⟩

/-! ### Section 3: The `GA(1, 5)` Quinary Sum and Ternary `ω`-Lie Algebras -/

/-- Sum of the four `τ`-orbit double brackets for a ternary operation `f` on `(u, v, w, x, y)`. -/
def ga15FourSum {L : Type*} [AddCommGroup L] (f : L → L → L → L) (u v w x y : L) : L :=
  f (f u v w) x y + f (f u x v) y w + f (f u y x) w v + f (f u w y) v x

/-- Unapplied definitional form of `ga15FourSum`. -/
theorem ga15FourSum_def {L : Type*} [AddCommGroup L] (f : L → L → L → L) :
    ga15FourSum f = fun u v w x y ↦
      f (f u v w) x y + f (f u x v) y w + f (f u y x) w v + f (f u w y) v x := by rfl

@[simp] theorem ga15FourSum_apply {L : Type*} [AddCommGroup L] (f : L → L → L → L)
    (u v w x y : L) :
    ga15FourSum f u v w x y =
      f (f u v w) x y + f (f u x v) y w + f (f u y x) w v + f (f u w y) v x := by rfl

/-- The 20-term cyclic `GA(1, 5)` quinary sum `↺ ([[u,v,w],x,y] + ...)` of Definition 1. -/
def ga15Sum {L : Type*} [AddCommGroup L] (f : L → L → L → L) (u v w x y : L) : L :=
  ga15FourSum f u v w x y + ga15FourSum f v w x y u + ga15FourSum f w x y u v +
    ga15FourSum f x y u v w + ga15FourSum f y u v w x

/-- Unapplied definitional form of `ga15Sum`. -/
theorem ga15Sum_def {L : Type*} [AddCommGroup L] (f : L → L → L → L) :
    ga15Sum f = fun u v w x y ↦
      ga15FourSum f u v w x y + ga15FourSum f v w x y u + ga15FourSum f w x y u v +
        ga15FourSum f x y u v w + ga15FourSum f y u v w x := by rfl

@[simp] theorem ga15Sum_apply {L : Type*} [AddCommGroup L] (f : L → L → L → L) (u v w x y : L) :
    ga15Sum f u v w x y =
      ga15FourSum f u v w x y + ga15FourSum f v w x y u + ga15FourSum f w x y u v +
        ga15FourSum f x y u v w + ga15FourSum f y u v w x := by rfl

private def fin4EquivZMod5Units : Fin 4 ≃ (ZMod 5)ˣ where
  toFun
    | 0 => 1
    | 1 => Units.mk0 (3 : ZMod 5) (by decide)
    | 2 => Units.mk0 (4 : ZMod 5) (by decide)
    | 3 => Units.mk0 (2 : ZMod 5) (by decide)
  invFun u :=
    if (u : ZMod 5) = 1 then 0
    else if (u : ZMod 5) = 3 then 1
    else if (u : ZMod 5) = 4 then 2
    else 3
  left_inv i := by revert i; decide
  right_inv u := by revert u; decide

private def fin20EquivGA15 : Fin 5 × Fin 4 ≃ TauCeti.AffineGroup (ZMod 5) :=
  (fin5EquivZMod5.prodCongr fin4EquivZMod5Units).trans ga15ProdEquiv

private def fin20PermExplicit (b : Fin 5) (k : Fin 4) (i : Fin 5) : Fin 5 :=
  let m : ℕ := match k with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 2
  ⟨(b.val + m * i.val) % 5, Nat.mod_lt _ (by decide)⟩

private theorem ga15ToPerm_fin20EquivGA15 (b : Fin 5) (k : Fin 4) (i : Fin 5) :
    ga15ToPerm (fin20EquivGA15 (b, k)) i = fin20PermExplicit b k i := by
  revert b k i
  decide

/-- The 20-term `ga15Sum` equals the finite sum of
`[[v_{g(0)}, v_{g(1)}, v_{g(2)}], v_{g(3)}, v_{g(4)}]` over `g : TauCeti.AffineGroup (ZMod 5)`. -/
theorem ga15Sum_eq_finsum_affineGroup {L : Type*} [AddCommGroup L] (f : L → L → L → L)
    (v : Fin 5 → L) :
    ga15Sum f (v 0) (v 1) (v 2) (v 3) (v 4) =
      ∑ᶠ g : TauCeti.AffineGroup (ZMod 5),
        f (f (v (ga15ToPerm g 0)) (v (ga15ToPerm g 1)) (v (ga15ToPerm g 2)))
          (v (ga15ToPerm g 3)) (v (ga15ToPerm g 4)) := by
  rw [← finsum_eq_of_bijective fin20EquivGA15 fin20EquivGA15.bijective (fun _ ↦ rfl),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp_rw [ga15ToPerm_fin20EquivGA15]
  rw [Fin.sum_univ_five]
  simp only [Fin.sum_univ_four, ga15Sum_apply, ga15FourSum_apply]
  rfl

/-- A *ternary Lie algebra at cube roots of unity* (or *ternary `ω`-Lie algebra*, Definition 1)
is a complex vector space `L` equipped with an additive, `ℝ`-trilinear (including `ℂ`-trilinear
as a special case) ternary bracket `Ternar.br` satisfying cyclic `ω`-symmetry for a primitive
cube root of unity `ω : ℂ` and the 20-term `GA(1, 5)`-identity. -/
class TernaryOmegaLieAlgebra (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L]
    extends Ternar L where
  /-- `ω` is a primitive cube root of unity in `ℂ`. -/
  isPrimitiveRoot_omega : IsPrimitiveRoot ω 3
  /-- Additivity in the first argument. -/
  br_add_left : ∀ u₁ u₂ v w : L, br (u₁ + u₂) v w = br u₁ v w + br u₂ v w
  /-- Additivity in the second argument. -/
  br_add_mid : ∀ u v₁ v₂ w : L, br u (v₁ + v₂) w = br u v₁ w + br u v₂ w
  /-- Additivity in the third argument. -/
  br_add_right : ∀ u v w₁ w₂ : L, br u v (w₁ + w₂) = br u v w₁ + br u v w₂
  /-- Real homogeneity in the first argument (`(r : ℂ) • u`). -/
  br_real_smul_left : ∀ (r : ℝ) (u v w : L), br ((r : ℂ) • u) v w = (r : ℂ) • br u v w
  /-- Real homogeneity in the second argument (`(r : ℂ) • v`). -/
  br_real_smul_mid : ∀ (r : ℝ) (u v w : L), br u ((r : ℂ) • v) w = (r : ℂ) • br u v w
  /-- Real homogeneity in the third argument (`(r : ℂ) • w`). -/
  br_real_smul_right : ∀ (r : ℝ) (u v w : L), br u v ((r : ℂ) • w) = (r : ℂ) • br u v w
  /-- Cyclic `ω`-symmetry `[u, v, w] = ω • [v, w, u]`. -/
  br_omega_symm : ∀ u v w : L, br u v w = ω • br v w u
  /-- Conjugate cyclic symmetry `[u, v, w] = star ω • [w, u, v]`. -/
  br_omega_conj_symm : ∀ u v w : L, br u v w = star ω • br w u v
  /-- The 20-term `GA(1, 5)`-identity `ga15Sum br u v w x y = 0`. -/
  ga15_identity : ∀ u v w x y : L, ga15Sum br u v w x y = 0

/-- A *`ℂ`-linear ternary `ω`-Lie algebra* is a ternary `ω`-Lie algebra whose ternary bracket is
`ℂ`-homogeneous in each argument. -/
class ComplexTernaryOmegaLieAlgebra (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L]
    extends TernaryOmegaLieAlgebra ω L where
  /-- Complex homogeneity in the first argument. -/
  br_smul_left : ∀ (c : ℂ) (u v w : L), br (c • u) v w = c • br u v w
  /-- Complex homogeneity in the second argument. -/
  br_smul_mid : ∀ (c : ℂ) (u v w : L), br u (c • v) w = c • br u v w
  /-- Complex homogeneity in the third argument. -/
  br_smul_right : ∀ (c : ℂ) (u v w : L), br u v (c • w) = c • br u v w

/-- Smart constructor building a `ComplexTernaryOmegaLieAlgebra` from `ℂ`-trilinearity,
`ω`-symmetry `[u, v, w] = ω • [v, w, u]`, and the `GA(1, 5)`-identity. -/
@[instance_reducible]
def ComplexTernaryOmegaLieAlgebra.ofComplexLinear {ω : ℂ} {M : Type*} [AddCommGroup M]
    [Module ℂ M] (hω : IsPrimitiveRoot ω 3) (b : M → M → M → M)
    (hadd₁ : ∀ u₁ u₂ v w, b (u₁ + u₂) v w = b u₁ v w + b u₂ v w)
    (hadd₂ : ∀ u v₁ v₂ w, b u (v₁ + v₂) w = b u v₁ w + b u v₂ w)
    (hadd₃ : ∀ u v w₁ w₂, b u v (w₁ + w₂) = b u v w₁ + b u v w₂)
    (hsmul₁ : ∀ (c : ℂ) u v w, b (c • u) v w = c • b u v w)
    (hsmul₂ : ∀ (c : ℂ) u v w, b u (c • v) w = c • b u v w)
    (hsmul₃ : ∀ (c : ℂ) u v w, b u v (c • w) = c • b u v w)
    (hsymm : ∀ u v w, b u v w = ω • b v w u)
    (hga : ∀ u v w x y, ga15Sum b u v w x y = 0) :
    ComplexTernaryOmegaLieAlgebra ω M where
  br := b
  isPrimitiveRoot_omega := hω
  br_add_left := hadd₁
  br_add_mid := hadd₂
  br_add_right := hadd₃
  br_real_smul_left r := hsmul₁ (r : ℂ)
  br_real_smul_mid r := hsmul₂ (r : ℂ)
  br_real_smul_right r := hsmul₃ (r : ℂ)
  br_omega_symm := hsymm
  br_omega_conj_symm u v w := by
    rw [hsymm u v w, hsymm v w u, smul_smul, ← pow_two, ← star_cubeRoot_eq_sq hω]
  ga15_identity := hga
  br_smul_left := hsmul₁
  br_smul_mid := hsmul₂
  br_smul_right := hsmul₃

/-- The reflection-conjugate ternary bracket `⟦u, v, w⟧ = [w, v, u]`. -/
def conjBracket {L : Type*} [Ternar L] (u v w : L) : L :=
  Ternar.br w v u

/-- Unapplied definitional form of `conjBracket`. -/
theorem conjBracket_def {L : Type*} [Ternar L] :
    (conjBracket : L → L → L → L) = fun u v w ↦ Ternar.br w v u := by rfl

@[simp] theorem conjBracket_apply {L : Type*} [Ternar L] (u v w : L) :
    conjBracket u v w = Ternar.br w v u := by rfl

section TernaryOmegaLieProps

variable {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryOmegaLieAlgebra ω L]

@[simp] theorem br_zero_left (v w : L) : Ternar.br (0 : L) v w = 0 := by
  simpa using TernaryOmegaLieAlgebra.br_real_smul_left (ω := ω) 0 0 v w

@[simp] theorem br_zero_mid (u w : L) : Ternar.br u (0 : L) w = 0 := by
  simpa using TernaryOmegaLieAlgebra.br_real_smul_mid (ω := ω) 0 u 0 w

@[simp] theorem br_zero_right (u v : L) : Ternar.br u v (0 : L) = 0 := by
  simpa using TernaryOmegaLieAlgebra.br_real_smul_right (ω := ω) 0 u v 0

@[simp] theorem br_neg_left (u v w : L) : Ternar.br (-u) v w = -Ternar.br u v w := by
  simpa using TernaryOmegaLieAlgebra.br_real_smul_left (ω := ω) (-1) u v w

@[simp] theorem br_neg_mid (u v w : L) : Ternar.br u (-v) w = -Ternar.br u v w := by
  simpa using TernaryOmegaLieAlgebra.br_real_smul_mid (ω := ω) (-1) u v w

@[simp] theorem br_neg_right (u v w : L) : Ternar.br u v (-w) = -Ternar.br u v w := by
  simpa using TernaryOmegaLieAlgebra.br_real_smul_right (ω := ω) (-1) u v w

/-- Subtraction in the first argument of a ternary `ω`-Lie bracket. -/
theorem br_sub_left (u₁ u₂ v w : L) :
    Ternar.br (u₁ - u₂) v w = Ternar.br u₁ v w - Ternar.br u₂ v w := by
  rw [sub_eq_add_neg, TernaryOmegaLieAlgebra.br_add_left (ω := ω), br_neg_left (ω := ω),
    sub_eq_add_neg]

/-- Subtraction in the second argument of a ternary `ω`-Lie bracket. -/
theorem br_sub_mid (u v₁ v₂ w : L) :
    Ternar.br u (v₁ - v₂) w = Ternar.br u v₁ w - Ternar.br u v₂ w := by
  rw [sub_eq_add_neg, TernaryOmegaLieAlgebra.br_add_mid (ω := ω), br_neg_mid (ω := ω),
    sub_eq_add_neg]

/-- Subtraction in the third argument of a ternary `ω`-Lie bracket. -/
theorem br_sub_right (u v w₁ w₂ : L) :
    Ternar.br u v (w₁ - w₂) = Ternar.br u v w₁ - Ternar.br u v w₂ := by
  rw [sub_eq_add_neg, TernaryOmegaLieAlgebra.br_add_right (ω := ω), br_neg_right (ω := ω),
    sub_eq_add_neg]

/-- Inverse cyclic shift `[v, w, u] = star ω • [u, v, w]`. -/
theorem br_cyclic_shift_one (u v w : L) :
    Ternar.br v w u = star ω • Ternar.br u v w := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  rw [TernaryOmegaLieAlgebra.br_omega_symm (ω := ω) u v w, smul_smul, star_mul_cubeRoot hω,
    one_smul]

/-- Double cyclic shift `[w, u, v] = ω • [u, v, w]`. -/
theorem br_cyclic_shift_two (u v w : L) :
    Ternar.br w u v = ω • Ternar.br u v w := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  rw [TernaryOmegaLieAlgebra.br_omega_conj_symm (ω := ω) u v w, smul_smul, cubeRoot_mul_star hω,
    one_smul]

/-- Cyclic ternary skew-symmetry `[u₁, u₂, u₃] + [u₂, u₃, u₁] + [u₃, u₁, u₂] = 0`. -/
theorem br_cyclic_sum_eq_zero (u₁ u₂ u₃ : L) :
    Ternar.br u₁ u₂ u₃ + Ternar.br u₂ u₃ u₁ + Ternar.br u₃ u₁ u₂ = 0 := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  rw [br_cyclic_shift_one (ω := ω) u₁ u₂ u₃, br_cyclic_shift_two (ω := ω) u₁ u₂ u₃]
  calc
    Ternar.br u₁ u₂ u₃ + star ω • Ternar.br u₁ u₂ u₃ + ω • Ternar.br u₁ u₂ u₃
      = (1 + ω + star ω) • Ternar.br u₁ u₂ u₃ := by module
    _ = 0 := by rw [one_add_cubeRoot_add_star hω, zero_smul]

/-- Ternary Pauli exclusion identity `[u, u, u] = 0` when all three arguments coincide. -/
@[simp] theorem br_self_self_eq_zero (u : L) : Ternar.br u u u = 0 := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  have h : (1 - ω) • Ternar.br u u u = 0 := by
    rw [sub_smul, one_smul, ← TernaryOmegaLieAlgebra.br_omega_symm (ω := ω) u u u, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (one_sub_cubeRoot_ne_zero hω)

/-- Conjugate `ω̄`-symmetry `⟦u, v, w⟧ = star ω • ⟦v, w, u⟧` of `conjBracket`. -/
theorem conjBracket_omega_conj_symm (u v w : L) :
    conjBracket u v w = star ω • conjBracket v w u :=
  TernaryOmegaLieAlgebra.br_omega_conj_symm (ω := ω) w v u

/-- Second conjugate symmetry `⟦u, v, w⟧ = ω • ⟦w, u, v⟧` of `conjBracket`. -/
theorem conjBracket_omega_symm (u v w : L) :
    conjBracket u v w = ω • conjBracket w u v :=
  TernaryOmegaLieAlgebra.br_omega_symm (ω := ω) w v u

/-- The reflection-conjugate bracket `conjBracket` satisfies the `GA(1, 5)`-identity. -/
theorem conjBracket_ga15Sum_eq_zero (u v w x y : L) :
    ga15Sum (conjBracket (L := L)) u v w x y = 0 := by
  let vVec : Fin 5 → L := ![u, v, w, x, y]
  change ga15Sum (conjBracket (L := L)) (vVec 0) (vVec 1) (vVec 2) (vVec 3) (vVec 4) = 0
  rw [ga15Sum_eq_finsum_affineGroup]
  let rElem : TauCeti.AffineGroup (ZMod 5) :=
    ⟨Multiplicative.ofAdd 2, Units.mk0 (4 : ZMod 5) (by decide)⟩
  have hr0 : ∀ g : TauCeti.AffineGroup (ZMod 5),
      ga15ToPerm (g * rElem) 0 = ga15ToPerm g 2 ∧
      ga15ToPerm (g * rElem) 1 = ga15ToPerm g 1 ∧
      ga15ToPerm (g * rElem) 2 = ga15ToPerm g 0 ∧
      ga15ToPerm (g * rElem) 3 = ga15ToPerm g 4 ∧
      ga15ToPerm (g * rElem) 4 = ga15ToPerm g 3 := by
    intro g
    simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    refine ⟨congrArg (ga15ToPerm g) (by decide), congrArg (ga15ToPerm g) (by decide),
      congrArg (ga15ToPerm g) (by decide), congrArg (ga15ToPerm g) (by decide),
      congrArg (ga15ToPerm g) (by decide)⟩
  have hterm : ∀ g : TauCeti.AffineGroup (ZMod 5),
      conjBracket (conjBracket (vVec (ga15ToPerm g 0)) (vVec (ga15ToPerm g 1))
        (vVec (ga15ToPerm g 2))) (vVec (ga15ToPerm g 3)) (vVec (ga15ToPerm g 4)) =
      star ω • Ternar.br (Ternar.br (vVec (ga15ToPerm (g * rElem) 0))
        (vVec (ga15ToPerm (g * rElem) 1)) (vVec (ga15ToPerm (g * rElem) 2)))
        (vVec (ga15ToPerm (g * rElem) 3)) (vVec (ga15ToPerm (g * rElem) 4)) := by
    intro g
    obtain ⟨h0, h1, h2, h3, h4⟩ := hr0 g
    rw [h0, h1, h2, h3, h4, conjBracket_apply, conjBracket_apply]
    exact TernaryOmegaLieAlgebra.br_omega_conj_symm (ω := ω) _ _ _
  simp_rw [hterm, ← smul_finsum]
  have hbij : (∑ᶠ g : TauCeti.AffineGroup (ZMod 5),
      Ternar.br (Ternar.br (vVec (ga15ToPerm (g * rElem) 0))
        (vVec (ga15ToPerm (g * rElem) 1)) (vVec (ga15ToPerm (g * rElem) 2)))
        (vVec (ga15ToPerm (g * rElem) 3)) (vVec (ga15ToPerm (g * rElem) 4))) =
      ga15Sum Ternar.br (vVec 0) (vVec 1) (vVec 2) (vVec 3) (vVec 4) := by
    rw [ga15Sum_eq_finsum_affineGroup]
    exact finsum_eq_of_bijective (Equiv.mulRight rElem) (Equiv.bijective _) fun _ ↦ rfl
  rw [hbij, TernaryOmegaLieAlgebra.ga15_identity (ω := ω), smul_zero]

/-- Equipping `L` with `conjBracket` produces a ternary `star ω`-Lie algebra. -/
@[instance_reducible]
def conjTernaryOmegaLieAlgebra : TernaryOmegaLieAlgebra (star ω) L where
  br := conjBracket
  isPrimitiveRoot_omega :=
    isPrimitiveRoot_star_cubeRoot (TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L))
  br_add_left u₁ u₂ v w := TernaryOmegaLieAlgebra.br_add_right (ω := ω) w v u₁ u₂
  br_add_mid u v₁ v₂ w := TernaryOmegaLieAlgebra.br_add_mid (ω := ω) w v₁ v₂ u
  br_add_right u v w₁ w₂ := TernaryOmegaLieAlgebra.br_add_left (ω := ω) w₁ w₂ v u
  br_real_smul_left r u v w := TernaryOmegaLieAlgebra.br_real_smul_right (ω := ω) r w v u
  br_real_smul_mid r u v w := TernaryOmegaLieAlgebra.br_real_smul_mid (ω := ω) r w v u
  br_real_smul_right r u v w := TernaryOmegaLieAlgebra.br_real_smul_left (ω := ω) r w v u
  br_omega_symm := conjBracket_omega_conj_symm (ω := ω)
  br_omega_conj_symm u v w := by
    rw [star_star]
    exact conjBracket_omega_symm (ω := ω) u v w
  ga15_identity := conjBracket_ga15Sum_eq_zero (ω := ω)

end TernaryOmegaLieProps

/-! ### Section 4: Subalgebras, Morphisms, Isomorphisms, and Ideals (Definition 2) -/

/-- Predicate asserting that a `ℂ`-submodule `S` of a ternar `L` is closed under `Ternar.br`. -/
def IsTernarySubalgebra {L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (S : Submodule ℂ L) : Prop :=
  ∀ ⦃a b c : L⦄, a ∈ S → b ∈ S → c ∈ S → Ternar.br a b c ∈ S

@[simp] theorem isTernarySubalgebra_iff {L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]
    (S : Submodule ℂ L) :
    IsTernarySubalgebra S ↔ ∀ ⦃a b c : L⦄, a ∈ S → b ∈ S → c ∈ S → Ternar.br a b c ∈ S := by
  rfl

/-- A *subalgebra* of a ternary `ω`-Lie algebra `L` is a complex subspace closed under the
ternary bracket. -/
structure TernaryOmegaLieSubalgebra (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L]
    [Ternar L] extends Submodule ℂ L where
  /-- Closure of the subspace under the ternary bracket. -/
  br_mem' : ∀ {a b c : L}, a ∈ carrier → b ∈ carrier → c ∈ carrier → Ternar.br a b c ∈ carrier

namespace TernaryOmegaLieSubalgebra

section Basic

variable {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L] [Ternar L]

/-- Set-like membership coercion for `TernaryOmegaLieSubalgebra`. -/
instance instSetLike : SetLike (TernaryOmegaLieSubalgebra ω L) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨M₁, _⟩
    rcases S₂ with ⟨M₂, _⟩
    congr
    exact SetLike.coe_injective h

@[ext] theorem ext {S₁ S₂ : TernaryOmegaLieSubalgebra ω L} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) :
    S₁ = S₂ := SetLike.ext h

@[simp] theorem mem_toSubmodule {S : TernaryOmegaLieSubalgebra ω L} {x : L} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Closure of a `TernaryOmegaLieSubalgebra` under `Ternar.br`. -/
theorem br_mem (S : TernaryOmegaLieSubalgebra ω L) {a b c : L}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : Ternar.br a b c ∈ S :=
  S.br_mem' ha hb hc

/-- Additive abelian group structure on a `TernaryOmegaLieSubalgebra`. -/
instance instAddCommGroup (S : TernaryOmegaLieSubalgebra ω L) : AddCommGroup S :=
  S.toSubmodule.addCommGroup

/-- Complex vector space structure on a `TernaryOmegaLieSubalgebra`. -/
instance instModule (S : TernaryOmegaLieSubalgebra ω L) : Module ℂ S :=
  S.toSubmodule.module

/-- Induced `Ternar` bracket on a `TernaryOmegaLieSubalgebra`. -/
instance instTernar (S : TernaryOmegaLieSubalgebra ω L) : Ternar S where
  br a b c := ⟨Ternar.br a.1 b.1 c.1, S.br_mem a.2 b.2 c.2⟩

@[simp] theorem coe_br (S : TernaryOmegaLieSubalgebra ω L) (a b c : S) :
    ((Ternar.br a b c : S) : L) = Ternar.br (a : L) (b : L) (c : L) := by rfl

/-- Builds a `TernaryOmegaLieSubalgebra` from a `Submodule ℂ L` satisfying
`IsTernarySubalgebra`. -/
def ofSubmodule (M : Submodule ℂ L) (hM : IsTernarySubalgebra M) :
    TernaryOmegaLieSubalgebra ω L where
  toSubmodule := M
  br_mem' ha hb hc := hM ha hb hc

@[simp] theorem toSubmodule_ofSubmodule (M : Submodule ℂ L) (hM : IsTernarySubalgebra M) :
    (ofSubmodule (ω := ω) M hM).toSubmodule = M := by rfl

@[simp] theorem mem_ofSubmodule {M : Submodule ℂ L} {hM : IsTernarySubalgebra M} {x : L} :
    x ∈ ofSubmodule (ω := ω) M hM ↔ x ∈ M := Iff.rfl

private theorem coe_ga15Sum (S : TernaryOmegaLieSubalgebra ω L) (a b c d e : S) :
    ((ga15Sum Ternar.br a b c d e : S) : L) =
      ga15Sum Ternar.br (a : L) (b : L) (c : L) (d : L) (e : L) := by
  simp only [ga15Sum_apply, ga15FourSum_apply]
  rfl

end Basic

section InheritedInstances

variable {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- Inherited `TernaryOmegaLieAlgebra` structure on any `TernaryOmegaLieSubalgebra`. -/
instance instTernaryOmegaLieAlgebra [TernaryOmegaLieAlgebra ω L]
    (S : TernaryOmegaLieSubalgebra ω L) : TernaryOmegaLieAlgebra ω S where
  isPrimitiveRoot_omega := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  br_add_left _ _ _ _ := Subtype.ext (TernaryOmegaLieAlgebra.br_add_left (ω := ω) _ _ _ _)
  br_add_mid _ _ _ _ := Subtype.ext (TernaryOmegaLieAlgebra.br_add_mid (ω := ω) _ _ _ _)
  br_add_right _ _ _ _ := Subtype.ext (TernaryOmegaLieAlgebra.br_add_right (ω := ω) _ _ _ _)
  br_real_smul_left r _ _ _ :=
    Subtype.ext (TernaryOmegaLieAlgebra.br_real_smul_left (ω := ω) r _ _ _)
  br_real_smul_mid r _ _ _ :=
    Subtype.ext (TernaryOmegaLieAlgebra.br_real_smul_mid (ω := ω) r _ _ _)
  br_real_smul_right r _ _ _ :=
    Subtype.ext (TernaryOmegaLieAlgebra.br_real_smul_right (ω := ω) r _ _ _)
  br_omega_symm _ _ _ := Subtype.ext (TernaryOmegaLieAlgebra.br_omega_symm (ω := ω) _ _ _)
  br_omega_conj_symm _ _ _ :=
    Subtype.ext (TernaryOmegaLieAlgebra.br_omega_conj_symm (ω := ω) _ _ _)
  ga15_identity a b c d e := Subtype.ext <| by
    rw [coe_ga15Sum, TernaryOmegaLieAlgebra.ga15_identity (ω := ω)]
    rfl

/-- Inherited `ComplexTernaryOmegaLieAlgebra` structure on any `TernaryOmegaLieSubalgebra`. -/
instance instComplexTernaryOmegaLieAlgebra [ComplexTernaryOmegaLieAlgebra ω L]
    (S : TernaryOmegaLieSubalgebra ω L) : ComplexTernaryOmegaLieAlgebra ω S where
  br_smul_left c _ _ _ := Subtype.ext (ComplexTernaryOmegaLieAlgebra.br_smul_left (ω := ω) c _ _ _)
  br_smul_mid c _ _ _ := Subtype.ext (ComplexTernaryOmegaLieAlgebra.br_smul_mid (ω := ω) c _ _ _)
  br_smul_right c _ _ _ :=
    Subtype.ext (ComplexTernaryOmegaLieAlgebra.br_smul_right (ω := ω) c _ _ _)

end InheritedInstances

end TernaryOmegaLieSubalgebra

/-- A `ℂ`-linear homomorphism between complex vector spaces equipped with ternary brackets. -/
structure ComplexTernaryOmegaLieHom (L₁ L₂ : Type*) [AddCommGroup L₁] [Module ℂ L₁] [Ternar L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [Ternar L₂] extends L₁ →ₗ[ℂ] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_br' : ∀ a b c : L₁, toFun (Ternar.br a b c) = Ternar.br (toFun a) (toFun b) (toFun c)

/-- A `ℂ`-linear isomorphism between complex vector spaces equipped with ternary brackets,
combining `LinearEquiv` (`L₁ ≃ₗ[ℂ] L₂`) and `TernarEquiv`. -/
structure ComplexTernaryOmegaLieEquiv (L₁ L₂ : Type*) [AddCommGroup L₁] [Module ℂ L₁] [Ternar L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [Ternar L₂] extends L₁ ≃ₗ[ℂ] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_br' : ∀ a b c : L₁, toFun (Ternar.br a b c) = Ternar.br (toFun a) (toFun b) (toFun c)

namespace ComplexTernaryOmegaLieEquiv

variable {L₁ L₂ L₃ : Type*} [AddCommGroup L₁] [Module ℂ L₁] [Ternar L₁]
  [AddCommGroup L₂] [Module ℂ L₂] [Ternar L₂]
  [AddCommGroup L₃] [Module ℂ L₃] [Ternar L₃]

/-- Underlying `TernarEquiv` forgetting `ℂ`-linearity. -/
def toTernarEquiv (e : ComplexTernaryOmegaLieEquiv L₁ L₂) : TernarEquiv L₁ L₂ :=
  { e.toEquiv with map_br' := e.map_br' }

/-- `EquivLike` coercion for `ComplexTernaryOmegaLieEquiv`. -/
instance instEquivLike : EquivLike (ComplexTernaryOmegaLieEquiv L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    rcases e₁ with ⟨l₁, _⟩
    rcases e₂ with ⟨l₂, _⟩
    congr
    exact DFunLike.coe_injective h

@[ext] theorem ext {e₁ e₂ : ComplexTernaryOmegaLieEquiv L₁ L₂} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toLinearEquiv (e : ComplexTernaryOmegaLieEquiv L₁ L₂) :
    ⇑e.toLinearEquiv = ⇑e := by rfl

@[simp] theorem coe_toTernarEquiv (e : ComplexTernaryOmegaLieEquiv L₁ L₂) :
    ⇑e.toTernarEquiv = ⇑e := by rfl

@[simp] theorem map_add (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (x y : L₁) :
    e (x + y) = e x + e y := e.toLinearEquiv.map_add x y

@[simp] theorem map_smul (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (c : ℂ) (x : L₁) :
    e (c • x) = c • e x := e.toLinearEquiv.map_smul c x

@[simp] theorem map_br (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (a b c : L₁) :
    e (Ternar.br a b c) = Ternar.br (e a) (e b) (e c) := e.map_br' a b c

/-- Identity `ComplexTernaryOmegaLieEquiv`. -/
def refl (M : Type*) [AddCommGroup M] [Module ℂ M] [Ternar M] :
    ComplexTernaryOmegaLieEquiv M M :=
  { LinearEquiv.refl ℂ M with map_br' := fun _ _ _ ↦ rfl }

/-- Inverse of a `ComplexTernaryOmegaLieEquiv`. -/
def symm (e : ComplexTernaryOmegaLieEquiv L₁ L₂) : ComplexTernaryOmegaLieEquiv L₂ L₁ :=
  { e.toLinearEquiv.symm with map_br' := e.toTernarEquiv.symm.map_br' }

/-- Composition of two `ComplexTernaryOmegaLieEquiv`s. -/
def trans (e₁ : ComplexTernaryOmegaLieEquiv L₁ L₂) (e₂ : ComplexTernaryOmegaLieEquiv L₂ L₃) :
    ComplexTernaryOmegaLieEquiv L₁ L₃ :=
  { e₁.toLinearEquiv.trans e₂.toLinearEquiv with
    map_br' := (e₁.toTernarEquiv.trans e₂.toTernarEquiv).map_br' }

@[simp] theorem refl_apply (x : L₁) : refl L₁ x = x := by rfl

@[simp] theorem symm_apply_apply (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (x : L₁) :
    e.symm (e x) = x := e.left_inv x

@[simp] theorem apply_symm_apply (e : ComplexTernaryOmegaLieEquiv L₁ L₂) (y : L₂) :
    e (e.symm y) = y := e.right_inv y

@[simp] theorem trans_apply (e₁ : ComplexTernaryOmegaLieEquiv L₁ L₂)
    (e₂ : ComplexTernaryOmegaLieEquiv L₂ L₃) (x : L₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl

end ComplexTernaryOmegaLieEquiv

/-- An *ideal* of a ternary `ω`-Lie algebra `L` (Definition 2) is a complex subspace `I` such
that `[a, x, y] ∈ I` for every `a ∈ I` and `x, y ∈ L`. -/
structure TernaryOmegaLieIdeal (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L] [Ternar L]
    extends Submodule ℂ L where
  /-- Left-ideal absorption: `a ∈ I → [a, x, y] ∈ I` for all `x, y ∈ L`. -/
  br_mem_left' : ∀ {a : L}, a ∈ carrier → ∀ x y : L, Ternar.br a x y ∈ carrier

namespace TernaryOmegaLieIdeal

variable {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]

section SetLikeApi

variable [Ternar L]

/-- Set-like membership coercion for `TernaryOmegaLieIdeal`. -/
instance instSetLike : SetLike (TernaryOmegaLieIdeal ω L) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨M₁, _⟩
    rcases I₂ with ⟨M₂, _⟩
    congr
    exact SetLike.coe_injective h

@[ext] theorem ext {I₁ I₂ : TernaryOmegaLieIdeal ω L} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) :
    I₁ = I₂ := SetLike.ext h

/-- Left absorption `[a, x, y] ∈ I` for `a ∈ I`. -/
theorem br_mem_left (I : TernaryOmegaLieIdeal ω L) {a : L} (ha : a ∈ I) (x y : L) :
    Ternar.br a x y ∈ I :=
  I.br_mem_left' ha x y

/-- Every ideal of a ternary `ω`-Lie algebra is a subalgebra. -/
def toSubalgebra (I : TernaryOmegaLieIdeal ω L) : TernaryOmegaLieSubalgebra ω L where
  toSubmodule := I.toSubmodule
  br_mem' ha _ _ := I.br_mem_left ha _ _

end SetLikeApi

section IdealSymm

variable [TernaryOmegaLieAlgebra ω L]

/-- By `ω`-symmetry, an ideal of a ternary `ω`-Lie algebra also absorbs in the middle slot. -/
theorem br_mem_mid (I : TernaryOmegaLieIdeal ω L) (x : L) {a : L} (ha : a ∈ I) (y : L) :
    Ternar.br x a y ∈ I := by
  rw [TernaryOmegaLieAlgebra.br_omega_symm (ω := ω) x a y]
  exact I.toSubmodule.smul_mem ω (I.br_mem_left ha y x)

/-- By `ω`-symmetry, an ideal of a ternary `ω`-Lie algebra also absorbs in the right slot. -/
theorem br_mem_right (I : TernaryOmegaLieIdeal ω L) (x y : L) {a : L} (ha : a ∈ I) :
    Ternar.br x y a ∈ I := by
  rw [TernaryOmegaLieAlgebra.br_omega_conj_symm (ω := ω) x y a]
  exact I.toSubmodule.smul_mem (star ω) (I.br_mem_left ha x y)

/-- The zero ideal `{0}` of `L`. -/
instance instBot : Bot (TernaryOmegaLieIdeal ω L) where
  bot :=
    { toSubmodule := ⊥
      br_mem_left' := by
        rintro a (rfl : a = 0) x y
        simp [br_zero_left (ω := ω)] }

/-- The improper ideal `L` of `L`. -/
instance instTop : Top (TernaryOmegaLieIdeal ω L) where
  top := { toSubmodule := ⊤, br_mem_left' := fun _ _ _ ↦ trivial }

@[simp] theorem mem_bot {x : L} : x ∈ (⊥ : TernaryOmegaLieIdeal ω L) ↔ x = 0 := by rfl

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : TernaryOmegaLieIdeal ω L) := trivial

end IdealSymm

end TernaryOmegaLieIdeal

/-- A ternary `ω`-Lie algebra `L` is *simple* (Definition 2) if it has no ideals other than
`{0}` (`⊥`) and `L` (`⊤`). -/
def IsSimpleTernaryOmegaLie (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] : Prop :=
  ∀ I : TernaryOmegaLieIdeal ω L, I = ⊥ ∨ I = ⊤

@[simp] theorem isSimpleTernaryOmegaLie_iff (ω : ℂ) (L : Type*) [AddCommGroup L] [Module ℂ L]
    [TernaryOmegaLieAlgebra ω L] :
    IsSimpleTernaryOmegaLie ω L ↔ ∀ I : TernaryOmegaLieIdeal ω L, I = ⊥ ∨ I = ⊤ := by
  rfl

/-! ### Section 5: Ternary Algebras, First/Second-Kind Associativity, and `ω`-Commutators -/

/-- Predicate that a ternary operation `m` on a complex vector space `A` is `ℂ`-homogeneous in
each argument. -/
def IsComplexTrilinear {A : Type*} [AddCommGroup A] [Module ℂ A] (m : A → A → A → A) : Prop :=
  (∀ (α : ℂ) (u v w : A), m (α • u) v w = α • m u v w) ∧
  (∀ (α : ℂ) (u v w : A), m u (α • v) w = α • m u v w) ∧
  (∀ (α : ℂ) (u v w : A), m u v (α • w) = α • m u v w)

@[simp] theorem isComplexTrilinear_iff {A : Type*} [AddCommGroup A] [Module ℂ A]
    (m : A → A → A → A) :
    IsComplexTrilinear m ↔
      (∀ (α : ℂ) (u v w : A), m (α • u) v w = α • m u v w) ∧
      (∀ (α : ℂ) (u v w : A), m u (α • v) w = α • m u v w) ∧
      (∀ (α : ℂ) (u v w : A), m u v (α • w) = α • m u v w) := by
  rfl

/-- Predicate that a ternary operation `m` on a complex vector space `A` is `ℂ`-homogeneous in
the first and third arguments and conjugate-homogeneous (`star α • ·`) in the second. -/
def IsConjLinearTernary {A : Type*} [AddCommGroup A] [Module ℂ A] (m : A → A → A → A) : Prop :=
  (∀ (α : ℂ) (u v w : A), m (α • u) v w = α • m u v w) ∧
  (∀ (α : ℂ) (u v w : A), m u (α • v) w = star α • m u v w) ∧
  (∀ (α : ℂ) (u v w : A), m u v (α • w) = α • m u v w)

@[simp] theorem isConjLinearTernary_iff {A : Type*} [AddCommGroup A] [Module ℂ A]
    (m : A → A → A → A) :
    IsConjLinearTernary m ↔
      (∀ (α : ℂ) (u v w : A), m (α • u) v w = α • m u v w) ∧
      (∀ (α : ℂ) (u v w : A), m u (α • v) w = star α • m u v w) ∧
      (∀ (α : ℂ) (u v w : A), m u v (α • w) = α • m u v w) := by
  rfl

/-- A *ternary algebra* over `ℂ` is a complex vector space equipped with a ternary
multiplication `Ternar.br` additive in each argument and either `ℂ`-linear or conjugate-linear. -/
class TernaryAlgebra (A : Type*) [AddCommGroup A] [Module ℂ A] extends Ternar A where
  /-- Additivity in the first factor. -/
  mul_add_left : ∀ u₁ u₂ v w : A, br (u₁ + u₂) v w = br u₁ v w + br u₂ v w
  /-- Additivity in the second factor. -/
  mul_add_mid : ∀ u v₁ v₂ w : A, br u (v₁ + v₂) w = br u v₁ w + br u v₂ w
  /-- Additivity in the third factor. -/
  mul_add_right : ∀ u v w₁ w₂ : A, br u v (w₁ + w₂) = br u v w₁ + br u v w₂
  /-- Scalar homogeneity: either `ℂ`-trilinear or conjugate-linear in the middle argument. -/
  linear_or_conjLinear : IsComplexTrilinear br ∨ IsConjLinearTernary br

/-- A *`ℂ`-linear ternary algebra* is a complex vector space equipped with an additive,
`ℂ`-trilinear ternary multiplication. -/
class ComplexTernaryAlgebra (A : Type*) [AddCommGroup A] [Module ℂ A] extends Ternar A where
  /-- Additivity in the first factor. -/
  mul_add_left : ∀ u₁ u₂ v w : A, br (u₁ + u₂) v w = br u₁ v w + br u₂ v w
  /-- Additivity in the second factor. -/
  mul_add_mid : ∀ u v₁ v₂ w : A, br u (v₁ + v₂) w = br u v₁ w + br u v₂ w
  /-- Additivity in the third factor. -/
  mul_add_right : ∀ u v w₁ w₂ : A, br u v (w₁ + w₂) = br u v w₁ + br u v w₂
  /-- Complex homogeneity in the first factor. -/
  mul_smul_left : ∀ (α : ℂ) (u v w : A), br (α • u) v w = α • br u v w
  /-- Complex homogeneity in the second factor. -/
  mul_smul_mid : ∀ (α : ℂ) (u v w : A), br u (α • v) w = α • br u v w
  /-- Complex homogeneity in the third factor. -/
  mul_smul_right : ∀ (α : ℂ) (u v w : A), br u v (α • w) = α • br u v w

/-- Every `ComplexTernaryAlgebra` is a `TernaryAlgebra`. -/
instance instTernaryAlgebraOfComplex (A : Type*) [AddCommGroup A] [Module ℂ A]
    [ComplexTernaryAlgebra A] : TernaryAlgebra A where
  mul_add_left := ComplexTernaryAlgebra.mul_add_left
  mul_add_mid := ComplexTernaryAlgebra.mul_add_mid
  mul_add_right := ComplexTernaryAlgebra.mul_add_right
  linear_or_conjLinear := Or.inl <| (isComplexTrilinear_iff _).mpr
    ⟨ComplexTernaryAlgebra.mul_smul_left,
     ComplexTernaryAlgebra.mul_smul_mid,
     ComplexTernaryAlgebra.mul_smul_right⟩

/-- A *conjugate-linear ternary algebra* is a complex vector space equipped with an additive
ternary multiplication that is `ℂ`-linear in the first and third factors and conjugate-linear
(`star α • ·`) in the second factor. -/
class ConjLinearTernaryAlgebra (A : Type*) [AddCommGroup A] [Module ℂ A] extends Ternar A where
  /-- Additivity in the first factor. -/
  mul_add_left : ∀ u₁ u₂ v w : A, br (u₁ + u₂) v w = br u₁ v w + br u₂ v w
  /-- Additivity in the second factor. -/
  mul_add_mid : ∀ u v₁ v₂ w : A, br u (v₁ + v₂) w = br u v₁ w + br u v₂ w
  /-- Additivity in the third factor. -/
  mul_add_right : ∀ u v w₁ w₂ : A, br u v (w₁ + w₂) = br u v w₁ + br u v w₂
  /-- Complex homogeneity in the first factor. -/
  mul_smul_left : ∀ (α : ℂ) (u v w : A), br (α • u) v w = α • br u v w
  /-- Conjugate homogeneity in the second factor. -/
  mul_smul_mid : ∀ (α : ℂ) (u v w : A), br u (α • v) w = star α • br u v w
  /-- Complex homogeneity in the third factor. -/
  mul_smul_right : ∀ (α : ℂ) (u v w : A), br u v (α • w) = α • br u v w

/-- Every `ConjLinearTernaryAlgebra` is a `TernaryAlgebra`. -/
instance instTernaryAlgebraOfConjLinear (A : Type*) [AddCommGroup A] [Module ℂ A]
    [ConjLinearTernaryAlgebra A] : TernaryAlgebra A where
  mul_add_left := ConjLinearTernaryAlgebra.mul_add_left
  mul_add_mid := ConjLinearTernaryAlgebra.mul_add_mid
  mul_add_right := ConjLinearTernaryAlgebra.mul_add_right
  linear_or_conjLinear := Or.inr <| (isConjLinearTernary_iff _).mpr
    ⟨ConjLinearTernaryAlgebra.mul_smul_left,
     ConjLinearTernaryAlgebra.mul_smul_mid,
     ConjLinearTernaryAlgebra.mul_smul_right⟩

/-- *Associativity of the first kind* (`(s·u·v)·x·y = s·(u·v·x)·y = s·u·(v·x·y)`). -/
class IsFirstKindAssoc (T : Type*) [Ternar T] : Prop where
  /-- Left-to-middle associativity of the first kind. -/
  br_assoc_mid : ∀ s u v x y : T, Ternar.br (Ternar.br s u v) x y = Ternar.br s (Ternar.br u v x) y
  /-- Outer associativity `(s·u·v)·x·y = s·u·(v·x·y)`. -/
  br_assoc_right :
    ∀ s u v x y : T, Ternar.br (Ternar.br s u v) x y = Ternar.br s u (Ternar.br v x y)

/-- *Associativity of the second kind* (`(s·u·v)·x·y = s·(x·v·u)·y = s·u·(v·x·y)`), stated as a
mixin on `Ternar T` compatible with `Semiheap T`. -/
class IsSecondKindAssoc (T : Type*) [Ternar T] : Prop where
  /-- Left-to-middle skew-associativity `(s·u·v)·x·y = s·(x·v·u)·y`. -/
  br_assoc_left :
    ∀ s u v x y : T, Ternar.br (Ternar.br s u v) x y = Ternar.br s (Ternar.br x v u) y
  /-- Outer associativity `(s·u·v)·x·y = s·u·(v·x·y)`. -/
  br_assoc_right :
    ∀ s u v x y : T, Ternar.br (Ternar.br s u v) x y = Ternar.br s u (Ternar.br v x y)

/-- Every `Semiheap` (`PaperLib.Algebra.Semiheap.Defs`) satisfies second-kind associativity. -/
instance instIsSecondKindAssocOfSemiheap (S : Type*) [Semiheap S] : IsSecondKindAssoc S where
  br_assoc_left := Semiheap.br_assoc_left
  br_assoc_right := Semiheap.br_assoc_right

/-- Conversely, any `Ternar` satisfying `IsSecondKindAssoc` is a `Semiheap`. -/
@[instance_reducible]
def toSemiheapOfIsSecondKindAssoc (T : Type*) [Ternar T] [IsSecondKindAssoc T] : Semiheap T where
  br_assoc_left := IsSecondKindAssoc.br_assoc_left
  br_assoc_right := IsSecondKindAssoc.br_assoc_right

/-- The *ternary `ω`-commutator* (`[s, u, v] = s·u·v + ω u·v·s + ω̄ v·s·u + v·u·s + ω̄ u·s·v +
ω s·v·u`). -/
def omegaCommutator {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] (ω : ℂ) (s u v : A) :
    A :=
  Ternar.br s u v + ω • Ternar.br u v s + star ω • Ternar.br v s u +
    Ternar.br v u s + star ω • Ternar.br u s v + ω • Ternar.br s v u

/-- Unapplied definitional form of `omegaCommutator`. -/
theorem omegaCommutator_def {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] (ω : ℂ) :
    (omegaCommutator ω : A → A → A → A) = fun s u v ↦
      Ternar.br s u v + ω • Ternar.br u v s + star ω • Ternar.br v s u +
        Ternar.br v u s + star ω • Ternar.br u s v + ω • Ternar.br s v u := by rfl

@[simp] theorem omegaCommutator_apply {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A]
    (ω : ℂ) (s u v : A) :
    omegaCommutator ω s u v =
      Ternar.br s u v + ω • Ternar.br u v s + star ω • Ternar.br v s u +
        Ternar.br v u s + star ω • Ternar.br u s v + ω • Ternar.br s v u := by rfl

/-- The *ternary `ω̄`-commutator* (`⟦s, u, v⟧ = s·u·v + ω̄ u·v·s + ω v·s·u + v·u·s + ω u·s·v +
ω̄ s·v·u`). -/
def omegaConjCommutator {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] (ω : ℂ)
    (s u v : A) : A :=
  Ternar.br s u v + star ω • Ternar.br u v s + ω • Ternar.br v s u +
    Ternar.br v u s + ω • Ternar.br u s v + star ω • Ternar.br s v u

/-- Unapplied definitional form of `omegaConjCommutator`. -/
theorem omegaConjCommutator_def {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] (ω : ℂ) :
    (omegaConjCommutator ω : A → A → A → A) = fun s u v ↦
      Ternar.br s u v + star ω • Ternar.br u v s + ω • Ternar.br v s u +
        Ternar.br v u s + ω • Ternar.br u s v + star ω • Ternar.br s v u := by rfl

@[simp] theorem omegaConjCommutator_apply {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A]
    (ω : ℂ) (s u v : A) :
    omegaConjCommutator ω s u v =
      Ternar.br s u v + star ω • Ternar.br u v s + ω • Ternar.br v s u +
        Ternar.br v u s + ω • Ternar.br u s v + star ω • Ternar.br s v u := by rfl

/-- The *truncated ternary `ω`-commutator* (`[s, u, v] = v·s·u + ω s·u·v + ω̄ u·v·s`) used on
left-commutative ternary algebras. -/
def truncatedOmegaCommutator {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] (ω : ℂ)
    (s u v : A) : A :=
  Ternar.br v s u + ω • Ternar.br s u v + star ω • Ternar.br u v s

/-- Unapplied definitional form of `truncatedOmegaCommutator`. -/
theorem truncatedOmegaCommutator_def {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A]
    (ω : ℂ) :
    (truncatedOmegaCommutator ω : A → A → A → A) = fun s u v ↦
      Ternar.br v s u + ω • Ternar.br s u v + star ω • Ternar.br u v s := by rfl

@[simp] theorem truncatedOmegaCommutator_apply {A : Type*} [AddCommGroup A] [Module ℂ A]
    [Ternar A] (ω : ℂ) (s u v : A) :
    truncatedOmegaCommutator ω s u v =
      Ternar.br v s u + ω • Ternar.br s u v + star ω • Ternar.br u v s := by rfl

section AssocBinaryTernary

/-- Wraps an associative algebra `A` with ternary product `u · v · w = u * v * w`. -/
structure BinaryTernary (A : Type*) : Type _ where
  /-- Wraps `a : A` into `BinaryTernary A`. -/
  ofVal ::
  /-- Underlying value in `A`. -/
  val : A

namespace BinaryTernary

/-- Extensionality for `BinaryTernary A` by underlying value equality. -/
@[ext] theorem ext {A : Type*} {x y : BinaryTernary A} (h : x.val = y.val) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; simp only at h; subst h; rfl

@[simp] theorem val_ofVal {A : Type*} (a : A) : (ofVal a).val = a := by rfl

/-- Additive abelian group structure on `BinaryTernary A`. -/
instance instAddCommGroup {A : Type*} [AddCommGroup A] : AddCommGroup (BinaryTernary A) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg ofVal (add_assoc _ _ _)
  zero_add _ := congrArg ofVal (zero_add _)
  add_zero _ := congrArg ofVal (add_zero _)
  nsmul_zero _ := congrArg ofVal (zero_nsmul _)
  nsmul_succ _ _ := congrArg ofVal (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofVal (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofVal (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofVal (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofVal (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofVal (neg_add_cancel _)
  add_comm _ _ := congrArg ofVal (add_comm _ _)

/-- Module structure on `BinaryTernary A`. -/
instance instModule {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (BinaryTernary A) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := congrArg ofVal (one_smul _ _)
  mul_smul _ _ _ := congrArg ofVal (mul_smul _ _ _)
  smul_zero _ := congrArg ofVal (smul_zero _)
  smul_add _ _ _ := congrArg ofVal (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofVal (add_smul _ _ _)
  zero_smul _ := congrArg ofVal (zero_smul _ _)

/-- Ternary product `x · y · z = x * y * z` on `BinaryTernary A`. -/
instance instTernar {A : Type*} [Mul A] : Ternar (BinaryTernary A) where
  br x y z := ⟨x.val * y.val * z.val⟩

@[simp] theorem val_add {A : Type*} [AddCommGroup A] (x y : BinaryTernary A) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_zero {A : Type*} [AddCommGroup A] : (0 : BinaryTernary A).val = 0 := by rfl
@[simp] theorem val_smul {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] (c : R)
    (x : BinaryTernary A) : (c • x).val = c • x.val := by rfl
@[simp] theorem val_br {A : Type*} [Mul A] (x y z : BinaryTernary A) :
    (Ternar.br x y z).val = x.val * y.val * z.val := by rfl

/-- Complex-trilinear ternary algebra structure on `BinaryTernary A` over a `ℂ`-algebra `A`. -/
instance instComplexTernaryAlgebra {A : Type*} [Ring A] [Algebra ℂ A] :
    ComplexTernaryAlgebra (BinaryTernary A) where
  mul_add_left _ _ _ _ := ext (by simp [add_mul])
  mul_add_mid _ _ _ _ := ext (by simp [mul_add, add_mul])
  mul_add_right _ _ _ _ := ext (by simp [mul_add])
  mul_smul_left _ _ _ _ := ext (by simp)
  mul_smul_mid _ _ _ _ := ext (by simp)
  mul_smul_right _ _ _ _ := ext (by simp)

/-- Every semigroup wrapped in `BinaryTernary A` is associative of the first kind. -/
instance instIsFirstKindAssoc {A : Type*} [Semigroup A] :
    IsFirstKindAssoc (BinaryTernary A) where
  br_assoc_mid _ _ _ _ _ := ext (by simp only [val_br, mul_assoc])
  br_assoc_right _ _ _ _ _ := ext (by simp only [val_br, mul_assoc])

end BinaryTernary

/-- Wraps an associative algebra `A` with reversed ternary product `u · v · w = w * v * u`. -/
structure RevBinaryTernary (A : Type*) : Type _ where
  /-- Wraps `a : A` into `RevBinaryTernary A`. -/
  ofVal ::
  /-- Underlying value in `A`. -/
  val : A

namespace RevBinaryTernary

/-- Extensionality for `RevBinaryTernary A` by underlying value equality. -/
@[ext] theorem ext {A : Type*} {x y : RevBinaryTernary A} (h : x.val = y.val) : x = y := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; simp only at h; subst h; rfl

@[simp] theorem val_ofVal {A : Type*} (a : A) : (ofVal a).val = a := by rfl

/-- Additive abelian group structure on `RevBinaryTernary A`. -/
instance instAddCommGroup {A : Type*} [AddCommGroup A] : AddCommGroup (RevBinaryTernary A) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg ofVal (add_assoc _ _ _)
  zero_add _ := congrArg ofVal (zero_add _)
  add_zero _ := congrArg ofVal (add_zero _)
  nsmul_zero _ := congrArg ofVal (zero_nsmul _)
  nsmul_succ _ _ := congrArg ofVal (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofVal (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofVal (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofVal (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofVal (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofVal (neg_add_cancel _)
  add_comm _ _ := congrArg ofVal (add_comm _ _)

/-- Module structure on `RevBinaryTernary A`. -/
instance instModule {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (RevBinaryTernary A) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := congrArg ofVal (one_smul _ _)
  mul_smul _ _ _ := congrArg ofVal (mul_smul _ _ _)
  smul_zero _ := congrArg ofVal (smul_zero _)
  smul_add _ _ _ := congrArg ofVal (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofVal (add_smul _ _ _)
  zero_smul _ := congrArg ofVal (zero_smul _ _)

/-- Reversed ternary product `x · y · z = z * y * x` on `RevBinaryTernary A`. -/
instance instTernar {A : Type*} [Mul A] : Ternar (RevBinaryTernary A) where
  br x y z := ⟨z.val * y.val * x.val⟩

@[simp] theorem val_add {A : Type*} [AddCommGroup A] (x y : RevBinaryTernary A) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_zero {A : Type*} [AddCommGroup A] :
    (0 : RevBinaryTernary A).val = 0 := by rfl
@[simp] theorem val_smul {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] (c : R)
    (x : RevBinaryTernary A) : (c • x).val = c • x.val := by rfl
@[simp] theorem val_br {A : Type*} [Mul A] (x y z : RevBinaryTernary A) :
    (Ternar.br x y z).val = z.val * y.val * x.val := by rfl

/-- Complex-trilinear ternary algebra structure on `RevBinaryTernary A` over a `ℂ`-algebra `A`. -/
instance instComplexTernaryAlgebra {A : Type*} [Ring A] [Algebra ℂ A] :
    ComplexTernaryAlgebra (RevBinaryTernary A) where
  mul_add_left _ _ _ _ := ext (by simp [mul_add])
  mul_add_mid _ _ _ _ := ext (by simp [mul_add, add_mul])
  mul_add_right _ _ _ _ := ext (by simp [add_mul])
  mul_smul_left _ _ _ _ := ext (by simp)
  mul_smul_mid _ _ _ _ := ext (by simp)
  mul_smul_right _ _ _ _ := ext (by simp)

/-- Every semigroup wrapped in `RevBinaryTernary A` is associative of the first kind. -/
instance instIsFirstKindAssoc {A : Type*} [Semigroup A] :
    IsFirstKindAssoc (RevBinaryTernary A) where
  br_assoc_mid _ _ _ _ _ := ext (by simp only [val_br, mul_assoc])
  br_assoc_right _ _ _ _ _ := ext (by simp only [val_br, mul_assoc])

end RevBinaryTernary

end AssocBinaryTernary

end Papers.arxiv_2510_23433
