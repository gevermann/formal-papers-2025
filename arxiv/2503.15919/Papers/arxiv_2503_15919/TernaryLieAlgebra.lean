module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Ternary associator,
   ternary commutator and ternary Lie algebra at cube roots of unity", arXiv:2503.15919,
   https://arxiv.org/abs/2503.15919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15919.Basic
public import Papers.arxiv_2503_15919.GA15Identity
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Ternary Lie Algebras at Cube Roots of Unity (Section 3)

Formalization of Section 3 (pp. 8–9, Definitions 3–4, Eqs. (24)–(27)) of Viktor Abramov,
*Ternary associator, ternary commutator and ternary Lie algebra at cube roots of unity*
(`arXiv:2503.15919`):

1. **Ternary `ω`-Lie algebra (Definition 3, Eq. (24))**: a complex ternary algebra
   `(𝒯, [-,-,-])` satisfying cyclic `ω`-symmetry `[a, b, c] = ω [b, c, a] = \bar\omega [c, a, b]`
   and the `GA(1,5)`-identity `Ω(a₀, a₁, a₂, a₃, a₄) = 0`, together with diagonal vanishing
   `[a, a, a] = 0`.
2. **Induced ternary `ω`-Lie algebras**: any complex ternary algebra associative of the first
   kind (`IsAssocFirstKind`) or second kind (`Semiheap`) becomes a ternary `ω`-Lie algebra under
   the ternary `ω`-commutator `ternaryComm ω`.
3. **Morphisms, isomorphisms, ideals, and simplicity (Definition 4)**: `TernaryLieHom`,
   `TernaryLieEquiv`, `TernaryLieIdeal` (with derived closure in all three bracket slots), and
   `IsSimpleTernaryLie`.
4. **Structure constants (Eqs. (25)–(27))**: tensor components `C^m_{ikl}` with respect to a
   `ℂ`-basis, their cyclic `ω`-symmetry, the `GA(1,5)` quadratic identities, and reconstruction of
   a ternary `ω`-Lie algebra on `ι → ℂ` from structure constants.

## Source correspondence

Compiled source `abramov.tex` (`arXiv:2503.15919`):
- Section 3 (`abramov.tex`, lines 364–403):
  - Definition 3: `TernaryLieAlgebra`,
    `TernaryLieAlgebra.br_cyclic_twice`, `TernaryLieAlgebra.br_self`.
  - Induced structure from associative ternary algebras (line 363): `TernaryCommBracket`,
    `instTernaryLieAlgebraOfIsAssocFirstKind`, `instTernaryLieAlgebraOfSemiheap`.
  - Definition 4 (line 382): `TernaryLieIdeal`, `TernaryLieIdeal.br_mem_mid`,
    `TernaryLieIdeal.br_mem_right`, `IsSimpleTernaryLie`.
  - Structure constants (Eqs. (25)–(27), lines 385–403): `structureConstants`,
    `br_eq_sum_structureConstants`, `structureConstants_cyclic`,
    `structureConstants_cyclic_twice`, `structureConstants_ga15`, `StructConstSpace`.

## Formalization Notes

None for Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2503_15919

open scoped Ternar

/-! ### 1. Definition of Ternary $\omega$-Lie Algebra (Definition 3, Eq. (24)) -/

/-- The 20-term $GA(1, 5)$-sum `∑ ρ ∈ GA(1,5), ⁅⁅a (ρ 0), a (ρ 1), a (ρ 2)⁆, a (ρ 3), a (ρ 4)⁆`
for an abstract ternary bracket `⁅-, -, -⁆` (Eq. (24) of Abramov). -/
def bracketOmegaPoly {𝒯 : Type*} [AddCommMonoid 𝒯] [Ternar 𝒯] (a : Fin 5 → 𝒯) : 𝒯 :=
  ∑ ρ : ga15Subgroup, permDoubleBr (fun x y z ↦ ⁅x, y, z⁆) ρ.1 a

/-- Definitional expansion of `bracketOmegaPoly`. -/
theorem bracketOmegaPoly_def {𝒯 : Type*} [AddCommMonoid 𝒯] [Ternar 𝒯] (a : Fin 5 → 𝒯) :
    bracketOmegaPoly a =
      ∑ ρ : ga15Subgroup, permDoubleBr (fun x y z ↦ ⁅x, y, z⁆) ρ.1 a := rfl

/-- Coset decomposition of `bracketOmegaPoly a` over `(k, j) : Fin 5 × Fin 4` via `σ^k * τ^j`. -/
theorem bracketOmegaPoly_eq_cyclicSum5 {𝒯 : Type*} [AddCommMonoid 𝒯] [Ternar 𝒯] (a : Fin 5 → 𝒯) :
    bracketOmegaPoly a =
      ∑ k : Fin 5, ∑ j : Fin 4,
        permDoubleBr (fun x y z ↦ ⁅x, y, z⁆) (sigmaPerm ^ k.val * tauPerm ^ j.val) a := by
  unfold bracketOmegaPoly
  let hmem : ∀ p : Fin 5 × Fin 4, sigmaPerm ^ p.1.val * tauPerm ^ p.2.val ∈ ga15Subgroup :=
    fun p ↦ Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
  have hex :
      ∀ ρ : ga15Subgroup, ∃ p : Fin 5 × Fin 4, sigmaPerm ^ p.1.val * tauPerm ^ p.2.val = ρ.1 := by
    intro ρ
    rcases Set.mem_range.mp ((Set.ext_iff.mp ga15Subgroup_eq_range_cosets ρ.1).mp ρ.2) with
      ⟨p, hp⟩
    exact ⟨p, hp⟩
  let φ : Fin 5 × Fin 4 ≃ ga15Subgroup :=
    { toFun := fun p ↦ ⟨sigmaPerm ^ p.1.val * tauPerm ^ p.2.val, hmem p⟩
      invFun := fun ρ ↦ Classical.choose (hex ρ)
      left_inv := fun p ↦ coset_injective
        (Classical.choose_spec (hex ⟨sigmaPerm ^ p.1.val * tauPerm ^ p.2.val, hmem p⟩))
      right_inv := fun ρ ↦ Subtype.ext (Classical.choose_spec (hex ρ)) }
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type]
  rfl

/-- A ternary Lie algebra at a cube root of unity `ω` (ternary `ω`-Lie algebra, Definition 3 of
Abramov): a complex ternary algebra whose
ternary bracket satisfies cyclic `ω`-symmetry and the `GA(1,5)`-identity. -/
class TernaryLieAlgebra (ω : ℂ) (𝒯 : Type*) [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯]
    [TernaryAlgebra 𝒯] : Prop where
  /-- Cyclic `ω`-symmetry: `⁅a, b, c⁆ = ω • ⁅b, c, a⁆`. -/
  protected br_cyclic : ∀ a b c : 𝒯, ⁅a, b, c⁆ = ω • ⁅b, c, a⁆
  /-- The `GA(1,5)`-identity
  `∑_{ρ ∈ GA(1,5)} ⁅⁅a_{ρ(0)}, a_{ρ(1)}, a_{ρ(2)}⁆, a_{ρ(3)}, a_{ρ(4)}⁆ = 0`. -/
  protected ga15_id : ∀ a : Fin 5 → 𝒯, bracketOmegaPoly a = 0

section TernaryLieProperties

variable {ω : ℂ} {𝒯 : Type*} [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯] [TernaryAlgebra 𝒯]
  [TernaryLieAlgebra ω 𝒯]

/-- Cyclic `ω`-symmetry of a ternary `ω`-Lie bracket. -/
theorem TernaryLieAlgebra.cyclic (a b c : 𝒯) : ⁅a, b, c⁆ = ω • ⁅b, c, a⁆ :=
  TernaryLieAlgebra.br_cyclic a b c

/-- Double cyclic symmetry `⁅a, b, c⁆ = star ω • ⁅c, a, b⁆` (Definition 3, first bullet). -/
theorem TernaryLieAlgebra.cyclic_twice (hω : IsPrimitiveCubeRoot ω) (a b c : 𝒯) :
    ⁅a, b, c⁆ = star ω • ⁅c, a, b⁆ := by
  rw [TernaryLieAlgebra.cyclic (ω := ω) a b c, TernaryLieAlgebra.cyclic (ω := ω) b c a,
    ← mul_smul, ← sq, hω.sq_eq_star]

end TernaryLieProperties

/-- The `GA(1,5)`-identity in a ternary `ω`-Lie algebra (Definition 3, second bullet). -/
theorem TernaryLieAlgebra.bracketOmegaPoly_eq_zero (ω : ℂ) {𝒯 : Type*} [AddCommGroup 𝒯]
    [Module ℂ 𝒯] [Ternar 𝒯] [TernaryAlgebra 𝒯] [TernaryLieAlgebra ω 𝒯] (a : Fin 5 → 𝒯) :
    bracketOmegaPoly a = 0 :=
  TernaryLieAlgebra.ga15_id ω a

section TernaryLieProperties

variable {ω : ℂ} {𝒯 : Type*} [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯] [TernaryAlgebra 𝒯]
  [TernaryLieAlgebra ω 𝒯]

/-- Diagonal vanishing `⁅a, a, a⁆ = 0` in any ternary `ω`-Lie algebra (used in Eq. (41)). -/
theorem TernaryLieAlgebra.br_self (hω : IsPrimitiveCubeRoot ω) (a : 𝒯) : ⁅a, a, a⁆ = 0 := by
  have h1 : ⁅a, a, a⁆ = ω • ⁅a, a, a⁆ := TernaryLieAlgebra.cyclic (ω := ω) a a a
  have h2 : ⁅a, a, a⁆ = star ω • ⁅a, a, a⁆ := TernaryLieAlgebra.cyclic_twice hω a a a
  have hsum : (3 : ℂ) • ⁅a, a, a⁆ = 0 := by
    calc (3 : ℂ) • ⁅a, a, a⁆
        = ⁅a, a, a⁆ + ⁅a, a, a⁆ + ⁅a, a, a⁆ := by module
      _ = ⁅a, a, a⁆ + ω • ⁅a, a, a⁆ + star ω • ⁅a, a, a⁆ := by
          nth_rw 2 [h1]
          nth_rw 3 [h2]
      _ = (1 + ω + star ω) • ⁅a, a, a⁆ := by module
      _ = (0 : ℂ) • ⁅a, a, a⁆ := by rw [hω.one_add_add_star]
      _ = 0 := zero_smul ℂ _
  have h3 : ((3 : ℂ)⁻¹ * 3) • ⁅a, a, a⁆ = (3 : ℂ)⁻¹ • ((3 : ℂ) • ⁅a, a, a⁆) :=
    mul_smul _ _ _
  rw [hsum, smul_zero] at h3
  have hne : (3 : ℂ) ≠ 0 := by norm_num
  rw [inv_mul_cancel₀ hne, one_smul] at h3
  exact h3

end TernaryLieProperties

/-! ### 2. Induced Ternary $\omega$-Lie Algebras from Associative Ternary Algebras -/

/-- Wrapper type equipping a complex ternary algebra `𝒜` with the ternary `ω`-commutator
`ternaryComm ω` as its ternary bracket (Section 3, p. 8). -/
@[ext] structure TernaryCommBracket (_ω : ℂ) (𝒜 : Type*) where
  /-- Underlying element of `𝒜`. -/
  val : 𝒜

namespace TernaryCommBracket

/-- Equivalence between `TernaryCommBracket ω 𝒜` and `𝒜`. -/
def equiv (ω : ℂ) (𝒜 : Type*) : TernaryCommBracket ω 𝒜 ≃ 𝒜 where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instZero (ω : ℂ) (𝒜 : Type*) [Zero 𝒜] : Zero (TernaryCommBracket ω 𝒜) := ⟨⟨0⟩⟩
instance instAdd (ω : ℂ) (𝒜 : Type*) [Add 𝒜] : Add (TernaryCommBracket ω 𝒜) :=
  ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance instNeg (ω : ℂ) (𝒜 : Type*) [Neg 𝒜] : Neg (TernaryCommBracket ω 𝒜) :=
  ⟨fun a ↦ ⟨-a.val⟩⟩
instance instSub (ω : ℂ) (𝒜 : Type*) [Sub 𝒜] : Sub (TernaryCommBracket ω 𝒜) :=
  ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance instSMul (ω : ℂ) (R : Type*) (𝒜 : Type*) [SMul R 𝒜] :
    SMul R (TernaryCommBracket ω 𝒜) :=
  ⟨fun r a ↦ ⟨r • a.val⟩⟩

instance instAddCommGroup (ω : ℂ) (𝒜 : Type*) [AddCommGroup 𝒜] :
    AddCommGroup (TernaryCommBracket ω 𝒜) where
  add_assoc a b c := congrArg mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg mk (zero_add a.val)
  add_zero a := congrArg mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg mk (succ_nsmul a.val n)
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := congrArg mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg mk (neg_add_cancel a.val)
  add_comm a b := congrArg mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg mk (sub_eq_add_neg a.val b.val)

instance instModule (ω : ℂ) (𝒜 : Type*) [AddCommGroup 𝒜] [Module ℂ 𝒜] :
    Module ℂ (TernaryCommBracket ω 𝒜) where
  one_smul a := congrArg mk (one_smul ℂ a.val)
  mul_smul r s a := congrArg mk (mul_smul r s a.val)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r a b := congrArg mk (smul_add r a.val b.val)
  add_smul r s a := congrArg mk (add_smul r s a.val)
  zero_smul a := congrArg mk (zero_smul ℂ a.val)

instance instNontrivial (ω : ℂ) (𝒜 : Type*) [Nontrivial 𝒜] :
    Nontrivial (TernaryCommBracket ω 𝒜) :=
  ⟨let ⟨x, y, hxy⟩ := exists_pair_ne 𝒜; ⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg val h)⟩⟩

instance instTernar (ω : ℂ) (𝒜 : Type*) [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] :
    Ternar (TernaryCommBracket ω 𝒜) where
  br a b c := ⟨ternaryComm ω a.val b.val c.val⟩

/-- Definitional unfolding of the bracket on `TernaryCommBracket ω 𝒜`. -/
@[simp] theorem br_def (ω : ℂ) {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]
    (a b c : TernaryCommBracket ω 𝒜) :
    ⁅a, b, c⁆ = ⟨ternaryComm ω a.val b.val c.val⟩ := rfl

instance instTernaryAlgebra (ω : ℂ) (𝒜 : Type*) [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜]
    [TernaryAlgebra 𝒜] : TernaryAlgebra (TernaryCommBracket ω 𝒜) where
  add_br a₁ a₂ b c := congrArg mk (add_ternaryComm ω a₁.val a₂.val b.val c.val)
  br_add_mid a b₁ b₂ c := congrArg mk (ternaryComm_add_mid ω a.val b₁.val b₂.val c.val)
  br_add a b c₁ c₂ := congrArg mk (ternaryComm_add ω a.val b.val c₁.val c₂.val)
  smul_br z a b c := congrArg mk (smul_ternaryComm ω z a.val b.val c.val)
  br_smul_mid z a b c := congrArg mk (ternaryComm_smul_mid ω z a.val b.val c.val)
  br_smul z a b c := congrArg mk (ternaryComm_smul ω z a.val b.val c.val)

/-- Compatibility of `bracketOmegaPoly` on `TernaryCommBracket ω 𝒜` with `omegaPoly ω` on `𝒜`. -/
theorem bracketOmegaPoly_val {ω : ℂ} {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    [Ternar 𝒜] (a : Fin 5 → TernaryCommBracket ω 𝒜) :
    (bracketOmegaPoly a).val = omegaPoly ω (fun i ↦ (a i).val) := by
  rw [bracketOmegaPoly_def, omegaPoly_def]
  have hsum : ∀ s : Finset ga15Subgroup,
      (∑ ρ ∈ s, permDoubleBr (fun x y z ↦ ⁅x, y, z⁆) ρ.1 a).val =
        ∑ ρ ∈ s, permDoubleBr (ternaryComm ω) ρ.1 (fun i ↦ (a i).val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg₂ (· + ·) rfl ih
  exact hsum Finset.univ

/-- A complex ternary algebra associative of the first kind becomes a ternary `ω`-Lie algebra
under the ternary `ω`-commutator (Section 3, p. 8). -/
theorem toTernaryLieAlgebraOfIsAssocFirstKind {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (𝒜 : Type*)
    [AddCommGroup 𝒜] [Module ℂ 𝒜] [Ternar 𝒜] [TernaryAlgebra 𝒜] [IsAssocFirstKind 𝒜] :
    TernaryLieAlgebra ω (TernaryCommBracket ω 𝒜) where
  br_cyclic a b c := congrArg mk (ternaryComm_cyclic hω a.val b.val c.val)
  ga15_id a :=
    congrArg mk ((bracketOmegaPoly_val a).trans
      (omegaPoly_eq_zero_of_isAssocFirstKind hω (fun i ↦ (a i).val)))

/-- A complex ternary algebra associative of the second kind (`Semiheap`) becomes a ternary
`ω`-Lie algebra under the ternary `ω`-commutator (Section 3, p. 8). -/
theorem toTernaryLieAlgebraOfSemiheap {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (𝒜 : Type*)
    [AddCommGroup 𝒜] [Module ℂ 𝒜] [Semiheap 𝒜] [TernaryAlgebra 𝒜] :
    TernaryLieAlgebra ω (TernaryCommBracket ω 𝒜) where
  br_cyclic a b c := congrArg mk (ternaryComm_cyclic hω a.val b.val c.val)
  ga15_id a :=
    congrArg mk ((bracketOmegaPoly_val a).trans
      (omegaPoly_eq_zero_of_semiheap hω (fun i ↦ (a i).val)))

end TernaryCommBracket

/-! ### 3. Morphisms, Isomorphisms, Ideals, and Simplicity (Definition 4) -/

/-- A homomorphism of ternary `ω`-Lie algebras: a `ℂ`-linear map preserving the ternary bracket. -/
structure TernaryLieHom (ω : ℂ) (𝒯₁ 𝒯₂ : Type*) [AddCommGroup 𝒯₁] [Module ℂ 𝒯₁] [Ternar 𝒯₁]
    [AddCommGroup 𝒯₂] [Module ℂ 𝒯₂] [Ternar 𝒯₂] extends 𝒯₁ →ₗ[ℂ] 𝒯₂ where
  /-- Compatibility with the ternary bracket. -/
  map_br' : ∀ a b c : 𝒯₁, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆

/-- Underlying ternary-magma homomorphism of a `TernaryLieHom`. -/
def TernaryLieHom.toTernarHom {ω : ℂ} {𝒯₁ 𝒯₂ : Type*} [AddCommGroup 𝒯₁] [Module ℂ 𝒯₁] [Ternar 𝒯₁]
    [AddCommGroup 𝒯₂] [Module ℂ 𝒯₂] [Ternar 𝒯₂] (f : TernaryLieHom ω 𝒯₁ 𝒯₂) :
    TernarHom 𝒯₁ 𝒯₂ where
  toFun := f.toFun
  map_br' := f.map_br'

/-- An isomorphism of ternary `ω`-Lie algebras: a `ℂ`-linear equivalence preserving the ternary
bracket. -/
structure TernaryLieEquiv (ω : ℂ) (𝒯₁ 𝒯₂ : Type*) [AddCommGroup 𝒯₁] [Module ℂ 𝒯₁] [Ternar 𝒯₁]
    [AddCommGroup 𝒯₂] [Module ℂ 𝒯₂] [Ternar 𝒯₂] extends 𝒯₁ ≃ₗ[ℂ] 𝒯₂ where
  /-- Compatibility with the ternary bracket. -/
  map_br' : ∀ a b c : 𝒯₁, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆

/-- Underlying ternary-magma equivalence of a `TernaryLieEquiv`. -/
def TernaryLieEquiv.toTernarEquiv {ω : ℂ} {𝒯₁ 𝒯₂ : Type*} [AddCommGroup 𝒯₁] [Module ℂ 𝒯₁]
    [Ternar 𝒯₁] [AddCommGroup 𝒯₂] [Module ℂ 𝒯₂] [Ternar 𝒯₂] (e : TernaryLieEquiv ω 𝒯₁ 𝒯₂) :
    TernarEquiv 𝒯₁ 𝒯₂ where
  toEquiv := e.toEquiv
  map_br' := e.map_br'

namespace TernaryLieEquiv

variable {ω : ℂ} {𝒯₁ 𝒯₂ 𝒯₃ : Type*} [AddCommGroup 𝒯₁] [Module ℂ 𝒯₁] [Ternar 𝒯₁]
  [AddCommGroup 𝒯₂] [Module ℂ 𝒯₂] [Ternar 𝒯₂] [AddCommGroup 𝒯₃] [Module ℂ 𝒯₃] [Ternar 𝒯₃]

instance : CoeFun (TernaryLieEquiv ω 𝒯₁ 𝒯₂) (fun _ ↦ 𝒯₁ → 𝒯₂) where
  coe e := e.toFun

/-- Coercion to `LinearEquiv` agrees with function application. -/
theorem coe_toLinearEquiv (e : TernaryLieEquiv ω 𝒯₁ 𝒯₂) (x : 𝒯₁) :
    e.toLinearEquiv x = e x := rfl

/-- A ternary `ω`-Lie isomorphism preserves the ternary bracket. -/
theorem map_br (e : TernaryLieEquiv ω 𝒯₁ 𝒯₂) (a b c : 𝒯₁) :
    e ⁅a, b, c⁆ = ⁅e a, e b, e c⁆ :=
  e.map_br' a b c

/-- Construct a `TernaryLieEquiv` from a `ℂ`-linear equivalence preserving the ternary bracket. -/
def ofLinearEquiv (e : 𝒯₁ ≃ₗ[ℂ] 𝒯₂) (hbr : ∀ a b c : 𝒯₁, e ⁅a, b, c⁆ = ⁅e a, e b, e c⁆) :
    TernaryLieEquiv ω 𝒯₁ 𝒯₂ where
  toLinearEquiv := e
  map_br' := hbr

/-- Identity isomorphism of a ternary `ω`-Lie algebra. -/
def refl (ω : ℂ) (𝒯 : Type*) [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯] :
    TernaryLieEquiv ω 𝒯 𝒯 where
  toLinearEquiv := LinearEquiv.refl ℂ 𝒯
  map_br' _ _ _ := rfl

/-- Inverse of a ternary `ω`-Lie algebra isomorphism. -/
def symm (e : TernaryLieEquiv ω 𝒯₁ 𝒯₂) : TernaryLieEquiv ω 𝒯₂ 𝒯₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_br' a b c := by
    apply e.toLinearEquiv.injective
    have hmap : e ⁅e.toLinearEquiv.symm a, e.toLinearEquiv.symm b, e.toLinearEquiv.symm c⁆ =
        ⁅a, b, c⁆ := by
      rw [e.map_br, ← coe_toLinearEquiv, ← coe_toLinearEquiv, ← coe_toLinearEquiv,
        e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply,
        e.toLinearEquiv.apply_symm_apply]
    change e.toLinearEquiv (e.toLinearEquiv.symm ⁅a, b, c⁆) =
      e ⁅e.toLinearEquiv.symm a, e.toLinearEquiv.symm b, e.toLinearEquiv.symm c⁆
    rw [e.toLinearEquiv.apply_symm_apply, hmap]

/-- Composition of ternary `ω`-Lie algebra isomorphisms. -/
def trans (e₁ : TernaryLieEquiv ω 𝒯₁ 𝒯₂) (e₂ : TernaryLieEquiv ω 𝒯₂ 𝒯₃) :
    TernaryLieEquiv ω 𝒯₁ 𝒯₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_br' a b c := by
    change e₂ (e₁ ⁅a, b, c⁆) = ⁅e₂ (e₁ a), e₂ (e₁ b), e₂ (e₁ c)⁆
    rw [e₁.map_br, e₂.map_br]

end TernaryLieEquiv

/-- An ideal of a ternary `ω`-Lie algebra `𝒯` (Definition 4 of Abramov, line 382): a `ℂ`-linear
subspace `ℐ ⊆ 𝒯` closed under `⁅a, x, y⁆ ∈ ℐ` for all `a ∈ ℐ` and `x, y ∈ 𝒯`. -/
structure TernaryLieIdeal (ω : ℂ) (𝒯 : Type*) [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯] extends
    Submodule ℂ 𝒯 where
  /-- Left absorption: `a ∈ ℐ → ⁅a, x, y⁆ ∈ ℐ`. -/
  br_mem_left' : ∀ {a : 𝒯}, a ∈ carrier → ∀ x y : 𝒯, ⁅a, x, y⁆ ∈ carrier

namespace TernaryLieIdeal

section Basic

variable {ω : ℂ} {𝒯 : Type*} [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯]

instance : SetLike (TernaryLieIdeal ω 𝒯) 𝒯 where
  coe I := I.carrier
  coe_injective I J h := by
    rcases I with ⟨sI, _⟩
    rcases J with ⟨sJ, _⟩
    have hs : sI = sJ := SetLike.coe_injective h
    subst hs
    rfl

@[ext] theorem ext {I J : TernaryLieIdeal ω 𝒯} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

theorem mem_toSubmodule {I : TernaryLieIdeal ω 𝒯} {x : 𝒯} : x ∈ I.toSubmodule ↔ x ∈ I :=
  Iff.rfl

theorem br_mem_left (I : TernaryLieIdeal ω 𝒯) {a : 𝒯} (ha : a ∈ I) (x y : 𝒯) :
    ⁅a, x, y⁆ ∈ I :=
  I.br_mem_left' ha x y

/-- Middle absorption `a ∈ ℐ → ⁅x, a, y⁆ ∈ ℐ`, derived from cyclic `ω`-symmetry. -/
theorem br_mem_mid [TernaryAlgebra 𝒯] [TernaryLieAlgebra ω 𝒯] (I : TernaryLieIdeal ω 𝒯)
    {a : 𝒯} (ha : a ∈ I) (x y : 𝒯) : ⁅x, a, y⁆ ∈ I := by
  rw [TernaryLieAlgebra.cyclic (ω := ω) x a y]
  exact I.toSubmodule.smul_mem ω (I.br_mem_left ha y x)

/-- Right absorption `a ∈ ℐ → ⁅x, y, a⁆ ∈ ℐ`, derived from cyclic `ω`-symmetry. -/
theorem br_mem_right [TernaryAlgebra 𝒯] [TernaryLieAlgebra ω 𝒯] (I : TernaryLieIdeal ω 𝒯)
    {a : 𝒯} (ha : a ∈ I) (x y : 𝒯) : ⁅x, y, a⁆ ∈ I := by
  rw [TernaryLieAlgebra.cyclic (ω := ω) x y a]
  exact I.toSubmodule.smul_mem ω (I.br_mem_mid ha y x)

end Basic

section Order

variable {ω : ℂ} {𝒯 : Type*} [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯]

instance [TernaryAlgebra 𝒯] : Bot (TernaryLieIdeal ω 𝒯) where
  bot :=
    { toSubmodule := ⊥
      br_mem_left' := by
        intro a ha x y
        change a ∈ (⊥ : Submodule ℂ 𝒯) at ha
        rw [Submodule.mem_bot] at ha
        subst ha
        change ⁅(0 : 𝒯), x, y⁆ ∈ (⊥ : Submodule ℂ 𝒯)
        rw [Submodule.mem_bot]
        exact zero_br x y }

instance : Top (TernaryLieIdeal ω 𝒯) where
  top :=
    { toSubmodule := ⊤
      br_mem_left' := fun _ _ _ ↦ trivial }

@[simp] theorem mem_bot [TernaryAlgebra 𝒯] {x : 𝒯} : x ∈ (⊥ : TernaryLieIdeal ω 𝒯) ↔ x = 0 :=
  Iff.rfl

@[simp] theorem mem_top {x : 𝒯} : x ∈ (⊤ : TernaryLieIdeal ω 𝒯) := trivial

end Order

end TernaryLieIdeal

/-- A ternary `ω`-Lie algebra `𝒯` is simple (Definition 4 of Abramov, line 383) if it is
non-trivial and has no ideals other than `⊥` (`{0}`) and `⊤` (`𝒯`). -/
def IsSimpleTernaryLie (ω : ℂ) (𝒯 : Type*) [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯]
    [TernaryAlgebra 𝒯] : Prop :=
  Nontrivial 𝒯 ∧ ∀ I : TernaryLieIdeal ω 𝒯, I = ⊥ ∨ I = ⊤

/-- Simplicity of ternary `ω`-Lie algebras is invariant under `TernaryLieEquiv`. -/
theorem TernaryLieEquiv.isSimple_iff {ω : ℂ} {𝒯₁ 𝒯₂ : Type*} [AddCommGroup 𝒯₁] [Module ℂ 𝒯₁]
    [Ternar 𝒯₁] [TernaryAlgebra 𝒯₁] [AddCommGroup 𝒯₂] [Module ℂ 𝒯₂] [Ternar 𝒯₂]
    [TernaryAlgebra 𝒯₂] (e : TernaryLieEquiv ω 𝒯₁ 𝒯₂) :
    IsSimpleTernaryLie ω 𝒯₁ ↔ IsSimpleTernaryLie ω 𝒯₂ := by
  let mapIdeal : TernaryLieIdeal ω 𝒯₂ → TernaryLieIdeal ω 𝒯₁ := fun J ↦
    { toSubmodule := J.toSubmodule.comap e.toLinearEquiv.toLinearMap
      br_mem_left' := by
        intro a ha x y
        change e ⁅a, x, y⁆ ∈ J
        rw [e.map_br']
        exact J.br_mem_left ha (e x) (e y) }
  let pullIdeal : TernaryLieIdeal ω 𝒯₁ → TernaryLieIdeal ω 𝒯₂ := fun I ↦
    { toSubmodule := I.toSubmodule.comap e.toLinearEquiv.symm.toLinearMap
      br_mem_left' := by
        intro a ha x y
        change e.toLinearEquiv.symm ⁅a, x, y⁆ ∈ I
        have hsymm : e.toLinearEquiv.symm ⁅a, x, y⁆ =
            ⁅e.toLinearEquiv.symm a, e.toLinearEquiv.symm x, e.toLinearEquiv.symm y⁆ :=
          e.symm.map_br' a x y
        rw [hsymm]
        exact I.br_mem_left ha (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) }
  constructor
  · rintro ⟨hnt, hsim⟩
    refine ⟨⟨let ⟨x, y, hxy⟩ := hnt; ⟨e x, e y, fun h ↦ hxy (e.toLinearEquiv.injective h)⟩⟩,
      fun J ↦ ?_⟩
    rcases hsim (mapIdeal J) with hbot | htop
    · left
      apply TernaryLieIdeal.ext
      intro x
      rw [TernaryLieIdeal.mem_bot]
      have hx := SetLike.ext_iff.mp hbot (e.toLinearEquiv.symm x)
      rw [TernaryLieIdeal.mem_bot] at hx
      have hmem : e.toLinearEquiv.symm x ∈ mapIdeal J ↔ x ∈ J := by
        change e.toLinearEquiv (e.toLinearEquiv.symm x) ∈ J ↔ x ∈ J
        rw [e.toLinearEquiv.apply_symm_apply]
      rw [hmem, map_eq_zero_iff e.toLinearEquiv.symm e.toLinearEquiv.symm.injective] at hx
      exact hx
    · right
      apply TernaryLieIdeal.ext
      intro x
      rw [iff_true_right (TernaryLieIdeal.mem_top (x := x))]
      have hx := SetLike.ext_iff.mp htop (e.toLinearEquiv.symm x)
      rw [iff_true_right (TernaryLieIdeal.mem_top (x := e.toLinearEquiv.symm x))] at hx
      have hmem : e.toLinearEquiv.symm x ∈ mapIdeal J ↔ x ∈ J := by
        change e.toLinearEquiv (e.toLinearEquiv.symm x) ∈ J ↔ x ∈ J
        rw [e.toLinearEquiv.apply_symm_apply]
      exact hmem.mp hx
  · rintro ⟨hnt, hsim⟩
    refine ⟨⟨let ⟨x, y, hxy⟩ := hnt
      ⟨e.toLinearEquiv.symm x, e.toLinearEquiv.symm y,
        fun h ↦ hxy (e.toLinearEquiv.symm.injective h)⟩⟩, fun I ↦ ?_⟩
    rcases hsim (pullIdeal I) with hbot | htop
    · left
      apply TernaryLieIdeal.ext
      intro x
      rw [TernaryLieIdeal.mem_bot]
      have hx := SetLike.ext_iff.mp hbot (e x)
      rw [TernaryLieIdeal.mem_bot] at hx
      have hmem : e x ∈ pullIdeal I ↔ x ∈ I := by
        change e.toLinearEquiv.symm (e.toLinearEquiv x) ∈ I ↔ x ∈ I
        rw [e.toLinearEquiv.symm_apply_apply]
      have h0 : e x = 0 ↔ x = 0 := by
        rw [← coe_toLinearEquiv]
        exact map_eq_zero_iff e.toLinearEquiv e.toLinearEquiv.injective
      rw [hmem, h0] at hx
      exact hx
    · right
      apply TernaryLieIdeal.ext
      intro x
      rw [iff_true_right (TernaryLieIdeal.mem_top (x := x))]
      have hx := SetLike.ext_iff.mp htop (e x)
      rw [iff_true_right (TernaryLieIdeal.mem_top (x := e x))] at hx
      have hmem : e x ∈ pullIdeal I ↔ x ∈ I := by
        change e.toLinearEquiv.symm (e.toLinearEquiv x) ∈ I ↔ x ∈ I
        rw [e.toLinearEquiv.symm_apply_apply]
      exact hmem.mp hx

/-! ### 4. Structure Constants of a Ternary $\omega$-Lie Algebra (Eqs. (25)–(27)) -/

section StructureConstants

variable {ω : ℂ} {𝒯 : Type*} [AddCommGroup 𝒯] [Module ℂ 𝒯] [Ternar 𝒯] {ι : Type*}

/-- Structure constants `C^m_{ikl}` of a ternary algebra with respect to a `ℂ`-basis `b`,
defined by `[e_i, e_k, e_l] = ∑_m C^m_{ikl} e_m` (Eq. (25) of Abramov). -/
noncomputable def structureConstants (b : Module.Basis ι ℂ 𝒯) (i k l m : ι) : ℂ :=
  b.repr ⁅b i, b k, b l⁆ m

/-- Definitional expansion of `structureConstants`. -/
theorem structureConstants_def (b : Module.Basis ι ℂ 𝒯) (i k l m : ι) :
    structureConstants b i k l m = b.repr ⁅b i, b k, b l⁆ m := rfl

/-- Basis expansion `[b i, b k, b l] = ∑ m, structureConstants b i k l m • b m` (Eq. (25)). -/
theorem br_eq_sum_structureConstants [Fintype ι] (b : Module.Basis ι ℂ 𝒯) (i k l : ι) :
    ⁅b i, b k, b l⁆ = ∑ m : ι, structureConstants b i k l m • b m := by
  symm
  exact b.sum_repr ⁅b i, b k, b l⁆

/-- Cyclic `ω`-symmetry of structure constants `C^m_{ikl} = ω C^m_{kli}` (Eq. (26)). -/
theorem structureConstants_cyclic [TernaryAlgebra 𝒯] [TernaryLieAlgebra ω 𝒯]
    (b : Module.Basis ι ℂ 𝒯) (i k l m : ι) :
    structureConstants b i k l m = ω * structureConstants b k l i m := by
  unfold structureConstants
  rw [TernaryLieAlgebra.cyclic (ω := ω) (b i) (b k) (b l), map_smul, Finsupp.smul_apply,
    smul_eq_mul]

/-- Double cyclic symmetry `C^m_{ikl} = star ω C^m_{lik}` (Eq. (26)). -/
theorem structureConstants_cyclic_twice [TernaryAlgebra 𝒯] [TernaryLieAlgebra ω 𝒯]
    (hω : IsPrimitiveCubeRoot ω) (b : Module.Basis ι ℂ 𝒯) (i k l m : ι) :
    structureConstants b i k l m = star ω * structureConstants b l i k m := by
  unfold structureConstants
  rw [TernaryLieAlgebra.cyclic_twice hω (b i) (b k) (b l), map_smul, Finsupp.smul_apply,
    smul_eq_mul]

/-- Quadratic `GA(1,5)`-identity for structure constants (Eq. (27) of Abramov):
for every 5-tuple of basis indices `idx = (i, k, l, r, s)` and output index `p`, the cyclic sum
over the five cyclic shifts of `(i, k, l, r, s)` vanishes. -/
theorem structureConstants_ga15 [TernaryAlgebra 𝒯] [TernaryLieAlgebra ω 𝒯]
    [Fintype ι] (b : Module.Basis ι ℂ 𝒯) (idx : Fin 5 → ι) (p : ι) :
    (∑ k : Fin 5, ∑ m : ι,
      let q : Fin 5 → ι := fun j ↦ idx ((sigmaPerm ^ k.val) j)
      (structureConstants b (q 0) (q 1) (q 2) m * structureConstants b m (q 3) (q 4) p +
       structureConstants b (q 0) (q 3) (q 1) m * structureConstants b m (q 4) (q 2) p +
       structureConstants b (q 0) (q 4) (q 3) m * structureConstants b m (q 2) (q 1) p +
       structureConstants b (q 0) (q 2) (q 4) m * structureConstants b m (q 1) (q 3) p)) =
      0 := by
  classical
  have hnest : ∀ a₁ a₂ a₃ a₄ a₅ : ι,
      b.repr ⁅⁅b a₁, b a₂, b a₃⁆, b a₄, b a₅⁆ p =
        ∑ m : ι, structureConstants b a₁ a₂ a₃ m * structureConstants b m a₄ a₅ p := by
    intro a₁ a₂ a₃ a₄ a₅
    rw [br_eq_sum_structureConstants b a₁ a₂ a₃]
    simp only [sum_br, smul_br, map_sum, map_smul]
    have haux : ∀ s : Finset ι,
        (∑ x ∈ s, structureConstants b a₁ a₂ a₃ x • b.repr ⁅b x, b a₄, b a₅⁆) p =
          ∑ x ∈ s, structureConstants b a₁ a₂ a₃ x * structureConstants b x a₄ a₅ p := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, ih]
        rfl
    exact haux Finset.univ
  have hsum5 : ∀ f : Fin 5 → (ι →₀ ℂ), (∑ k : Fin 5, f k) p = ∑ k : Fin 5, f k p := by
    intro f
    have haux : ∀ s : Finset (Fin 5), (∑ k ∈ s, f k) p = ∑ k ∈ s, f k p := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
    exact haux Finset.univ
  have h0 : b.repr (bracketOmegaPoly (fun j : Fin 5 ↦ b (idx j))) p = 0 := by
    rw [TernaryLieAlgebra.bracketOmegaPoly_eq_zero ω, map_zero, Finsupp.zero_apply]
  rw [bracketOmegaPoly_eq_cyclicSum5] at h0
  simp only [permDoubleBr_def] at h0
  simp only [Equiv.Perm.mul_apply, map_sum, hsum5, Fin.sum_univ_four, map_add, Finsupp.add_apply,
    hnest] at h0
  have htau0 : ∀ j : Fin 5, (tauPerm ^ (0 : Fin 4).val) j = j := fun j ↦ by fin_cases j <;> decide
  have htau1 : ∀ j : Fin 5, (tauPerm ^ (1 : Fin 4).val) j = ![0, 3, 1, 4, 2] j := fun j ↦ by
    fin_cases j <;> decide
  have htau2 : ∀ j : Fin 5, (tauPerm ^ (2 : Fin 4).val) j = ![0, 4, 3, 2, 1] j := fun j ↦ by
    fin_cases j <;> decide
  have htau3 : ∀ j : Fin 5, (tauPerm ^ (3 : Fin 4).val) j = ![0, 2, 4, 1, 3] j := fun j ↦ by
    fin_cases j <;> decide
  simp only [htau0, htau1, htau2, htau3] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  rfl

end StructureConstants

end Papers.arxiv_2503_15919
