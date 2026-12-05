module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Encryption scheme based on Automorphism Group of Hermitian Function Field with Homomorphic
   Encryption", arXiv:2504.10747, https://arxiv.org/abs/2504.10747. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Ambient Triple Group, Hermitian Parameter Subgroup, and Additional Group Operation

Formalizes the algebraic triple structures underlying arXiv:2504.10747 (*Encryption scheme based
on Automorphism Group of Hermitian Function Field with Homomorphic Encryption* by Gennady Khalimov
and Yevgen Kotukh):

* `Papers.arxiv_2504_10747.AffineTripleBase`: the affine group `Kˣ ⋉ K` governing the first two
  coordinates under both group operations.
* `Papers.arxiv_2504_10747.HermitianTriple`: the ambient triple group `(Kˣ × K × K, ·)` with
  multiplication `[α₁, β₁, γ₁] · [α₂, β₂, γ₂] = [α₁α₂, α₂β₁ + β₂, α₂^{q+1}γ₁ + α₂β₂^qβ₁ + γ₂]`
  (`paper.md` L43, L127).
* `Papers.arxiv_2504_10747.hermitianParamSubgroup`: the subgroup `H(P_∞)` cut out by
  `γ^q + γ = β^{q+1}`, of order `q³(q² - 1)` (`paper.md` L41, L70), with odd-characteristic
  parametrization `[α, β, β^{q+1}/2 + γ]` where `γ^q + γ = 0` (`paper.md` L51, L76, L133).
* `Papers.arxiv_2504_10747.HermitianCircle`: the additional group operation `∘` with
  `S(a₁, b₁, c₁) ∘ S(a₂, b₂, c₂) = S(a₁a₂, a₂b₁ + b₂, a₂^{q+1}c₁ + c₂)` and inverse
  `S(a⁻¹, -a⁻¹b, -a^{-(q+1)}c)` (`paper.md` L148–151).

## Formalization Notes

* `primitiveTraceZeroElem_wrap` and `hermitianTraceZero_eq_insert_range`: for `paper.md` L135,
  each `c_i = γ^{(q+1)/2 + i(q+1)}` is a nonzero solution of `c^q + c = 0`, `c_{q-1} = c_0`, and
  the full `q`-element solution set is `{0} ∪ {c_i | i < q - 1}`.
* `not_closed_circleMul_hermitianParam` and `not_closed_circleInv_hermitianParam`: in odd
  characteristic, the subset `H(P_∞)` is not closed under `∘` or its inverse, so `∘` acts on the
  ambient triple group `HermitianTriple`.
* `exists_addEquiv_applyAddHom_not_mem_hermitianParam`: for a general additive bijection
  `f : K ≃+ K`, `f(w_{ij})` need not stay in `H(P_∞)` and is not inverted by the Hermitian-only
  inverse formula; using the true group inverse of `HermitianTriple` (which agrees with the
  Hermitian inverse on `H(P_∞)`) makes decryption unconditionally exact.
-/

public section

namespace Papers.arxiv_2504_10747

section AffineBase

/-- The affine group `Kˣ ⋉ K` capturing the first two coordinates `(α, β)` of both `·` and `∘`,
with multiplication `(α₁, β₁) * (α₂, β₂) = (α₁α₂, α₂β₁ + β₂)`. -/
@[ext]
structure AffineTripleBase (K : Type*) [Field K] where
  /-- First (multiplicative) coordinate `α ∈ Kˣ`. -/
  a : Kˣ
  /-- Second (additive) coordinate `β ∈ K`. -/
  b : K

namespace AffineTripleBase

variable {K : Type*} [Field K]

instance : Mul (AffineTripleBase K) where
  mul g₁ g₂ := ⟨g₁.a * g₂.a, (g₂.a : K) * g₁.b + g₂.b⟩

instance : One (AffineTripleBase K) where
  one := ⟨1, 0⟩

instance : Inv (AffineTripleBase K) where
  inv g := ⟨g.a⁻¹, -(((g.a⁻¹ : Kˣ) : K) * g.b)⟩

@[simp]
theorem mul_a (g₁ g₂ : AffineTripleBase K) : (g₁ * g₂).a = g₁.a * g₂.a := rfl

@[simp]
theorem mul_b (g₁ g₂ : AffineTripleBase K) :
    (g₁ * g₂).b = (g₂.a : K) * g₁.b + g₂.b := rfl

@[simp]
theorem one_a : (1 : AffineTripleBase K).a = 1 := rfl

@[simp]
theorem one_b : (1 : AffineTripleBase K).b = 0 := rfl

@[simp]
theorem inv_a (g : AffineTripleBase K) : g⁻¹.a = g.a⁻¹ := rfl

@[simp]
theorem inv_b (g : AffineTripleBase K) : g⁻¹.b = -(((g.a⁻¹ : Kˣ) : K) * g.b) := rfl

instance : Group (AffineTripleBase K) where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · simp [mul_assoc]
    · simp only [mul_b, mul_a, Units.val_mul]
      ring
  one_mul g := by
    ext <;> simp
  mul_one g := by
    ext <;> simp
  inv_mul_cancel g := by
    ext
    · simp
    · simp only [mul_b, inv_b, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel, one_b]

/-- Multiplying two elements with unit first coordinate adds their second coordinates. -/
theorem mul_of_a_eq_one {g₁ g₂ : AffineTripleBase K} (h₁ : g₁.a = 1) (h₂ : g₂.a = 1) :
    g₁ * g₂ = ⟨1, g₁.b + g₂.b⟩ := by
  ext <;> simp [h₁, h₂]

/-- Ordered list product of elements with `a = 1` has `a = 1` and `b` equal to the sum. -/
theorem listProd_of_a_eq_one (l : List (AffineTripleBase K)) (hl : ∀ g ∈ l, g.a = 1) :
    l.prod = ⟨1, (l.map AffineTripleBase.b).sum⟩ := by
  induction l with
  | nil => ext <;> simp
  | cons g gs ih =>
    have hg : g.a = 1 := hl g List.mem_cons_self
    have hgs : ∀ x ∈ gs, x.a = 1 := fun x hx ↦ hl x (List.mem_cons_of_mem g hx)
    rw [List.prod_cons, ih hgs, List.map_cons, List.sum_cons]
    ext <;> simp [hg]

end AffineTripleBase

end AffineBase

section HermitianTriple

/-- Ambient triple carrier `Kˣ × K × K` for the Hermitian decomposition group `H(P_∞)` and its
homomorphic extension, with parameter `q = p ^ n` (`paper.md` L43, L127). -/
@[ext]
structure HermitianTriple (K : Type*) [Field K] (p n : ℕ) where
  /-- First (dilation) coordinate `α ∈ Kˣ`. -/
  a : Kˣ
  /-- Second (translation) coordinate `β ∈ K`. -/
  b : K
  /-- Third (Hermitian) coordinate `γ ∈ K`. -/
  c : K

namespace HermitianTriple

variable {K : Type*} [Field K] {p n : ℕ}

instance : Mul (HermitianTriple K p n) where
  mul g₁ g₂ :=
    ⟨g₁.a * g₂.a,
     (g₂.a : K) * g₁.b + g₂.b,
     (g₂.a : K) ^ (p ^ n + 1) * g₁.c + (g₂.a : K) * g₂.b ^ (p ^ n) * g₁.b + g₂.c⟩

instance : One (HermitianTriple K p n) where
  one := ⟨1, 0, 0⟩

instance : Inv (HermitianTriple K p n) where
  inv g :=
    ⟨g.a⁻¹,
     -(((g.a⁻¹ : Kˣ) : K) * g.b),
     ((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * (g.b ^ (p ^ n + 1) - g.c)⟩

@[simp]
theorem mul_a (g₁ g₂ : HermitianTriple K p n) : (g₁ * g₂).a = g₁.a * g₂.a := rfl

@[simp]
theorem mul_b (g₁ g₂ : HermitianTriple K p n) :
    (g₁ * g₂).b = (g₂.a : K) * g₁.b + g₂.b := rfl

@[simp]
theorem mul_c (g₁ g₂ : HermitianTriple K p n) :
    (g₁ * g₂).c =
      (g₂.a : K) ^ (p ^ n + 1) * g₁.c + (g₂.a : K) * g₂.b ^ (p ^ n) * g₁.b + g₂.c := rfl

@[simp]
theorem one_a : (1 : HermitianTriple K p n).a = 1 := rfl

@[simp]
theorem one_b : (1 : HermitianTriple K p n).b = 0 := rfl

@[simp]
theorem one_c : (1 : HermitianTriple K p n).c = 0 := rfl

@[simp]
theorem inv_a (g : HermitianTriple K p n) : g⁻¹.a = g.a⁻¹ := rfl

@[simp]
theorem inv_b (g : HermitianTriple K p n) : g⁻¹.b = -(((g.a⁻¹ : Kˣ) : K) * g.b) := rfl

@[simp]
theorem inv_c (g : HermitianTriple K p n) :
    g⁻¹.c = ((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * (g.b ^ (p ^ n + 1) - g.c) := rfl

/-- The Hermitian triple multiplication `paper.md` L43 / L127 makes all of `Kˣ × K × K` a group
over any field of exponential characteristic `p` with `q = p ^ n`. -/
instance [ExpChar K p] : Group (HermitianTriple K p n) where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · simp [mul_assoc]
    · simp only [mul_b, mul_a, Units.val_mul]
      ring
    · simp only [mul_c, mul_b, mul_a, Units.val_mul, add_pow_expChar_pow, mul_pow, pow_succ]
      ring
  one_mul g := by
    ext <;> simp
  mul_one g := by
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    ext <;> simp [zero_pow hq]
  inv_mul_cancel g := by
    ext
    · simp
    · simp only [mul_b, inv_b, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel, one_b]
    · simp only [mul_c, inv_c, inv_b, one_c]
      have ha : (g.a : K) * ((g.a⁻¹ : Kˣ) : K) = 1 := by simp
      calc
        (g.a : K) ^ (p ^ n + 1) * (((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * (g.b ^ (p ^ n + 1) - g.c)) +
            (g.a : K) * g.b ^ p ^ n * -(((g.a⁻¹ : Kˣ) : K) * g.b) + g.c
          = ((g.a : K) * ((g.a⁻¹ : Kˣ) : K)) ^ (p ^ n + 1) * (g.b ^ (p ^ n + 1) - g.c) -
              ((g.a : K) * ((g.a⁻¹ : Kˣ) : K)) * g.b ^ (p ^ n + 1) + g.c := by
              rw [mul_pow, pow_succ]
              ring
        _ = 0 := by rw [ha]; ring

/-- The paper's Hermitian inverse formula `S(α⁻¹, -α⁻¹β, α^{-(q+1)}γ^q)` (`paper.md` L47, L129). -/
def hermitianInvFormula (g : HermitianTriple K p n) : HermitianTriple K p n :=
  ⟨g.a⁻¹, -(((g.a⁻¹ : Kˣ) : K) * g.b), ((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.c ^ (p ^ n)⟩

@[simp]
theorem hermitianInvFormula_a (g : HermitianTriple K p n) :
    g.hermitianInvFormula.a = g.a⁻¹ := by rfl

@[simp]
theorem hermitianInvFormula_b (g : HermitianTriple K p n) :
    g.hermitianInvFormula.b = -(((g.a⁻¹ : Kˣ) : K) * g.b) := by rfl

@[simp]
theorem hermitianInvFormula_c (g : HermitianTriple K p n) :
    g.hermitianInvFormula.c = ((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.c ^ (p ^ n) := by rfl

/-- On elements satisfying the Hermitian relation `γ^q + γ = β^{q+1}`, the ambient group inverse
equals the paper's Hermitian inverse formula (`paper.md` L47, L129). -/
theorem hermitianInvFormula_eq_inv {g : HermitianTriple K p n}
    (hg : g.c ^ (p ^ n) + g.c = g.b ^ (p ^ n + 1)) :
    g.hermitianInvFormula = g⁻¹ := by
  ext
  · rfl
  · rfl
  · simp only [hermitianInvFormula_c, inv_c]
    have hsub : g.b ^ (p ^ n + 1) - g.c = g.c ^ (p ^ n) := by linear_combination -hg
    rw [hsub]

/-- Left-multiplying by `hermitianInvFormula` yields `[1, 0, γ^q + γ - β^{q+1}]`, which fails
to be `1` whenever `g` lies off the Hermitian surface `γ^q + γ = β^{q+1}`. -/
theorem hermitianInvFormula_mul (g : HermitianTriple K p n) :
    g.hermitianInvFormula * g = ⟨1, 0, g.c ^ (p ^ n) + g.c - g.b ^ (p ^ n + 1)⟩ := by
  have ha : (g.a : K) * ((g.a⁻¹ : Kˣ) : K) = 1 := by simp
  ext
  · simp
  · simp only [mul_b, hermitianInvFormula_b, mul_neg, ← mul_assoc, Units.mul_inv, one_mul,
      neg_add_cancel]
  · simp only [mul_c, hermitianInvFormula_c, hermitianInvFormula_b]
    calc
      (g.a : K) ^ (p ^ n + 1) * (((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.c ^ p ^ n) +
          (g.a : K) * g.b ^ p ^ n * -(((g.a⁻¹ : Kˣ) : K) * g.b) + g.c
        = ((g.a : K) * ((g.a⁻¹ : Kˣ) : K)) ^ (p ^ n + 1) * g.c ^ p ^ n -
            ((g.a : K) * ((g.a⁻¹ : Kˣ) : K)) * g.b ^ (p ^ n + 1) + g.c := by
            rw [mul_pow, pow_succ]
            ring
      _ = g.c ^ p ^ n + g.c - g.b ^ (p ^ n + 1) := by rw [ha]; ring

/-- Projection of `HermitianTriple` onto its first two coordinates is a group homomorphism to
`AffineTripleBase K`. -/
def affineProj [ExpChar K p] : HermitianTriple K p n →* AffineTripleBase K where
  toFun g := ⟨g.a, g.b⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem affineProj_a [ExpChar K p] (g : HermitianTriple K p n) : (affineProj g).a = g.a := by rfl

@[simp]
theorem affineProj_b [ExpChar K p] (g : HermitianTriple K p n) : (affineProj g).b = g.b := by rfl

/-- Componentwise application of an additive map `f : K →+ K` to the `(b, c)` coordinates of a
triple (`paper.md` L162). -/
def applyAddHom (f : K →+ K) (g : HermitianTriple K p n) : HermitianTriple K p n :=
  ⟨g.a, f g.b, f g.c⟩

@[simp]
theorem applyAddHom_a (f : K →+ K) (g : HermitianTriple K p n) :
    (applyAddHom f g).a = g.a := by rfl

@[simp]
theorem applyAddHom_b (f : K →+ K) (g : HermitianTriple K p n) :
    (applyAddHom f g).b = f g.b := by rfl

@[simp]
theorem applyAddHom_c (f : K →+ K) (g : HermitianTriple K p n) :
    (applyAddHom f g).c = f g.c := by rfl

/-- On an odd-characteristic triple `S(1, b, b^{q+1}/2 + d)`, `applyAddHom f` matches the paper's
explicit formula `S(1, f(b), f(b^{q+1}/2) + f(d))` (`paper.md` L162). -/
theorem applyAddHom_oddChar_form (f : K →+ K) (b d : K) :
    applyAddHom f (⟨1, b, b ^ (p ^ n + 1) / 2 + d⟩ : HermitianTriple K p n) =
      ⟨1, f b, f (b ^ (p ^ n + 1) / 2) + f d⟩ := by
  ext <;> simp

end HermitianTriple

end HermitianTriple

section TraceZeroAndParamSubgroup

/-- The additive subgroup `{c ∈ K | c ^ q + c = 0}` of trace-zero elements in `K` (`q = p ^ n`),
corresponding to the center `Z` of `H₁(P_∞)` (`paper.md` L51, L133, L135). -/
def hermitianTraceZero (K : Type*) [Field K] (p n : ℕ) [ExpChar K p] : AddSubgroup K where
  carrier := {c : K | c ^ (p ^ n) + c = 0}
  add_mem' {x y} hx hy := by
    change x ^ (p ^ n) + x = 0 at hx
    change y ^ (p ^ n) + y = 0 at hy
    change (x + y) ^ (p ^ n) + (x + y) = 0
    rw [add_pow_expChar_pow]
    linear_combination hx + hy
  zero_mem' := by
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    change (0 : K) ^ (p ^ n) + 0 = 0
    simp [zero_pow hq]
  neg_mem' {x} hx := by
    change x ^ (p ^ n) + x = 0 at hx
    change (-x) ^ (p ^ n) + (-x) = 0
    have hneg : (-x) ^ (p ^ n) + x ^ (p ^ n) = 0 := by
      rw [← add_pow_expChar_pow, neg_add_cancel, zero_pow (expChar_pow_pos K p n).ne']
    linear_combination hneg - hx

@[simp]
theorem mem_hermitianTraceZero {K : Type*} [Field K] {p n : ℕ} [ExpChar K p] {c : K} :
    c ∈ hermitianTraceZero K p n ↔ c ^ (p ^ n) + c = 0 := by rfl

/-- Over `K` of cardinality `q²` (`q = p ^ n`), `{c ∈ K | c ^ q + c = 0}` has cardinality `q`. -/
theorem natCard_hermitianTraceZero {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]
    (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (hermitianTraceZero K p n) = p ^ n := by
  have h0 : (0 : K) ^ (p ^ n) = 0 := zero_pow (expChar_pow_pos K p n).ne'
  exact TauCeti.FiniteField.natCard_pow_add_self_eq hK h0

/-- Every element of a field of cardinality `q²` satisfies `x ^ (q ^ 2) = x`. -/
theorem pow_sq_eq_self_of_natCard {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (x : K) :
    x ^ (q ^ 2) = x := by
  have : Fintype K := Fintype.ofFinite K
  rw [← hK, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private theorem pow_succ_pow_eq_self {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (x : K) :
    (x ^ (q + 1)) ^ q = x ^ (q + 1) := by
  rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, pow_sq_eq_self_of_natCard hK, ← pow_succ']

/-- The Hermitian parameter subgroup `H(P_∞) = {[α, β, γ] | γ ^ q + γ = β ^ (q + 1)}` inside
`HermitianTriple K p n` (`paper.md` L41, L127–130). -/
def hermitianParamSubgroup (K : Type*) [Field K] (p n : ℕ) [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) : Subgroup (HermitianTriple K p n) where
  carrier := {g | g.c ^ (p ^ n) + g.c = g.b ^ (p ^ n + 1)}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change g₁.c ^ (p ^ n) + g₁.c = g₁.b ^ (p ^ n + 1) at h₁
    change g₂.c ^ (p ^ n) + g₂.c = g₂.b ^ (p ^ n + 1) at h₂
    change ((g₂.a : K) ^ (p ^ n + 1) * g₁.c + (g₂.a : K) * g₂.b ^ p ^ n * g₁.b + g₂.c) ^ p ^ n +
      ((g₂.a : K) ^ (p ^ n + 1) * g₁.c + (g₂.a : K) * g₂.b ^ p ^ n * g₁.b + g₂.c) =
      ((g₂.a : K) * g₁.b + g₂.b) ^ (p ^ n + 1)
    have ha₂ : ((g₂.a : K) ^ (p ^ n + 1)) ^ p ^ n = (g₂.a : K) ^ (p ^ n + 1) :=
      pow_succ_pow_eq_self hK (g₂.a : K)
    have hb₂ : (g₂.b ^ p ^ n) ^ p ^ n = g₂.b := by
      rw [← pow_mul, ← sq, pow_sq_eq_self_of_natCard hK]
    rw [add_pow_expChar_pow, add_pow_expChar_pow, mul_pow, mul_pow, mul_pow, ha₂, hb₂,
      pow_succ ((g₂.a : K) * g₁.b + g₂.b), add_pow_expChar_pow, mul_pow]
    simp only [pow_succ] at h₁ h₂ ⊢
    linear_combination ((g₂.a : K) ^ (p ^ n) * (g₂.a : K)) * h₁ + h₂
  one_mem' := by
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    change (0 : K) ^ p ^ n + 0 = (0 : K) ^ (p ^ n + 1)
    simp [zero_pow hq]
  inv_mem' {g} hg := by
    change g.c ^ (p ^ n) + g.c = g.b ^ (p ^ n + 1) at hg
    have hinv : g⁻¹ = g.hermitianInvFormula := (HermitianTriple.hermitianInvFormula_eq_inv hg).symm
    change g⁻¹.c ^ p ^ n + g⁻¹.c = g⁻¹.b ^ (p ^ n + 1)
    rw [hinv, HermitianTriple.hermitianInvFormula_c, HermitianTriple.hermitianInvFormula_b]
    have ha : (((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1)) ^ p ^ n = ((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) :=
      pow_succ_pow_eq_self hK ((g.a⁻¹ : Kˣ) : K)
    have hc : (g.c ^ p ^ n) ^ p ^ n + g.c ^ p ^ n = g.b ^ (p ^ n + 1) := by
      rw [← add_pow_expChar_pow, hg, pow_succ_pow_eq_self hK]
    have hneg : (-(((g.a⁻¹ : Kˣ) : K) * g.b)) ^ (p ^ n + 1) =
        ((g.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.b ^ (p ^ n + 1) := by
      have hnegq : (-(((g.a⁻¹ : Kˣ) : K) * g.b)) ^ p ^ n =
        -((((g.a⁻¹ : Kˣ) : K) * g.b) ^ p ^ n) := by
        have hsum : (-(((g.a⁻¹ : Kˣ) : K) * g.b)) ^ p ^ n +
            (((g.a⁻¹ : Kˣ) : K) * g.b) ^ p ^ n = 0 := by
          rw [← add_pow_expChar_pow, neg_add_cancel, zero_pow (expChar_pow_pos K p n).ne']
        linear_combination hsum
      rw [pow_succ, hnegq, mul_pow, pow_succ]
      ring
    rw [mul_pow, ha, hneg, ← mul_add, hc]

variable {K : Type*} [Field K] {p n : ℕ}

@[simp]
theorem mem_hermitianParamSubgroup [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) {g : HermitianTriple K p n} :
    g ∈ hermitianParamSubgroup K p n hK ↔ g.c ^ (p ^ n) + g.c = g.b ^ (p ^ n + 1) := by rfl

/-- Exact order `|H(P_∞)| = q³(q² - 1)` of the Hermitian parameter subgroup
(`paper.md` L41, L70). -/
theorem natCard_hermitianParamSubgroup [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (hermitianParamSubgroup K p n hK) = (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let e : hermitianParamSubgroup K p n hK ≃
      Kˣ × (Σ b : K, {c : K // c ^ (p ^ n) + c = b ^ (p ^ n + 1)}) :=
    { toFun := fun g ↦ (g.1.a, ⟨g.1.b, ⟨g.1.c, g.2⟩⟩)
      invFun := fun x ↦ ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
      left_inv := fun g ↦ by ext <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨a, ⟨b, ⟨c, hc⟩⟩⟩; rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_sigma]
  have hfib (b : K) : Nat.card {c : K // c ^ (p ^ n) + c = b ^ (p ^ n + 1)} = p ^ n :=
    TauCeti.FiniteField.natCard_pow_add_self_eq hK (pow_succ_pow_eq_self hK b)
  have hKf : Fintype.card K = (p ^ n) ^ 2 := by rwa [← Nat.card_eq_fintype_card]
  have hunits : Nat.card Kˣ = (p ^ n) ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hKf]
  simp only [hfib, Finset.sum_const, Finset.card_univ, hKf, smul_eq_mul, hunits]
  ring

/-- Odd-characteristic bijection `Kˣ × K × {γ | γ^q + γ = 0} ≃ H(P_∞)` sending
`(α, β, γ) ↦ [α, β, β^{q+1}/2 + γ]` (`paper.md` L51, L76, L133). -/
def hermitianOddCharEquiv [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    Kˣ × K × hermitianTraceZero K p n ≃ hermitianParamSubgroup K p n hK where
  toFun x :=
    ⟨⟨x.1, x.2.1, x.2.1 ^ (p ^ n + 1) / 2 + x.2.2.1⟩, by
      have h2pow : (2 : K) ^ (p ^ n) = 2 := by
        have h1 : (1 : K) ^ (p ^ n) = 1 := one_pow _
        have h2eq : (2 : K) = 1 + 1 := by ring
        rw [h2eq, add_pow_expChar_pow, h1]
      have hhalf : (x.2.1 ^ (p ^ n + 1) / 2) ^ (p ^ n) = x.2.1 ^ (p ^ n + 1) / 2 := by
        rw [div_pow, pow_succ_pow_eq_self hK, h2pow]
      change (x.2.1 ^ (p ^ n + 1) / 2 + x.2.2.1) ^ (p ^ n) +
        (x.2.1 ^ (p ^ n + 1) / 2 + x.2.2.1) = x.2.1 ^ (p ^ n + 1)
      rw [add_pow_expChar_pow, hhalf]
      have hγ : x.2.2.1 ^ (p ^ n) + x.2.2.1 = 0 := x.2.2.2
      field_simp [h2]
      linear_combination (2 : K) * hγ⟩
  invFun g :=
    (g.1.a, g.1.b, ⟨g.1.c - g.1.b ^ (p ^ n + 1) / 2, by
      have h2pow : (2 : K) ^ (p ^ n) = 2 := by
        have h1 : (1 : K) ^ (p ^ n) = 1 := one_pow _
        have h2eq : (2 : K) = 1 + 1 := by ring
        rw [h2eq, add_pow_expChar_pow, h1]
      have hhalf : (g.1.b ^ (p ^ n + 1) / 2) ^ (p ^ n) = g.1.b ^ (p ^ n + 1) / 2 := by
        rw [div_pow, pow_succ_pow_eq_self hK, h2pow]
      have hsub : (g.1.c - g.1.b ^ (p ^ n + 1) / 2) ^ (p ^ n) =
          g.1.c ^ (p ^ n) - (g.1.b ^ (p ^ n + 1) / 2) ^ (p ^ n) := by
        have h := add_pow_expChar_pow (R := K) (p := p) (n := n)
          (g.1.c - g.1.b ^ (p ^ n + 1) / 2) (g.1.b ^ (p ^ n + 1) / 2)
        rw [sub_add_cancel] at h
        linear_combination -h
      change (g.1.c - g.1.b ^ (p ^ n + 1) / 2) ^ (p ^ n) +
        (g.1.c - g.1.b ^ (p ^ n + 1) / 2) = 0
      rw [hsub, hhalf]
      have hg : g.1.c ^ (p ^ n) + g.1.c = g.1.b ^ (p ^ n + 1) := g.2
      field_simp [h2]
      linear_combination (2 : K) * hg⟩)
  left_inv x := by
    rcases x with ⟨a, b, ⟨γ, hγ⟩⟩
    ext <;> simp
  right_inv g := by
    ext <;> simp

@[simp]
theorem hermitianOddCharEquiv_apply_val [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0)
    (a : Kˣ) (b : K) (γ : hermitianTraceZero K p n) :
    (hermitianOddCharEquiv hK h2 (a, b, γ)).1 = ⟨a, b, b ^ (p ^ n + 1) / 2 + γ.1⟩ := by rfl

/-- The primitive-root formula `c_i = γ^{(q+1)/2 + i(q+1)}` from `paper.md` L135. -/
def primitiveTraceZeroElem (γ : Kˣ) (q i : ℕ) : K :=
  (γ : K) ^ ((q + 1) / 2 + i * (q + 1))

/-- Every `c_i = γ^{(q+1)/2 + i(q+1)}` (`paper.md` L135) is a nonzero solution of `c^q + c = 0`
when `γ` generates `Kˣ` in odd characteristic. -/
theorem primitiveTraceZeroElem_mem [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) {γ : Kˣ}
    (hγ : orderOf γ = (p ^ n) ^ 2 - 1) (i : ℕ) :
    primitiveTraceZeroElem γ (p ^ n) i ∈ hermitianTraceZero K p n ∧
      primitiveTraceZeroElem γ (p ^ n) i ≠ 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := by
    have hcard : 1 < Nat.card K := Finite.one_lt_card
    rw [hK] at hcard
    exact (Nat.one_lt_pow_iff two_ne_zero).mp hcard
  have hodd : Odd (p ^ n) := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    obtain ⟨k, hk⟩ := heven
    have h2dvd : 2 ∣ p ^ n := ⟨k, by omega⟩
    have hp2 : p = 2 := by
      rcases expChar_is_prime_or_one K p with hp | rfl
      · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
      · simp at hq_gt
    have hchar2 : CharP K 2 := (expChar_prime_iff (R := K) Nat.prime_two).mp (hp2 ▸ inferInstance)
    exact h2 (by exact_mod_cast CharP.cast_eq_zero K 2)
  have hq1_even : 2 ∣ p ^ n + 1 := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hmul : ((p ^ n + 1) / 2) * (p ^ n - 1) = ((p ^ n) ^ 2 - 1) / 2 := by
    rcases hq1_even with ⟨m, hm⟩
    have hdiv : (p ^ n + 1) / 2 = m := by omega
    rw [hdiv]
    have hsq : (p ^ n) ^ 2 - 1 = 2 * (m * (p ^ n - 1)) := by
      zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]
      have hm' : (p ^ n : ℤ) + 1 = 2 * m := by exact_mod_cast hm
      nlinarith
    omega
  have hpow_half : (γ : K) ^ (((p ^ n) ^ 2 - 1) / 2) = -1 := by
    have h2div : 2 ∣ (p ^ n) ^ 2 - 1 := by
      rcases hq1_even with ⟨m, hm⟩
      refine ⟨m * (p ^ n - 1), ?_⟩
      zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]
      have hm' : (p ^ n : ℤ) + 1 = 2 * m := by exact_mod_cast hm
      nlinarith
    have hsq1 : ((γ : K) ^ (((p ^ n) ^ 2 - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel h2div, ← Units.val_pow_eq_pow_val, ← hγ, pow_orderOf_eq_one]
      simp
    have hne1 : (γ : K) ^ (((p ^ n) ^ 2 - 1) / 2) ≠ 1 := by
      intro heq
      have hu : γ ^ (((p ^ n) ^ 2 - 1) / 2) = 1 := Units.ext (by simpa using heq)
      have hdvd := orderOf_dvd_of_pow_eq_one hu
      rw [hγ] at hdvd
      have hpos : 0 < ((p ^ n) ^ 2 - 1) / 2 := by
        have : 4 ≤ (p ^ n) ^ 2 := by nlinarith
        omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  have hpow_full : (γ : K) ^ ((p ^ n) ^ 2 - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hγ, pow_orderOf_eq_one]
    simp
  have hne0 : primitiveTraceZeroElem γ (p ^ n) i ≠ 0 :=
    pow_ne_zero _ γ.ne_zero
  refine ⟨?_, hne0⟩
  change (primitiveTraceZeroElem γ (p ^ n) i) ^ (p ^ n) + primitiveTraceZeroElem γ (p ^ n) i = 0
  have hstep : (primitiveTraceZeroElem γ (p ^ n) i) ^ (p ^ n - 1) = -1 := by
    unfold primitiveTraceZeroElem
    rw [← pow_mul, add_mul, hmul, mul_assoc,
      show (p ^ n + 1) * (p ^ n - 1) = (p ^ n) ^ 2 - 1 by
        zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]; ring,
      pow_add, mul_comm i _, pow_mul, hpow_full, one_pow, mul_one, hpow_half]
  have hqeq : p ^ n = (p ^ n - 1) + 1 := by omega
  have hpow_q : (primitiveTraceZeroElem γ (p ^ n) i) ^ (p ^ n) =
      -(primitiveTraceZeroElem γ (p ^ n) i) := by
    calc
      (primitiveTraceZeroElem γ (p ^ n) i) ^ (p ^ n)
        = (primitiveTraceZeroElem γ (p ^ n) i) ^ ((p ^ n - 1) + 1) := by rw [← hqeq]
      _ = (primitiveTraceZeroElem γ (p ^ n) i) ^ (p ^ n - 1) *
            primitiveTraceZeroElem γ (p ^ n) i := pow_succ _ _
      _ = -(primitiveTraceZeroElem γ (p ^ n) i) := by rw [hstep]; ring
  rw [hpow_q, neg_add_cancel]

/-- Formalization Note (`paper.md` L135): for `i = q - 1`, `c_{q - 1} = c_0`, so ranging
`i = 0, ..., q - 1` repeats `c_0` and omits `0`. -/
theorem primitiveTraceZeroElem_wrap [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    (γ : Kˣ) (hq : 1 < p ^ n) :
    primitiveTraceZeroElem γ (p ^ n) (p ^ n - 1) = primitiveTraceZeroElem γ (p ^ n) 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hpow_full : (γ : K) ^ ((p ^ n) ^ 2 - 1) = 1 := by
    have hKf : Fintype.card K = (p ^ n) ^ 2 := by rwa [← Nat.card_eq_fintype_card]
    rw [← hKf]
    exact FiniteField.pow_card_sub_one_eq_one (γ : K) γ.ne_zero
  unfold primitiveTraceZeroElem
  rw [zero_mul, add_zero, pow_add,
    show (p ^ n - 1) * (p ^ n + 1) = (p ^ n) ^ 2 - 1 by
      zify [Nat.one_le_of_lt hq, Nat.one_le_pow 2 (p ^ n) (by omega)]; ring,
    hpow_full, mul_one]

/-- Exact characterization of the `q` solutions of `c^q + c = 0` (`paper.md` L135): they consist
of `0` together with the `q - 1` distinct nonzero values `c_i = γ^{(q+1)/2 + i(q+1)}` for
`0 ≤ i < q - 1`. -/
theorem hermitianTraceZero_eq_insert_range [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) {γ : Kˣ}
    (hγ : orderOf γ = (p ^ n) ^ 2 - 1) :
    Function.Injective (fun i : Fin (p ^ n - 1) ↦ primitiveTraceZeroElem γ (p ^ n) i.1) ∧
      (hermitianTraceZero K p n : Set K) =
        insert 0 (Set.range fun i : Fin (p ^ n - 1) ↦ primitiveTraceZeroElem γ (p ^ n) i.1) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := by
    have hcard : 1 < Nat.card K := Finite.one_lt_card
    rw [hK] at hcard
    exact (Nat.one_lt_pow_iff two_ne_zero).mp hcard
  have hinj : Function.Injective (fun i : Fin (p ^ n -
    1) ↦ primitiveTraceZeroElem γ (p ^ n) i.1) := by
    intro i j hij
    have hpow : (γ : K) ^ (i.1 * (p ^ n + 1)) = (γ : K) ^ (j.1 * (p ^ n + 1)) := by
      dsimp only [primitiveTraceZeroElem] at hij
      rw [pow_add, pow_add] at hij
      exact mul_left_cancel₀ (pow_ne_zero _ γ.ne_zero) hij
    have hu : γ ^ (i.1 * (p ^ n + 1)) = γ ^ (j.1 * (p ^ n + 1)) :=
      Units.ext (by simpa using hpow)
    have hmod := pow_eq_pow_iff_modEq.mp hu
    rw [hγ] at hmod
    have hlt_i : i.1 * (p ^ n + 1) < (p ^ n) ^ 2 - 1 := by
      have h1 : i.1 + 1 ≤ p ^ n - 1 := i.2
      have h2' : (i.1 + 1) * (p ^ n + 1) ≤ (p ^ n - 1) * (p ^ n + 1) :=
        Nat.mul_le_mul_right _ h1
      have h3 : (p ^ n - 1) * (p ^ n + 1) = (p ^ n) ^ 2 - 1 := by
        zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]; ring
      nlinarith
    have hlt_j : j.1 * (p ^ n + 1) < (p ^ n) ^ 2 - 1 := by
      have h1 : j.1 + 1 ≤ p ^ n - 1 := j.2
      have h2' : (j.1 + 1) * (p ^ n + 1) ≤ (p ^ n - 1) * (p ^ n + 1) :=
        Nat.mul_le_mul_right _ h1
      have h3 : (p ^ n - 1) * (p ^ n + 1) = (p ^ n) ^ 2 - 1 := by
        zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]; ring
      nlinarith
    have heq_mul : i.1 * (p ^ n + 1) = j.1 * (p ^ n + 1) := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at hmod
      exact hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) heq_mul)
  refine ⟨hinj, ?_⟩
  let S : Finset K :=
    insert 0 (Finset.univ.image fun i : Fin (p ^ n - 1) ↦ primitiveTraceZeroElem γ (p ^ n) i.1)
  let T : Finset K := Finset.univ.filter fun c : K ↦ c ∈ hermitianTraceZero K p n
  have hsub : S ⊆ T := by
    intro c hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ c, ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact zero_mem _
    · rcases Finset.mem_image.mp hc' with ⟨i, _, rfl⟩
      exact (primitiveTraceZeroElem_mem hK h2 hγ i.1).1
  have h0_not_mem : (0 : K) ∉ Finset.univ.image
      (fun i : Fin (p ^ n - 1) ↦ primitiveTraceZeroElem γ (p ^ n) i.1) := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
    exact (primitiveTraceZeroElem_mem hK h2 hγ i.1).2 hi
  have hcardS : S.card = p ^ n := by
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcardT : T.card = p ^ n := by
    have h := natCard_hermitianTraceZero hK
    rw [Nat.card_eq_fintype_card] at h
    simpa [T, Fintype.card_subtype] using h
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext c
  have hmem := Finset.ext_iff.mp hST c
  simp only [S, T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_range] at hmem ⊢
  exact hmem.symm

end TraceZeroAndParamSubgroup

section CircleGroup

/-- Wrapper carrying the paper's additional group operation `∘` on triples (`paper.md` L148–151):
`S(a₁, b₁, c₁) ∘ S(a₂, b₂, c₂) = S(a₁a₂, a₂b₁ + b₂, a₂^{q+1}c₁ + c₂)`. -/
@[ext]
structure HermitianCircle (K : Type*) [Field K] (p n : ℕ) where
  /-- Underlying ambient triple. -/
  toTriple : HermitianTriple K p n

namespace HermitianCircle

variable {K : Type*} [Field K] {p n : ℕ}

instance : Mul (HermitianCircle K p n) where
  mul g₁ g₂ :=
    ⟨⟨g₁.toTriple.a * g₂.toTriple.a,
      (g₂.toTriple.a : K) * g₁.toTriple.b + g₂.toTriple.b,
      (g₂.toTriple.a : K) ^ (p ^ n + 1) * g₁.toTriple.c + g₂.toTriple.c⟩⟩

instance : One (HermitianCircle K p n) where
  one := ⟨⟨1, 0, 0⟩⟩

instance : Inv (HermitianCircle K p n) where
  inv g :=
    ⟨⟨g.toTriple.a⁻¹,
      -(((g.toTriple.a⁻¹ : Kˣ) : K) * g.toTriple.b),
      -(((g.toTriple.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.toTriple.c)⟩⟩

@[simp]
theorem mul_a (g₁ g₂ : HermitianCircle K p n) :
    (g₁ * g₂).toTriple.a = g₁.toTriple.a * g₂.toTriple.a := rfl

@[simp]
theorem mul_b (g₁ g₂ : HermitianCircle K p n) :
    (g₁ * g₂).toTriple.b = (g₂.toTriple.a : K) * g₁.toTriple.b + g₂.toTriple.b := rfl

@[simp]
theorem mul_c (g₁ g₂ : HermitianCircle K p n) :
    (g₁ * g₂).toTriple.c =
      (g₂.toTriple.a : K) ^ (p ^ n + 1) * g₁.toTriple.c + g₂.toTriple.c := rfl

@[simp]
theorem one_toTriple : (1 : HermitianCircle K p n).toTriple = ⟨1, 0, 0⟩ := rfl

@[simp]
theorem inv_a (g : HermitianCircle K p n) : g⁻¹.toTriple.a = g.toTriple.a⁻¹ := rfl

@[simp]
theorem inv_b (g : HermitianCircle K p n) :
    g⁻¹.toTriple.b = -(((g.toTriple.a⁻¹ : Kˣ) : K) * g.toTriple.b) := rfl

@[simp]
theorem inv_c (g : HermitianCircle K p n) :
    g⁻¹.toTriple.c = -(((g.toTriple.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.toTriple.c) := rfl

/-- The additional operation `∘` (`paper.md` L148–151) is a group operation on `Kˣ × K × K`. -/
instance : Group (HermitianCircle K p n) where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · simp [mul_assoc]
    · simp only [mul_b, mul_a, Units.val_mul]
      ring
    · simp only [mul_c, mul_a, Units.val_mul, mul_pow]
      ring
  one_mul g := by
    ext <;> simp
  mul_one g := by
    ext <;> simp
  inv_mul_cancel g := by
    have ha : (g.toTriple.a : K) * ((g.toTriple.a⁻¹ : Kˣ) : K) = 1 := by simp
    ext
    · simp
    · simp only [mul_b, inv_b, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel,
        one_toTriple]
    · simp only [mul_c, inv_c, one_toTriple]
      calc
        (g.toTriple.a : K) ^ (p ^ n + 1) *
            -(((g.toTriple.a⁻¹ : Kˣ) : K) ^ (p ^ n + 1) * g.toTriple.c) + g.toTriple.c
          = -(((g.toTriple.a : K) * ((g.toTriple.a⁻¹ : Kˣ) : K)) ^ (p ^ n + 1) *
              g.toTriple.c) + g.toTriple.c := by
              rw [mul_pow]; ring
        _ = 0 := by rw [ha]; ring

/-- Projection of `HermitianCircle` onto its first two coordinates is a group homomorphism onto
the exact same affine group `AffineTripleBase K` as `HermitianTriple.affineProj`. -/
def affineProj : HermitianCircle K p n →* AffineTripleBase K where
  toFun g := ⟨g.toTriple.a, g.toTriple.b⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem affineProj_eq [ExpChar K p] (g : HermitianCircle K p n) :
    affineProj g = HermitianTriple.affineProj g.toTriple := by rfl

/-- Ordered list `∘`-product of elements with `a = 1` adds both `b` and `c` coordinates with zero
cross terms. -/
theorem listProd_of_a_eq_one (l : List (HermitianCircle K p n))
    (hl : ∀ g ∈ l, g.toTriple.a = 1) :
    l.prod =
      ⟨⟨1, (l.map fun g ↦ g.toTriple.b).sum, (l.map fun g ↦ g.toTriple.c).sum⟩⟩ := by
  induction l with
  | nil => ext <;> simp
  | cons g gs ih =>
    have hg : g.toTriple.a = 1 := hl g List.mem_cons_self
    have hgs : ∀ x ∈ gs, x.toTriple.a = 1 := fun x hx ↦ hl x (List.mem_cons_of_mem g hx)
    rw [List.prod_cons, ih hgs, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    ext <;> simp [hg]

/-- Applying an additive homomorphism `f : K →+ K` componentwise commutes with `∘`-multiplication on
triples with `a = 1`. -/
theorem applyAddHom_mul_of_a_eq_one (f : K →+ K) {g₁ g₂ : HermitianCircle K p n}
    (h₁ : g₁.toTriple.a = 1) (h₂ : g₂.toTriple.a = 1) :
    HermitianCircle.mk (HermitianTriple.applyAddHom f (g₁ * g₂).toTriple) =
      HermitianCircle.mk (HermitianTriple.applyAddHom f g₁.toTriple) *
        HermitianCircle.mk (HermitianTriple.applyAddHom f g₂.toTriple) := by
  ext <;> simp [h₁, h₂, map_add]

/-- Applying an additive homomorphism `f : K →+ K` commutes with ordered `∘`-products of triples
with `a = 1`. -/
theorem applyAddHom_listProd_of_a_eq_one (f : K →+ K) (l : List (HermitianCircle K p n))
    (hl : ∀ g ∈ l, g.toTriple.a = 1) :
    HermitianCircle.mk (HermitianTriple.applyAddHom f l.prod.toTriple) =
      (l.map fun g ↦ HermitianCircle.mk (HermitianTriple.applyAddHom f g.toTriple)).prod := by
  rw [listProd_of_a_eq_one l hl,
    listProd_of_a_eq_one _ (by
      intro g hg
      rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
      exact hl x hx)]
  ext
  · simp
  · simp [List.map_map, Function.comp_def, map_list_sum]
  · simp [List.map_map, Function.comp_def, map_list_sum]

end HermitianCircle

end CircleGroup

section FormalizationNoteDisproofs

variable {K : Type*} [Field K] {p n : ℕ}

/-- Formalization Note (`paper.md` L148): in odd characteristic, the Hermitian subgroup `H(P_∞)`
is not closed under the additional operation `∘`, witnessed by `g = S(1, 1, 1/2)`. -/
theorem not_closed_circleMul_hermitianParam [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    ∃ g₁ g₂ : HermitianTriple K p n,
      g₁ ∈ hermitianParamSubgroup K p n hK ∧
      g₂ ∈ hermitianParamSubgroup K p n hK ∧
      (HermitianCircle.mk g₁ * HermitianCircle.mk g₂).toTriple ∉
        hermitianParamSubgroup K p n hK := by
  let g : HermitianTriple K p n := ⟨1, 1, (2 : K)⁻¹⟩
  have h2pow : (2 : K) ^ (p ^ n) = 2 := by
    have h2eq : (2 : K) = 1 + 1 := by ring
    rw [h2eq, add_pow_expChar_pow, one_pow]
  have hg : g ∈ hermitianParamSubgroup K p n hK := by
    change ((2 : K)⁻¹) ^ (p ^ n) + (2 : K)⁻¹ = (1 : K) ^ (p ^ n + 1)
    rw [inv_pow, h2pow, one_pow]
    field_simp [h2]
    ring
  refine ⟨g, g, hg, hg, ?_⟩
  change ¬ (((1 : K) ^ (p ^ n + 1) * (2 : K)⁻¹ + (2 : K)⁻¹) ^ (p ^ n) +
    ((1 : K) ^ (p ^ n + 1) * (2 : K)⁻¹ + (2 : K)⁻¹) = ((1 : K) * 1 + 1) ^ (p ^ n + 1))
  have hhalf : (1 : K) ^ (p ^ n + 1) * (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
    rw [one_pow, one_mul]
    field_simp [h2]
    ring
  have htwo : ((1 : K) * 1 + 1) ^ (p ^ n + 1) = 4 := by
    rw [mul_one, show (1 : K) + 1 = 2 by ring, pow_succ, h2pow]
    ring
  rw [hhalf, one_pow, htwo]
  intro heq
  apply h2
  linear_combination -heq

/-- Formalization Note (`paper.md` L151): in odd characteristic, `H(P_∞)` is not closed under the
`∘`-inverse `S(a⁻¹, -a⁻¹b, -a^{-(q+1)}c)`, witnessed by `g = S(1, 1, 1/2)`. -/
theorem not_closed_circleInv_hermitianParam [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    ∃ g : HermitianTriple K p n,
      g ∈ hermitianParamSubgroup K p n hK ∧
      (HermitianCircle.mk g)⁻¹.toTriple ∉ hermitianParamSubgroup K p n hK := by
  let g : HermitianTriple K p n := ⟨1, 1, (2 : K)⁻¹⟩
  have h2pow : (2 : K) ^ (p ^ n) = 2 := by
    have h2eq : (2 : K) = 1 + 1 := by ring
    rw [h2eq, add_pow_expChar_pow, one_pow]
  have hg : g ∈ hermitianParamSubgroup K p n hK := by
    change ((2 : K)⁻¹) ^ (p ^ n) + (2 : K)⁻¹ = (1 : K) ^ (p ^ n + 1)
    rw [inv_pow, h2pow, one_pow]
    field_simp [h2]
    ring
  refine ⟨g, hg, ?_⟩
  change ¬ ((-((1 : K) ^ (p ^ n + 1) * (2 : K)⁻¹)) ^ (p ^ n) +
    -((1 : K) ^ (p ^ n + 1) * (2 : K)⁻¹) = (-((1 : K) * 1)) ^ (p ^ n + 1))
  have hneg_pow : (-((2 : K)⁻¹)) ^ (p ^ n) = -(2 : K)⁻¹ := by
    have h := add_pow_expChar_pow (R := K) (p := p) (n := n) (-(2 : K)⁻¹) (2 : K)⁻¹
    rw [neg_add_cancel, zero_pow (expChar_pow_pos K p n).ne', inv_pow, h2pow] at h
    linear_combination -h
  have hneg1 : (-((1 : K) * 1)) ^ (p ^ n + 1) = 1 := by
    have h := add_pow_expChar_pow (R := K) (p := p) (n := n) (-1 : K) 1
    rw [neg_add_cancel, zero_pow (expChar_pow_pos K p n).ne', one_pow] at h
    have hm1 : (-1 : K) ^ (p ^ n) = -1 := by linear_combination -h
    rw [mul_one, pow_succ, hm1]
    ring
  rw [one_pow, one_mul, hneg_pow, hneg1]
  intro heq
  have hmul : (2 : K) * (-(2 : K)⁻¹ + -(2 : K)⁻¹) = (2 : K) * 1 := congrArg ((2 : K) * ·) heq
  field_simp [h2] at hmul
  have h4 : (2 : K) * 2 = 0 := by linear_combination -hmul
  exact (mul_eq_zero.mp h4).elim h2 h2

/-- Applying a field automorphism `σ : K ≃+* K` componentwise preserves the Hermitian subgroup
`H(P_∞)`. -/
theorem applyAddHom_ringEquiv_mem_hermitianParam [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (σ : K ≃+* K) {g : HermitianTriple K p n}
    (hg : g ∈ hermitianParamSubgroup K p n hK) :
    HermitianTriple.applyAddHom σ.toAddMonoidHom g ∈ hermitianParamSubgroup K p n hK := by
  change (σ g.c) ^ (p ^ n) + σ g.c = (σ g.b) ^ (p ^ n + 1)
  rw [← map_pow, ← map_add, hg, map_pow]

/-- Formalization Note (`paper.md` L129, L162, L196): for a general additive bijection
`f : K ≃+ K` (witnessed by `f = AddEquiv.neg K` in odd characteristic), `f(w)` need not lie in
`H(P_∞)` and the Hermitian-only inverse formula fails to invert `f(w)` under `·`. -/
theorem exists_addEquiv_applyAddHom_not_mem_hermitianParam [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    ∃ (f : K ≃+ K) (w : HermitianTriple K p n),
      w.a = 1 ∧
      w ∈ hermitianParamSubgroup K p n hK ∧
      HermitianTriple.applyAddHom f.toAddMonoidHom w ∉ hermitianParamSubgroup K p n hK ∧
      (HermitianTriple.applyAddHom f.toAddMonoidHom w).hermitianInvFormula *
        HermitianTriple.applyAddHom f.toAddMonoidHom w ≠ 1 := by
  let w : HermitianTriple K p n := ⟨1, 1, (2 : K)⁻¹⟩
  have h2pow : (2 : K) ^ (p ^ n) = 2 := by
    have h2eq : (2 : K) = 1 + 1 := by ring
    rw [h2eq, add_pow_expChar_pow, one_pow]
  have hw : w ∈ hermitianParamSubgroup K p n hK := by
    change ((2 : K)⁻¹) ^ (p ^ n) + (2 : K)⁻¹ = (1 : K) ^ (p ^ n + 1)
    rw [inv_pow, h2pow, one_pow]
    field_simp [h2]
    ring
  have hnot : HermitianTriple.applyAddHom (AddEquiv.neg K).toAddMonoidHom w ∉
      hermitianParamSubgroup K p n hK := by
    change ¬ ((-(2 : K)⁻¹) ^ (p ^ n) + -(2 : K)⁻¹ = (-1 : K) ^ (p ^ n + 1))
    have hneg_pow : (-(2 : K)⁻¹) ^ (p ^ n) = -(2 : K)⁻¹ := by
      have h := add_pow_expChar_pow (R := K) (p := p) (n := n) (-(2 : K)⁻¹) (2 : K)⁻¹
      rw [neg_add_cancel, zero_pow (expChar_pow_pos K p n).ne', inv_pow, h2pow] at h
      linear_combination -h
    have hneg1 : (-1 : K) ^ (p ^ n + 1) = 1 := by
      have h := add_pow_expChar_pow (R := K) (p := p) (n := n) (-1 : K) 1
      rw [neg_add_cancel, zero_pow (expChar_pow_pos K p n).ne', one_pow] at h
      have hm1 : (-1 : K) ^ (p ^ n) = -1 := by linear_combination -h
      rw [pow_succ, hm1]; ring
    rw [hneg_pow, hneg1]
    intro heq
    have hmul : (2 : K) * (-(2 : K)⁻¹ + -(2 : K)⁻¹) = (2 : K) * 1 := congrArg ((2 : K) * ·) heq
    field_simp [h2] at hmul
    have h4 : (2 : K) * 2 = 0 := by linear_combination -hmul
    exact (mul_eq_zero.mp h4).elim h2 h2
  refine ⟨AddEquiv.neg K, w, rfl, hw, hnot, ?_⟩
  rw [HermitianTriple.hermitianInvFormula_mul]
  intro heq
  apply hnot
  have hc : ((HermitianTriple.applyAddHom (AddEquiv.neg K).toAddMonoidHom w).c ^ (p ^ n) +
      (HermitianTriple.applyAddHom (AddEquiv.neg K).toAddMonoidHom w).c -
      (HermitianTriple.applyAddHom (AddEquiv.neg K).toAddMonoidHom w).b ^ (p ^ n + 1)) = 0 :=
    congrArg HermitianTriple.c heq
  exact sub_eq_zero.mp hc

end FormalizationNoteDisproofs

end Papers.arxiv_2504_10747
