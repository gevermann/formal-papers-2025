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

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Group.Pow
import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Three-parameter group of the Hermitian function field

This module formalizes the three-parameter group `S(α, β, γ)` and its subgroups from
Gennady Khalimov and Yevgen Kotukh, *"MST3 Encryption improvement with three-parameter group
of Hermitian function field"* (`arXiv:2504.15391`, Sections "THREE-PARAMETER AUTOMORPHISM
GROUP OF THE HERMITIAN FUNCTION FIELD" and "PROPOSED APPROACH").

For a field `K` of exponential characteristic `p` and `q = p ^ n`, the multiplication
```
S(α₁, β₁, γ₁) · S(α₂, β₂, γ₂) = S(α₁ α₂, α₂ β₁ + β₂, α₂ ^ (q + 1) γ₁ + α₂ β₂ ^ q β₁ + γ₂)
```
defines a genuine group `HermitianExtGroup K p n` on all triples `Kˣ × K × K` (of order
`q⁴(q² - 1)` when `|K| = q²`) with universal inverse
`S(α, β, γ)⁻¹ = S(α⁻¹, -α⁻¹ β, -α ^ (-(q + 1)) γ + α ^ (-(q + 1)) β ^ (q + 1))`.

Inside this ambient extension group sits the decomposition subgroup
`hermitianSubgroup K p n` (`H(P_∞)`), defined by `α ^ (q²) = α`, `β ^ (q²) = β`, and
`γ ^ q + γ = β ^ (q + 1)` (order `q³(q² - 1)` over `𝔽_{q²}`), on which the inverse
simplifies to `S(α⁻¹, -α⁻¹ β, α ^ (-(q + 1)) γ ^ q)`.

## Main definitions

* `Papers.arxiv_2504_15391.HermitianExtGroup`: the ambient three-parameter group `S(α, β, γ)`
  on `Kˣ × K × K`.
* `Papers.arxiv_2504_15391.HermitianExtGroup.hermitianSubgroup`: the subgroup `H(P_∞)`
  satisfying `γ ^ q + γ = β ^ (q + 1)` (together with `α ^ (q²) = α`, `β ^ (q²) = β`).
* `Papers.arxiv_2504_15391.HermitianExtGroup.unitriangularSubgroup`: the normal subgroup
  `G₁ = {S(1, β, γ)}` and its abelian center `centerG1Subgroup` `Z₀ = {S(1, 0, γ)}`.
* `Papers.arxiv_2504_15391.HermitianExtGroup.hermitianSylowSubgroup`: the unique `p`-Sylow
  subgroup `H₁(P_∞) ≤ H(P_∞)` of order `q³`.
* `Papers.arxiv_2504_15391.HermitianExtGroup.toGL3` and `toPGL3`: faithful `3 × 3` matrix
  embeddings into `GL(3, K)` and `PGL(3, K)`.
* `Papers.arxiv_2504_15391.HermitianExtGroup.hermitianSubgroupOddEquiv`: the
  odd-characteristic parametrization `H(P_∞) ≃ Kˣ × K × {γ | γ ^ q + γ = 0}`.

## Main results

* `HermitianExtGroup.inv_gamma_of_mem_hermitianSubgroup` and
  `HermitianExtGroup.not_inv_formulaA_of_ne`: equivalence of the two inverse formulas on
  `H(P_∞)` and failure of the reduced formula outside `H(P_∞)`.
* `HermitianExtGroup.natCard_hermitianExtGroup`, `natCard_hermitianSubgroup`, and
  `natCard_hermitianSylowSubgroup`: exact orders `q⁴(q² - 1)`, `q³(q² - 1)`, and `q³`.
* `HermitianExtGroup.sylow_eq_hermitianSylow`: `H₁(P_∞)` is the unique `p`-Sylow
  subgroup of `H(P_∞)`.
* `HermitianExtGroup.hermitianQuotientEquivUnits`: `H(P_∞) / H₁(P_∞) ≃* Kˣ`, cyclic of order
  `q² - 1`.
* `HermitianExtGroup.primitiveRoot_bijOn_nonzero_traceZero` and
  `primitiveRoot_repeats_at_q_sub_one`: primitive-element parametrization of `γ ^ q + γ = 0` in
  odd characteristic.
* `HermitianExtGroup.commutator_hermitianSubgroup` and
  `HermitianExtGroup.hom_hermitianSubgroup_to_unitriangular_eq_one`: `[H(P_∞), H(P_∞)] = H₁(P_∞)`
  and every group homomorphism `H(P_∞) →* G₁` is trivial, proving that Steps 6 and 8 maps
  `f₁, f₂` cannot be group homomorphisms on `H(P_∞)`.
-/

public section

namespace Papers.arxiv_2504_15391

/-- The ambient three-parameter group `S(α, β, γ)` over a field `K` with Frobenius parameter
`q = p ^ n` (`arXiv:2504.15391`, Sections "THREE-PARAMETER AUTOMORPHISM GROUP..." and
"PROPOSED APPROACH"). -/
@[ext]
structure HermitianExtGroup (K : Type*) [Field K] (p n : ℕ) where
  /-- Scaling coordinate `α ∈ Kˣ`. -/
  alpha : Kˣ
  /-- Linear translation coordinate `β ∈ K`. -/
  beta : K
  /-- Quadratic/trace coordinate `γ ∈ K`. -/
  gamma : K
deriving DecidableEq

namespace HermitianExtGroup

section GroupStructure

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- Group structure on `HermitianExtGroup K p n` with multiplication
`S(α₁, β₁, γ₁) · S(α₂, β₂, γ₂) = S(α₁ α₂, α₂ β₁ + β₂, α₂ ^ (q + 1) γ₁ + α₂ β₂ ^ q β₁ + γ₂)`
and universal inverse `S(α⁻¹, -α⁻¹ β, -α ^ (-(q + 1)) γ + α ^ (-(q + 1)) β ^ (q + 1))`. -/
instance instGroup : Group (HermitianExtGroup K p n) where
  mul g h :=
    { alpha := g.alpha * h.alpha
      beta := (h.alpha : K) * g.beta + h.beta
      gamma := (h.alpha : K) ^ (p ^ n + 1) * g.gamma +
        (h.alpha : K) * h.beta ^ (p ^ n) * g.beta + h.gamma }
  one := ⟨1, 0, 0⟩
  inv g :=
    { alpha := g.alpha⁻¹
      beta := -(g.alpha⁻¹ : Kˣ).val * g.beta
      gamma := -((g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1)) * g.gamma +
        (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.beta ^ (p ^ n + 1) }
  mul_assoc a b c := by
    apply HermitianExtGroup.ext
    · exact mul_assoc a.alpha b.alpha c.alpha
    · change (c.alpha : K) * ((b.alpha : K) * a.beta + b.beta) + c.beta =
        ((b.alpha * c.alpha : Kˣ) : K) * a.beta + ((c.alpha : K) * b.beta + c.beta)
      simp only [Units.val_mul]
      ring
    · change (c.alpha : K) ^ (p ^ n + 1) * ((b.alpha : K) ^ (p ^ n + 1) * a.gamma +
          (b.alpha : K) * b.beta ^ p ^ n * a.beta + b.gamma) +
          (c.alpha : K) * c.beta ^ p ^ n * ((b.alpha : K) * a.beta + b.beta) + c.gamma =
        ((b.alpha * c.alpha : Kˣ) : K) ^ (p ^ n + 1) * a.gamma +
          ((b.alpha * c.alpha : Kˣ) : K) * ((c.alpha : K) * b.beta + c.beta) ^ p ^ n * a.beta +
          ((c.alpha : K) ^ (p ^ n + 1) * b.gamma + (c.alpha : K) * c.beta ^ p ^ n * b.beta +
            c.gamma)
      simp only [Units.val_mul, add_pow_expChar_pow, mul_pow, pow_succ]
      ring
  one_mul g := by
    apply HermitianExtGroup.ext
    · exact one_mul g.alpha
    · change (g.alpha : K) * 0 + g.beta = g.beta
      ring
    · change (g.alpha : K) ^ (p ^ n + 1) * 0 + (g.alpha : K) * g.beta ^ p ^ n * 0 + g.gamma =
        g.gamma
      ring
  mul_one g := by
    have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
    apply HermitianExtGroup.ext
    · exact mul_one g.alpha
    · change (1 : K) * g.beta + 0 = g.beta
      ring
    · change (1 : K) ^ (p ^ n + 1) * g.gamma + (1 : K) * (0 : K) ^ p ^ n * g.beta + 0 = g.gamma
      simp [zero_pow hq]
  inv_mul_cancel g := by
    have hinv : (g.alpha : K) * (g.alpha⁻¹ : Kˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hpow : (g.alpha : K) ^ (p ^ n + 1) * (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) = 1 := by
      rw [← mul_pow, hinv, one_pow]
    apply HermitianExtGroup.ext
    · exact inv_mul_cancel g.alpha
    · change (g.alpha : K) * (-(g.alpha⁻¹ : Kˣ).val * g.beta) + g.beta = 0
      linear_combination -(g.beta * hinv)
    · change (g.alpha : K) ^ (p ^ n + 1) * (-((g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1)) * g.gamma +
          (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.beta ^ (p ^ n + 1)) +
          (g.alpha : K) * g.beta ^ p ^ n * (-(g.alpha⁻¹ : Kˣ).val * g.beta) + g.gamma = 0
      rw [pow_succ] at hpow ⊢
      linear_combination (-g.gamma + g.beta ^ p ^ n * g.beta) * hpow -
        g.beta ^ p ^ n * g.beta * hinv

@[simp]
theorem one_alpha : (1 : HermitianExtGroup K p n).alpha = 1 := by rfl

@[simp]
theorem one_beta : (1 : HermitianExtGroup K p n).beta = 0 := by rfl

@[simp]
theorem one_gamma : (1 : HermitianExtGroup K p n).gamma = 0 := by rfl

@[simp]
theorem mul_alpha (g h : HermitianExtGroup K p n) : (g * h).alpha = g.alpha * h.alpha := by rfl

@[simp]
theorem mul_beta (g h : HermitianExtGroup K p n) :
    (g * h).beta = (h.alpha : K) * g.beta + h.beta := by rfl

@[simp]
theorem mul_gamma (g h : HermitianExtGroup K p n) :
    (g * h).gamma = (h.alpha : K) ^ (p ^ n + 1) * g.gamma +
      (h.alpha : K) * h.beta ^ (p ^ n) * g.beta + h.gamma := by rfl

@[simp]
theorem inv_alpha (g : HermitianExtGroup K p n) : g⁻¹.alpha = g.alpha⁻¹ := by rfl

@[simp]
theorem inv_beta (g : HermitianExtGroup K p n) :
    g⁻¹.beta = -(g.alpha⁻¹ : Kˣ).val * g.beta := by rfl

@[simp]
theorem inv_gamma (g : HermitianExtGroup K p n) :
    g⁻¹.gamma = -((g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1)) * g.gamma +
      (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.beta ^ (p ^ n + 1) := by rfl

/-- Projection `S(α, β, γ) ↦ α` as a group homomorphism into `Kˣ`. -/
def alphaHom : HermitianExtGroup K p n →* Kˣ where
  toFun g := g.alpha
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem alphaHom_apply (g : HermitianExtGroup K p n) : alphaHom g = g.alpha := by rfl

/-- Diagonal section `α ↦ S(α, 0, 0)` as a group homomorphism `Kˣ →* HermitianExtGroup K p n`. -/
def diagHom : Kˣ →* HermitianExtGroup K p n where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply HermitianExtGroup.ext <;> simp

@[simp]
theorem diagHom_alpha (a : Kˣ) : (diagHom (p := p) (n := n) a).alpha = a := by rfl

@[simp]
theorem diagHom_beta (a : Kˣ) : (diagHom (p := p) (n := n) a).beta = 0 := by rfl

@[simp]
theorem diagHom_gamma (a : Kˣ) : (diagHom (p := p) (n := n) a).gamma = 0 := by rfl

/-- `alphaHom` is right-inverted by `diagHom`, hence surjective. -/
theorem alphaHom_surjective : Function.Surjective (alphaHom (K := K) (p := p) (n := n)) :=
  fun a ↦ ⟨diagHom a, by simp⟩

end GroupStructure

section Cardinality

variable {K : Type*} [Field K] {p n : ℕ}

/-- Equivalence identifying `HermitianExtGroup K p n` with `Kˣ × K × K`. -/
def equivProd : HermitianExtGroup K p n ≃ Kˣ × K × K where
  toFun g := (g.alpha, g.beta, g.gamma)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite [Finite K] : Finite (HermitianExtGroup K p n) :=
  Finite.of_equiv (Kˣ × K × K) equivProd.symm

/-- Over `K = 𝔽_{q²}`, the ambient three-parameter extension group has order `q⁴(q² - 1)`. -/
theorem natCard_hermitianExtGroup [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (HermitianExtGroup K p n) = (p ^ n) ^ 4 * ((p ^ n) ^ 2 - 1) := by
  classical
  have := Fintype.ofFinite K
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  ring

end Cardinality

section Subgroups

variable (K : Type*) [Field K] (p n : ℕ) [ExpChar K p]

/-- The **Hermitian decomposition subgroup** `H(P_∞)` inside `HermitianExtGroup K p n`:
elements `S(α, β, γ)` with `α ^ (q²) = α`, `β ^ (q²) = β`, and `γ ^ q + γ = β ^ (q + 1)`
(`arXiv:2504.15391`, Section "THREE-PARAMETER AUTOMORPHISM GROUP..."). -/
def hermitianSubgroup : Subgroup (HermitianExtGroup K p n) where
  carrier := { g | (g.alpha : K) ^ (p ^ n) ^ 2 = g.alpha ∧ g.beta ^ (p ^ n) ^ 2 = g.beta ∧
    g.gamma ^ (p ^ n) + g.gamma = g.beta ^ (p ^ n + 1) }
  one_mem' := by
    have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
    have hq2 : (p ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 hq
    simp [zero_pow hq, zero_pow hq2]
  mul_mem' {g h} hg hh := by
    rcases hg with ⟨hga, hgb, hgc⟩
    rcases hh with ⟨hha, hhb, hhc⟩
    have hha_q : ((h.alpha : K) ^ p ^ n) ^ p ^ n = h.alpha :=
      TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hha
    have hhb_q : (h.beta ^ p ^ n) ^ p ^ n = h.beta :=
      TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hhb
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_alpha, Units.val_mul, mul_pow, hga, hha]
    · simp only [mul_beta]
      rw [sq, pow_mul, add_pow_expChar_pow, add_pow_expChar_pow, mul_pow, mul_pow,
        hha_q, TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hgb, hhb_q]
    · simp only [mul_gamma, mul_beta, add_pow_expChar_pow, mul_pow, pow_succ] at hgc hhc ⊢
      rw [hha_q, hhb_q]
      linear_combination (h.alpha : K) ^ p ^ n * (h.alpha : K) * hgc + hhc
  inv_mem' {g} hg := by
    rcases hg with ⟨hga, hgb, hgc⟩
    have hinv_a : ((g.alpha⁻¹ : Kˣ) : K) ^ (p ^ n) ^ 2 = (g.alpha⁻¹ : Kˣ).val := by
      have h1 : (g.alpha : K) * ((g.alpha⁻¹ : Kˣ) : K) ^ (p ^ n) ^ 2 = 1 := by
        calc (g.alpha : K) * ((g.alpha⁻¹ : Kˣ) : K) ^ (p ^ n) ^ 2
            = (g.alpha : K) ^ (p ^ n) ^ 2 * ((g.alpha⁻¹ : Kˣ) : K) ^ (p ^ n) ^ 2 := by rw [hga]
          _ = ((g.alpha : K) * (g.alpha⁻¹ : Kˣ).val) ^ (p ^ n) ^ 2 := by rw [← mul_pow]
          _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
      have h2 : (g.alpha : K) * (g.alpha⁻¹ : Kˣ).val = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact mul_left_cancel₀ g.alpha.ne_zero (h1.trans h2.symm)
    have hinv_aq : (((g.alpha⁻¹ : Kˣ) : K) ^ p ^ n) ^ p ^ n = (g.alpha⁻¹ : Kˣ).val :=
      TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hinv_a
    have hgb_q : (g.beta ^ p ^ n) ^ p ^ n = g.beta :=
      TauCeti.pow_pow_eq_self_of_pow_sq_eq_self hgb
    refine ⟨hinv_a, ?_, ?_⟩
    · simp only [inv_beta]
      rw [sq, pow_mul, neg_mul, TauCeti.neg_pow_expChar_pow, TauCeti.neg_pow_expChar_pow,
        mul_pow, mul_pow, hinv_aq, hgb_q]
    · simp only [inv_gamma, inv_beta]
      have hgamma : -((g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1)) * g.gamma +
          (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.beta ^ (p ^ n + 1) =
          (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.gamma ^ p ^ n := by
        linear_combination -((g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * hgc)
      rw [hgamma, mul_pow, pow_succ, mul_pow, hinv_aq, neg_mul, pow_succ,
        TauCeti.neg_pow_expChar_pow]
      have hgc_pow : (g.gamma ^ p ^ n) ^ p ^ n + g.gamma ^ p ^ n =
          g.beta ^ p ^ n * g.beta := by
        have := congrArg (· ^ p ^ n) hgc
        rw [add_pow_expChar_pow, pow_succ, mul_pow, hgb_q] at this
        linear_combination this
      linear_combination ((g.alpha⁻¹ : Kˣ).val ^ p ^ n * (g.alpha⁻¹ : Kˣ).val) * hgc_pow

variable {K p n}

omit [ExpChar K p] in
private lemma pow_q_sq_eq_self [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) (a : K) :
    a ^ (p ^ n) ^ 2 = a := by
  have := Fintype.ofFinite K
  rw [← hK, Nat.card_eq_fintype_card]
  exact _root_.FiniteField.pow_card a

/-- Membership in `hermitianSubgroup K p n`, unfolded. -/
theorem mem_hermitianSubgroup_iff {g : HermitianExtGroup K p n} :
    g ∈ hermitianSubgroup K p n ↔
      (g.alpha : K) ^ (p ^ n) ^ 2 = g.alpha ∧ g.beta ^ (p ^ n) ^ 2 = g.beta ∧
        g.gamma ^ (p ^ n) + g.gamma = g.beta ^ (p ^ n + 1) := by
  rfl

/-- Over a finite field `K` of order `q²`, membership in `H(P_∞)` is solely
`γ ^ q + γ = β ^ (q + 1)`. -/
theorem mem_hermitianSubgroup_iff_of_natCard [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    {g : HermitianExtGroup K p n} :
    g ∈ hermitianSubgroup K p n ↔ g.gamma ^ (p ^ n) + g.gamma = g.beta ^ (p ^ n + 1) := by
  have := Fintype.ofFinite K
  have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card a
  simp [mem_hermitianSubgroup_iff, hpow]

/-- On `H(P_∞)`, the inverse formula simplifies to `S(α, β, γ)⁻¹ = S(α⁻¹, -α⁻¹ β, α^{-(q+1)} γ^q)`
(`arXiv:2504.15391`, lines 46, 104, 172). -/
theorem inv_gamma_of_mem_hermitianSubgroup {g : HermitianExtGroup K p n}
    (hg : g ∈ hermitianSubgroup K p n) :
    g⁻¹.gamma = (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.gamma ^ (p ^ n) := by
  rw [inv_gamma]
  linear_combination -((g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * hg.2.2)

/-- Outside `H(P_∞)` (i.e., when `γ ^ q + γ ≠ β ^ (q + 1)`), the reduced formula
`S(α⁻¹, -α⁻¹ β, α^{-(q+1)} γ^q)` does not invert `S(α, β, γ)`. -/
theorem not_inv_formulaA_of_ne {g : HermitianExtGroup K p n}
    (hneq : g.gamma ^ (p ^ n) + g.gamma ≠ g.beta ^ (p ^ n + 1)) :
    g * ⟨g.alpha⁻¹, -(g.alpha⁻¹ : Kˣ).val * g.beta,
      (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) * g.gamma ^ (p ^ n)⟩ ≠ 1 := by
  intro heq
  have hgam := congrArg HermitianExtGroup.gamma heq
  simp only [mul_gamma, one_gamma] at hgam
  have hzero : (g.alpha⁻¹ : Kˣ).val ^ (p ^ n + 1) *
      (g.gamma ^ (p ^ n) + g.gamma - g.beta ^ (p ^ n + 1)) = 0 := by
    rw [neg_mul, TauCeti.neg_pow_expChar_pow, mul_pow, pow_succ] at hgam
    rw [pow_succ]
    linear_combination hgam
  rcases mul_eq_zero.mp hzero with hpow0 | hdiff0
  · exact pow_ne_zero _ g.alpha⁻¹.ne_zero hpow0
  · exact hneq (sub_eq_zero.mp hdiff0)

/-- Over `K = 𝔽_{q²}`, the Hermitian decomposition subgroup `H(P_∞)` has order `q³(q² - 1)`
(`arXiv:2504.15391`, lines 39, 82). -/
theorem natCard_hermitianSubgroup [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (hermitianSubgroup K p n) = (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) := by
  classical
  have := Fintype.ofFinite K
  have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card a
  let e : hermitianSubgroup K p n ≃
      Kˣ × (Σ β : K, { γ : K // γ ^ p ^ n + γ = β ^ (p ^ n + 1) }) :=
    { toFun g := (g.1.alpha, ⟨g.1.beta, ⟨g.1.gamma, g.2.2.2⟩⟩)
      invFun t := ⟨⟨t.1, t.2.1, t.2.2.1⟩, hpow t.1.val, hpow t.2.1, t.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hfib (β : K) : Nat.card { γ : K // γ ^ p ^ n + γ = β ^ (p ^ n + 1) } = p ^ n := by
    refine TauCeti.FiniteField.natCard_pow_add_self_eq hK ?_
    rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ']
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  ring

section
variable (K p n)

/-- The normal subgroup `G₁ = {S(1, β, γ)}` of `HermitianExtGroup K p n` (kernel of `alphaHom`). -/
def unitriangularSubgroup : Subgroup (HermitianExtGroup K p n) :=
  alphaHom.ker

end

/-- Membership in `unitriangularSubgroup K p n` is `g.alpha = 1`. -/
theorem mem_unitriangularSubgroup_iff {g : HermitianExtGroup K p n} :
    g ∈ unitriangularSubgroup K p n ↔ g.alpha = 1 := by
  rfl

instance instNormal_unitriangularSubgroup : (unitriangularSubgroup K p n).Normal :=
  MonoidHom.normal_ker _

/-- On `G₁`, the `β`-coordinate is additive: `S(1, β₁, γ₁) · S(1, β₂, γ₂)` has `β = β₁ + β₂`. -/
def unitriangularBetaHom : unitriangularSubgroup K p n →* Multiplicative K where
  toFun g := Multiplicative.ofAdd g.1.beta
  map_one' := rfl
  map_mul' g h := by
    change Multiplicative.ofAdd ((h.1.alpha : K) * g.1.beta + h.1.beta) =
      Multiplicative.ofAdd (g.1.beta + h.1.beta)
    have hh : h.1.alpha = 1 := h.2
    rw [hh, Units.val_one, one_mul]

@[simp]
theorem unitriangularBetaHom_apply (g : unitriangularSubgroup K p n) :
    unitriangularBetaHom g = Multiplicative.ofAdd g.1.beta := by rfl

/-- Over `K = 𝔽_{q²}`, `G₁` has order `q⁴`. -/
theorem natCard_unitriangularSubgroup (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (unitriangularSubgroup K p n) = (p ^ n) ^ 4 := by
  let e : unitriangularSubgroup K p n ≃ K × K :=
    { toFun g := (g.1.beta, g.1.gamma)
      invFun t := ⟨⟨1, t.1, t.2⟩, rfl⟩
      left_inv g := Subtype.ext (HermitianExtGroup.ext g.2.symm rfl rfl)
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, hK]
  ring

section
variable (K p n)

/-- The abelian subgroup `Z₀ = {S(1, 0, γ) | γ ∈ K}` (the center of `G₁`). -/
def centerG1Subgroup : Subgroup (HermitianExtGroup K p n) where
  carrier := { g | g.alpha = 1 ∧ g.beta = 0 }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · simp [hg.1, hh.1]
    · simp [hg.2, hh.2]
  inv_mem' {g} hg := by
    refine ⟨?_, ?_⟩
    · simp [hg.1]
    · simp [hg.2]

end

/-- Membership in `centerG1Subgroup K p n` is `g.alpha = 1 ∧ g.beta = 0`. -/
theorem mem_centerG1Subgroup_iff {g : HermitianExtGroup K p n} :
    g ∈ centerG1Subgroup K p n ↔ g.alpha = 1 ∧ g.beta = 0 := by
  rfl

/-- `Z₀` is isomorphic to the additive group `(K, +)` via `γ ↦ S(1, 0, γ)`. -/
def centerG1EquivAdd : centerG1Subgroup K p n ≃* Multiplicative K where
  toFun g := Multiplicative.ofAdd g.1.gamma
  invFun c := ⟨⟨1, 0, Multiplicative.toAdd c⟩, rfl, rfl⟩
  left_inv g := Subtype.ext (HermitianExtGroup.ext g.2.1.symm g.2.2.symm rfl)
  right_inv _ := rfl
  map_mul' g h := by
    change Multiplicative.ofAdd ((h.1.alpha : K) ^ (p ^ n + 1) * g.1.gamma +
        (h.1.alpha : K) * h.1.beta ^ (p ^ n) * g.1.beta + h.1.gamma) =
      Multiplicative.ofAdd (g.1.gamma + h.1.gamma)
    rw [h.2.1, g.2.2, Units.val_one, one_pow, one_mul, mul_zero, add_zero]

/-- Elements of `Z₀` commute with every element of `G₁`. -/
theorem commute_of_mem_centerG1_of_mem_unitriangular {z g : HermitianExtGroup K p n}
    (hz : z ∈ centerG1Subgroup K p n) (hg : g ∈ unitriangularSubgroup K p n) :
    Commute z g := by
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  have hg' : g.alpha = 1 := hg
  change z * g = g * z
  apply HermitianExtGroup.ext
  · simp [hz.1, hg']
  · simp [hz.1, hz.2, hg']
  · simp [hz.1, hz.2, hg', zero_pow hq, add_comm]

/-- `Z₀` is commutative. -/
instance instIsMulCommutative_centerG1Subgroup : IsMulCommutative (centerG1Subgroup K p n) where
  is_comm := ⟨fun a b ↦ Subtype.ext (commute_of_mem_centerG1_of_mem_unitriangular a.2 b.2.1)⟩

/-- Over `K = 𝔽_{q²}`, `Z₀` has order `q²`. -/
theorem natCard_centerG1Subgroup (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (centerG1Subgroup K p n) = (p ^ n) ^ 2 := by
  rw [Nat.card_congr centerG1EquivAdd.toEquiv, Nat.card_congr Multiplicative.toAdd, hK]

/-- The restriction of `alphaHom` to `H(P_∞)`. -/
def hermitianAlphaHom : hermitianSubgroup K p n →* Kˣ :=
  alphaHom.comp (hermitianSubgroup K p n).subtype

@[simp]
theorem hermitianAlphaHom_apply (g : hermitianSubgroup K p n) :
    hermitianAlphaHom g = g.1.alpha := by rfl

section
variable (K p n)

/-- The subgroup `H₁(P_∞) = {g ∈ H(P_∞) | g.alpha = 1}` inside `H(P_∞)`
(`arXiv:2504.15391`, lines 52–77). -/
def hermitianSylowSubgroup : Subgroup (hermitianSubgroup K p n) :=
  hermitianAlphaHom.ker

end

/-- Membership in `H₁(P_∞)` is `g.1.alpha = 1`. -/
theorem mem_hermitianSylowSubgroup_iff {g : hermitianSubgroup K p n} :
    g ∈ hermitianSylowSubgroup K p n ↔ g.1.alpha = 1 := by
  rfl

instance instNormal_hermitianSylowSubgroup : (hermitianSylowSubgroup K p n).Normal :=
  MonoidHom.normal_ker _

/-- Group law on `H₁(P_∞)` (`arXiv:2504.15391`, lines 72, 76):
`[1, β₁, γ₁] · [1, β₂, γ₂] = [1, β₁ + β₂, γ₁ + β₂ ^ q β₁ + γ₂]`. -/
theorem mul_of_mem_hermitianSylow {g h : hermitianSubgroup K p n}
    (hg : g ∈ hermitianSylowSubgroup K p n) (hh : h ∈ hermitianSylowSubgroup K p n) :
    (g * h).1 = ⟨1, g.1.beta + h.1.beta,
      g.1.gamma + h.1.beta ^ (p ^ n) * g.1.beta + h.1.gamma⟩ := by
  have hg' : g.1.alpha = 1 := hg
  have hh' : h.1.alpha = 1 := hh
  apply HermitianExtGroup.ext
  · simp [hg', hh']
  · simp [hh']
  · simp [hh']

/-- Over `K = 𝔽_{q²}`, `H₁(P_∞)` has order `q³` (`arXiv:2504.15391`, lines 54, 61). -/
theorem natCard_hermitianSylowSubgroup [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (hermitianSylowSubgroup K p n) = (p ^ n) ^ 3 := by
  classical
  have := Fintype.ofFinite K
  have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card a
  let e : hermitianSylowSubgroup K p n ≃
      (Σ β : K, { γ : K // γ ^ p ^ n + γ = β ^ (p ^ n + 1) }) :=
    { toFun g := ⟨g.1.1.beta, ⟨g.1.1.gamma, g.1.2.2.2⟩⟩
      invFun t := ⟨⟨⟨1, t.1, t.2.1⟩, by simp, hpow t.1, t.2.2⟩, rfl⟩
      left_inv g := Subtype.ext (Subtype.ext (HermitianExtGroup.ext g.2.symm rfl rfl))
      right_inv _ := rfl }
  have hfib (β : K) : Nat.card { γ : K // γ ^ p ^ n + γ = β ^ (p ^ n + 1) } = p ^ n := by
    refine TauCeti.FiniteField.natCard_pow_add_self_eq hK ?_
    rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ']
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hK]
  ring

/-- Over `K = 𝔽_{q²}`, `hermitianAlphaHom : H(P_∞) →* Kˣ` is surjective. -/
theorem hermitianAlphaHom_surjective [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    Function.Surjective (hermitianAlphaHom (K := K) (p := p) (n := n)) := by
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  have hq2 : (p ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  intro a
  refine ⟨⟨⟨a, 0, 0⟩, pow_q_sq_eq_self hK a.val, by simp [zero_pow hq2], by simp [zero_pow hq]⟩,
    rfl⟩

/-- The factor group `H(P_∞) / H₁(P_∞)` is isomorphic to `Kˣ` (`arXiv:2504.15391`, line 79). -/
noncomputable def hermitianQuotientEquivUnits [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    (hermitianSubgroup K p n ⧸ hermitianSylowSubgroup K p n) ≃* Kˣ :=
  QuotientGroup.quotientKerEquivOfSurjective hermitianAlphaHom (hermitianAlphaHom_surjective hK)

/-- Over `K = 𝔽_{q²}`, `H(P_∞) / H₁(P_∞)` is cyclic of order `q² - 1`
(`arXiv:2504.15391`, line 79). -/
theorem isCyclic_hermitianQuotient [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    IsCyclic (hermitianSubgroup K p n ⧸ hermitianSylowSubgroup K p n) ∧
      Nat.card (hermitianSubgroup K p n ⧸ hermitianSylowSubgroup K p n) = (p ^ n) ^ 2 - 1 := by
  classical
  have := Fintype.ofFinite K
  refine ⟨isCyclic_of_surjective _ (hermitianQuotientEquivUnits hK).symm.surjective, ?_⟩
  rw [Nat.card_congr (hermitianQuotientEquivUnits hK).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units, ← Nat.card_eq_fintype_card, hK]

/-- A primitive element `α ∈ Kˣ` gives the element `ς = S(α, 0, 0) ∈ H(P_∞)` whose coset
generates `H(P_∞) / H₁(P_∞)` (`arXiv:2504.15391`, line 79). -/
theorem hermitianQuotient_generated_by_diag [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    {α : Kˣ} (hα : ∀ u : Kˣ, u ∈ Subgroup.zpowers α) :
    let ς : hermitianSubgroup K p n :=
      ⟨diagHom α, (mem_hermitianSubgroup_iff_of_natCard hK).mpr
        (by simp [zero_pow (pow_ne_zero n (expChar_pos K p).ne')])⟩
    ∀ q : hermitianSubgroup K p n ⧸ hermitianSylowSubgroup K p n,
      q ∈ Subgroup.zpowers (QuotientGroup.mk ς) := by
  intro ς q
  obtain ⟨k, hk⟩ := hα (hermitianQuotientEquivUnits hK q)
  refine ⟨k, ?_⟩
  apply (hermitianQuotientEquivUnits hK).injective
  rw [map_zpow]
  have hς : hermitianQuotientEquivUnits hK (QuotientGroup.mk ς) = α := rfl
  rw [hς]
  exact hk

/-- `H₁(P_∞)` is a `p`-group over `K = 𝔽_{q²}`. -/
theorem isPGroup_hermitianSylowSubgroup [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    [Fact p.Prime] : IsPGroup p (hermitianSylowSubgroup K p n) := by
  rw [IsPGroup.iff_card]
  refine ⟨3 * n, ?_⟩
  rw [natCard_hermitianSylowSubgroup hK, ← pow_mul]
  ring_nf

/-- `H₁(P_∞)` as a `p`-Sylow subgroup of `H(P_∞)` (`arXiv:2504.15391`, lines 52–61). -/
noncomputable def hermitianSylow [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) [Fact p.Prime] :
    Sylow p (hermitianSubgroup K p n) :=
  (isPGroup_hermitianSylowSubgroup hK).toSylow <| by
    have hidx : (hermitianSylowSubgroup K p n).index = (p ^ n) ^ 2 - 1 := by
      rw [Subgroup.index_eq_card]
      exact (isCyclic_hermitianQuotient hK).2
    rw [hidx]
    have hq_gt : 1 < p ^ n := by
      have := Fintype.ofFinite K
      exact (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
    have hp_dvd : p ∣ (p ^ n) ^ 2 := by
      have hn : n ≠ 0 := by
        rintro rfl
        simp at hq_gt
      exact dvd_pow (dvd_pow_self p hn) two_ne_zero
    intro hdiv
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_dvd hdiv
      rwa [Nat.sub_sub_self (Nat.one_le_pow 2 _ (by omega))] at hsub
    exact (Fact.out : p.Prime).not_dvd_one h1

/-- `H₁(P_∞)` is the **unique** `p`-Sylow subgroup of `H(P_∞)` (`arXiv:2504.15391`, line 52). -/
theorem sylow_eq_hermitianSylow [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) [Fact p.Prime]
    (P : Sylow p (hermitianSubgroup K p n)) : P = hermitianSylow hK := by
  have hnorm : (hermitianSylow hK : Subgroup (hermitianSubgroup K p n)).Normal := by
    change (hermitianSylowSubgroup K p n).Normal
    infer_instance
  have huniq := Sylow.unique_of_normal (hermitianSylow hK) hnorm
  exact (huniq.uniq P).trans (huniq.uniq (hermitianSylow hK)).symm

end Subgroups

section MatrixRepresentation

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- Upper-triangular `3 × 3` matrix associated to `S(α, β, γ)`:
`[[1, β, γ], [0, α, α β^q], [0, 0, α^{q+1}]]`, restricting on `H₁(P_∞)` (`α = 1`) to the exact
matrix of `arXiv:2504.15391`, lines 63–67. -/
def toMatrix3 (g : HermitianExtGroup K p n) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => g.beta
    | 0, 2 => g.gamma
    | 1, 1 => g.alpha
    | 1, 2 => (g.alpha : K) * g.beta ^ (p ^ n)
    | 2, 2 => (g.alpha : K) ^ (p ^ n + 1)
    | _, _ => 0

theorem toMatrix3_one : toMatrix3 (1 : HermitianExtGroup K p n) = 1 := by
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix3, zero_pow hq]

theorem toMatrix3_mul (g h : HermitianExtGroup K p n) :
    toMatrix3 (g * h) = toMatrix3 g * toMatrix3 h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix3, Matrix.mul_apply, Fin.sum_univ_three, add_pow_expChar_pow,
      mul_pow, pow_succ] <;>
    ring

/-- Faithful group homomorphism `HermitianExtGroup K p n →* GL (Fin 3) K`. -/
def toGL3 : HermitianExtGroup K p n →* GL (Fin 3) K where
  toFun g :=
    { val := toMatrix3 g
      inv := toMatrix3 g⁻¹
      val_inv := by rw [← toMatrix3_mul, mul_inv_cancel, toMatrix3_one]
      inv_val := by rw [← toMatrix3_mul, inv_mul_cancel, toMatrix3_one] }
  map_one' := Units.ext toMatrix3_one
  map_mul' g h := Units.ext (toMatrix3_mul g h)

theorem toGL3_injective : Function.Injective (toGL3 (K := K) (p := p) (n := n)) := by
  intro g h heq
  have hm : toMatrix3 g = toMatrix3 h := congrArg Units.val heq
  have ha : (g.alpha : K) = h.alpha := by
    simpa [toMatrix3] using congrFun (congrFun hm 1) 1
  have hb : g.beta = h.beta := by
    simpa [toMatrix3] using congrFun (congrFun hm 0) 1
  have hc : g.gamma = h.gamma := by
    simpa [toMatrix3] using congrFun (congrFun hm 0) 2
  exact HermitianExtGroup.ext (Units.ext ha) hb hc

/-- Faithful group homomorphism `HermitianExtGroup K p n →* PGL(3, K)`, realizing `H₁(P_∞)`
and `H(P_∞)` as subgroups of `PGL(3, K)` (`arXiv:2504.15391`, lines 61–68). -/
def toPGL3 : HermitianExtGroup K p n →* Matrix.ProjGenLinGroup (Fin 3) K :=
  Matrix.ProjGenLinGroup.mk.comp toGL3

theorem toPGL3_injective : Function.Injective (toPGL3 (K := K) (p := p) (n := n)) := by
  intro g h heq
  rw [toPGL3, MonoidHom.comp_apply, MonoidHom.comp_apply,
    Matrix.ProjGenLinGroup.mk_eq_mk_iff] at heq
  obtain ⟨u, hu⟩ := heq
  have h00 : ((toGL3 g * Matrix.GeneralLinearGroup.scalar (Fin 3) u : GL (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) 0 0 = ((toGL3 h : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) 0 0 :=
    congrArg (fun M : GL (Fin 3) K ↦ (M : Matrix (Fin 3) (Fin 3) K) 0 0) hu
  have hu1 : (u : K) = 1 := by
    simpa [toGL3, toMatrix3, Matrix.mul_apply, Fin.sum_univ_three] using h00
  have hu_eq : u = 1 := Units.ext hu1
  have hgl : toGL3 g = toGL3 h := by
    rw [hu_eq] at hu
    simpa using hu
  exact toGL3_injective hgl

end MatrixRepresentation

section OddCharacteristic

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- In odd characteristic (`(2 : K) ≠ 0`), `H(P_∞)` is parametrized by
`[α, β, β^{q+1}/2 + γ]` with `α ∈ Kˣ`, `β ∈ K`, `γ ^ q + γ = 0`
(`arXiv:2504.15391`, lines 50, 90, 159). -/
def hermitianSubgroupOddEquiv [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    hermitianSubgroup K p n ≃ Kˣ × K × { γ : K // γ ^ p ^ n + γ = 0 } where
  toFun g := (g.1.alpha, g.1.beta, ⟨g.1.gamma - g.1.beta ^ (p ^ n + 1) / 2, by
    have := Fintype.ofFinite K
    have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
      rw [← hK, Nat.card_eq_fintype_card]
      exact _root_.FiniteField.pow_card a
    have h2q : (2 : K) ^ p ^ n = 2 := by
      have h1 : (1 + 1 : K) ^ p ^ n = 1 ^ p ^ n + 1 ^ p ^ n := add_pow_expChar_pow 1 1 p n
      simpa [one_add_one_eq_two] using h1
    have hbq : (g.1.beta ^ (p ^ n + 1)) ^ p ^ n = g.1.beta ^ (p ^ n + 1) := by
      rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ']
    have hgc : g.1.gamma ^ p ^ n + g.1.gamma = g.1.beta ^ (p ^ n + 1) := g.2.2.2
    rw [sub_pow_expChar_pow, div_pow, hbq, h2q]
    field_simp [h2]
    linear_combination 2 * hgc⟩)
  invFun t := ⟨⟨t.1, t.2.1, t.2.1 ^ (p ^ n + 1) / 2 + t.2.2.1⟩,
    (mem_hermitianSubgroup_iff_of_natCard hK).mpr <| by
      have := Fintype.ofFinite K
      have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
        rw [← hK, Nat.card_eq_fintype_card]
        exact _root_.FiniteField.pow_card a
      have h2q : (2 : K) ^ p ^ n = 2 := by
        have h1 : (1 + 1 : K) ^ p ^ n = 1 ^ p ^ n + 1 ^ p ^ n := add_pow_expChar_pow 1 1 p n
        simpa [one_add_one_eq_two] using h1
      have hbq : (t.2.1 ^ (p ^ n + 1)) ^ p ^ n = t.2.1 ^ (p ^ n + 1) := by
        rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ']
      rw [add_pow_expChar_pow, div_pow, hbq, h2q]
      field_simp [h2]
      linear_combination 2 * t.2.2.2⟩
  left_inv g := by
    apply Subtype.ext
    apply HermitianExtGroup.ext <;> simp
  right_inv t := by
    ext <;> simp

/-- For a primitive element `λ ∈ Kˣ` in odd characteristic over `K = 𝔽_{q²}`, every
`γ_k = λ ^ ((q + 1) / 2 + k * (q + 1))` satisfies `γ_k ^ q + γ_k = 0`
(`arXiv:2504.15391`, line 92). -/
theorem primitiveRoot_pow_add_self_eq_zero [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    (h2 : (2 : K) ≠ 0) {lam : Kˣ} (hlam : orderOf lam = (p ^ n) ^ 2 - 1) (k : ℕ) :
    let e := (p ^ n + 1) / 2 + k * (p ^ n + 1)
    ((lam : K) ^ e) ^ p ^ n + (lam : K) ^ e = 0 := by
  intro e
  have := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hodd : Odd (p ^ n) := by
    rcases expChar_is_prime_or_one K p with hp | rfl
    · have hne2 : p ≠ 2 := by
        rintro rfl
        cases ‹ExpChar K 2› with
        | prime _ => exact h2 (CharP.cast_eq_zero K 2)
      exact (hp.odd_of_ne_two hne2).pow
    · simp at hq_gt
  obtain ⟨m, hm⟩ := hodd
  have hm_pos : 1 ≤ m := by omega
  have hdiv : (p ^ n + 1) / 2 = m + 1 := by omega
  have hq2_eq : (p ^ n) ^ 2 - 1 = 4 * m ^ 2 + 4 * m := by
    rw [hm]
    have hle : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
    zify [hle]
    ring
  have hq2_half : ((p ^ n) ^ 2 - 1) / 2 = 2 * m ^ 2 + 2 * m := by omega
  have hhalf : lam ^ ((p ^ n) ^ 2 - 1) = 1 := by rw [← hlam]; exact pow_orderOf_eq_one lam
  have hhalf_sq : ((lam ^ (((p ^ n) ^ 2 - 1) / 2) : Kˣ) : K) ^ 2 = 1 := by
    have h2m : ((p ^ n) ^ 2 - 1) / 2 * 2 = (p ^ n) ^ 2 - 1 := by omega
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, h2m, hhalf, Units.val_one]
  have hhalf_ne1 : lam ^ (((p ^ n) ^ 2 - 1) / 2) ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hlam] at hdvd
    have hpos : 0 < ((p ^ n) ^ 2 - 1) / 2 := by nlinarith
    have hlt : ((p ^ n) ^ 2 - 1) / 2 < (p ^ n) ^ 2 - 1 := by nlinarith
    exact Nat.not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd)
  have hhalf_neg : ((lam ^ (((p ^ n) ^ 2 - 1) / 2) : Kˣ) : K) = -1 := by
    rcases sq_eq_one_iff.mp hhalf_sq with h1 | hneg
    · exact absurd (Units.ext h1) hhalf_ne1
    · exact hneg
  have hexp : e * p ^ n = ((p ^ n) ^ 2 - 1) / 2 + e + k * ((p ^ n) ^ 2 - 1) := by
    have he : e = m + 1 + k * (2 * m + 2) := by
      dsimp [e]; rw [hdiv, hm]
    rw [hq2_half, hq2_eq, he, hm]
    ring
  rw [← pow_mul, hexp, pow_add, pow_add, mul_comm k _, pow_mul]
  have hlam_pow : (lam : K) ^ ((p ^ n) ^ 2 - 1) = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hhalf
  have hlam_half : (lam : K) ^ (((p ^ n) ^ 2 - 1) / 2) = -1 := by
    simpa [Units.val_pow_eq_pow_val] using hhalf_neg
  rw [hlam_pow, one_pow, mul_one, hlam_half]
  ring

/-- The `q - 1` indices `k ∈ Fin (q - 1)` enumerate all `q - 1` nonzero solutions of
`γ ^ q + γ = 0` via `γ_k = λ ^ ((q + 1) / 2 + k * (q + 1))` (together with `γ = 0`, giving all
`q` solutions). -/
theorem primitiveRoot_bijOn_nonzero_traceZero [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    (h2 : (2 : K) ≠ 0) {lam : Kˣ} (hlam : orderOf lam = (p ^ n) ^ 2 - 1) :
    Function.Bijective (fun k : Fin (p ^ n - 1) ↦
      (⟨(lam : K) ^ ((p ^ n + 1) / 2 + k.1 * (p ^ n + 1)),
        primitiveRoot_pow_add_self_eq_zero hK h2 hlam k.1,
        pow_ne_zero _ lam.ne_zero⟩ : { γ : K // γ ^ p ^ n + γ = 0 ∧ γ ≠ 0 })) := by
  classical
  have := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hinj : Function.Injective (fun k : Fin (p ^ n - 1) ↦
      (⟨(lam : K) ^ ((p ^ n + 1) / 2 + k.1 * (p ^ n + 1)),
        primitiveRoot_pow_add_self_eq_zero hK h2 hlam k.1,
        pow_ne_zero _ lam.ne_zero⟩ : { γ : K // γ ^ p ^ n + γ = 0 ∧ γ ≠ 0 })) := by
    intro i j hij
    have hval : (lam : K) ^ ((p ^ n + 1) / 2 + i.1 * (p ^ n + 1)) =
        (lam : K) ^ ((p ^ n + 1) / 2 + j.1 * (p ^ n + 1)) := congrArg Subtype.val hij
    have hu : lam ^ ((p ^ n + 1) / 2 + i.1 * (p ^ n + 1)) =
        lam ^ ((p ^ n + 1) / 2 + j.1 * (p ^ n + 1)) := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using hval
    have hmod := pow_eq_pow_iff_modEq.mp hu
    rw [hlam] at hmod
    have hq2 : (p ^ n) ^ 2 - 1 = (p ^ n - 1) * (p ^ n + 1) := by
      zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]
      ring
    have hdvd : ((((p ^ n) ^ 2 - 1 : ℕ) : ℤ)) ∣
        ((((p ^ n + 1) / 2 + i.1 * (p ^ n + 1) : ℕ) : ℤ) -
          (((p ^ n + 1) / 2 + j.1 * (p ^ n + 1) : ℕ) : ℤ)) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    have hdvd' : ((p ^ n - 1 : ℕ) : ℤ) * (p ^ n + 1) ∣ ((i.1 : ℤ) - j.1) * (p ^ n + 1) := by
      rw [hq2, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hdvd
      have hdiff : ((((p ^ n + 1) / 2 + i.1 * (p ^ n + 1) : ℕ) : ℤ) -
          (((p ^ n + 1) / 2 + j.1 * (p ^ n + 1) : ℕ) : ℤ)) =
          ((i.1 : ℤ) - j.1) * (p ^ n + 1) := by
        push_cast
        ring
      rwa [hdiff] at hdvd
    have hdvd'' : ((p ^ n - 1 : ℕ) : ℤ) ∣ (i.1 : ℤ) - j.1 :=
      Int.dvd_of_mul_dvd_mul_right (by positivity) hdvd'
    have hlt : |(i.1 : ℤ) - j.1| < ((p ^ n - 1 : ℕ) : ℤ) := by
      rw [abs_lt]
      omega
    have h0 : (i.1 : ℤ) - j.1 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd'' hlt
    exact Fin.ext (by omega)
  refine ⟨hinj, ?_⟩
  have hcard_all : Nat.card { γ : K // γ ^ p ^ n + γ = 0 } = p ^ n :=
    TauCeti.FiniteField.natCard_pow_add_self_eq hK
      (zero_pow (pow_ne_zero n (expChar_pos K p).ne'))
  have hcard_nz : Nat.card { γ : K // γ ^ p ^ n + γ = 0 ∧ γ ≠ 0 } = p ^ n - 1 := by
    let e : { γ : K // γ ^ p ^ n + γ = 0 } ≃
        Option { γ : K // γ ^ p ^ n + γ = 0 ∧ γ ≠ 0 } :=
      { toFun x := if h : x.1 = 0 then none else some ⟨x.1, x.2, h⟩
        invFun o := match o with
          | none => ⟨0, by simp [zero_pow (pow_ne_zero n (expChar_pos K p).ne')]⟩
          | some x => ⟨x.1, x.2.1⟩
        left_inv x := by
          by_cases h : x.1 = 0
          · simp only [h, ↓reduceDIte]
            exact Subtype.ext h.symm
          · simp [h]
        right_inv o := by
          cases o with
          | none => simp
          | some x => simp [x.2.2] }
    have hopt : Fintype.card { γ : K // γ ^ p ^ n + γ = 0 } =
        Fintype.card { γ : K // γ ^ p ^ n + γ = 0 ∧ γ ≠ 0 } + 1 := by
      rw [Fintype.card_congr e, Fintype.card_option]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_all] at hopt
    omega
  have hcard_eq : Fintype.card (Fin (p ^ n - 1)) =
      Fintype.card { γ : K // γ ^ p ^ n + γ = 0 ∧ γ ≠ 0 } := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_nz]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩ |>.2

omit [ExpChar K p] in
/-- Formalization note for `arXiv:2504.15391`, line 92: the index `k = q - 1` in
`γ_k = λ ^ ((q + 1) / 2 + k * (q + 1))` repeats the `k = 0` solution (while `γ = 0` is the
remaining `q`-th root of `γ ^ q + γ = 0`). -/
theorem primitiveRoot_repeats_at_q_sub_one [Finite K] (hK : Nat.card K = (p ^ n) ^ 2)
    {lam : Kˣ} (hlam : orderOf lam = (p ^ n) ^ 2 - 1) :
    (lam : K) ^ ((p ^ n + 1) / 2 + (p ^ n - 1) * (p ^ n + 1)) =
      (lam : K) ^ ((p ^ n + 1) / 2 + 0 * (p ^ n + 1)) := by
  have := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hq2 : (p ^ n - 1) * (p ^ n + 1) = (p ^ n) ^ 2 - 1 := by
    zify [Nat.one_le_of_lt hq_gt, Nat.one_le_pow 2 (p ^ n) (by omega)]
    ring
  have hlam1 : (lam : K) ^ ((p ^ n) ^ 2 - 1) = 1 := by
    have h := pow_orderOf_eq_one lam
    rw [hlam] at h
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  rw [hq2, pow_add, hlam1, mul_one, zero_mul, add_zero]

end OddCharacteristic

section CommutatorAndNoHom

open scoped commutatorElement

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- Commutator of two elements of `H₁(P_∞)` lies in `Z₀ ∩ H₁` with `γ = β₂ ^ q β₁ - β₁ ^ q β₂`. -/
private theorem commutator_sylow_elems (g₁ g₂ : hermitianSubgroup K p n)
    (h₁ : g₁ ∈ hermitianSylowSubgroup K p n) (h₂ : g₂ ∈ hermitianSylowSubgroup K p n) :
    ⁅g₁, g₂⁆.1 = ⟨1, 0, g₂.1.beta ^ (p ^ n) * g₁.1.beta - g₁.1.beta ^ (p ^ n) * g₂.1.beta⟩ := by
  have ha₁ : g₁.1.alpha = 1 := h₁
  have ha₂ : g₂.1.alpha = 1 := h₂
  rw [commutatorElement_def]
  change (g₁.1 * g₂.1 * g₁.1⁻¹ * g₂.1⁻¹) = _
  apply HermitianExtGroup.ext
  · simp [ha₁, ha₂]
  · simp [ha₁, ha₂]
  · simp only [mul_gamma, mul_beta, inv_gamma, inv_beta, inv_alpha,
      ha₁, ha₂, inv_one, mul_one, Units.val_one, one_pow, one_mul, neg_mul,
      TauCeti.neg_pow_expChar_pow, pow_succ]
    ring

/-- Every `S(1, 0, z) ∈ H₁(P_∞)` (i.e. `z ^ q + z = 0`) is a commutator of two elements of
`H₁(P_∞)` over `K = 𝔽_{q²}`. -/
private theorem mem_commutator_of_center_mem_hermitian [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) {z : K} (hz : z ^ (p ^ n) + z = 0) :
    (⟨⟨1, 0, z⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr
      (by simpa [zero_pow (pow_ne_zero n (expChar_pos K p).ne')] using hz)⟩ :
      hermitianSubgroup K p n) ∈ commutator (hermitianSubgroup K p n) := by
  have := Fintype.ofFinite K
  have hpow (a : K) : a ^ (p ^ n) ^ 2 = a := by
    rw [← hK, Nat.card_eq_fintype_card]
    exact _root_.FiniteField.pow_card a
  have hz' : z ^ (p ^ n) = (-1) ^ 1 * z := by
    simp only [pow_one, neg_one_mul]
    exact eq_neg_of_add_eq_zero_left hz
  obtain ⟨b, hb⟩ := TauCeti.FiniteField.exists_add_neg_one_pow_mul_pow_eq hK 1 hz'
  obtain ⟨c₁, hc₁⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := (1 : K) ^ (p ^ n + 1))
    (by simp)
  obtain ⟨c₂, hc₂⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := b ^ (p ^ n + 1)) (by
    rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ'])
  let g₁ : hermitianSubgroup K p n :=
    ⟨⟨1, 1, c₁⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₁⟩
  let g₂ : hermitianSubgroup K p n :=
    ⟨⟨1, b, c₂⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₂⟩
  have hcomm : ⁅g₂, g₁⁆ =
      ⟨⟨1, 0, z⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr
        (by simpa [zero_pow (pow_ne_zero n (expChar_pos K p).ne')] using hz)⟩ := by
    apply Subtype.ext
    rw [commutator_sylow_elems g₂ g₁ rfl rfl]
    apply HermitianExtGroup.ext <;> simp [g₁, g₂]
    linear_combination hb
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g₂) (Subgroup.mem_top g₁)

omit [ExpChar K p] in
private lemma exists_unit_ne_one [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    ∃ α : Kˣ, α ≠ 1 := by
  classical
  have := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hcard_u : 1 < Nat.card Kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
    have : 4 ≤ (p ^ n) ^ 2 := by nlinarith
    omega
  have : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp hcard_u
  exact exists_ne (1 : Kˣ)

/-- For any `K = 𝔽_{q²}`, the commutator subgroup of `H(P_∞)` equals its unique `p`-Sylow subgroup
`H₁(P_∞)`: `[H(P_∞), H(P_∞)] = H₁(P_∞)`. -/
theorem commutator_hermitianSubgroup [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    commutator (hermitianSubgroup K p n) = hermitianSylowSubgroup K p n := by
  classical
  have hpow := pow_q_sq_eq_self hK
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  apply le_antisymm
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    change (g * h * g⁻¹ * h⁻¹).1.alpha = 1
    simp
  · intro g hg
    have hg' : g.1.alpha = 1 := hg
    obtain ⟨α, hα⟩ := exists_unit_ne_one hK
    have hα_sub : ((α⁻¹ : Kˣ) : K) - 1 ≠ 0 := by
      intro h0
      apply hα
      have : α⁻¹ = 1 := Units.ext (sub_eq_zero.mp h0)
      simpa using congrArg Inv.inv this
    let b₀ : K := (((α⁻¹ : Kˣ) : K) - 1)⁻¹ * g.1.beta
    obtain ⟨c₀, hc₀⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := b₀ ^ (p ^ n + 1)) (by
      rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ'])
    let d : hermitianSubgroup K p n :=
      ⟨diagHom α, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩
    let u : hermitianSubgroup K p n :=
      ⟨⟨1, b₀, c₀⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₀⟩
    have hdu_mem : ⁅d, u⁆ ∈ commutator (hermitianSubgroup K p n) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top d) (Subgroup.mem_top u)
    have hdu_alpha : ⁅d, u⁆.1.alpha = 1 := by
      change (d.1 * u.1 * d.1⁻¹ * u.1⁻¹).alpha = 1
      simp [d, u]
    have hdu_beta : ⁅d, u⁆.1.beta = g.1.beta := by
      change (d.1 * u.1 * d.1⁻¹ * u.1⁻¹).beta = g.1.beta
      simp only [mul_beta, inv_beta, inv_alpha, d, u, diagHom_alpha, diagHom_beta,
        Units.val_one, one_mul, mul_zero, zero_add, inv_one, neg_mul]
      have hsub : ((α⁻¹ : Kˣ) : K) * b₀ - b₀ = g.1.beta := by
        calc ((α⁻¹ : Kˣ) : K) * b₀ - b₀
            = (((α⁻¹ : Kˣ) : K) - 1) * b₀ := by ring
          _ = (((α⁻¹ : Kˣ) : K) - 1) * ((((α⁻¹ : Kˣ) : K) - 1)⁻¹ * g.1.beta) := rfl
          _ = g.1.beta := by rw [← mul_assoc, mul_inv_cancel₀ hα_sub, one_mul]
      linear_combination hsub
    let rem : hermitianSubgroup K p n := ⁅d, u⁆⁻¹ * g
    have hrem_alpha : rem.1.alpha = 1 := by
      change ⁅d, u⁆.1.alpha⁻¹ * g.1.alpha = 1
      rw [hdu_alpha, hg', inv_one, one_mul]
    have hrem_beta : rem.1.beta = 0 := by
      change (g.1.alpha : K) * (-(⁅d, u⁆.1.alpha⁻¹ : Kˣ).val * ⁅d, u⁆.1.beta) + g.1.beta = 0
      rw [hg', hdu_alpha, hdu_beta]
      simp
    have hz_tr : rem.1.gamma ^ (p ^ n) + rem.1.gamma = 0 := by
      have hmem := rem.2.2.2
      rw [hrem_beta, zero_pow (Nat.succ_ne_zero _)] at hmem
      exact hmem
    have hz_eq : rem =
        ⟨⟨1, 0, rem.1.gamma⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr
          (by simpa [zero_pow hq] using hz_tr)⟩ :=
      Subtype.ext (HermitianExtGroup.ext hrem_alpha hrem_beta rfl)
    have hrem_mem : rem ∈ commutator (hermitianSubgroup K p n) := by
      rw [hz_eq]
      exact mem_commutator_of_center_mem_hermitian hK hz_tr
    have hmul := (commutator (hermitianSubgroup K p n)).mul_mem hdu_mem hrem_mem
    rwa [show ⁅d, u⁆ * rem = g from mul_inv_cancel_left ⁅d, u⁆ g] at hmul

/-- **Impossibility theorem for Steps 6 and 8 of `arXiv:2504.15391`**: over `K = 𝔽_{q²}`,
*every* group homomorphism `φ : H(P_∞) →* G₁` is trivial (`φ = 1`). In particular, neither
`f₁(S(w₁, w₂, w₂^{q+1}/2)) = S(1, w₂, w₂^{q+1}/2)` nor
`f₂(S(w₁, w₂, w₂^{q+1}/2)) = S(1, 0, w₂)` can be a group homomorphism on `H(P_∞)`. -/
theorem hom_hermitianSubgroup_to_unitriangular_eq_one [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2)
    (φ : hermitianSubgroup K p n →* unitriangularSubgroup K p n) : φ = 1 := by
  classical
  have := Fintype.ofFinite K
  have hpow := pow_q_sq_eq_self hK
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  -- Step 1: `φ` vanishes on every diagonal element `S(α, 0, 0)` since `gcd(q² - 1, q⁴) = 1`.
  have hdiag : ∀ α : Kˣ,
      φ ⟨diagHom α, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩ = 1 := by
    intro α
    let d : hermitianSubgroup K p n :=
      ⟨diagHom α, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩
    have hd_pow : d ^ ((p ^ n) ^ 2 - 1) = 1 := by
      apply Subtype.ext
      have hpow_d : d.1 ^ ((p ^ n) ^ 2 - 1) = diagHom (α ^ ((p ^ n) ^ 2 - 1)) :=
        (map_pow diagHom α _).symm
      rw [Subgroup.coe_pow, hpow_d]
      have hα_pow : α ^ ((p ^ n) ^ 2 - 1) = 1 := by
        have hcard : Fintype.card Kˣ = (p ^ n) ^ 2 - 1 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
        rw [← hcard]
        exact pow_card_eq_one
      rw [hα_pow, map_one]
      rfl
    have hord1 : orderOf (φ d) ∣ (p ^ n) ^ 2 - 1 :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hd_pow, map_one])
    have hord2 : orderOf (φ d) ∣ (p ^ n) ^ 4 := by
      rw [← natCard_unitriangularSubgroup hK]
      exact orderOf_dvd_natCard (φ d)
    have hcop : Nat.Coprime ((p ^ n) ^ 2 - 1) ((p ^ n) ^ 4) := by
      have hcop1 : Nat.Coprime ((p ^ n) ^ 2 - 1) ((p ^ n) ^ 2) := by
        have hle : 1 ≤ (p ^ n) ^ 2 := Nat.one_le_pow 2 (p ^ n) (by omega)
        have hadd : ((p ^ n) ^ 2 - 1) + 1 = (p ^ n) ^ 2 := Nat.sub_add_cancel hle
        rw [← hadd]
        exact (Nat.coprime_self_add_right (m := (p ^ n) ^ 2 - 1) (n := 1)).mpr
          (Nat.coprime_one_right _)
      simpa [show (p ^ n) ^ 4 = ((p ^ n) ^ 2) ^ 2 by ring] using hcop1.pow_right 2
    have hord_eq : orderOf (φ d) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hord1 hord2
    exact orderOf_eq_one_iff.mp hord_eq
  -- Step 2: `φ` vanishes on every commutator `⁅d, u⁆`, so `φ(H₁)` is abelian.
  obtain ⟨α, hα⟩ := exists_unit_ne_one hK
  have hα_sub : ((α⁻¹ : Kˣ) : K) - 1 ≠ 0 := by
    intro h0
    apply hα
    have : α⁻¹ = 1 := Units.ext (sub_eq_zero.mp h0)
    simpa using congrArg Inv.inv this
  let dα : hermitianSubgroup K p n :=
    ⟨diagHom α, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩
  have hsylow_comm : ∀ g₁ g₂ : hermitianSubgroup K p n,
      g₁ ∈ hermitianSylowSubgroup K p n → g₂ ∈ hermitianSylowSubgroup K p n →
      Commute (φ g₁) (φ g₂) := by
    have htoZ : ∀ g : hermitianSubgroup K p n, g ∈ hermitianSylowSubgroup K p n →
        ∃ z : hermitianSubgroup K p n, z.1 ∈ centerG1Subgroup K p n ∧ φ g = φ z := by
      intro g hg
      have hg' : g.1.alpha = 1 := hg
      let b₀ : K := (((α⁻¹ : Kˣ) : K) - 1)⁻¹ * g.1.beta
      obtain ⟨c₀, hc₀⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := b₀ ^ (p ^ n + 1)) (by
        rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ'])
      let u : hermitianSubgroup K p n :=
        ⟨⟨1, b₀, c₀⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₀⟩
      have hcomm1 : φ ⁅dα, u⁆ = 1 := by
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hdiag α]
        simp
      refine ⟨⁅dα, u⁆⁻¹ * g, ?_, ?_⟩
      · have hdu_a : ⁅dα, u⁆.1.alpha = 1 := by
          change (dα.1 * u.1 * dα.1⁻¹ * u.1⁻¹).alpha = 1; simp [dα, u]
        have hdu_b : ⁅dα, u⁆.1.beta = g.1.beta := by
          change (dα.1 * u.1 * dα.1⁻¹ * u.1⁻¹).beta = g.1.beta
          simp only [mul_beta, inv_beta, inv_alpha, dα, u, diagHom_alpha, diagHom_beta,
            Units.val_one, one_mul, mul_zero, zero_add, inv_one, neg_mul]
          have hsub : ((α⁻¹ : Kˣ) : K) * b₀ - b₀ = g.1.beta := by
            calc ((α⁻¹ : Kˣ) : K) * b₀ - b₀
                = (((α⁻¹ : Kˣ) : K) - 1) * b₀ := by ring
              _ = (((α⁻¹ : Kˣ) : K) - 1) * ((((α⁻¹ : Kˣ) : K) - 1)⁻¹ * g.1.beta) := rfl
              _ = g.1.beta := by rw [← mul_assoc, mul_inv_cancel₀ hα_sub, one_mul]
          linear_combination hsub
        refine ⟨?_, ?_⟩
        · change ⁅dα, u⁆.1.alpha⁻¹ * g.1.alpha = 1; rw [hdu_a, hg', inv_one, one_mul]
        · change (g.1.alpha : K) * (-(⁅dα, u⁆.1.alpha⁻¹ : Kˣ).val * ⁅dα, u⁆.1.beta) + g.1.beta = 0
          rw [hg', hdu_a, hdu_b]; simp
      · rw [map_mul, map_inv, hcomm1, inv_one, one_mul]
    intro g₁ g₂ hg₁ hg₂
    obtain ⟨z₁, hz₁, hφ₁⟩ := htoZ g₁ hg₁
    obtain ⟨z₂, hz₂, hφ₂⟩ := htoZ g₂ hg₂
    rw [hφ₁, hφ₂]
    have hcommz : Commute z₁ z₂ := Subtype.ext <|
      commute_of_mem_centerG1_of_mem_unitriangular hz₁ hz₂.1
    exact hcommz.map φ
  -- Step 3: Since `φ(H₁)` is abelian and `Z₀ ∩ H₁ ⊆ [H₁, H₁]`, `φ` vanishes on `Z₀ ∩ H₁`.
  have hZ_eq_one : ∀ z : hermitianSubgroup K p n, z.1 ∈ centerG1Subgroup K p n → φ z = 1 := by
    intro z hz
    have hz_tr : z.1.gamma ^ (p ^ n) + z.1.gamma = 0 := by
      have hmem := z.2.2.2
      simpa [hz.2, zero_pow hq] using hmem
    have hz' : z.1.gamma ^ (p ^ n) = (-1) ^ 1 * z.1.gamma := by
      simp only [pow_one, neg_one_mul]
      exact eq_neg_of_add_eq_zero_left hz_tr
    obtain ⟨b, hb⟩ := TauCeti.FiniteField.exists_add_neg_one_pow_mul_pow_eq hK 1 hz'
    obtain ⟨c₁, hc₁⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := (1 : K) ^ (p ^ n + 1))
      (by simp)
    obtain ⟨c₂, hc₂⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := b ^ (p ^ n + 1)) (by
      rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ'])
    let g₁ : hermitianSubgroup K p n :=
      ⟨⟨1, 1, c₁⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₁⟩
    let g₂ : hermitianSubgroup K p n :=
      ⟨⟨1, b, c₂⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₂⟩
    have hz_comm : z = ⁅g₂, g₁⁆ := by
      apply Subtype.ext
      rw [commutator_sylow_elems g₂ g₁ rfl rfl]
      apply HermitianExtGroup.ext
      · exact hz.1
      · exact hz.2
      · simp only [g₁, g₂, one_pow, mul_one, one_mul]
        linear_combination -hb
    rw [hz_comm, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hc := hsylow_comm g₂ g₁ rfl rfl
    rw [hc.eq]
    simp
  -- Step 4: Every `g ∈ H(P_∞)` splits as `d * h` with `h ∈ H₁`, so `φ g = 1`.
  refine MonoidHom.ext fun g ↦ ?_
  let d : hermitianSubgroup K p n :=
    ⟨diagHom g.1.alpha, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩
  have hdu_sylow : (d⁻¹ * g).1.alpha = 1 := by
    change (d.1⁻¹ * g.1).alpha = 1
    simp [d]
  let h := d⁻¹ * g
  let b₀ : K := (((α⁻¹ : Kˣ) : K) - 1)⁻¹ * h.1.beta
  obtain ⟨c₀, hc₀⟩ := TauCeti.FiniteField.exists_pow_add_self_eq hK (c := b₀ ^ (p ^ n + 1)) (by
    rw [← pow_mul, add_mul, one_mul, pow_add, ← sq, hpow, ← pow_succ'])
  let u : hermitianSubgroup K p n :=
    ⟨⟨1, b₀, c₀⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr hc₀⟩
  have hcomm1 : φ ⁅dα, u⁆ = 1 := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hdiag α]
    simp
  have hz_mem : (⁅dα, u⁆⁻¹ * h).1 ∈ centerG1Subgroup K p n := by
    have hdu_a : ⁅dα, u⁆.1.alpha = 1 := by
      change (dα.1 * u.1 * dα.1⁻¹ * u.1⁻¹).alpha = 1; simp [dα, u]
    have hdu_b : ⁅dα, u⁆.1.beta = h.1.beta := by
      change (dα.1 * u.1 * dα.1⁻¹ * u.1⁻¹).beta = h.1.beta
      simp only [mul_beta, inv_beta, inv_alpha, dα, u, diagHom_alpha, diagHom_beta,
        Units.val_one, one_mul, mul_zero, zero_add, inv_one, neg_mul]
      have hsub : ((α⁻¹ : Kˣ) : K) * b₀ - b₀ = h.1.beta := by
        calc ((α⁻¹ : Kˣ) : K) * b₀ - b₀
            = (((α⁻¹ : Kˣ) : K) - 1) * b₀ := by ring
          _ = (((α⁻¹ : Kˣ) : K) - 1) * ((((α⁻¹ : Kˣ) : K) - 1)⁻¹ * h.1.beta) := rfl
          _ = h.1.beta := by rw [← mul_assoc, mul_inv_cancel₀ hα_sub, one_mul]
      linear_combination hsub
    refine ⟨?_, ?_⟩
    · change ⁅dα, u⁆.1.alpha⁻¹ * h.1.alpha = 1; rw [hdu_a, hdu_sylow, inv_one, one_mul]
    · change (h.1.alpha : K) * (-(⁅dα, u⁆.1.alpha⁻¹ : Kˣ).val * ⁅dα, u⁆.1.beta) + h.1.beta = 0
      rw [hdu_sylow, hdu_a, hdu_b]; simp
  have hφh : φ h = 1 := by
    have h1 := hZ_eq_one (⁅dα, u⁆⁻¹ * h) hz_mem
    rwa [map_mul, map_inv, hcomm1, inv_one, one_mul] at h1
  have hsplit : g = d * h := by simp [h]
  rw [hsplit, map_mul, hdiag g.1.alpha, hφh, mul_one]
  rfl

/-- Concrete disproof for Step 6 of `arXiv:2504.15391` (line 123): in odd characteristic over
`K = 𝔽_{q²}`, the map `f₁(S(α, β, γ)) = S(1, β, β^{q+1}/2)` is not a group homomorphism on
`H(P_∞)` (and hence not on `HermitianExtGroup K p n`). -/
theorem not_mul_map_f1 [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    let f₁ : HermitianExtGroup K p n → HermitianExtGroup K p n :=
      fun g ↦ ⟨1, g.beta, g.beta ^ (p ^ n + 1) / 2⟩
    ∃ g₁ g₂ : hermitianSubgroup K p n, f₁ (g₁.1 * g₂.1) ≠ f₁ g₁.1 * f₁ g₂.1 := by
  classical
  intro f₁
  obtain ⟨α, hα⟩ := exists_unit_ne_one hK
  have h2q : (2 : K) ^ p ^ n = 2 := by
    have h1 : (1 + 1 : K) ^ p ^ n = 1 ^ p ^ n + 1 ^ p ^ n := add_pow_expChar_pow 1 1 p n
    simpa [one_add_one_eq_two] using h1
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  let g₁ : hermitianSubgroup K p n :=
    ⟨⟨1, 1, (2 : K)⁻¹⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr <| by
      rw [inv_pow, h2q, one_pow]
      field_simp [h2]
      norm_num⟩
  let g₂ : hermitianSubgroup K p n :=
    ⟨⟨α, 0, 0⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩
  refine ⟨g₁, g₂, fun heq ↦ ?_⟩
  have hb := congrArg HermitianExtGroup.beta heq
  simp only [f₁, g₁, g₂, mul_beta, Units.val_one, mul_one, add_zero] at hb
  exact hα (Units.ext hb)

/-- Concrete disproof for Step 8 of `arXiv:2504.15391` (line 129): over `K = 𝔽_{q²}`, the map
`f₂(S(α, β, γ)) = S(1, 0, β)` is not a group homomorphism on `H(P_∞)` (and hence not on
`HermitianExtGroup K p n`). -/
theorem not_mul_map_f2 [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    let f₂ : HermitianExtGroup K p n → HermitianExtGroup K p n :=
      fun g ↦ ⟨1, 0, g.beta⟩
    ∃ g₁ g₂ : hermitianSubgroup K p n, f₂ (g₁.1 * g₂.1) ≠ f₂ g₁.1 * f₂ g₂.1 := by
  classical
  intro f₂
  obtain ⟨α, hα⟩ := exists_unit_ne_one hK
  have h2q : (2 : K) ^ p ^ n = 2 := by
    have h1 : (1 + 1 : K) ^ p ^ n = 1 ^ p ^ n + 1 ^ p ^ n := add_pow_expChar_pow 1 1 p n
    simpa [one_add_one_eq_two] using h1
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  let g₁ : hermitianSubgroup K p n :=
    ⟨⟨1, 1, (2 : K)⁻¹⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr <| by
      rw [inv_pow, h2q, one_pow]
      field_simp [h2]
      norm_num⟩
  let g₂ : hermitianSubgroup K p n :=
    ⟨⟨α, 0, 0⟩, (mem_hermitianSubgroup_iff_of_natCard hK).mpr (by simp [zero_pow hq])⟩
  refine ⟨g₁, g₂, fun heq ↦ ?_⟩
  have hc := congrArg HermitianExtGroup.gamma heq
  simp only [f₂, g₁, g₂, mul_gamma, mul_beta, Units.val_one, one_pow, one_mul, mul_one,
    mul_zero, add_zero] at hc
  exact hα (Units.ext hc)

end CommutatorAndNoHom

end HermitianExtGroup

end Papers.arxiv_2504_15391
