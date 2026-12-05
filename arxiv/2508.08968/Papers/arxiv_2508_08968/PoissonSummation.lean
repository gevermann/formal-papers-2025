module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Papers.arxiv_2508_08968.FourierTools

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection

/-!
# Higher Order Poisson Summation Formula and Lattice Duality

This module formalizes Section 5 ("Higher Order Poisson Summation Formula and Corner
Convolutions", up to the affine higher-order Poisson summation formula) of Martin Niepel's
paper *Parseval-type identities for Gowers uniformity norms in finite abelian groups*
(`arXiv:2508.08968v1`).

## Main declarations

* `signConj`, `signInt`, `signDualMap`, `signedDualSubgroup`, `dualSubgroup`,
  `mem_dualSubgroup_iff_signDualMap_mem_signedDualSubgroup`,
  `card_mul_card_signedDualSubgroup`: signed conjugation, dual subgroup with respect to a
  signature `sign : B → Bool`, and cardinality duality.
* `deltaVec`, `latticeSubgroup`, `signedZInner`, `signedOrthoLattice`,
  `HasUnitSmithNormalForm`, `hasUnitSmithNormalForm_iff_isComplemented`,
  `signedDualSubgroup_latticeSubgroup`: integer lattice duality for lattices with trivial
  (unit) Smith normal form.
* `higher_order_poisson_summation`, `higher_order_poisson_lattice`,
  `higher_order_poisson_affine`: the higher-order Poisson summation formula, its lattice
  specialization, and its affine (translated) version.
* `gowersU2Lattice`, `hasUnitSmithNormalForm_gowersU2Lattice`,
  `gowersU2_poisson_zmod3`: non-vacuity benchmark witness on the Gowers $U^2$ parallelogram
  lattice in $\mathbb{Z}^{\mathrm{Fin}\,4}$ over $\mathbb{Z}/3\mathbb{Z}$.

## Source correspondence

* Section 5 (`main.tex` lines 724–738): signature map, `signedDualSubgroup`, `dualSubgroup`,
  and `mem_dualSubgroup_iff_signDualMap_mem_signedDualSubgroup`.
* Section 5 (`main.tex` lines 741–771, Proposition 5.1): `deltaVec`, `latticeSubgroup`,
  `signedZInner`, `signedOrthoLattice`, `HasUnitSmithNormalForm`, and
  `signedDualSubgroup_latticeSubgroup`.
* Section 5 (`main.tex` lines 795–831, Theorem 5.2 & Corollary 5.3):
  `higher_order_poisson_summation` and `higher_order_poisson_lattice`.
* Section 5 (`main.tex` lines 842–857, Proposition 5.5): `higher_order_poisson_affine`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### Signed Conjugation and Signature Dual Subgroups -/

section SignedDuality

variable {G B : Type*}

/-- Signed complex conjugation $\mathcal{C}^b(z)$: `z` when `b = false`, `conj z` when
`b = true`. -/
def signConj (b : Bool) (z : ℂ) : ℂ := if b then starRingEnd ℂ z else z
theorem signConj_def (b : Bool) (z : ℂ) :
    signConj b z = if b then starRingEnd ℂ z else z := by rfl
@[grind =] theorem signConj_apply (b : Bool) (z : ℂ) :
    signConj b z = if b then starRingEnd ℂ z else z := by rfl
@[simp] theorem signConj_false (z : ℂ) : signConj false z = z := by rfl
@[simp] theorem signConj_true (z : ℂ) : signConj true z = starRingEnd ℂ z := by rfl
@[simp] theorem signConj_signConj (b : Bool) (z : ℂ) : signConj b (signConj b z) = z := by
  cases b <;> simp
@[simp] theorem signConj_one (b : Bool) : signConj b 1 = 1 := by cases b <;> simp
theorem signConj_mul (b : Bool) (z w : ℂ) :
    signConj b (z * w) = signConj b z * signConj b w := by cases b <;> simp [map_mul]
theorem signConj_prod {ι : Type*} (b : Bool) (s : Finset ι) (f : ι → ℂ) :
    signConj b (∏ i ∈ s, f i) = ∏ i ∈ s, signConj b (f i) := by cases b <;> simp [map_prod]

/-- Integer sign $(-1)^b$: `1` when `b = false`, `-1` when `b = true`. -/
def signInt (b : Bool) : ℤ := if b then -1 else 1
theorem signInt_def (b : Bool) : signInt b = if b then -1 else 1 := by rfl
@[grind =] theorem signInt_apply (b : Bool) : signInt b = if b then -1 else 1 := by rfl
@[simp] theorem signInt_false : signInt false = 1 := by rfl
@[simp] theorem signInt_true : signInt true = -1 := by rfl
@[simp] theorem signInt_mul_self (b : Bool) : signInt b * signInt b = 1 := by cases b <;> norm_num
theorem isUnit_signInt (b : Bool) : IsUnit (signInt b) := by cases b <;> simp

section GroupProps

variable [AddCommGroup G]

/-- Signed conjugation on character values agrees with the `signInt b` action on the character. -/
theorem signConj_char_apply [Finite G] (b : Bool) (χ : AddChar G ℂ) (x : G) :
    signConj b (χ x) = (signInt b • χ) x := by
  cases b
  · simp
  · rw [signConj_true, signInt_true, neg_one_zsmul, AddChar.neg_apply,
      AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

/-- Signed conjugation on character values agrees with acting by `signInt b` on the argument. -/
theorem signConj_char_apply' [Finite G] (b : Bool) (χ : AddChar G ℂ) (x : G) :
    signConj b (χ x) = χ (signInt b • x) := by
  cases b
  · simp
  · rw [signConj_true, signInt_true, neg_one_zsmul, AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj]

/-- Signed conjugation commutes with `signInt b • ·` on characters. -/
theorem signConj_signInt_smul_char [Finite G] (b : Bool) (χ : AddChar G ℂ) (x : G) :
    signConj b ((signInt b • χ) x) = χ x := by
  rw [← signConj_char_apply, signConj_signConj]

/-- Signature involution on $(\widehat{G})^B$. -/
def signDualMap (sign : B → Bool) : (B → AddChar G ℂ) ≃+ (B → AddChar G ℂ) where
  toFun χ j := signInt (sign j) • χ j
  invFun χ j := signInt (sign j) • χ j
  left_inv χ := by
    ext j x
    change (signInt (sign j) • (signInt (sign j) • χ j)) x = χ j x
    rw [← mul_zsmul, signInt_mul_self, one_zsmul]
  right_inv χ := by
    ext j x
    change (signInt (sign j) • (signInt (sign j) • χ j)) x = χ j x
    rw [← mul_zsmul, signInt_mul_self, one_zsmul]
  map_add' χ ψ := by
    ext j x
    change (signInt (sign j) • (χ j + ψ j)) x = (signInt (sign j) • χ j + signInt (sign j) • ψ j) x
    simp only [AddChar.zsmul_apply, AddChar.add_apply, mul_zpow]

@[simp, grind =] theorem signDualMap_apply (sign : B → Bool) (χ : B → AddChar G ℂ) (j : B) :
    signDualMap sign χ j = signInt (sign j) • χ j := by rfl

@[simp] theorem signDualMap_symm (sign : B → Bool) :
    (signDualMap (G := G) sign).symm = signDualMap sign := by rfl

section FiniteIndex

variable [Fintype B]

/-- Dual subgroup $H^{\perp_{\mathrm{sign}}} \le (\widehat{G})^B$ of $H \le G^B$. -/
def signedDualSubgroup (sign : B → Bool) (H : AddSubgroup (B → G)) :
    AddSubgroup (B → AddChar G ℂ) where
  carrier := {χ : B → AddChar G ℂ | ∀ x ∈ H, ∏ j : B, signConj (sign j) (χ j (x j)) = 1}
  zero_mem' x _ := by simp
  add_mem' {χ ψ} hχ hψ x hx := by
    have heq :
        ∏ j : B, signConj (sign j) ((χ + ψ) j (x j)) =
          (∏ j : B, signConj (sign j) (χ j (x j))) *
            (∏ j : B, signConj (sign j) (ψ j (x j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Pi.add_apply, AddChar.add_apply, signConj_mul]
    rw [heq, hχ x hx, hψ x hx, mul_one]
  neg_mem' {χ} hχ x hx := by
    have heq : ∏ j : B, signConj (sign j) ((-χ) j (x j)) =
        ∏ j : B, signConj (sign j) (χ j ((-x) j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Pi.neg_apply, Pi.neg_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv]
    rw [heq]
    exact hχ (-x) (H.neg_mem hx)

theorem signedDualSubgroup_def (sign : B → Bool) (H : AddSubgroup (B → G)) :
    (signedDualSubgroup sign H : Set (B → AddChar G ℂ)) =
      {χ : B → AddChar G ℂ | ∀ x ∈ H, ∏ j : B, signConj (sign j) (χ j (x j)) = 1} := by rfl

@[simp, grind =] theorem mem_signedDualSubgroup_iff (sign : B → Bool) (H : AddSubgroup (B → G))
    (χ : B → AddChar G ℂ) :
    χ ∈ signedDualSubgroup sign H ↔
      ∀ x ∈ H, ∏ j : B, signConj (sign j) (χ j (x j)) = 1 := by rfl

/-- Standard dual subgroup $H^\perp \le (\widehat{G})^B$. -/
def dualSubgroup (H : AddSubgroup (B → G)) : AddSubgroup (B → AddChar G ℂ) :=
  signedDualSubgroup (fun _ ↦ false) H

theorem dualSubgroup_def (H : AddSubgroup (B → G)) :
    (dualSubgroup H : Set (B → AddChar G ℂ)) =
      {χ : B → AddChar G ℂ | ∀ x ∈ H, ∏ j : B, χ j (x j) = 1} := by rfl

@[simp, grind =] theorem mem_dualSubgroup_iff (H : AddSubgroup (B → G))
    (χ : B → AddChar G ℂ) :
    χ ∈ dualSubgroup H ↔ ∀ x ∈ H, ∏ j : B, χ j (x j) = 1 := by rfl

/-- Compatibility between `dualSubgroup` and `signedDualSubgroup` under `signDualMap`. -/
theorem mem_dualSubgroup_iff_signDualMap_mem_signedDualSubgroup [Finite G]
    (sign : B → Bool) (H : AddSubgroup (B → G)) (χ : B → AddChar G ℂ) :
    χ ∈ dualSubgroup H ↔ signDualMap sign χ ∈ signedDualSubgroup sign H := by
  simp only [mem_dualSubgroup_iff, mem_signedDualSubgroup_iff, signDualMap_apply]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have heq : ∏ j : B, signConj (sign j) ((signInt (sign j) • χ j) (x j)) =
        ∏ j : B, χ j (x j) :=
      Finset.prod_congr rfl fun j _ ↦ signConj_signInt_smul_char (sign j) (χ j) (x j)
    rw [heq]; exact h x hx
  · have heq : ∏ j : B, χ j (x j) =
        ∏ j : B, signConj (sign j) ((signInt (sign j) • χ j) (x j)) :=
      Finset.prod_congr rfl fun j _ ↦ (signConj_signInt_smul_char (sign j) (χ j) (x j)).symm
    rw [heq]; exact h x hx

/-- `signedDualSubgroup sign H` is the image of `dualSubgroup H` under `signDualMap sign`. -/
theorem map_signDualMap_dualSubgroup [Finite G] (sign : B → Bool) (H : AddSubgroup (B → G)) :
    (dualSubgroup H).map (signDualMap sign).toAddMonoidHom = signedDualSubgroup sign H := by
  ext χ
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact (mem_dualSubgroup_iff_signDualMap_mem_signedDualSubgroup sign H ψ).mp hψ
  · intro hχ
    have hinv : signDualMap sign (signDualMap sign χ) = χ :=
      (signDualMap sign).apply_symm_apply χ
    have hmem : signDualMap sign χ ∈ dualSubgroup H := by
      rw [mem_dualSubgroup_iff_signDualMap_mem_signedDualSubgroup, hinv]
      exact hχ
    exact ⟨signDualMap sign χ, hmem, hinv⟩

/-- Canonical product equivalence `(B → AddChar G ℂ) ≃+ AddChar (B → G) ℂ`. -/
def piAddCharEquiv [DecidableEq B] : (B → AddChar G ℂ) ≃+ AddChar (B → G) ℂ where
  toFun χ :=
    { toFun := fun x ↦ ∏ j : B, χ j (x j)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by
        simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
  invFun ψ j := ψ.compAddMonoidHom (AddMonoidHom.single (fun _ ↦ G) j)
  left_inv χ := by
    ext j x
    change ∏ k : B, χ k (Pi.single (M := fun _ ↦ G) j x k) = χ j x
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  right_inv ψ := by
    ext x
    change ∏ j : B, ψ (Pi.single (M := fun _ ↦ G) j (x j)) = ψ x
    have hx : x = ∑ j : B, Pi.single j (x j) := (Finset.univ_sum_single x).symm
    have hsum :
        ψ (∑ j : B, Pi.single j (x j)) = ∏ j : B, ψ (Pi.single j (x j)) := by
      induction (Finset.univ : Finset B) using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]
    conv_rhs => rw [hx, hsum]
  map_add' χ₁ χ₂ := by
    ext x
    change ∏ j : B, (χ₁ j + χ₂ j) (x j) =
      (∏ j : B, χ₁ j (x j)) * (∏ j : B, χ₂ j (x j))
    simp [Finset.prod_mul_distrib]

@[simp, grind =] theorem piAddCharEquiv_apply [DecidableEq B]
    (χ : B → AddChar G ℂ) (x : B → G) :
    piAddCharEquiv χ x = ∏ j : B, χ j (x j) := by rfl

/-- `piAddCharEquiv` maps `dualSubgroup H` onto `H.orthogonalAnnihilator`. -/
theorem map_piAddCharEquiv_dualSubgroup [DecidableEq B] (H : AddSubgroup (B → G)) :
    (dualSubgroup H).map (piAddCharEquiv (G := G) (B := B)).toAddMonoidHom =
      H.orthogonalAnnihilator := by
  ext ψ
  simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom,
    AddSubgroup.mem_orthogonalAnnihilator_iff]
  constructor
  · rintro ⟨χ, hχ, rfl⟩ x hx
    rw [piAddCharEquiv_apply]
    exact hχ x hx
  · intro hψ
    refine ⟨piAddCharEquiv.symm ψ, ?_, piAddCharEquiv.apply_symm_apply ψ⟩
    rw [mem_dualSubgroup_iff]
    intro x hx
    simpa [← piAddCharEquiv_apply] using hψ x hx

/-- Lagrange cardinality duality: $|H| \cdot |H^{\perp_{\mathrm{sign}}}| = |G|^{|B|}$. -/
theorem card_mul_card_signedDualSubgroup [Fintype G]
    (sign : B → Bool) (H : AddSubgroup (B → G)) :
    Nat.card H * Nat.card (signedDualSubgroup sign H) = (Fintype.card G) ^ (Fintype.card B) := by
  classical
  have h1 : Nat.card (signedDualSubgroup sign H) = Nat.card (dualSubgroup H) := by
    rw [← map_signDualMap_dualSubgroup sign H]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _ (signDualMap sign).injective).toEquiv.symm
  have h2 : Nat.card (dualSubgroup H) = Nat.card H.orthogonalAnnihilator := by
    rw [← map_piAddCharEquiv_dualSubgroup H]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _ piAddCharEquiv.injective).toEquiv
  rw [h1, h2, H.card_mul_card_orthogonalAnnihilator, Fintype.card_fun]

end FiniteIndex

end GroupProps

end SignedDuality

/-! ### Integer Lattices, Trivial Smith Normal Form, and Proposition 5.1 -/

section LatticeDuality

variable {B : Type*} [Fintype B]

/-- The additive homomorphism $\delta_v : G^B \to+ G$ attached to $v \in \mathbb{Z}^B$. -/
def deltaVec {G : Type*} [AddCommGroup G] (v : B → ℤ) : (B → G) →+ G where
  toFun x := ∑ j : B, v j • x j
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

theorem deltaVec_def {G : Type*} [AddCommGroup G] (v : B → ℤ) :
    (deltaVec v : (B → G) → G) = fun x ↦ ∑ j : B, v j • x j := by rfl

@[simp, grind =] theorem deltaVec_apply {G : Type*} [AddCommGroup G]
    (v : B → ℤ) (x : B → G) :
    deltaVec v x = ∑ j : B, v j • x j := by rfl

theorem deltaVec_add_vec {G : Type*} [AddCommGroup G] (v w : B → ℤ) (x : B → G) :
    deltaVec (v + w) x = deltaVec v x + deltaVec w x := by
  simp [add_zsmul, Finset.sum_add_distrib]

theorem deltaVec_smul_vec {G : Type*} [AddCommGroup G] (c : ℤ) (v : B → ℤ) (x : B → G) :
    deltaVec (c • v) x = c • deltaVec v x := by
  simp [mul_zsmul, Finset.smul_sum]

/-- Subgroup $\mathcal{P}^\Lambda(G) = \bigcap_{v \in \Lambda} \ker \delta_v \le G^B$. -/
def latticeSubgroup (Λ : Submodule ℤ (B → ℤ)) (G : Type*) [AddCommGroup G] :
    AddSubgroup (B → G) :=
  ⨅ v ∈ Λ, (deltaVec v).ker

theorem latticeSubgroup_def (Λ : Submodule ℤ (B → ℤ)) (G : Type*) [AddCommGroup G] :
    (latticeSubgroup Λ G : Set (B → G)) = {x : B → G | ∀ v ∈ Λ, deltaVec v x = 0} := by
  ext x; simp [latticeSubgroup]

@[simp, grind =] theorem mem_latticeSubgroup_iff {Λ : Submodule ℤ (B → ℤ)}
    {G : Type*} [AddCommGroup G] (x : B → G) :
    x ∈ latticeSubgroup Λ G ↔ ∀ v ∈ Λ, deltaVec v x = 0 := by
  simp [latticeSubgroup]

/-- Signed integer inner product $\langle v, w \rangle_{\mathrm{sign}}$ on $\mathbb{Z}^B$. -/
def signedZInner (sign : B → Bool) (v w : B → ℤ) : ℤ :=
  ∑ j : B, signInt (sign j) * v j * w j

theorem signedZInner_def (sign : B → Bool) (v w : B → ℤ) :
    signedZInner sign v w = ∑ j : B, signInt (sign j) * v j * w j := by rfl

@[simp, grind =] theorem signedZInner_apply (sign : B → Bool) (v w : B → ℤ) :
    signedZInner sign v w = ∑ j : B, signInt (sign j) * v j * w j := by rfl

theorem signedZInner_add_left (sign : B → Bool) (v₁ v₂ w : B → ℤ) :
    signedZInner sign (v₁ + v₂) w = signedZInner sign v₁ w + signedZInner sign v₂ w := by
  simp only [signedZInner_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem signedZInner_smul_left (sign : B → Bool) (c : ℤ) (v w : B → ℤ) :
    signedZInner sign (c • v) w = c * signedZInner sign v w := by
  simp only [signedZInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem signedZInner_comm (sign : B → Bool) (v w : B → ℤ) :
    signedZInner sign v w = signedZInner sign w v := by
  simp only [signedZInner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Orthogonal complement lattice $\Lambda^{\perp_{\mathrm{sign}}} \le \mathbb{Z}^B$. -/
def signedOrthoLattice (sign : B → Bool) (Λ : Submodule ℤ (B → ℤ)) :
    Submodule ℤ (B → ℤ) where
  carrier := {w : B → ℤ | ∀ v ∈ Λ, signedZInner sign v w = 0}
  zero_mem' v _ := by simp [signedZInner_apply]
  add_mem' {w₁ w₂} hw₁ hw₂ v hv := by
    have h1 : signedZInner sign v w₁ = 0 := hw₁ v hv
    have h2 : signedZInner sign v w₂ = 0 := hw₂ v hv
    rw [signedZInner_comm, signedZInner_add_left, signedZInner_comm sign w₁ v,
      signedZInner_comm sign w₂ v, h1, h2, add_zero]
  smul_mem' c {w} hw v hv := by
    have h1 : signedZInner sign v w = 0 := hw v hv
    rw [signedZInner_comm, signedZInner_smul_left, signedZInner_comm sign w v, h1, mul_zero]

theorem signedOrthoLattice_def (sign : B → Bool) (Λ : Submodule ℤ (B → ℤ)) :
    (signedOrthoLattice sign Λ : Set (B → ℤ)) =
      {w : B → ℤ | ∀ v ∈ Λ, signedZInner sign v w = 0} := by rfl

@[simp, grind =] theorem mem_signedOrthoLattice_iff (sign : B → Bool)
    (Λ : Submodule ℤ (B → ℤ)) (w : B → ℤ) :
    w ∈ signedOrthoLattice sign Λ ↔ ∀ v ∈ Λ, signedZInner sign v w = 0 := by rfl

/-- A lattice $\Lambda \le \mathbb{Z}^B$ has **trivial (unit) Smith normal form** if it admits a
`Module.Basis.SmithNormalForm Λ B n` whose diagonal entries `s.a i` are all units in `ℤ`. -/
def HasUnitSmithNormalForm (Λ : Submodule ℤ (B → ℤ)) : Prop :=
  ∃ (n : ℕ) (s : Module.Basis.SmithNormalForm Λ B n), ∀ i : Fin n, IsUnit (s.a i)

omit [Fintype B] in
theorem hasUnitSmithNormalForm_def (Λ : Submodule ℤ (B → ℤ)) :
    HasUnitSmithNormalForm Λ ↔
      ∃ (n : ℕ) (s : Module.Basis.SmithNormalForm Λ B n), ∀ i : Fin n, IsUnit (s.a i) := by rfl

omit [Fintype B] in
private theorem bM_mem_of_unitSNF {Λ : Submodule ℤ (B → ℤ)} {n : ℕ}
    (s : Module.Basis.SmithNormalForm Λ B n) (ha : ∀ i : Fin n, IsUnit (s.a i))
    (i : Fin n) : s.bM (s.f i) ∈ Λ := by
  obtain ⟨u, hu⟩ := ha i
  have hmem : (u⁻¹ : ℤˣ) • (s.bN i : B → ℤ) ∈ Λ := Submodule.smul_mem Λ _ (s.bN i).2
  have heq : (u⁻¹ : ℤˣ) • (s.bN i : B → ℤ) = s.bM (s.f i) := by
    rw [s.snf i, Units.smul_def, ← hu, smul_smul]
    change ((u⁻¹ : ℤˣ) * (u : ℤˣ) : ℤ) • s.bM (s.f i) = s.bM (s.f i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rwa [← heq]

omit [Fintype B] in
private theorem eq_span_of_unitSNF {Λ : Submodule ℤ (B → ℤ)} {n : ℕ}
    (s : Module.Basis.SmithNormalForm Λ B n) (ha : ∀ i : Fin n, IsUnit (s.a i)) :
    Λ = Submodule.span ℤ (Set.range (fun i : Fin n ↦ s.bM (s.f i))) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨c, hc⟩ := s.bN.mem_submodule_iff.mp hv
    have hv_sum : (v : B → ℤ) = ∑ i : Fin n, c i • (s.bN i : B → ℤ) := by
      have hc' : (⟨v, hv⟩ : Λ) = ∑ i : Fin n, c i • s.bN i := by
        have hc_sub : (⟨v, hv⟩ : Λ) = c.sum (fun i x ↦ x • s.bN i) := by
          apply Subtype.ext
          change v = ((c.sum fun i x ↦ x • s.bN i : Λ) : B → ℤ)
          rw [hc]
          simp [Finsupp.sum]
        rw [hc_sub]
        exact Finsupp.sum_fintype c (fun i x ↦ x • s.bN i) (fun _ ↦ zero_smul _ _)
      calc (v : B → ℤ) = ((⟨v, hv⟩ : Λ) : B → ℤ) := rfl
        _ = ((∑ i : Fin n, c i • s.bN i : Λ) : B → ℤ) := congrArg Subtype.val hc'
        _ = ∑ i : Fin n, c i • (s.bN i : B → ℤ) := by simp
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [s.snf i, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact bM_mem_of_unitSNF s ha i

omit [Fintype B] in
/-- A lattice `Λ : Submodule ℤ (B → ℤ)` has unit Smith normal form if and only if it is
complemented as a `ℤ`-submodule of `B → ℤ`. -/
theorem hasUnitSmithNormalForm_iff_isComplemented [Finite B] (Λ : Submodule ℤ (B → ℤ)) :
    HasUnitSmithNormalForm Λ ↔ IsComplemented Λ := by
  classical
  cases nonempty_fintype B
  constructor
  · rintro ⟨n, s, ha⟩
    let C : Submodule ℤ (B → ℤ) :=
      Submodule.span ℤ (Set.range (fun j : {j : B // j ∉ Set.range s.f} ↦ s.bM j.1))
    refine ⟨C, ?_⟩
    have hΛ : Λ = Submodule.span ℤ (Set.range (fun i : Fin n ↦ s.bM (s.f i))) :=
      eq_span_of_unitSNF s ha
    rw [isCompl_iff, codisjoint_iff, disjoint_iff, hΛ]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨hvΛ, hvC⟩ := Submodule.mem_inf.mp hv
      have hi1 : ∀ j : B, j ∉ Set.range s.f → s.bM.repr v j = 0 := by
        intro j hj
        rw [Submodule.mem_span_range_iff_exists_fun] at hvΛ
        rcases hvΛ with ⟨c, rfl⟩
        rw [map_sum]
        change (∑ i : Fin n, s.bM.repr (c i • s.bM (s.f i))) j = 0
        have heval : ∀ S : Finset (Fin n),
            (∑ i ∈ S, s.bM.repr (c i • s.bM (s.f i))) j =
              ∑ i ∈ S, (s.bM.repr (c i • s.bM (s.f i))) j := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i S hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply,
              Finset.sum_insert hi, ih]
        rw [heval Finset.univ]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : s.f i ≠ j := fun h ↦ hj ⟨i, h⟩
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right hne, smul_zero]
      have hi2 : ∀ i : Fin n, s.bM.repr v (s.f i) = 0 := by
        intro i
        rw [Submodule.mem_span_range_iff_exists_fun] at hvC
        rcases hvC with ⟨c, rfl⟩
        rw [map_sum]
        change (∑ k : {j : B // j ∉ Set.range s.f}, s.bM.repr (c k • s.bM k.1)) (s.f i) = 0
        have heval : ∀ S : Finset {j : B // j ∉ Set.range s.f},
            (∑ k ∈ S, s.bM.repr (c k • s.bM k.1)) (s.f i) =
              ∑ k ∈ S, (s.bM.repr (c k • s.bM k.1)) (s.f i) := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert k S hk ih => rw [Finset.sum_insert hk, Finsupp.add_apply,
              Finset.sum_insert hk, ih]
        rw [heval Finset.univ]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : k.1 ≠ s.f i := fun h ↦ k.2 ⟨i, h.symm⟩
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right hne, smul_zero]
      rw [← s.bM.sum_repr v]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ Set.range s.f
      · rcases hj with ⟨i, rfl⟩; rw [hi2 i, zero_smul]
      · rw [hi1 j hj, zero_smul]
    · rw [eq_top_iff]
      intro v _
      rw [← s.bM.sum_repr v]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : j ∈ Set.range s.f
      · rcases hj with ⟨i, rfl⟩
        exact Submodule.mem_sup_left
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · exact Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩))
  · rintro ⟨C, hC⟩
    let eqv := (Submodule.prodEquivOfIsCompl Λ C hC).symm
    have htop_fg : Module.Finite ℤ (B → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ B)
    have hΛ_fg : Module.Finite ℤ Λ :=
      Module.Finite.of_surjective (LinearMap.fst ℤ Λ C ∘ₗ eqv.toLinearMap) (fun x ↦ by
        refine ⟨Submodule.prodEquivOfIsCompl Λ C hC (x, 0), ?_⟩
        change (eqv (Submodule.prodEquivOfIsCompl Λ C hC (x, 0))).1 = x
        rw [LinearEquiv.symm_apply_apply])
    have hC_fg : Module.Finite ℤ C :=
      Module.Finite.of_surjective (LinearMap.snd ℤ Λ C ∘ₗ eqv.toLinearMap) (fun y ↦ by
        refine ⟨Submodule.prodEquivOfIsCompl Λ C hC (0, y), ?_⟩
        change (eqv (Submodule.prodEquivOfIsCompl Λ C hC (0, y))).2 = y
        rw [LinearEquiv.symm_apply_apply])
    obtain ⟨n, bΛ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Λ)
    obtain ⟨m, bC⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := C)
    let bSum : Module.Basis (Fin n ⊕ Fin m) ℤ (B → ℤ) :=
      (bΛ.prod bC).map (Submodule.prodEquivOfIsCompl Λ C hC)
    let eIdx : Fin n ⊕ Fin m ≃ B := bSum.indexEquiv (Pi.basisFun ℤ B)
    let bM : Module.Basis B ℤ (B → ℤ) := bSum.reindex eIdx
    refine ⟨n, ⟨bM, bΛ, ⟨fun i ↦ eIdx (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (eIdx.injective h)⟩,
      fun _ ↦ 1, fun i ↦ ?_⟩, fun _ ↦ isUnit_one⟩
    rw [one_smul]
    change (bΛ i : B → ℤ) = bSum.reindex eIdx (eIdx (Sum.inl i))
    rw [Module.Basis.reindex_apply, eIdx.symm_apply_apply]
    simp [bSum, Submodule.coe_prodEquivOfIsCompl']

/-- Dual basis of `b : Module.Basis B ℤ (B → ℤ)` with respect to the standard dot product. -/
private noncomputable def dualVecBasis (b : Module.Basis B ℤ (B → ℤ)) :
    Module.Basis B ℤ (B → ℤ) := by
  classical
  let M : Matrix B B ℤ := b.toMatrix (Pi.basisFun ℤ B)
  let N : Matrix B B ℤ := (Pi.basisFun ℤ B).toMatrix b
  have hMN : M * N = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hNM : N * M = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hN : ∀ k j : B, N k j = b j k := fun k j ↦
    Module.Basis.toMatrix_apply (Pi.basisFun ℤ B) b k j
  let φ : (B → ℤ) ≃ₗ[ℤ] (B →₀ ℤ) :=
    { toFun := fun w ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ k : B, b j k * w k)
      invFun := fun f k ↦ ∑ i : B, f i * M i k
      map_add' := fun w₁ w₂ ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.coe_equivFunOnFinite_symm,
          Finsupp.coe_smul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      left_inv := fun w ↦ by
        ext k
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        have hsum1 :
            ∑ j : B, (∑ l : B, b j l * w l) * M j k =
              ∑ l : B, (∑ j : B, N l j * M j k) * w l := by
          trans ∑ j : B, ∑ l : B, (N l j * M j k) * w l
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hN l j]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
        rw [hsum1]
        have hsum2 : ∑ l : B, (∑ j : B, N l j * M j k) * w l =
            ∑ l : B, (if l = k then (1 : ℤ) else 0) * w l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hlk := congrArg (fun X : Matrix B B ℤ ↦ X l k) hNM
          rw [Matrix.mul_apply, Matrix.one_apply] at hlk
          congr 1
        rw [hsum2]; simp
      right_inv := fun f ↦ by
        ext j
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        have hsum1 :
            ∑ k : B, b j k * (∑ i : B, f i * M i k) =
              ∑ i : B, f i * (∑ k : B, M i k * N k j) := by
          trans ∑ k : B, ∑ i : B, f i * (M i k * N k j)
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hN k j]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        rw [hsum1]
        have hsum2 : ∑ i : B, f i * (∑ k : B, M i k * N k j) =
            ∑ i : B, f i * (if i = j then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij := congrArg (fun X : Matrix B B ℤ ↦ X i j) hMN
          rw [Matrix.mul_apply, Matrix.one_apply] at hij
          congr 1
        rw [hsum2]; simp }
  exact Module.Basis.ofRepr φ

private theorem dualVecBasis_repr_apply (b : Module.Basis B ℤ (B → ℤ)) (w : B → ℤ) (j : B) :
    (dualVecBasis b).repr w j = ∑ k : B, b j k * w k := by
  classical
  simp [dualVecBasis]

private theorem sum_basis_mul_dualVecBasis [DecidableEq B]
    (b : Module.Basis B ℤ (B → ℤ)) (i j : B) :
    ∑ k : B, b i k * dualVecBasis b j k = if i = j then 1 else 0 := by
  have h := congrArg (fun f : B →₀ ℤ ↦ f i) ((dualVecBasis b).repr_self j)
  rw [dualVecBasis_repr_apply, Finsupp.single_apply] at h
  simpa [eq_comm] using h.symm

private theorem sum_dualVecBasis_mul_basis [DecidableEq B]
    (b : Module.Basis B ℤ (B → ℤ)) (k l : B) :
    ∑ j : B, dualVecBasis b j k * b j l = if l = k then 1 else 0 := by
  have hk := congrFun ((dualVecBasis b).sum_repr (Pi.single l (1 : ℤ))) k
  simp only [dualVecBasis_repr_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at hk
  have h1 : ∀ j : B, (∑ x : B, b j x * (if x = l then (1 : ℤ) else 0)) * dualVecBasis b j k =
      dualVecBasis b j k * b j l := by
    intro j; simp [mul_comm]
  simp_rw [h1] at hk
  simpa [eq_comm] using hk

/-- Unimodular coordinate-evaluation equivalence `(B → G) ≃+ (B → G)` induced by a `ℤ`-basis. -/
private noncomputable def evalBasis (b : Module.Basis B ℤ (B → ℤ))
    (G : Type*) [AddCommGroup G] : (B → G) ≃+ (B → G) where
  toFun x i := deltaVec (b i) x
  invFun y k := ∑ j : B, dualVecBasis b j k • y j
  map_add' x₁ x₂ := by ext i; simp [deltaVec_apply, smul_add, Finset.sum_add_distrib]
  left_inv x := by
    classical
    ext k
    calc ∑ j : B, dualVecBasis b j k • ∑ l : B, b j l • x l
        = ∑ l : B, (∑ j : B, dualVecBasis b j k * b j l) • x l := by
          simp_rw [Finset.smul_sum, ← mul_zsmul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_smul]
      _ = ∑ l : B, (if l = k then (1 : ℤ) else 0) • x l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sum_dualVecBasis_mul_basis b k l]
      _ = x k := by simp
  right_inv y := by
    classical
    ext i
    calc ∑ k : B, b i k • ∑ j : B, dualVecBasis b j k • y j
        = ∑ j : B, (∑ k : B, b i k * dualVecBasis b j k) • y j := by
          simp_rw [Finset.smul_sum, ← mul_zsmul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_smul]
      _ = ∑ j : B, (if i = j then (1 : ℤ) else 0) • y j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_basis_mul_dualVecBasis b i j]
      _ = y i := by simp

private theorem card_compl_range_emb {n : ℕ} (f : Fin n ↪ B) :
    Nat.card {j : B // j ∉ Set.range f} = Fintype.card B - n := by
  classical
  have hcard : Nat.card {j : B // j ∈ Set.range f} = n := by
    have e : Fin n ≃ {j : B // j ∈ Set.range f} :=
      { toFun := fun i ↦ ⟨f i, i, rfl⟩
        invFun := fun j ↦ Classical.choose j.2
        left_inv := fun i ↦ f.injective (Classical.choose_spec (⟨i, rfl⟩ : f i ∈ Set.range f))
        right_inv := fun j ↦ Subtype.ext (Classical.choose_spec j.2) }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card] at hcard ⊢
  let _ : DecidablePred (fun j : B ↦ j ∈ Set.range f) := Classical.decPred _
  rw [Fintype.card_subtype_compl, hcard]

/-- Cardinality of $\mathcal{P}^\Lambda(G)$ for a lattice $\Lambda \le \mathbb{Z}^B$ with unit
Smith normal form of rank $n$: $|\mathcal{P}^\Lambda(G)| = |G|^{|B| - n}$. -/
private theorem card_latticeSubgroup_of_unitSNF {Λ : Submodule ℤ (B → ℤ)} {n : ℕ}
    (s : Module.Basis.SmithNormalForm Λ B n) (ha : ∀ i : Fin n, IsUnit (s.a i))
    (G : Type*) [AddCommGroup G] [Fintype G] :
    Nat.card (latticeSubgroup Λ G) = (Fintype.card G) ^ (Fintype.card B - n) := by
  classical
  have hΛ : Λ = Submodule.span ℤ (Set.range (fun i : Fin n ↦ s.bM (s.f i))) :=
    eq_span_of_unitSNF s ha
  have hmem (x : B → G) :
      x ∈ latticeSubgroup Λ G ↔ ∀ i : Fin n, evalBasis s.bM G x (s.f i) = 0 := by
    rw [mem_latticeSubgroup_iff]
    constructor
    · intro h i
      exact h (s.bM (s.f i)) (bM_mem_of_unitSNF s ha i)
    · intro h v hv
      rw [hΛ, Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨c, rfl⟩
      have hsum :
          deltaVec (∑ i : Fin n, c i • s.bM (s.f i)) x =
            ∑ i : Fin n, c i • deltaVec (s.bM (s.f i)) x := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi, deltaVec_add_vec, deltaVec_smul_vec,
            Finset.sum_insert hi, ih]
      rw [hsum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show deltaVec (s.bM (s.f i)) x = evalBasis s.bM G x (s.f i) from rfl, h i, smul_zero]
  let K : AddSubgroup (B → G) :=
    { carrier := {y : B → G | ∀ i : Fin n, y (s.f i) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hy₁ hy₂ i ↦ by simp [hy₁ i, hy₂ i]
      neg_mem' := fun hy i ↦ by simp [hy i] }
  have hmap : (latticeSubgroup Λ G).map (evalBasis s.bM G).toAddMonoidHom = K := by
    ext y
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hmem x).mp hx
    · intro hy
      refine ⟨(evalBasis s.bM G).symm y, (hmem _).mpr ?_, (evalBasis s.bM G).apply_symm_apply y⟩
      intro i; rw [(evalBasis s.bM G).apply_symm_apply y]; exact hy i
  have hcard1 : Nat.card (latticeSubgroup Λ G) = Nat.card K := by
    rw [← hmap]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _ (evalBasis s.bM G).injective).toEquiv
  let R := {j : B // j ∉ Set.range s.f}
  have eKR : K ≃ (R → G) :=
    { toFun := fun y j ↦ y.1 j.1
      invFun := fun z ↦ ⟨fun j ↦ if hj : j ∈ Set.range s.f then 0 else z ⟨j, hj⟩, fun i ↦ by
        simp⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        ext j
        by_cases hj : j ∈ Set.range s.f
        · rcases hj with ⟨i, rfl⟩; simp [hy i]
        · simp [hj]
      right_inv := fun z ↦ by ext ⟨j, hj⟩; simp [hj] }
  have hcardR : Nat.card R = Fintype.card B - n := card_compl_range_emb s.f
  have hcard_fun : Nat.card (R → G) = (Fintype.card G) ^ (Nat.card R) := by
    let _ : Fintype R := Fintype.ofFinite R
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Nat.card_eq_fintype_card]
  rw [hcard1, Nat.card_congr eKR, hcard_fun, hcardR]

/-- Signed coordinate involution on `B → ℤ` multiplying coordinate `j` by `signInt (sign j)`. -/
private def signMapZ (sign : B → Bool) : (B → ℤ) ≃ₗ[ℤ] (B → ℤ) where
  toFun w j := signInt (sign j) * w j
  invFun w j := signInt (sign j) * w j
  map_add' w₁ w₂ := by ext j; simp [mul_add]
  map_smul' c w := by ext j; simp [mul_left_comm]
  left_inv w := by
    ext j
    change signInt (sign j) * (signInt (sign j) * w j) = w j
    rw [← mul_assoc, signInt_mul_self, one_mul]
  right_inv w := by
    ext j
    change signInt (sign j) * (signInt (sign j) * w j) = w j
    rw [← mul_assoc, signInt_mul_self, one_mul]

/-- Cardinality of $\mathcal{P}^{\Lambda^{\perp_{\mathrm{sign}}}}(H)$ for any finite abelian
group $H$: $|\mathcal{P}^{\Lambda^{\perp_{\mathrm{sign}}}}(H)| = |H|^n$. -/
private theorem card_latticeSubgroup_signedOrtho {Λ : Submodule ℤ (B → ℤ)} {n : ℕ}
    (sign : B → Bool) (s : Module.Basis.SmithNormalForm Λ B n)
    (ha : ∀ i : Fin n, IsUnit (s.a i)) (H : Type*) [AddCommGroup H] [Fintype H] :
    Nat.card (latticeSubgroup (signedOrthoLattice sign Λ) H) = (Fintype.card H) ^ n := by
  classical
  have hΛ : Λ = Submodule.span ℤ (Set.range (fun i : Fin n ↦ s.bM (s.f i))) :=
    eq_span_of_unitSNF s ha
  let bDual : Module.Basis B ℤ (B → ℤ) := dualVecBasis s.bM
  let bSigned : Module.Basis B ℤ (B → ℤ) := bDual.map (signMapZ sign)
  have hmem_orth (w : B → ℤ) :
      w ∈ signedOrthoLattice sign Λ ↔ ∀ i : Fin n, bSigned.repr w (s.f i) = 0 := by
    rw [mem_signedOrthoLattice_iff]
    have hcoord (i : Fin n) :
        bSigned.repr w (s.f i) = signedZInner sign (s.bM (s.f i)) w := by
      simp only [bSigned, bDual, Module.Basis.map_repr, LinearEquiv.trans_apply,
        dualVecBasis_repr_apply, signMapZ, LinearEquiv.coe_symm_mk, signedZInner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    constructor
    · intro hw i; rw [hcoord i]; exact hw (s.bM (s.f i)) (bM_mem_of_unitSNF s ha i)
    · intro hw v hv
      rw [hΛ, Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨c, rfl⟩
      have hsum :
          signedZInner sign (∑ i : Fin n, c i • s.bM (s.f i)) w =
            ∑ i : Fin n, c i * signedZInner sign (s.bM (s.f i)) w := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp [signedZInner_apply]
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi, signedZInner_add_left, signedZInner_smul_left,
            Finset.sum_insert hi, ih]
      rw [hsum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← hcoord i, hw i, mul_zero]
  let R := {j : B // j ∉ Set.range s.f}
  have hb_mem (j : R) : bSigned j.1 ∈ signedOrthoLattice sign Λ := by
    rw [hmem_orth]
    intro i
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    have hne : j.1 ≠ s.f i := fun h ↦ j.2 ⟨i, h.symm⟩
    simp [hne]
  have hspan_orth :
      signedOrthoLattice sign Λ =
        Submodule.span ℤ (Set.range (fun j : R ↦ bSigned j.1)) := by
    apply le_antisymm
    · intro w hw
      have hsub :
          ∑ j ∈ Finset.univ.filter (fun j : B ↦ j ∉ Set.range s.f),
              bSigned.repr w j • bSigned j = w := by
        calc ∑ j ∈ Finset.univ.filter (fun j : B ↦ j ∉ Set.range s.f),
                bSigned.repr w j • bSigned j
            = ∑ j : B, bSigned.repr w j • bSigned j := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j ∈ Set.range s.f
              · rcases hj with ⟨i, rfl⟩
                rw [ite_eq_right (not_not.mpr ⟨i, rfl⟩), (hmem_orth w).mp hw i, zero_smul]
              · simp [hj]
          _ = w := bSigned.sum_repr w
      rw [← hsub]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hb_mem j
  have hmem_lat (y : B → H) :
      y ∈ latticeSubgroup (signedOrthoLattice sign Λ) H ↔
        ∀ j : R, evalBasis bSigned H y j.1 = 0 := by
    rw [mem_latticeSubgroup_iff]
    constructor
    · intro h j; exact h (bSigned j.1) (hb_mem j)
    · intro h w hw
      rw [hspan_orth, Submodule.mem_span_range_iff_exists_fun] at hw
      rcases hw with ⟨c, rfl⟩
      have hsum_gen : ∀ S : Finset R,
          deltaVec (∑ j ∈ S, c j • bSigned j.1) y =
            ∑ j ∈ S, c j • deltaVec (bSigned j.1) y := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, deltaVec_add_vec, deltaVec_smul_vec,
            Finset.sum_insert hj, ih]
      let _ : Fintype R := Fintype.ofFinite R
      convert Finset.sum_eq_zero (s := (Finset.univ : Finset R))
        (f := fun j ↦ c j • deltaVec (bSigned j.1) y) (fun j _ ↦ ?_) using 1
      · convert hsum_gen Finset.univ
      · rw [show deltaVec (bSigned j.1) y = evalBasis bSigned H y j.1 from rfl, h j, smul_zero]
  let K : AddSubgroup (B → H) :=
    { carrier := {z : B → H | ∀ j : B, j ∉ Set.range s.f → z j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hz₁ hz₂ j hj ↦ by simp [hz₁ j hj, hz₂ j hj]
      neg_mem' := fun hz j hj ↦ by simp [hz j hj] }
  have hmap : (latticeSubgroup (signedOrthoLattice sign Λ) H).map
      (evalBasis bSigned H).toAddMonoidHom = K := by
    ext z
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, hy, rfl⟩ j hj; exact (hmem_lat y).mp hy ⟨j, hj⟩
    · intro hz
      refine ⟨(evalBasis bSigned H).symm z, (hmem_lat _).mpr ?_,
        (evalBasis bSigned H).apply_symm_apply z⟩
      intro j; rw [(evalBasis bSigned H).apply_symm_apply z]; exact hz j.1 j.2
  have hcard1 : Nat.card (latticeSubgroup (signedOrthoLattice sign Λ) H) = Nat.card K := by
    rw [← hmap]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _ (evalBasis bSigned H).injective).toEquiv
  have eKF : K ≃ (Fin n → H) :=
    { toFun := fun z i ↦ z.1 (s.f i)
      invFun := fun u ↦
        ⟨fun j ↦ if hj : j ∈ Set.range s.f then u (Classical.choose hj) else 0,
          fun j hj ↦ by simp [hj]⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        ext j
        by_cases hj : j ∈ Set.range s.f
        · simp [hj, Classical.choose_spec hj]
        · simp [hj, hz j hj]
      right_inv := fun u ↦ by
        ext i
        have hi : s.f i ∈ Set.range s.f := ⟨i, rfl⟩
        have hch : Classical.choose hi = i := s.f.injective (Classical.choose_spec hi)
        simp [hi] }
  rw [hcard1, Nat.card_congr eKF, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- **Proposition 5.1** (`main.tex` lines 756–771): Let $G$ be a finite abelian group,
$\Lambda \le \mathbb{Z}^B$ a lattice with trivial (unit) Smith normal form, and
$\mathrm{sign} : B \to \{0, 1\}$ a signature map. Then
$\mathcal{P}^\Lambda(G)^{\perp_{\mathrm{sign}}} =
\mathcal{P}^{\Lambda^{\perp_{\mathrm{sign}}}}(\widehat{G})$. -/
theorem signedDualSubgroup_latticeSubgroup {G : Type*} [AddCommGroup G] [Finite G]
    (sign : B → Bool) (Λ : Submodule ℤ (B → ℤ)) (hΛ : HasUnitSmithNormalForm Λ) :
    signedDualSubgroup sign (latticeSubgroup Λ G) =
      latticeSubgroup (signedOrthoLattice sign Λ) (AddChar G ℂ) := by
  classical
  cases nonempty_fintype G
  rcases hΛ with ⟨n, s, ha⟩
  have hn : n ≤ Fintype.card B := by
    have h := Fintype.card_le_of_injective s.f s.f.injective
    simpa using h
  let genMap : (Fin n → AddChar G ℂ) →+ (B → AddChar G ℂ) :=
    { toFun := fun ψ j ↦ ∑ i : Fin n, (signInt (sign j) * s.bM (s.f i) j) • ψ i
      map_zero' := by ext j x; simp
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext j x
        change (∑ i : Fin n, (signInt (sign j) * s.bM (s.f i) j) • (ψ₁ i + ψ₂ i)) x =
          ((∑ i : Fin n, (signInt (sign j) * s.bM (s.f i) j) • ψ₁ i) +
            (∑ i : Fin n, (signInt (sign j) * s.bM (s.f i) j) • ψ₂ i)) x
        simp only [AddChar.sum_apply, AddChar.add_apply, AddChar.zsmul_apply, mul_zpow,
          Finset.prod_mul_distrib] }
  have hgen_inj : Function.Injective genMap := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    ext i x
    have hzero : ∀ j : B, genMap ψ j = 0 := fun j ↦ congrFun hψ j
    have hsum_zero :
        (∑ j : B, (signInt (sign j) * dualVecBasis s.bM (s.f i) j) • genMap ψ j) x = 1 := by
      simp_rw [hzero, smul_zero, Finset.sum_const_zero]
      rfl
    have hcalc :
        (∑ j : B, (signInt (sign j) * dualVecBasis s.bM (s.f i) j) • genMap ψ j) x = ψ i x := by
      simp only [genMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddChar.sum_apply,
        AddChar.zsmul_apply]
      have hterm (j : B) :
          (∏ i' : Fin n, (ψ i' x) ^ (signInt (sign j) * s.bM (s.f i') j)) ^
              (signInt (sign j) * dualVecBasis s.bM (s.f i) j) =
            ∏ i' : Fin n, (ψ i' x) ^ (dualVecBasis s.bM (s.f i) j * s.bM (s.f i') j) := by
        rw [← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun i' _ ↦ ?_
        rw [← zpow_mul]
        congr 1
        calc (signInt (sign j) * s.bM (s.f i') j) *
              (signInt (sign j) * dualVecBasis s.bM (s.f i) j)
            = (signInt (sign j) * signInt (sign j)) *
                (dualVecBasis s.bM (s.f i) j * s.bM (s.f i') j) := by ring
          _ = dualVecBasis s.bM (s.f i) j * s.bM (s.f i') j := by
              rw [signInt_mul_self, one_mul]
      simp_rw [hterm]
      rw [Finset.prod_comm]
      have hinner (i' : Fin n) :
          ∏ j : B, (ψ i' x) ^ (dualVecBasis s.bM (s.f i) j * s.bM (s.f i') j) =
            (ψ i' x) ^ (if s.f i' = s.f i then (1 : ℤ) else 0) := by
        have hsum_zpow :
            ∀ (S : Finset B) (z : B → ℤ),
              ∏ j ∈ S, (ψ i' x) ^ (z j) = (ψ i' x) ^ (∑ j ∈ S, z j) := by
          intro S z
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j S hj ih =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀]
            exact (AddChar.val_isUnit (ψ i') x).ne_zero
        rw [hsum_zpow]
        congr 1
        have hs := sum_basis_mul_dualVecBasis s.bM (s.f i') (s.f i)
        simpa [mul_comm] using hs
      simp_rw [hinner]
      rw [Finset.prod_eq_single i]
      · simp
      · intro i' _ hi'
        have hne : s.f i' ≠ s.f i := fun h ↦ hi' (s.f.injective h)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hcalc.symm.trans hsum_zero
  have hgen_le_dual :
      genMap.range ≤ signedDualSubgroup sign (latticeSubgroup Λ G) := by
    rintro _ ⟨ψ, rfl⟩
    rw [mem_signedDualSubgroup_iff]
    intro x hx
    rw [mem_latticeSubgroup_iff] at hx
    have hprod_i (i : Fin n) :
        ∏ j : B, signConj (sign j) (((signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) = 1 := by
      have hterm (j : B) :
          signConj (sign j) (((signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) =
            (ψ i) (s.bM (s.f i) j • x j) := by
        rw [mul_zsmul, signConj_signInt_smul_char, AddChar.zsmul_apply,
          ← AddChar.map_zsmul_eq_zpow]
      simp_rw [hterm]
      have hsum_prod :
          ∏ j : B, (ψ i) (s.bM (s.f i) j • x j) = (ψ i) (∑ j : B, s.bM (s.f i) j • x j) := by
        induction (Finset.univ : Finset B) using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, AddChar.map_add_eq_mul]
      have h0 : ∑ j : B, s.bM (s.f i) j • x j = 0 :=
        hx (s.bM (s.f i)) (bM_mem_of_unitSNF s ha i)
      rw [hsum_prod, h0, AddChar.map_zero_eq_one]
    have hsplit :
        ∏ j : B, signConj (sign j) ((genMap ψ j) (x j)) =
          ∏ i : Fin n, ∏ j : B,
            signConj (sign j) (((signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) := by
      calc ∏ j : B, signConj (sign j) ((genMap ψ j) (x j))
          = ∏ j : B, signConj (sign j)
              (∏ i : Fin n, ((signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            change signConj (sign j)
              ((∑ i : Fin n, (signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) = _
            rw [AddChar.sum_apply]
        _ = ∏ j : B, ∏ i : Fin n,
              signConj (sign j) (((signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) := by
            refine Finset.prod_congr rfl fun j _ ↦ signConj_prod _ _ _
        _ = ∏ i : Fin n, ∏ j : B,
              signConj (sign j) (((signInt (sign j) * s.bM (s.f i) j) • ψ i) (x j)) :=
            Finset.prod_comm
    rw [hsplit]
    exact Finset.prod_eq_one fun i _ ↦ hprod_i i
  have hgen_le_orth :
      genMap.range ≤ latticeSubgroup (signedOrthoLattice sign Λ) (AddChar G ℂ) := by
    rintro _ ⟨ψ, rfl⟩
    rw [mem_latticeSubgroup_iff]
    intro w hw
    ext x
    rw [deltaVec_apply, AddChar.sum_apply, AddChar.zero_apply]
    have hcalc :
        ∏ j : B, (w j • genMap ψ j) x =
          ∏ i : Fin n, (ψ i x) ^ (signedZInner sign (s.bM (s.f i)) w) := by
      have hterm (j : B) :
          (w j • genMap ψ j) x =
            ∏ i : Fin n, (ψ i x) ^ (signInt (sign j) * s.bM (s.f i) j * w j) := by
        rw [AddChar.zsmul_apply]
        change ((∑ i : Fin n, (signInt (sign j) * s.bM (s.f i) j) • ψ i) x) ^ w j = _
        rw [AddChar.sum_apply, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [AddChar.zsmul_apply, ← zpow_mul]
      simp_rw [hterm]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsum_zpow :
          ∀ (S : Finset B) (z : B → ℤ),
            ∏ j ∈ S, (ψ i x) ^ (z j) = (ψ i x) ^ (∑ j ∈ S, z j) := by
        intro S z
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀]
          exact (AddChar.val_isUnit (ψ i) x).ne_zero
      exact hsum_zpow Finset.univ (fun j ↦ signInt (sign j) * s.bM (s.f i) j * w j)
    rw [hcalc]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi0 : signedZInner sign (s.bM (s.f i)) w = 0 :=
      (mem_signedOrthoLattice_iff sign Λ w).mp hw (s.bM (s.f i)) (bM_mem_of_unitSNF s ha i)
    rw [hi0, zpow_zero]
  have hcard_gen : Nat.card genMap.range = (Fintype.card G) ^ n := by
    have e : (Fin n → AddChar G ℂ) ≃ genMap.range :=
      Equiv.ofBijective (fun ψ ↦ ⟨genMap ψ, ψ, rfl⟩)
        ⟨fun ψ₁ ψ₂ h ↦ hgen_inj (Subtype.ext_iff.mp h), fun ⟨y, ψ, hy⟩ ↦ ⟨ψ, Subtype.ext hy⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, AddChar.card_eq,
      Fintype.card_fin]
  have hcard_dual :
      Nat.card (signedDualSubgroup sign (latticeSubgroup Λ G)) = (Fintype.card G) ^ n := by
    have hmul := card_mul_card_signedDualSubgroup sign (latticeSubgroup Λ G)
    rw [card_latticeSubgroup_of_unitSNF s ha G] at hmul
    have hpow : (Fintype.card G) ^ (Fintype.card B - n) * (Fintype.card G) ^ n =
        (Fintype.card G) ^ (Fintype.card B) := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    have hpos : 0 < (Fintype.card G) ^ (Fintype.card B - n) := pow_pos Fintype.card_pos _
    exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hpow.symm)
  have hcard_orth :
      Nat.card (latticeSubgroup (signedOrthoLattice sign Λ) (AddChar G ℂ)) =
        (Fintype.card G) ^ n := by
    rw [card_latticeSubgroup_signedOrtho sign s ha (AddChar G ℂ), AddChar.card_eq]
  have heq1 : genMap.range = signedDualSubgroup sign (latticeSubgroup Λ G) :=
    AddSubgroup.eq_of_le_of_card_ge hgen_le_dual (by rw [hcard_gen, hcard_dual])
  have heq2 : genMap.range = latticeSubgroup (signedOrthoLattice sign Λ) (AddChar G ℂ) :=
    AddSubgroup.eq_of_le_of_card_ge hgen_le_orth (by rw [hcard_gen, hcard_orth])
  exact heq1.symm.trans heq2

end LatticeDuality

/-! ### Higher Order Poisson Summation Formula (Theorems 5.2, 5.3, and 5.5) -/

section HigherOrderPoisson

variable {G B : Type*} [AddCommGroup G] [Fintype G] [Fintype B]

omit [AddCommGroup G] in
private theorem expect_pi_prod [DecidableEq B] (φ : B → G → ℂ) :
    𝔼 x : B → G, (∏ j : B, φ j (x j)) = ∏ j : B, 𝔼 y : G, φ j y := by
  simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow]
  have hrhs :
      ∏ j : B, (Fintype.card G : ℂ)⁻¹ * ∑ y : G, φ j y =
        (Fintype.card G : ℂ)⁻¹ ^ Fintype.card B *
          ∏ j : B, ∑ y : G, φ j y := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hrhs]
  congr 1
  symm
  convert Finset.prod_univ_sum (fun _ : B ↦ (Finset.univ : Finset G)) φ
  simp [Fintype.piFinset_univ]

private theorem fourierCoeff_signedProd [DecidableEq B] (sign : B → Bool) (f : B → G → ℂ)
    (χ : B → AddChar G ℂ) :
    fourierCoeff (fun x : B → G ↦ ∏ j : B, signConj (sign j) (f j (x j)))
        (piAddCharEquiv χ) =
      ∏ j : B, signConj (sign j) (fourierCoeff (f j) ((signDualMap sign χ) j)) := by
  rw [fourierCoeff_apply]
  have hexpand :
      𝔼 x : B → G, (∏ j : B, signConj (sign j) (f j (x j))) *
          starRingEnd ℂ (piAddCharEquiv χ x) =
        𝔼 x : B → G, ∏ j : B,
          signConj (sign j) (f j (x j) * starRingEnd ℂ ((signDualMap sign χ j) (x j))) := by
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [piAddCharEquiv_apply, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [signConj_mul]
    congr 1
    rw [signDualMap_apply]
    cases sign j
    · simp
    · rw [signInt_true, neg_one_zsmul, AddChar.neg_apply, AddChar.map_neg_eq_inv,
        AddChar.inv_apply_eq_conj, signConj_true, ← RCLike.star_def, star_star]
  rw [hexpand]
  have hprod := expect_pi_prod (fun j y ↦ signConj (sign j) (f j y *
    starRingEnd ℂ ((signDualMap sign χ j) y)))
  rw [hprod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourierCoeff_apply]
  cases sign j
  · simp
  · simp only [signConj_true, Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]

/-- **Theorem 5.2** (`thm:Poisson`, `main.tex` lines 795–820): Higher order Poisson summation
formula. -/
theorem higher_order_poisson_summation (sign : B → Bool) (f : B → G → ℂ)
    (H : AddSubgroup (B → G)) :
    subgroupExpect H (fun x : B → G ↦ ∏ j : B, signConj (sign j) (f j (x j))) =
      subgroupSum (signedDualSubgroup sign H)
        (fun χ : B → AddChar G ℂ ↦ ∏ j : B, signConj (sign j) (fourierCoeff (f j) (χ j))) := by
  classical
  let _ : DecidableEq B := Classical.decEq B
  let F : (B → G) → ℂ := fun x ↦ ∏ j : B, signConj (sign j) (f j (x j))
  have hstd := expect_subgroup_eq_sum_orthogonalAnnihilator H F
  rw [← map_piAddCharEquiv_dualSubgroup H, subgroupSum_map_addEquiv] at hstd
  rw [← map_signDualMap_dualSubgroup sign H, subgroupSum_map_addEquiv]
  rw [hstd]
  refine subgroupSum_congr (dualSubgroup H) fun χ _ ↦ ?_
  exact fourierCoeff_signedProd sign f χ

/-- **Corollary 5.3** (`cor:Poisson`, `main.tex` lines 823–831): Lattice specialization of the
higher order Poisson summation formula for any lattice $\Lambda \le \mathbb{Z}^B$ with
trivial (unit) Smith normal form. -/
theorem higher_order_poisson_lattice (sign : B → Bool) (f : B → G → ℂ)
    (Λ : Submodule ℤ (B → ℤ)) (hΛ : HasUnitSmithNormalForm Λ) :
    subgroupExpect (latticeSubgroup Λ G)
        (fun x : B → G ↦ ∏ j : B, signConj (sign j) (f j (x j))) =
      subgroupSum (latticeSubgroup (signedOrthoLattice sign Λ) (AddChar G ℂ))
        (fun χ : B → AddChar G ℂ ↦ ∏ j : B, signConj (sign j) (fourierCoeff (f j) (χ j))) := by
  classical
  rw [← signedDualSubgroup_latticeSubgroup sign Λ hΛ]
  exact higher_order_poisson_summation sign f (latticeSubgroup Λ G)

/-- **Proposition 5.5** (`prop:PoissonAf`, `main.tex` lines 842–857): Affine (translated)
version of the higher order Poisson summation formula. -/
theorem higher_order_poisson_affine (sign : B → Bool) (f : B → G → ℂ)
    (H : AddSubgroup (B → G)) (t : B → G) :
    cosetExpect H t (fun x : B → G ↦ ∏ j : B, signConj (sign j) (f j (x j))) =
      subgroupSum (signedDualSubgroup sign H)
        (fun χ : B → AddChar G ℂ ↦
          ∏ j : B, signConj (sign j) (fourierCoeff (f j) (χ j)) *
            χ j (signInt (sign j) • t j)) := by
  classical
  rw [cosetExpect_eq_subgroupExpect]
  have hshift :
      (fun y : B → G ↦ ∏ j : B, signConj (sign j) (f j ((y + t) j))) =
        (fun y : B → G ↦ ∏ j : B, signConj (sign j) (f j (y j + t j))) := rfl
  rw [hshift]
  have hmain := higher_order_poisson_summation sign (fun j x ↦ f j (x + t j)) H
  rw [hmain]
  refine subgroupSum_congr (signedDualSubgroup sign H) fun χ _ ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourierCoeff_translate, signConj_mul, signConj_char_apply']

end HigherOrderPoisson

/-! ### Non-Vacuity Benchmark: Gowers $U^2$ Parallelogram Lattice -/

section BenchmarkWitness

/-- The rank-1 parallelogram lattice $\Lambda = \mathbb{Z} \cdot (1, -1, -1, 1) \le
\mathbb{Z}^{\mathrm{Fin}\,4}$ defining $2$-dimensional cubes. -/
def gowersU2Lattice : Submodule ℤ (Fin 4 → ℤ) :=
  Submodule.span ℤ ({(![1, -1, -1, 1] : Fin 4 → ℤ)} : Set (Fin 4 → ℤ))

theorem gowersU2Lattice_def :
    gowersU2Lattice =
      Submodule.span ℤ ({(![1, -1, -1, 1] : Fin 4 → ℤ)} : Set (Fin 4 → ℤ)) := by rfl

private noncomputable def gowersU2Basis : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ) := by
  let vecs : Fin 4 → (Fin 4 → ℤ) := ![
    ![1, -1, -1, 1],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]
  ]
  let φ : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 4 →₀ ℤ) :=
    { toFun := fun v ↦ Finsupp.equivFunOnFinite.symm (fun i ↦
        if i = 0 then v 0
        else if i = 1 then v 0 + v 1
        else if i = 2 then v 0 + v 2
        else v 3 - v 0)
      invFun := fun c ↦ ∑ i : Fin 4, c i • vecs i
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by
        ext k
        fin_cases k <;> simp [Fin.sum_univ_four, vecs]
      right_inv := fun c ↦ by
        ext i
        fin_cases i <;> simp [Fin.sum_univ_four, vecs] }
  exact Module.Basis.ofRepr φ

theorem hasUnitSmithNormalForm_gowersU2Lattice : HasUnitSmithNormalForm gowersU2Lattice := by
  let bN_equiv : gowersU2Lattice ≃ₗ[ℤ] (Fin 1 →₀ ℤ) :=
    { toFun := fun v ↦ Finsupp.equivFunOnFinite.symm (fun _ ↦ v.1 0)
      invFun := fun c ↦
        ⟨c 0 • (![1, -1, -1, 1] : Fin 4 → ℤ),
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun r v ↦ by ext; simp
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext k
        rw [gowersU2Lattice_def, Submodule.mem_span_singleton] at hv
        rcases hv with ⟨c, rfl⟩
        fin_cases k <;> simp
      right_inv := fun c ↦ by ext; simp }
  let bN : Module.Basis (Fin 1) ℤ gowersU2Lattice := Module.Basis.ofRepr bN_equiv
  let emb : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  refine ⟨1, ⟨gowersU2Basis, bN, emb, fun _ ↦ 1, fun i ↦ ?_⟩, fun _ ↦ isUnit_one⟩
  fin_cases i
  have h1 : (bN 0 : Fin 4 → ℤ) = ![1, -1, -1, 1] := by
    have hr : bN 0 = bN_equiv.symm (Finsupp.single 0 1) := rfl
    rw [hr]
    ext k
    fin_cases k <;> simp [bN_equiv]
  have h2 : gowersU2Basis 0 = ![1, -1, -1, 1] := by
    have hr : gowersU2Basis 0 = gowersU2Basis.repr.symm (Finsupp.single 0 1) := by
      simp [Module.Basis.repr_symm_apply]
    rw [hr]
    ext k
    fin_cases k <;> simp [gowersU2Basis, Fin.sum_univ_four]
  have h3 : emb 0 = 0 := rfl
  change (bN 0 : Fin 4 → ℤ) = (1 : ℤ) • gowersU2Basis (emb 0)
  rw [h1, one_smul, h3, h2]

/-- Signature map `(0, 1, 1, 0)` corresponding to the Gowers $U^2$ inner product. -/
def gowersU2Sign : Fin 4 → Bool := ![false, true, true, false]

theorem gowersU2_poisson_zmod3 (f : Fin 4 → ZMod 3 → ℂ) :
    subgroupExpect (latticeSubgroup gowersU2Lattice (ZMod 3))
        (fun x : Fin 4 → ZMod 3 ↦ ∏ j : Fin 4, signConj (gowersU2Sign j) (f j (x j))) =
      subgroupSum
          (latticeSubgroup (signedOrthoLattice gowersU2Sign gowersU2Lattice) (AddChar (ZMod 3) ℂ))
        (fun χ : Fin 4 → AddChar (ZMod 3) ℂ ↦
          ∏ j : Fin 4, signConj (gowersU2Sign j) (fourierCoeff (f j) (χ j))) :=
  higher_order_poisson_lattice gowersU2Sign f gowersU2Lattice
    hasUnitSmithNormalForm_gowersU2Lattice

end BenchmarkWitness

end Papers.arxiv_2508_08968
