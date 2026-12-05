module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mee Seong Im, Clement Kam, Caden Pici,
   "Diagrammatics of information", arXiv:2502.01983 (v1), https://arxiv.org/abs/2502.01983v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ExteriorPower.Wedge2
public import PaperLib.Algebra.KTheory.AdditiveDilogarithm
public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2502_01983.Cathelineau

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Deforming the Five-Term Dilogarithm into the Four-Term Infinitesimal Dilogarithm (First Proof)

This module formalizes the first proof in Section 10 (`section_deformation`) of
`arXiv:2502.01983v1`, constructing the pre-Bloch abelian group $P_A$ of a commutative ring $A$,
its tangent kernel $\widetilde{T}P(\mathbf{k}) = \ker(P_{\mathbf{k}[\varepsilon]} \to
P_{\mathbf{k}})$ over a field $\mathbf{k}$, the exterior obstruction map
$\mu : \widetilde{T}P(\mathbf{k}) \to \mathbf{k}^+ \wedge_{\mathbb{Z}} \mathbf{k}^+$, the
linearized tangent pre-Bloch vector space $TP(\mathbf{k}) = \widetilde{T}P(\mathbf{k}) /
N_{\mathbf{k}}$, the $\mathbf{k}$-linear isomorphism
$\varphi : \beta(\mathbf{k}) \xrightarrow{\sim} TP(\mathbf{k})$ in characteristic $0$, the
commutative triangle $\rho \circ \varphi = D$ into $\mathbf{k} \otimes_{\mathbb{Z}} \mathbf{k}^*$,
and the non-surjectivity remark for $\rho$ over $\mathbb{Q}(X)$.

## Main declarations

- `Papers.arxiv_2502_01983.PreBloch`, `preBlochGen`, `liftPreBloch`, `hom_ext_preBloch`,
  `preBlochMap`: the pre-Bloch group $P_A$ on `Ring.BlochFlat A` for any commutative ring $A$ and
  its functoriality.
- `Papers.arxiv_2502_01983.TildeTP`, `sigmaTP`, `dualScale`, `tildeTPScale`, `nkSubgroup`, `TP`,
  `tpGen`: the split tangent kernel $\widetilde{T}P(\mathbf{k})$, scaling action, subgroup
  $N_{\mathbf{k}}$, and $\mathbf{k}$-vector space $TP(\mathbf{k})$.
- `Papers.arxiv_2502_01983.muMap`, `muMap_nk_double`: the obstruction homomorphism
  $\mu : \widetilde{T}P(\mathbf{k}) \to \Lambda^2 \mathbf{k}^+$ and its value
  $2\bigl(\frac{b}{a} \wedge \frac{b}{1 - a}\bigr)$ on $\{a + 2b\varepsilon\} + \{a\} -
  2\{a + b\varepsilon\}$.
- `Papers.arxiv_2502_01983.phiTP`, `psiRaw`, `psiTP`, `phiTPEquiv`,
  `prop_5_term_dilog_to_infinitesimal_dilog`: the $\mathbf{k}$-linear isomorphism
  $\beta(\mathbf{k}) \simeq_{\mathbf{k}} TP(\mathbf{k})$ over any field of characteristic $0$,
  proved unconditionally under standard Lean axioms via an explicit two-sided inverse.
- `Papers.arxiv_2502_01983.dTensor`, `rhoTensor`, `rhoTensor_comp_phiTP`,
  `rhoTensor_not_surjective_ratFunc`: the commutative triangle $\rho \circ \varphi = D$ and
  non-surjectivity of $\rho$ over $\mathbb{Q}(X)$ via the logarithmic derivative.

## Source correspondence

Formalizes Section 10 first proof (`main.tex:1552-1796`), including `eqn_tangent_generators`,
`eqn_reln_for_Nk`, `prop_5_term_dilog_to_infinitesimal_dilog`, and the non-surjectivity remark, of
`arXiv:2502.01983v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped TensorProduct
open PaperLib

namespace Papers.arxiv_2502_01983

/-! ### Section 10.1: The Pre-Bloch Abelian Group $P_A$ -/

section PreBloch

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Inversion $z \mapsto z^{-1}$ on the dilogarithmic unit set $A^\flat$. -/
def blochInv (z : Ring.BlochFlat A) : Ring.BlochFlat A :=
  Ring.BlochFlat.ofAddEqOne (Ring.unitOfBlochFlat z)⁻¹
    (-(Ring.oneSubUnitOfBlochFlat z) * (Ring.unitOfBlochFlat z)⁻¹) (by
      have hu := (Ring.unitOfBlochFlat z).mul_inv
      rw [Ring.coe_unitOfBlochFlat] at hu
      simp only [Units.val_mul, Units.val_neg, Ring.coe_oneSubUnitOfBlochFlat]
      linear_combination hu)

/-- Reflection $z \mapsto 1 - z$ on $A^\flat$. -/
def blochOneSub (z : Ring.BlochFlat A) : Ring.BlochFlat A :=
  Ring.BlochFlat.ofAddEqOne (Ring.oneSubUnitOfBlochFlat z) (Ring.unitOfBlochFlat z) (by
    rw [add_comm]; exact Ring.unitOfBlochFlat_add_oneSubUnitOfBlochFlat z)

/-- Quotient $z_2 / z_1$ in $A^\flat$ for $z_1, z_2 \in A^\flat$ with $z_1 - z_2 \in A^\times$. -/
def blochDiv (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) : Ring.BlochFlat A :=
  Ring.BlochFlat.ofAddEqOne (Ring.unitOfBlochFlat z₂ * (Ring.unitOfBlochFlat z₁)⁻¹)
    (h.unit * (Ring.unitOfBlochFlat z₁)⁻¹) (by
      have hu := (Ring.unitOfBlochFlat z₁).mul_inv
      rw [Ring.coe_unitOfBlochFlat] at hu
      simp only [Units.val_mul, Ring.coe_unitOfBlochFlat, h.unit_spec]
      linear_combination hu)

/-- Complementary quotient $(1 - z_2)/(1 - z_1)$ in $A^\flat$. -/
def blochOneSubDiv (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) : Ring.BlochFlat A :=
  Ring.BlochFlat.ofAddEqOne (Ring.oneSubUnitOfBlochFlat z₂ * (Ring.oneSubUnitOfBlochFlat z₁)⁻¹)
    (-h.unit * (Ring.oneSubUnitOfBlochFlat z₁)⁻¹) (by
      have hv := (Ring.oneSubUnitOfBlochFlat z₁).mul_inv
      rw [Ring.coe_oneSubUnitOfBlochFlat] at hv
      simp only [Units.val_mul, Units.val_neg, Ring.coe_oneSubUnitOfBlochFlat, h.unit_spec]
      linear_combination hv)

/-- Cross-ratio $(1 - z_2) z_1 / ((1 - z_1) z_2)$ in $A^\flat$. -/
def blochCrossRatio (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) : Ring.BlochFlat A :=
  Ring.BlochFlat.ofAddEqOne
    (Ring.oneSubUnitOfBlochFlat z₂ * Ring.unitOfBlochFlat z₁ *
      (Ring.oneSubUnitOfBlochFlat z₁)⁻¹ * (Ring.unitOfBlochFlat z₂)⁻¹)
    (-h.unit * (Ring.oneSubUnitOfBlochFlat z₁)⁻¹ * (Ring.unitOfBlochFlat z₂)⁻¹) (by
      have hv := (Ring.oneSubUnitOfBlochFlat z₁).mul_inv
      rw [Ring.coe_oneSubUnitOfBlochFlat] at hv
      have hu := (Ring.unitOfBlochFlat z₂).mul_inv
      rw [Ring.coe_unitOfBlochFlat] at hu
      have hvu : (1 - z₁.1) * (↑(Ring.oneSubUnitOfBlochFlat z₁)⁻¹ : A) *
          (z₂.1 * (↑(Ring.unitOfBlochFlat z₂)⁻¹ : A)) = 1 := by rw [hv, hu, mul_one]
      simp only [Units.val_mul, Units.val_neg, Ring.coe_unitOfBlochFlat,
        Ring.coe_oneSubUnitOfBlochFlat, h.unit_spec]
      linear_combination hvu)

@[simp]
theorem blochInv_val (z : Ring.BlochFlat A) :
    (blochInv z).1 = (↑(Ring.unitOfBlochFlat z)⁻¹ : A) := by
  rw [blochInv, Ring.BlochFlat.ofAddEqOne_def]

@[simp]
theorem blochOneSub_val (z : Ring.BlochFlat A) :
    (blochOneSub z).1 = 1 - z.1 := by
  simp [blochOneSub]

@[simp]
theorem blochDiv_val (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) :
    (blochDiv z₁ z₂ h).1 = z₂.1 * (↑(Ring.unitOfBlochFlat z₁)⁻¹ : A) := by
  simp [blochDiv]

@[simp]
theorem blochOneSubDiv_val (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) :
    (blochOneSubDiv z₁ z₂ h).1 = (1 - z₂.1) * (↑(Ring.oneSubUnitOfBlochFlat z₁)⁻¹ : A) := by
  simp [blochOneSubDiv]

@[simp]
theorem blochCrossRatio_val (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) :
    (blochCrossRatio z₁ z₂ h).1 =
      (1 - z₂.1) * z₁.1 * (↑(Ring.oneSubUnitOfBlochFlat z₁)⁻¹ : A) *
        (↑(Ring.unitOfBlochFlat z₂)⁻¹ : A) := by
  simp [blochCrossRatio]

private lemma blochFlat_map_diff_isUnit (f : A →+* B) {z₁ z₂ : Ring.BlochFlat A}
    (h : IsUnit (z₁.1 - z₂.1)) :
    IsUnit ((Ring.BlochFlat.map f z₁).1 - (Ring.BlochFlat.map f z₂).1) := by
  rw [Ring.BlochFlat.map_def, Ring.BlochFlat.map_def]
  have hm := h.map f; rwa [map_sub] at hm

private lemma blochFlat_map_inv (f : A →+* B) (z : Ring.BlochFlat A) :
    Ring.BlochFlat.map f (blochInv z) = blochInv (Ring.BlochFlat.map f z) := by
  apply Subtype.ext
  simp [blochInv, Ring.unitOfBlochFlat_map, Units.coe_map_inv]

private lemma blochFlat_map_oneSub (f : A →+* B) (z : Ring.BlochFlat A) :
    Ring.BlochFlat.map f (blochOneSub z) = blochOneSub (Ring.BlochFlat.map f z) := by
  apply Subtype.ext; simp [blochOneSub]

private lemma blochFlat_map_div (f : A →+* B) (z₁ z₂ : Ring.BlochFlat A)
    (h : IsUnit (z₁.1 - z₂.1)) :
    Ring.BlochFlat.map f (blochDiv z₁ z₂ h) =
      blochDiv (Ring.BlochFlat.map f z₁) (Ring.BlochFlat.map f z₂)
        (blochFlat_map_diff_isUnit f h) := by
  apply Subtype.ext; simp [blochDiv, Ring.unitOfBlochFlat_map, Units.coe_map_inv]

private lemma blochFlat_map_oneSubDiv (f : A →+* B) (z₁ z₂ : Ring.BlochFlat A)
    (h : IsUnit (z₁.1 - z₂.1)) :
    Ring.BlochFlat.map f (blochOneSubDiv z₁ z₂ h) =
      blochOneSubDiv (Ring.BlochFlat.map f z₁) (Ring.BlochFlat.map f z₂)
        (blochFlat_map_diff_isUnit f h) := by
  apply Subtype.ext; simp [blochOneSubDiv, Ring.oneSubUnitOfBlochFlat_map, Units.coe_map_inv]

private lemma blochFlat_map_crossRatio (f : A →+* B) (z₁ z₂ : Ring.BlochFlat A)
    (h : IsUnit (z₁.1 - z₂.1)) :
    Ring.BlochFlat.map f (blochCrossRatio z₁ z₂ h) =
      blochCrossRatio (Ring.BlochFlat.map f z₁) (Ring.BlochFlat.map f z₂)
        (blochFlat_map_diff_isUnit f h) := by
  apply Subtype.ext
  simp [blochCrossRatio, Ring.oneSubUnitOfBlochFlat_map, Ring.unitOfBlochFlat_map,
    Units.coe_map_inv]

variable (A) in
/-- Generating relations for the pre-Bloch group $P_A$ inside $\mathbb{Z}[A^\flat]$:
$\{z\} + \{z^{-1}\} = 0$, $\{z^{-1}\} - \{1 - z\} = 0$, and the $5$-term dilogarithm relation. -/
def preBlochRelSet : Set (FreeAbelianGroup (Ring.BlochFlat A)) :=
  {x | (∃ z : Ring.BlochFlat A,
          x = FreeAbelianGroup.of z + FreeAbelianGroup.of (blochInv z)) ∨
       (∃ z : Ring.BlochFlat A,
          x = FreeAbelianGroup.of (blochInv z) - FreeAbelianGroup.of (blochOneSub z)) ∨
       (∃ (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)),
          x = FreeAbelianGroup.of z₁ - FreeAbelianGroup.of z₂ +
              FreeAbelianGroup.of (blochDiv z₁ z₂ h) -
              FreeAbelianGroup.of (blochOneSubDiv z₁ z₂ h) +
              FreeAbelianGroup.of (blochCrossRatio z₁ z₂ h))}

variable (A) in
/-- Subgroup of defining relations for the pre-Bloch group $P_A$. -/
def preBlochRelSubgroup : AddSubgroup (FreeAbelianGroup (Ring.BlochFlat A)) :=
  AddSubgroup.closure (preBlochRelSet A)

variable (A) in
/-- The pre-Bloch abelian group $P_A$ of a commutative ring $A$, generated by symbols $\{z\}$ for
$z \in A^\flat$ modulo $\{z\} + \{z^{-1}\} = 0$, $\{z^{-1}\} - \{1 - z\} = 0$, and the $5$-term
dilogarithm relation. -/
@[expose] def PreBloch : Type _ :=
  FreeAbelianGroup (Ring.BlochFlat A) ⧸ preBlochRelSubgroup A

/-- Additive commutative group structure on the pre-Bloch group $P_A$. -/
instance instAddCommGroupPreBloch : AddCommGroup (PreBloch A) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (Ring.BlochFlat A) ⧸ preBlochRelSubgroup A))

/-- Canonical quotient homomorphism $\mathbb{Z}[A^\flat] \to+ P_A$. -/
def mkPreBloch : FreeAbelianGroup (Ring.BlochFlat A) →+ PreBloch A :=
  QuotientAddGroup.mk' (preBlochRelSubgroup A)

/-- The generator $\{z\} \in P_A$ associated to a dilogarithmic unit $z \in A^\flat$. -/
def preBlochGen (z : Ring.BlochFlat A) : PreBloch A :=
  mkPreBloch (FreeAbelianGroup.of z)

/-- Definitional unfolding of `preBlochGen`. -/
lemma preBlochGen_def (z : Ring.BlochFlat A) :
    preBlochGen z = mkPreBloch (FreeAbelianGroup.of z) := by
  rfl

/-- First relation in $P_A$: $\{z\} + \{z^{-1}\} = 0$. -/
theorem preBlochGen_inv (z : Ring.BlochFlat A) :
    preBlochGen z + preBlochGen (blochInv z) = 0 := by
  rw [preBlochGen_def, preBlochGen_def, ← map_add]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inl ⟨z, rfl⟩))

/-- Second relation in $P_A$: $\{z^{-1}\} - \{1 - z\} = 0$. -/
theorem preBlochGen_inv_sub_oneSub (z : Ring.BlochFlat A) :
    preBlochGen (blochInv z) - preBlochGen (blochOneSub z) = 0 := by
  rw [preBlochGen_def, preBlochGen_def, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr (Or.inl ⟨z, rfl⟩)))

/-- Five-term dilogarithm relation in $P_A$. -/
theorem preBlochGen_five_term (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)) :
    preBlochGen z₁ - preBlochGen z₂ + preBlochGen (blochDiv z₁ z₂ h) -
      preBlochGen (blochOneSubDiv z₁ z₂ h) + preBlochGen (blochCrossRatio z₁ z₂ h) = 0 := by
  rw [preBlochGen_def, preBlochGen_def, preBlochGen_def, preBlochGen_def, preBlochGen_def,
    ← map_sub, ← map_add, ← map_sub, ← map_add]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Or.inr (Or.inr ⟨z₁, z₂, h, rfl⟩)))

/-- Universal property of $P_A$: any function $f : A^\flat \to M$ into an additive commutative
group satisfying the three defining relations lifts uniquely to $P_A \to+ M$. -/
def liftPreBloch {M : Type*} [AddCommGroup M] (f : Ring.BlochFlat A → M)
    (hinv : ∀ z, f z + f (blochInv z) = 0)
    (hsub : ∀ z, f (blochInv z) - f (blochOneSub z) = 0)
    (hfive : ∀ (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)),
      f z₁ - f z₂ + f (blochDiv z₁ z₂ h) - f (blochOneSubDiv z₁ z₂ h) +
        f (blochCrossRatio z₁ z₂ h) = 0) :
    PreBloch A →+ M :=
  QuotientAddGroup.lift (preBlochRelSubgroup A) (FreeAbelianGroup.lift f)
    ((AddSubgroup.closure_le _).2 (by
      rintro x (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z₁, z₂, h, rfl⟩)
      · simp [AddMonoidHom.mem_ker, hinv z]
      · simp [AddMonoidHom.mem_ker, hsub z]
      · simp [AddMonoidHom.mem_ker, hfive z₁ z₂ h]))

/-- Evaluation of `liftPreBloch` on a generator $\{z\}$. -/
@[simp]
theorem liftPreBloch_preBlochGen {M : Type*} [AddCommGroup M] (f : Ring.BlochFlat A → M)
    (hinv : ∀ z, f z + f (blochInv z) = 0)
    (hsub : ∀ z, f (blochInv z) - f (blochOneSub z) = 0)
    (hfive : ∀ (z₁ z₂ : Ring.BlochFlat A) (h : IsUnit (z₁.1 - z₂.1)),
      f z₁ - f z₂ + f (blochDiv z₁ z₂ h) - f (blochOneSubDiv z₁ z₂ h) +
        f (blochCrossRatio z₁ z₂ h) = 0)
    (z : Ring.BlochFlat A) :
    liftPreBloch f hinv hsub hfive (preBlochGen z) = f z := by
  exact FreeAbelianGroup.lift_apply_of f z

/-- Two additive homomorphisms out of $P_A$ agree if they agree on all generators $\{z\}$. -/
theorem hom_ext_preBloch {M : Type*} [AddCommGroup M] ⦃φ ψ : PreBloch A →+ M⦄
    (h : ∀ z : Ring.BlochFlat A, φ (preBlochGen z) = ψ (preBlochGen z)) : φ = ψ := by
  apply QuotientAddGroup.addMonoidHom_ext
  ext z
  exact h z

/-- Functorial pushforward $P_A \to+ P_B$ induced by a ring homomorphism $f : A \to+* B$. -/
def preBlochMap (f : A →+* B) : PreBloch A →+ PreBloch B :=
  liftPreBloch (fun z ↦ preBlochGen (Ring.BlochFlat.map f z))
    (fun z ↦ by rw [blochFlat_map_inv]; exact preBlochGen_inv _)
    (fun z ↦ by rw [blochFlat_map_inv, blochFlat_map_oneSub]; exact preBlochGen_inv_sub_oneSub _)
    (fun z₁ z₂ h ↦ by
      rw [blochFlat_map_div, blochFlat_map_oneSubDiv, blochFlat_map_crossRatio]
      exact preBlochGen_five_term _ _ (blochFlat_map_diff_isUnit f h))

/-- Evaluation of `preBlochMap f` on a generator $\{z\}$. -/
@[simp]
theorem preBlochMap_preBlochGen (f : A →+* B) (z : Ring.BlochFlat A) :
    preBlochMap f (preBlochGen z) = preBlochGen (Ring.BlochFlat.map f z) :=
  liftPreBloch_preBlochGen _ _ _ _ z

/-- Functoriality of $P_A$ preserves the identity ring homomorphism. -/
@[simp]
theorem preBlochMap_id :
    preBlochMap (RingHom.id A) = AddMonoidHom.id (PreBloch A) :=
  hom_ext_preBloch fun z ↦ by simp

/-- Functoriality of $P_A$ preserves composition of ring homomorphisms. -/
theorem preBlochMap_comp (g : B →+* C) (f : A →+* B) :
    preBlochMap (g.comp f) = (preBlochMap g).comp (preBlochMap f) :=
  hom_ext_preBloch fun z ↦ by simp

end PreBloch

/-! ### Section 10.2: Dual Numbers, $\widetilde{T}P(\mathbf{k})$, $\mu$, $N_{\mathbf{k}}$, and
$TP(\mathbf{k})$ -/

section TangentPreBloch

/-- Constant-term ring projection $\mathbf{k}[\varepsilon] \to+* \mathbf{k}$. -/
def dualFstHom (k : Type*) [CommRing k] : DualNumber k →+* k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom

/-- Scalar inclusion $\mathbf{k} \to+* \mathbf{k}[\varepsilon]$. -/
def dualInlHom (k : Type*) [CommRing k] : k →+* DualNumber k :=
  TrivSqZeroExt.inlHom k k

@[simp]
theorem dualFstHom_apply {k : Type*} [CommRing k] (x : DualNumber k) :
    dualFstHom k x = x.fst := by rfl

@[simp]
theorem dualInlHom_apply {k : Type*} [CommRing k] (a : k) :
    dualInlHom k a = TrivSqZeroExt.inl a := by rfl

/-- The constant-term projection retracts the scalar inclusion on dual numbers. -/
@[simp]
theorem dualFstHom_comp_dualInlHom (k : Type*) [CommRing k] :
    (dualFstHom k).comp (dualInlHom k) = RingHom.id k :=
  RingHom.ext fun a ↦ by simp

/-- Scaling endomorphism $a + b\varepsilon \mapsto a + (c b)\varepsilon$ on
$\mathbf{k}[\varepsilon]$. -/
def dualScale {k : Type*} [CommRing k] (c : k) : DualNumber k →+* DualNumber k :=
  (TrivSqZeroExt.map (LinearMap.lsmul k k c)).toRingHom

@[simp]
theorem dualScale_fst {k : Type*} [CommRing k] (c : k) (x : DualNumber k) :
    (dualScale c x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ x

@[simp]
theorem dualScale_snd {k : Type*} [CommRing k] (c : k) (x : DualNumber k) :
    (dualScale c x).snd = c * x.snd :=
  TrivSqZeroExt.snd_map _ x

@[simp]
theorem dualScale_one (k : Type*) [CommRing k] :
    dualScale (1 : k) = RingHom.id (DualNumber k) :=
  RingHom.ext fun x ↦ TrivSqZeroExt.ext (by simp) (by simp)

theorem dualScale_mul {k : Type*} [CommRing k] (c₁ c₂ : k) :
    dualScale (c₁ * c₂) = (dualScale c₁).comp (dualScale c₂) :=
  RingHom.ext fun x ↦ TrivSqZeroExt.ext (by simp) (by simp [mul_assoc])

theorem dualScale_zero (k : Type*) [CommRing k] :
    dualScale (0 : k) = (dualInlHom k).comp (dualFstHom k) :=
  RingHom.ext fun x ↦ TrivSqZeroExt.ext (by simp) (by simp)

@[simp]
theorem dualFstHom_comp_dualScale {k : Type*} [CommRing k] (c : k) :
    (dualFstHom k).comp (dualScale c) = dualFstHom k :=
  RingHom.ext fun x ↦ dualScale_fst c x

@[simp]
theorem dualScale_comp_dualInlHom {k : Type*} [CommRing k] (c : k) :
    (dualScale c).comp (dualInlHom k) = dualInlHom k :=
  RingHom.ext fun a ↦ TrivSqZeroExt.ext (by simp) (by simp)

variable {k : Type*} [Field k]

private lemma dual_unit_fst_ne_zero (u : (DualNumber k)ˣ) : u.1.fst ≠ 0 :=
  (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp u.isUnit).ne_zero

private lemma dual_unit_inv_fst (u : (DualNumber k)ˣ) :
    ((↑u⁻¹ : DualNumber k)).fst = (u.1.fst)⁻¹ := by
  have h := congrArg TrivSqZeroExt.fst u.mul_inv
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at h
  exact eq_inv_of_mul_eq_one_right h

private lemma dual_unit_inv_snd (u : (DualNumber k)ˣ) :
    ((↑u⁻¹ : DualNumber k)).snd = -u.1.snd / (u.1.fst ^ 2) := by
  have h := congrArg TrivSqZeroExt.snd u.mul_inv
  simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_one] at h
  have hne : u.1.fst ≠ 0 := dual_unit_fst_ne_zero u
  rw [dual_unit_inv_fst] at h
  field_simp [hne] at h ⊢
  linear_combination h

private lemma dual_bloch_fst_ne_zero (z : Ring.BlochFlat (DualNumber k)) : z.1.fst ≠ 0 :=
  (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp z.2.isUnit).ne_zero

private lemma dual_bloch_one_sub_fst_ne_zero (z : Ring.BlochFlat (DualNumber k)) :
    1 - z.1.fst ≠ 0 := by
  have h := (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp z.2.isUnit_one_sub).ne_zero
  simpa using h

private lemma dual_bloch_fst_ne_one (z : Ring.BlochFlat (DualNumber k)) : z.1.fst ≠ 1 :=
  fun h ↦ dual_bloch_one_sub_fst_ne_zero z (by rw [h, sub_self])

/-- Construct the dilogarithmic dual number $a + b\varepsilon \in \mathbf{k}[\varepsilon]^\flat$
for $a \in \mathbf{k} \setminus \{0, 1\}$ and $b \in \mathbf{k}$. -/
def dualBloch (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) : Ring.BlochFlat (DualNumber k) :=
  ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr b, by
    rw [Ring.isDilogUnit_iff_isUnit_and_isUnit_one_sub, TrivSqZeroExt.isUnit_iff_isUnit_fst,
      TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact ⟨by simp [isUnit_iff_ne_zero, ha0],
      by simp [isUnit_iff_ne_zero, sub_ne_zero.mpr (Ne.symm ha1)]⟩⟩

@[simp]
theorem dualBloch_fst (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    (dualBloch a ha0 ha1 b).1.fst = a := by simp [dualBloch]

@[simp]
theorem dualBloch_snd (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    (dualBloch a ha0 ha1 b).1.snd = b := by simp [dualBloch]

private lemma dualBloch_eta (z : Ring.BlochFlat (DualNumber k)) :
    z = dualBloch z.1.fst (dual_bloch_fst_ne_zero z) (dual_bloch_fst_ne_one z) z.1.snd :=
  Subtype.ext (TrivSqZeroExt.inl_fst_add_inr_snd_eq z.1).symm

private lemma dualBloch_map_scale (c a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    Ring.BlochFlat.map (dualScale c) (dualBloch a ha0 ha1 b) =
      dualBloch a ha0 ha1 (c * b) := by
  apply Subtype.ext; apply TrivSqZeroExt.ext <;> simp

private lemma blochInv_dual_fst (z : Ring.BlochFlat (DualNumber k)) :
    (blochInv z).1.fst = z.1.fst⁻¹ := by
  rw [blochInv_val, dual_unit_inv_fst, Ring.coe_unitOfBlochFlat]

private lemma blochInv_dual_snd (z : Ring.BlochFlat (DualNumber k)) :
    (blochInv z).1.snd = -z.1.snd / z.1.fst ^ 2 := by
  rw [blochInv_val, dual_unit_inv_snd, Ring.coe_unitOfBlochFlat]

private lemma blochDiv_dual_fst (z₁ z₂ : Ring.BlochFlat (DualNumber k))
    (h : IsUnit (z₁.1 - z₂.1)) :
    (blochDiv z₁ z₂ h).1.fst = z₂.1.fst / z₁.1.fst := by
  rw [blochDiv_val, TrivSqZeroExt.fst_mul, dual_unit_inv_fst, Ring.coe_unitOfBlochFlat,
    div_eq_mul_inv]

private lemma blochDiv_dual_snd (z₁ z₂ : Ring.BlochFlat (DualNumber k))
    (h : IsUnit (z₁.1 - z₂.1)) :
    (blochDiv z₁ z₂ h).1.snd = (z₂.1.snd * z₁.1.fst - z₂.1.fst * z₁.1.snd) / z₁.1.fst ^ 2 := by
  have ha0 : z₁.1.fst ≠ 0 := dual_bloch_fst_ne_zero z₁
  rw [blochDiv_val, DualNumber.snd_mul, dual_unit_inv_fst, dual_unit_inv_snd,
    Ring.coe_unitOfBlochFlat]
  field_simp [ha0]; ring

private lemma blochOneSubDiv_dual_fst (z₁ z₂ : Ring.BlochFlat (DualNumber k))
    (h : IsUnit (z₁.1 - z₂.1)) :
    (blochOneSubDiv z₁ z₂ h).1.fst = (1 - z₂.1.fst) / (1 - z₁.1.fst) := by
  rw [blochOneSubDiv_val, TrivSqZeroExt.fst_mul, dual_unit_inv_fst, Ring.coe_oneSubUnitOfBlochFlat]
  simp [div_eq_mul_inv]

private lemma blochOneSubDiv_dual_snd (z₁ z₂ : Ring.BlochFlat (DualNumber k))
    (h : IsUnit (z₁.1 - z₂.1)) :
    (blochOneSubDiv z₁ z₂ h).1.snd =
      ((1 - z₂.1.fst) * z₁.1.snd - (1 - z₁.1.fst) * z₂.1.snd) / (1 - z₁.1.fst) ^ 2 := by
  have h1a : 1 - z₁.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z₁
  rw [blochOneSubDiv_val, DualNumber.snd_mul, dual_unit_inv_fst, dual_unit_inv_snd,
    Ring.coe_oneSubUnitOfBlochFlat]
  simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_one, zero_sub]
  field_simp [h1a]; ring

private lemma blochCrossRatio_dual_fst (z₁ z₂ : Ring.BlochFlat (DualNumber k))
    (h : IsUnit (z₁.1 - z₂.1)) :
    (blochCrossRatio z₁ z₂ h).1.fst =
      (z₁.1.fst * (1 - z₂.1.fst)) / (z₂.1.fst * (1 - z₁.1.fst)) := by
  have h1a : 1 - z₁.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z₁
  have hc0 : z₂.1.fst ≠ 0 := dual_bloch_fst_ne_zero z₂
  rw [blochCrossRatio_val]
  simp only [TrivSqZeroExt.fst_mul, dual_unit_inv_fst, Ring.coe_oneSubUnitOfBlochFlat,
    Ring.coe_unitOfBlochFlat, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
  field_simp [h1a, hc0]

private lemma blochCrossRatio_dual_snd (z₁ z₂ : Ring.BlochFlat (DualNumber k))
    (h : IsUnit (z₁.1 - z₂.1)) :
    (blochCrossRatio z₁ z₂ h).1.snd =
      (z₂.1.fst * (1 - z₂.1.fst) * z₁.1.snd - z₁.1.fst * (1 - z₁.1.fst) * z₂.1.snd) /
        (z₂.1.fst ^ 2 * (1 - z₁.1.fst) ^ 2) := by
  have h1a : 1 - z₁.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z₁
  have hc0 : z₂.1.fst ≠ 0 := dual_bloch_fst_ne_zero z₂
  rw [blochCrossRatio_val]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, dual_unit_inv_fst, dual_unit_inv_snd,
    Ring.coe_oneSubUnitOfBlochFlat, Ring.coe_unitOfBlochFlat, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, zero_sub]
  field_simp [h1a, hc0]; ring

variable (k) in
/-- The tangent kernel $\widetilde{T}P(\mathbf{k}) = \ker(P_{\mathbf{k}[\varepsilon]} \to
P_{\mathbf{k}})$ of the constant-term projection. -/
@[expose] def TildeTP : Type _ :=
  (preBlochMap (dualFstHom k)).ker

/-- Additive commutative group structure on $\widetilde{T}P(\mathbf{k})$. -/
instance instAddCommGroupTildeTP : AddCommGroup (TildeTP k) :=
  inferInstanceAs (AddCommGroup (preBlochMap (dualFstHom k)).ker)

/-- Canonical inclusion homomorphism $\widetilde{T}P(\mathbf{k}) \hookrightarrow
P_{\mathbf{k}[\varepsilon]}$. -/
def tildeTPSubtype : TildeTP k →+ PreBloch (DualNumber k) :=
  (preBlochMap (dualFstHom k)).ker.subtype

/-- Splitting retraction $\sigma : P_{\mathbf{k}[\varepsilon]} \to+ \widetilde{T}P(\mathbf{k})$
sending $\{a + b\varepsilon\} \mapsto \{a + b\varepsilon\} - \{a\}$ (`eqn_tangent_generators`). -/
def sigmaTP : PreBloch (DualNumber k) →+ TildeTP k where
  toFun x :=
    ⟨x - preBlochMap (dualInlHom k) (preBlochMap (dualFstHom k) x), by
      rw [AddMonoidHom.mem_ker, map_sub, ← AddMonoidHom.comp_apply, ← preBlochMap_comp,
        dualFstHom_comp_dualInlHom, preBlochMap_id, AddMonoidHom.id_apply, sub_self]⟩
  map_zero' := Subtype.ext (by change 0 - preBlochMap _ (preBlochMap _ 0) = 0; simp)
  map_add' x y := Subtype.ext (by
    change (x + y) - preBlochMap _ (preBlochMap _ (x + y)) =
      (x - preBlochMap _ (preBlochMap _ x)) + (y - preBlochMap _ (preBlochMap _ y))
    simp only [map_add]; abel)

/-- Underlying value of `sigmaTP x` in $P_{\mathbf{k}[\varepsilon]}$. -/
theorem sigmaTP_val (x : PreBloch (DualNumber k)) :
    tildeTPSubtype (sigmaTP x) =
      x - preBlochMap (dualInlHom k) (preBlochMap (dualFstHom k) x) := by
  rfl

/-- The splitting retraction $\sigma$ satisfies $\sigma \circ \iota = \mathrm{id}$ on
$\widetilde{T}P(\mathbf{k})$. -/
@[simp]
theorem sigmaTP_comp_subtype :
    (sigmaTP (k := k)).comp tildeTPSubtype = AddMonoidHom.id (TildeTP k) := by
  ext x
  apply Subtype.ext
  change x.1 - preBlochMap (dualInlHom k) (preBlochMap (dualFstHom k) x.1) = x.1
  rw [x.2, map_zero, sub_zero]

/-- Surjectivity of $P_{\mathbf{k}[\varepsilon]} \to P_{\mathbf{k}}$ in the split short exact
sequence. -/
theorem preBlochMap_dualFstHom_surjective :
    Function.Surjective (preBlochMap (dualFstHom k)) := fun y ↦
  ⟨preBlochMap (dualInlHom k) y, by
    rw [← AddMonoidHom.comp_apply, ← preBlochMap_comp, dualFstHom_comp_dualInlHom, preBlochMap_id]
    rfl⟩

/-- Surjectivity of the splitting retraction $\sigma : P_{\mathbf{k}[\varepsilon]} \to+
\widetilde{T}P(\mathbf{k})$. -/
theorem sigmaTP_surjective : Function.Surjective (sigmaTP (k := k)) := fun x ↦
  ⟨tildeTPSubtype x, DFunLike.congr_fun sigmaTP_comp_subtype x⟩

/-- On a generator $\{a + b\varepsilon\}$, $\sigma(\{a + b\varepsilon\}) = \{a + b\varepsilon\} -
\{a\}$ inside $P_{\mathbf{k}[\varepsilon]}$. -/
theorem sigmaTP_preBlochGen_val (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    tildeTPSubtype (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b))) =
      preBlochGen (dualBloch a ha0 ha1 b) - preBlochGen (dualBloch a ha0 ha1 0) := by
  rw [sigmaTP_val, preBlochMap_preBlochGen, preBlochMap_preBlochGen]
  congr 2; apply Subtype.ext; apply TrivSqZeroExt.ext <;> simp

/-- On a constant generator $\{a\} = \{a + 0\varepsilon\}$, $\sigma(\{a\}) = 0$. -/
@[simp]
theorem sigmaTP_preBlochGen_zero (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    sigmaTP (preBlochGen (dualBloch a ha0 ha1 0)) = 0 :=
  Subtype.ext (by
    change tildeTPSubtype (sigmaTP (preBlochGen (dualBloch a ha0 ha1 0))) = 0
    rw [sigmaTP_preBlochGen_val, sub_self])

/-- Scaling endomorphism on $\widetilde{T}P(\mathbf{k})$ induced by $a + b\varepsilon \mapsto
a + (c b)\varepsilon$. -/
def tildeTPScale (c : k) : TildeTP k →+ TildeTP k where
  toFun x :=
    ⟨preBlochMap (dualScale c) x.1, by
      rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, ← preBlochMap_comp,
        dualFstHom_comp_dualScale]
      exact x.2⟩
  map_zero' := Subtype.ext (by change preBlochMap (dualScale c) 0 = 0; simp)
  map_add' x y := Subtype.ext (by
    change preBlochMap (dualScale c) (x.1 + y.1) =
      preBlochMap (dualScale c) x.1 + preBlochMap (dualScale c) y.1
    exact map_add _ _ _)

/-- Compatibility of `tildeTPScale` with the retraction `sigmaTP`. -/
theorem tildeTPScale_sigmaTP (c : k) (x : PreBloch (DualNumber k)) :
    tildeTPScale c (sigmaTP x) = sigmaTP (preBlochMap (dualScale c) x) := by
  apply Subtype.ext
  change preBlochMap (dualScale c) (x - preBlochMap (dualInlHom k)
      (preBlochMap (dualFstHom k) x)) =
    preBlochMap (dualScale c) x -
      preBlochMap (dualInlHom k) (preBlochMap (dualFstHom k) (preBlochMap (dualScale c) x))
  rw [map_sub, ← AddMonoidHom.comp_apply (preBlochMap (dualScale c)), ← preBlochMap_comp,
    dualScale_comp_dualInlHom, ← AddMonoidHom.comp_apply (preBlochMap (dualFstHom k)),
    ← preBlochMap_comp, dualFstHom_comp_dualScale]

/-- Action of `tildeTPScale c` on tangent generators:
$c \cdot \sigma(\{a + b\varepsilon\}) = \sigma(\{a + c b\varepsilon\})$. -/
@[simp]
theorem tildeTPScale_sigmaTP_gen (c a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    tildeTPScale c (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b))) =
      sigmaTP (preBlochGen (dualBloch a ha0 ha1 (c * b))) := by
  rw [tildeTPScale_sigmaTP, preBlochMap_preBlochGen, dualBloch_map_scale]

/-! #### The obstruction homomorphism $\mu : \widetilde{T}P(\mathbf{k}) \to
\Lambda^2 \mathbf{k}^+$ (`main.tex:1596-1598`) -/

/-- Logarithmic unit homomorphism $(a + b\varepsilon) \mapsto b/a$ from
$(\mathbf{k}[\varepsilon])^\times$ to `Multiplicative k`. -/
private def dualLogHom : (DualNumber k)ˣ →* Multiplicative k where
  toFun u := Multiplicative.ofAdd (u.1.snd / u.1.fst)
  map_one' := by simp
  map_mul' u v := by
    change Multiplicative.ofAdd ((u.1 * v.1).snd / (u.1 * v.1).fst) =
      Multiplicative.ofAdd (u.1.snd / u.1.fst) * Multiplicative.ofAdd (v.1.snd / v.1.fst)
    rw [← ofAdd_add]; congr 1
    have hu : u.1.fst ≠ 0 := dual_unit_fst_ne_zero u
    have hv : v.1.fst ≠ 0 := dual_unit_fst_ne_zero v
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul]
    field_simp [hu, hv]; ring

private lemma dualLogHom_neg (u : (DualNumber k)ˣ) : dualLogHom (-u) = dualLogHom u := by
  have h1 : dualLogHom (-1 : (DualNumber k)ˣ) = 1 := by
    change Multiplicative.ofAdd ((-1 : DualNumber k).snd / (-1 : DualNumber k).fst) = 1; simp
  have h : -u = (-1 : (DualNumber k)ˣ) * u := Units.ext (by simp)
  rw [h, map_mul, h1, one_mul]

/-- Auxiliary homomorphism $P_{\mathbf{k}[\varepsilon]} \to+ \Lambda^2 \mathbf{k}^+$ sending
$\{a + b\varepsilon\} \mapsto \frac{b}{a} \wedge \frac{b}{1 - a}$. -/
private def muRaw : PreBloch (DualNumber k) →+ Wedge2 (Multiplicative k) :=
  liftPreBloch
    (fun z ↦ wedge2 (dualLogHom (Ring.oneSubUnitOfBlochFlat z))
      (dualLogHom (Ring.unitOfBlochFlat z)))
    (fun z ↦ by
      simp only [blochInv, Ring.unitOfBlochFlat_ofAddEqOne, Ring.oneSubUnitOfBlochFlat_ofAddEqOne,
        map_mul, dualLogHom_neg, map_inv, wedge2_mul_left, wedge2_inv_left, wedge2_inv_right,
        wedge2_self, neg_zero, add_zero, add_neg_cancel])
    (fun z ↦ by
      simp only [blochInv, blochOneSub, Ring.unitOfBlochFlat_ofAddEqOne,
        Ring.oneSubUnitOfBlochFlat_ofAddEqOne, map_mul, dualLogHom_neg, map_inv, wedge2_mul_left,
        wedge2_inv_left, wedge2_inv_right, wedge2_self, neg_zero, add_zero]
      rw [wedge2_swap (dualLogHom (Ring.unitOfBlochFlat z)), sub_self])
    (fun z₁ z₂ h ↦ by
      simp only [blochDiv, blochOneSubDiv, blochCrossRatio, Ring.unitOfBlochFlat_ofAddEqOne,
        Ring.oneSubUnitOfBlochFlat_ofAddEqOne, map_mul, dualLogHom_neg, map_inv,
        wedge2_mul_left, wedge2_mul_right, wedge2_inv_left, wedge2_inv_right, wedge2_self,
        neg_zero, add_zero]
      set u₁ := dualLogHom (Ring.unitOfBlochFlat z₁)
      set v₁ := dualLogHom (Ring.oneSubUnitOfBlochFlat z₁)
      set u₂ := dualLogHom (Ring.unitOfBlochFlat z₂)
      set v₂ := dualLogHom (Ring.oneSubUnitOfBlochFlat z₂)
      rw [wedge2_swap u₁ u₂, wedge2_swap u₂ v₂, wedge2_swap u₂ v₁]
      abel)

/-- The exterior obstruction homomorphism
$\mu : \widetilde{T}P(\mathbf{k}) \to+ \mathbf{k}^+ \wedge_{\mathbb{Z}} \mathbf{k}^+$
(`main.tex:1596-1598`). -/
def muMap : TildeTP k →+ Wedge2 (Multiplicative k) :=
  muRaw.comp tildeTPSubtype

private lemma muRaw_dualBloch (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    muRaw (preBlochGen (dualBloch a ha0 ha1 b)) =
      wedge2 (Multiplicative.ofAdd (b / a)) (Multiplicative.ofAdd (b / (1 - a))) := by
  change wedge2 (dualLogHom (Ring.oneSubUnitOfBlochFlat (dualBloch a ha0 ha1 b)))
      (dualLogHom (Ring.unitOfBlochFlat (dualBloch a ha0 ha1 b))) = _
  have h1 : dualLogHom (Ring.unitOfBlochFlat (dualBloch a ha0 ha1 b)) =
      Multiplicative.ofAdd (b / a) := by
    change Multiplicative.ofAdd
      ((Ring.unitOfBlochFlat (dualBloch a ha0 ha1 b) : DualNumber k).snd /
        (Ring.unitOfBlochFlat (dualBloch a ha0 ha1 b) : DualNumber k).fst) = _
    simp
  have h2 : dualLogHom (Ring.oneSubUnitOfBlochFlat (dualBloch a ha0 ha1 b)) =
      (Multiplicative.ofAdd (b / (1 - a)))⁻¹ := by
    change Multiplicative.ofAdd
      ((Ring.oneSubUnitOfBlochFlat (dualBloch a ha0 ha1 b) : DualNumber k).snd /
        (Ring.oneSubUnitOfBlochFlat (dualBloch a ha0 ha1 b) : DualNumber k).fst) = _
    simp only [Ring.coe_oneSubUnitOfBlochFlat, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one,
      dualBloch_snd, zero_sub, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, dualBloch_fst,
      neg_div, ofAdd_neg]
  rw [h1, h2, wedge2_inv_left, wedge2_swap, neg_neg]

/-- Evaluation of $\mu$ on a tangent generator:
$\mu(\{a + b\varepsilon\} - \{a\}) = \frac{b}{a} \wedge \frac{b}{1 - a}$. -/
@[simp]
theorem muMap_sigmaTP_gen (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    muMap (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b))) =
      wedge2 (Multiplicative.ofAdd (b / a)) (Multiplicative.ofAdd (b / (1 - a))) := by
  change muRaw (tildeTPSubtype (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b)))) = _
  rw [sigmaTP_preBlochGen_val, map_sub, muRaw_dualBloch, muRaw_dualBloch]
  simp

/-- Quadratic obstruction identity (`main.tex:1598`):
$\mu(\{a + 2b\varepsilon\} + \{a\} - 2\{a + b\varepsilon\}) =
2\bigl(\frac{b}{a} \wedge \frac{b}{1 - a}\bigr)$. -/
theorem muMap_nk_double (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    muMap (sigmaTP (preBlochGen (dualBloch a ha0 ha1 (2 * b))) -
        (2 : ℤ) • sigmaTP (preBlochGen (dualBloch a ha0 ha1 b))) =
      (2 : ℤ) • wedge2 (Multiplicative.ofAdd (b / a)) (Multiplicative.ofAdd (b / (1 - a))) := by
  rw [map_sub, map_zsmul, muMap_sigmaTP_gen, muMap_sigmaTP_gen]
  have h1 : 2 * b / a = b / a + b / a := by ring
  have h2 : 2 * b / (1 - a) = b / (1 - a) + b / (1 - a) := by ring
  rw [h1, h2, ofAdd_add, ofAdd_add, wedge2_mul_left, wedge2_mul_right, two_zsmul]
  abel

/-! #### The subgroup $N_{\mathbf{k}}$ and the $\mathbf{k}$-vector space $TP(\mathbf{k})$
(`main.tex:1599-1606`) -/

variable (k) in
/-- Generating set for the subgroup $N_{\mathbf{k}} \le \widetilde{T}P(\mathbf{k})$
(`eqn_reln_for_Nk`). -/
def nkRelSet : Set (TildeTP k) :=
  {x | ∃ (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b b' : k),
    x = sigmaTP (preBlochGen (dualBloch a ha0 ha1 (b + b'))) -
        sigmaTP (preBlochGen (dualBloch a ha0 ha1 b)) -
        sigmaTP (preBlochGen (dualBloch a ha0 ha1 b'))}

variable (k) in
/-- Subgroup $N_{\mathbf{k}} \le \widetilde{T}P(\mathbf{k})$ generated by
$\{a + (b + b')\varepsilon\} + \{a\} - \{a + b\varepsilon\} - \{a + b'\varepsilon\}$. -/
def nkSubgroup : AddSubgroup (TildeTP k) :=
  AddSubgroup.closure (nkRelSet k)

/-- In $P_{\mathbf{k}[\varepsilon]}$, each generator of $N_{\mathbf{k}}$ expands to
$\{a + (b + b')\varepsilon\} + \{a\} - \{a + b\varepsilon\} - \{a + b'\varepsilon\}$
(`eqn_reln_for_Nk`). -/
theorem nkRel_val (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b b' : k) :
    tildeTPSubtype
      (sigmaTP (preBlochGen (dualBloch a ha0 ha1 (b + b'))) -
        sigmaTP (preBlochGen (dualBloch a ha0 ha1 b)) -
        sigmaTP (preBlochGen (dualBloch a ha0 ha1 b'))) =
      preBlochGen (dualBloch a ha0 ha1 (b + b')) + preBlochGen (dualBloch a ha0 ha1 0) -
        preBlochGen (dualBloch a ha0 ha1 b) - preBlochGen (dualBloch a ha0 ha1 b') := by
  rw [map_sub, map_sub, sigmaTP_preBlochGen_val, sigmaTP_preBlochGen_val, sigmaTP_preBlochGen_val]
  abel

variable (k) in
/-- The linearized tangent pre-Bloch vector space
$TP(\mathbf{k}) = \widetilde{T}P(\mathbf{k}) / N_{\mathbf{k}}$. -/
@[expose] def TP : Type _ :=
  TildeTP k ⧸ nkSubgroup k

/-- Additive commutative group structure on $TP(\mathbf{k})$. -/
instance instAddCommGroupTP : AddCommGroup (TP k) :=
  inferInstanceAs (AddCommGroup (TildeTP k ⧸ nkSubgroup k))

/-- Canonical quotient homomorphism $\widetilde{T}P(\mathbf{k}) \to+ TP(\mathbf{k})$. -/
def mkTP : TildeTP k →+ TP k :=
  QuotientAddGroup.mk' (nkSubgroup k)

/-- Generator $[a + b\varepsilon] := \overline{\sigma(\{a + b\varepsilon\})}$ in
$TP(\mathbf{k})$. -/
def tpGen (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) : TP k :=
  mkTP (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b)))

/-- Definitional unfolding of `tpGen`. -/
lemma tpGen_def (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    tpGen a ha0 ha1 b = mkTP (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b))) := by
  rfl

/-- Two additive homomorphisms out of $TP(\mathbf{k})$ agree if they agree on all generators
`tpGen a ha0 ha1 b`. -/
theorem hom_ext_TP_add {M : Type*} [AddCommGroup M] ⦃φ ψ : TP k →+ M⦄
    (h : ∀ (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k),
      φ (tpGen a ha0 ha1 b) = ψ (tpGen a ha0 ha1 b)) : φ = ψ := by
  apply QuotientAddGroup.addMonoidHom_ext
  ext x
  obtain ⟨y, rfl⟩ := sigmaTP_surjective x
  have hcomp : (φ.comp mkTP).comp sigmaTP = (ψ.comp mkTP).comp sigmaTP :=
    hom_ext_preBloch fun z ↦ by
      rw [dualBloch_eta z]
      exact h z.1.fst (dual_bloch_fst_ne_zero z) (dual_bloch_fst_ne_one z) z.1.snd
  exact DFunLike.congr_fun hcomp y

/-- In $TP(\mathbf{k})$, the constant tangent generator vanishes: `tpGen a ha0 ha1 0 = 0`. -/
@[simp]
theorem tpGen_zero (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    tpGen a ha0 ha1 0 = 0 := by
  rw [tpGen_def, sigmaTP_preBlochGen_zero, map_zero]

/-- Additivity in the $\varepsilon$-coefficient in $TP(\mathbf{k})$ (`main.tex:1604-1606`). -/
theorem tpGen_add (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b b' : k) :
    tpGen a ha0 ha1 (b + b') = tpGen a ha0 ha1 b + tpGen a ha0 ha1 b' := by
  rw [← sub_eq_zero, ← sub_sub, tpGen_def, tpGen_def, tpGen_def, ← map_sub, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨a, ha0, ha1, b, b', rfl⟩)

/-- Negation in the $\varepsilon$-coefficient in $TP(\mathbf{k})$ (`main.tex:1755-1773`). -/
theorem tpGen_neg (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    tpGen a ha0 ha1 (-b) = -tpGen a ha0 ha1 b := by
  have h := tpGen_add a ha0 ha1 b (-b)
  rw [add_neg_cancel, tpGen_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Scalar action endomorphism on $TP(\mathbf{k})$ induced by `tildeTPScale c`. -/
def tpScale (c : k) : TP k →+ TP k :=
  QuotientAddGroup.lift (nkSubgroup k) (mkTP.comp (tildeTPScale c))
    ((AddSubgroup.closure_le _).2 (by
      rintro x ⟨a, ha0, ha1, b, b', rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      simp only [map_sub, tildeTPScale_sigmaTP_gen, mul_add]
      rw [← map_sub, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure ⟨a, ha0, ha1, c * b, c * b', rfl⟩)))

@[simp]
theorem tpScale_tpGen (c a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    tpScale c (tpGen a ha0 ha1 b) = tpGen a ha0 ha1 (c * b) := by
  change mkTP (tildeTPScale c (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b)))) = _
  rw [tildeTPScale_sigmaTP_gen, tpGen_def]

/-- Genuine $\mathbf{k}$-vector space structure on $TP(\mathbf{k})$ induced by scaling the
$\varepsilon$-coefficient (`main.tex:1589-1606`). -/
instance instModuleTP : Module k (TP k) where
  smul c x := tpScale c x
  one_smul x := DFunLike.congr_fun
    (hom_ext_TP_add (φ := tpScale (1 : k)) (ψ := AddMonoidHom.id (TP k))
      fun a ha0 ha1 b ↦ by simp) x
  mul_smul c₁ c₂ x := DFunLike.congr_fun
    (hom_ext_TP_add (φ := tpScale (c₁ * c₂)) (ψ := (tpScale c₁).comp (tpScale c₂))
      fun a ha0 ha1 b ↦ by simp [mul_assoc]) x
  smul_zero c := map_zero (tpScale c)
  smul_add c x y := map_add (tpScale c) x y
  add_smul c₁ c₂ x := DFunLike.congr_fun
    (hom_ext_TP_add (φ := tpScale (c₁ + c₂)) (ψ := tpScale c₁ + tpScale c₂)
      fun a ha0 ha1 b ↦ by
        simp only [tpScale_tpGen, AddMonoidHom.add_apply, add_mul, tpGen_add]) x
  zero_smul x := DFunLike.congr_fun
    (hom_ext_TP_add (φ := tpScale (0 : k)) (ψ := 0) fun a ha0 ha1 b ↦ by simp) x

/-- Scalar multiplication on generators of $TP(\mathbf{k})$:
$c \cdot [a + b\varepsilon] = [a + c b\varepsilon]$. -/
@[simp]
theorem tpGen_smul (c a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    c • tpGen a ha0 ha1 b = tpGen a ha0 ha1 (c * b) := by
  exact tpScale_tpGen c a ha0 ha1 b

/-- Two $\mathbf{k}$-linear maps out of $TP(\mathbf{k})$ agree if they agree on all generators
`tpGen a ha0 ha1 b`. -/
theorem hom_ext_TP {V : Type*} [AddCommGroup V] [Module k V] ⦃φ ψ : TP k →ₗ[k] V⦄
    (h : ∀ (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k),
      φ (tpGen a ha0 ha1 b) = ψ (tpGen a ha0 ha1 b)) : φ = ψ :=
  LinearMap.toAddMonoidHom_injective (hom_ext_TP_add h)

end TangentPreBloch

/-! ### Section 10.3: Proposition `prop_5_term_dilog_to_infinitesimal_dilog`
($\beta(\mathbf{k}) \simeq_{\mathbf{k}} TP(\mathbf{k})$) -/

section DeformationIso

variable {k : Type*} [Field k]

private def phiRaw (a : k) : TP k :=
  by classical
    exact if h : a ≠ 0 ∧ a ≠ 1 then tpGen a h.1 h.2 (a * (1 - a)) else 0

private lemma phiRaw_zero : phiRaw (0 : k) = 0 := by classical simp [phiRaw]
private lemma phiRaw_one : phiRaw (1 : k) = 0 := by classical simp [phiRaw]

private lemma phiRaw_of_ne {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    phiRaw a = tpGen a ha0 ha1 (a * (1 - a)) := by classical simp [phiRaw, ha0, ha1]

/-- The $\mathbf{k}$-linear homomorphism $\varphi : \beta(\mathbf{k}) \to_{\mathbf{k}}
TP(\mathbf{k})$ sending $[a] \mapsto \{a + a(1 - a)\varepsilon\} - \{a\}$
(`eqn_isom_tangent_space_derivations`, `main.tex:1640-1773`). -/
def phiTP : CathelineauBeta k →ₗ[k] TP k :=
  liftBeta phiRaw phiRaw_zero phiRaw_one (fun a b ha0 ha1 hb0 ↦ by
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    by_cases hb1 : b = 1
    · subst hb1
      have hainv0 : a⁻¹ ≠ 0 := inv_ne_zero ha0
      have hainv1 : a⁻¹ ≠ 1 := fun h ↦ ha1 (by rw [← inv_inv a, h, inv_one])
      have hdiv0 : (1 - 1 : k) / (1 - a) = 0 := by simp
      rw [one_div, hdiv0, phiRaw_one, phiRaw_zero, smul_zero, add_zero, sub_zero,
        phiRaw_of_ne ha0 ha1, phiRaw_of_ne hainv0 hainv1, tpGen_smul]
      set u := dualBloch a ha0 ha1 (a * (1 - a))
      have hinv_eq : blochInv u = dualBloch a⁻¹ hainv0 hainv1 (a * (a⁻¹ * (1 - a⁻¹))) := by
        apply Subtype.ext; apply TrivSqZeroExt.ext
        · rw [blochInv_dual_fst, dualBloch_fst, dualBloch_fst]
        · rw [blochInv_dual_snd, dualBloch_fst, dualBloch_snd, dualBloch_snd]
          field_simp [ha0]; ring
      have hrel := congrArg (mkTP.comp sigmaTP) (preBlochGen_inv u)
      rw [map_add, map_zero, hinv_eq] at hrel; exact hrel
    · by_cases hab : a = b
      · subst hab
        rw [div_self ha0, div_self h1a, phiRaw_one, smul_zero, smul_zero, sub_self,
          add_zero, add_zero]
      · have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
        have hba0 : b / a ≠ 0 := div_ne_zero hb0 ha0
        have hba1 : b / a ≠ 1 := fun h ↦ hab ((div_eq_one_iff_eq ha0).mp h).symm
        have h1ba0 : (1 - b) / (1 - a) ≠ 0 := div_ne_zero h1b h1a
        have h1ba1 : (1 - b) / (1 - a) ≠ 1 := fun h ↦
          hab (by linear_combination (div_eq_one_iff_eq h1a).mp h)
        rw [phiRaw_of_ne ha0 ha1, phiRaw_of_ne hb0 hb1, phiRaw_of_ne hba0 hba1,
          phiRaw_of_ne h1ba0 h1ba1, tpGen_smul, tpGen_smul]
        set u := dualBloch a ha0 ha1 (a * (1 - a))
        set v := dualBloch b hb0 hb1 (b * (1 - b))
        have huv : IsUnit (u.1 - v.1) := by
          rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
          simp only [u, v, TrivSqZeroExt.fst_sub, dualBloch_fst]
          exact (sub_ne_zero.mpr hab).isUnit
        have hdiv : blochDiv u v huv =
            dualBloch (b / a) hba0 hba1 (a * (b / a * (1 - b / a))) := by
          apply Subtype.ext; apply TrivSqZeroExt.ext
          · rw [blochDiv_dual_fst, dualBloch_fst, dualBloch_fst, dualBloch_fst]
          · rw [blochDiv_dual_snd, dualBloch_fst, dualBloch_fst, dualBloch_snd, dualBloch_snd,
              dualBloch_snd]; field_simp [ha0]; ring
        have hos : blochOneSubDiv u v huv =
            dualBloch ((1 - b) / (1 - a)) h1ba0 h1ba1
              (-((1 - a) * ((1 - b) / (1 - a) * (1 - (1 - b) / (1 - a))))) := by
          apply Subtype.ext; apply TrivSqZeroExt.ext
          · rw [blochOneSubDiv_dual_fst, dualBloch_fst, dualBloch_fst, dualBloch_fst]
          · rw [blochOneSubDiv_dual_snd, dualBloch_fst, dualBloch_fst, dualBloch_snd,
              dualBloch_snd, dualBloch_snd]; field_simp [h1a]; ring
        have hcr0 : (a * (1 - b)) / (b * (1 - a)) ≠ 0 :=
          div_ne_zero (mul_ne_zero ha0 h1b) (mul_ne_zero hb0 h1a)
        have hcr1 : (a * (1 - b)) / (b * (1 - a)) ≠ 1 := fun h ↦
          hab (by linear_combination (div_eq_one_iff_eq (mul_ne_zero hb0 h1a)).mp h)
        have hcr : blochCrossRatio u v huv =
            dualBloch ((a * (1 - b)) / (b * (1 - a))) hcr0 hcr1 0 := by
          apply Subtype.ext; apply TrivSqZeroExt.ext
          · rw [blochCrossRatio_dual_fst, dualBloch_fst, dualBloch_fst, dualBloch_fst]
          · rw [blochCrossRatio_dual_snd, dualBloch_fst, dualBloch_fst, dualBloch_snd,
              dualBloch_snd, dualBloch_snd]; field_simp [hb0, h1a]; ring
        have hfive := congrArg (mkTP.comp sigmaTP) (preBlochGen_five_term u v huv)
        rw [map_add, map_sub, map_add, map_sub, map_zero, hdiv, hos, hcr] at hfive
        change tpGen a ha0 ha1 (a * (1 - a)) - tpGen b hb0 hb1 (b * (1 - b)) +
            tpGen (b / a) hba0 hba1 (a * (b / a * (1 - b / a))) -
            tpGen ((1 - b) / (1 - a)) h1ba0 h1ba1
              (-((1 - a) * ((1 - b) / (1 - a) * (1 - (1 - b) / (1 - a))))) +
            tpGen ((a * (1 - b)) / (b * (1 - a))) hcr0 hcr1 0 = 0 at hfive
        rw [tpGen_neg, tpGen_zero, sub_neg_eq_add, add_zero] at hfive
        exact hfive)

/-- Evaluation of $\varphi : \beta(\mathbf{k}) \to_{\mathbf{k}} TP(\mathbf{k})$ on a generator
$[a]$ for $a \in \mathbf{k} \setminus \{0, 1\}$. -/
theorem phiTP_betaGen {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    phiTP (betaGen a) = tpGen a ha0 ha1 (a * (1 - a)) := by
  rw [phiTP, liftBeta_betaGen, phiRaw_of_ne ha0 ha1]

private lemma betaGen_five_term_coeff [CharZero k] {a c : k}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hc0 : c ≠ 0) (hac : a ≠ c) :
    (1 / (a * (1 - a))) • betaGen a - (1 / (a - c)) • betaGen (c / a) +
      (1 / (a - c)) • betaGen ((1 - c) / (1 - a)) -
      (c / (a * (a - c))) • betaGen ((a * (1 - c)) / (c * (1 - a))) = 0 := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have hca : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hx0 : c / a ≠ 0 := div_ne_zero hc0 ha0
  have hx1 : c / a ≠ 1 := fun h ↦ hac ((div_eq_one_iff_eq ha0).mp h).symm
  have h4 := betaGen_four_term hx0 hx1 ((1 - c) / (1 - a))
  have harg1 : ((1 - c) / (1 - a)) / (c / a) = (a * (1 - c)) / (c * (1 - a)) := by
    field_simp [ha0, h1a, hc0]
  have harg2 : (1 - (1 - c) / (1 - a)) / (1 - c / a) = -a / (1 - a) := by
    have h1x : 1 - c / a ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    field_simp [ha0, h1a, h1x]; ring
  have hneg : betaGen (-a / (1 - a)) = -(1 - a)⁻¹ • betaGen a := by
    rw [betaGen_one_sub (-a / (1 - a))]
    have hEq : 1 - -a / (1 - a) = (1 - a)⁻¹ := by field_simp [h1a]; ring
    rw [hEq, betaGen_inv h1a, ← betaGen_one_sub a]
  rw [harg1, harg2, hneg, smul_smul] at h4
  have hscale := congrArg (fun x ↦ (-(1 / (a - c))) • x) h4
  simp only [smul_add, smul_sub, smul_smul, smul_zero] at hscale
  have hc_a : -(1 / (a - c)) * ((1 - c / a) * -(1 - a)⁻¹) = 1 / (a * (1 - a)) := by
    field_simp [ha0, h1a, hca]
  have hc_x : -(1 / (a - c)) * (c / a) = -(c / (a * (a - c))) := by field_simp [ha0, hca]
  rw [hc_a, hc_x] at hscale
  simp only [neg_smul, sub_neg_eq_add] at hscale
  abel_nf at hscale ⊢; exact hscale

/-- Raw additive homomorphism $P_{\mathbf{k}[\varepsilon]} \to+ \beta(\mathbf{k})$ sending
$\{a + b\varepsilon\} \mapsto \frac{b}{a(1 - a)} [a]$. -/
def psiRaw [CharZero k] : PreBloch (DualNumber k) →+ CathelineauBeta k :=
  liftPreBloch
    (fun z ↦ (z.1.snd / (z.1.fst * (1 - z.1.fst))) • betaGen z.1.fst)
    (fun z ↦ by
      have ha0 : z.1.fst ≠ 0 := dual_bloch_fst_ne_zero z
      have h1a : 1 - z.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z
      rw [blochInv_dual_fst, blochInv_dual_snd, betaGen_inv ha0, smul_smul, ← add_smul]
      have h1ai : 1 - z.1.fst⁻¹ = -(1 - z.1.fst) / z.1.fst := by field_simp [ha0]; ring
      rw [h1ai]
      have hcoeff : z.1.snd / (z.1.fst * (1 - z.1.fst)) +
          -z.1.snd / z.1.fst ^ 2 / (z.1.fst⁻¹ * (-(1 - z.1.fst) / z.1.fst)) * -z.1.fst⁻¹ = 0 := by
        field_simp [ha0, h1a]; ring
      rw [hcoeff, zero_smul])
    (fun z ↦ by
      have ha0 : z.1.fst ≠ 0 := dual_bloch_fst_ne_zero z
      have h1a : 1 - z.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z
      have h1ai : 1 - z.1.fst⁻¹ = -(1 - z.1.fst) / z.1.fst := by field_simp [ha0]; ring
      rw [blochInv_dual_fst, blochInv_dual_snd, blochOneSub_val, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, zero_sub,
        betaGen_inv ha0, smul_smul, ← betaGen_one_sub z.1.fst, ← sub_smul, h1ai]
      have hcoeff : -z.1.snd / z.1.fst ^ 2 / (z.1.fst⁻¹ * (-(1 - z.1.fst) / z.1.fst)) * -z.1.fst⁻¹ -
          -z.1.snd / ((1 - z.1.fst) * (1 - (1 - z.1.fst))) = 0 := by
        field_simp [ha0, h1a]; ring
      rw [hcoeff, zero_smul])
    (fun z₁ z₂ h ↦ by
      have ha0 : z₁.1.fst ≠ 0 := dual_bloch_fst_ne_zero z₁
      have ha1 : z₁.1.fst ≠ 1 := dual_bloch_fst_ne_one z₁
      have h1a : 1 - z₁.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z₁
      have hc0 : z₂.1.fst ≠ 0 := dual_bloch_fst_ne_zero z₂
      have hc1 : z₂.1.fst ≠ 1 := dual_bloch_fst_ne_one z₂
      have h1c : 1 - z₂.1.fst ≠ 0 := dual_bloch_one_sub_fst_ne_zero z₂
      have hac : z₁.1.fst ≠ z₂.1.fst :=
        sub_ne_zero.mp (by simpa using (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp h).ne_zero)
      rw [blochDiv_dual_fst, blochDiv_dual_snd, blochOneSubDiv_dual_fst, blochOneSubDiv_dual_snd,
        blochCrossRatio_dual_fst, blochCrossRatio_dual_snd]
      revert ha0 ha1 h1a hc0 hc1 h1c hac
      generalize z₁.1.fst = a; generalize z₁.1.snd = b
      generalize z₂.1.fst = c; generalize z₂.1.snd = d
      intro ha0 ha1 h1a hc0 hc1 h1c hac
      have hca : a - c ≠ 0 := sub_ne_zero.mpr hac
      have hca' : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
      have h1 : 1 - c / a = (a - c) / a := by field_simp [ha0]
      have h2 : 1 - (1 - c) / (1 - a) = (c - a) / (1 - a) := by field_simp [h1a]; ring
      have h3 : 1 - a * (1 - c) / (c * (1 - a)) = (c - a) / (c * (1 - a)) := by
        field_simp [hc0, h1a]; ring
      have hcoeff_div : ((d * a - c * b) / a ^ 2) / (c / a * (1 - c / a)) =
          -(b * (1 / (a - c))) + d * (a / (c * (a - c))) := by
        rw [h1]; field_simp [ha0, hc0, hca]; ring
      have hcoeff_os : (((1 - c) * b - (1 - a) * d) / (1 - a) ^ 2) /
          ((1 - c) / (1 - a) * (1 - (1 - c) / (1 - a))) =
          -(b * (1 / (a - c))) + d * ((1 - a) / ((1 - c) * (a - c))) := by
        rw [h2]; field_simp [h1a, h1c, hca, hca']; ring
      have hcoeff_cr : ((c * (1 - c) * b - a * (1 - a) * d) / (c ^ 2 * (1 - a) ^ 2)) /
          (a * (1 - c) / (c * (1 - a)) * (1 - a * (1 - c) / (c * (1 - a)))) =
          -(b * (c / (a * (a - c)))) + d * ((1 - a) / ((1 - c) * (a - c))) := by
        rw [h3]; field_simp [ha0, h1a, hc0, h1c, hca, hca']; ring
      rw [hcoeff_div, hcoeff_os, hcoeff_cr]
      have hinv1 : betaGen (c / a) = -(c / a) • betaGen (a / c) := by
        have hEq : c / a = (a / c)⁻¹ := by field_simp [ha0, hc0]
        rw [hEq, betaGen_inv (div_ne_zero ha0 hc0), ← hEq]
      have hinv2 : betaGen ((1 - c) / (1 - a)) =
          -((1 - c) / (1 - a)) • betaGen ((1 - a) / (1 - c)) := by
        have hEq : (1 - c) / (1 - a) = ((1 - a) / (1 - c))⁻¹ := by field_simp [h1a, h1c]
        rw [hEq, betaGen_inv (div_ne_zero h1a h1c), ← hEq]
      have hinv3 : betaGen ((a * (1 - c)) / (c * (1 - a))) =
          -((a * (1 - c)) / (c * (1 - a))) • betaGen ((c * (1 - a)) / (a * (1 - c))) := by
        have hEq : (a * (1 - c)) / (c * (1 - a)) = ((c * (1 - a)) / (a * (1 - c)))⁻¹ := by
          field_simp [ha0, h1a, hc0, h1c]
        rw [hEq, betaGen_inv (div_ne_zero (mul_ne_zero hc0 h1a) (mul_ne_zero ha0 h1c)), ← hEq]
      have hzero : b • ((1 / (a * (1 - a))) • betaGen a - (1 / (a - c)) • betaGen (c / a) +
            (1 / (a - c)) • betaGen ((1 - c) / (1 - a)) -
            (c / (a * (a - c))) • betaGen ((a * (1 - c)) / (c * (1 - a)))) +
          (-d) • ((1 / (c * (1 - c))) • betaGen c - (1 / (c - a)) • betaGen (a / c) +
            (1 / (c - a)) • betaGen ((1 - a) / (1 - c)) -
            (a / (c * (c - a))) • betaGen ((c * (1 - a)) / (a * (1 - c)))) = 0 := by
        rw [betaGen_five_term_coeff ha0 ha1 hc0 hac,
          betaGen_five_term_coeff hc0 hc1 ha0 (Ne.symm hac), smul_zero, smul_zero, add_zero]
      have hs1 : (d * (a / (c * (a - c)))) • betaGen (c / a) =
          (d * (1 / (c - a))) • betaGen (a / c) := by
        rw [hinv1, smul_smul]; congr 1; field_simp [ha0, hc0, hca, hca']; ring
      have hs2 : (d * ((1 - a) / ((1 - c) * (a - c)))) • betaGen ((1 - c) / (1 - a)) =
          (d * (1 / (c - a))) • betaGen ((1 - a) / (1 - c)) := by
        rw [hinv2, smul_smul]; congr 1; field_simp [h1a, h1c, hca, hca']; ring
      have hs3 : (d * ((1 - a) / ((1 - c) * (a - c)))) •
            betaGen ((a * (1 - c)) / (c * (1 - a))) =
          (d * (a / (c * (c - a)))) • betaGen ((c * (1 - a)) / (a * (1 - c))) := by
        rw [hinv3, smul_smul]; congr 1; field_simp [ha0, h1a, hc0, h1c, hca, hca']; ring
      have hba : b / (a * (1 - a)) = b * (1 / (a * (1 - a))) := by ring
      have hdc : d / (c * (1 - c)) = d * (1 / (c * (1 - c))) := by ring
      rw [hba, hdc]
      simp only [add_smul, neg_smul, hs1, hs2, hs3]
      simp only [smul_add, smul_sub, smul_smul, neg_mul, neg_smul] at hzero
      abel_nf at hzero ⊢; exact hzero)

/-- Evaluation of `psiRaw` on a generator $\{z\} \in P_{\mathbf{k}[\varepsilon]}$. -/
@[simp]
theorem psiRaw_preBlochGen [CharZero k] (z : Ring.BlochFlat (DualNumber k)) :
    psiRaw (preBlochGen z) = (z.1.snd / (z.1.fst * (1 - z.1.fst))) • betaGen z.1.fst :=
  liftPreBloch_preBlochGen _ _ _ _ z

private def psiTPAdd [CharZero k] : TP k →+ CathelineauBeta k :=
  QuotientAddGroup.lift (nkSubgroup k) (psiRaw.comp tildeTPSubtype)
    ((AddSubgroup.closure_le _).2 (by
      rintro x ⟨a, ha0, ha1, b, b', rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, nkRel_val,
        map_sub, map_sub, map_add, psiRaw_preBlochGen, psiRaw_preBlochGen, psiRaw_preBlochGen,
        psiRaw_preBlochGen]
      simp only [dualBloch_fst, dualBloch_snd, zero_div, zero_smul, add_zero, add_div, add_smul]
      abel))

private lemma psiTPAdd_tpGen [CharZero k] (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    psiTPAdd (tpGen a ha0 ha1 b) = (b / (a * (1 - a))) • betaGen a := by
  change psiRaw (tildeTPSubtype (sigmaTP (preBlochGen (dualBloch a ha0 ha1 b)))) = _
  rw [sigmaTP_preBlochGen_val, map_sub, psiRaw_preBlochGen, psiRaw_preBlochGen]; simp

/-- Explicit two-sided $\mathbf{k}$-linear inverse $\psi : TP(\mathbf{k}) \to_{\mathbf{k}}
\beta(\mathbf{k})$ sending $[a + b\varepsilon] \mapsto \frac{b}{a(1 - a)} [a]$. -/
def psiTP [CharZero k] : TP k →ₗ[k] CathelineauBeta k where
  toAddHom := psiTPAdd.toAddHom
  map_smul' c x := by
    have h : psiTPAdd.comp (tpScale c) =
        (LinearMap.lsmul k (CathelineauBeta k) c).toAddMonoidHom.comp psiTPAdd :=
      hom_ext_TP_add fun a ha0 ha1 b ↦ by
        simp only [AddMonoidHom.comp_apply, tpScale_tpGen, psiTPAdd_tpGen,
          LinearMap.toAddMonoidHom_coe, LinearMap.lsmul_apply, smul_smul, mul_div_assoc]
    change psiTPAdd (tpScale c x) = c • psiTPAdd x
    exact DFunLike.congr_fun h x

/-- Evaluation of $\psi : TP(\mathbf{k}) \to_{\mathbf{k}} \beta(\mathbf{k})$ on a tangent
generator. -/
theorem psiTP_tpGen [CharZero k] (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    psiTP (tpGen a ha0 ha1 b) = (b / (a * (1 - a))) • betaGen a :=
  psiTPAdd_tpGen a ha0 ha1 b

/-- Left inverse identity: $\psi \circ \varphi = \mathrm{id}_{\beta(\mathbf{k})}$. -/
theorem psiTP_comp_phiTP [CharZero k] :
    (psiTP (k := k)).comp phiTP = LinearMap.id :=
  hom_ext_beta fun a ↦ by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases ha1 : a = 1
      · subst ha1; simp
      · have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        rw [LinearMap.comp_apply, LinearMap.id_apply, phiTP_betaGen ha0 ha1, psiTP_tpGen,
          div_self (mul_ne_zero ha0 h1a), one_smul]

/-- Right inverse identity: $\varphi \circ \psi = \mathrm{id}_{TP(\mathbf{k})}$. -/
theorem phiTP_comp_psiTP [CharZero k] :
    (phiTP (k := k)).comp psiTP = LinearMap.id :=
  hom_ext_TP fun a ha0 ha1 b ↦ by
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    rw [LinearMap.comp_apply, LinearMap.id_apply, psiTP_tpGen, map_smul, phiTP_betaGen ha0 ha1,
      tpGen_smul, div_mul_cancel₀ b (mul_ne_zero ha0 h1a)]

/-- Proposition (`prop_5_term_dilog_to_infinitesimal_dilog`): over any field $\mathbf{k}$ of
characteristic $0$, $\varphi : \beta(\mathbf{k}) \xrightarrow{\sim} TP(\mathbf{k})$ is an
isomorphism of $\mathbf{k}$-vector spaces. -/
def phiTPEquiv [CharZero k] : CathelineauBeta k ≃ₗ[k] TP k :=
  LinearEquiv.ofLinearMap phiTP psiTP phiTP_comp_psiTP psiTP_comp_phiTP

@[simp]
theorem phiTPEquiv_apply [CharZero k] (x : CathelineauBeta k) :
    phiTPEquiv x = phiTP x := by rfl

@[simp]
theorem phiTPEquiv_symm_apply [CharZero k] (x : TP k) :
    phiTPEquiv.symm x = psiTP x := by rfl

/-- Bijectivity of $\varphi : \beta(\mathbf{k}) \to_{\mathbf{k}} TP(\mathbf{k})$ over any field
$\mathbf{k}$ of characteristic $0$ (`prop_5_term_dilog_to_infinitesimal_dilog`). -/
theorem prop_5_term_dilog_to_infinitesimal_dilog [CharZero k] :
    Function.Bijective (phiTP (k := k)) :=
  phiTPEquiv.bijective

end DeformationIso

/-! ### Section 10.4: Commutative Triangle into $\mathbf{k} \otimes_{\mathbb{Z}} \mathbf{k}^*$
and Non-Surjectivity Remark (`main.tex:1774-1795`) -/

section CommutativeTriangle

variable {k : Type*} [Field k]

private lemma tmul_neg_one [CharZero k] (c : k) :
    c ⊗ₜ[ℤ] Additive.ofMul (-1 : kˣ) = 0 := by
  have hc : c = (2 : ℤ) • (c / 2) := by
    rw [zsmul_eq_mul, Int.cast_ofNat]; field_simp [two_ne_zero (α := k)]
  rw [hc, TensorProduct.smul_tmul, ← ofMul_zpow (2 : ℤ) (-1 : kˣ)]
  have hsq : (-1 : kˣ) ^ (2 : ℤ) = 1 := Units.ext (by norm_num)
  rw [hsq, ofMul_one, TensorProduct.tmul_zero]

private lemma tmul_neg_unit [CharZero k] (c : k) (u : kˣ) :
    c ⊗ₜ[ℤ] Additive.ofMul (-u) = c ⊗ₜ[ℤ] Additive.ofMul u := by
  have h : -u = (-1 : kˣ) * u := Units.ext (by simp)
  rw [h, ofMul_mul, TensorProduct.tmul_add, tmul_neg_one, zero_add]

private lemma tmul_inv_unit (c : k) (u : kˣ) :
    c ⊗ₜ[ℤ] Additive.ofMul u⁻¹ = -(c ⊗ₜ[ℤ] Additive.ofMul u) := by
  rw [ofMul_inv, TensorProduct.tmul_neg]

private lemma tmul_div_unit (c : k) (u v : kˣ) :
    c ⊗ₜ[ℤ] Additive.ofMul (u / v) =
      c ⊗ₜ[ℤ] Additive.ofMul u - c ⊗ₜ[ℤ] Additive.ofMul v := by
  rw [div_eq_mul_inv, ofMul_mul, TensorProduct.tmul_add, tmul_inv_unit, sub_eq_add_neg]

private def dTensorRaw (a : k) : k ⊗[ℤ] Additive kˣ :=
  by classical
    exact if h : a ≠ 0 ∧ a ≠ 1 then
      a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 a h.1) +
        (1 - a) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (1 - a) (sub_ne_zero.mpr (Ne.symm h.2)))
    else 0

private lemma dTensorRaw_zero : dTensorRaw (0 : k) = 0 := by classical simp [dTensorRaw]
private lemma dTensorRaw_one : dTensorRaw (1 : k) = 0 := by classical simp [dTensorRaw]

private lemma dTensorRaw_of_ne {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    dTensorRaw a = a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 a ha0) +
      (1 - a) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (1 - a) (sub_ne_zero.mpr (Ne.symm ha1))) := by
  classical simp [dTensorRaw, ha0, ha1]

/-- The $\mathbf{k}$-linear map $D : \beta(\mathbf{k}) \to_{\mathbf{k}}
\mathbf{k} \otimes_{\mathbb{Z}} \mathbf{k}^*$ sending $[a] \mapsto a \otimes a + (1 - a) \otimes
(1 - a)$ for $a \in \mathbf{k} \setminus \{0, 1\}$ (`main.tex:1782-1790`). -/
def dTensor [CharZero k] : CathelineauBeta k →ₗ[k] (k ⊗[ℤ] Additive kˣ) :=
  liftBeta dTensorRaw dTensorRaw_zero dTensorRaw_one (fun a b ha0 ha1 hb0 ↦ by
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    by_cases hb1 : b = 1
    · subst hb1
      have hainv0 : a⁻¹ ≠ 0 := inv_ne_zero ha0
      have hainv1 : a⁻¹ ≠ 1 := fun h ↦ ha1 (by rw [← inv_inv a, h, inv_one])
      have h1ai : 1 - a⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hainv1)
      have hdiv0 : (1 - 1 : k) / (1 - a) = 0 := by simp
      rw [one_div, hdiv0, dTensorRaw_one, dTensorRaw_zero, smul_zero, add_zero, sub_zero,
        dTensorRaw_of_ne ha0 ha1, dTensorRaw_of_ne hainv0 hainv1, smul_add,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
      set ua := Units.mk0 a ha0
      set u1a := Units.mk0 (1 - a) h1a
      have hu_inv : Units.mk0 a⁻¹ hainv0 = ua⁻¹ := Units.ext (by simp [ua])
      have hu_1ai : Units.mk0 (1 - a⁻¹) h1ai = -(u1a / ua) := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_neg, Units.val_div_eq_div_val, ua, u1a]
        field_simp [ha0]; ring
      rw [hu_inv, hu_1ai, tmul_inv_unit, tmul_neg_unit, tmul_div_unit]
      have hc1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
      have hc2 : a * (1 - a⁻¹) = -(1 - a) := by field_simp [ha0]; ring
      rw [hc1, hc2]
      have hs1 : a + (-1 + (1 - a)) = 0 := by ring
      have hs2 : 1 - a + -(1 - a) = 0 := by ring
      calc
        a ⊗ₜ[ℤ] Additive.ofMul ua + (1 - a) ⊗ₜ[ℤ] Additive.ofMul u1a +
            (-(1 ⊗ₜ[ℤ] Additive.ofMul ua) +
              ((-(1 - a)) ⊗ₜ[ℤ] Additive.ofMul u1a - (-(1 - a)) ⊗ₜ[ℤ] Additive.ofMul ua))
            = (a + (-1 + (1 - a))) ⊗ₜ[ℤ] Additive.ofMul ua +
                (1 - a + -(1 - a)) ⊗ₜ[ℤ] Additive.ofMul u1a := by
              simp only [TensorProduct.add_tmul, TensorProduct.neg_tmul]; abel
        _ = 0 := by rw [hs1, hs2, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
    · by_cases hab : a = b
      · subst hab
        rw [div_self ha0, div_self h1a, dTensorRaw_one, smul_zero, smul_zero, sub_self,
          add_zero, add_zero]
      · have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
        have hba0 : b / a ≠ 0 := div_ne_zero hb0 ha0
        have hba1 : b / a ≠ 1 := fun h ↦ hab ((div_eq_one_iff_eq ha0).mp h).symm
        have h1ba0 : (1 - b) / (1 - a) ≠ 0 := div_ne_zero h1b h1a
        have h1ba1 : (1 - b) / (1 - a) ≠ 1 := fun h ↦
          hab (by linear_combination (div_eq_one_iff_eq h1a).mp h)
        have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
        rw [dTensorRaw_of_ne ha0 ha1, dTensorRaw_of_ne hb0 hb1, dTensorRaw_of_ne hba0 hba1,
          dTensorRaw_of_ne h1ba0 h1ba1, smul_add, smul_add,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        set ua := Units.mk0 a ha0; set u1a := Units.mk0 (1 - a) h1a
        set ub := Units.mk0 b hb0; set u1b := Units.mk0 (1 - b) h1b
        set uab := Units.mk0 (a - b) hab0
        have h1 : Units.mk0 (b / a) hba0 = ub / ua := Units.ext (by simp [ub, ua])
        have h2 : Units.mk0 (1 - b / a) (sub_ne_zero.mpr (Ne.symm hba1)) = uab / ua := by
          apply Units.ext
          simp only [Units.val_mk0, Units.val_div_eq_div_val, uab, ua]
          field_simp [ha0]
        have h3 : Units.mk0 ((1 - b) / (1 - a)) h1ba0 = u1b / u1a :=
          Units.ext (by simp [u1b, u1a])
        have h4 : Units.mk0 (1 - (1 - b) / (1 - a)) (sub_ne_zero.mpr (Ne.symm h1ba1)) =
            -(uab / u1a) := by
          apply Units.ext
          simp only [Units.val_mk0, Units.val_neg, Units.val_div_eq_div_val, uab, u1a]
          field_simp [h1a]; ring
        rw [h1, h2, h3, h4, tmul_neg_unit, tmul_div_unit, tmul_div_unit, tmul_div_unit,
          tmul_div_unit]
        have hc1 : a * (b / a) = b := mul_div_cancel₀ b ha0
        have hc2 : a * (1 - b / a) = a - b := by field_simp [ha0]
        have hc3 : (1 - a) * ((1 - b) / (1 - a)) = 1 - b := mul_div_cancel₀ (1 - b) h1a
        have hc4 : (1 - a) * (1 - (1 - b) / (1 - a)) = -(a - b) := by field_simp [h1a]; ring
        rw [hc1, hc2, hc3, hc4]
        have hsa : b + (a - b) = a := by ring
        have hs1a : (1 - b) + -(a - b) = 1 - a := by ring
        calc
          a ⊗ₜ[ℤ] Additive.ofMul ua + (1 - a) ⊗ₜ[ℤ] Additive.ofMul u1a -
              (b ⊗ₜ[ℤ] Additive.ofMul ub + (1 - b) ⊗ₜ[ℤ] Additive.ofMul u1b) +
              (b ⊗ₜ[ℤ] Additive.ofMul ub - b ⊗ₜ[ℤ] Additive.ofMul ua +
                ((a - b) ⊗ₜ[ℤ] Additive.ofMul uab - (a - b) ⊗ₜ[ℤ] Additive.ofMul ua)) +
              ((1 - b) ⊗ₜ[ℤ] Additive.ofMul u1b - (1 - b) ⊗ₜ[ℤ] Additive.ofMul u1a +
                ((-(a - b)) ⊗ₜ[ℤ] Additive.ofMul uab - (-(a - b)) ⊗ₜ[ℤ] Additive.ofMul u1a))
              = (a - (b + (a - b))) ⊗ₜ[ℤ] Additive.ofMul ua +
                  ((1 - a) - ((1 - b) + -(a - b))) ⊗ₜ[ℤ] Additive.ofMul u1a := by
                simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.neg_tmul]
                abel
          _ = 0 := by
            rw [hsa, hs1a, sub_self, sub_self, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
              add_zero])

/-- Evaluation of $D : \beta(\mathbf{k}) \to_{\mathbf{k}} \mathbf{k} \otimes_{\mathbb{Z}}
\mathbf{k}^*$ on a generator $[a]$ for $a \notin \{0, 1\}$. -/
theorem dTensor_betaGen [CharZero k] {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    dTensor (betaGen a) =
      a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 a ha0) +
        (1 - a) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (1 - a) (sub_ne_zero.mpr (Ne.symm ha1))) := by
  rw [dTensor, liftBeta_betaGen, dTensorRaw_of_ne ha0 ha1]

/-- The $\mathbf{k}$-linear map $\rho : TP(\mathbf{k}) \to_{\mathbf{k}}
\mathbf{k} \otimes_{\mathbb{Z}} \mathbf{k}^*$ sending
$[a + b\varepsilon] \mapsto \frac{b}{1 - a} \otimes a + \frac{b}{a} \otimes (1 - a)$
(`main.tex:1776-1781`). -/
def rhoTensor [CharZero k] : TP k →ₗ[k] (k ⊗[ℤ] Additive kˣ) :=
  dTensor.comp psiTP

/-- Evaluation of $\rho : TP(\mathbf{k}) \to_{\mathbf{k}} \mathbf{k} \otimes_{\mathbb{Z}}
\mathbf{k}^*$ on a tangent generator (`main.tex:1779-1780`). -/
theorem rhoTensor_tpGen [CharZero k] (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (b : k) :
    rhoTensor (tpGen a ha0 ha1 b) =
      (b / (1 - a)) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 a ha0) +
        (b / a) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (1 - a) (sub_ne_zero.mpr (Ne.symm ha1))) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  rw [rhoTensor, LinearMap.comp_apply, psiTP_tpGen, map_smul, dTensor_betaGen ha0 ha1,
    smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
  congr 1
  · congr 1; field_simp [ha0, h1a]
  · congr 1; field_simp [ha0, h1a]

/-- Commutative triangle $\rho \circ \varphi = D$ (`main.tex:1782-1789`). -/
theorem rhoTensor_comp_phiTP [CharZero k] :
    (rhoTensor (k := k)).comp phiTP = dTensor := by
  rw [rhoTensor, LinearMap.comp_assoc, psiTP_comp_phiTP, LinearMap.comp_id]

/-! #### Remark (`main.tex:1793-1795`): $\rho$ is not surjective in general -/

open Polynomial in
private def polyDerivDual : ℚ[X] →+* DualNumber (RatFunc ℚ) where
  toFun p :=
    TrivSqZeroExt.inl (algebraMap ℚ[X] (RatFunc ℚ) p) +
      TrivSqZeroExt.inr (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext (by simp) (by
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      Polynomial.derivative_mul, map_add, map_mul, zero_add, add_zero]
    ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext (by simp) (by
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

open Polynomial in
private def fracDerivDual : FractionRing ℚ[X] →+* DualNumber (RatFunc ℚ) :=
  IsLocalization.lift (M := nonZeroDivisors ℚ[X]) (g := polyDerivDual) (fun q ↦ by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp only [polyDerivDual, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    exact (RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero q.2)).isUnit)

private def ratFuncDualHom : RatFunc ℚ →+* DualNumber (RatFunc ℚ) :=
  fracDerivDual.comp (RatFunc.toFractionRingRingEquiv ℚ).toRingHom

open Polynomial in
private lemma ratFuncDualHom_algebraMap (p : ℚ[X]) :
    ratFuncDualHom (algebraMap ℚ[X] (RatFunc ℚ) p) = polyDerivDual p := by
  change fracDerivDual (RatFunc.toFractionRingRingEquiv ℚ (algebraMap ℚ[X] (RatFunc ℚ) p)) = _
  have h : RatFunc.toFractionRingRingEquiv ℚ (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) p := by
    rw [← RatFunc.ofFractionRing_algebraMap]
    exact (RatFunc.toFractionRingRingEquiv ℚ).apply_symm_apply _
  rw [h]
  exact IsLocalization.lift_eq (M := nonZeroDivisors ℚ[X]) _ p

open Polynomial in
private lemma fst_ratFuncDualHom (x : RatFunc ℚ) : (ratFuncDualHom x).fst = x := by
  let lhs : FractionRing ℚ[X] →+* RatFunc ℚ :=
    ((dualFstHom (RatFunc ℚ)).comp ratFuncDualHom).comp
      (RatFunc.toFractionRingRingEquiv ℚ).symm.toRingHom
  let rhs : FractionRing ℚ[X] →+* RatFunc ℚ :=
    (RatFunc.toFractionRingRingEquiv ℚ).symm.toRingHom
  have heq : lhs = rhs :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p ↦ by
      change (ratFuncDualHom
        ((RatFunc.toFractionRingRingEquiv ℚ).symm (algebraMap ℚ[X] _ p))).fst =
        (RatFunc.toFractionRingRingEquiv ℚ).symm (algebraMap ℚ[X] _ p)
      have hp : (RatFunc.toFractionRingRingEquiv ℚ).symm
          (algebraMap ℚ[X] (FractionRing ℚ[X]) p) = algebraMap ℚ[X] (RatFunc ℚ) p :=
        RatFunc.ofFractionRing_algebraMap p
      rw [hp, ratFuncDualHom_algebraMap]
      simp [polyDerivDual])
  have hx := DFunLike.congr_fun heq (RatFunc.toFractionRingRingEquiv ℚ x)
  change (ratFuncDualHom ((RatFunc.toFractionRingRingEquiv ℚ).symm
      (RatFunc.toFractionRingRingEquiv ℚ x))).fst =
    (RatFunc.toFractionRingRingEquiv ℚ).symm (RatFunc.toFractionRingRingEquiv ℚ x) at hx
  rwa [RingEquiv.symm_apply_apply] at hx

private def ratFuncDeriv (x : RatFunc ℚ) : RatFunc ℚ := (ratFuncDualHom x).snd

private lemma ratFuncDeriv_one : ratFuncDeriv 1 = 0 := by simp [ratFuncDeriv]

private lemma ratFuncDeriv_mul (x y : RatFunc ℚ) :
    ratFuncDeriv (x * y) = x * ratFuncDeriv y + ratFuncDeriv x * y := by
  simp only [ratFuncDeriv, map_mul, DualNumber.snd_mul, fst_ratFuncDualHom]

private lemma ratFuncDeriv_one_sub (x : RatFunc ℚ) :
    ratFuncDeriv (1 - x) = -ratFuncDeriv x := by simp [ratFuncDeriv]

private lemma ratFuncDeriv_X : ratFuncDeriv RatFunc.X = 1 := by
  rw [ratFuncDeriv, ← RatFunc.algebraMap_X, ratFuncDualHom_algebraMap]; simp [polyDerivDual]

private def ratFuncLogDerivHom : Additive (RatFunc ℚ)ˣ →+ RatFunc ℚ where
  toFun u :=
    ratFuncDeriv ((Additive.toMul u : (RatFunc ℚ)ˣ) : RatFunc ℚ) /
      ((Additive.toMul u : (RatFunc ℚ)ˣ) : RatFunc ℚ)
  map_zero' := by simp [ratFuncDeriv_one]
  map_add' u v := by
    have hu : ((Additive.toMul u : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := (Additive.toMul u).ne_zero
    have hv : ((Additive.toMul v : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := (Additive.toMul v).ne_zero
    simp only [toMul_add, Units.val_mul, ratFuncDeriv_mul]
    field_simp [hu, hv]; ring

private def ratFuncDlog : (RatFunc ℚ ⊗[ℤ] Additive (RatFunc ℚ)ˣ) →+ RatFunc ℚ :=
  TensorProduct.liftAddHom
    { toFun := fun y ↦
        { toFun := fun u ↦ y * ratFuncLogDerivHom u
          map_zero' := by simp
          map_add' := fun u v ↦ by rw [map_add, mul_add] }
      map_zero' := by ext u; simp
      map_add' := fun y₁ y₂ ↦ by ext u; simp [add_mul] }
    (fun n y u ↦ by simp [map_zsmul, zsmul_eq_mul]; ring)

private lemma ratFuncDlog_tmul (y : RatFunc ℚ) (u : (RatFunc ℚ)ˣ) :
    ratFuncDlog (y ⊗ₜ[ℤ] Additive.ofMul u) =
      y * (ratFuncDeriv (u : RatFunc ℚ) / (u : RatFunc ℚ)) :=
  TensorProduct.liftAddHom_tmul _ _ y (Additive.ofMul u)

/-- Remark (`main.tex:1793-1795`): in general, $\rho : TP(\mathbf{k}) \to_{\mathbf{k}}
\mathbf{k} \otimes_{\mathbb{Z}} \mathbf{k}^*$ is not surjective; for $\mathbf{k} = \mathbb{Q}(X)$,
the logarithmic derivative $y \otimes u \mapsto y (u'/u)$ vanishes on the image of $\rho$ while
sending $1 \otimes X \mapsto 1 / X \ne 0$. -/
theorem rhoTensor_not_surjective_ratFunc :
    ¬ Function.Surjective (rhoTensor (k := RatFunc ℚ)) := by
  have hvanish :
      ratFuncDlog.comp (rhoTensor (k := RatFunc ℚ)).toAddMonoidHom = 0 :=
    hom_ext_TP_add fun a ha0 ha1 b ↦ by
      have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
      change ratFuncDlog (rhoTensor (tpGen a ha0 ha1 b)) = 0
      rw [rhoTensor_tpGen, map_add, ratFuncDlog_tmul, ratFuncDlog_tmul]
      simp only [Units.val_mk0, ratFuncDeriv_one_sub]
      field_simp [ha0, h1a]; ring
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj
    ((1 : RatFunc ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 RatFunc.X RatFunc.X_ne_zero))
  have h0 : ratFuncDlog (rhoTensor x) = 0 := DFunLike.congr_fun hvanish x
  rw [hx, ratFuncDlog_tmul, Units.val_mk0, ratFuncDeriv_X, one_mul, one_div] at h0
  exact inv_ne_zero RatFunc.X_ne_zero h0

end CommutativeTriangle

end Papers.arxiv_2502_01983
