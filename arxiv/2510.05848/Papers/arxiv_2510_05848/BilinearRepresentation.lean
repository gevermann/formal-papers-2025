module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2510_05848.BibraceAlgebra
public import Papers.arxiv_2510_05848.MatrixSpaceCount

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Bilinear Map and Skew-Symmetric Matrix Representations of Binary Alternating Algebras

This module formalizes the representation of binary alternating algebras via alternating bilinear
maps and $m \times m$ binary skew-symmetric matrices over $\mathbb{F}_2 = \mathrm{ZMod}\,2$,
together with the congruence classification criterion:

1. **Alternating bilinear map construction (`alternatingAlgebraOpOfAltMap`)**: Any alternating
   bilinear map $\phi : V \times V \to W$ over $\mathbb{F}_2$ induces a binary alternating algebra
   structure $(V \times W, +, \cdot_\phi)$ via $(x_1, y_1) \cdot_\phi (x_2, y_2) =
   (0, \phi(x_1, x_2))$. When $\phi$ is nondegenerate (`IsNondegenerateAltMap`), the annihilator
   coincides with $0_V \oplus W$. Conversely, the product of any binary alternating algebra $R$
   induces an alternating bilinear map $R \times R \to \mathrm{Ann}(R)$, whose restriction to any
   complement $V$ of $\mathrm{Ann}(R)$ is nondegenerate and reconstructs $R$ up to ring isomorphism.
2. **Coordinate matrix representation (`altMapOfMatrices`, `alternatingAlgebraOpOfMatrices`)**:
   A $d$-tuple $B = (B_1, \dots, B_d) \in \Lambda_m^d$ defines an alternating bilinear map
   $\phi_B(x_1, x_2) = (x_1 \cdot_v B_1 x_2, \dots, x_1 \cdot_v B_d x_2)$ on
   $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$, extending to block matrices $\widehat{B}_k =
   \mathrm{diag}(B_k, 0) \in \Lambda_{m+d}$. Nondegeneracy of $\phi_B$ holds if and only if
   $\mathrm{rank}([B_1 \mid \dots \mid B_d]) = m$, and the square subspace satisfies
   $\dim_{\mathbb{F}_2}(R^2) = \dim_{\mathbb{F}_2}\langle B_1, \dots, B_d \rangle$.
3. **Congruence action and isomorphism criterion (`AreCongruentAltSubspaces`,
   `nonempty_ringEquiv_iff_areCongruentAltSubspaces`)**: $\mathrm{GL}(m, \mathbb{F}_2)$ acts
   linearly on $\Lambda_m$ by congruence $B \mapsto A B A^{\mathsf{T}}$, and two nondegenerate
   matrix-defined binary alternating algebras on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ are
   isomorphic as rings if and only if their defining matrix subspaces $\langle B_1, \dots, B_d
   \rangle$ and $\langle C_1, \dots, C_d \rangle$ in $\Lambda_m$ lie in the same
   $\mathrm{GL}(m, \mathbb{F}_2)$ congruence orbit.

## Main declarations

* `IsNondegenerateAltMap`, `alternatingAlgebraOpOfAltMap`,
  `annihilator_alternatingAlgebraOpOfAltMap_eq_prod`,
  `inducedAltMap`, `inducedAltMapComplement`,
  `isNondegenerateAltMap_inducedAltMapComplement`,
  `ringEquivAlternatingAlgebraOfComplement`: correspondence between binary alternating algebras and
  nondegenerate alternating bilinear maps.
* `altMapOfMatrices`, `alternatingAlgebraOpOfMatrices`, `extendedAltMatrix`,
  `isNondegenerateAltMap_altMapOfMatrices_iff`,
  `annihilator_alternatingAlgebraOpOfMatrices_eq_prod`,
  `finrank_squareSubspace_alternatingAlgebraOpOfMatrices`: matrix representation on
  $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ and square dimension identity.
* `altMatrixCongrEquiv`, `AreCongruentAltSubspaces`, `areCongruentAltSubspaces_refl`,
  `areCongruentAltSubspaces_symm`, `areCongruentAltSubspaces_trans`,
  `nonempty_ringEquiv_iff_areCongruentAltSubspaces`: congruence action of
  $\mathrm{GL}(m, \mathbb{F}_2)$ and isomorphism classification theorem.

## Source correspondence

Corresponds to `SmallBibracesClassification.tex` (`arXiv:2510.05848`
v1):
* Section 2.1 (Representation via skew-symmetric matrices and bilinear maps, lines 116–164):
  `IsNondegenerateAltMap`, `alternatingAlgebraOpOfAltMap`,
  `annihilator_alternatingAlgebraOpOfAltMap_eq_prod`, `inducedAltMap`,
  `inducedAltMapComplement`, `ringEquivAlternatingAlgebraOfComplement`, `altMapOfMatrices`,
  `alternatingAlgebraOpOfMatrices`, `extendedAltMatrix`,
  `isNondegenerateAltMap_altMapOfMatrices_iff`,
  `annihilator_alternatingAlgebraOpOfMatrices_eq_prod`,
  `finrank_squareSubspace_alternatingAlgebraOpOfMatrices`.
* Section 2.1 (lines 162–164) and Section 3.2 (Theorem `\label{congruent}`, lines 357–360):
  `altMatrixCongrEquiv`, `AreCongruentAltSubspaces`,
  `nonempty_ringEquiv_iff_areCongruentAltSubspaces`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. Binary Alternating Algebras from Alternating Bilinear Maps -/

section AltMapConstruction

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- Left nondegeneracy of an alternating bilinear map $\phi : V \times V \to W$: only $0 \in V$
annihilates all $y \in V$. -/
def IsNondegenerateAltMap (φ : AlternatingMap (ZMod 2) V W (Fin 2)) : Prop :=
  ∀ x : V, (∀ y : V, φ ![x, y] = 0) → x = 0

/-- Definitional unfolding of `IsNondegenerateAltMap`. -/
theorem isNondegenerateAltMap_def (φ : AlternatingMap (ZMod 2) V W (Fin 2)) :
    IsNondegenerateAltMap φ = (∀ x : V, (∀ y : V, φ ![x, y] = 0) → x = 0) :=
  rfl

@[simp, grind =]
theorem isNondegenerateAltMap_iff {φ : AlternatingMap (ZMod 2) V W (Fin 2)} :
    IsNondegenerateAltMap φ ↔ ∀ x : V, (∀ y : V, φ ![x, y] = 0) → x = 0 :=
  Iff.rfl

private lemma altMap_add_left (φ : AlternatingMap (ZMod 2) V W (Fin 2)) (x₁ x₂ y : V) :
    φ ![x₁ + x₂, y] = φ ![x₁, y] + φ ![x₂, y] := by
  have h := φ.map_update_add ![x₁, y] 0 x₁ x₂
  have hu0 : Function.update (![x₁, y] : Fin 2 → V) 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
    ext k; fin_cases k <;> rfl
  have hu1 : Function.update (![x₁, y] : Fin 2 → V) 0 x₁ = ![x₁, y] := by
    ext k; fin_cases k <;> rfl
  have hu2 : Function.update (![x₁, y] : Fin 2 → V) 0 x₂ = ![x₂, y] := by
    ext k; fin_cases k <;> rfl
  rwa [hu0, hu1, hu2] at h

private lemma altMap_add_right (φ : AlternatingMap (ZMod 2) V W (Fin 2)) (x y₁ y₂ : V) :
    φ ![x, y₁ + y₂] = φ ![x, y₁] + φ ![x, y₂] := by
  have h := φ.map_update_add ![x, y₁] 1 y₁ y₂
  have hu0 : Function.update (![x, y₁] : Fin 2 → V) 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
    ext k; fin_cases k <;> rfl
  have hu1 : Function.update (![x, y₁] : Fin 2 → V) 1 y₁ = ![x, y₁] := by
    ext k; fin_cases k <;> rfl
  have hu2 : Function.update (![x, y₁] : Fin 2 → V) 1 y₂ = ![x, y₂] := by
    ext k; fin_cases k <;> rfl
  rwa [hu0, hu1, hu2] at h

private lemma altMap_diag (φ : AlternatingMap (ZMod 2) V W (Fin 2)) (x : V) :
    φ ![x, x] = 0 :=
  φ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma altMap_zero_left (φ : AlternatingMap (ZMod 2) V W (Fin 2)) (y : V) :
    φ ![0, y] = 0 :=
  φ.map_coord_zero (i := 0) rfl

/-- The binary alternating algebra operation $\cdot_\phi$ on $V \times W$ induced by an alternating
bilinear map $\phi : V \times V \to W$, defined by $(x_1, y_1) \cdot_\phi (x_2, y_2) =
(0, \phi(x_1, x_2))$. -/
def alternatingAlgebraOpOfAltMap (φ : AlternatingMap (ZMod 2) V W (Fin 2)) :
    BinaryAlternatingAlgebraOp (V × W) where
  mul p q := (0, φ ![p.1, q.1])
  left_distrib p q r := by
    ext <;> simp [altMap_add_right]
  right_distrib p q r := by
    ext <;> simp [altMap_add_left]
  mul_self p := by
    ext <;> simp [altMap_diag]
  mul_mul_zero p q r := by
    ext <;> simp [altMap_zero_left]

@[simp, grind =]
theorem alternatingAlgebraOpOfAltMap_mul (φ : AlternatingMap (ZMod 2) V W (Fin 2))
    (p q : V × W) :
    (alternatingAlgebraOpOfAltMap φ).mul p q = (0, φ ![p.1, q.1]) :=
  rfl

/-- When $\phi : V \times V \to W$ is nondegenerate, the annihilator of
`(alternatingAlgebraOpOfAltMap φ).AlgSpace` is the image of $0_V \times W$. -/
theorem annihilator_alternatingAlgebraOpOfAltMap_eq_prod
    {φ : AlternatingMap (ZMod 2) V W (Fin 2)} (hφ : IsNondegenerateAltMap φ) :
    BinaryAlternatingAlgebra.annihilator (alternatingAlgebraOpOfAltMap φ).AlgSpace =
      (Submodule.prod (⊥ : Submodule (ZMod 2) V) (⊤ : Submodule (ZMod 2) W)).map
        (alternatingAlgebraOpOfAltMap φ).toAlgSpaceLinearEquiv.toLinearMap := by
  let A := alternatingAlgebraOpOfAltMap φ
  ext u
  rw [BinaryAlternatingAlgebra.mem_annihilator_iff, Submodule.mem_map]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hx0 : (A.ofAlgSpace u).1 = 0 := by
      refine hφ (A.ofAlgSpace u).1 fun y ↦ ?_
      have hy := congrArg (fun z ↦ (A.ofAlgSpace z).2) (hu (A.toAlgSpace (y, 0)))
      simpa [A] using hy
    refine ⟨A.ofAlgSpace u, ?_, A.toAlgSpace_ofAlgSpace u⟩
    rw [Submodule.mem_prod, Submodule.mem_bot]
    exact ⟨hx0, Submodule.mem_top⟩
  · rintro ⟨p, hp, rfl⟩ v
    rw [Submodule.mem_prod, Submodule.mem_bot] at hp
    apply A.ofAlgSpace.injective
    have hp1 : (A.ofAlgSpace (A.toAlgSpaceLinearEquiv p)).1 = 0 := by
      change (A.ofAlgSpace (A.toAlgSpace p)).1 = 0
      rw [A.ofAlgSpace_toAlgSpace]
      exact hp.1
    ext
    · rfl
    · change φ ![(A.ofAlgSpace (A.toAlgSpaceLinearEquiv p)).1, (A.ofAlgSpace v).1] = 0
      rw [hp1, altMap_zero_left]

/-- The square subspace $R^2$ of `(alternatingAlgebraOpOfAltMap φ).AlgSpace` is the image of
$0_V \times \mathrm{span}_{\mathbb{F}_2}(\mathrm{range}\,\phi)$. -/
theorem squareSubspace_alternatingAlgebraOpOfAltMap_eq
    (φ : AlternatingMap (ZMod 2) V W (Fin 2)) :
    BinaryAlternatingAlgebra.squareSubspace (alternatingAlgebraOpOfAltMap φ).AlgSpace =
      ((Submodule.span (ZMod 2) (Set.range fun p : V × V ↦ φ ![p.1, p.2])).map
        (LinearMap.inr (ZMod 2) V W)).map
        (alternatingAlgebraOpOfAltMap φ).toAlgSpaceLinearEquiv.toLinearMap := by
  let A := alternatingAlgebraOpOfAltMap φ
  rw [BinaryAlternatingAlgebra.squareSubspace_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    change x * y ∈ (Submodule.map (LinearMap.inr (ZMod 2) V W)
      (Submodule.span (ZMod 2) (Set.range fun p : V × V ↦ φ ![p.1, p.2]))).map
      A.toAlgSpaceLinearEquiv.toLinearMap
    rw [Submodule.mem_map]
    refine ⟨(0, φ ![(A.ofAlgSpace x).1, (A.ofAlgSpace y).1]), ?_, rfl⟩
    rw [Submodule.mem_map]
    exact ⟨φ ![(A.ofAlgSpace x).1, (A.ofAlgSpace y).1],
      Submodule.subset_span ⟨((A.ofAlgSpace x).1, (A.ofAlgSpace y).1), rfl⟩, rfl⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change φ ![x, y] ∈ (Submodule.span (ZMod 2) {z | ∃ a b, a * b = z}).comap
      (A.toAlgSpaceLinearEquiv.toLinearMap.comp (LinearMap.inr (ZMod 2) V W))
    rw [Submodule.mem_comap]
    exact Submodule.subset_span ⟨A.toAlgSpace (x, 0), A.toAlgSpace (y, 0), rfl⟩

end AltMapConstruction

/-! ### 2. Converse Decomposition of a Binary Alternating Algebra along a Complement -/

section ConverseComplement

variable {R : Type*} [NonUnitalRing R] [Module (ZMod 2) R] [IsBinaryAlternatingAlgebra R]

variable (R) in
/-- The alternating bilinear map $\widehat{\phi} : R \times R \to \mathrm{Ann}(R)$ given by
$\widehat{\phi}(x, y) = x \cdot y$. -/
def inducedAltMap :
    AlternatingMap (ZMod 2) R (BinaryAlternatingAlgebra.annihilator R) (Fin 2) where
  toFun v :=
    ⟨v 0 * v 1,
      BinaryAlternatingAlgebra.squareSubspace_le_annihilator
        (BinaryAlternatingAlgebra.mul_mem_squareSubspace (v 0) (v 1))⟩
  map_update_add' v k x y := by
    ext
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
        Submodule.coe_add, add_mul]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
        Submodule.coe_add, mul_add]
  map_update_smul' v k c x := by
    ext
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
        SetLike.val_smul, BinaryAlternatingAlgebra.smul_mul_eq, RingHom.id_apply]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
        SetLike.val_smul, BinaryAlternatingAlgebra.mul_smul_eq, RingHom.id_apply]
  map_eq_zero_of_eq' v k l hv hkl := by
    ext
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · have hv' : v 0 = v 1 := hv
      simp [hv', BinaryAlternatingAlgebra.mul_self_eq_zero]
    · have hv' : v 1 = v 0 := hv
      simp [hv', BinaryAlternatingAlgebra.mul_self_eq_zero]
    · exact absurd rfl hkl

@[simp, grind =]
theorem coe_inducedAltMap_apply (v : Fin 2 → R) :
    (inducedAltMap R v : R) = v 0 * v 1 :=
  rfl

/-- Restriction of `inducedAltMap R` to a complement $V$ of $\mathrm{Ann}(R)$. -/
def inducedAltMapComplement {V : Submodule (ZMod 2) R}
    (_hV : IsCompl V (BinaryAlternatingAlgebra.annihilator R)) :
    AlternatingMap (ZMod 2) V (BinaryAlternatingAlgebra.annihilator R) (Fin 2) :=
  (inducedAltMap R).compLinearMap V.subtype

@[simp, grind =]
theorem coe_inducedAltMapComplement_apply {V : Submodule (ZMod 2) R}
    (hV : IsCompl V (BinaryAlternatingAlgebra.annihilator R)) (v : Fin 2 → V) :
    (inducedAltMapComplement hV v : R) = (v 0 : R) * (v 1 : R) :=
  rfl

/-- The restriction of the multiplication map to any linear complement $V$ of $\mathrm{Ann}(R)$ is
a nondegenerate alternating bilinear map $V \times V \to \mathrm{Ann}(R)$. -/
theorem isNondegenerateAltMap_inducedAltMapComplement {V : Submodule (ZMod 2) R}
    (hV : IsCompl V (BinaryAlternatingAlgebra.annihilator R)) :
    IsNondegenerateAltMap (inducedAltMapComplement hV) := by
  intro x hx
  have hann : (x : R) ∈ BinaryAlternatingAlgebra.annihilator R := by
    rw [BinaryAlternatingAlgebra.mem_annihilator_iff]
    intro r
    have hr : r ∈ V ⊔ BinaryAlternatingAlgebra.annihilator R := by
      rw [hV.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, a, ha, rfl⟩ := Submodule.mem_sup.mp hr
    have hxy : (x : R) * y = 0 := congrArg Subtype.val (hx ⟨y, hy⟩)
    rw [mul_add, hxy, ha (x : R) |> fun _ ↦
      (BinaryAlternatingAlgebra.mem_annihilator_iff_mul_right.mp ha) (x : R), add_zero]
  have hmem : (x : R) ∈ V ⊓ BinaryAlternatingAlgebra.annihilator R := ⟨x.2, hann⟩
  rw [hV.inf_eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- Canonical ring isomorphism $R \simeq_{+\ast} (V \times \mathrm{Ann}(R), +, \cdot_{\phi_V})$
induced by a linear complement $V$ of $\mathrm{Ann}(R)$. -/
noncomputable def ringEquivAlternatingAlgebraOfComplement {V : Submodule (ZMod 2) R}
    (hV : IsCompl V (BinaryAlternatingAlgebra.annihilator R)) :
    R ≃+* (alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).AlgSpace where
  toFun r :=
    (alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).toAlgSpace
      ((Submodule.prodEquivOfIsCompl V (BinaryAlternatingAlgebra.annihilator R) hV).symm r)
  invFun p :=
    (Submodule.prodEquivOfIsCompl V (BinaryAlternatingAlgebra.annihilator R) hV)
      ((alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).ofAlgSpace p)
  left_inv r := by
    simp only [BinaryAlternatingAlgebraOp.ofAlgSpace_toAlgSpace, LinearEquiv.apply_symm_apply]
  right_inv p := by
    simp only [LinearEquiv.symm_apply_apply, BinaryAlternatingAlgebraOp.toAlgSpace_ofAlgSpace]
  map_add' r₁ r₂ := by
    rw [map_add, (alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).toAlgSpace_add]
  map_mul' r₁ r₂ := by
    let e := Submodule.prodEquivOfIsCompl V (BinaryAlternatingAlgebra.annihilator R) hV
    apply (alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).ofAlgSpace.injective
    apply e.injective
    have hdecomp : ∀ r : R, r = (e.symm r).1 + (e.symm r).2 := fun r ↦
      (e.apply_symm_apply r).symm
    calc
      e ((alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).ofAlgSpace
          ((alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).toAlgSpace
            (e.symm (r₁ * r₂)))) = r₁ * r₂ := e.apply_symm_apply _
      _ = ((e.symm r₁).1 + (e.symm r₁).2) * ((e.symm r₂).1 + (e.symm r₂).2) := by
        conv_lhs => rw [hdecomp r₁, hdecomp r₂]
      _ = ((e.symm r₁).1 : R) * ((e.symm r₂).1 : R) +
            (((e.symm r₁).1 : R) * ((e.symm r₂).2 : R) +
              (((e.symm r₁).2 : R) * ((e.symm r₂).1 : R) +
                ((e.symm r₁).2 : R) * ((e.symm r₂).2 : R))) := by
        rw [add_mul, mul_add, mul_add, add_assoc]
      _ = ((e.symm r₁).1 : R) * ((e.symm r₂).1 : R) := by
        have h12 : ((e.symm r₁).1 : R) * ((e.symm r₂).2 : R) = 0 :=
          BinaryAlternatingAlgebra.mem_annihilator_iff_mul_right.mp (e.symm r₂).2.2 _
        have h21 : ((e.symm r₁).2 : R) * ((e.symm r₂).1 : R) = 0 := (e.symm r₁).2.2 _
        have h22 : ((e.symm r₁).2 : R) * ((e.symm r₂).2 : R) = 0 := (e.symm r₁).2.2 _
        rw [h12, h21, h22, add_zero, add_zero, add_zero]
      _ = e ((alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).ofAlgSpace
            ((alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).toAlgSpace (e.symm r₁) *
              (alternatingAlgebraOpOfAltMap (inducedAltMapComplement hV)).toAlgSpace
                (e.symm r₂))) := by
        simp [e]

end ConverseComplement

/-! ### 3. Coordinate Matrix Representation on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ -/

section MatrixRepresentation

/-- Alternating bilinear map $\phi_B : \mathbb{F}_2^m \times \mathbb{F}_2^m \to \mathbb{F}_2^d$
associated to a $d$-tuple $B = (B_1, \dots, B_d) \in \Lambda_m^d$ via
$\phi_B(x_1, x_2)_k = x_1 \cdot_v B_k x_2$. -/
def altMapOfMatrices {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    AlternatingMap (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2) (Fin 2) :=
  AlternatingMap.pi fun k ↦ Matrix.alternatingMapEquivAltMatrix.symm (B k)

@[simp, grind =]
theorem altMapOfMatrices_apply {m d : ℕ} (B : Fin d → AltMatrixF2 m)
    (v : Fin 2 → Fin m → ZMod 2) (k : Fin d) :
    altMapOfMatrices B v k = v 0 ⬝ᵥ (B k).1 *ᵥ v 1 :=
  Matrix.alternatingMapEquivAltMatrix_symm_apply' (B k) v

/-- The binary alternating algebra operation on $\mathbb{F}_2^m \times \mathbb{F}_2^d$ with
defining matrices $B = (B_1, \dots, B_d) \in \Lambda_m^d$. -/
def alternatingAlgebraOpOfMatrices {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    BinaryAlternatingAlgebraOp ((Fin m → ZMod 2) × (Fin d → ZMod 2)) :=
  alternatingAlgebraOpOfAltMap (altMapOfMatrices B)

@[simp, grind =]
theorem alternatingAlgebraOpOfMatrices_mul {m d : ℕ} (B : Fin d → AltMatrixF2 m)
    (p q : (Fin m → ZMod 2) × (Fin d → ZMod 2)) :
    (alternatingAlgebraOpOfMatrices B).mul p q =
      (0, fun k : Fin d ↦ p.1 ⬝ᵥ (B k).1 *ᵥ q.1) := by
  ext <;> simp [alternatingAlgebraOpOfMatrices]

/-- The extended $(m+d) \times (m+d)$ block matrix $\widehat{B}_k = \mathrm{diag}(B_k, 0)$ in
$\Lambda_{m+d}$ representing multiplication on the full space
$\mathbb{F}_2^m \oplus \mathbb{F}_2^d$. -/
def extendedAltMatrix {m d : ℕ} (B : Fin d → AltMatrixF2 m) (k : Fin d) :
    AltMatrixF2 (m + d) :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (B k).1 (0 : Matrix (Fin m) (Fin d) (ZMod 2)) 0 0),
    mem_altMatrixSubmodule_iff.mpr
      ⟨by
          ext a b
          obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
          obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
          rcases sa with ia | ja <;> rcases sb with ib | jb <;>
            simp [coe_altMatrixF2_symm, BinaryBibrace.neg_eq_self_of_zmod_two],
        fun a ↦ by
          obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
          rcases sa with ia | ja <;> simp⟩⟩

/-- Evaluating the extended $(m+d) \times (m+d)$ matrix $\widehat{B}_k$ on $(x_1, y_1)$ and
$(x_2, y_2)$ reproduces $x_1 \cdot_v B_k x_2$. -/
theorem dotProduct_extendedAltMatrix_mulVec {m d : ℕ} (B : Fin d → AltMatrixF2 m) (k : Fin d)
    (p q : (Fin m → ZMod 2) × (Fin d → ZMod 2)) :
    (Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm) ⬝ᵥ
        (extendedAltMatrix B k).1 *ᵥ (Sum.elim q.1 q.2 ∘ finSumFinEquiv.symm) =
      p.1 ⬝ᵥ (B k).1 *ᵥ q.1 := by
  simp only [extendedAltMatrix, dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  simp_rw [← Equiv.sum_comp finSumFinEquiv]
  simp

/-- Nondegeneracy of $\phi_B : \mathbb{F}_2^m \times \mathbb{F}_2^m \to \mathbb{F}_2^d$ holds if
and only if the horizontal concatenation $[B_1 \mid \dots \mid B_d]$ has full rank $m$. -/
theorem isNondegenerateAltMap_altMapOfMatrices_iff {m d : ℕ} (B : Fin d → AltMatrixF2 m) :
    IsNondegenerateAltMap (altMapOfMatrices B) ↔ (altHorizConcat B).rank = m := by
  rw [rank_altHorizConcat_eq_iff_radical_eq_bot, Submodule.eq_bot_iff, isNondegenerateAltMap_iff]
  refine ⟨fun hnd x hx ↦ hnd x fun y ↦ funext fun k ↦ ?_, fun hrad x hx ↦ hrad x ?_⟩
  · have hkx : (B k).1 *ᵥ x = 0 := (mem_altSeqRadical_iff.mp hx) k
    have hxt : x ⬝ᵥ (B k).1 *ᵥ y = y ⬝ᵥ (B k).1 *ᵥ x := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coe_altMatrixF2_symm (B k) j i]
      ring
    rw [altMapOfMatrices_apply]
    change x ⬝ᵥ (B k).1 *ᵥ y = 0
    rw [hxt, hkx, dotProduct_zero]
  · rw [mem_altSeqRadical_iff]
    intro k
    ext i
    have hi : altMapOfMatrices B ![x, Pi.single i 1] k = 0 := congrFun (hx (Pi.single i 1)) k
    rw [altMapOfMatrices_apply] at hi
    change x ⬝ᵥ (B k).1 *ᵥ Pi.single i 1 = 0 at hi
    have hsymm : x ⬝ᵥ (B k).1 *ᵥ Pi.single i 1 = ((B k).1 *ᵥ x) i := by
      simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coe_altMatrixF2_symm (B k) j i, mul_comm]
    rwa [hsymm] at hi

/-- When $\mathrm{rank}([B_1 \mid \dots \mid B_d]) = m$, the annihilator of the binary alternating
algebra `(alternatingAlgebraOpOfMatrices B).AlgSpace` is $0_m \oplus \mathbb{F}_2^d$. -/
theorem annihilator_alternatingAlgebraOpOfMatrices_eq_prod {m d : ℕ} (B : Fin d → AltMatrixF2 m)
    (hB : (altHorizConcat B).rank = m) :
    BinaryAlternatingAlgebra.annihilator (alternatingAlgebraOpOfMatrices B).AlgSpace =
      (Submodule.prod (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2))
        (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2))).map
        (alternatingAlgebraOpOfMatrices B).toAlgSpaceLinearEquiv.toLinearMap :=
  annihilator_alternatingAlgebraOpOfAltMap_eq_prod
    ((isNondegenerateAltMap_altMapOfMatrices_iff B).mpr hB)

private lemma linearCombination_altMatrixF2_eq_zero_iff {m d : ℕ} (B : Fin d → AltMatrixF2 m)
    (c : Fin d → ZMod 2) :
    (∑ k : Fin d, c k • B k) = 0 ↔
      ∀ x y : Fin m → ZMod 2, ∑ k : Fin d, c k * (x ⬝ᵥ (B k).1 *ᵥ y) = 0 := by
  refine ⟨fun hc x y ↦ ?_, fun hxy ↦ ?_⟩
  · have hmat : (∑ k : Fin d, c k • (B k).1) = 0 := by
      simpa using congrArg Subtype.val hc
    have hdot : x ⬝ᵥ (∑ k : Fin d, c k • (B k).1) *ᵥ y = 0 := by
      rw [hmat, zero_mulVec, dotProduct_zero]
    simpa [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul] using hdot
  · apply Subtype.ext
    ext i j
    have hij := hxy (Pi.single i 1) (Pi.single j 1)
    simp only [single_dotProduct, mulVec_single_one] at hij
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hij

/-- **Square-Span Dimension Identity (`\eqref{R2}`)**: for any $B = (B_1, \dots, B_d) \in
\Lambda_m^d$, the $\mathbb{F}_2$-dimension of the square subspace $R^2$ of
`(alternatingAlgebraOpOfMatrices B).AlgSpace` equals $\dim_{\mathbb{F}_2}\langle B_1, \dots, B_d
\rangle$. -/
theorem finrank_squareSubspace_alternatingAlgebraOpOfMatrices {m d : ℕ}
    (B : Fin d → AltMatrixF2 m) :
    Module.finrank (ZMod 2)
        (BinaryAlternatingAlgebra.squareSubspace (alternatingAlgebraOpOfMatrices B).AlgSpace) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) := by
  let A := alternatingAlgebraOpOfMatrices B
  let Wsq : Submodule (ZMod 2) (Fin d → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      altMapOfMatrices B ![p.1, p.2])
  have hsq_eq :
      BinaryAlternatingAlgebra.squareSubspace A.AlgSpace =
        (Wsq.map (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))).map
          A.toAlgSpaceLinearEquiv.toLinearMap :=
    squareSubspace_alternatingAlgebraOpOfAltMap_eq (altMapOfMatrices B)
  have hfin_sq :
      Module.finrank (ZMod 2) (BinaryAlternatingAlgebra.squareSubspace A.AlgSpace) =
        Module.finrank (ZMod 2) Wsq := by
    rw [hsq_eq]
    have h1 :
        Module.finrank (ZMod 2)
            ((Wsq.map (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))).map
              A.toAlgSpaceLinearEquiv.toLinearMap) =
          Module.finrank (ZMod 2)
            (Wsq.map (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))) :=
      ((A.toAlgSpaceLinearEquiv.submoduleMap _).finrank_eq).symm
    have h2 :
        Module.finrank (ZMod 2)
            (Wsq.map (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))) =
          Module.finrank (ZMod 2) Wsq :=
      ((Submodule.equivMapOfInjective (LinearMap.inr (ZMod 2) (Fin m → ZMod 2) (Fin d → ZMod 2))
        (LinearMap.inr_injective (R := ZMod 2)) Wsq).finrank_eq).symm
    rw [h1, h2]
  rw [hfin_sq]
  let Φ : (Fin d → ZMod 2) →ₗ[ZMod 2] AltMatrixF2 m :=
    Fintype.linearCombination (ZMod 2) B
  have hrange_Φ : LinearMap.range Φ = Submodule.span (ZMod 2) (Set.range B) :=
    Fintype.range_linearCombination (ZMod 2) B
  let Ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) Wsq :=
    { toFun := fun c ↦
        { toFun := fun w ↦ c ⬝ᵥ w.1
          map_add' := fun w₁ w₂ ↦ dotProduct_add c w₁.1 w₂.1
          map_smul' := fun r w ↦ by simp [dotProduct_smul] }
      map_add' := fun c₁ c₂ ↦ by ext w; exact add_dotProduct c₁ c₂ w.1
      map_smul' := fun r c ↦ by ext w; simp [smul_dotProduct] }
  have hker_eq : LinearMap.ker Ψ = LinearMap.ker Φ := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff]
    have hiff := linearCombination_altMatrixF2_eq_zero_iff B c
    refine ⟨fun h ↦ hiff.mpr fun x y ↦ ?_, fun h w ↦ ?_⟩
    · have hw : altMapOfMatrices B ![x, y] ∈ Wsq := Submodule.subset_span ⟨(x, y), rfl⟩
      simpa [Ψ, dotProduct] using h ⟨altMapOfMatrices B ![x, y], hw⟩
    · have hxy := hiff.mp h
      refine Submodule.span_induction (p := fun z _ ↦ c ⬝ᵥ z = 0)
        (fun z hz ↦ ?_) (dotProduct_zero c)
        (fun a b _ _ ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [dotProduct_smul, ha, smul_zero]) w.2
      rcases hz with ⟨⟨x, y⟩, rfl⟩
      simp only [dotProduct, altMapOfMatrices_apply]
      exact hxy x y
  have hsurj_Ψ : Function.Surjective Ψ := by
    intro f
    obtain ⟨g, hg⟩ := f.exists_extend
    refine ⟨fun k ↦ g (Pi.single k 1), ?_⟩
    ext w
    have hw_eq : (w : Fin d → ZMod 2) = ∑ k : Fin d, (w.1 k) • Pi.single k (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply]
    have hgw : g w.1 = f w := LinearMap.congr_fun hg w
    calc
      (fun k ↦ g (Pi.single k 1)) ⬝ᵥ w.1 =
          ∑ k : Fin d, w.1 k * g (Pi.single k 1) := by
        simp only [dotProduct, mul_comm]
      _ = g (∑ k : Fin d, (w.1 k) • Pi.single k (1 : ZMod 2)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      _ = f w := by rw [← hw_eq, hgw]
  have hrk_Φ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrk_Ψ := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange_Φ] at hrk_Φ
  rw [LinearMap.range_eq_top.mpr hsurj_Ψ, finrank_top, Subspace.dual_finrank_eq, hker_eq] at hrk_Ψ
  omega

end MatrixRepresentation

/-! ### 4. Congruence Action of $\mathrm{GL}(m, \mathbb{F}_2)$ and Isomorphism Classification -/

section CongruenceClassification

/-- Congruence linear automorphism $B \mapsto A B A^{\mathsf{T}}$ of $\Lambda_m$ induced by
$A \in \mathrm{GL}(m, \mathbb{F}_2)$. -/
def altMatrixCongrEquiv {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    AltMatrixF2 m ≃ₗ[ZMod 2] AltMatrixF2 m where
  toFun B :=
    ⟨A.val * B.1 * A.valᵀ, Matrix.mul_mul_transpose_mem_altMatrixSubmodule B.2 A.val⟩
  map_add' B₁ B₂ := Subtype.ext <| by
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := Subtype.ext <| by
    simp
  invFun B :=
    ⟨A⁻¹.val * B.1 * A⁻¹.valᵀ, Matrix.mul_mul_transpose_mem_altMatrixSubmodule B.2 A⁻¹.val⟩
  left_inv B := Subtype.ext <| by
    have hinv : A⁻¹.val * A.val = 1 := Units.inv_mul A
    calc
      A⁻¹.val * (A.val * B.1 * A.valᵀ) * A⁻¹.valᵀ =
          (A⁻¹.val * A.val) * B.1 * (A⁻¹.val * A.val)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.1 := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  right_inv B := Subtype.ext <| by
    have hinv : A.val * A⁻¹.val = 1 := Units.mul_inv A
    calc
      A.val * (A⁻¹.val * B.1 * A⁻¹.valᵀ) * A.valᵀ =
          (A.val * A⁻¹.val) * B.1 * (A.val * A⁻¹.val)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.1 := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =]
theorem coe_altMatrixCongrEquiv_apply {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (B : AltMatrixF2 m) :
    (altMatrixCongrEquiv A B : Matrix (Fin m) (Fin m) (ZMod 2)) = A.val * B.1 * A.valᵀ :=
  rfl

@[simp, grind =]
theorem altMatrixCongrEquiv_symm {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    (altMatrixCongrEquiv A).symm = altMatrixCongrEquiv A⁻¹ :=
  rfl

/-- Two subspaces $\mathcal{B}, \mathcal{C} \le \Lambda_m$ are **congruent** if there exists
$A \in \mathrm{GL}(m, \mathbb{F}_2)$ such that $A \mathcal{C} A^{\mathsf{T}} = \mathcal{B}$. -/
def AreCongruentAltSubspaces {m : ℕ} (ℬ 𝒞 : Submodule (ZMod 2) (AltMatrixF2 m)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2),
    𝒞.map (altMatrixCongrEquiv A).toLinearMap = ℬ

/-- Reflexivity of `AreCongruentAltSubspaces`. -/
theorem areCongruentAltSubspaces_refl {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    AreCongruentAltSubspaces ℬ ℬ := by
  refine ⟨1, ?_⟩
  ext B
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hB ↦ ⟨B, hB, Subtype.ext (by simp)⟩⟩
  rintro ⟨C, hC, hCB⟩
  have h1 : C = B := Subtype.ext (by simpa using congrArg Subtype.val hCB)
  rwa [← h1]

/-- Symmetry of `AreCongruentAltSubspaces`. -/
theorem areCongruentAltSubspaces_symm {m : ℕ} {ℬ 𝒞 : Submodule (ZMod 2) (AltMatrixF2 m)}
    (h : AreCongruentAltSubspaces ℬ 𝒞) :
    AreCongruentAltSubspaces 𝒞 ℬ := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A⁻¹, ?_⟩
  rw [← hA, ← Submodule.map_comp]
  ext C
  simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← altMatrixCongrEquiv_symm, LinearEquiv.symm_apply_apply, exists_eq_right]

/-- Transitivity of `AreCongruentAltSubspaces`. -/
theorem areCongruentAltSubspaces_trans {m : ℕ} {ℬ 𝒞 𝒟 : Submodule (ZMod 2) (AltMatrixF2 m)}
    (h₁ : AreCongruentAltSubspaces ℬ 𝒞) (h₂ : AreCongruentAltSubspaces 𝒞 𝒟) :
    AreCongruentAltSubspaces ℬ 𝒟 := by
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨A₁ * A₂, ?_⟩
  rw [← hA₁, ← hA₂, ← Submodule.map_comp]
  congr 1
  ext D
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_altMatrixCongrEquiv_apply,
    Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

private def glOfLinearEquiv {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

private lemma linearEquiv_compl_range {d m : ℕ}
    (Φ : (Fin d → ZMod 2) →ₗ[ZMod 2] AltMatrixF2 m)
    (K : Submodule (ZMod 2) (Fin d → ZMod 2)) (hK : IsCompl (LinearMap.ker Φ) K) :
    ∃ e : K ≃ₗ[ZMod 2] LinearMap.range Φ, ∀ x : K, (e x).1 = Φ x.1 := by
  let f : K →ₗ[ZMod 2] AltMatrixF2 m := Φ.domRestrict K
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_mem : x.1 ∈ LinearMap.ker Φ ⊓ K := ⟨hx, x.2⟩
    rw [hK.inf_eq_bot, Submodule.mem_bot] at hx_mem
    exact Subtype.ext hx_mem
  have hle : LinearMap.range f ≤ LinearMap.range Φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  have hfin_K : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.range Φ) := by
    have hcomp := Submodule.finrank_add_eq_of_isCompl hK
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    omega
  have hfin_eq :
      Module.finrank (ZMod 2) (LinearMap.range f) =
        Module.finrank (ZMod 2) (LinearMap.range Φ) := by
    rw [← (LinearEquiv.ofInjective f hf_inj).finrank_eq, hfin_K]
  have hrange_eq : LinearMap.range f = LinearMap.range Φ :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  refine ⟨(LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hrange_eq), fun x ↦ rfl⟩

private lemma exists_linearEquiv_intertwining_of_congr {m d : ℕ}
    {B C : Fin d → AltMatrixF2 m}
    (hcongr : AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range B)) (Submodule.span (ZMod 2) (Set.range C))) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
      (L : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)),
      ∀ u : Fin d → ZMod 2,
        altMatrixCongrEquiv A (Fintype.linearCombination (ZMod 2) C u) =
          Fintype.linearCombination (ZMod 2) B (L u) := by
  obtain ⟨A, hA⟩ := hcongr
  let eB := altMatrixCongrEquiv A
  let ΦB : (Fin d → ZMod 2) →ₗ[ZMod 2] AltMatrixF2 m := Fintype.linearCombination (ZMod 2) B
  let ΦC : (Fin d → ZMod 2) →ₗ[ZMod 2] AltMatrixF2 m := Fintype.linearCombination (ZMod 2) C
  have hmap_range : (LinearMap.range ΦC).map eB.toLinearMap = LinearMap.range ΦB := by
    rw [Fintype.range_linearCombination, Fintype.range_linearCombination]
    exact hA
  let eRange : LinearMap.range ΦC ≃ₗ[ZMod 2] LinearMap.range ΦB :=
    (eB.submoduleMap (LinearMap.range ΦC)).trans (LinearEquiv.ofEq _ _ hmap_range)
  have hfin_range :
      Module.finrank (ZMod 2) (LinearMap.range ΦC) =
        Module.finrank (ZMod 2) (LinearMap.range ΦB) :=
    eRange.finrank_eq
  have hrkC := LinearMap.finrank_range_add_finrank_ker ΦC
  have hrkB := LinearMap.finrank_range_add_finrank_ker ΦB
  have hfin_ker :
      Module.finrank (ZMod 2) (LinearMap.ker ΦC) =
        Module.finrank (ZMod 2) (LinearMap.ker ΦB) := by
    omega
  obtain ⟨eKer⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hfin_ker
  obtain ⟨KC, hKC⟩ := Submodule.exists_isCompl (LinearMap.ker ΦC)
  obtain ⟨KB, hKB⟩ := Submodule.exists_isCompl (LinearMap.ker ΦB)
  obtain ⟨eKC_range, heKC⟩ := linearEquiv_compl_range ΦC KC hKC
  obtain ⟨eKB_range, heKB⟩ := linearEquiv_compl_range ΦB KB hKB
  let eComp : KC ≃ₗ[ZMod 2] KB := eKC_range.trans (eRange.trans eKB_range.symm)
  have heComp_prop : ∀ x : KC, ΦB (eComp x : Fin d → ZMod 2) = eB (ΦC x.1) := by
    intro x
    have h1 : ΦB (eComp x : Fin d → ZMod 2) = (eKB_range (eComp x)).1 := (heKB (eComp x)).symm
    have h2 : (eKB_range (eComp x)).1 = (eRange (eKC_range x)).1 := by
      simp [eComp]
    have h3 : (eRange (eKC_range x)).1 = eB (ΦC x.1) := by
      simp [eRange, heKC]
    rw [h1, h2, h3]
  let pC := Submodule.prodEquivOfIsCompl KC (LinearMap.ker ΦC) hKC.symm
  let pB := Submodule.prodEquivOfIsCompl KB (LinearMap.ker ΦB) hKB.symm
  let L : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
    pC.symm.trans ((eComp.prodCongr eKer).trans pB)
  refine ⟨A, L, fun u ↦ ?_⟩
  have hu_decomp : u = (pC.symm u).1.1 + (pC.symm u).2.1 := (pC.apply_symm_apply u).symm
  have hLu_decomp :
      L u = (eComp (pC.symm u).1 : Fin d → ZMod 2) + (eKer (pC.symm u).2 : Fin d → ZMod 2) := rfl
  calc
    eB (ΦC u) = eB (ΦC ((pC.symm u).1.1 + (pC.symm u).2.1)) := by
      conv_lhs => rw [hu_decomp]
    _ = eB (ΦC (pC.symm u).1.1 + ΦC (pC.symm u).2.1) := by rw [map_add]
    _ = eB (ΦC (pC.symm u).1.1) := by rw [(pC.symm u).2.2, add_zero]
    _ = ΦB (eComp (pC.symm u).1 : Fin d → ZMod 2) := (heComp_prop (pC.symm u).1).symm
    _ = ΦB ((eComp (pC.symm u).1 : Fin d → ZMod 2) + (eKer (pC.symm u).2 : Fin d → ZMod 2)) := by
      rw [map_add, (eKer (pC.symm u).2).2, add_zero]
    _ = ΦB (L u) := by rw [← hLu_decomp]

private lemma ringEquiv_of_areCongruentAltSubspaces {m d : ℕ}
    {B C : Fin d → AltMatrixF2 m}
    (hcongr : AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range B)) (Submodule.span (ZMod 2) (Set.range C))) :
    Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices C).AlgSpace) := by
  obtain ⟨A, L, hL⟩ := exists_linearEquiv_intertwining_of_congr hcongr
  let Munit := glOfLinearEquiv L
  let M := Munit.val
  let MinvT : Matrix (Fin d) (Fin d) (ZMod 2) := (Munit⁻¹.val)ᵀ
  have hMinvT_mul : MinvT * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have hmul : M * Munit⁻¹.val = 1 := Units.mul_inv Munit
    rw [hmul, Matrix.transpose_one]
  have hM_mul_MinvT : Mᵀ * MinvT = 1 := by
    rw [← Matrix.transpose_mul]
    have hmul : Munit⁻¹.val * M = 1 := Units.inv_mul Munit
    rw [hmul, Matrix.transpose_one]
  have hC_expand : ∀ k : Fin d, (altMatrixCongrEquiv A (C k)).1 = ∑ j : Fin d, M j k • (B j).1 := by
    intro k
    have hk := congrArg Subtype.val (hL (Pi.single k 1))
    have hΦC : Fintype.linearCombination (ZMod 2) C (Pi.single k 1) = C k := by
      simp [Fintype.linearCombination_apply, Pi.single_apply]
    rw [hΦC] at hk
    simpa [M, Munit, glOfLinearEquiv, LinearMap.toMatrix'_apply,
      Fintype.linearCombination_apply] using hk
  let AB := alternatingAlgebraOpOfMatrices B
  let AC := alternatingAlgebraOpOfMatrices C
  refine ⟨{
    toFun := fun p ↦ AC.toAlgSpace (A.valᵀ *ᵥ (AB.ofAlgSpace p).1, Mᵀ *ᵥ (AB.ofAlgSpace p).2)
    invFun := fun q ↦ AB.toAlgSpace (A⁻¹.valᵀ *ᵥ (AC.ofAlgSpace q).1, MinvT *ᵥ (AC.ofAlgSpace q).2)
    left_inv := fun p ↦ by
      apply AB.ofAlgSpace.injective
      ext i
      · have h1 : A⁻¹.valᵀ *ᵥ (A.valᵀ *ᵥ (AB.ofAlgSpace p).1) = (AB.ofAlgSpace p).1 := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
            Matrix.one_mulVec]
        exact congrFun h1 i
      · simp [AB, AC, Matrix.mulVec_mulVec, hMinvT_mul]
    right_inv := fun q ↦ by
      apply AC.ofAlgSpace.injective
      ext i
      · have h1 : A.valᵀ *ᵥ (A⁻¹.valᵀ *ᵥ (AC.ofAlgSpace q).1) = (AC.ofAlgSpace q).1 := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
            Matrix.one_mulVec]
        exact congrFun h1 i
      · simp [AB, AC, Matrix.mulVec_mulVec, hM_mul_MinvT]
    map_add' := fun p₁ p₂ ↦ by
      apply AC.ofAlgSpace.injective
      ext <;> simp [AB, AC, Matrix.mulVec_add]
    map_mul' := fun p₁ p₂ ↦ by
      apply AC.ofAlgSpace.injective
      ext k
      · simp [AB, AC]
      · have hcoord :
            (Mᵀ *ᵥ fun j : Fin d ↦ (AB.ofAlgSpace p₁).1 ⬝ᵥ (B j).1 *ᵥ (AB.ofAlgSpace p₂).1) k =
              (A.valᵀ *ᵥ (AB.ofAlgSpace p₁).1) ⬝ᵥ (C k).1 *ᵥ (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1) := by
          have hcongr_dot :
              (A.valᵀ *ᵥ (AB.ofAlgSpace p₁).1) ⬝ᵥ ((C k).1 *ᵥ (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1)) =
                (AB.ofAlgSpace p₁).1 ⬝ᵥ ((altMatrixCongrEquiv A (C k)).1 *ᵥ
                  (AB.ofAlgSpace p₂).1) := by
            calc
              (A.valᵀ *ᵥ (AB.ofAlgSpace p₁).1) ⬝ᵥ
                  ((C k).1 *ᵥ (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1)) =
                  ((A.valᵀ *ᵥ (AB.ofAlgSpace p₁).1) ᵥ* (C k).1) ⬝ᵥ
                    (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1) :=
                Matrix.dotProduct_mulVec _ _ _
              _ = (((AB.ofAlgSpace p₁).1 ᵥ* A.val) ᵥ* (C k).1) ⬝ᵥ
                    (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1) := by
                rw [Matrix.mulVec_transpose]
              _ = ((AB.ofAlgSpace p₁).1 ᵥ* (A.val * (C k).1)) ⬝ᵥ
                    (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1) := by
                rw [Matrix.vecMul_vecMul]
              _ = (AB.ofAlgSpace p₁).1 ⬝ᵥ
                    ((A.val * (C k).1) *ᵥ (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1)) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
              _ = (AB.ofAlgSpace p₁).1 ⬝ᵥ
                    ((altMatrixCongrEquiv A (C k)).1 *ᵥ (AB.ofAlgSpace p₂).1) := by
                rw [Matrix.mulVec_mulVec (AB.ofAlgSpace p₂).1 (A.val * (C k).1) A.valᵀ,
                  coe_altMatrixCongrEquiv_apply]
          calc
            (Mᵀ *ᵥ fun j : Fin d ↦
                  (AB.ofAlgSpace p₁).1 ⬝ᵥ (B j).1 *ᵥ (AB.ofAlgSpace p₂).1) k =
                ∑ j : Fin d, M j k *
                  ((AB.ofAlgSpace p₁).1 ⬝ᵥ ((B j).1 *ᵥ (AB.ofAlgSpace p₂).1)) := by
              simp [Matrix.mulVec, dotProduct]
            _ = (AB.ofAlgSpace p₁).1 ⬝ᵥ
                  (((∑ j : Fin d, M j k • (B j).1) : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ
                    (AB.ofAlgSpace p₂).1) := by
              rw [Matrix.sum_mulVec Finset.univ (fun j : Fin d ↦ M j k • (B j).1)
                ((AB.ofAlgSpace p₂).1),
                dotProduct_sum ((AB.ofAlgSpace p₁).1) Finset.univ
                  (fun j : Fin d ↦ (M j k • (B j).1) *ᵥ (AB.ofAlgSpace p₂).1)]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
            _ = (AB.ofAlgSpace p₁).1 ⬝ᵥ
                  ((altMatrixCongrEquiv A (C k)).1 *ᵥ (AB.ofAlgSpace p₂).1) := by
              rw [hC_expand k]
            _ = (A.valᵀ *ᵥ (AB.ofAlgSpace p₁).1) ⬝ᵥ
                  ((C k).1 *ᵥ (A.valᵀ *ᵥ (AB.ofAlgSpace p₂).1)) :=
              hcongr_dot.symm
        simpa [AB, AC] using hcoord }⟩

private lemma areCongruentAltSubspaces_of_ringEquiv {m d : ℕ}
    {B C : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m) (hC : (altHorizConcat C).rank = m)
    (f : (alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices C).AlgSpace) :
    AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range B)) (Submodule.span (ZMod 2) (Set.range C)) := by
  let AB := alternatingAlgebraOpOfMatrices B
  let AC := alternatingAlgebraOpOfMatrices C
  let fLin := BinaryAlternatingAlgebra.toZModTwoLinearEquiv f
  have hannB := annihilator_alternatingAlgebraOpOfMatrices_eq_prod B hB
  have hannC := annihilator_alternatingAlgebraOpOfMatrices_eq_prod C hC
  have hmap_ann :
      (BinaryAlternatingAlgebra.annihilator AB.AlgSpace).map fLin.toLinearMap =
        BinaryAlternatingAlgebra.annihilator AC.AlgSpace :=
    BinaryAlternatingAlgebra.map_annihilator f
  have hf_zero_fst : ∀ y : Fin d → ZMod 2, (AC.ofAlgSpace (f (AB.toAlgSpace (0, y)))).1 = 0 := by
    intro y
    have hmemB : AB.toAlgSpace (0, y) ∈ BinaryAlternatingAlgebra.annihilator AB.AlgSpace := by
      rw [hannB]
      exact ⟨(0, y), ⟨rfl, Submodule.mem_top⟩, rfl⟩
    have hmemC : f (AB.toAlgSpace (0, y)) ∈ BinaryAlternatingAlgebra.annihilator AC.AlgSpace := by
      rw [← hmap_ann]
      exact ⟨AB.toAlgSpace (0, y), hmemB, rfl⟩
    rw [hannC] at hmemC
    obtain ⟨p, hp, hp_eq⟩ := hmemC
    have hp' : AC.ofAlgSpace (f (AB.toAlgSpace (0, y))) = p :=
      AC.toAlgSpace.injective hp_eq.symm
    rw [hp']
    exact hp.1
  let P : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x ↦ (AC.ofAlgSpace (f (AB.toAlgSpace (x, 0)))).1
      map_add' := fun x₁ x₂ ↦ by
        have h : (x₁ + x₂, (0 : Fin d → ZMod 2)) = (x₁, 0) + (x₂, 0) := by ext <;> simp
        rw [h, AB.toAlgSpace_add, map_add, AC.ofAlgSpace_add, Prod.fst_add]
      map_smul' := fun c x ↦ by
        have h : (c • x, (0 : Fin d → ZMod 2)) = c • (x, 0) := by ext <;> simp
        rw [h, AB.toAlgSpace_smul, BinaryAlternatingAlgebra.map_zmod_two_smul,
          AC.ofAlgSpace_smul]
        rfl }
  let Q : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun y ↦ (AC.ofAlgSpace (f (AB.toAlgSpace (0, y)))).2
      map_add' := fun y₁ y₂ ↦ by
        have h : ((0 : Fin m → ZMod 2), y₁ + y₂) = (0, y₁) + (0, y₂) := by ext <;> simp
        rw [h, AB.toAlgSpace_add, map_add, AC.ofAlgSpace_add, Prod.snd_add]
      map_smul' := fun c y ↦ by
        have h : ((0 : Fin m → ZMod 2), c • y) = c • (0, y) := by ext <;> simp
        rw [h, AB.toAlgSpace_smul, BinaryAlternatingAlgebra.map_zmod_two_smul,
          AC.ofAlgSpace_smul]
        rfl }
  have hQ_inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hpair : AC.ofAlgSpace (f (AB.toAlgSpace (0, y))) = 0 :=
      Prod.ext (hf_zero_fst y) hy
    have hf0 : f (AB.toAlgSpace (0, y)) = 0 := AC.ofAlgSpace.injective hpair
    have h0y : AB.toAlgSpace (0, y) = 0 := (map_eq_zero_iff f f.injective).mp hf0
    exact congrArg Prod.snd (AB.toAlgSpace.injective h0y)
  have hQ_surj : Function.Surjective Q := (LinearMap.injective_iff_surjective (f := Q)).mp hQ_inj
  have hP_inj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := hQ_surj (AC.ofAlgSpace (f (AB.toAlgSpace (x, 0)))).2
    have hpair : AC.ofAlgSpace (f (AB.toAlgSpace (x, 0))) =
        AC.ofAlgSpace (f (AB.toAlgSpace (0, y))) :=
      Prod.ext (hx.trans (hf_zero_fst y).symm) hy.symm
    have heq : (x, (0 : Fin d → ZMod 2)) = (0, y) :=
      AB.toAlgSpace.injective (f.injective (AC.ofAlgSpace.injective hpair))
    exact congrArg Prod.fst heq
  let Aunit := glOfLinearEquiv (LinearEquiv.ofInjectiveEndo P hP_inj)
  let Munit := glOfLinearEquiv (LinearEquiv.ofInjectiveEndo Q hQ_inj)
  have hA_mulVec : ∀ x : Fin m → ZMod 2, Aunit.val *ᵥ x = P x := fun x ↦
    LinearMap.toMatrix'_mulVec P x
  have hM_mulVec : ∀ y : Fin d → ZMod 2, Munit.val *ᵥ y = Q y := fun y ↦
    LinearMap.toMatrix'_mulVec Q y
  have hrel : ∀ j : Fin d,
      Aunit.valᵀ * (C j).1 * Aunit.val = ∑ k : Fin d, Munit.val j k • (B k).1 := by
    intro j
    ext a b
    have hmul_eq := congrArg (fun z ↦ (AC.ofAlgSpace z).2 j)
      (map_mul f (AB.toAlgSpace (Pi.single a 1, 0)) (AB.toAlgSpace (Pi.single b 1, 0)))
    have hlhs :
        (AC.ofAlgSpace (f (AB.toAlgSpace (Pi.single a 1, 0) *
          AB.toAlgSpace (Pi.single b 1, 0)))).2 j =
          (∑ k : Fin d, Munit.val j k • (B k).1) a b := by
      have hprod : AB.toAlgSpace (Pi.single a 1, 0) * AB.toAlgSpace (Pi.single b 1, 0) =
          AB.toAlgSpace (0, fun k ↦ (B k).1 a b) := by
        apply AB.ofAlgSpace.injective
        ext <;> simp [AB, single_dotProduct]
      rw [hprod]
      change Q (fun k ↦ (B k).1 a b) j = _
      rw [← hM_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hrhs :
        (AC.ofAlgSpace (f (AB.toAlgSpace (Pi.single a 1, 0)) *
          f (AB.toAlgSpace (Pi.single b 1, 0)))).2 j =
          (Aunit.valᵀ * (C j).1 * Aunit.val) a b := by
      have hfst_a : (AC.ofAlgSpace (f (AB.toAlgSpace (Pi.single a 1, 0)))).1 =
          Aunit.val *ᵥ Pi.single a 1 := (hA_mulVec (Pi.single a 1)).symm
      have hfst_b : (AC.ofAlgSpace (f (AB.toAlgSpace (Pi.single b 1, 0)))).1 =
          Aunit.val *ᵥ Pi.single b 1 := (hA_mulVec (Pi.single b 1)).symm
      have hdot :
          (Aunit.val *ᵥ Pi.single a 1) ⬝ᵥ ((C j).1 *ᵥ (Aunit.val *ᵥ Pi.single b 1)) =
            (Aunit.valᵀ * (C j).1 * Aunit.val) a b := by
        calc
          (Aunit.val *ᵥ Pi.single a 1) ⬝ᵥ ((C j).1 *ᵥ (Aunit.val *ᵥ Pi.single b 1)) =
              ((Aunit.val *ᵥ Pi.single a 1) ᵥ* (C j).1) ⬝ᵥ (Aunit.val *ᵥ Pi.single b 1) :=
            Matrix.dotProduct_mulVec _ _ _
          _ = ((Pi.single a 1 ᵥ* Aunit.valᵀ) ᵥ* (C j).1) ⬝ᵥ (Aunit.val *ᵥ Pi.single b 1) := by
            have ht : Aunit.val *ᵥ Pi.single a 1 = Pi.single a 1 ᵥ* Aunit.valᵀ := by
              simp
            rw [ht]
          _ = (Pi.single a 1 ᵥ* (Aunit.valᵀ * (C j).1)) ⬝ᵥ (Aunit.val *ᵥ Pi.single b 1) := by
            rw [Matrix.vecMul_vecMul]
          _ = Pi.single a 1 ⬝ᵥ ((Aunit.valᵀ * (C j).1) *ᵥ (Aunit.val *ᵥ Pi.single b 1)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
          _ = Pi.single a 1 ⬝ᵥ ((Aunit.valᵀ * (C j).1 * Aunit.val) *ᵥ Pi.single b 1) := by
            rw [Matrix.mulVec_mulVec (Pi.single b 1) (Aunit.valᵀ * (C j).1) Aunit.val]
          _ = (Aunit.valᵀ * (C j).1 * Aunit.val) a b := by
            rw [single_dotProduct, mulVec_single_one, one_mul]
            rfl
      simpa [AC, hfst_a, hfst_b] using hdot
    rw [hlhs, hrhs] at hmul_eq
    exact hmul_eq.symm
  let AT_unit : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
    { val := Aunit.valᵀ
      inv := Aunit⁻¹.valᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one] }
  refine ⟨AT_unit, ?_⟩
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change altMatrixCongrEquiv AT_unit (C j) ∈ Submodule.span (ZMod 2) (Set.range B)
    have heq : altMatrixCongrEquiv AT_unit (C j) = ∑ k : Fin d, Munit.val j k • B k := by
      apply Subtype.ext
      simpa [AT_unit, coe_altMatrixCongrEquiv_apply] using hrel j
    rw [heq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change B k ∈ (Submodule.span (ZMod 2) (Set.range C)).map
      (altMatrixCongrEquiv AT_unit).toLinearMap
    rw [Submodule.mem_map]
    refine ⟨∑ j : Fin d, Munit⁻¹.val k j • C j,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    rw [LinearEquiv.coe_coe, map_sum]
    apply Subtype.ext
    ext a b
    have hsum :
        (∑ j : Fin d, Munit⁻¹.val k j • (altMatrixCongrEquiv AT_unit (C j)).1) = (B k).1 := by
      have hstep :
          (∑ j : Fin d, Munit⁻¹.val k j • (altMatrixCongrEquiv AT_unit (C j)).1) =
            ∑ j : Fin d, Munit⁻¹.val k j • ∑ r : Fin d, Munit.val j r • (B r).1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (altMatrixCongrEquiv AT_unit (C j)).1 = ∑ r : Fin d, Munit.val j r • (B r).1 := by
          simpa [AT_unit, coe_altMatrixCongrEquiv_apply] using hrel j
        rw [hj]
      rw [hstep]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinv : Munit⁻¹.val * Munit.val = 1 := Units.inv_mul Munit
      calc
        ∑ r : Fin d, ∑ j : Fin d, (Munit⁻¹.val k j * Munit.val j r) • (B r).1 =
            ∑ r : Fin d, ((Munit⁻¹.val * Munit.val) k r) • (B r).1 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_smul, Matrix.mul_apply]
        _ = ∑ r : Fin d, ((1 : Matrix (Fin d) (Fin d) (ZMod 2)) k r) • (B r).1 := by rw [hinv]
        _ = (B k).1 := by simp [Matrix.one_apply]
    simpa [Submodule.coe_sum, SetLike.val_smul] using congrFun (congrFun hsum a) b

/-- **Congruence Classification Theorem**: two nondegenerate binary
alternating algebras on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ with defining matrices
$B_1, \dots, B_d$ and $C_1, \dots, C_d$ are isomorphic as rings if and only if the matrix
subspaces $\langle B_1, \dots, B_d \rangle$ and $\langle C_1, \dots, C_d \rangle$ in $\Lambda_m$
are congruent under $\mathrm{GL}(m, \mathbb{F}_2)$. -/
theorem nonempty_ringEquiv_iff_areCongruentAltSubspaces {m d : ℕ}
    {B C : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m) (hC : (altHorizConcat C).rank = m) :
    Nonempty ((alternatingAlgebraOpOfMatrices B).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices C).AlgSpace) ↔
      AreCongruentAltSubspaces
        (Submodule.span (ZMod 2) (Set.range B)) (Submodule.span (ZMod 2) (Set.range C)) :=
  ⟨fun ⟨f⟩ ↦ areCongruentAltSubspaces_of_ringEquiv hB hC f, ringEquiv_of_areCongruentAltSubspaces⟩

end CongruenceClassification

end Papers.arxiv_2510_05848
