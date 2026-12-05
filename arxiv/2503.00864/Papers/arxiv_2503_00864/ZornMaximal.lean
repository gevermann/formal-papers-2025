module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Foertsch, Alexander Lytchak,
   Elefterios Soultanis, "Hilbert space factor of metric spaces", arXiv:2503.00864,
   https://arxiv.org/abs/2503.00864. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00864.FactorSubsets

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Order.Zorn

/-!
# Maximal Hilbert Space Factor Subsets via Zorn's Lemma

This module defines the family $\mathcal{F}_x^0$ of pointed factor subsets isometric to a real
Hilbert space, constructs the pre-Hilbert space structure on the union of an increasing chain in
$\mathcal{F}_x^0$, proves that the closure of the union of any nonempty chain belongs to
$\mathcal{F}_x^0$ when $X$ is complete, and deduces the existence of a maximal Hilbert space
factor subset containing a given basepoint under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_00864.IsIsometricToHilbert`,
  `Papers.arxiv_2503_00864.IsIsometricToHilbert.of_isometryEquiv`,
  `Papers.arxiv_2503_00864.isIsometricToHilbert_singleton`,
  `Papers.arxiv_2503_00864.isIsometricToHilbert_image_isometryEquiv_iff`,
  `Papers.arxiv_2503_00864.IsIsometricToHilbert.completeSpace`,
  `Papers.arxiv_2503_00864.IsIsometricToHilbert.isClosed`: predicate characterizing subsets
  isometric to a real Hilbert space, universe transport, invariance under isometric equivalences,
  completeness, and closedness.
- `Papers.arxiv_2503_00864.hilbertFactorSubsets`,
  `Papers.arxiv_2503_00864.singleton_mem_hilbertFactorSubsets`: the family $\mathcal{F}_x^0$ of
  pointed Hilbert space factor subsets at $x \in X$.
- `Papers.arxiv_2503_00864.isometry_realLinear_of_map_zero`: linearity and inner-product
  preservation for basepoint-preserving isometries between real inner product spaces.
- `Papers.arxiv_2503_00864.isIsometricToHilbert_chain_closure`,
  `Papers.arxiv_2503_00864.isFactorSubset_chain_closure`,
  `Papers.arxiv_2503_00864.hilbertFactorSubsets_chain_upperBound`,
  `Papers.arxiv_2503_00864.exists_maximal_hilbertFactorSubset`: closure of a chain in
  $\mathcal{F}_x^0$ and existence of a maximal element in $\mathcal{F}_x^0$ for complete $X$.

## Source correspondence

In `Hilbert.tex`:
- Section 4, `\label{lem: zorn}` (lines 316--359): `IsIsometricToHilbert`,
  `hilbertFactorSubsets`, `isometry_realLinear_of_map_zero`, `isIsometricToHilbert_chain_closure`,
  `isFactorSubset_chain_closure`, `hilbertFactorSubsets_chain_upperBound`, and
  `exists_maximal_hilbertFactorSubset`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2503_00864

/-! ### Subsets isometric to a Hilbert space and $\mathcal{F}_x^0$ -/

section HilbertSubsets

universe u v

/-- Wrapper type on `α : Type u` carrying a Hilbert space structure transported along an
isometric equivalence `e : α ≃ᵢ H`, while keeping `dist` definitionally equal to `dist` on `α`. -/
private structure TransportedHilbert {α : Type u} {H : Type v}
    [PseudoEMetricSpace α] [PseudoEMetricSpace H] (e : α ≃ᵢ H) : Type u where
  val : α

private lemma TransportedHilbert.ext {α : Type u} {H : Type v}
    [PseudoEMetricSpace α] [PseudoEMetricSpace H] {e : α ≃ᵢ H}
    {a b : TransportedHilbert e} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

@[instance_reducible]
private def TransportedHilbert.instMetricSpace {α : Type u} [MetricSpace α] {H : Type v}
    [PseudoEMetricSpace H] (e : α ≃ᵢ H) : MetricSpace (TransportedHilbert e) :=
  MetricSpace.induced TransportedHilbert.val (fun _ _ h ↦ TransportedHilbert.ext h) inferInstance

@[instance_reducible]
private noncomputable def TransportedHilbert.instAddCommGroup {α : Type u} [MetricSpace α]
    {H : Type v} [NormedAddCommGroup H] (e : α ≃ᵢ H) :
    AddCommGroup (TransportedHilbert e) :=
  let zeroVal : TransportedHilbert e := ⟨e.symm 0⟩
  let addFn : TransportedHilbert e → TransportedHilbert e → TransportedHilbert e :=
    fun a b ↦ ⟨e.symm (e a.val + e b.val)⟩
  let negFn : TransportedHilbert e → TransportedHilbert e := fun a ↦ ⟨e.symm (-e a.val)⟩
  let instZero : Zero (TransportedHilbert e) := ⟨zeroVal⟩
  let instAdd : Add (TransportedHilbert e) := ⟨addFn⟩
  let instNeg : Neg (TransportedHilbert e) := ⟨negFn⟩
  let instNSmul := @nsmulRec _ instZero instAdd
  let instZSMul := @zsmulRec _ instZero instAdd instNeg instNSmul
  { add := addFn
    add_assoc := fun a b c ↦ TransportedHilbert.ext (by
      change e.symm (e (e.symm (e a.val + e b.val)) + e c.val) =
        e.symm (e a.val + e (e.symm (e b.val + e c.val)))
      simp [add_assoc])
    zero := zeroVal
    zero_add := fun a ↦ TransportedHilbert.ext (by
      change e.symm (e (e.symm 0) + e a.val) = a.val
      simp)
    add_zero := fun a ↦ TransportedHilbert.ext (by
      change e.symm (e a.val + e (e.symm 0)) = a.val
      simp)
    nsmul := instNSmul
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    neg := negFn
    zsmul := instZSMul
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := fun a ↦ TransportedHilbert.ext (by
      change e.symm (e (e.symm (-e a.val)) + e a.val) = e.symm 0
      simp)
    add_comm := fun a b ↦ TransportedHilbert.ext (by
      change e.symm (e a.val + e b.val) = e.symm (e b.val + e a.val)
      simp [add_comm]) }

private noncomputable instance TransportedHilbert.instNormedAddCommGroup {α : Type u}
    [MetricSpace α] {H : Type v} [NormedAddCommGroup H] (e : α ≃ᵢ H) :
    NormedAddCommGroup (TransportedHilbert e) :=
  { toAddCommGroup := TransportedHilbert.instAddCommGroup e
    toMetricSpace := TransportedHilbert.instMetricSpace e
    norm := fun a ↦ ‖e a.val‖
    dist_eq := fun a b ↦ by
      change dist a.val b.val = ‖e (e.symm (e (e.symm (-e a.val)) + e b.val))‖
      simp only [IsometryEquiv.apply_symm_apply]
      rw [← dist_eq_norm_neg_add, e.dist_eq] }

@[instance_reducible]
private noncomputable def TransportedHilbert.instModule {α : Type u} [MetricSpace α] {H : Type v}
    [NormedAddCommGroup H] [Module ℝ H] (e : α ≃ᵢ H) :
    Module ℝ (TransportedHilbert e) where
  smul c a := ⟨e.symm (c • e a.val)⟩
  one_smul a := TransportedHilbert.ext (by
    change e.symm ((1 : ℝ) • e a.val) = a.val
    simp)
  mul_smul c₁ c₂ a := TransportedHilbert.ext (by
    change e.symm ((c₁ * c₂) • e a.val) = e.symm (c₁ • e (e.symm (c₂ • e a.val)))
    simp [mul_smul])
  smul_zero c := TransportedHilbert.ext (by
    change e.symm (c • e (e.symm 0)) = e.symm 0
    simp)
  smul_add c a b := TransportedHilbert.ext (by
    change e.symm (c • e (e.symm (e a.val + e b.val))) =
      e.symm (e (e.symm (c • e a.val)) + e (e.symm (c • e b.val)))
    simp [smul_add])
  add_smul c₁ c₂ a := TransportedHilbert.ext (by
    change e.symm ((c₁ + c₂) • e a.val) =
      e.symm (e (e.symm (c₁ • e a.val)) + e (e.symm (c₂ • e a.val)))
    simp [add_smul])
  zero_smul a := TransportedHilbert.ext (by
    change e.symm ((0 : ℝ) • e a.val) = e.symm 0
    simp)

@[instance_reducible]
private noncomputable def TransportedHilbert.instNormedSpace {α : Type u} [MetricSpace α]
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] (e : α ≃ᵢ H) :
    NormedSpace ℝ (TransportedHilbert e) :=
  { TransportedHilbert.instModule e with
    norm_smul_le := fun c a ↦ by
      change ‖e (e.symm (c • e a.val))‖ ≤ ‖c‖ * ‖e a.val‖
      rw [e.apply_symm_apply]
      exact norm_smul_le c (e a.val) }

private noncomputable instance TransportedHilbert.instInnerProductSpace {α : Type u}
    [MetricSpace α] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : α ≃ᵢ H) :
    InnerProductSpace ℝ (TransportedHilbert e) :=
  { TransportedHilbert.instNormedSpace e with
    inner := fun a b ↦ ⟪e a.val, e b.val⟫_ℝ
    norm_sq_eq_re_inner := fun a ↦ by
      change ‖e a.val‖ ^ 2 = RCLike.re ⟪e a.val, e a.val⟫_ℝ
      exact InnerProductSpace.norm_sq_eq_re_inner (e a.val)
    conj_inner_symm := fun a b ↦ by
      change starRingEnd ℝ ⟪e b.val, e a.val⟫_ℝ = ⟪e a.val, e b.val⟫_ℝ
      exact InnerProductSpace.conj_inner_symm (𝕜 := ℝ) (e a.val) (e b.val)
    add_left := fun a b c ↦ by
      change ⟪e (e.symm (e a.val + e b.val)), e c.val⟫_ℝ =
        ⟪e a.val, e c.val⟫_ℝ + ⟪e b.val, e c.val⟫_ℝ
      rw [e.apply_symm_apply]
      exact InnerProductSpace.add_left (e a.val) (e b.val) (e c.val)
    smul_left := fun a b c ↦ by
      change ⟪e (e.symm (c • e a.val)), e b.val⟫_ℝ = starRingEnd ℝ c * ⟪e a.val, e b.val⟫_ℝ
      rw [e.apply_symm_apply]
      exact InnerProductSpace.smul_left (e a.val) (e b.val) c }

private noncomputable def transportedHilbertEquiv {α : Type u} [MetricSpace α] {H : Type v}
    [NormedAddCommGroup H] (e : α ≃ᵢ H) : α ≃ᵢ TransportedHilbert e where
  toFun a := ⟨a⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private theorem transportedHilbert_completeSpace {α : Type u} [MetricSpace α] {H : Type v}
    [NormedAddCommGroup H] [CompleteSpace H] (e : α ≃ᵢ H) :
    CompleteSpace (TransportedHilbert e) :=
  ((e.symm.trans (transportedHilbertEquiv e)).symm).completeSpace

/-- A subset $A \subseteq X$ of a metric space is isometric to a Hilbert space if there exist a
real Hilbert space $H$ (in the same universe as $X$) and an isometric equivalence
$A \simeq_i H$. -/
def IsIsometricToHilbert {X : Type u} [MetricSpace X] (A : Set X) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
    Nonempty (↥A ≃ᵢ H)

/-- Definitional unfolding of `IsIsometricToHilbert`. -/
theorem isIsometricToHilbert_def {X : Type u} [MetricSpace X] (A : Set X) :
    IsIsometricToHilbert A =
      (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H), Nonempty (↥A ≃ᵢ H)) := (rfl)

/-- Logical characterization of `IsIsometricToHilbert`. -/
@[grind =] theorem isIsometricToHilbert_iff {X : Type u} [MetricSpace X] {A : Set X} :
    IsIsometricToHilbert A ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H), Nonempty (↥A ≃ᵢ H) := Iff.rfl

/-- Transporting a real Hilbert space across an arbitrary-universe isometric equivalence
$A \simeq_i H$ shows `IsIsometricToHilbert A`. -/
theorem IsIsometricToHilbert.of_isometryEquiv {X : Type u} [MetricSpace X] {A : Set X}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ↥A ≃ᵢ H) : IsIsometricToHilbert A :=
  ⟨TransportedHilbert e, inferInstance, inferInstance,
    transportedHilbert_completeSpace e, ⟨transportedHilbertEquiv e⟩⟩

/-- Every singleton $\{x\} \subseteq X$ is isometric to the zero-dimensional Hilbert space. -/
@[simp] theorem isIsometricToHilbert_singleton {X : Type u} [MetricSpace X] (x : X) :
    IsIsometricToHilbert ({x} : Set X) := by
  let e : ↥({x} : Set X) ≃ᵢ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨x, rfl⟩
      left_inv := fun a ↦ Subtype.ext a.2.symm
      right_inv := fun y ↦ by
        ext i
        exact Fin.elim0 i
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        have ha : a.1 = x := a.2
        have hb : b.1 = x := b.2
        change dist (0 : EuclideanSpace ℝ (Fin 0)) 0 = dist a.1 b.1
        rw [ha, hb, dist_self, dist_self] }
  exact IsIsometricToHilbert.of_isometryEquiv e

/-- Image of a Hilbert-isometric subset under an isometric equivalence is isometric to a Hilbert
space. -/
theorem IsIsometricToHilbert.isometryEquiv_image {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {A : Set X}
    (hA : IsIsometricToHilbert A) : IsIsometricToHilbert (Φ '' A) := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := hA
  let eImg : ↥(Φ '' A) ≃ᵢ ↥A :=
    { toFun := fun y ↦ ⟨Φ.symm y.1, by
        rcases y.2 with ⟨a, ha, hay⟩
        rw [← hay, Φ.symm_apply_apply]
        exact ha⟩
      invFun := fun a ↦ ⟨Φ a.1, ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
      right_inv := fun a ↦ Subtype.ext (Φ.symm_apply_apply a.1)
      isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ Φ.symm.dist_eq y₁.1 y₂.1 }
  exact IsIsometricToHilbert.of_isometryEquiv (eImg.trans e)

/-- Preimage of a Hilbert-isometric subset under an isometric equivalence is isometric to a
Hilbert space. -/
theorem IsIsometricToHilbert.preimage_isometryEquiv {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {A' : Set X'}
    (hA' : IsIsometricToHilbert A') : IsIsometricToHilbert (Φ ⁻¹' A') := by
  have h := hA'.isometryEquiv_image Φ.symm
  rwa [IsometryEquiv.image_symm] at h

/-- Invariance of `IsIsometricToHilbert` under an isometric equivalence. -/
@[simp, grind =] theorem isIsometricToHilbert_image_isometryEquiv_iff {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {A : Set X} :
    IsIsometricToHilbert (Φ '' A) ↔ IsIsometricToHilbert A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isometryEquiv_image Φ⟩
  have h' := h.preimage_isometryEquiv Φ
  rwa [Set.preimage_image_eq _ Φ.injective] at h'

/-- Any subset isometric to a Hilbert space is complete as a subtype. -/
theorem IsIsometricToHilbert.completeSpace {X : Type u} [MetricSpace X] {A : Set X}
    (hA : IsIsometricToHilbert A) : CompleteSpace ↥A := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := hA
  exact e.completeSpace

/-- Any subset isometric to a Hilbert space is closed in the ambient metric space. -/
theorem IsIsometricToHilbert.isClosed {X : Type u} [MetricSpace X] {A : Set X}
    (hA : IsIsometricToHilbert A) : IsClosed A :=
  (completeSpace_coe_iff_isComplete.mp hA.completeSpace).isClosed

/-- Any subset isometric to a Hilbert space is nonempty. -/
theorem IsIsometricToHilbert.nonempty {X : Type u} [MetricSpace X] {A : Set X}
    (hA : IsIsometricToHilbert A) : A.Nonempty := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := hA
  exact ⟨(e.symm 0).1, (e.symm 0).2⟩

/-- The family $\mathcal{F}_x^0$ of pointed factor subsets of $X$ at $x$ that are isometric to
a real Hilbert space. -/
def hilbertFactorSubsets {X : Type u} [MetricSpace X] (x : X) : Set (Set X) :=
  {A : Set X | IsFactorSubset x A ∧ IsIsometricToHilbert A}

/-- Definitional unfolding of `hilbertFactorSubsets`. -/
theorem hilbertFactorSubsets_def {X : Type u} [MetricSpace X] (x : X) :
    hilbertFactorSubsets x = {A : Set X | IsFactorSubset x A ∧ IsIsometricToHilbert A} := (rfl)

/-- Membership in `hilbertFactorSubsets x`. -/
@[simp, grind =] theorem mem_hilbertFactorSubsets_iff {X : Type u} [MetricSpace X]
    {x : X} {A : Set X} :
    A ∈ hilbertFactorSubsets x ↔ IsFactorSubset x A ∧ IsIsometricToHilbert A := Iff.rfl

/-- The singleton $\{x\}$ belongs to $\mathcal{F}_x^0$. -/
theorem singleton_mem_hilbertFactorSubsets {X : Type u} [MetricSpace X] (x : X) :
    ({x} : Set X) ∈ hilbertFactorSubsets x :=
  ⟨isFactorSubset_singleton x, isIsometricToHilbert_singleton x⟩

/-- Invariance of `hilbertFactorSubsets` under an isometric equivalence in the same universe. -/
@[grind =] theorem hilbertFactorSubsets_image_isometryEquiv_iff {X X' : Type u}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {x : X} {A : Set X} :
    Φ '' A ∈ hilbertFactorSubsets (Φ x) ↔ A ∈ hilbertFactorSubsets x := by
  simp only [mem_hilbertFactorSubsets_iff, isFactorSubset_image_isometryEquiv_iff,
    isIsometricToHilbert_image_isometryEquiv_iff]

end HilbertSubsets

/-! ### Linearity of pointed isometries and chain-union pre-Hilbert spaces -/

section ChainUnionPreHilbert

/-- A basepoint-preserving isometry $f : E_1 \to E_2$ between real inner product spaces
preserves inner products, addition, and real scalar multiplication. -/
theorem isometry_realLinear_of_map_zero {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂} (hf : Isometry f) (hf0 : f 0 = 0) :
    (∀ u v : E₁, ⟪f u, f v⟫_ℝ = ⟪u, v⟫_ℝ) ∧
      (∀ u v : E₁, f (u + v) = f u + f v) ∧
      (∀ (c : ℝ) (u : E₁), f (c • u) = c • f u) := by
  have hnorm : ∀ u : E₁, ‖f u‖ = ‖u‖ := fun u ↦ by
    simpa [dist_zero_right, hf0] using hf.dist_eq u 0
  have hinner : ∀ u v : E₁, ⟪f u, f v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ by
    have hdist : dist (f u) (f v) ^ 2 = dist u v ^ 2 := by rw [hf.dist_eq]
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm u, hnorm v] at hdist
    linarith
  refine ⟨hinner, fun u v ↦ ?_, fun c u ↦ ?_⟩
  · have hsq : ‖f (u + v) - (f u + f v)‖ ^ 2 = 0 := by
      calc
        ‖f (u + v) - (f u + f v)‖ ^ 2
            = ‖f (u + v)‖ ^ 2 - 2 * ⟪f (u + v), f u + f v⟫_ℝ + ‖f u + f v‖ ^ 2 :=
          norm_sub_sq_real _ _
        _ = ‖u + v‖ ^ 2 - 2 * (⟪u + v, u⟫_ℝ + ⟪u + v, v⟫_ℝ) +
              (‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by
          rw [inner_add_right, norm_add_sq_real, hnorm, hnorm, hnorm, hinner, hinner, hinner]
        _ = 0 := by
          rw [norm_add_sq_real, inner_add_left, inner_add_left,
            real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm,
            real_inner_comm v u]
          ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · have hsq : ‖f (c • u) - c • f u‖ ^ 2 = 0 := by
      calc
        ‖f (c • u) - c • f u‖ ^ 2
            = ‖f (c • u)‖ ^ 2 - 2 * ⟪f (c • u), c • f u⟫_ℝ + ‖c • f u‖ ^ 2 :=
          norm_sub_sq_real _ _
        _ = ‖c • u‖ ^ 2 - 2 * (c * ⟪c • u, u⟫_ℝ) + c ^ 2 * ‖u‖ ^ 2 := by
          rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm, hnorm,
            hinner]
        _ = 0 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
            real_inner_self_eq_norm_mul_norm]
          ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

universe u

private noncomputable def chainSpace {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (A : ↑I) : Type u :=
  Classical.choose (hIsub A.2).2

private noncomputable instance chainNormed {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (A : ↑I) :
    NormedAddCommGroup (chainSpace hIsub A) :=
  Classical.choose (Classical.choose_spec (hIsub A.2).2)

private noncomputable instance chainInner {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (A : ↑I) :
    InnerProductSpace ℝ (chainSpace hIsub A) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (hIsub A.2).2))

private noncomputable def chainEquivRaw {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (A : ↑I) : ↥A.1 ≃ᵢ chainSpace hIsub A :=
  Classical.choice (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hIsub A.2).2))))

private noncomputable def chainEquiv {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (A : ↑I) : ↥A.1 ≃ᵢ chainSpace hIsub A where
  toFun a := chainEquivRaw hIsub A a - chainEquivRaw hIsub A ⟨x, (hIsub A.2).1.mem⟩
  invFun v := (chainEquivRaw hIsub A).symm (v + chainEquivRaw hIsub A ⟨x, (hIsub A.2).1.mem⟩)
  left_inv a := by simp
  right_inv v := by simp
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    change dist (chainEquivRaw hIsub A a - chainEquivRaw hIsub A ⟨x, (hIsub A.2).1.mem⟩)
        (chainEquivRaw hIsub A b - chainEquivRaw hIsub A ⟨x, (hIsub A.2).1.mem⟩) = dist a b
    rw [dist_sub_right, (chainEquivRaw hIsub A).dist_eq]

private lemma chainEquiv_base {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (A : ↑I) :
    chainEquiv hIsub A ⟨x, (hIsub A.2).1.mem⟩ = 0 :=
  sub_self _

private lemma chainTransition_linear {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) {A B : ↑I} (hAB : A.1 ⊆ B.1) :
    let f : chainSpace hIsub A → chainSpace hIsub B :=
      fun v ↦ chainEquiv hIsub B
        ⟨((chainEquiv hIsub A).symm v).1, hAB ((chainEquiv hIsub A).symm v).2⟩
    (∀ v₁ v₂, ⟪f v₁, f v₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ) ∧
      (∀ v₁ v₂, f (v₁ + v₂) = f v₁ + f v₂) ∧
      (∀ (c : ℝ) v, f (c • v) = c • f v) := by
  intro f
  have hf_iso : Isometry f := Isometry.of_dist_eq fun v₁ v₂ ↦ by
    change dist (chainEquiv hIsub B _) (chainEquiv hIsub B _) = dist v₁ v₂
    rw [(chainEquiv hIsub B).dist_eq]
    change dist ((chainEquiv hIsub A).symm v₁).1 ((chainEquiv hIsub A).symm v₂).1 = dist v₁ v₂
    exact ((chainEquiv hIsub A).symm.dist_eq v₁ v₂)
  have hf0 : f 0 = 0 := by
    have hbase : (chainEquiv hIsub A).symm 0 = ⟨x, (hIsub A.2).1.mem⟩ :=
      (chainEquiv hIsub A).symm_apply_eq.mpr (chainEquiv_base hIsub A).symm
    change chainEquiv hIsub B ⟨((chainEquiv hIsub A).symm 0).1, _⟩ = 0
    rw [hbase]
    exact chainEquiv_base hIsub B
  exact isometry_realLinear_of_map_zero hf_iso hf0

private lemma exists_mem_chain_two {X : Type u} {I : Set (Set X)}
    (hIchain : IsChain (· ⊆ ·) I) (u₁ u₂ : ↥(⋃₀ I)) :
    ∃ A : ↑I, u₁.1 ∈ A.1 ∧ u₂.1 ∈ A.1 := by
  obtain ⟨A₁, hA₁, hu₁⟩ := u₁.2
  obtain ⟨A₂, hA₂, hu₂⟩ := u₂.2
  rcases hIchain.total hA₁ hA₂ with h12 | h21
  · exact ⟨⟨A₂, hA₂⟩, h12 hu₁, hu₂⟩
  · exact ⟨⟨A₁, hA₁⟩, hu₁, h21 hu₂⟩

private lemma exists_mem_chain_three {X : Type u} {I : Set (Set X)}
    (hIchain : IsChain (· ⊆ ·) I) (u₁ u₂ u₃ : ↥(⋃₀ I)) :
    ∃ A : ↑I, u₁.1 ∈ A.1 ∧ u₂.1 ∈ A.1 ∧ u₃.1 ∈ A.1 := by
  obtain ⟨A₁₂, hu₁, hu₂⟩ := exists_mem_chain_two hIchain u₁ u₂
  obtain ⟨A₃, hA₃, hu₃⟩ := u₃.2
  rcases hIchain.total A₁₂.2 hA₃ with h12_3 | h3_12
  · exact ⟨⟨A₃, hA₃⟩, h12_3 hu₁, h12_3 hu₂, hu₃⟩
  · exact ⟨A₁₂, hu₁, hu₂, h3_12 hu₃⟩

/-- Carrier wrapping $\bigcup_{A \in I} A$ for a nonempty chain $I \subseteq \mathcal{F}_x^0$,
endowed with the pre-Hilbert space operations induced by the chain members. -/
private structure ChainUnionCarrier {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I)
    (hIne : I.Nonempty) : Type u where
  val : ↥(⋃₀ I)

private lemma ChainUnionCarrier.ext {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    {u v : ChainUnionCarrier hIsub hIchain hIne} (h : u.val.1 = v.val.1) : u = v := by
  cases u
  cases v
  congr 1
  exact Subtype.ext h

private lemma chainAdd_subset_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) {A B : ↑I} (hAB : A.1 ⊆ B.1) {u v : X}
    (huA : u ∈ A.1) (hvA : v ∈ A.1) :
    ((chainEquiv hIsub B).symm
      (chainEquiv hIsub B ⟨u, hAB huA⟩ + chainEquiv hIsub B ⟨v, hAB hvA⟩)).1 =
      ((chainEquiv hIsub A).symm
        (chainEquiv hIsub A ⟨u, huA⟩ + chainEquiv hIsub A ⟨v, hvA⟩)).1 := by
  obtain ⟨_, hadd, _⟩ := chainTransition_linear hIsub hAB
  have h1 : chainEquiv hIsub B ⟨u, hAB huA⟩ + chainEquiv hIsub B ⟨v, hAB hvA⟩ =
      chainEquiv hIsub B ⟨((chainEquiv hIsub A).symm
        (chainEquiv hIsub A ⟨u, huA⟩ + chainEquiv hIsub A ⟨v, hvA⟩)).1,
        hAB ((chainEquiv hIsub A).symm _).2⟩ := by
    simpa using (hadd (chainEquiv hIsub A ⟨u, huA⟩) (chainEquiv hIsub A ⟨v, hvA⟩)).symm
  rw [h1, (chainEquiv hIsub B).symm_apply_apply]

private lemma chainNeg_subset_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) {A B : ↑I} (hAB : A.1 ⊆ B.1) {u : X}
    (huA : u ∈ A.1) :
    ((chainEquiv hIsub B).symm (-chainEquiv hIsub B ⟨u, hAB huA⟩)).1 =
      ((chainEquiv hIsub A).symm (-chainEquiv hIsub A ⟨u, huA⟩)).1 := by
  obtain ⟨_, _, hsmul⟩ := chainTransition_linear hIsub hAB
  have h1 : -chainEquiv hIsub B ⟨u, hAB huA⟩ =
      chainEquiv hIsub B ⟨((chainEquiv hIsub A).symm (-chainEquiv hIsub A ⟨u, huA⟩)).1,
        hAB ((chainEquiv hIsub A).symm _).2⟩ := by
    simpa [neg_one_smul] using (hsmul (-1) (chainEquiv hIsub A ⟨u, huA⟩)).symm
  rw [h1, (chainEquiv hIsub B).symm_apply_apply]

private lemma chainSmul_subset_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) {A B : ↑I} (hAB : A.1 ⊆ B.1) (c : ℝ) {u : X}
    (huA : u ∈ A.1) :
    ((chainEquiv hIsub B).symm (c • chainEquiv hIsub B ⟨u, hAB huA⟩)).1 =
      ((chainEquiv hIsub A).symm (c • chainEquiv hIsub A ⟨u, huA⟩)).1 := by
  obtain ⟨_, _, hsmul⟩ := chainTransition_linear hIsub hAB
  have h1 : c • chainEquiv hIsub B ⟨u, hAB huA⟩ =
      chainEquiv hIsub B ⟨((chainEquiv hIsub A).symm (c • chainEquiv hIsub A ⟨u, huA⟩)).1,
        hAB ((chainEquiv hIsub A).symm _).2⟩ := by
    simpa using (hsmul c (chainEquiv hIsub A ⟨u, huA⟩)).symm
  rw [h1, (chainEquiv hIsub B).symm_apply_apply]

private lemma chainInner_subset_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) {A B : ↑I} (hAB : A.1 ⊆ B.1) {u v : X}
    (huA : u ∈ A.1) (hvA : v ∈ A.1) :
    ⟪chainEquiv hIsub B ⟨u, hAB huA⟩, chainEquiv hIsub B ⟨v, hAB hvA⟩⟫_ℝ =
      ⟪chainEquiv hIsub A ⟨u, huA⟩, chainEquiv hIsub A ⟨v, hvA⟩⟫_ℝ := by
  obtain ⟨hinn, _, _⟩ := chainTransition_linear hIsub hAB
  simpa using hinn (chainEquiv hIsub A ⟨u, huA⟩) (chainEquiv hIsub A ⟨v, hvA⟩)

private noncomputable def chainAdd {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u v : ChainUnionCarrier hIsub hIchain hIne) : ChainUnionCarrier hIsub hIchain hIne :=
  let h := exists_mem_chain_two hIchain u.val v.val
  let A := Classical.choose h
  let hsp := Classical.choose_spec h
  let z := (chainEquiv hIsub A).symm
    (chainEquiv hIsub A ⟨u.val.1, hsp.1⟩ + chainEquiv hIsub A ⟨v.val.1, hsp.2⟩)
  ⟨⟨z.1, Set.mem_sUnion_of_mem z.2 A.2⟩⟩

private noncomputable def chainZero {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    ChainUnionCarrier hIsub hIchain hIne :=
  ⟨⟨x, Set.mem_sUnion_of_mem (hIsub hIne.some_mem).1.mem hIne.some_mem⟩⟩

private noncomputable def chainNeg {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u : ChainUnionCarrier hIsub hIchain hIne) : ChainUnionCarrier hIsub hIchain hIne :=
  let A : ↑I := ⟨Classical.choose u.val.2, (Classical.choose_spec u.val.2).1⟩
  let huA : u.val.1 ∈ A.1 := (Classical.choose_spec u.val.2).2
  let z := (chainEquiv hIsub A).symm (-chainEquiv hIsub A ⟨u.val.1, huA⟩)
  ⟨⟨z.1, Set.mem_sUnion_of_mem z.2 A.2⟩⟩

private noncomputable def chainSmul {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (c : ℝ) (u : ChainUnionCarrier hIsub hIchain hIne) : ChainUnionCarrier hIsub hIchain hIne :=
  let A : ↑I := ⟨Classical.choose u.val.2, (Classical.choose_spec u.val.2).1⟩
  let huA : u.val.1 ∈ A.1 := (Classical.choose_spec u.val.2).2
  let z := (chainEquiv hIsub A).symm (c • chainEquiv hIsub A ⟨u.val.1, huA⟩)
  ⟨⟨z.1, Set.mem_sUnion_of_mem z.2 A.2⟩⟩

private noncomputable def chainInnerOp {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u v : ChainUnionCarrier hIsub hIchain hIne) : ℝ :=
  let h := exists_mem_chain_two hIchain u.val v.val
  let A := Classical.choose h
  let hsp := Classical.choose_spec h
  ⟪chainEquiv hIsub A ⟨u.val.1, hsp.1⟩, chainEquiv hIsub A ⟨v.val.1, hsp.2⟩⟫_ℝ

private lemma chainAdd_val_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u v : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I}
    (huA : u.val.1 ∈ A.1) (hvA : v.val.1 ∈ A.1) :
    (chainAdd u v).val.1 =
      ((chainEquiv hIsub A).symm (chainEquiv hIsub A ⟨u.val.1, huA⟩ +
        chainEquiv hIsub A ⟨v.val.1, hvA⟩)).1 := by
  let h := exists_mem_chain_two hIchain u.val v.val
  let A₀ := Classical.choose h
  let hsp := Classical.choose_spec h
  change ((chainEquiv hIsub A₀).symm
    (chainEquiv hIsub A₀ ⟨u.val.1, hsp.1⟩ + chainEquiv hIsub A₀ ⟨v.val.1, hsp.2⟩)).1 = _
  rcases hIchain.total A.2 A₀.2 with hAA₀ | hA₀A
  · exact chainAdd_subset_eq hIsub hAA₀ huA hvA
  · exact (chainAdd_subset_eq hIsub hA₀A hsp.1 hsp.2).symm

private lemma chainAdd_mem {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u v : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I}
    (huA : u.val.1 ∈ A.1) (hvA : v.val.1 ∈ A.1) :
    (chainAdd u v).val.1 ∈ A.1 := by
  rw [chainAdd_val_eq u v huA hvA]
  exact ((chainEquiv hIsub A).symm _).2

private lemma chainEquiv_chainAdd {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u v : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I}
    (huA : u.val.1 ∈ A.1) (hvA : v.val.1 ∈ A.1) :
    chainEquiv hIsub A ⟨(chainAdd u v).val.1, chainAdd_mem u v huA hvA⟩ =
      chainEquiv hIsub A ⟨u.val.1, huA⟩ + chainEquiv hIsub A ⟨v.val.1, hvA⟩ := by
  have hsub : (⟨(chainAdd u v).val.1, chainAdd_mem u v huA hvA⟩ : ↥A.1) =
      (chainEquiv hIsub A).symm
        (chainEquiv hIsub A ⟨u.val.1, huA⟩ + chainEquiv hIsub A ⟨v.val.1, hvA⟩) :=
    Subtype.ext (chainAdd_val_eq u v huA hvA)
  rw [hsub, (chainEquiv hIsub A).apply_symm_apply]

private lemma chainNeg_val_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    (chainNeg u).val.1 = ((chainEquiv hIsub A).symm (-chainEquiv hIsub A ⟨u.val.1, huA⟩)).1 := by
  let A₀ : ↑I := ⟨Classical.choose u.val.2, (Classical.choose_spec u.val.2).1⟩
  let huA₀ : u.val.1 ∈ A₀.1 := (Classical.choose_spec u.val.2).2
  change ((chainEquiv hIsub A₀).symm (-chainEquiv hIsub A₀ ⟨u.val.1, huA₀⟩)).1 = _
  rcases hIchain.total A.2 A₀.2 with hAA₀ | hA₀A
  · exact chainNeg_subset_eq hIsub hAA₀ huA
  · exact (chainNeg_subset_eq hIsub hA₀A huA₀).symm

private lemma chainNeg_mem {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    (chainNeg u).val.1 ∈ A.1 := by
  rw [chainNeg_val_eq u huA]
  exact ((chainEquiv hIsub A).symm _).2

private lemma chainEquiv_chainNeg {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    chainEquiv hIsub A ⟨(chainNeg u).val.1, chainNeg_mem u huA⟩ =
      -chainEquiv hIsub A ⟨u.val.1, huA⟩ := by
  have hsub : (⟨(chainNeg u).val.1, chainNeg_mem u huA⟩ : ↥A.1) =
      (chainEquiv hIsub A).symm (-chainEquiv hIsub A ⟨u.val.1, huA⟩) :=
    Subtype.ext (chainNeg_val_eq u huA)
  rw [hsub, (chainEquiv hIsub A).apply_symm_apply]

private lemma chainSmul_val_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (c : ℝ) (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    (chainSmul c u).val.1 =
      ((chainEquiv hIsub A).symm (c • chainEquiv hIsub A ⟨u.val.1, huA⟩)).1 := by
  let A₀ : ↑I := ⟨Classical.choose u.val.2, (Classical.choose_spec u.val.2).1⟩
  let huA₀ : u.val.1 ∈ A₀.1 := (Classical.choose_spec u.val.2).2
  change ((chainEquiv hIsub A₀).symm (c • chainEquiv hIsub A₀ ⟨u.val.1, huA₀⟩)).1 = _
  rcases hIchain.total A.2 A₀.2 with hAA₀ | hA₀A
  · exact chainSmul_subset_eq hIsub hAA₀ c huA
  · exact (chainSmul_subset_eq hIsub hA₀A c huA₀).symm

private lemma chainSmul_mem {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (c : ℝ) (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    (chainSmul c u).val.1 ∈ A.1 := by
  rw [chainSmul_val_eq c u huA]
  exact ((chainEquiv hIsub A).symm _).2

private lemma chainEquiv_chainSmul {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (c : ℝ) (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    chainEquiv hIsub A ⟨(chainSmul c u).val.1, chainSmul_mem c u huA⟩ =
      c • chainEquiv hIsub A ⟨u.val.1, huA⟩ := by
  have hsub : (⟨(chainSmul c u).val.1, chainSmul_mem c u huA⟩ : ↥A.1) =
      (chainEquiv hIsub A).symm (c • chainEquiv hIsub A ⟨u.val.1, huA⟩) :=
    Subtype.ext (chainSmul_val_eq c u huA)
  rw [hsub, (chainEquiv hIsub A).apply_symm_apply]

private lemma chainInnerOp_eq {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u v : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I}
    (huA : u.val.1 ∈ A.1) (hvA : v.val.1 ∈ A.1) :
    chainInnerOp u v =
      ⟪chainEquiv hIsub A ⟨u.val.1, huA⟩, chainEquiv hIsub A ⟨v.val.1, hvA⟩⟫_ℝ := by
  let h := exists_mem_chain_two hIchain u.val v.val
  let A₀ := Classical.choose h
  let hsp := Classical.choose_spec h
  change ⟪chainEquiv hIsub A₀ ⟨u.val.1, hsp.1⟩, chainEquiv hIsub A₀ ⟨v.val.1, hsp.2⟩⟫_ℝ = _
  rcases hIchain.total A.2 A₀.2 with hAA₀ | hA₀A
  · exact chainInner_subset_eq hIsub hAA₀ huA hvA
  · exact (chainInner_subset_eq hIsub hA₀A hsp.1 hsp.2).symm

private lemma chainNorm_eq_norm_chainEquiv {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    {hIsub : I ⊆ hilbertFactorSubsets x} {hIchain : IsChain (· ⊆ ·) I} {hIne : I.Nonempty}
    (u : ChainUnionCarrier hIsub hIchain hIne) {A : ↑I} (huA : u.val.1 ∈ A.1) :
    dist u.val.1 x = ‖chainEquiv hIsub A ⟨u.val.1, huA⟩‖ := by
  have hxA : x ∈ A.1 := (hIsub A.2).1.mem
  have h1 : dist u.val.1 x = dist (⟨u.val.1, huA⟩ : ↥A.1) ⟨x, hxA⟩ := rfl
  rw [h1, ← (chainEquiv hIsub A).dist_eq, chainEquiv_base, dist_zero_right]

@[instance_reducible]
private noncomputable def ChainUnionCarrier.instMetricSpace {X : Type u} [MetricSpace X] {x : X}
    {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I)
    (hIne : I.Nonempty) : MetricSpace (ChainUnionCarrier hIsub hIchain hIne) :=
  MetricSpace.induced ChainUnionCarrier.val
    (fun _ _ h ↦ ChainUnionCarrier.ext (congrArg Subtype.val h)) inferInstance

@[instance_reducible]
private noncomputable def ChainUnionCarrier.instAddCommGroup {X : Type u} [MetricSpace X] {x : X}
    {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I)
    (hIne : I.Nonempty) : AddCommGroup (ChainUnionCarrier hIsub hIchain hIne) :=
  let instZero : Zero (ChainUnionCarrier hIsub hIchain hIne) := ⟨chainZero hIsub hIchain hIne⟩
  let instAdd : Add (ChainUnionCarrier hIsub hIchain hIne) := ⟨chainAdd⟩
  let instNeg : Neg (ChainUnionCarrier hIsub hIchain hIne) := ⟨chainNeg⟩
  let instNSmul := @nsmulRec _ instZero instAdd
  let instZSMul := @zsmulRec _ instZero instAdd instNeg instNSmul
  { add := instAdd.add
    add_assoc := fun u v w ↦ by
      obtain ⟨A, huA, hvA, hwA⟩ := exists_mem_chain_three hIchain u.val v.val w.val
      apply ChainUnionCarrier.ext
      have huvA := chainAdd_mem u v huA hvA
      have hvwA := chainAdd_mem v w hvA hwA
      have hlhsA := chainAdd_mem (chainAdd u v) w huvA hwA
      have hrhsA := chainAdd_mem u (chainAdd v w) huA hvwA
      change (⟨(chainAdd (chainAdd u v) w).val.1, hlhsA⟩ : ↥A.1).1 =
        (⟨(chainAdd u (chainAdd v w)).val.1, hrhsA⟩ : ↥A.1).1
      congr 1
      apply (chainEquiv hIsub A).injective
      rw [chainEquiv_chainAdd (chainAdd u v) w huvA hwA, chainEquiv_chainAdd u v huA hvA,
        chainEquiv_chainAdd u (chainAdd v w) huA hvwA, chainEquiv_chainAdd v w hvA hwA, add_assoc]
    zero := instZero.zero
    zero_add := fun u ↦ by
      obtain ⟨A, hA, huA⟩ := u.val.2
      let A' : ↑I := ⟨A, hA⟩
      have huA' : u.val.1 ∈ A'.1 := huA
      have hxA : (chainZero hIsub hIchain hIne).val.1 ∈ A'.1 := (hIsub hA).1.mem
      apply ChainUnionCarrier.ext
      have hlhsA := chainAdd_mem (chainZero hIsub hIchain hIne) u hxA huA'
      change (⟨(chainAdd (chainZero hIsub hIchain hIne) u).val.1, hlhsA⟩ : ↥A'.1).1 =
        (⟨u.val.1, huA'⟩ : ↥A'.1).1
      congr 1
      apply (chainEquiv hIsub A').injective
      rw [chainEquiv_chainAdd (chainZero hIsub hIchain hIne) u hxA huA']
      have hz : chainEquiv hIsub A' ⟨(chainZero hIsub hIchain hIne).val.1, hxA⟩ = 0 :=
        chainEquiv_base hIsub A'
      rw [hz, zero_add]
    add_zero := fun u ↦ by
      obtain ⟨A, hA, huA⟩ := u.val.2
      let A' : ↑I := ⟨A, hA⟩
      have huA' : u.val.1 ∈ A'.1 := huA
      have hxA : (chainZero hIsub hIchain hIne).val.1 ∈ A'.1 := (hIsub hA).1.mem
      apply ChainUnionCarrier.ext
      have hlhsA := chainAdd_mem u (chainZero hIsub hIchain hIne) huA' hxA
      change (⟨(chainAdd u (chainZero hIsub hIchain hIne)).val.1, hlhsA⟩ : ↥A'.1).1 =
        (⟨u.val.1, huA'⟩ : ↥A'.1).1
      congr 1
      apply (chainEquiv hIsub A').injective
      rw [chainEquiv_chainAdd u (chainZero hIsub hIchain hIne) huA' hxA]
      have hz : chainEquiv hIsub A' ⟨(chainZero hIsub hIchain hIne).val.1, hxA⟩ = 0 :=
        chainEquiv_base hIsub A'
      rw [hz, add_zero]
    nsmul := instNSmul
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    neg := instNeg.neg
    zsmul := instZSMul
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := fun u ↦ by
      obtain ⟨A, hA, huA⟩ := u.val.2
      let A' : ↑I := ⟨A, hA⟩
      have huA' : u.val.1 ∈ A'.1 := huA
      have hnuA := chainNeg_mem u huA'
      have hxA : (chainZero hIsub hIchain hIne).val.1 ∈ A'.1 := (hIsub hA).1.mem
      have hlhsA := chainAdd_mem (chainNeg u) u hnuA huA'
      apply ChainUnionCarrier.ext
      change (⟨(chainAdd (chainNeg u) u).val.1, hlhsA⟩ : ↥A'.1).1 =
        (⟨(chainZero hIsub hIchain hIne).val.1, hxA⟩ : ↥A'.1).1
      congr 1
      apply (chainEquiv hIsub A').injective
      rw [chainEquiv_chainAdd (chainNeg u) u hnuA huA', chainEquiv_chainNeg u huA', neg_add_cancel]
      exact (chainEquiv_base hIsub A').symm
    add_comm := fun u v ↦ by
      obtain ⟨A, huA, hvA⟩ := exists_mem_chain_two hIchain u.val v.val
      apply ChainUnionCarrier.ext
      have hlhsA := chainAdd_mem u v huA hvA
      have hrhsA := chainAdd_mem v u hvA huA
      change (⟨(chainAdd u v).val.1, hlhsA⟩ : ↥A.1).1 = (⟨(chainAdd v u).val.1, hrhsA⟩ : ↥A.1).1
      congr 1
      apply (chainEquiv hIsub A).injective
      rw [chainEquiv_chainAdd u v huA hvA, chainEquiv_chainAdd v u hvA huA, add_comm] }

private noncomputable instance ChainUnionCarrier.instNormedAddCommGroup {X : Type u}
    [MetricSpace X] {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    NormedAddCommGroup (ChainUnionCarrier hIsub hIchain hIne) :=
  { toAddCommGroup := ChainUnionCarrier.instAddCommGroup hIsub hIchain hIne
    toMetricSpace := ChainUnionCarrier.instMetricSpace hIsub hIchain hIne
    norm := fun u ↦ dist u.val.1 x
    dist_eq := fun u v ↦ by
      obtain ⟨A, huA, hvA⟩ := exists_mem_chain_two hIchain u.val v.val
      have hnuA := chainNeg_mem u huA
      have hsubA := chainAdd_mem (chainNeg u) v hnuA hvA
      change dist u.val.1 v.val.1 = dist (chainAdd (chainNeg u) v).val.1 x
      rw [chainNorm_eq_norm_chainEquiv (chainAdd (chainNeg u) v) hsubA,
        chainEquiv_chainAdd (chainNeg u) v hnuA hvA, chainEquiv_chainNeg u huA,
        ← dist_eq_norm_neg_add, (chainEquiv hIsub A).dist_eq]
      rfl }

@[instance_reducible]
private noncomputable def ChainUnionCarrier.instModule {X : Type u} [MetricSpace X] {x : X}
    {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I)
    (hIne : I.Nonempty) : Module ℝ (ChainUnionCarrier hIsub hIchain hIne) where
  smul := chainSmul
  one_smul u := by
    obtain ⟨A, hA, huA⟩ := u.val.2
    let A' : ↑I := ⟨A, hA⟩
    have huA' : u.val.1 ∈ A'.1 := huA
    have h1uA := chainSmul_mem 1 u huA'
    apply ChainUnionCarrier.ext
    change (⟨(chainSmul 1 u).val.1, h1uA⟩ : ↥A'.1).1 = (⟨u.val.1, huA'⟩ : ↥A'.1).1
    congr 1
    apply (chainEquiv hIsub A').injective
    rw [chainEquiv_chainSmul 1 u huA', one_smul]
  mul_smul c₁ c₂ u := by
    obtain ⟨A, hA, huA⟩ := u.val.2
    let A' : ↑I := ⟨A, hA⟩
    have huA' : u.val.1 ∈ A'.1 := huA
    have h2uA := chainSmul_mem c₂ u huA'
    have hlhsA := chainSmul_mem (c₁ * c₂) u huA'
    have hrhsA := chainSmul_mem c₁ (chainSmul c₂ u) h2uA
    apply ChainUnionCarrier.ext
    change (⟨(chainSmul (c₁ * c₂) u).val.1, hlhsA⟩ : ↥A'.1).1 =
      (⟨(chainSmul c₁ (chainSmul c₂ u)).val.1, hrhsA⟩ : ↥A'.1).1
    congr 1
    apply (chainEquiv hIsub A').injective
    rw [chainEquiv_chainSmul (c₁ * c₂) u huA', chainEquiv_chainSmul c₁ (chainSmul c₂ u) h2uA,
      chainEquiv_chainSmul c₂ u huA', mul_smul]
  smul_zero c := by
    let A₀ : ↑I := ⟨hIne.some, hIne.some_mem⟩
    have hxA : (0 : ChainUnionCarrier hIsub hIchain hIne).val.1 ∈ A₀.1 :=
      (hIsub hIne.some_mem).1.mem
    have hcxA := chainSmul_mem c (0 : ChainUnionCarrier hIsub hIchain hIne) hxA
    apply ChainUnionCarrier.ext
    change (⟨(chainSmul c 0).val.1, hcxA⟩ : ↥A₀.1).1 =
      (⟨(0 : ChainUnionCarrier hIsub hIchain hIne).val.1, hxA⟩ : ↥A₀.1).1
    congr 1
    apply (chainEquiv hIsub A₀).injective
    rw [chainEquiv_chainSmul c 0 hxA]
    have hz : chainEquiv hIsub A₀ ⟨(0 : ChainUnionCarrier hIsub hIchain hIne).val.1, hxA⟩ = 0 :=
      chainEquiv_base hIsub A₀
    rw [hz, smul_zero]
  smul_add c u v := by
    obtain ⟨A, huA, hvA⟩ := exists_mem_chain_two hIchain u.val v.val
    have huvA := chainAdd_mem u v huA hvA
    have hlhsA := chainSmul_mem c (chainAdd u v) huvA
    have hcuA := chainSmul_mem c u huA
    have hcvA := chainSmul_mem c v hvA
    have hrhsA := chainAdd_mem (chainSmul c u) (chainSmul c v) hcuA hcvA
    apply ChainUnionCarrier.ext
    change (⟨(chainSmul c (chainAdd u v)).val.1, hlhsA⟩ : ↥A.1).1 =
      (⟨(chainAdd (chainSmul c u) (chainSmul c v)).val.1, hrhsA⟩ : ↥A.1).1
    congr 1
    apply (chainEquiv hIsub A).injective
    rw [chainEquiv_chainSmul c (chainAdd u v) huvA, chainEquiv_chainAdd u v huA hvA,
      chainEquiv_chainAdd (chainSmul c u) (chainSmul c v) hcuA hcvA,
      chainEquiv_chainSmul c u huA, chainEquiv_chainSmul c v hvA, smul_add]
  add_smul c₁ c₂ u := by
    obtain ⟨A, hA, huA⟩ := u.val.2
    let A' : ↑I := ⟨A, hA⟩
    have huA' : u.val.1 ∈ A'.1 := huA
    have hlhsA := chainSmul_mem (c₁ + c₂) u huA'
    have h1uA := chainSmul_mem c₁ u huA'
    have h2uA := chainSmul_mem c₂ u huA'
    have hrhsA := chainAdd_mem (chainSmul c₁ u) (chainSmul c₂ u) h1uA h2uA
    apply ChainUnionCarrier.ext
    change (⟨(chainSmul (c₁ + c₂) u).val.1, hlhsA⟩ : ↥A'.1).1 =
      (⟨(chainAdd (chainSmul c₁ u) (chainSmul c₂ u)).val.1, hrhsA⟩ : ↥A'.1).1
    congr 1
    apply (chainEquiv hIsub A').injective
    rw [chainEquiv_chainSmul (c₁ + c₂) u huA',
      chainEquiv_chainAdd (chainSmul c₁ u) (chainSmul c₂ u) h1uA h2uA,
      chainEquiv_chainSmul c₁ u huA', chainEquiv_chainSmul c₂ u huA', add_smul]
  zero_smul u := by
    obtain ⟨A, hA, huA⟩ := u.val.2
    let A' : ↑I := ⟨A, hA⟩
    have huA' : u.val.1 ∈ A'.1 := huA
    have h0uA := chainSmul_mem 0 u huA'
    have hxA : (0 : ChainUnionCarrier hIsub hIchain hIne).val.1 ∈ A'.1 := (hIsub hA).1.mem
    apply ChainUnionCarrier.ext
    change (⟨(chainSmul 0 u).val.1, h0uA⟩ : ↥A'.1).1 =
      (⟨(0 : ChainUnionCarrier hIsub hIchain hIne).val.1, hxA⟩ : ↥A'.1).1
    congr 1
    apply (chainEquiv hIsub A').injective
    rw [chainEquiv_chainSmul 0 u huA', zero_smul]
    exact (chainEquiv_base hIsub A').symm

@[instance_reducible]
private noncomputable def ChainUnionCarrier.instNormedSpace {X : Type u} [MetricSpace X] {x : X}
    {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I)
    (hIne : I.Nonempty) : NormedSpace ℝ (ChainUnionCarrier hIsub hIchain hIne) :=
  { ChainUnionCarrier.instModule hIsub hIchain hIne with
    norm_smul_le := fun c u ↦ by
      obtain ⟨A, hA, huA⟩ := u.val.2
      let A' : ↑I := ⟨A, hA⟩
      have huA' : u.val.1 ∈ A'.1 := huA
      have hcuA := chainSmul_mem c u huA'
      change dist (chainSmul c u).val.1 x ≤ ‖c‖ * dist u.val.1 x
      rw [chainNorm_eq_norm_chainEquiv (chainSmul c u) hcuA,
        chainNorm_eq_norm_chainEquiv u huA', chainEquiv_chainSmul c u huA']
      exact norm_smul_le c _ }

private noncomputable instance ChainUnionCarrier.instInnerProductSpace {X : Type u}
    [MetricSpace X] {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    InnerProductSpace ℝ (ChainUnionCarrier hIsub hIchain hIne) :=
  { ChainUnionCarrier.instNormedSpace hIsub hIchain hIne with
    inner := chainInnerOp
    norm_sq_eq_re_inner := fun u ↦ by
      obtain ⟨A, hA, huA⟩ := u.val.2
      let A' : ↑I := ⟨A, hA⟩
      have huA' : u.val.1 ∈ A'.1 := huA
      change dist u.val.1 x ^ 2 = RCLike.re (chainInnerOp u u)
      rw [chainNorm_eq_norm_chainEquiv u huA', chainInnerOp_eq u u huA' huA']
      exact InnerProductSpace.norm_sq_eq_re_inner _
    conj_inner_symm := fun u v ↦ by
      obtain ⟨A, huA, hvA⟩ := exists_mem_chain_two hIchain u.val v.val
      change starRingEnd ℝ (chainInnerOp v u) = chainInnerOp u v
      rw [chainInnerOp_eq v u hvA huA, chainInnerOp_eq u v huA hvA]
      exact InnerProductSpace.conj_inner_symm _ _
    add_left := fun u v w ↦ by
      obtain ⟨A, huA, hvA, hwA⟩ := exists_mem_chain_three hIchain u.val v.val w.val
      have huvA := chainAdd_mem u v huA hvA
      change chainInnerOp (chainAdd u v) w = chainInnerOp u w + chainInnerOp v w
      rw [chainInnerOp_eq (chainAdd u v) w huvA hwA, chainInnerOp_eq u w huA hwA,
        chainInnerOp_eq v w hvA hwA, chainEquiv_chainAdd u v huA hvA]
      exact InnerProductSpace.add_left _ _ _
    smul_left := fun u v c ↦ by
      obtain ⟨A, huA, hvA⟩ := exists_mem_chain_two hIchain u.val v.val
      have hcuA := chainSmul_mem c u huA
      change chainInnerOp (chainSmul c u) v = starRingEnd ℝ c * chainInnerOp u v
      rw [chainInnerOp_eq (chainSmul c u) v hcuA hvA, chainInnerOp_eq u v huA hvA,
        chainEquiv_chainSmul c u huA]
      exact InnerProductSpace.smul_left _ _ _ }

/-- If $X$ is complete and $I \subseteq \mathcal{F}_x^0$ is a nonempty chain, then
$H = \overline{\bigcup_{A \in I} A}$ is isometric to a real Hilbert space (specifically, to the
completion of the pre-Hilbert space $\bigcup_{A \in I} A$). -/
theorem isIsometricToHilbert_chain_closure {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    IsIsometricToHilbert (closure (⋃₀ I)) := by
  let U := ChainUnionCarrier hIsub hIchain hIne
  let H : Set X := closure (⋃₀ I)
  have hComplH : CompleteSpace ↥H := isClosed_closure.completeSpace_coe
  let incl : U → ↥H := fun u ↦ ⟨u.val.1, subset_closure u.val.2⟩
  have hIso : Isometry incl := Isometry.of_dist_eq fun _ _ ↦ rfl
  let extIncl : UniformSpace.Completion U → ↥H := UniformSpace.Completion.extension incl
  have hExtIso : Isometry extIncl := hIso.completion_extension
  have hClosedRange : IsClosed (Set.range extIncl) :=
    hExtIso.isUniformInducing.isComplete_range.isClosed
  have hDenseRange : DenseRange incl := by
    rw [denseRange_iff_closure_range]
    ext h
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hyU, hyDist⟩ := Metric.mem_closure_iff.mp h.2 ε hε
    refine ⟨incl ⟨⟨y, hyU⟩⟩, Set.mem_range_self _, ?_⟩
    exact hyDist
  have hSubRange : Set.range incl ⊆ Set.range extIncl := by
    rintro _ ⟨u, rfl⟩
    exact ⟨(u : UniformSpace.Completion U),
      UniformSpace.Completion.extension_coe hIso.uniformContinuous u⟩
  have hSurj : Function.Surjective extIncl := by
    intro h
    have hmem : h ∈ Set.univ := Set.mem_univ h
    rw [← hDenseRange.closure_eq] at hmem
    exact hClosedRange.closure_subset_iff.mpr hSubRange hmem
  let e : UniformSpace.Completion U ≃ᵢ ↥H :=
    { toEquiv := Equiv.ofBijective extIncl ⟨hExtIso.injective, hSurj⟩
      isometry_toFun := hExtIso }
  exact IsIsometricToHilbert.of_isometryEquiv e.symm

end ChainUnionPreHilbert

/-! ### Factor-subset property of the chain closure and Zorn's Lemma -/

section ZornMaximal

universe u

private lemma chain_directed {X : Type u} {I : Set (Set X)} (hIchain : IsChain (· ⊆ ·) I) :
    IsDirectedOrder ↑I :=
  ⟨fun A B ↦ by
    rcases hIchain.total A.2 B.2 with hAB | hBA
    · exact ⟨B, hAB, le_rfl⟩
    · exact ⟨A, le_rfl, hBA⟩⟩

private lemma cauchy_map_atTop_of_antitone_sq {ι X : Type*} [MetricSpace X]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → X} {g : ι → ℝ} (hg_anti : Antitone g) (hg_bdd : ∀ i, 0 ≤ g i)
    (hdiff : ∀ {i j}, i ≤ j → dist (f i) (f j) ^ 2 = g i - g j) :
    Cauchy (Filter.map f Filter.atTop) := by
  have hne : (Filter.atTop : Filter ι).NeBot := Filter.atTop_neBot
  have htend : Tendsto g Filter.atTop (𝓝 (⨅ i, g i)) :=
    tendsto_atTop_ciInf hg_anti ⟨0, by rintro _ ⟨i, rfl⟩; exact hg_bdd i⟩
  rw [Metric.cauchy_iff]
  refine ⟨hne.map f, fun ε hε ↦ ?_⟩
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp (htend (Metric.ball_mem_nhds _ hε2))
  refine ⟨f '' Set.Ici i₀, Filter.image_mem_map (Filter.Ici_mem_atTop i₀), ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have hle_ciInf : ⨅ k, g k ≤ g i₀ := ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hg_bdd k⟩ i₀
  have hdist0 : g i₀ - (⨅ k, g k) < (ε / 2) ^ 2 := by
    have habs : dist (g i₀) (⨅ k, g k) < (ε / 2) ^ 2 := hi₀ i₀ le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_ciInf)] at habs
    exact habs
  have hdi : dist (f i₀) (f i) < ε / 2 := by
    have hsq : dist (f i₀) (f i) ^ 2 < (ε / 2) ^ 2 := by
      rw [hdiff hi]
      have hle : ⨅ k, g k ≤ g i := ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hg_bdd k⟩ i
      linarith
    nlinarith [dist_nonneg (x := f i₀) (y := f i)]
  have hdj : dist (f i₀) (f j) < ε / 2 := by
    have hsq : dist (f i₀) (f j) ^ 2 < (ε / 2) ^ 2 := by
      rw [hdiff hj]
      have hle : ⨅ k, g k ≤ g j := ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hg_bdd k⟩ j
      linarith
    nlinarith [dist_nonneg (x := f i₀) (y := f j)]
  calc
    dist (f i) (f j) ≤ dist (f i) (f i₀) + dist (f i₀) (f j) := dist_triangle _ _ _
    _ = dist (f i₀) (f i) + dist (f i₀) (f j) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hdi hdj
    _ = ε := add_halves ε

private lemma cauchy_map_atTop_of_monotone_sq {ι X : Type*} [MetricSpace X]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → X} {g : ι → ℝ} (hg_mono : Monotone g) {M : ℝ} (hg_bdd : ∀ i, g i ≤ M)
    (hdiff : ∀ {i j}, i ≤ j → dist (f i) (f j) ^ 2 = g j - g i) :
    Cauchy (Filter.map f Filter.atTop) :=
  cauchy_map_atTop_of_antitone_sq (g := fun i ↦ M - g i)
    (fun _ _ h ↦ sub_le_sub_left (hg_mono h) M) (fun i ↦ sub_nonneg.mpr (hg_bdd i))
    (fun h ↦ by rw [hdiff h]; ring)

private lemma chain_factorProj_cauchy {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty)
    (p : X) :
    Cauchy (Filter.map (fun A : ↑I ↦ factorProj A.1 p) Filter.atTop) := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  have hdiff : ∀ {A B : ↑I}, A ≤ B →
      dist (factorProj A.1 p) (factorProj B.1 p) ^ 2 =
        dist p (factorProj A.1 p) ^ 2 - dist p (factorProj B.1 p) ^ 2 := by
    intro A B hAB
    have hA := (hIsub A.2).1
    have hB := (hIsub B.2).1
    have hpy := hB.dist_sq_eq_dist_factorProj_sq_add p (hAB (hA.factorProj_mem p))
    rw [dist_comm (factorProj B.1 p) (factorProj A.1 p)] at hpy
    linarith
  have hanti : Antitone (fun A : ↑I ↦ dist p (factorProj A.1 p) ^ 2) := fun A B hAB ↦ by
    have hs := hdiff hAB
    nlinarith [sq_nonneg (dist (factorProj A.1 p) (factorProj B.1 p))]
  exact cauchy_map_atTop_of_antitone_sq hanti (fun _ ↦ sq_nonneg _) hdiff

private lemma chain_cofactorProj_cauchy {X : Type u} [MetricSpace X] {x : X} {I : Set (Set X)}
    (hIsub : I ⊆ hilbertFactorSubsets x) (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty)
    (p : X) :
    Cauchy (Filter.map (fun A : ↑I ↦ factorProj (cofactor x A.1) p) Filter.atTop) := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  have hdiff : ∀ {A B : ↑I}, A ≤ B →
      dist (factorProj (cofactor x A.1) p) (factorProj (cofactor x B.1) p) ^ 2 =
        dist p (factorProj (cofactor x B.1) p) ^ 2 -
          dist p (factorProj (cofactor x A.1) p) ^ 2 := by
    intro A B hAB
    have hA := (hIsub A.2).1
    have hB := (hIsub B.2).1
    have hcof : cofactor x B.1 ⊆ cofactor x A.1 := hA.cofactor_anti hB hAB
    have hpy :=
      hA.cofactor.dist_sq_eq_dist_factorProj_sq_add p (hcof (hB.cofactor.factorProj_mem p))
    linarith
  have hmono : Monotone (fun A : ↑I ↦ dist p (factorProj (cofactor x A.1) p) ^ 2) :=
    fun A B hAB ↦ by
      have hs := hdiff hAB
      nlinarith
        [sq_nonneg (dist (factorProj (cofactor x A.1) p) (factorProj (cofactor x B.1) p))]
  have hbdd : ∀ A : ↑I, dist p (factorProj (cofactor x A.1) p) ^ 2 ≤ dist p x ^ 2 := fun A ↦ by
    have hA := (hIsub A.2).1.cofactor
    exact pow_le_pow_left₀ dist_nonneg (hA.dist_factorProj_le p hA.mem) 2
  exact cauchy_map_atTop_of_monotone_sq hmono hbdd hdiff

private noncomputable def chainProjH {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p : X) : X :=
  Classical.choose (CompleteSpace.complete (chain_factorProj_cauchy hIsub hIchain hIne p))

private noncomputable def chainProjB {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p : X) : X :=
  Classical.choose (CompleteSpace.complete (chain_cofactorProj_cauchy hIsub hIchain hIne p))

private lemma tendsto_chainProjH {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p : X) :
    Tendsto (fun A : ↑I ↦ factorProj A.1 p) Filter.atTop
      (𝓝 (chainProjH hIsub hIchain hIne p)) :=
  Classical.choose_spec (CompleteSpace.complete (chain_factorProj_cauchy hIsub hIchain hIne p))

private lemma tendsto_chainProjB {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p : X) :
    Tendsto (fun A : ↑I ↦ factorProj (cofactor x A.1) p) Filter.atTop
      (𝓝 (chainProjB hIsub hIchain hIne p)) :=
  Classical.choose_spec (CompleteSpace.complete (chain_cofactorProj_cauchy hIsub hIchain hIne p))

private lemma chainProjH_mem {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p : X) :
    chainProjH hIsub hIchain hIne p ∈ closure (⋃₀ I) := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  refine isClosed_closure.mem_of_tendsto (tendsto_chainProjH hIsub hIchain hIne p) ?_
  refine Filter.Eventually.of_forall fun A ↦ subset_closure ?_
  exact Set.mem_sUnion_of_mem ((hIsub A.2).1.factorProj_mem p) A.2

private lemma chainProjB_mem {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p : X) :
    chainProjB hIsub hIchain hIne p ∈ ⋂ A ∈ I, cofactor x A := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  simp only [Set.mem_iInter]
  intro A₀ hA₀
  have hclosed : IsClosed (cofactor x A₀) := (hIsub hA₀).1.cofactor.isClosed
  refine hclosed.mem_of_tendsto (tendsto_chainProjB hIsub hIchain hIne p) ?_
  refine (Filter.eventually_ge_atTop ⟨A₀, hA₀⟩).mono fun A hAA₀ ↦ ?_
  have hcof : cofactor x A.1 ⊆ cofactor x A₀ :=
    (hIsub hA₀).1.cofactor_anti (hIsub A.2).1 hAA₀
  exact hcof ((hIsub A.2).1.cofactor.factorProj_mem p)

private lemma chain_dist_sq_eq {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (p q : X) :
    dist p q ^ 2 =
      dist (chainProjH hIsub hIchain hIne p) (chainProjH hIsub hIchain hIne q) ^ 2 +
        dist (chainProjB hIsub hIchain hIne p) (chainProjB hIsub hIchain hIne q) ^ 2 := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  have htendH : Tendsto (fun A : ↑I ↦ dist (factorProj A.1 p) (factorProj A.1 q) ^ 2)
      Filter.atTop
      (𝓝 (dist (chainProjH hIsub hIchain hIne p) (chainProjH hIsub hIchain hIne q) ^ 2)) :=
    ((tendsto_chainProjH hIsub hIchain hIne p).dist
      (tendsto_chainProjH hIsub hIchain hIne q)).pow 2
  have htendB : Tendsto
      (fun A : ↑I ↦ dist (factorProj (cofactor x A.1) p) (factorProj (cofactor x A.1) q) ^ 2)
      Filter.atTop
      (𝓝 (dist (chainProjB hIsub hIchain hIne p) (chainProjB hIsub hIchain hIne q) ^ 2)) :=
    ((tendsto_chainProjB hIsub hIchain hIne p).dist
      (tendsto_chainProjB hIsub hIchain hIne q)).pow 2
  have hconst : Tendsto (fun _ : ↑I ↦ dist p q ^ 2) Filter.atTop (𝓝 (dist p q ^ 2)) :=
    tendsto_const_nhds
  have hsum : Tendsto (fun A : ↑I ↦
      dist (factorProj A.1 p) (factorProj A.1 q) ^ 2 +
        dist (factorProj (cofactor x A.1) p) (factorProj (cofactor x A.1) q) ^ 2)
      Filter.atTop
      (𝓝 (dist (chainProjH hIsub hIchain hIne p) (chainProjH hIsub hIchain hIne q) ^ 2 +
        dist (chainProjB hIsub hIchain hIne p) (chainProjB hIsub hIchain hIne q) ^ 2)) :=
    htendH.add htendB
  have heq : (fun _ : ↑I ↦ dist p q ^ 2) = (fun A : ↑I ↦
      dist (factorProj A.1 p) (factorProj A.1 q) ^ 2 +
        dist (factorProj (cofactor x A.1) p) (factorProj (cofactor x A.1) q) ^ 2) := by
    ext A
    exact (hIsub A.2).1.dist_sq_eq_factorProj_add_cofactor p q
  rw [← heq] at hsum
  exact tendsto_nhds_unique hconst hsum

private lemma chainProjH_continuous {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    Continuous (chainProjH hIsub hIchain hIne) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (chainProjH hIsub hIchain hIne p) (chainProjH hIsub hIchain hIne q) ^ 2 ≤
      dist p q ^ 2 := by
    have hd := chain_dist_sq_eq hIsub hIchain hIne p q
    nlinarith [sq_nonneg (dist (chainProjB hIsub hIchain hIne p) (chainProjB hIsub hIchain hIne q))]
  nlinarith [dist_nonneg (x := p) (y := q),
    dist_nonneg (x := chainProjH hIsub hIchain hIne p) (y := chainProjH hIsub hIchain hIne q)]

private lemma chainProjB_continuous {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    Continuous (chainProjB hIsub hIchain hIne) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (chainProjB hIsub hIchain hIne p) (chainProjB hIsub hIchain hIne q) ^ 2 ≤
      dist p q ^ 2 := by
    have hd := chain_dist_sq_eq hIsub hIchain hIne p q
    nlinarith [sq_nonneg (dist (chainProjH hIsub hIchain hIne p) (chainProjH hIsub hIchain hIne q))]
  nlinarith [dist_nonneg (x := p) (y := q),
    dist_nonneg (x := chainProjB hIsub hIchain hIne p) (y := chainProjB hIsub hIchain hIne q)]

private lemma factorProj_cofactor_eq_base_of_mem {X : Type u} [MetricSpace X]
    {x : X} {A : Set X} (hA : IsFactorSubset x A) {h : X} (hh : h ∈ A) :
    factorProj (cofactor x A) h = x := by
  have hs := hA.factorSplittingEquiv_symm_base_right ⟨h, hh⟩
  have h2 := congrArg (factorProj (cofactor x A)) hs
  rw [hA.factorProj_cofactor_factorSplittingEquiv_symm] at h2
  exact h2.symm

private lemma chainProjH_eq_self_of_mem_sUnion {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) {h : X} (hh : h ∈ ⋃₀ I) :
    chainProjH hIsub hIchain hIne h = h := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  obtain ⟨A₀, hA₀, hhA₀⟩ := hh
  have hev : ∀ᶠ A in (Filter.atTop : Filter ↑I), factorProj A.1 h = h := by
    refine (Filter.eventually_ge_atTop ⟨A₀, hA₀⟩).mono fun A hAA₀ ↦ ?_
    exact (hIsub A.2).1.factorProj_self (hAA₀ hhA₀)
  exact tendsto_nhds_unique ((tendsto_chainProjH hIsub hIchain hIne h).congr' hev)
    tendsto_const_nhds

private lemma chainProjB_eq_base_of_mem_sUnion {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) {h : X} (hh : h ∈ ⋃₀ I) :
    chainProjB hIsub hIchain hIne h = x := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  obtain ⟨A₀, hA₀, hhA₀⟩ := hh
  have hev : ∀ᶠ A in (Filter.atTop : Filter ↑I), factorProj (cofactor x A.1) h = x := by
    refine (Filter.eventually_ge_atTop ⟨A₀, hA₀⟩).mono fun A hAA₀ ↦ ?_
    exact factorProj_cofactor_eq_base_of_mem (hIsub A.2).1 (hAA₀ hhA₀)
  exact tendsto_nhds_unique ((tendsto_chainProjB hIsub hIchain hIne h).congr' hev)
    tendsto_const_nhds

private lemma chainProjH_eq_self_of_mem_closure {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) {h : X} (hh : h ∈ closure (⋃₀ I)) :
    chainProjH hIsub hIchain hIne h = h := by
  have hclosed : IsClosed {z : X | chainProjH hIsub hIchain hIne z = z} :=
    isClosed_eq (chainProjH_continuous hIsub hIchain hIne) continuous_id
  have hsub : ⋃₀ I ⊆ {z : X | chainProjH hIsub hIchain hIne z = z} := fun z hz ↦
    chainProjH_eq_self_of_mem_sUnion hIsub hIchain hIne hz
  exact closure_minimal hsub hclosed hh

private lemma chainProjB_eq_base_of_mem_closure {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) {h : X} (hh : h ∈ closure (⋃₀ I)) :
    chainProjB hIsub hIchain hIne h = x := by
  have hclosed : IsClosed {z : X | chainProjB hIsub hIchain hIne z = x} :=
    isClosed_eq (chainProjB_continuous hIsub hIchain hIne) continuous_const
  have hsub : ⋃₀ I ⊆ {z : X | chainProjB hIsub hIchain hIne z = x} := fun z hz ↦
    chainProjB_eq_base_of_mem_sUnion hIsub hIchain hIne hz
  exact closure_minimal hsub hclosed hh

private lemma mem_closure_iff_chainProjB_eq {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) (z : X) :
    z ∈ closure (⋃₀ I) ↔ chainProjB hIsub hIchain hIne z = chainProjB hIsub hIchain hIne x := by
  have hxH : x ∈ closure (⋃₀ I) :=
    subset_closure (Set.mem_sUnion_of_mem (hIsub hIne.some_mem).1.mem hIne.some_mem)
  have hBx : chainProjB hIsub hIchain hIne x = x :=
    chainProjB_eq_base_of_mem_closure hIsub hIchain hIne hxH
  constructor
  · intro hz
    rw [hBx]
    exact chainProjB_eq_base_of_mem_closure hIsub hIchain hIne hz
  · intro hz
    have hHz_mem : chainProjH hIsub hIchain hIne z ∈ closure (⋃₀ I) :=
      chainProjH_mem hIsub hIchain hIne z
    have hHH : chainProjH hIsub hIchain hIne (chainProjH hIsub hIchain hIne z) =
        chainProjH hIsub hIchain hIne z :=
      chainProjH_eq_self_of_mem_closure hIsub hIchain hIne hHz_mem
    have hBH : chainProjB hIsub hIchain hIne (chainProjH hIsub hIchain hIne z) = x :=
      chainProjB_eq_base_of_mem_closure hIsub hIchain hIne hHz_mem
    have hdsq := chain_dist_sq_eq hIsub hIchain hIne z (chainProjH hIsub hIchain hIne z)
    rw [hHH, hBH, hz, hBx, dist_self, dist_self, zero_pow two_ne_zero, add_zero] at hdsq
    have hz_eq : z = chainProjH hIsub hIchain hIne z :=
      dist_eq_zero.mp (sq_eq_zero_iff.mp hdsq)
    rw [hz_eq]
    exact hHz_mem

private lemma chainProj_surjective_of_mem_sUnion {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty)
    {h₀ b : X} (hh₀ : h₀ ∈ ⋃₀ I) (hb : b ∈ ⋂ A ∈ I, cofactor x A) :
    ∃ p : X, chainProjH hIsub hIchain hIne p = h₀ ∧ chainProjB hIsub hIchain hIne p = b := by
  have : IsDirectedOrder ↑I := chain_directed hIchain
  have : Nonempty ↑I := hIne.coe_sort
  obtain ⟨A₀, hA₀_mem, hh₀A₀⟩ := hh₀
  have hA₀ := (hIsub hA₀_mem).1
  have hbA₀ : b ∈ cofactor x A₀ := (Set.mem_iInter₂.mp hb) A₀ hA₀_mem
  let p : X := hA₀.factorSplittingEquiv.symm (WithLp.toLp 2 (⟨h₀, hh₀A₀⟩, ⟨b, hbA₀⟩))
  have hpA₀ : factorProj A₀ p = h₀ := hA₀.factorProj_factorSplittingEquiv_symm _
  have hpB₀ : factorProj (cofactor x A₀) p = b :=
    hA₀.factorProj_cofactor_factorSplittingEquiv_symm _
  have hev_proj : ∀ A : ↑I, (⟨A₀, hA₀_mem⟩ : ↑I) ≤ A →
      factorProj A.1 p = h₀ ∧ factorProj (cofactor x A.1) p = b := by
    intro A hAA₀
    have hA := (hIsub A.2).1
    have hbA : b ∈ cofactor x A.1 := (Set.mem_iInter₂.mp hb) A.1 A.2
    let q := factorProj A.1 p
    let r := factorProj (cofactor x A.1) p
    have hpb_A₀ : dist p b ^ 2 = dist h₀ x ^ 2 := by
      have hd := hA₀.dist_sq_eq_factorProj_add_cofactor p b
      rw [hpA₀, hpB₀, mem_cofactor_iff.mp hbA₀, hA₀.cofactor.factorProj_self hbA₀, dist_self,
        zero_pow two_ne_zero, add_zero] at hd
      exact hd
    have hpb_A : dist p b ^ 2 = dist q x ^ 2 + dist r b ^ 2 := by
      have hd := hA.dist_sq_eq_factorProj_add_cofactor p b
      rwa [mem_cofactor_iff.mp hbA, hA.cofactor.factorProj_self hbA] at hd
    have hqA₀ : factorProj A₀ q = h₀ := by
      change factorProj A₀ (factorProj A.1 p) = h₀
      rw [hA₀.factorProj_factorProj_of_subset hA hAA₀ p, hpA₀]
    have hqx : dist q x ^ 2 = dist h₀ x ^ 2 + dist (factorProj (cofactor x A₀) q) x ^ 2 := by
      have hd := hA₀.dist_sq_eq_factorProj_add_cofactor q x
      rwa [hqA₀, hA₀.factorProj_self hA₀.mem, hA₀.cofactor.factorProj_self hA₀.cofactor.mem] at hd
    have hsum0 : dist (factorProj (cofactor x A₀) q) x ^ 2 + dist r b ^ 2 = 0 := by linarith
    have hr_eq : r = b := by
      have hsq : dist r b ^ 2 = 0 := by
        nlinarith [sq_nonneg (dist (factorProj (cofactor x A₀) q) x), sq_nonneg (dist r b)]
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hqB₀_eq : factorProj (cofactor x A₀) q = x := by
      have hsq : dist (factorProj (cofactor x A₀) q) x ^ 2 = 0 := by
        nlinarith [sq_nonneg (dist (factorProj (cofactor x A₀) q) x), sq_nonneg (dist r b)]
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hq_eq : q = h₀ := by
      have hd := hA₀.dist_sq_eq_factorProj_add_cofactor q h₀
      rw [hqA₀, hA₀.factorProj_self hh₀A₀, hqB₀_eq, factorProj_cofactor_eq_base_of_mem hA₀ hh₀A₀,
        dist_self, dist_self, zero_pow two_ne_zero, add_zero] at hd
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd)
    exact ⟨hq_eq, hr_eq⟩
  refine ⟨p, ?_, ?_⟩
  · have hevH : ∀ᶠ A in (Filter.atTop : Filter ↑I), factorProj A.1 p = h₀ :=
      (Filter.eventually_ge_atTop ⟨A₀, hA₀_mem⟩).mono fun A hAA₀ ↦ (hev_proj A hAA₀).1
    exact tendsto_nhds_unique ((tendsto_chainProjH hIsub hIchain hIne p).congr' hevH)
      tendsto_const_nhds
  · have hevB : ∀ᶠ A in (Filter.atTop : Filter ↑I), factorProj (cofactor x A.1) p = b :=
      (Filter.eventually_ge_atTop ⟨A₀, hA₀_mem⟩).mono fun A hAA₀ ↦ (hev_proj A hAA₀).2
    exact tendsto_nhds_unique ((tendsto_chainProjB hIsub hIchain hIne p).congr' hevB)
      tendsto_const_nhds

private lemma chainProj_surjective {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty)
    {h b : X} (hh : h ∈ closure (⋃₀ I)) (hb : b ∈ ⋂ A ∈ I, cofactor x A) :
    ∃ p : X, chainProjH hIsub hIchain hIne p = h ∧ chainProjB hIsub hIchain hIne p = b := by
  have hex_seq : ∀ n : ℕ, ∃ u ∈ ⋃₀ I, dist u h < (1 : ℝ) / (n + 1 : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    simpa [dist_comm] using Metric.mem_closure_iff.mp hh (1 / (n + 1 : ℝ)) hpos
  choose u hu_mem hu_dist using hex_seq
  have hu_tend : Tendsto u Filter.atTop (𝓝 h) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    exact (hu_dist n).trans_le (hle.trans hN.le)
  have hex_p : ∀ n : ℕ, ∃ p : X,
      chainProjH hIsub hIchain hIne p = u n ∧ chainProjB hIsub hIchain hIne p = b :=
    fun n ↦ chainProj_surjective_of_mem_sUnion hIsub hIchain hIne (hu_mem n) hb
  choose p hpH hpB using hex_p
  have hp_cauchy : CauchySeq p := by
    have hcauchy_u : CauchySeq u := hu_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_eq : dist (p m) (p n) ^ 2 = dist (u m) (u n) ^ 2 := by
      have hd := chain_dist_sq_eq hIsub hIchain hIne (p m) (p n)
      rwa [hpH m, hpH n, hpB m, hpB n, dist_self, zero_pow two_ne_zero, add_zero] at hd
    have hdist : dist (p m) (p n) = dist (u m) (u n) :=
      (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hdist_eq
    rw [hdist]
    exact hN m hm n hn
  obtain ⟨pLim, hpLim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  refine ⟨pLim, ?_, ?_⟩
  · have htend1 : Tendsto (fun n ↦ chainProjH hIsub hIchain hIne (p n)) Filter.atTop
        (𝓝 (chainProjH hIsub hIchain hIne pLim)) :=
      (chainProjH_continuous hIsub hIchain hIne).continuousAt.tendsto.comp hpLim
    have htend2 : Tendsto (fun n ↦ chainProjH hIsub hIchain hIne (p n)) Filter.atTop (𝓝 h) := by
      simpa [hpH] using hu_tend
    exact tendsto_nhds_unique htend1 htend2
  · have htend1 : Tendsto (fun n ↦ chainProjB hIsub hIchain hIne (p n)) Filter.atTop
        (𝓝 (chainProjB hIsub hIchain hIne pLim)) :=
      (chainProjB_continuous hIsub hIchain hIne).continuousAt.tendsto.comp hpLim
    have htend2 : Tendsto (fun n ↦ chainProjB hIsub hIchain hIne (p n)) Filter.atTop (𝓝 b) := by
      simp [hpB]
    exact tendsto_nhds_unique htend1 htend2

/-- If $X$ is complete and $I \subseteq \mathcal{F}_x^0$ is a nonempty chain, then
$H = \overline{\bigcup_{A \in I} A}$ is a factor subset of $X$ at $x$. -/
theorem isFactorSubset_chain_closure {X : Type u} [MetricSpace X] [CompleteSpace X]
    {x : X} {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) (hIne : I.Nonempty) :
    IsFactorSubset x (closure (⋃₀ I)) := by
  let H : Set X := closure (⋃₀ I)
  let BInf : Set X := ⋂ A ∈ I, cofactor x A
  have hxH : x ∈ H :=
    subset_closure (Set.mem_sUnion_of_mem (hIsub hIne.some_mem).1.mem hIne.some_mem)
  let Φ : X → WithLp 2 (↥H × ↥BInf) := fun p ↦
    WithLp.toLp 2 (⟨chainProjH hIsub hIchain hIne p, chainProjH_mem hIsub hIchain hIne p⟩,
      ⟨chainProjB hIsub hIchain hIne p, chainProjB_mem hIsub hIchain hIne p⟩)
  have hΦ_iso : Isometry Φ := Isometry.of_dist_eq fun p q ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h1 : dist (Φ p) (Φ q) =
        (dist (Φ p).fst (Φ q).fst ^ (2 : ℝ) + dist (Φ p).snd (Φ q).snd ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by
      simpa using WithLp.prod_dist_eq_add hpos (Φ p) (Φ q)
    have hnn : 0 ≤ dist (Φ p).fst (Φ q).fst ^ (2 : ℝ) +
        dist (Φ p).snd (Φ q).snd ^ (2 : ℝ) := by positivity
    rw [h1, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    norm_cast
    change dist (chainProjH hIsub hIchain hIne p) (chainProjH hIsub hIchain hIne q) ^ 2 +
        dist (chainProjB hIsub hIchain hIne p) (chainProjB hIsub hIchain hIne q) ^ 2 =
      dist p q ^ 2
    exact (chain_dist_sq_eq hIsub hIchain hIne p q).symm
  have hΦ_surj : Function.Surjective Φ := by
    rintro w
    obtain ⟨p, hpH, hpB⟩ := chainProj_surjective hIsub hIchain hIne w.fst.2 w.snd.2
    refine ⟨p, ?_⟩
    apply (WithLp.equiv 2 (↥H × ↥BInf)).injective
    exact Prod.ext (Subtype.ext hpH) (Subtype.ext hpB)
  let E : X ≃ᵢ WithLp 2 (↥H × ↥BInf) :=
    { toEquiv := Equiv.ofBijective Φ ⟨hΦ_iso.injective, hΦ_surj⟩
      isometry_toFun := hΦ_iso }
  rw [isFactorSubset_iff]
  refine ⟨hxH, ↥H, ↥BInf, inferInstance, inferInstance, E, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  change z ∈ closure (⋃₀ I) ↔
    (⟨chainProjB hIsub hIchain hIne z, chainProjB_mem hIsub hIchain hIne z⟩ : ↥BInf) =
      ⟨chainProjB hIsub hIchain hIne x, chainProjB_mem hIsub hIchain hIne x⟩
  rw [Subtype.ext_iff]
  exact mem_closure_iff_chainProjB_eq hIsub hIchain hIne z

/-- Every chain $I \subseteq \mathcal{F}_x^0$ in a complete metric space $X$ has an upper bound
in $\mathcal{F}_x^0$. -/
theorem hilbertFactorSubsets_chain_upperBound {X : Type u} [MetricSpace X] [CompleteSpace X]
    (x : X) {I : Set (Set X)} (hIsub : I ⊆ hilbertFactorSubsets x)
    (hIchain : IsChain (· ⊆ ·) I) :
    ∃ H ∈ hilbertFactorSubsets x, ∀ A ∈ I, A ⊆ H := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact ⟨{x}, singleton_mem_hilbertFactorSubsets x, fun _ hA ↦ False.elim hA⟩
  · refine ⟨closure (⋃₀ I), ⟨isFactorSubset_chain_closure hIsub hIchain hIne,
        isIsometricToHilbert_chain_closure hIsub hIchain hIne⟩, fun A hA ↦ ?_⟩
    exact (Set.subset_sUnion_of_mem hA).trans subset_closure

/-- If $X$ is a complete metric space and $x \in X$, then $\mathcal{F}_x^0$ has a maximal element
with respect to inclusion. -/
theorem exists_maximal_hilbertFactorSubset {X : Type u} [MetricSpace X] [CompleteSpace X]
    (x : X) :
    ∃ H ∈ hilbertFactorSubsets x, ∀ A ∈ hilbertFactorSubsets x, H ⊆ A → A = H := by
  obtain ⟨H, hH_mem, hH_max⟩ := zorn_subset (hilbertFactorSubsets x) fun I hIsub hIchain ↦
    hilbertFactorSubsets_chain_upperBound x hIsub hIchain
  exact ⟨H, hH_mem, fun A hA hHA ↦ Subset.antisymm (hH_max hA hHA) hHA⟩

end ZornMaximal

end Papers.arxiv_2503_00864
