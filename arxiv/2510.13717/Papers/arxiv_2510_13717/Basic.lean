module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan
   Hsieh, "Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)",
   arXiv:2510.13717v1, https://arxiv.org/abs/2510.13717v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Grassmannians, Projective Line Quotient $\Gamma$, and $\mathrm{PGL}_2(F)$ Möbius Action

This module establishes the foundational algebraic structures and group actions for
`arXiv:2510.13717` (`Algebraic_Constructions_of_Universal_Cycles_on_Grassmannians_G_q-2-n.tex`)
under standard Lean axioms:
the finite-field Grassmannians $\mathrm{Gr}_F(k, E)$ (`Grassmannian F k E`), the projective
multiplicative group $\Gamma = E^\times / F^\times$ and its identifications with $\mathbb{P}_F(E)$
and $\mathrm{Gr}_F(1, E)$, the multiplicative scaling action on subspaces, and the Möbius action
of $\mathrm{PGL}_2(F)$ on $E^\times \setminus F^\times$ with its orbit space $\mathcal{C}$ and
linear-independence equivalence criterion.

## Main declarations

* `Papers.«arxiv-2510.13717».mkGrassmannian`, `Papers.«arxiv-2510.13717».card_grassmannian`,
  `Papers.«arxiv-2510.13717».card_grassmannian_dual`: constructor, Gaussian binomial cardinality,
  and Grassmannian duality on `Grassmannian F k E`.
* `Papers.«arxiv-2510.13717».GammaGroup`: $\Gamma = E^\times / F^\times$, with cardinality
  $(q^n - 1)/(q - 1)$, cyclicity, and bijections to $\mathbb{P}_F(E)$ and `Grassmannian F 1 E`.
* `Papers.«arxiv-2510.13717».scaleSubspace`, `Papers.«arxiv-2510.13717».gammaScaleGrassmannian`:
  multiplicative scaling of $F$-subspaces by $E^\times$ and $\Gamma$.
* `Papers.«arxiv-2510.13717».pglMobius`, `Papers.«arxiv-2510.13717».RatioOrbit`: the Möbius
  action of $\mathrm{PGL}_2(F)$ on $E^\times \setminus F^\times$ (bridged to
  `OnePoint.instMulActionPGL`) and the orbit quotient $\mathcal{C}$.
* `Papers.«arxiv-2510.13717».ratioOrbitMk_eq_iff_not_linearIndependent`: characterization of
  $\mathrm{PGL}_2(F)$-equivalence of $z, w \in E \setminus F$ by $F$-linear dependence of
  $\{1, z, w, zw\}$.

## Source correspondence

* Section 1 and Section 2.1 (`sec:algebraic-decomposition`, "Projective Ratios") of
  `arXiv:2510.13717`.
-/

public section

namespace Papers.arxiv_2510_13717

open scoped LinearAlgebra.Projectivization MatrixGroups

section BasicCarriers

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Construct a point of the canonical Grassmannian `Grassmannian F k E` from a finite-dimensional
$F$-subspace $W \le E$ of dimension $k$. -/
def mkGrassmannian {k : ℕ} (W : Submodule F E) [FiniteDimensional F W]
    (hW : Module.finrank F W = k) : Grassmannian F k E :=
  ⟨W, inferInstance, hW⟩

/-- Underlying submodule of `mkGrassmannian`. -/
@[simp]
theorem submodule_mkGrassmannian {k : ℕ} (W : Submodule F E) [FiniteDimensional F W]
    (hW : Module.finrank F W = k) :
    (mkGrassmannian F E W hW).submodule = W := by rfl

/-- Elements of $E$ lying outside the base field $F$ (equivalently
$E^\times \setminus F^\times$). -/
abbrev NonBaseField : Type _ :=
  { z : E // z ∉ Set.range (algebraMap F E) }

private lemma algebraMap_ne_zero {a : F} (ha : a ≠ 0) : algebraMap F E a ≠ 0 := by
  simpa using (algebraMap F E).injective.ne ha

/-- The embedding $F^\times \to^\ast E^\times$ induced by the algebra structure map. -/
def baseUnitsHom : Fˣ →* Eˣ :=
  Units.map (algebraMap F E : F →* E)

/-- Unfolding characterization of `baseUnitsHom`. -/
theorem baseUnitsHom_def :
    baseUnitsHom F E = Units.map (algebraMap F E : F →* E) := by rfl

/-- Coercion of `baseUnitsHom F E a` to $E$. -/
@[simp]
theorem coe_baseUnitsHom_apply (a : Fˣ) :
    ((baseUnitsHom F E a : Eˣ) : E) = algebraMap F E (a : F) := by rfl

/-- The projective multiplicative quotient $\Gamma = E^\times / F^\times$. -/
abbrev GammaGroup : Type _ :=
  Eˣ ⧸ (baseUnitsHom F E).range

/-- Canonical projection $E^\times \to^\ast \Gamma$. -/
def gammaMk : Eˣ →* GammaGroup F E :=
  QuotientGroup.mk' (baseUnitsHom F E).range

/-- Unfolding characterization of `gammaMk`. -/
theorem gammaMk_def : gammaMk F E = QuotientGroup.mk' (baseUnitsHom F E).range := by rfl

/-- Evaluation of `gammaMk` as the quotient map `QuotientGroup.mk`. -/
theorem gammaMk_apply (u : Eˣ) : gammaMk F E u = QuotientGroup.mk u := by rfl

/-- Surjectivity of `gammaMk`. -/
theorem gammaMk_surjective : Function.Surjective (gammaMk F E) :=
  QuotientGroup.mk'_surjective _

/-- Induction principle for `GammaGroup F E` in terms of `gammaMk F E`. -/
theorem gammaGroup_induction_on {P : GammaGroup F E → Prop} (g : GammaGroup F E)
    (h : ∀ u : Eˣ, P (gammaMk F E u)) : P g := by
  induction g using QuotientGroup.induction_on with | H u =>
  exact h u

/-- Two units $u, v \in E^\times$ define the same class in $\Gamma$ if and only if they differ by
a scalar in $F^\times$. -/
theorem gammaMk_eq_iff {u v : Eˣ} :
    gammaMk F E u = gammaMk F E v ↔ ∃ a : Fˣ, u = v * baseUnitsHom F E a := by
  rw [gammaMk_apply, gammaMk_apply, QuotientGroup.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    have h1 : u⁻¹ * v = baseUnitsHom F E a := ha.symm
    calc u = v * (u⁻¹ * v)⁻¹ := by group
      _ = v * (baseUnitsHom F E a)⁻¹ := by rw [h1]
      _ = v * baseUnitsHom F E a⁻¹ := by rw [map_inv]
  · rintro ⟨a, rfl⟩
    refine ⟨a⁻¹, ?_⟩
    rw [map_inv]
    group

/-- A unit $u \in E^\times$ maps to $1 \in \Gamma$ if and only if $u$ lies in the image of $F$. -/
theorem gammaMk_eq_one_iff {u : Eˣ} :
    gammaMk F E u = 1 ↔ (u : E) ∈ Set.range (algebraMap F E) := by
  rw [gammaMk_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by simp [← ha]⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact u.ne_zero ha.symm
    refine ⟨Units.mk0 a ha0, Units.ext ?_⟩
    simpa using ha

/-- Every element outside $F$ is nonzero in $E$. -/
lemma nonBaseField_ne_zero (z : NonBaseField F E) : (z : E) ≠ 0 := by
  intro hz
  exact z.2 ⟨0, by simp [hz]⟩

/-- Coerce an element of $E \setminus F$ to a unit in $E^\times$. -/
def nonBaseFieldToUnit (z : NonBaseField F E) : Eˣ :=
  Units.mk0 z.1 (nonBaseField_ne_zero F E z)

/-- Underlying value of `nonBaseFieldToUnit`. -/
@[simp]
theorem coe_nonBaseFieldToUnit (z : NonBaseField F E) :
    (nonBaseFieldToUnit F E z : E) = z.1 := by rfl

/-- Injectivity of `nonBaseFieldToUnit`. -/
theorem nonBaseFieldToUnit_injective : Function.Injective (nonBaseFieldToUnit F E) := by
  intro z w h
  ext
  simpa using congr_arg Units.val h

end BasicCarriers

section CardinalitiesAndLines

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

/-- Equivalence between `Grassmannian F k E` and `{W : Submodule F E // Module.finrank F W = k}`
when $E$ is finite over $F$. -/
def grassmannianEquivSubtypeFinrank [FiniteDimensional F E] (k : ℕ) :
    Grassmannian F k E ≃ { W : Submodule F E // Module.finrank F W = k } where
  toFun U := ⟨U.submodule, U.finrank_submodule⟩
  invFun W := mkGrassmannian F E W.1 W.2
  left_inv _ := Grassmannian.ext rfl
  right_inv _ := rfl

/-- Cardinality of the Grassmannian $|\mathrm{Gr}_F(k, E)| = \binom{n}{k}_q$. -/
theorem card_grassmannian (k : ℕ) :
    Nat.card (Grassmannian F k E) = qBinom (Nat.card F) (Module.finrank F E) k := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [Nat.card_congr (grassmannianEquivSubtypeFinrank F E k)]
  exact Submodule.natCard_finrank_eq k

/-- Grassmannian duality at the level of cardinalities:
$|\mathrm{Gr}_F(k, E)| = |\mathrm{Gr}_F(n - k, E)|$. -/
theorem card_grassmannian_dual {k : ℕ} (hk : k ≤ Module.finrank F E) :
    Nat.card (Grassmannian F k E) =
      Nat.card (Grassmannian F (Module.finrank F E - k) E) := by
  rw [card_grassmannian, card_grassmannian, qBinom_symm _ hk]

/-- For a finite field extension $E / F$, the quotient group $\Gamma = E^\times / F^\times$ is
cyclic. -/
instance instIsCyclicGammaGroup : IsCyclic (GammaGroup F E) := by
  have hfin : Finite Eˣ := inferInstance
  exact isCyclic_of_surjective _ (gammaMk_surjective F E)

/-- Cardinality of $\Gamma = E^\times / F^\times$: $|\Gamma| = (q^n - 1) / (q - 1)$. -/
theorem card_gammaGroup :
    Nat.card (GammaGroup F E) =
      (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1) := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have : Module.Finite F E := .of_finite
  have hlag := Subgroup.card_mul_index (baseUnitsHom F E).range
  have hinj : Function.Injective (baseUnitsHom F E) := by
    intro a b hab
    ext
    exact (algebraMap F E).injective (by simpa using congr_arg Units.val hab)
  have hker : Nat.card (baseUnitsHom F E).range = Nat.card F - 1 := by
    have heqv : Fˣ ≃ (baseUnitsHom F E).range :=
      Equiv.ofInjective (baseUnitsHom F E) hinj
    rw [← Nat.card_congr heqv, Nat.card_units]
  have hE : Nat.card Eˣ = Nat.card F ^ Module.finrank F E - 1 := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F)]
  have hq : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hlag' : (Nat.card F - 1) * Nat.card (GammaGroup F E) =
      Nat.card F ^ Module.finrank F E - 1 := by
    rw [← hker, ← hE, ← Subgroup.index_eq_card]
    exact hlag
  exact Nat.eq_div_of_mul_eq_right hq.ne' hlag'

omit [Finite F] [Finite E] in
/-- Identification of $\Gamma = E^\times / F^\times$ with $\mathbb{P}_F(E)$. -/
noncomputable def gammaEquivProjectivization : GammaGroup F E ≃ ℙ F E := by
  refine Equiv.ofBijective
    (Quotient.lift (fun u : Eˣ ↦ Projectivization.mk F (u : E) u.ne_zero) ?_) ?_
  · intro u v huv
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp huv
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨a⁻¹, ?_⟩
    have hv : v = u * baseUnitsHom F E a := by
      have h1 : u⁻¹ * v = baseUnitsHom F E a := ha.symm
      calc v = u * (u⁻¹ * v) := by group
        _ = u * baseUnitsHom F E a := by rw [h1]
    rw [hv, Units.smul_def, Algebra.smul_def, Units.val_mul, coe_baseUnitsHom_apply]
    simp only [Units.val_inv_eq_inv_val, map_inv₀]
    rw [mul_left_comm, inv_mul_cancel₀ (algebraMap_ne_zero F E a.ne_zero), mul_one]
  · constructor
    · intro x y hxy
      induction x using QuotientGroup.induction_on with | H u =>
      induction y using QuotientGroup.induction_on with | H v =>
      simp only [Quotient.lift_mk, Projectivization.mk_eq_mk_iff] at hxy
      obtain ⟨a, ha⟩ := hxy
      rw [Units.smul_def, Algebra.smul_def] at ha
      rw [← gammaMk_apply, ← gammaMk_apply, gammaMk_eq_iff]
      refine ⟨a, Units.ext ?_⟩
      simpa [mul_comm] using ha.symm
    · intro p
      induction p using Projectivization.ind with | h v hv =>
      exact ⟨gammaMk F E (Units.mk0 v hv), rfl⟩

omit [Finite F] [Finite E] in
/-- Action of `gammaEquivProjectivization` on `gammaMk F E u`. -/
@[simp]
theorem gammaEquivProjectivization_mk (u : Eˣ) :
    gammaEquivProjectivization F E (gammaMk F E u) =
      Projectivization.mk F (u : E) u.ne_zero := by rfl

omit [Finite F] [Finite E] in
/-- Natural identification of $\Gamma = E^\times / F^\times$ with $\mathrm{Gr}_F(1, E)$. -/
noncomputable def gammaEquivGrassmannianOne : GammaGroup F E ≃ Grassmannian F 1 E :=
  (gammaEquivProjectivization F E).trans (Grassmannian.equivProjectivization F E).symm

omit [Finite F] [Finite E] in
/-- Underlying $1$-dimensional submodule of `gammaEquivGrassmannianOne F E (gammaMk F E u)`. -/
@[simp]
theorem submodule_gammaEquivGrassmannianOne_mk (u : Eˣ) :
    (gammaEquivGrassmannianOne F E (gammaMk F E u)).submodule = F ∙ (u : E) := by
  change ((Grassmannian.equivProjectivization F E).symm
    (Projectivization.mk F (u : E) u.ne_zero)).submodule = F ∙ (u : E)
  rw [Grassmannian.equivProjectivization_symm_submodule]
  exact Projectivization.submodule_mk (u : E) u.ne_zero

end CardinalitiesAndLines

section SubspaceScaling

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Linear automorphism of $E$ over $F$ given by left multiplication by $u \in E^\times$. -/
def mulLinearEquiv (u : Eˣ) : E ≃ₗ[F] E where
  toLinearMap := (Algebra.lmul F E (u : E) : E →ₗ[F] E)
  invFun x := (u⁻¹ : Eˣ).1 * x
  left_inv x := by simp
  right_inv x := by simp

/-- Evaluation of `mulLinearEquiv` at $x \in E$. -/
@[simp]
theorem mulLinearEquiv_apply (u : Eˣ) (x : E) :
    mulLinearEquiv F E u x = (u : E) * x := by rfl

/-- Multiplication of an $F$-subspace $W \le E$ by a nonzero scalar $u \in E^\times$. -/
def scaleSubspace (u : Eˣ) (W : Submodule F E) : Submodule F E :=
  W.map (mulLinearEquiv F E u).toLinearMap

/-- Unfolding characterization of `scaleSubspace`. -/
theorem scaleSubspace_def (u : Eˣ) (W : Submodule F E) :
    scaleSubspace F E u W = W.map (mulLinearEquiv F E u).toLinearMap := by rfl

/-- Membership characterization for `scaleSubspace`. -/
@[simp]
theorem mem_scaleSubspace_iff (u : Eˣ) (W : Submodule F E) (x : E) :
    x ∈ scaleSubspace F E u W ↔ (u⁻¹ : Eˣ).1 * x ∈ W := by
  simp only [scaleSubspace_def, Submodule.mem_map, LinearEquiv.coe_coe, mulLinearEquiv_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [← mul_assoc] using hy
  · intro hx
    exact ⟨(u⁻¹ : Eˣ).1 * x, hx, by simp⟩

/-- Scaling by $1 \in E^\times$ fixes every subspace. -/
@[simp]
theorem scaleSubspace_one (W : Submodule F E) :
    scaleSubspace F E 1 W = W := by
  ext x
  simp

/-- Scaling subspaces is associative with multiplication in $E^\times$. -/
@[simp]
theorem scaleSubspace_mul (u v : Eˣ) (W : Submodule F E) :
    scaleSubspace F E (u * v) W = scaleSubspace F E u (scaleSubspace F E v W) := by
  ext x
  simp [mul_inv_rev, mul_assoc]

/-- Scaling by $u \in E^\times$ preserves `Module.finrank`. -/
theorem finrank_scaleSubspace (u : Eˣ) (W : Submodule F E) :
    Module.finrank F (scaleSubspace F E u W) = Module.finrank F W :=
  ((mulLinearEquiv F E u).submoduleMap W).finrank_eq.symm

/-- Scaling an $F$-subspace by a base-field unit $a \in F^\times$ acts trivially. -/
theorem scaleSubspace_baseUnits (a : Fˣ) (W : Submodule F E) :
    scaleSubspace F E (baseUnitsHom F E a) W = W := by
  ext x
  rw [mem_scaleSubspace_iff]
  have heq : ((baseUnitsHom F E a)⁻¹ : Eˣ).1 * x = (a⁻¹ : Fˣ).1 • x := by
    simp [Algebra.smul_def]
  rw [heq]
  exact ⟨fun hx ↦ by simpa [smul_smul] using W.smul_mem a.1 hx,
    fun hx ↦ W.smul_mem (a⁻¹ : Fˣ).1 hx⟩

/-- Scaling a two-generator span multiplies both generators by $u$. -/
theorem scaleSubspace_span_pair (u : Eˣ) (v w : E) :
    scaleSubspace F E u (Submodule.span F {v, w}) =
      Submodule.span F {(u : E) * v, (u : E) * w} := by
  simp [scaleSubspace_def, Submodule.map_span]

/-- Scaling action of $u \in E^\times$ on `Grassmannian F k E`. -/
def scaleGrassmannian {k : ℕ} (u : Eˣ) (W : Grassmannian F k E) : Grassmannian F k E :=
  Grassmannian.mapEquiv (mulLinearEquiv F E u) W

/-- Underlying submodule of `scaleGrassmannian F E u W`. -/
@[simp]
theorem submodule_scaleGrassmannian {k : ℕ} (u : Eˣ) (W : Grassmannian F k E) :
    (scaleGrassmannian F E u W).submodule = scaleSubspace F E u W.submodule := by rfl

/-- Scaling by $1 \in E^\times$ fixes every point of `Grassmannian F k E`. -/
@[simp]
theorem scaleGrassmannian_one {k : ℕ} (W : Grassmannian F k E) :
    scaleGrassmannian F E 1 W = W :=
  Grassmannian.ext (scaleSubspace_one F E W.submodule)

/-- Multiplicativity of `scaleGrassmannian`. -/
@[simp]
theorem scaleGrassmannian_mul {k : ℕ} (u v : Eˣ) (W : Grassmannian F k E) :
    scaleGrassmannian F E (u * v) W =
      scaleGrassmannian F E u (scaleGrassmannian F E v W) :=
  Grassmannian.ext (scaleSubspace_mul F E u v W.submodule)

/-- Base-field units $F^\times$ act trivially on `Grassmannian F k E`. -/
theorem scaleGrassmannian_baseUnits {k : ℕ} (a : Fˣ) (W : Grassmannian F k E) :
    scaleGrassmannian F E (baseUnitsHom F E a) W = W :=
  Grassmannian.ext (scaleSubspace_baseUnits F E a W.submodule)

/-- Induced action of $\Gamma = E^\times / F^\times$ on `Grassmannian F k E`. -/
def gammaScaleGrassmannian {k : ℕ} (g : GammaGroup F E) (W : Grassmannian F k E) :
    Grassmannian F k E :=
  Quotient.liftOn' g (fun u ↦ scaleGrassmannian F E u W) fun u v huv ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp huv
    have hv : v = u * baseUnitsHom F E a := by
      have h1 : u⁻¹ * v = baseUnitsHom F E a := ha.symm
      calc v = u * (u⁻¹ * v) := by group
        _ = u * baseUnitsHom F E a := by rw [h1]
    rw [hv, scaleGrassmannian_mul, scaleGrassmannian_baseUnits]

/-- Action of `gammaMk F E u` on `Grassmannian F k E` reduces to `scaleGrassmannian F E u`. -/
@[simp]
theorem gammaScaleGrassmannian_mk {k : ℕ} (u : Eˣ) (W : Grassmannian F k E) :
    gammaScaleGrassmannian F E (gammaMk F E u) W = scaleGrassmannian F E u W := by rfl

/-- Action of $1 \in \Gamma$ fixes every point of `Grassmannian F k E`. -/
@[simp]
theorem gammaScaleGrassmannian_one {k : ℕ} (W : Grassmannian F k E) :
    gammaScaleGrassmannian F E 1 W = W := scaleGrassmannian_one F E W

/-- Multiplicativity of `gammaScaleGrassmannian`. -/
@[simp]
theorem gammaScaleGrassmannian_mul {k : ℕ} (g h : GammaGroup F E) (W : Grassmannian F k E) :
    gammaScaleGrassmannian F E (g * h) W =
      gammaScaleGrassmannian F E g (gammaScaleGrassmannian F E h W) := by
  induction g using gammaGroup_induction_on with | h u =>
  induction h using gammaGroup_induction_on with | h v =>
  rw [← map_mul, gammaScaleGrassmannian_mk, gammaScaleGrassmannian_mk,
    gammaScaleGrassmannian_mk, scaleGrassmannian_mul]

/-- Compatibility of `gammaEquivGrassmannianOne` with multiplication in $\Gamma$. -/
theorem gammaScaleGrassmannian_gammaEquivGrassmannianOne (g h : GammaGroup F E) :
    gammaScaleGrassmannian F E g (gammaEquivGrassmannianOne F E h) =
      gammaEquivGrassmannianOne F E (g * h) := by
  induction g using gammaGroup_induction_on with | h u =>
  induction h using gammaGroup_induction_on with | h v =>
  apply Grassmannian.ext
  rw [gammaScaleGrassmannian_mk, submodule_scaleGrassmannian,
    submodule_gammaEquivGrassmannianOne_mk, ← map_mul,
    submodule_gammaEquivGrassmannianOne_mk]
  simp [scaleSubspace_def, Submodule.map_span]

end SubspaceScaling

section MobiusAction

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- Fractional linear evaluation of $A \in \mathrm{GL}_2(F)$ on $z \in E$. -/
def mobiusEval (A : GL (Fin 2) F) (z : E) : E :=
  (algebraMap F E (A 0 0) * z + algebraMap F E (A 0 1)) /
    (algebraMap F E (A 1 0) * z + algebraMap F E (A 1 1))

/-- Unfolding characterization of `mobiusEval`. -/
theorem mobiusEval_def (A : GL (Fin 2) F) (z : E) :
    mobiusEval F E A z =
      (algebraMap F E (A 0 0) * z + algebraMap F E (A 0 1)) /
        (algebraMap F E (A 1 0) * z + algebraMap F E (A 1 1)) := by rfl

/-- For $z \in E \setminus F$ and $A \in \mathrm{GL}_2(F)$, the Möbius denominator $cz + d$ is
nonzero. -/
lemma mobiusDenom_ne_zero (A : GL (Fin 2) F) {z : E}
    (hz : z ∉ Set.range (algebraMap F E)) :
    algebraMap F E (A 1 0) * z + algebraMap F E (A 1 1) ≠ 0 := by
  intro h0
  by_cases h10 : A 1 0 = 0
  · have h11 : A 1 1 = 0 := by
      have : algebraMap F E (A 1 1) = 0 := by simpa [h10] using h0
      exact (algebraMap F E).injective (by simpa using this)
    have hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 0 := by
      rw [Matrix.det_fin_two, h10, h11]
      ring
    exact A.det_ne_zero hdet
  · refine hz ⟨-(A 1 1) / A 1 0, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff (algebraMap_ne_zero F E h10)]
    linear_combination -h0

/-- Möbius transformations in $\mathrm{GL}_2(F)$ preserve $E \setminus F$. -/
lemma mobiusEval_notMem_range (A : GL (Fin 2) F) {z : E}
    (hz : z ∉ Set.range (algebraMap F E)) :
    mobiusEval F E A z ∉ Set.range (algebraMap F E) := by
  have hden := mobiusDenom_ne_zero F E A hz
  rintro ⟨c, hc⟩
  rw [mobiusEval_def, eq_comm, div_eq_iff hden] at hc
  have hlin : algebraMap F E (A 0 0 - c * A 1 0) * z =
      algebraMap F E (c * A 1 1 - A 0 1) := by
    simp only [map_sub, map_mul]
    linear_combination hc
  by_cases hlead : A 0 0 - c * A 1 0 = 0
  · have hconst : c * A 1 1 - A 0 1 = 0 := by
      rw [hlead, map_zero, zero_mul] at hlin
      exact (algebraMap F E).injective (by simpa using hlin.symm)
    have hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 0 := by
      rw [Matrix.det_fin_two]
      have h00 : A 0 0 = c * A 1 0 := sub_eq_zero.mp hlead
      have h01 : A 0 1 = c * A 1 1 := (sub_eq_zero.mp hconst).symm
      rw [h00, h01]
      ring
    exact A.det_ne_zero hdet
  · refine hz ⟨(c * A 1 1 - A 0 1) / (A 0 0 - c * A 1 0), ?_⟩
    rw [map_div₀, div_eq_iff (algebraMap_ne_zero F E hlead)]
    linear_combination -hlin

/-- Action of $\mathrm{GL}_2(F)$ on $E \setminus F$ by Möbius transformations. -/
def glMobius (A : GL (Fin 2) F) (z : NonBaseField F E) : NonBaseField F E :=
  ⟨mobiusEval F E A z.1, mobiusEval_notMem_range F E A z.2⟩

/-- Underlying value of `glMobius` in $E$. -/
@[simp]
theorem coe_glMobius (A : GL (Fin 2) F) (z : NonBaseField F E) :
    (glMobius F E A z : E) = mobiusEval F E A z.1 := by rfl

/-- Identity law for `glMobius`. -/
theorem glMobius_one (z : NonBaseField F E) : glMobius F E 1 z = z := by
  ext
  simp [mobiusEval_def]

/-- Composition law for `glMobius`. -/
theorem glMobius_mul (A B : GL (Fin 2) F) (z : NonBaseField F E) :
    glMobius F E (A * B) z = glMobius F E A (glMobius F E B z) := by
  ext
  have hdenB := mobiusDenom_ne_zero F E B z.2
  have hdenAB := mobiusDenom_ne_zero F E (A * B) z.2
  have hdenA := mobiusDenom_ne_zero F E A (mobiusEval_notMem_range F E B z.2)
  simp only [coe_glMobius, mobiusEval_def] at hdenA ⊢
  have hA00 : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA01 : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA10 : (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA11 : (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hA00, hA01, hA10, hA11]
  simp only [map_add, map_mul]
  field_simp [hdenB, hdenAB, hdenA]
  ring

/-- Scalar matrices in $\mathrm{GL}_2(F)$ act trivially under `glMobius`. -/
theorem glMobius_scalar (u : Fˣ) (z : NonBaseField F E) :
    glMobius F E (Matrix.GeneralLinearGroup.scalar (Fin 2) u) z = z := by
  ext
  simp only [coe_glMobius, mobiusEval_def, Matrix.GeneralLinearGroup.coe_scalar]
  have hu : algebraMap F E (u : F) ≠ 0 := algebraMap_ne_zero F E u.ne_zero
  simp [hu]

/-- The Möbius action of $\mathrm{PGL}_2(F)$ on $E^\times \setminus F^\times$. -/
def pglMobius (γ : PGL(2, F)) (z : NonBaseField F E) : NonBaseField F E :=
  Quotient.liftOn' γ (fun A ↦ glMobius F E A z) fun A B hAB ↦ by
    have hinv : A⁻¹ * B ∈ Subgroup.center (GL (Fin 2) F) :=
      QuotientGroup.leftRel_apply.mp hAB
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hinv
    obtain ⟨u, hu⟩ := hinv
    have hB : B = A * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
      have := congr_arg (A * ·) hu.symm
      simpa [mul_assoc] using this
    rw [hB, glMobius_mul, glMobius_scalar]

/-- Evaluation of `pglMobius` on `Matrix.ProjGenLinGroup.mk A`. -/
@[simp]
theorem pglMobius_mk (A : GL (Fin 2) F) (z : NonBaseField F E) :
    pglMobius F E (Matrix.ProjGenLinGroup.mk A) z = glMobius F E A z := by rfl

/-- Underlying value in $E$ of `pglMobius` on `Matrix.ProjGenLinGroup.mk A`. -/
theorem coe_pglMobius_mk (A : GL (Fin 2) F) (z : NonBaseField F E) :
    (pglMobius F E (Matrix.ProjGenLinGroup.mk A) z : E) = mobiusEval F E A z.1 := by rfl

/-- Identity law for `pglMobius`. -/
@[simp]
theorem pglMobius_one (z : NonBaseField F E) : pglMobius F E 1 z = z :=
  glMobius_one F E z

/-- Composition law for `pglMobius`. -/
@[simp]
theorem pglMobius_mul (γ δ : PGL(2, F)) (z : NonBaseField F E) :
    pglMobius F E (γ * δ) z = pglMobius F E γ (pglMobius F E δ z) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  induction δ using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  exact glMobius_mul F E A B z

/-- Bridge to the canonical `OnePoint` projective-line action of $\mathrm{PGL}_2(E)$. -/
theorem some_pglMobius_eq_pgl_smul [DecidableEq E] (γ : PGL(2, F)) (z : NonBaseField F E) :
    ((pglMobius F E γ z : E) : OnePoint E) =
      Matrix.ProjGenLinGroup.map (algebraMap F E) γ • (z.1 : OnePoint E) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [pglMobius_mk, coe_glMobius, Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul,
    OnePoint.smul_some_eq_ite]
  have hden : (A.map (algebraMap F E) : Matrix (Fin 2) (Fin 2) E) 1 0 * z.1 +
      (A.map (algebraMap F E) : Matrix (Fin 2) (Fin 2) E) 1 1 ≠ 0 := by
    simpa [Matrix.GeneralLinearGroup.map_apply] using mobiusDenom_ne_zero F E A z.2
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hden h)]
  simp [mobiusEval_def, Matrix.GeneralLinearGroup.map_apply]

/-- Canonical $\mathrm{PGL}_2(F)$-orbit equivalence on $E^\times \setminus F^\times$. -/
def ratioSetoid : Setoid (NonBaseField F E) where
  r z w := ∃ γ : PGL(2, F), pglMobius F E γ z = w
  iseqv :=
    ⟨fun z ↦ ⟨1, pglMobius_one F E z⟩,
     fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, by rw [← h, ← pglMobius_mul, inv_mul_cancel, pglMobius_one]⟩,
     fun ⟨γ, h1⟩ ⟨δ, h2⟩ ↦ ⟨δ * γ, by rw [pglMobius_mul, h1, h2]⟩⟩

/-- Orbit space $\mathcal{C} = (E^\times \setminus F^\times) / \mathrm{PGL}_2(F)$ of projective
ratio classes. -/
def RatioOrbit : Type _ :=
  Quotient (ratioSetoid F E)

/-- Project an element of $E \setminus F$ to its projective-ratio class in $\mathcal{C}$. -/
def ratioOrbitMk (z : NonBaseField F E) : RatioOrbit F E :=
  Quotient.mk (ratioSetoid F E) z

/-- Exact equality criterion in `RatioOrbit F E`. -/
theorem ratioOrbitMk_eq_iff {z w : NonBaseField F E} :
    ratioOrbitMk F E z = ratioOrbitMk F E w ↔ ∃ γ : PGL(2, F), pglMobius F E γ z = w :=
  Quotient.eq'

/-- Invariance of `ratioOrbitMk` under `pglMobius`. -/
@[simp]
theorem ratioOrbitMk_pglMobius (γ : PGL(2, F)) (z : NonBaseField F E) :
    ratioOrbitMk F E (pglMobius F E γ z) = ratioOrbitMk F E z :=
  (ratioOrbitMk_eq_iff F E).mpr ⟨γ⁻¹, by rw [← pglMobius_mul, inv_mul_cancel, pglMobius_one]⟩

/-- Surjectivity of `ratioOrbitMk`. -/
theorem ratioOrbitMk_surjective : Function.Surjective (ratioOrbitMk F E) :=
  Quotient.mk_surjective

/-- Induction principle for `RatioOrbit F E` in terms of `ratioOrbitMk F E`. -/
theorem ratioOrbit_induction_on {P : RatioOrbit F E → Prop} (c : RatioOrbit F E)
    (h : ∀ z : NonBaseField F E, P (ratioOrbitMk F E z)) : P c :=
  Quotient.inductionOn c h

/-- Lift a $\mathrm{PGL}_2(F)$-invariant function on `NonBaseField F E` to `RatioOrbit F E`. -/
def ratioOrbitLift {α : Sort*} (f : NonBaseField F E → α)
    (hf : ∀ (γ : PGL(2, F)) (z : NonBaseField F E), f (pglMobius F E γ z) = f z) :
    RatioOrbit F E → α :=
  Quotient.lift f fun z w ⟨γ, hγ⟩ ↦ by rw [← hγ, hf γ z]

/-- Evaluation of `ratioOrbitLift` on `ratioOrbitMk F E z`. -/
@[simp]
theorem ratioOrbitLift_mk {α : Sort*} (f : NonBaseField F E → α)
    (hf : ∀ (γ : PGL(2, F)) (z : NonBaseField F E), f (pglMobius F E γ z) = f z)
    (z : NonBaseField F E) :
    ratioOrbitLift F E f hf (ratioOrbitMk F E z) = f z := by rfl

/-- Characterization of $\mathrm{PGL}_2(F)$-equivalence by $F$-linear dependence of
$\{1, z, w, zw\}$. -/
theorem ratioOrbitMk_eq_iff_not_linearIndependent (z w : NonBaseField F E) :
    ratioOrbitMk F E z = ratioOrbitMk F E w ↔
      ¬ LinearIndependent F ![1, z.1, w.1, z.1 * w.1] := by
  classical
  rw [ratioOrbitMk_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    have hden := mobiusDenom_ne_zero F E A z.2
    have heq : w.1 = mobiusEval F E A z.1 := by
      simpa using congr_arg Subtype.val hγ.symm
    rw [mobiusEval_def, eq_div_iff hden] at heq
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let f : Fin 4 → F := ![-(A 0 1), -(A 0 0), A 1 1, A 1 0]
    have hsum : ∑ i : Fin 4, f i • ![1, z.1, w.1, z.1 * w.1] i = 0 := by
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, f, Algebra.smul_def, map_neg, neg_mul, mul_one]
      linear_combination heq
    have hf := hli f hsum
    have h01 : A 0 1 = 0 := by simpa [f] using hf 0
    have h00 : A 0 0 = 0 := by simpa [f] using hf 1
    have hdet : (A : Matrix (Fin 2) (Fin 2) F).det = 0 := by
      rw [Matrix.det_fin_two, h00, h01]
      ring
    exact A.det_ne_zero hdet
  · intro hnot
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨f, hsum, ⟨i, hi⟩⟩ := hnot
    let a : F := -(f 1)
    let b : F := -(f 0)
    let c : F := f 3
    let d : F := f 2
    have hrel : (algebraMap F E c * z.1 + algebraMap F E d) * w.1 =
        algebraMap F E a * z.1 + algebraMap F E b := by
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Algebra.smul_def, mul_one] at hsum
      simp only [a, b, c, d, map_neg]
      linear_combination hsum
    have hdet : a * d - b * c ≠ 0 := by
      intro hdet0
      by_cases hc : c = 0
      · have had : a * d = 0 := by simpa [hc] using hdet0
        rcases mul_eq_zero.mp had with ha | hd
        · rw [hc, ha, map_zero, zero_mul, zero_add] at hrel
          have hd0 : d ≠ 0 := by
            intro hd0
            have hb0 : b = 0 := by
              rw [hd0, map_zero, zero_mul, zero_add] at hrel
              exact (algebraMap F E).injective (by simpa using hrel.symm)
            fin_cases i
            · exact hi (neg_eq_zero.mp hb0)
            · exact hi (neg_eq_zero.mp ha)
            · exact hi hd0
            · exact hi hc
          refine w.2 ⟨b / d, ?_⟩
          rw [map_div₀, div_eq_iff (algebraMap_ne_zero F E hd0)]
          linear_combination -hrel
        · rw [hc, hd, map_zero, zero_mul, add_zero, zero_mul] at hrel
          have ha0 : a ≠ 0 := by
            intro ha0
            have hb0 : b = 0 := by
              rw [ha0, map_zero, zero_mul, zero_add] at hrel
              exact (algebraMap F E).injective (by simpa using hrel.symm)
            fin_cases i
            · exact hi (neg_eq_zero.mp hb0)
            · exact hi (neg_eq_zero.mp ha0)
            · exact hi hd
            · exact hi hc
          refine z.2 ⟨-b / a, ?_⟩
          rw [map_div₀, map_neg, div_eq_iff (algebraMap_ne_zero F E ha0)]
          linear_combination hrel
      · have hb : b = a * d / c := by
          have : b * c = a * d := (sub_eq_zero.mp hdet0).symm
          exact eq_div_of_mul_eq hc this
        have hfac : (algebraMap F E c * z.1 + algebraMap F E d) *
            (algebraMap F E c * w.1 - algebraMap F E a) = 0 := by
          have hcb : c * b = a * d := by rw [hb, mul_div_cancel₀ _ hc]
          have hcbE : algebraMap F E c * algebraMap F E b =
              algebraMap F E a * algebraMap F E d := by
            rw [← map_mul, ← map_mul, hcb]
          linear_combination (algebraMap F E c) * hrel + hcbE
        rcases mul_eq_zero.mp hfac with hL | hR
        · refine z.2 ⟨-d / c, ?_⟩
          rw [map_div₀, map_neg, div_eq_iff (algebraMap_ne_zero F E hc)]
          linear_combination -hL
        · refine w.2 ⟨a / c, ?_⟩
          rw [map_div₀, div_eq_iff (algebraMap_ne_zero F E hc)]
          linear_combination -hR
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![a, b], ![c, d]]
    let A : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
      rw [Matrix.det_fin_two]
      exact hdet)
    refine ⟨Matrix.ProjGenLinGroup.mk A, ?_⟩
    ext
    simp only [coe_pglMobius_mk, mobiusEval_def]
    have hA00 : A 0 0 = a := rfl
    have hA01 : A 0 1 = b := rfl
    have hA10 : A 1 0 = c := rfl
    have hA11 : A 1 1 = d := rfl
    have hden : algebraMap F E c * z.1 + algebraMap F E d ≠ 0 := by
      simpa [hA10, hA11] using mobiusDenom_ne_zero F E A z.2
    rw [hA00, hA01, hA10, hA11, div_eq_iff hden]
    linear_combination -hrel

end MobiusAction

end Papers.arxiv_2510_13717
