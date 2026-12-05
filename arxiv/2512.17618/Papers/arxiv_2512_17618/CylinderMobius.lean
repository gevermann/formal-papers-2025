module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Topology.Connected.Lindenstrauss
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The Cylinder, the Möbius Strip, and Compact Hausdorff Gelfand–Kolmogorov

This module constructs the cylinder and the Möbius strip as quotient spaces of `[0, 1] × [0, 1]`,
establishes their compactness, Hausdorff separation (via explicit embeddings into `ℂ × ℝ` and
`ℂ × ℂ`), infinite-dimensionality of their algebras of continuous complex-valued functions, and the
compact Hausdorff Gelfand–Kolmogorov reconstruction theorems for both unital and non-unital
`ℂ`-algebra isomorphisms.

## Main definitions

- `cylinderRel`, `cylinderSetoid`, `cylinder`, `cylinderMk`, `cylinderLift`, `cylinder_y_coord`:
  the cylinder `[0, 1] × [0, 1] / ((0, y) ~ (1, y))` with its quotient topology and vertical
  coordinate.
- `mobiusRel`, `mobiusSetoid`, `mobiusStrip`, `mobiusMk`, `mobiusLift`:
  the Möbius strip `[0, 1] × [0, 1] / ((0, y) ~ (1, 1 - y))` with its quotient topology.
- `cylinderEmbed`, `mobiusEmbed`: continuous injections into `ℂ × ℝ` and `ℂ × ℂ`.
- `cylinderCircleCoord`, `mobiusCircleCoord`: circular coordinate functions descending to
  `C(cylinder, ℂ)` and `C(mobiusStrip, ℂ)`.
- `homeomorphOfAlgEquiv`, `algEquivOfNonUnitalAlgEquiv`, `homeomorphOfNonUnitalAlgEquiv`:
  Gelfand–Kolmogorov homeomorphism reconstruction for compact Hausdorff spaces.

## Main statements

- `instCompactSpaceCylinder`, `instCompactSpaceMobiusStrip`, `instT2SpaceCylinder`,
  `instT2SpaceMobiusStrip`: both quotient spaces are compact Hausdorff.
- `not_finiteDimensional_continuousMap_cylinder`,
  `not_finiteDimensional_continuousMap_mobiusStrip`: both `C(cylinder, ℂ)` and `C(mobiusStrip, ℂ)`
  are infinite-dimensional over `ℂ`.
-/

public section

namespace Papers.arxiv_2512_17618

open scoped unitInterval

/-! ### Quotient constructions: the cylinder and the Möbius strip -/

section Cylinder

/-- Equivalence relation on `[0, 1] × [0, 1]` identifying `(0, y)` with `(1, y)`. -/
def cylinderRel (p q : unitInterval × unitInterval) : Prop :=
  p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2)

/-- Definitional characterization of `cylinderRel`. -/
theorem cylinderRel_def :
    cylinderRel = fun p q : unitInterval × unitInterval ↦
      p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2) := by
  rfl

/-- Unfolded membership characterization of `cylinderRel`. -/
@[simp]
theorem cylinderRel_iff (p q : unitInterval × unitInterval) :
    cylinderRel p q ↔
      p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2) := by
  rfl

/-- A function respects `cylinderRel` if and only if it agrees on `(0, y)` and `(1, y)`. -/
theorem forall_cylinderRel_iff {α : Type*} (f : unitInterval × unitInterval → α) :
    (∀ p q, cylinderRel p q → f p = f q) ↔ ∀ y : unitInterval, f (0, y) = f (1, y) := by
  refine ⟨fun h y ↦ h (0, y) (1, y) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), fun h p q hpq ↦ ?_⟩
  rcases hpq with rfl | ⟨hp, hq, hy⟩ | ⟨hp, hq, hy⟩
  · rfl
  · have hp0 : p = (0, p.2) := Prod.ext hp rfl
    have hq1 : q = (1, p.2) := Prod.ext hq hy.symm
    rw [hp0, hq1]
    exact h p.2
  · have hp1 : p = (1, p.2) := Prod.ext hp rfl
    have hq0 : q = (0, p.2) := Prod.ext hq hy.symm
    rw [hp1, hq0]
    exact (h p.2).symm

private theorem cylinderRel_equivalence : Equivalence cylinderRel where
  refl _ := Or.inl rfl
  symm := fun {_ _} h ↦ by
    rcases h with rfl | ⟨hp, hq, hy⟩ | ⟨hp, hq, hy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hq, hp, hy.symm⟩)
    · exact Or.inr (Or.inl ⟨hq, hp, hy.symm⟩)
  trans := by
    rintro p q r (rfl | ⟨hp, hq, hpq⟩ | ⟨hp, hq, hpq⟩) (rfl | ⟨hq', hr, hqr⟩ | ⟨hq', hr, hqr⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hq', hr, hqr⟩)
    · exact Or.inr (Or.inr ⟨hq', hr, hqr⟩)
    · exact Or.inr (Or.inl ⟨hp, hq, hpq⟩)
    · exact absurd (hq.symm.trans hq') one_ne_zero
    · exact Or.inl (Prod.ext (hp.trans hr.symm) (hpq.trans hqr))
    · exact Or.inr (Or.inr ⟨hp, hq, hpq⟩)
    · exact Or.inl (Prod.ext (hp.trans hr.symm) (hpq.trans hqr))
    · exact absurd (hq.symm.trans hq') zero_ne_one

/-- Setoid on `[0, 1] × [0, 1]` defining the cylinder. -/
def cylinderSetoid : Setoid (unitInterval × unitInterval) where
  r := cylinderRel
  iseqv := cylinderRel_equivalence

/-- Characterization of `cylinderSetoid.r`. -/
@[simp]
theorem cylinderSetoid_r (p q : unitInterval × unitInterval) :
    cylinderSetoid.r p q ↔ cylinderRel p q := by
  rfl

/-- The cylinder `[0, 1] × [0, 1] / ((0, y) ~ (1, y))`. -/
def cylinder : Type :=
  Quotient cylinderSetoid

/-- Quotient topology on `cylinder`. -/
instance instTopologicalSpaceCylinder : TopologicalSpace cylinder :=
  inferInstanceAs (TopologicalSpace (Quotient cylinderSetoid))

/-- Quotient projection `[0, 1] × [0, 1] → cylinder`. -/
def cylinderMk (p : unitInterval × unitInterval) : cylinder :=
  Quotient.mk cylinderSetoid p

/-- Continuity of `cylinderMk`. -/
@[continuity, fun_prop]
theorem continuous_cylinderMk : Continuous cylinderMk :=
  continuous_quotient_mk'

/-- `cylinderMk` is a topological quotient map. -/
theorem isQuotientMap_cylinderMk : Topology.IsQuotientMap cylinderMk :=
  isQuotientMap_quotient_mk'

/-- Surjectivity of `cylinderMk`. -/
theorem cylinderMk_surjective : Function.Surjective cylinderMk :=
  Quotient.mk_surjective

/-- Induction principle on `cylinder`. -/
theorem cylinder_ind {motive : cylinder → Prop} (h : ∀ p, motive (cylinderMk p))
    (c : cylinder) : motive c :=
  Quotient.ind h c

/-- The vertical sides `(0, y)` and `(1, y)` are identified in `cylinder`. -/
@[simp, grind =]
theorem cylinderMk_zero_eq_one (y : unitInterval) :
    cylinderMk (0, y) = cylinderMk (1, y) :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- Equality of quotient points in `cylinder` in terms of `cylinderRel`. -/
theorem cylinderMk_eq_iff (p q : unitInterval × unitInterval) :
    cylinderMk p = cylinderMk q ↔ cylinderRel p q := by
  exact Quotient.eq

/-- Descend a `cylinderRel`-invariant map on `[0, 1] × [0, 1]` to `cylinder`. -/
def cylinderLift {α : Type*} (f : unitInterval × unitInterval → α)
    (hf : ∀ p q, cylinderRel p q → f p = f q) : cylinder → α :=
  Quotient.lift f hf

/-- Evaluating `cylinderLift` on `cylinderMk p` recovers `f p`. -/
@[simp, grind =]
theorem cylinderLift_mk {α : Type*} (f : unitInterval × unitInterval → α)
    (hf : ∀ p q, cylinderRel p q → f p = f q) (p : unitInterval × unitInterval) :
    cylinderLift f hf (cylinderMk p) = f p := by
  rfl

/-- Continuity of a map descended to `cylinder`. -/
@[continuity, fun_prop]
theorem continuous_cylinderLift {α : Type*} [TopologicalSpace α]
    {f : unitInterval × unitInterval → α} (hf : ∀ p q, cylinderRel p q → f p = f q)
    (hfc : Continuous f) : Continuous (cylinderLift f hf) :=
  hfc.quotient_lift hf

/-- The well-defined vertical coordinate `(x, y) ↦ y` on `cylinder`. -/
def cylinder_y_coord : cylinder → unitInterval :=
  cylinderLift Prod.snd ((forall_cylinderRel_iff Prod.snd).mpr fun _ ↦ rfl)

/-- Definitional unfolding of `cylinder_y_coord`. -/
theorem cylinder_y_coord_def :
    cylinder_y_coord =
      cylinderLift Prod.snd ((forall_cylinderRel_iff Prod.snd).mpr fun _ ↦ rfl) := by
  rfl

/-- Evaluating `cylinder_y_coord` on `cylinderMk p` returns `p.2`. -/
@[simp, grind =]
theorem cylinder_y_coord_mk (p : unitInterval × unitInterval) :
    cylinder_y_coord (cylinderMk p) = p.2 := by
  rfl

/-- Continuity of `cylinder_y_coord`. -/
@[continuity, fun_prop]
theorem continuous_cylinder_y_coord : Continuous cylinder_y_coord :=
  continuous_cylinderLift _ continuous_snd

/-- `cylinder` is nonempty. -/
instance instNonemptyCylinder : Nonempty cylinder :=
  ⟨cylinderMk (0, 0)⟩

/-- `cylinder` is nonempty. -/
theorem nonempty_cylinder : Nonempty cylinder :=
  inferInstance

end Cylinder

section MobiusStrip

/-- Equivalence relation on `[0, 1] × [0, 1]` identifying `(0, y)` with `(1, 1 - y)`. -/
def mobiusRel (p q : unitInterval × unitInterval) : Prop :=
  p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = unitInterval.symm q.2) ∨
    (p.1 = 1 ∧ q.1 = 0 ∧ p.2 = unitInterval.symm q.2)

/-- Definitional characterization of `mobiusRel`. -/
theorem mobiusRel_def :
    mobiusRel = fun p q : unitInterval × unitInterval ↦
      p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = unitInterval.symm q.2) ∨
        (p.1 = 1 ∧ q.1 = 0 ∧ p.2 = unitInterval.symm q.2) := by
  rfl

/-- Unfolded membership characterization of `mobiusRel`. -/
@[simp]
theorem mobiusRel_iff (p q : unitInterval × unitInterval) :
    mobiusRel p q ↔
      p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = unitInterval.symm q.2) ∨
        (p.1 = 1 ∧ q.1 = 0 ∧ p.2 = unitInterval.symm q.2) := by
  rfl

/-- A function respects `mobiusRel` if and only if it agrees on `(0, y)` and `(1, 1 - y)`. -/
theorem forall_mobiusRel_iff {α : Type*} (f : unitInterval × unitInterval → α) :
    (∀ p q, mobiusRel p q → f p = f q) ↔
      ∀ y : unitInterval, f (0, y) = f (1, unitInterval.symm y) := by
  refine ⟨fun h y ↦ h (0, y) (1, unitInterval.symm y) ?_, fun h p q hpq ↦ ?_⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, (unitInterval.symm_symm y).symm⟩)
  · rcases hpq with rfl | ⟨hp, hq, hy⟩ | ⟨hp, hq, hy⟩
    · rfl
    · have hp0 : p = (0, p.2) := Prod.ext hp rfl
      have hq1 : q = (1, unitInterval.symm p.2) := by
        refine Prod.ext hq ?_
        rw [hy, unitInterval.symm_symm]
      rw [hp0, hq1]
      exact h p.2
    · have hp1 : p = (1, unitInterval.symm q.2) := Prod.ext hp hy
      have hq0 : q = (0, q.2) := Prod.ext hq rfl
      rw [hp1, hq0]
      exact (h q.2).symm

private theorem mobiusRel_equivalence : Equivalence mobiusRel where
  refl _ := Or.inl rfl
  symm := fun {_ _} h ↦ by
    rcases h with rfl | ⟨hp, hq, hy⟩ | ⟨hp, hq, hy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hq, hp, by rw [hy, unitInterval.symm_symm]⟩)
    · exact Or.inr (Or.inl ⟨hq, hp, by rw [hy, unitInterval.symm_symm]⟩)
  trans := by
    rintro p q r (rfl | ⟨hp, hq, hpq⟩ | ⟨hp, hq, hpq⟩) (rfl | ⟨hq', hr, hqr⟩ | ⟨hq', hr, hqr⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hq', hr, hqr⟩)
    · exact Or.inr (Or.inr ⟨hq', hr, hqr⟩)
    · exact Or.inr (Or.inl ⟨hp, hq, hpq⟩)
    · exact absurd (hq.symm.trans hq') one_ne_zero
    · exact Or.inl (Prod.ext (hp.trans hr.symm) (by rw [hpq, hqr, unitInterval.symm_symm]))
    · exact Or.inr (Or.inr ⟨hp, hq, hpq⟩)
    · exact Or.inl (Prod.ext (hp.trans hr.symm) (by rw [hpq, hqr, unitInterval.symm_symm]))
    · exact absurd (hq.symm.trans hq') zero_ne_one

/-- Setoid on `[0, 1] × [0, 1]` defining the Möbius strip. -/
def mobiusSetoid : Setoid (unitInterval × unitInterval) where
  r := mobiusRel
  iseqv := mobiusRel_equivalence

/-- Characterization of `mobiusSetoid.r`. -/
@[simp]
theorem mobiusSetoid_r (p q : unitInterval × unitInterval) :
    mobiusSetoid.r p q ↔ mobiusRel p q := by
  rfl

/-- The Möbius strip `[0, 1] × [0, 1] / ((0, y) ~ (1, 1 - y))`. -/
def mobiusStrip : Type :=
  Quotient mobiusSetoid

/-- Quotient topology on `mobiusStrip`. -/
instance instTopologicalSpaceMobiusStrip : TopologicalSpace mobiusStrip :=
  inferInstanceAs (TopologicalSpace (Quotient mobiusSetoid))

/-- Quotient projection `[0, 1] × [0, 1] → mobiusStrip`. -/
def mobiusMk (p : unitInterval × unitInterval) : mobiusStrip :=
  Quotient.mk mobiusSetoid p

/-- Continuity of `mobiusMk`. -/
@[continuity, fun_prop]
theorem continuous_mobiusMk : Continuous mobiusMk :=
  continuous_quotient_mk'

/-- `mobiusMk` is a topological quotient map. -/
theorem isQuotientMap_mobiusMk : Topology.IsQuotientMap mobiusMk :=
  isQuotientMap_quotient_mk'

/-- Surjectivity of `mobiusMk`. -/
theorem mobiusMk_surjective : Function.Surjective mobiusMk :=
  Quotient.mk_surjective

/-- Induction principle on `mobiusStrip`. -/
theorem mobius_ind {motive : mobiusStrip → Prop} (h : ∀ p, motive (mobiusMk p))
    (m : mobiusStrip) : motive m :=
  Quotient.ind h m

/-- The vertical sides `(0, y)` and `(1, 1 - y)` are identified in `mobiusStrip`. -/
@[simp, grind =]
theorem mobiusMk_zero_eq_one (y : unitInterval) :
    mobiusMk (0, y) = mobiusMk (1, unitInterval.symm y) :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, (unitInterval.symm_symm y).symm⟩))

/-- Equality of quotient points in `mobiusStrip` in terms of `mobiusRel`. -/
theorem mobiusMk_eq_iff (p q : unitInterval × unitInterval) :
    mobiusMk p = mobiusMk q ↔ mobiusRel p q := by
  exact Quotient.eq

/-- Descend a `mobiusRel`-invariant map on `[0, 1] × [0, 1]` to `mobiusStrip`. -/
def mobiusLift {α : Type*} (f : unitInterval × unitInterval → α)
    (hf : ∀ p q, mobiusRel p q → f p = f q) : mobiusStrip → α :=
  Quotient.lift f hf

/-- Evaluating `mobiusLift` on `mobiusMk p` recovers `f p`. -/
@[simp, grind =]
theorem mobiusLift_mk {α : Type*} (f : unitInterval × unitInterval → α)
    (hf : ∀ p q, mobiusRel p q → f p = f q) (p : unitInterval × unitInterval) :
    mobiusLift f hf (mobiusMk p) = f p := by
  rfl

/-- Continuity of a map descended to `mobiusStrip`. -/
@[continuity, fun_prop]
theorem continuous_mobiusLift {α : Type*} [TopologicalSpace α]
    {f : unitInterval × unitInterval → α} (hf : ∀ p q, mobiusRel p q → f p = f q)
    (hfc : Continuous f) : Continuous (mobiusLift f hf) :=
  hfc.quotient_lift hf

/-- `mobiusStrip` is nonempty. -/
instance instNonemptyMobiusStrip : Nonempty mobiusStrip :=
  ⟨mobiusMk (0, 0)⟩

/-- `mobiusStrip` is nonempty. -/
theorem nonempty_mobiusStrip : Nonempty mobiusStrip :=
  inferInstance

end MobiusStrip

/-! ### Compactness and Hausdorffness via embeddings into `ℂ × ℝ` and `ℂ × ℂ` -/

section CompactAndT2

private lemma t2Space_of_continuous_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hc : Continuous f)
    (hi : Function.Injective f) : T2Space X := by
  refine ⟨fun x₁ x₂ hne ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hx₁, hx₂, hUV⟩ := t2_separation (hi.ne hne)
  exact ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage hc, hV.preimage hc, hx₁, hx₂,
    hUV.preimage f⟩

private lemma unitInterval_exp_eq_exp_cases {a b : unitInterval}
    (h : Complex.exp (2 * Real.pi * Complex.I * (a : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℝ))) :
    a = b ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I : ℂ) * (a : ℝ) =
      (2 * Real.pi * Complex.I : ℂ) * ((b : ℝ) + (n : ℂ)) := by
    linear_combination hn
  have hC : ((a : ℝ) : ℂ) = ((b : ℝ) : ℂ) + (n : ℂ) := mul_left_cancel₀ hpi hmul
  have hR : (a : ℝ) = (b : ℝ) + (n : ℝ) := by
    have := congrArg Complex.re hC
    simpa using this
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have hb0 : (0 : ℝ) ≤ b := b.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hn_ge : -1 ≤ n := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ (n : ℝ))
  have hn_le : n ≤ 1 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)
  interval_cases n <;> norm_num at hR
  · right; right
    constructor <;> exact Subtype.ext (by simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith)
  · left
    exact Subtype.ext (by linarith)
  · right; left
    constructor <;> exact Subtype.ext (by simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith)

/-- `cylinder` is compact. -/
instance instCompactSpaceCylinder : CompactSpace cylinder :=
  ⟨by simpa [cylinderMk_surjective.range_eq] using isCompact_univ.image continuous_cylinderMk⟩

/-- `mobiusStrip` is compact. -/
instance instCompactSpaceMobiusStrip : CompactSpace mobiusStrip :=
  ⟨by simpa [mobiusMk_surjective.range_eq] using isCompact_univ.image continuous_mobiusMk⟩

private noncomputable def cylinderEmbedFun (p : unitInterval × unitInterval) : ℂ × ℝ :=
  (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)), (p.2 : ℝ))

private lemma cylinderEmbedFun_respects :
    ∀ p q, cylinderRel p q → cylinderEmbedFun p = cylinderEmbedFun q := by
  refine (forall_cylinderRel_iff cylinderEmbedFun).mpr fun y ↦ ?_
  simp [cylinderEmbedFun, Complex.exp_two_pi_mul_I]

/-- Explicit continuous embedding `cylinder → ℂ × ℝ` realizing the cylinder in `ℂ × ℝ`. -/
noncomputable def cylinderEmbed : cylinder → ℂ × ℝ :=
  cylinderLift cylinderEmbedFun cylinderEmbedFun_respects

/-- Evaluating `cylinderEmbed` on `cylinderMk (x, y)`. -/
@[simp, grind =]
theorem cylinderEmbed_mk (p : unitInterval × unitInterval) :
    cylinderEmbed (cylinderMk p) =
      (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)), (p.2 : ℝ)) := by
  rfl

/-- Continuity of `cylinderEmbed`. -/
@[continuity, fun_prop]
theorem continuous_cylinderEmbed : Continuous cylinderEmbed := by
  refine continuous_cylinderLift cylinderEmbedFun_respects ?_
  unfold cylinderEmbedFun
  fun_prop

/-- Injectivity of `cylinderEmbed`. -/
theorem cylinderEmbed_injective : Function.Injective cylinderEmbed := by
  intro c₁ c₂ hc
  induction c₁ using cylinder_ind with | h p =>
  induction c₂ using cylinder_ind with | h q =>
  simp only [cylinderEmbed_mk, Prod.mk.injEq] at hc
  have hy : p.2 = q.2 := Subtype.ext hc.2
  rw [cylinderMk_eq_iff, cylinderRel_iff]
  rcases unitInterval_exp_eq_exp_cases hc.1 with hx | ⟨hp1, hq0⟩ | ⟨hp0, hq1⟩
  · exact Or.inl (Prod.ext hx hy)
  · exact Or.inr (Or.inr ⟨hp1, hq0, hy⟩)
  · exact Or.inr (Or.inl ⟨hp0, hq1, hy⟩)

/-- `cylinder` is Hausdorff. -/
instance instT2SpaceCylinder : T2Space cylinder :=
  t2Space_of_continuous_injective continuous_cylinderEmbed cylinderEmbed_injective

private noncomputable def mobiusEmbedFun (p : unitInterval × unitInterval) : ℂ × ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)),
    (((p.2 : ℝ) - 1 / 2 : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * (p.1 : ℝ)))

private lemma mobiusEmbedFun_respects :
    ∀ p q, mobiusRel p q → mobiusEmbedFun p = mobiusEmbedFun q := by
  refine (forall_mobiusRel_iff mobiusEmbedFun).mpr fun y ↦ ?_
  simp only [mobiusEmbedFun, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I,
    unitInterval.coe_symm_eq, Complex.exp_pi_mul_I, Prod.mk.injEq, true_and]
  push_cast
  ring

/-- Explicit continuous embedding `mobiusStrip → ℂ × ℂ`. -/
noncomputable def mobiusEmbed : mobiusStrip → ℂ × ℂ :=
  mobiusLift mobiusEmbedFun mobiusEmbedFun_respects

/-- Evaluating `mobiusEmbed` on `mobiusMk (x, y)`. -/
@[simp, grind =]
theorem mobiusEmbed_mk (p : unitInterval × unitInterval) :
    mobiusEmbed (mobiusMk p) =
      (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)),
        (((p.2 : ℝ) - 1 / 2 : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * (p.1 : ℝ))) := by
  rfl

/-- Continuity of `mobiusEmbed`. -/
@[continuity, fun_prop]
theorem continuous_mobiusEmbed : Continuous mobiusEmbed := by
  refine continuous_mobiusLift mobiusEmbedFun_respects ?_
  unfold mobiusEmbedFun
  fun_prop

/-- Injectivity of `mobiusEmbed`. -/
theorem mobiusEmbed_injective : Function.Injective mobiusEmbed := by
  intro m₁ m₂ hm
  induction m₁ using mobius_ind with | h p =>
  induction m₂ using mobius_ind with | h q =>
  simp only [mobiusEmbed_mk, Prod.mk.injEq] at hm
  rw [mobiusMk_eq_iff, mobiusRel_iff]
  rcases unitInterval_exp_eq_exp_cases hm.1 with hx | ⟨hp1, hq0⟩ | ⟨hp0, hq1⟩
  · have hmul := hm.2
    rw [hx] at hmul
    have hcoeff := mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
    have hy : p.2 = q.2 := Subtype.ext <| by
      have hR := congrArg Complex.re hcoeff
      simp only [Complex.ofReal_re] at hR
      linarith
    exact Or.inl (Prod.ext hx hy)
  · have hmul := hm.2
    rw [hp1, hq0] at hmul
    simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I,
      Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hmul
    have hy : p.2 = unitInterval.symm q.2 := Subtype.ext <| by
      have hR : -((p.2 : ℝ) - 1 / 2) = (q.2 : ℝ) - 1 / 2 := by
        simpa using congrArg Complex.re hmul
      rw [unitInterval.coe_symm_eq]
      linarith
    exact Or.inr (Or.inr ⟨hp1, hq0, hy⟩)
  · have hmul := hm.2
    rw [hp0, hq1] at hmul
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Set.Icc.coe_one, Complex.ofReal_one, Complex.exp_pi_mul_I] at hmul
    have hy : p.2 = unitInterval.symm q.2 := Subtype.ext <| by
      have hR : (p.2 : ℝ) - 1 / 2 = -((q.2 : ℝ) - 1 / 2) := by
        simpa using congrArg Complex.re hmul
      rw [unitInterval.coe_symm_eq]
      linarith
    exact Or.inr (Or.inl ⟨hp0, hq1, hy⟩)

/-- `mobiusStrip` is Hausdorff. -/
instance instT2SpaceMobiusStrip : T2Space mobiusStrip :=
  t2Space_of_continuous_injective continuous_mobiusEmbed mobiusEmbed_injective

end CompactAndT2

/-! ### Infinite-dimensionality of `C(cylinder, ℂ)` and `C(mobiusStrip, ℂ)` -/

section InfiniteDimensional

private noncomputable def circleFun (p : unitInterval × unitInterval) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ))

private lemma circleFun_continuous : Continuous circleFun := by
  unfold circleFun
  fun_prop

private lemma circleFun_cylinder : ∀ p q, cylinderRel p q → circleFun p = circleFun q := by
  refine (forall_cylinderRel_iff circleFun).mpr fun y ↦ ?_
  simp [circleFun, Complex.exp_two_pi_mul_I]

private lemma circleFun_mobius : ∀ p q, mobiusRel p q → circleFun p = circleFun q := by
  refine (forall_mobiusRel_iff circleFun).mpr fun y ↦ ?_
  simp [circleFun, Complex.exp_two_pi_mul_I]

/-- The circular coordinate function `(x, y) ↦ exp(2πix)` on `cylinder`. -/
noncomputable def cylinderCircleCoord : C(cylinder, ℂ) where
  toFun := cylinderLift circleFun circleFun_cylinder
  continuous_toFun := continuous_cylinderLift circleFun_cylinder circleFun_continuous

/-- Evaluating `cylinderCircleCoord` at `cylinderMk p`. -/
@[simp, grind =]
theorem cylinderCircleCoord_mk (p : unitInterval × unitInterval) :
    cylinderCircleCoord (cylinderMk p) = Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)) := by
  rfl

/-- The circular coordinate function `(x, y) ↦ exp(2πix)` on `mobiusStrip`. -/
noncomputable def mobiusCircleCoord : C(mobiusStrip, ℂ) where
  toFun := mobiusLift circleFun circleFun_mobius
  continuous_toFun := continuous_mobiusLift circleFun_mobius circleFun_continuous

/-- Evaluating `mobiusCircleCoord` at `mobiusMk p`. -/
@[simp, grind =]
theorem mobiusCircleCoord_mk (p : unitInterval × unitInterval) :
    mobiusCircleCoord (mobiusMk p) = Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)) := by
  rfl

private noncomputable def sampleUnit (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]
    linarith⟩

private lemma sampleUnit_exp_injective :
    Function.Injective fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (sampleUnit k : ℝ)) := by
  intro j k hjk
  rcases unitInterval_exp_eq_exp_cases hjk with hjkeq | ⟨hj1, _⟩ | ⟨hj0, _⟩
  · have hR := congrArg Subtype.val hjkeq
    simp only [sampleUnit, one_div] at hR
    have hinv : ((j : ℝ) + 2) = ((k : ℝ) + 2) := inv_injective hR
    exact Nat.cast_injective (by linarith : (j : ℝ) = k)
  · exfalso
    have hjlt : (sampleUnit j : ℝ) < 1 := by
      simp only [sampleUnit, one_div]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    rw [hj1] at hjlt
    exact lt_irrefl 1 hjlt
  · exfalso
    have hjpos : (0 : ℝ) < sampleUnit j := by
      simp only [sampleUnit, one_div]
      positivity
    rw [hj0] at hjpos
    exact lt_irrefl 0 hjpos

private lemma linearIndependent_pow_of_injective_sample {X : Type*} [TopologicalSpace X]
    (g : C(X, ℂ)) (a : ℕ → X) (ha : Function.Injective (g ∘ a)) :
    LinearIndependent ℂ (fun n : ℕ ↦ g ^ n) := by
  classical
  refine linearIndependent_iff.mpr fun l hl ↦ ?_
  let P : Polynomial ℂ := ∑ n ∈ l.support, Polynomial.C (l n) * Polynomial.X ^ n
  have hP_eval : ∀ z : ℂ, P.eval z = ∑ n ∈ l.support, l n * z ^ n := fun z ↦ by
    simp [P, Polynomial.eval_finsetSum]
  have hroot : ∀ k : ℕ, P.IsRoot ((g ∘ a) k) := fun k ↦ by
    rw [Polynomial.IsRoot, hP_eval]
    have h0 := DFunLike.congr_fun hl (a k)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.coe_sum] using h0
  have hinf : Set.Infinite {z : ℂ | P.IsRoot z} :=
    (Set.infinite_range_of_injective ha).mono fun z hz ↦ by
      rcases hz with ⟨k, rfl⟩
      exact hroot k
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  ext n
  have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff n) hP0
  simp only [Polynomial.coeff_zero] at hcoeff
  have hP_coeff : P.coeff n =
      ∑ m ∈ l.support, (Polynomial.C (l m) * Polynomial.X ^ m).coeff n := by
    simp [P]
  rw [hP_coeff] at hcoeff
  simp only [Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single n] at hcoeff
  · simpa using hcoeff
  · intro m _ hmn
    simp [Ne.symm hmn]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

private lemma not_finiteDimensional_of_linearIndependent_nat {V : Type*} [AddCommGroup V]
    [Module ℂ V] {f : ℕ → V} (hli : LinearIndependent ℂ f) :
    ¬ FiniteDimensional ℂ V := by
  intro hfin
  let m := Module.finrank ℂ V
  have hfin_li : LinearIndependent ℂ (fun i : Fin (m + 1) ↦ f i.1) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hfin_li.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- The powers of `cylinderCircleCoord` are `ℂ`-linearly independent in `C(cylinder, ℂ)`. -/
theorem linearIndependent_cylinderCircleCoord_pow :
    LinearIndependent ℂ (fun n : ℕ ↦ cylinderCircleCoord ^ n) :=
  linearIndependent_pow_of_injective_sample cylinderCircleCoord
    (fun k ↦ cylinderMk (sampleUnit k, 0)) sampleUnit_exp_injective

/-- The powers of `mobiusCircleCoord` are `ℂ`-linearly independent in `C(mobiusStrip, ℂ)`. -/
theorem linearIndependent_mobiusCircleCoord_pow :
    LinearIndependent ℂ (fun n : ℕ ↦ mobiusCircleCoord ^ n) :=
  linearIndependent_pow_of_injective_sample mobiusCircleCoord
    (fun k ↦ mobiusMk (sampleUnit k, 0)) sampleUnit_exp_injective

/-- `C(cylinder, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_continuousMap_cylinder :
    ¬ FiniteDimensional ℂ C(cylinder, ℂ) :=
  not_finiteDimensional_of_linearIndependent_nat linearIndependent_cylinderCircleCoord_pow

/-- `C(mobiusStrip, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_continuousMap_mobiusStrip :
    ¬ FiniteDimensional ℂ C(mobiusStrip, ℂ) :=
  not_finiteDimensional_of_linearIndependent_nat linearIndependent_mobiusCircleCoord_pow

end InfiniteDimensional

/-! ### Gelfand–Kolmogorov theorem for compact Hausdorff spaces -/

section GelfandKolmogorov

/-- Gelfand–Kolmogorov theorem (unital form): an isomorphism `C(X, ℂ) ≃ₐ[ℂ] C(Y, ℂ)` between
compact Hausdorff spaces induces a homeomorphism `Y ≃ₜ X`. -/
noncomputable def homeomorphOfAlgEquiv {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (e : C(X, ℂ) ≃ₐ[ℂ] C(Y, ℂ)) : Y ≃ₜ X :=
  (ContinuousMap.homeomorphOfAlgEquiv e).symm

/-- Definitional unfolding of `homeomorphOfAlgEquiv`. -/
theorem homeomorphOfAlgEquiv_def {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (e : C(X, ℂ) ≃ₐ[ℂ] C(Y, ℂ)) :
    homeomorphOfAlgEquiv e = (ContinuousMap.homeomorphOfAlgEquiv e).symm := by rfl

/-- Evaluating `f` at `homeomorphOfAlgEquiv e y` agrees with `e f y`. -/
@[simp, grind =]
theorem apply_homeomorphOfAlgEquiv {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (e : C(X, ℂ) ≃ₐ[ℂ] C(Y, ℂ))
    (f : C(X, ℂ)) (y : Y) : f (homeomorphOfAlgEquiv e y) = e f y := by
  have he : e.toRingEquiv (f - algebraMap ℂ C(X, ℂ) (e f y)) y = 0 := by
    change e (f - algebraMap ℂ C(X, ℂ) (e f y)) y = 0
    rw [map_sub, AlgEquiv.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  have hzero := (ContinuousMap.homeomorphOfRingEquiv_symm_apply_spec e.toRingEquiv y
    (f - algebraMap ℂ C(X, ℂ) (e f y))).mpr he
  change (f - algebraMap ℂ C(X, ℂ) (e f y)) (homeomorphOfAlgEquiv e y) = 0 at hzero
  simpa [Algebra.algebraMap_eq_smul_one, sub_eq_zero] using hzero

/-- Every non-unital `ℂ`-algebra equivalence between unital `ℂ`-algebras automatically preserves `1`
and hence upgrades to a unital `ℂ`-algebra equivalence. -/
def algEquivOfNonUnitalAlgEquiv {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (e : A ≃ₙₐ[ℂ] B) : A ≃ₐ[ℂ] B :=
  have h1 : e 1 = 1 := calc
    e 1 = e 1 * 1 := (mul_one _).symm
    _ = e 1 * e (e.symm 1) := by rw [e.apply_symm_apply]
    _ = e (1 * e.symm 1) := (map_mul e 1 (e.symm 1)).symm
    _ = e (e.symm 1) := by rw [one_mul]
    _ = 1 := e.apply_symm_apply 1
  { e.toRingEquiv with
    commutes' := fun z ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change e (z • 1) = z • 1
      rw [map_smul, h1] }

/-- Pointwise evaluation of `algEquivOfNonUnitalAlgEquiv e` equals `e a`. -/
@[simp, grind =]
theorem algEquivOfNonUnitalAlgEquiv_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (e : A ≃ₙₐ[ℂ] B) (a : A) : algEquivOfNonUnitalAlgEquiv e a = e a := by rfl

/-- Pointwise evaluation of `(algEquivOfNonUnitalAlgEquiv e).symm` equals `e.symm b`. -/
@[simp, grind =]
theorem algEquivOfNonUnitalAlgEquiv_symm_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (e : A ≃ₙₐ[ℂ] B) (b : B) :
    (algEquivOfNonUnitalAlgEquiv e).symm b = e.symm b := by rfl

/-- Gelfand–Kolmogorov theorem (non-unital form): an equivalence `C(X, ℂ) ≃ₙₐ[ℂ] C(Y, ℂ)` between
compact Hausdorff spaces induces a homeomorphism `Y ≃ₜ X`. -/
noncomputable def homeomorphOfNonUnitalAlgEquiv {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (e : C(X, ℂ) ≃ₙₐ[ℂ] C(Y, ℂ)) : Y ≃ₜ X :=
  (ContinuousMap.homeomorphOfRingEquiv e.toRingEquiv).symm

/-- Definitional unfolding of `homeomorphOfNonUnitalAlgEquiv`. -/
theorem homeomorphOfNonUnitalAlgEquiv_def {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (e : C(X, ℂ) ≃ₙₐ[ℂ] C(Y, ℂ)) :
    homeomorphOfNonUnitalAlgEquiv e =
      (ContinuousMap.homeomorphOfRingEquiv e.toRingEquiv).symm := by rfl

/-- Evaluating `f` at `homeomorphOfNonUnitalAlgEquiv e y` agrees with `e f y`. -/
@[simp, grind =]
theorem apply_homeomorphOfNonUnitalAlgEquiv {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (e : C(X, ℂ) ≃ₙₐ[ℂ] C(Y, ℂ)) (f : C(X, ℂ)) (y : Y) :
    f (homeomorphOfNonUnitalAlgEquiv e y) = e f y := by
  exact apply_homeomorphOfAlgEquiv (algEquivOfNonUnitalAlgEquiv e) f y

end GelfandKolmogorov

end Papers.arxiv_2512_17618
