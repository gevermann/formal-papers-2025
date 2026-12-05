module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roblêdo Mak's Miranda Sette, "Summable Orbits
   and the Minimal Caristi Potential", arXiv:2512.18153 (v2),
   https://arxiv.org/abs/2512.18153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2512_18153.OrbitSummability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Relations Between Caristi's Theorem and the Orbit-Summability Criterion

This module formalizes Section 4 of Sette, *Summable Orbits and the Minimal Caristi Potential*
(`arXiv:2512.18153v2`), establishing Caristi's Fixed Point Theorem and the full equivalence with
the Orbit-Summability Criterion and minimality of the orbit potential `orbitPotential f`, under
standard Lean axioms.

For an extended-real potential `φ : M → EReal` modeling `φ : M → (-∞, +∞]`, properness is given
by `TauCeti.IsProper φ` and genuine boundedness below by `IsBoundedBelow φ` (existence of a real
lower bound `m : ℝ`, equivalently `(⨅ x : M, φ x) ≠ ⊥` when `φ` is proper). Following
Definition 4.1 (and its displayed Eq. (3)), Caristi's condition is formulated in descent form
`φ (f x) ≤ φ x - (dist x (f x) : EReal)`, which avoids `⊤ - ⊤` ambiguities where `φ x = ⊤` and
is unconditionally equivalent to the additive inequality `φ (f x) + (dist x (f x) : EReal) ≤ φ x`
(and coincides with `(dist x (f x) : EReal) ≤ φ x - φ (f x)` on the effective domain `φ x < ⊤`).

We prove Caristi's Fixed Point Theorem on complete metric spaces (in descent, additive,
subtraction, and real-valued forms) via Ekeland's variational principle on a closed sublevel set
`{x : M | φ x ≤ φ x₀}`. We then show that whenever `orbitPotential f` is lower semicontinuous and
some point has a summable orbit, `x ↦ (orbitPotential f x : EReal)` is a Caristi potential for
`f`. Conversely, any Caristi potential `φ` for `f` satisfies the global minimality bound
`(orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y` for all `x : M`, making every point in the
effective domain `φ x < ⊤` have a summable orbit. Combining these yields Theorem 4.2: under lower
semicontinuity of `orbitPotential f` on a complete metric space, existence of a summable orbit is
equivalent to `IsCaristiMap f`, and when both hold `orbitPotential f` is a minimal Caristi
potential and `f` admits a fixed point. Finally, we provide non-contractive (`¬ LipschitzWith 1`),
separator (`separatorSet` / `separatorMap`), `⊤`-attaining, and unbounded-below sharpness
witnesses.

## Main declarations

* `Papers.arxiv_2512_18153.IsBoundedBelow`,
  `Papers.arxiv_2512_18153.isBoundedBelow_def`,
  `Papers.arxiv_2512_18153.isBoundedBelow_iff`,
  `Papers.arxiv_2512_18153.IsBoundedBelow.ne_bot`,
  `Papers.arxiv_2512_18153.isBoundedBelow_coe_real`,
  `Papers.arxiv_2512_18153.isBoundedBelow_coe_ennreal`,
  `Papers.arxiv_2512_18153.iInf_lt_top_of_isProper`,
  `Papers.arxiv_2512_18153.iInf_ne_bot_iff_isBoundedBelow`,
  `Papers.arxiv_2512_18153.iInf_ne_bot_iff_exists_real_le`: genuine real lower bound predicate for
  `EReal`-valued potentials and characterization of `⨅ x : M, φ x` under `TauCeti.IsProper φ`.
* `Papers.arxiv_2512_18153.sub_coe_dist_le_iff_add_coe_dist_le`,
  `Papers.arxiv_2512_18153.add_coe_dist_le_of_le_sub`,
  `Papers.arxiv_2512_18153.add_coe_dist_le_iff_le_sub_of_lt_top`,
  `Papers.arxiv_2512_18153.sub_coe_dist_le_iff_le_sub_of_lt_top`,
  `Papers.arxiv_2512_18153.IsCaristiPotential`,
  `Papers.arxiv_2512_18153.IsCaristiMap`: Caristi inequality forms, Caristi potentials, and
  Caristi maps (Definition 4.1 and displayed Eq. (3)).
* `Papers.arxiv_2512_18153.caristi_fixed_point`,
  `Papers.arxiv_2512_18153.IsCaristiMap.exists_isFixedPt`,
  `Papers.arxiv_2512_18153.caristi_fixed_point_add`,
  `Papers.arxiv_2512_18153.caristi_fixed_point_sub`,
  `Papers.arxiv_2512_18153.caristi_fixed_point_real`: Caristi's Fixed Point Theorem (Theorem
  4.1) in descent, map, additive, subtraction, and real-valued forms.
* `Papers.arxiv_2512_18153.coe_ereal_orbitPotential_caristi_eq`,
  `Papers.arxiv_2512_18153.coe_ereal_orbitPotential_descent_le`,
  `Papers.arxiv_2512_18153.coe_ereal_orbitPotential_descent_eq`,
  `Papers.arxiv_2512_18153.coe_dist_eq_sub_coe_ereal_orbitPotential_of_lt_top`,
  `Papers.arxiv_2512_18153.isCaristiPotential_orbitPotential`,
  `Papers.arxiv_2512_18153.isCaristiMap_of_lsc_orbitPotential_of_exists_summable_orbit`:
  orbit potential as a Caristi potential when `orbitPotential f` is lower semicontinuous and some
  orbit is summable (Proposition 4.1).
* `Papers.arxiv_2512_18153.coe_ereal_orbitPartialSum_le_sub_of_caristi`,
  `Papers.arxiv_2512_18153.orbitPotential_le_sub_iInf_of_caristi`,
  `Papers.arxiv_2512_18153.IsCaristiPotential.orbitPotential_le_sub_iInf`,
  `Papers.arxiv_2512_18153.orbitPotential_lt_top_of_caristi`,
  `Papers.arxiv_2512_18153.IsCaristiPotential.hasSummableOrbit_of_lt_top`,
  `Papers.arxiv_2512_18153.exists_orbitPotential_lt_top_of_caristi`,
  `Papers.arxiv_2512_18153.exists_summable_orbit_of_caristi`,
  `Papers.arxiv_2512_18153.IsCaristiMap.exists_hasSummableOrbit`,
  `Papers.arxiv_2512_18153.coe_ereal_orbitPotential_le_of_nonneg_caristi`: global minimality
  bound and summable-orbit extraction from any Caristi potential (Proposition 4.2).
* `Papers.arxiv_2512_18153.exists_caristi_potential_iff_exists_summable_orbit`,
  `Papers.arxiv_2512_18153.orbit_summability_iff_isCaristiMap`,
  `Papers.arxiv_2512_18153.orbit_summability_equiv_caristi`,
  `Papers.arxiv_2512_18153.exists_fixedPt_iff_exists_caristi_potential`,
  `Papers.arxiv_2512_18153.exists_fixedPt_of_summable_orbit_via_caristi`,
  `Papers.arxiv_2512_18153.fixed_point_of_lsc_orbitPotential_of_caristi`,
  `Papers.arxiv_2512_18153.exists_summable_orbit_and_fixed_point_of_caristi`: full equivalence
  between summable orbits and Caristi maps under `LowerSemicontinuous (orbitPotential f)`
  (Theorem 4.2).
* `Papers.arxiv_2512_18153.not_lipschitzWith_one_discontinuousOrbitWitness`,
  `Papers.arxiv_2512_18153.exists_noncontractive_caristi_orbitSummable_witness`,
  `Papers.arxiv_2512_18153.exists_separator_caristi_witness`,
  `Papers.arxiv_2512_18153.exists_top_attaining_caristi_witness`,
  `Papers.arxiv_2512_18153.unboundedBelowShiftWitness`,
  `Papers.arxiv_2512_18153.exists_unbounded_below_caristi_without_fixedPt`: non-contractive,
  separator, `⊤`-attaining, and unbounded-below sharpness witnesses.

## Source correspondence

From `summable_orbits.tex` (`arXiv:2512.18153v2`, Section 4):

* Definition 4.1 and its displayed Eq. (3) (`\label{eq:caristi}` refers to displayed Eq. (3)
  inside Definition 4.1 rather than Definition 4.1 itself; lines 217–225): `IsCaristiPotential`,
  `IsCaristiMap`, `sub_coe_dist_le_iff_add_coe_dist_le`,
  `add_coe_dist_le_iff_le_sub_of_lt_top`, `sub_coe_dist_le_iff_le_sub_of_lt_top`.
* Theorem 4.1 (`\label{thm:caristi}`, lines 227–229): `caristi_fixed_point`,
  `IsCaristiMap.exists_isFixedPt`, `caristi_fixed_point_add`, `caristi_fixed_point_sub`,
  `caristi_fixed_point_real`.
* Proposition 4.1 (`\label{prop:os-to-caristi}`, lines 233–245):
  `isCaristiPotential_orbitPotential`,
  `isCaristiMap_of_lsc_orbitPotential_of_exists_summable_orbit`.
* Proposition 4.2 and its displayed Eq. (4) (`\label{eq:minimal}`,
  lines 247–264): `orbitPotential_le_sub_iInf_of_caristi`, `orbitPotential_lt_top_of_caristi`,
  `exists_orbitPotential_lt_top_of_caristi`, `exists_summable_orbit_of_caristi`,
  `coe_ereal_orbitPotential_le_of_nonneg_caristi`.
* Theorem 4.2 (`\label{thm:equiv}`, lines 269–285):
  `exists_caristi_potential_iff_exists_summable_orbit`, `orbit_summability_iff_isCaristiMap`,
  `orbit_summability_equiv_caristi`, `exists_fixedPt_iff_exists_caristi_potential`,
  `exists_fixedPt_of_summable_orbit_via_caristi`.

## Formalization notes

None.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_18153

/-! ### Extended-real boundedness below, Caristi inequality forms, and Caristi maps -/

section ExtendedRealPotentials

/-- An extended-real function `φ : M → EReal` is bounded below if there exists a real constant
`m : ℝ` such that `(m : EReal) ≤ φ x` for all `x : M`. -/
def IsBoundedBelow {M : Type*} (φ : M → EReal) : Prop :=
  ∃ m : ℝ, ∀ x : M, (m : EReal) ≤ φ x

/-- Propositional unfolding of `IsBoundedBelow`. -/
theorem isBoundedBelow_def {M : Type*} (φ : M → EReal) :
    IsBoundedBelow φ = (∃ m : ℝ, ∀ x : M, (m : EReal) ≤ φ x) := by
  rfl

@[simp, grind =]
theorem isBoundedBelow_iff {M : Type*} {φ : M → EReal} :
    IsBoundedBelow φ ↔ ∃ m : ℝ, ∀ x : M, (m : EReal) ≤ φ x := by
  rfl

/-- An extended-real function bounded below by a real constant never takes the value `⊥`. -/
theorem IsBoundedBelow.ne_bot {M : Type*} {φ : M → EReal} (hbdd : IsBoundedBelow φ) (x : M) :
    φ x ≠ ⊥ := by
  obtain ⟨m, hm⟩ := hbdd
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hm x)

/-- Every real-valued function bounded below in `ℝ` coerces to an `IsBoundedBelow` function in
`EReal`. -/
theorem isBoundedBelow_coe_real {M : Type*} {φ : M → ℝ} (hbdd : BddBelow (range φ)) :
    IsBoundedBelow (fun x : M ↦ (φ x : EReal)) := by
  obtain ⟨m, hm⟩ := hbdd
  exact ⟨m, fun x ↦ EReal.coe_le_coe_iff.mpr (hm (mem_range_self x))⟩

/-- Every `ℝ≥0∞`-valued function coerces to an `IsBoundedBelow` function in `EReal` (bounded below
by `0`). -/
theorem isBoundedBelow_coe_ennreal {M : Type*} (φ : M → ℝ≥0∞) :
    IsBoundedBelow (fun x : M ↦ (φ x : EReal)) :=
  ⟨0, fun x ↦ EReal.coe_ennreal_nonneg (φ x)⟩

/-- The infimum of a proper extended-real potential `φ : M → EReal` is strictly below `⊤`. -/
theorem iInf_lt_top_of_isProper {M : Type*} {φ : M → EReal} (hproper : TauCeti.IsProper φ) :
    (⨅ x : M, φ x) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := isProper_exists_lt_top hproper
  exact (iInf_le φ x₀).trans_lt hx₀

/-- For a proper potential `φ : M → EReal`, the infimum `⨅ x : M, φ x` is different from `⊥` if
and only if `IsBoundedBelow φ`. -/
theorem iInf_ne_bot_iff_isBoundedBelow {M : Type*} {φ : M → EReal}
    (hproper : TauCeti.IsProper φ) :
    (⨅ x : M, φ x) ≠ ⊥ ↔ IsBoundedBelow φ := by
  constructor
  · intro hne
    have htop : (⨅ x : M, φ x) ≠ ⊤ := (iInf_lt_top_of_isProper hproper).ne
    refine ⟨(⨅ x : M, φ x).toReal, fun x ↦ ?_⟩
    rw [EReal.coe_toReal htop hne]
    exact iInf_le φ x
  · rintro ⟨m, hm⟩
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_iInf hm)

/-- For a proper potential `φ : M → EReal`, the infimum `⨅ x : M, φ x` is different from `⊥` if
and only if `φ` admits a uniform real lower bound `m : ℝ`. -/
theorem iInf_ne_bot_iff_exists_real_le {M : Type*} {φ : M → EReal}
    (hproper : TauCeti.IsProper φ) :
    (⨅ x : M, φ x) ≠ ⊥ ↔ ∃ m : ℝ, ∀ x : M, (m : EReal) ≤ φ x :=
  iInf_ne_bot_iff_isBoundedBelow hproper

/-- Unconditional equivalence between the descent-form Caristi inequality
`φ (f x) ≤ φ x - (dist x (f x) : EReal)` and the additive inequality
`φ (f x) + (dist x (f x) : EReal) ≤ φ x`. -/
theorem sub_coe_dist_le_iff_add_coe_dist_le {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} {x : M} :
    φ (f x) ≤ φ x - (dist x (f x) : EReal) ↔ φ (f x) + (dist x (f x) : EReal) ≤ φ x := by
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]

/-- The subtraction Caristi inequality `(dist x (f x) : EReal) ≤ φ x - φ (f x)` implies the
`⊤ - ⊤`-safe additive Caristi inequality `φ (f x) + (dist x (f x) : EReal) ≤ φ x`. -/
theorem add_coe_dist_le_of_le_sub {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    {x : M} (hsub : (dist x (f x) : EReal) ≤ φ x - φ (f x)) :
    φ (f x) + (dist x (f x) : EReal) ≤ φ x := by
  rw [add_comm]
  exact EReal.add_le_of_le_sub hsub

/-- When `φ (f x) ≠ ⊥` and `φ x < ⊤`, the additive Caristi inequality
`φ (f x) + (dist x (f x) : EReal) ≤ φ x` is equivalent to the subtraction inequality
`(dist x (f x) : EReal) ≤ φ x - φ (f x)`. -/
theorem add_coe_dist_le_iff_le_sub_of_lt_top {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} {x : M} (hfx_bot : φ (f x) ≠ ⊥) (hx_top : φ x < ⊤) :
    φ (f x) + (dist x (f x) : EReal) ≤ φ x ↔
      (dist x (f x) : EReal) ≤ φ x - φ (f x) := by
  rw [add_comm, EReal.le_sub_iff_add_le (.inl hfx_bot) (.inr hx_top.ne)]

/-- On the effective domain `φ x < ⊤` (with `φ (f x) ≠ ⊥`), the descent Caristi inequality
`φ (f x) ≤ φ x - (dist x (f x) : EReal)` coincides with `(dist x (f x) : EReal) ≤ φ x - φ (f x)`. -/
theorem sub_coe_dist_le_iff_le_sub_of_lt_top {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} {x : M} (hfx_bot : φ (f x) ≠ ⊥) (hx_top : φ x < ⊤) :
    φ (f x) ≤ φ x - (dist x (f x) : EReal) ↔
      (dist x (f x) : EReal) ≤ φ x - φ (f x) :=
  sub_coe_dist_le_iff_add_coe_dist_le.trans (add_coe_dist_le_iff_le_sub_of_lt_top hfx_bot hx_top)

/-- A potential `φ : M → EReal` is a Caristi potential for `f : M → M` if `φ` is proper, bounded
below, and lower semicontinuous, and satisfies the descent inequality
`φ (f x) ≤ φ x - (dist x (f x) : EReal)` for every `x : M`. -/
def IsCaristiPotential {M : Type*} [MetricSpace M] (f : M → M) (φ : M → EReal) : Prop :=
  TauCeti.IsProper φ ∧ IsBoundedBelow φ ∧ LowerSemicontinuous φ ∧
    ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)

/-- Propositional unfolding of `IsCaristiPotential`. -/
theorem isCaristiPotential_def {M : Type*} [MetricSpace M] (f : M → M) (φ : M → EReal) :
    IsCaristiPotential f φ =
      (TauCeti.IsProper φ ∧ IsBoundedBelow φ ∧ LowerSemicontinuous φ ∧
        ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) := by
  rfl

@[simp, grind =]
theorem isCaristiPotential_iff {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal} :
    IsCaristiPotential f φ ↔
      (TauCeti.IsProper φ ∧ IsBoundedBelow φ ∧ LowerSemicontinuous φ ∧
        ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) := by
  rfl

/-- A Caristi potential is proper. -/
theorem IsCaristiPotential.isProper {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    (hφ : IsCaristiPotential f φ) : TauCeti.IsProper φ :=
  hφ.1

/-- A Caristi potential is bounded below by a real constant. -/
theorem IsCaristiPotential.isBoundedBelow {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    (hφ : IsCaristiPotential f φ) : IsBoundedBelow φ :=
  hφ.2.1

/-- A Caristi potential is lower semicontinuous. -/
theorem IsCaristiPotential.lowerSemicontinuous {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hφ : IsCaristiPotential f φ) : LowerSemicontinuous φ :=
  hφ.2.2.1

/-- A Caristi potential satisfies the descent inequality everywhere. -/
theorem IsCaristiPotential.descent_le {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    (hφ : IsCaristiPotential f φ) (x : M) : φ (f x) ≤ φ x - (dist x (f x) : EReal) :=
  hφ.2.2.2 x

/-- A Caristi potential satisfies the additive Caristi inequality everywhere. -/
theorem IsCaristiPotential.add_le {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    (hφ : IsCaristiPotential f φ) (x : M) : φ (f x) + (dist x (f x) : EReal) ≤ φ x :=
  sub_coe_dist_le_iff_add_coe_dist_le.mp (hφ.descent_le x)

/-- A map `f : M → M` is a Caristi map if there exists a Caristi potential `φ : M → EReal` for
`f`. -/
def IsCaristiMap {M : Type*} [MetricSpace M] (f : M → M) : Prop :=
  ∃ φ : M → EReal, IsCaristiPotential f φ

/-- Propositional unfolding of `IsCaristiMap`. -/
theorem isCaristiMap_def {M : Type*} [MetricSpace M] (f : M → M) :
    IsCaristiMap f = ∃ φ : M → EReal, IsCaristiPotential f φ := by
  rfl

@[simp, grind =]
theorem isCaristiMap_iff {M : Type*} [MetricSpace M] {f : M → M} :
    IsCaristiMap f ↔ ∃ φ : M → EReal, IsCaristiPotential f φ := by
  rfl

end ExtendedRealPotentials

/-! ### Caristi's Fixed Point Theorem via Ekeland's variational principle -/

section CaristiTheorem

private lemma lowerSemicontinuous_toReal_comp_of_ne_bot_of_ne_top {X : Type*}
    [TopologicalSpace X] {ψ : X → EReal} (hlsc : LowerSemicontinuous ψ)
    (hbot : ∀ x : X, ψ x ≠ ⊥) (htop : ∀ x : X, ψ x ≠ ⊤) :
    LowerSemicontinuous (fun x : X ↦ (ψ x).toReal) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  have hpre : (fun x : X ↦ (ψ x).toReal) ⁻¹' Ioi r = ψ ⁻¹' Ioi (r : EReal) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (htop x) (hbot x)]
  rw [hpre]
  exact hlsc.isOpen_preimage (r : EReal)

/-- Caristi's Fixed Point Theorem (additive extended-real formulation): on a complete metric
space `M`, if `φ : M → EReal` is proper, bounded below (`IsBoundedBelow φ`), and lower
semicontinuous, and `φ (f x) + (dist x (f x) : EReal) ≤ φ x` holds for all `x : M`, then `f`
admits a fixed point. -/
theorem caristi_fixed_point_add {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → M}
    {φ : M → EReal} (hproper : TauCeti.IsProper φ) (hbdd : IsBoundedBelow φ)
    (hlsc : LowerSemicontinuous φ)
    (hcaristi : ∀ x : M, φ (f x) + (dist x (f x) : EReal) ≤ φ x) :
    ∃ p : M, IsFixedPt f p := by
  obtain ⟨x₀, hx₀_top⟩ := isProper_exists_lt_top hproper
  obtain ⟨m, hm⟩ := hbdd
  let D : Set M := {x : M | φ x ≤ φ x₀}
  have hD_closed : IsClosed D := hlsc.isClosed_preimage (φ x₀)
  have _ : CompleteSpace D := hD_closed.completeSpace_coe
  have hx₀D : x₀ ∈ D := le_refl (φ x₀)
  have htopD : ∀ u : D, φ u.1 ≠ ⊤ := fun u ↦ (u.2.trans_lt hx₀_top).ne
  have hbotD : ∀ u : D, φ u.1 ≠ ⊥ := fun u ↦ hproper.ne_bot u.1
  let ψ : D → ℝ := fun u ↦ (φ u.1).toReal
  have hlsc_ψ : LowerSemicontinuous ψ :=
    lowerSemicontinuous_toReal_comp_of_ne_bot_of_ne_top
      (hlsc.comp continuous_subtype_val) hbotD htopD
  have hbdd_ψ : BddBelow (range ψ) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hmu : (m : EReal) ≤ (ψ u : EReal) := by
      simpa only [ψ, EReal.coe_toReal (htopD u) (hbotD u)] using hm u.1
    exact EReal.coe_le_coe_iff.mp hmu
  obtain ⟨y, _, hy_min⟩ :=
    hlsc_ψ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd_ψ one_pos ⟨x₀, hx₀D⟩
  have hfy_le_y : φ (f y.1) ≤ φ y.1 := by
    have h0 : (0 : EReal) ≤ (dist y.1 (f y.1) : EReal) := EReal.coe_nonneg.mpr dist_nonneg
    exact (le_add_of_nonneg_right h0).trans (hcaristi y.1)
  have hfyD : f y.1 ∈ D := hfy_le_y.trans y.2
  refine ⟨y.1, ?_⟩
  by_contra hne
  have hsub_ne : (⟨f y.1, hfyD⟩ : D) ≠ y := fun heq ↦ hne (congrArg Subtype.val heq)
  have hstrict : ψ y < ψ ⟨f y.1, hfyD⟩ + 1 * dist (⟨f y.1, hfyD⟩ : D) y :=
    hy_min ⟨f y.1, hfyD⟩ hsub_ne
  have hcar_real : ψ ⟨f y.1, hfyD⟩ + dist y.1 (f y.1) ≤ ψ y := by
    have hcar_ereal :
        ((ψ ⟨f y.1, hfyD⟩ + dist y.1 (f y.1) : ℝ) : EReal) ≤ (ψ y : EReal) := by
      rw [EReal.coe_add]
      simpa only [ψ, EReal.coe_toReal (htopD ⟨f y.1, hfyD⟩) (hbotD ⟨f y.1, hfyD⟩),
        EReal.coe_toReal (htopD y) (hbotD y)] using hcaristi y.1
    exact EReal.coe_le_coe_iff.mp hcar_ereal
  have hdist_eq : dist (⟨f y.1, hfyD⟩ : D) y = dist y.1 (f y.1) := by
    rw [Subtype.dist_eq, dist_comm]
  linarith

/-- Caristi's Fixed Point Theorem (descent extended-real formulation): on a complete metric space
`M`, if `φ : M → EReal` is proper, bounded below (`IsBoundedBelow φ`), and lower semicontinuous,
and `φ (f x) ≤ φ x - (dist x (f x) : EReal)` holds for all `x : M`, then `f` admits a fixed
point. -/
theorem caristi_fixed_point {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → M}
    {φ : M → EReal} (hproper : TauCeti.IsProper φ) (hbdd : IsBoundedBelow φ)
    (hlsc : LowerSemicontinuous φ)
    (hcaristi : ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) :
    ∃ p : M, IsFixedPt f p :=
  caristi_fixed_point_add hproper hbdd hlsc
    fun x ↦ sub_coe_dist_le_iff_add_coe_dist_le.mp (hcaristi x)

/-- Every map admitting a Caristi potential on a complete metric space has a fixed point. -/
theorem IsCaristiPotential.exists_isFixedPt {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → M} {φ : M → EReal} (hφ : IsCaristiPotential f φ) :
    ∃ p : M, IsFixedPt f p :=
  caristi_fixed_point hφ.isProper hφ.isBoundedBelow hφ.lowerSemicontinuous hφ.descent_le

/-- Every Caristi map on a complete metric space has a fixed point. -/
theorem IsCaristiMap.exists_isFixedPt {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → M}
    (hf : IsCaristiMap f) : ∃ p : M, IsFixedPt f p := by
  obtain ⟨φ, hφ⟩ := hf
  exact hφ.exists_isFixedPt

/-- Caristi's Fixed Point Theorem (subtraction extended-real formulation): on a complete metric
space `M`, if `φ : M → EReal` is proper, bounded below (`IsBoundedBelow φ`), and lower
semicontinuous, and `(dist x (f x) : EReal) ≤ φ x - φ (f x)` holds for all `x : M`, then `f`
admits a fixed point. -/
theorem caristi_fixed_point_sub {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → M}
    {φ : M → EReal} (hproper : TauCeti.IsProper φ) (hbdd : IsBoundedBelow φ)
    (hlsc : LowerSemicontinuous φ)
    (hcaristi : ∀ x : M, (dist x (f x) : EReal) ≤ φ x - φ (f x)) :
    ∃ p : M, IsFixedPt f p :=
  caristi_fixed_point_add hproper hbdd hlsc fun x ↦ add_coe_dist_le_of_le_sub (hcaristi x)

/-- Caristi's Fixed Point Theorem for real-valued potentials: on a nonempty complete metric
space `M`, if `φ : M → ℝ` is bounded below and lower semicontinuous and satisfies
`dist x (f x) ≤ φ x - φ (f x)` for all `x : M`, then `f` admits a fixed point. -/
theorem caristi_fixed_point_real {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {f : M → M} {φ : M → ℝ} (hbdd : BddBelow (range φ)) (hlsc : LowerSemicontinuous φ)
    (hcaristi : ∀ x : M, dist x (f x) ≤ φ x - φ (f x)) :
    ∃ p : M, IsFixedPt f p := by
  have hlsc' : LowerSemicontinuous (fun x : M ↦ (φ x : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc EReal.coe_strictMono.monotone
  refine caristi_fixed_point_add (TauCeti.isProper_coe φ) (isBoundedBelow_coe_real hbdd) hlsc'
    fun x ↦ ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hcaristi x]

end CaristiTheorem

/-! ### Orbit potential as a Caristi potential -/

section OrbitPotentialAsCaristi

private lemma coe_ereal_edist_eq_coe_dist {M : Type*} [MetricSpace M] (x y : M) :
    (edist x y : EReal) = (dist x y : EReal) := by
  rw [edist_dist, EReal.coe_ennreal_ofReal, max_eq_left dist_nonneg]

/-- The `EReal`-coerced orbit potential satisfies Caristi's additive inequality with equality at
every point: `(orbitPotential f (f x) : EReal) + (dist x (f x) : EReal) = orbitPotential f x`. -/
theorem coe_ereal_orbitPotential_caristi_eq {M : Type*} [MetricSpace M] (f : M → M) (x : M) :
    (orbitPotential f (f x) : EReal) + (dist x (f x) : EReal) = (orbitPotential f x : EReal) := by
  have hshift := congrArg (fun t : ℝ≥0∞ ↦ (t : EReal)) (orbitPotential_eq_edist_add_apply f x)
  rw [EReal.coe_ennreal_add, coe_ereal_edist_eq_coe_dist, add_comm] at hshift
  exact hshift.symm

/-- The `EReal`-coerced orbit potential satisfies the descent Caristi inequality everywhere on
`M`. -/
theorem coe_ereal_orbitPotential_descent_le {M : Type*} [MetricSpace M] (f : M → M) (x : M) :
    (orbitPotential f (f x) : EReal) ≤ (orbitPotential f x : EReal) - (dist x (f x) : EReal) :=
  (sub_coe_dist_le_iff_add_coe_dist_le (φ := fun y ↦ (orbitPotential f y : EReal))).mpr
    (coe_ereal_orbitPotential_caristi_eq f x).le

/-- The `EReal`-coerced orbit potential satisfies the descent Caristi equation everywhere on
`M`. -/
theorem coe_ereal_orbitPotential_descent_eq {M : Type*} [MetricSpace M] (f : M → M) (x : M) :
    (orbitPotential f (f x) : EReal) = (orbitPotential f x : EReal) - (dist x (f x) : EReal) := by
  have heq := coe_ereal_orbitPotential_caristi_eq f x
  refine le_antisymm (coe_ereal_orbitPotential_descent_le f x) ?_
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr heq.ge

/-- On the effective domain `orbitPotential f x < ⊤`, the one-step distance coerces to the
literal `EReal` difference `(orbitPotential f x : EReal) - (orbitPotential f (f x) : EReal)`. -/
theorem coe_dist_eq_sub_coe_ereal_orbitPotential_of_lt_top {M : Type*} [MetricSpace M]
    {f : M → M} {x : M} (hx : orbitPotential f x < ⊤) :
    (dist x (f x) : EReal) =
      (orbitPotential f x : EReal) - (orbitPotential f (f x) : EReal) := by
  have hx_ereal : (orbitPotential f x : EReal) < ⊤ :=
    EReal.coe_ennreal_top ▸ EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hx
  have hfx_lt : orbitPotential f (f x) < ⊤ := by
    have hle : orbitPotential f (f x) ≤ orbitPotential f x := by
      nth_rw 2 [orbitPotential_eq_edist_add_apply]
      exact le_add_self
    exact hle.trans_lt hx
  have hfx_ereal : (orbitPotential f (f x) : EReal) < ⊤ :=
    EReal.coe_ennreal_top ▸ EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hfx_lt
  have hbot : (orbitPotential f (f x) : EReal) ≠ ⊥ :=
    EReal.coe_ennreal_ne_bot (orbitPotential f (f x))
  have heq := coe_ereal_orbitPotential_caristi_eq f x
  refine le_antisymm ?_ ?_
  · rw [add_comm] at heq
    exact (EReal.le_sub_iff_add_le (.inl hbot) (.inr hx_ereal.ne)).mpr heq.le
  · rw [add_comm] at heq
    exact (EReal.sub_le_iff_le_add (.inl hbot) (.inl hfx_ereal.ne)).mpr heq.ge

/-- Summable orbit implies Caristi: on any metric space `M`, if `orbitPotential f` is lower
semicontinuous and some point has a summable orbit, then `x ↦ (orbitPotential f x : EReal)` is a
Caristi potential for `f`. -/
theorem isCaristiPotential_orbitPotential {M : Type*} [MetricSpace M] {f : M → M}
    (hlsc : LowerSemicontinuous (orbitPotential f))
    (horbit : ∃ x : M, HasSummableOrbit f x) :
    IsCaristiPotential f (fun x ↦ (orbitPotential f x : EReal)) :=
  ⟨isProper_coe_ereal_orbitPotential_iff.mpr (by simpa only [hasSummableOrbit_iff] using horbit),
    isBoundedBelow_coe_ennreal (orbitPotential f),
    lowerSemicontinuous_coe_ereal_orbitPotential_of_lsc hlsc,
    coe_ereal_orbitPotential_descent_le f⟩

/-- On any metric space `M`, if `orbitPotential f` is lower semicontinuous and some point has a
summable orbit, then `f` is a Caristi map. -/
theorem isCaristiMap_of_lsc_orbitPotential_of_exists_summable_orbit {M : Type*} [MetricSpace M]
    {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f))
    (horbit : ∃ x : M, HasSummableOrbit f x) :
    IsCaristiMap f :=
  ⟨fun x ↦ (orbitPotential f x : EReal), isCaristiPotential_orbitPotential hlsc horbit⟩

end OrbitPotentialAsCaristi

/-! ### Telescoping majorization and minimality of the orbit potential -/

section MinimalityAndSummableOrbits

private lemma iterate_lt_top_of_caristi {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    (hcaristi : ∀ y : M, φ (f y) + (dist y (f y) : EReal) ≤ φ y) {x : M} (hx : φ x < ⊤) :
    ∀ n : ℕ, φ (f^[n] x) < ⊤
  | 0 => by simpa using hx
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      have h0 : (0 : EReal) ≤ (dist (f^[n] x) (f (f^[n] x)) : EReal) :=
        EReal.coe_nonneg.mpr dist_nonneg
      exact ((le_add_of_nonneg_right h0).trans (hcaristi (f^[n] x))).trans_lt
        (iterate_lt_top_of_caristi hcaristi hx n)

/-- Finite telescoping bound for a Caristi potential: if `φ : M → EReal` never takes `⊥`,
satisfies `φ (f y) ≤ φ y - (dist y (f y) : EReal)` everywhere, and `φ x < ⊤`, then every forward
iterate remains strictly below `⊤` and the `N`-step partial orbit displacement satisfies
`(orbitPartialSum f N x : EReal) ≤ φ x - φ (f^[N + 1] x)`. -/
theorem coe_ereal_orbitPartialSum_le_sub_of_caristi {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hbot : ∀ y : M, φ y ≠ ⊥)
    (hcaristi : ∀ y : M, φ (f y) ≤ φ y - (dist y (f y) : EReal)) {x : M} (hx : φ x < ⊤)
    (N : ℕ) :
    φ (f^[N + 1] x) < ⊤ ∧ (orbitPartialSum f N x : EReal) ≤ φ x - φ (f^[N + 1] x) := by
  have hadd : ∀ y : M, φ (f y) + (dist y (f y) : EReal) ≤ φ y :=
    fun y ↦ sub_coe_dist_le_iff_add_coe_dist_le.mp (hcaristi y)
  have hiter_top : ∀ k : ℕ, φ (f^[k] x) < ⊤ := iterate_lt_top_of_caristi hadd hx
  refine ⟨hiter_top (N + 1), ?_⟩
  induction N with
  | zero =>
      rw [orbitPartialSum_zero, coe_ereal_edist_eq_coe_dist, Function.iterate_one]
      exact (add_coe_dist_le_iff_le_sub_of_lt_top (hbot (f x)) hx).mp (hadd x)
  | succ n ih =>
      rw [orbitPartialSum_succ, EReal.coe_ennreal_add, coe_ereal_edist_eq_coe_dist]
      have hstep :
          φ (f^[n + 2] x) + (dist (f^[n + 1] x) (f^[n + 2] x) : EReal) ≤ φ (f^[n + 1] x) := by
        simpa only [Function.iterate_succ_apply'] using hadd (f^[n + 1] x)
      have h_add :
          (orbitPartialSum f n x : EReal) + (dist (f^[n + 1] x) (f^[n + 2] x) : EReal) +
              φ (f^[n + 2] x) ≤ φ x := by
        calc
          (orbitPartialSum f n x : EReal) + (dist (f^[n + 1] x) (f^[n + 2] x) : EReal) +
              φ (f^[n + 2] x)
            = (orbitPartialSum f n x : EReal) +
                (φ (f^[n + 2] x) + (dist (f^[n + 1] x) (f^[n + 2] x) : EReal)) := by ac_rfl
          _ ≤ (orbitPartialSum f n x : EReal) + φ (f^[n + 1] x) := add_le_add le_rfl hstep
          _ ≤ φ x := EReal.add_le_of_le_sub ih
      exact (EReal.le_sub_iff_add_le (.inl (hbot (f^[n + 2] x))) (.inr hx.ne)).mpr h_add

/-- Global minimality bound: if `φ : M → EReal` is proper (`TauCeti.IsProper φ`), bounded below
(`IsBoundedBelow φ`), and satisfies `φ (f y) ≤ φ y - (dist y (f y) : EReal)` everywhere, then
for every `x : M` (whether `φ x < ⊤` or `φ x = ⊤`), the orbit potential satisfies
`(orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y`. -/
theorem orbitPotential_le_sub_iInf_of_caristi {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hproper : TauCeti.IsProper φ) (hbdd : IsBoundedBelow φ)
    (hcaristi : ∀ y : M, φ (f y) ≤ φ y - (dist y (f y) : EReal)) (x : M) :
    (orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y := by
  rcases eq_top_or_lt_top (φ x) with hx_top | hx_lt
  · have hinf_top : (⨅ y : M, φ y) ≠ ⊤ := (iInf_lt_top_of_isProper hproper).ne
    have hinf_bot : (⨅ y : M, φ y) ≠ ⊥ := (iInf_ne_bot_iff_isBoundedBelow hproper).mpr hbdd
    rw [hx_top, ← EReal.coe_toReal hinf_top hinf_bot, EReal.top_sub_coe]
    exact le_top
  · have hbot : ∀ y : M, φ y ≠ ⊥ := hbdd.ne_bot
    have hbound : ∀ N : ℕ, (orbitPartialSum f N x : EReal) ≤ φ x - ⨅ y : M, φ y := fun N ↦ by
      have hN := (coe_ereal_orbitPartialSum_le_sub_of_caristi hbot hcaristi hx_lt N).2
      exact hN.trans (EReal.sub_le_sub le_rfl (iInf_le φ (f^[N + 1] x)))
    have htend :
        Tendsto (fun N : ℕ ↦ (orbitPartialSum f N x : EReal)) atTop
          (𝓝 (orbitPotential f x : EReal)) :=
      EReal.tendsto_coe_ennreal.mpr (tendsto_orbitPartialSum_orbitPotential f x)
    exact le_of_tendsto' htend hbound

/-- Every Caristi potential `φ` for `f` dominates the orbit potential everywhere via
`(orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y`. -/
theorem IsCaristiPotential.orbitPotential_le_sub_iInf {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hφ : IsCaristiPotential f φ) (x : M) :
    (orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y :=
  orbitPotential_le_sub_iInf_of_caristi hφ.isProper hφ.isBoundedBelow hφ.descent_le x

/-- Under `IsBoundedBelow φ` and Caristi's descent inequality
`φ (f y) ≤ φ y - (dist y (f y) : EReal)`, every point `x : M` in the effective domain `φ x < ⊤`
has finite orbit potential `orbitPotential f x < ⊤`. -/
theorem orbitPotential_lt_top_of_caristi {M : Type*} [MetricSpace M] {f : M → M} {φ : M → EReal}
    (hbdd : IsBoundedBelow φ) (hcaristi : ∀ y : M, φ (f y) ≤ φ y - (dist y (f y) : EReal))
    {x : M} (hx : φ x < ⊤) :
    orbitPotential f x < ⊤ := by
  have hproper : TauCeti.IsProper φ := isProper_iff_lt_top.mpr ⟨hbdd.ne_bot, ⟨x, hx⟩⟩
  have hinf_bot : (⨅ y : M, φ y) ≠ ⊥ :=
    (iInf_ne_bot_iff_isBoundedBelow hproper).mpr hbdd
  have hsub_top : φ x - (⨅ y : M, φ y) < ⊤ := by
    rw [sub_eq_add_neg]
    exact EReal.add_lt_top hx.ne (EReal.neg_eq_top_iff.not.mpr hinf_bot)
  have hle : (orbitPotential f x : EReal) < (⊤ : ℝ≥0∞) := by
    rw [EReal.coe_ennreal_top]
    exact (orbitPotential_le_sub_iInf_of_caristi hproper hbdd hcaristi x).trans_lt hsub_top
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp hle

/-- Every point in the effective domain `φ x < ⊤` of a Caristi potential `φ` has a summable
forward orbit. -/
theorem IsCaristiPotential.hasSummableOrbit_of_lt_top {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hφ : IsCaristiPotential f φ) {x : M} (hx : φ x < ⊤) :
    HasSummableOrbit f x :=
  hasSummableOrbit_iff.mpr (orbitPotential_lt_top_of_caristi hφ.isBoundedBelow hφ.descent_le hx)

/-- Every proper, bounded-below potential `φ : M → EReal` satisfying Caristi's descent inequality
on any metric space `M` yields at least one point `x : M` with `orbitPotential f x < ⊤`, without
requiring lower semicontinuity of `φ` or completeness of `M`. -/
theorem exists_orbitPotential_lt_top_of_caristi {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hproper : TauCeti.IsProper φ) (hbdd : IsBoundedBelow φ)
    (hcaristi : ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) :
    ∃ x : M, orbitPotential f x < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := isProper_exists_lt_top hproper
  exact ⟨x₀, orbitPotential_lt_top_of_caristi hbdd hcaristi hx₀⟩

/-- Every proper, bounded-below potential `φ : M → EReal` satisfying Caristi's descent inequality
yields a point `x : M` with a summable forward orbit (`HasSummableOrbit f x`). -/
theorem exists_summable_orbit_of_caristi {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hproper : TauCeti.IsProper φ) (hbdd : IsBoundedBelow φ)
    (hcaristi : ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) :
    ∃ x : M, HasSummableOrbit f x := by
  simpa only [hasSummableOrbit_iff] using
    exists_orbitPotential_lt_top_of_caristi hproper hbdd hcaristi

/-- Every Caristi map admits a point with a summable forward orbit. -/
theorem IsCaristiMap.exists_hasSummableOrbit {M : Type*} [MetricSpace M] {f : M → M}
    (hf : IsCaristiMap f) : ∃ x : M, HasSummableOrbit f x := by
  obtain ⟨φ, hφ⟩ := hf
  exact exists_summable_orbit_of_caristi hφ.isProper hφ.isBoundedBelow hφ.descent_le

/-- Pointwise minimality among nonnegative potentials: for every nonnegative extended-real
potential `φ : M → EReal` satisfying `0 ≤ φ y` and `φ (f y) ≤ φ y - (dist y (f y) : EReal)` for
all `y : M`, the orbit potential satisfies `(orbitPotential f x : EReal) ≤ φ x` for all `x : M`. -/
theorem coe_ereal_orbitPotential_le_of_nonneg_caristi {M : Type*} [MetricSpace M] {f : M → M}
    {φ : M → EReal} (hnonneg : ∀ y : M, 0 ≤ φ y)
    (hcaristi : ∀ y : M, φ (f y) ≤ φ y - (dist y (f y) : EReal)) (x : M) :
    (orbitPotential f x : EReal) ≤ φ x := by
  rcases eq_top_or_lt_top (φ x) with hx_top | hx_lt
  · rw [hx_top]
    exact le_top
  · have hbdd : IsBoundedBelow φ := ⟨0, fun y ↦ by simpa using hnonneg y⟩
    have hproper : TauCeti.IsProper φ := isProper_iff_lt_top.mpr ⟨hbdd.ne_bot, ⟨x, hx_lt⟩⟩
    have hinf_nonneg : (0 : EReal) ≤ ⨅ y : M, φ y := le_iInf hnonneg
    have hneg_nonpos : -(⨅ y : M, φ y) ≤ 0 := EReal.neg_le_zero.mpr hinf_nonneg
    calc
      (orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y :=
        orbitPotential_le_sub_iInf_of_caristi hproper hbdd hcaristi x
      _ = φ x + -(⨅ y : M, φ y) := sub_eq_add_neg _ _
      _ ≤ φ x + 0 := add_le_add le_rfl hneg_nonpos
      _ = φ x := add_zero _

end MinimalityAndSummableOrbits

/-! ### Equivalence between Caristi maps and summable orbits -/

section EquivalenceTheorem

/-- Equivalence between existence of a Caristi potential and existence of a summable orbit under
lower semicontinuity of `orbitPotential f`. -/
theorem exists_caristi_potential_iff_exists_summable_orbit {M : Type*} [MetricSpace M]
    {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ φ : M → EReal, TauCeti.IsProper φ ∧ IsBoundedBelow φ ∧
        LowerSemicontinuous φ ∧ ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) ↔
      ∃ x : M, HasSummableOrbit f x := by
  constructor
  · rintro ⟨φ, hproper, hbdd, _, hcaristi⟩
    exact exists_summable_orbit_of_caristi hproper hbdd hcaristi
  · intro horbit
    exact ⟨fun x : M ↦ (orbitPotential f x : EReal),
      isCaristiPotential_orbitPotential hlsc horbit⟩

/-- Equivalence between existence of a summable orbit and `IsCaristiMap f` under lower
semicontinuity of `orbitPotential f`. -/
theorem orbit_summability_iff_isCaristiMap {M : Type*} [MetricSpace M] {f : M → M}
    (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ x : M, HasSummableOrbit f x) ↔ IsCaristiMap f :=
  ⟨isCaristiMap_of_lsc_orbitPotential_of_exists_summable_orbit hlsc,
    fun hf ↦ hf.exists_hasSummableOrbit⟩

/-- Complete characterization on a complete metric space: when `orbitPotential f` is lower
semicontinuity, existence of a summable orbit is equivalent to `IsCaristiMap f`, and when both
hold, `x ↦ (orbitPotential f x : EReal)` is a Caristi potential for `f`, is minimal among all
Caristi potentials in the sense of `orbitPotential f x ≤ φ x - ⨅ y, φ y`, and `f` admits a fixed
point. -/
theorem orbit_summability_equiv_caristi {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) :
    ((∃ x : M, HasSummableOrbit f x) ↔ IsCaristiMap f) ∧
      ((∃ x : M, HasSummableOrbit f x) →
        IsCaristiPotential f (fun x ↦ (orbitPotential f x : EReal)) ∧
          (∀ φ : M → EReal, IsCaristiPotential f φ →
            ∀ x : M, (orbitPotential f x : EReal) ≤ φ x - ⨅ y : M, φ y) ∧
          ∃ p : M, IsFixedPt f p) := by
  refine ⟨orbit_summability_iff_isCaristiMap hlsc, fun horbit ↦ ?_⟩
  refine ⟨isCaristiPotential_orbitPotential hlsc horbit,
    fun φ hφ x ↦ hφ.orbitPotential_le_sub_iInf x,
    (orbit_summability_fixed_point hlsc).mpr horbit⟩

/-- Fixed-point characterization via Caristi potentials: on a complete metric space `M` with
`orbitPotential f` lower semicontinuous, `f` admits a fixed point if and only if there exists a
Caristi potential for `f`. -/
theorem exists_fixedPt_iff_exists_caristi_potential {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ p : M, IsFixedPt f p) ↔ ∃ φ : M → EReal, IsCaristiPotential f φ :=
  (orbit_summability_fixed_point hlsc).trans (orbit_summability_iff_isCaristiMap hlsc)

/-- Direct derivation of the Orbit-Summability Fixed Point Criterion from Caristi's Fixed Point
Theorem (`caristi_fixed_point`) applied to the minimal Caristi potential
`y ↦ (orbitPotential f y : EReal)`. -/
theorem exists_fixedPt_of_summable_orbit_via_caristi {M : Type*} [MetricSpace M]
    [CompleteSpace M] {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f))
    (hx : ∃ x : M, HasSummableOrbit f x) :
    ∃ p : M, IsFixedPt f p :=
  (isCaristiPotential_orbitPotential hlsc hx).exists_isFixedPt

/-- Fixed-point conclusion from Caristi's proper, bounded-below, and descent hypotheses via the
Orbit-Summability Criterion when `orbitPotential f` is lower semicontinuous (without requiring
lower semicontinuity of `φ`). -/
theorem fixed_point_of_lsc_orbitPotential_of_caristi {M : Type*} [MetricSpace M]
    [CompleteSpace M] {f : M → M} {φ : M → EReal}
    (hlsc : LowerSemicontinuous (orbitPotential f)) (hproper : TauCeti.IsProper φ)
    (hbdd : IsBoundedBelow φ) (hcaristi : ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal)) :
    ∃ p : M, IsFixedPt f p :=
  (orbit_summability_fixed_point hlsc).mpr (exists_summable_orbit_of_caristi hproper hbdd hcaristi)

/-- On a complete metric space, a proper bounded-below potential satisfying Caristi's descent
inequality together with lower semicontinuity of `orbitPotential f` implies both the existence of a
summable forward orbit and the existence of a fixed point (without requiring lower semicontinuity
of `φ`). -/
theorem exists_summable_orbit_and_fixed_point_of_caristi {M : Type*} [MetricSpace M]
    [CompleteSpace M] {f : M → M} {φ : M → EReal} (hproper : TauCeti.IsProper φ)
    (hbdd : IsBoundedBelow φ) (hcaristi : ∀ x : M, φ (f x) ≤ φ x - (dist x (f x) : EReal))
    (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ x : M, HasSummableOrbit f x) ∧ (∃ p : M, IsFixedPt f p) := by
  have horbit : ∃ x : M, HasSummableOrbit f x :=
    exists_summable_orbit_of_caristi hproper hbdd hcaristi
  exact ⟨horbit, (orbit_summability_fixed_point hlsc).mpr horbit⟩

end EquivalenceTheorem

/-! ### Non-contractive, separator, `⊤`-attaining, and sharpness witnesses -/

section WitnessesAndSharpness

/-- `discontinuousOrbitWitness` is not `1`-Lipschitz (and in particular not a contraction). -/
theorem not_lipschitzWith_one_discontinuousOrbitWitness :
    ¬ LipschitzWith 1 discontinuousOrbitWitness := by
  intro hlip
  exact not_continuous_discontinuousOrbitWitness hlip.continuous

/-- Joint intended-domain witness on the complete space `ℝ`: `discontinuousOrbitWitness` paired
with its orbit potential `x ↦ (orbitPotential discontinuousOrbitWitness x : EReal)` is neither
continuous nor `1`-Lipschitz, yet has lower semicontinuous `orbitPotential`, satisfies
`IsCaristiPotential`, has a summable orbit, and admits a fixed point. -/
theorem exists_noncontractive_caristi_orbitSummable_witness :
    ∃ (f : ℝ → ℝ) (φ : ℝ → EReal),
      ¬ Continuous f ∧ ¬ LipschitzWith 1 f ∧
      LowerSemicontinuous (orbitPotential f) ∧
      IsCaristiPotential f φ ∧
      (∃ x : ℝ, HasSummableOrbit f x) ∧ ∃ p : ℝ, IsFixedPt f p :=
  have hlsc : LowerSemicontinuous (orbitPotential discontinuousOrbitWitness) :=
    lowerSemicontinuous_orbitPotential lowerSemicontinuous_orbitGap_discontinuousOrbitWitness
  have horbit : ∃ x : ℝ, HasSummableOrbit discontinuousOrbitWitness x :=
    ⟨0, hasSummableOrbit_iff.mpr (orbitPotential_discontinuousOrbitWitness_lt_top 0)⟩
  ⟨discontinuousOrbitWitness,
    fun x : ℝ ↦ (orbitPotential discontinuousOrbitWitness x : EReal),
    not_continuous_discontinuousOrbitWitness,
    not_lipschitzWith_one_discontinuousOrbitWitness,
    hlsc,
    isCaristiPotential_orbitPotential hlsc horbit,
    horbit,
    (isCaristiPotential_orbitPotential hlsc horbit).exists_isFixedPt⟩

/-- Separator Caristi witness: on the complete subspace `separatorSet ⊆ ℝ`, `separatorMap` is a
Caristi map with minimal Caristi potential `x ↦ (orbitPotential separatorMap x : EReal)`, even
though the zeroth orbit gap `orbitGap separatorMap 0` is not lower semicontinuous. -/
theorem exists_separator_caristi_witness :
    CompleteSpace separatorSet ∧
      LowerSemicontinuous (orbitPotential separatorMap) ∧
      ¬ LowerSemicontinuous (orbitGap separatorMap 0) ∧
      IsCaristiPotential separatorMap (fun x ↦ (orbitPotential separatorMap x : EReal)) ∧
      IsCaristiMap separatorMap ∧
      ∃ p : separatorSet, IsFixedPt separatorMap p :=
  have _ : CompleteSpace separatorSet := isClosed_separatorSet.completeSpace_coe
  have horbit : ∃ x : separatorSet, HasSummableOrbit separatorMap x :=
    ⟨⟨0, mem_separatorSet_zero⟩, hasSummableOrbit_separatorMap ⟨0, mem_separatorSet_zero⟩⟩
  have hpot :
      IsCaristiPotential separatorMap (fun x ↦ (orbitPotential separatorMap x : EReal)) :=
    isCaristiPotential_orbitPotential lowerSemicontinuous_orbitPotential_separatorMap horbit
  ⟨inferInstance,
    lowerSemicontinuous_orbitPotential_separatorMap,
    not_lowerSemicontinuous_orbitGap_separatorMap,
    hpot,
    ⟨_, hpot⟩,
    hpot.exists_isFixedPt⟩

/-- Non-vacuity witness on `ℝ` for an extended-real Caristi potential attaining `⊤` on an infinite
set: for `f x = x / 2` and `φ x = if |x| ≤ 1 then (2 * |x| : EReal) else ⊤`, `φ` attains `⊤`
(for every `x` with `1 < |x|`, e.g. `x = 2`), is a Caristi potential for `f`, and `f` fixes `0`. -/
theorem exists_top_attaining_caristi_witness :
    ∃ (f : ℝ → ℝ) (φ : ℝ → EReal),
      (∃ x : ℝ, φ x = ⊤) ∧ IsCaristiPotential f φ ∧ ∃ p : ℝ, IsFixedPt f p := by
  let f : ℝ → ℝ := fun x ↦ x / 2
  let φ : ℝ → EReal := fun x ↦ if |x| ≤ 1 then ((2 * |x| : ℝ) : EReal) else ⊤
  have hproper : TauCeti.IsProper φ := by
    rw [isProper_iff_lt_top]
    refine ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩
    · dsimp only [φ]
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot
    · dsimp only [φ]
      split_ifs
      · exact EReal.coe_lt_top _
      · norm_num at *
  have hbdd : IsBoundedBelow φ := by
    refine ⟨0, fun x ↦ ?_⟩
    dsimp only [φ]
    split_ifs
    · exact EReal.coe_le_coe_iff.mpr (by positivity)
    · exact le_top
  have hlsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    cases r with
    | bot =>
        have huniv : φ ⁻¹' Ioi ⊥ = univ := by
          ext x
          simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
          exact bot_lt_iff_ne_bot.mpr (hproper.ne_bot x)
        rw [huniv]
        exact isOpen_univ
    | top =>
        have hempty : φ ⁻¹' Ioi ⊤ = ∅ := by
          ext x
          simp only [mem_preimage, mem_Ioi, not_top_lt, mem_empty_iff_false]
        rw [hempty]
        exact isOpen_empty
    | coe a =>
        have hpre : φ ⁻¹' Ioi (a : EReal) = {x : ℝ | |x| ≤ 1}ᶜ ∪ {x : ℝ | a < 2 * |x|} := by
          ext x
          simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, mem_ofPred_eq, φ]
          by_cases hx : |x| ≤ 1
          · split_ifs
            rw [EReal.coe_lt_coe_iff]
            exact ⟨Or.inr, fun h ↦ h.resolve_left (not_not.mpr hx)⟩
          · split_ifs
            exact ⟨fun _ ↦ Or.inl hx, fun _ ↦ EReal.coe_lt_top a⟩
        rw [hpre]
        exact (isClosed_Iic.preimage continuous_abs).isOpen_compl.union
          (isOpen_Ioi.preimage (continuous_const.mul continuous_abs))
  have hcar : ∀ x : ℝ, φ (f x) ≤ φ x - (dist x (f x) : EReal) := fun x ↦ by
    rw [sub_coe_dist_le_iff_add_coe_dist_le]
    dsimp only [f, φ]
    by_cases hx : |x| ≤ 1
    · have hfx : |x / 2| ≤ 1 := by
        rw [abs_div, abs_two]
        linarith [abs_nonneg x]
      split_ifs
      rw [Real.dist_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsub : x - x / 2 = x / 2 := by ring
      rw [hsub, abs_div, abs_two]
      linarith [abs_nonneg x]
    · split_ifs <;> exact le_top
  refine ⟨f, φ, ⟨2, ?_⟩, ⟨hproper, hbdd, hlsc, hcar⟩, ⟨0, ?_⟩⟩
  · dsimp only [φ]
    split_ifs
    · norm_num at *
    · rfl
  · simp [IsFixedPt, f]

/-- Unit downward translation `x ↦ x - 1` on `ℝ`, used to witness sharpness of the
boundedness-below hypothesis in Caristi's Fixed Point Theorem. -/
def unboundedBelowShiftWitness (x : ℝ) : ℝ :=
  x - 1

/-- Function-level unfolding of `unboundedBelowShiftWitness`. -/
theorem unboundedBelowShiftWitness_def :
    unboundedBelowShiftWitness = fun x : ℝ ↦ x - 1 := by
  rfl

@[simp, grind =]
theorem unboundedBelowShiftWitness_apply (x : ℝ) :
    unboundedBelowShiftWitness x = x - 1 := by
  rfl

/-- Sharpness of the boundedness-below hypothesis in Caristi's Fixed Point Theorem: on the
complete metric space `ℝ`, the map `x ↦ x - 1` and the potential `φ(x) = (x : EReal)` satisfy
`TauCeti.IsProper φ`, `LowerSemicontinuous φ`, and both the descent and subtraction Caristi
inequalities everywhere (along with continuous, hence lower semicontinuous, orbit potential and
orbit gaps), yet `φ` is not bounded below (`¬ IsBoundedBelow φ`) and `f` admits no fixed
point. -/
theorem exists_unbounded_below_caristi_without_fixedPt :
    ∃ (f : ℝ → ℝ) (φ : ℝ → EReal),
      TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧
      LowerSemicontinuous (orbitPotential f) ∧
      (∀ n : ℕ, LowerSemicontinuous (orbitGap f n)) ∧
      (∀ x : ℝ, φ (f x) ≤ φ x - (dist x (f x) : EReal)) ∧
      (∀ x : ℝ, (dist x (f x) : EReal) ≤ φ x - φ (f x)) ∧
      ¬ IsBoundedBelow φ ∧
      ∀ p : ℝ, ¬ IsFixedPt f p := by
  have hf_cont : Continuous unboundedBelowShiftWitness := by
    rw [unboundedBelowShiftWitness_def]
    exact continuous_id.sub continuous_const
  have hlsc_gap : ∀ n : ℕ, LowerSemicontinuous (orbitGap unboundedBelowShiftWitness n) := fun n ↦ by
    rw [orbitGap_def]
    exact ((hf_cont.iterate n).dist (hf_cont.iterate (n + 1))).lowerSemicontinuous
  refine ⟨unboundedBelowShiftWitness, fun x : ℝ ↦ (x : EReal), TauCeti.isProper_coe _,
    continuous_coe_real_ereal.lowerSemicontinuous, lowerSemicontinuous_orbitPotential hlsc_gap,
    hlsc_gap, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [unboundedBelowShiftWitness_apply, Real.dist_eq, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hdiff : x - (x - 1) = 1 := by ring
    rw [hdiff, abs_one]
  · intro x
    simp only [unboundedBelowShiftWitness_apply, Real.dist_eq, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hdiff : x - (x - 1) = 1 := by ring
    rw [hdiff, abs_one]
  · rintro ⟨m, hm⟩
    have hle : m ≤ m - 1 := EReal.coe_le_coe_iff.mp (hm (m - 1))
    linarith
  · intro p hp
    rw [IsFixedPt, unboundedBelowShiftWitness_apply] at hp
    linarith

end WitnessesAndSharpness

end Papers.arxiv_2512_18153
