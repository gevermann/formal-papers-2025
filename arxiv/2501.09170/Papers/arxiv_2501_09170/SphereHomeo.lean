module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2501_09170.TrihexMap
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.List.Pairwise
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spherical Realizations of Trihex Orbifold Quotients

This module constructs explicit homeomorphisms from the orbifold quotient `OrbifoldQuotient sig`
of a trihex signature `sig` onto the canonical unit 2-sphere
`UnitSphere2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, together with trigonometric and
sign-exponent helper lemmas (`cos_pi_add_int`, `neg_one_zpow_sq`) used for equivariant spherical
realizations intertwining `120°` rotations and mirror reflections of the hexagonal tiling with
orthogonal transformations of `UnitSphere2` (Sections 3 and 6 of `arXiv:2501.09170v3`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_09170

open scoped Papers.arxiv_2501_09170

/-! ### Unit 2-Sphere and Injectivity of `specialLattice` -/

/-- The canonical unit 2-sphere in `ℝ³`. -/
@[expose, reducible] noncomputable def UnitSphere2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere 0 1

/-- Predicate expressing that `t : Plane ≃ᵢ Plane` preserves the set of special hexagon centers. -/
abbrev PreservesSpecial (sig : Signature) (t : Plane ≃ᵢ Plane) : Prop :=
  t '' (hexCenter '' (specialLattice sig : Set HexCoord)) =
    hexCenter '' (specialLattice sig : Set HexCoord)

/-- Predicate expressing that `t : Plane ≃ᵢ Plane` preserves the set of hexagonal grid vertices. -/
abbrev PreservesVertices (t : Plane ≃ᵢ Plane) : Prop :=
  t '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ

private lemma signature_le_of_specialLattice_eq {sig₁ sig₂ : Signature}
    (h : specialLattice sig₁ = specialLattice sig₂) : sig₂.s ≤ sig₁.s ∧ sig₂.b ≤ sig₁.b := by
  rcases (mem_specialLattice_iff sig₂ _).mp (h ▸ AddSubgroup.subset_closure (by simp) :
    (0, (sig₁.s : ℤ) + 1) ∈ specialLattice sig₂) with ⟨m₁, m₂, hs_eq⟩
  have hm₂ : m₂ = 0 := by
    have h0 : (0 : ℤ) = m₂ * ((sig₂.b : ℤ) + 1) := congrArg Prod.fst hs_eq
    nlinarith [show (0 : ℤ) < (sig₂.b : ℤ) + 1 by omega]
  have hs_le : sig₂.s ≤ sig₁.s := by
    by_contra hlt; push Not at hlt; have hltZ : (sig₁.s : ℤ) < sig₂.s := Int.ofNat_lt.mpr hlt
    have h1 : (sig₁.s : ℤ) + 1 = m₁ * ((sig₂.s : ℤ) + 1) + m₂ * (sig₂.f : ℤ) :=
      congrArg Prod.snd hs_eq
    rw [hm₂, zero_mul, add_zero] at h1; rcases le_or_gt m₁ 0 with hm1 | hm1 <;> nlinarith
  rcases (mem_specialLattice_iff sig₂ _).mp (h ▸ AddSubgroup.subset_closure (by simp) :
    ((sig₁.b : ℤ) + 1, (sig₁.f : ℤ)) ∈ specialLattice sig₂) with ⟨_, n₂, hb_eq⟩
  have hb_le : sig₂.b ≤ sig₁.b := by
    by_contra hlt; push Not at hlt; have hltZ : (sig₁.b : ℤ) < sig₂.b := Int.ofNat_lt.mpr hlt
    have h0 : (sig₁.b : ℤ) + 1 = n₂ * ((sig₂.b : ℤ) + 1) := congrArg Prod.fst hb_eq
    rcases le_or_gt n₂ 0 with hn2 | hn2 <;> nlinarith
  exact ⟨hs_le, hb_le⟩
/-- Distinct signatures determine distinct special hexagon sublattices in `HexCoord`. -/
theorem specialLattice_injective : Function.Injective specialLattice := by
  intro sig₁ sig₂ h; obtain ⟨hs₂₁, hb₂₁⟩ := signature_le_of_specialLattice_eq h
  obtain ⟨hs₁₂, hb₁₂⟩ := signature_le_of_specialLattice_eq h.symm
  have hs : sig₁.s = sig₂.s := le_antisymm hs₁₂ hs₂₁
  have hb : sig₁.b = sig₂.b := le_antisymm hb₁₂ hb₂₁
  rcases (mem_specialLattice_iff sig₂ _).mp (h ▸ AddSubgroup.subset_closure (by simp) :
    ((sig₁.b : ℤ) + 1, (sig₁.f : ℤ)) ∈ specialLattice sig₂) with ⟨m₁, m₂, hf_eq⟩
  have hm₂ : m₂ = 1 := by
    have h0 : (sig₁.b : ℤ) + 1 = m₂ * ((sig₂.b : ℤ) + 1) := congrArg Prod.fst hf_eq
    rw [hb] at h0; nlinarith [show (0 : ℤ) < (sig₂.b : ℤ) + 1 by omega]
  have hf_rel : (sig₁.f : ℤ) = m₁ * ((sig₂.s : ℤ) + 1) + (sig₂.f : ℤ) := by
    simpa [hm₂] using congrArg Prod.snd hf_eq
  have hm₁ : m₁ = 0 := by
    have hf₁ : (sig₁.f : ℤ) ≤ sig₂.s := by exact_mod_cast hs ▸ sig₁.hf
    have hf₂ : (sig₂.f : ℤ) ≤ sig₂.s := by exact_mod_cast sig₂.hf
    nlinarith [show (0 : ℤ) < (sig₂.s : ℤ) + 1 by omega]
  rw [hm₁, zero_mul, zero_add] at hf_rel; exact Signature.ext hs hb (Int.natCast_inj.mp hf_rel)

/-! ### Lattice Coordinates, Pillowcase Quotient, and `orbifoldHomeoSphere` -/
/-- First fundamental translation vector `hexCenter (0, s + 1)` of `specialLattice sig`. -/
@[expose] noncomputable def latticeVec1 (sig : Signature) : Plane := hexCenter (0, (sig.s : ℤ) + 1)

/-- Second fundamental translation vector `hexCenter (b + 1, f)` of `specialLattice sig`. -/
@[expose] noncomputable def latticeVec2 (sig : Signature) : Plane :=
  hexCenter ((sig.b : ℤ) + 1, (sig.f : ℤ))
@[simp] private lemma latticeVec1_0 (sig : Signature) :
    latticeVec1 sig 0 = 0 := by simp [latticeVec1]
@[simp] private lemma latticeVec1_1 (sig : Signature) :
    latticeVec1 sig 1 = Real.sqrt 3 * ((sig.s : ℝ) + 1) := by simp [latticeVec1]
@[simp] private lemma latticeVec2_0 (sig : Signature) :
    latticeVec2 sig 0 = (3 / 2 : ℝ) * ((sig.b : ℝ) + 1) := by simp [latticeVec2]
@[simp] private lemma latticeVec2_1 (sig : Signature) :
    latticeVec2 sig 1 = (Real.sqrt 3 / 2 : ℝ) * ((sig.b : ℝ) + 1) + Real.sqrt 3 * (sig.f : ℝ) := by
  simp [latticeVec2]

/-- Map `(a, b) : ℝ × ℝ` to `a • latticeVec1 sig + b • latticeVec2 sig` in `Plane`. -/
@[expose] noncomputable def latticeToPlane (sig : Signature) (p : ℝ × ℝ) : Plane :=
  p.1 • latticeVec1 sig + p.2 • latticeVec2 sig

@[simp] theorem latticeToPlane_apply (sig : Signature) (p : ℝ × ℝ) :
    latticeToPlane sig p = p.1 • latticeVec1 sig + p.2 • latticeVec2 sig := rfl

/-- Coordinate projection `Plane → ℝ × ℝ` inverse to `latticeToPlane sig`. -/
@[expose] noncomputable def planeToLattice (sig : Signature) (y : Plane) : ℝ × ℝ :=
  let b : ℝ := y 0 / ((3 / 2 : ℝ) * ((sig.b : ℝ) + 1))
  ((y 1 - b * ((Real.sqrt 3 / 2 : ℝ) * ((sig.b : ℝ) + 1) + Real.sqrt 3 * (sig.f : ℝ))) /
    (Real.sqrt 3 * ((sig.s : ℝ) + 1)), b)

@[simp] theorem planeToLattice_apply (sig : Signature) (y : Plane) :
    planeToLattice sig y =
      ((y 1 - (y 0 / ((3 / 2 : ℝ) * ((sig.b : ℝ) + 1))) *
        ((Real.sqrt 3 / 2 : ℝ) * ((sig.b : ℝ) + 1) + Real.sqrt 3 * (sig.f : ℝ))) /
        (Real.sqrt 3 * ((sig.s : ℝ) + 1)), y 0 / ((3 / 2 : ℝ) * ((sig.b : ℝ) + 1))) := rfl

/-- Left-inverse identity `planeToLattice sig (latticeToPlane sig p) = p`. -/
theorem planeToLattice_comp_latticeToPlane (sig : Signature) (p : ℝ × ℝ) :
    planeToLattice sig (latticeToPlane sig p) = p := by
  have hb : (3 / 2 : ℝ) * ((sig.b : ℝ) + 1) ≠ 0 := by positivity
  have hs : Real.sqrt 3 * ((sig.s : ℝ) + 1) ≠ 0 := by positivity
  dsimp [planeToLattice, latticeToPlane]; ext
  · simp; field_simp; ring
  · simp; field_simp

/-- Right-inverse identity `latticeToPlane sig (planeToLattice sig y) = y`. -/
theorem latticeToPlane_comp_planeToLattice (sig : Signature) (y : Plane) :
    latticeToPlane sig (planeToLattice sig y) = y := by
  have hb : (3 / 2 : ℝ) * ((sig.b : ℝ) + 1) ≠ 0 := by positivity
  have hs : Real.sqrt 3 * ((sig.s : ℝ) + 1) ≠ 0 := by positivity
  ext i; fin_cases i
  · simp [planeToLattice, latticeToPlane, div_mul_cancel₀ _ hb]
  · simp only [Fin.mk_one, Fin.isValue, planeToLattice, latticeToPlane, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, latticeVec1_1, latticeVec2_1]; rw [div_mul_cancel₀ _ hs]; ring

/-- Linear coordinate homeomorphism identifying `Plane` with `ℝ × ℝ` in the basis of
`specialLattice sig`. -/
@[expose] noncomputable def coordHomeo (sig : Signature) : Plane ≃ₜ ℝ × ℝ where
  toFun := planeToLattice sig; invFun := latticeToPlane sig
  left_inv := latticeToPlane_comp_planeToLattice sig
  right_inv := planeToLattice_comp_latticeToPlane sig
  continuous_toFun := by
    unfold planeToLattice
    have hc0 : Continuous fun y : Plane => y 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous fun y : Plane => y 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    fun_prop
  continuous_invFun := by unfold latticeToPlane; fun_prop

@[simp] theorem coordHomeo_apply (sig : Signature) (y : Plane) :
    coordHomeo sig y = planeToLattice sig y := rfl

@[simp] theorem coordHomeo_symm_apply (sig : Signature) (p : ℝ × ℝ) :
    (coordHomeo sig).symm p = latticeToPlane sig p := rfl

/-- Orbit equivalence relation on `ℝ × ℝ` generated by `(2ℤ)²` translations and `-I`. -/
@[expose] def PillowcaseRel (p₁ p₂ : ℝ × ℝ) : Prop :=
  ∃ m₁ m₂ : ℤ, (p₁.1 = p₂.1 + 2 * (m₁ : ℝ) ∧ p₁.2 = p₂.2 + 2 * (m₂ : ℝ)) ∨
    (p₁.1 = -p₂.1 + 2 * (m₁ : ℝ) ∧ p₁.2 = -p₂.2 + 2 * (m₂ : ℝ))

/-- Express an integer combination of `latticeVec1 sig` and `latticeVec2 sig` as a `hexCenter`. -/
lemma latticeToPlane_int_shift (sig : Signature) (m₁ m₂ : ℤ) :
    (m₁ : ℝ) • latticeVec1 sig + (m₂ : ℝ) • latticeVec2 sig =
      hexCenter (m₂ * ((sig.b : ℤ) + 1), m₁ * ((sig.s : ℤ) + 1) + m₂ * (sig.f : ℤ)) := by
  ext i; fin_cases i <;> simp <;> ring

private lemma latticeToPlane_two_shift (sig : Signature) (p : ℝ × ℝ) (m₁ m₂ : ℤ) (s : ℝ) :
    latticeToPlane sig (s * p.1 + 2 * (m₁ : ℝ), s * p.2 + 2 * (m₂ : ℝ)) = s • latticeToPlane sig p +
      hexCenter (2 * (m₂ * ((sig.b : ℤ) + 1)),
        2 * (m₁ * ((sig.s : ℤ) + 1) + m₂ * (sig.f : ℤ))) := by
  ext i; fin_cases i <;> simp [latticeToPlane] <;> ring

/-- Two points in `Plane` lie in the same `orbifoldGroup sig` orbit iff their lattice
coordinates satisfy `PillowcaseRel`. -/
lemma orbitRel_iff_pillowcaseRel (sig : Signature) (y₁ y₂ : Plane) :
    (MulAction.orbitRel (orbifoldGroup sig) Plane) y₁ y₂ ↔
      PillowcaseRel (coordHomeo sig y₁) (coordHomeo sig y₂) := by
  have hshift : ∀ (m₁ m₂ : ℤ) (s : ℝ), y₁ = s • y₂ + hexCenter (2 * (m₂ * ((sig.b : ℤ) + 1)),
        2 * (m₁ * ((sig.s : ℤ) + 1) + m₂ * (sig.f : ℤ))) ↔
      (coordHomeo sig y₁).1 = s * (coordHomeo sig y₂).1 + 2 * (m₁ : ℝ) ∧
        (coordHomeo sig y₁).2 = s * (coordHomeo sig y₂).2 + 2 * (m₂ : ℝ) := fun m₁ m₂ s => by
    constructor
    · intro hy
      have hy' : y₁ = latticeToPlane sig
          (s * (coordHomeo sig y₂).1 + 2 * (m₁ : ℝ), s * (coordHomeo sig y₂).2 + 2 * (m₂ : ℝ)) := by
        rw [latticeToPlane_two_shift]; change y₁ = s • (coordHomeo sig).symm (coordHomeo sig y₂) + _
        rw [(coordHomeo sig).symm_apply_apply, hy]
      have hc := congrArg (planeToLattice sig) hy'; rw [planeToLattice_comp_latticeToPlane] at hc
      exact ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
    · rintro ⟨ha, hb⟩
      have h0 : coordHomeo sig y₁ =
          (s * (coordHomeo sig y₂).1 + 2 * (m₁ : ℝ), s * (coordHomeo sig y₂).2 + 2 * (m₂ : ℝ)) :=
        Prod.ext ha hb
      have h1 := congrArg (coordHomeo sig).symm h0
      rw [(coordHomeo sig).symm_apply_apply] at h1
      change y₁ = latticeToPlane sig
        (s * (coordHomeo sig y₂).1 + 2 * (m₁ : ℝ), s * (coordHomeo sig y₂).2 + 2 * (m₂ : ℝ)) at h1
      rw [latticeToPlane_two_shift] at h1
      change y₁ = s • (coordHomeo sig).symm (coordHomeo sig y₂) + hexCenter _ at h1
      rw [(coordHomeo sig).symm_apply_apply] at h1
      ext i; have := congrArg (fun z : Plane => z i) h1
      simp only [PiLp.add_apply] at this ⊢; linarith
  constructor
  · rintro ⟨g, hg⟩; change g.1 y₂ = y₁ at hg
    rcases (mem_orbifoldGroup_iff sig g.1).mp g.2 with ⟨w, hw, hg1 | hg2⟩ <;>
      rcases (mem_specialLattice_iff sig w).mp hw with ⟨m₁, m₂, rfl⟩
    · refine ⟨m₁, m₂, Or.inl ?_⟩
      simpa [one_mul] using (hshift m₁ m₂ 1).mp (by
        rw [← hg, hg1, hexTranslate_apply, one_smul, add_comm])
    · refine ⟨m₁, m₂, Or.inr ?_⟩
      simpa [neg_one_mul] using (hshift m₁ m₂ (-1)).mp (by
        rw [← hg, hg2, IsometryEquiv.trans_apply, hexHalfTurn_apply, hexCenter_zero, smul_zero,
          zero_sub, hexTranslate_apply, neg_one_smul, add_comm])
  · rintro ⟨m₁, m₂, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;>
      have hw : (m₂ * ((sig.b : ℤ) + 1), m₁ * ((sig.s : ℤ) + 1) + m₂ * (sig.f : ℤ)) ∈
          specialLattice sig := (mem_specialLattice_iff sig _).mpr ⟨m₁, m₂, rfl⟩
    · refine ⟨⟨hexTranslate _, (mem_orbifoldGroup_iff sig _).mpr ⟨_, hw, Or.inl rfl⟩⟩, ?_⟩
      change hexTranslate _ y₂ = y₁; rw [hexTranslate_apply, ← one_smul ℝ y₂]
      exact ((hshift m₁ m₂ 1).mpr ⟨by linarith, by linarith⟩).symm
    · refine ⟨⟨(hexHalfTurn (0, 0)).trans (hexTranslate _),
        (mem_orbifoldGroup_iff sig _).mpr ⟨_, hw, Or.inr rfl⟩⟩, ?_⟩
      change ((hexHalfTurn (0, 0)).trans (hexTranslate _)) y₂ = y₁
      rw [IsometryEquiv.trans_apply, hexHalfTurn_apply, hexCenter_zero, smul_zero, zero_sub,
        hexTranslate_apply, ← neg_one_smul ℝ y₂]
      exact ((hshift m₁ m₂ (-1)).mpr ⟨by linarith, by linarith⟩).symm

private lemma exists_fundamental_pillowcase (p : ℝ × ℝ) :
    ∃ q ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1), PillowcaseRel q p := by
  let m₁ : ℤ := ⌊p.1 / 2⌋; let m₂ : ℤ := ⌊(p.2 + 1) / 2⌋
  let a₀ : ℝ := p.1 - 2 * (m₁ : ℝ); let b₀ : ℝ := p.2 - 2 * (m₂ : ℝ)
  have ha₀_0 : 0 ≤ a₀ := by have := Int.floor_le (p.1 / 2); dsimp [a₀, m₁]; linarith
  have ha₀_2 : a₀ < 2 := by have := Int.lt_floor_add_one (p.1 / 2); dsimp [a₀, m₁]; linarith
  have hb₀_neg1 : -1 ≤ b₀ := by have := Int.floor_le ((p.2 + 1) / 2); dsimp [b₀, m₂]; linarith
  have hb₀_1 : b₀ < 1 := by have := Int.lt_floor_add_one ((p.2 + 1) / 2); dsimp [b₀, m₂]; linarith
  by_cases ha1 : a₀ ≤ 1
  · exact ⟨(a₀, b₀), ⟨⟨ha₀_0, ha1⟩, ⟨hb₀_neg1, le_of_lt hb₀_1⟩⟩, -m₁, -m₂, Or.inl
      ⟨by dsimp [a₀]; push_cast; ring, by dsimp [b₀]; push_cast; ring⟩⟩
  · exact ⟨(2 - a₀, -b₀), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, 1 + m₁, m₂,
      Or.inr ⟨by dsimp [a₀]; push_cast; ring, by dsimp [b₀]; ring⟩⟩
/-- Compactness of `OrbifoldQuotient sig` via the fundamental domain `[0, 1] × [-1, 1]`. -/
noncomputable instance instCompactSpaceOrbifoldQuotient (sig : Signature) :
    CompactSpace (OrbifoldQuotient sig) where
  isCompact_univ := by
    have him : (fun p : ℝ × ℝ => quotientMap sig ((coordHomeo sig).symm p)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) = Set.univ := by
      ext q; simp only [Set.mem_image, Set.mem_univ, iff_true]
      refine Quotient.inductionOn q fun y => ?_
      obtain ⟨p₀, hp₀, hrel⟩ := exists_fundamental_pillowcase (coordHomeo sig y)
      refine ⟨p₀, hp₀, Quotient.sound ?_⟩
      change (MulAction.orbitRel (orbifoldGroup sig) Plane) ((coordHomeo sig).symm p₀) y
      rw [orbitRel_iff_pillowcaseRel, (coordHomeo sig).apply_symm_apply]; exact hrel
    rw [← him]; exact (isCompact_Icc.prod isCompact_Icc).image
      (continuous_quot_mk.comp (coordHomeo sig).symm.continuous)

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from three real coordinates. -/
@[expose] noncomputable def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => match i with | 0 => x | 1 => y | 2 => z)
@[simp] theorem mkVec3_apply (x y z : ℝ) (i : Fin 3) :
    mkVec3 x y z i = match i with | 0 => x | 1 => y | 2 => z := rfl
@[simp] lemma mkVec3_0 (x y z : ℝ) : mkVec3 x y z 0 = x := by simp [mkVec3]
@[simp] lemma mkVec3_1 (x y z : ℝ) : mkVec3 x y z 1 = y := by simp [mkVec3]
@[simp] lemma mkVec3_2 (x y z : ℝ) : mkVec3 x y z 2 = z := by simp [mkVec3]

/-- Squared Euclidean norm of `mkVec3 x y z` as `x ^ 2 + y ^ 2 + z ^ 2`. -/
lemma norm_sq_mkVec3 (x y z : ℝ) : ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

/-- Positivity of `‖v‖` deduced from `0 < ‖v‖ ^ 2` in `EuclideanSpace ℝ (Fin 3)`. -/
lemma norm_mkVec3_pos_of_norm_sq_pos {v : EuclideanSpace ℝ (Fin 3)} (h : 0 < ‖v‖ ^ 2) :
    0 < ‖v‖ := by
  by_contra hle; have hz : ‖v‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg v)
  rw [hz] at h; norm_num at h

/-- Normalize a nonzero vector `v : EuclideanSpace ℝ (Fin 3)` onto `UnitSphere2`. -/
@[expose] noncomputable def normalizeToSphere {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < ‖v‖) :
    UnitSphere2 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ (ne_of_gt hv)]⟩
@[simp] theorem normalizeToSphere_coe {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < ‖v‖) :
    (normalizeToSphere hv : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := rfl

/-- The squared coordinates of any point on `UnitSphere2` sum to `1`. -/
lemma sphere_coords_sq_sum (u : UnitSphere2) :
    (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have hu0 := u.2; rw [mem_sphere_zero_iff_norm] at hu0
  have hsq : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hu0, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq

/-- Two nonzero vectors in `ℝ³` with equal radial projections and norms are equal. -/
lemma normalize_eq_imp_vec_eq {v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hv₁ : 0 < ‖v₁‖) (hv₂ : 0 < ‖v₂‖)
    (h : normalizeToSphere hv₁ = normalizeToSphere hv₂) (hnorm : ‖v₁‖ = ‖v₂‖) : v₁ = v₂ := by
  have h0 : ‖v₁‖⁻¹ • v₁ = ‖v₂‖⁻¹ • v₂ := congrArg Subtype.val h
  rw [hnorm] at h0; exact smul_right_injective _ (inv_ne_zero (ne_of_gt hv₂)) h0

/-- Recover a nonzero vector `v` as `‖v‖` times its normalized image on `UnitSphere2`. -/
lemma normalized_vec_eq_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < ‖v‖)
    {u : UnitSphere2} (h : normalizeToSphere hv = u) :
    v = ‖v‖ • (u : EuclideanSpace ℝ (Fin 3)) := by
  have h0 : ‖v‖⁻¹ • v = u := congrArg Subtype.val h
  rw [← h0, smul_smul, mul_inv_cancel₀ (ne_of_gt hv), one_smul]

/-- Trigonometric map `ℝ × ℝ → ℝ³` realizing the `(2, 2, 2, 2)` pillowcase quotient. -/
@[expose] noncomputable def pillowcaseVec (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (Real.cos (Real.pi * p.1)) (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2))
    (Real.cos (Real.pi * p.2))
@[simp] theorem pillowcaseVec_apply (p : ℝ × ℝ) :
    pillowcaseVec p = mkVec3 (Real.cos (Real.pi * p.1))
      (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)) (Real.cos (Real.pi * p.2)) := rfl

private lemma norm_sq_pillowcaseVec_eq (p : ℝ × ℝ) :
    ‖pillowcaseVec p‖ ^ 2 = 1 + Real.cos (Real.pi * p.1) ^ 2 * Real.cos (Real.pi * p.2) ^ 2 := by
  rw [pillowcaseVec, norm_sq_mkVec3]; have h1 := Real.cos_sq_add_sin_sq (Real.pi * p.1)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * p.2)
  rw [mul_pow, show Real.sin (Real.pi * p.1) ^ 2 = 1 - Real.cos (Real.pi * p.1) ^ 2 by linarith,
    show Real.sin (Real.pi * p.2) ^ 2 = 1 - Real.cos (Real.pi * p.2) ^ 2 by linarith]; ring

/-- The pillowcase vector `pillowcaseVec p` has strictly positive norm for every `p : ℝ × ℝ`. -/
theorem norm_pillowcaseVec_pos (p : ℝ × ℝ) : 0 < ‖pillowcaseVec p‖ :=
  norm_mkVec3_pos_of_norm_sq_pos (by
    rw [norm_sq_pillowcaseVec_eq]
    have hnn := mul_nonneg (sq_nonneg (Real.cos (Real.pi * p.1)))
      (sq_nonneg (Real.cos (Real.pi * p.2)))
    linarith)

/-- Radial projection of `pillowcaseVec` onto `UnitSphere2`. -/
@[expose] noncomputable def pillowcaseSphere (p : ℝ × ℝ) : UnitSphere2 :=
  normalizeToSphere (norm_pillowcaseVec_pos p)

/-- Periodicity of `Real.cos (Real.pi * ·)` under shifts by `2 * m` for `m : ℤ`. -/
lemma cos_pi_add_two_mul_int (a : ℝ) (m : ℤ) :
    Real.cos (Real.pi * (a + 2 * (m : ℝ))) = Real.cos (Real.pi * a) := by
  rw [show Real.pi * (a + 2 * (m : ℝ)) = Real.pi * a + m * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- Sign transformation of `Real.cos (Real.pi * ·)` under integer shifts `a + m`. -/
lemma cos_pi_add_int (a : ℝ) (m : ℤ) :
    Real.cos (Real.pi * (a + (m : ℝ))) = (-1 : ℝ) ^ m * Real.cos (Real.pi * a) := by
  rw [show Real.pi * (a + (m : ℝ)) = Real.pi * a + m * Real.pi by ring,
    Real.cos_add_int_mul_pi, mul_comm]

/-- The square of `(-1 : ℝ) ^ m` equals `1` for every `m : ℤ`. -/
lemma neg_one_zpow_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num

/-- Periodicity of `Real.sin (Real.pi * ·)` under shifts by `2 * m` for `m : ℤ`. -/
lemma sin_pi_add_two_mul_int (a : ℝ) (m : ℤ) :
    Real.sin (Real.pi * (a + 2 * (m : ℝ))) = Real.sin (Real.pi * a) := by
  rw [show Real.pi * (a + 2 * (m : ℝ)) = Real.pi * a + m * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

private lemma pillowcaseVec_invariant {p₁ p₂ : ℝ × ℝ} (h : PillowcaseRel p₁ p₂) :
    pillowcaseVec p₁ = pillowcaseVec p₂ := by
  rcases h with ⟨m₁, m₂, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> dsimp [pillowcaseVec]
  · rw [ha, hb, cos_pi_add_two_mul_int, sin_pi_add_two_mul_int,
      sin_pi_add_two_mul_int, cos_pi_add_two_mul_int]
  · rw [ha, hb, cos_pi_add_two_mul_int, sin_pi_add_two_mul_int,
      sin_pi_add_two_mul_int, cos_pi_add_two_mul_int,
      mul_neg, mul_neg, Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg, neg_mul_neg]

/-- Invariance of `pillowcaseSphere` under the equivalence relation `PillowcaseRel`. -/
lemma pillowcaseSphere_invariant {p₁ p₂ : ℝ × ℝ} (h : PillowcaseRel p₁ p₂) :
    pillowcaseSphere p₁ = pillowcaseSphere p₂ :=
  Subtype.ext (by simp only [pillowcaseSphere, normalizeToSphere_coe, pillowcaseVec_invariant h])
private lemma pillowcase_unique_norm_sq {x y z t : ℝ} (hsph : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (heq : t = 1 + t ^ 2 * x ^ 2 * z ^ 2) :
    t = 2 / (1 + Real.sqrt (1 - 4 * x ^ 2 * z ^ 2)) := by
  have h4xz_le : 4 * x ^ 2 * z ^ 2 ≤ 1 := by
    have hsum : x ^ 2 + z ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    nlinarith [sq_nonneg (x ^ 2 - z ^ 2)]
  set D := Real.sqrt (1 - 4 * x ^ 2 * z ^ 2); have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = 1 - 4 * x ^ 2 * z ^ 2 := Real.sq_sqrt (by linarith)
  have h1D_pos : 0 < 1 + D := by linarith
  have hquad : (t * (1 + D) - 2) * (t * (1 - D) - 2) = 0 := by
    have h1 : (t * (1 + D) - 2) * (t * (1 - D) - 2) = t ^ 2 * (1 - D ^ 2) - 4 * t + 4 := by ring
    rw [h1, hD_sq]; linear_combination -4 * heq
  rcases mul_eq_zero.mp hquad with hleft | hright
  · exact eq_div_of_mul_eq (ne_of_gt h1D_pos) (by linarith)
  · have hD0 : D = 0 := by nlinarith
    exact eq_div_of_mul_eq (ne_of_gt h1D_pos) (by rw [hD0] at hright ⊢; linarith)

/-- Equality of the trigonometric components of `pillowcaseVec` implies `PillowcaseRel`. -/
lemma trig_fiber_eq_of_cos_sin {p₁ p₂ : ℝ × ℝ}
    (hcos1 : Real.cos (Real.pi * p₁.1) = Real.cos (Real.pi * p₂.1))
    (hcos2 : Real.cos (Real.pi * p₁.2) = Real.cos (Real.pi * p₂.2))
    (hsin : Real.sin (Real.pi * p₁.1) * Real.sin (Real.pi * p₁.2) =
      Real.sin (Real.pi * p₂.1) * Real.sin (Real.pi * p₂.2)) : PillowcaseRel p₁ p₂ := by
  have hpi := Real.pi_ne_zero
  have hcos_imp : ∀ x y : ℝ, Real.cos (Real.pi * x) = Real.cos (Real.pi * y) →
      ∃ k : ℤ, x = y + 2 * (k : ℝ) ∨ x = -y + 2 * (k : ℝ) := fun x y hc => by
    rcases Real.cos_eq_cos_iff.mp hc with ⟨k, hk | hk⟩
    · refine ⟨-k, Or.inl (mul_left_cancel₀ hpi ?_)⟩; push_cast; linarith
    · refine ⟨k, Or.inr (mul_left_cancel₀ hpi ?_)⟩; linarith
  rcases hcos_imp _ _ hcos1 with ⟨k, ha | ha⟩ <;> rcases hcos_imp _ _ hcos2 with ⟨l, hb | hb⟩
  · exact ⟨k, l, Or.inl ⟨ha, hb⟩⟩
  · rw [ha, hb, sin_pi_add_two_mul_int, sin_pi_add_two_mul_int,
      mul_neg, Real.sin_neg, mul_neg] at hsin
    have hprod : Real.sin (Real.pi * p₂.1) * Real.sin (Real.pi * p₂.2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hs | hs
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      have hp : p₂.1 = n := mul_left_cancel₀ hpi (by linarith : Real.pi * p₂.1 = Real.pi * n)
      exact ⟨n + k, l, Or.inr ⟨by push_cast; linarith, hb⟩⟩
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      have hp : p₂.2 = n := mul_left_cancel₀ hpi (by linarith : Real.pi * p₂.2 = Real.pi * n)
      exact ⟨k, l - n, Or.inl ⟨ha, by push_cast; linarith⟩⟩
  · rw [ha, hb, sin_pi_add_two_mul_int, sin_pi_add_two_mul_int,
      mul_neg, Real.sin_neg, neg_mul] at hsin
    have hprod : Real.sin (Real.pi * p₂.1) * Real.sin (Real.pi * p₂.2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hs | hs
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      have hp : p₂.1 = n := mul_left_cancel₀ hpi (by linarith : Real.pi * p₂.1 = Real.pi * n)
      exact ⟨k - n, l, Or.inl ⟨by push_cast; linarith, hb⟩⟩
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      have hp : p₂.2 = n := mul_left_cancel₀ hpi (by linarith : Real.pi * p₂.2 = Real.pi * n)
      exact ⟨k, n + l, Or.inr ⟨ha, by push_cast; linarith⟩⟩
  · exact ⟨k, l, Or.inr ⟨ha, hb⟩⟩

/-- Equality of `pillowcaseSphere` images implies `PillowcaseRel`. -/
lemma pillowcaseSphere_injective {p₁ p₂ : ℝ × ℝ}
    (h : pillowcaseSphere p₁ = pillowcaseSphere p₂) : PillowcaseRel p₁ p₂ := by
  have hu := sphere_coords_sq_sum (pillowcaseSphere p₁)
  set u := (pillowcaseSphere p₁ : EuclideanSpace ℝ (Fin 3))
  have h1_eq : ∀ p : ℝ × ℝ, pillowcaseSphere p = pillowcaseSphere p₁ →
      ‖pillowcaseVec p‖ ^ 2 = 2 / (1 + Real.sqrt (1 - 4 * u 0 ^ 2 * u 2 ^ 2)) := fun p hp => by
    have hvec := normalized_vec_eq_smul (norm_pillowcaseVec_pos p) hp
    have hc0 : Real.cos (Real.pi * p.1) = ‖pillowcaseVec p‖ * u 0 := by
      simpa [pillowcaseVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec
    have hc2 : Real.cos (Real.pi * p.2) = ‖pillowcaseVec p‖ * u 2 := by
      simpa [pillowcaseVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec
    have hge1 : 1 ≤ ‖pillowcaseVec p‖ ^ 2 := by
      rw [norm_sq_pillowcaseVec_eq]
      have hnn := mul_nonneg (sq_nonneg (Real.cos (Real.pi * p.1)))
        (sq_nonneg (Real.cos (Real.pi * p.2)))
      linarith
    have hle2 : ‖pillowcaseVec p‖ ^ 2 ≤ 2 := by
      rw [norm_sq_pillowcaseVec_eq]
      nlinarith [Real.cos_sq_le_one (Real.pi * p.1), Real.cos_sq_le_one (Real.pi * p.2),
        sq_nonneg (Real.cos (Real.pi * p.1)), sq_nonneg (Real.cos (Real.pi * p.2))]
    have heq_t : ‖pillowcaseVec p‖ ^ 2 = 1 + (‖pillowcaseVec p‖ ^ 2) ^ 2 * u 0 ^ 2 * u 2 ^ 2 := by
      conv_lhs => rw [norm_sq_pillowcaseVec_eq, hc0, hc2]
      ring
    exact pillowcase_unique_norm_sq hu hge1 hle2 heq_t
  have hnorm_eq : ‖pillowcaseVec p₁‖ = ‖pillowcaseVec p₂‖ := by
    have hsq := (h1_eq p₁ rfl).trans (h1_eq p₂ h.symm).symm
    nlinarith [norm_pillowcaseVec_pos p₁, norm_pillowcaseVec_pos p₂]
  have hvec_eq :=
    normalize_eq_imp_vec_eq (norm_pillowcaseVec_pos p₁) (norm_pillowcaseVec_pos p₂) h hnorm_eq
  exact trig_fiber_eq_of_cos_sin
    (by simpa [pillowcaseVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec_eq)
    (by simpa [pillowcaseVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec_eq)
    (by simpa [pillowcaseVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hvec_eq)

/-- A nonnegative real number `a` satisfying `a ^ 2 = b ^ 2` equals `|b|`. -/
lemma eq_abs_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hsq : a ^ 2 = b ^ 2) : a = |b| := by
  have h1 : (a - |b|) * (a + |b|) = 0 := by
    calc (a - |b|) * (a + |b|) = a ^ 2 - |b| ^ 2 := by ring
      _ = b ^ 2 - b ^ 2 := by rw [hsq, sq_abs]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp h1 with h | h <;> linarith [abs_nonneg b]

/-- Realization of cosines `x, y` and sine product `w` via inverse cosine branches. -/
lemma arccos_pair_cos_sin {x y w : ℝ} (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1)
    (hprod : (1 - x ^ 2) * (1 - y ^ 2) = w ^ 2) :
    ∃ a b : ℝ, Real.cos (Real.pi * a) = x ∧ Real.cos (Real.pi * b) = y ∧
      Real.sin (Real.pi * a) * Real.sin (Real.pi * b) = w := by
  have hx_le : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hy_le : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  let a := Real.arccos x / Real.pi; let b₀ := Real.arccos y / Real.pi
  let b := if 0 ≤ w then b₀ else -b₀; refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hx_le.1 hx_le.2]
  · dsimp [b]; split_ifs
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hy_le.1 hy_le.2]
    · rw [mul_neg, Real.cos_neg, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hy_le.1 hy_le.2]
  · have hsqrt : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) = |w| :=
      eq_abs_of_sq_eq (by positivity)
        (by rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hprod])
    dsimp [b]; split_ifs with hw
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, mul_div_cancel₀ _ Real.pi_ne_zero,
        Real.sin_arccos, Real.sin_arccos, hsqrt, abs_of_nonneg hw]
    · rw [mul_neg, Real.sin_neg, mul_div_cancel₀ _ Real.pi_ne_zero,
        mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos, Real.sin_arccos, mul_neg,
        hsqrt, abs_of_neg (not_le.mp hw), neg_neg]

/-- Surjectivity of `pillowcaseSphere : ℝ × ℝ → UnitSphere2`. -/
lemma pillowcaseSphere_surjective : Function.Surjective pillowcaseSphere := by
  rintro ⟨u, hu0⟩; have hu := sphere_coords_sq_sum ⟨u, hu0⟩; rw [mem_sphere_zero_iff_norm] at hu0
  have h4xz_le : 4 * u 0 ^ 2 * u 2 ^ 2 ≤ 1 := by
    have hsum : u 0 ^ 2 + u 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    nlinarith [sq_nonneg (u 0 ^ 2 - u 2 ^ 2)]
  set D := Real.sqrt (1 - 4 * u 0 ^ 2 * u 2 ^ 2); have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = 1 - 4 * u 0 ^ 2 * u 2 ^ 2 := Real.sq_sqrt (by linarith)
  have h1D_pos : 0 < 1 + D := by linarith
  set t := 2 / (1 + D)
  have ht_pos : 0 < t := div_pos zero_lt_two h1D_pos
  have ht_eq : t ^ 2 * u 0 ^ 2 * u 2 ^ 2 - t + 1 = 0 := by
    have h1 : t * D = 2 - t := by linarith [div_mul_cancel₀ 2 (ne_of_gt h1D_pos)]
    have h2 : t ^ 2 * D ^ 2 = (2 - t) ^ 2 := by linear_combination (t * D + (2 - t)) * h1
    rw [hD_sq] at h2; linarith
  have hprod_nonneg : (1 - t * u 0 ^ 2) * (1 - t * u 2 ^ 2) = t * u 1 ^ 2 := by
    linear_combination ht_eq + t * (-hu)
  have ht_le2 : t ≤ 2 := (div_le_iff₀ h1D_pos).mpr (by linarith)
  have hsum_t : t * u 0 ^ 2 + t * u 2 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u 1)]
  have hp_nn : 0 ≤ (1 - t * u 0 ^ 2) * (1 - t * u 2 ^ 2) := by rw [hprod_nonneg]; positivity
  set r := Real.sqrt t; have hr_pos : 0 < r := Real.sqrt_pos.mpr ht_pos
  have hr_sq : r ^ 2 = t := Real.sq_sqrt (le_of_lt ht_pos)
  have hru0 : (r * u 0) ^ 2 ≤ 1 := by
    rw [mul_pow, hr_sq]; by_contra hgt; push Not at hgt; nlinarith
  have hru2 : (r * u 2) ^ 2 ≤ 1 := by
    rw [mul_pow, hr_sq]; by_contra hgt; push Not at hgt; nlinarith
  obtain ⟨a, b, hcos_a, hcos_b, hsin_prod⟩ := arccos_pair_cos_sin hru0 hru2
    (by calc (1 - (r * u 0) ^ 2) * (1 - (r * u 2) ^ 2) =
          (1 - t * u 0 ^ 2) * (1 - t * u 2 ^ 2) := by rw [← hr_sq]; ring
      _ = (r * u 1) ^ 2 := by rw [hprod_nonneg, ← hr_sq]; ring)
  refine ⟨(a, b), ?_⟩; have hvec_eq : pillowcaseVec (a, b) = r • u := by
    ext i; fin_cases i <;> simp [pillowcaseVec, hcos_a, hcos_b, hsin_prod]
  have hnorm_eq : ‖pillowcaseVec (a, b)‖ = r := by
    rw [hvec_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos), hu0, mul_one]
  ext i
  change ‖pillowcaseVec (a, b)‖⁻¹ * pillowcaseVec (a, b) i = u i
  rw [hnorm_eq, hvec_eq, PiLp.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hr_pos)]

/-- Continuity of radial normalization `normalizeToSphere` from componentwise continuity. -/
lemma continuous_normalize_vec (vec : Plane → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ y, 0 < ‖vec y‖) (h0 : Continuous fun y => vec y 0)
    (h1 : Continuous fun y => vec y 1) (h2 : Continuous fun y => vec y 2) :
    Continuous fun y : Plane => normalizeToSphere (hpos y) := by
  have hcomp : Continuous vec :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> assumption)
  exact Continuous.subtype_mk
    (Continuous.smul (Continuous.inv₀ hcomp.norm fun y => ne_of_gt (hpos y)) hcomp) _

/-- Descend a `PillowcaseRel`-invariant surjection `ℝ × ℝ → UnitSphere2` along a coordinate
homeomorphism `Φ : Plane ≃ₜ ℝ × ℝ` to a homeomorphism `OrbifoldQuotient sig ≃ₜ UnitSphere2`. -/
@[expose] noncomputable def sphereHomeoOfProj (sig : Signature) (Φ : Plane ≃ₜ ℝ × ℝ)
    (hΦ_rel : ∀ y₁ y₂ : Plane,
      (MulAction.orbitRel (orbifoldGroup sig) Plane) y₁ y₂ ↔ PillowcaseRel (Φ y₁) (Φ y₂))
    (proj : ℝ × ℝ → UnitSphere2)
    (hinv : ∀ {p₁ p₂ : ℝ × ℝ}, PillowcaseRel p₁ p₂ → proj p₁ = proj p₂)
    (hinj : ∀ {p₁ p₂ : ℝ × ℝ}, proj p₁ = proj p₂ → PillowcaseRel p₁ p₂)
    (hsurj : Function.Surjective proj) (hcont : Continuous fun y : Plane => proj (Φ y)) :
    OrbifoldQuotient sig ≃ₜ UnitSphere2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (Quotient.lift (fun y => proj (Φ y)) fun y₁ y₂ hrel => hinv ((hΦ_rel y₁ y₂).mp hrel))
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun y₁ y₂ h =>
          Quotient.sound ((hΦ_rel y₁ y₂).mpr (hinj h)),
        fun u => by obtain ⟨p, hp⟩ := hsurj u; exact ⟨quotientMap sig (Φ.symm p), by
            change proj (Φ (Φ.symm p)) = u; rw [Φ.apply_symm_apply, hp]⟩⟩)
    (Continuous.quotient_lift hcont _)

/-- Explicit homeomorphism between the orbifold quotient `OrbifoldQuotient sig` and the unit
2-sphere `UnitSphere2` constructed via the trigonometric pillowcase projection. -/
noncomputable def orbifoldHomeoSphere (sig : Signature) : OrbifoldQuotient sig ≃ₜ UnitSphere2 :=
  sphereHomeoOfProj sig (coordHomeo sig) (orbitRel_iff_pillowcaseRel sig) pillowcaseSphere
    pillowcaseSphere_invariant pillowcaseSphere_injective pillowcaseSphere_surjective
    (continuous_normalize_vec (fun y => pillowcaseVec (coordHomeo sig y))
      (fun y => norm_pillowcaseVec_pos (coordHomeo sig y))
      (by dsimp [pillowcaseVec, mkVec3]; fun_prop) (by dsimp [pillowcaseVec, mkVec3]; fun_prop)
      (by dsimp [pillowcaseVec, mkVec3]; fun_prop))


end Papers.arxiv_2501_09170

end
