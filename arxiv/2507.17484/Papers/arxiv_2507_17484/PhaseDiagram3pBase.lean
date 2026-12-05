module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17484.PhaseDiagram

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Three-Parameter Phase Diagram: Core Curvature, Graph, and Continuity

This module defines the three-parameter replica-symmetric domain `replicaSymmetricDomain3p`, the
parametric critical curve `paramCurveC3`, the canonical maximizer `uStar3p`, the phase-transition
surface `phaseSurface3p`, and the boundary curves `curveC1`, `curveC2`, and `curveC3` for
`arXiv:2507.17484v1`, proved under standard Lean axioms. It establishes:

1. The `p = q = 2` degeneration counterexample (`subsingleton_image_Icc_of_eq`,
   `mem_phaseSurface3p_two_two_segment`).
2. Strict unimodality of the normalized curvature function for `2 ≤ p < q ≤ 5 * p - 1`
   (`unimodal_3p_genW`, `peakCurv3p_eq_of_ne_zero`).
3. Openness of the regular complement (`isOpen_regSet3p`), graph characterization
   (`phaseSurface3p_eq_graph`), and continuity of `phaseSurfaceFun3p` on `surfaceDom3p`
   (`continuousOn_phaseSurfaceFun3p`).
-/

public section

noncomputable section

open Filter Set

open scoped Topology

namespace Papers.arxiv_2507_17484

/-- Replica-symmetric domain `D^{rs}_{β₁,β₂,β₃} = {(β₁, β₂, β₃) : β₂ ≥ 0 ∧ β₃ ≥ 0}`. -/
def replicaSymmetricDomain3p : Set (ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}

theorem mem_replicaSymmetricDomain3p_iff (β₁ β₂ β₃ : ℝ) :
    (β₁, β₂, β₃) ∈ replicaSymmetricDomain3p ↔ 0 ≤ β₂ ∧ 0 ≤ β₃ := by
  rfl

/-- Parametric critical curve `C₃(u) = (β₁(u), β₂(u), β₃(u))` from Theorem 2.1. -/
def paramCurveC3 (p q : ℕ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 * Real.log (u / (1 - u)) - 1 / (2 * (p - 1 : ℝ) * (1 - u)) +
      ((p : ℝ) * u - (p - 1 : ℝ)) / (2 * (p - 1 : ℝ) * (q - 1 : ℝ) * (1 - u) ^ 2),
    ((q : ℝ) * u - (q - 1 : ℝ)) /
      (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2),
    ((p : ℝ) * u - (p - 1 : ℝ)) /
      (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2))

theorem paramCurveC3_def (p q : ℕ) (u : ℝ) :
    paramCurveC3 p q u =
      (1 / 2 * Real.log (u / (1 - u)) - 1 / (2 * (p - 1 : ℝ) * (1 - u)) +
          ((p : ℝ) * u - (p - 1 : ℝ)) / (2 * (p - 1 : ℝ) * (q - 1 : ℝ) * (1 - u) ^ 2),
        ((q : ℝ) * u - (q - 1 : ℝ)) /
          (2 * p * (p - 1 : ℝ) * ((p : ℝ) - q) * u ^ (p - 1) * (1 - u) ^ 2),
        ((p : ℝ) * u - (p - 1 : ℝ)) /
          (2 * q * (q - 1 : ℝ) * ((q : ℝ) - p) * u ^ (q - 1) * (1 - u) ^ 2)) := by
  rfl

/-- Canonical global maximizer `u*_{β₁,β₂,β₃} ∈ (0, 1)` of `scalarObj3p p q β₁ β₂ β₃` on
`[0, 1]`. -/
def uStar3p (p q : ℕ) (β₁ β₂ β₃ : ℝ) : ℝ :=
  (exists_isMaxOn_scalarObj3p p q β₁ β₂ β₃).choose

theorem uStar3p_mem_Ioo (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    uStar3p p q β₁ β₂ β₃ ∈ Set.Ioo 0 1 :=
  (exists_isMaxOn_scalarObj3p p q β₁ β₂ β₃).choose_spec.1

theorem isMaxOn_uStar3p (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) (uStar3p p q β₁ β₂ β₃) :=
  (exists_isMaxOn_scalarObj3p p q β₁ β₂ β₃).choose_spec.2.1

@[simp, grind =]
theorem scalarObj3p_uStar3p (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    scalarObj3p p q β₁ β₂ β₃ (uStar3p p q β₁ β₂ β₃) = variationalFreeEnergy3p p q β₁ β₂ β₃ :=
  (exists_isMaxOn_scalarObj3p p q β₁ β₂ β₃).choose_spec.2.2

theorem isFixedPoint_uStar3p {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (β₁ β₂ β₃ : ℝ) :
    uStar3p p q β₁ β₂ β₃ =
      Real.exp (2 * β₃ * q * (uStar3p p q β₁ β₂ β₃) ^ (q - 1) +
          2 * β₂ * p * (uStar3p p q β₁ β₂ β₃) ^ (p - 1) + 2 * β₁) /
        (1 + Real.exp (2 * β₃ * q * (uStar3p p q β₁ β₂ β₃) ^ (q - 1) +
          2 * β₂ * p * (uStar3p p q β₁ β₂ β₃) ^ (p - 1) + 2 * β₁)) :=
  isFixedPoint_of_isMaxOn_scalarObj3p hp hq
    ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩
    (isMaxOn_uStar3p p q β₁ β₂ β₃)

theorem logit_uStar3p {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (β₁ β₂ β₃ : ℝ) :
    Real.log (uStar3p p q β₁ β₂ β₃ / (1 - uStar3p p q β₁ β₂ β₃)) -
      2 * β₃ * q * (uStar3p p q β₁ β₂ β₃) ^ (q - 1) -
      2 * β₂ * p * (uStar3p p q β₁ β₂ β₃) ^ (p - 1) = 2 * β₁ := by
  have hfp := (logit_eq_iff (uStar3p_mem_Ioo p q β₁ β₂ β₃)).2
    (isFixedPoint_uStar3p hp hq β₁ β₂ β₃).symm
  linarith

/-- Curvature multiplier `β₃ q(q - 1) u^(q - 2) + β₂ p(p - 1) u^(p - 2)`. -/
def curvCoeff3p (p q : ℕ) (β₂ β₃ u : ℝ) : ℝ :=
  β₃ * q * (q - 1) * u ^ (q - 2) + β₂ * p * (p - 1) * u ^ (p - 2)

theorem curvCoeff3p_def (p q : ℕ) (β₂ β₃ u : ℝ) :
    curvCoeff3p p q β₂ β₃ u =
      β₃ * q * (q - 1) * u ^ (q - 2) + β₂ * p * (p - 1) * u ^ (p - 2) := by
  rfl

/-- Nondegenerate-uniqueness locus `R₃(p, q)` in `(β₁, β₂, β₃) ∈ ℝ × ℝ × ℝ`. -/
def regSet3p (p q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {x | (∀ u ∈ Set.Icc 0 1,
      IsMaxOn (scalarObj3p p q x.1 x.2.1 x.2.2) (Set.Icc 0 1) u →
        u = uStar3p p q x.1 x.2.1 x.2.2) ∧
    uStar3p p q x.1 x.2.1 x.2.2 * (1 - uStar3p p q x.1 x.2.1 x.2.2) *
      (2 * curvCoeff3p p q x.2.1 x.2.2 (uStar3p p q x.1 x.2.1 x.2.2)) < 1}

theorem regSet3p_iff_mem_and_lt {p q : ℕ} (x : ℝ × ℝ × ℝ) :
    x ∈ regSet3p p q ↔
      (∀ u ∈ Set.Icc 0 1,
        IsMaxOn (scalarObj3p p q x.1 x.2.1 x.2.2) (Set.Icc 0 1) u →
          u = uStar3p p q x.1 x.2.1 x.2.2) ∧
      genW (fun t ↦ 2 * curvCoeff3p p q x.2.1 x.2.2 t) (uStar3p p q x.1 x.2.1 x.2.2) < 1 := by
  simp only [regSet3p, Set.mem_ofPred_eq, genW_def]

/-- Phase-transition surface `S = D^{rs}_{β₁,β₂,β₃} \ R₃(p, q)`. -/
def phaseSurface3p (p q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  replicaSymmetricDomain3p \ regSet3p p q

theorem phaseSurface3p_def (p q : ℕ) :
    phaseSurface3p p q = replicaSymmetricDomain3p \ regSet3p p q := by
  rfl

/-- Boundary curve `C₁`: intersection of `S` with `{β₃ = 0}`. -/
def curveC1 (p q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  phaseSurface3p p q ∩ {x | x.2.2 = 0}

theorem curveC1_def (p q : ℕ) :
    curveC1 p q = phaseSurface3p p q ∩ {x | x.2.2 = 0} := by
  rfl

/-- Boundary curve `C₂`: intersection of `S` with `{β₂ = 0}`. -/
def curveC2 (p q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  phaseSurface3p p q ∩ {x | x.2.1 = 0}

theorem curveC2_def (p q : ℕ) :
    curveC2 p q = phaseSurface3p p q ∩ {x | x.2.1 = 0} := by
  rfl

/-- Critical curve `C₃ = paramCurveC3 p q '' [(p - 1) / p, (q - 1) / q]`. -/
def curveC3 (p q : ℕ) : Set (ℝ × ℝ × ℝ) :=
  paramCurveC3 p q '' Set.Icc (((p : ℝ) - 1) / p) (((q : ℝ) - 1) / q)

theorem curveC3_def (p q : ℕ) :
    curveC3 p q = paramCurveC3 p q '' Set.Icc (((p : ℝ) - 1) / p) (((q : ℝ) - 1) / q) := by
  rfl

theorem scalarObj3p_eq_genObj (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    scalarObj3p p q β₁ β₂ β₃ =
      genObj (fun u ↦ 2 * β₃ * u ^ q + 2 * β₂ * u ^ p) (2 * β₁) := by
  ext u
  simp only [scalarObj3p_def, genObj_def]
  ring

theorem hasDerivAt_3p_g {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (β₂ β₃ u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * β₃ * x ^ q + 2 * β₂ * x ^ p)
      (2 * β₃ * q * u ^ (q - 1) + 2 * β₂ * p * u ^ (p - 1)) u := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  have hdq : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * u ^ (q - 1)) u := by
    rw [← hq1]; simpa [hq1] using hasDerivAt_pow (q - 1 + 1) u
  have hdp : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u := by
    rw [← hp1]; simpa [hp1] using hasDerivAt_pow (p - 1 + 1) u
  convert (hdq.const_mul (2 * β₃)).add (hdp.const_mul (2 * β₂)) using 1
  ring

theorem hasDerivAt_3p_g' {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (β₂ β₃ u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * β₃ * q * x ^ (q - 1) + 2 * β₂ * p * x ^ (p - 1))
      (2 * curvCoeff3p p q β₂ β₃ u) u := by
  have hp1 : p - 1 = (p - 2) + 1 := by omega
  have hq1 : q - 1 = (q - 2) + 1 := by omega
  have hdq : HasDerivAt (fun x : ℝ ↦ x ^ (q - 1)) ((q - 1 : ℝ) * u ^ (q - 2)) u := by
    rw [hq1]
    have h := hasDerivAt_pow (q - 2 + 1) u
    have hcast : ((q - 2 + 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
    rw [hcast, Nat.add_sub_cancel] at h
    exact h
  have hdp : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1 : ℝ) * u ^ (p - 2)) u := by
    rw [hp1]
    have h := hasDerivAt_pow (p - 2 + 1) u
    have hcast : ((p - 2 + 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ p)]; push_cast; ring
    rw [hcast, Nat.add_sub_cancel] at h
    exact h
  rw [curvCoeff3p_def]
  convert (hdq.const_mul (2 * β₃ * q)).add (hdp.const_mul (2 * β₂ * p)) using 1
  ring

theorem hasDerivAt_W3p {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (β₂ β₃ u : ℝ) :
    HasDerivAt (fun t ↦ genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) t)
      (2 * β₃ * q * (q - 1) * u ^ (q - 2) * ((q - 1 : ℝ) - q * u) +
        2 * β₂ * p * (p - 1) * u ^ (p - 2) * ((p - 1 : ℝ) - p * u)) u := by
  have hd_term : ∀ (m : ℕ) (hm : 2 ≤ m),
      HasDerivAt (fun x : ℝ ↦ x * (1 - x) * x ^ (m - 2))
        (u ^ (m - 2) * ((m - 1 : ℝ) - m * u)) u := by
    intro m hm
    have h_eq : (fun x : ℝ ↦ x * (1 - x) * x ^ (m - 2)) =
        fun x : ℝ ↦ x ^ (m - 1) - x ^ m := by
      ext x
      have h1 : x * x ^ (m - 2) = x ^ (m - 1) := by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
      have h2 : x ^ 2 * x ^ (m - 2) = x ^ m := by
        rw [← pow_add, show 2 + (m - 2) = m by omega]
      calc x * (1 - x) * x ^ (m - 2) = x * x ^ (m - 2) - x ^ 2 * x ^ (m - 2) := by ring
        _ = x ^ (m - 1) - x ^ m := by rw [h1, h2]
    rw [h_eq]
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (m - 1)) ((m - 1 : ℝ) * u ^ (m - 2)) u := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1]
      have h := hasDerivAt_pow (m - 2 + 1) u
      have hcast : ((m - 2 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; ring
      rw [hcast, Nat.add_sub_cancel] at h
      exact h
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ m) ((m : ℝ) * u ^ (m - 1)) u := by
      have hm0 : m = (m - 1) + 1 := by omega
      have hcast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      simpa [← hm0, hcast] using hasDerivAt_pow (m - 1 + 1) u
    have hpow : u ^ (m - 1) = u * u ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    convert hd1.sub hd2 using 1
    rw [hpow]; ring
  have hW_eq : (fun t ↦ genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) t) =
      fun t ↦ (2 * β₃ * q * (q - 1)) * (t * (1 - t) * t ^ (q - 2)) +
        (2 * β₂ * p * (p - 1)) * (t * (1 - t) * t ^ (p - 2)) := by
    ext t; rw [genW_def, curvCoeff3p_def]; ring
  rw [hW_eq]
  convert ((hd_term q hq).const_mul (2 * β₃ * q * (q - 1))).add
    ((hd_term p hp).const_mul (2 * β₂ * p * (p - 1))) using 1
  ring

lemma pos_params_3p {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    (0 : ℝ) < p ∧ (0 : ℝ) < q ∧ (0 : ℝ) < (p : ℝ) - 1 ∧ (0 : ℝ) < (q : ℝ) - 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hp.trans hpq.le
    linarith
  exact ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩

private theorem neg_quad_of_five_mul {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1)
    (u : ℝ) :
    -((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1) ≤ 0 ∧
      ((p, q) = (2, 9) ∨
        -((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1) < 0) ∧
      (u ≠ 2 / 3 →
        -((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1) < 0) := by
  have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hqp_r : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hq5_r : (q : ℝ) ≤ 5 * p - 1 := by
    have : (q : ℝ) ≤ ((5 * p - 1 : ℕ) : ℝ) := by exact_mod_cast hq5
    rwa [Nat.cast_sub (by omega : 1 ≤ 5 * p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
  have hdisc_id :
      ((p : ℝ) + q + 1) ^ 2 - 8 * p * q =
        -((q : ℝ) - p) * (5 * p - 1 - q) + ((q : ℝ) - (5 * p - 1)) - 4 * p * (p - 2) := by
    ring
  have ht1 : -((q : ℝ) - p) * (5 * p - 1 - q) ≤ 0 := by nlinarith
  have ht2 : (q : ℝ) - (5 * p - 1) ≤ 0 := by linarith
  have ht3 : -4 * (p : ℝ) * (p - 2) ≤ 0 := by nlinarith
  have hdisc_le : ((p : ℝ) + q + 1) ^ 2 - 8 * p * q ≤ 0 := by linarith
  have hsq_id :
      4 * (p : ℝ) * q * (-((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u -
          (p - 1) * (q - 1)) =
        -(2 * (p : ℝ) * q * u - (2 * p * q - p - q - 1)) ^ 2 +
          (((p : ℝ) + q + 1) ^ 2 - 8 * p * q) := by
    ring
  have hpq_pos : 0 < 4 * (p : ℝ) * q := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
    positivity
  have hle0 : -((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1) ≤ 0 := by
    have h4 : 4 * (p : ℝ) * q *
        (-((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1)) ≤ 0 := by
      rw [hsq_id]; linarith [sq_nonneg (2 * (p : ℝ) * q * u - (2 * p * q - p - q - 1))]
    exact nonpos_of_mul_nonpos_right h4 hpq_pos
  have hdisc_lt_of_ne : (p, q) ≠ (2, 9) → ((p : ℝ) + q + 1) ^ 2 - 8 * p * q < 0 := by
    intro hne29
    rcases eq_or_lt_of_le (by omega : 2 ≤ p) with rfl | hp2
    · have hq9 : q < 9 := by
        by_contra! hge
        have : q = 9 := by omega
        exact hne29 (by subst this; rfl)
      have hq8 : (q : ℝ) ≤ 8 := by exact_mod_cast (by omega : q ≤ 8)
      linarith
    · have : (3 : ℝ) ≤ p := by exact_mod_cast hp2
      nlinarith
  refine ⟨hle0, ?_, ?_⟩
  · by_cases h29 : (p, q) = (2, 9)
    · exact Or.inl h29
    · right
      have hdisc_lt := hdisc_lt_of_ne h29
      have h4 : 4 * (p : ℝ) * q *
          (-((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1)) < 0 := by
        rw [hsq_id]; linarith [sq_nonneg (2 * (p : ℝ) * q * u - (2 * p * q - p - q - 1))]
      exact neg_of_mul_neg_right h4 hpq_pos.le
  · intro hne
    by_cases h29 : (p, q) = (2, 9)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h29
      have hsq : 0 < (3 * u - 2) ^ 2 := sq_pos_of_ne_zero (by intro h0; apply hne; linarith)
      norm_num; linarith
    · have hdisc_lt := hdisc_lt_of_ne h29
      have h4 : 4 * (p : ℝ) * q *
          (-((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1)) < 0 := by
        rw [hsq_id]; linarith [sq_nonneg (2 * (p : ℝ) * q * u - (2 * p * q - p - q - 1))]
      exact neg_of_mul_neg_right h4 hpq_pos.le

theorem unimodal_3p_genW {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1)
    {β₂ β₃ : ℝ} (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hne : β₂ ≠ 0 ∨ β₃ ≠ 0) :
    ∃ u_m ∈ Set.Ioo (0 : ℝ) 1,
      StrictMonoOn (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) (Set.Icc 0 u_m) ∧
      StrictAntiOn (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) (Set.Icc u_m 1) ∧
      (∀ u ∈ Set.Ioo 0 u_m, 0 < deriv (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) u) ∧
      (∀ u ∈ Set.Ioo u_m 1, deriv (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)) u < 0) ∧
      ((p : ℝ) - 1) / p ≤ u_m ∧ u_m ≤ ((q : ℝ) - 1) / q := by
  obtain ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩ := pos_params_3p hp hpq
  let W : ℝ → ℝ := genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)
  let A : ℝ := 2 * β₃ * q * (q - 1)
  let B : ℝ := 2 * β₂ * p * (p - 1)
  let W' : ℝ → ℝ := fun u ↦ A * u ^ (q - 2) * ((q - 1 : ℝ) - q * u) +
    B * u ^ (p - 2) * ((p - 1 : ℝ) - p * u)
  have hW_deriv : ∀ u, HasDerivAt W (W' u) u := fun u ↦ by
    simpa [W, W', A, B, mul_assoc] using hasDerivAt_W3p hp (hp.trans hpq.le) β₂ β₃ u
  have hW_cont : Continuous W := Differentiable.continuous fun x ↦ (hW_deriv x).differentiableAt
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  let up : ℝ := ((p : ℝ) - 1) / p
  let uq : ℝ := ((q : ℝ) - 1) / q
  have hup_ioo : up ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hp1_pos hp_pos, (div_lt_one hp_pos).2 (by linarith)⟩
  have huq_ioo : uq ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hq1_pos hq_pos, (div_lt_one hq_pos).2 (by linarith)⟩
  have hup_lt_uq : up < uq := by
    dsimp [up, uq]
    have hpq_r : (p : ℝ) < q := by exact_mod_cast hpq
    rw [div_lt_div_iff₀ hp_pos hq_pos]
    nlinarith
  by_cases hβ₃_zero : β₃ = 0
  · subst hβ₃_zero
    have hβ₂_pos : 0 < β₂ := lt_of_le_of_ne hβ₂ (hne.resolve_right (fun h ↦ h rfl)).symm
    have hB_pos : 0 < B := by positivity
    have hpos_left : ∀ u ∈ Set.Ioo 0 up, 0 < deriv W u := fun u hu ↦ by
      rw [(hW_deriv u).deriv]
      dsimp only [W', A]; simp only [mul_zero, zero_mul, zero_add]
      have hpu : 0 < (p - 1 : ℝ) - p * u := by
        have h1 : u < ((p : ℝ) - 1) / p := hu.2
        have := (lt_div_iff₀ hp_pos).1 h1; linarith
      exact mul_pos (mul_pos hB_pos (pow_pos hu.1 _)) hpu
    have hneg_right : ∀ u ∈ Set.Ioo up 1, deriv W u < 0 := fun u hu ↦ by
      rw [(hW_deriv u).deriv]
      dsimp only [W', A]; simp only [mul_zero, zero_mul, zero_add]
      have hpu : (p - 1 : ℝ) - p * u < 0 := by
        have h1 : ((p : ℝ) - 1) / p < u := hu.1
        have := (div_lt_iff₀ hp_pos).1 h1; linarith
      exact mul_neg_of_pos_of_neg (mul_pos hB_pos (pow_pos (hup_ioo.1.trans hu.1) _)) hpu
    refine ⟨up, hup_ioo,
      strictMonoOn_of_deriv_pos (convex_Icc 0 up) hW_cont.continuousOn
        (by simpa [interior_Icc] using hpos_left),
      strictAntiOn_of_deriv_neg (convex_Icc up 1) hW_cont.continuousOn
        (by simpa [interior_Icc] using hneg_right),
      hpos_left, hneg_right, le_rfl, hup_lt_uq.le⟩
  · by_cases hβ₂_zero : β₂ = 0
    · subst hβ₂_zero
      have hβ₃_pos : 0 < β₃ := lt_of_le_of_ne hβ₃ (Ne.symm hβ₃_zero)
      have hA_pos : 0 < A := by positivity
      have hpos_left : ∀ u ∈ Set.Ioo 0 uq, 0 < deriv W u := fun u hu ↦ by
        rw [(hW_deriv u).deriv]
        dsimp only [W', B]; simp only [mul_zero, zero_mul, add_zero]
        have hqu : 0 < (q - 1 : ℝ) - q * u := by
          have h1 : u < ((q : ℝ) - 1) / q := hu.2
          have := (lt_div_iff₀ hq_pos).1 h1; linarith
        exact mul_pos (mul_pos hA_pos (pow_pos hu.1 _)) hqu
      have hneg_right : ∀ u ∈ Set.Ioo uq 1, deriv W u < 0 := fun u hu ↦ by
        rw [(hW_deriv u).deriv]
        dsimp only [W', B]; simp only [mul_zero, zero_mul, add_zero]
        have hqu : (q - 1 : ℝ) - q * u < 0 := by
          have h1 : ((q : ℝ) - 1) / q < u := hu.1
          have := (div_lt_iff₀ hq_pos).1 h1; linarith
        exact mul_neg_of_pos_of_neg (mul_pos hA_pos (pow_pos (huq_ioo.1.trans hu.1) _)) hqu
      refine ⟨uq, huq_ioo,
        strictMonoOn_of_deriv_pos (convex_Icc 0 uq) hW_cont.continuousOn
          (by simpa [interior_Icc] using hpos_left),
        strictAntiOn_of_deriv_neg (convex_Icc uq 1) hW_cont.continuousOn
          (by simpa [interior_Icc] using hneg_right),
        hpos_left, hneg_right, hup_lt_uq.le, le_rfl⟩
    · have hβ₂_pos : 0 < β₂ := lt_of_le_of_ne hβ₂ (Ne.symm hβ₂_zero)
      have hβ₃_pos : 0 < β₃ := lt_of_le_of_ne hβ₃ (Ne.symm hβ₃_zero)
      have hA_pos : 0 < A := by positivity
      have hB_pos : 0 < B := by positivity
      have hW'_up : 0 < W' up := by
        have hp_eq : (p - 1 : ℝ) - p * up = 0 := by dsimp [up]; field_simp [hp_pos.ne']; ring
        have hq_pos' : 0 < (q - 1 : ℝ) - q * up := by
          have h1 : up < ((q : ℝ) - 1) / q := hup_lt_uq
          have := (lt_div_iff₀ hq_pos).1 h1; linarith
        dsimp [W']; rw [hp_eq, mul_zero, add_zero]
        exact mul_pos (mul_pos hA_pos (pow_pos hup_ioo.1 _)) hq_pos'
      have hW'_uq : W' uq < 0 := by
        have hq_eq : (q - 1 : ℝ) - q * uq = 0 := by dsimp [uq]; field_simp [hq_pos.ne']; ring
        have hp_neg' : (p - 1 : ℝ) - p * uq < 0 := by
          have h1 : ((p : ℝ) - 1) / p < uq := hup_lt_uq
          have := (div_lt_iff₀ hp_pos).1 h1; linarith
        dsimp [W']; rw [hq_eq, mul_zero, zero_add]
        exact mul_neg_of_pos_of_neg (mul_pos hB_pos (pow_pos huq_ioo.1 _)) hp_neg'
      have hW'_cont : Continuous W' := by dsimp [W']; fun_prop
      obtain ⟨u_m, hum_icc, hum_eq⟩ := intermediate_value_Icc' hup_lt_uq.le hW'_cont.continuousOn
        ⟨hW'_uq.le, hW'_up.le⟩
      have hum_mid : u_m ∈ Set.Ioo up uq :=
        ⟨lt_of_le_of_ne hum_icc.1 (by rintro rfl; linarith),
         lt_of_le_of_ne hum_icc.2 (by rintro rfl; linarith)⟩
      have hum_ioo : u_m ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hup_ioo.1.trans hum_mid.1, hum_mid.2.trans huq_ioo.2⟩
      let R : ℝ → ℝ :=
        fun u ↦ u ^ (q - p) * ((q - 1 : ℝ) - q * u) / ((p : ℝ) * u - (p - 1 : ℝ))
      have hR_cont : ContinuousOn R (Set.Ioc up uq) := by
        intro u hu
        have hden : (p : ℝ) * u - (p - 1 : ℝ) ≠ 0 := by
          have h1 : ((p : ℝ) - 1) / p < u := hu.1
          have := (div_lt_iff₀ hp_pos).1 h1; linarith
        dsimp [R]; fun_prop (disch := assumption)
      have hR_deriv : ∀ u ∈ Set.Ioo up uq, HasDerivAt R
          ((u ^ (q - p - 1) * ((q : ℝ) - p) *
            (-((p : ℝ) * q) * u ^ 2 + (2 * p * q - p - q - 1) * u - (p - 1) * (q - 1))) /
            ((p : ℝ) * u - (p - 1 : ℝ)) ^ 2) u := by
        intro u hu
        have hden : (p : ℝ) * u - (p - 1 : ℝ) ≠ 0 := by
          have h1 : ((p : ℝ) - 1) / p < u := hu.1
          have := (div_lt_iff₀ hp_pos).1 h1; linarith
        have hqp1 : q - p - 1 + 1 = q - p := Nat.sub_add_cancel (by omega)
        have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (q - p))
            (((q : ℝ) - p) * u ^ (q - p - 1)) u := by
          rw [← hqp1]
          have h := hasDerivAt_pow (q - p - 1 + 1) u
          have hcast : ((q - p - 1 + 1 : ℕ) : ℝ) = (q : ℝ) - p := by
            rw [hqp1, Nat.cast_sub hpq.le]
          rw [hcast] at h
          exact h
        have hd_lin : HasDerivAt (fun x : ℝ ↦ (q - 1 : ℝ) - q * x) (-q) u := by
          convert (hasDerivAt_const u ((q : ℝ) - 1)).sub
            ((hasDerivAt_id u).const_mul (q : ℝ)) using 1
          · ext x; simp
          · ring
        have hd_num : HasDerivAt (fun x : ℝ ↦ x ^ (q - p) * ((q - 1 : ℝ) - q * x))
            ((((q : ℝ) - p) * u ^ (q - p - 1)) * ((q - 1 : ℝ) - q * u) +
              u ^ (q - p) * (-q)) u := hd_pow.mul hd_lin
        have hd_den : HasDerivAt (fun x : ℝ ↦ (p : ℝ) * x - (p - 1 : ℝ)) p u := by
          simpa using ((hasDerivAt_id u).const_mul (p : ℝ)).sub_const ((p : ℝ) - 1)
        convert hd_num.div hd_den hden using 1
        have hupow : u ^ (q - p) = u * u ^ (q - p - 1) := by rw [← pow_succ', hqp1]
        rw [hupow]; ring
      have hR_anti : StrictAntiOn R (Set.Ioc up uq) := by
        intro x hx y hy hxy
        have hsub : Set.Icc x y ⊆ Set.Ioc up uq := fun t ht ↦
          ⟨hx.1.trans_le ht.1, le_trans ht.2 hy.2⟩
        refine strictAntiOn_Icc_of_deriv_neg_off_pt (2 / 3) (hR_cont.mono hsub)
          (fun t ht hne_23 ↦ ?_) (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
        have ht_up_uq : up < t ∧ t < uq := ⟨hx.1.trans ht.1, lt_of_lt_of_le ht.2 hy.2⟩
        rw [(hR_deriv t ht_up_uq).deriv]
        have ht_pos : 0 < t := hup_ioo.1.trans ht_up_uq.1
        have hden_pos : 0 < ((p : ℝ) * t - (p - 1 : ℝ)) ^ 2 := by
          have h1 : ((p : ℝ) - 1) / p < t := ht_up_uq.1
          have := (div_lt_iff₀ hp_pos).1 h1
          exact sq_pos_of_ne_zero (by linarith)
        have hqp_pos : (0 : ℝ) < (q : ℝ) - p := by
          have : (p : ℝ) < q := by exact_mod_cast hpq
          linarith
        have hm_neg := (neg_quad_of_five_mul hp hpq hq5 t).2.2 hne_23
        refine div_neg_of_neg_of_pos ?_ hden_pos
        exact mul_neg_of_pos_of_neg (mul_pos (pow_pos ht_pos _) hqp_pos) hm_neg
      have hW'_fac : ∀ u ∈ Set.Ioo up uq,
          W' u = B * u ^ (p - 2) * ((p : ℝ) * u - (p - 1 : ℝ)) * ((A / B) * R u - 1) := by
        intro u hu
        have hpow : u ^ (q - 2) = u ^ (p - 2) * u ^ (q - p) := by
          rw [← pow_add, show (p - 2) + (q - p) = q - 2 by omega]
        have hden : (p : ℝ) * u - (p - 1 : ℝ) ≠ 0 := by
          have h1 : ((p : ℝ) - 1) / p < u := hu.1
          have := (div_lt_iff₀ hp_pos).1 h1; linarith
        dsimp [W', R]; rw [hpow]
        have h1 : ((p : ℝ) * u - (p - 1 : ℝ)) * (u ^ (q - p) * ((q - 1 : ℝ) - q * u) /
            ((p : ℝ) * u - (p - 1 : ℝ))) = u ^ (q - p) * ((q - 1 : ℝ) - q * u) :=
          mul_div_cancel₀ _ hden
        calc A * (u ^ (p - 2) * u ^ (q - p)) * ((q - 1 : ℝ) - q * u) +
              B * u ^ (p - 2) * ((p - 1 : ℝ) - p * u)
            = (B * (A / B)) * (u ^ (p - 2) * u ^ (q - p)) * ((q - 1 : ℝ) - q * u) +
              B * u ^ (p - 2) * ((p - 1 : ℝ) - p * u) := by
              rw [mul_div_cancel₀ A hB_pos.ne']
          _ = B * u ^ (p - 2) * ((A / B) * (((p : ℝ) * u - (p - 1 : ℝ)) *
                (u ^ (q - p) * ((q - 1 : ℝ) - q * u) / ((p : ℝ) * u - (p - 1 : ℝ)))) -
                ((p : ℝ) * u - (p - 1 : ℝ))) := by
              rw [h1]; ring
          _ = B * u ^ (p - 2) * ((p : ℝ) * u - (p - 1 : ℝ)) *
                ((A / B) * (u ^ (q - p) * ((q - 1 : ℝ) - q * u) /
                  ((p : ℝ) * u - (p - 1 : ℝ))) - 1) := by ring
      have hRm : (A / B) * R u_m = 1 := by
        have h0 := hum_eq
        rw [hW'_fac u_m hum_mid] at h0
        have hden : 0 < (p : ℝ) * u_m - (p - 1 : ℝ) := by
          have h1 : ((p : ℝ) - 1) / p < u_m := hum_mid.1
          have := (div_lt_iff₀ hp_pos).1 h1; linarith
        have hpre : B * u_m ^ (p - 2) * ((p : ℝ) * u_m - (p - 1 : ℝ)) ≠ 0 :=
          (mul_pos (mul_pos hB_pos (pow_pos hum_ioo.1 _)) hden).ne'
        rcases mul_eq_zero.1 h0 with hbad | hok
        · exact absurd hbad hpre
        · linarith
      have hpos_left : ∀ u ∈ Set.Ioo 0 u_m, 0 < deriv W u := fun u hu ↦ by
        rw [(hW_deriv u).deriv]
        rcases le_or_gt u up with hle_p | hgt_p
        · have hpu : 0 ≤ (p - 1 : ℝ) - p * u := by
            have h1 : u ≤ ((p : ℝ) - 1) / p := hle_p
            have := (le_div_iff₀ hp_pos).1 h1; linarith
          have hqu : 0 < (q - 1 : ℝ) - q * u := by
            have h1 : u < ((q : ℝ) - 1) / q := hle_p.trans_lt hup_lt_uq
            have := (lt_div_iff₀ hq_pos).1 h1; linarith
          have h1 : 0 < A * u ^ (q - 2) * ((q - 1 : ℝ) - q * u) :=
            mul_pos (mul_pos hA_pos (pow_pos hu.1 _)) hqu
          have h2 : 0 ≤ B * u ^ (p - 2) * ((p - 1 : ℝ) - p * u) :=
            mul_nonneg (mul_nonneg hB0 (pow_nonneg hu.1.le _)) hpu
          dsimp [W']; linarith
        · have hu_mid : u ∈ Set.Ioo up uq := ⟨hgt_p, hu.2.trans hum_mid.2⟩
          rw [hW'_fac u hu_mid]
          have hR_gt : R u_m < R u :=
            hR_anti ⟨hgt_p, (hu.2.trans hum_mid.2).le⟩ ⟨hum_mid.1, hum_mid.2.le⟩ hu.2
          have hden : 0 < (p : ℝ) * u - (p - 1 : ℝ) := by
            have h1 : ((p : ℝ) - 1) / p < u := hgt_p
            have := (div_lt_iff₀ hp_pos).1 h1; linarith
          have hpre : 0 < B * u ^ (p - 2) * ((p : ℝ) * u - (p - 1 : ℝ)) :=
            mul_pos (mul_pos hB_pos (pow_pos hu.1 _)) hden
          have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
          exact mul_pos hpre (by nlinarith)
      have hneg_right : ∀ u ∈ Set.Ioo u_m 1, deriv W u < 0 := fun u hu ↦ by
        rw [(hW_deriv u).deriv]
        rcases le_or_gt uq u with hge_q | hlt_q
        · have hqu : (q - 1 : ℝ) - q * u ≤ 0 := by
            have h1 : ((q : ℝ) - 1) / q ≤ u := hge_q
            have := (div_le_iff₀ hq_pos).1 h1; linarith
          have hpu : (p - 1 : ℝ) - p * u < 0 := by
            have h1 : ((p : ℝ) - 1) / p < u := hup_lt_uq.trans_le hge_q
            have := (div_lt_iff₀ hp_pos).1 h1; linarith
          have h1 : A * u ^ (q - 2) * ((q - 1 : ℝ) - q * u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg hA0 (pow_nonneg (huq_ioo.1.trans_le hge_q).le _)) hqu
          have h2 : B * u ^ (p - 2) * ((p - 1 : ℝ) - p * u) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hB_pos (pow_pos (huq_ioo.1.trans_le hge_q) _)) hpu
          dsimp [W']; linarith
        · have hu_mid : u ∈ Set.Ioo up uq := ⟨hum_mid.1.trans hu.1, hlt_q⟩
          rw [hW'_fac u hu_mid]
          have hR_lt : R u < R u_m :=
            hR_anti ⟨hum_mid.1, hum_mid.2.le⟩ ⟨hum_mid.1.trans hu.1, hlt_q.le⟩ hu.1
          have hden : 0 < (p : ℝ) * u - (p - 1 : ℝ) := by
            have h1 : ((p : ℝ) - 1) / p < u := hu_mid.1
            have := (div_lt_iff₀ hp_pos).1 h1; linarith
          have hpre : 0 < B * u ^ (p - 2) * ((p : ℝ) * u - (p - 1 : ℝ)) :=
            mul_pos (mul_pos hB_pos (pow_pos (hum_ioo.1.trans hu.1) _)) hden
          have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
          exact mul_neg_of_pos_of_neg hpre (by nlinarith)
      refine ⟨u_m, hum_ioo,
        strictMonoOn_of_deriv_pos (convex_Icc 0 u_m) hW_cont.continuousOn
          (by simpa [interior_Icc] using hpos_left),
        strictAntiOn_of_deriv_neg (convex_Icc u_m 1) hW_cont.continuousOn
          (by simpa [interior_Icc] using hneg_right),
        hpos_left, hneg_right, hum_icc.1, hum_icc.2⟩

/-- Peak normalized curvature `sup_{u ∈ [0, 1]} 2 * u * (1 - u) * curvCoeff3p p q β₂ β₃ u`. -/
def peakCurv3p (p q : ℕ) (β₂ β₃ : ℝ) : ℝ :=
  sSup (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) '' Set.Icc 0 1)

theorem peakCurv3p_def (p q : ℕ) (β₂ β₃ : ℝ) :
    peakCurv3p p q β₂ β₃ = sSup (genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) '' Set.Icc 0 1) := by
  rfl

theorem peakCurv3p_zero_zero (p q : ℕ) : peakCurv3p p q 0 0 = 0 := by
  have him : genW (fun x ↦ 2 * curvCoeff3p p q 0 0 x) '' Set.Icc 0 1 = {(0 : ℝ)} := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, genW_def, curvCoeff3p_def]
    constructor
    · rintro ⟨u, _, rfl⟩; ring
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  rw [peakCurv3p_def, him, csSup_singleton]

theorem peakCurv3p_eq_of_ne_zero {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1)
    {β₂ β₃ : ℝ} (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hne : β₂ ≠ 0 ∨ β₃ ≠ 0) :
    ∃ u_m ∈ Set.Ioo (0 : ℝ) 1,
      peakCurv3p p q β₂ β₃ = genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u_m ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ u_m →
        genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u < peakCurv3p p q β₂ β₃) ∧
      ((p : ℝ) - 1) / p ≤ u_m ∧ u_m ≤ ((q : ℝ) - 1) / q := by
  obtain ⟨u_m, hum, hmono, hanti, _, _, h1, h2⟩ :=
    unimodal_3p_genW hp hpq hq5 hβ₂ hβ₃ hne
  let W : ℝ → ℝ := genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x)
  have hmax_lt : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ u_m → W u < W u_m := by
    intro u hu hne_u
    rcases lt_or_gt_of_ne hne_u with hlt | hgt
    · exact hmono ⟨hu.1, hlt.le⟩ ⟨hum.1.le, le_rfl⟩ hlt
    · exact hanti ⟨le_rfl, hum.2.le⟩ ⟨hgt.le, hu.2⟩ hgt
  have hcont : ContinuousOn W (Set.Icc 0 1) := by
    dsimp [W]
    rw [show genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) =
        fun t ↦ t * (1 - t) * (2 * curvCoeff3p p q β₂ β₃ t) by ext t; rw [genW_def]]
    unfold curvCoeff3p; fun_prop
  have hum_icc : u_m ∈ Set.Icc (0 : ℝ) 1 := ⟨hum.1.le, hum.2.le⟩
  have hsup : peakCurv3p p q β₂ β₃ = W u_m := by
    rw [peakCurv3p_def]
    refine le_antisymm (csSup_le (Nonempty.image _ ⟨u_m, hum_icc⟩) ?_)
      (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove (mem_image_of_mem _ hum_icc))
    rintro _ ⟨u, hu, rfl⟩
    by_cases heq : u = u_m
    · rw [heq]
    · exact (hmax_lt u hu heq).le
  exact ⟨u_m, hum, hsup, fun u hu hneu ↦ hsup.symm ▸ hmax_lt u hu hneu, h1, h2⟩

/-- Projection domain of `phaseSurface3p p q` onto `(β₂, β₃) ∈ [0, ∞)²`. -/
def surfaceDom3p (p q : ℕ) : Set (ℝ × ℝ) :=
  {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ 1 ≤ peakCurv3p p q y.1 y.2}

/-- On `p = q = 2`, the interval `[(p - 1) / p, (q - 1) / q]` collapses to the singleton `{1 / 2}`,
while `phaseSurface3p 2 2` contains the continuum segment `{(-1, t, 1 - t) | t ∈ [0, 1]}`. -/
theorem subsingleton_image_Icc_of_eq (p : ℕ) (f : ℝ → ℝ × ℝ × ℝ) :
    (f '' Set.Icc (((p : ℝ) - 1) / p) (((p : ℝ) - 1) / p)).Subsingleton := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have huv : u = v := le_antisymm (hu.2.trans hv.1) (hv.2.trans hu.1)
  rw [huv]

theorem mem_phaseSurface3p_two_two_segment {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (-1, t, 1 - t) ∈ phaseSurface3p 2 2 := by
  have hdom : (-1, t, 1 - t) ∈ replicaSymmetricDomain3p := ⟨ht.1, sub_nonneg.2 ht.2⟩
  refine ⟨hdom, fun hreg ↦ ?_⟩
  rw [regSet3p_iff_mem_and_lt] at hreg
  have hnd := hreg.2
  rw [genW_def, curvCoeff3p_def] at hnd
  have hu := uStar3p_mem_Ioo 2 2 (-1) t (1 - t)
  have hfp := logit_uStar3p (p := 2) (q := 2) (by norm_num) (by norm_num) (-1) t (1 - t)
  have hlog_eq : Real.log (uStar3p 2 2 (-1) t (1 - t) / (1 - uStar3p 2 2 (-1) t (1 - t))) =
      4 * uStar3p 2 2 (-1) t (1 - t) - 2 := by
    norm_num at hfp
    linarith
  have hhalf : uStar3p 2 2 (-1) t (1 - t) = 1 / 2 := by
    let ψ : ℝ → ℝ := fun u ↦ Real.log (u / (1 - u)) - 4 * u
    have hψ_mono : StrictMonoOn ψ (Set.Ioo 0 1) := by
      refine strictMonoOn_Ioo_of_deriv_pos_off_pt (1 / 2) ?_ (fun u hu hne ↦ ?_)
      · intro u hu
        have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
        exact (((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1u).log
          (div_ne_zero hu.1.ne' h1u)).sub
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
      · have hd : HasDerivAt ψ (1 / (u * (1 - u)) - 4) u :=
          (hasDerivAt_logit hu).sub (by simpa using (hasDerivAt_id u).const_mul (4 : ℝ))
        rw [hd.deriv]
        have hsq : 0 < (u - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
        have hden : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu.2)
        have hnum : 0 < 1 - 4 * u * (1 - u) := by
          linarith [show 1 - 4 * u * (1 - u) = 4 * (u - 1 / 2) ^ 2 by ring]
        rw [sub_pos, lt_div_iff₀ hden]
        linarith
    have hval1 : ψ (uStar3p 2 2 (-1) t (1 - t)) = -2 := by dsimp [ψ]; linarith
    have hval2 : ψ (1 / 2) = -2 := by
      dsimp [ψ]
      rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one]
      norm_num
    exact hψ_mono.injOn hu (by norm_num) (hval1.trans hval2.symm)
  rw [hhalf] at hnd
  norm_num at hnd
  linarith

theorem isOpen_regSet3p_and_continuousAt (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsOpen (regSet3p p q) ∧
      ∀ x ∈ regSet3p p q, ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2) x := by
  have hall : ∀ x ∈ regSet3p p q,
      ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ uStar3p p q z.1 z.2.1 z.2.2) x ∧
        ∀ᶠ z in 𝓝 x, z ∈ regSet3p p q := by
    intro x hx
    rw [regSet3p_iff_mem_and_lt] at hx
    rcases hx with ⟨huniq, hnd⟩
    let P : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun z u ↦ z.2.2 * u ^ q + z.2.1 * u ^ p + z.1 * u
    let P₁ : (ℝ × ℝ × ℝ) → ℝ → ℝ :=
      fun z u ↦ z.2.2 * q * u ^ (q - 1) + z.2.1 * p * u ^ (p - 1) + z.1
    let P₂ : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun z u ↦ curvCoeff3p p q z.2.1 z.2.2 u
    have hP₁ : ∀ z u, HasDerivAt (P z) (P₁ z u) u := fun z u ↦ by
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      have hdq : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * u ^ (q - 1)) u := by
        rw [← hq1]; simpa [hq1] using hasDerivAt_pow (q - 1 + 1) u
      have hdp : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * u ^ (p - 1)) u := by
        rw [← hp1]; simpa [hp1] using hasDerivAt_pow (p - 1 + 1) u
      dsimp only [P, P₁]
      convert ((hdq.const_mul z.2.2).add (hdp.const_mul z.2.1)).add
        ((hasDerivAt_id u).const_mul z.1) using 1
      · ext t; simp
      · ring
    have hP₂ : ∀ z u, HasDerivAt (P₁ z) (P₂ z u) u := fun z u ↦ by
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      have hdq : HasDerivAt (fun t : ℝ ↦ t ^ (q - 1)) ((q - 1 : ℝ) * u ^ (q - 2)) u := by
        have hcast : ((q - 2 + 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
        simpa [hq1, hcast] using hasDerivAt_pow (q - 2 + 1) u
      have hdp : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1 : ℝ) * u ^ (p - 2)) u := by
        have hcast : ((p - 2 + 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ p)]; push_cast; ring
        simpa [hp1, hcast] using hasDerivAt_pow (p - 2 + 1) u
      dsimp only [P₁, P₂]; rw [curvCoeff3p_def]
      convert ((hdq.const_mul (z.2.2 * q)).add (hdp.const_mul (z.2.1 * p))).add
        (hasDerivAt_const u z.1) using 1
      ring
    have hP₂_cont : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ ↦ P₂ w.1 w.2 := by
      dsimp [P₂]; unfold curvCoeff3p; fun_prop
    have hLip : ∀ z, ∀ u ∈ Set.Icc (0 : ℝ) 1, |P z u - P x u| ≤ 3 * dist z x := by
      intro z u hu
      have hd1 : |z.1 - x.1| ≤ dist z x := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      have hd2 : |z.2.1 - x.2.1| ≤ dist z x := by
        rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
      have hd3 : |z.2.2 - x.2.2| ≤ dist z x := by
        rw [← Real.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      have huq : |u ^ q| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hu.1 q)]; exact pow_le_one₀ hu.1 hu.2
      have hup : |u ^ p| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hu.1 p)]; exact pow_le_one₀ hu.1 hu.2
      have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
      have hsub : P z u - P x u =
          (z.2.2 - x.2.2) * u ^ q + (z.2.1 - x.2.1) * u ^ p + (z.1 - x.1) * u := by
        dsimp [P]; ring
      rw [hsub]
      calc |(z.2.2 - x.2.2) * u ^ q + (z.2.1 - x.2.1) * u ^ p + (z.1 - x.1) * u|
          ≤ |(z.2.2 - x.2.2) * u ^ q + (z.2.1 - x.2.1) * u ^ p| + |(z.1 - x.1) * u| :=
            abs_add_le _ _
        _ ≤ |(z.2.2 - x.2.2) * u ^ q| + |(z.2.1 - x.2.1) * u ^ p| + |(z.1 - x.1) * u| := by
            linarith [abs_add_le ((z.2.2 - x.2.2) * u ^ q) ((z.2.1 - x.2.1) * u ^ p)]
        _ = |z.2.2 - x.2.2| * |u ^ q| + |z.2.1 - x.2.1| * |u ^ p| + |z.1 - x.1| * |u| := by
            simp [abs_mul]
        _ ≤ dist z x * 1 + dist z x * 1 + dist z x * 1 := by gcongr
        _ = 3 * dist z x := by ring
    have h_eq : ∀ z, (fun t ↦ P z t - (1 / 2) * binaryNegEntropy t) =
        scalarObj3p p q z.1 z.2.1 z.2.2 := by
      intro z; ext t; rw [scalarObj3p_def]
    have huniq' : ∀ u ∈ Set.Icc 0 1,
        IsMaxOn (fun t ↦ P x t - (1 / 2) * binaryNegEntropy t) (Set.Icc 0 1) u →
          u = uStar3p p q x.1 x.2.1 x.2.2 := by
      simpa only [h_eq x] using huniq
    have hnd' : uStar3p p q x.1 x.2.1 x.2.2 * (1 - uStar3p p q x.1 x.2.1 x.2.2) *
        (2 * P₂ x (uStar3p p q x.1 x.2.1 x.2.2)) < 1 := by
      dsimp [P₂]; rwa [genW_def] at hnd
    obtain ⟨_, hcont, hev⟩ := eventually_uniq_nondegen_and_continuousAt x hP₁ hP₂
      hP₂_cont (by norm_num : (0 : ℝ) < 3) hLip (uStar3p_mem_Ioo p q x.1 x.2.1 x.2.2) huniq' hnd'
      (fun z ↦ ⟨(uStar3p_mem_Ioo p q z.1 z.2.1 z.2.2).1.le,
        (uStar3p_mem_Ioo p q z.1 z.2.1 z.2.2).2.le⟩)
      (fun z ↦ by simpa only [h_eq z] using isMaxOn_uStar3p p q z.1 z.2.1 z.2.2)
    refine ⟨hcont, hev.mono fun z ⟨huz, _, hndz⟩ ↦ ?_⟩
    rw [regSet3p_iff_mem_and_lt]
    refine ⟨by simpa only [h_eq z] using huz, ?_⟩
    dsimp [P₂] at hndz; rwa [genW_def]
  exact ⟨isOpen_iff_mem_nhds.2 fun x hx ↦ (hall x hx).2, fun x hx ↦ (hall x hx).1⟩

/-- Openness of `regSet3p p q` (hence `D^{rs}_{β₁,β₂,β₃} \ S` is open in `D^{rs}`). -/
theorem isOpen_regSet3p {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsOpen (regSet3p p q) :=
  (isOpen_regSet3p_and_continuousAt p q hp hq).1

private theorem phaseSurface3p_of_peak_lt_one {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) {β₂ β₃ : ℝ} (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hlt : peakCurv3p p q β₂ β₃ < 1) (β₁ : ℝ) :
    (β₁, β₂, β₃) ∈ regSet3p p q := by
  rw [regSet3p_iff_mem_and_lt]
  by_cases hne : β₂ ≠ 0 ∨ β₃ ≠ 0
  · obtain ⟨u_m, _, hsup, hlt_off, _⟩ := peakCurv3p_eq_of_ne_zero hp hpq hq5 hβ₂ hβ₃ hne
    have hW_lt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ u_m →
        genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u < 1 := fun u hu hneu ↦
      (hlt_off u ⟨hu.1.le, hu.2.le⟩ hneu).trans hlt
    have huniq := (strictConcaveOn_and_uniq_of_genW_lt_one_off_pt
      (hasDerivAt_3p_g hp (hp.trans hpq.le) β₂ β₃)
      (hasDerivAt_3p_g' hp (hp.trans hpq.le) β₂ β₃) u_m hW_lt (2 * β₁)).2
    have hu_star := uStar3p_mem_Ioo p q β₁ β₂ β₃
    have hW_star : genW (fun t ↦ 2 * curvCoeff3p p q β₂ β₃ t) (uStar3p p q β₁ β₂ β₃) < 1 := by
      by_cases heq : uStar3p p q β₁ β₂ β₃ = u_m
      · rwa [heq, ← hsup]
      · exact hW_lt _ hu_star heq
    refine ⟨fun u hu hmu ↦ huniq u hu (uStar3p p q β₁ β₂ β₃)
      ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩
      (by rwa [← scalarObj3p_eq_genObj])
      (by rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ β₂ β₃), hW_star⟩
  · push Not at hne
    rcases hne with ⟨rfl, rfl⟩
    have hW0 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ 1 / 2 →
        genW (fun x ↦ 2 * curvCoeff3p p q 0 0 x) u < 1 := fun u _ _ ↦ by
      rw [genW_def, curvCoeff3p_def]; norm_num
    have huniq := (strictConcaveOn_and_uniq_of_genW_lt_one_off_pt
      (hasDerivAt_3p_g hp (hp.trans hpq.le) 0 0)
      (hasDerivAt_3p_g' hp (hp.trans hpq.le) 0 0) (1 / 2) hW0 (2 * β₁)).2
    refine ⟨fun u hu hmu ↦ huniq u hu (uStar3p p q β₁ 0 0)
      ⟨(uStar3p_mem_Ioo p q β₁ 0 0).1.le, (uStar3p_mem_Ioo p q β₁ 0 0).2.le⟩
      (by rwa [← scalarObj3p_eq_genObj])
      (by rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ 0 0), ?_⟩
    rw [genW_def, curvCoeff3p_def]; norm_num

private theorem existsUnique_phaseSurface3p_of_mem_surfaceDom {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) {β₂ β₃ : ℝ} (hy : (β₂, β₃) ∈ surfaceDom3p p q) :
    ∃! β₁ : ℝ, (β₁, β₂, β₃) ∈ phaseSurface3p p q := by
  rcases hy with ⟨hβ₂, hβ₃, hpeak⟩
  have hne : β₂ ≠ 0 ∨ β₃ ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [h0.1, h0.2, peakCurv3p_zero_zero] at hpeak
    linarith
  obtain ⟨u_m, hum, hsup, hlt_off, _⟩ := peakCurv3p_eq_of_ne_zero hp hpq hq5 hβ₂ hβ₃ hne
  let g : ℝ → ℝ := fun u ↦ 2 * β₃ * u ^ q + 2 * β₂ * u ^ p
  let g' : ℝ → ℝ := fun u ↦ 2 * β₃ * q * u ^ (q - 1) + 2 * β₂ * p * u ^ (p - 1)
  let g'' : ℝ → ℝ := fun u ↦ 2 * curvCoeff3p p q β₂ β₃ u
  have hg := hasDerivAt_3p_g hp (hp.trans hpq.le) β₂ β₃
  have hg' := hasDerivAt_3p_g' hp (hp.trans hpq.le) β₂ β₃
  have hmem_iff : ∀ β₁ : ℝ, (β₁, β₂, β₃) ∈ phaseSurface3p p q ↔
      ¬ ((∀ u ∈ Set.Icc 0 1, IsMaxOn (genObj g (2 * β₁)) (Set.Icc 0 1) u →
          u = uStar3p p q β₁ β₂ β₃) ∧
        genW g'' (uStar3p p q β₁ β₂ β₃) < 1) := by
    intro β₁
    rw [phaseSurface3p, Set.mem_sdiff, regSet3p_iff_mem_and_lt]
    have hdom : (β₁, β₂, β₃) ∈ replicaSymmetricDomain3p := ⟨hβ₂, hβ₃⟩
    simp only [hdom, true_and, scalarObj3p_eq_genObj]
    rfl
  rcases eq_or_lt_of_le hpeak with heq1 | hgt1
  · have hW_m : genW g'' u_m = 1 := by rw [← hsup, ← heq1]
    have hW_lt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ u_m → genW g'' u < 1 := fun u hu hneu ↦ by
      rw [heq1]; exact hlt_off u ⟨hu.1.le, hu.2.le⟩ hneu
    let β₁₀ : ℝ := (1 / 2) * genPsi g' u_m
    have h_max_um : IsMaxOn (genObj g (2 * β₁₀)) (Set.Icc 0 1) u_m := by
      obtain ⟨u_x, hu_x, hm_x, _⟩ := exists_isMaxOn_scalarObj3p p q β₁₀ β₂ β₃
      rw [scalarObj3p_eq_genObj] at hm_x
      obtain ⟨hu_x_ioo, hpsi_x⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg ⟨hu_x.1.le, hu_x.2.le⟩ hm_x
      have hpsi_m : genPsi g' u_m = 2 * β₁₀ := by dsimp [β₁₀]; ring
      have hpsi_mono : StrictMonoOn (genPsi g') (Set.Ioo 0 1) := by
        refine strictMonoOn_Ioo_of_deriv_pos_off_pt u_m
          (continuousOn_genPsi (Differentiable.continuous fun x ↦ (hg' x).differentiableAt))
          fun u hu hneu ↦ ?_
        rw [(hasDerivAt_genPsi hg' hu).deriv]
        exact div_pos (sub_pos.2 (hW_lt u hu hneu)) (mul_pos hu.1 (sub_pos.2 hu.2))
      have hueq : u_x = u_m := hpsi_mono.injOn hu_x_ioo hum (hpsi_x.trans hpsi_m.symm)
      rwa [← hueq]
    refine ⟨β₁₀, ?_, ?_⟩
    · dsimp only; rw [hmem_iff]
      rintro ⟨huniq, hnd⟩
      have h_eq : u_m = uStar3p p q β₁₀ β₂ β₃ := huniq u_m ⟨hum.1.le, hum.2.le⟩ h_max_um
      rw [← h_eq, hW_m] at hnd
      exact lt_irrefl _ hnd
    · intro β₁ hmem
      rw [hmem_iff] at hmem
      by_contra hne_β
      apply hmem
      have huniq := (strictConcaveOn_and_uniq_of_genW_lt_one_off_pt hg hg' u_m hW_lt (2 * β₁)).2
      refine ⟨fun u hu hmu ↦ huniq u hu (uStar3p p q β₁ β₂ β₃)
        ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩ hmu
        (by rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ β₂ β₃), ?_⟩
      have h_ne_um : uStar3p p q β₁ β₂ β₃ ≠ u_m := by
        intro heq
        have hpsi := (mem_Ioo_and_genPsi_eq_of_isMaxOn hg
          ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩
          (by rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ β₂ β₃)).2
        rw [heq] at hpsi
        apply hne_β
        dsimp [β₁₀]; linarith
      exact hW_lt _ (uStar3p_mem_Ioo p q β₁ β₂ β₃) h_ne_um
  · have hWm : 1 < genW g'' u_m := by linarith
    obtain ⟨u_m', hum', hW_mono, hW_anti, _⟩ := unimodal_3p_genW hp hpq hq5 hβ₂ hβ₃ hne
    have hm_eq : u_m' = u_m := by
      by_contra hne_m
      have h1 := hlt_off u_m' ⟨hum'.1.le, hum'.2.le⟩ hne_m
      have h2 : genW g'' u_m ≤ genW g'' u_m' := by
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · exact (hW_anti ⟨le_rfl, hum'.2.le⟩ ⟨hlt.le, hum.2.le⟩ hlt).le
        · exact (hW_mono ⟨hum.1.le, hgt.le⟩ ⟨hum'.1.le, le_rfl⟩ hgt).le
      linarith
    subst hm_eq
    have hg''_cont : Continuous g'' := by dsimp [g'', curvCoeff3p]; fun_prop
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hu₂_eq, cStar, _,
        ⟨uL, huL, uR, huR, hmL, hmR⟩, hlt_uniq, hgt_uniq⟩ :=
      existsUnique_coexistence_of_unimodal hg hg' hg''_cont hum hWm hW_mono hW_anti
    have hu₁_ioo : u₁ ∈ Set.Ioo 0 1 := ⟨hu₁.1, hu₁.2.trans hum.2⟩
    have hu₂_ioo : u₂ ∈ Set.Ioo 0 1 := ⟨hum.1.trans hu₂.1, hu₂.2⟩
    refine ⟨cStar / 2, ?_, ?_⟩
    · dsimp only; rw [hmem_iff]
      rintro ⟨huniq, _⟩
      have hL := huniq uL ⟨huL.1.le, (huL.2.trans hu₁_ioo.2).le⟩
        (by simpa [mul_div_cancel₀] using hmL)
      have hR := huniq uR ⟨(hu₂_ioo.1.trans huR.1).le, huR.2.le⟩
        (by simpa [mul_div_cancel₀] using hmR)
      linarith [huL.2, hu₁.2, hu₂.1, huR.1]
    · intro β₁ hmem
      rw [hmem_iff] at hmem
      rcases lt_trichotomy (2 * β₁) cStar with hlt | heq | hgt
      · exfalso; apply hmem
        have hm_star : IsMaxOn (genObj g (2 * β₁)) (Set.Icc 0 1) (uStar3p p q β₁ β₂ β₃) := by
          rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ β₂ β₃
        obtain ⟨hu_L, huniq⟩ := hlt_uniq (2 * β₁) hlt (uStar3p p q β₁ β₂ β₃)
          ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩ hm_star
        have hW_lt : genW g'' (uStar3p p q β₁ β₂ β₃) < 1 :=
          hu₁_eq ▸ hW_mono ⟨hu_L.1.le, (hu_L.2.trans hu₁.2).le⟩ ⟨hu₁.1.le, hu₁.2.le⟩ hu_L.2
        exact ⟨fun u hu hmu ↦ huniq u hu hmu, hW_lt⟩
      · linarith
      · exfalso; apply hmem
        have hm_star : IsMaxOn (genObj g (2 * β₁)) (Set.Icc 0 1) (uStar3p p q β₁ β₂ β₃) := by
          rw [← scalarObj3p_eq_genObj]; exact isMaxOn_uStar3p p q β₁ β₂ β₃
        obtain ⟨hu_R, huniq⟩ := hgt_uniq (2 * β₁) hgt (uStar3p p q β₁ β₂ β₃)
          ⟨(uStar3p_mem_Ioo p q β₁ β₂ β₃).1.le, (uStar3p_mem_Ioo p q β₁ β₂ β₃).2.le⟩ hm_star
        have hW_lt : genW g'' (uStar3p p q β₁ β₂ β₃) < 1 :=
          hu₂_eq ▸ hW_anti ⟨hu₂.1.le, hu₂.2.le⟩ ⟨(hu₂.1.trans hu_R.1).le, hu_R.2.le⟩ hu_R.1
        exact ⟨fun u hu hmu ↦ huniq u hu hmu, hW_lt⟩

/-- Defining function `β₁ = phaseSurfaceFun3p p q β₂ β₃` of `phaseSurface3p p q` on
`surfaceDom3p p q` for `2 ≤ p < q ≤ 5 * p - 1`. -/
def phaseSurfaceFun3p (p q : ℕ) (β₂ β₃ : ℝ) : ℝ := by
  classical
  exact if h : 2 ≤ p ∧ p < q ∧ q ≤ 5 * p - 1 ∧ (β₂, β₃) ∈ surfaceDom3p p q then
    (existsUnique_phaseSurface3p_of_mem_surfaceDom h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

theorem phaseSurfaceFun3p_mem {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1)
    {β₂ β₃ : ℝ} (hy : (β₂, β₃) ∈ surfaceDom3p p q) :
    (phaseSurfaceFun3p p q β₂ β₃, β₂, β₃) ∈ phaseSurface3p p q := by
  classical
  unfold phaseSurfaceFun3p
  split_ifs with h
  · exact (existsUnique_phaseSurface3p_of_mem_surfaceDom hp hpq hq5 hy).choose_spec.1
  · exact absurd ⟨hp, hpq, hq5, hy⟩ h

theorem eq_phaseSurfaceFun3p_of_mem {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1)
    {β₁ β₂ β₃ : ℝ} (hmem : (β₁, β₂, β₃) ∈ phaseSurface3p p q) :
    (β₂, β₃) ∈ surfaceDom3p p q ∧ β₁ = phaseSurfaceFun3p p q β₂ β₃ := by
  classical
  have hdom : 0 ≤ β₂ ∧ 0 ≤ β₃ := hmem.1
  have hpeak : 1 ≤ peakCurv3p p q β₂ β₃ := by
    by_contra! hlt
    exact hmem.2 (phaseSurface3p_of_peak_lt_one hp hpq hq5 hdom.1 hdom.2 hlt β₁)
  have hy : (β₂, β₃) ∈ surfaceDom3p p q := ⟨hdom.1, hdom.2, hpeak⟩
  refine ⟨hy, ?_⟩
  unfold phaseSurfaceFun3p
  split_ifs with h
  · exact (existsUnique_phaseSurface3p_of_mem_surfaceDom hp hpq hq5 hy).choose_spec.2 β₁ hmem
  · exact absurd ⟨hp, hpq, hq5, hy⟩ h

/-- Graph characterization of `phaseSurface3p p q` for `2 ≤ p < q ≤ 5 * p - 1`. -/
theorem phaseSurface3p_eq_graph {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq5 : q ≤ 5 * p - 1) :
    phaseSurface3p p q =
      {x : ℝ × ℝ × ℝ | (x.2.1, x.2.2) ∈ surfaceDom3p p q ∧
        x.1 = phaseSurfaceFun3p p q x.2.1 x.2.2} := by
  ext ⟨β₁, β₂, β₃⟩
  constructor
  · exact eq_phaseSurfaceFun3p_of_mem hp hpq hq5
  · rintro ⟨hy, hβ₁⟩
    dsimp only at hy hβ₁
    rw [hβ₁]
    exact phaseSurfaceFun3p_mem hp hpq hq5 hy

private theorem phaseSurfaceFun3p_spec_bounds {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) {β₂ β₃ : ℝ} (hy : (β₂, β₃) ∈ surfaceDom3p p q) :
    ∃ u₁ u₂ : ℝ, u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ u₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u₁ = 1 ∧
      genW (fun x ↦ 2 * curvCoeff3p p q β₂ β₃ x) u₂ = 1 ∧
      genPsi (fun x ↦ 2 * β₃ * q * x ^ (q - 1) + 2 * β₂ * p * x ^ (p - 1)) u₂ ≤
        2 * phaseSurfaceFun3p p q β₂ β₃ ∧
      2 * phaseSurfaceFun3p p q β₂ β₃ ≤
        genPsi (fun x ↦ 2 * β₃ * q * x ^ (q - 1) + 2 * β₂ * p * x ^ (p - 1)) u₁ := by
  rcases hy with ⟨hβ₂, hβ₃, hpeak⟩
  have hne : β₂ ≠ 0 ∨ β₃ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2, peakCurv3p_zero_zero] at hpeak; linarith
  obtain ⟨u_m, hum, hsup, hlt_off, _⟩ := peakCurv3p_eq_of_ne_zero hp hpq hq5 hβ₂ hβ₃ hne
  let g := fun u : ℝ ↦ 2 * β₃ * u ^ q + 2 * β₂ * u ^ p
  let g' := fun u : ℝ ↦ 2 * β₃ * q * u ^ (q - 1) + 2 * β₂ * p * u ^ (p - 1)
  let g'' := fun u : ℝ ↦ 2 * curvCoeff3p p q β₂ β₃ u
  have hg := hasDerivAt_3p_g hp (hp.trans hpq.le) β₂ β₃
  have hg' := hasDerivAt_3p_g' hp (hp.trans hpq.le) β₂ β₃
  rcases eq_or_lt_of_le hpeak with heq1 | hgt1
  · have hW_m : genW g'' u_m = 1 := by rw [← hsup, ← heq1]
    have hW_lt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ u_m → genW g'' u < 1 := fun u hu hneu ↦ by
      rw [heq1]; exact hlt_off u ⟨hu.1.le, hu.2.le⟩ hneu
    have hmem := phaseSurfaceFun3p_mem hp hpq hq5 ⟨hβ₂, hβ₃, hpeak⟩
    have h2 : 2 * phaseSurfaceFun3p p q β₂ β₃ = genPsi g' u_m := by
      have hreg := hmem.2
      rw [regSet3p_iff_mem_and_lt] at hreg
      have hu_eq : uStar3p p q (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃ = u_m := by
        by_contra hneu
        apply hreg
        have huniq := (strictConcaveOn_and_uniq_of_genW_lt_one_off_pt hg hg' u_m hW_lt
          (2 * phaseSurfaceFun3p p q β₂ β₃)).2
        refine ⟨fun u hu hmu ↦ huniq u hu (uStar3p p q (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃)
          ⟨(uStar3p_mem_Ioo p q (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃).1.le,
            (uStar3p_mem_Ioo p q (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃).2.le⟩
          (by rwa [← scalarObj3p_eq_genObj])
          (by rw [← scalarObj3p_eq_genObj];
              exact isMaxOn_uStar3p p q (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃),
          hW_lt _ (uStar3p_mem_Ioo p q (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃) hneu⟩
      have hfp := logit_uStar3p (by omega : 1 ≤ p) (by omega : 1 ≤ q)
        (phaseSurfaceFun3p p q β₂ β₃) β₂ β₃
      rw [hu_eq] at hfp
      rw [genPsi_def]; dsimp [g']; linarith
    exact ⟨u_m, u_m, hum, hum, hW_m, hW_m, h2.ge, h2.le⟩
  · have hWm : 1 < genW g'' u_m := by linarith
    obtain ⟨u_m', hum', hW_mono, hW_anti, _⟩ := unimodal_3p_genW hp hpq hq5 hβ₂ hβ₃ hne
    have hm_eq : u_m' = u_m := by
      by_contra hne_m
      have h1 := hlt_off u_m' ⟨hum'.1.le, hum'.2.le⟩ hne_m
      have h2 : genW g'' u_m ≤ genW g'' u_m' := by
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · exact (hW_anti ⟨le_rfl, hum'.2.le⟩ ⟨hlt.le, hum.2.le⟩ hlt).le
        · exact (hW_mono ⟨hum.1.le, hgt.le⟩ ⟨hum'.1.le, le_rfl⟩ hgt).le
      linarith
    subst hm_eq
    have hg''_cont : Continuous g'' := by dsimp [g'', curvCoeff3p]; fun_prop
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hu₂_eq, cStar, hcStar,
        ⟨uL, huL, uR, huR, hmL, hmR⟩, _, _⟩ :=
      existsUnique_coexistence_of_unimodal hg hg' hg''_cont hum hWm hW_mono hW_anti
    have hmem_c : (cStar / 2, β₂, β₃) ∈ phaseSurface3p p q := by
      refine ⟨⟨hβ₂, hβ₃⟩, fun hreg ↦ ?_⟩
      rw [regSet3p_iff_mem_and_lt] at hreg
      have hu₁_ioo : u₁ ∈ Set.Ioo 0 1 := ⟨hu₁.1, hu₁.2.trans hum.2⟩
      have hu₂_ioo : u₂ ∈ Set.Ioo 0 1 := ⟨hum.1.trans hu₂.1, hu₂.2⟩
      have hL := hreg.1 uL ⟨huL.1.le, (huL.2.trans hu₁_ioo.2).le⟩ (by
        rw [scalarObj3p_eq_genObj]; simpa [mul_div_cancel₀] using hmL)
      have hR := hreg.1 uR ⟨(hu₂_ioo.1.trans huR.1).le, huR.2.le⟩ (by
        rw [scalarObj3p_eq_genObj]; simpa [mul_div_cancel₀] using hmR)
      linarith [huL.2, hu₁.2, hu₂.1, huR.1]
    have hfun_eq : phaseSurfaceFun3p p q β₂ β₃ = cStar / 2 :=
      (eq_phaseSurfaceFun3p_of_mem hp hpq hq5 hmem_c).2.symm
    rw [hfun_eq]
    refine ⟨u₁, u₂, ⟨hu₁.1, hu₁.2.trans hum.2⟩, ⟨hum.1.trans hu₂.1, hu₂.2⟩, hu₁_eq, hu₂_eq, ?_, ?_⟩
    · linarith [hcStar.1]
    · linarith [hcStar.2]

/-- Continuity of `phaseSurfaceFun3p p q` on `surfaceDom3p p q` for `2 ≤ p < q ≤ 5 * p - 1`. -/
theorem continuousOn_phaseSurfaceFun3p {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hq5 : q ≤ 5 * p - 1) :
    ContinuousOn (fun y : ℝ × ℝ ↦ phaseSurfaceFun3p p q y.1 y.2) (surfaceDom3p p q) := by
  obtain ⟨hp_pos, hq_pos, hp1_pos, hq1_pos⟩ := pos_params_3p hp hpq
  intro y₀ hy₀
  have hbdd : ∃ M : ℝ, ∀ᶠ y in 𝓝[surfaceDom3p p q] y₀,
      phaseSurfaceFun3p p q y.1 y.2 ∈ Set.Icc (-M) M := by
    let B : ℝ := max y₀.1 y₀.2 + 1
    let K : ℝ := 2 * (B * q * (q - 1) + B * p * (p - 1)) + 2
    have hK_pos : 1 < K := by
      have hB : 0 ≤ B :=
        le_trans hy₀.1 ((le_max_left y₀.1 y₀.2).trans (le_add_of_nonneg_right zero_le_one))
      dsimp only [K]
      nlinarith [mul_nonneg hB (mul_nonneg hq_pos.le hq1_pos.le),
        mul_nonneg hB (mul_nonneg hp_pos.le hp1_pos.le)]
    let M : ℝ := (q * Real.log K + 2 * B * q + 2 * B * p + 1) / 2
    refine ⟨M, ?_⟩
    have hnb : Metric.ball y₀ 1 ∈ 𝓝 y₀ := Metric.ball_mem_nhds y₀ zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hnb, self_mem_nhdsWithin] with y hy_ball hy_dom
    rw [Metric.mem_ball] at hy_ball
    have hy1_le : y.1 ≤ B := by
      have h1 : |y.1 - y₀.1| < 1 :=
        lt_of_le_of_lt (by rw [← Real.dist_eq]; exact le_max_left _ _) hy_ball
      linarith [(abs_lt.1 h1).2, le_max_left y₀.1 y₀.2]
    have hy2_le : y.2 ≤ B := by
      have h2 : |y.2 - y₀.2| < 1 :=
        lt_of_le_of_lt (by rw [← Real.dist_eq]; exact le_max_right _ _) hy_ball
      linarith [(abs_lt.1 h2).2, le_max_right y₀.1 y₀.2]
    obtain ⟨u₁, u₂, hu₁, hu₂, hW₁, hW₂, _, _⟩ :=
      phaseSurfaceFun3p_spec_bounds hp hpq hq5 hy_dom
    have hu_bounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        genW (fun x ↦ 2 * curvCoeff3p p q y.1 y.2 x) u = 1 →
        1 / K ^ q ≤ u / (1 - u) ∧ u / (1 - u) ≤ K ^ q := by
      intro u hu hW
      have hW_le : 1 ≤ K * u ^ (p - 1) * (1 - u) := by
        have hqpow : u ^ (q - 2) * u = u ^ (q - 1) := by
          rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
        have hppow : u ^ (p - 2) * u = u ^ (p - 1) := by
          rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
        have hqp_le : u ^ (q - 1) ≤ u ^ (p - 1) :=
          pow_le_pow_of_le_one hu.1.le hu.2.le (by omega)
        have h2 : 2 * (y.2 * q * (q - 1) * u ^ (q - 1) + y.1 * p * (p - 1) * u ^ (p - 1)) ≤
            K * u ^ (p - 1) := by
          have hy20 : 0 ≤ y.2 := hy_dom.2.1
          have hy10 : 0 ≤ y.1 := hy_dom.1
          have hup0 : 0 ≤ u ^ (p - 1) := pow_nonneg hu.1.le _
          have hq_term : y.2 * q * (q - 1) * u ^ (q - 1) ≤ B * q * (q - 1) * u ^ (p - 1) := by
            calc y.2 * q * (q - 1) * u ^ (q - 1)
                ≤ y.2 * q * (q - 1) * u ^ (p - 1) :=
                  mul_le_mul_of_nonneg_left hqp_le
                    (mul_nonneg (mul_nonneg hy20 hq_pos.le) hq1_pos.le)
              _ ≤ B * q * (q - 1) * u ^ (p - 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hy2_le hq_pos.le) hq1_pos.le) hup0
          have hp_term : y.1 * p * (p - 1) * u ^ (p - 1) ≤ B * p * (p - 1) * u ^ (p - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hy1_le hp_pos.le) hp1_pos.le) hup0
          dsimp only [K]
          nlinarith
        have h1u : 0 ≤ 1 - u := (sub_pos.2 hu.2).le
        calc (1 : ℝ) = genW (fun x ↦ 2 * curvCoeff3p p q y.1 y.2 x) u := hW.symm
          _ = (1 - u) * (2 * (y.2 * q * (q - 1) * (u ^ (q - 2) * u) +
                y.1 * p * (p - 1) * (u ^ (p - 2) * u))) := by
              rw [genW_def, curvCoeff3p_def]; ring
          _ = (1 - u) * (2 * (y.2 * q * (q - 1) * u ^ (q - 1) +
                y.1 * p * (p - 1) * u ^ (p - 1))) := by rw [hqpow, hppow]
          _ ≤ (1 - u) * (K * u ^ (p - 1)) := mul_le_mul_of_nonneg_left h2 h1u
          _ = K * u ^ (p - 1) * (1 - u) := by ring
      have h1u_lo : 1 / K ≤ 1 - u := by
        have hpow_le : u ^ (p - 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
        have h1u : 0 ≤ 1 - u := (sub_pos.2 hu.2).le
        have h1 : 1 ≤ K * (1 - u) := by
          have : K * u ^ (p - 1) * (1 - u) ≤ K * 1 * (1 - u) := by
            gcongr
          linarith
        rw [div_le_iff₀ (by linarith)]; linarith
      have hu_lo : 1 / K ≤ u := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 1 ≤ K * u := by
          have hpow : u ^ (p - 1) ≤ u := by
            rcases eq_or_lt_of_le (by omega : 2 ≤ p) with rfl | hp2
            · norm_num
            · have hp1 : 1 ≤ p - 1 := by omega
              calc u ^ (p - 1) ≤ u ^ 1 := pow_le_pow_of_le_one hu.1.le hu.2.le hp1
                _ = u := pow_one u
          have hstep1 : K * u ^ (p - 1) * (1 - u) ≤ K * u * (1 - u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0) (sub_pos.2 hu.2).le
          have hstep2 : K * u * (1 - u) ≤ K * u * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hu.1]) (mul_nonneg hK0 hu.1.le)
          linarith
        rw [div_le_iff₀ (by linarith)]; linarith
      have hK_le : K ≤ K ^ q := by
        have hq1 : 1 ≤ q := by omega
        calc K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ q := pow_le_pow_right₀ hK_pos.le hq1
      have hdiv_hi : u / (1 - u) ≤ K ^ q := by
        have : u / (1 - u) ≤ 1 / (1 / K) :=
          div_le_div₀ (by positivity) hu.2.le (by positivity) h1u_lo
        rw [one_div_one_div] at this
        linarith
      have hdiv_lo : 1 / K ^ q ≤ u / (1 - u) := by
        have h1Ku : 1 ≤ K * u := by rw [div_le_iff₀ (by linarith)] at hu_lo; linarith
        have h1 : 1 / K ≤ u / (1 - u) := by
          rw [div_le_div_iff₀ (by linarith) (sub_pos.2 hu.2)]
          nlinarith [hu.1, sub_pos.2 hu.2, h1Ku]
        have : 1 / K ^ q ≤ 1 / K := one_div_le_one_div_of_le (by linarith) hK_le
        linarith
      exact ⟨hdiv_lo, hdiv_hi⟩
    have hb₁ := hu_bounds u₁ hu₁ hW₁
    have hb₂ := hu_bounds u₂ hu₂ hW₂
    have hlog₁ : Real.log (u₁ / (1 - u₁)) ≤ q * Real.log K := by
      have := Real.log_le_log (div_pos hu₁.1 (sub_pos.2 hu₁.2)) hb₁.2
      rwa [Real.log_pow] at this
    have hlog₂ : -(q * Real.log K) ≤ Real.log (u₂ / (1 - u₂)) := by
      have := Real.log_le_log (by positivity : 0 < 1 / K ^ q) hb₂.1
      rwa [one_div, Real.log_inv, Real.log_pow] at this
    have hB_pos : 0 < B := by
      dsimp only [B]; linarith [hy₀.1, le_max_left y₀.1 y₀.2]
    have hpsi₁_hi : genPsi (fun x ↦ 2 * y.2 * q * x ^ (q - 1) + 2 * y.1 * p * x ^ (p - 1)) u₁ ≤
        2 * M := by
      rw [genPsi_def]
      have hy20 : 0 ≤ y.2 := hy_dom.2.1
      have hy10 : 0 ≤ y.1 := hy_dom.1
      have hnonneg : 0 ≤ 2 * y.2 * q * u₁ ^ (q - 1) + 2 * y.1 * p * u₁ ^ (p - 1) :=
        add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy20) hq_pos.le)
            (pow_nonneg hu₁.1.le _))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy10) hp_pos.le)
            (pow_nonneg hu₁.1.le _))
      dsimp only [M]
      linarith [Real.log_pos hK_pos, mul_pos hB_pos hq_pos, mul_pos hB_pos hp_pos]
    have hpsi₂_lo : -(2 * M) ≤
        genPsi (fun x ↦ 2 * y.2 * q * x ^ (q - 1) + 2 * y.1 * p * x ^ (p - 1)) u₂ := by
      rw [genPsi_def]
      have hy20 : 0 ≤ y.2 := hy_dom.2.1
      have hy10 : 0 ≤ y.1 := hy_dom.1
      have hle_b :
          2 * y.2 * q * u₂ ^ (q - 1) + 2 * y.1 * p * u₂ ^ (p - 1) ≤ 2 * B * q + 2 * B * p := by
        have hqpow : u₂ ^ (q - 1) ≤ 1 := pow_le_one₀ hu₂.1.le hu₂.2.le
        have hppow : u₂ ^ (p - 1) ≤ 1 := pow_le_one₀ hu₂.1.le hu₂.2.le
        have h1 : 2 * y.2 * q * u₂ ^ (q - 1) ≤ 2 * B * q := by
          have : 0 ≤ 2 * y.2 * q := mul_nonneg (mul_nonneg (by norm_num) hy20) hq_pos.le
          nlinarith [hy2_le, hqpow]
        have h2 : 2 * y.1 * p * u₂ ^ (p - 1) ≤ 2 * B * p := by
          have : 0 ≤ 2 * y.1 * p := mul_nonneg (mul_nonneg (by norm_num) hy10) hp_pos.le
          nlinarith [hy1_le, hppow]
        linarith
      dsimp only [M]
      linarith [Real.log_pos hK_pos, mul_pos hB_pos hq_pos, mul_pos hB_pos hp_pos]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := hbdd
  refine continuousWithinAt_of_isClosed_graph
    ((isOpen_regSet3p hp (hp.trans hpq.le)).preimage
      (continuous_snd.prodMk continuous_fst)).isClosed_compl
    (fun y hy β₁ ↦ ?_) hy₀ hM
  rw [mem_compl_iff, mem_preimage]
  have hiff : (β₁, y.1, y.2) ∉ regSet3p p q ↔ (β₁, y.1, y.2) ∈ phaseSurface3p p q := by
    rw [phaseSurface3p, Set.mem_sdiff]
    exact ⟨fun h ↦ ⟨⟨hy.1, hy.2.1⟩, h⟩, fun h ↦ h.2⟩
  rw [hiff]
  exact ⟨fun h ↦ (eq_phaseSurfaceFun3p_of_mem hp hpq hq5 h).2,
    fun h ↦ h ▸ phaseSurfaceFun3p_mem hp hpq hq5 hy⟩

end Papers.arxiv_2507_17484
end
