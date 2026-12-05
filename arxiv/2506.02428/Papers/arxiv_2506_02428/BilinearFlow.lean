module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efrain Cruz-Mullisaca, Victor H.
   Patty-Yujra, "Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$",
   arXiv:2506.02428, https://arxiv.org/abs/2506.02428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_02428/README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Planar Bilinear Control Flows, Propagator Semigroups, and Projective Angular Dynamics

This module formalizes under standard Lean axioms the trajectory and flow foundations of the
planar bilinear control system
$$\dot{x}(t) = (A + u(t) B) x(t), \qquad x(t) \in \mathbb{R}^2 \setminus \{0\},$$
together with its forward matrix propagator submonoid and its induced angular dynamics on the unit
circle and real projective line $\mathbb{P}^1 = \mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$:

1. **Piecewise-constant admissible controls**: `IsPiecewiseConstant` and `admissibleControls`,
   closure under constant controls, time shifts, and switching concatenation, together with
   compact-interval finite partition extraction (`IsPiecewiseConstant.exists_partition`).
2. **Global bilinear propagator, ODE trajectories, and forward semigroup**: `IsBilinearTrajectory`,
   global invertible propagator `bilinearPropagator`, trajectory evaluation `bilinearTrajectory`,
   existence and uniqueness of global bilinear trajectories, `forwardPropagatorSubmonoid` and its
   exact equivalence with nonnegative-time piecewise-constant propagators
   (`mem_forwardPropagatorSubmonoid_iff`), Metzler exponential nonnegativity
   (`exp_smul_nonneg_of_offDiag_nonneg`), and controllability on $\mathbb{R}^2 \setminus \{0\}$
   (`IsControllableOnNonzero`).
3. **Induced angular system, polar/Riccati coordinates, and projective controllability**: Euclidean
   norm `euclidNorm`, unit-sphere trajectories `unitTrajectory`, the angular vector field
   `angularField` and its homogeneous cubic coordinate expansion (`angularField_add_smul_coords`),
   polar trigonometric coefficients `angularP`, `angularQ`, `angularR` (`polar_rhs_eq_half_trig`,
   `hasDerivAt_polar_unitCurve`), the tangent Riccati equation (`hasDerivAt_tan_polar_riccati`),
   and projective trajectories `projectiveTrajectory` and controllability `IsProjectiveControllable`
   on `Projectivization ℝ (Fin 2 → ℝ)`.

## Main declarations

- `Papers.arxiv_2506_02428.IsPiecewiseConstant`,
  `Papers.arxiv_2506_02428.admissibleControls`,
  `Papers.arxiv_2506_02428.IsPiecewiseConstant.exists_partition`
- `Papers.arxiv_2506_02428.IsBilinearTrajectory`,
  `Papers.arxiv_2506_02428.bilinearPropagator`,
  `Papers.arxiv_2506_02428.bilinearTrajectory`,
  `Papers.arxiv_2506_02428.forwardPropagatorSubmonoid`,
  `Papers.arxiv_2506_02428.exp_smul_nonneg_of_offDiag_nonneg`,
  `Papers.arxiv_2506_02428.IsControllableOnNonzero`
- `Papers.arxiv_2506_02428.euclidNorm`,
  `Papers.arxiv_2506_02428.angularField`,
  `Papers.arxiv_2506_02428.unitTrajectory`,
  `Papers.arxiv_2506_02428.angularP`,
  `Papers.arxiv_2506_02428.angularQ`,
  `Papers.arxiv_2506_02428.angularR`,
  `Papers.arxiv_2506_02428.projectiveTrajectory`,
  `Papers.arxiv_2506_02428.IsProjectiveControllable`

## Source correspondence

- `\eqref{sp}` and `\eqref{sp001}`: `IsPiecewiseConstant`, `admissibleControls`,
  `IsBilinearTrajectory`, `bilinearPropagator`, `bilinearTrajectory`,
  `forwardPropagatorSubmonoid`, `IsControllableOnNonzero`.
- `\eqref{sp0}` and `\eqref{sp01}`: `angularField`, `angularField_add_smul_coords`,
  `unitTrajectory`, `hasDerivAt_unitTrajectory`, `projectiveTrajectory`,
  `IsProjectiveControllable`.
- `\eqref{sp04}`, `\eqref{sp05}`, and `\eqref{sp06}`: `angularP`, `angularQ`, `angularR`,
  `polar_rhs_eq_half_trig`, `hasDerivAt_polar_unitCurve`.
- `\eqref{sp09}`: `hasDerivAt_tan_polar_riccati`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_02428

open scoped Matrix

/-! ### 1. Piecewise-constant admissible controls -/

/-- A control `u : ℝ → ℝ` is **piecewise constant** if every `t : ℝ` admits `ε > 0` such that `u`
is constant on `(t - ε, t)` and constant on `(t, t + ε)`. -/
def IsPiecewiseConstant (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∃ ε > 0,
    (∃ cL : ℝ, ∀ s ∈ Set.Ioo (t - ε) t, u s = cL) ∧
      (∃ cR : ℝ, ∀ s ∈ Set.Ioo t (t + ε), u s = cR)

/-- Definitional expansion of `IsPiecewiseConstant`. -/
theorem isPiecewiseConstant_def (u : ℝ → ℝ) :
    IsPiecewiseConstant u ↔
      ∀ t : ℝ, ∃ ε > 0,
        (∃ cL : ℝ, ∀ s ∈ Set.Ioo (t - ε) t, u s = cL) ∧
          (∃ cR : ℝ, ∀ s ∈ Set.Ioo t (t + ε), u s = cR) :=
  Iff.rfl

/-- The set of admissible piecewise-constant controls `u : ℝ → ℝ`. -/
def admissibleControls : Set (ℝ → ℝ) := {u | IsPiecewiseConstant u}

/-- Definitional expansion of `admissibleControls`. -/
theorem admissibleControls_def : admissibleControls = {u | IsPiecewiseConstant u} := rfl

/-- Membership in `admissibleControls` unfolds to `IsPiecewiseConstant`. -/
@[simp, grind =]
theorem mem_admissibleControls_iff {u : ℝ → ℝ} :
    u ∈ admissibleControls ↔ IsPiecewiseConstant u := Iff.rfl

/-- Every constant function `Function.const ℝ c` is piecewise constant. -/
theorem isPiecewiseConstant_const (c : ℝ) : IsPiecewiseConstant (Function.const ℝ c) :=
  fun _ ↦ ⟨1, zero_lt_one, ⟨c, fun _ _ ↦ rfl⟩, ⟨c, fun _ _ ↦ rfl⟩⟩

/-- Every constant function belongs to `admissibleControls`. -/
theorem const_mem_admissibleControls (c : ℝ) : Function.const ℝ c ∈ admissibleControls :=
  isPiecewiseConstant_const c

/-- Right translation `t ↦ u (t + τ)` preserves `IsPiecewiseConstant`. -/
theorem IsPiecewiseConstant.comp_add_right {u : ℝ → ℝ} (hu : IsPiecewiseConstant u) (τ : ℝ) :
    IsPiecewiseConstant (fun t ↦ u (t + τ)) := by
  intro t
  obtain ⟨ε, hε, ⟨cL, hcL⟩, ⟨cR, hcR⟩⟩ := hu (t + τ)
  exact ⟨ε, hε, ⟨cL, fun s hs ↦ hcL (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩,
    ⟨cR, fun s hs ↦ hcR (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩⟩

/-- Concatenating `u₁` before `T` with `t ↦ u₂ (t - T)` from `T` onward preserves
`IsPiecewiseConstant`. -/
theorem IsPiecewiseConstant.piecewise_lt {u₁ u₂ : ℝ → ℝ} (h₁ : IsPiecewiseConstant u₁)
    (h₂ : IsPiecewiseConstant u₂) (T : ℝ) :
    IsPiecewiseConstant (fun t ↦ if t < T then u₁ t else u₂ (t - T)) := by
  intro t
  rcases lt_trichotomy t T with htT | rfl | hTt
  · obtain ⟨ε₁, hε₁, ⟨cL, hcL⟩, ⟨cR, hcR⟩⟩ := h₁ t
    refine ⟨min ε₁ (T - t), lt_min hε₁ (sub_pos.mpr htT),
      ⟨cL, fun s hs ↦ ?_⟩, ⟨cR, fun s hs ↦ ?_⟩⟩
    · dsimp only; split_ifs with h
      · exact hcL s ⟨by linarith [hs.1, min_le_left ε₁ (T - t)], hs.2⟩
      · exact (h (hs.2.trans htT)).elim
    · dsimp only; split_ifs with h
      · exact hcR s ⟨hs.1, by linarith [hs.2, min_le_left ε₁ (T - t)]⟩
      · exact (h (by linarith [hs.2, min_le_right ε₁ (T - t)])).elim
  · obtain ⟨ε₁, hε₁, ⟨cL, hcL⟩, _⟩ := h₁ t
    obtain ⟨ε₂, hε₂, _, ⟨cR, hcR⟩⟩ := h₂ 0
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ⟨cL, fun s hs ↦ ?_⟩, ⟨cR, fun s hs ↦ ?_⟩⟩
    · dsimp only; split_ifs with h
      · exact hcL s ⟨by linarith [hs.1, min_le_left ε₁ ε₂], hs.2⟩
      · exact (h hs.2).elim
    · dsimp only; split_ifs with h
      · exact (not_lt.mpr hs.1.le h).elim
      · exact hcR (s - t) ⟨sub_pos.mpr hs.1, by linarith [hs.2, min_le_right ε₁ ε₂]⟩
  · obtain ⟨ε₂, hε₂, ⟨cL, hcL⟩, ⟨cR, hcR⟩⟩ := (h₂.comp_add_right (-T)) t
    refine ⟨min ε₂ (t - T), lt_min hε₂ (sub_pos.mpr hTt),
      ⟨cL, fun s hs ↦ ?_⟩, ⟨cR, fun s hs ↦ ?_⟩⟩
    · dsimp only; split_ifs with h
      · exact (not_lt.mpr (by linarith [hs.1, min_le_right ε₂ (t - T)]) h).elim
      · simpa [sub_eq_add_neg] using hcL s ⟨by linarith [hs.1, min_le_left ε₂ (t - T)], hs.2⟩
    · dsimp only; split_ifs with h
      · exact (not_lt.mpr (hTt.le.trans hs.1.le) h).elim
      · simpa [sub_eq_add_neg] using hcR s ⟨hs.1, by linarith [hs.2, min_le_left ε₂ (t - T)]⟩

private lemma eq_on_Ioo_of_locally_const {u : ℝ → ℝ} {x y : ℝ}
    (hloc : ∀ z ∈ Set.Ioo x y, ∃ δ > 0, ∀ w ∈ Set.Ioo (z - δ) (z + δ), u w = u z) :
    ∀ s ∈ Set.Ioo x y, u s = u ((x + y) / 2) := by
  intro s hs
  have hxy : x < y := hs.1.trans hs.2
  set z₀ : ℝ := (x + y) / 2 with hz₀_def
  have hz₀ : z₀ ∈ Set.Ioo x y := ⟨by linarith, by linarith⟩
  let c : ℝ := u z₀
  let U₁ : Set ℝ := {z | ∃ δ > 0, ∀ w ∈ Set.Ioo (z - δ) (z + δ), u w = c}
  let U₂ : Set ℝ := {z | ∃ δ > 0, ∀ w ∈ Set.Ioo (z - δ) (z + δ), u w ≠ c}
  have hopen₁ : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun z ⟨δ, hδ, hz⟩ ↦
    Filter.mem_of_superset (Ioo_mem_nhds (a := z - δ) (b := z + δ) (by linarith) (by linarith))
      fun z' hz' ↦ ⟨min (z' - (z - δ)) ((z + δ) - z'),
        lt_min (sub_pos.mpr hz'.1) (sub_pos.mpr hz'.2), fun w hw ↦ hz w
          ⟨by linarith [hw.1, min_le_left (z' - (z - δ)) ((z + δ) - z')],
           by linarith [hw.2, min_le_right (z' - (z - δ)) ((z + δ) - z')]⟩⟩
  have hopen₂ : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun z ⟨δ, hδ, hz⟩ ↦
    Filter.mem_of_superset (Ioo_mem_nhds (a := z - δ) (b := z + δ) (by linarith) (by linarith))
      fun z' hz' ↦ ⟨min (z' - (z - δ)) ((z + δ) - z'),
        lt_min (sub_pos.mpr hz'.1) (sub_pos.mpr hz'.2), fun w hw ↦ hz w
          ⟨by linarith [hw.1, min_le_left (z' - (z - δ)) ((z + δ) - z')],
           by linarith [hw.2, min_le_right (z' - (z - δ)) ((z + δ) - z')]⟩⟩
  have hcov : Set.Ioo x y ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    obtain ⟨δ, hδ, hconst⟩ := hloc z hz
    exact if hzc : u z = c then Or.inl ⟨δ, hδ, fun w hw ↦ (hconst w hw).trans hzc⟩
      else Or.inr ⟨δ, hδ, fun w hw ↦ hconst w hw ▸ hzc⟩
  obtain ⟨δ₀, hδ₀, hc₀⟩ := hloc z₀ hz₀
  by_contra hsc
  obtain ⟨δs, hδs, hcs⟩ := hloc s hs
  obtain ⟨z, -, ⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩⟩ := isPreconnected_Ioo U₁ U₂ hopen₁ hopen₂ hcov
    ⟨z₀, hz₀, δ₀, hδ₀, hc₀⟩ ⟨s, hs, δs, hδs, fun w hw ↦ hcs w hw ▸ hsc⟩
  exact h₂ z ⟨by linarith, by linarith⟩ (h₁ z ⟨by linarith, by linarith⟩)

/-- **Compact-interval partition theorem**: on `[a, b]` (`a ≤ b`), any `IsPiecewiseConstant` control
`u` admits a strictly increasing partition `a = P 0 < ⋯ < P k = b` constant on each subinterval
`(P i.castSucc, P i.succ)`. -/
theorem IsPiecewiseConstant.exists_partition {u : ℝ → ℝ} (hu : IsPiecewiseConstant u)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ (k : ℕ) (P : Fin (k + 1) → ℝ) (c : Fin k → ℝ),
      StrictMono P ∧ P 0 = a ∧ P (Fin.last k) = b ∧
        ∀ i : Fin k, ∀ s ∈ Set.Ioo (P i.castSucc) (P i.succ), u s = c i := by
  classical
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact ⟨0, fun _ ↦ a, Fin.elim0, fun i j hij ↦ by omega, rfl, rfl, fun i ↦ i.elim0⟩
  · choose ε hε hcL hcR using hu
    obtain ⟨S, hS⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
      (fun p : ℝ ↦ Set.Ioo (p - ε p) (p + ε p)) (fun _ ↦ isOpen_Ioo)
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, by linarith [hε p], by linarith [hε p]⟩)
    let T : Finset ℝ := insert a (insert b (S.filter fun p ↦ a ≤ p ∧ p ≤ b))
    have haT : a ∈ T := Finset.mem_insert_self a _
    have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
    have hT_bounds : ∀ x ∈ T, a ≤ x ∧ x ≤ b := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, hab_lt.le⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hab_lt.le, le_rfl⟩
        · exact (Finset.mem_filter.mp hx).2
    have hcard_ge : 2 ≤ T.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ T := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haT
        · exact Finset.mem_singleton.mp hx ▸ hbT
      simpa [Finset.card_pair hab_lt.ne] using Finset.card_le_card hsub
    set k : ℕ := T.card - 1
    have hk : T.card = k + 1 := by omega
    let P : Fin (k + 1) → ℝ := T.orderEmbOfFin hk
    have hmono : StrictMono P := (T.orderEmbOfFin hk).strictMono
    have hT_ne : T.Nonempty := ⟨a, haT⟩
    have hP0 : P 0 = a := (Finset.orderEmbOfFin_zero hk (Nat.succ_pos k)).trans <|
      le_antisymm (Finset.min'_le T a haT)
        (Finset.le_min' T hT_ne a fun x hx ↦ (hT_bounds x hx).1)
    have hPlast : P (Fin.last k) = b := by
      have hl := Finset.orderEmbOfFin_last hk (Nat.succ_pos k)
      have hfin : (⟨(k + 1) - 1, Nat.sub_lt (Nat.succ_pos k) Nat.zero_lt_one⟩ : Fin (k + 1)) =
          Fin.last k := by ext; simp
      rw [← hfin]
      exact hl.trans <| le_antisymm (Finset.max'_le T hT_ne b fun x hx ↦ (hT_bounds x hx).2)
        (Finset.le_max' T b hbT)
    refine ⟨k, P, fun i ↦ u ((P i.castSucc + P i.succ) / 2), hmono, hP0, hPlast, fun i ↦ ?_⟩
    apply eq_on_Ioo_of_locally_const
    intro z hz
    have hz_ab : z ∈ Set.Icc a b :=
      ⟨(hP0.symm ▸ hmono.monotone (Fin.zero_le i.castSucc)).trans hz.1.le,
       hz.2.le.trans (hPlast ▸ hmono.monotone (Fin.le_last i.succ))⟩
    have hz_not_T : z ∉ T := by
      intro hzT
      have hmem : z ∈ Set.range P := by simpa [P] using hzT
      rcases hmem with ⟨j, rfl⟩
      have hj1 : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (hmono.lt_iff_lt.mp hz.1)
      have hj2 : (j : ℕ) < (i : ℕ) + 1 := Fin.lt_def.mp (hmono.lt_iff_lt.mp hz.2)
      omega
    obtain ⟨p, hpS, hpz⟩ := Set.mem_iUnion₂.mp (hS hz_ab)
    have hzp : z ≠ p := by
      rintro rfl
      exact hz_not_T (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpS, hz_ab.1, hz_ab.2⟩)))
    rcases lt_or_gt_of_ne hzp with hlt | hgt
    · obtain ⟨c₁, hc₁⟩ := hcL p
      exact ⟨min (z - (p - ε p)) (p - z), lt_min (sub_pos.mpr hpz.1) (sub_pos.mpr hlt),
        fun w hw ↦ (hc₁ w ⟨by linarith [hw.1, min_le_left (z - (p - ε p)) (p - z)],
          by linarith [hw.2, min_le_right (z - (p - ε p)) (p - z)]⟩).trans
            (hc₁ z ⟨hpz.1, hlt⟩).symm⟩
    · obtain ⟨c₂, hc₂⟩ := hcR p
      exact ⟨min (z - p) ((p + ε p) - z), lt_min (sub_pos.mpr hgt) (sub_pos.mpr hpz.2),
        fun w hw ↦ (hc₂ w ⟨by linarith [hw.1, min_le_left (z - p) ((p + ε p) - z)],
          by linarith [hw.2, min_le_right (z - p) ((p + ε p) - z)]⟩).trans
            (hc₂ z ⟨hgt, hpz.2⟩).symm⟩

/-! ### 2. Global bilinear propagator, ODE trajectories, and forward semigroup -/

/-- A curve `φ : ℝ → Fin 2 → ℝ` is a global trajectory of `x' = (A + u B) x` starting at `x₀` if
`φ 0 = x₀`, `φ` is continuous on `ℝ`, and on every `(a, b)` where `u = c`, `φ` has derivative
`(A + c • B) *ᵥ φ t`. -/
def IsBilinearTrajectory (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (x₀ : Fin 2 → ℝ)
    (φ : ℝ → Fin 2 → ℝ) : Prop :=
  φ 0 = x₀ ∧ Continuous φ ∧
    ∀ a b c : ℝ, (∀ s ∈ Set.Ioo a b, u s = c) →
      ∀ t ∈ Set.Ioo a b, HasDerivAt φ ((A + c • B) *ᵥ φ t) t

/-- Definitional expansion of `IsBilinearTrajectory`. -/
theorem isBilinearTrajectory_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (x₀ : Fin 2 → ℝ)
    (φ : ℝ → Fin 2 → ℝ) :
    IsBilinearTrajectory A B u x₀ φ ↔
      φ 0 = x₀ ∧ Continuous φ ∧
        ∀ a b c : ℝ, (∀ s ∈ Set.Ioo a b, u s = c) →
          ∀ t ∈ Set.Ioo a b, HasDerivAt φ ((A + c • B) *ᵥ φ t) t :=
  Iff.rfl

private lemma clm_comp_hasDerivAt {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G]
    (L : E →L[ℝ] G) {f : ℝ → E} {D : E} {t : ℝ} (hf : HasDerivAt f D t) :
    HasDerivAt (fun s ↦ L (f s)) (L D) t := by
  rw [HasDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter] at hf ⊢
  refine .of_isLittleOTVS <| (L.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS).congr_left ?_
  intro p; simp [ContinuousLinearMap.toSpanSingleton_apply]

private noncomputable def toEndCLM : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i; exact congrFun (DFunLike.congr_fun (Matrix.toLin'_toMatrix' T.toLinearMap) x) i
  map_mul' A B := by ext x i; exact congrFun (DFunLike.congr_fun (Matrix.toLin'_mul A B) x) i
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) c) x) i =
      (algebraMap ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private lemma toEndCLM_apply_single (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    toEndCLM A (Pi.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j; simp

private lemma toEndCLM_symm_continuous : Continuous toEndCLM.symm :=
  continuous_matrix fun i j ↦ by
    have h : (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ toEndCLM.symm T i j) =
        fun T ↦ T (Pi.single j 1) i := by
      funext T; rw [← toEndCLM_apply_single (toEndCLM.symm T) i j, AlgEquiv.apply_symm_apply]
    rw [h]
    exact (continuous_apply i).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1)).continuous

private lemma toEndCLM_map_exp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    toEndCLM (NormedSpace.exp A) = NormedSpace.exp (toEndCLM A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM A)
  have hhas : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      (toEndCLM.symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k)) := by
    simpa [Function.comp_def, map_smul, map_pow] using
      hsum.hasSum.map toEndCLM.symm.toAddMonoidHom toEndCLM_symm_continuous
  rw [hhas.tsum_eq, AlgEquiv.apply_symm_apply]

private lemma hasDerivAt_matrix_iff {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} :
    HasDerivAt Φ D t ↔ ∀ i j : Fin 2, HasDerivAt (fun s ↦ Φ s i j) (D i j) t := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · let ev : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply i j }
    exact clm_comp_hasDerivAt ev h
  · let mkM : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i) }
    exact clm_comp_hasDerivAt mkM (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j)

private lemma hasDerivAt_matrix_congr_of_eventuallyEq {Φ Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (h : HasDerivAt Ψ D t) (hev : Φ =ᶠ[nhds t] Ψ) :
    HasDerivAt Φ D t := by
  rw [hasDerivAt_matrix_iff] at h ⊢
  exact fun i j ↦ (h i j).congr_of_eventuallyEq (hev.mono fun _ hs ↦ congrFun (congrFun hs i) j)

private lemma hasDerivAt_matrix_comp_add_left {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℝ} (T₁ τ : ℝ) (h : HasDerivAt Φ D (T₁ + τ)) :
    HasDerivAt (fun s ↦ Φ (T₁ + s)) D τ := by
  rw [hasDerivAt_matrix_iff] at h ⊢
  exact fun i j ↦ by simpa [Function.comp_def] using (h i j).comp τ ((hasDerivAt_id τ).const_add T₁)

private lemma hasDerivAt_exp_sub_smul_left (M : Matrix (Fin 2) (Fin 2) ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • M))
      (M * NormedSpace.exp ((t - t₀) • M)) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  let evalIJ : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))
  have hd_end := evalIJ.hasFDerivAt.comp_hasDerivAt (t - t₀)
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toEndCLM M) (t - t₀))
  have hd := hd_end.comp t ((hasDerivAt_id t).sub_const t₀)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · rw [mul_one, ← map_smul, ← toEndCLM_map_exp, ← map_mul]
    exact toEndCLM_apply_single _ i j
  · dsimp only [Function.comp_def, id_eq]
    rw [← toEndCLM_apply_single (NormedSpace.exp ((s - t₀) • M)) i j, toEndCLM_map_exp, map_smul]
    rfl

private lemma hasDerivAt_exp_neg_smul_right (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • M))
      (-(NormedSpace.exp ((-t) • M) * M)) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  let evalIJ : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))
  have hd_end := evalIJ.hasFDerivAt.comp_hasDerivAt (-t)
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (toEndCLM M) (-t))
  have hd := hd_end.comp t (hasDerivAt_id t).neg
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · rw [mul_neg_one, ← map_smul, ← toEndCLM_map_exp, ← map_mul]
    exact congrArg Neg.neg (toEndCLM_apply_single _ i j)
  · dsimp only [Function.comp_def]
    rw [← toEndCLM_apply_single (NormedSpace.exp ((-s) • M)) i j, toEndCLM_map_exp, map_smul]
    rfl

private lemma continuous_exp_smul_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (f s • M)) := by
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (f s • M)) =
      fun s ↦ toEndCLM.symm (NormedSpace.exp (f s • toEndCLM M)) := by
    funext s; rw [← map_smul, ← toEndCLM_map_exp, AlgEquiv.symm_apply_apply]
  rw [hfun]
  have hexp_cont : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • toEndCLM M)) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (toEndCLM M) τ).continuousAt
  exact toEndCLM_symm_continuous.comp (hexp_cont.comp hf)

private lemma hasDerivAt_matrix_mul_const {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℝ} (C : Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ} (h : HasDerivAt Φ D t) :
    HasDerivAt (fun s ↦ Φ s * C) (D * C) t :=
  clm_comp_hasDerivAt
    { toFun := fun X ↦ X * C, map_add' := fun X Y ↦ Matrix.add_mul X Y C,
      map_smul' := fun r X ↦ Matrix.smul_mul r X C,
      cont := continuous_id.matrix_mul continuous_const } h

private lemma hasDerivAt_matrix_mulVec_const {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℝ} (x₀ : Fin 2 → ℝ) {t : ℝ} (h : HasDerivAt Φ D t) :
    HasDerivAt (fun s ↦ Φ s *ᵥ x₀) (D *ᵥ x₀) t :=
  clm_comp_hasDerivAt
    { toFun := fun X ↦ X *ᵥ x₀, map_add' := fun X Y ↦ Matrix.add_mulVec X Y x₀,
      map_smul' := fun r X ↦ Matrix.smul_mulVec r X x₀,
      cont := continuous_id.matrix_mulVec continuous_const } h

private lemma mulVec_exp_transition_on_Icc {M : Matrix (Fin 2) (Fin 2) ℝ}
    {φ : ℝ → Fin 2 → ℝ} {a b : ℝ} (hcont : Continuous φ)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (M *ᵥ φ t) t)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc a b) (hs₂ : s₂ ∈ Set.Icc a b) :
    φ s₂ = NormedSpace.exp ((s₂ - s₁) • M) *ᵥ φ s₁ := by
  let ψ : ℝ → Fin 2 → ℝ := fun s ↦ NormedSpace.exp ((-s) • M) *ᵥ φ s
  have hψ_cont : Continuous ψ :=
    (continuous_exp_smul_of_continuous continuous_neg M).matrix_mulVec hcont
  have hψ_deriv : ∀ t ∈ Set.Ioo a b, ∀ i : Fin 2, HasDerivAt (fun s ↦ ψ s i) 0 t := by
    intro t ht i
    have hE := hasDerivAt_matrix_iff.mp (hasDerivAt_exp_neg_smul_right M t)
    have hφt := hasDerivAt_pi.mp (hderiv t ht)
    have hsum : HasDerivAt (fun s ↦
        NormedSpace.exp ((-s) • M) i 0 * φ s 0 + NormedSpace.exp ((-s) • M) i 1 * φ s 1)
        ((-(NormedSpace.exp ((-t) • M) * M)) i 0 * φ t 0 +
          NormedSpace.exp ((-t) • M) i 0 * (M *ᵥ φ t) 0 +
          ((-(NormedSpace.exp ((-t) • M) * M)) i 1 * φ t 1 +
            NormedSpace.exp ((-t) • M) i 1 * (M *ᵥ φ t) 1)) t :=
      ((hE i 0).mul (hφt 0)).add ((hE i 1).mul (hφt 1))
    have hfun : (fun s ↦ ψ s i) = fun s ↦
        NormedSpace.exp ((-s) • M) i 0 * φ s 0 + NormedSpace.exp ((-s) • M) i 1 * φ s 1 := by
      funext s; simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfun]
    refine hsum.congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hψ_eq : ψ s₂ = ψ s₁ := by
    ext i
    have hconst_le : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → ψ u i = ψ v i := by
      intro u v hu hv huv
      rcases huv.eq_or_lt with rfl | hlt
      · rfl
      · obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ψ s i) (fun _ ↦ 0) hlt
          (((continuous_apply i).comp hψ_cont).continuousOn)
          (fun τ hτ ↦ hψ_deriv τ ⟨hu.1.trans_lt hτ.1, hτ.2.trans_le hv.2⟩ i)
        linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
    exact (le_total s₁ s₂).elim (fun h ↦ (hconst_le hs₁ hs₂ h).symm) (hconst_le hs₂ hs₁)
  have hexp_inv : NormedSpace.exp (s₂ • M) * NormedSpace.exp ((-s₂) • M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl M).smul_left s₂ |>.smul_right (-s₂)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hexp_sub : NormedSpace.exp (s₂ • M) * NormedSpace.exp ((-s₁) • M) =
      NormedSpace.exp ((s₂ - s₁) • M) := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl M).smul_left s₂ |>.smul_right (-s₁)),
      ← add_smul, sub_eq_add_neg]
  calc φ s₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ φ s₂ := (Matrix.one_mulVec _).symm
    _ = (NormedSpace.exp (s₂ • M) * NormedSpace.exp ((-s₂) • M)) *ᵥ φ s₂ := by rw [hexp_inv]
    _ = NormedSpace.exp (s₂ • M) *ᵥ ψ s₂ := (Matrix.mulVec_mulVec _ _ _).symm
    _ = NormedSpace.exp (s₂ • M) *ᵥ ψ s₁ := by rw [hψ_eq]
    _ = (NormedSpace.exp (s₂ • M) * NormedSpace.exp ((-s₁) • M)) *ᵥ φ s₁ := Matrix.mulVec_mulVec ..
    _ = NormedSpace.exp ((s₂ - s₁) • M) *ᵥ φ s₁ := by rw [hexp_sub]

private lemma matrix_exp_transition_on_Icc {M : Matrix (Fin 2) (Fin 2) ℝ}
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} (hcont : Continuous Φ)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt Φ (M * Φ t) t)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc a b) (hs₂ : s₂ ∈ Set.Icc a b) :
    Φ s₂ = NormedSpace.exp ((s₂ - s₁) • M) * Φ s₁ := by
  ext i j
  let ej : Fin 2 → ℝ := Pi.single j 1
  have hcol := mulVec_exp_transition_on_Icc (M := M) (φ := fun s ↦ Φ s *ᵥ ej)
    (hcont.matrix_mulVec continuous_const)
    (fun t ht ↦ by
      have hd := hasDerivAt_matrix_mulVec_const ej (hderiv t ht)
      rwa [← Matrix.mulVec_mulVec] at hd)
    hs₁ hs₂
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, (X *ᵥ ej) i = X i j := fun X ↦ by simp [ej]
  rw [← h1 (Φ s₂), congrFun hcol i, Matrix.mulVec_mulVec, h1]

private lemma mulVec_ode_unique_on_Icc {A B : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstant u) {φ₁ φ₂ : ℝ → Fin 2 → ℝ}
    (hcont₁ : Continuous φ₁) (hcont₂ : Continuous φ₂) {a b : ℝ} (hab : a ≤ b)
    (hd₁ : ∀ α β c : ℝ, a ≤ α → β ≤ b → (∀ s ∈ Set.Ioo α β, u s = c) →
      ∀ t ∈ Set.Ioo α β, HasDerivAt φ₁ ((A + c • B) *ᵥ φ₁ t) t)
    (hd₂ : ∀ α β c : ℝ, a ≤ α → β ≤ b → (∀ s ∈ Set.Ioo α β, u s = c) →
      ∀ t ∈ Set.Ioo α β, HasDerivAt φ₂ ((A + c • B) *ᵥ φ₂ t) t) :
    (φ₁ a = φ₂ a → φ₁ b = φ₂ b) ∧ (φ₁ b = φ₂ b → φ₁ a = φ₂ a) := by
  obtain ⟨k, P, c, hmono, hP0, hPlast, hc⟩ := hu.exists_partition hab
  have hstep_fwd : ∀ m : ℕ, (hm : m < k + 1) → φ₁ a = φ₂ a →
      φ₁ (P ⟨m, hm⟩) = φ₂ (P ⟨m, hm⟩) := by
    intro m hm ha
    induction m with
    | zero => simpa [hP0] using ha
    | succ m ih =>
      let i : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hprev : φ₁ (P i.castSucc) = φ₂ (P i.castSucc) :=
        ih (Nat.lt_trans i.2 (Nat.lt_succ_self k))
      have ha_le : a ≤ P i.castSucc := hP0 ▸ hmono.monotone (Fin.zero_le _)
      have hb_ge : P i.succ ≤ b := hPlast ▸ hmono.monotone (Fin.le_last _)
      have hle : P i.castSucc ≤ P i.succ := (hmono i.castSucc_lt_succ).le
      have h1 := mulVec_exp_transition_on_Icc hcont₁ (hd₁ _ _ (c i) ha_le hb_ge (hc i))
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
      have h2 := mulVec_exp_transition_on_Icc hcont₂ (hd₂ _ _ (c i) ha_le hb_ge (hc i))
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
      change φ₁ (P i.succ) = φ₂ (P i.succ)
      rw [h1, h2, hprev]
  have hstep_bwd : ∀ d : ℕ, (hd : d ≤ k) → φ₁ b = φ₂ b →
      φ₁ (P ⟨k - d, by omega⟩) = φ₂ (P ⟨k - d, by omega⟩) := by
    intro d hd hb
    induction d with
    | zero =>
      have hlast : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
      rwa [hlast, hPlast]
    | succ d ih =>
      let i : Fin k := ⟨k - (d + 1), by omega⟩
      have hsucc_eq : (⟨k - d, by omega⟩ : Fin (k + 1)) = i.succ := by ext; simp [i]; omega
      have ha_le : a ≤ P i.castSucc := hP0 ▸ hmono.monotone (Fin.zero_le _)
      have hb_ge : P i.succ ≤ b := hPlast ▸ hmono.monotone (Fin.le_last _)
      have hle : P i.castSucc ≤ P i.succ := (hmono i.castSucc_lt_succ).le
      have h1 := mulVec_exp_transition_on_Icc hcont₁ (hd₁ _ _ (c i) ha_le hb_ge (hc i))
        ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
      have h2 := mulVec_exp_transition_on_Icc hcont₂ (hd₂ _ _ (c i) ha_le hb_ge (hc i))
        ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
      change φ₁ (P i.castSucc) = φ₂ (P i.castSucc)
      rw [h1, h2, ← hsucc_eq, ih (by omega)]
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · have h := hstep_fwd k (Nat.lt_succ_self k) ha
    change φ₁ (P (Fin.last k)) = φ₂ (P (Fin.last k)) at h; rwa [hPlast] at h
  · have h := hstep_bwd k le_rfl hb
    have h0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp
    rwa [h0, hP0] at h

private lemma matrix_ode_unique_on_Icc {A B : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstant u) {Φ₁ Φ₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hcont₁ : Continuous Φ₁) (hcont₂ : Continuous Φ₂) {a b : ℝ} (hab : a ≤ b)
    (hd₁ : ∀ α β c : ℝ, a ≤ α → β ≤ b → (∀ s ∈ Set.Ioo α β, u s = c) →
      ∀ t ∈ Set.Ioo α β, HasDerivAt Φ₁ ((A + c • B) * Φ₁ t) t)
    (hd₂ : ∀ α β c : ℝ, a ≤ α → β ≤ b → (∀ s ∈ Set.Ioo α β, u s = c) →
      ∀ t ∈ Set.Ioo α β, HasDerivAt Φ₂ ((A + c • B) * Φ₂ t) t) :
    (Φ₁ a = Φ₂ a → Φ₁ b = Φ₂ b) ∧ (Φ₁ b = Φ₂ b → Φ₁ a = Φ₂ a) := by
  have hcol : ∀ j : Fin 2,
      ((Φ₁ a *ᵥ Pi.single j 1 = Φ₂ a *ᵥ Pi.single j 1 →
          Φ₁ b *ᵥ Pi.single j 1 = Φ₂ b *ᵥ Pi.single j 1) ∧
        (Φ₁ b *ᵥ Pi.single j 1 = Φ₂ b *ᵥ Pi.single j 1 →
          Φ₁ a *ᵥ Pi.single j 1 = Φ₂ a *ᵥ Pi.single j 1)) := fun j ↦
    mulVec_ode_unique_on_Icc hu (hcont₁.matrix_mulVec continuous_const)
      (hcont₂.matrix_mulVec continuous_const) hab
      (fun α β c hα hβ hc t ht ↦ by
        have hd := hasDerivAt_matrix_mulVec_const (Pi.single j 1) (hd₁ α β c hα hβ hc t ht)
        rwa [← Matrix.mulVec_mulVec] at hd)
      (fun α β c hα hβ hc t ht ↦ by
        have hd := hasDerivAt_matrix_mulVec_const (Pi.single j 1) (hd₂ α β c hα hβ hc t ht)
        rwa [← Matrix.mulVec_mulVec] at hd)
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩ <;> ext i j
  · simpa using congrFun ((hcol j).1 (congrArg (· *ᵥ Pi.single j 1) ha)) i
  · simpa using congrFun ((hcol j).2 (congrArg (· *ᵥ Pi.single j 1) hb)) i

private noncomputable def piecewiseExpCurve (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ k : ℕ, (Fin (k + 1) → ℝ) → (Fin k → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _, _, _ => 1
  | k + 1, P, c, t =>
      let Φ := piecewiseExpCurve A B k (P ∘ Fin.castSucc) (c ∘ Fin.castSucc)
      let p := P (Fin.castSucc (Fin.last k))
      if t ≤ p then Φ t else NormedSpace.exp ((t - p) • (A + c (Fin.last k) • B)) * Φ p

private lemma continuous_piecewiseExpCurve (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (k : ℕ) (P : Fin (k + 1) → ℝ) (c : Fin k → ℝ), Continuous (piecewiseExpCurve A B k P c)
  | 0, _, _ => continuous_const
  | k + 1, P, c => by
      dsimp only [piecewiseExpCurve]
      exact Continuous.if_le
        (continuous_piecewiseExpCurve A B k (P ∘ Fin.castSucc) (c ∘ Fin.castSucc))
        ((continuous_exp_smul_of_continuous (continuous_id.sub continuous_const) _).matrix_mul
          continuous_const)
        continuous_id continuous_const fun t ht ↦ by
          rw [ht, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

private lemma isUnit_piecewiseExpCurve (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (k : ℕ) (P : Fin (k + 1) → ℝ) (c : Fin k → ℝ) (t : ℝ), IsUnit (piecewiseExpCurve A B k P c t)
  | 0, _, _, _ => isUnit_one
  | k + 1, P, c, t => by
      dsimp only [piecewiseExpCurve]; split_ifs
      · exact isUnit_piecewiseExpCurve A B k (P ∘ Fin.castSucc) (c ∘ Fin.castSucc) t
      · exact (Matrix.isUnit_exp _).mul
          (isUnit_piecewiseExpCurve A B k (P ∘ Fin.castSucc) (c ∘ Fin.castSucc) _)

private lemma hasDerivAt_piecewiseExpCurve_subinterval (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (k : ℕ) {P : Fin (k + 1) → ℝ} (_ : StrictMono P) (c : Fin k → ℝ) (i : Fin k) {t : ℝ},
      t ∈ Set.Ioo (P i.castSucc) (P i.succ) →
        HasDerivAt (piecewiseExpCurve A B k P c)
          ((A + c i • B) * piecewiseExpCurve A B k P c t) t
  | 0, _, _, _, i, _, _ => i.elim0
  | k + 1, P, hmono, c, i, t, ht => by
      let Φ := piecewiseExpCurve A B k (P ∘ Fin.castSucc) (c ∘ Fin.castSucc)
      let p := P (Fin.castSucc (Fin.last k))
      refine Fin.lastCases (motive := fun i : Fin (k + 1) ↦
          t ∈ Set.Ioo (P i.castSucc) (P i.succ) →
            HasDerivAt (piecewiseExpCurve A B (k + 1) P c)
              ((A + c i • B) * piecewiseExpCurve A B (k + 1) P c t) t)
        (fun ht_last ↦ ?_) (fun j ht_j ↦ ?_) i ht
      · have hev : piecewiseExpCurve A B (k + 1) P c =ᶠ[nhds t]
            fun s ↦ NormedSpace.exp ((s - p) • (A + c (Fin.last k) • B)) * Φ p :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht_last.1) fun s (hs : p < s) ↦ by
            dsimp only [piecewiseExpCurve]
            exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hs hle).elim
        have hd := hasDerivAt_matrix_mul_const (Φ p)
          (hasDerivAt_exp_sub_smul_left (A + c (Fin.last k) • B) p t)
        rw [hev.self_of_nhds, ← Matrix.mul_assoc]
        exact hasDerivAt_matrix_congr_of_eventuallyEq hd hev
      · have htp : t < p := ht_j.2.trans_le (hmono.monotone (show (j : ℕ) + 1 ≤ k from j.2))
        have hev : piecewiseExpCurve A B (k + 1) P c =ᶠ[nhds t] Φ :=
          Filter.eventually_of_mem (Iio_mem_nhds htp) fun s (hs : s < p) ↦ by
            dsimp only [piecewiseExpCurve]
            exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hs.le).elim
        have hcast2 : j.castSucc.succ = Fin.castSucc j.succ := by ext; simp
        have hj_mem : t ∈ Set.Ioo ((P ∘ Fin.castSucc) j.castSucc) ((P ∘ Fin.castSucc) j.succ) := by
          simpa only [Function.comp_def, ← hcast2] using ht_j
        have ih := hasDerivAt_piecewiseExpCurve_subinterval A B k
          (hmono.comp Fin.strictMono_castSucc) (c ∘ Fin.castSucc) j hj_mem
        rw [hev.self_of_nhds]
        exact hasDerivAt_matrix_congr_of_eventuallyEq ih hev

private lemma hasDerivAt_piecewiseExpCurve_on_Ioo (A B : Matrix (Fin 2) (Fin 2) ℝ) {u : ℝ → ℝ}
    {k : ℕ} {P : Fin (k + 1) → ℝ} (hmono : StrictMono P) {c : Fin k → ℝ}
    (hc : ∀ i : Fin k, ∀ s ∈ Set.Ioo (P i.castSucc) (P i.succ), u s = c i)
    {α β c₀ t : ℝ} (hα : P 0 ≤ α) (hβ : β ≤ P (Fin.last k))
    (hc₀ : ∀ s ∈ Set.Ioo α β, u s = c₀) (ht : t ∈ Set.Ioo α β) :
    HasDerivAt (piecewiseExpCurve A B k P c)
      ((A + c₀ • B) * piecewiseExpCurve A B k P c t) t := by
  classical
  let Φ := piecewiseExpCurve A B k P c
  have hΦ_cont : Continuous Φ := continuous_piecewiseExpCurve A B k P c
  have hP0_lt : P 0 < t := hα.trans_lt ht.1
  have ht_lt_last : t < P (Fin.last k) := ht.2.trans_le hβ
  by_cases hmem : ∃ j : Fin (k + 1), P j = t
  · rcases hmem with ⟨j, rfl⟩
    have hj0 : 0 < (j : ℕ) := by
      by_contra h0
      have hj_eq : j = 0 := by ext; simpa using Nat.eq_zero_of_not_pos h0
      exact lt_irrefl _ (hj_eq ▸ hP0_lt)
    have hjk : (j : ℕ) < k := by
      by_contra hge
      have hj_eq : j = Fin.last k := by ext; simp; omega
      exact lt_irrefl _ (hj_eq ▸ ht_lt_last)
    let iL : Fin k := ⟨(j : ℕ) - 1, by omega⟩
    let iR : Fin k := ⟨j, hjk⟩
    have hiL_succ : iL.succ = j := by ext; simp [iL]; omega
    have hiR_cast : iR.castSucc = j := by ext; rfl
    have hcL : c iL = c₀ := by
      set mL := (max α (P iL.castSucc) + P j) / 2 with hmL
      have hmax : max α (P iL.castSucc) < P j :=
        max_lt ht.1 (hiL_succ ▸ hmono iL.castSucc_lt_succ)
      have hm1 : mL ∈ Set.Ioo (P iL.castSucc) (P iL.succ) := by
        rw [hiL_succ]; exact ⟨by linarith [le_max_right α (P iL.castSucc)], by linarith⟩
      exact (hc iL mL hm1).symm.trans
        (hc₀ mL ⟨by linarith [le_max_left α (P iL.castSucc)], by linarith [ht.2]⟩)
    have hcR : c iR = c₀ := by
      set mR := (P j + min β (P iR.succ)) / 2 with hmR
      have hmin : P j < min β (P iR.succ) :=
        lt_min ht.2 (hiR_cast ▸ hmono iR.castSucc_lt_succ)
      have hm1 : mR ∈ Set.Ioo (P iR.castSucc) (P iR.succ) := by
        rw [hiR_cast]; exact ⟨by linarith, by linarith [min_le_right β (P iR.succ)]⟩
      exact (hc iR mR hm1).symm.trans
        (hc₀ mR ⟨by linarith [ht.1], by linarith [min_le_left β (P iR.succ)]⟩)
    have hleft_eq : ∀ s ∈ Set.Icc (P iL.castSucc) (P j),
        Φ s = NormedSpace.exp ((s - P j) • (A + c₀ • B)) * Φ (P j) := fun s hs ↦
      matrix_exp_transition_on_Icc hΦ_cont
        (fun τ hτ ↦ hcL ▸ hasDerivAt_piecewiseExpCurve_subinterval A B k hmono c iL
          (hiL_succ.symm ▸ hτ))
        ⟨hiL_succ ▸ (hmono iL.castSucc_lt_succ).le, le_rfl⟩ hs
    have hright_eq : ∀ s ∈ Set.Icc (P j) (P iR.succ),
        Φ s = NormedSpace.exp ((s - P j) • (A + c₀ • B)) * Φ (P j) := fun s hs ↦
      matrix_exp_transition_on_Icc hΦ_cont
        (fun τ hτ ↦ hcR ▸ hasDerivAt_piecewiseExpCurve_subinterval A B k hmono c iR
          (hiR_cast.symm ▸ hτ))
        ⟨le_rfl, hiR_cast ▸ (hmono iR.castSucc_lt_succ).le⟩ hs
    have hev : Φ =ᶠ[nhds (P j)]
        fun s ↦ NormedSpace.exp ((s - P j) • (A + c₀ • B)) * Φ (P j) :=
      Filter.eventually_of_mem
        (Ioo_mem_nhds (hiL_succ ▸ hmono iL.castSucc_lt_succ) (hiR_cast ▸ hmono iR.castSucc_lt_succ))
        fun s hs ↦ (le_total s (P j)).elim (fun hsl ↦ hleft_eq s ⟨hs.1.le, hsl⟩)
          (fun hsr ↦ hright_eq s ⟨hsr, hs.2.le⟩)
    have hd := hasDerivAt_matrix_mul_const (Φ (P j))
      (hasDerivAt_exp_sub_smul_left (A + c₀ • B) (P j) (P j))
    simpa [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_matrix_congr_of_eventuallyEq hd hev
  · push Not at hmem
    let S : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ P j < t
    have h0S : (0 : Fin (k + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0_lt⟩
    let j₀ : Fin (k + 1) := S.max' ⟨0, h0S⟩
    have hj₀_lt : P j₀ < t := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hj₀_k : (j₀ : ℕ) < k := by
      by_contra hge
      have hj_eq : j₀ = Fin.last k := by ext; simp; omega
      exact not_lt.mpr ht_lt_last.le (hj_eq ▸ hj₀_lt)
    let i : Fin k := ⟨j₀, hj₀_k⟩
    have ht_lt_succ : t < P i.succ := by
      by_contra hge
      have hlt : P i.succ < t := lt_of_le_of_ne (not_lt.mp hge) (hmem i.succ)
      have hle_max : i.succ ≤ j₀ :=
        S.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      change (j₀ : ℕ) + 1 ≤ j₀ at hle_max; omega
    have ht_sub : t ∈ Set.Ioo (P i.castSucc) (P i.succ) := ⟨hj₀_lt, ht_lt_succ⟩
    exact (hc i t ht_sub).symm.trans (hc₀ t ht) ▸
      hasDerivAt_piecewiseExpCurve_subinterval A B k hmono c i ht_sub

/-- Existence of a global invertible 2×2 matrix propagator solving `Φ' = (A + u B) Φ` with
`Φ 0 = 1` for any piecewise-constant control `u`. -/
theorem exists_matrixPropagator_of_isPiecewiseConstant (A B : Matrix (Fin 2) (Fin 2) ℝ)
    {u : ℝ → ℝ} (hu : IsPiecewiseConstant u) :
    ∃ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      Φ 0 = 1 ∧ (∀ t : ℝ, IsUnit (Φ t)) ∧ Continuous Φ ∧
        ∀ a b c : ℝ, (∀ s ∈ Set.Ioo a b, u s = c) →
          ∀ t ∈ Set.Ioo a b, HasDerivAt Φ ((A + c • B) * Φ t) t := by
  classical
  have hloc : ∀ N : ℕ, ∃ Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      Ψ 0 = 1 ∧ (∀ t : ℝ, IsUnit (Ψ t)) ∧ Continuous Ψ ∧
        ∀ α β c : ℝ, -((N : ℝ) + 1) ≤ α → β ≤ (N : ℝ) + 1 →
          (∀ s ∈ Set.Ioo α β, u s = c) →
            ∀ t ∈ Set.Ioo α β, HasDerivAt Ψ ((A + c • B) * Ψ t) t := by
    intro N
    have hR : -((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by linarith
    obtain ⟨k, P, c, hmono, hP0, hPlast, hc⟩ := hu.exists_partition hR
    obtain ⟨U₀, hU₀⟩ := isUnit_piecewiseExpCurve A B k P c 0
    let U₀inv : Matrix (Fin 2) (Fin 2) ℝ := ↑(U₀⁻¹)
    refine ⟨fun t ↦ piecewiseExpCurve A B k P c t * U₀inv,
      by dsimp only; rw [← hU₀]; exact Units.mul_inv U₀,
      fun t ↦ (isUnit_piecewiseExpCurve A B k P c t).mul (Units.isUnit U₀⁻¹),
      (continuous_piecewiseExpCurve A B k P c).matrix_mul continuous_const,
      fun α β c₀ hα hβ hc₀ t ht ↦ ?_⟩
    simpa [Matrix.mul_assoc] using hasDerivAt_matrix_mul_const U₀inv
      (hasDerivAt_piecewiseExpCurve_on_Ioo A B hmono hc (hP0.symm ▸ hα) (hPlast.symm ▸ hβ) hc₀ ht)
  choose Ψ hΨ0 hΨunit hΨcont hΨderiv using hloc
  have hagree : ∀ (N₁ N₂ : ℕ), N₁ ≤ N₂ → ∀ s ∈ Set.Icc (-((N₁ : ℝ) + 1)) ((N₁ : ℝ) + 1),
      Ψ N₁ s = Ψ N₂ s := by
    intro N₁ N₂ hN s hs
    have hRle : (N₁ : ℝ) + 1 ≤ (N₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
    rcases le_total 0 s with hs0 | hs0
    · exact (matrix_ode_unique_on_Icc hu (hΨcont N₁) (hΨcont N₂) hs0
        (fun α β c hα hβ hc ↦ hΨderiv N₁ α β c (by linarith) (hβ.trans hs.2) hc)
        (fun α β c hα hβ hc ↦ hΨderiv N₂ α β c (by linarith) (hβ.trans (hs.2.trans hRle)) hc)).1
        ((hΨ0 N₁).trans (hΨ0 N₂).symm)
    · exact (matrix_ode_unique_on_Icc hu (hΨcont N₁) (hΨcont N₂) hs0
        (fun α β c hα hβ hc ↦ hΨderiv N₁ α β c (hs.1.trans hα) (by linarith) hc)
        (fun α β c hα hβ hc ↦ hΨderiv N₂ α β c
          ((by linarith : -((N₂ : ℝ) + 1) ≤ -((N₁ : ℝ) + 1)).trans (hs.1.trans hα))
          (by linarith) hc)).2
        ((hΨ0 N₁).trans (hΨ0 N₂).symm)
  let idx : ℝ → ℕ := fun t ↦ Nat.floor |t|
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Ψ (idx t) t
  have hΦ_eq_Ψ : ∀ (N : ℕ) (s : ℝ), s ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) →
      Φ s = Ψ N s := by
    intro N s hs
    have hlt : |s| < (idx s : ℝ) + 1 := Nat.lt_floor_add_one |s|
    have hs_idx : s ∈ Set.Icc (-((idx s : ℝ) + 1)) ((idx s : ℝ) + 1) :=
      ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    exact (hagree (idx s) (max N (idx s)) (le_max_right N (idx s)) s hs_idx).trans
      (hagree N (max N (idx s)) (le_max_left N (idx s)) s ⟨hs.1.le, hs.2.le⟩).symm
  refine ⟨Φ, by simpa [Φ, idx] using hΨ0 0, fun t ↦ hΨunit (idx t) t,
    continuous_iff_continuousAt.mpr fun t ↦ ?_, fun a b c hc t ht ↦ ?_⟩
  · have ht_mem : t ∈ Set.Ioo (-((idx t : ℝ) + 1)) ((idx t : ℝ) + 1) :=
      abs_lt.mp (Nat.lt_floor_add_one |t|)
    exact (hΨcont (idx t)).continuousAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) (hΦ_eq_Ψ (idx t)))
  · let N := idx t + 1
    have ht_N : t ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := by
      have hlt : |t| < (idx t : ℝ) + 1 := Nat.lt_floor_add_one |t|
      have hN : (idx t : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.le_add_right (idx t + 1) 1
      exact abs_lt.mp (hlt.trans_le hN)
    have hd := hΨderiv N (max a (-((N : ℝ) + 1))) (min b ((N : ℝ) + 1)) c
      (le_max_right _ _) (min_le_right _ _)
      (fun s hs ↦ hc s ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      t ⟨max_lt ht.1 ht_N.1, lt_min ht.2 ht_N.2⟩
    have hev : Φ =ᶠ[nhds t] Ψ N :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_N) (hΦ_eq_Ψ N)
    rw [hev.self_of_nhds]
    exact hasDerivAt_matrix_congr_of_eventuallyEq hd hev

/-- Global 2×2 matrix propagator `Φ_u(t)` of the planar bilinear system `Φ' = (A + u B) Φ`,
`Φ(0) = 1`, for piecewise-constant `u` (defaulting to `1` outside `IsPiecewiseConstant`). -/
noncomputable def bilinearPropagator (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := by
  classical
  exact if hu : IsPiecewiseConstant u then
    (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose t else 1

/-- At `t = 0`, `bilinearPropagator A B u 0 = 1`. -/
@[simp]
theorem bilinearPropagator_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) :
    bilinearPropagator A B u 0 = 1 := by
  classical
  unfold bilinearPropagator
  split_ifs with hu
  · exact (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose_spec.1
  · rfl

/-- Every value `bilinearPropagator A B u t` is invertible. -/
theorem isUnit_bilinearPropagator (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (t : ℝ) :
    IsUnit (bilinearPropagator A B u t) := by
  classical
  unfold bilinearPropagator
  split_ifs with hu
  · exact (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose_spec.2.1 t
  · exact isUnit_one

/-- For any piecewise-constant `u`, `t ↦ bilinearPropagator A B u t` is continuous on `ℝ`. -/
theorem continuous_bilinearPropagator {u : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hu : IsPiecewiseConstant u) :
    Continuous (bilinearPropagator A B u) := by
  have heq : bilinearPropagator A B u =
      (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose := by
    classical
    funext t
    unfold bilinearPropagator
    split_ifs
    rfl
  rw [heq]
  exact (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose_spec.2.2.1

/-- On any `(a, b)` where a piecewise-constant `u` equals `c`, `bilinearPropagator A B u` satisfies
`Φ'(t) = (A + c • B) * Φ(t)`. -/
theorem hasDerivAt_bilinearPropagator {u : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hu : IsPiecewiseConstant u) {a b c t : ℝ} (hc : ∀ s ∈ Set.Ioo a b, u s = c)
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (bilinearPropagator A B u) ((A + c • B) * bilinearPropagator A B u t) t := by
  have heq : bilinearPropagator A B u =
      (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose := by
    classical
    funext s
    unfold bilinearPropagator
    split_ifs
    rfl
  rw [heq]
  exact (exists_matrixPropagator_of_isPiecewiseConstant A B hu).choose_spec.2.2.2 a b c hc t ht

/-- For a constant control `Function.const ℝ c`, `bilinearPropagator` equals
`exp (t • (A + c • B))`. -/
@[simp]
theorem bilinearPropagator_const (A B : Matrix (Fin 2) (Fin 2) ℝ) (c t : ℝ) :
    bilinearPropagator A B (Function.const ℝ c) t = NormedSpace.exp (t • (A + c • B)) := by
  have hu := isPiecewiseConstant_const c
  have hd_exp : ∀ a b c' : ℝ, (∀ s ∈ Set.Ioo a b, Function.const ℝ c s = c') →
      ∀ τ ∈ Set.Ioo a b, HasDerivAt (fun s ↦ NormedSpace.exp (s • (A + c • B)))
        ((A + c' • B) * NormedSpace.exp (τ • (A + c • B))) τ := by
    intro a b c' hc' τ hτ
    have hc_eq : c' = c := (hc' τ hτ).symm
    subst hc_eq
    simpa [sub_zero] using hasDerivAt_exp_sub_smul_left (A + c' • B) 0 τ
  rcases le_total 0 t with ht | ht
  · exact (matrix_ode_unique_on_Icc hu (continuous_bilinearPropagator A B hu)
      (continuous_exp_smul_of_continuous continuous_id _) ht
      (fun α β c' _ _ hc' τ hτ ↦ hasDerivAt_bilinearPropagator A B hu hc' hτ)
      (fun α β c' _ _ hc' ↦ hd_exp α β c' hc')).1 (by simp)
  · exact (matrix_ode_unique_on_Icc hu (continuous_bilinearPropagator A B hu)
      (continuous_exp_smul_of_continuous continuous_id _) ht
      (fun α β c' _ _ hc' τ hτ ↦ hasDerivAt_bilinearPropagator A B hu hc' hτ)
      (fun α β c' _ _ hc' ↦ hd_exp α β c' hc')).2 (by simp)

/-- Semigroup cocycle law for concatenated piecewise-constant controls at `T₁ ≥ 0`. -/
theorem bilinearPropagator_piecewise_lt_add {u₁ u₂ : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : IsPiecewiseConstant u₁) (h₂ : IsPiecewiseConstant u₂) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    bilinearPropagator A B (fun s ↦ if s < T₁ then u₁ s else u₂ (s - T₁)) (T₁ + T₂) =
      bilinearPropagator A B u₂ T₂ * bilinearPropagator A B u₁ T₁ := by
  let u : ℝ → ℝ := fun s ↦ if s < T₁ then u₁ s else u₂ (s - T₁)
  have hu : IsPiecewiseConstant u := h₁.piecewise_lt h₂ T₁
  have h_at_T₁ : bilinearPropagator A B u T₁ = bilinearPropagator A B u₁ T₁ :=
    (matrix_ode_unique_on_Icc h₁ (continuous_bilinearPropagator A B hu)
      (continuous_bilinearPropagator A B h₁) hT₁
      (fun α β c _ hβ hc τ hτ ↦ hasDerivAt_bilinearPropagator A B hu
        (fun s hs ↦ by simpa [u, hs.2.trans_le hβ] using hc s hs) hτ)
      (fun α β c _ _ hc τ hτ ↦ hasDerivAt_bilinearPropagator A B h₁ hc hτ)).1 (by simp)
  exact (matrix_ode_unique_on_Icc (Φ₁ := fun s ↦ bilinearPropagator A B u (T₁ + s))
    (Φ₂ := fun s ↦ bilinearPropagator A B u₂ s * bilinearPropagator A B u₁ T₁) h₂
    ((continuous_bilinearPropagator A B hu).comp (continuous_const.add continuous_id))
    ((continuous_bilinearPropagator A B h₂).matrix_mul continuous_const) hT₂
    (fun α β c hα _ hc τ hτ ↦ hasDerivAt_matrix_comp_add_left T₁ τ <|
      hasDerivAt_bilinearPropagator A B hu (a := T₁ + α) (b := T₁ + β) (c := c) (t := T₁ + τ)
        (fun s hs ↦ by
          have hnot : ¬ s < T₁ := not_lt.mpr (by linarith [hs.1, hα])
          simpa [u, hnot] using hc (s - T₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    (fun α β c _ _ hc τ hτ ↦ by
      simpa [Matrix.mul_assoc] using hasDerivAt_matrix_mul_const
        (bilinearPropagator A B u₁ T₁) (hasDerivAt_bilinearPropagator A B h₂ hc hτ))).1
    (by simp [h_at_T₁])

/-- Global state trajectory `t ↦ Φ_u(t) *ᵥ x₀` of `x' = (A + u B) x` starting from `x₀`. -/
noncomputable def bilinearTrajectory (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  bilinearPropagator A B u t *ᵥ x₀

/-- Definitional expansion of `bilinearTrajectory`. -/
theorem bilinearTrajectory_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) :
    bilinearTrajectory A B u x₀ t = bilinearPropagator A B u t *ᵥ x₀ := rfl

/-- At `t = 0`, `bilinearTrajectory A B u x₀ 0 = x₀`. -/
@[simp]
theorem bilinearTrajectory_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (x₀ : Fin 2 → ℝ) :
    bilinearTrajectory A B u x₀ 0 = x₀ := by simp [bilinearTrajectory]

/-- For a constant control `Function.const ℝ c`, `bilinearTrajectory` equals
`exp (t • (A + c • B)) *ᵥ x₀`. -/
@[simp]
theorem bilinearTrajectory_const (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (x₀ : Fin 2 → ℝ)
    (t : ℝ) :
    bilinearTrajectory A B (Function.const ℝ c) x₀ t =
      NormedSpace.exp (t • (A + c • B)) *ᵥ x₀ := by simp [bilinearTrajectory]

/-- Scalar linearity of `bilinearTrajectory` in the initial state `x₀`. -/
theorem bilinearTrajectory_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ) (r : ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) :
    bilinearTrajectory A B u (r • x₀) t = r • bilinearTrajectory A B u x₀ t :=
  Matrix.mulVec_smul _ r x₀

/-- Concatenation law for `bilinearTrajectory` under switching at `T₁ ≥ 0`. -/
theorem bilinearTrajectory_piecewise_lt_add {u₁ u₂ : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : IsPiecewiseConstant u₁) (h₂ : IsPiecewiseConstant u₂) (x₀ : Fin 2 → ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    bilinearTrajectory A B (fun s ↦ if s < T₁ then u₁ s else u₂ (s - T₁)) x₀ (T₁ + T₂) =
      bilinearTrajectory A B u₂ (bilinearTrajectory A B u₁ x₀ T₁) T₂ := by
  rw [bilinearTrajectory_def, bilinearPropagator_piecewise_lt_add A B h₁ h₂ hT₁ hT₂,
    ← Matrix.mulVec_mulVec, ← bilinearTrajectory_def, ← bilinearTrajectory_def]

/-- Nonvanishing invariance: `bilinearTrajectory A B u x₀ t ≠ 0 ↔ x₀ ≠ 0`. -/
theorem bilinearTrajectory_ne_zero_iff (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) :
    bilinearTrajectory A B u x₀ t ≠ 0 ↔ x₀ ≠ 0 := by
  refine not_congr ⟨fun h0 ↦ ?_, fun hx₀ ↦ by simp [bilinearTrajectory, hx₀]⟩
  obtain ⟨U, hU⟩ := isUnit_bilinearPropagator A B u t
  have h1 : (↑(U⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (bilinearPropagator A B u t *ᵥ x₀) = 0 := by
    rw [← bilinearTrajectory_def, h0, Matrix.mulVec_zero]
  rwa [← hU, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h1

/-- For `u ∈ admissibleControls`, `bilinearTrajectory A B u x₀` satisfies `IsBilinearTrajectory`. -/
theorem isBilinearTrajectory_bilinearTrajectory {u : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hu : u ∈ admissibleControls) (x₀ : Fin 2 → ℝ) :
    IsBilinearTrajectory A B u x₀ (bilinearTrajectory A B u x₀) := by
  refine ⟨bilinearTrajectory_zero A B u x₀,
    (continuous_bilinearPropagator A B hu).matrix_mulVec continuous_const, fun a b c hc t ht ↦ ?_⟩
  change HasDerivAt (fun s ↦ bilinearPropagator A B u s *ᵥ x₀)
    ((A + c • B) *ᵥ (bilinearPropagator A B u t *ᵥ x₀)) t
  rw [Matrix.mulVec_mulVec]
  exact hasDerivAt_matrix_mulVec_const x₀ (hasDerivAt_bilinearPropagator A B hu hc ht)

/-- Global ODE uniqueness: every `IsBilinearTrajectory` for `u ∈ admissibleControls` equals
`bilinearTrajectory A B u x₀`. -/
theorem eq_bilinearTrajectory_of_isBilinearTrajectory {u : ℝ → ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hu : u ∈ admissibleControls) {x₀ : Fin 2 → ℝ}
    {φ : ℝ → Fin 2 → ℝ} (hφ : IsBilinearTrajectory A B u x₀ φ) :
    φ = bilinearTrajectory A B u x₀ := by
  have hbt := isBilinearTrajectory_bilinearTrajectory A B hu x₀
  funext t
  rcases le_total 0 t with ht | ht
  · exact (mulVec_ode_unique_on_Icc hu hφ.2.1 hbt.2.1 ht
      (fun α β c _ _ hc ↦ hφ.2.2 α β c hc)
      (fun α β c _ _ hc ↦ hbt.2.2 α β c hc)).1 (hφ.1.trans hbt.1.symm)
  · exact (mulVec_ode_unique_on_Icc hu hφ.2.1 hbt.2.1 ht
      (fun α β c _ _ hc ↦ hφ.2.2 α β c hc)
      (fun α β c _ _ hc ↦ hbt.2.2 α β c hc)).2 (hφ.1.trans hbt.1.symm)

/-- Forward matrix submonoid generated by `exp (s • (A + c • B))` (`s ≥ 0`, `c : ℝ`). -/
def forwardPropagatorSubmonoid (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Submonoid (Matrix (Fin 2) (Fin 2) ℝ) :=
  Submonoid.closure {M | ∃ s ≥ (0 : ℝ), ∃ c : ℝ, NormedSpace.exp (s • (A + c • B)) = M}

/-- Definitional expansion of `forwardPropagatorSubmonoid`. -/
theorem forwardPropagatorSubmonoid_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    forwardPropagatorSubmonoid A B =
      Submonoid.closure {M | ∃ s ≥ (0 : ℝ), ∃ c : ℝ, NormedSpace.exp (s • (A + c • B)) = M} := rfl

/-- Every nonnegative-time constant-control exponential lies in `forwardPropagatorSubmonoid`. -/
theorem exp_smul_mem_forwardPropagatorSubmonoid {A B : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ}
    (hs : 0 ≤ s) (c : ℝ) :
    NormedSpace.exp (s • (A + c • B)) ∈ forwardPropagatorSubmonoid A B :=
  Submonoid.subset_closure ⟨s, hs, c, rfl⟩

/-- Membership in `forwardPropagatorSubmonoid A B` is equivalent to reachability as
`bilinearPropagator A B u T` for some `u ∈ admissibleControls` and `T ≥ 0`. -/
theorem mem_forwardPropagatorSubmonoid_iff (A B M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ∈ forwardPropagatorSubmonoid A B ↔
      ∃ u ∈ admissibleControls, ∃ T ≥ 0, bilinearPropagator A B u T = M := by
  refine ⟨fun hM ↦ Submonoid.closure_induction
    (fun _ ⟨s, hs, c, hEq⟩ ↦ ⟨Function.const ℝ c, const_mem_admissibleControls c, s, hs,
      (bilinearPropagator_const A B c s).trans hEq⟩)
    ⟨Function.const ℝ 0, const_mem_admissibleControls 0, 0, le_rfl, bilinearPropagator_zero A B _⟩
    (fun _ _ _ _ ⟨u₁, hu₁, T₁, hT₁, h₁⟩ ⟨u₂, hu₂, T₂, hT₂, h₂⟩ ↦
      ⟨fun s ↦ if s < T₂ then u₂ s else u₁ (s - T₂), hu₂.piecewise_lt hu₁ T₂, T₂ + T₁,
        add_nonneg hT₂ hT₁,
        (bilinearPropagator_piecewise_lt_add A B hu₂ hu₁ hT₂ hT₁).trans (by rw [h₁, h₂])⟩)
    hM, ?_⟩
  rintro ⟨u, hu, T, hT, rfl⟩
  obtain ⟨k, P, c, hmono, hP0, hPlast, hc⟩ := hu.exists_partition hT
  have hstep : ∀ m : ℕ, (hm : m < k + 1) →
      bilinearPropagator A B u (P ⟨m, hm⟩) ∈ forwardPropagatorSubmonoid A B := by
    intro m hm
    induction m with
    | zero =>
      rw [show (⟨0, hm⟩ : Fin (k + 1)) = 0 from rfl, hP0, bilinearPropagator_zero]
      exact (forwardPropagatorSubmonoid A B).one_mem
    | succ m ih =>
      let i : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hle : P i.castSucc ≤ P i.succ := (hmono i.castSucc_lt_succ).le
      have htr := matrix_exp_transition_on_Icc (continuous_bilinearPropagator A B hu)
        (fun t ht ↦ hasDerivAt_bilinearPropagator A B hu (hc i) ht) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
      change bilinearPropagator A B u (P i.succ) ∈ forwardPropagatorSubmonoid A B
      rw [htr]
      exact (forwardPropagatorSubmonoid A B).mul_mem
        (exp_smul_mem_forwardPropagatorSubmonoid (sub_nonneg.mpr hle) (c i))
        (ih (Nat.lt_trans i.2 (Nat.lt_succ_self k)))
  have hend := hstep k (Nat.lt_succ_self k)
  change bilinearPropagator A B u (P (Fin.last k)) ∈ forwardPropagatorSubmonoid A B at hend
  rwa [hPlast] at hend

/-- Every matrix in `forwardPropagatorSubmonoid A B` is invertible. -/
theorem isUnit_of_mem_forwardPropagatorSubmonoid {A B M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ forwardPropagatorSubmonoid A B) : IsUnit M := by
  obtain ⟨u, -, T, -, rfl⟩ := (mem_forwardPropagatorSubmonoid_iff A B M).mp hM
  exact isUnit_bilinearPropagator A B u T

/-- Every matrix in `forwardPropagatorSubmonoid A B` preserves nonzero vectors. -/
theorem mulVec_ne_zero_of_mem_forwardPropagatorSubmonoid {A B M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ forwardPropagatorSubmonoid A B) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    M *ᵥ x ≠ 0 := by
  obtain ⟨u, -, T, -, rfl⟩ := (mem_forwardPropagatorSubmonoid_iff A B M).mp hM
  exact (bilinearTrajectory_ne_zero_iff A B u x T).mpr hx

private lemma exp_smul_one_fin_two (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdiag : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_exp : Real.exp c • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal (fun _ : Fin 2 ↦ Real.exp c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.exp_diagonal, hdiag_exp]; congr 1; ext i
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (fun _ : Fin 2 ↦ c) ^ k) :=
    Pi.summable.mpr fun _ ↦ by
      simpa [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial c
  rw [Pi.tsum_apply hsum]; simp

/-- **Metzler exponential nonnegativity**: if `0 ≤ M 0 1` and `0 ≤ M 1 0`, then for every `t ≥ 0`
all four entries of `NormedSpace.exp (t • M)` are nonnegative. -/
theorem exp_smul_nonneg_of_offDiag_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 ≤ M 0 1) (h10 : 0 ≤ M 1 0) {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    0 ≤ (NormedSpace.exp (t • M)) i j := by
  let α : ℝ := |M 0 0| + |M 1 1|
  let N : Matrix (Fin 2) (Fin 2) ℝ := M + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hN_nonneg : ∀ p q : Fin 2, 0 ≤ N p q := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [N, α, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]; linarith [neg_abs_le (M 0 0), abs_nonneg (M 1 1)]
    · simpa [N] using h01
    · simpa [N] using h10
    · simp only [N, α, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]; linarith [abs_nonneg (M 0 0), neg_abs_le (M 1 1)]
  let P : Matrix (Fin 2) (Fin 2) ℝ := t • N
  have hP_nonneg : ∀ p q : Fin 2, 0 ≤ P p q := fun p q ↦ mul_nonneg ht (hN_nonneg p q)
  have hP_pow : ∀ (k : ℕ) (p q : Fin 2), 0 ≤ (P ^ k) p q := fun k ↦ by
    induction k with
    | zero => intro p q; by_cases hpq : p = q <;> simp [hpq]
    | succ k ih =>
      intro p q; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih p r) (hP_nonneg r q)
  have hexpP_nonneg : 0 ≤ (NormedSpace.exp P) i j := by
    rw [← toEndCLM_apply_single (NormedSpace.exp P) i j, toEndCLM_map_exp,
      NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    let evalIJ : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))
    have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM P) ^ k) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM P)
    have hhas := hsum_end.hasSum.map evalIJ.toLinearMap.toAddMonoidHom evalIJ.continuous
    have htsum : evalIJ (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • toEndCLM P ^ n) =
        ∑' k : ℕ, evalIJ (((k.factorial : ℝ)⁻¹) • toEndCLM P ^ k) := hhas.tsum_eq.symm
    change 0 ≤ evalIJ (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • toEndCLM P ^ n)
    rw [htsum]
    refine tsum_nonneg fun k ↦ ?_
    rw [map_smul, smul_eq_mul, ← map_pow]
    have hterm : evalIJ (toEndCLM (P ^ k)) = (P ^ k) i j := toEndCLM_apply_single (P ^ k) i j
    rw [hterm]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k.factorial)) (hP_pow k i j)
  have hsplit : t • M = (-(t * α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + P := by
    ext p q; simp only [P, N, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcomm : Commute ((-(t * α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P :=
    (Commute.one_left P).smul_left (-(t * α))
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_fin_two, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexpP_nonneg

/-- Controllability of `x' = (A + u B) x` on the punctured plane `ℝ² \ {0}`. -/
def IsControllableOnNonzero (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x₀ y : Fin 2 → ℝ, x₀ ≠ 0 → y ≠ 0 →
    ∃ u ∈ admissibleControls, ∃ T ≥ 0, bilinearTrajectory A B u x₀ T = y

/-- Definitional expansion of `IsControllableOnNonzero`. -/
theorem isControllableOnNonzero_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsControllableOnNonzero A B ↔
      ∀ x₀ y : Fin 2 → ℝ, x₀ ≠ 0 → y ≠ 0 →
        ∃ u ∈ admissibleControls, ∃ T ≥ 0, bilinearTrajectory A B u x₀ T = y := Iff.rfl

/-- Semigroup characterization of `IsControllableOnNonzero` via `forwardPropagatorSubmonoid`. -/
theorem isControllableOnNonzero_iff_forwardPropagatorSubmonoid
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsControllableOnNonzero A B ↔
      ∀ x₀ y : Fin 2 → ℝ, x₀ ≠ 0 → y ≠ 0 →
        ∃ M ∈ forwardPropagatorSubmonoid A B, M *ᵥ x₀ = y := by
  refine ⟨fun h x₀ y hx₀ hy ↦ ?_, fun h x₀ y hx₀ hy ↦ ?_⟩
  · obtain ⟨u, hu, T, hT, htraj⟩ := h x₀ y hx₀ hy
    exact ⟨bilinearPropagator A B u T,
      (mem_forwardPropagatorSubmonoid_iff A B _).mpr ⟨u, hu, T, hT, rfl⟩, htraj⟩
  · obtain ⟨M, hM, hMy⟩ := h x₀ y hx₀ hy
    obtain ⟨u, hu, T, hT, rfl⟩ := (mem_forwardPropagatorSubmonoid_iff A B M).mp hM
    exact ⟨u, hu, T, hT, hMy⟩

/-! ### 3. Induced angular system, polar/Riccati equations, and projective controllability -/

/-- Standard Euclidean norm `√(x₀² + x₁²)` on `Fin 2 → ℝ`. -/
noncomputable def euclidNorm (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Definitional expansion of `euclidNorm`. -/
theorem euclidNorm_def (x : Fin 2 → ℝ) : euclidNorm x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl

/-- `euclidNorm x` is always nonnegative. -/
theorem euclidNorm_nonneg (x : Fin 2 → ℝ) : 0 ≤ euclidNorm x := Real.sqrt_nonneg _

/-- Squaring `euclidNorm x` recovers `x 0 ^ 2 + x 1 ^ 2`. -/
theorem euclidNorm_sq (x : Fin 2 → ℝ) : euclidNorm x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `euclidNorm 0 = 0`. -/
@[simp]
theorem euclidNorm_zero : euclidNorm 0 = 0 := by simp [euclidNorm]

/-- `0 < euclidNorm x` if and only if `x ≠ 0`. -/
theorem euclidNorm_pos_iff {x : Fin 2 → ℝ} : 0 < euclidNorm x ↔ x ≠ 0 := by
  rw [euclidNorm_def, Real.sqrt_pos]
  refine ⟨fun h hx ↦ by simp [hx] at h, fun hx ↦ ?_⟩
  by_contra hle
  apply hx
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply]
  exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩

/-- Nonnegative scalar homogeneity `euclidNorm (r • x) = r * euclidNorm x` for `r ≥ 0`. -/
theorem euclidNorm_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x : Fin 2 → ℝ) :
    euclidNorm (r • x) = r * euclidNorm x := by
  rw [euclidNorm_def, euclidNorm_def]
  have hsq : (r • x) 0 ^ 2 + (r • x) 1 ^ 2 = r ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Induced angular vector field `h(M, s) = (M - (sᵀ M s) I₂) s` on `Fin 2 → ℝ`. -/
def angularField (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (M - (dotProduct s (M *ᵥ s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ s

/-- Definitional expansion of `angularField`. -/
theorem angularField_def (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    angularField M s = (M - (dotProduct s (M *ᵥ s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ s := rfl

/-- Expanded vector difference form `angularField M s = M *ᵥ s - (s ⬝ᵥ (M *ᵥ s)) • s`. -/
theorem angularField_eq_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    angularField M s = M *ᵥ s - (dotProduct s (M *ᵥ s)) • s := by
  rw [angularField_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Antipodal equivariance `angularField M (-s) = -angularField M s`. -/
theorem angularField_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    angularField M (-s) = -angularField M s := by
  simp [angularField_eq_sub, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, smul_neg,
    sub_eq_add_neg, add_comm]

/-- Additivity of `angularField` in the matrix argument. -/
theorem angularField_add (A B : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    angularField (A + B) s = angularField A s + angularField B s := by
  ext i
  simp only [angularField_eq_sub, Matrix.add_mulVec, dotProduct_add, add_smul, Pi.sub_apply,
    Pi.add_apply]
  ring

/-- Scalar linearity of `angularField` in the matrix argument. -/
theorem angularField_smul_left (c : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ) :
    angularField (c • B) s = c • angularField B s := by
  ext i
  simp only [angularField_eq_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Pi.sub_apply,
    Pi.smul_apply]
  ring

/-- Explicit homogeneous cubic coordinate expansion of `angularField A s + u • angularField B s` on
the unit circle `s 0 ^ 2 + s 1 ^ 2 = 1`. -/
theorem angularField_add_smul_coords (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ)
    {s : Fin 2 → ℝ} (hs : s 0 ^ 2 + s 1 ^ 2 = 1) :
    angularField A s + u • angularField B s =
      ![(A 0 0 + u * B 0 0) * s 0 * s 1 ^ 2 + (A 0 1 + u * B 0 1) * s 1 ^ 3 -
          (A 1 0 + u * B 1 0) * s 0 ^ 2 * s 1 - (A 1 1 + u * B 1 1) * s 0 * s 1 ^ 2,
        -(A 0 0 + u * B 0 0) * s 0 ^ 2 * s 1 - (A 0 1 + u * B 0 1) * s 0 * s 1 ^ 2 +
          (A 1 0 + u * B 1 0) * s 0 ^ 3 + (A 1 1 + u * B 1 1) * s 0 ^ 2 * s 1] := by
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [angularField_eq_sub, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    linear_combination ((A 0 0 + u * B 0 0) * s 0 + (A 0 1 + u * B 0 1) * s 1) * hs.symm
  · simp only [angularField_eq_sub, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination ((A 1 0 + u * B 1 0) * s 0 + (A 1 1 + u * B 1 1) * s 1) * hs.symm

/-- Radially normalized trajectory `s(t) = ‖x(t)‖⁻¹ • x(t)` on the unit circle. -/
noncomputable def unitTrajectory (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  (euclidNorm (bilinearTrajectory A B u x₀ t))⁻¹ • bilinearTrajectory A B u x₀ t

/-- Definitional expansion of `unitTrajectory`. -/
theorem unitTrajectory_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (x₀ : Fin 2 → ℝ) (t : ℝ) :
    unitTrajectory A B u x₀ t =
      (euclidNorm (bilinearTrajectory A B u x₀ t))⁻¹ • bilinearTrajectory A B u x₀ t := rfl

/-- For `x₀ ≠ 0`, `unitTrajectory A B u x₀ t` lies on the unit circle `s₀² + s₁² = 1`. -/
theorem unitTrajectory_sq_add_sq (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    unitTrajectory A B u x₀ t 0 ^ 2 + unitTrajectory A B u x₀ t 1 ^ 2 = 1 := by
  have hx : bilinearTrajectory A B u x₀ t ≠ 0 :=
    (bilinearTrajectory_ne_zero_iff A B u x₀ t).mpr hx₀
  have hr_ne : euclidNorm (bilinearTrajectory A B u x₀ t) ≠ 0 := (euclidNorm_pos_iff.mpr hx).ne'
  have hsq := euclidNorm_sq (bilinearTrajectory A B u x₀ t)
  simp only [unitTrajectory_def, Pi.smul_apply, smul_eq_mul]
  field_simp [hr_ne]
  linarith

/-- Projected angular ODE on the unit circle: when `u ∈ admissibleControls` equals `c` on `(a, b)`
and `x₀ ≠ 0`, `unitTrajectory A B u x₀` satisfies
`s'(t) = angularField A (s(t)) + c • angularField B (s(t))`. -/
theorem hasDerivAt_unitTrajectory {u : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hu : u ∈ admissibleControls) {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) {a b c t : ℝ}
    (hc : ∀ τ ∈ Set.Ioo a b, u τ = c) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (unitTrajectory A B u x₀)
      (angularField A (unitTrajectory A B u x₀ t) +
        c • angularField B (unitTrajectory A B u x₀ t)) t := by
  let φ := bilinearTrajectory A B u x₀
  let M := A + c • B
  have hφ : HasDerivAt φ (M *ᵥ φ t) t :=
    (isBilinearTrajectory_bilinearTrajectory A B hu x₀).2.2 a b c hc t ht
  have hφi := hasDerivAt_pi.mp hφ
  have hx : φ t ≠ 0 := (bilinearTrajectory_ne_zero_iff A B u x₀ t).mpr hx₀
  have hr_ne : euclidNorm (φ t) ≠ 0 := (euclidNorm_pos_iff.mpr hx).ne'
  have hsq_ne : φ t 0 ^ 2 + φ t 1 ^ 2 ≠ 0 := euclidNorm_sq (φ t) ▸ pow_ne_zero 2 hr_ne
  have hd_sq0 : HasDerivAt (fun τ ↦ φ τ 0 ^ 2) (2 * φ t 0 * (M *ᵥ φ t) 0) t :=
    ((hφi 0).pow 2).congr_deriv (by ring)
  have hd_sq1 : HasDerivAt (fun τ ↦ φ τ 1 ^ 2) (2 * φ t 1 * (M *ᵥ φ t) 1) t :=
    ((hφi 1).pow 2).congr_deriv (by ring)
  have hd_inv := ((hd_sq0.add hd_sq1).sqrt hsq_ne).inv hr_ne
  rw [← angularField_smul_left, ← angularField_add, hasDerivAt_pi]
  intro i
  refine (hd_inv.mul (hφi i)).congr_deriv ?_
  change (-((2 * φ t 0 * (M *ᵥ φ t) 0 + 2 * φ t 1 * (M *ᵥ φ t) 1) / (2 * euclidNorm (φ t))) /
        euclidNorm (φ t) ^ 2) * φ t i + (euclidNorm (φ t))⁻¹ * (M *ᵥ φ t) i =
      angularField M ((euclidNorm (φ t))⁻¹ • φ t) i
  rw [angularField_eq_sub, Matrix.mulVec_smul]
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hr_ne]
  ring

/-- Polar trigonometric coefficient `P(u) = (A 0 1 + A 1 0) + u * (B 0 1 + B 1 0)`. -/
def angularP (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  (A 0 1 + A 1 0) + u * (B 0 1 + B 1 0)

/-- Definitional expansion of `angularP`. -/
theorem angularP_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularP A B u = (A 0 1 + A 1 0) + u * (B 0 1 + B 1 0) := rfl

/-- Polar trigonometric coefficient `Q(u) = (A 1 1 - A 0 0) + u * (B 1 1 - B 0 0)`. -/
def angularQ (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  (A 1 1 - A 0 0) + u * (B 1 1 - B 0 0)

/-- Definitional expansion of `angularQ`. -/
theorem angularQ_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularQ A B u = (A 1 1 - A 0 0) + u * (B 1 1 - B 0 0) := rfl

/-- Polar trigonometric coefficient `R(u) = (A 1 0 - A 0 1) + u * (B 1 0 - B 0 1)`. -/
def angularR (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : ℝ :=
  (A 1 0 - A 0 1) + u * (B 1 0 - B 0 1)

/-- Definitional expansion of `angularR`. -/
theorem angularR_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    angularR A B u = (A 1 0 - A 0 1) + u * (B 1 0 - B 0 1) := rfl

/-- Double-angle reduction of the polar angular ODE right-hand side into
`(1 / 2) * (P cos (2θ) + Q sin (2θ) + R)`. -/
theorem polar_rhs_eq_half_trig (A B : Matrix (Fin 2) (Fin 2) ℝ) (u θ : ℝ) :
    ((A 1 1 - A 0 0) + u * (B 1 1 - B 0 0)) * Real.cos θ * Real.sin θ -
        (A 0 1 + u * B 0 1) * Real.sin θ ^ 2 + (A 1 0 + u * B 1 0) * Real.cos θ ^ 2 =
      (1 / 2) * (angularP A B u * Real.cos (2 * θ) + angularQ A B u * Real.sin (2 * θ) +
        angularR A B u) := by
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [angularP_def, angularQ_def, angularR_def, Real.cos_two_mul', Real.sin_two_mul, hsin2]
  ring

/-- Lifting a polar ODE solution `θ` to `τ ↦ ![cos (θ τ), sin (θ τ)]` solves the angular ODE on
the unit circle. -/
theorem hasDerivAt_polar_unitCurve (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) {θ : ℝ → ℝ}
    {t : ℝ} (hθ : HasDerivAt θ ((1 / 2) * (angularP A B u * Real.cos (2 * θ t) +
      angularQ A B u * Real.sin (2 * θ t) + angularR A B u)) t) :
    HasDerivAt (fun τ ↦ ![Real.cos (θ τ), Real.sin (θ τ)])
      (angularField A ![Real.cos (θ t), Real.sin (θ t)] +
        u • angularField B ![Real.cos (θ t), Real.sin (θ t)]) t := by
  have hsq : (![Real.cos (θ t), Real.sin (θ t)] : Fin 2 → ℝ) 0 ^ 2 +
      (![Real.cos (θ t), Real.sin (θ t)] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
    simp [Real.cos_sq_add_sin_sq]
  rw [angularField_add_smul_coords A B u hsq, hasDerivAt_pi, Fin.forall_fin_two]
  have hθ' : HasDerivAt θ (((A 1 1 - A 0 0) + u * (B 1 1 - B 0 0)) * Real.cos (θ t) *
        Real.sin (θ t) - (A 0 1 + u * B 0 1) * Real.sin (θ t) ^ 2 +
        (A 1 0 + u * B 1 0) * Real.cos (θ t) ^ 2) t :=
    (polar_rhs_eq_half_trig A B u (θ t)).symm ▸ hθ
  refine ⟨?_, ?_⟩
  · refine hθ'.cos.congr_deriv ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · refine hθ'.sin.congr_deriv ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Tangent Riccati substitution: if `θ` solves the polar ODE at `t` with `cos (θ t) ≠ 0`, then
`v(τ) = tan (θ τ)` satisfies `v' = (1 / 2) * ((R - P) v² + 2 Q v + (R + P))` at `t`. -/
theorem hasDerivAt_tan_polar_riccati (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) {θ : ℝ → ℝ}
    {t : ℝ} (hθ : HasDerivAt θ ((1 / 2) * (angularP A B u * Real.cos (2 * θ t) +
      angularQ A B u * Real.sin (2 * θ t) + angularR A B u)) t)
    (hcos : Real.cos (θ t) ≠ 0) :
    HasDerivAt (fun τ ↦ Real.tan (θ τ))
      ((1 / 2) * ((angularR A B u - angularP A B u) * Real.tan (θ t) ^ 2 +
        2 * angularQ A B u * Real.tan (θ t) + (angularR A B u + angularP A B u))) t := by
  refine ((Real.hasDerivAt_tan hcos).comp t hθ).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.cos_two_mul', Real.sin_two_mul]
  field_simp [hcos]
  linear_combination -(angularR A B u) * Real.cos_sq_add_sin_sq (θ t)

/-- Induced projective trajectory on `Projectivization ℝ (Fin 2 → ℝ)` descended from
`bilinearTrajectory`. -/
noncomputable def projectiveTrajectory (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (p₀ : Projectivization ℝ (Fin 2 → ℝ)) (t : ℝ) : Projectivization ℝ (Fin 2 → ℝ) :=
  Projectivization.lift
    (fun x : { v : Fin 2 → ℝ // v ≠ 0 } ↦
      Projectivization.mk ℝ (bilinearTrajectory A B u x.1 t)
        ((bilinearTrajectory_ne_zero_iff A B u x.1 t).mpr x.2))
    (fun _ _ r hr ↦ (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
      ⟨r, by simp [hr, bilinearTrajectory_smul]⟩)
    p₀

/-- Evaluating `projectiveTrajectory` on `Projectivization.mk ℝ x₀ hx₀` projects
`bilinearTrajectory A B u x₀ t`. -/
@[simp]
theorem projectiveTrajectory_mk (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    projectiveTrajectory A B u (Projectivization.mk ℝ x₀ hx₀) t =
      Projectivization.mk ℝ (bilinearTrajectory A B u x₀ t)
        ((bilinearTrajectory_ne_zero_iff A B u x₀ t).mpr hx₀) := rfl

/-- At `t = 0`, `projectiveTrajectory A B u p₀ 0 = p₀`. -/
@[simp]
theorem projectiveTrajectory_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ)
    (p₀ : Projectivization ℝ (Fin 2 → ℝ)) :
    projectiveTrajectory A B u p₀ 0 = p₀ := by
  induction p₀ using Projectivization.ind with | h x₀ hx₀ => simp

/-- Concatenation law for `projectiveTrajectory` under switching at `T₁ ≥ 0`. -/
theorem projectiveTrajectory_piecewise_lt_add {u₁ u₂ : ℝ → ℝ} (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : IsPiecewiseConstant u₁) (h₂ : IsPiecewiseConstant u₂)
    (p₀ : Projectivization ℝ (Fin 2 → ℝ)) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    projectiveTrajectory A B (fun s ↦ if s < T₁ then u₁ s else u₂ (s - T₁)) p₀ (T₁ + T₂) =
      projectiveTrajectory A B u₂ (projectiveTrajectory A B u₁ p₀ T₁) T₂ := by
  induction p₀ using Projectivization.ind with
  | h x₀ hx₀ =>
    simp only [projectiveTrajectory_mk, bilinearTrajectory_piecewise_lt_add A B h₁ h₂ x₀ hT₁ hT₂]

/-- Controllability of the induced angular system on `Projectivization ℝ (Fin 2 → ℝ)`. -/
def IsProjectiveControllable (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ p₀ p₁ : Projectivization ℝ (Fin 2 → ℝ),
    ∃ u ∈ admissibleControls, ∃ T ≥ 0, projectiveTrajectory A B u p₀ T = p₁

/-- Definitional expansion of `IsProjectiveControllable`. -/
theorem isProjectiveControllable_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProjectiveControllable A B ↔
      ∀ p₀ p₁ : Projectivization ℝ (Fin 2 → ℝ),
        ∃ u ∈ admissibleControls, ∃ T ≥ 0, projectiveTrajectory A B u p₀ T = p₁ := Iff.rfl

/-- Semigroup characterization of `IsProjectiveControllable` via `forwardPropagatorSubmonoid`. -/
theorem isProjectiveControllable_iff_forwardPropagatorSubmonoid
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProjectiveControllable A B ↔
      ∀ x₀ y : Fin 2 → ℝ, x₀ ≠ 0 → y ≠ 0 →
        ∃ M ∈ forwardPropagatorSubmonoid A B, ∃ c : ℝ, c ≠ 0 ∧ M *ᵥ x₀ = c • y := by
  refine ⟨fun h x₀ y hx₀ hy ↦ ?_, fun h p₀ p₁ ↦ ?_⟩
  · obtain ⟨u, hu, T, hT, hp⟩ := h (Projectivization.mk ℝ x₀ hx₀) (Projectivization.mk ℝ y hy)
    rw [projectiveTrajectory_mk, Projectivization.mk_eq_mk_iff] at hp
    rcases hp with ⟨a, ha⟩
    exact ⟨bilinearPropagator A B u T,
      (mem_forwardPropagatorSubmonoid_iff A B _).mpr ⟨u, hu, T, hT, rfl⟩,
      (a : ℝ), a.ne_zero, ha.symm⟩
  · induction p₀ using Projectivization.ind with
    | h x₀ hx₀ =>
      induction p₁ using Projectivization.ind with
      | h y hy =>
        obtain ⟨M, hM, c, hc, hMy⟩ := h x₀ y hx₀ hy
        obtain ⟨u, hu, T, hT, rfl⟩ := (mem_forwardPropagatorSubmonoid_iff A B M).mp hM
        exact ⟨u, hu, T, hT, (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨c, hMy.symm⟩⟩

/-- Controllability on `ℝ² \ {0}` implies projective controllability on
`Projectivization ℝ (Fin 2 → ℝ)`. -/
theorem IsControllableOnNonzero.isProjectiveControllable {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsControllableOnNonzero A B) : IsProjectiveControllable A B := by
  rw [isProjectiveControllable_iff_forwardPropagatorSubmonoid]
  intro x₀ y hx₀ hy
  obtain ⟨M, hM, hMy⟩ :=
    (isControllableOnNonzero_iff_forwardPropagatorSubmonoid A B).mp h x₀ y hx₀ hy
  exact ⟨M, hM, 1, one_ne_zero, by simpa using hMy⟩

end Papers.arxiv_2506_02428
