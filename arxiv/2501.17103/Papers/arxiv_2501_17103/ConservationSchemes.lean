module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_17103.MeshingGeometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Difference Conservation Schemes, Sliding Cell Averages, and Ghost-Perturbation Accuracy

Formalization under standard Lean axioms of two-dimensional hyperbolic systems of conservation
laws, Shu–Osher sliding-cell-average reconstruction identity, conservative 1D and 2D flux-difference
operators, and ghost-extrapolation spatial order perturbation from Antonio Baeza, Pep Mulet, and
David Zorío, *High order boundary extrapolation technique for finite difference methods on complex
domains with Cartesian meshes* (`arXiv:2501.17103v1`,
`BMZ16a.tex`, Section 2.1).

## Main declarations

* `Papers.arxiv_2501_17103.ConservationLaw.SatisfiesConservationSystem2D`,
  `Papers.arxiv_2501_17103.ConservationLaw.satisfiesConservationSystem2D_const`,
  `Papers.arxiv_2501_17103.ConservationLaw.satisfiesConservationSystem2D_linearWave`.
* `Papers.arxiv_2501_17103.ConservationLaw.slidingCellAverage`,
  `Papers.arxiv_2501_17103.ConservationLaw.hasDerivAt_slidingCellAverage`,
  `Papers.arxiv_2501_17103.ConservationLaw.shuOsher_hasDerivAt_of_implicit_primitive`,
  `Papers.arxiv_2501_17103.ConservationLaw.slidingCellAverage_literal_typo_counterexample`.
* `Papers.arxiv_2501_17103.ConservationLaw.fluxDiffQuot1D`,
  `Papers.arxiv_2501_17103.ConservationLaw.sum_fluxDiffQuot1D_Ico`,
  `Papers.arxiv_2501_17103.ConservationLaw.spatialMolOp2D`,
  `Papers.arxiv_2501_17103.ConservationLaw.sum_spatialMolOp2D_Ico`,
  `Papers.arxiv_2501_17103.ConservationLaw.stencilRight`,
  `Papers.arxiv_2501_17103.ConservationLaw.stencilLeft`,
  `Papers.arxiv_2501_17103.ConservationLaw.stencilLeftGhost`,
  `Papers.arxiv_2501_17103.ConservationLaw.ghostExtrapolation_fluxDiffQuot1D_error_isBigO`,
  `Papers.arxiv_2501_17103.ConservationLaw.ghostExtrapolation_order_drop_sharp`.

## Source correspondence

* `BMZ16a.tex` (`arXiv:2501.17103v1`):
  * `\label{eq:hypsis}` (lines 126–139): `SatisfiesConservationSystem2D`,
    `satisfiesConservationSystem2D_const`, `satisfiesConservationSystem2D_linearWave`.
  * `\label{ss:fdweno}` (lines 176–182): `slidingCellAverage`, `hasDerivAt_slidingCellAverage`,
    `deriv_slidingCellAverage`, `shuOsher_hasDerivAt_of_implicit_primitive`,
    `slidingCellAverage_literal_typo_counterexample`.
  * `\label{eq:33}`–`\label{eq:36}` & lines 255–263: `fluxDiffQuot1D`, `sum_fluxDiffQuot1D_Ico`,
    `spatialMolOp2D`, `sum_spatialMolOp2D_Ico`, `stencilRight`, `stencilLeft`, `stencilLeftGhost`,
    `ghostExtrapolation_fluxDiffQuot1D_perturbation_isBigO`,
    `ghostExtrapolation_fluxDiffQuot1D_error_isBigO`,
    `ghostExtrapolation_fluxDiffQuot1D_error_isBigO_of_contDiffAt`,
    `ghostExtrapolation_order_drop_sharp`.

## Formalization Notes

* Line 178: prints
  $\frac{1}{h_x}(\varphi(x + \frac{h_x}{2}, y, t) - \varphi(x + \frac{h_x}{2}, y, t))$
  (identically zero) for $\frac{1}{h_x}(\varphi(x + \frac{h_x}{2}, y, t) -
  \varphi(x - \frac{h_x}{2}, y, t))$; refuted in `slidingCellAverage_literal_typo_counterexample`.
* Line 259: prints a stray factor $g$ before the $x$-flux quotient in
  $\mathcal{L}(u)_{i,j}$; `spatialMolOp2D` formalizes the intended sum of coordinate quotients.
-/

@[expose] public section

open Papers.arxiv_2501_17103.CartesianMesh

namespace Papers.arxiv_2501_17103.ConservationLaw

/-! ### 1. Two-Dimensional Hyperbolic Systems of Conservation Laws -/

section ConservationSystem2D

/-- Classical solution predicate for the `m`-component 2D conservation law system
`u_t + f(u)_x + g(u)_y = 0` on `Ω × (0, ∞)` with `u(·, 0) = u₀` on `Ω`, guarding partial
derivatives with explicit pointwise differentiability. -/
def SatisfiesConservationSystem2D {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (u₀ : EuclideanSpace ℝ (Fin 2) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin m → ℝ)) : Prop :=
  (∀ p ∈ Ω, ∀ t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun τ ↦ u p τ) t ∧
    DifferentiableAt ℝ (fun x ↦ f (u (point2D x (p 1)) t)) (p 0) ∧
    DifferentiableAt ℝ (fun y ↦ g (u (point2D (p 0) y) t)) (p 1) ∧
    deriv (fun τ ↦ u p τ) t + deriv (fun x ↦ f (u (point2D x (p 1)) t)) (p 0) +
      deriv (fun y ↦ g (u (point2D (p 0) y) t)) (p 1) = 0) ∧
  (∀ p ∈ Ω, u p 0 = u₀ p)

lemma satisfiesConservationSystem2D_def {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (u₀ : EuclideanSpace ℝ (Fin 2) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin m → ℝ)) :
    SatisfiesConservationSystem2D Ω f g u₀ u =
      ((∀ p ∈ Ω, ∀ t : ℝ, 0 < t →
        DifferentiableAt ℝ (fun τ ↦ u p τ) t ∧
        DifferentiableAt ℝ (fun x ↦ f (u (point2D x (p 1)) t)) (p 0) ∧
        DifferentiableAt ℝ (fun y ↦ g (u (point2D (p 0) y) t)) (p 1) ∧
        deriv (fun τ ↦ u p τ) t + deriv (fun x ↦ f (u (point2D x (p 1)) t)) (p 0) +
          deriv (fun y ↦ g (u (point2D (p 0) y) t)) (p 1) = 0) ∧
      (∀ p ∈ Ω, u p 0 = u₀ p)) := rfl

@[simp, grind =] lemma satisfiesConservationSystem2D_iff {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f g : (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin 2) → (Fin m → ℝ)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin m → ℝ)} :
    SatisfiesConservationSystem2D Ω f g u₀ u ↔
      (∀ p ∈ Ω, ∀ t : ℝ, 0 < t →
        DifferentiableAt ℝ (fun τ ↦ u p τ) t ∧
        DifferentiableAt ℝ (fun x ↦ f (u (point2D x (p 1)) t)) (p 0) ∧
        DifferentiableAt ℝ (fun y ↦ g (u (point2D (p 0) y) t)) (p 1) ∧
        deriv (fun τ ↦ u p τ) t + deriv (fun x ↦ f (u (point2D x (p 1)) t)) (p 0) +
          deriv (fun y ↦ g (u (point2D (p 0) y) t)) (p 1) = 0) ∧
      (∀ p ∈ Ω, u p 0 = u₀ p) := Iff.rfl

/-- Every constant state `u(p, t) = c` solves `u_t + f(u)_x + g(u)_y = 0` with `u_0 = c`. -/
theorem satisfiesConservationSystem2D_const {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (c : Fin m → ℝ) :
    SatisfiesConservationSystem2D Ω f g (fun _ ↦ c) (fun _ _ ↦ c) :=
  ⟨fun _ _ _ _ ↦ ⟨differentiableAt_const c, differentiableAt_const (f c),
    differentiableAt_const (g c), by simp⟩, fun _ _ ↦ rfl⟩

/-- A constant field `u(p, t) = c` fails `SatisfiesConservationSystem2D` when `u₀(p) ≠ c`. -/
theorem not_satisfiesConservationSystem2D_const_of_ne {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f g : (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin 2) → (Fin m → ℝ)} {c : Fin m → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Ω) (hne : u₀ p ≠ c) :
    ¬ SatisfiesConservationSystem2D Ω f g u₀ (fun _ _ ↦ c) := fun h ↦ hne (h.2 p hp).symm

/-- Non-constant smooth planar traveling wave `u(x, y, t) = φ(x + y - (a + b) t)` solving the
2D linear advection conservation system `u_t + (a u)_x + (b u)_y = 0`. -/
theorem satisfiesConservationSystem2D_linearWave {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (a b : ℝ) {φ : ℝ → (Fin m → ℝ)} (hφ : Differentiable ℝ φ) :
    SatisfiesConservationSystem2D Ω (fun v ↦ a • v) (fun v ↦ b • v)
      (fun p ↦ φ (p 0 + p 1)) (fun p t ↦ φ (p 0 + p 1 - (a + b) * t)) := by
  refine ⟨fun p _ t _ ↦ ?_, fun p _ ↦ by simp⟩
  let ξ : ℝ := p 0 + p 1 - (a + b) * t
  have hξ : HasDerivAt φ (deriv φ ξ) ξ := (hφ ξ).hasDerivAt
  have ht : HasDerivAt (fun τ ↦ φ (p 0 + p 1 - (a + b) * τ)) ((-(a + b)) • deriv φ ξ) t :=
    HasDerivAt.scomp t hξ
      (by simpa using ((hasDerivAt_id t).const_mul (a + b)).const_sub (p 0 + p 1))
  have hx : HasDerivAt (fun x ↦ a • φ (point2D x (p 1) 0 + point2D x (p 1) 1 - (a + b) * t))
      (a • deriv φ ξ) (p 0) := by
    simp only [point2D_zero, point2D_one]
    have hin : HasDerivAt (fun x : ℝ ↦ x + p 1 - (a + b) * t) 1 (p 0) := by
      simpa using ((hasDerivAt_id (p 0)).add_const (p 1)).sub_const ((a + b) * t)
    have h0 : HasDerivAt (fun x ↦ φ (x + p 1 - (a + b) * t)) (deriv φ ξ) (p 0) := by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (p 0) hξ hin
    exact h0.const_smul a
  have hy : HasDerivAt (fun y ↦ b • φ (point2D (p 0) y 0 + point2D (p 0) y 1 - (a + b) * t))
      (b • deriv φ ξ) (p 1) := by
    simp only [point2D_zero, point2D_one]
    have hin : HasDerivAt (fun y : ℝ ↦ p 0 + y - (a + b) * t) 1 (p 1) := by
      simpa using ((hasDerivAt_id (p 1)).const_add (p 0)).sub_const ((a + b) * t)
    have h0 : HasDerivAt (fun y ↦ φ (p 0 + y - (a + b) * t)) (deriv φ ξ) (p 1) := by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (p 1) hξ hin
    exact h0.const_smul b
  refine ⟨ht.differentiableAt, hx.differentiableAt, hy.differentiableAt, ?_⟩
  rw [ht.deriv, hx.deriv, hy.deriv]; module

end ConservationSystem2D

/-! ### 2. Shu–Osher Sliding-Cell-Average Fundamental Theorem of Calculus Identity -/

section SlidingCellAverage
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sliding cell average `F(x) = (1 / hx) • ∫ ξ in (x - hx / 2)..(x + hx / 2), φ ξ`. -/
noncomputable def slidingCellAverage (hx : ℝ) (φ : ℝ → E) (x : ℝ) : E :=
  (1 / hx) • ∫ ξ in (x - hx / 2)..(x + hx / 2), φ ξ

lemma slidingCellAverage_def (hx : ℝ) (φ : ℝ → E) :
    slidingCellAverage hx φ = fun x ↦ (1 / hx) • ∫ ξ in (x - hx / 2)..(x + hx / 2), φ ξ := rfl

@[simp, grind =] lemma slidingCellAverage_apply (hx : ℝ) (φ : ℝ → E) (x : ℝ) :
    slidingCellAverage hx φ x = (1 / hx) • ∫ ξ in (x - hx / 2)..(x + hx / 2), φ ξ := rfl

section CompleteSpace
variable [CompleteSpace E]

/-- For `hx ≠ 0`, the sliding cell average of a constant vector `c` equals `c`. -/
theorem slidingCellAverage_const {hx : ℝ} (hhx : hx ≠ 0) (c : E) (x : ℝ) :
    slidingCellAverage hx (fun _ ↦ c) x = c := by
  have hdiff : x + hx / 2 - (x - hx / 2) = hx := by ring
  rw [slidingCellAverage_apply, intervalIntegral.integral_const, hdiff, smul_smul,
    one_div_mul_cancel hhx, one_smul]

/-- Fundamental Theorem of Calculus for the Shu–Osher sliding cell average: for continuous
`φ : ℝ → E`, `slidingCellAverage hx φ` has derivative `(1 / hx) • (φ (x + hx / 2) - φ (x - hx / 2))`
at every `x`. -/
theorem hasDerivAt_slidingCellAverage (hx : ℝ) {φ : ℝ → E} (hφ : Continuous φ) (x : ℝ) :
    HasDerivAt (slidingCellAverage hx φ)
      ((1 / hx) • (φ (x + hx / 2) - φ (x - hx / 2))) x := by
  let Φ : ℝ → E := fun z ↦ ∫ ξ in (0 : ℝ)..z, φ ξ
  have hΦ : ∀ z : ℝ, HasDerivAt Φ (φ z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 z)
      (hφ.stronglyMeasurableAtFilter (MeasureTheory.volume : MeasureTheory.Measure ℝ) (nhds z))
      hφ.continuousAt
  have hsplit : (fun z : ℝ ↦ ∫ ξ in (z - hx / 2)..(z + hx / 2), φ ξ) =
      fun z : ℝ ↦ Φ (z + hx / 2) - Φ (z - hx / 2) := funext fun z ↦
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (z - hx / 2) (μ := MeasureTheory.volume))
      (hφ.intervalIntegrable (z - hx / 2) (z + hx / 2) (μ := MeasureTheory.volume)))
  have hplus : HasDerivAt (fun z : ℝ ↦ Φ (z + hx / 2)) (φ (x + hx / 2)) x := by
    simpa [Function.comp_def, one_smul] using
      HasDerivAt.scomp x (hΦ (x + hx / 2)) ((hasDerivAt_id x).add_const (hx / 2))
  have hminus : HasDerivAt (fun z : ℝ ↦ Φ (z - hx / 2)) (φ (x - hx / 2)) x := by
    simpa [Function.comp_def, one_smul] using
      HasDerivAt.scomp x (hΦ (x - hx / 2)) ((hasDerivAt_id x).sub_const (hx / 2))
  exact (show HasDerivAt (fun z : ℝ ↦ ∫ ξ in (z - hx / 2)..(z + hx / 2), φ ξ)
    (φ (x + hx / 2) - φ (x - hx / 2)) x by rw [hsplit]; exact hplus.sub hminus).const_smul (1 / hx)

/-- Pointwise `deriv` formula for `slidingCellAverage`. -/
theorem deriv_slidingCellAverage (hx : ℝ) {φ : ℝ → E} (hφ : Continuous φ) (x : ℝ) :
    deriv (slidingCellAverage hx φ) x = (1 / hx) • (φ (x + hx / 2) - φ (x - hx / 2)) :=
  (hasDerivAt_slidingCellAverage hx hφ x).deriv

/-- Shu–Osher implicit-primitive identity: if `hx ≠ 0`, `φ` is continuous, and
`hx • w(z) = ∫ ξ in (z - hx / 2)..(z + hx / 2), φ ξ`, then
`w'(x) = (1 / hx) • (φ (x + hx / 2) - φ (x - hx / 2))`. -/
theorem shuOsher_hasDerivAt_of_implicit_primitive {hx : ℝ} (hhx : hx ≠ 0) {φ w : ℝ → E}
    (hφ : Continuous φ)
    (hw : ∀ z : ℝ, hx • w z = ∫ ξ in (z - hx / 2)..(z + hx / 2), φ ξ) (x : ℝ) :
    HasDerivAt w ((1 / hx) • (φ (x + hx / 2) - φ (x - hx / 2))) x := by
  have heq : w = slidingCellAverage hx φ := funext fun z ↦ by
    rw [slidingCellAverage_apply, ← hw z, smul_smul, one_div_mul_cancel hhx, one_smul]
  rw [heq]; exact hasDerivAt_slidingCellAverage hx hφ x

end CompleteSpace

/-- Counterexample to the literal difference `(1 / hx) * (φ (x + hx / 2) - φ (x + hx / 2)) = 0`:
for `φ(ξ) = ξ` and `hx = 1`, `slidingCellAverage 1 id` has derivative `1 ≠ 0` at `x = 0`. -/
theorem slidingCellAverage_literal_typo_counterexample :
    Continuous (fun ξ : ℝ ↦ ξ) ∧ (1 : ℝ) ≠ 0 ∧
      deriv (slidingCellAverage 1 (fun ξ : ℝ ↦ ξ)) 0 = 1 ∧
      ¬ HasDerivAt (slidingCellAverage 1 (fun ξ : ℝ ↦ ξ))
          ((1 / (1 : ℝ)) * (((0 : ℝ) + 1 / 2) - ((0 : ℝ) + 1 / 2))) 0 := by
  have hd : HasDerivAt (slidingCellAverage 1 (fun ξ : ℝ ↦ ξ)) 1 0 :=
    (hasDerivAt_slidingCellAverage 1 continuous_id 0).congr_deriv (by norm_num)
  refine ⟨continuous_id, one_ne_zero, hd.deriv, fun hbad ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := hd.unique (hbad.congr_deriv (by norm_num))
  norm_num at h10

end SlidingCellAverage

/-! ### 3. Flux-Difference Semi-Discretization and Ghost-Extrapolation Accuracy -/

section FluxDifferenceAndGhostExtrapolation

section AlgebraicOperators
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 1D conservative flux-difference quotient `(1 / hx) • (fPlus - fMinus)`. -/
noncomputable def fluxDiffQuot1D (hx : ℝ) (fPlus fMinus : E) : E := (1 / hx) • (fPlus - fMinus)

lemma fluxDiffQuot1D_def (hx : ℝ) (fPlus fMinus : E) :
    fluxDiffQuot1D hx fPlus fMinus = (1 / hx) • (fPlus - fMinus) := rfl

@[simp, grind =] lemma fluxDiffQuot1D_apply (hx : ℝ) (fPlus fMinus : E) :
    fluxDiffQuot1D hx fPlus fMinus = (1 / hx) • (fPlus - fMinus) := rfl

lemma fluxDiffQuot1D_self (hx : ℝ) (v : E) : fluxDiffQuot1D hx v v = 0 := by simp

/-- Discrete telescoping conservation law for `fluxDiffQuot1D` over `Finset.Ico a b` (`a ≤ b`). -/
theorem sum_fluxDiffQuot1D_Ico (hx : ℝ) (fHalf : ℤ → E) {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, fluxDiffQuot1D hx (fHalf i) (fHalf (i - 1))) =
      (1 / hx) • (fHalf (b - 1) - fHalf (a - 1)) := by
  have hstep : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, fluxDiffQuot1D hx (fHalf (a + j)) (fHalf (a + j - 1))) =
        (1 / hx) • (fHalf (a + n - 1) - fHalf (a - 1)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [fluxDiffQuot1D_apply, Nat.cast_succ, ← add_assoc, add_sub_cancel_right, ← smul_add]
      congr 2; abel
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (n : ℤ) := by omega
  rw [hb]
  have hbij : (∑ i ∈ Finset.Ico a (a + n), fluxDiffQuot1D hx (fHalf i) (fHalf (i - 1))) =
      ∑ j ∈ Finset.range n, fluxDiffQuot1D hx (fHalf (a + j)) (fHalf (a + j - 1)) := by
    refine Finset.sum_bij (fun i _ ↦ (i - a).toNat) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun j hj ↦ ⟨a + j, ?_, ?_⟩) (fun i hi ↦ ?_)
    · rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · omega
    · rw [Finset.mem_Ico] at hi
      have hia : a + ↑(i - a).toNat = i := by omega
      rw [hia]
  rw [hbij, hstep n]

/-- 2D semi-discrete method-of-lines conservation operator combining horizontal and vertical
flux-difference quotients. -/
noncomputable def spatialMolOp2D (hx hy : ℝ) (fHalf gHalf : ℤ → ℤ → E) (i j : ℤ) : E :=
  fluxDiffQuot1D hx (fHalf i j) (fHalf (i - 1) j) +
    fluxDiffQuot1D hy (gHalf i j) (gHalf i (j - 1))

lemma spatialMolOp2D_def (hx hy : ℝ) (fHalf gHalf : ℤ → ℤ → E) (i j : ℤ) :
    spatialMolOp2D hx hy fHalf gHalf i j = fluxDiffQuot1D hx (fHalf i j) (fHalf (i - 1) j) +
      fluxDiffQuot1D hy (gHalf i j) (gHalf i (j - 1)) := rfl

@[simp, grind =] lemma spatialMolOp2D_apply (hx hy : ℝ) (fHalf gHalf : ℤ → ℤ → E) (i j : ℤ) :
    spatialMolOp2D hx hy fHalf gHalf i j = fluxDiffQuot1D hx (fHalf i j) (fHalf (i - 1) j) +
      fluxDiffQuot1D hy (gHalf i j) (gHalf i (j - 1)) := rfl

/-- Spatially constant numerical interface fluxes are annihilated by `spatialMolOp2D`. -/
theorem spatialMolOp2D_const (hx hy : ℝ) (f₀ g₀ : E) (i j : ℤ) :
    spatialMolOp2D hx hy (fun _ _ ↦ f₀) (fun _ _ ↦ g₀) i j = 0 := by simp

/-- Discrete 2D Gauss–Green conservation identity over a discrete rectangle
`Ico i₀ i₁ ×ˢ Ico j₀ j₁`. -/
theorem sum_spatialMolOp2D_Ico {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (fHalf gHalf : ℤ → ℤ → E) {i₀ i₁ j₀ j₁ : ℤ} (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁) :
    (∑ ij ∈ Finset.Ico i₀ i₁ ×ˢ Finset.Ico j₀ j₁,
      (hx * hy) • spatialMolOp2D hx hy fHalf gHalf ij.1 ij.2) =
      hy • (∑ j ∈ Finset.Ico j₀ j₁, (fHalf (i₁ - 1) j - fHalf (i₀ - 1) j)) +
        hx • (∑ i ∈ Finset.Ico i₀ i₁, (gHalf i (j₁ - 1) - gHalf i (j₀ - 1))) := by
  rw [Finset.sum_product]; simp only [spatialMolOp2D_apply, smul_add, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.Ico i₀ i₁, ∑ j ∈ Finset.Ico j₀ j₁,
      (hx * hy) • fluxDiffQuot1D hx (fHalf i j) (fHalf (i - 1) j)) =
      hy • ∑ j ∈ Finset.Ico j₀ j₁, (fHalf (i₁ - 1) j - fHalf (i₀ - 1) j) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.smul_sum, sum_fluxDiffQuot1D_Ico hx (fun i ↦ fHalf i j) hi, smul_smul,
      show hx * hy * (1 / hx) = hy by field_simp]
  have h2 : (∑ i ∈ Finset.Ico i₀ i₁, ∑ j ∈ Finset.Ico j₀ j₁,
      (hx * hy) • fluxDiffQuot1D hy (gHalf i j) (gHalf i (j - 1))) =
      hx • ∑ i ∈ Finset.Ico i₀ i₁, (gHalf i (j₁ - 1) - gHalf i (j₀ - 1)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.smul_sum, sum_fluxDiffQuot1D_Ico hy (fun j ↦ gHalf i j) hj, smul_smul,
      show hx * hy * (1 / hy) = hx by field_simp]
  rw [h1, h2]

end AlgebraicOperators

/-- Counterexample to the literal stray factor `g` printed before `(fHat_{i+1/2,j} - fHat_{i-1/2,j})
/ hx`: for scalar advection `f(u) = u`, `g(u) = 0`, `u(x, y) = x`, and `hx = hy = 1`, multiplying
the `x`-flux quotient by `g(u) = 0` yields `0` instead of `(f(u))_x + (g(u))_y = 1`. -/
theorem spatialMolOp2D_literal_g_typo_counterexample :
    let f : ℝ → ℝ := id
    let g : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ → ℝ := fun x _ ↦ x
    let fHalf : ℤ → ℤ → ℝ := fun i _ ↦ (i : ℝ) + 1 / 2
    let gHalf : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    spatialMolOp2D 1 1 fHalf gHalf 0 0 =
        deriv (fun x ↦ f (u x 0)) 0 + deriv (fun y ↦ g (u 0 y)) 0 ∧
      g (u 0 0) * fluxDiffQuot1D 1 (fHalf 0 0) (fHalf (0 - 1) 0) +
          fluxDiffQuot1D 1 (gHalf 0 0) (gHalf 0 (0 - 1)) ≠
        deriv (fun x ↦ f (u x 0)) 0 + deriv (fun y ↦ g (u 0 y)) 0 := by
  intro f g u fHalf gHalf
  have hdx : deriv (fun x : ℝ ↦ f (u x 0)) 0 = 1 := by simp [f, u]
  have hdy : deriv (fun y : ℝ ↦ g (u 0 y)) 0 = 0 := by simp [g]
  rw [hdx, hdy, add_zero]
  refine ⟨?_, ?_⟩
  · simp [spatialMolOp2D_apply, fluxDiffQuot1D_apply, fHalf, gHalf]
  · simp [g, fluxDiffQuot1D_apply, fHalf, gHalf]

section GhostExtrapolationAccuracy

/-- Right interface stencil `(u(x - p hx), ..., u(x + q hx))` at `x + hx / 2`. -/
def stencilRight {E : Type*} (p q : ℕ) (u : ℝ → E) (x hx : ℝ) (k : Fin (p + q + 1)) : E :=
  u (x + ((k : ℤ) - (p : ℤ)) * hx)

lemma stencilRight_def {E : Type*} (p q : ℕ) (u : ℝ → E) (x hx : ℝ) :
    stencilRight p q u x hx = fun k : Fin (p + q + 1) ↦ u (x + ((k : ℤ) - (p : ℤ)) * hx) := rfl

@[simp, grind =] lemma stencilRight_apply {E : Type*} (p q : ℕ) (u : ℝ → E) (x hx : ℝ)
    (k : Fin (p + q + 1)) : stencilRight p q u x hx k = u (x + ((k : ℤ) - (p : ℤ)) * hx) := rfl

/-- Left interface stencil `(u(x - (p + 1) hx), ..., u(x + (q - 1) hx))` at `x - hx / 2`. -/
def stencilLeft {E : Type*} (p q : ℕ) (u : ℝ → E) (x hx : ℝ) (k : Fin (p + q + 1)) : E :=
  u (x + ((k : ℤ) - (p : ℤ) - 1) * hx)

lemma stencilLeft_def {E : Type*} (p q : ℕ) (u : ℝ → E) (x hx : ℝ) :
    stencilLeft p q u x hx = fun k : Fin (p + q + 1) ↦ u (x + ((k : ℤ) - (p : ℤ) - 1) * hx) := rfl

@[simp, grind =] lemma stencilLeft_apply {E : Type*} (p q : ℕ) (u : ℝ → E) (x hx : ℝ)
    (k : Fin (p + q + 1)) : stencilLeft p q u x hx k = u (x + ((k : ℤ) - (p : ℤ) - 1) * hx) := rfl

/-- Ghost-extrapolated left interface stencil replacing the leftmost node by `uTilde hx`. -/
noncomputable def stencilLeftGhost {E : Type*} (p q : ℕ) (u uTilde : ℝ → E) (x hx : ℝ) :
    Fin (p + q + 1) → E := Function.update (stencilLeft p q u x hx) 0 (uTilde hx)

lemma stencilLeftGhost_def {E : Type*} (p q : ℕ) (u uTilde : ℝ → E) (x hx : ℝ) :
    stencilLeftGhost p q u uTilde x hx =
      Function.update (stencilLeft p q u x hx) 0 (uTilde hx) := rfl

@[simp, grind =] lemma stencilLeftGhost_zero {E : Type*} (p q : ℕ) (u uTilde : ℝ → E) (x hx : ℝ) :
    stencilLeftGhost p q u uTilde x hx 0 = uTilde hx := by simp [stencilLeftGhost]

@[simp, grind =] lemma stencilLeftGhost_of_ne_zero {E : Type*} (p q : ℕ) (u uTilde : ℝ → E)
    (x hx : ℝ) {k : Fin (p + q + 1)} (hk : k ≠ 0) :
    stencilLeftGhost p q u uTilde x hx k = stencilLeft p q u x hx k := by
  simp [stencilLeftGhost, hk]

section NormedAsymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma tendsto_stencilLeft_const {p q : ℕ} {u : ℝ → E} {x : ℝ} (hu : ContinuousAt u x) :
    Filter.Tendsto (fun hx : ℝ ↦ stencilLeft p q u x hx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ : Fin (p + q + 1) ↦ u x)) := by
  rw [tendsto_pi_nhds]; intro k
  have h0 : ContinuousAt (fun hx : ℝ ↦ x + ((k : ℤ) - (p : ℤ) - 1) * hx) 0 := by fun_prop
  have hshift : Filter.Tendsto (fun hx : ℝ ↦ x + ((k : ℤ) - (p : ℤ) - 1) * hx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact hu.tendsto.comp hshift

omit [NormedSpace ℝ E] in
private lemma tendsto_stencilLeftGhost_const {p q s : ℕ} {u uTilde : ℝ → E} {x : ℝ}
    (hu : ContinuousAt u x) (hs : 1 ≤ s)
    (huTilde : (fun hx : ℝ ↦ uTilde hx - u (x - ((p : ℝ) + 1) * hx)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun hx : ℝ ↦ hx ^ s)) :
    Filter.Tendsto (fun hx : ℝ ↦ stencilLeftGhost p q u uTilde x hx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ : Fin (p + q + 1) ↦ u x)) := by
  rw [tendsto_pi_nhds]; intro k
  by_cases hk : k = 0
  · subst hk; simp only [stencilLeftGhost_zero]
    have hc_pow : ContinuousAt (fun hx : ℝ ↦ hx ^ s) 0 := by fun_prop
    have hpow0 : Filter.Tendsto (fun hx : ℝ ↦ hx ^ s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hs)] using
        hc_pow.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hc_lin : ContinuousAt (fun hx : ℝ ↦ x - ((p : ℝ) + 1) * hx) 0 := by fun_prop
    have hlin0 : Filter.Tendsto (fun hx : ℝ ↦ x - ((p : ℝ) + 1) * hx)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      simpa using hc_lin.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using (huTilde.trans_tendsto hpow0).add (hu.tendsto.comp hlin0)
  · simp only [stencilLeftGhost_of_ne_zero p q u uTilde x _ hk]
    exact tendsto_pi_nhds.mp (tendsto_stencilLeft_const hu) k

/-- Perturbation bound: replacing the leftmost stencil node by `uTilde hx` with `O(hx ^ s)` error
(`1 ≤ s`) perturbs `fluxDiffQuot1D` by `O(hx ^ (s - 1))` when `u` is continuous at `x` and `fHat`
is locally Lipschitz in slot `0` near `(u x, ..., u x)`. -/
theorem ghostExtrapolation_fluxDiffQuot1D_perturbation_isBigO {p q s : ℕ}
    {fHat : (Fin (p + q + 1) → E) → E} {u uTilde : ℝ → E} {x : ℝ}
    (hu : ContinuousAt u x) (hs : 1 ≤ s)
    (huTilde : (fun hx : ℝ ↦ uTilde hx - u (x - ((p : ℝ) + 1) * hx)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun hx : ℝ ↦ hx ^ s))
    (hLip : ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ nhds (fun _ : Fin (p + q + 1) ↦ u x),
      ∀ v ∈ U, ∀ w : E, Function.update v 0 w ∈ U →
        ‖fHat (Function.update v 0 w) - fHat v‖ ≤ K * ‖w - v 0‖) :
    (fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight p q u x hx))
        (fHat (stencilLeftGhost p q u uTilde x hx)) -
        fluxDiffQuot1D hx (fHat (stencilRight p q u x hx)) (fHat (stencilLeft p q u x hx)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ (s - 1)) := by
  obtain ⟨K, hK, U, hU, hLipU⟩ := hLip; obtain ⟨C, _, hCw⟩ := huTilde.exists_nonneg
  have hev_left := (tendsto_stencilLeft_const (p := p) (q := q) hu).eventually hU
  have hev_ghost := (tendsto_stencilLeftGhost_const (p := p) (q := q) hu hs huTilde).eventually hU
  refine Asymptotics.IsBigO.of_bound (K * C) ?_
  filter_upwards [hev_left, hev_ghost, hCw.bound, self_mem_nhdsWithin] with hx hL hG hB hhx
  have hslot0 : stencilLeft p q u x hx 0 = u (x - ((p : ℝ) + 1) * hx) := by
    simp only [stencilLeft_apply, Fin.val_zero, CharP.cast_eq_zero]; congr 1; push_cast; ring
  have hdiff_eq :
      fluxDiffQuot1D hx (fHat (stencilRight p q u x hx))
        (fHat (stencilLeftGhost p q u uTilde x hx)) -
        fluxDiffQuot1D hx (fHat (stencilRight p q u x hx)) (fHat (stencilLeft p q u x hx)) =
      (1 / hx) • (fHat (stencilLeft p q u x hx) -
        fHat (Function.update (stencilLeft p q u x hx) 0 (uTilde hx))) := by
    simp only [fluxDiffQuot1D_apply, stencilLeftGhost_def, ← smul_sub]; congr 1; abel
  rw [hdiff_eq, norm_smul, norm_sub_rev, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hhx),
    Real.norm_eq_abs, abs_of_pos (pow_pos hhx _)]
  have hf_le := hLipU (stencilLeft p q u x hx) hL (uTilde hx) hG
  rw [hslot0] at hf_le; rw [Real.norm_eq_abs, abs_of_pos (pow_pos hhx s)] at hB
  refine (mul_le_mul_of_nonneg_left (hf_le.trans (mul_le_mul_of_nonneg_left hB hK))
    (one_div_pos.mpr hhx).le).trans_eq ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hhx.ne']

private lemma isBigO_pow_min_left (a b : ℕ) :
    (fun hx : ℝ ↦ hx ^ a) =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ min a b) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with hx hhx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hhx.1 a),
    abs_of_pos (pow_pos hhx.1 (min a b))]
  exact pow_le_pow_of_le_one hhx.1.le hhx.2 (Nat.min_le_left a b)

/-- Ghost-extrapolation spatial accuracy theorem: if the exact-stencil flux difference approximates
`(f ∘ u)'(x)` to `O(hx ^ r)`, `1 ≤ s`, `u` is continuous at `x`,
`uTilde hx - u (x - (p + 1) * hx) = O(hx ^ s)`, and `fHat` is locally Lipschitz in slot `0` near
`(u x, ..., u x)`, then the ghost-extrapolated flux difference approximates `(f ∘ u)'(x)` to
`O(hx ^ min r (s - 1))`. -/
theorem ghostExtrapolation_fluxDiffQuot1D_error_isBigO {p q r s : ℕ}
    {f : E → E} {fHat : (Fin (p + q + 1) → E) → E} {u uTilde : ℝ → E} {x : ℝ}
    (hexact : (fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight p q u x hx)) (fHat (stencilLeft p q u x hx)) -
        deriv (f ∘ u) x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ r))
    (hu : ContinuousAt u x) (hs : 1 ≤ s)
    (huTilde : (fun hx : ℝ ↦ uTilde hx - u (x - ((p : ℝ) + 1) * hx)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun hx : ℝ ↦ hx ^ s))
    (hLip : ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ nhds (fun _ : Fin (p + q + 1) ↦ u x),
      ∀ v ∈ U, ∀ w : E, Function.update v 0 w ∈ U →
        ‖fHat (Function.update v 0 w) - fHat v‖ ≤ K * ‖w - v 0‖) :
    (fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight p q u x hx))
        (fHat (stencilLeftGhost p q u uTilde x hx)) - deriv (f ∘ u) x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ min r (s - 1)) := by
  have hpert := (ghostExtrapolation_fluxDiffQuot1D_perturbation_isBigO hu hs huTilde hLip).trans
    (Nat.min_comm r (s - 1) ▸ isBigO_pow_min_left (s - 1) r)
  simpa only [sub_add_sub_cancel] using hpert.add (hexact.trans (isBigO_pow_min_left r (s - 1)))

/-- Smooth numerical-flux specialization of `ghostExtrapolation_fluxDiffQuot1D_error_isBigO`
assuming `ContDiffAt ℝ 1 fHat (fun _ ↦ u x)`. -/
theorem ghostExtrapolation_fluxDiffQuot1D_error_isBigO_of_contDiffAt {p q r s : ℕ}
    {f : E → E} {fHat : (Fin (p + q + 1) → E) → E} {u uTilde : ℝ → E} {x : ℝ}
    (hexact : (fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight p q u x hx)) (fHat (stencilLeft p q u x hx)) -
        deriv (f ∘ u) x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ r))
    (hu : ContinuousAt u x) (hs : 1 ≤ s)
    (huTilde : (fun hx : ℝ ↦ uTilde hx - u (x - ((p : ℝ) + 1) * hx)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun hx : ℝ ↦ hx ^ s))
    (hfHat : ContDiffAt ℝ 1 fHat (fun _ : Fin (p + q + 1) ↦ u x)) :
    (fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight p q u x hx))
        (fHat (stencilLeftGhost p q u uTilde x hx)) - deriv (f ∘ u) x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ min r (s - 1)) := by
  obtain ⟨K, U, hU, hKLip⟩ := hfHat.exists_lipschitzOnWith
  refine ghostExtrapolation_fluxDiffQuot1D_error_isBigO hexact hu hs huTilde
    ⟨(K : ℝ), K.coe_nonneg, U, hU, fun v hv w hw ↦ ?_⟩
  have hd := lipschitzOnWith_iff_dist_le_mul.mp hKLip (Function.update v 0 w) hw v hv
  rw [dist_eq_norm, dist_eq_norm] at hd
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (w - v 0))]
  intro j; by_cases hj : j = 0 <;> simp [hj]

end NormedAsymptotics

private lemma not_isBigO_const_mul_pow_gt {c : ℝ} {m n : ℕ} (hc : 0 < c) (hmn : m < n) :
    ¬ ((fun h : ℝ ↦ c * h ^ m) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ n)) := by
  intro hbad
  obtain ⟨C, hC, hCw⟩ := hbad.exists_nonneg
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hCw.bound
  let h₀ : ℝ := min (min (δ / 2) 1) (c / (2 * (C + 1)))
  have hh₀_pos : 0 < h₀ := lt_min (lt_min (half_pos hδ) zero_lt_one) (by positivity)
  have hh₀_le1 : h₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hh₀_mem : h₀ ∈ Metric.ball 0 δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hh₀_pos]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ), hh₀_pos⟩
  have hineq : ‖c * h₀ ^ m‖ ≤ C * ‖h₀ ^ n‖ := hsub hh₀_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hc (pow_pos hh₀_pos m)),
    abs_of_pos (pow_pos hh₀_pos n)] at hineq
  have hpow : h₀ ^ n ≤ h₀ ^ (m + 1) := pow_le_pow_of_le_one hh₀_pos.le hh₀_le1 hmn
  have hle1 : c * h₀ ^ m ≤ C * h₀ * h₀ ^ m := by
    have := hineq.trans (mul_le_mul_of_nonneg_left hpow hC)
    rwa [pow_succ, ← mul_assoc, mul_comm (C * h₀ ^ m), ← mul_assoc, mul_comm h₀ C] at this
  have hle2 : c ≤ C * h₀ := le_of_mul_le_mul_right hle1 (pow_pos hh₀_pos m)
  have hmul : C * h₀ ≤ C * c / (2 * (C + 1)) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans_eq (by ring)
  have hlt : C * c / (2 * (C + 1)) < c := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- Sharpness of the boundary order drop `r' = min r (s - 1)`: for `fHat(v_0, v_1) = (v_0 + v_1)/2`
(`r = 2`) on `f(u) = u`, `u(ξ) = ξ`, and `uTilde(hx) = (x - hx) + hx ^ 2` (`s = 2`), the
ghost-extrapolated flux difference has error `-hx / 2 = O(hx ^ 1)`, not `O(hx ^ 2)`. -/
theorem ghostExtrapolation_order_drop_sharp (x : ℝ) :
    let fHat : (Fin 2 → ℝ) → ℝ := fun v ↦ (1 / 2) * (v 0 + v 1)
    let uTilde : ℝ → ℝ := fun hx ↦ (x - hx) + hx ^ 2
    ((fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight 0 1 id x hx)) (fHat (stencilLeft 0 1 id x hx)) -
        deriv (id ∘ id) x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ 2)) ∧
    ((fun hx : ℝ ↦ uTilde hx - id (x - (((0 : ℕ) : ℝ) + 1) * hx)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun hx : ℝ ↦ hx ^ 2)) ∧
    ((fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight 0 1 id x hx))
        (fHat (stencilLeftGhost 0 1 id uTilde x hx)) - deriv (id ∘ id) x)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ min 2 (2 - 1))) ∧
    ¬ ((fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight 0 1 id x hx))
        (fHat (stencilLeftGhost 0 1 id uTilde x hx)) - deriv (id ∘ id) x)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ 2)) := by
  intro fHat uTilde
  have hderiv : deriv (id ∘ id : ℝ → ℝ) x = 1 := by simp
  have hexact : (fun hx : ℝ ↦
      fluxDiffQuot1D hx (fHat (stencilRight 0 1 id x hx)) (fHat (stencilLeft 0 1 id x hx)) -
        deriv (id ∘ id) x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [self_mem_nhdsWithin] with hx hhx
    have hval : fluxDiffQuot1D hx (fHat (stencilRight 0 1 id x hx))
        (fHat (stencilLeft 0 1 id x hx)) = 1 := by
      simp only [fluxDiffQuot1D_apply, fHat, stencilRight_apply, stencilLeft_apply, Fin.isValue,
        Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one, id_eq, smul_eq_mul]
      field_simp [hhx.ne']; ring
    rw [hval, hderiv, sub_self, norm_zero, zero_mul]
  have huTilde : (fun hx : ℝ ↦ uTilde hx - id (x - (((0 : ℕ) : ℝ) + 1) * hx))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun hx : ℝ ↦ hx ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with hx
    have heq : uTilde hx - id (x - (((0 : ℕ) : ℝ) + 1) * hx) = hx ^ 2 := by
      simp only [uTilde, id_eq, CharP.cast_eq_zero]; ring
    rw [heq, one_mul]
  have hfHat : ContDiffAt ℝ 1 fHat (fun _ : Fin 2 ↦ x) :=
    (show ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ (1 / 2) * (v 0 + v 1)) by fun_prop).contDiffAt
  refine ⟨hexact, huTilde, ghostExtrapolation_fluxDiffQuot1D_error_isBigO_of_contDiffAt hexact
    continuousAt_id (by norm_num) huTilde hfHat, fun hbad ↦ not_isBigO_const_mul_pow_gt
    (c := 1 / 2) (m := 1) (n := 2) (by norm_num) (by norm_num) ?_⟩
  refine hbad.neg_left.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with hx hhx
  simp only [fluxDiffQuot1D_apply, fHat, stencilRight_apply, stencilLeftGhost_zero,
    stencilLeftGhost_of_ne_zero 0 1 id uTilde x hx one_ne_zero, stencilLeft_apply, uTilde,
    Fin.isValue, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one, id_eq,
    smul_eq_mul, hderiv]
  field_simp [hhx.ne']; ring

end GhostExtrapolationAccuracy
end FluxDifferenceAndGhostExtrapolation

end Papers.arxiv_2501_17103.ConservationLaw
