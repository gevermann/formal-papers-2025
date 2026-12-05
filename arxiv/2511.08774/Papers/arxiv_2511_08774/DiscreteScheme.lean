module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.ParticleBounds

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-!
# Fully Discrete Particle Scheme and Backward Euler Errata

Formalization in Lean with standard axioms of the Section 3.3 time discretization definitions
(`n_ℓ`, `s_i`, rescaled weights, semi-discrete approximation `Π_h^{ε,Δs}`, explicit two-sided
Euler trajectories `(x_k^j, ω_k^j, ρ_k^j)`, fully discrete approximation `ũ_h^{ε,Δs}`, and the
literal scheme predicate `IsEulerSystem`), together with compiling counterexamples witnessing the
backward-step obstruction in the literal system `(eq_syst_part_discret)` for `j < 0`.

## Main declarations

* **Section 3.3 discrete definitions**:
  `Papers.arxiv_2511_08774.lowerTimeIndex`, `Papers.arxiv_2511_08774.gridTime`,
  `Papers.arxiv_2511_08774.scaledPartWeight`, `Papers.arxiv_2511_08774.scaledPartRho`,
  `Papers.arxiv_2511_08774.discrApprox`, `Papers.arxiv_2511_08774.eulerPos`,
  `Papers.arxiv_2511_08774.eulerWeight`, `Papers.arxiv_2511_08774.eulerRho`,
  `Papers.arxiv_2511_08774.fullyDiscrApproxWith`,
  `Papers.arxiv_2511_08774.fullyDiscrApprox`,
  `Papers.arxiv_2511_08774.IsEulerSystem`.
* **Backward Euler system errata**:
  `Papers.arxiv_2511_08774.erratum_eq_syst_part_discret_backward_rho`,
  `Papers.arxiv_2511_08774.erratum_eq_syst_part_discret_backward_w`.

## Source correspondence

Formalizes equations `(eq_approx_u_def)`, `(eq_syst_part_discret)`, and `(eq_approx_u_h_epsilon_ds)`
of Section 3.3 of R. Bailo, J. Binard, P. Degond, P. Noble,
*A Particle method for stationary transport equations* (`arXiv:2511.08774v1`).

## Formalization Notes

Equation `(eq_syst_part_discret)` writes forward updates `x_k^{j+1} = x_k^j + Δs a(x_k^j)`,
`ω_k^{j+1} = ω_k^j (1 + Δs div a(x_k^j))`, and
`ρ_k^{j+1} = ρ_k^j - Δs a₀(x_k^j) ρ_k^j + Δs ω_k^j S(x_k^j)` for all `j ≥ n_ℓ`. For `n_ℓ ≤ j < 0`
this makes the step from `j + 1` to `j` implicit, and without a step-size restriction it can fail
to have any solution even on `U = ℝ^d` under `C^∞ ∩ W^{2,∞}` data
(`erratum_eq_syst_part_discret_backward_rho`, `erratum_eq_syst_part_discret_backward_w`);
`eulerPos`/`eulerWeight`/`eulerRho` formalize the sharp explicit two-sided Euler repair alongside
`IsEulerSystem`.
-/

public section

noncomputable section

open Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 1. Section 3.3 Discretization Definitions -/

section DiscreteDefs

variable {d : ℕ}

/-- Lower time index $n_\ell = \lceil -\ell / \Delta s \rceil \in \mathbb{Z}$ satisfying
$(n_\ell - 1)\Delta s < -\ell \le n_\ell \Delta s$ for $\Delta s > 0$. -/
def lowerTimeIndex (ℓ Δs : ℝ) : ℤ :=
  ⌈-ℓ / Δs⌉

lemma lowerTimeIndex_def (ℓ Δs : ℝ) : lowerTimeIndex ℓ Δs = ⌈-ℓ / Δs⌉ := by
  unfold lowerTimeIndex; rfl

lemma lowerTimeIndex_bounds {ℓ Δs : ℝ} (hΔ : 0 < Δs) :
    ((lowerTimeIndex ℓ Δs - 1 : ℤ) : ℝ) * Δs < -ℓ ∧
      -ℓ ≤ (lowerTimeIndex ℓ Δs : ℝ) * Δs := by
  rw [lowerTimeIndex_def]
  constructor
  · have h1 : ((⌈-ℓ / Δs⌉ : ℤ) : ℝ) < -ℓ / Δs + 1 := Int.ceil_lt_add_one (-ℓ / Δs)
    push_cast
    exact (lt_div_iff₀ hΔ).mp (by linarith)
  · exact (div_le_iff₀ hΔ).mp (Int.le_ceil (-ℓ / Δs))

/-- Discrete parameter grid time $s_i = i \Delta s$. -/
def gridTime (Δs : ℝ) (i : ℤ) : ℝ :=
  (i : ℝ) * Δs

@[simp, grind =]
lemma gridTime_apply (Δs : ℝ) (i : ℤ) : gridTime Δs i = (i : ℝ) * Δs := by
  unfold gridTime; rfl

lemma gridTime_zero (Δs : ℝ) : gridTime Δs 0 = 0 := by simp [gridTime]

lemma gridTime_add_one (Δs : ℝ) (i : ℤ) : gridTime Δs (i + 1) = gridTime Δs i + Δs := by
  simp only [gridTime_apply, Int.cast_add, Int.cast_one]
  ring

lemma gridTime_sub_one (Δs : ℝ) (i : ℤ) : gridTime Δs (i - 1) = gridTime Δs i - Δs := by
  simp only [gridTime_apply, Int.cast_sub, Int.cast_one]
  ring

lemma gridTime_lowerTimeIndex_ge {ℓ Δs : ℝ} (hΔ : 0 < Δs) :
    -ℓ ≤ gridTime Δs (lowerTimeIndex ℓ Δs) :=
  (lowerTimeIndex_bounds hΔ).2

lemma gridTime_lt_neg_of_lt_lowerTimeIndex {ℓ Δs : ℝ} (hΔ : 0 < Δs) {i : ℤ}
    (hi : i < lowerTimeIndex ℓ Δs) :
    gridTime Δs i < -ℓ := by
  have hi' : i ≤ lowerTimeIndex ℓ Δs - 1 := Int.le_sub_one_of_lt hi
  have hcast : (i : ℝ) ≤ ((lowerTimeIndex ℓ Δs - 1 : ℤ) : ℝ) := by exact_mod_cast hi'
  exact (mul_le_mul_of_nonneg_right hcast hΔ.le).trans_lt (lowerTimeIndex_bounds hΔ).1

lemma gridTime_floor_mem_Icc {t Δs : ℝ} (hΔ : 0 < Δs) {i : ℤ}
    (hi0 : ⌊t / Δs⌋ ≤ i) (hi1 : i ≤ 0) :
    gridTime Δs i ∈ Icc (t - Δs) 0 := by
  have h1 : t / Δs - 1 < (⌊t / Δs⌋ : ℝ) := Int.sub_one_lt_floor (t / Δs)
  have h2 : (⌊t / Δs⌋ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have h3 : (i : ℝ) ≤ 0 := by exact_mod_cast hi1
  refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg h3 hΔ.le⟩
  have hlt : t - Δs < (⌊t / Δs⌋ : ℝ) * Δs := by
    have := mul_lt_mul_of_pos_right h1 hΔ
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hΔ.ne'] at this
  exact hlt.le.trans (mul_le_mul_of_nonneg_right h2 hΔ.le)

lemma gridTime_mem_Icc_of_le_floor {T Δs : ℝ} (hΔ : 0 < Δs) {i : ℤ}
    (hi0 : 0 ≤ i) (hi1 : i ≤ ⌊T / Δs⌋) :
    gridTime Δs i ∈ Icc 0 T := by
  have h1 : 0 ≤ (i : ℝ) := by exact_mod_cast hi0
  have h2 : (i : ℝ) ≤ (⌊T / Δs⌋ : ℝ) := by exact_mod_cast hi1
  have h3 : (⌊T / Δs⌋ : ℝ) ≤ T / Δs := Int.floor_le (T / Δs)
  refine ⟨mul_nonneg h1 hΔ.le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (h2.trans h3) hΔ.le).trans_eq (div_mul_cancel₀ _ hΔ.ne')

/-- Time-step-rescaled semi-discrete particle weight
$\widetilde{\omega}_k(s) = \Delta s\,\omega_k(s)$. -/
def scaledPartWeight (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) : ℝ :=
  Δs * partWeight hd U a ε k s

/-- Time-step-rescaled semi-discrete particle mass $\widetilde{\rho}_k(s) = \Delta s\,\rho_k(s)$. -/
def scaledPartRho (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) : ℝ :=
  Δs * partRho hd U a u ε k s

@[simp]
lemma scaledPartWeight_apply (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    scaledPartWeight hd U a ε Δs k s = Δs * partWeight hd U a ε k s := by
  unfold scaledPartWeight; rfl

@[simp]
lemma scaledPartRho_apply (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    scaledPartRho hd U a u ε Δs k s = Δs * partRho hd U a u ε k s := by
  unfold scaledPartRho; rfl

lemma scaledPartRho_eq_mul (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) (s : ℝ) :
    scaledPartRho hd U a u ε Δs k s =
      scaledPartWeight hd U a ε Δs k s * partVal hd U a u ε k s := by
  simp only [scaledPartRho_apply, scaledPartWeight_apply, partRho_def]
  ring

/-- Time-discretized quadrature approximation `(eq_approx_u_def)`:
$\Pi_h^{\varepsilon,\Delta s}(u)(x) = \sum_{i \ge n_\ell} \sum_{k \in \mathbb{Z}^{d-1}}
\widetilde{\rho}_k(s_i) \zeta^h(x - x_k(s_i))$. -/
def discrApprox (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ζ : ℝ → ℝ) (ℓ h ε Δs : ℝ) (x : CoordinateSpace d) : ℝ :=
  ∑' j : ℤ, if lowerTimeIndex ℓ Δs ≤ j then
    ∑' k : Fin (d - 1) → ℤ,
      scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
        scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))
  else 0

lemma discrApprox_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (u : CoordinateSpace d → ℝ) (ζ : ℝ → ℝ) (ℓ h ε Δs : ℝ) (x : CoordinateSpace d) :
    discrApprox hd U a u ζ ℓ h ε Δs x =
      ∑' j : ℤ, if lowerTimeIndex ℓ Δs ≤ j then
        ∑' k : Fin (d - 1) → ℤ,
          scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
            scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))
      else 0 := by
  unfold discrApprox; rfl

/-- Canonical explicit two-sided Euler particle trajectory `x_k^j`: forward Euler for `j ≥ 0`
(`x_k^{j+1} = x_k^j + Δs a(x_k^j)`) and explicit backward Euler for `j ≤ 0`
(`x_k^{j-1} = x_k^j - Δs a(x_k^j)`), initialized at `x_k^0 = (0, ξ_k)`. -/
def eulerPos (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) : ℤ → CoordinateSpace d
  | Int.ofNat n => (fun x ↦ x + Δs • a x)^[n] (toCoord hd 0 (transverseNode d ε k))
  | Int.negSucc n => (fun x ↦ x - Δs • a x)^[n + 1] (toCoord hd 0 (transverseNode d ε k))

@[simp]
lemma eulerPos_zero (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) :
    eulerPos hd a ε Δs k 0 = toCoord hd 0 (transverseNode d ε k) := by
  unfold eulerPos; rfl

lemma eulerPos_add_one_of_nonneg (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) {j : ℤ} (hj : 0 ≤ j) :
    eulerPos hd a ε Δs k (j + 1) = eulerPos hd a ε Δs k j + Δs • a (eulerPos hd a ε Δs k j) := by
  lift j to ℕ using hj
  change (fun x ↦ x + Δs • a x)^[j + 1] (toCoord hd 0 (transverseNode d ε k)) = _
  rw [Function.iterate_succ_apply']
  unfold eulerPos
  rfl

lemma eulerPos_sub_one_of_nonpos (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) {j : ℤ} (hj : j ≤ 0) :
    eulerPos hd a ε Δs k (j - 1) = eulerPos hd a ε Δs k j - Δs • a (eulerPos hd a ε Δs k j) := by
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · change (fun x ↦ x - Δs • a x)^[1] (toCoord hd 0 (transverseNode d ε k)) = _
    simp [eulerPos]
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hj_lt
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [hsub]
    change (fun x ↦ x - Δs • a x)^[n + 2] (toCoord hd 0 (transverseNode d ε k)) = _
    rw [Function.iterate_succ_apply']
    unfold eulerPos
    rfl

private def eulerStateFwd (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) : ℕ → ℝ × ℝ
  | 0 =>
      let w0 := Δs * ε ^ (d - 1) * firstCoord (a (toCoord hd 0 (transverseNode d ε k)))
      (w0, w0 * g (transverseNode d ε k))
  | n + 1 =>
      let st := eulerStateFwd hd a g S a₀ ε Δs k n
      let x := eulerPos hd a ε Δs k n
      (st.1 * (1 + Δs * MeasureTheory.fderivDivergence a x),
        st.2 - Δs * a₀ x * st.2 + Δs * st.1 * S x)

private def eulerStateBwd (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) : ℕ → ℝ × ℝ
  | 0 =>
      let w0 := Δs * ε ^ (d - 1) * firstCoord (a (toCoord hd 0 (transverseNode d ε k)))
      (w0, w0 * g (transverseNode d ε k))
  | n + 1 =>
      let st := eulerStateBwd hd a g S a₀ ε Δs k n
      let x := eulerPos hd a ε Δs k (-(n : ℤ))
      (st.1 * (1 - Δs * MeasureTheory.fderivDivergence a x),
        st.2 + Δs * a₀ x * st.2 - Δs * st.1 * S x)

/-- Canonical explicit two-sided Euler particle weight `ω_k^j`. -/
def eulerWeight (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) : ℤ → ℝ
  | Int.ofNat n => (eulerStateFwd hd a g S a₀ ε Δs k n).1
  | Int.negSucc n => (eulerStateBwd hd a g S a₀ ε Δs k (n + 1)).1

/-- Canonical explicit two-sided Euler particle mass `ρ_k^j`. -/
def eulerRho (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) : ℤ → ℝ
  | Int.ofNat n => (eulerStateFwd hd a g S a₀ ε Δs k n).2
  | Int.negSucc n => (eulerStateBwd hd a g S a₀ ε Δs k (n + 1)).2

@[simp]
lemma eulerWeight_zero (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) :
    eulerWeight hd a g S a₀ ε Δs k 0 =
      Δs * ε ^ (d - 1) * firstCoord (a (toCoord hd 0 (transverseNode d ε k))) := by
  unfold eulerWeight eulerStateFwd; rfl

@[simp]
lemma eulerRho_zero (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) :
    eulerRho hd a g S a₀ ε Δs k 0 =
      eulerWeight hd a g S a₀ ε Δs k 0 * g (transverseNode d ε k) := by
  unfold eulerRho eulerWeight eulerStateFwd; rfl

lemma eulerWeight_add_one_of_nonneg (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) {j : ℤ} (hj : 0 ≤ j) :
    eulerWeight hd a g S a₀ ε Δs k (j + 1) =
      eulerWeight hd a g S a₀ ε Δs k j *
        (1 + Δs * MeasureTheory.fderivDivergence a (eulerPos hd a ε Δs k j)) := by
  lift j to ℕ using hj
  change (eulerStateFwd hd a g S a₀ ε Δs k (j + 1)).1 = _
  unfold eulerStateFwd eulerWeight
  rfl

lemma eulerRho_add_one_of_nonneg (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) {j : ℤ} (hj : 0 ≤ j) :
    eulerRho hd a g S a₀ ε Δs k (j + 1) =
      eulerRho hd a g S a₀ ε Δs k j -
        Δs * a₀ (eulerPos hd a ε Δs k j) * eulerRho hd a g S a₀ ε Δs k j +
        Δs * eulerWeight hd a g S a₀ ε Δs k j * S (eulerPos hd a ε Δs k j) := by
  lift j to ℕ using hj
  change (eulerStateFwd hd a g S a₀ ε Δs k (j + 1)).2 = _
  unfold eulerStateFwd eulerRho eulerWeight
  rfl

lemma eulerWeight_sub_one_of_nonpos (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) {j : ℤ} (hj : j ≤ 0) :
    eulerWeight hd a g S a₀ ε Δs k (j - 1) =
      eulerWeight hd a g S a₀ ε Δs k j *
        (1 - Δs * MeasureTheory.fderivDivergence a (eulerPos hd a ε Δs k j)) := by
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · change (eulerStateBwd hd a g S a₀ ε Δs k 1).1 = _
    simp [eulerStateBwd, eulerWeight, eulerStateFwd]
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hj_lt
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    have hneg : -(n + 1 : ℤ) = Int.negSucc n := by omega
    rw [hsub]
    change (eulerStateBwd hd a g S a₀ ε Δs k (n + 2)).1 = _
    simp [eulerStateBwd, eulerWeight, hneg]

lemma eulerRho_sub_one_of_nonpos (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ε Δs : ℝ) (k : Fin (d - 1) → ℤ) {j : ℤ} (hj : j ≤ 0) :
    eulerRho hd a g S a₀ ε Δs k (j - 1) =
      eulerRho hd a g S a₀ ε Δs k j +
        Δs * a₀ (eulerPos hd a ε Δs k j) * eulerRho hd a g S a₀ ε Δs k j -
        Δs * eulerWeight hd a g S a₀ ε Δs k j * S (eulerPos hd a ε Δs k j) := by
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · change (eulerStateBwd hd a g S a₀ ε Δs k 1).2 = _
    simp [eulerStateBwd, eulerRho, eulerWeight, eulerStateFwd]
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hj_lt
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    have hneg : -(n + 1 : ℤ) = Int.negSucc n := by omega
    rw [hsub]
    change (eulerStateBwd hd a g S a₀ ε Δs k (n + 2)).2 = _
    simp [eulerStateBwd, eulerRho, eulerWeight, hneg]

/-- Fully discrete particle approximation `(eq_approx_u_h_epsilon_ds)` evaluated on an arbitrary
discrete particle sequence `(xPart, rhoPart)`. -/
def fullyDiscrApproxWith (d : ℕ) (ζ : ℝ → ℝ) (ℓ h Δs : ℝ)
    (xPart : (Fin (d - 1) → ℤ) → ℤ → CoordinateSpace d)
    (rhoPart : (Fin (d - 1) → ℤ) → ℤ → ℝ) (x : CoordinateSpace d) : ℝ :=
  ∑' j : ℤ, if lowerTimeIndex ℓ Δs ≤ j then
    ∑' k : Fin (d - 1) → ℤ, rhoPart k j * scaledKernel d ζ h (x - xPart k j)
  else 0

lemma fullyDiscrApproxWith_def (d : ℕ) (ζ : ℝ → ℝ) (ℓ h Δs : ℝ)
    (xPart : (Fin (d - 1) → ℤ) → ℤ → CoordinateSpace d)
    (rhoPart : (Fin (d - 1) → ℤ) → ℤ → ℝ) (x : CoordinateSpace d) :
    fullyDiscrApproxWith d ζ ℓ h Δs xPart rhoPart x =
      ∑' j : ℤ, if lowerTimeIndex ℓ Δs ≤ j then
        ∑' k : Fin (d - 1) → ℤ, rhoPart k j * scaledKernel d ζ h (x - xPart k j)
      else 0 := by
  unfold fullyDiscrApproxWith; rfl

/-- Canonical fully discrete particle approximation $\widetilde{u}_h^{\varepsilon,\Delta s}(x)$
using `(eulerPos, eulerRho)`. -/
def fullyDiscrApprox (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ζ : ℝ → ℝ) (ℓ h ε Δs : ℝ) (x : CoordinateSpace d) : ℝ :=
  fullyDiscrApproxWith d ζ ℓ h Δs (eulerPos hd a ε Δs) (eulerRho hd a g S a₀ ε Δs) x

lemma fullyDiscrApprox_def (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ζ : ℝ → ℝ) (ℓ h ε Δs : ℝ) (x : CoordinateSpace d) :
    fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x =
      fullyDiscrApproxWith d ζ ℓ h Δs (eulerPos hd a ε Δs) (eulerRho hd a g S a₀ ε Δs) x := by
  unfold fullyDiscrApprox; rfl

/-- Literal Section 3.3 discrete Euler system `(eq_syst_part_discret)` for `j ≥ n_ℓ`. -/
structure IsEulerSystem (hd : 2 ≤ d) (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    (ℓ ε Δs : ℝ) (xPart : (Fin (d - 1) → ℤ) → ℤ → CoordinateSpace d)
    (wPart rPart : (Fin (d - 1) → ℤ) → ℤ → ℝ) : Prop where
  init_x : ∀ k, xPart k 0 = toCoord hd 0 (transverseNode d ε k)
  init_w : ∀ k,
    wPart k 0 = Δs * ε ^ (d - 1) * firstCoord (a (toCoord hd 0 (transverseNode d ε k)))
  init_r : ∀ k, rPart k 0 = wPart k 0 * g (transverseNode d ε k)
  step_x : ∀ k (j : ℤ), lowerTimeIndex ℓ Δs ≤ j →
    xPart k (j + 1) = xPart k j + Δs • a (xPart k j)
  step_w : ∀ k (j : ℤ), lowerTimeIndex ℓ Δs ≤ j →
    wPart k (j + 1) = wPart k j * (1 + Δs * MeasureTheory.fderivDivergence a (xPart k j))
  step_r : ∀ k (j : ℤ), lowerTimeIndex ℓ Δs ≤ j →
    rPart k (j + 1) =
      rPart k j - Δs * a₀ (xPart k j) * rPart k j + Δs * wPart k j * S (xPart k j)

lemma discrApprox_eq_sum_of_finite {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {u : CoordinateSpace d → ℝ} {ζ : ℝ → ℝ}
    (hζ : IsRadialKernel d ζ) {ℓ h ε Δs : ℝ} (hh : 0 < h) {x : CoordinateSpace d}
    {J : Finset ℤ} {K : Finset (Fin (d - 1) → ℤ)}
    (hJ_low : ∀ j ∈ J, lowerTimeIndex ℓ Δs ≤ j)
    (hsupp : ∀ j : ℤ, ∀ k : Fin (d - 1) → ℤ, lowerTimeIndex ℓ Δs ≤ j →
      partPos hd U a ε k (gridTime Δs j) ∈ closedBall x h → j ∈ J ∧ k ∈ K) :
    discrApprox hd U a u ζ ℓ h ε Δs x =
      ∑ j ∈ J, ∑ k ∈ K,
        scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
          scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) := by
  rw [discrApprox_def]
  have houter :
      (∑' j : ℤ, if lowerTimeIndex ℓ Δs ≤ j then
          ∑' k : Fin (d - 1) → ℤ,
            scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
              scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))
        else 0) =
      ∑ j ∈ J, if lowerTimeIndex ℓ Δs ≤ j then
        ∑' k : Fin (d - 1) → ℤ,
          scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
            scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))
      else 0 := by
    refine tsum_eq_sum fun j hj ↦ ?_
    split_ifs with hjl
    · have hz : (fun k : Fin (d - 1) → ℤ ↦
          scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
            scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))) = 0 := by
        ext k
        by_cases hmem : partPos hd U a ε k (gridTime Δs j) ∈ closedBall x h
        · exact False.elim (hj (hsupp j k hjl hmem).1)
        · rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hmem
          rw [scaledKernel_eq_zero_of_lt_norm hζ hh hmem, mul_zero]; rfl
      rw [hz, Pi.zero_def, tsum_zero]
    · rfl
  rw [houter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with hjl
  · refine tsum_eq_sum fun k hk ↦ ?_
    by_cases hmem : partPos hd U a ε k (gridTime Δs j) ∈ closedBall x h
    · exact False.elim (hk (hsupp j k hjl hmem).2)
    · rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hmem
      rw [scaledKernel_eq_zero_of_lt_norm hζ hh hmem, mul_zero]
  · exact False.elim (hjl (hJ_low j hj))

lemma fullyDiscrApproxWith_eq_sum_of_finite {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    {ℓ h Δs : ℝ} (hh : 0 < h)
    {xPart : (Fin (d - 1) → ℤ) → ℤ → CoordinateSpace d}
    {rhoPart : (Fin (d - 1) → ℤ) → ℤ → ℝ} {x : CoordinateSpace d}
    {J : Finset ℤ} {K : Finset (Fin (d - 1) → ℤ)}
    (hJ_low : ∀ j ∈ J, lowerTimeIndex ℓ Δs ≤ j)
    (hsupp : ∀ j : ℤ, ∀ k : Fin (d - 1) → ℤ, lowerTimeIndex ℓ Δs ≤ j →
      xPart k j ∈ closedBall x h → j ∈ J ∧ k ∈ K) :
    fullyDiscrApproxWith d ζ ℓ h Δs xPart rhoPart x =
      ∑ j ∈ J, ∑ k ∈ K, rhoPart k j * scaledKernel d ζ h (x - xPart k j) := by
  rw [fullyDiscrApproxWith_def]
  have houter :
      (∑' j : ℤ, if lowerTimeIndex ℓ Δs ≤ j then
          ∑' k : Fin (d - 1) → ℤ, rhoPart k j * scaledKernel d ζ h (x - xPart k j)
        else 0) =
      ∑ j ∈ J, if lowerTimeIndex ℓ Δs ≤ j then
        ∑' k : Fin (d - 1) → ℤ, rhoPart k j * scaledKernel d ζ h (x - xPart k j)
      else 0 := by
    refine tsum_eq_sum fun j hj ↦ ?_
    split_ifs with hjl
    · have hz : (fun k : Fin (d - 1) → ℤ ↦
          rhoPart k j * scaledKernel d ζ h (x - xPart k j)) = 0 := by
        ext k
        by_cases hmem : xPart k j ∈ closedBall x h
        · exact False.elim (hj (hsupp j k hjl hmem).1)
        · rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hmem
          rw [scaledKernel_eq_zero_of_lt_norm hζ hh hmem, mul_zero]; rfl
      rw [hz, Pi.zero_def, tsum_zero]
    · rfl
  rw [houter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with hjl
  · refine tsum_eq_sum fun k hk ↦ ?_
    by_cases hmem : xPart k j ∈ closedBall x h
    · exact False.elim (hk (hsupp j k hjl hmem).2)
    · rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hmem
      rw [scaledKernel_eq_zero_of_lt_norm hζ hh hmem, mul_zero]
  · exact False.elim (hjl (hJ_low j hj))

end DiscreteDefs

/-! ### 2. Backward Euler System Errata Counterexamples -/

section DiscreteSchemeErrata

private lemma maximalIntegralCurve_univ_of_bounded
    {a : CoordinateSpace 2 → CoordinateSpace 2} (ha : ContDiff ℝ 1 a)
    {B : ℝ} (hB : 0 ≤ B) (ha_bd : ∀ x, ‖a x‖ ≤ B) (x₀ : CoordinateSpace 2) :
    let M : Opens (CoordinateSpace 2) := ⟨Set.univ, isOpen_univ⟩
    maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)
      (charOpenVec isOpen_univ a) ⟨x₀, trivial⟩ = Set.univ := by
  intro M
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace 2) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace 2) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec isOpen_univ (by exact_mod_cast ha.contDiffOn)
  let x₀M : M := ⟨x₀, trivial⟩
  let I : Set ℝ := maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace 2))
    (M := M) (charOpenVec isOpen_univ a) x₀M
  let γ : ℝ → M := maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace 2))
    (M := M) (charOpenVec isOpen_univ a) x₀M
  have h0I : (0 : ℝ) ∈ I := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hopen : IsOpen I := isOpen_maximalIntegralCurveInterval
  have hord : I.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have hγ_deriv : ∀ τ ∈ I,
      HasDerivAt (fun r ↦ (γ r : CoordinateSpace 2)) (a (γ τ : CoordinateSpace 2)) τ :=
    fun τ hτ ↦ hasDerivAt_val_of_isMIntegralCurveOn isOpen_univ hopen
      (isMIntegralCurveOn_maximalIntegralCurve hvM) hτ
  have hγ0 : (γ 0 : CoordinateSpace 2) = x₀ := by
    dsimp only [γ]
    rw [← TauCeti.flowOf_apply (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M),
      TauCeti.flowOf_zero (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)]
  have hup : ¬ BddAbove I := by
    intro hbdd
    have hlub := isLUB_csSup ⟨0, h0I⟩ hbdd
    set b := sSup I
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hopen 0 h0I
    have h0b : 0 < b := lt_of_lt_of_le (half_pos hr₀) (le_csSup hbdd (hball0 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀)]
      exact half_lt_self hr₀)))
    obtain ⟨a₀, ha₀, hb0, hsub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    let R : ℝ := B * b
    let K₀ : Set (CoordinateSpace 2) := closedBall x₀ R
    have hK_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set M) := by
      have himg : Subtype.val '' ((Subtype.val : M → CoordinateSpace 2) ⁻¹' K₀) = K₀ := by
        ext y; simp only [mem_image, mem_preimage, Subtype.exists]
        exact ⟨fun ⟨_, _, hzK, hzy⟩ ↦ hzy ▸ hzK, fun hy ↦ ⟨y, trivial, hy, rfl⟩⟩
      have hK_c : IsCompact K₀ := isCompact_closedBall _ R
      rw [← himg] at hK_c
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK_c
    obtain ⟨t, ht_Ioo, h0t_mem, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (Filter.Eventually.and (Ioo_mem_nhdsLT h0b)
        (eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub hK_comp))).exists
    have ht_I : t ∈ I := hsub ⟨ha₀.trans ht_Ioo.1, ht_Ioo.2⟩
    have hsub_0t : Icc 0 t ⊆ I := hord.out h0I ht_I
    have hbd_norm : ‖(γ t : CoordinateSpace 2) - x₀‖ ≤ R := by
      have h0t_le : 0 ≤ t := h0t_mem.1.le
      have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
        (f := fun r ↦ (γ r : CoordinateSpace 2)) (C := B)
        (fun τ hτ ↦ (hγ_deriv τ (hsub_0t hτ)).differentiableAt)
        (fun τ hτ ↦ by rw [(hγ_deriv τ (hsub_0t hτ)).deriv]; exact ha_bd _)
        ⟨le_rfl, h0t_le⟩ ⟨h0t_le, le_rfl⟩
      rw [hγ0, Real.norm_eq_abs, sub_zero, abs_of_nonneg h0t_le] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left ht_Ioo.2.le hB)
    exact htK (by change (γ t : CoordinateSpace 2) ∈ K₀; rwa [mem_closedBall_iff_norm])
  have hlow : ¬ BddBelow I := by
    intro hbdd
    have hglb := isGLB_csInf ⟨0, h0I⟩ hbdd
    set c := sInf I
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hopen 0 h0I
    have hc0 : c < 0 := lt_of_le_of_lt (csInf_le hbdd (hball0 (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr₀)]
      exact half_lt_self hr₀))) (neg_lt_zero.mpr (half_pos hr₀))
    obtain ⟨b₀, hb₀, hc_lt, hsub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    let R : ℝ := B * (-c)
    let K₀ : Set (CoordinateSpace 2) := closedBall x₀ R
    have hK_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set M) := by
      have himg : Subtype.val '' ((Subtype.val : M → CoordinateSpace 2) ⁻¹' K₀) = K₀ := by
        ext y; simp only [mem_image, mem_preimage, Subtype.exists]
        exact ⟨fun ⟨_, _, hzK, hzy⟩ ↦ hzy ▸ hzK, fun hy ↦ ⟨y, trivial, hy, rfl⟩⟩
      have hK_c : IsCompact K₀ := isCompact_closedBall _ R
      rw [← himg] at hK_c
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK_c
    obtain ⟨t, ht_Ioo, ht0_mem, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hc_lt)
      (Filter.Eventually.and (Ioo_mem_nhdsGT hc0)
        (eventually_notMem_nhdsGT_maximalIntegralCurve hvM hglb hK_comp))).exists
    have ht_I : t ∈ I := hsub ⟨ht_Ioo.1, ht_Ioo.2.trans hb₀⟩
    have hsub_t0 : Icc t 0 ⊆ I := hord.out ht_I h0I
    have hbd_norm : ‖(γ t : CoordinateSpace 2) - x₀‖ ≤ R := by
      have ht0_le : t ≤ 0 := ht0_mem.2.le
      have hmvt := (convex_Icc t (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := fun r ↦ (γ r : CoordinateSpace 2)) (C := B)
        (fun τ hτ ↦ (hγ_deriv τ (hsub_t0 hτ)).differentiableAt)
        (fun τ hτ ↦ by rw [(hγ_deriv τ (hsub_t0 hτ)).deriv]; exact ha_bd _)
        ⟨le_rfl, ht0_le⟩ ⟨ht0_le, le_rfl⟩
      rw [hγ0, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonpos ht0_le, norm_sub_rev] at hmvt
      have hR_le : B * -t ≤ R :=
        mul_le_mul_of_nonneg_left (by linarith [ht_Ioo.1]) hB
      exact hmvt.trans hR_le
    exact htK (by change (γ t : CoordinateSpace 2) ∈ K₀; rwa [mem_closedBall_iff_norm])
  ext t
  simp only [mem_univ, iff_true]
  obtain ⟨s₁, hs₁, hts₁⟩ := not_bddBelow_iff.mp hlow t
  obtain ⟨s₂, hs₂, hts₂⟩ := not_bddAbove_iff.mp hup t
  exact hord.out hs₁ hs₂ ⟨hts₁.le, hts₂.le⟩

private lemma charDomain_univ_of_bounded
    {a : CoordinateSpace 2 → CoordinateSpace 2} (ha : ContDiff ℝ 1 a)
    {B : ℝ} (hB : 0 ≤ B) (ha_bd : ∀ x, ‖a x‖ ≤ B) :
    charDomain (by norm_num : 2 ≤ 2) Set.univ a = Set.univ := by
  ext ⟨s, ξ⟩
  simp only [mem_univ, iff_true]
  rw [mem_charDomain_iff_mem_flowDomain isOpen_univ ha.contDiffOn (by trivial),
    TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace 2))
      (M := (⟨Set.univ, isOpen_univ⟩ : Opens _))]
  rw [maximalIntegralCurve_univ_of_bounded ha hB ha_bd _]
  trivial

private lemma norm_toCoord_one_zero {d : ℕ} (hd : 2 ≤ d) :
    ‖toCoord hd 1 (0 : CoordinateSpace (d - 1))‖ = 1 := by
  have h := norm_sub_toCoord_zero_tailCoord hd (toCoord hd 1 (0 : CoordinateSpace (d - 1)))
  rw [tailCoord_toCoord hd, firstCoord_toCoord hd] at h
  have h0 : toCoord hd 0 (0 : CoordinateSpace (d - 1)) = 0 := map_zero (coordEquiv hd)
  simpa [h0, abs_one] using h

private lemma hasRegData_const_a {V : Set (CoordinateSpace 2)}
    (a : CoordinateSpace 2 → CoordinateSpace 2) (ha : ContDiff ℝ 2 a)
    {Ma Mda Md2a : ℝ} (hMa : ∀ x, ‖a x‖ ≤ Ma) (hMda : ∀ x, ‖fderiv ℝ a x‖ ≤ Mda)
    (hMd2a : ∀ x, ‖iteratedFDeriv ℝ 2 a x‖ ≤ Md2a)
    (hV_open : IsOpen V) :
    HasRegData V a (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
  HasRegData.of_contDiffOn hV_open ha.contDiffOn
    (memLp_top_of_bound ha.continuous.aestronglyMeasurable Ma (Filter.Eventually.of_forall hMa))
    (memLp_top_of_bound (ha.continuous_fderiv (by norm_num)).aestronglyMeasurable Mda
      (Filter.Eventually.of_forall hMda))
    (memLp_top_of_bound (ha.continuous_iteratedFDeriv (by norm_num)).aestronglyMeasurable Md2a
      (Filter.Eventually.of_forall hMd2a))
    continuous_const (memLp_top_const (1 : ℝ))
    contDiffOn_const (memLp_top_const (0 : ℝ))
    (by
      have hz : (fun x : CoordinateSpace 2 ↦ fderiv ℝ (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) x) =
          fun _ ↦ 0 := by ext x v; simp
      change MemLp (fun x : CoordinateSpace 2 ↦ fderiv ℝ (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) x)
        ⊤ (volume.restrict V)
      rw [hz]; exact memLp_top_const 0)
    contDiffOn_const (memLp_top_const (0 : ℝ))
    (by
      have hz : (fun x : CoordinateSpace 2 ↦ fderiv ℝ (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) x) =
          fun _ ↦ 0 := by ext x v; simp
      change MemLp (fun x : CoordinateSpace 2 ↦ fderiv ℝ (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) x)
        ⊤ (volume.restrict V)
      rw [hz]; exact memLp_top_const 0)

/-- **Erratum counterexample for `(eq_syst_part_discret)` backward `ρ` update**: even for the
constant incoming velocity `a ≡ (1, 0)` on `U = ℝ²`, smooth bounded `C^∞ ∩ W^{2,∞}` data
(`g ≡ 1`, `a₀ ≡ 1`, `S ≡ 0`), `ℓ = 2`, `δ = 1`, and `Δs = ε = 1`, no triple
`(xPart, wPart, rPart)` satisfies the literal system `IsEulerSystem` for `j ≥ n_ℓ`, because at
`j = -1 ≥ n_2 = -2`, equation `(eq_discret_rho)` yields `rPart 0 0 = 0`, contradicting
`rPart 0 0 = ω_0^0 g(ξ_0) = 1`. -/
theorem erratum_eq_syst_part_discret_backward_rho :
    let hd : 2 ≤ 2 := by norm_num
    let a : CoordinateSpace 2 → CoordinateSpace 2 := fun _ ↦ toCoord hd 1 0
    let g : CoordinateSpace (2 - 1) → ℝ := fun _ ↦ 1
    let a₀ : CoordinateSpace 2 → ℝ := fun _ ↦ 1
    let S : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let ℓ : ℝ := 2
    let δ : ℝ := 1
    let ε : ℝ := 1
    let Δs : ℝ := 1
    ContDiff ℝ 2 a ∧ ContDiff ℝ 2 g ∧ ContDiff ℝ 2 a₀ ∧ ContDiff ℝ 2 S ∧
    HasIncomingBound hd a 1 1 ∧
    omegaTube 2 ℓ ⊆ charDomain hd Set.univ a ∧
    halfSpaceStrip 2 δ ⊆ charFlow hd Set.univ a '' omegaTube 2 ℓ ∧
    HasRegData (charFlow hd Set.univ a '' omegaTube 2 ℓ) a g a₀ S ∧
    ¬ ∃ (xPart : (Fin (2 - 1) → ℤ) → ℤ → CoordinateSpace 2)
        (wPart rPart : (Fin (2 - 1) → ℤ) → ℤ → ℝ),
      IsEulerSystem hd a g S a₀ ℓ ε Δs xPart wPart rPart := by
  intro hd a g a₀ S ℓ δ ε Δs
  have hnorm1 : ‖toCoord hd 1 (0 : CoordinateSpace (2 - 1))‖ = 1 := norm_toCoord_one_zero hd
  have ha_cd : ContDiff ℝ 2 a := contDiff_const
  have ha_inc : HasIncomingBound hd a 1 1 :=
    ⟨one_pos, fun ξ ↦
      ⟨by dsimp only [a]; rw [firstCoord_toCoord hd], by simpa [a] using hnorm1.le⟩⟩
  have hdom : omegaTube 2 ℓ ⊆ charDomain hd Set.univ a := by
    rw [charDomain_univ_of_bounded (ha_cd.of_le (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1)
      (fun _ ↦ by simpa [a] using hnorm1.le)]
    exact subset_univ _
  have hflow_eq : ∀ s ξ, charFlow hd Set.univ a (s, ξ) = toCoord hd s ξ := by
    intro s ξ
    let R : ℝ := |s| + 1
    let γ : ℝ → CoordinateSpace 2 := fun τ ↦ toCoord hd τ ξ
    have hγ : ∀ τ ∈ Ioo (-R) R, γ τ ∈ Set.univ ∧ HasDerivAt γ (a (γ τ)) τ := by
      intro τ _
      refine ⟨trivial, ?_⟩
      have hlin : γ = fun r ↦ toCoord hd 0 ξ + r • toCoord hd 1 0 := by
        ext r; rw [toCoord_add_smul_one_zero hd 0 r ξ, zero_add]
      rw [hlin]
      simpa using ((hasDerivAt_id' τ).smul_const (toCoord hd 1 0)).const_add (toCoord hd 0 ξ)
    have hres := charFlow_eq_of_hasDerivAt hd isOpen_univ (ha_cd.of_le (by norm_num)).contDiffOn
      ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩ (rfl) hγ
    exact hres.2 ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hstrip : halfSpaceStrip 2 δ ⊆ charFlow hd Set.univ a '' omegaTube 2 ℓ := by
    intro x hx
    rw [mem_halfSpaceStrip_iff] at hx
    refine ⟨(firstCoord x, tailCoord x), ?_, ?_⟩
    · rw [mem_omegaTube_iff]; linarith
    · rw [hflow_eq, toCoord_firstCoord_tailCoord]
  have hV_open : IsOpen (charFlow hd Set.univ a '' omegaTube 2 ℓ) :=
    isOpen_image_charFlow_of_isOpen isOpen_univ (ha_cd.of_le (by norm_num)).contDiffOn ha_inc
      (isOpen_omegaTube ℓ) hdom
  have hreg : HasRegData (charFlow hd Set.univ a '' omegaTube 2 ℓ) a g a₀ S := by
    refine HasRegData.of_contDiffOn hV_open ha_cd.contDiffOn (memLp_top_const _) ?_ ?_
      continuous_const (memLp_top_const 1) contDiffOn_const (memLp_top_const 1) ?_
      contDiffOn_const (memLp_top_const 0) ?_
    · have hz : fderiv ℝ a = 0 := by ext x v; simp [a]
      rw [hz]; exact memLp_top_const 0
    · have hz : iteratedFDeriv ℝ 2 a = 0 := by
        ext x v; simp [a, iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]
      rw [hz]; exact memLp_top_const 0
    · have hz : fderiv ℝ a₀ = 0 := by ext x v; simp [a₀]
      rw [hz]; exact memLp_top_const 0
    · have hz : fderiv ℝ S = 0 := by ext x v; simp [S]
      rw [hz]; exact memLp_top_const 0
  refine ⟨ha_cd, contDiff_const, contDiff_const, contDiff_const, ha_inc, hdom, hstrip, hreg, ?_⟩
  rintro ⟨xPart, wPart, rPart, hsyst⟩
  have hlow : lowerTimeIndex ℓ Δs ≤ -1 := by
    change ⌈-(2 : ℝ) / 1⌉ ≤ -1
    norm_num
  have hstep := hsyst.step_r 0 (-1) hlow
  simp only [neg_add_cancel, a₀, S, mul_zero, add_zero] at hstep
  have hinit_w := hsyst.init_w 0
  have hinit_r := hsyst.init_r 0
  simp only [ε, Δs, a, g, one_pow, mul_one, firstCoord_toCoord hd] at hinit_w hinit_r
  linarith

private lemma norm_smulRight_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (c : E →L[ℝ] ℝ) (w : W) :
    ‖c.smulRight w‖ ≤ ‖c‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |c v| * ‖w‖ ≤ (‖c‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg _)
    _ = ‖c‖ * ‖w‖ * ‖v‖ := by ring

/-- **Erratum counterexample for `(eq_syst_part_discret)` backward `ω` update**: with
`a(x) = (1 - (1/2) sin(2 (x₁ + 1)), 0)` on `U = ℝ²`, smooth bounded `C^∞ ∩ W^{2,∞}` data
(`g ≡ 1`, `a₀ ≡ 0`, `S ≡ 0`), `ℓ = 2`, `δ = 1`, and `Δs = ε = 1`, no triple
`(xPart, wPart, rPart)` satisfies `IsEulerSystem` for `j ≥ n_ℓ`: at `j = -1 ≥ n_2 = -2`,
`step_x` forces `(x_0^{-1})₁ = -1`, whence `1 + Δs div a(x_0^{-1}) = 1 - cos 0 = 0`, giving
`w_0^0 = 0` in contradiction with `w_0^0 = 1 - (1/2) sin 2 > 0`. -/
theorem erratum_eq_syst_part_discret_backward_w :
    let hd : 2 ≤ 2 := by norm_num
    let e₁ : CoordinateSpace 2 := toCoord hd 1 0
    let a : CoordinateSpace 2 → CoordinateSpace 2 :=
      fun x ↦ (1 - (1 / 2 : ℝ) * Real.sin (2 * (firstCoord x + 1))) • e₁
    let g : CoordinateSpace (2 - 1) → ℝ := fun _ ↦ 1
    let a₀ : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let S : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let ℓ : ℝ := 2
    let δ : ℝ := 1
    let ε : ℝ := 1
    let Δs : ℝ := 1
    ContDiff ℝ 2 a ∧ ContDiff ℝ 2 g ∧ ContDiff ℝ 2 a₀ ∧ ContDiff ℝ 2 S ∧
    HasIncomingBound hd a (1 / 2) (3 / 2) ∧
    omegaTube 2 ℓ ⊆ charDomain hd Set.univ a ∧
    halfSpaceStrip 2 δ ⊆ charFlow hd Set.univ a '' omegaTube 2 ℓ ∧
    HasRegData (charFlow hd Set.univ a '' omegaTube 2 ℓ) a g a₀ S ∧
    ¬ ∃ (xPart : (Fin (2 - 1) → ℤ) → ℤ → CoordinateSpace 2)
        (wPart rPart : (Fin (2 - 1) → ℤ) → ℤ → ℝ),
      IsEulerSystem hd a g S a₀ ℓ ε Δs xPart wPart rPart := by
  intro hd e₁ a g a₀ S ℓ δ ε Δs
  have he₁_norm : ‖e₁‖ = 1 := norm_toCoord_one_zero hd
  let φ : ℝ → ℝ := fun u ↦ 1 - (1 / 2 : ℝ) * Real.sin (2 * (u + 1))
  have hφ_cd : ContDiff ℝ 2 φ :=
    contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const))))
  have ha_eq : a = fun x ↦ φ (firstCoord x) • e₁ := rfl
  have ha_cd : ContDiff ℝ 2 a :=
    (hφ_cd.comp (contDiff_firstCoord hd)).smul contDiff_const
  have hφ_bounds : ∀ u, (1 / 2 : ℝ) ≤ φ u ∧ φ u ≤ 3 / 2 := fun u ↦ by
    have h1 := Real.neg_one_le_sin (2 * (u + 1))
    have h2 := Real.sin_le_one (2 * (u + 1))
    constructor <;> dsimp only [φ] <;> linarith
  have ha_fc : ∀ x, (1 / 2 : ℝ) ≤ firstCoord (a x) := fun x ↦ by
    have hfc : firstCoord (a x) = φ (firstCoord x) := by
      simp only [a, φ, firstCoord_apply hd, PiLp.smul_apply, smul_eq_mul]
      have he₁_0 : e₁ ⟨0, by omega⟩ = 1 := by
        simpa [firstCoord_apply hd, e₁] using firstCoord_toCoord hd 1 (0 : CoordinateSpace 1)
      rw [he₁_0, mul_one]
    rw [hfc]
    exact (hφ_bounds _).1
  have ha_bd : ∀ x, ‖a x‖ ≤ (3 / 2 : ℝ) := fun x ↦ by
    change ‖φ (firstCoord x) • e₁‖ ≤ (3 / 2 : ℝ)
    rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(hφ_bounds (firstCoord x)).1])]
    exact (hφ_bounds (firstCoord x)).2
  have ha_inc : HasIncomingBound hd a (1 / 2) (3 / 2) :=
    ⟨by norm_num, fun ξ ↦ ⟨ha_fc _, ha_bd _⟩⟩
  have hdom : omegaTube 2 ℓ ⊆ charDomain hd Set.univ a := by
    rw [charDomain_univ_of_bounded (ha_cd.of_le (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 3 / 2) ha_bd]
    exact subset_univ _
  have hstrip : halfSpaceStrip 2 δ ⊆ charFlow hd Set.univ a '' omegaTube 2 ℓ := by
    intro x hx
    rw [mem_halfSpaceStrip_iff] at hx
    let M : Opens (CoordinateSpace 2) := ⟨Set.univ, isOpen_univ⟩
    let _ : IsManifold 𝓘(ℝ, CoordinateSpace 2) 1 M :=
      (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace 2) ω M).of_le le_top
    have hvM := contMDiff_charOpenVec isOpen_univ
      (ha_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn
    let xM : M := ⟨x, trivial⟩
    let γ := maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)
      (charOpenVec isOpen_univ a) xM
    have hIx_univ : maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)
        (charOpenVec isOpen_univ a) xM = Set.univ :=
      maximalIntegralCurve_univ_of_bounded (ha_cd.of_le (by norm_num)) (by norm_num) ha_bd x
    have hγ_deriv : ∀ τ : ℝ,
        HasDerivAt (fun r ↦ (γ r : CoordinateSpace 2)) (a (γ τ : CoordinateSpace 2)) τ :=
      fun τ ↦ hasDerivAt_val_of_isMIntegralCurveOn isOpen_univ
        (by rw [hIx_univ]; exact isOpen_univ)
        (isMIntegralCurveOn_maximalIntegralCurve hvM) (by rw [hIx_univ]; trivial)
    have hfc_deriv : ∀ τ : ℝ,
        HasDerivAt (fun r ↦ firstCoord (γ r : CoordinateSpace 2) - (1 / 2 : ℝ) * r)
          (firstCoord (a (γ τ : CoordinateSpace 2)) - (1 / 2 : ℝ)) τ := fun τ ↦ by
      let L : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
      have hL_apply : ∀ y : CoordinateSpace 2, L y = firstCoord y :=
        fun y ↦ (firstCoord_apply hd y).symm
      have hc := (L.hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)).fun_sub
        ((hasDerivAt_id' τ).const_mul (1 / 2 : ℝ))
      refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        dsimp only [Function.comp_def]; rw [hL_apply])).congr_deriv ?_
      rw [hL_apply, mul_one]
    have hmono : Monotone (fun r ↦ firstCoord (γ r : CoordinateSpace 2) - (1 / 2 : ℝ) * r) :=
      monotone_of_deriv_nonneg (fun τ ↦ (hfc_deriv τ).differentiableAt) fun τ ↦ by
        rw [(hfc_deriv τ).deriv]; linarith [ha_fc (γ τ : CoordinateSpace 2)]
    have hγ0 : (γ 0 : CoordinateSpace 2) = x := by
      dsimp only [γ]
      rw [← TauCeti.flowOf_apply (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M),
        TauCeti.flowOf_zero (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)]
    have hcont : Continuous (fun r ↦ firstCoord (γ r : CoordinateSpace 2)) :=
      (continuous_firstCoord hd).comp (continuous_iff_continuousAt.mpr fun τ ↦
        (hγ_deriv τ).continuousAt)
    have hit_zero : ∃ t₀ : ℝ, t₀ < ℓ ∧ firstCoord (γ t₀ : CoordinateSpace 2) = 0 := by
      rcases le_or_gt (firstCoord x) 0 with hx_le | hx_pos
      · have h0 := hmono (show (0 : ℝ) ≤ 2 by norm_num)
        have h2 : 0 < firstCoord (γ 2 : CoordinateSpace 2) := by
          simp only [hγ0, mul_zero, sub_zero] at h0
          linarith [hx]
        obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
          hcont.continuousOn ⟨by rw [hγ0]; exact hx_le, h2.le⟩
        have ht₀_lt : t₀ < 2 := lt_of_le_of_ne ht₀_mem.2 fun hEq ↦ by
          rw [hEq] at ht₀_zero
          dsimp only at ht₀_zero
          linarith
        exact ⟨t₀, ht₀_lt, ht₀_zero⟩
      · let t₁ : ℝ := -(2 * firstCoord x)
        have ht₁_le : t₁ ≤ 0 := by dsimp only [t₁]; linarith
        have ht₁_mem := hmono ht₁_le
        have hneg : firstCoord (γ t₁ : CoordinateSpace 2) ≤ 0 := by
          simp only [hγ0, mul_zero, sub_zero] at ht₁_mem
          dsimp only [t₁] at ht₁_mem
          linarith
        obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc ht₁_le hcont.continuousOn
          ⟨hneg, by rw [hγ0]; exact hx_pos.le⟩
        exact ⟨t₀, lt_of_le_of_lt ht₀_mem.2 (by norm_num [ℓ]), ht₀_zero⟩
    obtain ⟨t₀, ht₀_lt, ht₀_zero⟩ := hit_zero
    let ξ : CoordinateSpace (2 - 1) := tailCoord (γ t₀ : CoordinateSpace 2)
    have hγt₀ : toCoord hd 0 ξ = (γ t₀ : CoordinateSpace 2) := by
      rw [← ht₀_zero, toCoord_firstCoord_tailCoord]
    have ht₀_flow : (t₀, xM) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M) (charOpenVec isOpen_univ a) := by
      rw [TauCeti.mem_flowDomain, hIx_univ]; trivial
    have hflow_eq : TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M)
        (charOpenVec isOpen_univ a) t₀ xM = ⟨toCoord hd 0 ξ, trivial⟩ := by
      apply Subtype.ext; rw [TauCeti.flowOf_apply, ← hγt₀]
    have hneg_val := TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace 2)) (M := M) hvM
      ht₀_flow
    rw [hflow_eq] at hneg_val
    refine ⟨(-t₀, ξ), ?_, ?_⟩
    · rw [mem_omegaTube_iff]; dsimp only [ℓ]; linarith
    · rw [charFlow_eq_flowOf_val isOpen_univ (ha_cd.of_le (by norm_num)).contDiffOn (-t₀) trivial]
      exact congrArg Subtype.val hneg_val
  have hV_open : IsOpen (charFlow hd Set.univ a '' omegaTube 2 ℓ) :=
    isOpen_image_charFlow_of_isOpen isOpen_univ (ha_cd.of_le (by norm_num)).contDiffOn ha_inc
      (isOpen_omegaTube ℓ) hdom
  have hda_eq : ∀ x, fderiv ℝ a x =
      (-Real.cos (2 * (firstCoord x + 1)) • (EuclideanSpace.proj (𝕜 := ℝ) ⟨0, by omega⟩ :
        CoordinateSpace 2 →L[ℝ] ℝ)).smulRight e₁ := by
    intro x
    let L₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
    have hL₀ : (firstCoord (d := 2)) = L₀ := funext (firstCoord_apply hd)
    have hφ_deriv : ∀ u, HasDerivAt φ (-Real.cos (2 * (u + 1))) u := fun u ↦ by
      have h1 := ((hasDerivAt_id' u).add_const 1).const_mul (2 : ℝ)
      have h2 := (Real.hasDerivAt_sin (2 * (u + 1))).comp u h1
      have h3 := (hasDerivAt_const u (1 : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))
      refine h3.congr_deriv ?_; ring
    have ha_l : (fun y ↦ (φ ∘ ⇑L₀) y • e₁) = a := by
      ext y; dsimp only [Function.comp_def, a, φ]; rw [hL₀]
    have hc := ((hφ_deriv (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt).smul_const e₁
    rw [ha_l] at hc
    simpa only [hL₀] using hc.fderiv
  have hda_bd : ∀ x, ‖fderiv ℝ a x‖ ≤ 1 := by
    intro x
    let L₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
    have hL₀_norm : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le v ⟨0, by omega⟩
    rw [hda_eq x]
    refine (norm_smulRight_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg, he₁_norm, mul_one]
    calc |Real.cos (2 * (firstCoord x + 1))| * ‖L₀‖
        ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) hL₀_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hd2a_bd : ∀ x, ‖iteratedFDeriv ℝ 2 a x‖ ≤ 2 := by
    intro x
    let L₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
    have hL₀ : (firstCoord (d := 2)) = L₀ := funext (firstCoord_apply hd)
    have hL₀_norm : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le v ⟨0, by omega⟩
    have hpsi : HasDerivAt (fun u : ℝ ↦ -Real.cos (2 * (u + 1)))
        (2 * Real.sin (2 * (L₀ x + 1))) (L₀ x) := by
      have h1 := ((hasDerivAt_id' (L₀ x)).add_const 1).const_mul (2 : ℝ)
      have h2 := ((Real.hasDerivAt_cos (2 * (L₀ x + 1))).comp (L₀ x) h1).neg
      exact h2.congr_deriv (by ring)
    have hsm : HasFDerivAt (fun y ↦ (-Real.cos (2 * (L₀ y + 1))) • (L₀.smulRight e₁))
        (((2 * Real.sin (2 * (L₀ x + 1))) • L₀).smulRight (L₀.smulRight e₁)) x :=
      (hpsi.comp_hasFDerivAt x L₀.hasFDerivAt).smul_const (L₀.smulRight e₁)
    have hfun : fderiv ℝ a = fun y ↦ (-Real.cos (2 * (L₀ y + 1))) • (L₀.smulRight e₁) := by
      ext y v i
      rw [hda_eq y]
      simp only [L₀, hL₀, ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hf2 : fderiv ℝ (fderiv ℝ a) x =
        (((2 * Real.sin (2 * (L₀ x + 1))) • L₀).smulRight (L₀.smulRight e₁)) := by
      rw [hfun]; exact hsm.fderiv
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hf2]
    refine (norm_smulRight_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_smulRight_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      he₁_norm, mul_one]
    calc 2 * |Real.sin (2 * (L₀ x + 1))| * ‖L₀‖ * ‖L₀‖
        ≤ 2 * 1 * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = 2 := by ring
  have hreg : HasRegData (charFlow hd Set.univ a '' omegaTube 2 ℓ) a g a₀ S :=
    hasRegData_const_a a ha_cd ha_bd hda_bd hd2a_bd hV_open
  refine ⟨ha_cd, contDiff_const, contDiff_const, contDiff_const, ha_inc, hdom, hstrip, hreg, ?_⟩
  rintro ⟨xPart, wPart, rPart, hsyst⟩
  have hlow : lowerTimeIndex ℓ Δs ≤ -1 := by
    change ⌈-(2 : ℝ) / 1⌉ ≤ -1
    norm_num
  have hstep_x := hsyst.step_x 0 (-1) hlow
  simp only [neg_add_cancel, one_smul, Δs] at hstep_x
  rw [hsyst.init_x 0] at hstep_x
  have hfc_eq := congrArg firstCoord hstep_x
  have hfc0 : firstCoord (toCoord hd 0 (transverseNode 2 ε 0)) = 0 := firstCoord_toCoord hd _ _
  have hfc_add : firstCoord (xPart 0 (-1) + a (xPart 0 (-1))) =
      firstCoord (xPart 0 (-1)) + φ (firstCoord (xPart 0 (-1))) := by
    have he₁_0 : e₁ ⟨0, by omega⟩ = 1 := by
      simpa [firstCoord_apply hd, e₁] using firstCoord_toCoord hd 1 (0 : CoordinateSpace 1)
    simp only [firstCoord_apply hd, PiLp.add_apply, a, φ, PiLp.smul_apply, smul_eq_mul, he₁_0,
      mul_one]
  rw [hfc0, hfc_add] at hfc_eq
  set u := firstCoord (xPart 0 (-1)) + 1
  have hu_eq : u = (1 / 2 : ℝ) * Real.sin (2 * u) := by
    dsimp only [u, φ] at hfc_eq ⊢; linarith
  have hu_zero : u = 0 := by
    rcases lt_trichotomy u 0 with hneg | h0 | hpos
    · have h2u : 0 < -(2 * u) := by linarith
      have hsin := Real.sin_lt h2u
      rw [Real.sin_neg] at hsin
      linarith
    · exact h0
    · have h2u : 0 < 2 * u := by linarith
      have hsin := Real.sin_lt h2u
      linarith
  have hstep_w := hsyst.step_w 0 (-1) hlow
  simp only [neg_add_cancel, one_mul, Δs] at hstep_w
  have hdiv_val : MeasureTheory.fderivDivergence a (xPart 0 (-1)) = -1 := by
    rw [MeasureTheory.fderivDivergence_apply]
    have ha_diff : DifferentiableAt ℝ a (xPart 0 (-1)) :=
      (ha_cd.differentiable (by norm_num)).differentiableAt
    have hterm : ∀ j : Fin 2,
        fderiv ℝ (fun y ↦ a y j) (xPart 0 (-1)) (EuclideanSpace.single j (1 : ℝ)) =
          (fderiv ℝ a (xPart 0 (-1)) (EuclideanSpace.single j (1 : ℝ))) j := fun j ↦ by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (xPart 0 (-1))
        ha_diff.hasFDerivAt
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) (xPart 0 (-1))
          (EuclideanSpace.single j (1 : ℝ)) = _
      rw [hp.fderiv]
      rfl
    simp_rw [hterm, hda_eq (xPart 0 (-1)), ContinuousLinearMap.smulRight_apply, smul_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    have he₁_0 : e₁ 0 = 1 := by
      simpa [firstCoord_apply hd, e₁] using firstCoord_toCoord hd 1 (0 : CoordinateSpace 1)
    have hcos : Real.cos (2 * (firstCoord (xPart 0 (-1)) + 1)) = 1 := by
      change Real.cos (2 * u) = 1
      rw [hu_zero, mul_zero, Real.cos_zero]
    have he00 : (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin 2) :
        CoordinateSpace 2 →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⟨0, by omega⟩ = 1
      simp
    have he01 : (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin 2) :
        CoordinateSpace 2 →L[ℝ] ℝ) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ⟨0, by omega⟩ = 0
      simp
    have he₁_1 : e₁ 1 = 0 := by
      have he1' : e₁ ⟨1, by omega⟩ = 0 := by
        rw [← tailCoord_apply hd e₁ ⟨0, by omega⟩]
        exact (congrArg (fun ξ : CoordinateSpace 1 ↦ ξ ⟨0, by omega⟩)
          (tailCoord_toCoord hd (1 : ℝ) (0 : CoordinateSpace 1))).trans rfl
      exact he1'
    rw [he00, he01, hcos, he₁_0, he₁_1]
    ring
  rw [hdiv_val] at hstep_w
  have hinit_w := hsyst.init_w 0
  have hge_half : (1 / 2 : ℝ) ≤ wPart 0 0 := by
    rw [hinit_w]
    simp only [ε, Δs, one_pow, mul_one, one_mul]
    exact ha_fc _
  linarith

end DiscreteSchemeErrata

end Papers.arxiv_2511_08774
