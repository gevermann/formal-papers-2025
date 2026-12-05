module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Akbarian, "Beyond the stability",
   arXiv:2507.04718, https://arxiv.org/abs/2507.04718v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Matrosov
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrosov's Definite Nonvanishing Criterion and Nonautonomous Stability

Formalizes Definition 1 (`report.tex`, lines 89–97) and Theorem 3 (`report.tex`, lines 100–109,
citing V. M. Matrosov, *J. Appl. Math. Mech.* 26(5), 1337–1353, 1962) of Majid Akbarian,
*Beyond the stability*, `arXiv:2507.04718v1` (2025), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04718.zeroDissipationEnsemble`, `zero_mem_zeroDissipationEnsemble`,
  `nonempty_zeroDissipationEnsemble`: the zero-dissipation locus
  $E(V^* = 0) = \{x \in D \mid V^*(x) = 0\}$ and its automatic nonemptiness at the equilibrium.
- `Papers.arxiv_2507_04718.euclideanDist_eq_sqrt_sum_sq` and
  `infDist_eq_sInf_euclideanDist`: Euclidean coordinate point-to-point and point-to-set distance
  identities matching the formulas in Definition 1.
- `Papers.arxiv_2507_04718.isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff`: exact equivalence
  between `ODE.IsDefinitelyNonzeroOn` and the bounded-radius `Metric.infDist` formulation.
- `Papers.arxiv_2507_04718.theorem3_matrosov_uniformlyAsymptoticallyStable` and
  `theorem3_matrosov_uniformlyAsymptoticallyStable_of_infDist`: Matrosov's uniform asymptotic
  stability criterion on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2507_04718.planarDampedOscillator_matrosov_witness`: non-degenerate planar
  witness where $E(V^* = 0)$ contains nonzero states while uniform asymptotic stability holds.
- `Papers.arxiv_2507_04718.not_uas_theorem3_piecewiseContinuous` and
  `not_uas_theorem3_unboundedField`: planar counterexamples showing the necessity of joint
  continuity in $t$ and uniform boundedness $\|f(t, x)\| \le X$.

## Source correspondence

- Definition 1 (`report.tex:89-97`, citing `\cite{8}`): `zeroDissipationEnsemble`,
  `euclideanDist_eq_sqrt_sum_sq`, `infDist_eq_sInf_euclideanDist`,
  `isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff`, `ODE.IsDefinitelyNonzeroOn`.
- Theorem 3 (`report.tex:100-109`, citing `\cite{8}`):
  `theorem3_matrosov_uniformlyAsymptoticallyStable`,
  `theorem3_matrosov_uniformlyAsymptoticallyStable_of_infDist`,
  `ODE.isNonautUniformlyAsymptoticallyStable_matrosov`.

## Formalization Notes

- **Errata 2 (joint continuity in $t$ and uniform boundedness $\|f(t, x)\| \le X$ in Theorem 3)**:
  System `(equ.2)` (`report.tex:41`) assumes only piecewise continuity of $f(t, x)$ in $t$ and
  local Lipschitz regularity in $x$, without stating Matrosov's standing hypotheses from `\cite{8}`
  (joint continuity of $f$ in $(t, x)$ and a uniform bound $\|f(t, x)\| \le X$ on
  $[0, \infty) \times B_H(0)$, with $X$ later referenced explicitly in `report.tex:157`). Both
  hypotheses are indispensable (`not_uas_theorem3_piecewiseContinuous`,
  `not_uas_theorem3_unboundedField`).
-/

public section

namespace Papers.arxiv_2507_04718

open ODE Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### 1. Zero-Dissipation Ensemble & Euclidean Distance Identities (Definition 1) -/

/-- Zero-dissipation ensemble $E(V^* = 0) = \{x \in D \mid V^*(x) = 0\}$ associated with a
negative-semidefinite comparison rate $V^* : E \to \mathbb{R}$ on a domain $D \subseteq E$. -/
def zeroDissipationEnsemble {E : Type*} (D : Set E) (Vstar : E → ℝ) : Set E :=
  {x ∈ D | Vstar x = 0}

theorem zeroDissipationEnsemble_def {E : Type*} (D : Set E) (Vstar : E → ℝ) :
    zeroDissipationEnsemble D Vstar = {x ∈ D | Vstar x = 0} := by rfl

@[simp, grind =]
theorem mem_zeroDissipationEnsemble_iff {E : Type*} {D : Set E} {Vstar : E → ℝ} {x : E} :
    x ∈ zeroDissipationEnsemble D Vstar ↔ x ∈ D ∧ Vstar x = 0 := by rfl

/-- When $0 \in D$ and $V^*(0) = 0$, the equilibrium $0$ belongs to
`zeroDissipationEnsemble D Vstar`. -/
theorem zero_mem_zeroDissipationEnsemble {E : Type*} [Zero E] {D : Set E} {Vstar : E → ℝ}
    (h0D : (0 : E) ∈ D) (hVstar0 : Vstar 0 = 0) :
    (0 : E) ∈ zeroDissipationEnsemble D Vstar :=
  ⟨h0D, hVstar0⟩

/-- Nonemptiness of `zeroDissipationEnsemble D Vstar` whenever $0 \in D$ and $V^*(0) = 0$,
ensuring that `Metric.infDist x (zeroDissipationEnsemble D Vstar)` never hits $\emptyset$. -/
theorem nonempty_zeroDissipationEnsemble {E : Type*} [Zero E] {D : Set E} {Vstar : E → ℝ}
    (h0D : (0 : E) ∈ D) (hVstar0 : Vstar 0 = 0) :
    (zeroDissipationEnsemble D Vstar).Nonempty :=
  ⟨0, zero_mem_zeroDissipationEnsemble h0D hVstar0⟩

/-- Under decrescent positive-definite bounds $V_1(x) \le V(t, x) \le V_2(x)$ and equilibrium
condition $f(0, 0) = 0$, any nonpositive rate $V^*(x) \le 0$ dominating $\dot{V}(0, 0)$ satisfies
$V^*(0) = 0$. -/
theorem vstar_zero_eq_zero_of_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {V : ℝ → E → ℝ} {f : ℝ → E → E} {V₁ V₂ Vstar : E → ℝ}
    (hf0 : f 0 0 = 0)
    (hV₁_pd : IsPositiveDefiniteOn V₁ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV_lo : ∀ t ≥ 0, V₁ 0 ≤ V t 0) (hV_hi : ∀ t ≥ 0, V t 0 ≤ V₂ 0)
    (hV_deriv : lyapunovDeriv V f 0 0 ≤ Vstar 0) (hVstar_nonpos : Vstar 0 ≤ 0) :
    Vstar 0 = 0 := by
  have hV_zero : EqOn (fun s ↦ V s 0) (fun _ ↦ (0 : ℝ)) (Ici 0) := fun s hs ↦
    le_antisymm ((hV_hi s hs).trans_eq hV₂_pd.map_zero)
      (hV₁_pd.map_zero.symm.trans_le (hV_lo s hs))
  have hd_time : derivWithin (fun s ↦ V s 0) (Ici 0) 0 = 0 := by
    rw [derivWithin_congr hV_zero (hV_zero (le_rfl : (0 : ℝ) ∈ Ici 0))]
    simp only [derivWithin_fun_const, Pi.zero_apply]
  have hd_lyap : lyapunovDeriv V f 0 0 = 0 := by
    rw [lyapunovDeriv_def, hd_time, hf0, map_zero, add_zero]
  exact le_antisymm hVstar_nonpos (hd_lyap ▸ hV_deriv)

/-- Euclidean point-to-point distance formula
$\mathrm{dist}(x, x_0) = \sqrt{\sum_{i=1}^n (x_i - x_{0, i})^2}$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanDist_eq_sqrt_sum_sq (n : ℕ) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    dist x x₀ = Real.sqrt (∑ i : Fin n, (x i - x₀ i) ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - x₀)), EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- For any nonempty subset $M \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$,
`Metric.infDist x M` coincides with $\inf \{\sqrt{\sum_i (x_i - x_{0, i})^2} \mid x_0 \in M\}$. -/
theorem infDist_eq_sInf_euclideanDist {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : M.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x M = sInf ((fun x₀ : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (∑ i : Fin n, (x i - x₀ i) ^ 2)) '' M) := by
  have hbdd : BddBelow ((fun x₀ : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (∑ i : Fin n, (x i - x₀ i) ^ 2)) '' M) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine le_antisymm (le_csInf (hM.image _) ?_) ((Metric.le_infDist hM).mpr fun x₀ hx₀ ↦ ?_)
  · rintro _ ⟨x₀, hx₀, rfl⟩
    dsimp only
    rw [← euclideanDist_eq_sqrt_sum_sq]
    exact Metric.infDist_le_dist_of_mem hx₀
  · rw [euclideanDist_eq_sqrt_sum_sq]
    exact csInf_le hbdd ⟨x₀, hx₀, rfl⟩

/-- Equivalence between `ODE.IsDefinitelyNonzeroOn` on `zeroDissipationEnsemble (ball 0 H) Vstar`
and the bounded-radius `Metric.infDist` criterion on annuli $0 < \alpha < A < H$. -/
theorem isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E → ℝ} {Vstar : E → ℝ} {H : ℝ} (hH : 0 < H) (hVstar0 : Vstar 0 = 0) :
    IsDefinitelyNonzeroOn g (zeroDissipationEnsemble (ball 0 H) Vstar) H ↔
      ∀ α A d, 0 < α → α < A → A < H → 0 < d →
        ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
          ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A →
            Metric.infDist x (zeroDissipationEnsemble (ball 0 H) Vstar) < r₁ → ξ < |g t x| := by
  have hne : (zeroDissipationEnsemble (ball (0 : E) H) Vstar).Nonempty :=
    nonempty_zeroDissipationEnsemble (mem_ball_self hH) hVstar0
  rw [isDefinitelyNonzeroOn_iff_lt_radius]
  simp only [Metric.infDist_lt_iff hne]

/-! ### 2. Matrosov's Uniform Asymptotic Stability Criterion on `ℝⁿ` (Theorem 3) -/

/-- **Matrosov's Uniform Asymptotic Stability Criterion on `EuclideanSpace ℝ (Fin n)`**:
if $f$ is jointly continuous and uniformly bounded ($\|f(t, x)\| \le X$) on
$[0, \infty) \times B_H(0)$ and locally Lipschitz in state, $V$ is $C^1$ and decrescent
($V_1(x) \le V(t, x) \le V_2(x)$) with $\dot{V}(t, x) \le V^*(x) \le 0$, and $W$ is $C^1$ and
bounded ($|W(t, x)| \le L$) with $\dot{W}$ definitely nonzero on
`zeroDissipationEnsemble (ball 0 H) Vstar`, then the origin is uniformly asymptotically stable on
`ball 0 H`. -/
theorem theorem3_matrosov_uniformlyAsymptoticallyStable {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {H X L : ℝ}
    {V W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ V₂ Vstar : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : 0 < H) (hX : 0 < X) (hL : 0 < L) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hf_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, ‖f t x‖ ≤ X)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 H))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ ball 0 H))
    (hV₁_cont : ContinuousOn V₁ (ball 0 H)) (hV₁_pd : IsPositiveDefiniteOn V₁ (ball 0 H))
    (hV₂_cont : ContinuousOn V₂ (ball 0 H)) (hV₂_pd : IsPositiveDefiniteOn V₂ (ball 0 H))
    (hVstar_cont : ContinuousOn Vstar (ball 0 H))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V₁ x ≤ V t x)
    (hV_hi : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V t x ≤ V₂ x)
    (hV_deriv : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x ≤ Vstar x)
    (hVstar_nonpos : ∀ x ∈ ball 0 H, Vstar x ≤ 0)
    (hW_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, |W t x| ≤ L)
    (hW_def : IsDefinitelyNonzeroOn (lyapunovDeriv W f)
      (zeroDissipationEnsemble (ball 0 H) Vstar) H) :
    IsNonautUniformlyAsymptoticallyStable f (ball 0 H) :=
  isNonautUniformlyAsymptoticallyStable_matrosov hH hX hL hf0 hf_cont hf_lip hf_bnd hV hW
    hV₁_cont hV₁_pd hV₂_cont hV₂_pd hVstar_cont hV_lo hV_hi hV_deriv hVstar_nonpos hW_bnd hW_def

/-- Formulation of Matrosov's uniform asymptotic stability criterion on
`EuclideanSpace ℝ (Fin n)` using the bounded-radius `Metric.infDist` definite-nonvanishing
condition directly. -/
theorem theorem3_matrosov_uniformlyAsymptoticallyStable_of_infDist {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {H X L : ℝ}
    {V W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ V₂ Vstar : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : 0 < H) (hX : 0 < X) (hL : 0 < L) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hf_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, ‖f t x‖ ≤ X)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 H))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ ball 0 H))
    (hV₁_cont : ContinuousOn V₁ (ball 0 H)) (hV₁_pd : IsPositiveDefiniteOn V₁ (ball 0 H))
    (hV₂_cont : ContinuousOn V₂ (ball 0 H)) (hV₂_pd : IsPositiveDefiniteOn V₂ (ball 0 H))
    (hVstar_cont : ContinuousOn Vstar (ball 0 H))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V₁ x ≤ V t x)
    (hV_hi : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V t x ≤ V₂ x)
    (hV_deriv : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x ≤ Vstar x)
    (hVstar_nonpos : ∀ x ∈ ball 0 H, Vstar x ≤ 0)
    (hW_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, |W t x| ≤ L)
    (hW_infDist : ∀ α A d, 0 < α → α < A → A < H → 0 < d →
      ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
        ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), α < ‖x‖ → ‖x‖ < A →
          Metric.infDist x (zeroDissipationEnsemble (ball 0 H) Vstar) < r₁ →
            ξ < |lyapunovDeriv W f t x|) :
    IsNonautUniformlyAsymptoticallyStable f (ball 0 H) := by
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 H := mem_ball_self hH
  have hVstar0 : Vstar 0 = 0 := vstar_zero_eq_zero_of_bounds (hf0 0 le_rfl) hV₁_pd hV₂_pd
    (fun t ht ↦ hV_lo t ht 0 h0B) (fun t ht ↦ hV_hi t ht 0 h0B)
    (hV_deriv 0 le_rfl 0 h0B) (hVstar_nonpos 0 h0B)
  exact theorem3_matrosov_uniformlyAsymptoticallyStable hH hX hL hf0 hf_cont hf_lip hf_bnd hV hW
    hV₁_cont hV₁_pd hV₂_cont hV₂_pd hVstar_cont hV_lo hV_hi hV_deriv hVstar_nonpos hW_bnd
    ((isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff hH hVstar0).mpr hW_infDist)

/-! ### 3. Non-Degenerate Planar Witness & Errata 2 Sharpness Counterexamples -/

/-- **Non-degenerate planar witness**: `ODE.planarDampedOscillator` on
`ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` has nonzero states in its zero-dissipation ensemble
$E(-x_2^2 = 0)$, satisfies `ODE.IsDefinitelyNonzeroOn` with $W(t, x) = x_1 x_2$, and is uniformly
asymptotically stable on `ball 0 1`. -/
theorem planarDampedOscillator_matrosov_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let Vstar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 1) ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 * x 1
    (∃ x ∈ zeroDissipationEnsemble D Vstar, x ≠ 0) ∧
    IsDefinitelyNonzeroOn (lyapunovDeriv W planarDampedOscillator)
      (zeroDissipationEnsemble D Vstar) 1 ∧
    IsNonautUniformlyAsymptoticallyStable planarDampedOscillator D :=
  ⟨exists_ne_zero_mem_planarDampedOscillator_zeroLocus,
    isDefinitelyNonzeroOn_planarDampedOscillator,
    isNonautUniformlyAsymptoticallyStable_planarDampedOscillator⟩

/-- **Counterexample for piecewise-continuous time dependence**: `ODE.switchedMatrosovField` on
`ball 0 2 ⊆ EuclideanSpace ℝ (Fin 2)` satisfies $f(t, 0) = 0$, piecewise continuity in $t$, local
Lipschitz regularity in $x$, uniform boundedness $\|f(t, x)\| \le 14$, and all four Matrosov
Lyapunov conditions (including the bounded-radius `Metric.infDist` criterion), yet the origin is
not uniformly asymptotically stable on `ball 0 2`. -/
theorem not_uas_theorem3_piecewiseContinuous :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 * x 1
    let Vstar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 1) ^ 4
    (∀ t ≥ 0, switchedMatrosovField t 0 = 0) ∧
    IsPiecewiseContinuousInTime switchedMatrosovField D ∧
    IsLocallyLipschitzInState switchedMatrosovField D ∧
    (∀ t ≥ 0, ∀ x ∈ D, ‖switchedMatrosovField t x‖ ≤ 14) ∧
    ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D) ∧
    ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ D) ∧
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) D ∧
    IsPositiveDefiniteOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) D ∧
    ContinuousOn Vstar D ∧
    (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V switchedMatrosovField t x ≤ Vstar x) ∧
    (∀ x ∈ D, Vstar x ≤ 0) ∧
    (∀ t ≥ 0, ∀ x ∈ D, |W t x| ≤ 2) ∧
    (∀ α A d, 0 < α → α < A → A < 2 → 0 < d →
      ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
        ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), α < ‖x‖ → ‖x‖ < A →
          Metric.infDist x (zeroDissipationEnsemble D Vstar) < r₁ →
            ξ < |lyapunovDeriv W switchedMatrosovField t x|) ∧
    ¬ IsNonautUniformlyAsymptoticallyStable switchedMatrosovField D := by
  dsimp only
  obtain ⟨hf0, hpc, hlip, hbnd, hdV, hdefW, hnuas⟩ := switchedMatrosovField_not_uas_spec
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hV : ContDiffOn ℝ 1
      (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (Ici 0 ×ˢ ball 0 2) :=
    (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn
  have hW : ContDiffOn ℝ 1
      (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 * x 1)
      (Ici 0 ×ˢ ball 0 2) := by
    have heq : (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 * x 1) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ proj0 p.2 * proj1 p.2 := rfl
    rw [heq]
    exact ((proj0.contDiff.comp contDiff_snd).mul (proj1.contDiff.comp contDiff_snd)).contDiffOn
  have hVc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (ball 0 2) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hVpd :
      IsPositiveDefiniteOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (ball 0 2) :=
    isPositiveDefiniteOn_iff.mpr ⟨by simp,
      fun x _ hne ↦ mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩
  have hVsc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 1) ^ 4) (ball 0 2) :=
    (continuous_neg.comp (proj1.continuous.pow 4)).continuousOn
  have hWb : ∀ t : ℝ, t ≥ 0 → ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2, |x 0 * x 1| ≤ 2 := by
    intro _ _ x hx
    have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [abs_mul]
    nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x, hnsq,
      sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
  have hinf : ∀ α A d, 0 < α → α < A → A < 2 → 0 < d →
      ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
        ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), α < ‖x‖ → ‖x‖ < A →
          Metric.infDist x (zeroDissipationEnsemble (ball 0 2) fun x ↦ -(x 1) ^ 4) < r₁ →
            ξ < |lyapunovDeriv (fun _ x ↦ x 0 * x 1) switchedMatrosovField t x| :=
    (isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff zero_lt_two (by simp)).mp hdefW
  exact ⟨hf0, hpc, hlip, hbnd, hV, hW, hVc, hVpd, hVsc, hdV,
    fun x _ ↦ neg_nonpos.mpr (by positivity), hWb, hinf, hnuas⟩

/-- **Counterexample for unbounded drift**: `ODE.unboundedMatrosovField` on
`ball 0 2 ⊆ EuclideanSpace ℝ (Fin 2)` is $C^\infty$ on $\mathbb{R} \times \mathbb{R}^2$ (hence
jointly continuous and locally Lipschitz in state), satisfies $f(t, 0) = 0$ and all four Matrosov
Lyapunov conditions (including the bounded-radius `Metric.infDist` criterion), and is unbounded on
$[0, \infty) \times B_2(0)$, while the origin is not uniformly asymptotically stable on
`ball 0 2`. -/
theorem not_uas_theorem3_unboundedField :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 * x 1
    let Vstar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 1) ^ 4
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry unboundedMatrosovField) ∧
    ContinuousOn (Function.uncurry unboundedMatrosovField) (Ici 0 ×ˢ D) ∧
    IsPiecewiseContinuousInTime unboundedMatrosovField D ∧
    IsLocallyLipschitzInState unboundedMatrosovField D ∧
    (∀ t ≥ 0, unboundedMatrosovField t 0 = 0) ∧
    ¬ (∃ X > 0, ∀ t ≥ 0, ∀ x ∈ D, ‖unboundedMatrosovField t x‖ ≤ X) ∧
    ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D) ∧
    ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ D) ∧
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) D ∧
    IsPositiveDefiniteOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) D ∧
    ContinuousOn Vstar D ∧
    (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V unboundedMatrosovField t x ≤ Vstar x) ∧
    (∀ x ∈ D, Vstar x ≤ 0) ∧
    (∀ t ≥ 0, ∀ x ∈ D, |W t x| ≤ 2) ∧
    (∀ α A d, 0 < α → α < A → A < 2 → 0 < d →
      ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
        ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), α < ‖x‖ → ‖x‖ < A →
          Metric.infDist x (zeroDissipationEnsemble D Vstar) < r₁ →
            ξ < |lyapunovDeriv W unboundedMatrosovField t x|) ∧
    ¬ IsNonautUniformlyAsymptoticallyStable unboundedMatrosovField D := by
  dsimp only
  obtain ⟨hf_sm, hf0, hlip, hunbnd, hdV, hdefW, hnuas⟩ := unboundedMatrosovField_not_uas_spec
  have hf_cont : ContinuousOn (Function.uncurry unboundedMatrosovField) (Ici 0 ×ˢ ball 0 2) :=
    hf_sm.continuous.continuousOn
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hV : ContDiffOn ℝ 1
      (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (Ici 0 ×ˢ ball 0 2) :=
    (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn
  have hW : ContDiffOn ℝ 1
      (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 * x 1)
      (Ici 0 ×ˢ ball 0 2) := by
    have heq : (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 * x 1) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ proj0 p.2 * proj1 p.2 := rfl
    rw [heq]
    exact ((proj0.contDiff.comp contDiff_snd).mul (proj1.contDiff.comp contDiff_snd)).contDiffOn
  have hVc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (ball 0 2) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hVpd :
      IsPositiveDefiniteOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (ball 0 2) :=
    isPositiveDefiniteOn_iff.mpr ⟨by simp,
      fun x _ hne ↦ mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩
  have hVsc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 1) ^ 4) (ball 0 2) :=
    (continuous_neg.comp (proj1.continuous.pow 4)).continuousOn
  have hWb : ∀ t : ℝ, t ≥ 0 → ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2, |x 0 * x 1| ≤ 2 := by
    intro _ _ x hx
    have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [abs_mul]
    nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x, hnsq,
      sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
  have hinf : ∀ α A d, 0 < α → α < A → A < 2 → 0 < d →
      ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
        ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), α < ‖x‖ → ‖x‖ < A →
          Metric.infDist x (zeroDissipationEnsemble (ball 0 2) fun x ↦ -(x 1) ^ 4) < r₁ →
            ξ < |lyapunovDeriv (fun _ x ↦ x 0 * x 1) unboundedMatrosovField t x| :=
    (isDefinitelyNonzeroOn_zeroDissipationEnsemble_iff zero_lt_two (by simp)).mp hdefW
  exact ⟨hf_sm, hf_cont, IsPiecewiseContinuousInTime.of_continuousOn hf_cont, hlip, hf0, hunbnd,
    hV, hW, hVc, hVpd, hVsc, hdV, fun x _ ↦ neg_nonpos.mpr (by positivity), hWb, hinf, hnuas⟩

end Papers.arxiv_2507_04718
