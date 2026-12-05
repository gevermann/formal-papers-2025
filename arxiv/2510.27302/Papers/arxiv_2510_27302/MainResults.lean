module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27302.BratuEquation
public import Papers.arxiv_2510_27302.Convergence
public import Papers.arxiv_2510_27302.DiscretizationAndBratu
public import Papers.arxiv_2510_27302.VolterraCalculus
public import Papers.arxiv_2510_27302.VolterraOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# End-to-End Volterra Newton–Kantorovich Convergence and Bratu Application

Combines the Volterra functional-analytic theory (`VolterraOperator.lean`, `VolterraCalculus.lean`),
the Banach-space Newton–Kantorovich quadratic convergence argument (`Convergence.lean`), and the
Bratu equation formulation (`BratuEquation.lean`) into end-to-end theorems for nonlinear Volterra
integral equations on $C([0, T], \mathbb{R})$, successive-iterate difference bounds, and an
explicit intended-domain witness on the Bratu problem $u'' + 2 e^u = 0$ on $[0, 1]$.

## Main declarations

* **Automatic regularity and global/compact-ball bounds**:
  `Papers.arxiv_2510_27302.locallyLipschitz_of_hasDerivAt_continuousOn`,
  `Papers.arxiv_2510_27302.eq_of_volterraResidual_eq_zero_of_hasDerivAt`,
  `Papers.arxiv_2510_27302.isInvertible_fderiv_volterraResidual`,
  `Papers.arxiv_2510_27302.norm_inverse_fderiv_volterraResidual_le_of_closedBall`,
  `Papers.arxiv_2510_27302.exists_norm_inverse_fderiv_volterraResidual_le_on_closedBall`.
* **End-to-end Theorem 3.1 for nonlinear Volterra equations**:
  `Papers.arxiv_2510_27302.volterra_newtonIter_quadratic_convergence_of_sSup`,
  `Papers.arxiv_2510_27302.volterra_newtonIter_quadratic_convergence_of_kernel_bounds`.
* **Successive-iterate difference decay**:
  `Papers.arxiv_2510_27302.norm_newtonIter_succ_sub_le`,
  `Papers.arxiv_2510_27302.norm_newtonIter_succ_sub_le_pow`,
  `Papers.arxiv_2510_27302.norm_newtonIter_succ_sub_le_of_mul_le_one`,
  `Papers.arxiv_2510_27302.tendsto_norm_newtonIter_succ_sub`,
  `Papers.arxiv_2510_27302.eventually_norm_newtonIter_succ_sub_lt`.
* **Intended-domain Bratu equation convergence witness**:
  `Papers.arxiv_2510_27302.bratuExactContinuousMap`,
  `Papers.arxiv_2510_27302.bratuKernelDeriv`,
  `Papers.arxiv_2510_27302.continuousOn_bratuKernel`,
  `Papers.arxiv_2510_27302.continuousOn_bratuKernelDeriv`,
  `Papers.arxiv_2510_27302.hasDerivAt_bratuKernel`,
  `Papers.arxiv_2510_27302.volterraResidual_bratuExactContinuousMap`,
  `Papers.arxiv_2510_27302.bratuInitContinuousMap`,
  `Papers.arxiv_2510_27302.bratu_volterra_newtonKantorovich_convergence`.

## Source correspondence

* Equation `\eqref{eq:volterra}` and Section `\label{sec:theory}` (Theorem 3.1, `template.tex`,
  lines 139–143 and 196–265):
  `volterra_newtonIter_quadratic_convergence_of_sSup`,
  `volterra_newtonIter_quadratic_convergence_of_kernel_bounds`,
  `eq_of_volterraResidual_eq_zero_of_hasDerivAt`.
* Stopping criterion and Figure `\label{fig:convergence_errors}` (`template.tex`, lines 158,
  307–309, 326–334):
  `norm_newtonIter_succ_sub_le`, `norm_newtonIter_succ_sub_le_pow`,
  `tendsto_norm_newtonIter_succ_sub`, `eventually_norm_newtonIter_succ_sub_lt`.
* Section 5 (`template.tex`, lines 324–352, Application: The Bratu Equation):
  `bratuExactContinuousMap`, `bratuKernelDeriv`, `volterraResidual_bratuExactContinuousMap`,
  `bratuInitContinuousMap`, `bratu_volterra_newtonKantorovich_convergence`.

## Formalization Notes

* In Theorem 3.1 (`template.tex:196–214`, `arXiv:2510.27302v1`),
  invertibility and Lipschitz continuity of $F'$ are assumed only in a neighborhood $U$ of the
  exact solution $u^\ast$, whereas the initial contraction inequality
  $L M \|u_0 - u^\ast\|_\infty < 1$ does not require $u_0 \in U$. Step 3 of the proof
  (`template.tex:245`) applies the neighborhood Lipschitz constant along the segment
  $[u^\ast, u_n]$. When $L$ is small on $U$, $L M \|u_0 - u^\ast\|_\infty < 1$ can hold with
  $u_0 \notin U$ while the quadratic bound fails, as demonstrated for a smooth Volterra equation of
  the form `\eqref{eq:volterra}` by
  `exists_volterra_counterexample_without_init_mem_neighborhood` in
  `Papers/arxiv_2510_27302/NeighborhoodCounterexample.lean`. The end-to-end convergence theorems
  here include the explicit containment hypothesis `u₀ ∈ Metric.closedBall uStar r`.
-/

public section

namespace TauCeti
export PaperLib.Optimization (newtonIter)
end TauCeti

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. End-to-End Convergence for Nonlinear Volterra Integral Equations -/

section VolterraEndToEnd

/-- Continuous partial derivative `K_u` on `[0, T] × [0, T] × ℝ` implies Lipschitz continuity of
`K(t, s, ·)` uniformly in `t, s ∈ [0, T]` on `[-R, R]` for every `T, R : ℝ` (with a nonnegative
Lipschitz constant `L_R`). -/
theorem locallyLipschitz_of_hasDerivAt_continuousOn {T : ℝ}
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w) :
    ∀ R : ℝ, ∃ L_R : ℝ, 0 ≤ L_R ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ w₁ ∈ Set.Icc (-R) R, ∀ w₂ ∈ Set.Icc (-R) R,
          |K t s w₁ - K t s w₂| ≤ L_R * |w₁ - w₂| := by
  intro R
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (0 : ℝ) T ×ˢ (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-R) R)
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbox_sub : box ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
    fun p hp ↦ ⟨hp.1, hp.2.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := hbox_compact.exists_bound_of_continuousOn (hKu.mono hbox_sub)
  refine ⟨max M 0, le_max_right M 0, fun t ht s hs w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hdiff : ∀ w ∈ Set.Icc (-R) R,
      HasDerivWithinAt (K t s) (K_u t s w) (Set.Icc (-R) R) w := fun w _ ↦
    (hderiv t ht s hs w).hasDerivWithinAt
  have hbound : ∀ w ∈ Set.Icc (-R) R, ‖K_u t s w‖ ≤ max M 0 := fun w hw ↦
    (hM (t, (s, w)) ⟨ht, hs, hw⟩).trans (le_max_left M 0)
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound hw₂ hw₁
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Global uniqueness of Volterra solutions under continuous partial derivative `K_u`**:
any two continuous solutions of `volterraResidual hT b K hK u = 0` on `[0, T]` coincide, deriving
local Lipschitz continuity automatically from `hKu` and `hderiv`. -/
theorem eq_of_volterraResidual_eq_zero_of_hasDerivAt {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    {u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu₁ : volterraResidual hT b K hK u₁ = 0)
    (hu₂ : volterraResidual hT b K hK u₂ = 0) :
    u₁ = u₂ := by
  refine eq_of_volterraResidual_eq_zero_of_locallyLipschitz hT b K hK (fun R _ ↦ ?_) hu₁ hu₂
  obtain ⟨L_R, _, hL_R⟩ := locallyLipschitz_of_hasDerivAt_continuousOn K K_u hKu hderiv R
  exact ⟨L_R, hL_R⟩

/-- Global invertibility of the Fréchet derivative `fderiv ℝ (volterraResidual hT b K hK) u` for
every `u : C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem isInvertible_fderiv_volterraResidual {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (fderiv ℝ (volterraResidual hT b K hK) u).IsInvertible := by
  rw [fderiv_volterraResidual hT b K K_u hK hKu hderiv u]
  exact isInvertible_volterraLinearDerivCLM hT K_u hKu u

/-- Explicit Grönwall–Neumann bound on `‖(fderiv ℝ (volterraResidual hT b K hK) u).inverse‖` over
`Metric.closedBall uStar r` when `|K_u t s w| ≤ B` for `|w - uStar s| ≤ r`. -/
theorem norm_inverse_fderiv_volterraResidual_le_of_closedBall {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    (uStar : C(Set.Icc (0 : ℝ) T, ℝ)) {r B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T), ∀ w : ℝ,
      |w - uStar ⟨s, hs⟩| ≤ r → |K_u t s w| ≤ B)
    {u : C(Set.Icc (0 : ℝ) T, ℝ)} (hu : u ∈ Metric.closedBall uStar r) :
    (fderiv ℝ (volterraResidual hT b K hK) u).IsInvertible ∧
      ‖(fderiv ℝ (volterraResidual hT b K hK) u).inverse‖ ≤ Real.exp (B * T) := by
  refine ⟨isInvertible_fderiv_volterraResidual hT b K K_u hK hKu hderiv u, ?_⟩
  rw [fderiv_volterraResidual hT b K K_u hK hKu hderiv u]
  refine norm_inverse_volterraLinearDerivCLM_le hT K_u hKu u fun t ht s hs ↦ ?_
  have hw : |u ⟨s, hs⟩ - uStar ⟨s, hs⟩| ≤ r := by
    have hdist := (ContinuousMap.dist_apply_le_dist (f := u) (g := uStar) ⟨s, hs⟩).trans
      (Metric.mem_closedBall.mp hu)
    simpa only [Real.dist_eq] using hdist
  exact hB t ht s hs (u ⟨s, hs⟩) hw

/-- Automatic compact-ball bound on `‖(fderiv ℝ (volterraResidual hT b K hK) u).inverse‖`: for
every `uStar : C(Set.Icc (0 : ℝ) T, ℝ)` and `r : ℝ`, there exists `B ≥ 0` such that
`‖(fderiv ℝ (volterraResidual hT b K hK) u).inverse‖ ≤ Real.exp (B * T)` for all
`u ∈ Metric.closedBall uStar r`. -/
theorem exists_norm_inverse_fderiv_volterraResidual_le_on_closedBall {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    (uStar : C(Set.Icc (0 : ℝ) T, ℝ)) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Metric.closedBall uStar r,
      (fderiv ℝ (volterraResidual hT b K hK) u).IsInvertible ∧
      ‖(fderiv ℝ (volterraResidual hT b K hK) u).inverse‖ ≤ Real.exp (B * T) := by
  set R : ℝ := ‖uStar‖ + r
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (0 : ℝ) T ×ˢ (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-R) R)
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbox_sub : box ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
    fun p hp ↦ ⟨hp.1, hp.2.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := hbox_compact.exists_bound_of_continuousOn (hKu.mono hbox_sub)
  refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
  refine norm_inverse_fderiv_volterraResidual_le_of_closedBall hT b K K_u hK hKu hderiv uStar
    (fun t ht s hs w hw ↦ ?_) hu
  have huStar_s : |uStar ⟨s, hs⟩| ≤ ‖uStar‖ := by
    simpa only [Real.norm_eq_abs] using uStar.norm_coe_le_norm ⟨s, hs⟩
  have hw_abs : |w| ≤ R := by
    calc |w| = |(w - uStar ⟨s, hs⟩) + uStar ⟨s, hs⟩| := by ring_nf
      _ ≤ |w - uStar ⟨s, hs⟩| + |uStar ⟨s, hs⟩| := abs_add_le _ _
      _ ≤ r + ‖uStar‖ := add_le_add hw huStar_s
      _ = R := by ring
  have hpt := hM (t, (s, w)) ⟨ht, hs, abs_le.mp hw_abs⟩
  rw [Real.norm_eq_abs] at hpt
  exact hpt.trans (le_max_left M 0)

/-- **End-to-end Newton–Kantorovich quadratic convergence for nonlinear Volterra equations
(iterate-supremum form)**: given a continuous kernel `K` with continuous partial derivative `K_u`,
an exact continuous solution `uStar` of `u(t) = b + ∫ s in 0..t, K t s (u s)`, `L`-Lipschitz
continuity of `fderiv ℝ (volterraResidual hT b K hK)` on `Metric.closedBall uStar r`,
`u₀ ∈ Metric.closedBall uStar r`, boundedness of the iterate inverse norms with supremum `M`, and
`L * M * ‖u₀ - uStar‖ < 1`, `uStar` is the globally unique continuous solution and the Newton
iterates converge quadratically to `uStar` in `C([0, T], ℝ)`. -/
theorem volterra_newtonIter_quadratic_convergence_of_sSup {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    {uStar u₀ : C(Set.Icc (0 : ℝ) T, ℝ)} {r L : ℝ}
    (hsol : ∀ t : Set.Icc (0 : ℝ) T,
      uStar t = b + ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (uStar (Set.projIcc 0 T hT s)))
    (hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ (volterraResidual hT b K hK) u₁ - fderiv ℝ (volterraResidual hT b K hK) u₂‖ ≤
        L * ‖u₁ - u₂‖)
    (hL : 0 ≤ L) (hu₀ : u₀ ∈ Metric.closedBall uStar r)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ (volterraResidual hT b K hK)
        (TauCeti.newtonIter (volterraResidual hT b K hK) u₀ n)).inverse‖))
    (hinit : L * sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ (volterraResidual hT b K hK)
          (TauCeti.newtonIter (volterraResidual hT b K hK) u₀ n)).inverse‖) *
        ‖u₀ - uStar‖ < 1) :
    (∀ u : C(Set.Icc (0 : ℝ) T, ℝ),
      (∀ t : Set.Icc (0 : ℝ) T,
        u t = b + ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s))) ↔
          u = uStar) ∧
      IsNewtonQuadraticConvergenceAt (volterraResidual hT b K hK) uStar u₀ r L
        (sSup (Set.range fun n : ℕ ↦
          ‖(fderiv ℝ (volterraResidual hT b K hK)
            (TauCeti.newtonIter (volterraResidual hT b K hK) u₀ n)).inverse‖)) := by
  have hroot : volterraResidual hT b K hK uStar = 0 :=
    (volterraResidual_eq_zero_iff hT b K hK uStar).mpr hsol
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [← volterraResidual_eq_zero_iff hT b K hK u]
    exact ⟨fun hu ↦ eq_of_volterraResidual_eq_zero_of_hasDerivAt hT b K K_u hK hKu hderiv hu hroot,
      fun heq ↦ heq ▸ hroot⟩
  · exact continuousMap_newtonIter_quadratic_convergence_of_sSup hroot
      (fun u _ ↦ differentiable_volterraResidual hT b K K_u hK hKu hderiv u)
      (fun u _ ↦ isInvertible_fderiv_volterraResidual hT b K K_u hK hKu hderiv u)
      hLip hL hu₀ hbdd hinit

/-- **End-to-end Newton–Kantorovich quadratic convergence for nonlinear Volterra equations from
pointwise kernel derivative bounds**: if `|K_u t s w| ≤ B` and `K_u(t, s, ·)` is `L_K`-Lipschitz
on `|w - uStar s| ≤ r`, `u₀ ∈ Metric.closedBall uStar r`, and
`(T * L_K) * Real.exp (B * T) * ‖u₀ - uStar‖ < 1`, then the iterate inverse norms are bounded
above by `Real.exp (B * T)`, `uStar` is globally unique, and `IsNewtonQuadraticConvergenceAt`
holds with both `M = Real.exp (B * T)` and the exact iterate supremum `M = sSup_n ‖[F'(u_n)]⁻¹‖`. -/
theorem volterra_newtonIter_quadratic_convergence_of_kernel_bounds {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    {uStar u₀ : C(Set.Icc (0 : ℝ) T, ℝ)} {r B L_K : ℝ}
    (hsol : ∀ t : Set.Icc (0 : ℝ) T,
      uStar t = b + ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (uStar (Set.projIcc 0 T hT s)))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T), ∀ w : ℝ,
      |w - uStar ⟨s, hs⟩| ≤ r → |K_u t s w| ≤ B)
    (hLK_lip : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      ∀ w₁ w₂ : ℝ, |w₁ - uStar ⟨s, hs⟩| ≤ r → |w₂ - uStar ⟨s, hs⟩| ≤ r →
        |K_u t s w₁ - K_u t s w₂| ≤ L_K * |w₁ - w₂|)
    (hLK : 0 ≤ L_K) (hu₀ : u₀ ∈ Metric.closedBall uStar r)
    (hinit : (T * L_K) * Real.exp (B * T) * ‖u₀ - uStar‖ < 1) :
    (∀ u : C(Set.Icc (0 : ℝ) T, ℝ),
      (∀ t : Set.Icc (0 : ℝ) T,
        u t = b + ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s))) ↔
          u = uStar) ∧
      BddAbove (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ (volterraResidual hT b K hK)
          (TauCeti.newtonIter (volterraResidual hT b K hK) u₀ n)).inverse‖) ∧
      sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ (volterraResidual hT b K hK)
          (TauCeti.newtonIter (volterraResidual hT b K hK) u₀ n)).inverse‖) ≤
        Real.exp (B * T) ∧
      IsNewtonQuadraticConvergenceAt (volterraResidual hT b K hK) uStar u₀ r (T * L_K)
        (Real.exp (B * T)) ∧
      IsNewtonQuadraticConvergenceAt (volterraResidual hT b K hK) uStar u₀ r (T * L_K)
        (sSup (Set.range fun n : ℕ ↦
          ‖(fderiv ℝ (volterraResidual hT b K hK)
            (TauCeti.newtonIter (volterraResidual hT b K hK) u₀ n)).inverse‖)) := by
  let F := volterraResidual hT b K hK
  have hroot : F uStar = 0 := (volterraResidual_eq_zero_iff hT b K hK uStar).mpr hsol
  have hM : ∀ u ∈ Metric.closedBall uStar r, ‖(fderiv ℝ F u).inverse‖ ≤ Real.exp (B * T) :=
    fun u hu ↦ (norm_inverse_fderiv_volterraResidual_le_of_closedBall
      hT b K K_u hK hKu hderiv uStar hB hu).2
  have hLip : ∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ (T * L_K) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    rw [fderiv_volterraResidual hT b K K_u hK hKu hderiv u₁,
      fderiv_volterraResidual hT b K K_u hK hKu hderiv u₂]
    exact norm_volterraLinearDerivCLM_sub_le_of_closedBall hT K_u hKu hLK_lip hu₁ hu₂
  have hconv_exp : IsNewtonQuadraticConvergenceAt F uStar u₀ r (T * L_K) (Real.exp (B * T)) :=
    continuousMap_newtonIter_quadratic_convergence_of_ball_bound hroot
      (fun u _ ↦ differentiable_volterraResidual hT b K K_u hK hKu hderiv u)
      (fun u _ ↦ isInvertible_fderiv_volterraResidual hT b K K_u hK hKu hderiv u)
      hM hLip (mul_nonneg hT hLK) hu₀ hinit
  obtain ⟨hmem, -, -, -, -⟩ :=
    (isNewtonQuadraticConvergenceAt_def F uStar u₀ r (T * L_K) (Real.exp (B * T))).mp hconv_exp
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) :=
    ⟨Real.exp (B * T), by rintro _ ⟨n, rfl⟩; exact hM _ (hmem n)⟩
  have hsSup_le : sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) ≤ Real.exp (B * T) :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hM _ (hmem n))
  have hinit_sup : (T * L_K) * sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsSup_le (mul_nonneg hT hLK)) (norm_nonneg _)) hinit
  obtain ⟨huniq, hconv_sup⟩ :=
    volterra_newtonIter_quadratic_convergence_of_sSup hT b K K_u hK hKu hderiv hsol hLip
      (mul_nonneg hT hLK) hu₀ hbdd hinit_sup
  exact ⟨huniq, hbdd, hsSup_le, hconv_exp, hconv_sup⟩

end VolterraEndToEnd

/-! ### 2. Successive-Iterate Difference Decay and Stopping Criterion -/

section SuccessiveDifferences

/-- **One-step bound on successive Newton iterate differences**: under
`IsNewtonQuadraticConvergenceAt F uStar u₀ r L M`,
`‖u_{n+1} - u_n‖ ≤ (1 + (1/2) * L * M * ‖u_n - uStar‖) * ‖u_n - uStar‖`. -/
theorem norm_newtonIter_succ_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {uStar u₀ : E} {r L M : ℝ}
    (hconv : IsNewtonQuadraticConvergenceAt F uStar u₀ r L M) (n : ℕ) :
    ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖ ≤
      (1 + (1 / 2) * L * M * ‖TauCeti.newtonIter F u₀ n - uStar‖) *
        ‖TauCeti.newtonIter F u₀ n - uStar‖ := by
  obtain ⟨_, _, hstep, _, _⟩ := (isNewtonQuadraticConvergenceAt_def F uStar u₀ r L M).mp hconv
  calc ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖
      = ‖(TauCeti.newtonIter F u₀ (n + 1) - uStar) - (TauCeti.newtonIter F u₀ n - uStar)‖ := by
        congr 1; abel
    _ ≤ ‖TauCeti.newtonIter F u₀ (n + 1) - uStar‖ + ‖TauCeti.newtonIter F u₀ n - uStar‖ :=
        norm_sub_le _ _
    _ ≤ (1 / 2) * L * M * ‖TauCeti.newtonIter F u₀ n - uStar‖ ^ 2 +
          ‖TauCeti.newtonIter F u₀ n - uStar‖ := add_le_add (hstep n) le_rfl
    _ = (1 + (1 / 2) * L * M * ‖TauCeti.newtonIter F u₀ n - uStar‖) *
          ‖TauCeti.newtonIter F u₀ n - uStar‖ := by ring

/-- **Explicit quadratic-rate bound on successive Newton iterate differences**: with
`C = (1/2) * L * M ≥ 0` and `q = C * ‖u₀ - uStar‖`,
`‖u_{n+1} - u_n‖ ≤ (1 + q ^ (2^n - 1) * q) * q ^ (2^n - 1) * ‖u₀ - uStar‖`. -/
theorem norm_newtonIter_succ_sub_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {uStar u₀ : E} {r L M : ℝ}
    (hconv : IsNewtonQuadraticConvergenceAt F uStar u₀ r L M)
    (hC : 0 ≤ (1 / 2) * L * M) (n : ℕ) :
    let C := (1 / 2) * L * M
    let q := C * ‖u₀ - uStar‖
    ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖ ≤
      (1 + q ^ (2 ^ n - 1) * q) * q ^ (2 ^ n - 1) * ‖u₀ - uStar‖ := by
  dsimp only
  set C := (1 / 2) * L * M
  set q := C * ‖u₀ - uStar‖
  obtain ⟨_, _, _, hquad, _⟩ := (isNewtonQuadraticConvergenceAt_def F uStar u₀ r L M).mp hconv
  have hqn : 0 ≤ q ^ (2 ^ n - 1) := pow_nonneg (mul_nonneg hC (norm_nonneg _)) _
  have hfactor : 0 ≤ 1 + q ^ (2 ^ n - 1) * q :=
    add_nonneg zero_le_one (mul_nonneg hqn (mul_nonneg hC (norm_nonneg _)))
  have hCe : C * ‖TauCeti.newtonIter F u₀ n - uStar‖ ≤ q ^ (2 ^ n - 1) * q := by
    calc C * ‖TauCeti.newtonIter F u₀ n - uStar‖
        ≤ C * (q ^ (2 ^ n - 1) * ‖u₀ - uStar‖) :=
          mul_le_mul_of_nonneg_left (hquad n) hC
      _ = q ^ (2 ^ n - 1) * q := by dsimp [q]; ring
  calc ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖
      ≤ (1 + C * ‖TauCeti.newtonIter F u₀ n - uStar‖) *
          ‖TauCeti.newtonIter F u₀ n - uStar‖ := norm_newtonIter_succ_sub_le hconv n
    _ ≤ (1 + q ^ (2 ^ n - 1) * q) * (q ^ (2 ^ n - 1) * ‖u₀ - uStar‖) :=
        mul_le_mul (add_le_add le_rfl hCe) (hquad n) (norm_nonneg _) hfactor
    _ = (1 + q ^ (2 ^ n - 1) * q) * q ^ (2 ^ n - 1) * ‖u₀ - uStar‖ := by ring

/-- **Simplified successive-difference decay under `q ≤ 1`**: when `0 ≤ C` and
`C * ‖u₀ - uStar‖ ≤ 1`,
`‖u_{n+1} - u_n‖ ≤ (1 + C * ‖u₀ - uStar‖) * (C * ‖u₀ - uStar‖) ^ (2^n - 1) * ‖u₀ - uStar‖`. -/
theorem norm_newtonIter_succ_sub_le_of_mul_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {uStar u₀ : E} {r L M : ℝ}
    (hconv : IsNewtonQuadraticConvergenceAt F uStar u₀ r L M)
    (hC : 0 ≤ (1 / 2) * L * M) (hq : (1 / 2) * L * M * ‖u₀ - uStar‖ ≤ 1) (n : ℕ) :
    let C := (1 / 2) * L * M
    ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖ ≤
      (1 + C * ‖u₀ - uStar‖) * (C * ‖u₀ - uStar‖) ^ (2 ^ n - 1) * ‖u₀ - uStar‖ := by
  dsimp only
  set C := (1 / 2) * L * M
  set q := C * ‖u₀ - uStar‖
  have hq0 : 0 ≤ q := mul_nonneg hC (norm_nonneg _)
  have hqn_le : q ^ (2 ^ n - 1) ≤ 1 := pow_le_one₀ hq0 hq
  have hmul_le : q ^ (2 ^ n - 1) * q ≤ q := mul_le_of_le_one_left hq0 hqn_le
  have hbase := norm_newtonIter_succ_sub_le_pow hconv hC n
  dsimp only at hbase
  refine hbase.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hmul_le) (pow_nonneg hq0 _)) (norm_nonneg _)

/-- **Convergence of successive-iterate differences**: under `IsNewtonQuadraticConvergenceAt`,
`‖u_{n+1} - u_n‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_newtonIter_succ_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {uStar u₀ : E} {r L M : ℝ}
    (hconv : IsNewtonQuadraticConvergenceAt F uStar u₀ r L M) :
    Tendsto (fun n : ℕ ↦ ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖)
      atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, htend⟩ := (isNewtonQuadraticConvergenceAt_def F uStar u₀ r L M).mp hconv
  have htend_succ : Tendsto (fun n : ℕ ↦ TauCeti.newtonIter F u₀ (n + 1)) atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hsub : Tendsto (fun n : ℕ ↦ TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n)
      atTop (𝓝 (uStar - uStar)) := htend_succ.sub htend
  rw [sub_self] at hsub
  simpa only [norm_zero] using hsub.norm

/-- **Finite-step stopping guarantee**: for every tolerance `tol > 0`, the successive-difference
norm `‖u_{n+1} - u_n‖` drops strictly below `tol` for all sufficiently large `n`. -/
theorem eventually_norm_newtonIter_succ_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {uStar u₀ : E} {r L M : ℝ}
    (hconv : IsNewtonQuadraticConvergenceAt F uStar u₀ r L M) {tol : ℝ} (htol : 0 < tol) :
    ∃ N : ℕ, ∀ n ≥ N, ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖ < tol :=
  (Filter.eventually_atTop.mp
    ((tendsto_order.1 (tendsto_norm_newtonIter_succ_sub hconv)).2 tol htol))

end SuccessiveDifferences

/-! ### 3. Intended-Domain Joint Non-Vacuity on the Bratu Equation -/

section BratuApplication

/-- Continuous map on `Set.Icc (0 : ℝ) 1` wrapping the non-constant Bratu exact solution
`bratuExactWitness x = -2 * Real.log (Real.cosh x)` for `lam = 2`. -/
noncomputable def bratuExactContinuousMap : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := bratuExactWitness (x : ℝ)
  continuous_toFun := by
    have hcont : Continuous bratuExactWitness :=
      continuous_iff_continuousAt.mpr fun x ↦ (bratuExactWitness_hasDerivAt x).1.continuousAt
    exact hcont.comp continuous_subtype_val

/-- Definitional expansion of `bratuExactContinuousMap`. -/
theorem bratuExactContinuousMap_def :
    (bratuExactContinuousMap : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ bratuExactWitness (x : ℝ) := by rfl

/-- Pointwise evaluation of `bratuExactContinuousMap`. -/
@[simp, grind =]
theorem bratuExactContinuousMap_apply (x : Set.Icc (0 : ℝ) 1) :
    bratuExactContinuousMap x = bratuExactWitness (x : ℝ) := by rfl

/-- `bratuExactContinuousMap` is non-constant on `[0, 1]`. -/
theorem bratuExactContinuousMap_nonconstant :
    bratuExactContinuousMap ⟨1, right_mem_Icc.mpr zero_le_one⟩ ≠
      bratuExactContinuousMap ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  simpa [bratuExactContinuousMap_apply] using bratuExactWitness_nonconstant

/-- Partial derivative with respect to `w` of the Bratu Volterra kernel:
`bratuKernelDeriv lam x s w = -lam * (x - s) * Real.exp w`. -/
noncomputable def bratuKernelDeriv (lam x s w : ℝ) : ℝ :=
  -lam * (x - s) * Real.exp w

/-- Definitional expansion of `bratuKernelDeriv`. -/
theorem bratuKernelDeriv_def (lam x s w : ℝ) :
    bratuKernelDeriv lam x s w = -lam * (x - s) * Real.exp w := by rfl

/-- Continuity of `bratuKernel lam` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_bratuKernel (lam T : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ bratuKernel lam p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ bratuKernel lam p.1 p.2.1 p.2.2) := by
    have hsub : Continuous (fun p : ℝ × ℝ × ℝ ↦ -lam * (p.1 - p.2.1) * Real.exp p.2.2) :=
      (continuous_const.mul (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
        (Real.continuous_exp.comp (continuous_snd.comp continuous_snd))
    simpa only [bratuKernel_def] using hsub
  exact hcont.continuousOn

/-- Continuity of `bratuKernelDeriv lam` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_bratuKernelDeriv (lam T : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ bratuKernelDeriv lam p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ bratuKernelDeriv lam p.1 p.2.1 p.2.2) := by
    have hsub : Continuous (fun p : ℝ × ℝ × ℝ ↦ -lam * (p.1 - p.2.1) * Real.exp p.2.2) :=
      (continuous_const.mul (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
        (Real.continuous_exp.comp (continuous_snd.comp continuous_snd))
    simpa only [bratuKernelDeriv_def] using hsub
  exact hcont.continuousOn

/-- Exact partial derivative `HasDerivAt (bratuKernel lam x s) (bratuKernelDeriv lam x s w) w`. -/
theorem hasDerivAt_bratuKernel (lam x s w : ℝ) :
    HasDerivAt (bratuKernel lam x s) (bratuKernelDeriv lam x s w) w := by
  have hfun : bratuKernel lam x s = fun y ↦ -lam * (x - s) * Real.exp y :=
    funext (bratuKernel_def lam x s)
  rw [hfun, bratuKernelDeriv_def]
  exact (Real.hasDerivAt_exp w).const_mul (-lam * (x - s))

/-- `bratuExactContinuousMap` is an exact zero of
`volterraResidual zero_le_one 0 (bratuKernel 2)`. -/
theorem volterraResidual_bratuExactContinuousMap
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ bratuKernel 2 p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    volterraResidual zero_le_one 0 (bratuKernel 2) hK bratuExactContinuousMap = 0 := by
  rw [volterraResidual_eq_zero_iff]
  intro t
  have hvol := (isBratuVolterraSolutionOn_zero_slope_iff.mp
    (bratuExactWitness_volterra zero_lt_one)).2 t.1 t.2
  have hcongr :
      (∫ s in (0 : ℝ)..(t : ℝ), bratuKernel 2 (t : ℝ) s
        (bratuExactContinuousMap (Set.projIcc 0 1 zero_le_one s))) =
        ∫ s in (0 : ℝ)..(t : ℝ), bratuKernel 2 (t : ℝ) s (bratuExactWitness s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [Set.projIcc_of_mem zero_le_one hs1, bratuExactContinuousMap_apply]
  rw [hcongr, zero_add]
  rw [zero_add] at hvol
  simpa only [bratuExactContinuousMap_apply] using hvol

private lemma bratuExactWitness_nonpos (x : ℝ) : bratuExactWitness x ≤ 0 := by
  have hcosh1 : 1 ≤ Real.cosh x := by
    have hsq := Real.cosh_sq_sub_sinh_sq x
    have hpos := Real.cosh_pos x
    nlinarith [sq_nonneg (Real.sinh x)]
  have hlog : 0 ≤ Real.log (Real.cosh x) := Real.log_nonneg hcosh1
  rw [bratuExactWitness_def]
  linarith

private lemma exp_one_tenth_lt_two : Real.exp (1 / 10 : ℝ) < 2 := by
  have hpow : (Real.exp (1 / 10 : ℝ)) ^ 10 < (2 : ℝ) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_three.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow

private lemma exp_four_lt_81 : Real.exp (4 : ℝ) < 81 := by
  have h1 : Real.exp (4 : ℝ) = (Real.exp (1 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h1]
  have hlt : (Real.exp (1 : ℝ)) ^ 4 < (3 : ℝ) ^ 4 := by
    gcongr
    exact Real.exp_one_lt_three
  linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]

/-- Concrete distinct initial approximation `u₀ = bratuExactContinuousMap + 1 / 1000` on `[0, 1]`
for the Bratu Volterra Newton–Kantorovich convergence witness. -/
noncomputable def bratuInitContinuousMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  bratuExactContinuousMap + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 1000)

/-- Definitional expansion of `bratuInitContinuousMap`. -/
theorem bratuInitContinuousMap_def :
    bratuInitContinuousMap =
      bratuExactContinuousMap + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 1000) := by rfl

@[simp, grind =]
theorem bratuInitContinuousMap_apply (x : Set.Icc (0 : ℝ) 1) :
    bratuInitContinuousMap x = bratuExactContinuousMap x + 1 / 1000 := by rfl

private lemma bratuInitContinuousMap_sub_norm :
    ‖bratuInitContinuousMap - bratuExactContinuousMap‖ = 1 / 1000 := by
  have hdiff : bratuInitContinuousMap - bratuExactContinuousMap =
      ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 1000) := by
    ext x
    simp [bratuInitContinuousMap_apply]
  rw [hdiff]
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (by norm_num)).2 fun _ ↦ by norm_num
  · have hpt := (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 1000 : ℝ)).norm_coe_le_norm
      ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simpa only [ContinuousMap.const_apply, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)] using hpt

/-- **Intended-domain joint non-vacuity and Bratu Newton–Kantorovich convergence**:
for the Bratu equation $u'' + 2 e^u = 0$ on $[0, 1]$ (`lam = 2 > 0`), the non-constant exact
solution `bratuExactContinuousMap`, and the distinct initial approximation
`u₀ = bratuInitContinuousMap` (`‖u₀ - uStar‖ = 1 / 1000`), every hypothesis of
`volterra_newtonIter_quadratic_convergence_of_sSup` holds simultaneously on
`Metric.closedBall bratuExactContinuousMap (1 / 10)` with Lipschitz constant `L = 4`, yielding
global solution uniqueness, full quadratic convergence `IsNewtonQuadraticConvergenceAt`, and
`‖u_{n+1} - u_n‖ → 0`. -/
theorem bratu_volterra_newtonKantorovich_convergence :
    let F := volterraResidual zero_le_one 0 (bratuKernel 2) (continuousOn_bratuKernel 2 1)
    let uStar := bratuExactContinuousMap
    let u₀ := bratuInitContinuousMap
    let r : ℝ := 1 / 10
    let L : ℝ := 4
    let M : ℝ := sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖)
    u₀ ≠ uStar ∧
    0 < ‖u₀ - uStar‖ ∧
    uStar ⟨1, right_mem_Icc.mpr zero_le_one⟩ ≠ uStar ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∧
    IsBratuODESolutionOn 1 2 0 0 bratuExactWitness ∧
    F uStar = 0 ∧
    (∀ u₁ ∈ Metric.closedBall uStar r, ∀ u₂ ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ L * ‖u₁ - u₂‖) ∧
    u₀ ∈ Metric.closedBall uStar r ∧
    BddAbove (Set.range fun n : ℕ ↦ ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) ∧
    L * M * ‖u₀ - uStar‖ < 1 ∧
    (∀ u : C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ t : Set.Icc (0 : ℝ) 1,
        u t = 0 + ∫ s in (0 : ℝ)..(t : ℝ),
          bratuKernel 2 (t : ℝ) s (u (Set.projIcc 0 1 zero_le_one s))) ↔ u = uStar) ∧
    IsNewtonQuadraticConvergenceAt F uStar u₀ r L M ∧
    Tendsto (fun n : ℕ ↦ ‖TauCeti.newtonIter F u₀ (n + 1) - TauCeti.newtonIter F u₀ n‖)
      atTop (𝓝 0) := by
  dsimp only
  set F := volterraResidual zero_le_one 0 (bratuKernel 2) (continuousOn_bratuKernel 2 1)
  set uStar := bratuExactContinuousMap
  set u₀ := bratuInitContinuousMap
  have hnorm_diff : ‖u₀ - uStar‖ = 1 / 1000 := bratuInitContinuousMap_sub_norm
  have hnorm_pos : 0 < ‖u₀ - uStar‖ := by rw [hnorm_diff]; norm_num
  have hne : u₀ ≠ uStar := sub_ne_zero.mp (norm_pos_iff.mp hnorm_pos)
  have hu₀_mem : u₀ ∈ Metric.closedBall uStar (1 / 10) := by
    rw [mem_closedBall_iff_norm, hnorm_diff]
    norm_num
  have hres : F uStar = 0 :=
    volterraResidual_bratuExactContinuousMap (continuousOn_bratuKernel 2 1)
  have hsol : ∀ t : Set.Icc (0 : ℝ) 1,
      uStar t = 0 + ∫ s in (0 : ℝ)..(t : ℝ),
        bratuKernel 2 (t : ℝ) s (uStar (Set.projIcc 0 1 zero_le_one s)) :=
    (volterraResidual_eq_zero_iff zero_le_one 0 (bratuKernel 2)
      (continuousOn_bratuKernel 2 1) uStar).mp hres
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), ∀ w : ℝ,
      |w - uStar ⟨s, hs⟩| ≤ 1 / 10 → |bratuKernelDeriv 2 t s w| ≤ 4 := by
    intro t ht s hs w hw
    have hu_le : uStar ⟨s, hs⟩ ≤ 0 := by
      rw [bratuExactContinuousMap_apply]
      exact bratuExactWitness_nonpos s
    have hw_le : w ≤ 1 / 10 := by
      linarith [(abs_le.mp hw).2]
    have hexp_le : Real.exp w ≤ 2 :=
      (Real.exp_le_exp.mpr hw_le).trans exp_one_tenth_lt_two.le
    have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    rw [bratuKernelDeriv_def, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two,
      abs_of_pos (Real.exp_pos w)]
    calc 2 * |t - s| * Real.exp w
        ≤ 2 * 1 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hts zero_le_two)
          hexp_le (Real.exp_pos w).le (by norm_num)
      _ = 4 := by norm_num
  have hLK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      ∀ w₁ w₂ : ℝ, |w₁ - uStar ⟨s, hs⟩| ≤ 1 / 10 → |w₂ - uStar ⟨s, hs⟩| ≤ 1 / 10 →
        |bratuKernelDeriv 2 t s w₁ - bratuKernelDeriv 2 t s w₂| ≤ 4 * |w₁ - w₂| := by
    intro t ht s hs w₁ w₂ hw₁ hw₂
    have hu_le : uStar ⟨s, hs⟩ ≤ 0 := by
      rw [bratuExactContinuousMap_apply]
      exact bratuExactWitness_nonpos s
    let a : ℝ := uStar ⟨s, hs⟩ - 1 / 10
    let b : ℝ := uStar ⟨s, hs⟩ + 1 / 10
    have hw₁_mem : w₁ ∈ Set.Icc a b := by
      have h := abs_le.mp hw₁
      dsimp only [a, b]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hw₂_mem : w₂ ∈ Set.Icc a b := by
      have h := abs_le.mp hw₂
      dsimp only [a, b]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hexp_lip : |Real.exp w₁ - Real.exp w₂| ≤ 2 * |w₁ - w₂| := by
      have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp) (C := 2)
        (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt)
        (fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
          have hy_b : y ≤ b := hy.2
          dsimp only [b] at hy_b
          have hy_le : y ≤ 1 / 10 := by linarith
          exact (Real.exp_le_exp.mpr hy_le).trans exp_one_tenth_lt_two.le)
        hw₂_mem hw₁_mem
      simpa only [Real.norm_eq_abs] using hmvt
    have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hdiff_eq : bratuKernelDeriv 2 t s w₁ - bratuKernelDeriv 2 t s w₂ =
        (-2 * (t - s)) * (Real.exp w₁ - Real.exp w₂) := by
      simp only [bratuKernelDeriv_def]
      ring
    rw [hdiff_eq, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]
    calc 2 * |t - s| * |Real.exp w₁ - Real.exp w₂|
        ≤ (2 * 1) * (2 * |w₁ - w₂|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hts zero_le_two) hexp_lip (abs_nonneg _)
            (by norm_num)
      _ = 4 * |w₁ - w₂| := by ring
  have hinit : ((1 : ℝ) * 4) * Real.exp (4 * 1) * ‖u₀ - uStar‖ < 1 := by
    rw [hnorm_diff, mul_one]
    have hexp := exp_four_lt_81
    linarith
  have hLip : ∀ u₁ ∈ Metric.closedBall uStar (1 / 10), ∀ u₂ ∈ Metric.closedBall uStar (1 / 10),
      ‖fderiv ℝ F u₁ - fderiv ℝ F u₂‖ ≤ 4 * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    rw [fderiv_volterraResidual zero_le_one 0 (bratuKernel 2) (bratuKernelDeriv 2)
        (continuousOn_bratuKernel 2 1) (continuousOn_bratuKernelDeriv 2 1)
        (fun t _ s _ w ↦ hasDerivAt_bratuKernel 2 t s w) u₁,
      fderiv_volterraResidual zero_le_one 0 (bratuKernel 2) (bratuKernelDeriv 2)
        (continuousOn_bratuKernel 2 1) (continuousOn_bratuKernelDeriv 2 1)
        (fun t _ s _ w ↦ hasDerivAt_bratuKernel 2 t s w) u₂]
    simpa only [one_mul] using
      norm_volterraLinearDerivCLM_sub_le_of_closedBall zero_le_one (bratuKernelDeriv 2)
        (continuousOn_bratuKernelDeriv 2 1) hLK hu₁ hu₂
  obtain ⟨huniq, hbdd, hsSup_le, _, hconv_sup⟩ :=
    volterra_newtonIter_quadratic_convergence_of_kernel_bounds zero_le_one 0
      (bratuKernel 2) (bratuKernelDeriv 2)
      (continuousOn_bratuKernel 2 1) (continuousOn_bratuKernelDeriv 2 1)
      (fun t _ s _ w ↦ hasDerivAt_bratuKernel 2 t s w)
      hsol hB hLK (by norm_num) hu₀_mem hinit
  simp only [one_mul] at hconv_sup
  have hinit_sup : 4 * sSup (Set.range fun n : ℕ ↦
      ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ < 1 := by
    have hmul : 4 * sSup (Set.range fun n : ℕ ↦
        ‖(fderiv ℝ F (TauCeti.newtonIter F u₀ n)).inverse‖) * ‖u₀ - uStar‖ ≤
        4 * Real.exp 4 * ‖u₀ - uStar‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hsSup_le) (by norm_num))
        (norm_nonneg _)
    exact hmul.trans_lt (by simpa only [one_mul, mul_one] using hinit)
  exact ⟨hne, hnorm_pos, bratuExactContinuousMap_nonconstant, bratuExactWitness_ode, hres,
    hLip, hu₀_mem, hbdd, hinit_sup, huniq, hconv_sup,
    tendsto_norm_newtonIter_succ_sub hconv_sup⟩

end BratuApplication

end Papers.arxiv_2510_27302
