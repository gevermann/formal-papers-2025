module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amelie Porfetye, Zhuyan Tang, Shaoshuai
   Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová, "New Fully Discrete Active Flux Methods
   with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction", arXiv:2512.16359,
   https://arxiv.org/abs/2512.16359v1, DOI: https://doi.org/10.1007/s10915-026-03446-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16359.EvolutionOperators

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Third-Order Consistency (`O(|Δt|³)`) of Semi-Discrete Evolution Operators

Formalization of the local truncation accuracy theorems across Sections 2–4 of
Porfetye, Tang, Chu, Helzel, and Lukáčová-Medvid'ová (`arXiv:2512.16359v1`). The corresponding
third-order consistency theorems for the fully discrete 8-point trapezoidal operators
($\widehat{\mathrm{EG2}}$, $\widehat{\mathrm{EG2}}_\delta$, $\widehat{\mathrm{EG2}}_{\delta,\nu}$)
are proved in `Papers.arxiv_2512_16359.HatOperatorAccuracy`:

1. **Exact $\mathrm{EG2}$ Operator (`\label{eq:eg2}`, Section 2)**:
   - `exists_eg2Step_sub_exact_le`: on any $C^3$ classical solution $(p, u, v)$ of the 2D acoustic
     equations, a single step of `eg2Step` agrees with the exact solution at
     time $t + \Delta t$ to third order $O(|\Delta t|^3)$ in all three components $(p, u, v)$.
2. **Quadrature-Modified $\mathrm{EG}^{\mathrm{quad}}$ Operator (Section 3)**:
   - `exists_egQuadStep_sub_exact_le`: replacing the first-harmonic angular integrals in
     $\mathrm{EG2}$ by the 4-point periodic trapezoidal rule (`egQuadStep`) preserves full
     third-order $O(|\Delta t|^3)$ accuracy.
3. **Stabilized Two-Circle Operators $\mathrm{EG2}_\delta$ and $\mathrm{EG2}_{\delta,\nu}$
   (Section 4)**:
   - `exists_eg2DeltaStep_sub_exact_le`: third-order accuracy $O(|\Delta t|^3)$ of
     $\mathrm{EG2}_\delta$ for every $\delta \in \mathbb{R}$.
   - `exists_eg2DeltaNuStep_sub_exact_le` and `exists_eg2DeltaNuOpt2Step_sub_exact_le`:
     third-order accuracy $O(|\Delta t|^3)$ of both Option 1 and Option 2 of
     $\mathrm{EG2}_{\delta,\nu}$ for all $\delta, \nu \in \mathbb{R}$.

## Main declarations

- `exists_eg2Step_sub_exact_le`
- `exists_egQuadStep_sub_exact_le`
- `exists_eg2DeltaStep_sub_exact_le`
- `exists_eg2DeltaNuStep_sub_exact_le`
- `exists_eg2DeltaNuOpt2Step_sub_exact_le`

## Source correspondence

- `Active_Flux.tex`:
  - Section 2 (`\label{eq:eg2}`, lines 312–328): `exists_eg2Step_sub_exact_le`.
  - Section 3 (`\label{sec:EGquadra}`, lines 589–623): `exists_egQuadStep_sub_exact_le`.
  - Section 4 (`\label{eq:eg2_delta}`, lines 671–709):
    `exists_eg2DeltaStep_sub_exact_le`, `exists_eg2DeltaNuStep_sub_exact_le`,
    `exists_eg2DeltaNuOpt2Step_sub_exact_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Quadrature Set
open scoped ContDiff Real

namespace Papers.arxiv_2512_16359

/-! ### 1. Second-Order Temporal Taylor Expansion via the Acoustic Wave Equation -/

section AcousticTaylor

private lemma second_time_deriv_relations {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t : ℝ) :
    let P : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ p z.1 z.2
    let U : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ u z.1 z.2
    let V : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ v z.1 z.2
    let ex : (ℝ × ℝ) × ℝ := ((1, 0), 0)
    let ey : (ℝ × ℝ) × ℝ := ((0, 1), 0)
    let et : (ℝ × ℝ) × ℝ := ((0, 0), 1)
    let z : (ℝ × ℝ) × ℝ := (q, t)
    (fderiv ℝ P z et = -c * (fderiv ℝ U z ex + fderiv ℝ V z ey)) ∧
    (fderiv ℝ U z et = -c * fderiv ℝ P z ex) ∧
    (fderiv ℝ V z et = -c * fderiv ℝ P z ey) ∧
    (fderiv ℝ (fderiv ℝ P) z et et =
      c ^ 2 * (fderiv ℝ (fderiv ℝ P) z ex ex + fderiv ℝ (fderiv ℝ P) z ey ey)) ∧
    (fderiv ℝ (fderiv ℝ U) z et et =
      c ^ 2 * (fderiv ℝ (fderiv ℝ U) z ex ex + fderiv ℝ (fderiv ℝ V) z ex ey)) ∧
    (fderiv ℝ (fderiv ℝ V) z et et =
      c ^ 2 * (fderiv ℝ (fderiv ℝ U) z ex ey + fderiv ℝ (fderiv ℝ V) z ey ey)) := by
  intro P U V ex ey et z
  have hdir : ∀ (F : (ℝ × ℝ) × ℝ → ℝ) (w dir : (ℝ × ℝ) × ℝ) (s₀ : ℝ),
      ContDiff ℝ 2 F → deriv (fun s : ℝ ↦ F (w + (s - s₀) • dir)) s₀ = fderiv ℝ F w dir :=
    fun F w dir s₀ hF ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ w + (s - s₀) • dir) ((1 : ℝ) • dir) s₀ :=
        (((hasDerivAt_id s₀).sub_const s₀).smul_const dir).const_add w
      rw [one_smul] at hline
      have hf : HasFDerivAt F (fderiv ℝ F w) (w + (s₀ - s₀) • dir) := by
        simpa using ((hF.contDiffAt (x := w)).differentiableAt (by decide)).hasFDerivAt
      exact (hf.comp_hasDerivAt s₀ hline).deriv
  have hP_x : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ P w ex = pdX p w.1 w.2 := fun w ↦ by
    have hcomp : (fun x : ℝ ↦ p (x, w.1.2) w.2) = fun x : ℝ ↦ P (w + (x - w.1.1) • ex) := by
      funext x; dsimp [P, ex]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdX_def, hcomp, hdir P w ex w.1.1 hp]
  have hP_y : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ P w ey = pdY p w.1 w.2 := fun w ↦ by
    have hcomp : (fun y : ℝ ↦ p (w.1.1, y) w.2) = fun y : ℝ ↦ P (w + (y - w.1.2) • ey) := by
      funext y; dsimp [P, ey]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdY_def, hcomp, hdir P w ey w.1.2 hp]
  have hP_t : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ P w et = pdT p w.1 w.2 := fun w ↦ by
    have hcomp : (fun τ : ℝ ↦ p w.1 τ) = fun τ : ℝ ↦ P (w + (τ - w.2) • et) := by
      funext τ; dsimp [P, et]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdT_def, hcomp, hdir P w et w.2 hp]
  have hU_x : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ U w ex = pdX u w.1 w.2 := fun w ↦ by
    have hcomp : (fun x : ℝ ↦ u (x, w.1.2) w.2) = fun x : ℝ ↦ U (w + (x - w.1.1) • ex) := by
      funext x; dsimp [U, ex]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdX_def, hcomp, hdir U w ex w.1.1 hu]
  have hU_t : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ U w et = pdT u w.1 w.2 := fun w ↦ by
    have hcomp : (fun τ : ℝ ↦ u w.1 τ) = fun τ : ℝ ↦ U (w + (τ - w.2) • et) := by
      funext τ; dsimp [U, et]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdT_def, hcomp, hdir U w et w.2 hu]
  have hV_y : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ V w ey = pdY v w.1 w.2 := fun w ↦ by
    have hcomp : (fun y : ℝ ↦ v (w.1.1, y) w.2) = fun y : ℝ ↦ V (w + (y - w.1.2) • ey) := by
      funext y; dsimp [V, ey]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdY_def, hcomp, hdir V w ey w.1.2 hv]
  have hV_t : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ V w et = pdT v w.1 w.2 := fun w ↦ by
    have hcomp : (fun τ : ℝ ↦ v w.1 τ) = fun τ : ℝ ↦ V (w + (τ - w.2) • et) := by
      funext τ; dsimp [V, et]; congr 1
      · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      · ring
    rw [pdT_def, hcomp, hdir V w et w.2 hv]
  have heqP : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ P w et = -c * (fderiv ℝ U w ex + fderiv ℝ V w ey) :=
    fun w ↦ by rw [hP_t, hU_x, hV_y]; linarith [hsol.eq_p w.1 w.2 (Set.mem_univ _)]
  have heqU : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ U w et = -c * fderiv ℝ P w ex :=
    fun w ↦ by rw [hU_t, hP_x]; linarith [hsol.eq_u w.1 w.2 (Set.mem_univ _)]
  have heqV : ∀ w : (ℝ × ℝ) × ℝ, fderiv ℝ V w et = -c * fderiv ℝ P w ey :=
    fun w ↦ by rw [hV_t, hP_y]; linarith [hsol.eq_v w.1 w.2 (Set.mem_univ _)]
  have hP_cd : ContDiff ℝ 1 (fderiv ℝ P) := hp.fderiv_right (by decide)
  have hU_cd : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (by decide)
  have hV_cd : ContDiff ℝ 1 (fderiv ℝ V) := hv.fderiv_right (by decide)
  have hP2 : ContDiffAt ℝ 2 P z := hp.contDiffAt
  have hU2 : ContDiffAt ℝ 2 U z := hu.contDiffAt
  have hV2 : ContDiffAt ℝ 2 V z := hv.contDiffAt
  have hdir_deriv : ∀ {G : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ}, ContDiff ℝ 1 G →
      ∀ u₁ u₂ : (ℝ × ℝ) × ℝ, fderiv ℝ (fun w ↦ G w u₁) z u₂ = fderiv ℝ G z u₂ u₁ :=
    fun hG u₁ u₂ ↦ by
      rw [fderiv_clm_apply (hG.differentiable (by decide) z) (differentiableAt_const u₁)]
      simp
  have hfderiv_add : ∀ {f₁ f₂ : (ℝ × ℝ) × ℝ → ℝ},
      DifferentiableAt ℝ f₁ z → DifferentiableAt ℝ f₂ z →
      fderiv ℝ (fun w ↦ f₁ w + f₂ w) z = fderiv ℝ f₁ z + fderiv ℝ f₂ z := by
    intro f₁ f₂ hf₁ hf₂
    exact (hf₁.hasFDerivAt.add hf₂.hasFDerivAt).fderiv
  have hfderiv_const_mul : ∀ (a : ℝ) {f₁ : (ℝ × ℝ) × ℝ → ℝ},
      DifferentiableAt ℝ f₁ z →
      fderiv ℝ (fun w ↦ a * f₁ w) z = a • fderiv ℝ f₁ z := by
    intro a f₁ hf₁
    exact (hf₁.hasFDerivAt.const_mul a).fderiv
  have hP_tt : fderiv ℝ (fderiv ℝ P) z et et =
      c ^ 2 * (fderiv ℝ (fderiv ℝ P) z ex ex + fderiv ℝ (fderiv ℝ P) z ey ey) := by
    have hfun : (fun w ↦ fderiv ℝ P w et) =
        fun w ↦ -c * (fderiv ℝ U w ex + fderiv ℝ V w ey) := funext heqP
    rw [← hdir_deriv hP_cd et et, hfun]
    have hdU : DifferentiableAt ℝ (fun w ↦ fderiv ℝ U w ex) z :=
      (hU_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ex)
    have hdV : DifferentiableAt ℝ (fun w ↦ fderiv ℝ V w ey) z :=
      (hV_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ey)
    have hdUV : DifferentiableAt ℝ (fun w ↦ fderiv ℝ U w ex + fderiv ℝ V w ey) z := hdU.add hdV
    rw [hfderiv_const_mul (-c) hdUV, smul_apply, smul_eq_mul,
      hfderiv_add hdU hdV, add_apply,
      hdir_deriv hU_cd ex et, hdir_deriv hV_cd ey et,
      (hU2.isSymmSndFDerivAt (by simp)).eq et ex,
      (hV2.isSymmSndFDerivAt (by simp)).eq et ey,
      ← hdir_deriv hU_cd et ex, ← hdir_deriv hV_cd et ey,
      show (fun w ↦ fderiv ℝ U w et) = fun w ↦ -c * fderiv ℝ P w ex from funext heqU,
      show (fun w ↦ fderiv ℝ V w et) = fun w ↦ -c * fderiv ℝ P w ey from funext heqV]
    have hdPx : DifferentiableAt ℝ (fun w ↦ fderiv ℝ P w ex) z :=
      (hP_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ex)
    have hdPy : DifferentiableAt ℝ (fun w ↦ fderiv ℝ P w ey) z :=
      (hP_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ey)
    rw [hfderiv_const_mul (-c) hdPx, smul_apply, smul_eq_mul,
      hdir_deriv hP_cd ex ex,
      hfderiv_const_mul (-c) hdPy, smul_apply, smul_eq_mul,
      hdir_deriv hP_cd ey ey]
    ring
  have hU_tt : fderiv ℝ (fderiv ℝ U) z et et =
      c ^ 2 * (fderiv ℝ (fderiv ℝ U) z ex ex + fderiv ℝ (fderiv ℝ V) z ex ey) := by
    have hfun : (fun w ↦ fderiv ℝ U w et) = fun w ↦ -c * fderiv ℝ P w ex := funext heqU
    rw [← hdir_deriv hU_cd et et, hfun]
    have hdPx : DifferentiableAt ℝ (fun w ↦ fderiv ℝ P w ex) z :=
      (hP_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ex)
    rw [hfderiv_const_mul (-c) hdPx, smul_apply, smul_eq_mul,
      hdir_deriv hP_cd ex et,
      (hP2.isSymmSndFDerivAt (by simp)).eq et ex,
      ← hdir_deriv hP_cd et ex,
      show (fun w ↦ fderiv ℝ P w et) = fun w ↦ -c * (fderiv ℝ U w ex + fderiv ℝ V w ey) from
        funext heqP]
    have hdU : DifferentiableAt ℝ (fun w ↦ fderiv ℝ U w ex) z :=
      (hU_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ex)
    have hdV : DifferentiableAt ℝ (fun w ↦ fderiv ℝ V w ey) z :=
      (hV_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ey)
    have hdUV : DifferentiableAt ℝ (fun w ↦ fderiv ℝ U w ex + fderiv ℝ V w ey) z := hdU.add hdV
    rw [hfderiv_const_mul (-c) hdUV, smul_apply, smul_eq_mul,
      hfderiv_add hdU hdV, add_apply,
      hdir_deriv hU_cd ex ex, hdir_deriv hV_cd ey ex]
    ring
  have hV_tt : fderiv ℝ (fderiv ℝ V) z et et =
      c ^ 2 * (fderiv ℝ (fderiv ℝ U) z ex ey + fderiv ℝ (fderiv ℝ V) z ey ey) := by
    have hfun : (fun w ↦ fderiv ℝ V w et) = fun w ↦ -c * fderiv ℝ P w ey := funext heqV
    rw [← hdir_deriv hV_cd et et, hfun]
    have hdPy : DifferentiableAt ℝ (fun w ↦ fderiv ℝ P w ey) z :=
      (hP_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ey)
    rw [hfderiv_const_mul (-c) hdPy, smul_apply, smul_eq_mul,
      hdir_deriv hP_cd ey et,
      (hP2.isSymmSndFDerivAt (by simp)).eq et ey,
      ← hdir_deriv hP_cd et ey,
      show (fun w ↦ fderiv ℝ P w et) = fun w ↦ -c * (fderiv ℝ U w ex + fderiv ℝ V w ey) from
        funext heqP]
    have hdU : DifferentiableAt ℝ (fun w ↦ fderiv ℝ U w ex) z :=
      (hU_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ex)
    have hdV : DifferentiableAt ℝ (fun w ↦ fderiv ℝ V w ey) z :=
      (hV_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ey)
    have hdUV : DifferentiableAt ℝ (fun w ↦ fderiv ℝ U w ex + fderiv ℝ V w ey) z := hdU.add hdV
    rw [hfderiv_const_mul (-c) hdUV, smul_apply, smul_eq_mul,
      hfderiv_add hdU hdV, add_apply,
      hdir_deriv hU_cd ex ey, (hU2.isSymmSndFDerivAt (by simp)).eq ey ex,
      hdir_deriv hV_cd ey ey]
    ring
  exact ⟨heqP z, heqU z, heqV z, hP_tt, hU_tt, hV_tt⟩

private lemma time_taylor2_bound {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      |G (q, t + Δt) -
        (G (q, t) + Δt * fderiv ℝ G (q, t) ((0, 0), 1) +
          (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ G) (q, t) ((0, 0), 1) ((0, 0), 1))| ≤
        C * |Δt| ^ 3 := by
  let et : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  have hcont3 : Continuous (fun τ : ℝ ↦ ‖iteratedFDeriv ℝ 3 G (q, t + τ)‖) :=
    continuous_norm.comp ((hG.continuous_iteratedFDeriv le_rfl).comp (by fun_prop))
  let R₀ := max Δt₀ 0
  obtain ⟨τ₀, _, hτ₀⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_isMaxOn
    ⟨0, by simp [R₀]⟩ hcont3.continuousOn
  set M₃ := ‖iteratedFDeriv ℝ 3 G (q, t + τ₀)‖
  refine ⟨(1 / 6 : ℝ) * M₃, by positivity, fun Δt hΔt ↦ ?_⟩
  have hΔtR : |Δt| ≤ R₀ := hΔt.trans (le_max_left _ _)
  have hcdAt : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (2 + 1) G ((q, t) + s • (Δt • et)) :=
    fun _ _ ↦ hG.contDiffAt
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv hcdAt
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply] at hT
  have hpt_eq : (q, t) + Δt • et = (q, t + Δt) := by ext <;> simp [et]
  have hlin1 : fderiv ℝ G (q, t) (Δt • et) = Δt * fderiv ℝ G (q, t) et := by
    rw [map_smul, smul_eq_mul]
  have hlin2 : (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) (q, t) (Δt • et) (Δt • et) =
      (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ G) (q, t) et et := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [hpt_eq, hlin1, hlin2] at hT
  have hdiff : G (q, t + Δt) -
      (G (q, t) + Δt * fderiv ℝ G (q, t) et +
        (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ G) (q, t) et et) =
      (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..1,
        (1 - s) ^ 2 • iteratedFDeriv ℝ 3 G ((q, t) + s • (Δt • et)) (fun _ ↦ Δt • et) := by
    rw [hT, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]; abel
  rw [hdiff, ← Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpt_bd : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖(1 - s) ^ 2 • iteratedFDeriv ℝ 3 G ((q, t) + s • (Δt • et)) (fun _ ↦ Δt • et)‖ ≤
        (1 - s) ^ 2 * (M₃ * |Δt| ^ 3) := fun s hs ↦ by
    have hs1 : 0 ≤ s := hs.1.le
    have harg : (q, t) + s • (Δt • et) = (q, t + s * Δt) := by
      ext <;> simp [et]
    have hmem : s * Δt ∈ Icc (-R₀) R₀ := by
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hs1]
      exact (mul_le_of_le_one_left (abs_nonneg Δt) hs.2).trans hΔtR
    have hM : ‖iteratedFDeriv ℝ 3 G ((q, t) + s • (Δt • et))‖ ≤ M₃ := by
      rw [harg]; exact hτ₀ hmem
    have het_norm : ‖Δt • et‖ ≤ |Δt| := by
      rw [norm_smul, Real.norm_eq_abs]
      have het1 : ‖et‖ ≤ 1 := by simp [et, Prod.norm_def]
      exact mul_le_of_le_one_right (abs_nonneg Δt) het1
    have hop : ‖iteratedFDeriv ℝ 3 G ((q, t) + s • (Δt • et)) (fun _ ↦ Δt • et)‖ ≤
        M₃ * |Δt| ^ 3 := by
      have h1 := (iteratedFDeriv ℝ 3 G ((q, t) + s • (Δt • et))).le_opNorm
        (fun _ : Fin 3 ↦ Δt • et)
      simp only [Finset.prod_const, Finset.card_fin] at h1
      exact h1.trans (mul_le_mul hM (pow_le_pow_left₀ (norm_nonneg _) het_norm 3)
        (by positivity) (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hop (sq_nonneg _)
  have hint_bd :
      ‖∫ s in (0 : ℝ)..1,
        (1 - s) ^ 2 • iteratedFDeriv ℝ 3 G ((q, t) + s • (Δt • et)) (fun _ ↦ Δt • et)‖ ≤
        (1 / 3 : ℝ) * (M₃ * |Δt| ^ 3) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hpt_bd)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)).trans_eq ?_
    have hi : (∫ s in (0 : ℝ)..1, (1 - s) ^ 2) = 1 / 3 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ 2)
        (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_zero, sub_self, integral_pow] at hsub
      linarith
    rw [intervalIntegral.integral_mul_const, hi]
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by ring)

private lemma spatial_slice_contDiff {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 3 G) (t : ℝ) :
    ContDiff ℝ 3 (fun z : ℝ × ℝ ↦ G (z, t)) :=
  hG.comp (contDiff_id.prodMk contDiff_const)

private lemma spatial_deriv_bridge {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    (q : ℝ × ℝ) (t : ℝ) :
    let g : ℝ × ℝ → ℝ := fun z ↦ G (z, t)
    let ex : (ℝ × ℝ) × ℝ := ((1, 0), 0)
    let ey : (ℝ × ℝ) × ℝ := ((0, 1), 0)
    (fderiv ℝ g q (1, 0) = fderiv ℝ G (q, t) ex) ∧
    (fderiv ℝ g q (0, 1) = fderiv ℝ G (q, t) ey) ∧
    (fderiv ℝ (fderiv ℝ g) q (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ G) (q, t) ex ex) ∧
    (fderiv ℝ (fderiv ℝ g) q (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ G) (q, t) ex ey) ∧
    (fderiv ℝ (fderiv ℝ g) q (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ G) (q, t) ey ex) ∧
    (fderiv ℝ (fderiv ℝ g) q (0, 1) (0, 1) = fderiv ℝ (fderiv ℝ G) (q, t) ey ey) := by
  intro g ex ey
  let ι : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
  have hcomp : g = G ∘ (fun z : ℝ × ℝ ↦ ((0 : ℝ × ℝ), t) + ι z) := by
    funext z; dsimp [g]; congr 1; ext <;> dsimp [ι] <;> ring
  have h1 : ∀ z : ℝ × ℝ, fderiv ℝ g z = (fderiv ℝ G (z, t)).comp ι := fun z ↦ by
    have hpt : ((0 : ℝ × ℝ), t) + ι z = (z, t) := by ext <;> dsimp [ι] <;> ring
    have hinner : HasFDerivAt (fun w : ℝ × ℝ ↦ ((0 : ℝ × ℝ), t) + ι w) ι z := by
      have hinner0 := (hasFDerivAt_const ((0 : ℝ × ℝ), t) z).add ι.hasFDerivAt
      rw [zero_add] at hinner0
      exact hinner0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have houter : HasFDerivAt G (fderiv ℝ G (z, t)) (((0 : ℝ × ℝ), t) + ι z) := by
      rw [hpt]; exact (hG.differentiable (by decide) (z, t)).hasFDerivAt
    have hcomp_deriv : HasFDerivAt g ((fderiv ℝ G (z, t)).comp ι) z := by
      rw [hcomp]; exact houter.comp z hinner
    exact hcomp_deriv.fderiv
  have h2 : ∀ v₁ v₂ : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ g) q v₁ v₂ = fderiv ℝ (fderiv ℝ G) (q, t) (ι v₁) (ι v₂) :=
    fun v₁ v₂ ↦ by
      have hg_cd : ContDiff ℝ 1 (fderiv ℝ g) :=
        ((spatial_slice_contDiff hG t).of_le (m := 2) (by decide)).fderiv_right (by decide)
      have hG_cd : ContDiff ℝ 1 (fderiv ℝ G) :=
        (hG.of_le (m := 2) (by decide)).fderiv_right (by decide)
      have hfun : (fun z : ℝ × ℝ ↦ fderiv ℝ g z v₂) =
          (fun w : (ℝ × ℝ) × ℝ ↦ fderiv ℝ G w (ι v₂)) ∘
            (fun z : ℝ × ℝ ↦ ((0 : ℝ × ℝ), t) + ι z) := by
        funext z
        have hpt : ((0 : ℝ × ℝ), t) + ι z = (z, t) := by ext <;> dsimp [ι] <;> ring
        simp [h1 z, hpt]
      have hlhs : fderiv ℝ (fderiv ℝ g) q v₁ v₂ = fderiv ℝ (fun z ↦ fderiv ℝ g z v₂) q v₁ := by
        rw [fderiv_clm_apply (hg_cd.differentiable (by decide) q) (differentiableAt_const v₂)]
        simp
      have hrhs : fderiv ℝ (fun w ↦ fderiv ℝ G w (ι v₂)) (q, t) (ι v₁) =
          fderiv ℝ (fderiv ℝ G) (q, t) (ι v₁) (ι v₂) := by
        rw [fderiv_clm_apply (hG_cd.differentiable (by decide) (q, t))
          (differentiableAt_const (ι v₂))]
        simp
      have hpt : ((0 : ℝ × ℝ), t) + ι q = (q, t) := by ext <;> dsimp [ι] <;> ring
      have hinner : HasFDerivAt (fun w : ℝ × ℝ ↦ ((0 : ℝ × ℝ), t) + ι w) ι q := by
        have hinner0 := (hasFDerivAt_const ((0 : ℝ × ℝ), t) q).add ι.hasFDerivAt
        rw [zero_add] at hinner0
        exact hinner0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      have houter : HasFDerivAt (fun w : (ℝ × ℝ) × ℝ ↦ fderiv ℝ G w (ι v₂))
          (fderiv ℝ (fun w ↦ fderiv ℝ G w (ι v₂)) (q, t)) (((0 : ℝ × ℝ), t) + ι q) := by
        rw [hpt]
        exact ((hG_cd.differentiable (by decide) (q, t)).clm_apply
          (differentiableAt_const (ι v₂))).hasFDerivAt
      have hcomp_deriv : HasFDerivAt (fun z : ℝ × ℝ ↦ fderiv ℝ g z v₂)
          ((fderiv ℝ (fun w ↦ fderiv ℝ G w (ι v₂)) (q, t)).comp ι) q := by
        rw [hfun]; exact houter.comp q hinner
      rw [hlhs, hcomp_deriv.fderiv, ContinuousLinearMap.comp_apply, hrhs]
  have hι1 : ι (1, 0) = ex := by ext <;> simp [ι, ex]
  have hι2 : ι (0, 1) = ey := by ext <;> simp [ι, ey]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1 q, hι1]
  · simp [h1 q, hι2]
  · rw [h2, hι1]
  · rw [h2, hι1, hι2]
  · rw [h2, hι2, hι1]
  · rw [h2, hι2]

private lemma integral_cos_cube_mul_sin_two_pi' :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 * Real.sin θ) = 0 := by
  have h := integral_cos_pow_mul_sin_pow_eq_trapezoidal (n := 8) (a := 3) (b := 1) (by omega)
  simp only [pow_one] at h
  rw [h, Fin.sum_univ_eight]
  have hnodes : ∀ k : Fin 8,
      Real.cos (circleTrapezoidalNode 8 k) ^ 3 * Real.sin (circleTrapezoidalNode 8 k) =
        if k = 1 then 1 / 4 else if k = 3 then -(1 / 4) else if k = 5 then 1 / 4
        else if k = 7 then -(1 / 4) else 0 := by
    intro k; fin_cases k
    · simp [circleTrapezoidalNode_def]
    · have hk : circleTrapezoidalNode 8 ((fun i ↦ i) ⟨1, by decide⟩) = Real.pi / 4 := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (√2 / 2 : ℝ) ^ 3 * (√2 / 2) = ((√2 : ℝ) ^ 2) ^ 2 / 16 := by ring
        _ = 1 / 4 := by rw [h2]; norm_num
    · have hk : circleTrapezoidalNode 8 ((fun i ↦ i) ⟨2, by decide⟩) = Real.pi / 2 := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.cos_pi_div_two]
      simp
    · have hk : circleTrapezoidalNode 8 ((fun i ↦ i) ⟨3, by decide⟩) = Real.pi - Real.pi / 4 := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (-(√2 / 2 : ℝ)) ^ 3 * (√2 / 2) = -(((√2 : ℝ) ^ 2) ^ 2 / 16) := by ring
        _ = -(1 / 4) := by rw [h2]; norm_num
    · have hk : circleTrapezoidalNode 8 ((fun i ↦ i) ⟨4, by decide⟩) = Real.pi := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.sin_pi]
      simp
    · have hk : circleTrapezoidalNode 8 ((fun i ↦ i) ⟨5, by decide⟩) = Real.pi / 4 + Real.pi := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (-(√2 / 2 : ℝ)) ^ 3 * (-(√2 / 2)) = ((√2 : ℝ) ^ 2) ^ 2 / 16 := by ring
        _ = 1 / 4 := by rw [h2]; norm_num
    · have hk : circleTrapezoidalNode 8 ((fun i ↦ i) ⟨6, by decide⟩) = Real.pi / 2 + Real.pi := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.cos_add_pi, Real.cos_pi_div_two]
      simp
    · have hk :
          circleTrapezoidalNode 8 ((fun i ↦ i) ⟨7, by decide⟩) = 2 * Real.pi - Real.pi / 4 := by
        simp [circleTrapezoidalNode_def]; ring
      rw [hk, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (√2 / 2 : ℝ) ^ 3 * (-(√2 / 2)) = -(((√2 : ℝ) ^ 2) ^ 2 / 16) := by ring
        _ = -(1 / 4) := by rw [h2]; norm_num
  simp only [hnodes]; norm_num

private lemma integral_sin_cube_mul_cos_two_pi' :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3 * Real.cos θ) = 0 := by
  have hfun : ∀ θ : ℝ, Real.sin θ ^ 3 * Real.cos θ =
      Real.cos θ * Real.sin θ - Real.cos θ ^ 3 * Real.sin θ := fun θ ↦ by
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    calc Real.sin θ ^ 3 * Real.cos θ = Real.sin θ ^ 2 * (Real.cos θ * Real.sin θ) := by ring
      _ = (1 - Real.cos θ ^ 2) * (Real.cos θ * Real.sin θ) := by rw [hsc]
      _ = Real.cos θ * Real.sin θ - Real.cos θ ^ 3 * Real.sin θ := by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      integral_cos_mul_sin_two_pi, integral_cos_cube_mul_sin_two_pi', sub_zero]

private lemma integral_sin2_cos2_two_pi' :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos θ ^ 2) = Real.pi / 4 := by
  have hfun : ∀ θ : ℝ, Real.sin θ ^ 2 * Real.cos θ ^ 2 = Real.cos θ ^ 2 - Real.cos θ ^ 4 :=
    fun θ ↦ by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      calc Real.sin θ ^ 2 * Real.cos θ ^ 2 = (1 - Real.cos θ ^ 2) * Real.cos θ ^ 2 := by rw [hsc]
        _ = Real.cos θ ^ 2 - Real.cos θ ^ 4 := by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      integral_cos_sq_two_pi, integral_cos_pow_four_two_pi]
  ring

private lemma integral_sin_pow_four_two_pi' :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4) = (3 / 4 : ℝ) * Real.pi := by
  have hfun : ∀ θ : ℝ, Real.sin θ ^ 4 = 1 - 2 * Real.cos θ ^ 2 + Real.cos θ ^ 4 := fun θ ↦ by
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    calc Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
      _ = (1 - Real.cos θ ^ 2) ^ 2 := by rw [hsc]
      _ = 1 - 2 * Real.cos θ ^ 2 + Real.cos θ ^ 4 := by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq_two_pi,
      integral_cos_pow_four_two_pi]
  ring

end AcousticTaylor

/-! ### 2. Third-Order Accuracy (`O(|Δt|³)`) of $\mathrm{EG2}$ -/

section EG2Accuracy

private lemma eg2_integral_bound {g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ θ : ℝ, |g θ| ≤ B) :
    |(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ| ≤ 2 * B := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have hint : |∫ θ in (0 : ℝ)..(2 * Real.pi), g θ| ≤ 2 * Real.pi * B := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun θ _ ↦ by rw [Real.norm_eq_abs]; exact hB θ)
      (intervalIntegrable_const (c := B))).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..(2 * Real.pi), g θ|
      ≤ (1 / Real.pi) * (2 * Real.pi * B) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * B := by field_simp [hpi]

private lemma eg2_spatial_err_p {p₀ u₀ v₀ : ℝ × ℝ → ℝ} {Tp Tu Tv : ℝ → ℝ}
    {q : ℝ × ℝ} {R Mp Mu Mv : ℝ}
    (hMp0 : 0 ≤ Mp) (hMu0 : 0 ≤ Mu) (hMv0 : 0 ≤ Mv)
    (hRp : ∀ θ : ℝ, |p₀ (circlePoint q R θ) - Tp θ| ≤ (1 / 6 : ℝ) * Mp * |R| ^ 3)
    (hRu : ∀ θ : ℝ, |u₀ (circlePoint q R θ) - Tu θ| ≤ (1 / 6 : ℝ) * Mu * |R| ^ 3)
    (hRv : ∀ θ : ℝ, |v₀ (circlePoint q R θ) - Tv θ| ≤ (1 / 6 : ℝ) * Mv * |R| ^ 3) :
    |(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (p₀ (circlePoint q R θ) - Tp θ) - (u₀ (circlePoint q R θ) - Tu θ) * Real.cos θ -
        (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ| ≤
      (2 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3 := by
  refine (eg2_integral_bound (B := (1 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3)
    fun θ ↦ ?_).trans_eq (by ring)
  have htri : |(p₀ (circlePoint q R θ) - Tp θ) -
        (u₀ (circlePoint q R θ) - Tu θ) * Real.cos θ -
        (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ| ≤
      |p₀ (circlePoint q R θ) - Tp θ| +
        |(u₀ (circlePoint q R θ) - Tu θ) * Real.cos θ| +
        |(v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ| :=
    (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  have hb_u : |(u₀ (circlePoint q R θ) - Tu θ) * Real.cos θ| ≤
      (1 / 6 : ℝ) * Mu * |R| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hRu θ)
  have hb_v : |(v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ| ≤
      (1 / 6 : ℝ) * Mv * |R| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (hRv θ)
  have hR3 : 0 ≤ |R| ^ 3 := by positivity
  have hsum : (1 / 6 : ℝ) * Mp + (1 / 6 : ℝ) * Mu + (1 / 6 : ℝ) * Mv ≤
      (1 / 3 : ℝ) * (Mp + Mu + Mv) := by linarith only [hMp0, hMu0, hMv0]
  calc |(p₀ (circlePoint q R θ) - Tp θ) - (u₀ (circlePoint q R θ) - Tu θ) * Real.cos θ -
          (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ|
        ≤ (1 / 6 : ℝ) * Mp * |R| ^ 3 + (1 / 6 : ℝ) * Mu * |R| ^ 3 +
            (1 / 6 : ℝ) * Mv * |R| ^ 3 :=
          htri.trans (add_le_add (add_le_add (hRp θ) hb_u) hb_v)
      _ = ((1 / 6 : ℝ) * Mp + (1 / 6 : ℝ) * Mu + (1 / 6 : ℝ) * Mv) * |R| ^ 3 := by ring
      _ ≤ ((1 / 3 : ℝ) * (Mp + Mu + Mv)) * |R| ^ 3 := mul_le_mul_of_nonneg_right hsum hR3
      _ = (1 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3 := by ring

private lemma eg2_spatial_err_u {p₀ u₀ v₀ : ℝ × ℝ → ℝ} {Tp Tu Tv : ℝ → ℝ}
    {q : ℝ × ℝ} {R Mp Mu Mv : ℝ}
    (hMp0 : 0 ≤ Mp) (hMu0 : 0 ≤ Mu) (hMv0 : 0 ≤ Mv)
    (hRp : ∀ θ : ℝ, |p₀ (circlePoint q R θ) - Tp θ| ≤ (1 / 6 : ℝ) * Mp * |R| ^ 3)
    (hRu : ∀ θ : ℝ, |u₀ (circlePoint q R θ) - Tu θ| ≤ (1 / 6 : ℝ) * Mu * |R| ^ 3)
    (hRv : ∀ θ : ℝ, |v₀ (circlePoint q R θ) - Tv θ| ≤ (1 / 6 : ℝ) * Mv * |R| ^ 3) :
    |(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -(p₀ (circlePoint q R θ) - Tp θ) * Real.cos θ +
        (u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ * Real.cos θ| ≤
      (2 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3 := by
  refine (eg2_integral_bound (B := (1 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3)
    fun θ ↦ ?_).trans_eq (by ring)
  have hw2_bd : |2 * Real.cos θ ^ 2 - 1 / 2| ≤ 3 / 2 := by
    have h0 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
    have h1 : Real.cos θ ^ 2 ≤ 1 := by
      linarith only [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h2sc_bd : |2 * Real.sin θ * Real.cos θ| ≤ 2 := by
    calc |2 * Real.sin θ * Real.cos θ| = 2 * |Real.sin θ| * |Real.cos θ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by norm_num))
            (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
      _ = 2 := by ring
  have htri : |-(p₀ (circlePoint q R θ) - Tp θ) * Real.cos θ +
        (u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ * Real.cos θ| ≤
      |-(p₀ (circlePoint q R θ) - Tp θ) * Real.cos θ| +
        |(u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2)| +
        |(v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ * Real.cos θ)| := by
    have hrew : 2 * (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ * Real.cos θ =
        (v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ * Real.cos θ) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hb_p : |-(p₀ (circlePoint q R θ) - Tp θ) * Real.cos θ| ≤
      ((1 / 6 : ℝ) * Mp * |R| ^ 3) * 1 := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul (hRp θ) (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
  have hb_u : |(u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2)| ≤
      ((1 / 6 : ℝ) * Mu * |R| ^ 3) * (3 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (hRu θ) hw2_bd (abs_nonneg _) (by positivity)
  have hb_v : |(v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ * Real.cos θ)| ≤
      ((1 / 6 : ℝ) * Mv * |R| ^ 3) * 2 := by
    rw [abs_mul]
    exact mul_le_mul (hRv θ) h2sc_bd (abs_nonneg _) (by positivity)
  have hR3 : 0 ≤ |R| ^ 3 := by positivity
  have hsum : (1 / 6 : ℝ) * Mp * 1 + (1 / 6 : ℝ) * Mu * (3 / 2) +
      (1 / 6 : ℝ) * Mv * 2 ≤ (1 / 3 : ℝ) * (Mp + Mu + Mv) := by
    linarith only [hMp0, hMu0, hMv0]
  calc |-(p₀ (circlePoint q R θ) - Tp θ) * Real.cos θ +
          (u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ * Real.cos θ|
        ≤ ((1 / 6 : ℝ) * Mp * |R| ^ 3) * 1 + ((1 / 6 : ℝ) * Mu * |R| ^ 3) * (3 / 2) +
            ((1 / 6 : ℝ) * Mv * |R| ^ 3) * 2 :=
          htri.trans (add_le_add (add_le_add hb_p hb_u) hb_v)
      _ = ((1 / 6 : ℝ) * Mp * 1 + (1 / 6 : ℝ) * Mu * (3 / 2) +
            (1 / 6 : ℝ) * Mv * 2) * |R| ^ 3 := by ring
      _ ≤ ((1 / 3 : ℝ) * (Mp + Mu + Mv)) * |R| ^ 3 := mul_le_mul_of_nonneg_right hsum hR3
      _ = (1 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3 := by ring

private lemma eg2_spatial_err_v {p₀ u₀ v₀ : ℝ × ℝ → ℝ} {Tp Tu Tv : ℝ → ℝ}
    {q : ℝ × ℝ} {R Mp Mu Mv : ℝ}
    (hMp0 : 0 ≤ Mp) (hMu0 : 0 ≤ Mu) (hMv0 : 0 ≤ Mv)
    (hRp : ∀ θ : ℝ, |p₀ (circlePoint q R θ) - Tp θ| ≤ (1 / 6 : ℝ) * Mp * |R| ^ 3)
    (hRu : ∀ θ : ℝ, |u₀ (circlePoint q R θ) - Tu θ| ≤ (1 / 6 : ℝ) * Mu * |R| ^ 3)
    (hRv : ∀ θ : ℝ, |v₀ (circlePoint q R θ) - Tv θ| ≤ (1 / 6 : ℝ) * Mv * |R| ^ 3) :
    |(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -(p₀ (circlePoint q R θ) - Tp θ) * Real.sin θ +
        2 * (u₀ (circlePoint q R θ) - Tu θ) * Real.sin θ * Real.cos θ +
        (v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2)| ≤
      (2 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3 := by
  refine (eg2_integral_bound (B := (1 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3)
    fun θ ↦ ?_).trans_eq (by ring)
  have hw2_bd : |2 * Real.sin θ ^ 2 - 1 / 2| ≤ 3 / 2 := by
    have h0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have h1 : Real.sin θ ^ 2 ≤ 1 := by
      linarith only [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h2sc_bd : |2 * Real.sin θ * Real.cos θ| ≤ 2 := by
    calc |2 * Real.sin θ * Real.cos θ| = 2 * |Real.sin θ| * |Real.cos θ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by norm_num))
            (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
      _ = 2 := by ring
  have htri : |-(p₀ (circlePoint q R θ) - Tp θ) * Real.sin θ +
        2 * (u₀ (circlePoint q R θ) - Tu θ) * Real.sin θ * Real.cos θ +
        (v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2)| ≤
      |-(p₀ (circlePoint q R θ) - Tp θ) * Real.sin θ| +
        |(u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.sin θ * Real.cos θ)| +
        |(v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2)| := by
    have hrew : 2 * (u₀ (circlePoint q R θ) - Tu θ) * Real.sin θ * Real.cos θ =
        (u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.sin θ * Real.cos θ) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hb_p : |-(p₀ (circlePoint q R θ) - Tp θ) * Real.sin θ| ≤
      ((1 / 6 : ℝ) * Mp * |R| ^ 3) * 1 := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul (hRp θ) (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
  have hb_u : |(u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.sin θ * Real.cos θ)| ≤
      ((1 / 6 : ℝ) * Mu * |R| ^ 3) * 2 := by
    rw [abs_mul]
    exact mul_le_mul (hRu θ) h2sc_bd (abs_nonneg _) (by positivity)
  have hb_v : |(v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2)| ≤
      ((1 / 6 : ℝ) * Mv * |R| ^ 3) * (3 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (hRv θ) hw2_bd (abs_nonneg _) (by positivity)
  have hR3 : 0 ≤ |R| ^ 3 := by positivity
  have hsum : (1 / 6 : ℝ) * Mp * 1 + (1 / 6 : ℝ) * Mu * 2 +
      (1 / 6 : ℝ) * Mv * (3 / 2) ≤ (1 / 3 : ℝ) * (Mp + Mu + Mv) := by
    linarith only [hMp0, hMu0, hMv0]
  calc |-(p₀ (circlePoint q R θ) - Tp θ) * Real.sin θ +
          2 * (u₀ (circlePoint q R θ) - Tu θ) * Real.sin θ * Real.cos θ +
          (v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2)|
        ≤ ((1 / 6 : ℝ) * Mp * |R| ^ 3) * 1 + ((1 / 6 : ℝ) * Mu * |R| ^ 3) * 2 +
            ((1 / 6 : ℝ) * Mv * |R| ^ 3) * (3 / 2) :=
          htri.trans (add_le_add (add_le_add hb_p hb_u) hb_v)
      _ = ((1 / 6 : ℝ) * Mp * 1 + (1 / 6 : ℝ) * Mu * 2 +
            (1 / 6 : ℝ) * Mv * (3 / 2)) * |R| ^ 3 := by ring
      _ ≤ ((1 / 3 : ℝ) * (Mp + Mu + Mv)) * |R| ^ 3 := mul_le_mul_of_nonneg_right hsum hR3
      _ = (1 / 3 : ℝ) * (Mp + Mu + Mv) * |R| ^ 3 := by ring

/-- **Third-order accuracy (`O(|Δt|³)`) of $\mathrm{EG2}$**: for any $C^3$
classical solution $(p, u, v)$ of the 2D acoustic equations on $\mathbb{R}^2 \times \mathbb{R}$,
any point `q`, any time `t`, and any step bound `Δt₀`, there exists $C \ge 0$ such that
$$|p^{\mathrm{EG2}}(q, \Delta t) - p(q, t + \Delta t)| \le C |\Delta t|^3, \quad
  |u^{\mathrm{EG2}}(q, \Delta t) - u(q, t + \Delta t)| \le C |\Delta t|^3, \quad
  |v^{\mathrm{EG2}}(q, \Delta t) - v(q, t + \Delta t)| \le C |\Delta t|^3$$
for all $|\Delta t| \le \Delta t_0$. -/
theorem exists_eg2Step_sub_exact_le {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2Step c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let P : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ p z.1 z.2
  let U : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ u z.1 z.2
  let V : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ v z.1 z.2
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let u₀ : ℝ × ℝ → ℝ := fun z ↦ u z t
  let v₀ : ℝ × ℝ → ℝ := fun z ↦ v z t
  let R₀ : ℝ := |c| * max Δt₀ 0
  have hp₀_cd : ContDiff ℝ 3 p₀ := spatial_slice_contDiff hp t
  have hu₀_cd : ContDiff ℝ 3 u₀ := spatial_slice_contDiff hu t
  have hv₀_cd : ContDiff ℝ 3 v₀ := spatial_slice_contDiff hv t
  obtain ⟨Cp_t, hCp_t0, hCp_t⟩ := time_taylor2_bound hp q t Δt₀
  obtain ⟨Cu_t, hCu_t0, hCu_t⟩ := time_taylor2_bound hu q t Δt₀
  obtain ⟨Cv_t, hCv_t0, hCv_t⟩ := time_taylor2_bound hv q t Δt₀
  have hM_bound : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 3 g →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedDisk q R₀, ‖iteratedFDeriv ℝ 3 g z‖ ≤ M := fun g hg ↦ by
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedDisk q R₀).exists_isMaxOn
      ⟨q, center_mem_closedDisk q R₀⟩
      (continuous_norm.comp (hg.continuous_iteratedFDeriv le_rfl)).continuousOn
    exact ⟨‖iteratedFDeriv ℝ 3 g z₀‖, norm_nonneg _, fun z hz ↦ hz₀ hz⟩
  obtain ⟨Mp, hMp0, hMp⟩ := hM_bound p₀ hp₀_cd
  obtain ⟨Mu, hMu0, hMu⟩ := hM_bound u₀ hu₀_cd
  obtain ⟨Mv, hMv0, hMv⟩ := hM_bound v₀ hv₀_cd
  have hrel := second_time_deriv_relations (hp.of_le (by decide)) (hu.of_le (by decide))
    (hv.of_le (by decide)) hsol q t
  have hbrP := spatial_deriv_bridge hp q t
  have hbrU := spatial_deriv_bridge hu q t
  have hbrV := spatial_deriv_bridge hv q t
  have hu₀_2 : ContDiffAt ℝ 2 u₀ q := (hu₀_cd.of_le (m := 2) (by decide)).contDiffAt
  have hv₀_2 : ContDiffAt ℝ 2 v₀ q := (hv₀_cd.of_le (m := 2) (by decide)).contDiffAt
  have hp₀_2 : ContDiffAt ℝ 2 p₀ q := (hp₀_cd.of_le (m := 2) (by decide)).contDiffAt
  have hU_xy : fderiv ℝ (fderiv ℝ u₀) q (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u₀) q (1, 0) (0, 1) :=
    (hu₀_2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hV_xy : fderiv ℝ (fderiv ℝ v₀) q (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ v₀) q (1, 0) (0, 1) :=
    (hv₀_2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hP_xy : fderiv ℝ (fderiv ℝ p₀) q (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ p₀) q (1, 0) (0, 1) :=
    (hp₀_2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  set C_spat : ℝ := (2 / 3 : ℝ) * (Mp + Mu + Mv) * |c| ^ 3 with hC_spat_def
  refine ⟨max Cp_t (max Cu_t Cv_t) + C_spat, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  set R : ℝ := c * Δt
  have hR_le : |R| ≤ R₀ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg c)
  have hR_cube : |R| ^ 3 = |c| ^ 3 * |Δt| ^ 3 := by
    rw [abs_mul, mul_pow]
  set Tp : ℝ → ℝ := fun θ ↦
    p₀ q + Real.cos θ * (R * fderiv ℝ p₀ q (1, 0)) + Real.sin θ * (R * fderiv ℝ p₀ q (0, 1)) +
      Real.cos θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (1, 0)) +
      (Real.cos θ * Real.sin θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (0, 1)) +
      Real.sin θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (0, 1) (0, 1)) with hTp_def
  set Tu : ℝ → ℝ := fun θ ↦
    u₀ q + Real.cos θ * (R * fderiv ℝ u₀ q (1, 0)) + Real.sin θ * (R * fderiv ℝ u₀ q (0, 1)) +
      Real.cos θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (1, 0)) +
      (Real.cos θ * Real.sin θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (0, 1)) +
      Real.sin θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ u₀) q (0, 1) (0, 1)) with hTu_def
  set Tv : ℝ → ℝ := fun θ ↦
    v₀ q + Real.cos θ * (R * fderiv ℝ v₀ q (1, 0)) + Real.sin θ * (R * fderiv ℝ v₀ q (0, 1)) +
      Real.cos θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (1, 0)) +
      (Real.cos θ * Real.sin θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (0, 1)) +
      Real.sin θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ v₀) q (0, 1) (0, 1)) with hTv_def
  have hrem_bd : ∀ (g : ℝ × ℝ → ℝ) (Tg : ℝ → ℝ) (Mg : ℝ),
      (∀ θ, g (circlePoint q R θ) - Tg θ =
        ContDiff.taylorRemainder2 g q (circlePoint q R θ - q)) →
      ContDiff ℝ 3 g →
      (∀ z ∈ closedDisk q R₀, ‖iteratedFDeriv ℝ 3 g z‖ ≤ Mg) →
      ∀ θ : ℝ, |g (circlePoint q R θ) - Tg θ| ≤ (1 / 6 : ℝ) * Mg * |R| ^ 3 :=
    fun g Tg Mg hdiff hg hMg θ ↦ by
      rw [hdiff θ, ← Real.norm_eq_abs]
      exact norm_taylorRemainder2_le_of_closedDisk isOpen_univ hg.contDiffOn (subset_univ _)
        hR_le hMg θ
  have hTp_diff : ∀ θ, p₀ (circlePoint q R θ) - Tp θ =
      ContDiff.taylorRemainder2 p₀ q (circlePoint q R θ - q) := fun θ ↦ by
    rw [ContDiff.taylorRemainder2_def]
    have hh : circlePoint q R θ - q =
        (R * Real.cos θ) • ((1, 0) : ℝ × ℝ) + (R * Real.sin θ) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [circlePoint_def]
    rw [add_sub_cancel, hh]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_xy]
    rw [hTp_def]; ring
  have hTu_diff : ∀ θ, u₀ (circlePoint q R θ) - Tu θ =
      ContDiff.taylorRemainder2 u₀ q (circlePoint q R θ - q) := fun θ ↦ by
    rw [ContDiff.taylorRemainder2_def]
    have hh : circlePoint q R θ - q =
        (R * Real.cos θ) • ((1, 0) : ℝ × ℝ) + (R * Real.sin θ) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [circlePoint_def]
    rw [add_sub_cancel, hh]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hU_xy]
    rw [hTu_def]; ring
  have hTv_diff : ∀ θ, v₀ (circlePoint q R θ) - Tv θ =
      ContDiff.taylorRemainder2 v₀ q (circlePoint q R θ - q) := fun θ ↦ by
    rw [ContDiff.taylorRemainder2_def]
    have hh : circlePoint q R θ - q =
        (R * Real.cos θ) • ((1, 0) : ℝ × ℝ) + (R * Real.sin θ) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [circlePoint_def]
    rw [add_sub_cancel, hh]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hV_xy]
    rw [hTv_def]; ring
  have hRp := hrem_bd p₀ Tp Mp hTp_diff hp₀_cd hMp
  have hRu := hrem_bd u₀ Tu Mu hTu_diff hu₀_cd hMu
  have hRv := hrem_bd v₀ Tv Mv hTv_diff hv₀_cd hMv
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Exact quadratic Taylor circle integrals:
  have hp_model :
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Tp θ - Tu θ * Real.cos θ - Tv θ * Real.sin θ) - p₀ q =
      P (q, t) + Δt * fderiv ℝ P (q, t) ((0, 0), 1) +
        (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ P) (q, t) ((0, 0), 1) ((0, 0), 1) := by
    have hsplit : ∀ θ : ℝ, Tp θ - Tu θ * Real.cos θ - Tv θ * Real.sin θ =
        p₀ q +
        Real.cos θ * (R * fderiv ℝ p₀ q (1, 0) - u₀ q) +
        Real.sin θ * (R * fderiv ℝ p₀ q (0, 1) - v₀ q) +
        Real.cos θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (1, 0) -
          R * fderiv ℝ u₀ q (1, 0)) +
        (Real.cos θ * Real.sin θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (0, 1) -
          R * fderiv ℝ u₀ q (0, 1) - R * fderiv ℝ v₀ q (1, 0)) +
        Real.sin θ ^ 2 * ((R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (0, 1) (0, 1) -
          R * fderiv ℝ v₀ q (0, 1)) +
        Real.cos θ ^ 3 * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (1, 0)) +
        (Real.cos θ ^ 2 * Real.sin θ) * (-R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (0, 1) -
          (R ^ 2 / 2) * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (1, 0)) +
        (Real.cos θ * Real.sin θ ^ 2) * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ u₀) q (0, 1) (0, 1) -
          R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (0, 1)) +
        Real.sin θ ^ 3 * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ v₀) q (0, 1) (0, 1)) := fun θ ↦ by
      rw [hTp_def, hTu_def, hTv_def]; ring
    simp_rw [hsplit]
    repeat rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul,
      integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi, integral_sin_sq_two_pi,
      integral_cos_mul_sin_two_pi, integral_cos_cube_two_pi, integral_sin_cube_two_pi,
      integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_sq_two_pi]
    rw [hrel.1, hrel.2.2.2.1, ← hbrU.1, ← hbrV.2.1, ← hbrP.2.2.1, ← hbrP.2.2.2.2.2]
    dsimp only [P, p₀, R]
    field_simp [hpi]; ring
  have hu_model :
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -Tp θ * Real.cos θ + Tu θ * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * Tv θ * Real.sin θ * Real.cos θ) =
      U (q, t) + Δt * fderiv ℝ U (q, t) ((0, 0), 1) +
        (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ U) (q, t) ((0, 0), 1) ((0, 0), 1) := by
    have hsplit : ∀ θ : ℝ,
        -Tp θ * Real.cos θ + Tu θ * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * Tv θ * Real.sin θ * Real.cos θ =
        (-(1 / 2 : ℝ) * u₀ q) +
        Real.cos θ * (-p₀ q - (1 / 2 : ℝ) * R * fderiv ℝ u₀ q (1, 0)) +
        Real.sin θ * (-(1 / 2 : ℝ) * R * fderiv ℝ u₀ q (0, 1)) +
        Real.cos θ ^ 2 * (-R * fderiv ℝ p₀ q (1, 0) + 2 * u₀ q -
          (1 / 4 : ℝ) * R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (1, 0)) +
        (Real.cos θ * Real.sin θ) * (-R * fderiv ℝ p₀ q (0, 1) + 2 * v₀ q -
          (1 / 2 : ℝ) * R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (0, 1)) +
        Real.sin θ ^ 2 * (-(1 / 4 : ℝ) * R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (0, 1) (0, 1)) +
        Real.cos θ ^ 3 * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (1, 0) +
          2 * R * fderiv ℝ u₀ q (1, 0)) +
        (Real.cos θ ^ 2 * Real.sin θ) * (-R ^ 2 * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (0, 1) +
          2 * R * fderiv ℝ u₀ q (0, 1) + 2 * R * fderiv ℝ v₀ q (1, 0)) +
        (Real.cos θ * Real.sin θ ^ 2) * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (0, 1) (0, 1) +
          2 * R * fderiv ℝ v₀ q (0, 1)) +
        Real.cos θ ^ 4 * (R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (1, 0)) +
        (Real.cos θ ^ 3 * Real.sin θ) * (2 * R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (0, 1) +
          R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (1, 0)) +
        (Real.sin θ ^ 2 * Real.cos θ ^ 2) * (R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (0, 1) (0, 1) +
          2 * R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (0, 1)) +
        (Real.sin θ ^ 3 * Real.cos θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (0, 1) (0, 1)) :=
      fun θ ↦ by rw [hTp_def, hTu_def, hTv_def]; ring
    simp_rw [hsplit]
    repeat rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul,
      integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi, integral_sin_sq_two_pi,
      integral_cos_mul_sin_two_pi, integral_cos_cube_two_pi,
      integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_sq_two_pi,
      integral_cos_pow_four_two_pi, integral_cos_cube_mul_sin_two_pi',
      integral_sin2_cos2_two_pi', integral_sin_cube_mul_cos_two_pi']
    rw [hrel.2.1, hrel.2.2.2.2.1, ← hbrP.1, ← hbrU.2.2.1, ← hbrV.2.2.2.1]
    dsimp only [U, u₀, R]
    field_simp [hpi]; ring
  have hv_model :
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -Tp θ * Real.sin θ + 2 * Tu θ * Real.sin θ * Real.cos θ +
          Tv θ * (2 * Real.sin θ ^ 2 - 1 / 2)) =
      V (q, t) + Δt * fderiv ℝ V (q, t) ((0, 0), 1) +
        (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ V) (q, t) ((0, 0), 1) ((0, 0), 1) := by
    have hsplit : ∀ θ : ℝ,
        -Tp θ * Real.sin θ + 2 * Tu θ * Real.sin θ * Real.cos θ +
          Tv θ * (2 * Real.sin θ ^ 2 - 1 / 2) =
        (-(1 / 2 : ℝ) * v₀ q) +
        Real.cos θ * (-(1 / 2 : ℝ) * R * fderiv ℝ v₀ q (1, 0)) +
        Real.sin θ * (-p₀ q - (1 / 2 : ℝ) * R * fderiv ℝ v₀ q (0, 1)) +
        Real.cos θ ^ 2 * (-(1 / 4 : ℝ) * R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (1, 0)) +
        (Real.cos θ * Real.sin θ) * (-R * fderiv ℝ p₀ q (1, 0) + 2 * u₀ q -
          (1 / 2 : ℝ) * R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (0, 1)) +
        Real.sin θ ^ 2 * (-R * fderiv ℝ p₀ q (0, 1) + 2 * v₀ q -
          (1 / 4 : ℝ) * R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (0, 1) (0, 1)) +
        (Real.cos θ ^ 2 * Real.sin θ) * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (1, 0) +
          2 * R * fderiv ℝ u₀ q (1, 0)) +
        (Real.cos θ * Real.sin θ ^ 2) * (-R ^ 2 * fderiv ℝ (fderiv ℝ p₀) q (1, 0) (0, 1) +
          2 * R * fderiv ℝ u₀ q (0, 1) + 2 * R * fderiv ℝ v₀ q (1, 0)) +
        Real.sin θ ^ 3 * (-(R ^ 2 / 2) * fderiv ℝ (fderiv ℝ p₀) q (0, 1) (0, 1) +
          2 * R * fderiv ℝ v₀ q (0, 1)) +
        (Real.cos θ ^ 3 * Real.sin θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (1, 0)) +
        (Real.sin θ ^ 2 * Real.cos θ ^ 2) * (2 * R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (1, 0) (0, 1) +
          R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (1, 0)) +
        (Real.sin θ ^ 3 * Real.cos θ) * (R ^ 2 * fderiv ℝ (fderiv ℝ u₀) q (0, 1) (0, 1) +
          2 * R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (1, 0) (0, 1)) +
        Real.sin θ ^ 4 * (R ^ 2 * fderiv ℝ (fderiv ℝ v₀) q (0, 1) (0, 1)) :=
      fun θ ↦ by rw [hTp_def, hTu_def, hTv_def]; ring
    simp_rw [hsplit]
    repeat rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul,
      integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi, integral_sin_sq_two_pi,
      integral_cos_mul_sin_two_pi, integral_sin_cube_two_pi,
      integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_sq_two_pi,
      integral_sin_pow_four_two_pi', integral_cos_cube_mul_sin_two_pi',
      integral_sin2_cos2_two_pi', integral_sin_cube_mul_cos_two_pi']
    rw [hrel.2.2.1, hrel.2.2.2.2.2, ← hbrP.2.1, ← hbrU.2.2.2.1, ← hbrV.2.2.2.2.2]
    dsimp only [V, v₀, R]
    field_simp [hpi]; ring
  have hp_c : Continuous fun θ ↦ p₀ (circlePoint q R θ) :=
    hp₀_cd.continuous.comp (continuous_circlePoint q R)
  have hu_c : Continuous fun θ ↦ u₀ (circlePoint q R θ) :=
    hu₀_cd.continuous.comp (continuous_circlePoint q R)
  have hv_c : Continuous fun θ ↦ v₀ (circlePoint q R θ) :=
    hv₀_cd.continuous.comp (continuous_circlePoint q R)
  have hTp_c : Continuous Tp := by rw [hTp_def]; fun_prop
  have hTu_c : Continuous Tu := by rw [hTu_def]; fun_prop
  have hTv_c : Continuous Tv := by rw [hTv_def]; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · -- `p` error bound:
    let errP_spat : ℝ := (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (p₀ (circlePoint q R θ) - Tp θ) - (u₀ (circlePoint q R θ) - Tu θ) * Real.cos θ -
        (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ
    let errP_time : ℝ := (P (q, t) + Δt * fderiv ℝ P (q, t) ((0, 0), 1) +
      (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ P) (q, t) ((0, 0), 1) ((0, 0), 1)) -
      P (q, t + Δt)
    have hdiff_p : step.1 - p q (t + Δt) = errP_spat + errP_time := by
      dsimp only [errP_spat, errP_time]
      rw [← hp_model]
      dsimp only [step, eg2Step_def, P, p₀, u₀, v₀, R]
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (p (circlePoint q (c * Δt) θ) t - u (circlePoint q (c * Δt) θ) t * Real.cos θ -
            v (circlePoint q (c * Δt) θ) t * Real.sin θ) -
          (Tp θ - Tu θ * Real.cos θ - Tv θ * Real.sin θ)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (p (circlePoint q (c * Δt) θ) t - Tp θ) -
              (u (circlePoint q (c * Δt) θ) t - Tu θ) * Real.cos θ -
              (v (circlePoint q (c * Δt) θ) t - Tv θ) * Real.sin θ := by
        congr 1; funext θ; ring
      have hint := intervalIntegral.integral_sub (μ := volume)
        (((hp_c.sub (hu_c.mul Real.continuous_cos)).sub
          (hv_c.mul Real.continuous_sin)).intervalIntegrable 0 (2 * Real.pi))
        (((hTp_c.sub (hTu_c.mul Real.continuous_cos)).sub
          (hTv_c.mul Real.continuous_sin)).intervalIntegrable 0 (2 * Real.pi))
      dsimp only [Pi.sub_apply, Pi.mul_apply, p₀, u₀, v₀, R] at hint
      rw [← hcongr, hint]
      ring
    have hbd1 : |errP_spat| ≤ C_spat * |Δt| ^ 3 := by
      refine (eg2_spatial_err_p hMp0 hMu0 hMv0 hRp hRu hRv).trans_eq ?_
      rw [hR_cube, hC_spat_def]; ring
    have hbd2 : |errP_time| ≤ Cp_t * |Δt| ^ 3 := by
      dsimp only [errP_time]; rw [abs_sub_comm]; exact hCp_t Δt hΔt
    rw [hdiff_p]
    calc |errP_spat + errP_time|
        ≤ |errP_spat| + |errP_time| := abs_add_le _ _
      _ ≤ C_spat * |Δt| ^ 3 + Cp_t * |Δt| ^ 3 := add_le_add hbd1 hbd2
      _ ≤ C_spat * |Δt| ^ 3 + max Cp_t (max Cu_t Cv_t) * |Δt| ^ 3 :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _
      _ = (max Cp_t (max Cu_t Cv_t) + C_spat) * |Δt| ^ 3 := by ring
  · -- `u` error bound:
    let errU_spat : ℝ := (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -(p₀ (circlePoint q R θ) - Tp θ) * Real.cos θ +
        (u₀ (circlePoint q R θ) - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * (v₀ (circlePoint q R θ) - Tv θ) * Real.sin θ * Real.cos θ
    let errU_time : ℝ := (U (q, t) + Δt * fderiv ℝ U (q, t) ((0, 0), 1) +
      (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ U) (q, t) ((0, 0), 1) ((0, 0), 1)) -
      U (q, t + Δt)
    have hdiff_u : step.2.1 - u q (t + Δt) = errU_spat + errU_time := by
      dsimp only [errU_spat, errU_time]
      rw [← hu_model]
      dsimp only [step, eg2Step_def, U, p₀, u₀, v₀, R]
      have hquad : Continuous fun θ : ℝ ↦ 2 * Real.cos θ ^ 2 - 1 / 2 :=
        ((Real.continuous_cos.pow 2).const_mul 2).sub continuous_const
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (-p (circlePoint q (c * Δt) θ) t * Real.cos θ +
            u (circlePoint q (c * Δt) θ) t * (2 * Real.cos θ ^ 2 - 1 / 2) +
            2 * v (circlePoint q (c * Δt) θ) t * Real.sin θ * Real.cos θ) -
          (-Tp θ * Real.cos θ + Tu θ * (2 * Real.cos θ ^ 2 - 1 / 2) +
            2 * Tv θ * Real.sin θ * Real.cos θ)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            -(p (circlePoint q (c * Δt) θ) t - Tp θ) * Real.cos θ +
              (u (circlePoint q (c * Δt) θ) t - Tu θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
              2 * (v (circlePoint q (c * Δt) θ) t - Tv θ) * Real.sin θ * Real.cos θ := by
        congr 1; funext θ; ring
      have hint := intervalIntegral.integral_sub (μ := volume)
        (((hp_c.neg.mul Real.continuous_cos).add (hu_c.mul hquad)).add
          (((hv_c.const_mul 2).mul Real.continuous_sin).mul Real.continuous_cos)
          |>.intervalIntegrable 0 (2 * Real.pi))
        (((hTp_c.neg.mul Real.continuous_cos).add (hTu_c.mul hquad)).add
          (((hTv_c.const_mul 2).mul Real.continuous_sin).mul Real.continuous_cos)
          |>.intervalIntegrable 0 (2 * Real.pi))
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, p₀, u₀, v₀, R] at hint
      rw [← hcongr, hint]
      ring
    have hbd1 : |errU_spat| ≤ C_spat * |Δt| ^ 3 := by
      refine (eg2_spatial_err_u hMp0 hMu0 hMv0 hRp hRu hRv).trans_eq ?_
      rw [hR_cube, hC_spat_def]; ring
    have hbd2 : |errU_time| ≤ Cu_t * |Δt| ^ 3 := by
      dsimp only [errU_time]; rw [abs_sub_comm]; exact hCu_t Δt hΔt
    rw [hdiff_u]
    calc |errU_spat + errU_time|
        ≤ |errU_spat| + |errU_time| := abs_add_le _ _
      _ ≤ C_spat * |Δt| ^ 3 + Cu_t * |Δt| ^ 3 := add_le_add hbd1 hbd2
      _ ≤ C_spat * |Δt| ^ 3 + max Cp_t (max Cu_t Cv_t) * |Δt| ^ 3 :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (by positivity)) _
      _ = (max Cp_t (max Cu_t Cv_t) + C_spat) * |Δt| ^ 3 := by ring
  · -- `v` error bound:
    let errV_spat : ℝ := (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -(p₀ (circlePoint q R θ) - Tp θ) * Real.sin θ +
        2 * (u₀ (circlePoint q R θ) - Tu θ) * Real.sin θ * Real.cos θ +
        (v₀ (circlePoint q R θ) - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2)
    let errV_time : ℝ := (V (q, t) + Δt * fderiv ℝ V (q, t) ((0, 0), 1) +
      (Δt ^ 2 / 2) * fderiv ℝ (fderiv ℝ V) (q, t) ((0, 0), 1) ((0, 0), 1)) -
      V (q, t + Δt)
    have hdiff_v : step.2.2 - v q (t + Δt) = errV_spat + errV_time := by
      dsimp only [errV_spat, errV_time]
      rw [← hv_model]
      dsimp only [step, eg2Step_def, V, p₀, u₀, v₀, R]
      have hquad : Continuous fun θ : ℝ ↦ 2 * Real.sin θ ^ 2 - 1 / 2 :=
        ((Real.continuous_sin.pow 2).const_mul 2).sub continuous_const
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (-p (circlePoint q (c * Δt) θ) t * Real.sin θ +
            2 * u (circlePoint q (c * Δt) θ) t * Real.sin θ * Real.cos θ +
            v (circlePoint q (c * Δt) θ) t * (2 * Real.sin θ ^ 2 - 1 / 2)) -
          (-Tp θ * Real.sin θ + 2 * Tu θ * Real.sin θ * Real.cos θ +
            Tv θ * (2 * Real.sin θ ^ 2 - 1 / 2))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            -(p (circlePoint q (c * Δt) θ) t - Tp θ) * Real.sin θ +
              2 * (u (circlePoint q (c * Δt) θ) t - Tu θ) * Real.sin θ * Real.cos θ +
              (v (circlePoint q (c * Δt) θ) t - Tv θ) * (2 * Real.sin θ ^ 2 - 1 / 2) := by
        congr 1; funext θ; ring
      have hint := intervalIntegral.integral_sub (μ := volume)
        (((hp_c.neg.mul Real.continuous_sin).add
          (((hu_c.const_mul 2).mul Real.continuous_sin).mul Real.continuous_cos)).add
          (hv_c.mul hquad) |>.intervalIntegrable 0 (2 * Real.pi))
        (((hTp_c.neg.mul Real.continuous_sin).add
          (((hTu_c.const_mul 2).mul Real.continuous_sin).mul Real.continuous_cos)).add
          (hTv_c.mul hquad) |>.intervalIntegrable 0 (2 * Real.pi))
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, p₀, u₀, v₀, R] at hint
      rw [← hcongr, hint]
      ring
    have hbd1 : |errV_spat| ≤ C_spat * |Δt| ^ 3 := by
      refine (eg2_spatial_err_v hMp0 hMu0 hMv0 hRp hRu hRv).trans_eq ?_
      rw [hR_cube, hC_spat_def]; ring
    have hbd2 : |errV_time| ≤ Cv_t * |Δt| ^ 3 := by
      dsimp only [errV_time]; rw [abs_sub_comm]; exact hCv_t Δt hΔt
    rw [hdiff_v]
    calc |errV_spat + errV_time|
        ≤ |errV_spat| + |errV_time| := abs_add_le _ _
      _ ≤ C_spat * |Δt| ^ 3 + Cv_t * |Δt| ^ 3 := add_le_add hbd1 hbd2
      _ ≤ C_spat * |Δt| ^ 3 + max Cp_t (max Cu_t Cv_t) * |Δt| ^ 3 :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (by positivity)) _
      _ = (max Cp_t (max Cu_t Cv_t) + C_spat) * |Δt| ^ 3 := by ring

end EG2Accuracy

/-! ### 3. Third-Order Accuracy (`O(|Δt|³)`) of $\mathrm{EG}^{\mathrm{quad}}$,
$\mathrm{EG2}_\delta$, and $\mathrm{EG2}_{\delta,\nu}$ -/

section ApproximateOperatorAccuracy

/-- **Third-order accuracy (`O(|Δt|³)`) of $\mathrm{EG}^{\mathrm{quad}}$ (Section 3,
`\label{eq:phiP}`–`\label{eq:vP}`)**: replacing the first-harmonic angular integrals in
$\mathrm{EG2}$ with 4-point periodic trapezoidal quadrature preserves full third-order
consistency. -/
theorem exists_egQuadStep_sub_exact_le {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := egQuadStep c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let u₀ : ℝ × ℝ → ℝ := fun z ↦ u z t
  let v₀ : ℝ × ℝ → ℝ := fun z ↦ v z t
  let R₀ : ℝ := |c| * max Δt₀ 0
  have hp₀_cd : ContDiff ℝ 3 p₀ := spatial_slice_contDiff hp t
  have hu₀_cd : ContDiff ℝ 3 u₀ := spatial_slice_contDiff hu t
  have hv₀_cd : ContDiff ℝ 3 v₀ := spatial_slice_contDiff hv t
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2Step_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨Cp_cos, hCp_cos0, hCp_cos⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 4) (d_w := 1) isTrigPolyDeg_cos (by omega) (W := 1) Real.abs_cos_le_one
    isOpen_univ hp₀_cd.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cp_sin, hCp_sin0, hCp_sin⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 4) (d_w := 1) isTrigPolyDeg_sin (by omega) (W := 1) Real.abs_sin_le_one
    isOpen_univ hp₀_cd.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cu_cos, hCu_cos0, hCu_cos⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 4) (d_w := 1) isTrigPolyDeg_cos (by omega) (W := 1) Real.abs_cos_le_one
    isOpen_univ hu₀_cd.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cv_sin, hCv_sin0, hCv_sin⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 4) (d_w := 1) isTrigPolyDeg_sin (by omega) (W := 1) Real.abs_sin_le_one
    isOpen_univ hv₀_cd.contDiffOn (subset_univ (closedDisk q R₀))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let C_q : ℝ := (1 / Real.pi) * (Cu_cos + Cv_sin + Cp_cos + Cp_sin) * |c| ^ 3
  refine ⟨C₀ + C_q, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  set R : ℝ := c * Δt
  have hR_le : |R| ≤ R₀ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg c)
  have hR_cube : |R| ^ 3 = |c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hbr := egQuadStep_eq_eg2Step_with_quad4 c Δt hp₀_cd.continuous hu₀_cd.continuous
    hv₀_cd.continuous q
  have h2 := hC₀ Δt hΔt
  have hd3 : 0 ≤ |Δt| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hq1 : |step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1| ≤ C_q * |Δt| ^ 3 := by
      rw [hbr.1, abs_mul, abs_of_nonneg (by positivity)]
      have h1 := hCu_cos R hR_le
      have h2' := hCv_sin R hR_le
      rw [Real.norm_eq_abs] at h1 h2'
      calc (1 / Real.pi) *
            |(circleWeightedIntegral Real.cos u₀ q R - circleWeightedQuad 4 Real.cos u₀ q R) +
             (circleWeightedIntegral Real.sin v₀ q R - circleWeightedQuad 4 Real.sin v₀ q R)|
          ≤ (1 / Real.pi) * (Cu_cos * |R| ^ 3 + Cv_sin * |R| ^ 3) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2')) (by positivity)
        _ ≤ C_q * |Δt| ^ 3 := by
            rw [hR_cube]; dsimp [C_q]
            calc (1 / Real.pi) * (Cu_cos * (|c| ^ 3 * |Δt| ^ 3) + Cv_sin * (|c| ^ 3 * |Δt| ^ 3))
                = (1 / Real.pi) * ((Cu_cos + Cv_sin) * (|c| ^ 3 * |Δt| ^ 3)) := by ring
              _ ≤ (1 / Real.pi) *
                    ((Cu_cos + Cv_sin + Cp_cos + Cp_sin) * (|c| ^ 3 * |Δt| ^ 3)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
              _ = (1 / Real.pi) * (Cu_cos + Cv_sin + Cp_cos + Cp_sin) * |c| ^ 3 * |Δt| ^ 3 := by
                  ring
    calc |step.1 - p q (t + Δt)|
        ≤ |step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1| +
            |(eg2Step c Δt p₀ u₀ v₀ q).1 - p q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_q * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hq1 h2.1
      _ = (C₀ + C_q) * |Δt| ^ 3 := by ring
  · have hq2 : |step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| ≤ C_q * |Δt| ^ 3 := by
      rw [hbr.2.1, abs_mul, abs_of_nonneg (by positivity)]
      have h1 := hCp_cos R hR_le
      rw [Real.norm_eq_abs] at h1
      calc (1 / Real.pi) *
            |circleWeightedIntegral Real.cos p₀ q R - circleWeightedQuad 4 Real.cos p₀ q R|
          ≤ (1 / Real.pi) * (Cp_cos * |R| ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ C_q * |Δt| ^ 3 := by
            rw [hR_cube]; dsimp [C_q]
            calc (1 / Real.pi) * (Cp_cos * (|c| ^ 3 * |Δt| ^ 3))
                ≤ (1 / Real.pi) *
                    ((Cu_cos + Cv_sin + Cp_cos + Cp_sin) * (|c| ^ 3 * |Δt| ^ 3)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
              _ = (1 / Real.pi) * (Cu_cos + Cv_sin + Cp_cos + Cp_sin) * |c| ^ 3 * |Δt| ^ 3 := by
                  ring
    calc |step.2.1 - u q (t + Δt)|
        ≤ |step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| +
            |(eg2Step c Δt p₀ u₀ v₀ q).2.1 - u q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_q * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hq2 h2.2.1
      _ = (C₀ + C_q) * |Δt| ^ 3 := by ring
  · have hq3 : |step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| ≤ C_q * |Δt| ^ 3 := by
      rw [hbr.2.2, abs_mul, abs_of_nonneg (by positivity)]
      have h1 := hCp_sin R hR_le
      rw [Real.norm_eq_abs] at h1
      calc (1 / Real.pi) *
            |circleWeightedIntegral Real.sin p₀ q R - circleWeightedQuad 4 Real.sin p₀ q R|
          ≤ (1 / Real.pi) * (Cp_sin * |R| ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ C_q * |Δt| ^ 3 := by
            rw [hR_cube]; dsimp [C_q]
            calc (1 / Real.pi) * (Cp_sin * (|c| ^ 3 * |Δt| ^ 3))
                ≤ (1 / Real.pi) *
                    ((Cu_cos + Cv_sin + Cp_cos + Cp_sin) * (|c| ^ 3 * |Δt| ^ 3)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
              _ = (1 / Real.pi) * (Cu_cos + Cv_sin + Cp_cos + Cp_sin) * |c| ^ 3 * |Δt| ^ 3 := by
                  ring
    calc |step.2.2 - v q (t + Δt)|
        ≤ |step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| +
            |(eg2Step c Δt p₀ u₀ v₀ q).2.2 - v q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_q * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hq3 h2.2.2
      _ = (C₀ + C_q) * |Δt| ^ 3 := by ring

/-- **Third-order accuracy (`O(|Δt|³)`) of $\mathrm{EG2}_\delta$ (`\label{eq:eg2_delta}`,
Section 4)**: for every stabilization parameter $\delta \in \mathbb{R}$, $\mathrm{EG2}_\delta$
retains third-order local truncation accuracy on $C^3$ classical solutions. -/
theorem exists_eg2DeltaStep_sub_exact_le (δ : ℝ) {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2DeltaStep δ c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let Rδ₀ : ℝ := |δ * c| * max Δt₀ 0
  have hp₀_cd : ContDiff ℝ 3 p₀ := spatial_slice_contDiff hp t
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2Step_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨Cp_2c, hCp_2c0, hCp_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ hp₀_cd.contDiffOn (subset_univ (closedDisk q Rδ₀))
  let C_δ : ℝ := Cp_2c * |δ * c| ^ 3
  have hCδ : 0 ≤ C_δ := by positivity
  refine ⟨C₀ + C_δ, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  have h2 := hC₀ Δt hΔt
  have hRδ_le : |δ * c * Δt| ≤ Rδ₀ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg (δ * c))
  have hRδ_cube : |δ * c * Δt| ^ 3 = |δ * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hd3 : 0 ≤ |Δt| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hdiff1 : step.1 - (eg2Step c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1 =
        p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt) := by
      dsimp [step, p₀]; rw [eg2DeltaStep_def]; ring
    have hb1 : |step.1 - (eg2Step c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1| ≤
        C_δ * |Δt| ^ 3 := by
      rw [hdiff1, ← Real.norm_eq_abs]
      exact (hCp_2c (δ * c * Δt) hRδ_le).trans_eq (by rw [hRδ_cube]; dsimp [C_δ]; ring)
    calc |step.1 - p q (t + Δt)|
        ≤ |step.1 - (eg2Step c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1| +
            |(eg2Step c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1 - p q (t + Δt)| :=
          abs_sub_le _ _ _
      _ ≤ C_δ * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb1 h2.1
      _ = (C₀ + C_δ) * |Δt| ^ 3 := by ring
  · exact h2.2.1.trans
      (mul_le_mul_of_nonneg_right (by linarith) hd3)
  · exact h2.2.2.trans
      (mul_le_mul_of_nonneg_right (by linarith) hd3)

/-- **Third-order accuracy (`O(|Δt|³)`) of $\mathrm{EG2}_{\delta,\nu}$ (`\label{eq:EG2nu}`,
Section 4, Option 1)**: for all $\delta, \nu \in \mathbb{R}$, $\mathrm{EG2}_{\delta,\nu}$ is
third-order accurate on $C^3$ classical solutions. -/
theorem exists_eg2DeltaNuStep_sub_exact_le (δ ν : ℝ) {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2DeltaNuStep δ ν c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let u₀ : ℝ × ℝ → ℝ := fun z ↦ u z t
  let v₀ : ℝ × ℝ → ℝ := fun z ↦ v z t
  let Rδ₀ : ℝ := |δ * c| * max Δt₀ 0
  let Rν₀ : ℝ := |ν * c| * max Δt₀ 0
  have hp₀_cd : ContDiff ℝ 3 p₀ := spatial_slice_contDiff hp t
  have hu₀_cd : ContDiff ℝ 3 u₀ := spatial_slice_contDiff hu t
  have hv₀_cd : ContDiff ℝ 3 v₀ := spatial_slice_contDiff hv t
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2Step_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨Cp_2c, hCp_2c0, hCp_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ hp₀_cd.contDiffOn (subset_univ (closedDisk q Rδ₀))
  obtain ⟨Cu_2c, hCu_2c0, hCu_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ hu₀_cd.contDiffOn (subset_univ (closedDisk q Rν₀))
  obtain ⟨Cv_2c, hCv_2c0, hCv_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ hv₀_cd.contDiffOn (subset_univ (closedDisk q Rν₀))
  let C_2c : ℝ := max (Cp_2c * |δ * c| ^ 3) (max (Cu_2c * |ν * c| ^ 3) (Cv_2c * |ν * c| ^ 3))
  refine ⟨C₀ + C_2c, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  have h2 := hC₀ Δt hΔt
  have hRδ_le : |δ * c * Δt| ≤ Rδ₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRν_le : |ν * c * Δt| ≤ Rν₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRδ_cube : |δ * c * Δt| ^ 3 = |δ * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hRν_cube : |ν * c * Δt| ^ 3 = |ν * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hd3 : 0 ≤ |Δt| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hb1 : |step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1 =
          p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt) := by
        dsimp [step, p₀]; rw [eg2DeltaNuStep_def]; ring
      rw [hd, ← Real.norm_eq_abs]
      refine (hCp_2c (δ * c * Δt) hRδ_le).trans ?_
      rw [hRδ_cube, ← mul_assoc]
      have hle : Cp_2c * |δ * c| ^ 3 ≤ C_2c := le_max_left _ _
      exact mul_le_mul_of_nonneg_right hle hd3
    calc |step.1 - p q (t + Δt)|
        ≤ |step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1| +
            |(eg2Step c Δt p₀ u₀ v₀ q).1 - p q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb1 h2.1
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring
  · have hb2 : |step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1 =
          -(u₀ q - twoCirclePointApprox u₀ q (ν * c * Δt)) := by
        dsimp [step, u₀]; rw [eg2DeltaNuStep_def]; ring
      rw [hd, abs_neg, ← Real.norm_eq_abs]
      refine (hCu_2c (ν * c * Δt) hRν_le).trans ?_
      rw [hRν_cube, ← mul_assoc]
      have hle : Cu_2c * |ν * c| ^ 3 ≤ C_2c := (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle hd3
    calc |step.2.1 - u q (t + Δt)|
        ≤ |step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| +
            |(eg2Step c Δt p₀ u₀ v₀ q).2.1 - u q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb2 h2.2.1
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring
  · have hb3 : |step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2 =
          -(v₀ q - twoCirclePointApprox v₀ q (ν * c * Δt)) := by
        dsimp [step, v₀]; rw [eg2DeltaNuStep_def]; ring
      rw [hd, abs_neg, ← Real.norm_eq_abs]
      refine (hCv_2c (ν * c * Δt) hRν_le).trans ?_
      rw [hRν_cube, ← mul_assoc]
      have hle : Cv_2c * |ν * c| ^ 3 ≤ C_2c := (le_max_right _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle hd3
    calc |step.2.2 - v q (t + Δt)|
        ≤ |step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| +
            |(eg2Step c Δt p₀ u₀ v₀ q).2.2 - v q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb3 h2.2.2
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring

/-- **Third-order accuracy (`O(|Δt|³)`) of $\mathrm{EG2}_{\delta,\nu}$ (Section 4, Option 2,
lines 694–709)**: reversing the sign of the two-circle velocity correction preserves third-order
accuracy for all $\delta, \nu \in \mathbb{R}$. -/
theorem exists_eg2DeltaNuOpt2Step_sub_exact_le (δ ν : ℝ) {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2DeltaNuOpt2Step δ ν c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let u₀ : ℝ × ℝ → ℝ := fun z ↦ u z t
  let v₀ : ℝ × ℝ → ℝ := fun z ↦ v z t
  let Rδ₀ : ℝ := |δ * c| * max Δt₀ 0
  let Rν₀ : ℝ := |ν * c| * max Δt₀ 0
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2Step_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨Cp_2c, hCp_2c0, hCp_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ (spatial_slice_contDiff hp t).contDiffOn (subset_univ (closedDisk q Rδ₀))
  obtain ⟨Cu_2c, hCu_2c0, hCu_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ (spatial_slice_contDiff hu t).contDiffOn (subset_univ (closedDisk q Rν₀))
  obtain ⟨Cv_2c, hCv_2c0, hCv_2c⟩ := exists_norm_sub_twoCirclePointApprox_le
    isOpen_univ (spatial_slice_contDiff hv t).contDiffOn (subset_univ (closedDisk q Rν₀))
  let C_2c : ℝ := max (Cp_2c * |δ * c| ^ 3) (max (Cu_2c * |ν * c| ^ 3) (Cv_2c * |ν * c| ^ 3))
  refine ⟨C₀ + C_2c, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  have h2 := hC₀ Δt hΔt
  have hRδ_le : |δ * c * Δt| ≤ Rδ₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRν_le : |ν * c * Δt| ≤ Rν₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRδ_cube : |δ * c * Δt| ^ 3 = |δ * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hRν_cube : |ν * c * Δt| ^ 3 = |ν * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hd3 : 0 ≤ |Δt| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hb1 : |step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1 =
          p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt) := by
        dsimp [step, p₀]; rw [eg2DeltaNuOpt2Step_def]; ring
      rw [hd, ← Real.norm_eq_abs]
      refine (hCp_2c (δ * c * Δt) hRδ_le).trans ?_
      rw [hRδ_cube, ← mul_assoc]
      have hle : Cp_2c * |δ * c| ^ 3 ≤ C_2c := le_max_left _ _
      exact mul_le_mul_of_nonneg_right hle hd3
    calc |step.1 - p q (t + Δt)|
        ≤ |step.1 - (eg2Step c Δt p₀ u₀ v₀ q).1| +
            |(eg2Step c Δt p₀ u₀ v₀ q).1 - p q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb1 h2.1
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring
  · have hb2 : |step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1 =
          u₀ q - twoCirclePointApprox u₀ q (ν * c * Δt) := by
        dsimp [step, u₀]; rw [eg2DeltaNuOpt2Step_def]; ring
      rw [hd, ← Real.norm_eq_abs]
      refine (hCu_2c (ν * c * Δt) hRν_le).trans ?_
      rw [hRν_cube, ← mul_assoc]
      have hle : Cu_2c * |ν * c| ^ 3 ≤ C_2c := (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle hd3
    calc |step.2.1 - u q (t + Δt)|
        ≤ |step.2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| +
            |(eg2Step c Δt p₀ u₀ v₀ q).2.1 - u q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb2 h2.2.1
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring
  · have hb3 : |step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2 =
          v₀ q - twoCirclePointApprox v₀ q (ν * c * Δt) := by
        dsimp [step, v₀]; rw [eg2DeltaNuOpt2Step_def]; ring
      rw [hd, ← Real.norm_eq_abs]
      refine (hCv_2c (ν * c * Δt) hRν_le).trans ?_
      rw [hRν_cube, ← mul_assoc]
      have hle : Cv_2c * |ν * c| ^ 3 ≤ C_2c := (le_max_right _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle hd3
    calc |step.2.2 - v q (t + Δt)|
        ≤ |step.2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| +
            |(eg2Step c Δt p₀ u₀ v₀ q).2.2 - v q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb3 h2.2.2
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring

end ApproximateOperatorAccuracy

end Papers.arxiv_2512_16359
