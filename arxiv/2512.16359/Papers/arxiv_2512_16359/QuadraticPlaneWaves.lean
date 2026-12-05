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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Quadratic Plane-Wave Reproduction by $\mathrm{EG}^{\mathrm{quad}}$ (Section 3)

Formalization of the Section 3 analytical accuracy analysis (`\label{sec:EGquadra}`, lines
541–623) of Porfetye, Tang, Chu, Helzel, and Lukáčová-Medvid'ová (`arXiv:2512.16359v1`):

1. **One-Sided Quadratic Riemann Problem**:
   - `quadRiemannDataX` and `quadRiemannExactX`: one-sided $x$-quadratic Riemann initial data
     $(p^R x^2, u^R x^2, 0)$ for $x > 0$ and $(0, 0, 0)$ for $x \le 0$, together with its exact
     piecewise-quadratic solution across all three characteristic regions $x > ct$, $-ct < x < ct$,
     and $x < -ct$.
   - `isClassicalAcousticSolOn_quadRiemannExactX_right`,
     `isClassicalAcousticSolOn_quadRiemannExactX_middle`, and
     `isClassicalAcousticSolOn_quadRiemannExactX_left`: verification that `quadRiemannExactX` is a
     classical solution of the 2D acoustic system in every sector.
   - `circleIntegral_quadRiemannDataX_p` and `circleIntegral_quadRiemannDataX_u_cos`: exact
     analytical evaluation of the Mach-cone circle integrals
     $\frac{1}{\pi}\int_0^{2\pi} p(\mathbf{Q}(\theta))\,\mathrm{d}\theta = \frac{1}{2}R^2 p^R$ and
     $\frac{1}{\pi}\int_0^{2\pi} u(\mathbf{Q}(\theta))\cos\theta\,\mathrm{d}\theta =
       \frac{4}{3\pi}R^2 u^R$.
   - `egQuadStep_quadRiemannDataX_at_zero`: exact reproduction of `quadRiemannExactX` at the
     interface $x = 0$ by one step of `egQuadStep` (`\label{eq:phiP}`–`\label{eq:vP}`).
2. **Global Smooth Quadratic Plane Waves**:
   - `smoothQuadWaveX` and `smoothQuadWaveY`: exact global quadratic plane waves in the $x$- and
     $y$-directions (`isClassicalAcousticSol_smoothQuadWaveX`,
     `isClassicalAcousticSol_smoothQuadWaveY`).
   - `egQuadStep_smoothQuadWaveX` and `egQuadStep_smoothQuadWaveY`: exact reproduction of
     arbitrary global quadratic plane waves by `egQuadStep`.

## Main declarations

- `quadRiemannDataX`, `quadRiemannExactX`, `quadRiemannExactX_at_zero`.
- `isClassicalAcousticSolOn_quadRiemannExactX_right`,
  `isClassicalAcousticSolOn_quadRiemannExactX_middle`,
  `isClassicalAcousticSolOn_quadRiemannExactX_left`.
- `circleIntegral_quadRiemannDataX_p`, `circleIntegral_quadRiemannDataX_u_cos`,
  `egQuadStep_quadRiemannDataX_at_zero`.
- `smoothQuadWaveX`, `smoothQuadWaveY`, `isClassicalAcousticSol_smoothQuadWaveX`,
  `isClassicalAcousticSol_smoothQuadWaveY`, `egQuadStep_smoothQuadWaveX`,
  `egQuadStep_smoothQuadWaveY`.

## Source correspondence

- `Active_Flux.tex`:
  - Section 3 (`\label{sec:EGquadra}`, lines 541–623), `\label{exact-solution-q}` (lines 559–575).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Quadrature Set
open scoped Real

namespace Papers.arxiv_2512_16359

/-! ### 1. One-Sided Quadratic Riemann Waves and Circle Integrals (Section 3) -/

section OneSidedQuadraticWaves

/-- One-sided $x$-quadratic Riemann initial data (Section 3, lines 541–557):
$(p, u, v)(x, y, 0) = (p^R x^2, u^R x^2, 0)$ for $x > 0$ and $(0, 0, 0)$ for $x \le 0$. -/
def quadRiemannDataX (pR uR : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (if 0 < q.1 then pR * q.1 ^ 2 else 0,
   if 0 < q.1 then uR * q.1 ^ 2 else 0,
   0)

/-- Exact piecewise-quadratic acoustic solution (`\label{exact-solution-q}`, lines 559–575) for
the one-sided quadratic Riemann data `quadRiemannDataX pR uR` with sound speed $c > 0$. -/
def quadRiemannExactX (c pR uR : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let p :=
    if c * t < q.1 then pR * (q.1 ^ 2 + c ^ 2 * t ^ 2) - 2 * uR * q.1 * c * t
    else if -(c * t) < q.1 then (1 / 2 : ℝ) * (pR - uR) * (q.1 + c * t) ^ 2
    else 0
  let u :=
    if c * t < q.1 then uR * (q.1 ^ 2 + c ^ 2 * t ^ 2) - 2 * pR * q.1 * c * t
    else if -(c * t) < q.1 then (1 / 2 : ℝ) * (uR - pR) * (q.1 + c * t) ^ 2
    else 0
  (p, u, 0)

/-- At the interface $x = 0$ and time $\Delta t > 0$ (with $c > 0$), the exact one-sided quadratic
solution takes the values
$p(0, y, \Delta t) = \frac{1}{2}(p^R - u^R)(c\Delta t)^2$,
$u(0, y, \Delta t) = \frac{1}{2}(u^R - p^R)(c\Delta t)^2$, and $v(0, y, \Delta t) = 0$. -/
theorem quadRiemannExactX_at_zero {c Δt : ℝ} (hc : 0 < c) (hdt : 0 < Δt) (pR uR y : ℝ) :
    quadRiemannExactX c pR uR (0, y) Δt =
      ((1 / 2 : ℝ) * (pR - uR) * (c * Δt) ^ 2,
       (1 / 2 : ℝ) * (uR - pR) * (c * Δt) ^ 2,
       0) := by
  have hct : 0 < c * Δt := mul_pos hc hdt
  have h1 : ¬ (c * Δt < 0) := not_lt.mpr hct.le
  have h2 : -(c * Δt) < 0 := neg_lt_zero.mpr hct
  simp [quadRiemannExactX, h1, h2]

private lemma isClassicalAcousticSolOn_congr_open {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U) {c : ℝ}
    {p u v p' u' v' : ℝ × ℝ → ℝ → ℝ}
    (hp : ∀ q t, (q, t) ∈ U → p q t = p' q t)
    (hu : ∀ q t, (q, t) ∈ U → u q t = u' q t)
    (hv : ∀ q t, (q, t) ∈ U → v q t = v' q t)
    (hsol : IsClassicalAcousticSolOn U c p' u' v') :
    IsClassicalAcousticSolOn U c p u v := by
  have hx : ∀ {f g : ℝ × ℝ → ℝ → ℝ} (q : ℝ × ℝ) (t : ℝ),
      (∀ q' t', (q', t') ∈ U → f q' t' = g q' t') → (q, t) ∈ U →
      (fun x : ℝ ↦ f (x, q.2) t) =ᶠ[nhds q.1] (fun x : ℝ ↦ g (x, q.2) t) :=
    fun q t hfg hqt ↦ Filter.eventuallyEq_of_mem
      ((hU.preimage (by fun_prop : Continuous fun x : ℝ ↦ ((x, q.2), t))).mem_nhds hqt)
      fun x hx' ↦ hfg (x, q.2) t hx'
  have hy : ∀ {f g : ℝ × ℝ → ℝ → ℝ} (q : ℝ × ℝ) (t : ℝ),
      (∀ q' t', (q', t') ∈ U → f q' t' = g q' t') → (q, t) ∈ U →
      (fun y : ℝ ↦ f (q.1, y) t) =ᶠ[nhds q.2] (fun y : ℝ ↦ g (q.1, y) t) :=
    fun q t hfg hqt ↦ Filter.eventuallyEq_of_mem
      ((hU.preimage (by fun_prop : Continuous fun y : ℝ ↦ ((q.1, y), t))).mem_nhds hqt)
      fun y hy' ↦ hfg (q.1, y) t hy'
  have ht : ∀ {f g : ℝ × ℝ → ℝ → ℝ} (q : ℝ × ℝ) (t : ℝ),
      (∀ q' t', (q', t') ∈ U → f q' t' = g q' t') → (q, t) ∈ U →
      (fun τ : ℝ ↦ f q τ) =ᶠ[nhds t] (fun τ : ℝ ↦ g q τ) :=
    fun q t hfg hqt ↦ Filter.eventuallyEq_of_mem
      ((hU.preimage (by fun_prop : Continuous fun τ : ℝ ↦ (q, τ))).mem_nhds hqt)
      fun τ hτ' ↦ hfg q τ hτ'
  exact
    { diff_p_x := fun q t hqt ↦ (hsol.diff_p_x q t hqt).congr_of_eventuallyEq (hx q t hp hqt)
      diff_p_y := fun q t hqt ↦ (hsol.diff_p_y q t hqt).congr_of_eventuallyEq (hy q t hp hqt)
      diff_p_t := fun q t hqt ↦ (hsol.diff_p_t q t hqt).congr_of_eventuallyEq (ht q t hp hqt)
      diff_u_x := fun q t hqt ↦ (hsol.diff_u_x q t hqt).congr_of_eventuallyEq (hx q t hu hqt)
      diff_u_y := fun q t hqt ↦ (hsol.diff_u_y q t hqt).congr_of_eventuallyEq (hy q t hu hqt)
      diff_u_t := fun q t hqt ↦ (hsol.diff_u_t q t hqt).congr_of_eventuallyEq (ht q t hu hqt)
      diff_v_x := fun q t hqt ↦ (hsol.diff_v_x q t hqt).congr_of_eventuallyEq (hx q t hv hqt)
      diff_v_y := fun q t hqt ↦ (hsol.diff_v_y q t hqt).congr_of_eventuallyEq (hy q t hv hqt)
      diff_v_t := fun q t hqt ↦ (hsol.diff_v_t q t hqt).congr_of_eventuallyEq (ht q t hv hqt)
      eq_p := fun q t hqt ↦ by
        rw [pdT_def, pdX_def, pdY_def, (ht q t hp hqt).deriv_eq, (hx q t hu hqt).deriv_eq,
          (hy q t hv hqt).deriv_eq]
        simpa only [pdT_def, pdX_def, pdY_def] using hsol.eq_p q t hqt
      eq_u := fun q t hqt ↦ by
        rw [pdT_def, pdX_def, (ht q t hu hqt).deriv_eq, (hx q t hp hqt).deriv_eq]
        simpa only [pdT_def, pdX_def] using hsol.eq_u q t hqt
      eq_v := fun q t hqt ↦ by
        rw [pdT_def, pdY_def, (ht q t hv hqt).deriv_eq, (hy q t hp hqt).deriv_eq]
        simpa only [pdT_def, pdY_def] using hsol.eq_v q t hqt }

/-- In the right sector $x > c t$, `quadRiemannExactX` is a classical solution of the 2D acoustic
equations. -/
theorem isClassicalAcousticSolOn_quadRiemannExactX_right (c pR uR : ℝ) :
    IsClassicalAcousticSolOn {z : (ℝ × ℝ) × ℝ | c * z.2 < z.1.1} c
      (fun q t ↦ (quadRiemannExactX c pR uR q t).1)
      (fun q t ↦ (quadRiemannExactX c pR uR q t).2.1)
      (fun q t ↦ (quadRiemannExactX c pR uR q t).2.2) := by
  refine isClassicalAcousticSolOn_congr_open (isOpen_lt (by fun_prop) (by fun_prop))
    (p' := fun q τ ↦ pR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * uR * q.1 * c * τ)
    (u' := fun q τ ↦ uR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * pR * q.1 * c * τ)
    (v' := fun _ _ ↦ 0)
    (fun q t h ↦ by
      simp only [Set.mem_ofPred_eq] at h
      simp [quadRiemannExactX, h])
    (fun q t h ↦ by
      simp only [Set.mem_ofPred_eq] at h
      simp [quadRiemannExactX, h])
    (fun _ _ _ ↦ rfl)
    { diff_p_x := fun _ _ _ ↦ by fun_prop
      diff_p_y := fun _ _ _ ↦ by fun_prop
      diff_p_t := fun _ _ _ ↦ by fun_prop
      diff_u_x := fun _ _ _ ↦ by fun_prop
      diff_u_y := fun _ _ _ ↦ by fun_prop
      diff_u_t := fun _ _ _ ↦ by fun_prop
      diff_v_x := fun _ _ _ ↦ by fun_prop
      diff_v_y := fun _ _ _ ↦ by fun_prop
      diff_v_t := fun _ _ _ ↦ by fun_prop
      eq_p := fun q t _ ↦ by
        have hpt : pdT (fun q τ ↦ pR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * uR * q.1 * c * τ) q t =
            2 * pR * c ^ 2 * t - 2 * uR * q.1 * c := by
          rw [pdT_def]
          have hd : HasDerivAt (fun τ : ℝ ↦ pR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * uR * q.1 * c * τ)
              (pR * (0 + c ^ 2 * (↑2 * t ^ (2 - 1))) - 2 * uR * q.1 * c * 1) t := by
            convert (((hasDerivAt_const t (q.1 ^ 2)).add
              ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).const_mul pR).sub
              ((hasDerivAt_id t).const_mul (2 * uR * q.1 * c)) using 1
            ext _; simp
          rw [hd.deriv]; norm_num; ring
        have hux : pdX (fun q τ ↦ uR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * pR * q.1 * c * τ) q t =
            2 * uR * q.1 - 2 * pR * c * t := by
          rw [pdX_def]
          have hd : HasDerivAt (fun x : ℝ ↦ uR * ((x, q.2).1 ^ 2 + c ^ 2 * t ^ 2) -
              2 * pR * (x, q.2).1 * c * t)
              (uR * (↑2 * q.1 ^ (2 - 1)) - 2 * pR * 1 * c * t) q.1 := by
            convert (((hasDerivAt_pow 2 q.1).add_const (c ^ 2 * t ^ 2)).const_mul uR).sub
              ((((hasDerivAt_id q.1).const_mul (2 * pR)).mul_const c).mul_const t) using 1
            ext _; simp
          rw [hd.deriv]; norm_num; ring
        have hvy : pdY (fun _ _ ↦ (0 : ℝ)) q t = 0 := by simp [pdY_def]
        rw [hpt, hux, hvy]; ring
      eq_u := fun q t _ ↦ by
        have hut : pdT (fun q τ ↦ uR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * pR * q.1 * c * τ) q t =
            2 * uR * c ^ 2 * t - 2 * pR * q.1 * c := by
          rw [pdT_def]
          have hd : HasDerivAt (fun τ : ℝ ↦ uR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * pR * q.1 * c * τ)
              (uR * (0 + c ^ 2 * (↑2 * t ^ (2 - 1))) - 2 * pR * q.1 * c * 1) t := by
            convert (((hasDerivAt_const t (q.1 ^ 2)).add
              ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).const_mul uR).sub
              ((hasDerivAt_id t).const_mul (2 * pR * q.1 * c)) using 1
            ext _; simp
          rw [hd.deriv]; norm_num; ring
        have hpx : pdX (fun q τ ↦ pR * (q.1 ^ 2 + c ^ 2 * τ ^ 2) - 2 * uR * q.1 * c * τ) q t =
            2 * pR * q.1 - 2 * uR * c * t := by
          rw [pdX_def]
          have hd : HasDerivAt (fun x : ℝ ↦ pR * ((x, q.2).1 ^ 2 + c ^ 2 * t ^ 2) -
              2 * uR * (x, q.2).1 * c * t)
              (pR * (↑2 * q.1 ^ (2 - 1)) - 2 * uR * 1 * c * t) q.1 := by
            convert (((hasDerivAt_pow 2 q.1).add_const (c ^ 2 * t ^ 2)).const_mul pR).sub
              ((((hasDerivAt_id q.1).const_mul (2 * uR)).mul_const c).mul_const t) using 1
            ext _; simp
          rw [hd.deriv]; norm_num; ring
        rw [hut, hpx]; ring
      eq_v := fun _ _ _ ↦ by simp [pdT_def, pdY_def] }

/-- In the characteristic fan $-c t < x < c t$, `quadRiemannExactX` is a classical solution of
the 2D acoustic equations. -/
theorem isClassicalAcousticSolOn_quadRiemannExactX_middle (c pR uR : ℝ) :
    IsClassicalAcousticSolOn {z : (ℝ × ℝ) × ℝ | -(c * z.2) < z.1.1 ∧ z.1.1 < c * z.2} c
      (fun q t ↦ (quadRiemannExactX c pR uR q t).1)
      (fun q t ↦ (quadRiemannExactX c pR uR q t).2.1)
      (fun q t ↦ (quadRiemannExactX c pR uR q t).2.2) := by
  refine isClassicalAcousticSolOn_congr_open
    ((isOpen_lt (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ -(c * z.2))
      (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ z.1.1)).inter
      (isOpen_lt (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ z.1.1)
        (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ c * z.2)))
    (p' := fun q τ ↦ (1 / 2 : ℝ) * (pR - uR) * (q.1 + c * τ) ^ 2)
    (u' := fun q τ ↦ (1 / 2 : ℝ) * (uR - pR) * (q.1 + c * τ) ^ 2)
    (v' := fun _ _ ↦ 0)
    (fun q t h ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      have hnot : ¬ (c * t < q.1) := not_lt.mpr h.2.le
      simp [quadRiemannExactX, hnot, h.1])
    (fun q t h ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      have hnot : ¬ (c * t < q.1) := not_lt.mpr h.2.le
      simp [quadRiemannExactX, hnot, h.1])
    (fun _ _ _ ↦ rfl)
    { diff_p_x := fun _ _ _ ↦ by fun_prop
      diff_p_y := fun _ _ _ ↦ by fun_prop
      diff_p_t := fun _ _ _ ↦ by fun_prop
      diff_u_x := fun _ _ _ ↦ by fun_prop
      diff_u_y := fun _ _ _ ↦ by fun_prop
      diff_u_t := fun _ _ _ ↦ by fun_prop
      diff_v_x := fun _ _ _ ↦ by fun_prop
      diff_v_y := fun _ _ _ ↦ by fun_prop
      diff_v_t := fun _ _ _ ↦ by fun_prop
      eq_p := fun q t _ ↦ by
        have hpt : pdT (fun q τ ↦ (1 / 2 : ℝ) * (pR - uR) * (q.1 + c * τ) ^ 2) q t =
            c * (pR - uR) * (q.1 + c * t) := by
          rw [pdT_def]
          have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (pR - uR) * (q.1 + c * τ) ^ 2)
              ((1 / 2 : ℝ) * (pR - uR) * (2 * (q.1 + c * t) * (c * 1))) t := by
            simpa using ((hasDerivAt_pow 2 (q.1 + c * t)).comp t
              ((hasDerivAt_id t).const_mul c |>.const_add q.1)).const_mul
              ((1 / 2 : ℝ) * (pR - uR))
          rw [hd.deriv]; ring
        have hux : pdX (fun q τ ↦ (1 / 2 : ℝ) * (uR - pR) * (q.1 + c * τ) ^ 2) q t =
            (uR - pR) * (q.1 + c * t) := by
          rw [pdX_def]
          have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (uR - pR) * ((x, q.2).1 + c * t) ^ 2)
              ((1 / 2 : ℝ) * (uR - pR) * (2 * (q.1 + c * t) * 1)) q.1 := by
            simpa using ((hasDerivAt_pow 2 (q.1 + c * t)).comp q.1
              ((hasDerivAt_id q.1).add_const (c * t))).const_mul
              ((1 / 2 : ℝ) * (uR - pR))
          rw [hd.deriv]; ring
        have hvy : pdY (fun _ _ ↦ (0 : ℝ)) q t = 0 := by simp [pdY_def]
        rw [hpt, hux, hvy]; ring
      eq_u := fun q t _ ↦ by
        have hut : pdT (fun q τ ↦ (1 / 2 : ℝ) * (uR - pR) * (q.1 + c * τ) ^ 2) q t =
            c * (uR - pR) * (q.1 + c * t) := by
          rw [pdT_def]
          have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (uR - pR) * (q.1 + c * τ) ^ 2)
              ((1 / 2 : ℝ) * (uR - pR) * (2 * (q.1 + c * t) * (c * 1))) t := by
            simpa using ((hasDerivAt_pow 2 (q.1 + c * t)).comp t
              ((hasDerivAt_id t).const_mul c |>.const_add q.1)).const_mul
              ((1 / 2 : ℝ) * (uR - pR))
          rw [hd.deriv]; ring
        have hpx : pdX (fun q τ ↦ (1 / 2 : ℝ) * (pR - uR) * (q.1 + c * τ) ^ 2) q t =
            (pR - uR) * (q.1 + c * t) := by
          rw [pdX_def]
          have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (pR - uR) * ((x, q.2).1 + c * t) ^ 2)
              ((1 / 2 : ℝ) * (pR - uR) * (2 * (q.1 + c * t) * 1)) q.1 := by
            simpa using ((hasDerivAt_pow 2 (q.1 + c * t)).comp q.1
              ((hasDerivAt_id q.1).add_const (c * t))).const_mul
              ((1 / 2 : ℝ) * (pR - uR))
          rw [hd.deriv]; ring
        rw [hut, hpx]; ring
      eq_v := fun _ _ _ ↦ by simp [pdT_def, pdY_def] }

/-- In the left quiescent region $x < -c t$ (with $c t > 0$), `quadRiemannExactX` is identically
zero and hence a classical solution of the 2D acoustic equations. -/
theorem isClassicalAcousticSolOn_quadRiemannExactX_left (c pR uR : ℝ) :
    IsClassicalAcousticSolOn {z : (ℝ × ℝ) × ℝ | 0 < c * z.2 ∧ z.1.1 < -(c * z.2)} c
      (fun q t ↦ (quadRiemannExactX c pR uR q t).1)
      (fun q t ↦ (quadRiemannExactX c pR uR q t).2.1)
      (fun q t ↦ (quadRiemannExactX c pR uR q t).2.2) := by
  refine isClassicalAcousticSolOn_congr_open
    ((isOpen_lt (by fun_prop : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ))
      (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ c * z.2)).inter
      (isOpen_lt (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ z.1.1)
        (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ ↦ -(c * z.2))))
    (p' := fun _ _ ↦ 0)
    (u' := fun _ _ ↦ 0)
    (v' := fun _ _ ↦ 0)
    (fun q t h ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      have h1 : ¬ (c * t < q.1) := not_lt.mpr (by linarith)
      have h2 : ¬ (-(c * t) < q.1) := not_lt.mpr h.2.le
      simp [quadRiemannExactX, h1, h2])
    (fun q t h ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      have h1 : ¬ (c * t < q.1) := not_lt.mpr (by linarith)
      have h2 : ¬ (-(c * t) < q.1) := not_lt.mpr h.2.le
      simp [quadRiemannExactX, h1, h2])
    (fun _ _ _ ↦ rfl)
    { diff_p_x := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_y := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_t := fun _ _ _ ↦ differentiableAt_const 0
      diff_u_x := fun _ _ _ ↦ differentiableAt_const 0
      diff_u_y := fun _ _ _ ↦ differentiableAt_const 0
      diff_u_t := fun _ _ _ ↦ differentiableAt_const 0
      diff_v_x := fun _ _ _ ↦ differentiableAt_const 0
      diff_v_y := fun _ _ _ ↦ differentiableAt_const 0
      diff_v_t := fun _ _ _ ↦ differentiableAt_const 0
      eq_p := fun _ _ _ ↦ by simp [pdT_def, pdX_def, pdY_def]
      eq_u := fun _ _ _ ↦ by simp [pdT_def, pdX_def]
      eq_v := fun _ _ _ ↦ by simp [pdT_def, pdY_def] }

private lemma integral_cos_sq_half_circle :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2) +
      (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi / 2 := by
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2) = Real.pi / 4 := by
    have h := integral_cos_sq (a := 0) (b := Real.pi / 2)
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, sub_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two] at h
    linarith
  have h2 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi / 4 := by
    have h := integral_cos_sq (a := 3 * Real.pi / 2) (b := 2 * Real.pi)
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    rw [Real.sin_two_pi, hs3, hc3] at h
    linarith
  linarith

private lemma integral_cos_cube_half_circle :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 3) +
      (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ ^ 3) = 4 / 3 := by
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.sin t - Real.sin t ^ 3 / 3) (Real.cos θ ^ 3) θ := fun θ ↦ by
    have hd := (Real.hasDerivAt_sin θ).sub
      (((Real.hasDerivAt_sin θ).pow 3).div_const 3)
    have hval : Real.cos θ - 3 * Real.sin θ ^ 2 * Real.cos θ / 3 = Real.cos θ ^ 3 := by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      calc Real.cos θ - 3 * Real.sin θ ^ 2 * Real.cos θ / 3
          = Real.cos θ * (1 - Real.sin θ ^ 2) := by ring
        _ = Real.cos θ ^ 3 := by rw [hsc]; ring
    exact hval ▸ hd
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 3) = 2 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      ((Real.continuous_cos.pow 3).intervalIntegrable _ _)]
    simp only [Real.sin_pi_div_two, Real.sin_zero]; norm_num
  have h2 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ ^ 3) = 2 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      ((Real.continuous_cos.pow 3).intervalIntegrable _ _)]
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [Real.sin_two_pi, hs3]; norm_num
  linarith

private lemma integral_cos_sq_quad_half_circle :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2)) +
      (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi),
        Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2)) = Real.pi / 2 := by
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦
        (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * Real.sin t * Real.cos t ^ 3 +
          (1 / 2 : ℝ) * Real.sin t * Real.cos t)
        (Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2)) θ := fun θ ↦ by
    have hd0 := (((hasDerivAt_id θ).const_mul (1 / 2 : ℝ)).add
      (((Real.hasDerivAt_sin θ).const_mul (1 / 2 : ℝ)).mul
        ((Real.hasDerivAt_cos θ).pow 3))).add
      (((Real.hasDerivAt_sin θ).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_cos θ))
    have hd1 : HasDerivAt (fun t : ℝ ↦
        (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * Real.sin t * Real.cos t ^ 3 +
          (1 / 2 : ℝ) * Real.sin t * Real.cos t)
        ((1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) * Real.cos θ * (Real.cos ^ 3) θ +
          (1 / 2 : ℝ) * Real.sin θ * (↑3 * Real.cos θ ^ (3 - 1) * -Real.sin θ)) +
          ((1 / 2 : ℝ) * Real.cos θ * Real.cos θ +
          (1 / 2 : ℝ) * Real.sin θ * -Real.sin θ)) θ :=
      hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hval : (1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) * Real.cos θ * (Real.cos ^ 3) θ +
        (1 / 2 : ℝ) * Real.sin θ * (↑3 * Real.cos θ ^ (3 - 1) * -Real.sin θ)) +
        ((1 / 2 : ℝ) * Real.cos θ * Real.cos θ +
        (1 / 2 : ℝ) * Real.sin θ * -Real.sin θ) =
        Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2) := by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      change (1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) * Real.cos θ * Real.cos θ ^ 3 +
          (1 / 2 : ℝ) * Real.sin θ * (3 * Real.cos θ ^ 2 * -Real.sin θ)) +
          ((1 / 2 : ℝ) * Real.cos θ * Real.cos θ +
          (1 / 2 : ℝ) * Real.sin θ * -Real.sin θ) =
          Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2)
      calc (1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) * Real.cos θ * Real.cos θ ^ 3 +
            (1 / 2 : ℝ) * Real.sin θ * (3 * Real.cos θ ^ 2 * -Real.sin θ)) +
            ((1 / 2 : ℝ) * Real.cos θ * Real.cos θ +
            (1 / 2 : ℝ) * Real.sin θ * -Real.sin θ)
          = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos θ ^ 4 + (1 / 2 : ℝ) * Real.cos θ ^ 2 -
              ((3 / 2 : ℝ) * Real.cos θ ^ 2 + (1 / 2 : ℝ)) * Real.sin θ ^ 2 := by ring
        _ = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos θ ^ 4 + (1 / 2 : ℝ) * Real.cos θ ^ 2 -
              ((3 / 2 : ℝ) * Real.cos θ ^ 2 + (1 / 2 : ℝ)) * (1 - Real.cos θ ^ 2) := by rw [hsc]
        _ = Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2) := by ring
    exact hval ▸ hd1
  have hcont : Continuous fun θ : ℝ ↦ Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2) := by
    fun_prop
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2)) = Real.pi / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      (hcont.intervalIntegrable _ _)]
    simp only [Real.sin_zero, Real.cos_pi_div_two]; ring
  have h2 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi),
      Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 / 2)) = Real.pi / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      (hcont.intervalIntegrable _ _)]
    have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    rw [Real.sin_two_pi, hc3]; ring
  linarith

private lemma integral_one_sided_right_half {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ)
    (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (if 0 < R * Real.cos θ then R ^ 2 * Real.cos θ ^ 2 else 0) * g θ) =
      R ^ 2 * ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g θ) +
        (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ ^ 2 * g θ)) := by
  let F : ℝ → ℝ := fun θ ↦ (if 0 < R * Real.cos θ then R ^ 2 * Real.cos θ ^ 2 else 0) * g θ
  have hF_meas : AEStronglyMeasurable F volume := by
    have hm : MeasurableSet {θ : ℝ | 0 < R * Real.cos θ} :=
      isOpen_lt continuous_const (continuous_const.mul Real.continuous_cos) |>.measurableSet
    exact (((continuous_const.mul (Real.continuous_cos.pow 2)).aestronglyMeasurable.piecewise
      hm.nullMeasurableSet aestronglyMeasurable_const).mul hg.aestronglyMeasurable)
  have hF_bd : ∀ θ : ℝ, ‖F θ‖ ≤ R ^ 2 * |g θ| := fun θ ↦ by
    rw [Real.norm_eq_abs]
    dsimp [F]
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R),
        abs_of_nonneg (sq_nonneg (Real.cos θ))]
      have hcos : Real.cos θ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg R) hcos) (abs_nonneg _)
    · rw [zero_mul, abs_zero]
      exact mul_nonneg (sq_nonneg R) (abs_nonneg _)
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hg.abs).intervalIntegrable 0 (2 * Real.pi)).mono_fun' hF_meas.restrict
      (Filter.Eventually.of_forall hF_bd)
  have hpi_le1 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi_le2 : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi_le3 : 3 * Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hF_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      IntervalIntegrable F volume a b := fun a b ha hab hb ↦
    hF_int.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact Set.Icc_subset_Icc ha hb)
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_sub 0 (3 * Real.pi / 2) le_rfl (hpi_le1.trans hpi_le2) hpi_le3)
        (hF_sub (3 * Real.pi / 2) (2 * Real.pi) (hpi_le1.trans hpi_le2) hpi_le3 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hF_sub 0 (Real.pi / 2) le_rfl hpi_le1 (hpi_le2.trans hpi_le3))
        (hF_sub (Real.pi / 2) (3 * Real.pi / 2) hpi_le1 hpi_le2 hpi_le3)]
  have hseg1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), F θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), R ^ 2 * (Real.cos θ ^ 2 * g θ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le hpi_le1] at hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · simp [F, Real.cos_pi_div_two]
    · have hcos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩
      have hpos : 0 < R * Real.cos θ := mul_pos hR hcos
      simp only [F, hpos, ↓reduceIte]; ring
  have hseg2 : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), F θ) = 0 := by
    have hzero : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), F θ) =
        ∫ _θ in (Real.pi / 2)..(3 * Real.pi / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
      rw [Set.uIoc_of_le hpi_le2] at hθ
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · simp [F, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two]
      · have hcos : Real.cos θ < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith)
        have hneg : ¬ (0 < R * Real.cos θ) :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hR.le hcos.le)
        simp [F, hneg]
    rw [hzero, intervalIntegral.integral_zero]
  have hseg3 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), F θ) =
      ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), R ^ 2 * (Real.cos θ ^ 2 * g θ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le hpi_le3] at hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have hpos : 0 < R * Real.cos (2 * Real.pi) := by simpa using hR
      simp only [F, hpos, ↓reduceIte]; ring
    · have hcos : 0 < Real.cos θ := by
        have hper : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
          rw [← Real.cos_add_two_pi (θ - 2 * Real.pi)]; ring_nf
        rw [hper]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith⟩
      have hpos : 0 < R * Real.cos θ := mul_pos hR hcos
      simp only [F, hpos, ↓reduceIte]; ring
  rw [hseg1, hseg2, hseg3, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- **Circle integral of pressure on one-sided quadratic Riemann data (Section 3,
line 584)**:
$$\frac{1}{\pi}\int_0^{2\pi} p(\mathbf{Q}(\theta))\,\mathrm{d}\theta =
  \frac{1}{2}(c\Delta t)^2 p^R.$$ -/
theorem circleIntegral_quadRiemannDataX_p {R : ℝ} (hR : 0 < R) (pR uR y : ℝ) :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (quadRiemannDataX pR uR (circlePoint (0, y) R θ)).1 = (1 / 2 : ℝ) * R ^ 2 * pR := by
  have hfun : ∀ θ : ℝ, (quadRiemannDataX pR uR (circlePoint (0, y) R θ)).1 =
      pR * ((if 0 < R * Real.cos θ then R ^ 2 * Real.cos θ ^ 2 else 0) * 1) := fun θ ↦ by
    by_cases h : 0 < R * Real.cos θ
    · dsimp [quadRiemannDataX, circlePoint_def]
      split_ifs with h'
      · ring
      · exfalso; exact h' (by linarith only [h])
    · dsimp [quadRiemannDataX, circlePoint_def]
      split_ifs with h'
      · exfalso; exact h (by linarith only [h'])
      · ring
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  rw [integral_one_sided_right_half hR (fun _ ↦ 1) continuous_const]
  simp only [mul_one, integral_cos_sq_half_circle]
  field_simp [Real.pi_ne_zero]

/-- **Circle integral of $u \cos\theta$ on one-sided quadratic Riemann data (Section 3,
line 585)**:
$$\frac{1}{\pi}\int_0^{2\pi} u(\mathbf{Q}(\theta))\cos\theta\,\mathrm{d}\theta =
  \frac{4}{3\pi}(c\Delta t)^2 u^R.$$ -/
theorem circleIntegral_quadRiemannDataX_u_cos {R : ℝ} (hR : 0 < R) (pR uR y : ℝ) :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (quadRiemannDataX pR uR (circlePoint (0, y) R θ)).2.1 * Real.cos θ =
      (4 / (3 * Real.pi)) * R ^ 2 * uR := by
  have hfun : ∀ θ : ℝ,
      (quadRiemannDataX pR uR (circlePoint (0, y) R θ)).2.1 * Real.cos θ =
      uR * ((if 0 < R * Real.cos θ then R ^ 2 * Real.cos θ ^ 2 else 0) * Real.cos θ) := fun θ ↦ by
    by_cases h : 0 < R * Real.cos θ
    · simp [quadRiemannDataX, circlePoint_def, h]; ring
    · simp [quadRiemannDataX, circlePoint_def, h]
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  rw [integral_one_sided_right_half hR Real.cos Real.continuous_cos]
  have hpow : ∀ θ : ℝ, Real.cos θ ^ 2 * Real.cos θ = Real.cos θ ^ 3 := fun θ ↦ by ring
  simp_rw [hpow, integral_cos_cube_half_circle]
  field_simp [Real.pi_ne_zero]

/-- **Exactness of $\mathrm{EG}^{\mathrm{quad}}$ on one-sided quadratic Riemann initial data
(Section 3, lines 580–623)**: for $c > 0$, $\Delta t > 0$, and any $p^R, u^R, y \in \mathbb{R}$,
one step of `egQuadStep` at the discontinuity interface $(0, y)$ reproduces the exact
piecewise-quadratic solution `quadRiemannExactX c pR uR (0, y) Δt` with zero error. -/
theorem egQuadStep_quadRiemannDataX_at_zero {c Δt : ℝ} (hc : 0 < c) (hdt : 0 < Δt)
    (pR uR y : ℝ) :
    let d := quadRiemannDataX pR uR
    egQuadStep c Δt (fun z ↦ (d z).1) (fun z ↦ (d z).2.1) (fun z ↦ (d z).2.2) (0, y) =
      quadRiemannExactX c pR uR (0, y) Δt := by
  intro d
  have hR : 0 < c * Δt := mul_pos hc hdt
  set R : ℝ := c * Δt
  have hp_int := circleIntegral_quadRiemannDataX_p hR pR uR y
  have hu_int : (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (d (circlePoint (0, y) R θ)).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) =
      (1 / 2 : ℝ) * R ^ 2 * uR := by
    have hfun : ∀ θ : ℝ,
        (d (circlePoint (0, y) R θ)).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) =
        uR * ((if 0 < R * Real.cos θ then R ^ 2 * Real.cos θ ^ 2 else 0) *
          (2 * Real.cos θ ^ 2 - 1 / 2)) := fun θ ↦ by
      by_cases h : 0 < R * Real.cos θ
      · simp [d, quadRiemannDataX, circlePoint_def, h]; ring
      · simp [d, quadRiemannDataX, circlePoint_def, h]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    rw [integral_one_sided_right_half hR (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2)
      ((Real.continuous_cos.pow 2).const_mul 2 |>.sub continuous_const),
      integral_cos_sq_quad_half_circle]
    field_simp [Real.pi_ne_zero]
  have hv_int : (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * (d (circlePoint (0, y) R θ)).2.1 * Real.sin θ * Real.cos θ = 0 := by
    have hfun : ∀ θ : ℝ,
        2 * (d (circlePoint (0, y) R θ)).2.1 * Real.sin θ * Real.cos θ =
        uR * ((if 0 < R * Real.cos θ then R ^ 2 * Real.cos θ ^ 2 else 0) *
          (2 * Real.sin θ * Real.cos θ)) := fun θ ↦ by
      by_cases h : 0 < R * Real.cos θ
      · simp [d, quadRiemannDataX, circlePoint_def, h]; ring
      · simp [d, quadRiemannDataX, circlePoint_def, h]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    rw [integral_one_sided_right_half hR (fun θ ↦ 2 * Real.sin θ * Real.cos θ)
      ((Real.continuous_sin.const_mul 2).mul Real.continuous_cos)]
    have hderiv : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.cos t ^ 4)
          (Real.cos θ ^ 2 * (2 * Real.sin θ * Real.cos θ)) θ := fun θ ↦ by
      have hd0 := ((Real.hasDerivAt_cos θ).pow 4).const_mul (-(1 / 2 : ℝ))
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.cos t ^ 4)
          (-(1 / 2 : ℝ) * (↑4 * Real.cos θ ^ (4 - 1) * -Real.sin θ)) θ :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hval : -(1 / 2 : ℝ) * (↑4 * Real.cos θ ^ (4 - 1) * -Real.sin θ) =
          Real.cos θ ^ 2 * (2 * Real.sin θ * Real.cos θ) := by
        change -(1 / 2 : ℝ) * (4 * Real.cos θ ^ 3 * -Real.sin θ) =
          Real.cos θ ^ 2 * (2 * Real.sin θ * Real.cos θ)
        ring
      exact hval ▸ hd1
    have hcont : Continuous fun θ : ℝ ↦ Real.cos θ ^ 2 * (2 * Real.sin θ * Real.cos θ) := by
      fun_prop
    have hi1 : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * (2 * Real.sin θ * Real.cos θ)) = 1 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
        (hcont.intervalIntegrable _ _)]
      simp only [Real.cos_zero, Real.cos_pi_div_two]; ring
    have hi2 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi),
        Real.cos θ ^ 2 * (2 * Real.sin θ * Real.cos θ)) = -(1 / 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
        (hcont.intervalIntegrable _ _)]
      have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      rw [Real.cos_two_pi, hc3]; ring
    rw [hi1, hi2]; ring
  have hpi_neg : ¬ (0 < R * Real.cos Real.pi) := by
    rw [Real.cos_pi, mul_neg_one, not_lt]; linarith
  have hpi2_zero : ¬ (0 < R * Real.cos (Real.pi / 2)) := by
    rw [Real.cos_pi_div_two, mul_zero]; exact lt_irrefl 0
  have h3pi2_zero : ¬ (0 < R * Real.cos (3 * Real.pi / 2)) := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero, mul_zero]
    exact lt_irrefl 0
  rw [egQuadStep_def, quadRiemannExactX_at_zero hc hdt]
  dsimp only [R] at hp_int hu_int hv_int hpi_neg hpi2_zero h3pi2_zero ⊢
  have hv_zero : ∀ z : ℝ × ℝ, (d z).2.2 = 0 := fun _ ↦ rfl
  simp only [hv_zero, zero_mul, add_zero, zero_add, sub_zero, mul_zero]
  rw [hp_int, hu_int, hv_int]
  dsimp only [d, quadRiemannDataX]
  have hR' : 0 < c * Δt := hR
  simp only [circlePoint_def, zero_add, hR', hpi_neg, hpi2_zero, h3pi2_zero, ↓reduceIte,
    lt_irrefl, Real.cos_zero, mul_one]
  ext <;> ring

end OneSidedQuadraticWaves

/-! ### 2. Exactness of $\mathrm{EG}^{\mathrm{quad}}$ on Global Quadratic Plane Waves -/

section SmoothQuadraticWaves

/-- Global smooth $x$-directional quadratic plane wave solving the 2D acoustic equations:
$p(x, y, t) = a_0 + a_1 x + a_2(x^2 + c^2 t^2) - c t (b_1 + 2 b_2 x)$,
$u(x, y, t) = b_0 + b_1 x + b_2(x^2 + c^2 t^2) - c t (a_1 + 2 a_2 x)$, $v(x, y, t) = 0$. -/
def smoothQuadWaveX (c a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a₀ + a₁ * q.1 + a₂ * (q.1 ^ 2 + c ^ 2 * t ^ 2) - c * t * (b₁ + 2 * b₂ * q.1),
   b₀ + b₁ * q.1 + b₂ * (q.1 ^ 2 + c ^ 2 * t ^ 2) - c * t * (a₁ + 2 * a₂ * q.1),
   0)

/-- Global smooth $y$-directional quadratic plane wave solving the 2D acoustic equations. -/
def smoothQuadWaveY (c a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a₀ + a₁ * q.2 + a₂ * (q.2 ^ 2 + c ^ 2 * t ^ 2) - c * t * (b₁ + 2 * b₂ * q.2),
   0,
   b₀ + b₁ * q.2 + b₂ * (q.2 ^ 2 + c ^ 2 * t ^ 2) - c * t * (a₁ + 2 * a₂ * q.2))

/-- `smoothQuadWaveX` is a classical solution of the 2D acoustic equations on `ℝ² × ℝ`. -/
theorem isClassicalAcousticSol_smoothQuadWaveX (c a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    let w := smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂
    IsClassicalAcousticSol c (fun q t ↦ (w q t).1) (fun q t ↦ (w q t).2.1)
      (fun q t ↦ (w q t).2.2) where
  diff_p_x _ _ _ := by dsimp [smoothQuadWaveX]; fun_prop
  diff_p_y _ _ _ := by dsimp [smoothQuadWaveX]; fun_prop
  diff_p_t _ _ _ := by dsimp [smoothQuadWaveX]; fun_prop
  diff_u_x _ _ _ := by dsimp [smoothQuadWaveX]; fun_prop
  diff_u_y _ _ _ := by dsimp [smoothQuadWaveX]; fun_prop
  diff_u_t _ _ _ := by dsimp [smoothQuadWaveX]; fun_prop
  diff_v_x _ _ _ := differentiableAt_const 0
  diff_v_y _ _ _ := differentiableAt_const 0
  diff_v_t _ _ _ := differentiableAt_const 0
  eq_p q t _ := by
    have hpt : pdT (fun z τ ↦ (smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂ z τ).1) q t =
        2 * a₂ * c ^ 2 * t - c * (b₁ + 2 * b₂ * q.1) := by
      rw [pdT_def]; dsimp only [smoothQuadWaveX]
      have hd0 := ((hasDerivAt_const t (a₀ + a₁ * q.1)).add
        (((hasDerivAt_const t (q.1 ^ 2)).add
          ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).const_mul a₂)).sub
        (((hasDerivAt_id t).const_mul c).mul_const (b₁ + 2 * b₂ * q.1))
      have hd : HasDerivAt
          (fun τ : ℝ ↦ a₀ + a₁ * q.1 + a₂ * (q.1 ^ 2 + c ^ 2 * τ ^ 2) -
            c * τ * (b₁ + 2 * b₂ * q.1))
          (0 + a₂ * (0 + c ^ 2 * (↑2 * t ^ (2 - 1))) - c * 1 * (b₁ + 2 * b₂ * q.1)) t :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    have hux : pdX (fun z τ ↦ (smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂ z τ).2.1) q t =
        b₁ + 2 * b₂ * q.1 - 2 * a₂ * c * t := by
      rw [pdX_def]; dsimp only [smoothQuadWaveX]
      have hd0 := (((hasDerivAt_const q.1 b₀).add ((hasDerivAt_id q.1).const_mul b₁)).add
        (((hasDerivAt_pow 2 q.1).add_const (c ^ 2 * t ^ 2)).const_mul b₂)).sub
        (((hasDerivAt_const q.1 a₁).add ((hasDerivAt_id q.1).const_mul (2 * a₂))).const_mul
          (c * t))
      have hd : HasDerivAt
          (fun x : ℝ ↦ b₀ + b₁ * x + b₂ * (x ^ 2 + c ^ 2 * t ^ 2) -
            c * t * (a₁ + 2 * a₂ * x))
          (0 + b₁ * 1 + b₂ * (↑2 * q.1 ^ (2 - 1)) - c * t * (0 + 2 * a₂ * 1)) q.1 :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    have hvy : pdY (fun z τ ↦ (smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂ z τ).2.2) q t = 0 := by
      simp [pdY_def, smoothQuadWaveX]
    rw [hpt, hux, hvy]; ring
  eq_u q t _ := by
    have hut : pdT (fun z τ ↦ (smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂ z τ).2.1) q t =
        2 * b₂ * c ^ 2 * t - c * (a₁ + 2 * a₂ * q.1) := by
      rw [pdT_def]; dsimp only [smoothQuadWaveX]
      have hd0 := ((hasDerivAt_const t (b₀ + b₁ * q.1)).add
        (((hasDerivAt_const t (q.1 ^ 2)).add
          ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).const_mul b₂)).sub
        (((hasDerivAt_id t).const_mul c).mul_const (a₁ + 2 * a₂ * q.1))
      have hd : HasDerivAt
          (fun τ : ℝ ↦ b₀ + b₁ * q.1 + b₂ * (q.1 ^ 2 + c ^ 2 * τ ^ 2) -
            c * τ * (a₁ + 2 * a₂ * q.1))
          (0 + b₂ * (0 + c ^ 2 * (↑2 * t ^ (2 - 1))) - c * 1 * (a₁ + 2 * a₂ * q.1)) t :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    have hpx : pdX (fun z τ ↦ (smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂ z τ).1) q t =
        a₁ + 2 * a₂ * q.1 - 2 * b₂ * c * t := by
      rw [pdX_def]; dsimp only [smoothQuadWaveX]
      have hd0 := (((hasDerivAt_const q.1 a₀).add ((hasDerivAt_id q.1).const_mul a₁)).add
        (((hasDerivAt_pow 2 q.1).add_const (c ^ 2 * t ^ 2)).const_mul a₂)).sub
        (((hasDerivAt_const q.1 b₁).add ((hasDerivAt_id q.1).const_mul (2 * b₂))).const_mul
          (c * t))
      have hd : HasDerivAt
          (fun x : ℝ ↦ a₀ + a₁ * x + a₂ * (x ^ 2 + c ^ 2 * t ^ 2) -
            c * t * (b₁ + 2 * b₂ * x))
          (0 + a₁ * 1 + a₂ * (↑2 * q.1 ^ (2 - 1)) - c * t * (0 + 2 * b₂ * 1)) q.1 :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    rw [hut, hpx]; ring
  eq_v _ _ _ := by simp [pdT_def, pdY_def, smoothQuadWaveX]

/-- `smoothQuadWaveY` is a classical solution of the 2D acoustic equations on `ℝ² × ℝ`. -/
theorem isClassicalAcousticSol_smoothQuadWaveY (c a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    let w := smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂
    IsClassicalAcousticSol c (fun q t ↦ (w q t).1) (fun q t ↦ (w q t).2.1)
      (fun q t ↦ (w q t).2.2) where
  diff_p_x _ _ _ := by dsimp [smoothQuadWaveY]; fun_prop
  diff_p_y _ _ _ := by dsimp [smoothQuadWaveY]; fun_prop
  diff_p_t _ _ _ := by dsimp [smoothQuadWaveY]; fun_prop
  diff_u_x _ _ _ := differentiableAt_const 0
  diff_u_y _ _ _ := differentiableAt_const 0
  diff_u_t _ _ _ := differentiableAt_const 0
  diff_v_x _ _ _ := by dsimp [smoothQuadWaveY]; fun_prop
  diff_v_y _ _ _ := by dsimp [smoothQuadWaveY]; fun_prop
  diff_v_t _ _ _ := by dsimp [smoothQuadWaveY]; fun_prop
  eq_p q t _ := by
    have hpt : pdT (fun z τ ↦ (smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂ z τ).1) q t =
        2 * a₂ * c ^ 2 * t - c * (b₁ + 2 * b₂ * q.2) := by
      rw [pdT_def]; dsimp only [smoothQuadWaveY]
      have hd0 := ((hasDerivAt_const t (a₀ + a₁ * q.2)).add
        (((hasDerivAt_const t (q.2 ^ 2)).add
          ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).const_mul a₂)).sub
        (((hasDerivAt_id t).const_mul c).mul_const (b₁ + 2 * b₂ * q.2))
      have hd : HasDerivAt
          (fun τ : ℝ ↦ a₀ + a₁ * q.2 + a₂ * (q.2 ^ 2 + c ^ 2 * τ ^ 2) -
            c * τ * (b₁ + 2 * b₂ * q.2))
          (0 + a₂ * (0 + c ^ 2 * (↑2 * t ^ (2 - 1))) - c * 1 * (b₁ + 2 * b₂ * q.2)) t :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    have hux : pdX (fun z τ ↦ (smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂ z τ).2.1) q t = 0 := by
      simp [pdX_def, smoothQuadWaveY]
    have hvy : pdY (fun z τ ↦ (smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂ z τ).2.2) q t =
        b₁ + 2 * b₂ * q.2 - 2 * a₂ * c * t := by
      rw [pdY_def]; dsimp only [smoothQuadWaveY]
      have hd0 := (((hasDerivAt_const q.2 b₀).add ((hasDerivAt_id q.2).const_mul b₁)).add
        (((hasDerivAt_pow 2 q.2).add_const (c ^ 2 * t ^ 2)).const_mul b₂)).sub
        (((hasDerivAt_const q.2 a₁).add ((hasDerivAt_id q.2).const_mul (2 * a₂))).const_mul
          (c * t))
      have hd : HasDerivAt
          (fun y : ℝ ↦ b₀ + b₁ * y + b₂ * (y ^ 2 + c ^ 2 * t ^ 2) -
            c * t * (a₁ + 2 * a₂ * y))
          (0 + b₁ * 1 + b₂ * (↑2 * q.2 ^ (2 - 1)) - c * t * (0 + 2 * a₂ * 1)) q.2 :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    rw [hpt, hux, hvy]; ring
  eq_u _ _ _ := by simp [pdT_def, pdX_def, smoothQuadWaveY]
  eq_v q t _ := by
    have hvt : pdT (fun z τ ↦ (smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂ z τ).2.2) q t =
        2 * b₂ * c ^ 2 * t - c * (a₁ + 2 * a₂ * q.2) := by
      rw [pdT_def]; dsimp only [smoothQuadWaveY]
      have hd0 := ((hasDerivAt_const t (b₀ + b₁ * q.2)).add
        (((hasDerivAt_const t (q.2 ^ 2)).add
          ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).const_mul b₂)).sub
        (((hasDerivAt_id t).const_mul c).mul_const (a₁ + 2 * a₂ * q.2))
      have hd : HasDerivAt
          (fun τ : ℝ ↦ b₀ + b₁ * q.2 + b₂ * (q.2 ^ 2 + c ^ 2 * τ ^ 2) -
            c * τ * (a₁ + 2 * a₂ * q.2))
          (0 + b₂ * (0 + c ^ 2 * (↑2 * t ^ (2 - 1))) - c * 1 * (a₁ + 2 * a₂ * q.2)) t :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    have hpy : pdY (fun z τ ↦ (smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂ z τ).1) q t =
        a₁ + 2 * a₂ * q.2 - 2 * b₂ * c * t := by
      rw [pdY_def]; dsimp only [smoothQuadWaveY]
      have hd0 := (((hasDerivAt_const q.2 a₀).add ((hasDerivAt_id q.2).const_mul a₁)).add
        (((hasDerivAt_pow 2 q.2).add_const (c ^ 2 * t ^ 2)).const_mul a₂)).sub
        (((hasDerivAt_const q.2 b₁).add ((hasDerivAt_id q.2).const_mul (2 * b₂))).const_mul
          (c * t))
      have hd : HasDerivAt
          (fun y : ℝ ↦ a₀ + a₁ * y + a₂ * (y ^ 2 + c ^ 2 * t ^ 2) -
            c * t * (b₁ + 2 * b₂ * y))
          (0 + a₁ * 1 + a₂ * (↑2 * q.2 ^ (2 - 1)) - c * t * (0 + 2 * b₂ * 1)) q.2 :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]; norm_num; ring
    rw [hvt, hpy]; ring

private lemma integral_cos_cube_mul_sin_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 * Real.sin θ) = 0 := by
  have h := integral_cos_pow_mul_sin_pow_eq_trapezoidal (n := 8) (a := 3) (b := 1) (by omega)
  simp only [pow_one] at h
  rw [h, Fin.sum_univ_eight]
  have hnodes : ∀ k : Fin 8,
      Real.cos (circleTrapezoidalNode 8 k) ^ 3 * Real.sin (circleTrapezoidalNode 8 k) =
        if k = 1 then 1 / 4 else if k = 3 then -(1 / 4) else if k = 5 then 1 / 4
        else if k = 7 then -(1 / 4) else 0 := by
    intro k
    fin_cases k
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

private lemma integral_sin_cube_mul_cos_two_pi :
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
      integral_cos_mul_sin_two_pi, integral_cos_cube_mul_sin_two_pi, sub_zero]

private lemma integral_sin_pow_four_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4) = (3 / 4 : ℝ) * Real.pi := by
  have hfun : ∀ θ : ℝ, Real.sin θ ^ 4 =
      1 - 2 * Real.cos θ ^ 2 + Real.cos θ ^ 4 := fun θ ↦ by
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

/-- **Exactness of $\mathrm{EG}^{\mathrm{quad}}$ on arbitrary global quadratic $x$-plane waves
(Section 3)**: for every $(a_0, a_1, a_2, b_0, b_1, b_2)$, $c$, $\Delta t$, and
$q \in \mathbb{R}^2$, one step of `egQuadStep` reproduces `smoothQuadWaveX` with zero error. -/
theorem egQuadStep_smoothQuadWaveX (c Δt a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (q : ℝ × ℝ) :
    let w := smoothQuadWaveX c a₀ a₁ a₂ b₀ b₁ b₂
    egQuadStep c Δt (fun z ↦ (w z 0).1) (fun z ↦ (w z 0).2.1) (fun z ↦ (w z 0).2.2) q =
      w q Δt := by
  intro w
  set R : ℝ := c * Δt
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_p : (∫ θ in (0 : ℝ)..(2 * Real.pi), (w (circlePoint q R θ) 0).1) =
      2 * Real.pi * (a₀ + a₁ * q.1 + a₂ * q.1 ^ 2) + Real.pi * a₂ * R ^ 2 := by
    have hfun : ∀ θ : ℝ, (w (circlePoint q R θ) 0).1 =
        (a₀ + a₁ * q.1 + a₂ * q.1 ^ 2) + Real.cos θ * (R * (a₁ + 2 * a₂ * q.1)) +
          Real.cos θ ^ 2 * (a₂ * R ^ 2) := fun θ ↦ by
      dsimp [w, smoothQuadWaveX]; simp only [circlePoint_def]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_mul_const, integral_cos_two_pi,
        intervalIntegral.integral_mul_const, integral_cos_sq_two_pi]
    ring
  have hint_u : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w (circlePoint q R θ) 0).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * (w (circlePoint q R θ) 0).2.2 * Real.sin θ * Real.cos θ) =
      Real.pi * (b₀ + b₁ * q.1 + b₂ * q.1 ^ 2 + b₂ * R ^ 2) := by
    have hfun : ∀ θ : ℝ,
        (w (circlePoint q R θ) 0).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.2 * Real.sin θ * Real.cos θ =
        Real.cos θ ^ 4 * (2 * b₂ * R ^ 2) +
          Real.cos θ ^ 3 * (2 * R * (b₁ + 2 * b₂ * q.1)) +
          Real.cos θ ^ 2 * (2 * (b₀ + b₁ * q.1 + b₂ * q.1 ^ 2) - (1 / 2 : ℝ) * b₂ * R ^ 2) +
          Real.cos θ * (-(1 / 2 : ℝ) * R * (b₁ + 2 * b₂ * q.1)) +
          (-(1 / 2 : ℝ) * (b₀ + b₁ * q.1 + b₂ * q.1 ^ 2)) := fun θ ↦ by
      dsimp [w, smoothQuadWaveX]; simp only [circlePoint_def]; ring
    simp_rw [hfun]
    repeat rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul,
      integral_cos_pow_four_two_pi, integral_cos_cube_two_pi, integral_cos_sq_two_pi,
      integral_cos_two_pi]
    ring
  have hint_v : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w (circlePoint q R θ) 0).2.2 * (2 * Real.sin θ ^ 2 - 1 / 2) +
        2 * (w (circlePoint q R θ) 0).2.1 * Real.sin θ * Real.cos θ) = 0 := by
    have hfun : ∀ θ : ℝ,
        (w (circlePoint q R θ) 0).2.2 * (2 * Real.sin θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.1 * Real.sin θ * Real.cos θ =
        (Real.cos θ ^ 3 * Real.sin θ) * (2 * b₂ * R ^ 2) +
          (Real.cos θ ^ 2 * Real.sin θ) * (2 * R * (b₁ + 2 * b₂ * q.1)) +
          (Real.cos θ * Real.sin θ) * (2 * (b₀ + b₁ * q.1 + b₂ * q.1 ^ 2)) := fun θ ↦ by
      dsimp [w, smoothQuadWaveX]; simp only [circlePoint_def]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, integral_cos_cube_mul_sin_two_pi,
        integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_two_pi]
    ring
  rw [egQuadStep_def]
  dsimp only
  change
    (-((w q 0).1) + (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (w (circlePoint q R θ) 0).1) -
      (1 / 2 : ℝ) * ((w (circlePoint q R 0) 0).2.1 - (w (circlePoint q R Real.pi) 0).2.1) -
      (1 / 2 : ℝ) * ((w (circlePoint q R (Real.pi / 2)) 0).2.2 -
        (w (circlePoint q R (3 * Real.pi / 2)) 0).2.2),
    -(1 / 2 : ℝ) * ((w (circlePoint q R 0) 0).1 - (w (circlePoint q R Real.pi) 0).1) +
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w (circlePoint q R θ) 0).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.2 * Real.sin θ * Real.cos θ),
    -(1 / 2 : ℝ) * ((w (circlePoint q R (Real.pi / 2)) 0).1 -
        (w (circlePoint q R (3 * Real.pi / 2)) 0).1) +
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w (circlePoint q R θ) 0).2.2 * (2 * Real.sin θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.1 * Real.sin θ * Real.cos θ)) = w q Δt
  rw [hint_p, hint_u, hint_v]
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  dsimp [w, smoothQuadWaveX, R]
  simp only [circlePoint_def, Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, hcos3]
  ext <;> (dsimp only; field_simp [hpi]; ring)

/-- **Exactness of $\mathrm{EG}^{\mathrm{quad}}$ on arbitrary global quadratic $y$-plane waves
(Section 3)**: for every $(a_0, a_1, a_2, b_0, b_1, b_2)$, $c$, $\Delta t$, and
$q \in \mathbb{R}^2$, one step of `egQuadStep` reproduces `smoothQuadWaveY` with zero error. -/
theorem egQuadStep_smoothQuadWaveY (c Δt a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (q : ℝ × ℝ) :
    let w := smoothQuadWaveY c a₀ a₁ a₂ b₀ b₁ b₂
    egQuadStep c Δt (fun z ↦ (w z 0).1) (fun z ↦ (w z 0).2.1) (fun z ↦ (w z 0).2.2) q =
      w q Δt := by
  intro w
  set R : ℝ := c * Δt
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_p : (∫ θ in (0 : ℝ)..(2 * Real.pi), (w (circlePoint q R θ) 0).1) =
      2 * Real.pi * (a₀ + a₁ * q.2 + a₂ * q.2 ^ 2) + Real.pi * a₂ * R ^ 2 := by
    have hfun : ∀ θ : ℝ, (w (circlePoint q R θ) 0).1 =
        (a₀ + a₁ * q.2 + a₂ * q.2 ^ 2) + Real.sin θ * (R * (a₁ + 2 * a₂ * q.2)) +
          Real.sin θ ^ 2 * (a₂ * R ^ 2) := fun θ ↦ by
      dsimp [w, smoothQuadWaveY]; simp only [circlePoint_def]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_mul_const, integral_sin_two_pi,
        intervalIntegral.integral_mul_const, integral_sin_sq_two_pi]
    ring
  have hint_u : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w (circlePoint q R θ) 0).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * (w (circlePoint q R θ) 0).2.2 * Real.sin θ * Real.cos θ) = 0 := by
    have hfun : ∀ θ : ℝ,
        (w (circlePoint q R θ) 0).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.2 * Real.sin θ * Real.cos θ =
        (Real.sin θ ^ 3 * Real.cos θ) * (2 * b₂ * R ^ 2) +
          (Real.cos θ * Real.sin θ ^ 2) * (2 * R * (b₁ + 2 * b₂ * q.2)) +
          (Real.cos θ * Real.sin θ) * (2 * (b₀ + b₁ * q.2 + b₂ * q.2 ^ 2)) := fun θ ↦ by
      dsimp [w, smoothQuadWaveY]; simp only [circlePoint_def]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, integral_sin_cube_mul_cos_two_pi,
        integral_cos_mul_sin_sq_two_pi, integral_cos_mul_sin_two_pi]
    ring
  have hint_v : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w (circlePoint q R θ) 0).2.2 * (2 * Real.sin θ ^ 2 - 1 / 2) +
        2 * (w (circlePoint q R θ) 0).2.1 * Real.sin θ * Real.cos θ) =
      Real.pi * (b₀ + b₁ * q.2 + b₂ * q.2 ^ 2 + b₂ * R ^ 2) := by
    have hfun : ∀ θ : ℝ,
        (w (circlePoint q R θ) 0).2.2 * (2 * Real.sin θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.1 * Real.sin θ * Real.cos θ =
        Real.sin θ ^ 4 * (2 * b₂ * R ^ 2) +
          Real.sin θ ^ 3 * (2 * R * (b₁ + 2 * b₂ * q.2)) +
          Real.sin θ ^ 2 * (2 * (b₀ + b₁ * q.2 + b₂ * q.2 ^ 2) - (1 / 2 : ℝ) * b₂ * R ^ 2) +
          Real.sin θ * (-(1 / 2 : ℝ) * R * (b₁ + 2 * b₂ * q.2)) +
          (-(1 / 2 : ℝ) * (b₀ + b₁ * q.2 + b₂ * q.2 ^ 2)) := fun θ ↦ by
      dsimp [w, smoothQuadWaveY]; simp only [circlePoint_def]; ring
    simp_rw [hfun]
    repeat rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul,
      integral_sin_pow_four_two_pi, integral_sin_cube_two_pi, integral_sin_sq_two_pi,
      integral_sin_two_pi]
    ring
  rw [egQuadStep_def]
  dsimp only
  change
    (-((w q 0).1) + (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (w (circlePoint q R θ) 0).1) -
      (1 / 2 : ℝ) * ((w (circlePoint q R 0) 0).2.1 - (w (circlePoint q R Real.pi) 0).2.1) -
      (1 / 2 : ℝ) * ((w (circlePoint q R (Real.pi / 2)) 0).2.2 -
        (w (circlePoint q R (3 * Real.pi / 2)) 0).2.2),
    -(1 / 2 : ℝ) * ((w (circlePoint q R 0) 0).1 - (w (circlePoint q R Real.pi) 0).1) +
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w (circlePoint q R θ) 0).2.1 * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.2 * Real.sin θ * Real.cos θ),
    -(1 / 2 : ℝ) * ((w (circlePoint q R (Real.pi / 2)) 0).1 -
        (w (circlePoint q R (3 * Real.pi / 2)) 0).1) +
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w (circlePoint q R θ) 0).2.2 * (2 * Real.sin θ ^ 2 - 1 / 2) +
          2 * (w (circlePoint q R θ) 0).2.1 * Real.sin θ * Real.cos θ)) = w q Δt
  rw [hint_p, hint_u, hint_v]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  dsimp [w, smoothQuadWaveY, R]
  simp only [circlePoint_def, Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two, hsin3]
  ext <;> (dsimp only; field_simp [hpi]; ring)

end SmoothQuadraticWaves

end Papers.arxiv_2512_16359
