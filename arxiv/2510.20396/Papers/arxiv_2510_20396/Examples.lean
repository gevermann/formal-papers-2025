module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Handan Oztekin, "A review on
   the Vn-slant helices in lightlike cone Qn+1 En+2", arXiv:2510.20396,
   https://arxiv.org/abs/2510.20396. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20396.HarmonicCurvatureODE
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit $V_2$-Slant Helices in $\mathbb{Q}^3 \subset E_1^4$

This module constructs two explicit unit-speed Frenet curves in $\mathbb{Q}^3 \subset E_1^4$
($n = 2$) with nonvanishing cone curvatures and torsions:
* `exampleCurve` on $I = (0, \infty)$ with $\kappa_1(s) = -1/s^2$, $\kappa_2(s) = -4/(3s^2)$, and
  $\tau_1(s) = -4/(3s)$, inhabited by both a unit spacelike axis $W_{\mathrm{space}} = (0, 0, 1,
  0)$ ($\eta_3 = -3/5$) and a unit timelike axis $W_{\mathrm{time}} = (0, 0, 3/4, 5/4)$ ($\eta_3 =
  -9/20$).
* `exampleCurve2` on $I = (0, \infty)$ with $\kappa_1(s) = -1/(2s^4)$, $\kappa_2(s) = -8/(3s^3)$,
  and $\tau_1(s) = -4/(3s^2)$, inhabited by `exampleSlantHelixNonconstEta2` with unit spacelike
  axis $W_{\mathrm{space}} = (0, 0, 1, 0)$ ($\eta_3 = -3/5$) and non-constant inner product
  $\eta_2(s) = \langle V_{1,(2)}(s), W_{\mathrm{space}} \rangle = \frac{8}{5} s$.

These concrete models establish joint non-vacuity of all structures and theorems in the
formalization.

## Main declarations

* `lorentzInner_four`, `lorentzNormSq_four`: explicit four-coordinate formulas for the Lorentzian
  inner product and norm square in $E_1^4$.
* `exampleCurve`, `exampleCurve2`: explicit unit-speed lightlike-cone Frenet curves on
  $I = (0, \infty)$ in $E_1^4$.
* `spacelikeAxis`, `timelikeAxis`: unit spacelike and unit timelike axis vectors in $E_1^4$.
* `exampleSlantHelixSpacelike`, `exampleSlantHelixTimelike`, `exampleSlantHelixNonconstEta2`:
  $V_2$-slant helix witnesses proving `IsVnSlantHelix exampleCurve` and
  `IsVnSlantHelix exampleCurve2`.
-/

public section

namespace Papers.arxiv_2510_20396

open Real

/-- Explicit angle parameter $\theta(s) = \frac{5}{3} \ln s$ on $I = (0, \infty)$. -/
noncomputable def exampleTheta (s : ℝ) : ℝ :=
  (5 / 3 : ℝ) * Real.log s

theorem exampleTheta_def (s : ℝ) :
    exampleTheta s = (5 / 3 : ℝ) * Real.log s := by
  rfl

theorem hasDerivAt_exampleTheta {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleTheta (5 / (3 * s)) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1 : HasDerivAt exampleTheta ((5 / 3 : ℝ) * s⁻¹) s :=
    (Real.hasDerivAt_log hs0).const_mul (5 / 3 : ℝ)
  convert h1 using 1
  field_simp [hs0]

theorem differentiableAt_exampleTheta {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    DifferentiableAt ℝ exampleTheta s :=
  (hasDerivAt_exampleTheta hs).differentiableAt

/-- Explicit lightlike-cone curve $x(s) = s(\frac{3}{5}\cos\theta(s), \frac{3}{5}\sin\theta(s),
\frac{4}{5}, 1) \in \mathbb{Q}^3 \subset E_1^4$ ($s > 0$). -/
noncomputable def exampleX (s : ℝ) : Fin 4 → ℝ :=
  ![s * ((3 / 5 : ℝ) * cos (exampleTheta s)),
    s * ((3 / 5 : ℝ) * sin (exampleTheta s)),
    s * (4 / 5 : ℝ),
    s]

theorem exampleX_def (s : ℝ) :
    exampleX s =
      ![s * ((3 / 5 : ℝ) * cos (exampleTheta s)),
        s * ((3 / 5 : ℝ) * sin (exampleTheta s)),
        s * (4 / 5 : ℝ),
        s] := by
  rfl

/-- First spacelike frame vector $V_1(s) = x'(s)$ along `exampleX`. -/
noncomputable def exampleV1 (s : ℝ) : Fin 4 → ℝ :=
  ![(3 / 5 : ℝ) * cos (exampleTheta s) - sin (exampleTheta s),
    (3 / 5 : ℝ) * sin (exampleTheta s) + cos (exampleTheta s),
    (4 / 5 : ℝ),
    1]

theorem exampleV1_def (s : ℝ) :
    exampleV1 s =
      ![(3 / 5 : ℝ) * cos (exampleTheta s) - sin (exampleTheta s),
        (3 / 5 : ℝ) * sin (exampleTheta s) + cos (exampleTheta s),
        (4 / 5 : ℝ),
        1] := by
  rfl

/-- Second spacelike frame vector $V_2(s)$ along `exampleX`. -/
noncomputable def exampleV2 (s : ℝ) : Fin 4 → ℝ :=
  ![(4 / 5 : ℝ) * cos (exampleTheta s),
    (4 / 5 : ℝ) * sin (exampleTheta s),
    -(3 / 5 : ℝ),
    0]

theorem exampleV2_def (s : ℝ) :
    exampleV2 s =
      ![(4 / 5 : ℝ) * cos (exampleTheta s),
        (4 / 5 : ℝ) * sin (exampleTheta s),
        -(3 / 5 : ℝ),
        0] := by
  rfl

/-- Transversal null frame vector $y(s)$ along `exampleX`. -/
noncomputable def exampleY (s : ℝ) : Fin 4 → ℝ :=
  ![sin (exampleTheta s) / s,
    -cos (exampleTheta s) / s,
    0,
    -1 / s]

theorem exampleY_def (s : ℝ) :
    exampleY s =
      ![sin (exampleTheta s) / s,
        -cos (exampleTheta s) / s,
        0,
        -1 / s] := by
  rfl

/-- Coordinate expansion of the Lorentzian inner product on $E_1^4$. -/
theorem lorentzInner_four (u v : Fin 4 → ℝ) :
    lorentzInner 2 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 := by
  change PseudoEuclidean.lorentzInner 2 u v = _
  rw [PseudoEuclidean.lorentzInner_apply, Fin.sum_univ_three]
  rfl

/-- Coordinate expansion of the Lorentzian norm square on $E_1^4$. -/
theorem lorentzNormSq_four (u : Fin 4 → ℝ) :
    lorentzNormSq 2 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 3 ^ 2 := by
  change lorentzInner 2 u u = _
  rw [lorentzInner_four]
  ring

private lemma lorentzInner_trig_zero {u v : Fin 4 → ℝ} (θ c : ℝ)
    (h : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 -
      c * (sin θ ^ 2 + cos θ ^ 2 - 1) = 0) :
    lorentzInner 2 u v = 0 := by
  rw [lorentzInner_four]
  have hsc := sin_sq_add_cos_sq θ
  linear_combination h + c * hsc

private lemma lorentzInner_trig_one {u v : Fin 4 → ℝ} (θ c : ℝ)
    (h : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 - 1 -
      c * (sin θ ^ 2 + cos θ ^ 2 - 1) = 0) :
    lorentzInner 2 u v = 1 := by
  rw [lorentzInner_four]
  have hsc := sin_sq_add_cos_sq θ
  linear_combination h + c * hsc

/-- Asymptotic orthonormal frame $\{x(s), V_1(s), V_2(s), y(s)\}$ along `exampleX` ($s > 0$),
defaulting to `PseudoEuclidean.stdAsymptoticOrthoFrame 2` at $s = 0$. -/
noncomputable def exampleFrame (s : ℝ) : AsymptoticOrthoFrame 2 :=
  if hs : s = 0 then PseudoEuclidean.stdAsymptoticOrthoFrame 2
  else
    { x := exampleX s
      y := exampleY s
      V := fun i ↦ if i.1 = 0 then exampleV1 s else exampleV2 s
      x_null := by
        refine lorentzInner_trig_zero (exampleTheta s) ((9 / 25 : ℝ) * s ^ 2) ?_
        simp only [exampleX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      y_null := by
        change lorentzNormSq 2 (exampleY s) = 0
        rw [lorentzNormSq_four]
        simp only [exampleY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsc := sin_sq_add_cos_sq (exampleTheta s)
        field_simp [hs]; linear_combination hsc
      x_inner_y := by
        change lorentzInner 2 (exampleX s) (exampleY s) = 1
        rw [lorentzInner_four]
        simp only [exampleX, exampleY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hs]; ring
      x_inner_V := fun i ↦ by
        fin_cases i
        · refine lorentzInner_trig_zero (exampleTheta s) ((9 / 25 : ℝ) * s) ?_
          simp only [exampleX, exampleV1, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_zero (exampleTheta s) ((12 / 25 : ℝ) * s) ?_
          simp only [exampleX, exampleV2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      y_inner_V := fun i ↦ by
        fin_cases i
        · change lorentzInner 2 (exampleY s) (if (0 : ℕ) = 0 then exampleV1 s else exampleV2 s) = 0
          rw [lorentzInner_four]
          simp only [exampleY, exampleV1, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hsc := sin_sq_add_cos_sq (exampleTheta s)
          field_simp [hs]; linear_combination -(5 : ℝ) * hsc
        · change lorentzInner 2 (exampleY s) (if (1 : ℕ) = 0 then exampleV1 s else exampleV2 s) = 0
          rw [lorentzInner_four]
          simp only [exampleY, exampleV2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hs]; ring
      V_orthonormal := fun i j ↦ by
        fin_cases i <;> fin_cases j
        · refine lorentzInner_trig_one (exampleTheta s) (34 / 25 : ℝ) ?_
          simp only [exampleV1, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_zero (exampleTheta s) (12 / 25 : ℝ) ?_
          simp only [exampleV1, exampleV2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_zero (exampleTheta s) (12 / 25 : ℝ) ?_
          simp only [exampleV1, exampleV2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_one (exampleTheta s) (16 / 25 : ℝ) ?_
          simp only [exampleV2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring }

theorem exampleFrame_x_of_ne_zero {s : ℝ} (hs : s ≠ 0) : (exampleFrame s).x = exampleX s := by
  simp [exampleFrame, hs]

theorem exampleFrame_y_of_ne_zero {s : ℝ} (hs : s ≠ 0) : (exampleFrame s).y = exampleY s := by
  simp [exampleFrame, hs]

theorem exampleFrame_V_zero_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (exampleFrame s).V ⟨0, by omega⟩ = exampleV1 s := by
  simp [exampleFrame, hs]

theorem exampleFrame_V_one_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (exampleFrame s).V ⟨1, by omega⟩ = exampleV2 s := by
  simp [exampleFrame, hs]

private lemma hasDerivAt_cos_theta {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ cos (exampleTheta t)) (-sin (exampleTheta s) * (5 / (3 * s))) s :=
  (Real.hasDerivAt_cos (exampleTheta s)).comp s (hasDerivAt_exampleTheta hs)

private lemma hasDerivAt_sin_theta {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ sin (exampleTheta t)) (cos (exampleTheta s) * (5 / (3 * s))) s :=
  (Real.hasDerivAt_sin (exampleTheta s)).comp s (hasDerivAt_exampleTheta hs)

private lemma hasDerivAt_vec4 {a b c d : ℝ → ℝ} {a' b' c' d' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (hc : HasDerivAt c c' s) (hd : HasDerivAt d d' s) :
    HasDerivAt (fun t ↦ (![a t, b t, c t, d t] : Fin 4 → ℝ)) ![a', b', c', d'] s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private lemma hasDerivAt_congr_Ioi {f f' : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioi (0 : ℝ)) (hf : HasDerivAt f v s)
    (heq : ∀ t ≠ 0, f' t = f t) : HasDerivAt f' v s := by
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
  exact heq t (ne_of_gt ht)

theorem hasDerivAt_exampleX {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleX (exampleV1 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine (hasDerivAt_vec4
    ((hasDerivAt_id s).mul ((hasDerivAt_cos_theta hs).const_mul (3 / 5 : ℝ)))
    ((hasDerivAt_id s).mul ((hasDerivAt_sin_theta hs).const_mul (3 / 5 : ℝ)))
    ((hasDerivAt_id s).mul_const (4 / 5 : ℝ)) (hasDerivAt_id s)).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleV1] <;> field_simp [hs0]; ring

theorem hasDerivAt_exampleV1 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleV1
      ((-1 / s ^ 2 : ℝ) • exampleX s - exampleY s + (-4 / (3 * s) : ℝ) • exampleV2 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine (hasDerivAt_vec4
    (((hasDerivAt_cos_theta hs).const_mul (3 / 5 : ℝ)).sub (hasDerivAt_sin_theta hs))
    (((hasDerivAt_sin_theta hs).const_mul (3 / 5 : ℝ)).add (hasDerivAt_cos_theta hs))
    (hasDerivAt_const s (4 / 5 : ℝ)) (hasDerivAt_const s (1 : ℝ))).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleX, exampleY, exampleV2] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_exampleV2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleV2
      ((-4 / (3 * s ^ 2) : ℝ) • exampleX s - (-4 / (3 * s) : ℝ) • exampleV1 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine (hasDerivAt_vec4
    ((hasDerivAt_cos_theta hs).const_mul (4 / 5 : ℝ))
    ((hasDerivAt_sin_theta hs).const_mul (4 / 5 : ℝ))
    (hasDerivAt_const s (-(3 / 5 : ℝ))) (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleX, exampleV1] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_exampleY {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleY
      (-(-1 / s ^ 2 : ℝ) • exampleV1 s - (-4 / (3 * s ^ 2) : ℝ) • exampleV2 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  refine (hasDerivAt_vec4
    ((hasDerivAt_sin_theta hs).fun_div hid hs0)
    ((hasDerivAt_cos_theta hs).neg.fun_div hid hs0)
    (hasDerivAt_const s (0 : ℝ))
    ((hasDerivAt_const s (-1 : ℝ)).fun_div hid hs0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleV1, exampleV2] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_frame_x {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame t).x) ((exampleFrame s).V ⟨0, by omega⟩) s := by
  rw [exampleFrame_V_zero_of_ne_zero (ne_of_gt hs)]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleX hs) fun _ ↦ exampleFrame_x_of_ne_zero

theorem hasDerivAt_frame_V_zero {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame t).V ⟨0, by omega⟩)
      ((-1 / s ^ 2 : ℝ) • (exampleFrame s).x - (exampleFrame s).y +
        (-4 / (3 * s) : ℝ) • (exampleFrame s).V ⟨1, by omega⟩) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [exampleFrame_x_of_ne_zero hs0, exampleFrame_y_of_ne_zero hs0,
    exampleFrame_V_one_of_ne_zero hs0]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleV1 hs) fun _ ↦ exampleFrame_V_zero_of_ne_zero

theorem hasDerivAt_frame_V_one {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame t).V ⟨1, by omega⟩)
      ((-4 / (3 * s ^ 2) : ℝ) • (exampleFrame s).x -
        (-4 / (3 * s) : ℝ) • (exampleFrame s).V ⟨0, by omega⟩) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [exampleFrame_x_of_ne_zero hs0, exampleFrame_V_zero_of_ne_zero hs0]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleV2 hs) fun _ ↦ exampleFrame_V_one_of_ne_zero

theorem hasDerivAt_frame_y {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame t).y)
      (-(-1 / s ^ 2 : ℝ) • (exampleFrame s).V ⟨0, by omega⟩ -
        (-4 / (3 * s ^ 2) : ℝ) • (exampleFrame s).V ⟨1, by omega⟩) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [exampleFrame_V_zero_of_ne_zero hs0, exampleFrame_V_one_of_ne_zero hs0]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleY hs) fun _ ↦ exampleFrame_y_of_ne_zero

/-- Concrete unit-speed Frenet curve `exampleCurve` on $I = (0, \infty)$ in $\mathbb{Q}^3 \subset
E_1^4$ with $\kappa_1(s) = -1/s^2$, $\kappa_2(s) = -4/(3s^2)$, and $\tau_1(s) = -4/(3s)$. -/
noncomputable def exampleCurve : LightlikeConeFrenetCurve 2 (Set.Ioi (0 : ℝ)) where
  dim_ge_two := le_refl 2
  frame := exampleFrame
  κ := fun i s ↦ if i.1 = 0 then -1 / s ^ 2 else -4 / (3 * s ^ 2)
  τ := fun _ s ↦ -4 / (3 * s)
  x_diff _ hs := (hasDerivAt_frame_x hs).differentiableAt
  y_diff _ hs := (hasDerivAt_frame_y hs).differentiableAt
  V_diff i _ hs := by
    fin_cases i
    · exact (hasDerivAt_frame_V_zero hs).differentiableAt
    · exact (hasDerivAt_frame_V_one hs).differentiableAt
  deriv_x _ hs := (hasDerivAt_frame_x hs).deriv
  deriv_V_first _ hs := (hasDerivAt_frame_V_zero hs).deriv
  deriv_V_mid _ hi1 hi2 := by omega
  deriv_V_last _ hs := (hasDerivAt_frame_V_one hs).deriv
  deriv_y _ hs := by
    rw [(hasDerivAt_frame_y hs).deriv, Fin.sum_univ_two]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    module

theorem exampleCurve_frame_eq : exampleCurve.frame = exampleFrame := by
  rfl

theorem exampleCurve_x {s : ℝ} (hs : s ≠ 0) : exampleCurve.x s = exampleX s :=
  exampleFrame_x_of_ne_zero hs

theorem exampleCurve_y {s : ℝ} (hs : s ≠ 0) : exampleCurve.y s = exampleY s :=
  exampleFrame_y_of_ne_zero hs

theorem exampleCurve_V_zero {s : ℝ} (hs : s ≠ 0) :
    exampleCurve.V ⟨0, by omega⟩ s = exampleV1 s :=
  exampleFrame_V_zero_of_ne_zero hs

theorem exampleCurve_V_one {s : ℝ} (hs : s ≠ 0) :
    exampleCurve.V ⟨1, by omega⟩ s = exampleV2 s :=
  exampleFrame_V_one_of_ne_zero hs

theorem exampleCurve_κ_zero (s : ℝ) :
    exampleCurve.κ ⟨0, by omega⟩ s = -1 / s ^ 2 := by
  rfl

theorem exampleCurve_κ_one (s : ℝ) :
    exampleCurve.κ ⟨1, by omega⟩ s = -4 / (3 * s ^ 2) := by
  rfl

theorem exampleCurve_τ_zero (s : ℝ) :
    exampleCurve.τ ⟨0, by omega⟩ s = -4 / (3 * s) := by
  rfl

theorem exampleCurve_κ_ne_zero (i : Fin 2) {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    exampleCurve.κ i s ≠ 0 := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  fin_cases i
  · rw [exampleCurve_κ_zero]; simp [hs0]
  · rw [exampleCurve_κ_one]; simp [hs0]

theorem exampleCurve_τ_ne_zero (j : Fin 1) {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    exampleCurve.τ j s ≠ 0 := by
  fin_cases j
  rw [exampleCurve_τ_zero]; simp [ne_of_gt hs]

/-- Unit spacelike axis $W_{\mathrm{space}} = (0, 0, 1, 0) \in E_1^4$ ($\langle W, W \rangle = 1$).
-/
def spacelikeAxis : Fin 4 → ℝ :=
  ![0, 0, 1, 0]

theorem spacelikeAxis_def : spacelikeAxis = ![0, 0, 1, 0] := by
  rfl

/-- Unit timelike axis $W_{\mathrm{time}} = (0, 0, 3/4, 5/4) \in E_1^4$
($\langle W, W \rangle = -1$). -/
noncomputable def timelikeAxis : Fin 4 → ℝ :=
  ![0, 0, 3 / 4, 5 / 4]

theorem timelikeAxis_def : timelikeAxis = ![0, 0, 3 / 4, 5 / 4] := by
  rfl

/-- `exampleCurve` is a $V_2$-slant helix with unit spacelike axis $W_{\mathrm{space}}$ and
$\eta_3 = \langle V_2(s), W_{\mathrm{space}} \rangle = -3/5$. -/
noncomputable def exampleSlantHelixSpacelike : VnSlantHelix exampleCurve where
  hI := isOpen_Ioi
  W := spacelikeAxis
  η_last := -(3 / 5 : ℝ)
  κ_ne_zero := exampleCurve_κ_ne_zero
  τ_ne_zero := exampleCurve_τ_ne_zero
  W_unit := by rw [lorentzNormSq_four]; simp [spacelikeAxis]
  η_last_ne_zero := by norm_num
  V_last_inner_W s hs := by
    rw [exampleCurve_V_one (ne_of_gt hs), lorentzInner_four]
    simp [exampleV2, spacelikeAxis]

/-- `exampleCurve` is a $V_2$-slant helix with unit timelike axis $W_{\mathrm{time}}$ and
$\eta_3 = \langle V_2(s), W_{\mathrm{time}} \rangle = -9/20$. -/
noncomputable def exampleSlantHelixTimelike : VnSlantHelix exampleCurve where
  hI := isOpen_Ioi
  W := timelikeAxis
  η_last := -(9 / 20 : ℝ)
  κ_ne_zero := exampleCurve_κ_ne_zero
  τ_ne_zero := exampleCurve_τ_ne_zero
  W_unit := by
    rw [lorentzNormSq_four]
    simp only [timelikeAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  η_last_ne_zero := by norm_num
  V_last_inner_W s hs := by
    rw [exampleCurve_V_one (ne_of_gt hs), lorentzInner_four]
    simp only [exampleV2, timelikeAxis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Non-vacuity witness: `exampleCurve` satisfies `IsVnSlantHelix`. -/
theorem exampleCurve_isVnSlantHelix : IsVnSlantHelix exampleCurve := by
  rw [isVnSlantHelix_iff]
  exact ⟨exampleSlantHelixSpacelike⟩

theorem exampleSlantHelixSpacelike_W :
    exampleSlantHelixSpacelike.W = spacelikeAxis := by
  rfl

theorem exampleSlantHelixSpacelike_η_last :
    exampleSlantHelixSpacelike.η_last = -(3 / 5 : ℝ) := by
  rfl

theorem exampleSlantHelixTimelike_W :
    exampleSlantHelixTimelike.W = timelikeAxis := by
  rfl

theorem exampleSlantHelixTimelike_η_last :
    exampleSlantHelixTimelike.η_last = -(9 / 20 : ℝ) := by
  rfl

/-! ### Genuine $V_2$-Slant Helix with Non-Constant $\eta_2(s) = \langle V_1(s), W \rangle$ -/

/-- Second angle parameter $\theta_2(s) = -\frac{5}{3s}$ on $I = (0, \infty)$. -/
noncomputable def exampleTheta2 (s : ℝ) : ℝ :=
  -(5 / 3 : ℝ) / s

theorem exampleTheta2_def (s : ℝ) :
    exampleTheta2 s = -(5 / 3 : ℝ) / s := by
  rfl

theorem hasDerivAt_exampleTheta2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleTheta2 (5 / (3 * s ^ 2)) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h1 : HasDerivAt exampleTheta2 ((0 * s - -(5 / 3 : ℝ) * 1) / s ^ 2) s :=
    (hasDerivAt_const s (-(5 / 3 : ℝ))).fun_div (hasDerivAt_id s) hs0
  convert h1 using 1
  field_simp [hs0]; ring

/-- Second lightlike-cone curve $x_{(2)}(s) = s^2(\frac{3}{5}\cos\theta_2(s),
\frac{3}{5}\sin\theta_2(s), \frac{4}{5}, 1) \in \mathbb{Q}^3 \subset E_1^4$ ($s > 0$). -/
noncomputable def exampleX2 (s : ℝ) : Fin 4 → ℝ :=
  ![s ^ 2 * ((3 / 5 : ℝ) * cos (exampleTheta2 s)),
    s ^ 2 * ((3 / 5 : ℝ) * sin (exampleTheta2 s)),
    s ^ 2 * (4 / 5 : ℝ),
    s ^ 2]

theorem exampleX2_def (s : ℝ) :
    exampleX2 s =
      ![s ^ 2 * ((3 / 5 : ℝ) * cos (exampleTheta2 s)),
        s ^ 2 * ((3 / 5 : ℝ) * sin (exampleTheta2 s)),
        s ^ 2 * (4 / 5 : ℝ),
        s ^ 2] := by
  rfl

/-- First spacelike frame vector $V_{1,(2)}(s) = x_{(2)}'(s)$. -/
noncomputable def exampleV1_2 (s : ℝ) : Fin 4 → ℝ :=
  ![(6 / 5 : ℝ) * s * cos (exampleTheta2 s) - sin (exampleTheta2 s),
    (6 / 5 : ℝ) * s * sin (exampleTheta2 s) + cos (exampleTheta2 s),
    (8 / 5 : ℝ) * s,
    2 * s]

theorem exampleV1_2_def (s : ℝ) :
    exampleV1_2 s =
      ![(6 / 5 : ℝ) * s * cos (exampleTheta2 s) - sin (exampleTheta2 s),
        (6 / 5 : ℝ) * s * sin (exampleTheta2 s) + cos (exampleTheta2 s),
        (8 / 5 : ℝ) * s,
        2 * s] := by
  rfl

/-- Second spacelike frame vector $V_{2,(2)}(s)$ along `exampleX2`. -/
noncomputable def exampleV2_2 (s : ℝ) : Fin 4 → ℝ :=
  ![(4 / 5 : ℝ) * cos (exampleTheta2 s),
    (4 / 5 : ℝ) * sin (exampleTheta2 s),
    -(3 / 5 : ℝ),
    0]

theorem exampleV2_2_def (s : ℝ) :
    exampleV2_2 s =
      ![(4 / 5 : ℝ) * cos (exampleTheta2 s),
        (4 / 5 : ℝ) * sin (exampleTheta2 s),
        -(3 / 5 : ℝ),
        0] := by
  rfl

/-- Transversal null frame vector $y_{(2)}(s)$ along `exampleX2`. -/
noncomputable def exampleY2 (s : ℝ) : Fin 4 → ℝ :=
  ![(3 / (10 * s ^ 2) - 6 / 5) * cos (exampleTheta2 s) + (2 / s) * sin (exampleTheta2 s),
    (3 / (10 * s ^ 2) - 6 / 5) * sin (exampleTheta2 s) - (2 / s) * cos (exampleTheta2 s),
    2 / (5 * s ^ 2) - 8 / 5,
    -1 / (2 * s ^ 2) - 2]

theorem exampleY2_def (s : ℝ) :
    exampleY2 s =
      ![(3 / (10 * s ^ 2) - 6 / 5) * cos (exampleTheta2 s) + (2 / s) * sin (exampleTheta2 s),
        (3 / (10 * s ^ 2) - 6 / 5) * sin (exampleTheta2 s) - (2 / s) * cos (exampleTheta2 s),
        2 / (5 * s ^ 2) - 8 / 5,
        -1 / (2 * s ^ 2) - 2] := by
  rfl

private lemma exampleTheta2_sin_sq (s : ℝ) :
    sin (exampleTheta2 s) ^ 2 = 1 - cos (exampleTheta2 s) ^ 2 :=
  eq_sub_of_add_eq (sin_sq_add_cos_sq (exampleTheta2 s))

theorem exampleY2_null {s : ℝ} (hs : s ≠ 0) :
    lorentzNormSq 2 (exampleY2 s) = 0 := by
  rw [lorentzNormSq_four]
  simp only [exampleY2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hs]; ring_nf; rw [exampleTheta2_sin_sq]; ring

theorem exampleX2_inner_Y2 {s : ℝ} (hs : s ≠ 0) :
    lorentzInner 2 (exampleX2 s) (exampleY2 s) = 1 := by
  rw [lorentzInner_four]
  simp only [exampleX2, exampleY2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hs]; ring_nf; rw [exampleTheta2_sin_sq]; ring

theorem exampleY2_inner_V1_2 {s : ℝ} (hs : s ≠ 0) :
    lorentzInner 2 (exampleY2 s) (exampleV1_2 s) = 0 := by
  rw [lorentzInner_four]
  simp only [exampleY2, exampleV1_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hs]; ring_nf; rw [exampleTheta2_sin_sq]; ring

theorem exampleY2_inner_V2_2 {s : ℝ} (hs : s ≠ 0) :
    lorentzInner 2 (exampleY2 s) (exampleV2_2 s) = 0 := by
  rw [lorentzInner_four]
  simp only [exampleY2, exampleV2_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hs]; ring_nf; rw [exampleTheta2_sin_sq]; ring

/-- Asymptotic orthonormal frame along `exampleX2` ($s > 0$), defaulting to
`PseudoEuclidean.stdAsymptoticOrthoFrame 2` at $s = 0$. -/
noncomputable def exampleFrame2 (s : ℝ) : AsymptoticOrthoFrame 2 :=
  if hs : s = 0 then PseudoEuclidean.stdAsymptoticOrthoFrame 2
  else
    { x := exampleX2 s
      y := exampleY2 s
      V := fun i ↦ if i.1 = 0 then exampleV1_2 s else exampleV2_2 s
      x_null := by
        refine lorentzInner_trig_zero (exampleTheta2 s) ((9 / 25 : ℝ) * s ^ 4) ?_
        simp only [exampleX2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      y_null := exampleY2_null hs
      x_inner_y := exampleX2_inner_Y2 hs
      x_inner_V := fun i ↦ by
        fin_cases i
        · refine lorentzInner_trig_zero (exampleTheta2 s) ((18 / 25 : ℝ) * s ^ 3) ?_
          simp only [exampleX2, exampleV1_2, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_zero (exampleTheta2 s) ((12 / 25 : ℝ) * s ^ 2) ?_
          simp only [exampleX2, exampleV2_2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      y_inner_V := fun i ↦ by
        fin_cases i
        · exact exampleY2_inner_V1_2 hs
        · exact exampleY2_inner_V2_2 hs
      V_orthonormal := fun i j ↦ by
        fin_cases i <;> fin_cases j
        · refine lorentzInner_trig_one (exampleTheta2 s) ((36 / 25 : ℝ) * s ^ 2 + 1) ?_
          simp only [exampleV1_2, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_zero (exampleTheta2 s) ((24 / 25 : ℝ) * s) ?_
          simp only [exampleV1_2, exampleV2_2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_zero (exampleTheta2 s) ((24 / 25 : ℝ) * s) ?_
          simp only [exampleV1_2, exampleV2_2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lorentzInner_trig_one (exampleTheta2 s) (16 / 25 : ℝ) ?_
          simp only [exampleV2_2, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring }

theorem exampleFrame2_x_of_ne_zero {s : ℝ} (hs : s ≠ 0) : (exampleFrame2 s).x = exampleX2 s := by
  delta exampleFrame2; rw [dite_eq_right hs]

theorem exampleFrame2_y_of_ne_zero {s : ℝ} (hs : s ≠ 0) : (exampleFrame2 s).y = exampleY2 s := by
  delta exampleFrame2; rw [dite_eq_right hs]

theorem exampleFrame2_V_zero_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (exampleFrame2 s).V ⟨0, by omega⟩ = exampleV1_2 s := by
  delta exampleFrame2; rw [dite_eq_right hs]; dsimp only; exact ite_eq_left (by decide)

theorem exampleFrame2_V_one_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (exampleFrame2 s).V ⟨1, by omega⟩ = exampleV2_2 s := by
  delta exampleFrame2; rw [dite_eq_right hs]; dsimp only; exact ite_eq_right (by decide)

private lemma hasDerivAt_cos_theta2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ cos (exampleTheta2 t)) (-sin (exampleTheta2 s) * (5 / (3 * s ^ 2))) s :=
  (Real.hasDerivAt_cos (exampleTheta2 s)).comp s (hasDerivAt_exampleTheta2 hs)

private lemma hasDerivAt_sin_theta2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ sin (exampleTheta2 t)) (cos (exampleTheta2 s) * (5 / (3 * s ^ 2))) s :=
  (Real.hasDerivAt_sin (exampleTheta2 s)).comp s (hasDerivAt_exampleTheta2 hs)

theorem hasDerivAt_exampleX2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleX2 (exampleV1_2 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  refine (hasDerivAt_vec4
    ((hid.pow 2).fun_mul ((hasDerivAt_cos_theta2 hs).const_mul (3 / 5 : ℝ)))
    ((hid.pow 2).fun_mul ((hasDerivAt_sin_theta2 hs).const_mul (3 / 5 : ℝ)))
    ((hid.pow 2).mul_const (4 / 5 : ℝ)) (hid.pow 2)).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleV1_2] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_exampleV1_2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleV1_2
      ((-1 / (2 * s ^ 4) : ℝ) • exampleX2 s - exampleY2 s +
        (-4 / (3 * s ^ 2) : ℝ) • exampleV2_2 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  refine (hasDerivAt_vec4
    (((hid.const_mul (6 / 5 : ℝ)).fun_mul (hasDerivAt_cos_theta2 hs)).sub
      (hasDerivAt_sin_theta2 hs))
    (((hid.const_mul (6 / 5 : ℝ)).fun_mul (hasDerivAt_sin_theta2 hs)).add
      (hasDerivAt_cos_theta2 hs))
    (hid.const_mul (8 / 5 : ℝ)) (hid.const_mul (2 : ℝ))).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleX2, exampleY2, exampleV2_2] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_exampleV2_2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleV2_2
      ((-8 / (3 * s ^ 3) : ℝ) • exampleX2 s - (-4 / (3 * s ^ 2) : ℝ) • exampleV1_2 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine (hasDerivAt_vec4
    ((hasDerivAt_cos_theta2 hs).const_mul (4 / 5 : ℝ))
    ((hasDerivAt_sin_theta2 hs).const_mul (4 / 5 : ℝ))
    (hasDerivAt_const s (-(3 / 5 : ℝ))) (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleX2, exampleV1_2] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_exampleY2 {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt exampleY2
      (-(-1 / (2 * s ^ 4) : ℝ) • exampleV1_2 s - (-8 / (3 * s ^ 3) : ℝ) • exampleV2_2 s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have h10s2 : (10 * s ^ 2 : ℝ) ≠ 0 := by positivity
  have h5s2 : (5 * s ^ 2 : ℝ) ≠ 0 := by positivity
  have h2s2 : (2 * s ^ 2 : ℝ) ≠ 0 := by positivity
  have ha := ((hasDerivAt_const s (3 : ℝ)).fun_div ((hid.pow 2).const_mul 10) h10s2).sub
    (hasDerivAt_const s (6 / 5 : ℝ))
  have hb := (hasDerivAt_const s (2 : ℝ)).fun_div hid hs0
  refine (hasDerivAt_vec4
    ((ha.fun_mul (hasDerivAt_cos_theta2 hs)).add (hb.fun_mul (hasDerivAt_sin_theta2 hs)))
    ((ha.fun_mul (hasDerivAt_sin_theta2 hs)).sub (hb.fun_mul (hasDerivAt_cos_theta2 hs)))
    (((hasDerivAt_const s (2 : ℝ)).fun_div ((hid.pow 2).const_mul 5) h5s2).sub
      (hasDerivAt_const s (8 / 5 : ℝ)))
    (((hasDerivAt_const s (-1 : ℝ)).fun_div ((hid.pow 2).const_mul 2) h2s2).sub
      (hasDerivAt_const s (2 : ℝ)))).congr_deriv ?_
  ext i; fin_cases i <;> simp [exampleV1_2, exampleV2_2] <;> field_simp [hs0] <;> ring

theorem hasDerivAt_frame2_x {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame2 t).x) ((exampleFrame2 s).V ⟨0, by omega⟩) s := by
  rw [exampleFrame2_V_zero_of_ne_zero (ne_of_gt hs)]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleX2 hs) fun _ ↦ exampleFrame2_x_of_ne_zero

theorem hasDerivAt_frame2_V_zero {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame2 t).V ⟨0, by omega⟩)
      ((-1 / (2 * s ^ 4) : ℝ) • (exampleFrame2 s).x - (exampleFrame2 s).y +
        (-4 / (3 * s ^ 2) : ℝ) • (exampleFrame2 s).V ⟨1, by omega⟩) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [exampleFrame2_x_of_ne_zero hs0, exampleFrame2_y_of_ne_zero hs0,
    exampleFrame2_V_one_of_ne_zero hs0]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleV1_2 hs)
    fun _ ↦ exampleFrame2_V_zero_of_ne_zero

theorem hasDerivAt_frame2_V_one {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame2 t).V ⟨1, by omega⟩)
      ((-8 / (3 * s ^ 3) : ℝ) • (exampleFrame2 s).x -
        (-4 / (3 * s ^ 2) : ℝ) • (exampleFrame2 s).V ⟨0, by omega⟩) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [exampleFrame2_x_of_ne_zero hs0, exampleFrame2_V_zero_of_ne_zero hs0]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleV2_2 hs)
    fun _ ↦ exampleFrame2_V_one_of_ne_zero

theorem hasDerivAt_frame2_y {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun t ↦ (exampleFrame2 t).y)
      (-(-1 / (2 * s ^ 4) : ℝ) • (exampleFrame2 s).V ⟨0, by omega⟩ -
        (-8 / (3 * s ^ 3) : ℝ) • (exampleFrame2 s).V ⟨1, by omega⟩) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [exampleFrame2_V_zero_of_ne_zero hs0, exampleFrame2_V_one_of_ne_zero hs0]
  exact hasDerivAt_congr_Ioi hs (hasDerivAt_exampleY2 hs) fun _ ↦ exampleFrame2_y_of_ne_zero

/-- Second unit-speed Frenet curve `exampleCurve2` on $I = (0, \infty)$ in $\mathbb{Q}^3 \subset
E_1^4$ with $\kappa_1(s) = -1/(2s^4)$, $\kappa_2(s) = -8/(3s^3)$, and $\tau_1(s) = -4/(3s^2)$. -/
noncomputable def exampleCurve2 : LightlikeConeFrenetCurve 2 (Set.Ioi (0 : ℝ)) where
  dim_ge_two := le_refl 2
  frame := exampleFrame2
  κ := fun i s ↦ if i.1 = 0 then -1 / (2 * s ^ 4) else -8 / (3 * s ^ 3)
  τ := fun _ s ↦ -4 / (3 * s ^ 2)
  x_diff _ hs := (hasDerivAt_frame2_x hs).differentiableAt
  y_diff _ hs := (hasDerivAt_frame2_y hs).differentiableAt
  V_diff i _ hs := by
    fin_cases i
    · exact (hasDerivAt_frame2_V_zero hs).differentiableAt
    · exact (hasDerivAt_frame2_V_one hs).differentiableAt
  deriv_x _ hs := (hasDerivAt_frame2_x hs).deriv
  deriv_V_first _ hs := (hasDerivAt_frame2_V_zero hs).deriv
  deriv_V_mid _ hi1 hi2 := by omega
  deriv_V_last _ hs := (hasDerivAt_frame2_V_one hs).deriv
  deriv_y _ hs := by
    rw [(hasDerivAt_frame2_y hs).deriv, Fin.sum_univ_two]
    simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    module

theorem exampleCurve2_frame_eq : exampleCurve2.frame = exampleFrame2 := by
  rfl

theorem exampleCurve2_x {s : ℝ} (hs : s ≠ 0) : exampleCurve2.x s = exampleX2 s :=
  exampleFrame2_x_of_ne_zero hs

theorem exampleCurve2_y {s : ℝ} (hs : s ≠ 0) : exampleCurve2.y s = exampleY2 s :=
  exampleFrame2_y_of_ne_zero hs

theorem exampleCurve2_V_zero {s : ℝ} (hs : s ≠ 0) :
    exampleCurve2.V ⟨0, by omega⟩ s = exampleV1_2 s :=
  exampleFrame2_V_zero_of_ne_zero hs

theorem exampleCurve2_V_one {s : ℝ} (hs : s ≠ 0) :
    exampleCurve2.V ⟨1, by omega⟩ s = exampleV2_2 s :=
  exampleFrame2_V_one_of_ne_zero hs

theorem exampleCurve2_κ_zero (s : ℝ) :
    exampleCurve2.κ ⟨0, by omega⟩ s = -1 / (2 * s ^ 4) := by
  rfl

theorem exampleCurve2_κ_one (s : ℝ) :
    exampleCurve2.κ ⟨1, by omega⟩ s = -8 / (3 * s ^ 3) := by
  rfl

theorem exampleCurve2_τ_zero (s : ℝ) :
    exampleCurve2.τ ⟨0, by omega⟩ s = -4 / (3 * s ^ 2) := by
  rfl

/-- Genuine $V_2$-slant helix witness on `exampleCurve2` with unit spacelike axis
$W_{\mathrm{space}} = (0, 0, 1, 0)$ ($\eta_3 = -3/5$) and non-constant inner product
$\eta_2(s) = \langle V_{1,(2)}(s), W_{\mathrm{space}} \rangle = \frac{8}{5} s$. -/
noncomputable def exampleSlantHelixNonconstEta2 : VnSlantHelix exampleCurve2 where
  hI := isOpen_Ioi
  W := spacelikeAxis
  η_last := -(3 / 5 : ℝ)
  κ_ne_zero i {s} hs := by
    have hs0 : s ≠ 0 := ne_of_gt hs
    fin_cases i
    · rw [exampleCurve2_κ_zero]; positivity
    · rw [exampleCurve2_κ_one]; positivity
  τ_ne_zero j {s} hs := by
    have hs0 : s ≠ 0 := ne_of_gt hs
    fin_cases j
    rw [exampleCurve2_τ_zero]; positivity
  W_unit := by rw [lorentzNormSq_four]; simp [spacelikeAxis]
  η_last_ne_zero := by norm_num
  V_last_inner_W s hs := by
    rw [exampleCurve2_V_one (ne_of_gt hs), lorentzInner_four]
    simp [exampleV2_2, spacelikeAxis]

/-- Non-vacuity witness: `exampleCurve2` satisfies `IsVnSlantHelix`. -/
theorem exampleCurve2_isVnSlantHelix : IsVnSlantHelix exampleCurve2 := by
  rw [isVnSlantHelix_iff]
  exact ⟨exampleSlantHelixNonconstEta2⟩

theorem exampleSlantHelixNonconstEta2_W :
    exampleSlantHelixNonconstEta2.W = spacelikeAxis := by
  rfl

theorem exampleSlantHelixNonconstEta2_η_last :
    exampleSlantHelixNonconstEta2.η_last = -(3 / 5 : ℝ) := by
  rfl

end Papers.arxiv_2510_20396
