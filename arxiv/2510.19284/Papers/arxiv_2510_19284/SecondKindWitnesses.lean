module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.FirstKindWitnesses
public import Papers.arxiv_2510_19284.SecondKindReductions
public import Papers.arxiv_2510_19284.BacklundSecondKind
public import Papers.arxiv_2510_19284.OmegaSurfaces

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Kind, Bäcklund, Bianchi–Darboux, and Ω-Surface Witnesses

Explicit non-degenerate curved witnesses in `ℝ³` establishing joint satisfiability of all
2nd-kind, Bäcklund, Bianchi–Darboux, and Demoulin `Ω`-surface theorems of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **`pseudosphereMembraneOSurfaceSecondKind`**: Beltrami's pseudosphere on `{pt | 0 < pt 0}`
   for any `q_n ≠ 0` (`ξ = 0`, `h = 0`, `α(x, y) = arcsin(sech x)`), inhabiting
   `MembraneOSurfaceSecondKind`.
2. **`pseudosphere_thm_main2_2nd_witness`**: explicit 1-soliton Lax pair on an open rectangle
   `U_ps ⊆ {pt | 0 < pt 0}` inhabited by `(3 / 2, 1 / 20)` (`q_n = 2`, `m = 3 / 2`), verifying
   every hypothesis and conclusion of `thm_main2_2nd`.
3. **`bianchi_darboux_cmc_witness`**: global `Set.univ` joint witness (`q_n = 2`, `m = 25 / 32`,
   `α = 0`) satisfying every hypothesis and conclusion of `bianchi_darboux_cmc_reduction`.
4. **`omegaTriplet_orthogonality_witness`**: non-degenerate Combescure triplet witness for
   `omegaTriplet_orthogonality_iff`.

## Main declarations

- `Papers.arxiv_2510_19284.pseudosphereMembraneOSurfaceSecondKind`,
  `Papers.arxiv_2510_19284.pseudosphere_sin_alpha`,
  `Papers.arxiv_2510_19284.pseudosphere_cos_alpha`,
  `Papers.arxiv_2510_19284.pseudosphere_alpha_partialX`,
  `Papers.arxiv_2510_19284.pseudosphere_alpha_partialY`,
  `Papers.arxiv_2510_19284.pseudosphere_thm_main2_2nd_witness`,
  `Papers.arxiv_2510_19284.bianchi_darboux_cmc_witness`,
  `Papers.arxiv_2510_19284.omegaTriplet_orthogonality_witness`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Pseudosphere `MembraneOSurfaceSecondKind` witness -/

private lemma pseudosphere_sech_pos (x : ℝ) : 0 < 1 / Real.cosh x :=
  div_pos zero_lt_one (Real.cosh_pos x)

private lemma pseudosphere_sech_lt_one {x : ℝ} (hx : 0 < x) : 1 / Real.cosh x < 1 :=
  (div_lt_one (Real.cosh_pos x)).mpr (Real.one_lt_cosh.mpr hx.ne')

private lemma pseudosphere_tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos ((Real.sinh_pos_iff (x := x)).mpr hx) (Real.cosh_pos x)

/-- `sin (arcsin (sech x)) = sech x` on `0 < x`. -/
theorem pseudosphere_sin_alpha {x : ℝ} (hx : 0 < x) :
    Real.sin (Real.arcsin (1 / Real.cosh x)) = 1 / Real.cosh x :=
  Real.sin_arcsin (by linarith [pseudosphere_sech_pos x]) (pseudosphere_sech_lt_one hx).le

/-- `cos (arcsin (sech x)) = tanh x` on `0 < x`. -/
theorem pseudosphere_cos_alpha {x : ℝ} (hx : 0 < x) :
    Real.cos (Real.arcsin (1 / Real.cosh x)) = Real.tanh x := by
  rw [Real.cos_arcsin, show 1 - (1 / Real.cosh x) ^ 2 = Real.tanh x ^ 2 by
    linarith [tanh_sq_add_sech_sq x]]
  exact Real.sqrt_sq (pseudosphere_tanh_pos hx).le

private lemma pseudosphere_hasDerivAt_arcsin_sech {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.arcsin (1 / Real.cosh t)) (-1 / Real.cosh x) x := by
  have h1 : 1 / Real.cosh x ≠ -1 := by linarith [pseudosphere_sech_pos x]
  have h2 : 1 / Real.cosh x ≠ 1 := (pseudosphere_sech_lt_one hx).ne
  have hcomp := (Real.hasDerivAt_arcsin h1 h2).comp x (hasDerivAt_sech x)
  have hsqrt : √(1 - (1 / Real.cosh x) ^ 2) = Real.tanh x := by
    rw [show 1 - (1 / Real.cosh x) ^ 2 = Real.tanh x ^ 2 by
      linarith [tanh_sq_add_sech_sq x]]
    exact Real.sqrt_sq (pseudosphere_tanh_pos hx).le
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsh : Real.sinh x ≠ 0 := ((Real.sinh_pos_iff (x := x)).mpr hx).ne'
  have hval : 1 / √(1 - (1 / Real.cosh x) ^ 2) * (-Real.sinh x / Real.cosh x ^ 2) =
      -1 / Real.cosh x := by
    rw [hsqrt, Real.tanh_eq_sinh_div_cosh]
    field_simp [hch, hsh]
  rwa [hval] at hcomp

/-- Explicit `MembraneOSurfaceSecondKind {pt : Plane2 | 0 < pt 0} q_n` witness on Beltrami's
pseudosphere for any `q_n ≠ 0` (`ξ = 0`, `h = 0`, `α(x, y) = arcsin(sech x)`). -/
def pseudosphereMembraneOSurfaceSecondKind (q_n : ℝ) (hqn : q_n ≠ 0) :
    MembraneOSurfaceSecondKind {pt : Plane2 | 0 < pt 0} q_n where
  toMembraneOSurface := pseudosphereMembraneOSurface q_n
  q_n_ne_zero := hqn
  h _ := 0
  α pt := Real.arcsin (1 / Real.cosh (pt 0))
  ξ _ := 0
  contDiff_h := contDiffOn_const
  contDiff_α := by
    have hsech : ContDiff ℝ 2 (fun pt : Plane2 ↦ 1 / Real.cosh (pt 0)) :=
      contDiff_const.div (Real.contDiff_cosh.comp contDiff_coord0)
        fun z ↦ (Real.cosh_pos (z 0)).ne'
    intro pt hpt
    have h1 : 1 / Real.cosh (pt 0) ≠ -1 := by linarith [pseudosphere_sech_pos (pt 0)]
    have h2 : 1 / Real.cosh (pt 0) ≠ 1 := (pseudosphere_sech_lt_one hpt).ne
    exact ((Real.contDiffAt_arcsin h1 h2 (n := 2)).comp pt (hsech.contDiffAt)).contDiffWithinAt
  contDiff_ξ := contDiffOn_const
  sin_α_ne_zero pt hpt := by
    rw [pseudosphere_sin_alpha hpt]
    exact (pseudosphere_sech_pos (pt 0)).ne'
  cos_α_ne_zero pt hpt := by
    rw [pseudosphere_cos_alpha hpt]
    exact (pseudosphere_tanh_pos hpt).ne'
  H₀_eq pt hpt := by
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
    have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
    simp only [pseudosphereMembraneOSurface_toCurvatureLineSurface,
      pseudosphereSurface_κ₁, pseudosphereSurface_A₁, Real.exp_zero, one_mul,
      pseudosphere_sin_alpha hpt, Real.tanh_eq_sinh_div_cosh]
    field_simp [hch, hsh]
  K₀_eq pt hpt := by
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
    simp only [pseudosphereMembraneOSurface_toCurvatureLineSurface,
      pseudosphereSurface_κ₂, pseudosphereSurface_A₂, Real.exp_zero,
      pseudosphere_cos_alpha hpt, Real.tanh_eq_sinh_div_cosh]
    field_simp [hch]
  A₁_eq pt hpt := by
    simp only [pseudosphereMembraneOSurface_toCurvatureLineSurface,
      pseudosphereSurface_A₁, pseudosphere_cos_alpha hpt, zero_mul, add_zero]
  A₂_eq pt hpt := by
    simp only [pseudosphereMembraneOSurface_toCurvatureLineSurface,
      pseudosphereSurface_A₂, pseudosphere_sin_alpha hpt, zero_mul, sub_zero]
  firstIntegralX_norm pt hpt := by
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
    have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
    have hch2 := Real.cosh_sq_sub_sinh_sq (pt 0)
    simp only [pseudosphereMembraneOSurface_toCurvatureLineSurface,
      pseudosphereMembraneOSurface_T₂, pseudosphereSurface_A₁, pseudosphereSurface_κ₁,
      Real.tanh_eq_sinh_div_cosh]
    generalize Real.cosh (pt 0) = ch, Real.sinh (pt 0) = sh at hch hsh hch2 ⊢
    field_simp [hch, hsh]
    linarith
  firstIntegralY_norm pt hpt := by
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
    have hch2 := Real.cosh_sq_sub_sinh_sq (pt 0)
    simp only [pseudosphereMembraneOSurface_toCurvatureLineSurface,
      pseudosphereMembraneOSurface_T₁, pseudosphereSurface_A₂, pseudosphereSurface_κ₂]
    generalize Real.cosh (pt 0) = ch, Real.sinh (pt 0) = sh at hch hch2 ⊢
    field_simp [hch]
    linarith

@[simp] theorem pseudosphereMembraneOSurfaceSecondKind_toMembraneOSurface
    (q_n : ℝ) (hqn : q_n ≠ 0) :
    (pseudosphereMembraneOSurfaceSecondKind q_n hqn).toMembraneOSurface =
      pseudosphereMembraneOSurface q_n := by rfl

@[simp] theorem pseudosphereMembraneOSurfaceSecondKind_h
    (q_n : ℝ) (hqn : q_n ≠ 0) (pt : Plane2) :
    (pseudosphereMembraneOSurfaceSecondKind q_n hqn).h pt = 0 := by rfl

@[simp] theorem pseudosphereMembraneOSurfaceSecondKind_α
    (q_n : ℝ) (hqn : q_n ≠ 0) (pt : Plane2) :
    (pseudosphereMembraneOSurfaceSecondKind q_n hqn).α pt =
      Real.arcsin (1 / Real.cosh (pt 0)) := by rfl

@[simp] theorem pseudosphereMembraneOSurfaceSecondKind_ξ
    (q_n : ℝ) (hqn : q_n ≠ 0) (pt : Plane2) :
    (pseudosphereMembraneOSurfaceSecondKind q_n hqn).ξ pt = 0 := by rfl

/-- First coordinate derivative `α_x = -sech x` on `pseudosphereMembraneOSurfaceSecondKind`. -/
theorem pseudosphere_alpha_partialX {q_n : ℝ} (hqn : q_n ≠ 0) {pt : Plane2} (hpt : 0 < pt 0) :
    partialX (pseudosphereMembraneOSurfaceSecondKind q_n hqn).α pt = -1 / Real.cosh (pt 0) :=
  partialX_comp_coord0 (pseudosphere_hasDerivAt_arcsin_sech hpt)

/-- Second coordinate derivative `α_y = 0` on `pseudosphereMembraneOSurfaceSecondKind`. -/
theorem pseudosphere_alpha_partialY {q_n : ℝ} (hqn : q_n ≠ 0) {pt : Plane2} (hpt : 0 < pt 0) :
    partialY (pseudosphereMembraneOSurfaceSecondKind q_n hqn).α pt = 0 :=
  partialY_comp_coord0 (pseudosphere_hasDerivAt_arcsin_sech hpt).differentiableAt

/-! ### Joint `thm_main2_2nd` 1-soliton witness on Beltrami's pseudosphere -/

private lemma hasDerivAt_two_mul (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
  simpa using (hasDerivAt_id y).const_mul (2 : ℝ)

private lemma contDiff_two_coord1 : ContDiff ℝ 2 (fun pt : Plane2 ↦ 2 * pt 1) :=
  contDiff_const.mul contDiff_coord1

private lemma hasDerivAt_sin2y (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * y)) y := by
  rw [mul_comm]
  simpa only [Function.comp_def] using (Real.hasDerivAt_sin (2 * y)).comp y (hasDerivAt_two_mul y)

private lemma hasDerivAt_cos2y (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * y)) y := by
  have hval : -Real.sin (2 * y) * 2 = -2 * Real.sin (2 * y) := by ring
  rw [← hval]
  simpa only [Function.comp_def] using (Real.hasDerivAt_cos (2 * y)).comp y (hasDerivAt_two_mul y)

private lemma one_lt_sinh_of_one_lt {x : ℝ} (hx : 1 < x) : 1 < Real.sinh x := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hex : (2.7182818283 : ℝ) < Real.exp x := lt_trans he1 (Real.exp_lt_exp.mpr hx)
  have henx : Real.exp (-x) < (2.7182818283 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) hex
  rw [Real.sinh_eq]
  linarith

/-- Joint witness on the nonempty open rectangle
`U_ps = {pt : Plane2 | 1 < pt 0 ∧ pt 0 < 2 ∧ 0 < pt 1 ∧ pt 1 < 1 / 10}` satisfying every
hypothesis and conclusion of `thm_main2_2nd` on `pseudosphereMembraneOSurfaceSecondKind 2` with
spectral parameter `m = 3 / 2`. -/
theorem pseudosphere_thm_main2_2nd_witness :
    let U_ps : Set Plane2 :=
      {pt : Plane2 | 1 < pt 0 ∧ pt 0 < 2 ∧ 0 < pt 1 ∧ pt 1 < 1 / 10}
    let M := pseudosphereMembraneOSurfaceSecondKind 2 (by norm_num)
    let lam : Plane2 → ℝ := fun pt ↦ -Real.sin (2 * pt 1) / Real.cosh (pt 0)
    let mu : Plane2 → ℝ := fun pt ↦ 2 * Real.cos (2 * pt 1)
    let om : Plane2 → ℝ := fun pt ↦ 1 - Real.tanh (pt 0) * Real.sin (2 * pt 1)
    let phi : Plane2 → ℝ := fun pt ↦ Real.sin (2 * pt 1) / Real.cosh (pt 0)
    let chi : Plane2 → ℝ := fun pt ↦ 8 / 3 - om pt
    let nu : Plane2 → ℝ := fun z ↦ backlundNu 2 (om z) (phi z) (chi z)
    let ξ' : Plane2 → ℝ := fun z ↦ backlundSecondKindXi 2 (M.h z) (M.ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundSecondKindAlpha (M.h z) (M.α z) (M.ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundSecondKindH 2 (M.h z) (M.ξ z) (om z) (phi z) (chi z)
    IsOpen U_ps ∧
    WithLp.toLp 2 ![3 / 2, 1 / 20] ∈ U_ps ∧
    (∀ pt ∈ U_ps,
      0 < om pt ∧ 0 < nu pt ∧ 0 < h' pt ∧
      Real.sin (α' pt) ≠ 0 ∧ Real.cos (α' pt) ≠ 0 ∧
      scalarLaxPairInvariant 2 (3 / 2) (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0) ∧
    GoverningSecondKind U_ps M.h M.α M.ξ ∧
    ScalarLaxPair U_ps 2 (3 / 2)
      (fun z ↦ -partialY M.α z - partialY M.ξ z * (Real.sin (M.α z) / Real.cos (M.α z)))
      (fun z ↦ partialX M.α z - partialX M.ξ z * (Real.cos (M.α z) / Real.sin (M.α z)))
      (fun z ↦ Real.cos (M.α z) + M.h z * Real.sin (M.α z))
      (fun z ↦ Real.sin (M.α z) - M.h z * Real.cos (M.α z))
      (fun z ↦ -(2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 - M.h z ^ 2) * Real.sin (M.α z) - 2 * M.h z * Real.cos (M.α z)))
      (fun z ↦ (2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 - M.h z ^ 2) * Real.cos (M.α z) + 2 * M.h z * Real.sin (M.α z)))
      (fun z ↦ Real.exp (M.ξ z) * Real.sin (M.α z))
      (fun z ↦ -Real.exp (M.ξ z) * Real.cos (M.α z))
      lam mu om phi chi ∧
    (∀ pt ∈ U_ps,
      let H₀ := Real.exp (M.ξ pt) * Real.sin (M.α pt)
      let K₀ := -Real.exp (M.ξ pt) * Real.cos (M.α pt)
      let A₁ := Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)
      let A₂ := Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt)
      let A₁b := -(2 / 2 : ℝ) * Real.exp (-M.ξ pt) *
        ((1 - M.h pt ^ 2) * Real.sin (M.α pt) - 2 * M.h pt * Real.cos (M.α pt))
      let A₂b := (2 / 2 : ℝ) * Real.exp (-M.ξ pt) *
        ((1 - M.h pt ^ 2) * Real.cos (M.α pt) + 2 * M.h pt * Real.sin (M.α pt))
      let H := backlundAuxH 2 (3 / 2) H₀ A₁ A₁b (om pt) (phi pt) (nu pt)
      let K := backlundAuxK 2 (3 / 2) K₀ A₂ A₂b (om pt) (phi pt) (nu pt)
      backlundA₁ A₁ H (3 / 2) (om pt) (phi pt) (nu pt) =
        Real.cos (α' pt) + h' pt * Real.sin (α' pt) ∧
      backlundA₂ A₂ K (3 / 2) (om pt) (phi pt) (nu pt) =
        Real.sin (α' pt) - h' pt * Real.cos (α' pt) ∧
      backlundH₀ H₀ H (3 / 2) (nu pt) = Real.exp (ξ' pt) * Real.sin (α' pt) ∧
      backlundK₀ K₀ K (3 / 2) (nu pt) = -Real.exp (ξ' pt) * Real.cos (α' pt)) ∧
    GoverningSecondKind U_ps h' α' ξ' := by
  dsimp only
  let U_ps : Set Plane2 := {pt : Plane2 | 1 < pt 0 ∧ pt 0 < 2 ∧ 0 < pt 1 ∧ pt 1 < 1 / 10}
  let M := pseudosphereMembraneOSurfaceSecondKind 2 (by norm_num)
  let lam : Plane2 → ℝ := fun pt ↦ -Real.sin (2 * pt 1) / Real.cosh (pt 0)
  let mu : Plane2 → ℝ := fun pt ↦ 2 * Real.cos (2 * pt 1)
  let om : Plane2 → ℝ := fun pt ↦ 1 - Real.tanh (pt 0) * Real.sin (2 * pt 1)
  let phi : Plane2 → ℝ := fun pt ↦ Real.sin (2 * pt 1) / Real.cosh (pt 0)
  let chi : Plane2 → ℝ := fun pt ↦ 8 / 3 - om pt
  have hU_open : IsOpen U_ps :=
    (isOpen_lt continuous_const contDiff_coord0.continuous).inter
      ((isOpen_lt contDiff_coord0.continuous continuous_const).inter
        ((isOpen_lt continuous_const contDiff_coord1.continuous).inter
          (isOpen_lt contDiff_coord1.continuous continuous_const)))
  have hU_sub : U_ps ⊆ {pt : Plane2 | 0 < pt 0} := fun _ hpt ↦ lt_trans zero_lt_one hpt.1
  have hpt₀ : WithLp.toLp 2 ![3 / 2, 1 / 20] ∈ U_ps := by norm_num [U_ps]
  have hsin2_bounds : ∀ pt ∈ U_ps, 0 < Real.sin (2 * pt 1) ∧ Real.sin (2 * pt 1) < 1 / 5 := by
    intro pt hpt
    have h2y_pos : 0 < 2 * pt 1 := by linarith [hpt.2.2.1]
    have h2y_lt : 2 * pt 1 < 1 / 5 := by linarith [hpt.2.2.2]
    have h2y_pi : 2 * pt 1 < Real.pi := by linarith [Real.pi_gt_three]
    exact ⟨Real.sin_pos_of_pos_of_lt_pi h2y_pos h2y_pi, lt_trans (Real.sin_lt h2y_pos) h2y_lt⟩
  have htanh_bounds : ∀ pt ∈ U_ps, 0 < Real.tanh (pt 0) ∧ Real.tanh (pt 0) < 1 := by
    intro pt hpt
    have hx_pos : 0 < pt 0 := hU_sub hpt
    have hlt : Real.sinh (pt 0) < Real.cosh (pt 0) := by
      have hdiff : Real.cosh (pt 0) - Real.sinh (pt 0) = Real.exp (-pt 0) := by
        rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
      linarith [Real.exp_pos (-pt 0)]
    refine ⟨pseudosphere_tanh_pos hx_pos, ?_⟩
    rw [Real.tanh_eq_sinh_div_cosh]
    exact (div_lt_one (Real.cosh_pos _)).mpr hlt
  have hom_bounds : ∀ pt ∈ U_ps, 4 / 5 < om pt ∧ om pt < 1 := by
    intro pt hpt
    obtain ⟨hs0, hs1⟩ := hsin2_bounds pt hpt
    obtain ⟨ht0, ht1⟩ := htanh_bounds pt hpt
    have hprod_pos : 0 < Real.tanh (pt 0) * Real.sin (2 * pt 1) := mul_pos ht0 hs0
    have hprod_lt : Real.tanh (pt 0) * Real.sin (2 * pt 1) < 1 / 5 := by nlinarith
    dsimp only [om]; constructor <;> linarith
  have hphi_bounds : ∀ pt ∈ U_ps, 0 < phi pt ∧ phi pt < 1 / 5 := by
    intro pt hpt
    obtain ⟨hs0, hs1⟩ := hsin2_bounds pt hpt
    have hch_gt : 1 < Real.cosh (pt 0) := Real.one_lt_cosh.mpr (hU_sub hpt).ne'
    have hch_pos : 0 < Real.cosh (pt 0) := Real.cosh_pos _
    dsimp only [phi]
    refine ⟨div_pos hs0 hch_pos, ?_⟩
    rw [div_lt_iff₀ hch_pos]
    nlinarith
  have hom_ne : ∀ pt ∈ U_ps, om pt ≠ 0 :=
    fun pt hpt ↦ (lt_trans (by norm_num) (hom_bounds pt hpt).1).ne'
  have hnu_pos : ∀ pt ∈ U_ps, 0 < backlundNu 2 (om pt) (phi pt) (chi pt) := by
    intro pt hpt
    obtain ⟨hom45, hom1⟩ := hom_bounds pt hpt
    obtain ⟨hph0, hph1⟩ := hphi_bounds pt hpt
    have hph2 : phi pt ^ 2 < 1 / 25 := by nlinarith
    have hq_lt : phi pt ^ 2 / om pt < 1 / 20 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hom45)]
      linarith
    rw [backlundNu_def]
    dsimp only [chi]
    linarith [mul_div_mul_left (phi pt ^ 2) (om pt) two_ne_zero]
  have hnu_ne : ∀ pt ∈ U_ps, backlundNu 2 (om pt) (phi pt) (chi pt) ≠ 0 :=
    fun pt hpt ↦ (hnu_pos pt hpt).ne'
  have ht_bounds : ∀ pt ∈ U_ps,
      -(1 / 4 : ℝ) < backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ∧
      backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) < 0 := by
    intro pt hpt
    obtain ⟨hom45, _⟩ := hom_bounds pt hpt
    obtain ⟨hph0, hph1⟩ := hphi_bounds pt hpt
    have hom_pos : 0 < om pt := lt_trans (by norm_num) hom45
    rw [backlundFirstKindT_def]
    simp only [M, pseudosphereMembraneOSurfaceSecondKind, Real.exp_zero, mul_one, zero_sub]
    refine ⟨?_, neg_lt_zero.mpr (div_pos hph0 hom_pos)⟩
    rw [neg_lt_neg_iff, div_lt_iff₀ hom_pos]
    linarith
  have ht_pos : ∀ pt ∈ U_ps,
      0 < (2 / 2 : ℝ) * (om pt / backlundNu 2 (om pt) (phi pt) (chi pt)) * Real.exp (-M.ξ pt) *
        (1 + backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) := fun pt hpt ↦ by
    have hom_p : 0 < om pt := lt_trans (by norm_num) (hom_bounds pt hpt).1
    have hnu_p : 0 < backlundNu 2 (om pt) (phi pt) (chi pt) := hnu_pos pt hpt
    have h1t : 0 < 1 + backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2 := by positivity
    simp only [M, pseudosphereMembraneOSurfaceSecondKind, neg_zero, Real.exp_zero]
    positivity
  have hsin_α'_pos : ∀ pt ∈ U_ps,
      0 < Real.sin (backlundSecondKindAlpha (M.h pt) (M.α pt) (M.ξ pt) (om pt) (phi pt)) := by
    intro pt hpt
    rw [(backlundSecondKind_sin_cos_alpha' (h := M.h pt) (α := M.α pt) (ξ := M.ξ pt)
      (om := om pt) (phi := phi pt)).1]
    obtain ⟨htl, htu⟩ := ht_bounds pt hpt
    have h1t2 : 0 < 1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2 := by nlinarith
    have hs_pos : 0 < Real.sin (M.α pt) := by
      simp only [M, pseudosphereMembraneOSurfaceSecondKind]
      rw [pseudosphere_sin_alpha (hU_sub hpt)]
      exact pseudosphere_sech_pos (pt 0)
    have hc_pos : 0 < Real.cos (M.α pt) := by
      simp only [M, pseudosphereMembraneOSurfaceSecondKind]
      rw [pseudosphere_cos_alpha (hU_sub hpt)]
      exact pseudosphere_tanh_pos (hU_sub hpt)
    have hnum_pos : 0 < (1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) *
        Real.sin (M.α pt) - 2 * backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) *
        Real.cos (M.α pt) := by nlinarith
    exact div_pos hnum_pos (by positivity)
  have hcos_α'_pos : ∀ pt ∈ U_ps,
      0 < Real.cos (backlundSecondKindAlpha (M.h pt) (M.α pt) (M.ξ pt) (om pt) (phi pt)) := by
    intro pt hpt
    rw [(backlundSecondKind_sin_cos_alpha' (h := M.h pt) (α := M.α pt) (ξ := M.ξ pt)
      (om := om pt) (phi := phi pt)).2]
    obtain ⟨htl, htu⟩ := ht_bounds pt hpt
    have h1t2_gt : (15 / 16 : ℝ) <
        1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2 := by nlinarith
    have hsh_gt : 1 < Real.sinh (pt 0) := one_lt_sinh_of_one_lt hpt.1
    have hch_pos : 0 < Real.cosh (pt 0) := Real.cosh_pos _
    have hs_eq : Real.sin (M.α pt) = 1 / Real.cosh (pt 0) := by
      simp only [M, pseudosphereMembraneOSurfaceSecondKind]
      exact pseudosphere_sin_alpha (hU_sub hpt)
    have hc_eq : Real.cos (M.α pt) = Real.sinh (pt 0) / Real.cosh (pt 0) := by
      simp only [M, pseudosphereMembraneOSurfaceSecondKind]
      rw [pseudosphere_cos_alpha (hU_sub hpt), Real.tanh_eq_sinh_div_cosh]
    have hnum_gt : (7 / 16 : ℝ) <
        (1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) * Real.sinh (pt 0) +
          2 * backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) := by nlinarith
    have hnum_pos : 0 < (1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) *
        Real.cos (M.α pt) + 2 * backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) *
        Real.sin (M.α pt) := by
      rw [hc_eq, hs_eq, show (1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) *
          (Real.sinh (pt 0) / Real.cosh (pt 0)) +
          2 * backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) * (1 / Real.cosh (pt 0)) =
          ((1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) * Real.sinh (pt 0) +
            2 * backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt)) / Real.cosh (pt 0) by ring]
      exact div_pos (lt_trans (by norm_num) hnum_gt) hch_pos
    exact div_pos hnum_pos (by positivity)
  have hhp_pos : ∀ pt ∈ U_ps,
      0 < backlundSecondKindH 2 (M.h pt) (M.ξ pt) (om pt) (phi pt) (chi pt) := fun pt hpt ↦ by
    rw [backlundSecondKindH_def]
    have ht_neg : 0 < -backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) :=
      neg_pos.mpr (ht_bounds pt hpt).2
    have hph_p : 0 < phi pt := (hphi_bounds pt hpt).1
    have hom_p : 0 < om pt := lt_trans (by norm_num) (hom_bounds pt hpt).1
    have hex_p : 0 <
        Real.exp (backlundSecondKindXi 2 (M.h pt) (M.ξ pt) (om pt) (phi pt) (chi pt)) :=
      Real.exp_pos _
    positivity
  have hinv : ∀ pt ∈ U_ps,
      scalarLaxPairInvariant 2 (3 / 2) (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0 := by
    intro pt hpt
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos _).ne'
    have hch2 := Real.cosh_sq_sub_sinh_sq (pt 0)
    have hsc := Real.sin_sq_add_cos_sq (2 * pt 1)
    rw [scalarLaxPairInvariant_def]
    dsimp only [lam, mu, om, phi, chi]
    rw [Real.tanh_eq_sinh_div_cosh]
    generalize Real.cosh (pt 0) = ch, Real.sinh (pt 0) = sh,
      Real.sin (2 * pt 1) = sy, Real.cos (2 * pt 1) = cy at hch hch2 hsc ⊢
    field_simp [hch]
    linear_combination 4 * ch ^ 2 * hsc - 4 * sy ^ 2 * hch2
  obtain ⟨_, _, hgov_full, _⟩ := thm_main1_2nd M
  have hgov : GoverningSecondKind U_ps M.h M.α M.ξ := by
    rw [GoverningSecondKind_def] at hgov_full ⊢
    exact fun pt hpt ↦ hgov_full pt (hU_sub hpt)
  have hcd_lam : ContDiffOn ℝ 2 lam U_ps :=
    (((Real.contDiff_sin.comp contDiff_two_coord1).neg).div
      (Real.contDiff_cosh.comp contDiff_coord0) fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
  have hcd_mu : ContDiffOn ℝ 2 mu U_ps :=
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_two_coord1)).contDiffOn
  have hcd_om : ContDiffOn ℝ 2 om U_ps :=
    (contDiff_const.sub ((contDiff_tanh.comp contDiff_coord0).mul
      (Real.contDiff_sin.comp contDiff_two_coord1))).contDiffOn
  have hcd_phi : ContDiffOn ℝ 2 phi U_ps :=
    ((Real.contDiff_sin.comp contDiff_two_coord1).div
      (Real.contDiff_cosh.comp contDiff_coord0) fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
  have hcd_chi : ContDiffOn ℝ 2 chi U_ps :=
    (contDiff_const.sub (contDiff_const.sub ((contDiff_tanh.comp contDiff_coord0).mul
      (Real.contDiff_sin.comp contDiff_two_coord1)))).contDiffOn
  have hlax : ScalarLaxPair U_ps 2 (3 / 2)
      (fun z ↦ -partialY M.α z - partialY M.ξ z * (Real.sin (M.α z) / Real.cos (M.α z)))
      (fun z ↦ partialX M.α z - partialX M.ξ z * (Real.cos (M.α z) / Real.sin (M.α z)))
      (fun z ↦ Real.cos (M.α z) + M.h z * Real.sin (M.α z))
      (fun z ↦ Real.sin (M.α z) - M.h z * Real.cos (M.α z))
      (fun z ↦ -(2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 - M.h z ^ 2) * Real.sin (M.α z) - 2 * M.h z * Real.cos (M.α z)))
      (fun z ↦ (2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 - M.h z ^ 2) * Real.cos (M.α z) + 2 * M.h z * Real.sin (M.α z)))
      (fun z ↦ Real.exp (M.ξ z) * Real.sin (M.α z))
      (fun z ↦ -Real.exp (M.ξ z) * Real.cos (M.α z))
      lam mu om phi chi := by
    rw [ScalarLaxPair_def]
    intro pt hpt
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos _).ne'
    have hch2 := Real.cosh_sq_sub_sinh_sq (pt 0)
    have hαx : partialX M.α pt = -1 / Real.cosh (pt 0) :=
      pseudosphere_alpha_partialX (by norm_num) (hU_sub hpt)
    have hαy : partialY M.α pt = 0 :=
      pseudosphere_alpha_partialY (by norm_num) (hU_sub hpt)
    have hξx : partialX M.ξ pt = 0 := by
      simp [M, pseudosphereMembraneOSurfaceSecondKind, partialX_def]
    have hξy : partialY M.ξ pt = 0 := by
      simp [M, pseudosphereMembraneOSurfaceSecondKind, partialY_def]
    have hlam_x : partialX lam pt =
        Real.sin (2 * pt 1) * Real.sinh (pt 0) / Real.cosh (pt 0) ^ 2 := by
      have hd_sin2 : DifferentiableAt ℝ (fun z : Plane2 ↦ -Real.sin (2 * z 1)) pt :=
        (diff_comp_coord1 (hasDerivAt_sin2y (pt 1)).differentiableAt).neg
      have hd_sech : DifferentiableAt ℝ (fun z : Plane2 ↦ 1 / Real.cosh (z 0)) pt :=
        diff_comp_coord0 (hasDerivAt_sech (pt 0)).differentiableAt
      have hlam_eq : lam = fun z ↦ (-Real.sin (2 * z 1)) * (1 / Real.cosh (z 0)) := by
        funext z; simp [lam, div_eq_mul_inv]
      rw [hlam_eq, partialX_mul hd_sin2 hd_sech,
        partialX_neg, partialX_comp_coord1 (hasDerivAt_sin2y (pt 1)).differentiableAt,
        partialX_comp_coord0 (hasDerivAt_sech (pt 0))]
      ring
    have hlam_y : partialY lam pt = -2 * Real.cos (2 * pt 1) / Real.cosh (pt 0) := by
      have hd_sin2 : DifferentiableAt ℝ (fun z : Plane2 ↦ -Real.sin (2 * z 1)) pt :=
        (diff_comp_coord1 (hasDerivAt_sin2y (pt 1)).differentiableAt).neg
      have hd_sech : DifferentiableAt ℝ (fun z : Plane2 ↦ 1 / Real.cosh (z 0)) pt :=
        diff_comp_coord0 (hasDerivAt_sech (pt 0)).differentiableAt
      have hlam_eq : lam = fun z ↦ (-Real.sin (2 * z 1)) * (1 / Real.cosh (z 0)) := by
        funext z; simp [lam, div_eq_mul_inv]
      rw [hlam_eq, partialY_mul hd_sin2 hd_sech,
        partialY_neg, partialY_comp_coord1 (hasDerivAt_sin2y (pt 1)),
        partialY_comp_coord0 (hasDerivAt_sech (pt 0)).differentiableAt]
      ring
    have hmu_x : partialX mu pt = 0 :=
      (partialX_const_mul 2 (diff_comp_coord1 (hasDerivAt_cos2y (pt 1)).differentiableAt)).trans
        (by rw [partialX_comp_coord1 (hasDerivAt_cos2y (pt 1)).differentiableAt, mul_zero])
    have hmu_y : partialY mu pt = -4 * Real.sin (2 * pt 1) := by
      rw [show mu = fun z ↦ 2 * Real.cos (2 * z 1) from rfl,
        partialY_const_mul 2 (diff_comp_coord1 (hasDerivAt_cos2y (pt 1)).differentiableAt),
        partialY_comp_coord1 (hasDerivAt_cos2y (pt 1))]
      ring
    have hom_x : partialX om pt = -Real.sin (2 * pt 1) / Real.cosh (pt 0) ^ 2 := by
      have hd_th := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
      have hd_s2 := diff_comp_coord1 (pt := pt) (hasDerivAt_sin2y (pt 1)).differentiableAt
      rw [show om = fun z ↦ 1 - Real.tanh (z 0) * Real.sin (2 * z 1) from rfl,
        partialX_sub (f := fun _ : Plane2 ↦ (1 : ℝ))
          (g := fun z ↦ Real.tanh (z 0) * Real.sin (2 * z 1))
          (differentiableAt_const _) (hd_th.fun_mul hd_s2),
        show partialX (fun _ : Plane2 ↦ (1 : ℝ)) pt = 0 by simp [partialX_def],
        partialX_mul hd_th hd_s2, partialX_comp_coord0 (hasDerivAt_tanh_self (pt 0)),
        partialX_comp_coord1 (hasDerivAt_sin2y (pt 1)).differentiableAt]
      ring
    have hom_y : partialY om pt = -2 * Real.tanh (pt 0) * Real.cos (2 * pt 1) := by
      have hd_th := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
      have hd_s2 := diff_comp_coord1 (pt := pt) (hasDerivAt_sin2y (pt 1)).differentiableAt
      rw [show om = fun z ↦ 1 - Real.tanh (z 0) * Real.sin (2 * z 1) from rfl,
        partialY_sub (f := fun _ : Plane2 ↦ (1 : ℝ))
          (g := fun z ↦ Real.tanh (z 0) * Real.sin (2 * z 1))
          (differentiableAt_const _) (hd_th.fun_mul hd_s2),
        show partialY (fun _ : Plane2 ↦ (1 : ℝ)) pt = 0 by simp [partialY_def],
        partialY_mul hd_th hd_s2, partialY_comp_coord0 differentiable_tanh_self.differentiableAt,
        partialY_comp_coord1 (hasDerivAt_sin2y (pt 1))]
      ring
    have hphi_x : partialX phi pt =
        -Real.sin (2 * pt 1) * Real.sinh (pt 0) / Real.cosh (pt 0) ^ 2 := by
      have hd_s2 := diff_comp_coord1 (pt := pt) (hasDerivAt_sin2y (pt 1)).differentiableAt
      have hd_sech := diff_comp_coord0 (hasDerivAt_sech (pt 0)).differentiableAt
      rw [show phi = fun z ↦ Real.sin (2 * z 1) * (1 / Real.cosh (z 0)) from by
          funext z; simp [phi, div_eq_mul_inv],
        partialX_mul hd_s2 hd_sech,
        partialX_comp_coord1 (hasDerivAt_sin2y (pt 1)).differentiableAt,
        partialX_comp_coord0 (hasDerivAt_sech (pt 0))]
      ring
    have hphi_y : partialY phi pt = 2 * Real.cos (2 * pt 1) / Real.cosh (pt 0) := by
      have hd_s2 := diff_comp_coord1 (pt := pt) (hasDerivAt_sin2y (pt 1)).differentiableAt
      have hd_sech := diff_comp_coord0 (hasDerivAt_sech (pt 0)).differentiableAt
      rw [show phi = fun z ↦ Real.sin (2 * z 1) * (1 / Real.cosh (z 0)) from by
          funext z; simp [phi, div_eq_mul_inv],
        partialY_mul hd_s2 hd_sech,
        partialY_comp_coord1 (hasDerivAt_sin2y (pt 1)),
        partialY_comp_coord0 (hasDerivAt_sech (pt 0)).differentiableAt]
      ring
    have hom_d : DifferentiableAt ℝ om pt :=
      (differentiableAt_const _).sub
        ((diff_comp_coord0 differentiable_tanh_self.differentiableAt).mul
          (diff_comp_coord1 (hasDerivAt_sin2y (pt 1)).differentiableAt))
    have hchi_x : partialX chi pt = Real.sin (2 * pt 1) / Real.cosh (pt 0) ^ 2 := by
      rw [show chi = fun z ↦ 8 / 3 - om z from rfl,
        partialX_sub (differentiableAt_const _) hom_d,
        show partialX (fun _ : Plane2 ↦ (8 / 3 : ℝ)) pt = 0 by simp [partialX_def],
        hom_x]
      ring
    have hchi_y : partialY chi pt = 2 * Real.tanh (pt 0) * Real.cos (2 * pt 1) := by
      rw [show chi = fun z ↦ 8 / 3 - om z from rfl,
        partialY_sub (differentiableAt_const _) hom_d,
        show partialY (fun _ : Plane2 ↦ (8 / 3 : ℝ)) pt = 0 by simp [partialY_def],
        hom_y]
      ring
    dsimp only [M, pseudosphereMembraneOSurfaceSecondKind] at hαx hαy hξx hξy ⊢
    rw [hαx, hαy, hξx, hξy, pseudosphere_sin_alpha (hU_sub hpt),
      pseudosphere_cos_alpha (hU_sub hpt), hlam_x, hlam_y, hmu_x, hmu_y, hom_x, hom_y,
      hphi_x, hphi_y, hchi_x, hchi_y, neg_zero, Real.exp_zero]
    dsimp only [lam, mu, om, phi, chi]
    rw [Real.tanh_eq_sinh_div_cosh]
    generalize Real.cosh (pt 0) = ch, Real.sinh (pt 0) = sh, Real.sin (2 * pt 1) = sy at hch hch2 ⊢
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · field_simp [hch]; ring
    · ring
    · field_simp [hch]
    · field_simp [hch]; ring
    · field_simp [hch]; ring
    · ring
    · field_simp [hch]; linear_combination -8 * sy * hch2
    · field_simp [hch]
    · field_simp [hch]; ring
    · field_simp [hch]; ring
  have hmain := thm_main2_2nd hU_open (by norm_num : (3 / 2 : ℝ) ≠ 0)
    (M.contDiff_h.mono hU_sub) (M.contDiff_α.mono hU_sub) (M.contDiff_ξ.mono hU_sub)
    hcd_lam hcd_mu hcd_om hcd_phi hcd_chi
    (fun pt hpt ↦ M.sin_α_ne_zero pt (hU_sub hpt))
    (fun pt hpt ↦ M.cos_α_ne_zero pt (hU_sub hpt))
    hom_ne hnu_ne ht_pos
    (fun pt hpt ↦ (hsin_α'_pos pt hpt).ne')
    (fun pt hpt ↦ (hcos_α'_pos pt hpt).ne')
    hgov hlax hinv
  refine ⟨hU_open, hpt₀, fun pt hpt ↦ ?_, hgov, hlax, hmain.1, hmain.2⟩
  exact ⟨lt_trans (by norm_num) (hom_bounds pt hpt).1, hnu_pos pt hpt, hhp_pos pt hpt,
    (hsin_α'_pos pt hpt).ne', (hcos_α'_pos pt hpt).ne', hinv pt hpt⟩

/-! ### Global Bianchi–Darboux CMC witness (`Example 5.3`) -/

private lemma hasDerivAt_scale54 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 5 * t / 4) (5 / 4) x := by
  simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).div_const (4 : ℝ)

private lemma hasDerivAt_scale34 (y : ℝ) : HasDerivAt (fun t : ℝ ↦ 3 * t / 4) (3 / 4) y := by
  simpa using ((hasDerivAt_id y).const_mul (3 : ℝ)).div_const (4 : ℝ)

private lemma hasDerivAt_sin54 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (5 * t / 4)) (5 / 4 * Real.cos (5 * x / 4)) x := by
  rw [mul_comm]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_sin (5 * x / 4)).comp x (hasDerivAt_scale54 x)

private lemma hasDerivAt_cos54 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (5 * t / 4)) (-(5 / 4) * Real.sin (5 * x / 4)) x := by
  have hval : -Real.sin (5 * x / 4) * (5 / 4) = -(5 / 4) * Real.sin (5 * x / 4) := by ring
  rw [← hval]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_cos (5 * x / 4)).comp x (hasDerivAt_scale54 x)

private lemma hasDerivAt_sinh34 (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (3 * t / 4)) (3 / 4 * Real.cosh (3 * y / 4)) y := by
  rw [mul_comm]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_sinh (3 * y / 4)).comp y (hasDerivAt_scale34 y)

private lemma hasDerivAt_cosh34 (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (3 * t / 4)) (3 / 4 * Real.sinh (3 * y / 4)) y := by
  rw [mul_comm]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_cosh (3 * y / 4)).comp y (hasDerivAt_scale34 y)

/-- Explicit global `Set.univ` witness (`q_n = 2`, `m = 25 / 32`, `α = 0`) satisfying every
hypothesis and conclusion of `bianchi_darboux_cmc_reduction`. -/
theorem bianchi_darboux_cmc_witness :
    let α : Plane2 → ℝ := fun _ ↦ 0
    let lam : Plane2 → ℝ := fun pt ↦ -(15 / 4) * Real.sin (5 * pt 0 / 4)
    let mu : Plane2 → ℝ := fun pt ↦ (15 / 4) * Real.sinh (3 * pt 1 / 4)
    let om : Plane2 → ℝ := fun pt ↦ 5 * Real.cosh (3 * pt 1 / 4)
    let phi : Plane2 → ℝ := fun pt ↦ 5 * Real.cosh (3 * pt 1 / 4) + 3 * Real.cos (5 * pt 0 / 4)
    let chi : Plane2 → ℝ := fun pt ↦ 2 * phi pt
    let m_bar : ℝ := (25 / 32 : ℝ) * 2 / 2
    let sigma : Plane2 → ℝ := fun z ↦ phi z - 2 * om z
    ScalarLaxPair Set.univ 2 (25 / 32)
      (partialY α) (partialX α)
      (fun z ↦ Real.exp (α z)) (fun z ↦ Real.exp (α z))
      (fun z ↦ 2 * Real.exp (α z)) (fun z ↦ 2 * Real.exp (α z))
      (fun z ↦ Real.sinh (α z)) (fun z ↦ Real.cosh (α z))
      lam mu om phi chi ∧
    (∀ pt : Plane2,
      5 ≤ om pt ∧ 2 ≤ phi pt ∧ sigma pt ≤ -2 ∧ 0 < -(phi pt / sigma pt) ∧
      scalarLaxPairInvariant 2 (25 / 32) (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0) ∧
    (∀ pt : Plane2,
      (partialX lam pt =
        -partialY α pt * mu pt - Real.sinh (α pt) * om pt -
          m_bar * Real.exp (-α pt) * phi pt - m_bar * Real.exp (α pt) * sigma pt ∧
      partialX mu pt = partialY α pt * lam pt ∧
      partialX om pt = Real.sinh (α pt) * lam pt ∧
      partialX phi pt = Real.exp (α pt) * lam pt ∧
      partialX sigma pt = Real.exp (-α pt) * lam pt) ∧
      (partialY lam pt = partialX α pt * mu pt ∧
      partialY mu pt =
        -partialX α pt * lam pt - Real.cosh (α pt) * om pt +
          m_bar * Real.exp (-α pt) * phi pt - m_bar * Real.exp (α pt) * sigma pt ∧
      partialY om pt = Real.cosh (α pt) * mu pt ∧
      partialY phi pt = Real.exp (α pt) * mu pt ∧
      partialY sigma pt = -Real.exp (-α pt) * mu pt)) ∧
    (∀ pt : Plane2,
      let ξ' := backlundFirstKindXi 2 1 0 (om pt) (phi pt) (chi pt)
      let α' := backlundFirstKindAlpha 1 (α pt) 0 (om pt) (phi pt)
      let h' := backlundFirstKindH 2 1 0 (om pt) (phi pt) (chi pt)
      Real.exp ξ' = 1 ∧
      h' = 1 ∧
      Real.exp α' = -(phi pt / sigma pt) * Real.exp (-α pt)) := by
  dsimp only
  let α : Plane2 → ℝ := fun _ ↦ 0
  let lam : Plane2 → ℝ := fun pt ↦ -(15 / 4) * Real.sin (5 * pt 0 / 4)
  let mu : Plane2 → ℝ := fun pt ↦ (15 / 4) * Real.sinh (3 * pt 1 / 4)
  let om : Plane2 → ℝ := fun pt ↦ 5 * Real.cosh (3 * pt 1 / 4)
  let phi : Plane2 → ℝ := fun pt ↦ 5 * Real.cosh (3 * pt 1 / 4) + 3 * Real.cos (5 * pt 0 / 4)
  let chi : Plane2 → ℝ := fun pt ↦ 2 * phi pt
  let sigma : Plane2 → ℝ := fun z ↦ phi z - 2 * om z
  have hom_diff : ∀ pt ∈ (Set.univ : Set Plane2), DifferentiableAt ℝ om pt := fun pt _ ↦
    (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt).const_mul 5
  have hphi_diff : ∀ pt ∈ (Set.univ : Set Plane2), DifferentiableAt ℝ phi pt := fun pt _ ↦
    ((diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt).const_mul 5).add
      ((diff_comp_coord0 (hasDerivAt_cos54 (pt 0)).differentiableAt).const_mul 3)
  have hlax : ScalarLaxPair Set.univ 2 (25 / 32)
      (partialY α) (partialX α)
      (fun z ↦ Real.exp (α z)) (fun z ↦ Real.exp (α z))
      (fun z ↦ 2 * Real.exp (α z)) (fun z ↦ 2 * Real.exp (α z))
      (fun z ↦ Real.sinh (α z)) (fun z ↦ Real.cosh (α z))
      lam mu om phi chi := by
    rw [ScalarLaxPair_def]
    intro pt _
    have hαx : partialX α pt = 0 := by simp [α, partialX_def]
    have hαy : partialY α pt = 0 := by simp [α, partialY_def]
    have hlam_x : partialX lam pt = -(75 / 16) * Real.cos (5 * pt 0 / 4) := by
      rw [show lam = fun z ↦ -(15 / 4) * Real.sin (5 * z 0 / 4) from rfl,
        partialX_const_mul _ (diff_comp_coord0 (hasDerivAt_sin54 (pt 0)).differentiableAt),
        partialX_comp_coord0 (hasDerivAt_sin54 (pt 0))]
      ring
    have hlam_y : partialY lam pt = 0 := by
      rw [show lam = fun z ↦ -(15 / 4) * Real.sin (5 * z 0 / 4) from rfl,
        partialY_const_mul _ (diff_comp_coord0 (hasDerivAt_sin54 (pt 0)).differentiableAt),
        partialY_comp_coord0 (hasDerivAt_sin54 (pt 0)).differentiableAt, mul_zero]
    have hmu_x : partialX mu pt = 0 := by
      rw [show mu = fun z ↦ (15 / 4) * Real.sinh (3 * z 1 / 4) from rfl,
        partialX_const_mul _ (diff_comp_coord1 (hasDerivAt_sinh34 (pt 1)).differentiableAt),
        partialX_comp_coord1 (hasDerivAt_sinh34 (pt 1)).differentiableAt, mul_zero]
    have hmu_y : partialY mu pt = (45 / 16) * Real.cosh (3 * pt 1 / 4) := by
      rw [show mu = fun z ↦ (15 / 4) * Real.sinh (3 * z 1 / 4) from rfl,
        partialY_const_mul _ (diff_comp_coord1 (hasDerivAt_sinh34 (pt 1)).differentiableAt),
        partialY_comp_coord1 (hasDerivAt_sinh34 (pt 1))]
      ring
    have hom_x : partialX om pt = 0 := by
      rw [show om = fun z ↦ 5 * Real.cosh (3 * z 1 / 4) from rfl,
        partialX_const_mul 5 (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt),
        partialX_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt, mul_zero]
    have hom_y : partialY om pt = (15 / 4) * Real.sinh (3 * pt 1 / 4) := by
      rw [show om = fun z ↦ 5 * Real.cosh (3 * z 1 / 4) from rfl,
        partialY_const_mul 5 (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt),
        partialY_comp_coord1 (hasDerivAt_cosh34 (pt 1))]
      ring
    have hphi_x : partialX phi pt = -(15 / 4) * Real.sin (5 * pt 0 / 4) := by
      have d1 := (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt).const_mul 5
      have d2 := (diff_comp_coord0 (hasDerivAt_cos54 (pt 0)).differentiableAt).const_mul 3
      rw [show phi = fun z ↦ 5 * Real.cosh (3 * z 1 / 4) + 3 * Real.cos (5 * z 0 / 4) from rfl,
        partialX_add d1 d2,
        partialX_const_mul 5 (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt),
        partialX_const_mul 3 (diff_comp_coord0 (hasDerivAt_cos54 (pt 0)).differentiableAt),
        partialX_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt,
        partialX_comp_coord0 (hasDerivAt_cos54 (pt 0))]
      ring
    have hphi_y : partialY phi pt = (15 / 4) * Real.sinh (3 * pt 1 / 4) := by
      have d1 := (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt).const_mul 5
      have d2 := (diff_comp_coord0 (hasDerivAt_cos54 (pt 0)).differentiableAt).const_mul 3
      rw [show phi = fun z ↦ 5 * Real.cosh (3 * z 1 / 4) + 3 * Real.cos (5 * z 0 / 4) from rfl,
        partialY_add d1 d2,
        partialY_const_mul 5 (diff_comp_coord1 (hasDerivAt_cosh34 (pt 1)).differentiableAt),
        partialY_const_mul 3 (diff_comp_coord0 (hasDerivAt_cos54 (pt 0)).differentiableAt),
        partialY_comp_coord1 (hasDerivAt_cosh34 (pt 1)),
        partialY_comp_coord0 (hasDerivAt_cos54 (pt 0)).differentiableAt]
      ring
    have hchi_x : partialX chi pt = 2 * partialX phi pt :=
      partialX_const_mul 2 (hphi_diff pt trivial)
    have hchi_y : partialY chi pt = 2 * partialY phi pt :=
      partialY_const_mul 2 (hphi_diff pt trivial)
    rw [hαx, hαy, hlam_x, hlam_y, hmu_x, hmu_y, hom_x, hom_y, hchi_x, hchi_y, hphi_x, hphi_y]
    simp only [α, Real.exp_zero, Real.sinh_zero, Real.cosh_zero, lam, mu, om, phi, chi]
    refine ⟨⟨by ring, by ring, by ring, by ring, by ring⟩,
      ⟨by ring, by ring, by ring, by ring, by ring⟩⟩
  have hred := bianchi_darboux_cmc_reduction (by norm_num : (2 : ℝ) ≠ 0) hom_diff hphi_diff hlax
  have hbounds : ∀ pt : Plane2,
      5 ≤ om pt ∧ 2 ≤ phi pt ∧ sigma pt ≤ -2 ∧ 0 < -(phi pt / sigma pt) ∧
      scalarLaxPairInvariant 2 (25 / 32) (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0 := by
    intro pt
    have hch1 : 1 ≤ Real.cosh (3 * pt 1 / 4) := Real.one_le_cosh _
    have hcos_ge : -1 ≤ Real.cos (5 * pt 0 / 4) := Real.neg_one_le_cos _
    have hcos_le : Real.cos (5 * pt 0 / 4) ≤ 1 := Real.cos_le_one _
    have hom5 : 5 ≤ om pt := by dsimp only [om]; linarith
    have hphi2 : 2 ≤ phi pt := by dsimp only [phi]; linarith
    have hsig2 : sigma pt ≤ -2 := by dsimp only [sigma, phi, om]; linarith
    have hpos : 0 < -(phi pt / sigma pt) :=
      neg_pos.mpr (div_neg_of_pos_of_neg (by linarith) (by linarith))
    have hinv : scalarLaxPairInvariant 2 (25 / 32)
        (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0 := by
      have hsc := Real.sin_sq_add_cos_sq (5 * pt 0 / 4)
      have hch := Real.cosh_sq_sub_sinh_sq (3 * pt 1 / 4)
      rw [scalarLaxPairInvariant_def]
      dsimp only [lam, mu, om, phi, chi]
      linear_combination (225 / 16 : ℝ) * hsc - (225 / 16 : ℝ) * hch
    exact ⟨hom5, hphi2, hsig2, hpos, hinv⟩
  refine ⟨hlax, hbounds, fun pt ↦ hred.1 pt trivial, fun pt ↦ ?_⟩
  have hb := hbounds pt
  exact hred.2.2 pt (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith [hb.2.2.1]) hb.2.2.2.1

/-! ### Non-degenerate Demoulin `Ω`-surface Combescure triplet witness (`Appendix`) -/

/-- Explicit non-degenerate witness for `omegaTriplet_orthogonality_iff` with distinct principal
curvatures `(κ₁, κ₂) = (1, 2)`, `(κ₁b, κ₂b) = (1, 3)`, `(l₁, l₂) = (2, 3)` and `H₀ = K₀ = 1`. -/
theorem omegaTriplet_orthogonality_witness :
    let H₁ : ℝ := -1
    let H₂ : ℝ := -1
    let H₃ : ℝ := -(1 / 2)
    let H₀ : ℝ := 1
    let K₁ : ℝ := -(1 / 2)
    let K₂ : ℝ := -(1 / 3)
    let K₃ : ℝ := -(1 / 3)
    let K₀ : ℝ := 1
    CombescureTripletCurvatureCondition 1 2 1 3 2 3 ∧
    omegaTripletPairing ![H₁, H₂, H₃, H₀] ![K₁, K₂, K₃, K₀] = 0 := by
  dsimp only
  have hcurv : CombescureTripletCurvatureCondition 1 2 1 3 2 3 := by
    rw [CombescureTripletCurvatureCondition_def]; norm_num
  have hiff := omegaTriplet_orthogonality_iff
    (H₁ := -1) (H₂ := -1) (H₃ := -(1 / 2)) (H₀ := 1)
    (K₁ := -(1 / 2)) (K₂ := -(1 / 3)) (K₃ := -(1 / 3)) (K₀ := 1)
    (κ₁ := 1) (κ₂ := 2) (κ₁b := 1) (κ₂b := 3) (l₁ := 2) (l₂ := 3)
    one_ne_zero one_ne_zero one_ne_zero (by norm_num) one_ne_zero (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcurv, hiff.mp hcurv⟩

end Papers.arxiv_2510_19284

end
