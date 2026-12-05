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

public import Papers.arxiv_2510_19284.LaxBridge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Fundamental Forms of the Bäcklund Surface

Formalization of the coordinate derivatives and first and third fundamental forms of the
Bäcklund-transformed surface `\mathbf{r}'` from Section 5 (`\label{sec:Backlund}`,
`main.tex:718-739`) of Yoshiki Jikumaru, *On the governing equations of membrane O surfaces*
(`arXiv:2510.19284v1`):

1. `backlundSurface_derivs`: `\mathbf{r}_x' = A_1' \mathbf{X}'`,
   `\mathbf{r}_y' = A_2' \mathbf{Y}'`, `\mathbf{N}_x' = H_\circ' \mathbf{X}'`, and
   `\mathbf{N}_y' = K_\circ' \mathbf{Y}'`.
2. `backlundSurface_fundamentalForms`: `\mathrm{I}' = A_1'^2 dx^2 + A_2'^2 dy^2` and
   `\mathrm{I}_{\mathbf{N}'} = H_\circ'^2 dx^2 + K_\circ'^2 dy^2`.
3. `backlundSurface_thirdFundForm`: where `A_1' A_2' \neq 0` and `A_{1,2}` are continuous,
   `\mathrm{III}_{\mathbf{r}'} = \mathrm{I}(\mathrm{unitNormal}\,\mathbf{r}') =
   H_\circ'^2 dx^2 + K_\circ'^2 dy^2`.

## Main declarations

- `Papers.arxiv_2510_19284.backlundSurface_derivs`,
  `Papers.arxiv_2510_19284.backlundSurface_fundamentalForms`,
  `Papers.arxiv_2510_19284.backlundSurface_thirdFundForm`.

## Source correspondence

- `main.tex` (`\label{sec:Backlund}`, `main.tex:718-739`,
  `\eqref{eq:Backlund}`–`\eqref{eq:eqn_H_K}`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Coordinate derivatives and Householder cross-product helpers -/

private lemma partialX_vec_sub_smul {v w : Plane2 → Space3} {a b : Plane2 → ℝ}
    {pt : Plane2} (hv : DifferentiableAt ℝ v pt) (hw : DifferentiableAt ℝ w pt)
    (ha : DifferentiableAt ℝ a pt) (hb : DifferentiableAt ℝ b pt) (hb0 : b pt ≠ 0) :
    partialX (fun z ↦ v z - (a z / b z) • w z) pt =
      partialX v pt -
        ((partialX a pt * b pt - a pt * partialX b pt) / b pt ^ 2) • w pt -
        (a pt / b pt) • partialX w pt := by
  have hq := differentiableAt_fun_div ha hb hb0
  have hsub : partialX (fun z ↦ v z - (a z / b z) • w z) pt =
      partialX v pt - partialX (fun z ↦ (a z / b z) • w z) pt := by
    rw [partialX_def, partialX_def, partialX_def,
      show (fun z ↦ v z - (a z / b z) • w z) = v - fun z ↦ (a z / b z) • w z from rfl,
      fderiv_sub hv (hq.fun_smul hw), sub_apply]
  rw [hsub, partialX_smul hq hw, partialX_div ha hb hb0]; module

private lemma partialY_vec_sub_smul {v w : Plane2 → Space3} {a b : Plane2 → ℝ}
    {pt : Plane2} (hv : DifferentiableAt ℝ v pt) (hw : DifferentiableAt ℝ w pt)
    (ha : DifferentiableAt ℝ a pt) (hb : DifferentiableAt ℝ b pt) (hb0 : b pt ≠ 0) :
    partialY (fun z ↦ v z - (a z / b z) • w z) pt =
      partialY v pt -
        ((partialY a pt * b pt - a pt * partialY b pt) / b pt ^ 2) • w pt -
        (a pt / b pt) • partialY w pt := by
  have hq := differentiableAt_fun_div ha hb hb0
  have hsub : partialY (fun z ↦ v z - (a z / b z) • w z) pt =
      partialY v pt - partialY (fun z ↦ (a z / b z) • w z) pt := by
    rw [partialY_def, partialY_def, partialY_def,
      show (fun z ↦ v z - (a z / b z) • w z) = v - fun z ↦ (a z / b z) • w z from rfl,
      fderiv_sub hv (hq.fun_smul hw), sub_apply]
  rw [hsub, partialY_smul hq hw, partialY_div ha hb hb0]; module

private lemma backlund_deriv_comb {v w : Space3} {c d e s M_scl c' : ℝ}
    (hc : c - (d / M_scl) * e = c')
    (hd : (c * s * M_scl - d * (e * s)) / M_scl ^ 2 = c' * (s / M_scl)) :
    c • v - ((c * s * M_scl - d * (e * s)) / M_scl ^ 2) • w - (d / M_scl) • (e • v) =
      c' • (v - (s / M_scl) • w) := by
  calc
    c • v - ((c * s * M_scl - d * (e * s)) / M_scl ^ 2) • w - (d / M_scl) • (e • v)
      = (c - (d / M_scl) * e) • v -
          ((c * s * M_scl - d * (e * s)) / M_scl ^ 2) • w := by module
    _ = c' • (v - (s / M_scl) • w) := by rw [hc, hd]; module

private lemma backlund_Mvec_Mscl_derivs {U : Set Plane2} (S : CurvatureLineSurface U)
    {q_n m : ℝ} {A₁b A₂b lam mu om phi chi : Plane2 → ℝ}
    (hm : m ≠ 0) (hom_ne : ∀ z ∈ U, om z ≠ 0)
    (hnu_ne : ∀ z ∈ U, backlundNu q_n (om z) (phi z) (chi z) ≠ 0)
    (hlam : ∀ z ∈ U, DifferentiableAt ℝ lam z) (hmu : ∀ z ∈ U, DifferentiableAt ℝ mu z)
    (hom : ∀ z ∈ U, DifferentiableAt ℝ om z) (hphi : ∀ z ∈ U, DifferentiableAt ℝ phi z)
    (hchi : ∀ z ∈ U, DifferentiableAt ℝ chi z)
    (hlax : ScalarLaxPair U q_n m S.p S.q S.A₁ S.A₂ A₁b A₂b S.H₀ S.K₀ lam mu om phi chi)
    {pt : Plane2} (hpt : pt ∈ U) :
    let nu := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let M_vec := fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z
    let M_scl := fun z ↦ m * om z * nu z
    let H := backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt) (nu pt)
    let K := backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt) (nu pt)
    DifferentiableAt ℝ M_vec pt ∧ DifferentiableAt ℝ M_scl pt ∧ M_scl pt ≠ 0 ∧
    partialX M_vec pt = H • S.X pt ∧ partialY M_vec pt = K • S.Y pt ∧
    partialX M_scl pt = H * lam pt ∧ partialY M_scl pt = K * mu pt := by
  rw [ScalarLaxPair_def] at hlax
  obtain ⟨⟨hlx, _, hox, hpx, hcx⟩, ⟨_, hmy, hoy, hpy, hcy⟩⟩ := hlax pt hpt
  obtain ⟨hM_diff, hM_fx, hM_fy⟩ :=
    Mvec_frame_derivs S hpt (hlam pt hpt) (hmu pt hpt) (hom pt hpt)
  let nu := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
  let M_scl := fun z ↦ m * om z * nu z
  let g_scl := fun z ↦ m * om z * chi z - (m * q_n / 2) * phi z ^ 2
  have hg_diff : DifferentiableAt ℝ g_scl pt :=
    (((hom pt hpt).const_mul m).fun_mul (hchi pt hpt)).fun_sub
      (((hphi pt hpt).fun_pow 2).const_mul (m * q_n / 2))
  have hev : M_scl =ᶠ[nhds pt] g_scl := by
    filter_upwards [S.isOpen_U.mem_nhds hpt] with z hz
    simp only [M_scl, nu, backlundNu_def, g_scl]; field_simp [hom_ne z hz]
  have hMscl_diff : DifferentiableAt ℝ M_scl pt := hg_diff.congr_of_eventuallyEq hev
  have hMscl_ne : M_scl pt ≠ 0 := mul_ne_zero (mul_ne_zero hm (hom_ne pt hpt)) (hnu_ne pt hpt)
  have hMx : partialX (fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z) pt =
      backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt) (nu pt) • S.X pt := by
    have hcX : partialX lam pt + S.p pt * mu pt + S.H₀ pt * om pt =
        backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt) (nu pt) := by
      rw [hlx]; simp only [nu, backlundAuxH_def, backlundNu_def]
      field_simp [hom_ne pt hpt]; ring
    rw [hM_fx, (frame_comb_eq_smul_X S hpt).mpr ⟨hcX, by linarith, by linarith⟩]
  have hMy : partialY (fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z) pt =
      backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt) (nu pt) • S.Y pt := by
    have hcY : partialY mu pt + S.q pt * lam pt + S.K₀ pt * om pt =
        backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt) (nu pt) := by
      rw [hmy]; simp only [nu, backlundAuxK_def, backlundNu_def]
      field_simp [hom_ne pt hpt]; ring
    rw [hM_fy, (frame_comb_eq_smul_Y S hpt).mpr ⟨by linarith, hcY, by linarith⟩]
  have hMscl_x : partialX M_scl pt =
      backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt) (nu pt) * lam pt := by
    have hp : partialX M_scl pt = partialX g_scl pt := by
      rw [partialX_def, hev.fderiv_eq, ← partialX_def]
    rw [hp]; dsimp only [g_scl]
    rw [partialX_sub (((hom pt hpt).const_mul m).fun_mul (hchi pt hpt))
        (((hphi pt hpt).fun_pow 2).const_mul (m * q_n / 2)),
      partialX_mul ((hom pt hpt).const_mul m) (hchi pt hpt),
      partialX_const_mul m (hom pt hpt),
      partialX_const_mul (m * q_n / 2) ((hphi pt hpt).fun_pow 2),
      partialX_sq (hphi pt hpt), hox, hcx, hpx]
    simp only [nu, backlundAuxH_def, backlundNu_def]; field_simp [hom_ne pt hpt]; ring
  have hMscl_y : partialY M_scl pt =
      backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt) (nu pt) * mu pt := by
    have hp : partialY M_scl pt = partialY g_scl pt := by
      rw [partialY_def, hev.fderiv_eq, ← partialY_def]
    rw [hp]; dsimp only [g_scl]
    rw [partialY_sub (((hom pt hpt).const_mul m).fun_mul (hchi pt hpt))
        (((hphi pt hpt).fun_pow 2).const_mul (m * q_n / 2)),
      partialY_mul ((hom pt hpt).const_mul m) (hchi pt hpt),
      partialY_const_mul m (hom pt hpt),
      partialY_const_mul (m * q_n / 2) ((hphi pt hpt).fun_pow 2),
      partialY_sq (hphi pt hpt), hoy, hcy, hpy]
    simp only [nu, backlundAuxK_def, backlundNu_def]; field_simp [hom_ne pt hpt]; ring
  exact ⟨hM_diff, hMscl_diff, hMscl_ne, hMx, hMy, hMscl_x, hMscl_y⟩

private lemma householder_cross {u v w : Space3} {M_scl : ℝ}
    (hM : M_scl ≠ 0) (hw : inner ℝ w w = 2 * M_scl) :
    toLp 2 (ofLp (u - (inner ℝ w u / M_scl) • w) ⨯₃
      ofLp (v - (inner ℝ w v / M_scl) • w)) =
      -(toLp 2 (ofLp u ⨯₃ ofLp v) -
        (inner ℝ w (toLp 2 (ofLp u ⨯₃ ofLp v)) / M_scl) • w) := by
  have hw_sum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 2 * M_scl := by
    have hin : inner ℝ w w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      ring
    linarith [hw, hin]
  have hwu : inner ℝ w u = w 0 * u 0 + w 1 * u 1 + w 2 * u 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]; ring
  have hwv : inner ℝ w v = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]; ring
  have hwuv : inner ℝ w (toLp 2 (ofLp u ⨯₃ ofLp v)) =
      w 0 * (u 1 * v 2 - u 2 * v 1) + w 1 * (u 2 * v 0 - u 0 * v 2) +
        w 2 * (u 0 * v 1 - u 1 * v 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  ext k
  rw [hwu, hwv, hwuv]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    · simp only [Fin.isValue, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      apply sub_eq_zero.mp; field_simp [hM]
      first
      | linear_combination -M_scl * (u 1 * v 2 - u 2 * v 1) * hw_sum
      | linear_combination -M_scl * (u 2 * v 0 - u 0 * v 2) * hw_sum
      | linear_combination -M_scl * (u 0 * v 1 - u 1 * v 0) * hw_sum

private lemma unitNormal_eq_X_cross_Y {U : Set Plane2} (S : CurvatureLineSurface U)
    {z : Plane2} (hz : z ∈ U) :
    S.N z = toLp 2 (ofLp (S.X z) ⨯₃ ofLp (S.Y z)) := by
  let XY : Space3 := toLp 2 (ofLp (S.X z) ⨯₃ ofLp (S.Y z))
  have hXY_sq : ‖XY‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      cross_dot_cross]
    have hXX : ofLp (S.X z) ⬝ᵥ ofLp (S.X z) = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using S.inner_XX z hz
    have hYY : ofLp (S.Y z) ⬝ᵥ ofLp (S.Y z) = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using S.inner_YY z hz
    have hXY : ofLp (S.X z) ⬝ᵥ ofLp (S.Y z) = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
        S.inner_XY z hz
    have hYX : ofLp (S.Y z) ⬝ᵥ ofLp (S.X z) = 0 := (dotProduct_comm _ _).trans hXY
    rw [hXX, hYY, hXY, hYX]; ring
  have hXY_norm : ‖XY‖ = 1 := by nlinarith [norm_nonneg XY]
  have hnc : ParametricSurface.normalCross S.r z = (S.A₁ z * S.A₂ z) • XY := by
    rw [ParametricSurface.normalCross_def, S.paramTangent_zero hz, S.paramTangent_one hz]
    ext k; fin_cases k <;> simp [XY, cross_apply] <;> ring
  have hA_pos : 0 < S.A₁ z * S.A₂ z := mul_pos (S.A₁_pos z hz) (S.A₂_pos z hz)
  have hnorm_nc : ‖ParametricSurface.normalCross S.r z‖ = S.A₁ z * S.A₂ z := by
    rw [hnc, norm_smul, Real.norm_of_nonneg hA_pos.le, hXY_norm, mul_one]
  rw [S.N_def, ParametricSurface.unitNormal_def, hnorm_nc, hnc, smul_smul,
    inv_mul_cancel₀ hA_pos.ne', one_smul]

private lemma backlund_normalCross_pointwise {U : Set Plane2} (S : CurvatureLineSurface U)
    {r' : Plane2 → Space3} {z : Plane2} (hz : z ∈ U) {m lam mu om nu A₁' A₂' : ℝ}
    (hm : m ≠ 0) (hom : om ≠ 0) (hnu : nu ≠ 0)
    (hinv : lam ^ 2 + mu ^ 2 + om ^ 2 = 2 * m * om * nu)
    (hr0 : ParametricSurface.paramTangent r' z 0 =
      A₁' • backlundFrameX (S.X z) (S.Y z) (S.N z) m lam mu om nu)
    (hr1 : ParametricSurface.paramTangent r' z 1 =
      A₂' • backlundFrameY (S.X z) (S.Y z) (S.N z) m lam mu om nu) :
    ParametricSurface.normalCross r' z =
      -(A₁' * A₂') • backlundFrameN (S.X z) (S.Y z) (S.N z) m lam mu om nu := by
  let w : Space3 := lam • S.X z + mu • S.Y z + om • S.N z
  let M_scl : ℝ := m * om * nu
  have hM : M_scl ≠ 0 := mul_ne_zero (mul_ne_zero hm hom) hnu
  have hw_norm : inner ℝ w w = 2 * M_scl := by
    have hin := inner_frame_comb S hz lam mu om lam mu om
    simpa only [w, M_scl, sq] using hin.trans (by linarith [hinv])
  have hX' : backlundFrameX (S.X z) (S.Y z) (S.N z) m lam mu om nu =
      S.X z - (inner ℝ w (S.X z) / M_scl) • w := by
    rw [backlundFrameX_def, inner_frame_X S hz]
  have hY' : backlundFrameY (S.X z) (S.Y z) (S.N z) m lam mu om nu =
      S.Y z - (inner ℝ w (S.Y z) / M_scl) • w := by
    rw [backlundFrameY_def, inner_frame_Y S hz]
  have hN' : backlundFrameN (S.X z) (S.Y z) (S.N z) m lam mu om nu =
      S.N z - (inner ℝ w (S.N z) / M_scl) • w := by
    rw [backlundFrameN_def, inner_frame_N S hz]
  have hcross : toLp 2 (ofLp (backlundFrameX (S.X z) (S.Y z) (S.N z) m lam mu om nu) ⨯₃
      ofLp (backlundFrameY (S.X z) (S.Y z) (S.N z) m lam mu om nu)) =
      -backlundFrameN (S.X z) (S.Y z) (S.N z) m lam mu om nu := by
    rw [hX', hY', householder_cross hM hw_norm, ← unitNormal_eq_X_cross_Y S hz, ← hN']
  have hnc_prod : ParametricSurface.normalCross r' z =
      (A₁' * A₂') • toLp 2
        (ofLp (backlundFrameX (S.X z) (S.Y z) (S.N z) m lam mu om nu) ⨯₃
         ofLp (backlundFrameY (S.X z) (S.Y z) (S.N z) m lam mu om nu)) := by
    rw [ParametricSurface.normalCross_def, hr0, hr1]
    ext k; fin_cases k <;> simp [cross_apply] <;> ring
  rw [hnc_prod, hcross, smul_neg, neg_smul]

/-! ### Geometric Bäcklund derivatives and fundamental forms -/

/-- **First-order coordinate derivatives of the Bäcklund surface and normal**:
`\mathbf{r}_x' = A_1' \mathbf{X}'`, `\mathbf{r}_y' = A_2' \mathbf{Y}'`,
`\mathbf{N}_x' = H_\circ' \mathbf{X}'`, and `\mathbf{N}_y' = K_\circ' \mathbf{Y}'`
(`main.tex:718-739`). -/
theorem backlundSurface_derivs {U : Set Plane2} (S : CurvatureLineSurface U)
    {q_n m : ℝ} {A₁b A₂b lam mu om phi chi : Plane2 → ℝ}
    (hm : m ≠ 0) (hom_ne : ∀ z ∈ U, om z ≠ 0)
    (hnu_ne : ∀ z ∈ U, backlundNu q_n (om z) (phi z) (chi z) ≠ 0)
    (hlam : ∀ z ∈ U, DifferentiableAt ℝ lam z) (hmu : ∀ z ∈ U, DifferentiableAt ℝ mu z)
    (hom : ∀ z ∈ U, DifferentiableAt ℝ om z) (hphi : ∀ z ∈ U, DifferentiableAt ℝ phi z)
    (hchi : ∀ z ∈ U, DifferentiableAt ℝ chi z)
    (hlax : ScalarLaxPair U q_n m S.p S.q S.A₁ S.A₂ A₁b A₂b S.H₀ S.K₀ lam mu om phi chi)
    {pt : Plane2} (hpt : pt ∈ U) :
    let nu := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let r' := fun z ↦
      backlundSurface (S.r z) (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (phi z) (nu z)
    let X' := fun z ↦ backlundFrameX (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
    let Y' := fun z ↦ backlundFrameY (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
    let N' := fun z ↦ backlundFrameN (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
    let H := fun z ↦ backlundAuxH q_n m (S.H₀ z) (S.A₁ z) (A₁b z) (om z) (phi z) (nu z)
    let K := fun z ↦ backlundAuxK q_n m (S.K₀ z) (S.A₂ z) (A₂b z) (om z) (phi z) (nu z)
    let A₁' := fun z ↦ backlundA₁ (S.A₁ z) (H z) m (om z) (phi z) (nu z)
    let A₂' := fun z ↦ backlundA₂ (S.A₂ z) (K z) m (om z) (phi z) (nu z)
    let H₀' := fun z ↦ backlundH₀ (S.H₀ z) (H z) m (nu z)
    let K₀' := fun z ↦ backlundK₀ (S.K₀ z) (K z) m (nu z)
    partialX r' pt = A₁' pt • X' pt ∧ partialY r' pt = A₂' pt • Y' pt ∧
    partialX N' pt = H₀' pt • X' pt ∧ partialY N' pt = K₀' pt • Y' pt := by
  dsimp only
  obtain ⟨hM_diff, hMscl_diff, hMscl_ne, hMx, hMy, hMscl_x, hMscl_y⟩ :=
    backlund_Mvec_Mscl_derivs S hm hom_ne hnu_ne hlam hmu hom hphi hchi hlax hpt
  rw [ScalarLaxPair_def] at hlax
  obtain ⟨⟨_, _, hox, hpx, _⟩, ⟨_, _, hoy, hpy, _⟩⟩ := hlax pt hpt
  have hN_fun : S.N = ParametricSurface.unitNormal S.r := funext S.N_def
  have hNx : partialX S.N pt = S.H₀ pt • S.X pt := by rw [hN_fun, S.Nx_eq pt hpt, S.H₀_def]
  have hNy : partialY S.N pt = S.K₀ pt • S.Y pt := by rw [hN_fun, S.Ny_eq pt hpt, S.K₀_def]
  have hom_pt := hom_ne pt hpt
  have hnu_pt := hnu_ne pt hpt
  let nu := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
  let M_vec := fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z
  let M_scl := fun z ↦ m * om z * nu z
  let H := backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt) (nu pt)
  let K := backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt) (nu pt)
  have hr'_eq : (fun z ↦ backlundSurface (S.r z) (S.X z) (S.Y z) (S.N z)
      m (lam z) (mu z) (om z) (phi z) (nu z)) =
      fun z ↦ S.r z - (phi z / M_scl z) • M_vec z :=
    funext fun z ↦ backlundSurface_def _ _ _ _ _ _ _ _ _ _
  have hN'_eq : (fun z ↦ backlundFrameN (S.X z) (S.Y z) (S.N z)
      m (lam z) (mu z) (om z) (nu z)) =
      fun z ↦ S.N z - (om z / M_scl z) • M_vec z :=
    funext fun z ↦ backlundFrameN_def _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr'_eq, partialX_vec_sub_smul (S.differentiableAt_r hpt) hM_diff (hphi pt hpt)
        hMscl_diff hMscl_ne, S.rx_eq pt hpt, hpx, hMscl_x, hMx, backlundFrameX_def]
    exact backlund_deriv_comb
      (by rw [backlundA₁_def]; dsimp only [M_scl]; ring)
      (by rw [backlundA₁_def]; dsimp only [M_scl]; field_simp [hm, hom_pt, hnu_pt])
  · rw [hr'_eq, partialY_vec_sub_smul (S.differentiableAt_r hpt) hM_diff (hphi pt hpt)
        hMscl_diff hMscl_ne, S.ry_eq pt hpt, hpy, hMscl_y, hMy, backlundFrameY_def]
    exact backlund_deriv_comb
      (by rw [backlundA₂_def]; dsimp only [M_scl]; ring)
      (by rw [backlundA₂_def]; dsimp only [M_scl]; field_simp [hm, hom_pt, hnu_pt])
  · rw [hN'_eq, partialX_vec_sub_smul (S.differentiableAt_N hpt) hM_diff (hom pt hpt)
        hMscl_diff hMscl_ne, hNx, hox, hMscl_x, hMx, backlundFrameX_def]
    exact backlund_deriv_comb
      (by rw [backlundH₀_def]; dsimp only [M_scl]; field_simp [hom_pt])
      (by rw [backlundH₀_def]; dsimp only [M_scl]; field_simp [hm, hom_pt, hnu_pt])
  · rw [hN'_eq, partialY_vec_sub_smul (S.differentiableAt_N hpt) hM_diff (hom pt hpt)
        hMscl_diff hMscl_ne, hNy, hoy, hMscl_y, hMy, backlundFrameY_def]
    exact backlund_deriv_comb
      (by rw [backlundK₀_def]; dsimp only [M_scl]; field_simp [hom_pt])
      (by rw [backlundK₀_def]; dsimp only [M_scl]; field_simp [hm, hom_pt, hnu_pt])

/-- **First fundamental forms of the Bäcklund surface `r'` and reflected frame normal `N'`**:
`firstFundForm r' pt = !![A₁'², 0; 0, A₂'²]` and
`firstFundForm N' pt = !![H₀'², 0; 0, K₀'²]` (`main.tex:731-739`). -/
theorem backlundSurface_fundamentalForms {U : Set Plane2} (S : CurvatureLineSurface U)
    {q_n m : ℝ} {A₁b A₂b lam mu om phi chi : Plane2 → ℝ}
    (hm : m ≠ 0) (hom_ne : ∀ z ∈ U, om z ≠ 0)
    (hnu_ne : ∀ z ∈ U, backlundNu q_n (om z) (phi z) (chi z) ≠ 0)
    (hlam : ∀ z ∈ U, DifferentiableAt ℝ lam z) (hmu : ∀ z ∈ U, DifferentiableAt ℝ mu z)
    (hom : ∀ z ∈ U, DifferentiableAt ℝ om z) (hphi : ∀ z ∈ U, DifferentiableAt ℝ phi z)
    (hchi : ∀ z ∈ U, DifferentiableAt ℝ chi z)
    (hlax : ScalarLaxPair U q_n m S.p S.q S.A₁ S.A₂ A₁b A₂b S.H₀ S.K₀ lam mu om phi chi)
    (hinv : ∀ z ∈ U, scalarLaxPairInvariant q_n m (lam z) (mu z) (om z) (phi z) (chi z) = 0)
    {pt : Plane2} (hpt : pt ∈ U) :
    let nu z := backlundNu q_n (om z) (phi z) (chi z)
    let H z := backlundAuxH q_n m (S.H₀ z) (S.A₁ z) (A₁b z) (om z) (phi z) (nu z)
    let K z := backlundAuxK q_n m (S.K₀ z) (S.A₂ z) (A₂b z) (om z) (phi z) (nu z)
    ParametricSurface.firstFundForm
        (fun z ↦ backlundSurface (S.r z) (S.X z) (S.Y z) (S.N z) m
          (lam z) (mu z) (om z) (phi z) (nu z)) pt =
      !![backlundA₁ (S.A₁ pt) (H pt) m (om pt) (phi pt) (nu pt) ^ 2, 0;
         0, backlundA₂ (S.A₂ pt) (K pt) m (om pt) (phi pt) (nu pt) ^ 2] ∧
    ParametricSurface.firstFundForm
        (fun z ↦ backlundFrameN (S.X z) (S.Y z) (S.N z) m
          (lam z) (mu z) (om z) (nu z)) pt =
      !![backlundH₀ (S.H₀ pt) (H pt) m (nu pt) ^ 2, 0;
         0, backlundK₀ (S.K₀ pt) (K pt) m (nu pt) ^ 2] := by
  dsimp only
  let nu z := backlundNu q_n (om z) (phi z) (chi z)
  let r' z :=
    backlundSurface (S.r z) (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (phi z) (nu z)
  let X' z := backlundFrameX (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
  let Y' z := backlundFrameY (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
  let N' z := backlundFrameN (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
  let H z := backlundAuxH q_n m (S.H₀ z) (S.A₁ z) (A₁b z) (om z) (phi z) (nu z)
  let K z := backlundAuxK q_n m (S.K₀ z) (S.A₂ z) (A₂b z) (om z) (phi z) (nu z)
  let A₁' z := backlundA₁ (S.A₁ z) (H z) m (om z) (phi z) (nu z)
  let A₂' z := backlundA₂ (S.A₂ z) (K z) m (om z) (phi z) (nu z)
  let H₀' z := backlundH₀ (S.H₀ z) (H z) m (nu z)
  let K₀' z := backlundK₀ (S.K₀ z) (K z) m (nu z)
  obtain ⟨hrx, hry, hNx, hNy⟩ :=
    backlundSurface_derivs S hm hom_ne hnu_ne hlam hmu hom hphi hchi hlax hpt
  have hinv_nu := (scalarLaxPairInvariant_eq_nu (hom_ne pt hpt)).mp (hinv pt hpt)
  obtain ⟨hXX, hYY, _, hXY, _, _⟩ :=
    backlundFrame_orthonormal S hpt hm (hom_ne pt hpt) (hnu_ne pt hpt) hinv_nu
  have hYX : inner ℝ (Y' pt) (X' pt) = 0 := (real_inner_comm _ _).trans hXY
  have hr0 : ParametricSurface.paramTangent r' pt 0 = A₁' pt • X' pt := by
    rw [ParametricSurface.paramTangent_def, ← partialX_def]; exact hrx
  have hr1 : ParametricSurface.paramTangent r' pt 1 = A₂' pt • Y' pt := by
    rw [ParametricSurface.paramTangent_def, ← partialY_def]; exact hry
  have hN0 : ParametricSurface.paramTangent N' pt 0 = H₀' pt • X' pt := by
    rw [ParametricSurface.paramTangent_def, ← partialX_def]; exact hNx
  have hN1 : ParametricSurface.paramTangent N' pt 1 = K₀' pt • Y' pt := by
    rw [ParametricSurface.paramTangent_def, ← partialY_def]; exact hNy
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ParametricSurface.firstFundForm_apply, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [hr0, real_inner_smul_left, real_inner_smul_right, hXX]; ring
    · rw [hr0, hr1, real_inner_smul_left, real_inner_smul_right, hXY]; ring
    · rw [hr1, hr0, real_inner_smul_left, real_inner_smul_right, hYX]; ring
    · rw [hr1, real_inner_smul_left, real_inner_smul_right, hYY]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ParametricSurface.firstFundForm_apply, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [hN0, real_inner_smul_left, real_inner_smul_right, hXX]; ring
    · rw [hN0, hN1, real_inner_smul_left, real_inner_smul_right, hXY]; ring
    · rw [hN1, hN0, real_inner_smul_left, real_inner_smul_right, hYX]; ring
    · rw [hN1, real_inner_smul_left, real_inner_smul_right, hYY]; ring

/-- **Geometric third fundamental form of the Bäcklund surface `r'`**:
where `A₁' pt ≠ 0`, `A₂' pt ≠ 0`, and `A₁b, A₂b` are continuous at `pt`, the unit normal
`ParametricSurface.unitNormal r'` agrees locally up to sign with `N'` and therefore satisfies
`firstFundForm (ParametricSurface.unitNormal r') pt = !![H₀'², 0; 0, K₀'²]`. -/
theorem backlundSurface_thirdFundForm {U : Set Plane2} (S : CurvatureLineSurface U)
    {q_n m : ℝ} {A₁b A₂b lam mu om phi chi : Plane2 → ℝ}
    (hm : m ≠ 0) (hom_ne : ∀ z ∈ U, om z ≠ 0)
    (hnu_ne : ∀ z ∈ U, backlundNu q_n (om z) (phi z) (chi z) ≠ 0)
    (hlam : ∀ z ∈ U, DifferentiableAt ℝ lam z) (hmu : ∀ z ∈ U, DifferentiableAt ℝ mu z)
    (hom : ∀ z ∈ U, DifferentiableAt ℝ om z) (hphi : ∀ z ∈ U, DifferentiableAt ℝ phi z)
    (hchi : ∀ z ∈ U, DifferentiableAt ℝ chi z)
    (hlax : ScalarLaxPair U q_n m S.p S.q S.A₁ S.A₂ A₁b A₂b S.H₀ S.K₀ lam mu om phi chi)
    (hinv : ∀ z ∈ U, scalarLaxPairInvariant q_n m (lam z) (mu z) (om z) (phi z) (chi z) = 0)
    {pt : Plane2} (hpt : pt ∈ U)
    (hA₁b_cont : ContinuousAt A₁b pt) (hA₂b_cont : ContinuousAt A₂b pt)
    (hA₁'_ne : backlundA₁ (S.A₁ pt)
      (backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt)
        (backlundNu q_n (om pt) (phi pt) (chi pt)))
      m (om pt) (phi pt) (backlundNu q_n (om pt) (phi pt) (chi pt)) ≠ 0)
    (hA₂'_ne : backlundA₂ (S.A₂ pt)
      (backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt)
        (backlundNu q_n (om pt) (phi pt) (chi pt)))
      m (om pt) (phi pt) (backlundNu q_n (om pt) (phi pt) (chi pt)) ≠ 0) :
    let nu := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
    let r' := fun z ↦
      backlundSurface (S.r z) (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (phi z) (nu z)
    let H₀' := backlundH₀ (S.H₀ pt)
      (backlundAuxH q_n m (S.H₀ pt) (S.A₁ pt) (A₁b pt) (om pt) (phi pt) (nu pt)) m (nu pt)
    let K₀' := backlundK₀ (S.K₀ pt)
      (backlundAuxK q_n m (S.K₀ pt) (S.A₂ pt) (A₂b pt) (om pt) (phi pt) (nu pt)) m (nu pt)
    ParametricSurface.firstFundForm (ParametricSurface.unitNormal r') pt =
      !![H₀' ^ 2, 0; 0, K₀' ^ 2] := by
  dsimp only
  let nu := fun z ↦ backlundNu q_n (om z) (phi z) (chi z)
  let r' := fun z ↦
    backlundSurface (S.r z) (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (phi z) (nu z)
  let N' := fun z ↦ backlundFrameN (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z)
  let H := fun z ↦ backlundAuxH q_n m (S.H₀ z) (S.A₁ z) (A₁b z) (om z) (phi z) (nu z)
  let K := fun z ↦ backlundAuxK q_n m (S.K₀ z) (S.A₂ z) (A₂b z) (om z) (phi z) (nu z)
  let A₁' := fun z ↦ backlundA₁ (S.A₁ z) (H z) m (om z) (phi z) (nu z)
  let A₂' := fun z ↦ backlundA₂ (S.A₂ z) (K z) m (om z) (phi z) (nu z)
  have h_nc : ∀ z ∈ U, ParametricSurface.normalCross r' z = -(A₁' z * A₂' z) • N' z := by
    intro z hz
    obtain ⟨hrx, hry, _, _⟩ :=
      backlundSurface_derivs S hm hom_ne hnu_ne hlam hmu hom hphi hchi hlax hz
    have hr0 : ParametricSurface.paramTangent r' z 0 =
        A₁' z • backlundFrameX (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z) := by
      rw [ParametricSurface.paramTangent_def, ← partialX_def]; exact hrx
    have hr1 : ParametricSurface.paramTangent r' z 1 =
        A₂' z • backlundFrameY (S.X z) (S.Y z) (S.N z) m (lam z) (mu z) (om z) (nu z) := by
      rw [ParametricSurface.paramTangent_def, ← partialY_def]; exact hry
    exact backlund_normalCross_pointwise S hz hm (hom_ne z hz) (hnu_ne z hz)
      ((scalarLaxPairInvariant_eq_nu (hom_ne z hz)).mp (hinv z hz)) hr0 hr1
  have hq2_cont : ContinuousAt (fun z ↦ q_n * phi z ^ 2 / (2 * om z)) pt :=
    (((hphi pt hpt).continuousAt.fun_pow 2).const_mul q_n).div₀
      ((hom pt hpt).continuousAt.const_mul 2) (mul_ne_zero two_ne_zero (hom_ne pt hpt))
  have hnu_cont : ContinuousAt nu pt := by
    rw [show nu = fun z ↦ chi z - q_n * phi z ^ 2 / (2 * om z) from
      funext fun z ↦ backlundNu_def _ _ _ _]
    exact (hchi pt hpt).continuousAt.fun_sub hq2_cont
  have hH_cont : ContinuousAt H pt := by
    rw [show H = fun z ↦ m * (nu z * S.H₀ z + om z * A₁b z - q_n * phi z * S.A₁ z +
        (q_n * phi z ^ 2 / (2 * om z)) * S.H₀ z) from
      funext fun z ↦ backlundAuxH_def _ _ _ _ _ _ _ _]
    exact ((((hnu_cont.fun_mul (S.differentiableAt_H₀ hpt).continuousAt).fun_add
      ((hom pt hpt).continuousAt.fun_mul hA₁b_cont)).fun_sub
        (((hphi pt hpt).continuousAt.const_mul q_n).fun_mul
          (S.differentiableAt_A₁ hpt).continuousAt)).fun_add
        (hq2_cont.fun_mul (S.differentiableAt_H₀ hpt).continuousAt)).const_mul m
  have hK_cont : ContinuousAt K pt := by
    rw [show K = fun z ↦ m * (nu z * S.K₀ z + om z * A₂b z - q_n * phi z * S.A₂ z +
        (q_n * phi z ^ 2 / (2 * om z)) * S.K₀ z) from
      funext fun z ↦ backlundAuxK_def _ _ _ _ _ _ _ _]
    exact ((((hnu_cont.fun_mul (S.differentiableAt_K₀ hpt).continuousAt).fun_add
      ((hom pt hpt).continuousAt.fun_mul hA₂b_cont)).fun_sub
        (((hphi pt hpt).continuousAt.const_mul q_n).fun_mul
          (S.differentiableAt_A₂ hpt).continuousAt)).fun_add
        (hq2_cont.fun_mul (S.differentiableAt_K₀ hpt).continuousAt)).const_mul m
  have hMscl_ne_pt : m * om pt * nu pt ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm (hom_ne pt hpt)) (hnu_ne pt hpt)
  have hA₁'_cont : ContinuousAt A₁' pt := by
    rw [show A₁' = fun z ↦ S.A₁ z - H z / (m * om z * nu z) * phi z from
      funext fun z ↦ backlundA₁_def _ _ _ _ _ _]
    exact (S.differentiableAt_A₁ hpt).continuousAt.fun_sub
      ((hH_cont.div₀ (((hom pt hpt).continuousAt.const_mul m).fun_mul hnu_cont)
        hMscl_ne_pt).fun_mul (hphi pt hpt).continuousAt)
  have hA₂'_cont : ContinuousAt A₂' pt := by
    rw [show A₂' = fun z ↦ S.A₂ z - K z / (m * om z * nu z) * phi z from
      funext fun z ↦ backlundA₂_def _ _ _ _ _ _]
    exact (S.differentiableAt_A₂ hpt).continuousAt.fun_sub
      ((hK_cont.div₀ (((hom pt hpt).continuousAt.const_mul m).fun_mul hnu_cont)
        hMscl_ne_pt).fun_mul (hphi pt hpt).continuousAt)
  let c : Plane2 → ℝ := fun z ↦ -(A₁' z * A₂' z)
  have hc_cont : ContinuousAt c pt := (hA₁'_cont.fun_mul hA₂'_cont).fun_neg
  have hc_ne : c pt ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hA₁'_ne hA₂'_ne)
  let s : ℝ := if 0 < c pt then 1 else -1
  have hs_ev : ParametricSurface.unitNormal r' =ᶠ[nhds pt] fun z ↦ s • N' z := by
    have hN'_norm : ∀ z ∈ U, ‖N' z‖ = 1 := fun z hz ↦ by
      have hinv_nu := (scalarLaxPairInvariant_eq_nu (hom_ne z hz)).mp (hinv z hz)
      have hNN := (backlundFrame_orthonormal S hz hm (hom_ne z hz) (hnu_ne z hz) hinv_nu).2.2.1
      have hsq : ‖N' z‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hNN
      nlinarith [norm_nonneg (N' z)]
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · have hs_val : s = -1 := by simp [s, hneg.not_gt]
      filter_upwards [S.isOpen_U.mem_nhds hpt, hc_cont.eventually (isOpen_Iio.mem_nhds hneg)]
        with z hz hcz
      have hcz_lt : c z < 0 := hcz
      have hnorm : ‖ParametricSurface.normalCross r' z‖ = -c z := by
        rw [h_nc z hz, norm_smul, Real.norm_of_nonpos hcz_lt.le, hN'_norm z hz, mul_one]
      rw [ParametricSurface.unitNormal_def, hnorm, h_nc z hz, smul_smul, hs_val,
        inv_neg, neg_mul, inv_mul_cancel₀ hcz_lt.ne]
    · have hs_val : s = 1 := by simp [s, hpos]
      filter_upwards [S.isOpen_U.mem_nhds hpt, hc_cont.eventually (isOpen_Ioi.mem_nhds hpos)]
        with z hz hcz
      have hcz_gt : 0 < c z := hcz
      have hnorm : ‖ParametricSurface.normalCross r' z‖ = c z := by
        rw [h_nc z hz, norm_smul, Real.norm_of_nonneg hcz_gt.le, hN'_norm z hz, mul_one]
      rw [ParametricSurface.unitNormal_def, hnorm, h_nc z hz, smul_smul, hs_val,
        inv_mul_cancel₀ hcz_gt.ne']
  have hN'_diff : DifferentiableAt ℝ N' pt := by
    have hMvec_Mscl := backlund_Mvec_Mscl_derivs S hm hom_ne hnu_ne hlam hmu hom hphi hchi hlax hpt
    have hq_om := differentiableAt_fun_div (hom pt hpt) hMvec_Mscl.2.1 hMvec_Mscl.2.2.1
    rw [show N' = fun z ↦ S.N z - (om z / (m * om z * nu z)) •
        (lam z • S.X z + mu z • S.Y z + om z • S.N z) from
      funext fun z ↦ backlundFrameN_def _ _ _ _ _ _ _ _]
    exact (S.differentiableAt_N hpt).fun_sub (hq_om.fun_smul hMvec_Mscl.1)
  have hfderiv : fderiv ℝ (ParametricSurface.unitNormal r') pt = s • fderiv ℝ N' pt := by
    rw [hs_ev.fderiv_eq, show (fun z ↦ s • N' z) = s • N' from rfl,
      (hN'_diff.hasFDerivAt.const_smul s).fderiv]
  have hff_eq : ParametricSurface.firstFundForm (ParametricSurface.unitNormal r') pt =
      ParametricSurface.firstFundForm N' pt := by
    have hs_sq : s ^ 2 = 1 := by by_cases hpos : 0 < c pt <;> simp [s, hpos]
    ext i j
    simp only [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def,
      hfderiv, smul_apply, real_inner_smul_left, real_inner_smul_right]
    have hring : s * (s * inner ℝ (fderiv ℝ N' pt (EuclideanSpace.single i 1))
        (fderiv ℝ N' pt (EuclideanSpace.single j 1))) =
        s ^ 2 * inner ℝ (fderiv ℝ N' pt (EuclideanSpace.single i 1))
          (fderiv ℝ N' pt (EuclideanSpace.single j 1)) := by ring
    rw [hring, hs_sq, one_mul]
  rw [hff_eq]
  exact (backlundSurface_fundamentalForms S hm hom_ne hnu_ne hlam hmu hom hphi hchi
    hlax hinv hpt).2

end Papers.arxiv_2510_19284

end
