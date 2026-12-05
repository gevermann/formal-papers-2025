module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.QRealValuations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# $q$-Real Numbers: Rational Separation and $\mathrm{PGL}_2(\mathbb{Z})$ Symmetries

Separates `[x]_q` from all rational quantizations `[r]^\sharp`, `[r]^\flat`, and
`[\infty]^\flat`, proves the full $\mathrm{PGL}_2(\mathbb{Z})$ symmetry theorem
`M_q \cdot [x]_q = [M \cdot x]_q` (Theorem `\ref{sharp_and_flat}`, irrational part, for both
`det M = ±1`), and derives the explicit formulas for `[-x]_q` and `[1/x]_q`.

## Main declarations

* `pglLambdaToLaurentRat`, `pgl2qLaurentPerm`, `pgl2zToPGL2_smul_irrational`,
  `qReal_ne_inftyFlat`, `qReal_ne_qRat`.
* `qReal_pgl_denom_ne_zero`, `pgl2qLaurentPerm_qReal`, `qReal_pgl_mobius_rat`,
  `qReal_pgl_mul_eq`, `sharp_and_flat_irrational_of_det_eq_neg_one`, `qReal_neg`, `qReal_inv`.

## Source correspondence

* Section 1.2 (`\label{sharp_and_flat}`, lines 356–366) and Section 4.1 (lines 1297–1327) of
  `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Filter Topology HahnSeries
open scoped LaurentSeries MatrixGroups OnePoint Polynomial LaurentPolynomial RatFunc

/-- Scoped classical decidable equality on `LaurentSeries ℚ` enabling `OnePoint.instMulActionPGL`
on `OnePoint (LaurentSeries ℚ)`. -/
noncomputable scoped instance instDecidableEqLaurentSeriesRat :
    DecidableEq (LaurentSeries ℚ) :=
  Classical.decEq (LaurentSeries ℚ)

/-! ### 1. Quantized `PGL_2(ℤ)` Action on `LaurentSeries ℚ` and Generator Actions -/

/-- Base-change homomorphism `PGL(2, LambdaRing) →* PGL(2, LaurentSeries ℚ)`. -/
noncomputable def pglLambdaToLaurentRat : PGL(2, LambdaRing) →* PGL(2, LaurentSeries ℚ) :=
  Matrix.ProjGenLinGroup.map ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp toRatFunc)

@[simp, grind =]
theorem pglLambdaToLaurentRat_mk (G : GL (Fin 2) LambdaRing) :
    pglLambdaToLaurentRat (Matrix.ProjGenLinGroup.mk G) =
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map
          ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp toRatFunc) G) := by
  rfl

/-- Quantized action of `PGL(2, ℤ)` on `OnePoint (LaurentSeries ℚ)`. -/
noncomputable def pgl2qLaurentPerm : PGL(2, ℤ) →* Equiv.Perm (OnePoint (LaurentSeries ℚ)) :=
  (MulAction.toPermHom (PGL(2, LaurentSeries ℚ)) (OnePoint (LaurentSeries ℚ))).comp
    (pglLambdaToLaurentRat.comp pgl2qHom)

theorem pgl2qLaurentPerm_smul (M : PGL(2, ℤ)) (f : OnePoint (LaurentSeries ℚ)) :
    pgl2qLaurentPerm M f = pglLambdaToLaurentRat (pgl2qHom M) • f := by
  simp [pgl2qLaurentPerm]

/-- Canonical embedding `OnePoint (RatFunc ℚ) → OnePoint (LaurentSeries ℚ)`. -/
noncomputable def coeRatFuncOnePoint : OnePoint (RatFunc ℚ) → OnePoint (LaurentSeries ℚ) :=
  OnePoint.map (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))

@[simp]
theorem coeRatFuncOnePoint_infty : coeRatFuncOnePoint ∞ = ∞ := by rfl

@[simp]
theorem coeRatFuncOnePoint_coe (r : RatFunc ℚ) :
    coeRatFuncOnePoint (r : OnePoint (RatFunc ℚ)) =
      ((r : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  rfl

theorem coeRatFuncOnePoint_pgl2qPerm (M : PGL(2, ℤ)) (z : OnePoint (RatFunc ℚ)) :
    coeRatFuncOnePoint (pgl2qPerm M z) = pgl2qLaurentPerm M (coeRatFuncOnePoint z) := by
  induction hp : pgl2qHom M using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  rw [pgl2qPerm_smul, pgl2qLaurentPerm_smul, hp, pglLambdaToRatFunc_mk, pglLambdaToLaurentRat_mk,
    OnePoint.pglMk_smul, OnePoint.pglMk_smul]
  set φ : RatFunc ℚ →+* LaurentSeries ℚ := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
  have hφ : ∀ x : RatFunc ℚ, φ x = 0 ↔ x = 0 := fun x ↦ map_eq_zero φ
  cases z using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, coeRatFuncOnePoint_infty, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply]
    change coeRatFuncOnePoint (if toRatFunc (G 1 0) = 0 then ∞ else
        ((toRatFunc (G 0 0) / toRatFunc (G 1 0) : RatFunc ℚ) : OnePoint (RatFunc ℚ))) =
      if φ (toRatFunc (G 1 0)) = 0 then ∞ else
        ((φ (toRatFunc (G 0 0)) / φ (toRatFunc (G 1 0)) : LaurentSeries ℚ) :
          OnePoint (LaurentSeries ℚ))
    by_cases h10 : toRatFunc (G 1 0) = 0
    · simp [h10]
    · have hφ10 : φ (toRatFunc (G 1 0)) ≠ 0 := mt (hφ _).mp h10
      simp only [h10, hφ10, ↓reduceIte, coeRatFuncOnePoint_coe, map_div₀]; rfl
  | coe r =>
    rw [coeRatFuncOnePoint_coe, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply]
    change coeRatFuncOnePoint (if toRatFunc (G 1 0) * r + toRatFunc (G 1 1) = 0 then ∞ else
        (((toRatFunc (G 0 0) * r + toRatFunc (G 0 1)) /
          (toRatFunc (G 1 0) * r + toRatFunc (G 1 1)) : RatFunc ℚ) : OnePoint (RatFunc ℚ))) =
      if φ (toRatFunc (G 1 0)) * φ r + φ (toRatFunc (G 1 1)) = 0 then ∞ else
        (((φ (toRatFunc (G 0 0)) * φ r + φ (toRatFunc (G 0 1))) /
          (φ (toRatFunc (G 1 0)) * φ r + φ (toRatFunc (G 1 1))) : LaurentSeries ℚ) :
          OnePoint (LaurentSeries ℚ))
    have hden_eq : φ (toRatFunc (G 1 0)) * φ r + φ (toRatFunc (G 1 1)) =
        φ (toRatFunc (G 1 0) * r + toRatFunc (G 1 1)) := by simp only [map_add, map_mul]
    by_cases hden : toRatFunc (G 1 0) * r + toRatFunc (G 1 1) = 0
    · rw [hden_eq, hden, map_zero]
      simp
    · have hφden : φ (toRatFunc (G 1 0) * r + toRatFunc (G 1 1)) ≠ 0 := mt (hφ _).mp hden
      have hφden' : φ (toRatFunc (G 1 0)) * φ r + φ (toRatFunc (G 1 1)) ≠ 0 := by
        rwa [hden_eq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden,
        ite_eq_right_iff.mpr fun h ↦ absurd h hφden']
      simp only [coeRatFuncOnePoint_coe, map_div₀, map_add, map_mul]
      rfl

theorem coeRatFuncOnePoint_rightQRat (r : ℚ) :
    coeRatFuncOnePoint (rightQRat (r : OnePoint ℚ)) =
      ((intLaurentToRat (rightQIntLaurent r) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  rw [← coe_rightQRatVal, coeRatFuncOnePoint_coe, intLaurentToRat_rightQIntLaurent]

theorem coeRatFuncOnePoint_leftQRat (x : OnePoint ℚ) :
    coeRatFuncOnePoint (leftQRat x) =
      ((intLaurentToRat (leftQIntLaurent x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  rw [← coe_leftQRatVal, coeRatFuncOnePoint_coe, intLaurentToRat_leftQIntLaurent]

theorem pgl2zToPGL2_smul_irrational (M : PGL(2, ℤ)) {x : ℝ} (hx : Irrational x) :
    ∃ y : ℝ, Irrational y ∧
      ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
  induction M using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  have hdet_ne : ((A 0 0 : ℤ) : ℝ) * (A 1 1 : ℤ) - (A 0 1 : ℤ) * (A 1 0 : ℤ) ≠ 0 := by
    have hd : (A : Matrix (Fin 2) (Fin 2) ℤ).det = (A.det : ℤ) := rfl
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast (hd.symm ▸ Units.ne_zero A.det)
  have hden : (A 1 0 : ℝ) * x + (A 1 1 : ℝ) ≠ 0 := by
    intro h0
    by_cases ha10 : (A 1 0 : ℤ) = 0
    · have ha11 : (A 1 1 : ℤ) = 0 := by
        have h1 : ((A 1 1 : ℤ) : ℝ) = 0 := by simpa [ha10] using h0
        exact Int.cast_eq_zero.mp h1
      simp [ha10, ha11] at hdet_ne
    · refine hx ⟨-(A 1 1 : ℚ) / (A 1 0 : ℚ), ?_⟩
      have h10r : (A 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha10
      push_cast
      rw [div_eq_iff h10r]
      linarith
  let y : ℝ := ((A 0 0 : ℝ) * x + A 0 1) / ((A 1 0 : ℝ) * x + A 1 1)
  have hy_irr : Irrational y := by
    rintro ⟨r, hr⟩
    have hy_eq : (r : ℝ) * ((A 1 0 : ℝ) * x + A 1 1) = (A 0 0 : ℝ) * x + A 0 1 := by
      rw [hr]
      exact div_mul_cancel₀ _ hden
    have hc : ((A 0 0 : ℤ) : ℚ) - r * (A 1 0 : ℤ) = 0 → False := fun hq ↦ by
      have hqr : (A 0 0 : ℝ) - (r : ℝ) * (A 1 0 : ℝ) = 0 := by exact_mod_cast hq
      have hqq : (r : ℝ) * (A 1 1 : ℝ) = (A 0 1 : ℝ) := by linear_combination hy_eq + hqr * x
      apply hdet_ne
      linear_combination (A 1 1 : ℝ) * hqr + (A 1 0 : ℝ) * hqq
    have hcoeff_ne : (A 0 0 : ℝ) - (r : ℝ) * (A 1 0 : ℝ) ≠ 0 := fun h0 ↦
      hc (by exact_mod_cast h0)
    refine hx ⟨(r * (A 1 1 : ℚ) - (A 0 1 : ℚ)) / ((A 0 0 : ℚ) - r * (A 1 0 : ℚ)), ?_⟩
    push_cast
    rw [div_eq_iff hcoeff_ne]
    linear_combination hy_eq
  refine ⟨y, hy_irr, ?_⟩
  rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply, eq_intCast, hden, ↓reduceIte, y]

private lemma exists_ratSeq_tendsto (x : ℝ) :
    ∃ x_n : ℕ → ℚ, Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds x) := by
  have hex : ∀ n : ℕ, ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_rat_btwn (lt_add_of_pos_right x (by positivity))
  choose x_n hx_n using hex
  refine ⟨x_n, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 := (hx_n n).1
  have h2 := (hx_n n).2
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
  linarith

private lemma tendsto_gl2_mobius {a b c d : LaurentSeries ℚ} {f : ℕ → LaurentSeries ℚ}
    {L : LaurentSeries ℚ} (ht : Tendsto f atTop (nhds L)) (hden : c * L + d ≠ 0) :
    Tendsto (fun n ↦ (a * f n + b) / (c * f n + d)) atTop
      (nhds ((a * L + b) / (c * L + d))) := by
  have hcont : ContinuousAt (fun z : LaurentSeries ℚ ↦ (a * z + b) / (c * z + d)) L :=
    ContinuousAt.div ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden
  exact hcont.tendsto.comp ht

private lemma pgl2qLaurentPerm_qReal_of_den_ne_zero {M : PGL(2, ℤ)}
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {x : ℝ} (hx : Irrational x)
    (hden : (toRatFunc (G 1 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
      (toRatFunc (G 1 1) : LaurentSeries ℚ) ≠ 0) :
    ∃ y : ℝ, Irrational y ∧
      ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = (y : OnePoint ℝ) ∧
      pgl2qLaurentPerm M
          ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
        ((intLaurentToRat (qReal y) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  obtain ⟨y, hy, hy_act⟩ := pgl2zToPGL2_smul_irrational M hx
  refine ⟨y, hy, hy_act, ?_⟩
  induction M using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  obtain ⟨x_n, hx_n⟩ := exists_ratSeq_tendsto x
  have hdenA_r : (A 1 0 : ℝ) * x + A 1 1 ≠ 0 := by
    intro h0
    by_cases ha10 : (A 1 0 : ℤ) = 0
    · have ha11 : (A 1 1 : ℤ) = 0 := by simpa [ha10] using h0
      have hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = (A.det : ℤ) := rfl
      rw [Matrix.det_fin_two, ha10, ha11] at hdet
      have hu : ((A.det : ℤˣ) : ℤ) ≠ 0 := Units.ne_zero _
      rw [← hdet] at hu
      omega
    · refine hx ⟨-(A 1 1 : ℚ) / (A 1 0 : ℚ), ?_⟩
      have h10r : (A 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha10
      push_cast; rw [div_eq_iff h10r]; linarith
  have hy_val : y = ((A 0 0 : ℝ) * x + A 0 1) / ((A 1 0 : ℝ) * x + A 1 1) := by
    rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite] at hy_act
    simp only [Matrix.GeneralLinearGroup.map_apply, eq_intCast, hdenA_r, ↓reduceIte,
      OnePoint.coe_eq_coe] at hy_act
    exact hy_act.symm
  have hden_ev_r : ∀ᶠ n in atTop, (A 1 0 : ℝ) * (x_n n : ℝ) + A 1 1 ≠ 0 :=
    ((tendsto_const_nhds.mul hx_n).add tendsto_const_nhds).eventually_ne hdenA_r
  let y_n : ℕ → ℚ := fun n ↦ ((A 0 0 : ℚ) * x_n n + A 0 1) / ((A 1 0 : ℚ) * x_n n + A 1 1)
  have hy_n : Tendsto (fun n ↦ (y_n n : ℝ)) atTop (nhds y) := by
    have hnum : Tendsto (fun n ↦ (A 0 0 : ℝ) * (x_n n : ℝ) + A 0 1) atTop
        (nhds ((A 0 0 : ℝ) * x + A 0 1)) := (tendsto_const_nhds.mul hx_n).add tendsto_const_nhds
    have hden_t : Tendsto (fun n ↦ (A 1 0 : ℝ) * (x_n n : ℝ) + A 1 1) atTop
        (nhds ((A 1 0 : ℝ) * x + A 1 1)) := (tendsto_const_nhds.mul hx_n).add tendsto_const_nhds
    have hdiv := hnum.div hden_t hdenA_r
    rw [← hy_val] at hdiv
    refine hdiv.congr fun n ↦ ?_
    simp [y_n]
  let a : LaurentSeries ℚ := (toRatFunc (G 0 0) : LaurentSeries ℚ)
  let b : LaurentSeries ℚ := (toRatFunc (G 0 1) : LaurentSeries ℚ)
  let c : LaurentSeries ℚ := (toRatFunc (G 1 0) : LaurentSeries ℚ)
  let d : LaurentSeries ℚ := (toRatFunc (G 1 1) : LaurentSeries ℚ)
  let L : LaurentSeries ℚ := intLaurentToRat (qReal x)
  let f_n : ℕ → LaurentSeries ℚ := fun n ↦ intLaurentToRat (rightQIntLaurent (x_n n))
  have hf_n : Tendsto f_n atTop (nhds L) :=
    (tendsto_laurentDist_iff_tendsto_rat _ _).mp (right_convergence hx hx_n)
  have hmob : Tendsto (fun n ↦ (a * f_n n + b) / (c * f_n n + d)) atTop
      (nhds ((a * L + b) / (c * L + d))) := tendsto_gl2_mobius hf_n hden
  have hden_ev_q : ∀ᶠ n in atTop, c * f_n n + d ≠ 0 :=
    ((tendsto_const_nhds.mul hf_n).add tendsto_const_nhds).eventually_ne hden
  have hpgl_eq : pglLambdaToLaurentRat (pgl2qHom (Matrix.ProjGenLinGroup.mk A)) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
        ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp toRatFunc) G) := by
    rw [← hG, pglLambdaToLaurentRat_mk]
  have hLHS_n : ∀ᶠ n in atTop,
      pgl2qLaurentPerm (Matrix.ProjGenLinGroup.mk A) (f_n n : OnePoint (LaurentSeries ℚ)) =
        (((a * f_n n + b) / (c * f_n n + d) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
    filter_upwards [hden_ev_q] with n hn
    rw [pgl2qLaurentPerm_smul, hpgl_eq, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply]
    change (if c * f_n n + d = 0 then ∞ else
        (((a * f_n n + b) / (c * f_n n + d) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ))) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  have hLHS_lim : pgl2qLaurentPerm (Matrix.ProjGenLinGroup.mk A) (L : OnePoint (LaurentSeries ℚ)) =
      (((a * L + b) / (c * L + d) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
    rw [pgl2qLaurentPerm_smul, hpgl_eq, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply]
    change (if c * L + d = 0 then ∞ else
        (((a * L + b) / (c * L + d) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ))) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden]
  have hRHS_lim : (a * L + b) / (c * L + d) = intLaurentToRat (qReal y) := by
    rcases Int.units_eq_one_or (ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk A)) with hdet | hdet
    · have hy_conv : Tendsto (fun n ↦ intLaurentToRat (rightQIntLaurent (y_n n))) atTop
          (nhds (intLaurentToRat (qReal y))) :=
        (tendsto_laurentDist_iff_tendsto_rat _ _).mp (right_convergence hy hy_n)
      have hev_eq : (fun n ↦ (a * f_n n + b) / (c * f_n n + d)) =ᶠ[atTop]
          (fun n ↦ intLaurentToRat (rightQIntLaurent (y_n n))) := by
        filter_upwards [hLHS_n, hden_ev_r] with n hln hdn
        have hdn_q : (A 1 0 : ℚ) * x_n n + A 1 1 ≠ 0 := by exact_mod_cast hdn
        have hm_q : ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk A) •
            (x_n n : OnePoint ℚ) = (y_n n : OnePoint ℚ) := by
          rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
          simp only [Matrix.GeneralLinearGroup.map_apply, eq_intCast, hdn_q, ↓reduceIte, y_n]
        have hp_q := pgl2qPerm_rightQRat_of_det_eq_one hdet (x_n n : OnePoint ℚ)
        rw [hm_q] at hp_q
        have hcoe := congrArg coeRatFuncOnePoint hp_q
        rw [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_rightQRat,
          coeRatFuncOnePoint_rightQRat] at hcoe
        change pgl2qLaurentPerm (Matrix.ProjGenLinGroup.mk A)
            (f_n n : OnePoint (LaurentSeries ℚ)) = _ at hcoe
        rw [hln, OnePoint.coe_eq_coe] at hcoe
        exact hcoe
      exact tendsto_nhds_unique hmob (hy_conv.congr' hev_eq.symm)
    · have hy_conv : Tendsto (fun n ↦ intLaurentToRat (leftQIntLaurent (y_n n : OnePoint ℚ)))
          atTop (nhds (intLaurentToRat (qReal y))) :=
        (tendsto_laurentDist_iff_tendsto_rat _ _).mp (left_convergence hy hy_n)
      have hev_eq : (fun n ↦ (a * f_n n + b) / (c * f_n n + d)) =ᶠ[atTop]
          (fun n ↦ intLaurentToRat (leftQIntLaurent (y_n n : OnePoint ℚ))) := by
        filter_upwards [hLHS_n, hden_ev_r] with n hln hdn
        have hdn_q : (A 1 0 : ℚ) * x_n n + A 1 1 ≠ 0 := by exact_mod_cast hdn
        have hm_q : ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk A) •
            (x_n n : OnePoint ℚ) = (y_n n : OnePoint ℚ) := by
          rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
          simp only [Matrix.GeneralLinearGroup.map_apply, eq_intCast, hdn_q, ↓reduceIte, y_n]
        have hp_q := pgl2qPerm_rightQRat_of_det_eq_neg_one hdet (x_n n : OnePoint ℚ)
        rw [hm_q] at hp_q
        have hcoe := congrArg coeRatFuncOnePoint hp_q
        rw [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_rightQRat,
          coeRatFuncOnePoint_leftQRat] at hcoe
        change pgl2qLaurentPerm (Matrix.ProjGenLinGroup.mk A)
            (f_n n : OnePoint (LaurentSeries ℚ)) = _ at hcoe
        rw [hln, OnePoint.coe_eq_coe] at hcoe
        exact hcoe
      exact tendsto_nhds_unique hmob (hy_conv.congr' hev_eq.symm)
  rw [hLHS_lim, hRHS_lim]

private lemma pgl2qLaurentPerm_pglT_zpow_qReal (k : ℤ) {x : ℝ} (hx : Irrational x) :
    pgl2qLaurentPerm (ModularGroup.pglT ^ k)
        ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (qReal ((k : ℝ) + x)) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) := by
  have hG : Matrix.ProjGenLinGroup.mk (matRq ^ k) = pgl2qHom (ModularGroup.pglT ^ k) := by
    rw [map_zpow, map_zpow, pgl2qHom_pglT, ← pglRq_def]
  have hden : (toRatFunc ((matRq ^ k : GL (Fin 2) LambdaRing) 1 0) : LaurentSeries ℚ) *
      intLaurentToRat (qReal x) +
      (toRatFunc ((matRq ^ k : GL (Fin 2) LambdaRing) 1 1) : LaurentSeries ℚ) ≠ 0 := by
    simp [matRq_zpow]
  obtain ⟨y, _, hy_act, hperm⟩ := pgl2qLaurentPerm_qReal_of_den_ne_zero hG hx hden
  have hT : ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ k) • (x : OnePoint ℝ) =
      (((k : ℝ) + x : ℝ) : OnePoint ℝ) := by
    rw [ModularGroup.pglT_def, ← map_zpow, ← QuotientGroup.mk_zpow,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ModularGroup.pgl2zToPGL2_mk,
      OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    have hTmat : ((Matrix.SpecialLinearGroup.toGL (ModularGroup.T ^ k) : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := by
      rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_T_zpow]
    simp only [Matrix.GeneralLinearGroup.map_apply, hTmat, eq_intCast, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero, zero_mul,
      Int.cast_one, zero_add, one_ne_zero, ↓reduceIte, one_mul, div_one, add_comm]
  have hy_eq : y = (k : ℝ) + x := OnePoint.coe_eq_coe.mp (hy_act.symm.trans hT)
  rwa [hy_eq] at hperm

private lemma pgl2qLaurentPerm_pglS_qReal {x : ℝ} (hx : Irrational x) :
    pgl2qLaurentPerm ModularGroup.pglS
        ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (qReal (-x⁻¹)) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  have hG : Matrix.ProjGenLinGroup.mk matSq = pgl2qHom ModularGroup.pglS := by
    rw [pgl2qHom_pglS, pglSq_def]
  have hden : (toRatFunc (matSq 1 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
      (toRatFunc (matSq 1 1) : LaurentSeries ℚ) ≠ 0 := by
    simp only [matSq_apply, map_one, map_zero, one_mul, add_zero]
    exact fun h0 ↦ qReal_ne_zero hx (intLaurentToRat_injective (by simpa using h0))
  obtain ⟨y, _, hy_act, hperm⟩ := pgl2qLaurentPerm_qReal_of_den_ne_zero hG hx hden
  have hS : ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglS • (x : OnePoint ℝ) =
      ((-x⁻¹ : ℝ) : OnePoint ℝ) := by
    rw [ModularGroup.pglS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
      ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      ModularGroup.coe_S, eq_intCast, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_one, one_mul, Int.cast_zero, add_zero,
      hx.ne_zero, ↓reduceIte, zero_mul, Int.cast_neg, zero_add, neg_div, one_div]
  have hy_eq : y = -x⁻¹ := OnePoint.coe_eq_coe.mp (hy_act.symm.trans hS)
  rwa [hy_eq] at hperm

private lemma pgl2qLaurentPerm_pglN_qReal {x : ℝ} (hx : Irrational x) :
    pgl2qLaurentPerm ModularGroup.pglN
        ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (qReal (-x)) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  have hG : Matrix.ProjGenLinGroup.mk matNq = pgl2qHom ModularGroup.pglN := by
    rw [pgl2qHom_pglN, pglNq_def]
  have hden : (toRatFunc (matNq 1 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
      (toRatFunc (matNq 1 1) : LaurentSeries ℚ) ≠ 0 := by
    have hsub : intLaurentToRat ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1) =
        (toRatFunc (matNq 1 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
          (toRatFunc (matNq 1 1) : LaurentSeries ℚ) := by
      simp [matNq_apply, RatFunc.coe_X]
    rw [← hsub]
    exact fun h0 ↦ sub_one_mul_qReal_add_one_ne_zero hx
      (intLaurentToRat_injective (by simpa using h0))
  obtain ⟨y, _, hy_act, hperm⟩ := pgl2qLaurentPerm_qReal_of_den_ne_zero hG hx hden
  have hN : ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglN • (x : OnePoint ℝ) =
      ((-x : ℝ) : OnePoint ℝ) := by
    rw [← ModularGroup.mk_reflNegGL, ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul,
      OnePoint.smul_some_eq_ite]
    simp
  have hy_eq : y = -x := OnePoint.coe_eq_coe.mp (hy_act.symm.trans hN)
  rwa [hy_eq] at hperm

private lemma pgl2qLaurentPerm_pglJ_qReal {x : ℝ} (hx : Irrational x) :
    pgl2qLaurentPerm ModularGroup.pglJ
        ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (qReal (x⁻¹)) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  rw [ModularGroup.pglJ_def, map_mul, Equiv.Perm.mul_apply, pgl2qLaurentPerm_pglS_qReal hx,
    pgl2qLaurentPerm_pglN_qReal hx.inv.neg, neg_neg]

/-! ### 2. Rational Separation and Full $\mathrm{PGL}_2(\mathbb{Z})$ Symmetry Theorem -/

private lemma coeff_single_one_mul_sym (a b : ℤ) (f : LaurentSeries ℤ) :
    (HahnSeries.single a (1 : ℤ) * f).coeff b = f.coeff (b - a) := by
  simpa [sub_add_cancel] using
    HahnSeries.coeff_single_mul_add (r := (1 : ℤ)) (x := f) (a := b - a) (b := a)

private lemma coeff_nat_leftQIntLaurent_infty (n : ℕ) :
    (leftQIntLaurent ∞).coeff (n : ℤ) = 1 := by
  induction n with
  | zero =>
    have hc0 := congrArg (fun g : LaurentSeries ℤ ↦ g.coeff 0) mul_leftQIntLaurent_infty
    have h0 : ((1 - HahnSeries.single (1 : ℤ) (1 : ℤ)) * leftQIntLaurent ∞).coeff 0 =
        (leftQIntLaurent ∞).coeff 0 := by
      rw [sub_mul, one_mul, HahnSeries.coeff_sub, coeff_single_one_mul_sym]
      have hneg1 : (leftQIntLaurent ∞).coeff (-1) = 0 := by
        rw [leftQIntLaurent_infty_eq]
        exact (HahnSeries.le_orderTop_iff_forall.mp (orderTop_coe_powerSeries_nonneg _)) (-1)
          (by decide)
      simp [hneg1]
    simpa [h0] using hc0
  | succ n ih =>
    have hc := congrArg (fun g : LaurentSeries ℤ ↦ g.coeff ((n + 1 : ℕ) : ℤ))
      mul_leftQIntLaurent_infty
    have h1 : (1 : LaurentSeries ℤ).coeff ((n + 1 : ℕ) : ℤ) = 0 := by
      rw [HahnSeries.coeff_one]; split_ifs with h <;> [omega; rfl]
    rw [sub_mul, one_mul, HahnSeries.coeff_sub, coeff_single_one_mul_sym, h1] at hc
    have heq : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [heq, ih] at hc
    omega

theorem qReal_ne_inftyFlat {x : ℝ} (hx : Irrational x) :
    qReal x ≠ leftQIntLaurent ∞ := by
  intro heq
  have hx_ge1 : 1 ≤ x := by
    by_contra hlt
    have hx1 : x < 1 := not_le.mp hlt
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hc := (orderTop_qReal_of_neg hx hx0).2.1
      have h0 : (leftQIntLaurent ∞).coeff ⌊x⌋ = 0 := by
        rw [leftQIntLaurent_infty_eq]
        exact (HahnSeries.le_orderTop_iff_forall.mp (orderTop_coe_powerSeries_nonneg _)) ⌊x⌋
          (WithTop.coe_lt_coe.mpr (Int.floor_lt.mpr (by simpa using hx0)))
      rw [heq, h0] at hc; norm_num at hc
    · exact hx ⟨0, by norm_num⟩
    · have hc0 := (orderTop_qReal_of_mem_Ioo hx hx0 hx1).1 0
        (Int.floor_pos.mpr (le_of_lt (one_lt_one_div hx0 hx1)))
      have hinf0 := coeff_nat_leftQIntLaurent_infty 0
      rw [heq, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hinf0] at hc0; norm_num at hc0
  have ha0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (by linarith)
  have hfl := (orderTop_qReal_of_one_le hx hx_ge1).2.2.1
  have hinf := coeff_nat_leftQIntLaurent_infty ⌊x⌋.toNat
  rw [Int.toNat_of_nonneg ha0] at hinf
  rw [heq, hinf] at hfl
  norm_num at hfl

private lemma qReal_ne_qRat_aux :
    ∀ (n : ℕ) (r : ℚ), (r - (⌊r⌋ : ℚ)).den = n →
      ∀ {x : ℝ}, Irrational x →
        qReal x ≠ rightQIntLaurent r ∧ qReal x ≠ leftQIntLaurent (r : OnePoint ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro r hden x hx
  set a₀ : ℤ := ⌊r⌋
  set f : ℚ := r - (a₀ : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le r)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
  by_cases hf : f = 0
  · have hr_int : r = (a₀ : ℚ) := by linarith [show f = r - (a₀ : ℚ) from rfl]
    refine ⟨?_, ?_⟩
    · intro h
      have hsub := congrArg (fun g : LaurentSeries ℤ ↦
        HahnSeries.single (-a₀) 1 * g + LaurentPolynomial.toLaurentSeries (qIntLaurent (-a₀))) h
      have hL : HahnSeries.single (-a₀) 1 * qReal x +
          LaurentPolynomial.toLaurentSeries (qIntLaurent (-a₀)) =
          qReal (((-a₀ : ℤ) : ℝ) + x) :=
        (qReal_int_add (-a₀) x).symm
      have hR : HahnSeries.single (-a₀) 1 * rightQIntLaurent r +
          LaurentPolynomial.toLaurentSeries (qIntLaurent (-a₀)) = 0 := by
        rw [hr_int, ← rightQIntLaurent_int_add, ← Int.cast_add, neg_add_cancel, Int.cast_zero,
          rightQIntLaurent_zero]
      rw [hL, hR] at hsub
      exact qReal_ne_zero (hx.intCast_add (-a₀)) hsub
    · intro h
      have hshift : qReal (((1 - a₀ : ℤ) : ℝ) + x) = HahnSeries.single (1 : ℤ) 1 := by
        apply intLaurentToRat_injective
        have hq := qReal_int_add (1 - a₀) x
        rw [h] at hq
        rw [hq, map_add, map_mul, intLaurentToRat_single, Int.cast_one,
          intLaurentToRat_leftQIntLaurent, intLaurentToRat_toLaurentSeries,
          intLaurentToRat_single, Int.cast_one]
        have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ (1 - a₀)) •
            (r : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
          rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, hr_int]
          congr 1; push_cast; ring
        have hsm := psl2qPerm_leftQRat ((ModularGroup.T : PSL(2, ℤ)) ^ (1 - a₀)) (r : OnePoint ℚ)
        rw [hT, ← coe_leftQRatVal, ← coe_leftQRatVal, psl2qPerm_apply, map_zpow,
          ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT,
          pglRq_zpow_smul_coe, OnePoint.coe_eq_coe] at hsm
        rw [ratFunc_single_mul_add, ← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent,
          hsm, ← show (((1 : ℤ) : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) by simp,
          leftQRatVal_intCast_eq_toRatFunc, qFlatInt_one, val_qUnit, toRatFunc_qElem,
          RatFunc.coe_X]
      have hy_irr : Irrational (((1 - a₀ : ℤ) : ℝ) + x) := hx.intCast_add (1 - a₀)
      have hj := pgl2qLaurentPerm_pglJ_qReal hy_irr
      rw [hshift, intLaurentToRat_single, Int.cast_one, pgl2qLaurentPerm_smul, pgl2qHom_pglJ,
        pglJq_def, pglLambdaToLaurentRat_mk, OnePoint.pglMk_smul,
        OnePoint.smul_some_eq_ite] at hj
      have hX_ne : (RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X + 1 ≠ 0 := by
        rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_pow,
          ← map_sub, ← map_add]
        exact RatFunc.algebraMap_ne_zero fun hp ↦ by
          have := congrArg (Polynomial.eval (0 : ℚ)) hp
          norm_num at this
      have hX1 : (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) =
          ((RatFunc.X : RatFunc ℚ) : LaurentSeries ℚ) := by simp
      have hden_ne : (toRatFunc (matJq 1 0) : LaurentSeries ℚ) *
          (HahnSeries.single (1 : ℤ) (1 : ℚ)) + (toRatFunc (matJq 1 1) : LaurentSeries ℚ) ≠ 0 := by
        have h1 : (toRatFunc (matJq 1 0) : LaurentSeries ℚ) *
            (HahnSeries.single (1 : ℤ) (1 : ℚ)) + (toRatFunc (matJq 1 1) : LaurentSeries ℚ) =
            ((RatFunc.X ^ 2 - RatFunc.X + 1 : RatFunc ℚ) : LaurentSeries ℚ) := by
          rw [hX1]
          simp only [matJq_apply, toRatFunc_qElem, map_sub, map_one, map_pow, map_add]
          ring
        rw [h1]
        exact fun hz ↦ hX_ne <| (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective <| by
          simpa [map_zero] using hz
      simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply] at hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden_ne, OnePoint.coe_eq_coe] at hj
      have hj_one : ((toRatFunc (matJq 0 0) : LaurentSeries ℚ) * HahnSeries.single (1 : ℤ) 1 +
          (toRatFunc (matJq 0 1) : LaurentSeries ℚ)) /
          ((toRatFunc (matJq 1 0) : LaurentSeries ℚ) * HahnSeries.single (1 : ℤ) 1 +
            (toRatFunc (matJq 1 1) : LaurentSeries ℚ)) = 1 := by
        rw [div_eq_one_iff_eq hden_ne, hX1]
        simp only [matJq_apply, map_sub, toRatFunc_qElem, map_one]
        ring
      rw [hj_one] at hj
      have hz_one : qReal ((((1 - a₀ : ℤ) : ℝ) + x)⁻¹) = 1 :=
        intLaurentToRat_injective (by rw [← hj, map_one])
      have hw := qReal_int_add (-1) ((((1 - a₀ : ℤ) : ℝ) + x)⁻¹)
      rw [hz_one, mul_one] at hw
      have hw0 : HahnSeries.single (-1 : ℤ) (1 : ℤ) +
          LaurentPolynomial.toLaurentSeries (qIntLaurent (-1)) = 0 := by
        have hq : qIntLaurent (-1) = -LaurentPolynomial.T (-1) := by
          simp [qIntLaurent_def, qIntZ_neg, qIntZ_one]
        rw [hq, map_neg, LaurentPolynomial.toLaurentSeries_T, add_neg_cancel]
      rw [hw0] at hw
      exact qReal_ne_zero (hy_irr.inv.intCast_add (-1)) hw
  · have hf_pos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hf)
    have hf_num_pos : 0 < f.num := Rat.num_pos.mpr hf_pos
    have hf_lt_den : f.num < (f.den : ℤ) := by
      have h1 : (f.num : ℚ) / (f.den : ℚ) < 1 := by simpa [Rat.num_div_den] using hf1
      have hdp : (0 : ℚ) < (f.den : ℚ) := Nat.cast_pos.mpr f.pos
      rw [div_lt_one hdp] at h1
      exact_mod_cast h1
    have hf_den_lt : f⁻¹.den < n := by
      have h1 : ((f⁻¹.num : ℚ) / (f⁻¹.den : ℚ)) * ((f.num : ℚ) / (f.den : ℚ)) = 1 := by
        rw [Rat.num_div_den, Rat.num_div_den, inv_mul_cancel₀ hf_pos.ne']
      have d1 : (f⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f⁻¹.den_nz
      have d2 : (f.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.den_nz
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero d1 d2)] at h1
      have hmul_z : f⁻¹.num * f.num = (f⁻¹.den : ℤ) * (f.den : ℤ) := by exact_mod_cast h1
      have hd : (f⁻¹.den : ℤ) ∣ f⁻¹.num * f.num := ⟨f.den, by linarith⟩
      have hdvd_n : f⁻¹.den ∣ f⁻¹.num.natAbs * f.num.natAbs := by
        have hd' := Int.natAbs_dvd_natAbs.mpr hd
        rw [Int.natAbs_natCast, Int.natAbs_mul] at hd'
        exact hd'
      have hle : f⁻¹.den ≤ f.num.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hf_num_pos.ne')
          (f⁻¹.reduced.symm.dvd_of_dvd_mul_left hdvd_n)
      omega
    have hfr_den : ((f⁻¹ - (⌊f⁻¹⌋ : ℚ)) : ℚ).den = f⁻¹.den := by simp
    have hih := ih f⁻¹.den hf_den_lt f⁻¹ hfr_den ((hx.sub_intCast a₀).inv)
    have hr_eq : r = (a₀ : ℚ) + f := by simp [f]
    have hx_shift : qReal (x - (a₀ : ℝ)) =
        HahnSeries.single (-a₀) 1 * qReal x +
          LaurentPolynomial.toLaurentSeries (qIntLaurent (-a₀)) := by
      have hsub_eq : x - (a₀ : ℝ) = ((-a₀ : ℤ) : ℝ) + x := by push_cast; ring
      rw [hsub_eq, qReal_int_add (-a₀) x]
    have hdet_pglJ : ModularGroup.pglDet ModularGroup.pglJ = -1 := by
      rw [ModularGroup.pglJ_def, map_mul, ModularGroup.pglDet_pglN, ModularGroup.pglS_def,
        ModularGroup.pglDet_toPGL, mul_one]
    constructor
    · intro h
      have hxf : qReal (x - (a₀ : ℝ)) = rightQIntLaurent f := by
        apply intLaurentToRat_injective
        rw [hx_shift, h, map_add, map_mul, intLaurentToRat_single, Int.cast_one,
          intLaurentToRat_rightQIntLaurent, intLaurentToRat_toLaurentSeries, ratFunc_single_mul_add,
          ← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent,
          intLaurentToRat_rightQIntLaurent]
        congr 1
        have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ (-a₀)) •
            (r : OnePoint ℚ) = (f : OnePoint ℚ) := by
          rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, hr_eq]
          congr 1; push_cast; ring
        have hsm := psl2qPerm_rightQRat ((ModularGroup.T : PSL(2, ℤ)) ^ (-a₀)) (r : OnePoint ℚ)
        rw [hT, ← coe_rightQRatVal, ← coe_rightQRatVal, psl2qPerm_apply, map_zpow,
          ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT,
          pglRq_zpow_smul_coe, OnePoint.coe_eq_coe] at hsm
        exact hsm
      have hj_x := pgl2qLaurentPerm_pglJ_qReal (hx.sub_intCast a₀)
      have hj_f := pgl2qPerm_rightQRat_of_det_eq_neg_one hdet_pglJ (f : OnePoint ℚ)
      rw [ModularGroup.pgl2zToPGL2_pglJ_smul_coe hf_pos.ne'] at hj_f
      have hj_coe := congrArg coeRatFuncOnePoint hj_f
      rw [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_rightQRat,
        coeRatFuncOnePoint_leftQRat] at hj_coe
      rw [hxf] at hj_x
      exact hih.2 (intLaurentToRat_injective (OnePoint.coe_injective (hj_x.symm.trans hj_coe)))
    · intro h
      have hxf : qReal (x - (a₀ : ℝ)) = leftQIntLaurent (f : OnePoint ℚ) := by
        apply intLaurentToRat_injective
        rw [hx_shift, h, map_add, map_mul, intLaurentToRat_single, Int.cast_one,
          intLaurentToRat_leftQIntLaurent, intLaurentToRat_toLaurentSeries, ratFunc_single_mul_add,
          ← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent,
          intLaurentToRat_leftQIntLaurent]
        congr 1
        have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ (-a₀)) •
            (r : OnePoint ℚ) = (f : OnePoint ℚ) := by
          rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, hr_eq]
          congr 1; push_cast; ring
        have hsm := psl2qPerm_leftQRat ((ModularGroup.T : PSL(2, ℤ)) ^ (-a₀)) (r : OnePoint ℚ)
        rw [hT, ← coe_leftQRatVal, ← coe_leftQRatVal, psl2qPerm_apply, map_zpow,
          ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT,
          pglRq_zpow_smul_coe, OnePoint.coe_eq_coe] at hsm
        exact hsm
      have hj_x := pgl2qLaurentPerm_pglJ_qReal (hx.sub_intCast a₀)
      have hj_f := pgl2qPerm_leftQRat_of_det_eq_neg_one hdet_pglJ (f : OnePoint ℚ)
      rw [ModularGroup.pgl2zToPGL2_pglJ_smul_coe hf_pos.ne'] at hj_f
      have hj_coe := congrArg coeRatFuncOnePoint hj_f
      rw [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_leftQRat,
        coeRatFuncOnePoint_rightQRat] at hj_coe
      rw [hxf] at hj_x
      exact hih.1 (intLaurentToRat_injective (OnePoint.coe_injective (hj_x.symm.trans hj_coe)))

theorem qReal_ne_qRat (r : ℚ) {x : ℝ} (hx : Irrational x) :
    qReal x ≠ rightQIntLaurent r ∧ qReal x ≠ leftQIntLaurent (r : OnePoint ℚ) :=
  qReal_ne_qRat_aux _ r rfl hx

theorem qReal_pgl_denom_ne_zero {M : PGL(2, ℤ)} {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M) {x : ℝ} (hx : Irrational x) :
    (toRatFunc (G 1 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
      (toRatFunc (G 1 1) : LaurentSeries ℚ) ≠ 0 := by
  intro h0
  have hsm_inf : pgl2qLaurentPerm M
      ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) = ∞ := by
    rw [pgl2qLaurentPerm_smul, ← hG, pglLambdaToLaurentRat_mk, OnePoint.pglMk_smul,
      OnePoint.smul_some_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h
  have hinv : ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      pgl2qLaurentPerm M⁻¹ ∞ := by
    rw [← hsm_inf, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  have hp_inv : pgl2qPerm M⁻¹ (rightQRat ∞) =
      if ModularGroup.pglDet M⁻¹ = -1 then
        leftQRat (ModularGroup.pgl2zToPGL2 ℚ M⁻¹ • (∞ : OnePoint ℚ))
      else
        rightQRat (ModularGroup.pgl2zToPGL2 ℚ M⁻¹ • (∞ : OnePoint ℚ)) := by
    rcases Int.units_eq_one_or (ModularGroup.pglDet M⁻¹) with hd | hd
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hd.symm.trans h) (by decide)]
      exact pgl2qPerm_rightQRat_of_det_eq_one hd ∞
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      exact pgl2qPerm_rightQRat_of_det_eq_neg_one hd ∞
  have hcoe := congrArg coeRatFuncOnePoint hp_inv
  rw [coeRatFuncOnePoint_pgl2qPerm, rightQRat_infty, coeRatFuncOnePoint_infty, ← hinv] at hcoe
  cases hz : ModularGroup.pgl2zToPGL2 ℚ M⁻¹ • (∞ : OnePoint ℚ) with
  | infty =>
    rw [hz] at hcoe
    split_ifs at hcoe
    · rw [coeRatFuncOnePoint_leftQRat, OnePoint.coe_eq_coe] at hcoe
      exact qReal_ne_inftyFlat hx (intLaurentToRat_injective hcoe)
    · rw [rightQRat_infty, coeRatFuncOnePoint_infty] at hcoe
      exact OnePoint.coe_ne_infty _ hcoe
  | coe r =>
    rw [hz] at hcoe
    split_ifs at hcoe
    · rw [coeRatFuncOnePoint_leftQRat, OnePoint.coe_eq_coe] at hcoe
      exact (qReal_ne_qRat r hx).2 (intLaurentToRat_injective hcoe)
    · rw [coeRatFuncOnePoint_rightQRat, OnePoint.coe_eq_coe] at hcoe
      exact (qReal_ne_qRat r hx).1 (intLaurentToRat_injective hcoe)

/-- **Corollary (`M_q \cdot [x]_q = [M \cdot x]_q`, Theorem `\ref{sharp_and_flat}` irrational
part)**: for every `M : PGL(2, ℤ)` and every irrational `x : ℝ`, the quantized Möbius action on
`OnePoint (LaurentSeries ℚ)` matches the classical action `[M • x]_q`. -/
theorem pgl2qLaurentPerm_qReal (M : PGL(2, ℤ)) {x : ℝ} (hx : Irrational x) :
    ∃ y : ℝ, Irrational y ∧
      ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = (y : OnePoint ℝ) ∧
      pgl2qLaurentPerm M
          ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
        ((intLaurentToRat (qReal y) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) := by
  induction hp : pgl2qHom M using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  exact pgl2qLaurentPerm_qReal_of_den_ne_zero hp.symm hx (qReal_pgl_denom_ne_zero hp.symm hx)

/-- Rational-function Möbius formula for `M_q \cdot [x]_q = [M \cdot x]_q` in
`LaurentSeries ℚ`. -/
theorem qReal_pgl_mobius_rat {M : PGL(2, ℤ)} {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M) {x y : ℝ} (hx : Irrational x)
    (hy : ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = (y : OnePoint ℝ)) :
    ((toRatFunc (G 0 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
        (toRatFunc (G 0 1) : LaurentSeries ℚ)) /
      ((toRatFunc (G 1 0) : LaurentSeries ℚ) * intLaurentToRat (qReal x) +
        (toRatFunc (G 1 1) : LaurentSeries ℚ)) =
      intLaurentToRat (qReal y) := by
  obtain ⟨y', _, hy', hperm⟩ := pgl2qLaurentPerm_qReal M hx
  have hy_eq : y = y' := OnePoint.coe_eq_coe.mp (hy.symm.trans hy')
  subst hy_eq
  have hden := qReal_pgl_denom_ne_zero hG hx
  rw [pgl2qLaurentPerm_smul, ← hG, pglLambdaToLaurentRat_mk, OnePoint.pglMk_smul,
    OnePoint.smul_some_eq_ite] at hperm
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply] at hperm
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hden, OnePoint.coe_eq_coe] at hperm

/-- Cleared-denominator `LaurentSeries ℤ` identity for `M_q \cdot [x]_q = [M \cdot x]_q`. -/
theorem qReal_pgl_mul_eq {M : PGL(2, ℤ)} {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M) {x y : ℝ} (hx : Irrational x)
    (hy : ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = (y : OnePoint ℝ)) :
    (lambdaToLaurentZ (G 1 0) * qReal x + lambdaToLaurentZ (G 1 1)) * qReal y =
      lambdaToLaurentZ (G 0 0) * qReal x + lambdaToLaurentZ (G 0 1) := by
  apply intLaurentToRat_injective
  have hden := qReal_pgl_denom_ne_zero hG hx
  have hmob := qReal_pgl_mobius_rat hG hx hy
  simp only [map_add, map_mul, intLaurentToRat_lambdaToLaurentZ]
  rw [mul_comm _ (intLaurentToRat (qReal y)), ← eq_div_iff hden, hmob]

theorem sharp_and_flat_irrational_of_det_eq_neg_one {M : PGL(2, ℤ)}
    (_hM : ModularGroup.pglDet M = -1) {x : ℝ} (hx : Irrational x) :
    ∃ y : ℝ, Irrational y ∧
      ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = (y : OnePoint ℝ) ∧
      pgl2qLaurentPerm M
          ((intLaurentToRat (qReal x) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
        ((intLaurentToRat (qReal y) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) :=
  pgl2qLaurentPerm_qReal M hx

/-- **Example (lines 1165–1178)**: for every irrational `x : ℝ`,
`[-x]_q = (-[x]_q + 1 - q⁻¹) / ((q - 1)[x]_q + 1)`. -/
theorem qReal_neg {x : ℝ} (hx : Irrational x) :
    intLaurentToRat (qReal (-x)) =
      (-intLaurentToRat (qReal x) + 1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) /
        ((HahnSeries.single (1 : ℤ) (1 : ℚ) - 1) * intLaurentToRat (qReal x) + 1) ∧
      ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1) * qReal (-x) =
        -qReal x + 1 - HahnSeries.single (-1 : ℤ) (1 : ℤ) := by
  have hG : Matrix.ProjGenLinGroup.mk matNq = pgl2qHom ModularGroup.pglN := by
    rw [pgl2qHom_pglN, pglNq_def]
  have hN : ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglN • (x : OnePoint ℝ) =
      ((-x : ℝ) : OnePoint ℝ) := by
    rw [← ModularGroup.mk_reflNegGL, ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul,
      OnePoint.smul_some_eq_ite]
    simp
  have hmob := qReal_pgl_mobius_rat hG hx hN
  have hmul := qReal_pgl_mul_eq hG hx hN
  have hmat00 : lambdaToLaurentZ (matNq 0 0) = -1 := by simp [matNq_apply]
  have hmat01 : lambdaToLaurentZ (matNq 0 1) = 1 - HahnSeries.single (-1 : ℤ) 1 := by
    rw [matNq_apply, map_sub, map_one, val_qUnit_inv, lambdaToLaurentZ_laurentToLambda,
      LaurentPolynomial.toLaurentSeries_T]
  have hmat10 : lambdaToLaurentZ (matNq 1 0) = HahnSeries.single 1 1 - 1 := by
    simp [matNq_apply]
  have hmat11 : lambdaToLaurentZ (matNq 1 1) = 1 := by simp [matNq_apply]
  rw [hmat00, hmat01, hmat10, hmat11] at hmul
  have hmul' : ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1) * qReal (-x) =
      -qReal x + 1 - HahnSeries.single (-1 : ℤ) (1 : ℤ) := by
    linear_combination hmul
  refine ⟨?_, hmul'⟩
  have hq01 : (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
      (toRatFunc ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) =
      HahnSeries.single (-1 : ℤ) (1 : ℚ) := by
    rw [← intLaurentToRat_lambdaToLaurentZ, val_qUnit_inv, lambdaToLaurentZ_laurentToLambda,
      LaurentPolynomial.toLaurentSeries_T, intLaurentToRat_single, Int.cast_one]
  simp only [matNq_apply, map_neg, map_one, map_sub, toRatFunc_qElem, RatFunc.coe_X] at hmob
  rw [hq01] at hmob
  rw [← hmob]
  ring

/-- **Example (lines 1165–1178)**: for every irrational `x : ℝ`,
`[1/x]_q = ((q - 1)[x]_q + 1) / (q [x]_q + 1 - q)`. -/
theorem qReal_inv {x : ℝ} (hx : Irrational x) :
    intLaurentToRat (qReal (x⁻¹)) =
      ((HahnSeries.single (1 : ℤ) (1 : ℚ) - 1) * intLaurentToRat (qReal x) + 1) /
        (HahnSeries.single (1 : ℤ) (1 : ℚ) * intLaurentToRat (qReal x) +
          (1 - HahnSeries.single (1 : ℤ) (1 : ℚ))) ∧
      (HahnSeries.single (1 : ℤ) (1 : ℤ) * qReal x +
          (1 - HahnSeries.single (1 : ℤ) (1 : ℤ))) * qReal (x⁻¹) =
        (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1 := by
  have hG : Matrix.ProjGenLinGroup.mk matJq = pgl2qHom ModularGroup.pglJ := by
    rw [pgl2qHom_pglJ, pglJq_def]
  have hJ : ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglJ • (x : OnePoint ℝ) =
      ((x⁻¹ : ℝ) : OnePoint ℝ) := by
    rw [ModularGroup.pglJ_def, ModularGroup.pglS_def, ModularGroup.pglN_def,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ModularGroup.pgl2zToPGL2_mk,
      OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp [hx.ne_zero, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two, div_eq_inv_mul]
  have hmob := qReal_pgl_mobius_rat hG hx hJ
  have hmul := qReal_pgl_mul_eq hG hx hJ
  simp only [matJq_apply, map_sub, lambdaToLaurentZ_qElem, map_one, toRatFunc_qElem,
    RatFunc.coe_X] at hmul hmob
  exact ⟨hmob.symm, hmul⟩

end Papers.arxiv_2503_02122
