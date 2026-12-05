module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.Nonconvexity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greenhouse Gas Emissions and Lot-Size Monotonicity (`arXiv:2509.19639v2`)

Formalization of Section 5.1 and Proposition 5.1 (*Lot Size–Emission Monotonicity*, lines 578–648)
of Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
(`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`):
- Production, remanufacturing, and transportation GHG emissions (`prodGHG`, `remanGHG`,
  `transportGHG`) and total annual GHG cost `ghgCost`.
- Exact chain-rule derivative `hasDerivAt_prodGHG_qp` and strict lot-size–emission antitonicity
  `strictAntiOn_prodGHG_qp` (and `strictAntiOn_remanGHG_qr`) under the sharp slope condition
  `b_p ≤ 2 a_p D_p`, together with the strict demand-rate floor `ghgCost_gt_floor`.
- Sharpness converse `strictMonoOn_prodGHG_of_bp_gt` and `exists_feasible_prodGHG_lt_of_bp_gt`:
  whenever `2 a_p D_p < b_p`, `prodGHG` is strictly **increasing** in `Q_p` above an explicit
  threshold (and along arbitrarily large integer points of `par.feasibleSet`).

## Main declarations

- `Papers.arxiv_2509_19639.prodGHG`, `Papers.arxiv_2509_19639.remanGHG`,
  `Papers.arxiv_2509_19639.transportGHG`, `Papers.arxiv_2509_19639.ghgCost`,
  `Papers.arxiv_2509_19639.prodGHG_setQuality`,
  `Papers.arxiv_2509_19639.remanGHG_setQuality`,
  `Papers.arxiv_2509_19639.ghgCost_setQuality`,
  `Papers.arxiv_2509_19639.continuous_ghgCost_setQuality`.
- `Papers.arxiv_2509_19639.hasDerivAt_prodGHG_qp`,
  `Papers.arxiv_2509_19639.prodGHG_qp_deriv_neg`,
  `Papers.arxiv_2509_19639.strictAntiOn_prodGHG_qp`,
  `Papers.arxiv_2509_19639.strictAntiOn_remanRate_qr`,
  `Papers.arxiv_2509_19639.strictAntiOn_remanGHG_qr`,
  `Papers.arxiv_2509_19639.ghgCost_gt_floor`.
- `Papers.arxiv_2509_19639.prodGHGMonoThreshold`,
  `Papers.arxiv_2509_19639.strictMonoOn_prodGHG_of_bp_gt`,
  `Papers.arxiv_2509_19639.exists_feasible_prodGHG_lt_of_bp_gt`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 5.1 (lines 578–602): `prodGHG`, `remanGHG`, `transportGHG`, `ghgCost`.
  - Section 5.1, Proposition 5.1 (lines 606–648): `hasDerivAt_prodGHG_qp`,
    `prodGHG_qp_deriv_neg`, `strictAntiOn_prodGHG_qp`, `strictAntiOn_remanGHG_qr`,
    `ghgCost_gt_floor`, `strictMonoOn_prodGHG_of_bp_gt`.

## Formalization Notes

See `README.md#formalization-notes` and `ParetoCounterexamples.lean`: eventual decrease of
`G_p(Q_p, n)` in `Q_p` holds if and only if `b_p ≤ 2 a_p D_p` (`strictAntiOn_prodGHG_qp` vs.
`strictMonoOn_prodGHG_of_bp_gt`).
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### GHG Emissions Model -/

/-- Production GHG emissions `G_p(Q_p, n) = a_p P^2 - b_p P + c_p` in terms of the endogenous
production rate `P = par.prodRate x`. -/
noncomputable def prodGHG (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) : ℝ :=
  env.ap * (par.prodRate x) ^ 2 - env.bp * par.prodRate x + env.cp

/-- Definitional equality for `prodGHG`. -/
theorem prodGHG_def (par : InventoryRates) (env : EnvironmentalRates) :
    prodGHG par env = fun x ↦ env.ap * (par.prodRate x) ^ 2 - env.bp * par.prodRate x + env.cp :=
  by rfl

@[simp, grind =]
theorem prodGHG_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    prodGHG par env x = env.ap * (par.prodRate x) ^ 2 - env.bp * par.prodRate x + env.cp := by rfl

/-- Remanufacturing GHG emissions `G_r(Q_r, m) = a_r λ^2 - b_r λ + c_r` in terms of the
endogenous remanufacturing rate `λ = par.remanRate x`. -/
noncomputable def remanGHG (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) : ℝ :=
  env.ar * (par.remanRate x) ^ 2 - env.br * par.remanRate x + env.cr

/-- Definitional equality for `remanGHG`. -/
theorem remanGHG_def (par : InventoryRates) (env : EnvironmentalRates) :
    remanGHG par env =
      fun x ↦ env.ar * (par.remanRate x) ^ 2 - env.br * par.remanRate x + env.cr := by rfl

@[simp, grind =]
theorem remanGHG_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    remanGHG par env x =
      env.ar * (par.remanRate x) ^ 2 - env.br * par.remanRate x + env.cr := by rfl

/-- Annual transportation-related GHG emissions `G_t = ((D_p + D_r) / t_c) * g_t * e_t`. -/
noncomputable def transportGHG (par : InventoryRates) (env : EnvironmentalRates) : ℝ :=
  ((par.Dp + par.Dr) / env.tc) * env.gt * env.et

/-- Definitional equality for `transportGHG`. -/
theorem transportGHG_def (par : InventoryRates) (env : EnvironmentalRates) :
    transportGHG par env = ((par.Dp + par.Dr) / env.tc) * env.gt * env.et := by rfl

@[simp, grind =]
theorem transportGHG_eq (par : InventoryRates) (env : EnvironmentalRates) :
    transportGHG par env = ((par.Dp + par.Dr) / env.tc) * env.gt * env.et := by rfl

/-- Total annual GHG emissions cost `G(Q_p, Q_r, m, n) = (G_p + G_r + G_t) * C_{GHG}`. -/
noncomputable def ghgCost (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) : ℝ :=
  (prodGHG par env x + remanGHG par env x + transportGHG par env) * env.cGHG

/-- Definitional equality for `ghgCost`. -/
theorem ghgCost_def (par : InventoryRates) (env : EnvironmentalRates) :
    ghgCost par env =
      fun x ↦ (prodGHG par env x + remanGHG par env x + transportGHG par env) * env.cGHG := by rfl

@[simp, grind =]
theorem ghgCost_apply (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ) :
    ghgCost par env x =
      (prodGHG par env x + remanGHG par env x + transportGHG par env) * env.cGHG := by rfl

/-- Invariance of `prodGHG` under changing coordinate `4` via `setQuality`. -/
theorem prodGHG_setQuality (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ)
    (s : ℝ) : prodGHG par env (setQuality x s) = prodGHG par env x := by
  simp only [prodGHG_apply, InventoryRates.prodRate_setQuality]

/-- Invariance of `remanGHG` under changing coordinate `4` via `setQuality`. -/
theorem remanGHG_setQuality (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ)
    (s : ℝ) : remanGHG par env (setQuality x s) = remanGHG par env x := by
  simp only [remanGHG_apply, InventoryRates.remanRate_setQuality]

/-- Invariance of `ghgCost` under changing coordinate `4` via `setQuality`. -/
theorem ghgCost_setQuality (par : InventoryRates) (env : EnvironmentalRates) (x : Fin 5 → ℝ)
    (s : ℝ) : ghgCost par env (setQuality x s) = ghgCost par env x := by
  simp only [ghgCost_apply, prodGHG_setQuality, remanGHG_setQuality]

/-- Continuity of `s ↦ ghgCost par env (setQuality x s)` for any fixed `x`. -/
theorem continuous_ghgCost_setQuality (par : InventoryRates) (env : EnvironmentalRates)
    (x : Fin 5 → ℝ) : Continuous fun s ↦ ghgCost par env (setQuality x s) := by
  simp only [ghgCost_setQuality]
  exact continuous_const

/-! ### Proposition 5.1: Chain-Rule Derivative and Lot-Size–Emission Monotonicity -/

/-- Exact chain-rule derivative of `Qp ↦ prodGHG par env ![Qp, Qr, m, n, s]` with respect to
`Qp`. -/
theorem hasDerivAt_prodGHG_qp (par : InventoryRates) (env : EnvironmentalRates) {Qp Qr m n s : ℝ}
    (hhp : par.hp ≠ 0) (hn : n ≠ 0) (hQp : Qp ≠ 0)
    (hden : 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) ≠ 0) :
    HasDerivAt (fun q ↦ prodGHG par env ![q, Qr, m, n, s])
      ((2 * env.ap * prodRateFun par.Dp par.Sp par.hp n Qp - env.bp) *
        (-(2 * (2 * par.Sp * par.Dp / par.hp) * par.Dp) /
          (n ^ 2 * Qp ^ 3 * (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) ^ 2))) Qp := by
  have hP := hasDerivAt_prodRateFun hhp hn hQp hden
  have hsq : HasDerivAt (fun q ↦ (prodRateFun par.Dp par.Sp par.hp n q) ^ 2)
      (2 * (prodRateFun par.Dp par.Sp par.hp n Qp) ^ (2 - 1) *
        (-(2 * (2 * par.Sp * par.Dp / par.hp) * par.Dp) /
          (n ^ 2 * Qp ^ 3 * (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) ^ 2))) Qp :=
    hP.fun_pow 2
  have hlin : HasDerivAt (fun q ↦ env.bp * prodRateFun par.Dp par.Sp par.hp n q)
      (env.bp * (-(2 * (2 * par.Sp * par.Dp / par.hp) * par.Dp) /
        (n ^ 2 * Qp ^ 3 * (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) ^ 2))) Qp :=
    hP.const_mul env.bp
  have hquad : HasDerivAt
      (fun q ↦ env.ap * (prodRateFun par.Dp par.Sp par.hp n q) ^ 2 -
        env.bp * prodRateFun par.Dp par.Sp par.hp n q + env.cp)
      (env.ap * (2 * (prodRateFun par.Dp par.Sp par.hp n Qp) ^ (2 - 1) *
        (-(2 * (2 * par.Sp * par.Dp / par.hp) * par.Dp) /
          (n ^ 2 * Qp ^ 3 * (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) ^ 2))) -
        env.bp * (-(2 * (2 * par.Sp * par.Dp / par.hp) * par.Dp) /
          (n ^ 2 * Qp ^ 3 * (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) ^ 2))) Qp :=
    ((hsq.const_mul env.ap).fun_sub hlin).add_const env.cp
  have heq : (fun q ↦ prodGHG par env ![q, Qr, m, n, s]) =
      fun q ↦ env.ap * (prodRateFun par.Dp par.Sp par.hp n q) ^ 2 -
        env.bp * prodRateFun par.Dp par.Sp par.hp n q + env.cp := by
    funext q; rw [prodGHG_apply, prodRate_update_zero]
  rw [heq]
  convert hquad using 1
  have hpow : (2 - 1 : ℕ) = 1 := rfl
  rw [hpow]; ring

/-- Strict negativity of `∂G_p / ∂Q_p` when `0 < 2 * a_p * P - b_p`. -/
theorem prodGHG_qp_deriv_neg (par : InventoryRates) (env : EnvironmentalRates) {Qp n : ℝ}
    (hDp : 0 < par.Dp) (hSp : 0 < par.Sp) (hhp : 0 < par.hp) (hn : 0 < n) (hQp : 0 < Qp)
    (hden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2))
    (hslope : 0 < 2 * env.ap * prodRateFun par.Dp par.Sp par.hp n Qp - env.bp) :
    (2 * env.ap * prodRateFun par.Dp par.Sp par.hp n Qp - env.bp) *
      (-(2 * (2 * par.Sp * par.Dp / par.hp) * par.Dp) /
        (n ^ 2 * Qp ^ 3 * (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) ^ 2)) < 0 :=
  mul_neg_of_pos_of_neg hslope (prodRateFun_deriv_neg hDp hSp hhp hn hQp hden)

private lemma prodRateFun_gt_demand {D S h k Q : ℝ} (hD : 0 < D) (hS : 0 < S) (hh : 0 < h)
    (hk : 0 < k) (hQ : 0 < Q) (hden : 0 < 1 - 2 * S * D / (h * (k * Q) ^ 2)) :
    D < prodRateFun D S h k Q := by
  rw [prodRateFun_apply, lt_div_iff₀ hden]
  have hterm : 0 < 2 * S * D / (h * (k * Q) ^ 2) := by positivity
  nlinarith

private lemma strictAntiOn_quad_prodRateFun {a b c D S h k : ℝ}
    (hD : 0 < D) (hS : 0 < S) (hh : 0 < h) (hk : 0 < k)
    (ha : 0 < a) (hb : b ≤ 2 * a * D) :
    StrictAntiOn (fun Q ↦ a * (prodRateFun D S h k Q) ^ 2 - b * prodRateFun D S h k Q + c)
      {Q : ℝ | 0 < Q ∧ 0 < 1 - 2 * S * D / (h * (k * Q) ^ 2)} := by
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  dsimp only
  have hP_anti : prodRateFun D S h k Q₂ < prodRateFun D S h k Q₁ :=
    strictAntiOn_prodRateFun hD hS hh hk hQ₁ hQ₂ hlt
  have hP₁ : D < prodRateFun D S h k Q₁ := prodRateFun_gt_demand hD hS hh hk hQ₁.1 hQ₁.2
  have hP₂ : D < prodRateFun D S h k Q₂ := prodRateFun_gt_demand hD hS hh hk hQ₂.1 hQ₂.2
  have hdiff :
      (a * (prodRateFun D S h k Q₁) ^ 2 - b * prodRateFun D S h k Q₁ + c) -
        (a * (prodRateFun D S h k Q₂) ^ 2 - b * prodRateFun D S h k Q₂ + c) =
      (prodRateFun D S h k Q₁ - prodRateFun D S h k Q₂) *
        (a * (prodRateFun D S h k Q₁ + prodRateFun D S h k Q₂) - b) := by
    ring
  have hpos1 : 0 < prodRateFun D S h k Q₁ - prodRateFun D S h k Q₂ := sub_pos.mpr hP_anti
  have hpos2 : 0 < a * (prodRateFun D S h k Q₁ + prodRateFun D S h k Q₂) - b := by nlinarith
  linarith [mul_pos hpos1 hpos2]

/-- Lot size–emission monotonicity (Proposition 5.1, production side): for fixed `(Qr, m, n, s)`
with `n > 0` and `b_p ≤ 2 a_p D_p`, `Qp ↦ prodGHG par env ![Qp, Qr, m, n, s]` is strictly
antitone on `{Qp | 0 < Qp ∧ 0 < 1 - 2 S_p D_p / (h_p (n Q_p)^2)}`. -/
theorem strictAntiOn_prodGHG_qp (par : InventoryRates) (env : EnvironmentalRates)
    (hDp : 0 < par.Dp) (hSp : 0 < par.Sp) (hhp : 0 < par.hp)
    (hap : 0 < env.ap) (hbp : env.bp ≤ 2 * env.ap * par.Dp)
    {Qr m n s : ℝ} (hn : 0 < n) :
    StrictAntiOn (fun Qp ↦ prodGHG par env ![Qp, Qr, m, n, s])
      {Qp : ℝ | 0 < Qp ∧ 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)} := by
  have heq : (fun Qp ↦ prodGHG par env ![Qp, Qr, m, n, s]) =
      fun Qp ↦ env.ap * (prodRateFun par.Dp par.Sp par.hp n Qp) ^ 2 -
        env.bp * prodRateFun par.Dp par.Sp par.hp n Qp + env.cp := by
    funext Qp; rw [prodGHG_apply, prodRate_update_zero]
  rw [heq]
  exact strictAntiOn_quad_prodRateFun hDp hSp hhp hn hap hbp

/-- Strict antitonicity of `Qr ↦ par.remanRate ![Qp, Qr, m, n, s]` on
`{Qr | 0 < Qr ∧ 0 < 1 - 2 S_r D_r / (h_r (m Q_r)^2)}`. -/
theorem strictAntiOn_remanRate_qr (par : InventoryRates)
    (hDr : 0 < par.Dr) (hSr : 0 < par.Sr) (hhr : 0 < par.hr)
    {Qp m n s : ℝ} (hm : 0 < m) :
    StrictAntiOn (fun Qr ↦ par.remanRate ![Qp, Qr, m, n, s])
      {Qr : ℝ | 0 < Qr ∧ 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (m * Qr) ^ 2)} := by
  have heq : (fun Qr ↦ par.remanRate ![Qp, Qr, m, n, s]) = prodRateFun par.Dr par.Sr par.hr m := by
    funext Qr; exact remanRate_update_one par Qp Qr m n s
  rw [heq]
  exact strictAntiOn_prodRateFun hDr hSr hhr hm

/-- Lot size–emission monotonicity (remanufacturing side): for fixed `(Qp, m, n, s)` with `m > 0`
and `b_r ≤ 2 a_r D_r`, `Qr ↦ remanGHG par env ![Qp, Qr, m, n, s]` is strictly antitone on
`{Qr | 0 < Qr ∧ 0 < 1 - 2 S_r D_r / (h_r (m Q_r)^2)}`. -/
theorem strictAntiOn_remanGHG_qr (par : InventoryRates) (env : EnvironmentalRates)
    (hDr : 0 < par.Dr) (hSr : 0 < par.Sr) (hhr : 0 < par.hr)
    (har : 0 < env.ar) (hbr : env.br ≤ 2 * env.ar * par.Dr)
    {Qp m n s : ℝ} (hm : 0 < m) :
    StrictAntiOn (fun Qr ↦ remanGHG par env ![Qp, Qr, m, n, s])
      {Qr : ℝ | 0 < Qr ∧ 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (m * Qr) ^ 2)} := by
  have heq : (fun Qr ↦ remanGHG par env ![Qp, Qr, m, n, s]) =
      fun Qr ↦ env.ar * (prodRateFun par.Dr par.Sr par.hr m Qr) ^ 2 -
        env.br * prodRateFun par.Dr par.Sr par.hr m Qr + env.cr := by
    funext Qr; rw [remanGHG_apply, remanRate_update_one]
  rw [heq]
  exact strictAntiOn_quad_prodRateFun hDr hSr hhr hm har hbr

/-- Strict demand-rate floor lower bound for GHG emissions cost over `continuousFeasibleSet`. -/
theorem ghgCost_gt_floor (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosGHG)
    (hbp : env.bp ≤ 2 * env.ap * par.Dp) (hbr : env.br ≤ 2 * env.ar * par.Dr)
    {x : Fin 5 → ℝ} (hx : x ∈ par.continuousFeasibleSet) :
    ((env.ap * par.Dp ^ 2 - env.bp * par.Dp + env.cp) +
      (env.ar * par.Dr ^ 2 - env.br * par.Dr + env.cr) + transportGHG par env) * env.cGHG <
      ghgCost par env x := by
  rw [InventoryRates.mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, hDen, _⟩
  have hP : par.Dp < par.prodRate x :=
    par.prodRate_gt_Dp hpar hCont.qp_pos hCont.n_pos hDen.prodRateDenom_pos
  have hlam : par.Dr < par.remanRate x :=
    par.remanRate_gt_Dr hpar hCont.qr_pos hCont.m_pos hDen.remanRateDenom_pos
  have hap : 0 < env.ap := henv.ap_pos
  have har : 0 < env.ar := henv.ar_pos
  have hc : 0 < env.cGHG := henv.cGHG_pos
  have hGp : env.ap * par.Dp ^ 2 - env.bp * par.Dp + env.cp < prodGHG par env x := by
    rw [prodGHG_apply]
    have hdiff :
        (env.ap * (par.prodRate x) ^ 2 - env.bp * par.prodRate x + env.cp) -
          (env.ap * par.Dp ^ 2 - env.bp * par.Dp + env.cp) =
        (par.prodRate x - par.Dp) * (env.ap * (par.prodRate x + par.Dp) - env.bp) := by
      ring
    have h1 : 0 < par.prodRate x - par.Dp := sub_pos.mpr hP
    have h2 : 0 < env.ap * (par.prodRate x + par.Dp) - env.bp := by nlinarith
    linarith [mul_pos h1 h2]
  have hGr : env.ar * par.Dr ^ 2 - env.br * par.Dr + env.cr < remanGHG par env x := by
    rw [remanGHG_apply]
    have hdiff :
        (env.ar * (par.remanRate x) ^ 2 - env.br * par.remanRate x + env.cr) -
          (env.ar * par.Dr ^ 2 - env.br * par.Dr + env.cr) =
        (par.remanRate x - par.Dr) * (env.ar * (par.remanRate x + par.Dr) - env.br) := by
      ring
    have h1 : 0 < par.remanRate x - par.Dr := sub_pos.mpr hlam
    have h2 : 0 < env.ar * (par.remanRate x + par.Dr) - env.br := by nlinarith
    linarith [mul_pos h1 h2]
  rw [ghgCost_apply]
  exact mul_lt_mul_of_pos_right (by linarith) hc

/-! ### Sharpness Converse: Strict Eventual Increase When `2 a_p D_p < b_p` -/

/-- Explicit lot-size threshold above which `P(Q_p, n) < b_p / (2 a_p)` and `prodGHG` is strictly
increasing when `2 a_p D_p < b_p`. -/
noncomputable def prodGHGMonoThreshold (par : InventoryRates) (env : EnvironmentalRates)
    (n : ℝ) : ℝ :=
  max (1 / n) (2 * par.Sp * par.Dp * env.bp / (par.hp * n * (env.bp - 2 * env.ap * par.Dp)))

/-- Definitional equality for `prodGHGMonoThreshold`. -/
theorem prodGHGMonoThreshold_def (par : InventoryRates) (env : EnvironmentalRates) (n : ℝ) :
    prodGHGMonoThreshold par env n =
      max (1 / n)
        (2 * par.Sp * par.Dp * env.bp / (par.hp * n * (env.bp - 2 * env.ap * par.Dp))) := by rfl

private lemma prodRateFun_lt_bp_div_two_ap_of_gt_threshold (par : InventoryRates)
    (env : EnvironmentalRates) (hDp : 0 < par.Dp) (hhp : 0 < par.hp)
    (hap : 0 < env.ap) (hbp : 2 * env.ap * par.Dp < env.bp) {n Qp : ℝ} (hn : 0 < n)
    (hQ : prodGHGMonoThreshold par env n < Qp) :
    0 < Qp ∧ 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) ∧
      2 * env.ap * prodRateFun par.Dp par.Sp par.hp n Qp < env.bp := by
  rw [prodGHGMonoThreshold_def] at hQ
  have h1n : 1 / n < Qp := lt_of_le_of_lt (le_max_left _ _) hQ
  have hth : 2 * par.Sp * par.Dp * env.bp / (par.hp * n * (env.bp - 2 * env.ap * par.Dp)) < Qp :=
    lt_of_le_of_lt (le_max_right _ _) hQ
  have hQ_pos : 0 < Qp := lt_trans (by positivity) h1n
  have hnQ_gt1 : 1 < n * Qp := by
    have h' := (div_lt_iff₀ hn).mp h1n
    linarith
  have hnQ_sq : n * Qp ≤ (n * Qp) ^ 2 := by nlinarith
  have hbp_pos : 0 < env.bp := lt_trans (by positivity) hbp
  have hdiff_pos : 0 < env.bp - 2 * env.ap * par.Dp := sub_pos.mpr hbp
  have hden_th : 0 < par.hp * n * (env.bp - 2 * env.ap * par.Dp) := by positivity
  have hmul1 : 2 * par.Sp * par.Dp * env.bp < par.hp * (env.bp - 2 * env.ap * par.Dp) * (n * Qp) :=
    by have h' := (div_lt_iff₀ hden_th).mp hth; linarith
  have hmul2 : 2 * par.Sp * par.Dp * env.bp <
      par.hp * (env.bp - 2 * env.ap * par.Dp) * (n * Qp) ^ 2 :=
    lt_of_lt_of_le hmul1 (mul_le_mul_of_nonneg_left hnQ_sq (by positivity))
  have hsq_pos : 0 < par.hp * (n * Qp) ^ 2 := by positivity
  have hdiv : 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) <
      (env.bp - 2 * env.ap * par.Dp) / env.bp := by
    rw [div_lt_div_iff₀ hsq_pos hbp_pos]; linarith
  have hsplit : (env.bp - 2 * env.ap * par.Dp) / env.bp = 1 - 2 * env.ap * par.Dp / env.bp := by
    field_simp [hbp_pos.ne']
  rw [hsplit] at hdiv
  have hratio_pos : 0 < 2 * env.ap * par.Dp / env.bp := by positivity
  have hden_pos : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) := by linarith
  have hden_gt : 2 * env.ap * par.Dp / env.bp <
      1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) := by linarith
  have hP_lt : 2 * env.ap * prodRateFun par.Dp par.Sp par.hp n Qp < env.bp := by
    rw [prodRateFun_apply]
    have hmul_den := (div_lt_iff₀ hbp_pos).mp hden_gt
    have heq : 2 * env.ap * (par.Dp / (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2))) =
        (2 * env.ap * par.Dp) / (1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2)) :=
      (mul_div_assoc _ _ _).symm
    rw [heq, div_lt_iff₀ hden_pos]
    linarith
  exact ⟨hQ_pos, hden_pos, hP_lt⟩

/-- Sharpness converse of Proposition 5.1: whenever `2 a_p D_p < b_p`, `Qp ↦ prodGHG` is strictly
**increasing** on `{Qp | prodGHGMonoThreshold par env n < Qp}`. -/
theorem strictMonoOn_prodGHG_of_bp_gt (par : InventoryRates) (env : EnvironmentalRates)
    (hDp : 0 < par.Dp) (hSp : 0 < par.Sp) (hhp : 0 < par.hp)
    (hap : 0 < env.ap) (hbp : 2 * env.ap * par.Dp < env.bp) {Qr m n s : ℝ} (hn : 0 < n) :
    StrictMonoOn (fun Qp ↦ prodGHG par env ![Qp, Qr, m, n, s])
      {Qp : ℝ | prodGHGMonoThreshold par env n < Qp} := by
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  dsimp only
  obtain ⟨hQ₁_pos, hden₁, hP₁_lt⟩ :=
    prodRateFun_lt_bp_div_two_ap_of_gt_threshold par env hDp hhp hap hbp hn hQ₁
  obtain ⟨hQ₂_pos, hden₂, hP₂_lt⟩ :=
    prodRateFun_lt_bp_div_two_ap_of_gt_threshold par env hDp hhp hap hbp hn hQ₂
  have hP_anti :
      prodRateFun par.Dp par.Sp par.hp n Q₂ < prodRateFun par.Dp par.Sp par.hp n Q₁ :=
    strictAntiOn_prodRateFun hDp hSp hhp hn ⟨hQ₁_pos, hden₁⟩ ⟨hQ₂_pos, hden₂⟩ hlt
  rw [prodGHG_apply, prodGHG_apply, prodRate_update_zero, prodRate_update_zero]
  set P₁ := prodRateFun par.Dp par.Sp par.hp n Q₁
  set P₂ := prodRateFun par.Dp par.Sp par.hp n Q₂
  have hdiff :
      (env.ap * P₂ ^ 2 - env.bp * P₂ + env.cp) - (env.ap * P₁ ^ 2 - env.bp * P₁ + env.cp) =
      (P₁ - P₂) * (env.bp - env.ap * (P₁ + P₂)) := by ring
  have hpos1 : 0 < P₁ - P₂ := sub_pos.mpr hP_anti
  have hpos2 : 0 < env.bp - env.ap * (P₁ + P₂) := by linarith
  linarith [mul_pos hpos1 hpos2]

/-- General feasible-integer converse of Proposition 5.1: for every `par : InventoryRates`
satisfying `PosAssumptions`, every `env : EnvironmentalRates` with `0 < env.ap` and
`2 a_p D_p < b_p`, and every threshold `Q₀`, there exist `Qr ≥ 1` and arbitrarily large feasible
integer lot sizes `Q₀ ≤ Q₁ < Q₂` along which `prodGHG` strictly increases. -/
theorem exists_feasible_prodGHG_lt_of_bp_gt (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (hap : 0 < env.ap) (hbp : 2 * env.ap * par.Dp < env.bp)
    (Q₀ : ℝ) :
    ∃ Qr Q₁ Q₂ : ℕ, Q₀ ≤ Q₁ ∧ Q₁ < Q₂ ∧
      decisionVec Q₁ Qr 1 1 0 ∈ par.feasibleSet ∧
      decisionVec Q₂ Qr 1 1 0 ∈ par.feasibleSet ∧
      prodGHG par env (decisionVec Q₁ Qr 1 1 0) <
        prodGHG par env (decisionVec Q₂ Qr 1 1 0) := by
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * par.Sr * par.Dr / par.hr))
  have hQr1 : 1 ≤ Qr := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQr_gt).le
  have hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr := lt_of_le_of_lt (le_max_right _ _) hQr_gt
  have hpq : 0 < par.p * par.q := mul_pos hpar.p_pos hpar.q_pos
  obtain ⟨Q₁, hQ₁_gt⟩ := exists_nat_gt
    (max (max Q₀ (prodGHGMonoThreshold par env 1))
      (max (1 : ℝ) ((Qr : ℝ) / (par.p * par.q))))
  let Q₂ : ℕ := Q₁ + 1
  have hQ₁_Q₀ : Q₀ ≤ Q₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ₁_gt.le
  have hQ₁_th : prodGHGMonoThreshold par env 1 < Q₁ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hQ₁_gt
  have hQ₁_1 : 1 ≤ Q₁ := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQ₁_gt).le
  have hQ₁_con : (Qr : ℝ) / (par.p * par.q) < Q₁ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQ₁_gt
  have hQr_le_pqQ₁ : (Qr : ℝ) ≤ par.p * par.q * Q₁ := ((div_lt_iff₀' hpq).mp hQ₁_con).le
  have hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * ((1 : ℝ) * Qr) ^ 2) := by
    have hQr_sq : (Qr : ℝ) ≤ ((1 : ℝ) * Qr) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ Qr by exact_mod_cast hQr1]
    have h1 : 2 * par.Sr * par.Dr < par.hr * ((1 : ℝ) * Qr) ^ 2 := by
      have h' : 2 * par.Sr * par.Dr / par.hr < ((1 : ℝ) * Qr) ^ 2 := lt_of_lt_of_le hQr_rate hQr_sq
      simpa only [mul_comm] using (div_lt_iff₀ hpar.hr_pos).mp h'
    linarith [(div_lt_one (by have := hpar.hr_pos; positivity :
      0 < par.hr * ((1 : ℝ) * Qr) ^ 2)).mpr h1]
  have hQ₂_th : prodGHGMonoThreshold par env 1 < Q₂ := by
    push_cast [Q₂]; linarith
  have hpden₁ := (prodRateFun_lt_bp_div_two_ap_of_gt_threshold par env hpar.Dp_pos
    hpar.hp_pos hap hbp one_pos hQ₁_th).2.1
  have hpden₂ := (prodRateFun_lt_bp_div_two_ap_of_gt_threshold par env hpar.Dp_pos
    hpar.hp_pos hap hbp one_pos hQ₂_th).2.1
  have hf₁ : decisionVec Q₁ Qr 1 1 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar hQ₁_1 hQr1 le_rfl le_rfl le_rfl
      zero_le_one (by simpa only [Nat.cast_one] using hpden₁)
      (by simpa only [Nat.cast_one] using hrden) ?_
    simpa only [Nat.cast_one, one_mul, mul_one, zero_mul, sub_zero, mul_zero, zero_div, add_zero]
      using hQr_le_pqQ₁
  have hf₂ : decisionVec Q₂ Qr 1 1 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar (by omega) hQr1 le_rfl le_rfl le_rfl
      zero_le_one (by simpa only [Nat.cast_one] using hpden₂)
      (by simpa only [Nat.cast_one] using hrden) ?_
    simp only [Nat.cast_one, one_mul, mul_one, zero_mul, sub_zero, mul_zero, zero_div, add_zero]
    exact hQr_le_pqQ₁.trans (mul_le_mul_of_nonneg_left (by push_cast [Q₂]; linarith) hpq.le)
  have hmono := strictMonoOn_prodGHG_of_bp_gt par env hpar.Dp_pos hpar.Sp_pos hpar.hp_pos hap hbp
    (Qr := Qr) (m := 1) (n := 1) (s := 0) one_pos hQ₁_th hQ₂_th
    (by push_cast [Q₂]; linarith : (Q₁ : ℝ) < Q₂)
  dsimp only at hmono
  have hv : ∀ Q : ℕ, (![(Q : ℝ), (Qr : ℝ), 1, 1, 0] : Fin 5 → ℝ) = decisionVec Q Qr 1 1 0 := by
    intro Q; ext i; fin_cases i <;> simp
  rw [hv Q₁, hv Q₂] at hmono
  exact ⟨Qr, Q₁, Q₂, hQ₁_Q₀, Nat.lt_succ_self Q₁, hf₁, hf₂, hmono⟩

end Papers.arxiv_2509_19639
