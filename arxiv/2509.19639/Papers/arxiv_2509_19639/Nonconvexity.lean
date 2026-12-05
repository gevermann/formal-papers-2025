module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2509_19639.Feasibility

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endogenous Rate Derivatives and Nonconvexity (`arXiv:2509.19639v2`)

Formalization of Section 4.2, Proposition 4.1 (*Nonconvexity*, lines 393–418) of Wadhawan and
Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
(`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`):
- First and second derivatives of the endogenous production rate `P(Q_p, n)` with respect to `Q_p`
  (`hasDerivAt_prodRateFun`, `hasDerivAt_deriv_prodRateFun`), exhibiting the exact `(n Q_p)^{-4}`
  and `(n Q_p)^{-6}` rational terms of `∂²P / ∂Q_p²`, together with strict antitonicity
  `strictAntiOn_prodRateFun`.
- General-parameter nonconvexity and nonconcavity of `inventoryCost` over `feasibleSet` and
  `continuousFeasibleSet` for **every** `par : InventoryRates` satisfying `PosAssumptions`:
  explicit feasible integer midpoint triples and closed convex line segments in
  `par.continuousFeasibleSet` along which `par.inventoryCost` strictly fails midpoint convexity and
  midpoint concavity.
- Concrete benchmark midpoint triples on `example1Rates`.

## Main declarations

- `Papers.arxiv_2509_19639.prodRateFun`,
  `Papers.arxiv_2509_19639.prodRate_update_zero`,
  `Papers.arxiv_2509_19639.remanRate_update_one`,
  `Papers.arxiv_2509_19639.hasDerivAt_prodRateFun`,
  `Papers.arxiv_2509_19639.prodRateFun_deriv_neg`,
  `Papers.arxiv_2509_19639.hasDerivAt_deriv_prodRateFun`,
  `Papers.arxiv_2509_19639.strictAntiOn_prodRateFun`,
  `Papers.arxiv_2509_19639.convex_rateDomain`.
- `Papers.arxiv_2509_19639.InventoryRates.exists_feasibleSet_midpoint_concavity_failure`,
  `Papers.arxiv_2509_19639.InventoryRates.not_concaveOn_inventoryCost_continuous_of_pos`,
  `Papers.arxiv_2509_19639.InventoryRates.exists_segment_not_concaveOn_inventoryCost`,
  `Papers.arxiv_2509_19639.InventoryRates.exists_feasibleSet_midpoint_convexity_failure`,
  `Papers.arxiv_2509_19639.InventoryRates.not_convexOn_inventoryCost_continuous_of_pos`,
  `Papers.arxiv_2509_19639.InventoryRates.exists_segment_not_convexOn_inventoryCost`.
- `Papers.arxiv_2509_19639.example1_convexityTriple_midpoint_eq`,
  `Papers.arxiv_2509_19639.example1_convexityTriple_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.example1_midpoint_convexity_failure`,
  `Papers.arxiv_2509_19639.example1_concavityTriple_midpoint_eq`,
  `Papers.arxiv_2509_19639.example1_concavityTriple_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.example1_midpoint_concavity_failure`,
  `Papers.arxiv_2509_19639.not_convexOn_inventoryCost_continuousFeasibleSet`,
  `Papers.arxiv_2509_19639.not_concaveOn_inventoryCost_continuousFeasibleSet`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 4.2, Proposition 4.1 (lines 393–418): `prodRateFun`, `hasDerivAt_prodRateFun`,
    `hasDerivAt_deriv_prodRateFun`, `exists_feasibleSet_midpoint_concavity_failure`,
    `not_concaveOn_inventoryCost_continuous_of_pos`, `exists_segment_not_concaveOn_inventoryCost`,
    `exists_feasibleSet_midpoint_convexity_failure`, `not_convexOn_inventoryCost_continuous_of_pos`,
    `exists_segment_not_convexOn_inventoryCost`, `example1_midpoint_convexity_failure`,
    `example1_midpoint_concavity_failure`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### One-Variable Endogenous Rate Function and First/Second Derivatives -/

/-- One-variable endogenous rate function `P(Q_p, n) = D_p / (1 - 2 S_p D_p / (h_p (n Q_p)^2))`. -/
noncomputable def prodRateFun (Dp Sp hp n Qp : ℝ) : ℝ :=
  Dp / (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2))

/-- Definitional equality for `prodRateFun`. -/
theorem prodRateFun_def (Dp Sp hp n : ℝ) :
    prodRateFun Dp Sp hp n = fun Qp ↦ Dp / (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) := by rfl

@[simp, grind =]
theorem prodRateFun_apply (Dp Sp hp n Qp : ℝ) :
    prodRateFun Dp Sp hp n Qp = Dp / (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) := by rfl

/-- Bridge expressing `par.prodRate ![Qp, Qr, m, n, s]` as
`prodRateFun par.Dp par.Sp par.hp n Qp`. -/
theorem prodRate_update_zero (par : InventoryRates) (Qp Qr m n s : ℝ) :
    par.prodRate ![Qp, Qr, m, n, s] = prodRateFun par.Dp par.Sp par.hp n Qp := by
  rw [InventoryRates.prodRate_apply, InventoryRates.prodRateDenom_apply, prodRateFun_apply]
  rfl

/-- Bridge expressing `par.remanRate ![Qp, Qr, m, n, s]` as
`prodRateFun par.Dr par.Sr par.hr m Qr`. -/
theorem remanRate_update_one (par : InventoryRates) (Qp Qr m n s : ℝ) :
    par.remanRate ![Qp, Qr, m, n, s] = prodRateFun par.Dr par.Sr par.hr m Qr := by
  rw [InventoryRates.remanRate_apply, InventoryRates.remanRateDenom_apply, prodRateFun_apply]
  rfl

/-- Exact first derivative `∂P / ∂Q_p` of `prodRateFun Dp Sp hp n` with respect to `Qp`. -/
theorem hasDerivAt_prodRateFun {Dp Sp hp n Qp : ℝ} (hhp : hp ≠ 0) (hn : n ≠ 0) (hQp : Qp ≠ 0)
    (hden : 1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2) ≠ 0) :
    HasDerivAt (prodRateFun Dp Sp hp n)
      (-(2 * (2 * Sp * Dp / hp) * Dp) /
        (n ^ 2 * Qp ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2)) Qp := by
  have h1 : HasDerivAt (fun q ↦ n * q) n Qp := by
    simpa using (hasDerivAt_id Qp).const_mul n
  have h2 : HasDerivAt (fun q ↦ (n * q) ^ 2) (2 * (n * Qp) ^ (2 - 1) * n) Qp := h1.fun_pow 2
  have h3 : HasDerivAt (fun q ↦ hp * (n * q) ^ 2) (hp * (2 * (n * Qp) ^ (2 - 1) * n)) Qp :=
    h2.const_mul hp
  have hden1 : hp * (n * Qp) ^ 2 ≠ 0 := mul_ne_zero hhp (pow_ne_zero 2 (mul_ne_zero hn hQp))
  have h4 : HasDerivAt (fun q ↦ 2 * Sp * Dp / (hp * (n * q) ^ 2))
      ((0 * (hp * (n * Qp) ^ 2) - 2 * Sp * Dp * (hp * (2 * (n * Qp) ^ (2 - 1) * n))) /
        (hp * (n * Qp) ^ 2) ^ 2) Qp :=
    (hasDerivAt_const Qp (2 * Sp * Dp)).fun_div h3 hden1
  have h5 : HasDerivAt (fun q ↦ 1 - 2 * Sp * Dp / (hp * (n * q) ^ 2))
      (0 - (0 * (hp * (n * Qp) ^ 2) - 2 * Sp * Dp * (hp * (2 * (n * Qp) ^ (2 - 1) * n))) /
        (hp * (n * Qp) ^ 2) ^ 2) Qp :=
    (hasDerivAt_const Qp 1).fun_sub h4
  have h6 : HasDerivAt (fun q ↦ Dp / (1 - 2 * Sp * Dp / (hp * (n * q) ^ 2)))
      ((0 * (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) -
        Dp * (0 - (0 * (hp * (n * Qp) ^ 2) -
          2 * Sp * Dp * (hp * (2 * (n * Qp) ^ (2 - 1) * n))) /
          (hp * (n * Qp) ^ 2) ^ 2)) /
        (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2) Qp :=
    (hasDerivAt_const Qp Dp).fun_div h5 hden
  rw [prodRateFun_def]
  convert h6 using 1
  have hpow : (2 - 1 : ℕ) = 1 := rfl
  rw [hpow]
  field_simp
  ring

/-- Strict negativity of `∂P / ∂Q_p` under positive parameters and positive rate denominator. -/
theorem prodRateFun_deriv_neg {Dp Sp hp n Qp : ℝ} (hDp : 0 < Dp) (hSp : 0 < Sp) (hhp : 0 < hp)
    (hn : 0 < n) (hQp : 0 < Qp) (hden : 0 < 1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) :
    -(2 * (2 * Sp * Dp / hp) * Dp) /
      (n ^ 2 * Qp ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2) < 0 := by
  have hnum : -(2 * (2 * Sp * Dp / hp) * Dp) < 0 := by
    have hpos : 0 < 2 * (2 * Sp * Dp / hp) * Dp := by positivity
    linarith
  have hden2 : 0 < n ^ 2 * Qp ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden2

/-- Exact second derivative `∂²P / ∂Q_p²` of `prodRateFun Dp Sp hp n`, decomposing into the
`(n Q_p)^{-4}` and `(n Q_p)^{-6}` rational terms of `φ(Q_p) = 1 - c / (n Q_p)^2`
(`c = 2 S_p D_p / h_p`, Proposition 4.1 proof lines 404–414). -/
theorem hasDerivAt_deriv_prodRateFun {Dp Sp hp n Qp : ℝ} (hhp : hp ≠ 0) (hn : n ≠ 0)
    (hQp : Qp ≠ 0) (hden : 1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2) ≠ 0) :
    HasDerivAt (deriv (prodRateFun Dp Sp hp n))
      (6 * (2 * Sp * Dp / hp) * Dp * n ^ 2 /
          ((1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2 * (n * Qp) ^ 4) +
        8 * (2 * Sp * Dp / hp) ^ 2 * Dp * n ^ 2 /
          ((1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 3 * (n * Qp) ^ 6)) Qp := by
  let c : ℝ := 2 * Sp * Dp / hp
  have h1 : HasDerivAt (fun q ↦ n * q) n Qp := by
    simpa using (hasDerivAt_id Qp).const_mul n
  have h2 : HasDerivAt (fun q ↦ (n * q) ^ 2) (2 * (n * Qp) ^ (2 - 1) * n) Qp := h1.fun_pow 2
  have h3 : HasDerivAt (fun q ↦ hp * (n * q) ^ 2) (hp * (2 * (n * Qp) ^ (2 - 1) * n)) Qp :=
    h2.const_mul hp
  have hden1 : hp * (n * Qp) ^ 2 ≠ 0 := mul_ne_zero hhp (pow_ne_zero 2 (mul_ne_zero hn hQp))
  have h4 : HasDerivAt (fun q ↦ 2 * Sp * Dp / (hp * (n * q) ^ 2))
      ((0 * (hp * (n * Qp) ^ 2) - 2 * Sp * Dp * (hp * (2 * (n * Qp) ^ (2 - 1) * n))) /
        (hp * (n * Qp) ^ 2) ^ 2) Qp :=
    (hasDerivAt_const Qp (2 * Sp * Dp)).fun_div h3 hden1
  have hphi : HasDerivAt (fun q ↦ 1 - 2 * Sp * Dp / (hp * (n * q) ^ 2))
      (0 - (0 * (hp * (n * Qp) ^ 2) - 2 * Sp * Dp * (hp * (2 * (n * Qp) ^ (2 - 1) * n))) /
        (hp * (n * Qp) ^ 2) ^ 2) Qp :=
    (hasDerivAt_const Qp 1).fun_sub h4
  have hphi_sq := hphi.fun_pow 2
  have hq3 : HasDerivAt (fun q ↦ n ^ 2 * q ^ 3) (n ^ 2 * (3 * Qp ^ (3 - 1) * 1)) Qp :=
    ((hasDerivAt_id Qp).fun_pow 3).const_mul (n ^ 2)
  have hdenom_prod := hq3.fun_mul hphi_sq
  have hdenom_ne : n ^ 2 * Qp ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 3 hQp)) (pow_ne_zero 2 hden)
  have hquot := (hasDerivAt_const Qp (-(2 * c * Dp))).fun_div hdenom_prod hdenom_ne
  have hclosed : HasDerivAt
      (fun q ↦ -(2 * c * Dp) / (n ^ 2 * q ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * q) ^ 2)) ^ 2))
      (6 * c * Dp * n ^ 2 / ((1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 2 * (n * Qp) ^ 4) +
        8 * c ^ 2 * Dp * n ^ 2 /
          ((1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)) ^ 3 * (n * Qp) ^ 6)) Qp := by
    convert hquot using 1
    have hp1 : (2 - 1 : ℕ) = 1 := rfl
    have hp2 : (3 - 1 : ℕ) = 2 := rfl
    rw [hp1, hp2]
    dsimp only [c]
    field_simp
    ring
  have hcont_den : ContinuousAt (fun q ↦ 1 - 2 * Sp * Dp / (hp * (n * q) ^ 2)) Qp :=
    continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).pow 2)) hden1)
  have hev_ne : ∀ᶠ q in nhds Qp, q ≠ 0 ∧ 1 - 2 * Sp * Dp / (hp * (n * q) ^ 2) ≠ 0 :=
    (eventually_ne_nhds hQp).and (hcont_den.eventually_ne hden)
  have hev_eq : deriv (prodRateFun Dp Sp hp n) =ᶠ[nhds Qp]
      fun q ↦ -(2 * c * Dp) / (n ^ 2 * q ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * q) ^ 2)) ^ 2) :=
    hev_ne.mono fun q hq ↦ (hasDerivAt_prodRateFun hhp hn hq.1 hq.2).deriv
  exact hclosed.congr_of_eventuallyEq hev_eq

/-- Convexity of the positive-denominator lot-size domain
`{Q : ℝ | 0 < Q ∧ 0 < 1 - 2 S D / (h (k Q)^2)}`. -/
theorem convex_rateDomain {D S h k : ℝ} (hh : 0 < h) (hk : 0 < k) (hSD : 0 ≤ S * D) :
    Convex ℝ {Q : ℝ | 0 < Q ∧ 0 < 1 - 2 * S * D / (h * (k * Q) ^ 2)} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul]
  have hmin_pos : 0 < min x y := lt_min hx.1 hy.1
  have hmin_le : min x y ≤ a * x + b * y := by
    have h1 : a * min x y ≤ a * x := mul_le_mul_of_nonneg_left (min_le_left x y) ha
    have h2 : b * min x y ≤ b * y := mul_le_mul_of_nonneg_left (min_le_right x y) hb
    nlinarith
  have hz_pos : 0 < a * x + b * y := lt_of_lt_of_le hmin_pos hmin_le
  have hmin_den : 0 < 1 - 2 * S * D / (h * (k * min x y) ^ 2) := by
    rcases min_choice x y with hxy | hxy <;> rw [hxy]
    · exact hx.2
    · exact hy.2
  have hsq : h * (k * min x y) ^ 2 ≤ h * (k * (a * x + b * y)) ^ 2 := by
    have hkmin : 0 < k * min x y := mul_pos hk hmin_pos
    have hkmul : k * min x y ≤ k * (a * x + b * y) := mul_le_mul_of_nonneg_left hmin_le hk.le
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hkmul) hh.le
  have hfrac : 2 * S * D / (h * (k * (a * x + b * y)) ^ 2) ≤
      2 * S * D / (h * (k * min x y) ^ 2) := by
    have hnum : 0 ≤ 2 * S * D := by linarith
    exact div_le_div_of_nonneg_left hnum (by positivity) hsq
  exact ⟨hz_pos, by linarith⟩

/-- Strict antitonicity of `prodRateFun Dp Sp hp n` on `{Qp | 0 < Qp ∧ 0 < 1 - ...}`. -/
theorem strictAntiOn_prodRateFun {Dp Sp hp n : ℝ}
    (hDp : 0 < Dp) (hSp : 0 < Sp) (hhp : 0 < hp) (hn : 0 < n) :
    StrictAntiOn (prodRateFun Dp Sp hp n)
      {Qp : ℝ | 0 < Qp ∧ 0 < 1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)} := by
  let D : Set ℝ := {Qp : ℝ | 0 < Qp ∧ 0 < 1 - 2 * Sp * Dp / (hp * (n * Qp) ^ 2)}
  have hconv : Convex ℝ D := convex_rateDomain hhp hn (mul_pos hSp hDp).le
  have hcont : ContinuousOn (prodRateFun Dp Sp hp n) D := fun q hq ↦
    (hasDerivAt_prodRateFun hhp.ne' hn.ne' hq.1.ne' hq.2.ne').continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun q ↦ -(2 * (2 * Sp * Dp / hp) * Dp) /
      (n ^ 2 * q ^ 3 * (1 - 2 * Sp * Dp / (hp * (n * q) ^ 2)) ^ 2))
    hconv hcont (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · have hqD : q ∈ D := interior_subset hq
    exact (hasDerivAt_prodRateFun hhp.ne' hn.ne' hqD.1.ne' hqD.2.ne').hasDerivWithinAt
  · have hqD : q ∈ D := interior_subset hq
    exact prodRateFun_deriv_neg hDp hSp hhp hn hqD.1 hqD.2

/-! ### Private Rational Midpoint Helpers for General Nonconvexity and Nonconcavity -/

private lemma decisionVec_midpoint {Qp₁ Qr₁ m₁ n₁ Qp₂ Qr₂ m₂ n₂ Qp₃ Qr₃ m₃ n₃ : ℕ}
    {s₁ s₂ s₃ : ℝ}
    (h0 : (1 / 2 : ℝ) * Qp₁ + (1 / 2 : ℝ) * Qp₂ = Qp₃)
    (h1 : (1 / 2 : ℝ) * Qr₁ + (1 / 2 : ℝ) * Qr₂ = Qr₃)
    (h2 : (1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * m₂ = m₃)
    (h3 : (1 / 2 : ℝ) * n₁ + (1 / 2 : ℝ) * n₂ = n₃)
    (h4 : (1 / 2 : ℝ) * s₁ + (1 / 2 : ℝ) * s₂ = s₃) :
    (1 / 2 : ℝ) • decisionVec Qp₁ Qr₁ m₁ n₁ s₁ +
      (1 / 2 : ℝ) • decisionVec Qp₂ Qr₂ m₂ n₂ s₂ = decisionVec Qp₃ Qr₃ m₃ n₃ s₃ := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

private lemma continuousFeasibleSet_m_one_s_zero_of (par : InventoryRates)
    (hpar : par.PosAssumptions) {Qp Qr n : ℝ} (hQp : 1 ≤ Qp) (hQr : 1 ≤ Qr) (hn : 1 ≤ n)
    (hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2))
    (hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * Qr) ^ 2))
    (hcon : Qr ≤ n * par.p * par.q * Qp) :
    ![Qp, Qr, 1, n, 0] ∈ par.continuousFeasibleSet := by
  let x : Fin 5 → ℝ := ![Qp, Qr, 1, n, 0]
  have hx1 : (0 : ℝ) < Qr := by linarith
  have hCont : IsContinuousDecision x := by
    rw [isContinuousDecision_iff]; exact ⟨hQp, hQr, le_rfl, hn, le_rfl, zero_le_one⟩
  have hDen : par.PosRateDenoms x := by
    rw [InventoryRates.posRateDenoms_iff, InventoryRates.prodRateDenom_apply,
      InventoryRates.remanRateDenom_apply]
    exact ⟨hpden, hrden⟩
  have hLHS : par.remanStockLHS x ≤ x 3 * par.p * par.q * x 0 := by
    rw [par.remanStockLHS_eq hpar hx1 one_pos hDen.remanRateDenom_pos]
    change 1 * Qr * (1 - 0 * par.r) + 2 * 0 * par.r * par.Sr * par.Dr / (par.hr * (1 ^ 2 * Qr)) ≤
      n * par.p * par.q * Qp
    simpa only [one_mul, mul_one, zero_mul, sub_zero, mul_zero, zero_div, add_zero] using hcon
  exact (InventoryRates.mem_continuousFeasibleSet_iff par).mpr ⟨hCont, hDen, hLHS⟩

private lemma inventoryCost_m_one_s_zero_eq (par : InventoryRates) (hpar : par.PosAssumptions)
    {Qp Qr n : ℝ} (hQp : 0 < Qp) (hQr : 0 < Qr) (hn : 0 < n)
    (hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2))
    (hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * Qr) ^ 2)) :
    par.inventoryCost ![Qp, Qr, 1, n, 0] =
      (par.Sr * par.hp / par.hr + par.hr / (2 * par.Dr) * Qr ^ 2 + par.Sp * (n + 1 / n) +
          (par.q * par.p * par.hr / (2 * par.Dp)) * (n * Qp) ^ 2) /
        ((1 / par.Dp) * (n * Qp) + Qr / par.Dr) := by
  let x : Fin 5 → ℝ := ![Qp, Qr, 1, n, 0]
  have hDen : par.PosRateDenoms x := by
    rw [InventoryRates.posRateDenoms_iff, InventoryRates.prodRateDenom_apply,
      InventoryRates.remanRateDenom_apply]
    exact ⟨hpden, hrden⟩
  rw [InventoryRates.inventoryCost_apply,
    par.supplyDepotArea_mul_hp_eq hpar hQp hQr one_pos hn hDen,
    par.repairDepotArea_m_one (by rfl), InventoryRates.cycleLength_apply, InventoryRates.tp_apply,
    InventoryRates.tr_apply, InventoryRates.remanRate_apply, InventoryRates.remanRateDenom_apply,
    InventoryRates.repairableNewRate_eq, InventoryRates.repairableRepRate_apply]
  set d : ℝ := 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * Qr) ^ 2)
  have hd_ne : d ≠ 0 := hrden.ne'
  have hDr := hpar.Dr_pos.ne'
  have hDp := hpar.Dp_pos.ne'
  have hhr := hpar.hr_pos.ne'
  have hT1 : n * Qp / par.Dp + 1 * Qr / par.Dr ≠ 0 := by
    have := hpar.Dp_pos; have := hpar.Dr_pos; positivity
  have hT2 : (1 / par.Dp) * (n * Qp) + Qr / par.Dr ≠ 0 := by
    have := hpar.Dp_pos; have := hpar.Dr_pos; positivity
  have hrem_d :
      Qr ^ 2 * (par.Dr / d - 0 * par.r * par.Dr) / (2 * (par.Dr / d) ^ 2) =
        Qr ^ 2 * d / (2 * par.Dr) := by
    field_simp; ring
  change (1 * par.Sr + n * par.Sp + (par.Sp / n + par.Sr * par.hp / (1 * par.hr)) +
      (par.q * par.p * par.Dp * (n * Qp / par.Dp) ^ 2 / 2 +
        Qr ^ 2 * (par.Dr / d - 0 * par.r * par.Dr) / (2 * (par.Dr / d) ^ 2) +
        0 * par.r * Qr * (1 * Qr / par.Dr) * (1 - par.Dr / (par.Dr / d)) ^ 2 / 2) * par.hr) /
      (n * Qp / par.Dp + 1 * Qr / par.Dr) =
    (par.Sr * par.hp / par.hr + par.hr / (2 * par.Dr) * Qr ^ 2 + par.Sp * (n + 1 / n) +
        (par.q * par.p * par.hr / (2 * par.Dp)) * (n * Qp) ^ 2) /
      ((1 / par.Dp) * (n * Qp) + Qr / par.Dr)
  rw [hrem_d]
  dsimp only [d]
  have hQr_ne : Qr ≠ 0 := hQr.ne'
  have hn_ne : n ≠ 0 := hn.ne'
  field_simp
  ring

private lemma prop1_denoms_of (par : InventoryRates) (hpar : par.PosAssumptions)
    {Qr K : ℕ} (hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr)
    (hK_rate : 2 * par.Sp * par.Dp / par.hp < K)
    (hQr1 : 1 ≤ Qr) (hK1 : 1 ≤ K) {n Qp : ℝ} (hn : 1 ≤ n) (hQp : (K : ℝ) ≤ Qp) :
    0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) ∧
      0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * (Qr : ℝ)) ^ 2) := by
  have hhp := hpar.hp_pos; have hhr := hpar.hr_pos
  have hK_real : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hQr_real : (1 : ℝ) ≤ Qr := by exact_mod_cast hQr1
  have hn_pos : 0 < n := by linarith
  have hQp_pos : 0 < Qp := by linarith
  have hQr_pos : (0 : ℝ) < Qr := by linarith
  have hK_le_nQp : (K : ℝ) ≤ n * Qp := hQp.trans (le_mul_of_one_le_left (by linarith) hn)
  have hK_le_sq : (K : ℝ) ≤ (n * Qp) ^ 2 :=
    hK_le_nQp.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hQr_le_sq : (Qr : ℝ) ≤ (1 * (Qr : ℝ)) ^ 2 := by nlinarith
  have hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (n * Qp) ^ 2) := by
    have h1 : 2 * par.Sp * par.Dp < par.hp * (n * Qp) ^ 2 := by
      have h' : 2 * par.Sp * par.Dp / par.hp < (n * Qp) ^ 2 := lt_of_lt_of_le hK_rate hK_le_sq
      simpa only [mul_comm] using (div_lt_iff₀ hhp).mp h'
    linarith [(div_lt_one (by positivity : 0 < par.hp * (n * Qp) ^ 2)).mpr h1]
  have hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * (Qr : ℝ)) ^ 2) := by
    have h1 : 2 * par.Sr * par.Dr < par.hr * (1 * (Qr : ℝ)) ^ 2 := by
      have h' : 2 * par.Sr * par.Dr / par.hr < (1 * (Qr : ℝ)) ^ 2 :=
        lt_of_lt_of_le hQr_rate hQr_le_sq
      simpa only [mul_comm] using (div_lt_iff₀ hhr).mp h'
    linarith [(div_lt_one (by positivity : 0 < par.hr * (1 * (Qr : ℝ)) ^ 2)).mpr h1]
  exact ⟨hpden, hrden⟩

private lemma decisionVec_m_one_s_zero_eq (Qp Qr n : ℕ) :
    decisionVec Qp Qr 1 n 0 = ![(Qp : ℝ), (Qr : ℝ), 1, (n : ℝ), 0] := by
  ext i; fin_cases i <;> simp

private lemma comb_decisionVec_m_one_s_zero {Qp₁ Qp₂ Qr n₁ n₂ : ℕ} {u v : ℝ} (huv : u + v = 1) :
    u • decisionVec Qp₁ Qr 1 n₁ 0 + v • decisionVec Qp₂ Qr 1 n₂ 0 =
      ![u * Qp₁ + v * Qp₂, (Qr : ℝ), 1, u * n₁ + v * n₂, 0] := by
  have h1 : u * (Qr : ℝ) + v * (Qr : ℝ) = Qr := by
    calc u * (Qr : ℝ) + v * (Qr : ℝ) = (u + v) * (Qr : ℝ) := by ring
      _ = 1 * (Qr : ℝ) := by rw [huv]
      _ = Qr := one_mul _
  have h2 : u * (1 : ℝ) + v * (1 : ℝ) = 1 := by linarith
  ext i; fin_cases i
  · simp
  · simpa using h1
  · simpa using h2
  · simp
  · simp

private lemma concavity_cost_ineq {L B a b K : ℝ} (hL : 0 < L) (hB : 0 < B) (ha : 0 < a)
    (hb : 0 < b) (hK : 0 < K) :
    (L + B * (1 * (2 * K)) ^ 2) / (a * (1 * (2 * K)) + b) <
      (1 / 2 : ℝ) * ((L + B * (1 * K) ^ 2) / (a * (1 * K) + b)) +
        (1 / 2 : ℝ) * ((L + B * (1 * (3 * K)) ^ 2) / (a * (1 * (3 * K)) + b)) := by
  have hd1 : 0 < a * K + b := by positivity
  have hd2 : 0 < 2 * a * K + b := by positivity
  have hd3 : 0 < 3 * a * K + b := by positivity
  have hdiff :
      ((1 / 2 : ℝ) * ((L + B * (1 * K) ^ 2) / (a * (1 * K) + b)) +
        (1 / 2 : ℝ) * ((L + B * (1 * (3 * K)) ^ 2) / (a * (1 * (3 * K)) + b))) -
        ((L + B * (1 * (2 * K)) ^ 2) / (a * (1 * (2 * K)) + b)) =
      (L * a ^ 2 + B * b ^ 2) * K ^ 2 /
        ((a * K + b) * (2 * a * K + b) * (3 * a * K + b)) := by
    have e1 : a * (1 * K) + b = a * K + b := by ring
    have e2 : a * (1 * (2 * K)) + b = 2 * a * K + b := by ring
    have e3 : a * (1 * (3 * K)) + b = 3 * a * K + b := by ring
    rw [e1, e2, e3]; field_simp; ring
  have hpos : 0 < (L * a ^ 2 + B * b ^ 2) * K ^ 2 /
      ((a * K + b) * (2 * a * K + b) * (3 * a * K + b)) := by positivity
  linarith [hdiff]

private lemma convexity_cost_ineq {Lr Sp B a b K : ℝ} (hLr : 0 < Lr) (hSp : 0 < Sp)
    (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hK1 : 1 < K)
    (hK_thresh : (Lr + (19 / 6 : ℝ) * Sp) / (6 * B) + Sp * b / (6 * B * a) < K) :
    (1 / 2 : ℝ) * ((Lr + Sp * (1 + 1 / 1) + B * (1 * (3 * K)) ^ 2) / (a * (1 * (3 * K)) + b)) +
      (1 / 2 : ℝ) * ((Lr + Sp * (3 + 1 / 3) + B * (3 * K) ^ 2) / (a * (3 * K) + b)) <
      (Lr + Sp * (2 + 1 / 2) + B * (2 * (2 * K)) ^ 2) / (a * (2 * (2 * K)) + b) := by
  have hK : 0 < K := by linarith
  have hd1 : 0 < 3 * a * K + b := by positivity
  have hd2 : 0 < 4 * a * K + b := by positivity
  have hpow23 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have hpow13 : K ≤ K ^ 3 := (by nlinarith : K ≤ K ^ 2).trans hpow23
  have hterm1 : (Lr + (19 / 6 : ℝ) * Sp) * a * K < 6 * B * a * K ^ 3 := by
    have hpos_t : 0 < Sp * b / (6 * B * a) := by positivity
    have hlt1 : (Lr + (19 / 6 : ℝ) * Sp) / (6 * B) < K := by linarith
    have hmul1 : Lr + (19 / 6 : ℝ) * Sp < 6 * B * K :=
      (div_lt_iff₀' (by positivity : 0 < 6 * B)).mp hlt1
    have hmul2 : (Lr + (19 / 6 : ℝ) * Sp) * a * K < 6 * B * a * K ^ 2 := by
      calc (Lr + (19 / 6 : ℝ) * Sp) * a * K = (Lr + (19 / 6 : ℝ) * Sp) * (a * K) := by ring
        _ < (6 * B * K) * (a * K) := mul_lt_mul_of_pos_right hmul1 (mul_pos ha hK)
        _ = 6 * B * a * K ^ 2 := by ring
    exact lt_of_lt_of_le hmul2 (mul_le_mul_of_nonneg_left hpow23 (by positivity))
  have hterm2 : Sp * b / 6 < 6 * B * a * K ^ 3 := by
    have hpos_t : 0 < (Lr + (19 / 6 : ℝ) * Sp) / (6 * B) := by positivity
    have hlt2 : Sp * b / (6 * B * a) < K := by linarith
    have hmul1 : Sp * b < 6 * B * a * K := (div_lt_iff₀' (by positivity : 0 < 6 * B * a)).mp hlt2
    have hmul2 : 6 * B * a * K ≤ 6 * B * a * K ^ 3 :=
      mul_le_mul_of_nonneg_left hpow13 (by positivity)
    linarith [mul_pos hSp hb]
  have hnum_pos :
      0 < 12 * B * a * K ^ 3 + 7 * B * b * K ^ 2 - (Lr + (19 / 6 : ℝ) * Sp) * a * K - Sp * b / 6 :=
    by have : 0 ≤ 7 * B * b * K ^ 2 := by positivity
       linarith
  have hdiff :
      (Lr + Sp * (2 + 1 / 2) + B * (2 * (2 * K)) ^ 2) / (a * (2 * (2 * K)) + b) -
        ((1 / 2 : ℝ) * ((Lr + Sp * (1 + 1 / 1) + B * (1 * (3 * K)) ^ 2) / (a * (1 * (3 * K)) + b)) +
          (1 / 2 : ℝ) * ((Lr + Sp * (3 + 1 / 3) + B * (3 * K) ^ 2) / (a * (3 * K) + b))) =
      (12 * B * a * K ^ 3 + 7 * B * b * K ^ 2 -
        (Lr + (19 / 6 : ℝ) * Sp) * a * K - Sp * b / 6) /
        ((3 * a * K + b) * (4 * a * K + b)) := by
    have e1 : a * (1 * (3 * K)) + b = 3 * a * K + b := by ring
    have e2 : a * (2 * (2 * K)) + b = 4 * a * K + b := by ring
    rw [e1, e2]; field_simp; ring
  linarith [div_pos hnum_pos (mul_pos hd1 hd2), hdiff]

namespace InventoryRates

/-! ### Nonconvexity and Nonconcavity in Full Parameter Generality -/

/-- Concavity failure for arbitrary positive inventory rates: for every `par : InventoryRates`
satisfying `PosAssumptions`, there exist integer feasible points `y₁, y₂ ∈ par.feasibleSet` whose
midpoint `(1 / 2) • y₁ + (1 / 2) • y₂` also lies in `par.feasibleSet`, the entire convex segment
`segment ℝ y₁ y₂` lies in `par.continuousFeasibleSet`, and `par.inventoryCost` strictly fails
midpoint concavity along `(y₁, y₂)`. -/
theorem exists_feasibleSet_midpoint_concavity_failure (par : InventoryRates)
    (hpar : par.PosAssumptions) :
    ∃ y₁ ∈ par.feasibleSet, ∃ y₂ ∈ par.feasibleSet,
      (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ par.feasibleSet ∧
        segment ℝ y₁ y₂ ⊆ par.continuousFeasibleSet ∧
        par.inventoryCost ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) <
          (1 / 2 : ℝ) * par.inventoryCost y₁ + (1 / 2 : ℝ) * par.inventoryCost y₂ := by
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * par.Sr * par.Dr / par.hr))
  have hQr1 : 1 ≤ Qr := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQr_gt).le
  have hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr := lt_of_le_of_lt (le_max_right _ _) hQr_gt
  obtain ⟨K, hK_gt⟩ :=
    exists_nat_gt (max (1 : ℝ) (max (2 * par.Sp * par.Dp / par.hp) ((Qr : ℝ) / (par.p * par.q))))
  have hK1 : 1 ≤ K := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hK_gt).le
  have hK_rate : 2 * par.Sp * par.Dp / par.hp < K :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK_gt
  have hK_con : (Qr : ℝ) / (par.p * par.q) < K :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK_gt
  have hpq : 0 < par.p * par.q := mul_pos hpar.p_pos hpar.q_pos
  have hQr_le_pqK : (Qr : ℝ) ≤ par.p * par.q * K := ((div_lt_iff₀' hpq).mp hK_con).le
  have hK_posR : (0 : ℝ) < K := by exact_mod_cast hK1
  have hQr_posR : (0 : ℝ) < Qr := by exact_mod_cast hQr1
  have hmid : (1 / 2 : ℝ) • decisionVec K Qr 1 1 0 + (1 / 2 : ℝ) • decisionVec (3 * K) Qr 1 1 0 =
      decisionVec (2 * K) Qr 1 1 0 :=
    decisionVec_midpoint (by push_cast; ring) (by ring) (by norm_num) (by norm_num) (by ring)
  have hd1 := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 le_rfl le_rfl
  have hd2 := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 le_rfl
    (by push_cast; linarith : (K : ℝ) ≤ ((3 * K : ℕ) : ℝ))
  have hd3 := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 le_rfl
    (by push_cast; linarith : (K : ℝ) ≤ ((2 * K : ℕ) : ℝ))
  have hy₁ : decisionVec K Qr 1 1 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar hK1 hQr1 le_rfl le_rfl le_rfl zero_le_one
      (by simpa only [Nat.cast_one] using hd1.1) (by simpa only [Nat.cast_one] using hd1.2) ?_
    simpa only [Nat.cast_one, one_mul, mul_one, zero_mul, sub_zero, mul_zero, zero_div, add_zero]
      using hQr_le_pqK
  have hy₂ : decisionVec (3 * K) Qr 1 1 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar (by omega) hQr1 le_rfl le_rfl le_rfl
      zero_le_one (by simpa only [Nat.cast_one] using hd2.1)
      (by simpa only [Nat.cast_one] using hd2.2) ?_
    simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, one_mul, mul_one, zero_mul, sub_zero,
      mul_zero, zero_div, add_zero]
    exact hQr_le_pqK.trans (mul_le_mul_of_nonneg_left (by linarith) hpq.le)
  have hy₃ : decisionVec (2 * K) Qr 1 1 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar (by omega) hQr1 le_rfl le_rfl le_rfl
      zero_le_one (by simpa only [Nat.cast_one] using hd3.1)
      (by simpa only [Nat.cast_one] using hd3.2) ?_
    simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, one_mul, mul_one, zero_mul, sub_zero,
      mul_zero, zero_div, add_zero]
    exact hQr_le_pqK.trans (mul_le_mul_of_nonneg_left (by linarith) hpq.le)
  have hseg :
      segment ℝ (decisionVec K Qr 1 1 0) (decisionVec (3 * K) Qr 1 1 0) ⊆
        par.continuousFeasibleSet := by
    rw [segment_subset_iff]
    intro a b ha hb hab
    have hQp_ge : (K : ℝ) ≤ a * K + b * ((3 * K : ℕ) : ℝ) := by
      push_cast
      calc (K : ℝ) = (a + b) * K := by rw [hab, one_mul]
        _ ≤ (a + 3 * b) * K := mul_le_mul_of_nonneg_right (by linarith) hK_posR.le
        _ = a * K + b * (3 * K) := by ring
    have hden_seg := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 le_rfl hQp_ge
    have hcon_seg : (Qr : ℝ) ≤ 1 * par.p * par.q * (a * K + b * ((3 * K : ℕ) : ℝ)) := by
      rw [one_mul]
      exact hQr_le_pqK.trans (mul_le_mul_of_nonneg_left hQp_ge hpq.le)
    rw [comb_decisionVec_m_one_s_zero hab]
    have h1 : a * (1 : ℕ) + b * (1 : ℕ) = (1 : ℝ) := by push_cast; linarith
    rw [h1]
    exact continuousFeasibleSet_m_one_s_zero_of par hpar
      (le_trans (by exact_mod_cast hK1) hQp_ge) (by exact_mod_cast hQr1) le_rfl
      hden_seg.1 hden_seg.2 hcon_seg
  have hc1 := inventoryCost_m_one_s_zero_eq par hpar hK_posR hQr_posR one_pos hd1.1 hd1.2
  have hc2 := inventoryCost_m_one_s_zero_eq par hpar (by linarith : 0 < 3 * (K : ℝ)) hQr_posR
    one_pos (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd2.1) hd2.2
  have hc3 := inventoryCost_m_one_s_zero_eq par hpar (by linarith : 0 < 2 * (K : ℝ)) hQr_posR
    one_pos (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd3.1) hd3.2
  have hineq : par.inventoryCost (decisionVec (2 * K) Qr 1 1 0) <
      (1 / 2 : ℝ) * par.inventoryCost (decisionVec K Qr 1 1 0) +
        (1 / 2 : ℝ) * par.inventoryCost (decisionVec (3 * K) Qr 1 1 0) := by
    rw [decisionVec_m_one_s_zero_eq, decisionVec_m_one_s_zero_eq, decisionVec_m_one_s_zero_eq]
    push_cast
    rw [hc1, hc2, hc3]
    have hDp := hpar.Dp_pos; have hDr := hpar.Dr_pos; have hSp := hpar.Sp_pos
    have hSr := hpar.Sr_pos; have hhp := hpar.hp_pos; have hhr := hpar.hr_pos
    have hp := hpar.p_pos; have hq := hpar.q_pos
    exact concavity_cost_ineq (by positivity) (by positivity) (by positivity) (by positivity)
      hK_posR
  exact ⟨_, hy₁, _, hy₂, hmid ▸ hy₃, hseg, hmid ▸ hineq⟩

/-- Nonconcavity of `inventoryCost` on `continuousFeasibleSet` for every `par : InventoryRates`
satisfying `PosAssumptions`. -/
theorem not_concaveOn_inventoryCost_continuous_of_pos (par : InventoryRates)
    (hpar : par.PosAssumptions) :
    ¬ ConcaveOn ℝ par.continuousFeasibleSet par.inventoryCost := by
  intro hconc
  obtain ⟨y₁, hy₁, y₂, hy₂, _, _, hlt⟩ :=
    par.exists_feasibleSet_midpoint_concavity_failure hpar
  have hineq := hconc.2 (par.feasibleSet_subset_continuousFeasibleSet hy₁)
    (par.feasibleSet_subset_continuousFeasibleSet hy₂)
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq; linarith

/-- Nonconcavity of `inventoryCost` on a convex feasible line segment: for every
`par : InventoryRates` satisfying `PosAssumptions`, there exists a closed line segment
`segment ℝ y₁ y₂ ⊆ par.continuousFeasibleSet` (with integer endpoints in `par.feasibleSet`) on
which `par.inventoryCost` is not concave. -/
theorem exists_segment_not_concaveOn_inventoryCost (par : InventoryRates)
    (hpar : par.PosAssumptions) :
    ∃ y₁ ∈ par.feasibleSet, ∃ y₂ ∈ par.feasibleSet,
      segment ℝ y₁ y₂ ⊆ par.continuousFeasibleSet ∧
        ¬ ConcaveOn ℝ (segment ℝ y₁ y₂) par.inventoryCost := by
  obtain ⟨y₁, hy₁, y₂, hy₂, _, hseg, hlt⟩ :=
    par.exists_feasibleSet_midpoint_concavity_failure hpar
  refine ⟨y₁, hy₁, y₂, hy₂, hseg, fun hconc ↦ ?_⟩
  have hineq := hconc.2 (left_mem_segment ℝ y₁ y₂) (right_mem_segment ℝ y₁ y₂)
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq; linarith

/-- Convexity failure for arbitrary positive inventory rates: for every `par : InventoryRates`
satisfying `PosAssumptions`, there exist integer feasible points `x₁, x₂ ∈ par.feasibleSet` whose
midpoint `(1 / 2) • x₁ + (1 / 2) • x₂` also lies in `par.feasibleSet`, the entire convex segment
`segment ℝ x₁ x₂` lies in `par.continuousFeasibleSet`, and `par.inventoryCost` strictly fails
midpoint convexity along `(x₁, x₂)`. -/
theorem exists_feasibleSet_midpoint_convexity_failure (par : InventoryRates)
    (hpar : par.PosAssumptions) :
    ∃ x₁ ∈ par.feasibleSet, ∃ x₂ ∈ par.feasibleSet,
      (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ par.feasibleSet ∧
        segment ℝ x₁ x₂ ⊆ par.continuousFeasibleSet ∧
        (1 / 2 : ℝ) * par.inventoryCost x₁ + (1 / 2 : ℝ) * par.inventoryCost x₂ <
          par.inventoryCost ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := by
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * par.Sr * par.Dr / par.hr))
  have hQr1 : 1 ≤ Qr := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQr_gt).le
  have hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr := lt_of_le_of_lt (le_max_right _ _) hQr_gt
  have hDp := hpar.Dp_pos; have hDr := hpar.Dr_pos; have hSp := hpar.Sp_pos
  have hSr := hpar.Sr_pos; have hhp := hpar.hp_pos; have hhr := hpar.hr_pos
  have hp := hpar.p_pos; have hq := hpar.q_pos
  have hpq : 0 < par.p * par.q := mul_pos hp hq
  have hQr_posR : (0 : ℝ) < Qr := by exact_mod_cast hQr1
  obtain ⟨K, hK_gt⟩ :=
    exists_nat_gt (max
      (max (1 : ℝ)
        (((par.Sr * par.hp / par.hr + par.hr / (2 * par.Dr) * (Qr : ℝ) ^ 2) +
            (19 / 6 : ℝ) * par.Sp) / (6 * (par.q * par.p * par.hr / (2 * par.Dp))) +
          par.Sp * ((Qr : ℝ) / par.Dr) /
            (6 * (par.q * par.p * par.hr / (2 * par.Dp)) * (1 / par.Dp))))
      (max (2 * par.Sp * par.Dp / par.hp) ((Qr : ℝ) / (par.p * par.q))))
  have hK1_real : (1 : ℝ) < K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hK_gt
  have hK1 : 1 ≤ K := by exact_mod_cast hK1_real.le
  have hK_thresh := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK_gt
  have hK_rate : 2 * par.Sp * par.Dp / par.hp < K :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK_gt
  have hK_con : (Qr : ℝ) / (par.p * par.q) < K :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK_gt
  have hQr_le_pqK : (Qr : ℝ) ≤ par.p * par.q * K := ((div_lt_iff₀' hpq).mp hK_con).le
  have hK_posR : (0 : ℝ) < K := by exact_mod_cast hK1
  have hmid :
      (1 / 2 : ℝ) • decisionVec (3 * K) Qr 1 1 0 + (1 / 2 : ℝ) • decisionVec K Qr 1 3 0 =
        decisionVec (2 * K) Qr 1 2 0 :=
    decisionVec_midpoint (by push_cast; ring) (by ring) (by norm_num) (by push_cast; ring) (by ring)
  have hd1 := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 le_rfl
    (by push_cast; linarith : (K : ℝ) ≤ ((3 * K : ℕ) : ℝ))
  have hd2 := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 (by norm_num : (1 : ℝ) ≤ 3) le_rfl
  have hd3 := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 (by norm_num : (1 : ℝ) ≤ 2)
    (by push_cast; linarith : (K : ℝ) ≤ ((2 * K : ℕ) : ℝ))
  have hx₁ : decisionVec (3 * K) Qr 1 1 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar (by omega) hQr1 le_rfl le_rfl le_rfl
      zero_le_one (by simpa only [Nat.cast_one] using hd1.1)
      (by simpa only [Nat.cast_one] using hd1.2) ?_
    simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, one_mul, mul_one, zero_mul, sub_zero,
      mul_zero, zero_div, add_zero]
    exact hQr_le_pqK.trans (mul_le_mul_of_nonneg_left (by linarith) hpq.le)
  have hx₂ : decisionVec K Qr 1 3 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar hK1 hQr1 le_rfl (by norm_num) le_rfl
      zero_le_one (by simpa only [Nat.cast_ofNat] using hd2.1)
      (by simpa only [Nat.cast_one] using hd2.2) ?_
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one, zero_mul, sub_zero, mul_zero,
      zero_div, add_zero]
    exact hQr_le_pqK.trans (by have := mul_pos hpq hK_posR; linarith)
  have hx₃ : decisionVec (2 * K) Qr 1 2 0 ∈ par.feasibleSet := by
    refine decisionVec_mem_feasibleSet_of_bounds par hpar (by omega) hQr1 le_rfl (by norm_num)
      le_rfl zero_le_one (by simpa only [Nat.cast_ofNat] using hd3.1)
      (by simpa only [Nat.cast_one] using hd3.2) ?_
    simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, one_mul, mul_one, zero_mul, sub_zero,
      mul_zero, zero_div, add_zero]
    exact hQr_le_pqK.trans (by have := mul_pos hpq hK_posR; linarith)
  have hseg :
      segment ℝ (decisionVec (3 * K) Qr 1 1 0) (decisionVec K Qr 1 3 0) ⊆
        par.continuousFeasibleSet := by
    rw [segment_subset_iff]
    intro u v hu hv huv
    have hQp_ge : (K : ℝ) ≤ u * ((3 * K : ℕ) : ℝ) + v * K := by
      push_cast
      calc (K : ℝ) = (u + v) * K := by rw [huv, one_mul]
        _ ≤ (3 * u + v) * K := mul_le_mul_of_nonneg_right (by linarith) hK_posR.le
        _ = u * (3 * K) + v * K := by ring
    have hn_ge1 : 1 ≤ u * (1 : ℕ) + v * (3 : ℕ) := by push_cast; linarith
    have hden_seg := prop1_denoms_of par hpar hQr_rate hK_rate hQr1 hK1 hn_ge1 hQp_ge
    have hcon_seg :
        (Qr : ℝ) ≤ (u * (1 : ℕ) + v * (3 : ℕ)) * par.p * par.q * (u * ((3 * K : ℕ) : ℝ) + v * K) :=
      by
      have h3 : (1 : ℝ) ≤ (u + 3 * v) * (3 * u + v) := by
        have hid : (u + 3 * v) * (3 * u + v) = 3 * (u + v) ^ 2 + 4 * u * v := by ring
        rw [hid, huv]; have := mul_nonneg hu hv; linarith
      have hprod : (K : ℝ) ≤ (u * (1 : ℕ) + v * (3 : ℕ)) * (u * ((3 * K : ℕ) : ℝ) + v * K) := by
        push_cast
        calc (K : ℝ) = 1 * K := (one_mul _).symm
          _ ≤ ((u + 3 * v) * (3 * u + v)) * K := mul_le_mul_of_nonneg_right h3 hK_posR.le
          _ = (u * 1 + v * 3) * (u * (3 * K) + v * K) := by ring
      calc (Qr : ℝ) ≤ par.p * par.q * K := hQr_le_pqK
        _ ≤ par.p * par.q * ((u * (1 : ℕ) + v * (3 : ℕ)) * (u * ((3 * K : ℕ) : ℝ) + v * K)) :=
          mul_le_mul_of_nonneg_left hprod hpq.le
        _ = (u * (1 : ℕ) + v * (3 : ℕ)) * par.p * par.q * (u * ((3 * K : ℕ) : ℝ) + v * K) := by
          ring
    rw [comb_decisionVec_m_one_s_zero huv]
    exact continuousFeasibleSet_m_one_s_zero_of par hpar
      (le_trans (by exact_mod_cast hK1) hQp_ge) (by exact_mod_cast hQr1) hn_ge1
      hden_seg.1 hden_seg.2 hcon_seg
  have hc1 := inventoryCost_m_one_s_zero_eq par hpar (by linarith : 0 < 3 * (K : ℝ)) hQr_posR
    one_pos (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd1.1) hd1.2
  have hc2 := inventoryCost_m_one_s_zero_eq par hpar hK_posR hQr_posR (by norm_num : (0 : ℝ) < 3)
    (by simpa only [Nat.cast_ofNat] using hd2.1) hd2.2
  have hc3 := inventoryCost_m_one_s_zero_eq par hpar (by linarith : 0 < 2 * (K : ℝ)) hQr_posR
    (by norm_num : (0 : ℝ) < 2) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd3.1) hd3.2
  have hineq :
      (1 / 2 : ℝ) * par.inventoryCost (decisionVec (3 * K) Qr 1 1 0) +
        (1 / 2 : ℝ) * par.inventoryCost (decisionVec K Qr 1 3 0) <
        par.inventoryCost (decisionVec (2 * K) Qr 1 2 0) := by
    rw [decisionVec_m_one_s_zero_eq, decisionVec_m_one_s_zero_eq, decisionVec_m_one_s_zero_eq]
    push_cast
    rw [hc1, hc2, hc3]
    exact convexity_cost_ineq (by positivity) hSp (by positivity) (by positivity) (by positivity)
      hK1_real hK_thresh
  exact ⟨_, hx₁, _, hx₂, hmid ▸ hx₃, hseg, hmid ▸ hineq⟩

/-- Nonconvexity of `inventoryCost` on `continuousFeasibleSet` for every `par : InventoryRates`
satisfying `PosAssumptions`. -/
theorem not_convexOn_inventoryCost_continuous_of_pos (par : InventoryRates)
    (hpar : par.PosAssumptions) :
    ¬ ConvexOn ℝ par.continuousFeasibleSet par.inventoryCost := by
  intro hconv
  obtain ⟨x₁, hx₁, x₂, hx₂, _, _, hlt⟩ :=
    par.exists_feasibleSet_midpoint_convexity_failure hpar
  have hineq := hconv.2 (par.feasibleSet_subset_continuousFeasibleSet hx₁)
    (par.feasibleSet_subset_continuousFeasibleSet hx₂)
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq; linarith

/-- Nonconvexity of `inventoryCost` on a convex feasible line segment: for every
`par : InventoryRates` satisfying `PosAssumptions`, there exists a closed line segment
`segment ℝ x₁ x₂ ⊆ par.continuousFeasibleSet` (with integer endpoints in `par.feasibleSet`) on
which `par.inventoryCost` is not convex. -/
theorem exists_segment_not_convexOn_inventoryCost (par : InventoryRates)
    (hpar : par.PosAssumptions) :
    ∃ x₁ ∈ par.feasibleSet, ∃ x₂ ∈ par.feasibleSet,
      segment ℝ x₁ x₂ ⊆ par.continuousFeasibleSet ∧
        ¬ ConvexOn ℝ (segment ℝ x₁ x₂) par.inventoryCost := by
  obtain ⟨x₁, hx₁, x₂, hx₂, _, hseg, hlt⟩ :=
    par.exists_feasibleSet_midpoint_convexity_failure hpar
  refine ⟨x₁, hx₁, x₂, hx₂, hseg, fun hconv ↦ ?_⟩
  have hineq := hconv.2 (left_mem_segment ℝ x₁ x₂) (right_mem_segment ℝ x₁ x₂)
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq; linarith

end InventoryRates

/-! ### Explicit Benchmark Nonconvexity and Nonconcavity Triples -/

/-- Exact midpoint equality for the convexity-failure triple in `example1Rates.feasibleSet`. -/
theorem example1_convexityTriple_midpoint_eq :
    (1 / 2 : ℝ) • decisionVec 5000 1000 2 1 1 +
      (1 / 2 : ℝ) • decisionVec 5000 2000 4 1 1 = decisionVec 5000 1500 3 1 1 :=
  decisionVec_midpoint (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Membership in `example1Rates.feasibleSet` for the convexity-failure triple
`x₁ = decisionVec 5000 1000 2 1 1`, `x₂ = decisionVec 5000 2000 4 1 1`, and their midpoint. -/
theorem example1_convexityTriple_mem_feasibleSet :
    decisionVec 5000 1000 2 1 1 ∈ example1Rates.feasibleSet ∧
      decisionVec 5000 2000 4 1 1 ∈ example1Rates.feasibleSet ∧
      (1 / 2 : ℝ) • decisionVec 5000 1000 2 1 1 +
        (1 / 2 : ℝ) • decisionVec 5000 2000 4 1 1 ∈ example1Rates.feasibleSet := by
  rw [example1_convexityTriple_midpoint_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine decisionVec_mem_feasibleSet_of_bounds example1Rates example1Rates_posAssumptions
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ <;>
    simp only [example1Rates_Dp, example1Rates_Dr, example1Rates_p, example1Rates_q,
      example1Rates_r, example1Rates_Sp, example1Rates_Sr, example1Rates_hp,
      example1Rates_hr] <;>
    norm_num

/-- Strict failure of midpoint convexity for `example1Rates.inventoryCost` along the feasible pair
`(5000, 1000, 2, 1, 1)` and `(5000, 2000, 4, 1, 1)`. -/
theorem example1_midpoint_convexity_failure :
    (1 / 2 : ℝ) * example1Rates.inventoryCost (decisionVec 5000 1000 2 1 1) +
        (1 / 2 : ℝ) * example1Rates.inventoryCost (decisionVec 5000 2000 4 1 1) <
      example1Rates.inventoryCost
        ((1 / 2 : ℝ) • decisionVec 5000 1000 2 1 1 +
          (1 / 2 : ℝ) • decisionVec 5000 2000 4 1 1) := by
  have hmem := example1_convexityTriple_mem_feasibleSet
  rw [example1_convexityTriple_midpoint_eq] at hmem ⊢
  rw [inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions hmem.1,
    inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions hmem.2.1,
    inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions hmem.2.2]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, example1Rates_Dp, example1Rates_Dr, example1Rates_p, example1Rates_q,
    example1Rates_r, example1Rates_Sp, example1Rates_Sr, example1Rates_hp, example1Rates_hr]
  norm_num

/-- Exact midpoint equality for the concavity-failure triple in `example1Rates.feasibleSet`. -/
theorem example1_concavityTriple_midpoint_eq :
    (1 / 2 : ℝ) • decisionVec 1000 1000 2 1 1 +
      (1 / 2 : ℝ) • decisionVec 1000 1000 2 3 1 = decisionVec 1000 1000 2 2 1 :=
  decisionVec_midpoint (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Membership in `example1Rates.feasibleSet` for the concavity-failure triple
`y₁ = decisionVec 1000 1000 2 1 1`, `y₂ = decisionVec 1000 1000 2 3 1`, and their midpoint. -/
theorem example1_concavityTriple_mem_feasibleSet :
    decisionVec 1000 1000 2 1 1 ∈ example1Rates.feasibleSet ∧
      decisionVec 1000 1000 2 3 1 ∈ example1Rates.feasibleSet ∧
      (1 / 2 : ℝ) • decisionVec 1000 1000 2 1 1 +
        (1 / 2 : ℝ) • decisionVec 1000 1000 2 3 1 ∈ example1Rates.feasibleSet := by
  rw [example1_concavityTriple_midpoint_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine decisionVec_mem_feasibleSet_of_bounds example1Rates example1Rates_posAssumptions
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ <;>
    simp only [example1Rates_Dp, example1Rates_Dr, example1Rates_p, example1Rates_q,
      example1Rates_r, example1Rates_Sp, example1Rates_Sr, example1Rates_hp,
      example1Rates_hr] <;>
    norm_num

/-- Strict failure of midpoint concavity for `example1Rates.inventoryCost` along the feasible pair
`(1000, 1000, 2, 1, 1)` and `(1000, 1000, 2, 3, 1)`. -/
theorem example1_midpoint_concavity_failure :
    example1Rates.inventoryCost
        ((1 / 2 : ℝ) • decisionVec 1000 1000 2 1 1 +
          (1 / 2 : ℝ) • decisionVec 1000 1000 2 3 1) <
      (1 / 2 : ℝ) * example1Rates.inventoryCost (decisionVec 1000 1000 2 1 1) +
        (1 / 2 : ℝ) * example1Rates.inventoryCost (decisionVec 1000 1000 2 3 1) := by
  have hmem := example1_concavityTriple_mem_feasibleSet
  rw [example1_concavityTriple_midpoint_eq] at hmem ⊢
  rw [inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions hmem.1,
    inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions hmem.2.1,
    inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions hmem.2.2]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, example1Rates_Dp, example1Rates_Dr, example1Rates_p, example1Rates_q,
    example1Rates_r, example1Rates_Sp, example1Rates_Sr, example1Rates_hp, example1Rates_hr]
  norm_num

/-- `example1Rates.inventoryCost` is not convex on `example1Rates.continuousFeasibleSet`. -/
theorem not_convexOn_inventoryCost_continuousFeasibleSet :
    ¬ ConvexOn ℝ example1Rates.continuousFeasibleSet example1Rates.inventoryCost :=
  example1Rates.not_convexOn_inventoryCost_continuous_of_pos example1Rates_posAssumptions

/-- `example1Rates.inventoryCost` is not concave on `example1Rates.continuousFeasibleSet`. -/
theorem not_concaveOn_inventoryCost_continuousFeasibleSet :
    ¬ ConcaveOn ℝ example1Rates.continuousFeasibleSet example1Rates.inventoryCost :=
  example1Rates.not_concaveOn_inventoryCost_continuous_of_pos example1Rates_posAssumptions

end Papers.arxiv_2509_19639
