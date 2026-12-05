module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "On the Modified Eguchi-Oki-Matsumura System", arXiv:2511.14690 (v1),
   https://arxiv.org/abs/2511.14690. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14690.TravelingWave

/-!
# Parametric Dependence and Discriminant Interval Analysis

Formalizes Section 3 (Equations (3.1)–(3.20) and (3.27)) and Appendix 1 (Equations (A1.1)–(A1.8))
of P. O. Mchedlov-Petrosyan and L. N. Davydov, *On the Modified Eguchi-Oki-Matsumura System*
(`arXiv:2511.14690v1`):

## Main declarations

- `paramY`, `viscosityOfY`, `betaSqOfY`, `sigmaSqOfY`: dimensionless ratio `y = D / \varepsilon`
  `(3.10)`, required viscosity `\eta(y)` `(3.14)`, squared offset `\beta^2(y)` `(3.11)`, and
  squared velocity `\sigma^2(y)` `(3.27)`.
- `satisfiesAlgebraicConstraints_iff`: complete equivalence between the five constraints
  `(2.24)`–`(2.28)` and the explicit parameter relations `(3.3)`, `(3.5)`–`(3.14)`.
- `gamma_kappa_and_viscosity_props`, `waveSpeed_sq_eq_and_pos`: sign relation
  `(3.12)`, viscosity non-negativity `(3.13)`–`(3.14)`, and squared velocity identity `(3.27)`.
- `quadPolyP2`, `yRootOne`, `yRootTwo`: quadratic discriminant polynomial `P_2(y)` `(A1.2)` and
  its real roots `y_{1,2}` `(3.18)` / `(A1.3)`.
- `waveDiscrim_iff_quadPolyP2`, `quadPolyP2_factor_and_roots`, `appendix1_interval_bounds`:
  Appendix 1 proof that `[3/2, 4) ∩ (y_1, y_2) = [3/2, y_2)` and that this interval is nonempty
  iff `a + D/2 < b`.

## Source correspondence

- `Modified_Eguchi_Mchedlov.tex`, Section 3 (`\label{s3}`,
  Equations `\eqref{3.1}`–`\eqref{3.20}`, `\eqref{3.27}`) and Appendix 1 (`\label{Sec:A1}`,
  Equations `\eqref{A1.1}`–`\eqref{A1.8}`).
-/

namespace Papers.arxiv_2511_14690

public section

/-- Dimensionless diffusivity-to-gradient ratio `y = D / \varepsilon = \gamma^2 + 1` in `(3.10)`. -/
@[expose] noncomputable def paramY (D eps : ℝ) : ℝ := D / eps

lemma paramY_def (D eps : ℝ) : paramY D eps = D / eps := rfl

/-- Required dimensionless viscosity `\eta(y) = (2y - 3) / ((y - 1)y)` in Equation `(3.14)`. -/
@[expose] noncomputable def viscosityOfY (y : ℝ) : ℝ := (2 * y - 3) / ((y - 1) * y)

lemma viscosityOfY_def (y : ℝ) : viscosityOfY y = (2 * y - 3) / ((y - 1) * y) := rfl

/-- Squared linear offset `\beta^2` as a function of `y` in Equation `(3.11)`. -/
@[expose] noncomputable def betaSqOfY (a b D y : ℝ) : ℝ :=
  y / (4 - y) * (b + y * (a - D + y * D))

lemma betaSqOfY_def (a b D y : ℝ) :
    betaSqOfY a b D y = y / (4 - y) * (b + y * (a - D + y * D)) := rfl

/-- Squared front velocity `\sigma^2` as a function of `y` in Equation `(3.27)`. -/
@[expose] noncomputable def sigmaSqOfY (a b D y : ℝ) : ℝ :=
  2 * D * ((y - 1) / (4 - y)) * (D * y ^ 2 + y * (a - D) + b)

lemma sigmaSqOfY_def (a b D y : ℝ) :
    sigmaSqOfY a b D y = 2 * D * ((y - 1) / (4 - y)) * (D * y ^ 2 + y * (a - D) + b) := rfl

/-- Quadratic polynomial `P_2(y) = y^2 + \frac{a + b - D}{D} y - \frac{3b}{D}` in `(A1.2)`. -/
@[expose] noncomputable def quadPolyP2 (a b D y : ℝ) : ℝ :=
  y ^ 2 + (a + b - D) / D * y - 3 * b / D

lemma quadPolyP2_def (a b D y : ℝ) :
    quadPolyP2 a b D y = y ^ 2 + (a + b - D) / D * y - 3 * b / D := rfl

/-- Smaller root `y_1` of `P_2(y)` in Equations `(3.18)` and `(A1.3)`. -/
@[expose] noncomputable def yRootOne (a b D : ℝ) : ℝ :=
  -(a + b - D) / (2 * D) - Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D)

lemma yRootOne_def (a b D : ℝ) :
    yRootOne a b D =
      -(a + b - D) / (2 * D) - Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D) := rfl

/-- Larger root `y_2` of `P_2(y)` in Equations `(3.18)` and `(A1.3)`. -/
@[expose] noncomputable def yRootTwo (a b D : ℝ) : ℝ :=
  -(a + b - D) / (2 * D) + Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D)

lemma yRootTwo_def (a b D : ℝ) :
    yRootTwo a b D =
      -(a + b - D) / (2 * D) + Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D) := rfl

/-- Complete equivalence between the five algebraic constraints `(2.24)`–`(2.28)` and the explicit
parameter relations `(3.3)`, `(3.5)`–`(3.14)` for positive `a, b, D, \varepsilon` and nonzero
`\gamma, \beta, \kappa`. -/
theorem satisfiesAlgebraicConstraints_iff
    {alpha eps a b D eta gamma beta kappa : ℝ}
    (heps : 0 < eps) (hD : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (hkappa : kappa ≠ 0) (hgamma : gamma ≠ 0) (hbeta : beta ≠ 0) :
    SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa ↔
      kappa ^ 2 = 1 / (2 * eps) ∧
      gamma ^ 2 + 1 = paramY D eps ∧
      paramY D eps < 4 ∧
      alpha = gamma * kappa * D ∧
      eta = viscosityOfY (paramY D eps) ∧
      beta ^ 2 = betaSqOfY a b D (paramY D eps) := by
  set y := paramY D eps
  have hy_pos : 0 < y := div_pos hD heps
  have heps' : eps ≠ 0 := heps.ne'
  have hD' : D ≠ 0 := hD.ne'
  have hD_eq : D = eps * y := by
    rw [show y = paramY D eps from rfl, paramY_def]
    field_simp
  have hden : gamma ^ 2 + 1 ≠ 0 := by positivity
  rw [satisfiesAlgebraicConstraints_def]
  constructor
  · rintro ⟨hc24, hc25, hc26, hc27, hc28⟩
    have hk2 : kappa ^ 2 = 1 / (2 * eps) := by
      apply eq_of_sub_eq_zero
      have h1 : kappa ^ 2 - 1 / (2 * eps) = -(1 - 2 * eps * kappa ^ 2) / (2 * eps) := by
        field_simp
        ring
      rw [h1, hc24]
      ring
    have hy_eq : gamma ^ 2 + 1 = y := by
      rw [show y = paramY D eps from rfl, paramY_def]
      have h1 : (gamma ^ 2 + 1) - D / eps =
          ((gamma ^ 2 + 1) - 2 * D * kappa ^ 2) + 2 * D * (kappa ^ 2 - 1 / (2 * eps)) := by
        field_simp
        ring
      apply eq_of_sub_eq_zero
      rw [h1, hc27, hk2]
      ring
    have hy_gt_one : 1 < y := by
      have hg2 : 0 < gamma ^ 2 := sq_pos_of_ne_zero hgamma
      linarith
    have hy_sub_one : -1 + y ≠ 0 := by linarith
    have hy' : y ≠ 0 := hy_pos.ne'
    have hg2 : gamma ^ 2 = y - 1 := by linarith
    have halpha : alpha = gamma * kappa * D := by
      have h1 : alpha - gamma * kappa * D =
          (gamma ^ 2 + 1) / (2 * beta) *
            (D * kappa * quadCoeffP gamma beta - waveSpeed alpha gamma beta) := by
        rw [quadCoeffP_def, waveSpeed_def]
        field_simp
        ring
      apply eq_of_sub_eq_zero
      rw [h1, hc28]
      ring
    have heta : eta = viscosityOfY y := by
      have hc25' := hc25
      rw [quadCoeffP_def, waveSpeed_def, halpha, hy_eq] at hc25'
      have hsub : eta - viscosityOfY y =
          y / (2 * (y - 1) * beta * D * kappa ^ 2) *
            (3 * eps * kappa ^ 2 * gamma * (-2 * (gamma * beta / y)) + beta -
              -2 * (gamma * kappa * D) * beta / y * gamma * eta * kappa) := by
        rw [viscosityOfY_def]
        ring
        rw [hg2, hk2, hD_eq]
        field_simp
        ring
      apply eq_of_sub_eq_zero
      rw [hsub, hc25']
      ring
    have hbeta_rel : (4 - y) * beta ^ 2 = y * (b + y * (a - D + y * D)) := by
      have hc26' := hc26
      rw [quadCoeffQ_def, quadCoeffP_def, waveSpeed_def, halpha, heta, viscosityOfY_def, hy_eq]
        at hc26'
      have hsub : (4 - y) * beta ^ 2 - y * (b + y * (a - D + y * D)) =
          -y ^ 2 * (-eps * kappa ^ 2 *
            (2 * ((beta ^ 2 - b) / y) + (-2 * (gamma * beta / y)) ^ 2) +
            a + gamma * kappa * D * gamma / kappa +
            -2 * (gamma * kappa * D) * beta / y * ((2 * y - 3) / ((y - 1) * y)) * kappa *
              (-2 * (gamma * beta / y))) := by
        field_simp
        ring
        rw [hg2, hk2, hD_eq]
        field_simp
        ring
      apply eq_of_sub_eq_zero
      rw [hsub, hc26']
      ring
    have hpoly_pos : 0 < b + y * (a - D + y * D) := by
      have h1 : b + y * (a - D + y * D) = D * y * (y - 1) + a * y + b := by ring
      have ht1 : 0 < D * y * (y - 1) := by positivity
      have ht2 : 0 < a * y := by positivity
      linarith
    have h4y_pos : 0 < 4 - y := by
      have hpos_rhs : 0 < y * (b + y * (a - D + y * D)) := mul_pos hy_pos hpoly_pos
      have hb2_pos : 0 < beta ^ 2 := sq_pos_of_ne_zero hbeta
      nlinarith
    have hbeta_sq : beta ^ 2 = betaSqOfY a b D y := by
      rw [betaSqOfY_def]
      have h4y' : 4 - y ≠ 0 := h4y_pos.ne'
      field_simp
      linarith
    exact ⟨hk2, hy_eq, by linarith, halpha, heta, hbeta_sq⟩
  · rintro ⟨hk2, hy_eq, hy_lt4, halpha, heta, hbeta_sq⟩
    have h4y' : -y + 4 ≠ 0 := by linarith
    have hy_gt_one : 1 < y := by
      have hg2 : 0 < gamma ^ 2 := sq_pos_of_ne_zero hgamma
      linarith
    have hy_sub_one : -1 + y ≠ 0 := by linarith
    have hy' : y ≠ 0 := hy_pos.ne'
    have hg2 : gamma ^ 2 = y - 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hk2]
      field_simp
      ring
    · rw [quadCoeffP_def, waveSpeed_def, halpha, heta, viscosityOfY_def, hy_eq]
      ring
      rw [hg2, hk2, hD_eq]
      field_simp
      ring
    · rw [quadCoeffQ_def, quadCoeffP_def, waveSpeed_def, halpha, heta, viscosityOfY_def, hy_eq]
      field_simp
      ring
      simp only [hbeta_sq, betaSqOfY_def, hg2, hk2, hD_eq]
      field_simp
      ring
    · rw [hy_eq, hk2, hD_eq]
      field_simp
      ring
    · rw [quadCoeffP_def, waveSpeed_def, halpha]
      field_simp
      ring

/-- Sign of `\gamma \kappa` and non-negativity of viscosity `\eta(y)` in `(3.12)`–`(3.14)`. -/
theorem gamma_kappa_and_viscosity_props
    {alpha D eta gamma kappa y : ℝ}
    (hD : 0 < D) (hy : 1 < y) (hk2 : 2 * D * kappa ^ 2 = y) (hg2 : gamma ^ 2 = y - 1)
    (halpha : alpha = gamma * kappa * D) (heta : eta = viscosityOfY y) :
    gamma * kappa = alpha / D ∧
    alpha * gamma * kappa * eta = y - 3 / 2 ∧
    (0 ≤ eta ↔ (3 / 2 : ℝ) ≤ y) ∧
    (eta = 0 ↔ y = 3 / 2) := by
  have hD' : D ≠ 0 := hD.ne'
  have hy_sub : 0 < y - 1 := by linarith
  have hy_pos : 0 < y := by linarith
  have hden_pos : 0 < (y - 1) * y := mul_pos hy_sub hy_pos
  have hden_ne1 : -y + y ^ 2 ≠ 0 := by
    have : -y + y ^ 2 = (y - 1) * y := by ring
    rw [this]
    positivity
  have hden_ne : -(y * 2) + y ^ 2 * 2 ≠ 0 := by
    have : -(y * 2) + y ^ 2 * 2 = 2 * ((y - 1) * y) := by ring
    rw [this]
    positivity
  have hgk : gamma * kappa = alpha / D := by
    rw [halpha]
    field_simp
  have hagk : alpha * gamma * kappa * eta = y - 3 / 2 := by
    rw [halpha, heta, viscosityOfY_def]
    have h1 : gamma * kappa * D * gamma * kappa * ((2 * y - 3) / ((y - 1) * y)) =
        gamma ^ 2 * (2 * D * kappa ^ 2) * ((2 * y - 3) / (2 * ((y - 1) * y))) := by
      field_simp
    rw [h1, hg2, hk2]
    field_simp
  refine ⟨hgk, hagk, ?_, ?_⟩
  · rw [heta, viscosityOfY_def, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro hy32
      exact Or.inl ⟨by linarith, hden_pos.le⟩
  · rw [heta, viscosityOfY_def, div_eq_zero_iff]
    constructor
    · rintro (h1 | h2)
      · linarith
      · exact False.elim (hden_pos.ne' h2)
    · intro hy32
      exact Or.inl (by linarith)

/-- Squared front velocity formula `(3.27)` and strict positivity of `\sigma^2` on `[3/2, 4)`. -/
theorem waveSpeed_sq_eq_and_pos
    {alpha a b D gamma beta kappa y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hy_lo : (3 / 2 : ℝ) ≤ y) (hy_hi : y < 4)
    (hy_eq : gamma ^ 2 + 1 = y) (hk2 : 2 * D * kappa ^ 2 = y)
    (halpha : alpha = gamma * kappa * D) (hbeta_sq : beta ^ 2 = betaSqOfY a b D y) :
    waveSpeed alpha gamma beta ^ 2 = sigmaSqOfY a b D y ∧
    0 < sigmaSqOfY a b D y ∧
    waveSpeed alpha gamma beta ≠ 0 := by
  have hy_pos : 0 < y := by linarith
  have hy_sub : 0 < y - 1 := by linarith
  have h4y_pos : 0 < 4 - y := by linarith
  have h4y_ne : -y + 4 ≠ 0 := by linarith
  have hg2 : gamma ^ 2 = y - 1 := by linarith
  have hk2' : kappa ^ 2 = y / (2 * D) := by
    have hD' : D ≠ 0 := hD.ne'
    apply eq_of_sub_eq_zero
    have h1 : kappa ^ 2 - y / (2 * D) = (2 * D * kappa ^ 2 - y) / (2 * D) := by field_simp
    rw [h1, hk2]
    ring
  have hsq : waveSpeed alpha gamma beta ^ 2 = sigmaSqOfY a b D y := by
    rw [waveSpeed_def, sigmaSqOfY_def, halpha, hy_eq]
    ring
    simp only [hg2, hk2', hbeta_sq, betaSqOfY_def]
    field_simp
    ring
  have hpoly : 0 < D * y ^ 2 + y * (a - D) + b := by
    have h1 : D * y ^ 2 + y * (a - D) + b = D * y * (y - 1) + a * y + b := by ring
    have ht1 : 0 < D * y * (y - 1) := by positivity
    have ht2 : 0 < a * y := by positivity
    linarith
  have hsig_pos : 0 < sigmaSqOfY a b D y := by
    rw [sigmaSqOfY_def]
    have hfrac : 0 < (y - 1) / (4 - y) := div_pos hy_sub h4y_pos
    positivity
  have hsig_ne : waveSpeed alpha gamma beta ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hsq
    linarith
  exact ⟨hsq, hsig_pos, hsig_ne⟩

/-- Equivalence `(3.15)`–`(3.16)` / `(A1.1)`–`(A1.2)` between the discriminant condition
`b(\gamma^2 + 1) \ge \beta^2` (resp. `>`) and `P_2(y) \le 0` (resp. `< 0`). -/
theorem waveDiscrim_iff_quadPolyP2
    {a b D gamma beta y : ℝ}
    (hD : 0 < D) (hy_pos : 0 < y) (hy_hi : y < 4)
    (hy_eq : gamma ^ 2 + 1 = y) (hbeta_sq : beta ^ 2 = betaSqOfY a b D y) :
    (0 ≤ waveDiscrim b gamma beta ↔ quadPolyP2 a b D y ≤ 0) ∧
    (0 < waveDiscrim b gamma beta ↔ quadPolyP2 a b D y < 0) := by
  have h4y_pos : 0 < 4 - y := by linarith
  have hfactor : waveDiscrim b gamma beta = -(D * y / (4 - y)) * quadPolyP2 a b D y := by
    rw [waveDiscrim_def, hy_eq, hbeta_sq, betaSqOfY_def, quadPolyP2_def]
    field_simp
    ring
  have hcoeff_pos : 0 < D * y / (4 - y) := by positivity
  rw [hfactor]
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

/-- Factorization and root ordering `y_1 < y_2` of `P_2(y)` in `(3.17)`–`(3.18)` / `(A1.3)`. -/
theorem quadPolyP2_factor_and_roots
    {a b D : ℝ} (hD : 0 < D) (hb : 0 < b) (y : ℝ) :
    quadPolyP2 a b D y = (y - yRootOne a b D) * (y - yRootTwo a b D) ∧
    yRootOne a b D < yRootTwo a b D ∧
    (quadPolyP2 a b D y < 0 ↔ yRootOne a b D < y ∧ y < yRootTwo a b D) := by
  have hdisc_pos : 0 < (a + b - D) ^ 2 + 12 * b * D := by
    have hsq : 0 ≤ (a + b - D) ^ 2 := sq_nonneg _
    positivity
  have hsqrt_sq : Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) ^ 2 =
      (a + b - D) ^ 2 + 12 * b * D :=
    Real.sq_sqrt hdisc_pos.le
  have hfac : quadPolyP2 a b D y = (y - yRootOne a b D) * (y - yRootTwo a b D) := by
    rw [quadPolyP2_def, yRootOne_def, yRootTwo_def]
    calc y ^ 2 + (a + b - D) / D * y - 3 * b / D
        = (y + (a + b - D) / (2 * D)) ^ 2 -
            ((a + b - D) ^ 2 + 12 * b * D) / (4 * D ^ 2) := by field_simp; ring
      _ = (y + (a + b - D) / (2 * D)) ^ 2 -
            (Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D)) ^ 2 := by
          rw [div_pow, hsqrt_sq]
          ring
      _ = (y - (-(a + b - D) / (2 * D) -
              Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D))) *
            (y - (-(a + b - D) / (2 * D) +
              Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D))) := by ring
  have hlt : yRootOne a b D < yRootTwo a b D := by
    rw [yRootOne_def, yRootTwo_def]
    have hsqrt_pos : 0 < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D) := by
      exact div_pos (Real.sqrt_pos.mpr hdisc_pos) (by positivity)
    linarith
  refine ⟨hfac, hlt, ?_⟩
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, by linarith⟩

/-- Appendix 1 bounds `(A1.4)`–`(A1.8)` and `(3.19)`–`(3.20)`:
`y_2 < 4`, `y_1 < 3/2`, and `3/2 < y_2 ↔ a + D/2 < b`. -/
theorem appendix1_interval_bounds
    {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) :
    yRootTwo a b D < 4 ∧
    yRootOne a b D < (3 / 2 : ℝ) ∧
    ((3 / 2 : ℝ) < yRootTwo a b D ↔ a + (1 / 2 : ℝ) * D < b) ∧
    (∀ y : ℝ,
      ((3 / 2 : ℝ) ≤ y ∧ y < 4 ∧ quadPolyP2 a b D y < 0) ↔
        ((3 / 2 : ℝ) ≤ y ∧ y < yRootTwo a b D)) := by
  have hdisc_pos : 0 < (a + b - D) ^ 2 + 12 * b * D := by
    have hsq : 0 ≤ (a + b - D) ^ 2 := sq_nonneg _
    positivity
  have hsqrt_pos : 0 < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) := Real.sqrt_pos.mpr hdisc_pos
  have hy2_lt4 : yRootTwo a b D < 4 := by
    rw [yRootTwo_def, ← add_div, div_lt_iff₀ (by positivity)]
    have hsq : Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) < 8 * D + (a + b - D) := by
      have hrhs : 0 < 8 * D + (a + b - D) := by linarith
      rw [← Real.sqrt_sq hrhs.le]
      apply Real.sqrt_lt_sqrt hdisc_pos.le
      have hdiff : (8 * D + (a + b - D)) ^ 2 - ((a + b - D) ^ 2 + 12 * b * D) =
          4 * D * (4 * a + b + 12 * D) := by ring
      have hpos_diff : 0 < 4 * D * (4 * a + b + 12 * D) := by positivity
      linarith
    linarith
  have hy1_lt32 : yRootOne a b D < (3 / 2 : ℝ) := by
    rw [yRootOne_def]
    have h1 : -(a + b - D) / (2 * D) - Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) / (2 * D) - 3 / 2 =
        -(Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) + (a + b + 2 * D)) / (2 * D) := by
      field_simp
      ring
    have hnum_pos : 0 < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) + (a + b + 2 * D) := by linarith
    have hneg : -(Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) + (a + b + 2 * D)) / (2 * D) < 0 := by
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  have h32_lt_y2 : (3 / 2 : ℝ) < yRootTwo a b D ↔ a + (1 / 2 : ℝ) * D < b := by
    rw [yRootTwo_def, ← add_div, lt_div_iff₀ (by positivity)]
    have h1 : (3 / 2 : ℝ) * (2 * D) - -(a + b - D) = a + b + 2 * D := by ring
    have hrhs_pos : 0 < a + b + 2 * D := by linarith
    constructor
    · intro h
      have hlt : a + b + 2 * D < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) := by linarith
      have hsq_lt : (a + b + 2 * D) ^ 2 < (a + b - D) ^ 2 + 12 * b * D := by
        have hsq1 := Real.sqrt_sq hrhs_pos.le
        have hsq2 := Real.sq_sqrt hdisc_pos.le
        nlinarith
      have hdiff : ((a + b - D) ^ 2 + 12 * b * D) - (a + b + 2 * D) ^ 2 =
          6 * D * (b - (a + (1 / 2 : ℝ) * D)) := by ring
      nlinarith
    · intro hb_cond
      have hdiff : ((a + b - D) ^ 2 + 12 * b * D) - (a + b + 2 * D) ^ 2 =
          6 * D * (b - (a + (1 / 2 : ℝ) * D)) := by ring
      have hsq_lt : (a + b + 2 * D) ^ 2 < (a + b - D) ^ 2 + 12 * b * D := by nlinarith
      have hlt : a + b + 2 * D < Real.sqrt ((a + b - D) ^ 2 + 12 * b * D) := by
        rw [← Real.sqrt_sq hrhs_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      linarith
  refine ⟨hy2_lt4, hy1_lt32, h32_lt_y2, fun y ↦ ?_⟩
  rw [(quadPolyP2_factor_and_roots hD hb y).2.2]
  constructor
  · rintro ⟨hy_lo, _, _, hy_hi2⟩
    exact ⟨hy_lo, hy_hi2⟩
  · rintro ⟨hy_lo, hy_hi2⟩
    exact ⟨hy_lo, lt_trans hy_hi2 hy2_lt4, lt_of_lt_of_le hy1_lt32 hy_lo, hy_hi2⟩

end

end Papers.arxiv_2511_14690
