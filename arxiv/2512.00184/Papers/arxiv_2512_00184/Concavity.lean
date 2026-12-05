module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.PseudoNorms
public import Papers.arxiv_2512_00184.TwoSidedDeltaTwo
public import Mathlib.MeasureTheory.Group.Convolution

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concavity of the Luxemburg Pseudo-Norm with Respect to the Measure

This module formalizes Section 11 of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of
Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`).

## Main declarations

- `Papers.arxiv_2512_00184.luxemburgPseudoNorm_quasiConcave_measure` and
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_concave_measure_of_posHomogeneous`:
  Proposition 11.1 (eqs. (11.2)–(11.3)), establishing quasi-concavity of $\mu \mapsto
  \|u\|_{L(\mu)}$ on probability measures and concavity when $L$ is positive homogeneous of order
  $p \ge 1$.
- `Papers.arxiv_2512_00184.luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_conv_ge_sub_integral_of_map_neg`, and
  `Papers.arxiv_2512_00184.not_luxemburgPseudoNorm_conv_ge_sub_integral`:
  Proposition 11.2 (display (11.4)), extending concavity to convolutions $\mu * \kappa$ with
  shift $u(x + y)$ (and $u(x - y)$ when $\kappa$ is symmetric), together with a counterexample to
  the $u(x - y)$ shift for general $\kappa$.
- `Papers.arxiv_2512_00184.concavityFactor`,
  `Papers.arxiv_2512_00184.concavityFactor_pos_and_le_one`, and
  `Papers.arxiv_2512_00184.concavityFactor_eq_one_iff`: the concavity factor $\gamma(p_1, p_0)$
  (eq. (11.5)) and its sharp bounds $0 < \gamma(p_1, p_0) \le 1$, with $\gamma(p_1, p_0) = 1$
  if and only if $p_1 = p_0$.
- `Papers.arxiv_2512_00184.luxemburgPseudoNorm_sum_measure_ge`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_conv_ge_gamma_mul_integral`, and
  `Papers.arxiv_2512_00184.prop_11_3_nonempty_witness`:
  Proposition 11.3 (eq. (11.7) and display at line 1624), establishing $\gamma$-concavity under
  the two-sided $\Delta_2$-condition for finite convex combinations and convolutions of probability
  measures, together with an explicit non-vacuity witness.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 11 (lines 1514–1656):
  - Proposition 11.1 (lines 1532–1542, eqs. (11.2)–(11.3)):
    `luxemburgPseudoNorm_quasiConcave_measure`,
    `luxemburgPseudoNorm_concave_measure_of_posHomogeneous`.
  - Proposition 11.2 (lines 1583–1589, display (11.4), line 1587):
    `luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous`,
    `luxemburgPseudoNorm_conv_ge_sub_integral_of_map_neg`,
    `not_luxemburgPseudoNorm_conv_ge_sub_integral`.
  - Eq. (11.5) (line 1596) and line 1598: `concavityFactor`, `concavityFactor_pos_and_le_one`,
    `concavityFactor_eq_one_iff`.
  - Eq. (11.6) (line 1602) and Proposition 11.3 (lines 1616–1626, eq. (11.7) at line 1619 and
    display at line 1624): `luxemburgPseudoNorm_sum_measure_ge`,
    `luxemburgPseudoNorm_conv_ge_gamma_mul_integral`, `prop_11_3_nonempty_witness`.

## Formalization notes

- In Proposition 11.2 (`Orlicz-norms6-Revision2.tex`, display (11.4), line 1587) and Proposition
  11.3 (`Orlicz-norms6-Revision2.tex`, display at line 1624) of `arXiv:2512.00184v3`, the
  right-hand side is written as $\int \|u(x - y)\|_{L(\lambda(dx))}\,d\kappa(y)$ for the
  standard convolution $(\lambda * \kappa)(A) = \iint \mathbf{1}_A(x + y)\,d\lambda(x)\,d\kappa(y)$.
  Because the translates of $\lambda$ in $\lambda * \kappa$ integrate $x \mapsto u(x + y)$,
  writing $u(x - y)$ reverses the sign of $y$: for $L(x) = \|x\|$, $u(x) = \max(-x, 0)$ on
  $\mathbb{R}$, $\lambda = \delta_0$, and $\kappa = \delta_1$, we have
  $\|u\|_{L(\lambda * \kappa)} = \|u\|_{L(\delta_1)} = 0$ whereas
  $\int \|u(x - y)\|_{L(\lambda(dx))}\,d\kappa(y) = |u(-1)| = 1$
  (`not_luxemburgPseudoNorm_conv_ge_sub_integral`). The inequality holds unconditionally with
  $u(x + y)$ on the right-hand side (`luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous`,
  `luxemburgPseudoNorm_conv_ge_gamma_mul_integral`), and with $u(x - y)$ when $\kappa$ is
  invariant under negation (`luxemburgPseudoNorm_conv_ge_sub_integral_of_map_neg`).
-/

public section

namespace Papers.arxiv_2512_00184

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Auxiliary Inequalities for Power Functions and Measurability -/

section Helpers

private lemma one_sub_mul_add_mul_le_rpow {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    (1 - p) + p * r ≤ r ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Real.zero_rpow hp_pos.ne']
    linarith
  · have hw₁ : 0 ≤ 1 / p := by positivity
    have hw₂ : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp_pos).mpr hp)
    have hw : 1 / p + (1 - 1 / p) = 1 := by ring
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (Real.rpow_nonneg hr_pos.le p) zero_le_one hw
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul hr_pos.le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_one] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm hp_pos.le
    have hsimp : p * (1 / p * r ^ p + (1 - 1 / p)) = r ^ p + (p - 1) := by
      field_simp [hp_pos.ne']
    linarith

private lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

private lemma luxemburgPseudoNorm_eq_iInf_rat {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm L μ u =
      ⨅ (q : ℚ) (_ : 0 < q) (_ : ∫⁻ ω, L ((q : ℝ)⁻¹ • u ω) ∂μ ≤ 1),
        ENNReal.ofReal (q : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q ↦ le_iInf fun hq ↦ le_iInf fun hint ↦ ?_
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
    set c : ℝ≥0 := ⟨(q : ℝ), hq_nonneg⟩
    have hc_pos : 0 < c := by change (0 : ℝ) < (q : ℝ); exact_mod_cast hq
    rw [luxemburgPseudoNorm_def, ENNReal.ofReal_eq_coe_nnreal hq_nonneg]
    exact iInf₂_le_of_le c hc_pos (iInf_le_of_le hint le_rfl)
  · rw [luxemburgPseudoNorm_def]
    refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hc_lt : (c : ℝ) < (c : ℝ) + (ε : ℝ) := by
      have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      linarith
    obtain ⟨q, hcq, hqε⟩ := exists_rat_btwn hc_lt
    have hq_pos : (0 : ℚ) < q := by
      have hc_real : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      exact_mod_cast hc_real.trans hcq
    have hq_int : ∫⁻ ω, L ((q : ℝ)⁻¹ • u ω) ∂μ ≤ 1 := by
      refine (lintegral_mono fun ω ↦ ?_).trans hint
      exact radial_monotone hL (u ω) (inv_nonneg.mpr (by exact_mod_cast hq_pos.le))
        (inv_nonneg.mpr c.2) (inv_anti₀ (by exact_mod_cast hc) hcq.le)
    calc (⨅ (q' : ℚ) (_ : 0 < q') (_ : ∫⁻ ω, L ((q' : ℝ)⁻¹ • u ω) ∂μ ≤ 1),
          ENNReal.ofReal (q' : ℝ))
        ≤ ENNReal.ofReal (q : ℝ) := iInf₂_le_of_le q hq_pos (iInf_le_of_le hq_int le_rfl)
      _ ≤ ENNReal.ofReal ((c : ℝ) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hqε.le
      _ = (c : ℝ≥0∞) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (NNReal.coe_nonneg c) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

private lemma measurable_luxemburgPseudoNorm_translate {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (μ : Measure G) [IsProbabilityMeasure μ]
    {u : G → E} (hu : @Measurable G E _ (borel E) u) :
    Measurable fun y : G ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x + y)) := by
  simp_rw [luxemburgPseudoNorm_eq_iInf_rat hL μ]
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hq_meas : ∀ q : ℚ, Measurable fun y : G ↦
      ⨅ (_ : 0 < q) (_ : ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1), ENNReal.ofReal (q : ℝ) := by
    intro q
    by_cases hq : 0 < q
    · have hint_meas : Measurable fun y : G ↦ ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ := by
        have hjoint : Measurable fun p : G × G ↦ L ((q : ℝ)⁻¹ • u (p.1 + p.2)) :=
          hL.1.measurable.comp ((hu.comp measurable_add).const_smul (q : ℝ)⁻¹)
        exact hjoint.lintegral_prod_left'
      have hset : MeasurableSet {y : G | ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1} :=
        measurableSet_le hint_meas measurable_const
      have heq : (fun y : G ↦
          ⨅ (_ : 0 < q) (_ : ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1), ENNReal.ofReal (q : ℝ)) =
          {y : G | ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1}.indicator
            (fun _ ↦ ENNReal.ofReal (q : ℝ)) +
          {y : G | ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1}ᶜ.indicator (fun _ ↦ ⊤) := by
        ext y
        by_cases hy : ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1
        · simp [hq, hy]
        · simp [hq, hy]
      rw [heq]
      exact (measurable_const.indicator hset).add (measurable_const.indicator hset.compl)
    · have heq : (fun y : G ↦
          ⨅ (_ : 0 < q) (_ : ∫⁻ x, L ((q : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1), ENNReal.ofReal (q : ℝ)) =
          fun _ ↦ ⊤ := by
        ext y
        simp [hq]
      rw [heq]
      exact measurable_const
  exact Measurable.iInf hq_meas

private lemma not_ofReal_le_lintegral_of_div_lt {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (μ : Measure Ω) (u : Ω → E) {c : ℝ≥0} (hc : 0 < c) {R' γ₀ : ℝ}
    (hR'_pos : 0 < R') (hβ_lt : (c : ℝ) / R' < γ₀) (hγ₀_le : γ₀ ≤ 1)
    (hint : ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ ≤ 1)
    (hγ₀_le_int : ENNReal.ofReal γ₀ ≤ ∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ) : False := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  set β : ℝ := (c : ℝ) / R'
  have hβ_pos : 0 < β := div_pos hc_pos hR'_pos
  set β_nn : ℝ≥0 := ⟨β, hβ_pos.le⟩
  set β'_nn : ℝ≥0 := ⟨1 - β, sub_nonneg.mpr (hβ_lt.le.trans hγ₀_le)⟩
  have hβ_sum : β_nn + β'_nn = 1 := NNReal.eq (by change β + (1 - β) = 1; ring)
  have hconv_ω : ∀ ω : Ω, L ((R')⁻¹ • u ω) ≤ ENNReal.ofReal β * L ((c : ℝ)⁻¹ • u ω) := fun ω ↦ by
    have hvec : β_nn • ((c : ℝ)⁻¹ • u ω) + β'_nn • (0 : E) = (R')⁻¹ • u ω := by
      simp only [NNReal.smul_def, smul_zero, add_zero, smul_smul]
      congr 1; change ((c : ℝ) / R') * (c : ℝ)⁻¹ = (R')⁻¹; field_simp [hc_pos.ne', hR'_pos.ne']
    have hcv := hL.2.1 ((c : ℝ)⁻¹ • u ω) 0 β_nn β'_nn hβ_sum
    have hβ_coe : (β_nn : ℝ≥0∞) = ENNReal.ofReal β := (ENNReal.ofReal_eq_coe_nnreal hβ_pos.le).symm
    rw [hvec, hL.2.2.1, mul_zero, add_zero, hβ_coe] at hcv
    exact hcv
  have hint_le_β : ∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ ≤ ENNReal.ofReal β := by
    calc ∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal β * L ((c : ℝ)⁻¹ • u ω) ∂μ := lintegral_mono hconv_ω
      _ = ENNReal.ofReal β * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal β * 1 := mul_le_mul_right hint _
      _ = ENNReal.ofReal β := mul_one _
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hβ_pos.le).mp (hγ₀_le_int.trans hint_le_β))
    hβ_lt

end Helpers

/-! ### 2. Proposition 11.1: Quasi-Concavity and Concavity in the Measure -/

section Proposition111

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- **Proposition 11.1, Part 1** (`Orlicz-norms6-Revision2.tex`, lines 1532–1536, eq. (11.2)):
the Luxemburg pseudo-norm is quasi-concave as a function of the underlying probability measure:
$$\|u\|_{L(t_1 \mu_1 + t_2 \mu_2)} \ge \min\{\|u\|_{L(\mu_1)}, \|u\|_{L(\mu_2)}\}.$$ -/
theorem luxemburgPseudoNorm_quasiConcave_measure
    {L : E → ℝ≥0∞} (_hL : IsExtConvexCost L)
    {μ₁ μ₂ : Measure Ω}
    (u : Ω → E)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    min (luxemburgPseudoNorm L μ₁ u) (luxemburgPseudoNorm L μ₂ u) ≤
      luxemburgPseudoNorm L (ENNReal.ofReal t₁ • μ₁ + ENNReal.ofReal t₂ • μ₂) u := by
  rw [luxemburgPseudoNorm_def]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure] at hint
  set I₁ : ℝ≥0∞ := ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ₁
  set I₂ : ℝ≥0∞ := ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ₂
  have hle_or : I₁ ≤ 1 ∨ I₂ ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    rcases ht₁.eq_or_lt with rfl | ht₁_pos
    · have ht₂1 : t₂ = 1 := by linarith
      simp only [ht₂1, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one,
        one_smul] at hint
      exact not_lt_of_ge hint h2
    · simp only [smul_eq_mul] at hint
      have hlt₁ : ENNReal.ofReal t₁ * 1 < ENNReal.ofReal t₁ * I₁ :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr ht₁_pos).ne'
          ENNReal.ofReal_ne_top h1
      have hle₂ : ENNReal.ofReal t₂ * 1 ≤ ENNReal.ofReal t₂ * I₂ :=
        mul_le_mul_right h2.le _
      have hsum_one : ENNReal.ofReal t₁ * 1 + ENNReal.ofReal t₂ * 1 = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add ht₁ ht₂, ht, ENNReal.ofReal_one]
      have hlt_sum : (1 : ℝ≥0∞) < ENNReal.ofReal t₁ * I₁ + ENNReal.ofReal t₂ * I₂ := by
        rw [← hsum_one]
        exact ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top) hlt₁ hle₂
      exact not_lt_of_ge hint hlt_sum
  rcases hle_or with hI₁ | hI₂
  · exact (min_le_left _ _).trans (iInf₂_le_of_le c hc (iInf_le_of_le hI₁ le_rfl))
  · exact (min_le_right _ _).trans (iInf₂_le_of_le c hc (iInf_le_of_le hI₂ le_rfl))

/-- **Proposition 11.1, Part 2** (`Orlicz-norms6-Revision2.tex`, lines 1537–1542, eq. (11.3)):
if $L$ is positive homogeneous of order $p \ge 1$, the Luxemburg pseudo-norm is concave with
respect to the underlying measure:
$$\|u\|_{L(t_1 \mu_1 + t_2 \mu_2)} \ge t_1 \|u\|_{L(\mu_1)} + t_2 \|u\|_{L(\mu_2)}.$$ -/
theorem luxemburgPseudoNorm_concave_measure_of_posHomogeneous
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    {p : ℝ} (hp : 1 ≤ p)
    (hL_hom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = ENNReal.ofReal (r ^ p) * L x)
    {μ₁ μ₂ : Measure Ω}
    {u : Ω → E} (hu : @Measurable Ω E _ (borel E) u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    ENNReal.ofReal t₁ * luxemburgPseudoNorm L μ₁ u +
      ENNReal.ofReal t₂ * luxemburgPseudoNorm L μ₂ u ≤
        luxemburgPseudoNorm L (ENNReal.ofReal t₁ • μ₁ + ENNReal.ofReal t₂ • μ₂) u := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · have ht₂1 : t₂ = 1 := by linarith
    simp [ht₂1]
  rcases ht₂.eq_or_lt with rfl | ht₂_pos
  · have ht₁1 : t₁ = 1 := by linarith
    simp [ht₁1]
  set μ : Measure Ω := ENNReal.ofReal t₁ • μ₁ + ENNReal.ofReal t₂ • μ₂
  have hfin_imp : ∀ {ν : Measure Ω} {t : ℝ}, 0 < t →
      ENNReal.ofReal t • ν ≤ μ → luxemburgPseudoNorm L μ u < ∞ →
      luxemburgPseudoNorm L ν u < ∞ := by
    intro ν t ht_pos hle_meas htop_μ
    rw [luxemburgPseudoNorm_def] at htop_μ
    simp only [iInf_lt_iff] at htop_μ
    obtain ⟨c, hc_pos, hc_int, _⟩ := htop_μ
    have ht_int : ENNReal.ofReal t * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂ν ≤ 1 := by
      calc ENNReal.ofReal t * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂ν
          = ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(ENNReal.ofReal t • ν) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ := lintegral_mono' hle_meas le_rfl
        _ ≤ 1 := hc_int
    have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht_pos).ne'
    have ht_ne_top : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
    have hint_le : ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂ν ≤ (ENNReal.ofReal t)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le]
      rwa [mul_comm]
    set M_real : ℝ := max 1 (t⁻¹ ^ (1 / p))
    have hM_pos : 0 < M_real := zero_lt_one.trans_le (le_max_left 1 _)
    set M : ℝ≥0 := ⟨M_real, hM_pos.le⟩
    have ht_inv_le : t⁻¹ ≤ M_real ^ p := by
      have h1 : t⁻¹ ^ (1 / p) ≤ M_real := le_max_right 1 _
      calc t⁻¹ = (t⁻¹ ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul (inv_nonneg.mpr ht_pos.le), one_div_mul_cancel hp_pos.ne',
              Real.rpow_one]
        _ ≤ M_real ^ p := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr ht_pos.le) _) h1
              hp_pos.le
    set c' : ℝ≥0 := M * c
    have hc'_pos : 0 < c' := mul_pos hM_pos hc_pos
    have hc'_int : ∫⁻ ω, L ((c' : ℝ)⁻¹ • u ω) ∂ν ≤ 1 := by
      have hscale : ∀ ω, L ((c' : ℝ)⁻¹ • u ω) =
          ENNReal.ofReal ((M_real ^ p)⁻¹) * L ((c : ℝ)⁻¹ • u ω) := by
        intro ω
        have hvec : (c' : ℝ)⁻¹ • u ω = M_real⁻¹ • ((c : ℝ)⁻¹ • u ω) := by
          simp only [c', NNReal.coe_mul, mul_inv, smul_smul]
          rfl
        rw [hvec, hL_hom _ _ (inv_nonneg.mpr hM_pos.le), Real.inv_rpow hM_pos.le]
      simp_rw [hscale]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal ((M_real ^ p)⁻¹) * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂ν
          ≤ ENNReal.ofReal t * (ENNReal.ofReal t)⁻¹ := by
            refine mul_le_mul ?_ hint_le bot_le bot_le
            have hinv_le : (M_real ^ p)⁻¹ ≤ t := by
              rw [inv_le_comm₀ (Real.rpow_pos_of_pos hM_pos p) ht_pos]
              exact ht_inv_le
            exact ENNReal.ofReal_le_ofReal hinv_le
        _ = 1 := ENNReal.mul_inv_cancel ht_ne0 ht_ne_top
    rw [luxemburgPseudoNorm_def]
    exact lt_of_le_of_lt (iInf₂_le_of_le c' hc'_pos (iInf_le_of_le hc'_int le_rfl))
      ENNReal.coe_lt_top
  rcases eq_top_or_lt_top (luxemburgPseudoNorm L μ u) with htop_μ | hlt_μ
  · rw [htop_μ]
    exact le_top
  have hlt₁ : luxemburgPseudoNorm L μ₁ u < ∞ :=
    hfin_imp ht₁_pos (Measure.le_add_right le_rfl) hlt_μ
  have hlt₂ : luxemburgPseudoNorm L μ₂ u < ∞ :=
    hfin_imp ht₂_pos (Measure.le_add_left le_rfl) hlt_μ
  set r₁ : ℝ := (luxemburgPseudoNorm L μ₁ u).toReal
  set r₂ : ℝ := (luxemburgPseudoNorm L μ₂ u).toReal
  have hr₁_nonneg : 0 ≤ r₁ := ENNReal.toReal_nonneg
  have hr₂_nonneg : 0 ≤ r₂ := ENNReal.toReal_nonneg
  have hr₁_ofReal : ENNReal.ofReal r₁ = luxemburgPseudoNorm L μ₁ u :=
    ENNReal.ofReal_toReal hlt₁.ne
  have hr₂_ofReal : ENNReal.ofReal r₂ = luxemburgPseudoNorm L μ₂ u :=
    ENNReal.ofReal_toReal hlt₂.ne
  set R : ℝ := t₁ * r₁ + t₂ * r₂
  have hR_nonneg : 0 ≤ R := by positivity
  have hlhs_eq : ENNReal.ofReal t₁ * luxemburgPseudoNorm L μ₁ u +
      ENNReal.ofReal t₂ * luxemburgPseudoNorm L μ₂ u = ENNReal.ofReal R := by
    rw [← hr₁_ofReal, ← hr₂_ofReal, ← ENNReal.ofReal_mul ht₁, ← ENNReal.ofReal_mul ht₂,
      ← ENNReal.ofReal_add (mul_nonneg ht₁ hr₁_nonneg) (mul_nonneg ht₂ hr₂_nonneg)]
  rw [hlhs_eq, luxemburgPseudoNorm_def]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
  rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
  · rw [← hR0, ENNReal.ofReal_zero]
    exact bot_le
  by_contra hlt_c
  push Not at hlt_c
  have hc_lt_R : (c : ℝ) < R := by
    rw [← ENNReal.ofReal_coe_nnreal] at hlt_c
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hlt_c
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  set θ : ℝ := (c : ℝ) / R
  have hθ_pos : 0 < θ := div_pos hc_real_pos hR_pos
  have hθ_lt_one : θ < 1 := (div_lt_one hR_pos).mpr hc_lt_R
  have hslice_strict : ∀ {ν : Measure Ω} {r : ℝ}, 0 < r →
      ENNReal.ofReal r = luxemburgPseudoNorm L ν u →
      ENNReal.ofReal ((θ * r / (c : ℝ)) ^ p) < ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂ν := by
    intro ν r hr_pos hr_eq
    set α : ℝ := θ * r / (c : ℝ)
    have hα_pos : 0 < α := by positivity
    set c_sub : ℝ≥0 := ⟨θ * r, mul_nonneg hθ_pos.le hr_pos.le⟩
    have hc_sub_pos : 0 < c_sub := mul_pos hθ_pos hr_pos
    have hc_sub_lt : (c_sub : ℝ≥0∞) < luxemburgPseudoNorm L ν u := by
      rw [← hr_eq, ← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr ?_
      change θ * r < r
      nlinarith
    have hgt_one : 1 < ∫⁻ ω, L ((c_sub : ℝ)⁻¹ • u ω) ∂ν := by
      by_contra hle_one
      push Not at hle_one
      exact not_lt_of_ge ((luxemburgPseudoNorm_le_coe_iff hL ν hu hc_sub_pos).mpr hle_one)
        hc_sub_lt
    have hscale : ∀ ω, L ((c : ℝ)⁻¹ • u ω) =
        ENNReal.ofReal (α ^ p) * L ((c_sub : ℝ)⁻¹ • u ω) := fun ω ↦ by
      have hvec : (c : ℝ)⁻¹ • u ω = α • ((c_sub : ℝ)⁻¹ • u ω) := by
        simp only [α, c_sub, smul_smul]
        congr 1
        change (c : ℝ)⁻¹ = (θ * r / (c : ℝ)) * (θ * r)⁻¹
        field_simp [hc_real_pos.ne', (mul_pos hθ_pos hr_pos).ne']
      rw [hvec, hL_hom _ _ hα_pos.le]
    simp_rw [hscale]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← mul_one (ENNReal.ofReal (α ^ p))]
    exact ENNReal.mul_lt_mul_right
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hα_pos p)).ne'
      ENNReal.ofReal_ne_top hgt_one
  have hslice_bound : ∀ {ν : Measure Ω} {r : ℝ}, 0 ≤ r →
      ENNReal.ofReal r = luxemburgPseudoNorm L ν u →
      ENNReal.ofReal ((θ * r / (c : ℝ)) ^ p) ≤ ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂ν := by
    intro ν r hr_nonneg hr_eq
    rcases hr_nonneg.eq_or_lt with rfl | hr_pos
    · simp [Real.zero_rpow hp_pos.ne']
    · exact (hslice_strict hr_pos hr_eq).le
  set α₁ : ℝ := θ * r₁ / (c : ℝ)
  set α₂ : ℝ := θ * r₂ / (c : ℝ)
  have hα₁_nonneg : 0 ≤ α₁ := by positivity
  have hα₂_nonneg : 0 ≤ α₂ := by positivity
  have hα_comb : t₁ * α₁ + t₂ * α₂ = 1 := by
    have h1 : α₁ = r₁ / R := by dsimp only [α₁, θ]; field_simp [hc_real_pos.ne']
    have h2 : α₂ = r₂ / R := by dsimp only [α₂, θ]; field_simp [hc_real_pos.ne']
    rw [h1, h2, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_self hR_pos.ne'
  have hconv_rpow : (1 : ℝ) ≤ t₁ * α₁ ^ p + t₂ * α₂ ^ p := by
    have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr hα₁_nonneg) (mem_Ici.mpr hα₂_nonneg)
      ht₁ ht₂ ht
    simp only [smul_eq_mul, hα_comb, Real.one_rpow] at hconv
    exact hconv
  have hb₁ := hslice_bound hr₁_nonneg hr₁_ofReal
  have hb₂ := hslice_bound hr₂_nonneg hr₂_ofReal
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure] at hint
  simp only [smul_eq_mul] at hint
  have hstrict : (1 : ℝ≥0∞) <
      ENNReal.ofReal t₁ * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ₁ +
        ENNReal.ofReal t₂ * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ₂ := by
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t₁ * α₁ ^ p + t₂ * α₂ ^ p) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hconv_rpow
    have hstrict_term : ENNReal.ofReal (t₁ * α₁ ^ p + t₂ * α₂ ^ p) <
        ENNReal.ofReal t₁ * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ₁ +
          ENNReal.ofReal t₂ * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ₂ := by
      rw [ENNReal.ofReal_add (mul_nonneg ht₁ (Real.rpow_nonneg hα₁_nonneg p))
          (mul_nonneg ht₂ (Real.rpow_nonneg hα₂_nonneg p)),
        ENNReal.ofReal_mul ht₁, ENNReal.ofReal_mul ht₂]
      by_cases hr₁_pos : 0 < r₁
      · exact ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr ht₁_pos).ne' ENNReal.ofReal_ne_top
            (hslice_strict hr₁_pos hr₁_ofReal))
          (mul_le_mul_right hb₂ _)
      · have hr₁0 : r₁ = 0 := le_antisymm (le_of_not_gt hr₁_pos) hr₁_nonneg
        have hr₂_pos : 0 < r₂ := by
          by_contra hr₂0
          have hr₂_eq : r₂ = 0 := le_antisymm (le_of_not_gt hr₂0) hr₂_nonneg
          simp [R, hr₁0, hr₂_eq] at hR_pos
        exact ENNReal.add_lt_add_of_le_of_lt
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (mul_le_mul_right hb₁ _)
          (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr ht₂_pos).ne' ENNReal.ofReal_ne_top
            (hslice_strict hr₂_pos hr₂_ofReal))
    exact h1_le.trans_lt hstrict_term
  exact not_lt_of_ge hint hstrict

end Proposition111

/-! ### 3. Continuous Mixtures and Proposition 11.2 -/

section ContinuousMixtures

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Unified continuous-mixture inequality for convolutions `Measure.conv μ κ`: if
$\gamma \in (0, 1]$ is approximated from below by $a + b$ with $a \le 0 < b$ for affine minorants
$L(r \cdot x) \ge (a + br)_+ L(x)$, then
$$\|u\|_{L(\mu * \kappa)} \ge \gamma \int_G \|u(x + y)\|_{L(\mu)}\,d\kappa(y).$$ -/
private theorem luxemburgPseudoNorm_conv_ge_of_affine_minorant
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le_one : γ ≤ 1)
    (hminor : ∀ c₀ : ℝ, c₀ < γ → ∃ a b : ℝ, c₀ < a + b ∧ a ≤ 0 ∧ 0 < b ∧
      ∀ (x : E) (r : ℝ), 0 ≤ r → ENNReal.ofReal (a + b * r) * L x ≤ L (r • x))
    {μ κ : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    {u : G → E} (hu : @Measurable G E _ (borel E) u) :
    ENNReal.ofReal γ * ∫⁻ y : G, luxemburgPseudoNorm L μ (fun x ↦ u (x + y)) ∂κ ≤
      luxemburgPseudoNorm L (Measure.conv μ κ) u := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set f : G → ℝ≥0∞ := fun y ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x + y))
  have hf_meas : Measurable f := measurable_luxemburgPseudoNorm_translate hL μ hu
  have hconv_eq : ∀ s : ℝ,
      ∫⁻ z : G, L (s • u z) ∂(Measure.conv μ κ) =
        ∫⁻ y : G, ∫⁻ x : G, L (s • u (x + y)) ∂μ ∂κ := by
    intro s
    have hmeas_s : Measurable fun z : G ↦ L (s • u z) :=
      hL.1.measurable.comp (hu.const_smul s)
    have hjoint : AEMeasurable (fun p : G × G ↦ L (s • u (p.1 + p.2))) (μ.prod κ) :=
      (hL.1.measurable.comp ((hu.comp measurable_add).const_smul s)).aemeasurable
    rw [Measure.lintegral_conv hmeas_s, lintegral_lintegral_swap hjoint]
  rw [luxemburgPseudoNorm_def]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hint_iter : ∫⁻ y : G, ∫⁻ x : G, L ((c : ℝ)⁻¹ • u (x + y)) ∂μ ∂κ ≤ 1 := by
    rwa [← hconv_eq (c : ℝ)⁻¹]
  obtain ⟨a₀, b₀, hab₀_gt, _, hb₀_pos, hminor₀⟩ := hminor (γ / 2) (half_lt_self hγ_pos)
  have hab₀_pos : 0 < a₀ + b₀ := (half_pos hγ_pos).trans hab₀_gt
  have hae_int_fin : ∀ᵐ y ∂κ, ∫⁻ x : G, L ((c : ℝ)⁻¹ • u (x + y)) ∂μ < ∞ := by
    have hinner_meas : Measurable fun y : G ↦ ∫⁻ x : G, L ((c : ℝ)⁻¹ • u (x + y)) ∂μ :=
      (hL.1.measurable.comp ((hu.comp measurable_add).const_smul (c : ℝ)⁻¹)).lintegral_prod_left'
    exact ae_lt_top hinner_meas (hint_iter.trans_lt ENNReal.one_lt_top).ne
  have hae_f_fin : ∀ᵐ y ∂κ, f y < ∞ := by
    filter_upwards [hae_int_fin] with y hy_fin
    set Iy : ℝ≥0∞ := ∫⁻ x : G, L ((c : ℝ)⁻¹ • u (x + y)) ∂μ
    set M_real : ℝ := max 1 ((|Iy.toReal - a₀| + 1) / b₀)
    have hM_pos : 0 < M_real := zero_lt_one.trans_le (le_max_left 1 _)
    set M : ℝ≥0 := ⟨M_real, hM_pos.le⟩
    have hIy_le : Iy ≤ ENNReal.ofReal (a₀ + b₀ * M_real) := by
      have h1 : (|Iy.toReal - a₀| + 1) / b₀ ≤ M_real := le_max_right 1 _
      have h2 : Iy.toReal ≤ a₀ + b₀ * M_real := by
        have := (div_le_iff₀ hb₀_pos).mp h1
        have habs : Iy.toReal - a₀ ≤ |Iy.toReal - a₀| := le_abs_self _
        linarith
      rw [← ENNReal.ofReal_toReal hy_fin.ne]
      exact ENNReal.ofReal_le_ofReal h2
    have habM_pos : 0 < a₀ + b₀ * M_real := by
      have h1 : (|Iy.toReal - a₀| + 1) / b₀ ≤ M_real := le_max_right 1 _
      have h2 : |Iy.toReal - a₀| + 1 ≤ b₀ * M_real := by
        linarith [(div_le_iff₀ hb₀_pos).mp h1, mul_comm M_real b₀]
      have h3 : Iy.toReal - a₀ ≤ |Iy.toReal - a₀| := le_abs_self _
      have hIy_nn : 0 ≤ Iy.toReal := ENNReal.toReal_nonneg
      linarith
    set c' : ℝ≥0 := M * c
    have hc'_pos : 0 < c' := mul_pos hM_pos hc
    have hc'_int : ∫⁻ x : G, L ((c' : ℝ)⁻¹ • u (x + y)) ∂μ ≤ 1 := by
      have hpt : ∀ x, ENNReal.ofReal (a₀ + b₀ * M_real) * L ((c' : ℝ)⁻¹ • u (x + y)) ≤
          L ((c : ℝ)⁻¹ • u (x + y)) := by
        intro x
        have hvec : (c : ℝ)⁻¹ • u (x + y) = M_real • ((c' : ℝ)⁻¹ • u (x + y)) := by
          simp only [c', NNReal.coe_mul, mul_inv, smul_smul]
          congr 1
          change (c : ℝ)⁻¹ = M_real * (M_real⁻¹ * (c : ℝ)⁻¹)
          field_simp [hM_pos.ne', hc_real_pos.ne']
        rw [hvec]
        exact hminor₀ _ M_real hM_pos.le
      have hmul_int : ENNReal.ofReal (a₀ + b₀ * M_real) *
          ∫⁻ x : G, L ((c' : ℝ)⁻¹ • u (x + y)) ∂μ ≤ Iy := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hpt
      have hne0 : ENNReal.ofReal (a₀ + b₀ * M_real) ≠ 0 := (ENNReal.ofReal_pos.mpr habM_pos).ne'
      calc ∫⁻ x : G, L ((c' : ℝ)⁻¹ • u (x + y)) ∂μ
          = (ENNReal.ofReal (a₀ + b₀ * M_real))⁻¹ *
              (ENNReal.ofReal (a₀ + b₀ * M_real) *
                ∫⁻ x : G, L ((c' : ℝ)⁻¹ • u (x + y)) ∂μ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (a₀ + b₀ * M_real))⁻¹ * Iy := mul_le_mul_right hmul_int _
        _ ≤ (ENNReal.ofReal (a₀ + b₀ * M_real))⁻¹ * ENNReal.ofReal (a₀ + b₀ * M_real) :=
            mul_le_mul_right hIy_le _
        _ = 1 := ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top
    dsimp only [f]
    rw [luxemburgPseudoNorm_def]
    exact lt_of_le_of_lt (iInf₂_le_of_le c' hc'_pos (iInf_le_of_le hc'_int le_rfl))
      ENNReal.coe_lt_top
  by_contra hgt_c
  push Not at hgt_c
  have hgt_div : ENNReal.ofReal ((c : ℝ) / γ) < ∫⁻ y : G, f y ∂κ := by
    rw [ENNReal.ofReal_div_of_pos hγ_pos, ENNReal.div_lt_iff
      (Or.inl (ENNReal.ofReal_pos.mpr hγ_pos).ne') (Or.inl ENNReal.ofReal_ne_top)]
    simpa [mul_comm] using hgt_c
  obtain ⟨R', _, hR'_gt, hR'_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hgt_div
  have hc_div_nonneg : 0 ≤ (c : ℝ) / γ := div_nonneg hc_real_pos.le hγ_pos.le
  have hR'_gt_real : (c : ℝ) / γ < R' :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_div_nonneg).mp hR'_gt
  have hR'_pos : 0 < R' := (div_pos hc_real_pos hγ_pos).trans hR'_gt_real
  have hR'_lt_sub : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ENNReal.ofReal (R' / (1 - δ)) ≤ ∫⁻ y : G, f y ∂κ := by
    have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (R' / (1 - 1 / ((n : ℝ) + 2))))
        atTop (𝓝 (ENNReal.ofReal R')) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        dsimp [Function.comp_def]; push_cast; ring
      have h1 : Tendsto (fun n : ℕ ↦ R' / (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (R' / (1 - 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub h0) (by norm_num)
      rw [sub_zero, div_one] at h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hR'_lt))
    set δ : ℝ := 1 / ((N : ℝ) + 2)
    refine ⟨δ, by positivity, ?_, (hN N le_rfl).le⟩
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨δ, hδ_pos, hδ_lt_one, hδ_le_int⟩ := hR'_lt_sub
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have hc_div_R'_lt_γ : (c : ℝ) / R' < γ := (div_lt_iff₀ hR'_pos).mpr
    (by have := (div_lt_iff₀ hγ_pos).mp hR'_gt_real; linarith)
  set c₀ : ℝ := ((c : ℝ) / R' + γ) / 2
  have hc₀_gt : (c : ℝ) / R' < c₀ := by dsimp [c₀]; linarith
  have hc₀_lt : c₀ < γ := by dsimp [c₀]; linarith
  have hc₀_pos : 0 < c₀ := (div_pos hc_real_pos hR'_pos).trans hc₀_gt
  obtain ⟨a, b, hab_gt, ha_nonpos, hb_pos, hminor_ab⟩ := hminor c₀ hc₀_lt
  set a' : ℝ := -a
  have ha'_nonneg : 0 ≤ a' := neg_nonneg.mpr ha_nonpos
  have hae_slice : ∀ᵐ y ∂κ,
      ENNReal.ofReal (b * (1 - δ) / R') * f y ≤
        ENNReal.ofReal a' + ∫⁻ x : G, L ((R')⁻¹ • u (x + y)) ∂μ := by
    filter_upwards [hae_f_fin] with y hy_fin
    set ry : ℝ := (f y).toReal
    have hry_nonneg : 0 ≤ ry := ENNReal.toReal_nonneg
    have hry_ofReal : ENNReal.ofReal ry = f y := ENNReal.ofReal_toReal hy_fin.ne
    set rδ : ℝ := (1 - δ) * ry
    have hrδ_nonneg : 0 ≤ rδ := mul_nonneg h1δ_pos.le hry_nonneg
    set αy : ℝ := rδ / R'
    have hαy_nonneg : 0 ≤ αy := div_nonneg hrδ_nonneg hR'_pos.le
    have hpt_y : ENNReal.ofReal (a + b * αy) ≤
        ∫⁻ x : G, L ((R')⁻¹ • u (x + y)) ∂μ := by
      rcases hry_nonneg.eq_or_lt with hry0 | hry_pos
      · have hα0 : αy = 0 := by simp [αy, rδ, ← hry0]
        rw [hα0, mul_zero, add_zero, ENNReal.ofReal_of_nonpos ha_nonpos]
        exact bot_le
      · have hrδ_pos : 0 < rδ := mul_pos h1δ_pos hry_pos
        set c_sub : ℝ≥0 := ⟨rδ, hrδ_nonneg⟩
        have hc_sub_lt : (c_sub : ℝ≥0∞) < f y := by
          rw [← hry_ofReal, ← ENNReal.ofReal_coe_nnreal]
          refine (ENNReal.ofReal_lt_ofReal_iff hry_pos).mpr ?_
          change (1 - δ) * ry < ry
          nlinarith
        have hgt_one : 1 < ∫⁻ x : G, L ((c_sub : ℝ)⁻¹ • u (x + y)) ∂μ := by
          by_contra hle_one
          push Not at hle_one
          have hle_n := (luxemburgPseudoNorm_le_coe_iff hL μ (hu.comp (measurable_add_const y))
            (show (0 : ℝ≥0) < c_sub from hrδ_pos)).mpr hle_one
          exact not_lt_of_ge hle_n hc_sub_lt
        have hscale : ∀ x, ENNReal.ofReal (a + b * αy) * L ((c_sub : ℝ)⁻¹ • u (x + y)) ≤
            L ((R')⁻¹ • u (x + y)) := by
          intro x
          have hvec : (R')⁻¹ • u (x + y) = αy • ((c_sub : ℝ)⁻¹ • u (x + y)) := by
            simp only [αy, c_sub, smul_smul]
            congr 1
            change (R')⁻¹ = (rδ / R') * rδ⁻¹
            field_simp [hR'_pos.ne', hrδ_pos.ne']
          rw [hvec]
          exact hminor_ab _ αy hαy_nonneg
        have hmul_int : ENNReal.ofReal (a + b * αy) *
            ∫⁻ x : G, L ((c_sub : ℝ)⁻¹ • u (x + y)) ∂μ ≤
            ∫⁻ x : G, L ((R')⁻¹ • u (x + y)) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hscale
        calc ENNReal.ofReal (a + b * αy)
            = ENNReal.ofReal (a + b * αy) * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal (a + b * αy) * ∫⁻ x : G, L ((c_sub : ℝ)⁻¹ • u (x + y)) ∂μ :=
              mul_le_mul_right hgt_one.le _
          _ ≤ ∫⁻ x : G, L ((R')⁻¹ • u (x + y)) ∂μ := hmul_int
    have hb_eq : ENNReal.ofReal (b * (1 - δ) / R') * f y = ENNReal.ofReal (b * αy) := by
      rw [← hry_ofReal, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [αy, rδ]
      ring
    rw [hb_eq]
    rcases le_total (a + b * αy) 0 with hle0 | hgt0
    · have hbα_le : b * αy ≤ a' := by dsimp [a']; linarith
      exact (ENNReal.ofReal_le_ofReal hbα_le).trans le_self_add
    · have hbα_eq : b * αy = a' + (a + b * αy) := by dsimp [a']; ring
      rw [hbα_eq, ENNReal.ofReal_add ha'_nonneg hgt0]
      exact add_le_add le_rfl hpt_y
  have hint_κ : ENNReal.ofReal (b * (1 - δ) / R') * ∫⁻ y : G, f y ∂κ ≤
      ENNReal.ofReal a' + ∫⁻ z : G, L ((R')⁻¹ • u z) ∂(Measure.conv μ κ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y : G, ENNReal.ofReal (b * (1 - δ) / R') * f y ∂κ
        ≤ ∫⁻ y : G, (ENNReal.ofReal a' + ∫⁻ x : G, L ((R')⁻¹ • u (x + y)) ∂μ) ∂κ :=
          lintegral_mono_ae hae_slice
      _ = ENNReal.ofReal a' + ∫⁻ y : G, ∫⁻ x : G, L ((R')⁻¹ • u (x + y)) ∂μ ∂κ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal a' + ∫⁻ z : G, L ((R')⁻¹ • u z) ∂(Measure.conv μ κ) := by
          rw [hconv_eq (R')⁻¹]
  have hb_le : ENNReal.ofReal b ≤
      ENNReal.ofReal a' + ∫⁻ z : G, L ((R')⁻¹ • u z) ∂(Measure.conv μ κ) := by
    calc ENNReal.ofReal b
        = ENNReal.ofReal ((b * (1 - δ) / R') * (R' / (1 - δ))) := by
          congr 1
          field_simp [h1δ_pos.ne', hR'_pos.ne']
      _ = ENNReal.ofReal (b * (1 - δ) / R') * ENNReal.ofReal (R' / (1 - δ)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (b * (1 - δ) / R') * ∫⁻ y : G, f y ∂κ :=
          mul_le_mul_right hδ_le_int _
      _ ≤ ENNReal.ofReal a' + ∫⁻ z : G, L ((R')⁻¹ • u z) ∂(Measure.conv μ κ) := hint_κ
  have hc₀_le_int : ENNReal.ofReal c₀ ≤ ∫⁻ z : G, L ((R')⁻¹ • u z) ∂(Measure.conv μ κ) := by
    have hb_decomp : ENNReal.ofReal b = ENNReal.ofReal a' + ENNReal.ofReal (a + b) := by
      have : b = a' + (a + b) := by dsimp [a']; ring
      conv_lhs => rw [this]
      exact ENNReal.ofReal_add ha'_nonneg (hc₀_pos.trans hab_gt).le
    rw [hb_decomp] at hb_le
    have hab_le := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hb_le
    exact (ENNReal.ofReal_le_ofReal hab_gt.le).trans hab_le
  exact not_ofReal_le_lintegral_of_div_lt hL (Measure.conv μ κ) u hc hR'_pos hc₀_gt
    (hc₀_lt.le.trans hγ_le_one) hint hc₀_le_int

/-- **Proposition 11.2** (`Orlicz-norms6-Revision2.tex`, lines 1583–1589, display (11.4), line
1587, $u(x + y)$ shift): if $L$ is positive homogeneous of order $p \ge 1$ and $u : G \to E$ is
Borel measurable, then for all probability measures $\mu$ and $\kappa$ on $G$,
$$\|u\|_{L(\mu * \kappa)} \ge \int_G \|u(x + y)\|_{L(\mu)}\,d\kappa(y).$$ -/
theorem luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    {p : ℝ} (hp : 1 ≤ p)
    (hL_hom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = ENNReal.ofReal (r ^ p) * L x)
    {μ κ : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    {u : G → E} (hu : @Measurable G E _ (borel E) u) :
    ∫⁻ y : G, luxemburgPseudoNorm L μ (fun x ↦ u (x + y)) ∂κ ≤
      luxemburgPseudoNorm L (Measure.conv μ κ) u := by
  have h := luxemburgPseudoNorm_conv_ge_of_affine_minorant (G := G) (μ := μ) (κ := κ)
    hL zero_lt_one le_rfl
    (fun c₀ _ ↦ ⟨1 - p, p, by linarith, by linarith, zero_lt_one.trans_le hp, fun x r hr ↦ by
      rw [hL_hom x r hr]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (one_sub_mul_add_mul_le_rpow hp hr)) _⟩)
    hu
  simpa using h

/-- **Corollary to Proposition 11.2 for symmetric mixing measures**: when $\kappa$ is invariant
under negation ($\kappa \circ (-1)^{-1} = \kappa$), the inequality holds with $u(x - y)$ as
written in display (11.4) (`Orlicz-norms6-Revision2.tex`, line 1587). -/
theorem luxemburgPseudoNorm_conv_ge_sub_integral_of_map_neg
    [MeasurableNeg G]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    {p : ℝ} (hp : 1 ≤ p)
    (hL_hom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = ENNReal.ofReal (r ^ p) * L x)
    {μ κ : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (hκ_symm : Measure.map Neg.neg κ = κ)
    {u : G → E} (hu : @Measurable G E _ (borel E) u) :
    ∫⁻ y : G, luxemburgPseudoNorm L μ (fun x ↦ u (x - y)) ∂κ ≤
      luxemburgPseudoNorm L (Measure.conv μ κ) u := by
  have hf_sub_meas : Measurable fun y : G ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x - y)) := by
    have heq : (fun y : G ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x - y))) =
        (fun y : G ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x + (-y)))) := by
      ext y; simp [sub_eq_add_neg]
    rw [heq]
    exact (measurable_luxemburgPseudoNorm_translate hL μ hu).comp measurable_neg
  have heq : ∫⁻ y : G, luxemburgPseudoNorm L μ (fun x ↦ u (x - y)) ∂κ =
      ∫⁻ y : G, luxemburgPseudoNorm L μ (fun x ↦ u (x + y)) ∂κ := by
    conv_lhs => rw [← hκ_symm]
    rw [lintegral_map hf_sub_meas measurable_neg]
    simp [sub_eq_add_neg]
  rw [heq]
  exact luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous hL hp hL_hom hu

/-- **Counterexample to the $u(x - y)$ shift in display (11.4) and the unnumbered display at
line 1624** (`Orlicz-norms6-Revision2.tex`, lines 1587 and 1624): for $L(x) = \|x\|$ on $\mathbb{R}$
(positive homogeneous of order $p = 1$, hence also two-sided $\Delta_2$ with $\gamma = 1$),
$u(x) = \max(-x, 0)$, $\mu = \delta_0$, and $\kappa = \delta_1$, we have $\mu * \kappa = \delta_1$
and $\|u\|_{L(\mu * \kappa)} = 0$, whereas $\int \|u(x - y)\|_{L(\mu)}\,d\kappa(y) = 1$. -/
theorem not_luxemburgPseudoNorm_conv_ge_sub_integral :
    ∃ (L : ℝ → ℝ≥0∞) (u : ℝ → ℝ) (μ κ : Measure ℝ),
      IsExtConvexCost L ∧
      (∀ (x : ℝ) (r : ℝ), 0 ≤ r → L (r • x) = ENNReal.ofReal (r ^ (1 : ℝ)) * L x) ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure κ ∧ Measurable u ∧
      luxemburgPseudoNorm L (Measure.conv μ κ) u <
        ∫⁻ y : ℝ, luxemburgPseudoNorm L μ (fun x ↦ u (x - y)) ∂κ := by
  let L : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖x‖
  let u : ℝ → ℝ := fun x ↦ max (-x) 0
  let μ : Measure ℝ := Measure.dirac 0
  let κ : Measure ℝ := Measure.dirac 1
  have hL : IsExtConvexCost L := by
    refine ⟨(ENNReal.continuous_ofReal.comp continuous_norm).lowerSemicontinuous,
      fun x y a b hab ↦ ?_, by simp [L], fun x hx ↦ ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx),
      1, zero_lt_one, fun x _ ↦ ENNReal.ofReal_lt_top⟩
    dsimp only [L]
    have hnorm : ‖(a : ℝ) • x + (b : ℝ) • y‖ ≤ (a : ℝ) * ‖x‖ + (b : ℝ) * ‖y‖ := by
      calc ‖(a : ℝ) • x + (b : ℝ) • y‖
          ≤ ‖(a : ℝ) • x‖ + ‖(b : ℝ) • y‖ := norm_add_le _ _
        _ = (a : ℝ) * ‖x‖ + (b : ℝ) * ‖y‖ := by
          simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
    calc ENNReal.ofReal ‖a • x + b • y‖
        ≤ ENNReal.ofReal ((a : ℝ) * ‖x‖ + (b : ℝ) * ‖y‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = (a : ℝ≥0∞) * ENNReal.ofReal ‖x‖ + (b : ℝ≥0∞) * ENNReal.ofReal ‖y‖ := by
          rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (norm_nonneg x))
              (mul_nonneg (NNReal.coe_nonneg b) (norm_nonneg y)),
            ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_mul (NNReal.coe_nonneg b),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hL_hom : ∀ (x : ℝ) (r : ℝ), 0 ≤ r → L (r • x) = ENNReal.ofReal (r ^ (1 : ℝ)) * L x := by
    intro x r hr
    dsimp only [L]
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_one, smul_eq_mul, abs_mul, abs_of_nonneg hr, ENNReal.ofReal_mul hr]
  have hu_meas : Measurable u := measurable_id.neg.max measurable_const
  have hconv_dirac : Measure.conv μ κ = Measure.dirac 1 := by
    simp [μ, κ]
  have hlhs_zero : luxemburgPseudoNorm L (Measure.conv μ κ) u = 0 := by
    rw [hconv_dirac, luxemburgPseudoNorm_def]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hint : ∫⁻ z, L ((ε : ℝ)⁻¹ • u z) ∂(Measure.dirac 1) ≤ 1 := by
      rw [lintegral_dirac' _ (by fun_prop)]
      simp [L, u]
    exact iInf₂_le_of_le ε hε (iInf_le_of_le hint le_rfl)
  have hrhs_ge : 1 ≤ ∫⁻ y : ℝ, luxemburgPseudoNorm L μ (fun x ↦ u (x - y)) ∂κ := by
    have hf_sub_meas : Measurable fun y : ℝ ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x - y)) := by
      have heq : (fun y : ℝ ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x - y))) =
          (fun y : ℝ ↦ luxemburgPseudoNorm L μ (fun x ↦ u (x + (-y)))) := by
        ext y; simp [sub_eq_add_neg]
      rw [heq]
      exact (measurable_luxemburgPseudoNorm_translate hL μ hu_meas).comp measurable_neg
    dsimp only [κ]
    rw [lintegral_dirac' _ hf_sub_meas, luxemburgPseudoNorm_def]
    refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
    dsimp only [μ] at hint
    rw [lintegral_dirac' _ (by fun_prop)] at hint
    have hval : L ((c : ℝ)⁻¹ • u (0 - 1)) = (c : ℝ≥0∞)⁻¹ := by
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have hu01 : u (0 - 1) = 1 := by norm_num [u]
      rw [hu01, smul_eq_mul, mul_one]
      dsimp only [L]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_coe_nnreal]
    rw [hval] at hint
    exact ENNReal.inv_le_one.mp hint
  exact ⟨L, u, μ, κ, hL, hL_hom, inferInstance, inferInstance, hu_meas,
    hlhs_zero ▸ zero_lt_one.trans_le hrhs_ge⟩

end ContinuousMixtures

/-! ### 4. The Concavity Factor $\gamma(p_1, p_0)$ (Eq. (11.5)) -/

section ConcavityFactor

/-- The concavity factor $\gamma(p_1, p_0) = \sup \{a + b : a + b r \le \min(r^{p_1}, r^{p_0})
\text{ for all } r \ge 0\}$ defined in eq. (11.5) (`Orlicz-norms6-Revision2.tex`, line 1596). -/
@[expose] noncomputable def concavityFactor (p₁ p₀ : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ a b : ℝ, a + b = c ∧ ∀ r : ℝ, 0 ≤ r → a + b * r ≤ min (r ^ p₁) (r ^ p₀)}

/-- Definitional unfolding of `concavityFactor`. -/
lemma concavityFactor_def (p₁ p₀ : ℝ) :
    concavityFactor p₁ p₀ =
      sSup {c : ℝ | ∃ a b : ℝ, a + b = c ∧ ∀ r : ℝ, 0 ≤ r → a + b * r ≤ min (r ^ p₁) (r ^ p₀)} :=
  rfl

private def concavityMinorantSet (p₁ p₀ : ℝ) : Set ℝ :=
  {c : ℝ | ∃ a b : ℝ, a + b = c ∧ ∀ r : ℝ, 0 ≤ r → a + b * r ≤ min (r ^ p₁) (r ^ p₀)}

private lemma concavityMinorantSet_nonempty (p₁ p₀ : ℝ) :
    (concavityMinorantSet p₁ p₀).Nonempty :=
  ⟨0, 0, 0, add_zero 0, fun r hr ↦ by
    simp only [zero_mul, add_zero, le_min_iff]
    exact ⟨Real.rpow_nonneg hr p₁, Real.rpow_nonneg hr p₀⟩⟩

private lemma concavityMinorantSet_bddAbove (p₁ p₀ : ℝ) :
    BddAbove (concavityMinorantSet p₁ p₀) := by
  refine ⟨1, ?_⟩
  rintro c ⟨a, b, rfl, hmin⟩
  have h1 := hmin 1 zero_le_one
  simp only [mul_one, Real.one_rpow, min_self] at h1
  exact h1

/-- **Line 1598, Part 1** (`Orlicz-norms6-Revision2.tex`): for $1 \le p_0 \le p_1$, the concavity
factor satisfies $0 < \gamma(p_1, p_0) \le 1$. -/
theorem concavityFactor_pos_and_le_one {p₁ p₀ : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ ≤ p₁) :
    0 < concavityFactor p₁ p₀ ∧ concavityFactor p₁ p₀ ≤ 1 := by
  have hp₁ : 1 ≤ p₁ := hp₀.trans hp
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  refine ⟨?_, csSup_le (concavityMinorantSet_nonempty p₁ p₀) ?_⟩
  · set a : ℝ := min (-1 / 2) ((1 / 2 : ℝ) ^ p₁ - 1)
    have hmem : a + 1 ∈ concavityMinorantSet p₁ p₀ := by
      refine ⟨a, 1, rfl, fun r hr ↦ ?_⟩
      rw [one_mul, le_min_iff]
      rcases hr.eq_or_lt with rfl | hr_pos
      · rw [Real.zero_rpow hp₁_pos.ne', Real.zero_rpow (zero_lt_one.trans_le hp₀).ne']
        have ha_neg : a ≤ 0 := (min_le_left _ _).trans (by norm_num)
        exact ⟨by linarith, by linarith⟩
      · rcases le_total r 1 with hr1 | hr1
        · have hrp₁_le_rp₀ : r ^ p₁ ≤ r ^ p₀ := Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hp
          suffices h : a + r ≤ r ^ p₁ from ⟨h, h.trans hrp₁_le_rp₀⟩
          rcases le_total r (1 / 2) with hr_half | hr_half
          · have ha1 : a ≤ -1 / 2 := min_le_left _ _
            calc a + r ≤ -1 / 2 + 1 / 2 := add_le_add ha1 hr_half
              _ = 0 := by ring
              _ ≤ r ^ p₁ := Real.rpow_nonneg hr_pos.le p₁
          · have ha2 : a ≤ (1 / 2 : ℝ) ^ p₁ - 1 := min_le_right _ _
            calc a + r ≤ ((1 / 2 : ℝ) ^ p₁ - 1) + 1 := add_le_add ha2 hr1
              _ = (1 / 2 : ℝ) ^ p₁ := by ring
              _ ≤ r ^ p₁ := Real.rpow_le_rpow (by norm_num) hr_half hp₁_pos.le
        · have hr_le_rp₁ : r ≤ r ^ p₁ := by
            simpa using Real.rpow_le_rpow_of_exponent_le hr1 hp₁
          have hr_le_rp₀ : r ≤ r ^ p₀ := by
            simpa using Real.rpow_le_rpow_of_exponent_le hr1 hp₀
          have ha_neg : a ≤ 0 := (min_le_left _ _).trans (by norm_num)
          exact ⟨by linarith, by linarith⟩
    have hpos_val : 0 < a + 1 := by
      dsimp only [a]
      rw [min_add]
      refine lt_min (by norm_num) ?_
      have : 0 < (1 / 2 : ℝ) ^ p₁ := Real.rpow_pos_of_pos (by norm_num) p₁
      linarith
    exact hpos_val.trans_le (le_csSup (concavityMinorantSet_bddAbove p₁ p₀) hmem)
  · rintro c ⟨a, b, rfl, hmin⟩
    have h1 := hmin 1 zero_le_one
    simp only [mul_one, Real.one_rpow, min_self] at h1
    exact h1

/-- **Line 1598, Part 2** (`Orlicz-norms6-Revision2.tex`): for $1 \le p_0 \le p_1$,
$\gamma(p_1, p_0) = 1$ if and only if $p_1 = p_0$. -/
theorem concavityFactor_eq_one_iff {p₁ p₀ : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ ≤ p₁) :
    concavityFactor p₁ p₀ = 1 ↔ p₁ = p₀ := by
  have hp₁ : 1 ≤ p₁ := hp₀.trans hp
  refine ⟨fun hγ_one ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    have hlt : p₀ < p₁ := lt_of_le_of_ne hp (Ne.symm hne)
    have hex : ∀ n : ℕ, ∃ a b : ℝ,
        1 - 1 / ((n : ℝ) + 1) < a + b ∧
        ∀ r : ℝ, 0 ≤ r → a + b * r ≤ min (r ^ p₁) (r ^ p₀) := by
      intro n
      have hlt_sSup : 1 - 1 / ((n : ℝ) + 1) < concavityFactor p₁ p₀ := by
        rw [hγ_one]
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨c, ⟨a, b, rfl, hmin⟩, hc_gt⟩ :=
        exists_lt_of_lt_csSup (concavityMinorantSet_nonempty p₁ p₀) hlt_sSup
      exact ⟨a, b, hc_gt, hmin⟩
    choose a b hab_gt hmin using hex
    have hb_bdd : ∀ n : ℕ, b n ∈ Icc (-2 * (1 / 2 : ℝ) ^ p₁) ((2 : ℝ) ^ p₀) := by
      intro n
      have hc_nonneg : 0 ≤ a n + b n := by
        have h1 : 1 - 1 / ((n : ℝ) + 1) ≤ a n + b n := (hab_gt n).le
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have h_half := hmin n (1 / 2) (by norm_num)
      have h_half' : a n + b n * (1 / 2) ≤ (1 / 2 : ℝ) ^ p₁ := h_half.trans (min_le_left _ _)
      have h_two := hmin n 2 (by norm_num)
      have h_two' : a n + b n * 2 ≤ (2 : ℝ) ^ p₀ := h_two.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨b_star, _, φ, hφ_mono, hb_lim⟩ :=
      isCompact_Icc.tendsto_subseq hb_bdd
    have ha_lim : Tendsto (fun n : ℕ ↦ a (φ n)) atTop (𝓝 (1 - b_star)) := by
      have hc_lim : Tendsto (fun n : ℕ ↦ a (φ n) + b (φ n)) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ ↦ 1 - 1 / (((φ n : ℕ) : ℝ) + 1)) (h := fun _ ↦ 1) ?_
          tendsto_const_nhds (fun n ↦ (hab_gt (φ n)).le) (fun n ↦ ?_)
        · have h0 : Tendsto (fun n : ℕ ↦ 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          simpa using tendsto_const_nhds.sub h0
        · have h1 := hmin (φ n) 1 zero_le_one
          simp only [mul_one, Real.one_rpow, min_self] at h1
          exact h1
      simpa using hc_lim.sub hb_lim
    have hlim_min : ∀ r : ℝ, 0 ≤ r → (1 - b_star) + b_star * r ≤ min (r ^ p₁) (r ^ p₀) := by
      intro r hr
      have ht : Tendsto (fun n : ℕ ↦ a (φ n) + b (φ n) * r) atTop
          (𝓝 ((1 - b_star) + b_star * r)) :=
        ha_lim.add (hb_lim.mul tendsto_const_nhds)
      exact le_of_tendsto' ht fun n ↦ hmin (φ n) r hr
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp [Function.comp_def]; push_cast; ring
    have hp₁_le : p₁ ≤ b_star := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ p₁) p₁ 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := p₁) (Or.inl one_ne_zero)
      let t : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 2))
      have ht_neg : ∀ n : ℕ, t n < 0 := fun n ↦ neg_lt_zero.mpr (by positivity)
      have ht_nonneg : ∀ n : ℕ, 0 ≤ 1 + t n := fun n ↦ by
        change 0 ≤ 1 + -(1 / ((n : ℝ) + 2))
        have : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have ht_within : Tendsto t atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa [t] using h0.neg)
          (Eventually.of_forall fun n ↦ (ht_neg n).ne)
      have hseq_lim : Tendsto (fun n : ℕ ↦ (t n)⁻¹ * ((1 + t n) ^ p₁ - 1)) atTop (𝓝 p₁) := by
        simpa [Function.comp_def, smul_eq_mul] using hd1.tendsto_slope_zero.comp ht_within
      refine le_of_tendsto' hseq_lim fun n ↦ ?_
      have hm := (hlim_min (1 + t n) (ht_nonneg n)).trans (min_le_left _ _)
      have hlin : (1 - b_star) + b_star * (1 + t n) = 1 + b_star * t n := by ring
      rw [hlin] at hm
      have hmul := mul_le_mul_of_nonpos_left (show b_star * t n ≤ (1 + t n) ^ p₁ - 1 by linarith)
        (inv_nonpos.mpr (ht_neg n).le)
      rwa [show (t n)⁻¹ * (b_star * t n) = b_star by field_simp [(ht_neg n).ne]] at hmul
    have hb_le_p₀ : b_star ≤ p₀ := by
      have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ p₀) p₀ 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := p₀) (Or.inl one_ne_zero)
      let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
      have ht_within : Tendsto t atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
          (Eventually.of_forall fun n ↦ (ht_pos n).ne')
      have hseq_lim : Tendsto (fun n : ℕ ↦ (t n)⁻¹ * ((1 + t n) ^ p₀ - 1)) atTop (𝓝 p₀) := by
        simpa [Function.comp_def, smul_eq_mul] using hd0.tendsto_slope_zero.comp ht_within
      refine ge_of_tendsto' hseq_lim fun n ↦ ?_
      have hm := (hlim_min (1 + t n) (by linarith [ht_pos n])).trans (min_le_right _ _)
      have hlin : (1 - b_star) + b_star * (1 + t n) = 1 + b_star * t n := by ring
      rw [hlin] at hm
      have hmul := mul_le_mul_of_nonneg_left (show b_star * t n ≤ (1 + t n) ^ p₀ - 1 by linarith)
        (inv_nonneg.mpr (ht_pos n).le)
      rwa [show (t n)⁻¹ * (b_star * t n) = b_star by field_simp [(ht_pos n).ne']] at hmul
    linarith
  · subst heq
    refine le_antisymm
      (csSup_le (concavityMinorantSet_nonempty p₁ p₁)
        fun c ⟨a, b, hab, hmin⟩ ↦ by rw [← hab]; simpa using hmin 1 zero_le_one) ?_
    have hmem : (1 : ℝ) ∈ concavityMinorantSet p₁ p₁ :=
      ⟨1 - p₁, p₁, sub_add_cancel 1 p₁, fun r hr ↦ by
        rw [min_self]
        exact one_sub_mul_add_mul_le_rpow hp₁ hr⟩
    exact le_csSup (concavityMinorantSet_bddAbove p₁ p₁) hmem

end ConcavityFactor

/-! ### 5. Proposition 11.3: $\gamma$-Concavity under the Two-Sided $\Delta_2$-Condition -/

section Proposition113

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isRadialConvexCost_toReal {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (hL_fin : ∀ x : E, L x < ∞) :
    IsRadialConvexCost (fun x : E ↦ (L x).toReal) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun _ ↦ ENNReal.toReal_nonneg,
    by simp [hL.2.2.1], fun x hx ↦ ENNReal.toReal_pos (hL.2.2.2.1 x hx).ne' (hL_fin x).ne⟩
  set a' : ℝ≥0 := ⟨a, ha⟩
  set b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  have hconv := hL.2.1 x y a' b' hab'
  have hfin₁ : (a' : ℝ≥0∞) * L x ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (hL_fin x).ne
  have hfin₂ : (b' : ℝ≥0∞) * L y ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (hL_fin y).ne
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hconv
  simp only [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul,
    ENNReal.coe_toReal] at htoReal
  exact htoReal

private lemma ofReal_lowerYoungRatio_mul_le {L : E → ℝ≥0∞}
    (hL : IsExtConvexCost L) (hL_fin : ∀ x : E, L x < ∞)
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (lowerYoungRatio (fun y : E ↦ (L y).toReal) r) * L x ≤ L (r • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hL.2.2.1]
  · set L₀ : E → ℝ := fun y ↦ (L y).toReal
    have hL₀ : IsRadialConvexCost L₀ := isRadialConvexCost_toReal hL hL_fin
    have hbdd : BddBelow ((fun y : E ↦ L₀ (r • y) / L₀ y) '' {y : E | y ≠ 0}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, -, rfl⟩
      exact div_nonneg (hL₀.2.1 _) (hL₀.2.1 _)
    have hle_div : lowerYoungRatio L₀ r ≤ L₀ (r • x) / L₀ x := by
      rw [lowerYoungRatio_def, ite_eq_left hr]
      exact csInf_le hbdd ⟨x, hx, rfl⟩
    have hLx_pos : 0 < L₀ x := hL₀.2.2.2 x hx
    have hmul : lowerYoungRatio L₀ r * L₀ x ≤ L₀ (r • x) := (le_div_iff₀ hLx_pos).mp hle_div
    calc ENNReal.ofReal (lowerYoungRatio L₀ r) * L x
        = ENNReal.ofReal (lowerYoungRatio L₀ r) * ENNReal.ofReal (L₀ x) := by
          rw [ENNReal.ofReal_toReal (hL_fin x).ne]
      _ = ENNReal.ofReal (lowerYoungRatio L₀ r * L₀ x) :=
          (ENNReal.ofReal_mul (lowerYoungRatio_nonneg hL₀ r)).symm
      _ ≤ ENNReal.ofReal (L₀ (r • x)) := ENNReal.ofReal_le_ofReal hmul
      _ = L (r • x) := ENNReal.ofReal_toReal (hL_fin (r • x)).ne

private lemma min_rpow_le_lowerYoungRatio [Nontrivial E] {L : E → ℝ≥0∞}
    (hL : IsExtConvexCost L) (hL_fin : ∀ x : E, L x < ∞)
    (hΔ₂ : HasTwoSidedDelta2 (fun x : E ↦ (L x).toReal))
    {r : ℝ} (hr : 0 ≤ r) :
    min (r ^ dirDeriv (youngRatio (fun y : E ↦ (L y).toReal)) 1 1)
        (r ^ leftDirDeriv (youngRatio (fun y : E ↦ (L y).toReal)) 1 1) ≤
      lowerYoungRatio (fun y : E ↦ (L y).toReal) r := by
  set L₀ : E → ℝ := fun y ↦ (L y).toReal
  have hL₀ : IsRadialConvexCost L₀ := isRadialConvexCost_toReal hL hL_fin
  rcases le_total r 1 with hr1 | hr1
  · exact (min_le_left _ _).trans (rpow_le_lowerYoungRatio_of_le_one hL₀ hΔ₂ hr hr1)
  · exact (min_le_right _ _).trans (rpow_le_lowerYoungRatio_of_one_le hL₀ hΔ₂ hr1)

private lemma hasTwoSidedDelta2_toReal_of_two_smul_le {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (hΔ₂ : ∃ C : ℝ, 0 < C ∧ ∀ x : E, L ((2 : ℝ) • x) ≤ ENNReal.ofReal C * L x) :
    (∀ x : E, L x < ∞) ∧ HasTwoSidedDelta2 (fun x : E ↦ (L x).toReal) := by
  obtain ⟨C, hC, hle⟩ := hΔ₂
  have hL_fin : ∀ x : E, L x < ∞ := lt_top_of_isExtConvexCost_of_two_smul_le hL hC hle
  refine ⟨hL_fin, C, hC, fun x ↦ ?_⟩
  have hfin : ENNReal.ofReal C * L x ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hL_fin x).ne
  have h1 := ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
    ((hle x).trans_eq (ENNReal.ofReal_toReal hfin).symm)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h1

/-- **Proposition 11.3, Part 1** (`Orlicz-norms6-Revision2.tex`, lines 1616–1620, eq. (11.7);
using eq. (11.6), line 1602): under the two-sided $\Delta_2$-condition, for any finite convex
combination $\sum_{i \in s} t_i \mu_i$ of probability measures on $\Omega$,
$$\|u\|_{L(\sum_{i \in s} t_i \mu_i)} \ge \gamma(p_+, p_-) \sum_{i \in s} t_i \|u\|_{L(\mu_i)}.$$ -/
theorem luxemburgPseudoNorm_sum_measure_ge
    [Nontrivial E]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (hΔ₂ : ∃ C : ℝ, 0 < C ∧ ∀ x : E, L ((2 : ℝ) • x) ≤ ENNReal.ofReal C * L x)
    {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} (s : Finset ι) (μi : ι → Measure Ω)
    (_hμi : ∀ i ∈ s, IsProbabilityMeasure (μi i))
    {u : Ω → E} (hu : @Measurable Ω E _ (borel E) u)
    {t : ι → ℝ} (ht_nonneg : ∀ i ∈ s, 0 ≤ t i) (ht_sum : ∑ i ∈ s, t i = 1) :
    let L₀ : E → ℝ := fun x ↦ (L x).toReal
    let p₁ := dirDeriv (youngRatio L₀) 1 1
    let p₀ := leftDirDeriv (youngRatio L₀) 1 1
    let γ := concavityFactor p₁ p₀
    ENNReal.ofReal γ * ∑ i ∈ s, ENNReal.ofReal (t i) * luxemburgPseudoNorm L (μi i) u ≤
      luxemburgPseudoNorm L (∑ i ∈ s, ENNReal.ofReal (t i) • μi i) u := by
  classical
  dsimp only
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hL_fin, hΔ₂'⟩ := hasTwoSidedDelta2_toReal_of_two_smul_le hL hΔ₂
  set L₀ : E → ℝ := fun x ↦ (L x).toReal
  have hL₀ : IsRadialConvexCost L₀ := isRadialConvexCost_toReal hL hL_fin
  set p₁ : ℝ := dirDeriv (youngRatio L₀) 1 1
  set p₀ : ℝ := leftDirDeriv (youngRatio L₀) 1 1
  set γ : ℝ := concavityFactor p₁ p₀
  have hp₀_ge_one : 1 ≤ p₀ := one_le_leftDirDeriv_youngRatio hL₀ hΔ₂'
  have hp₀_le_p₁ : p₀ ≤ p₁ := leftDirDeriv_le_rightDirDeriv_youngRatio hL₀ hΔ₂'
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀_ge_one
  have hp₁_pos : 0 < p₁ := hp₀_pos.trans_le hp₀_le_p₁
  obtain ⟨hγ_pos, hγ_le_one⟩ := concavityFactor_pos_and_le_one hp₀_ge_one hp₀_le_p₁
  set μ : Measure Ω := ∑ i ∈ s, ENNReal.ofReal (t i) • μi i
  rcases eq_top_or_lt_top (luxemburgPseudoNorm L μ u) with htop_μ | hlt_μ
  · rw [htop_μ]
    exact le_top
  have hfin_i : ∀ i ∈ s, 0 < t i → luxemburgPseudoNorm L (μi i) u < ∞ := by
    intro i hi hti_pos
    rw [luxemburgPseudoNorm_def] at hlt_μ
    simp only [iInf_lt_iff] at hlt_μ
    obtain ⟨c, hc_pos, hc_int, _⟩ := hlt_μ
    have hle_meas : ENNReal.ofReal (t i) • μi i ≤ μ :=
      Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (t j) • μi j)
        (fun j _ ↦ Measure.zero_le _) hi
    have ht_int : ENNReal.ofReal (t i) * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(μi i) ≤ 1 := by
      calc ENNReal.ofReal (t i) * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(μi i)
          = ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(ENNReal.ofReal (t i) • μi i) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ := lintegral_mono' hle_meas le_rfl
        _ ≤ 1 := hc_int
    have ht_ne0 : ENNReal.ofReal (t i) ≠ 0 := (ENNReal.ofReal_pos.mpr hti_pos).ne'
    have hint_le : ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(μi i) ≤ (ENNReal.ofReal (t i))⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le]
      rwa [mul_comm]
    set M_real : ℝ := max 1 ((t i)⁻¹ ^ (1 / p₀))
    have hM_pos : 0 < M_real := zero_lt_one.trans_le (le_max_left 1 _)
    have hM_ge_one : 1 ≤ M_real := le_max_left 1 _
    set M : ℝ≥0 := ⟨M_real, hM_pos.le⟩
    have ht_inv_le : (t i)⁻¹ ≤ M_real ^ p₀ := by
      have h1 : (t i)⁻¹ ^ (1 / p₀) ≤ M_real := le_max_right 1 _
      calc (t i)⁻¹ = ((t i)⁻¹ ^ (1 / p₀)) ^ p₀ := by
            rw [← Real.rpow_mul (inv_nonneg.mpr hti_pos.le), one_div_mul_cancel hp₀_pos.ne',
              Real.rpow_one]
        _ ≤ M_real ^ p₀ := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hti_pos.le) _) h1
              hp₀_pos.le
    set c' : ℝ≥0 := M * c
    have hc'_pos : 0 < c' := mul_pos hM_pos hc_pos
    have hc'_int : ∫⁻ ω, L ((c' : ℝ)⁻¹ • u ω) ∂(μi i) ≤ 1 := by
      have hpt : ∀ ω, ENNReal.ofReal (M_real ^ p₀) * L ((c' : ℝ)⁻¹ • u ω) ≤
          L ((c : ℝ)⁻¹ • u ω) := by
        intro ω
        have hvec : M_real • ((c' : ℝ)⁻¹ • u ω) = (c : ℝ)⁻¹ • u ω := by
          simp only [c', NNReal.coe_mul, mul_inv, smul_smul]
          congr 1
          change M_real * (M_real⁻¹ * (c : ℝ)⁻¹) = (c : ℝ)⁻¹
          have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
          field_simp [hM_pos.ne', hc_ne]
        calc ENNReal.ofReal (M_real ^ p₀) * L ((c' : ℝ)⁻¹ • u ω)
            ≤ ENNReal.ofReal (lowerYoungRatio L₀ M_real) * L ((c' : ℝ)⁻¹ • u ω) :=
              mul_le_mul_left
                (ENNReal.ofReal_le_ofReal (rpow_le_lowerYoungRatio_of_one_le hL₀ hΔ₂' hM_ge_one)) _
          _ ≤ L (M_real • ((c' : ℝ)⁻¹ • u ω)) :=
              ofReal_lowerYoungRatio_mul_le hL hL_fin _ hM_pos.le
          _ = L ((c : ℝ)⁻¹ • u ω) := by rw [hvec]
      have hmul_int : ENNReal.ofReal (M_real ^ p₀) *
          ∫⁻ ω, L ((c' : ℝ)⁻¹ • u ω) ∂(μi i) ≤ ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(μi i) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hpt
      have hne0 : ENNReal.ofReal (M_real ^ p₀) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM_pos p₀)).ne'
      calc ∫⁻ ω, L ((c' : ℝ)⁻¹ • u ω) ∂(μi i)
          = (ENNReal.ofReal (M_real ^ p₀))⁻¹ *
              (ENNReal.ofReal (M_real ^ p₀) * ∫⁻ ω, L ((c' : ℝ)⁻¹ • u ω) ∂(μi i)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (M_real ^ p₀))⁻¹ * ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂(μi i) :=
            mul_le_mul_right hmul_int _
        _ ≤ (ENNReal.ofReal (M_real ^ p₀))⁻¹ * (ENNReal.ofReal (t i))⁻¹ :=
            mul_le_mul_right hint_le _
        _ ≤ ENNReal.ofReal (t i) * (ENNReal.ofReal (t i))⁻¹ := by
            refine mul_le_mul_left ?_ _
            have hinv_le : (M_real ^ p₀)⁻¹ ≤ t i := by
              rw [inv_le_comm₀ (Real.rpow_pos_of_pos hM_pos p₀) hti_pos]
              exact ht_inv_le
            rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hM_pos p₀)]
            exact ENNReal.ofReal_le_ofReal hinv_le
        _ = 1 := ENNReal.mul_inv_cancel ht_ne0 ENNReal.ofReal_ne_top
    rw [luxemburgPseudoNorm_def]
    exact lt_of_le_of_lt (iInf₂_le_of_le c' hc'_pos (iInf_le_of_le hc'_int le_rfl))
      ENNReal.coe_lt_top
  set r : ι → ℝ := fun i ↦ if t i = 0 then 0 else (luxemburgPseudoNorm L (μi i) u).toReal
  have hr_nonneg : ∀ i : ι, 0 ≤ r i := fun i ↦ by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hterm_eq : ∀ i ∈ s, ENNReal.ofReal (t i) * luxemburgPseudoNorm L (μi i) u =
      ENNReal.ofReal (t i * r i) := by
    intro i hi
    rcases (ht_nonneg i hi).eq_or_lt with hti0 | hti_pos
    · simp [← hti0]
    · have hri : r i = (luxemburgPseudoNorm L (μi i) u).toReal := ite_eq_right hti_pos.ne'
      rw [hri, ENNReal.ofReal_mul (ht_nonneg i hi),
        ENNReal.ofReal_toReal (hfin_i i hi hti_pos).ne]
  set R : ℝ := ∑ i ∈ s, t i * r i
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun i hi ↦ mul_nonneg (ht_nonneg i hi) (hr_nonneg i)
  have hlhs_eq : ENNReal.ofReal γ * ∑ i ∈ s, ENNReal.ofReal (t i) * luxemburgPseudoNorm L (μi i) u =
      ENNReal.ofReal (γ * R) := by
    rw [Finset.sum_congr rfl hterm_eq,
      ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (ht_nonneg i hi) (hr_nonneg i),
      ← ENNReal.ofReal_mul hγ_pos.le]
  rw [hlhs_eq, luxemburgPseudoNorm_def]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
  rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
  · rw [← hR0, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  by_contra hlt_c
  push Not at hlt_c
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc_lt_γR : (c : ℝ) < γ * R := by
    rw [← ENNReal.ofReal_coe_nnreal] at hlt_c
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγ_pos hR_pos)).mp hlt_c
  have hc_div_lt_R : (c : ℝ) / γ < R := (div_lt_iff₀ hγ_pos).mpr (by linarith)
  set R' : ℝ := ((c : ℝ) / γ + R) / 2
  have hR'_gt : (c : ℝ) / γ < R' := by dsimp [R']; linarith
  have hR'_lt : R' < R := by dsimp [R']; linarith
  have hR'_pos : 0 < R' := (div_pos hc_real_pos hγ_pos).trans hR'_gt
  set θ : ℝ := R' / R
  have hθ_pos : 0 < θ := div_pos hR'_pos hR_pos
  have hθ_lt_one : θ < 1 := (div_lt_one hR_pos).mpr hR'_lt
  set α : ι → ℝ := fun i ↦ r i / R
  have hα_nonneg : ∀ i : ι, 0 ≤ α i := fun i ↦ div_nonneg (hr_nonneg i) hR_pos.le
  have hα_sum : ∑ i ∈ s, t i * α i = 1 := by
    calc ∑ i ∈ s, t i * (r i / R)
        = (∑ i ∈ s, t i * r i) / R := by
          simp_rw [← mul_div_assoc]
          rw [Finset.sum_div]
      _ = R / R := rfl
      _ = 1 := div_self hR_pos.ne'
  have hint_sum_aux : ∀ s₀ : Finset ι,
      ∑ i ∈ s₀, ENNReal.ofReal (t i) * ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) =
        ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(∑ i ∈ s₀, ENNReal.ofReal (t i) • μi i) := by
    intro s₀
    induction s₀ using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure,
        lintegral_smul_measure, smul_eq_mul, ih]
  have hint_sum : ∑ i ∈ s, ENNReal.ofReal (t i) * ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) =
      ∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ := hint_sum_aux s
  have hγ_le_int : ENNReal.ofReal γ ≤ ∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ := by
    rcases eq_top_or_lt_top (∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ) with htop_I | hfin_I
    · rw [htop_I]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hfin_I.ne]
    dsimp only [γ, concavityFactor]
    refine csSup_le (concavityMinorantSet_nonempty p₁ p₀) ?_
    rintro c_elem ⟨a, b, rfl, hmin⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin_I.ne]
    have ha_nonpos : a ≤ 0 := by
      have h0 := hmin 0 le_rfl
      simpa [Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp₀_pos.ne'] using h0
    have hslice : ∀ i ∈ s, ENNReal.ofReal (t i * (a + b * α i)) ≤
        ENNReal.ofReal (t i) * ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) := by
      intro i hi
      rw [ENNReal.ofReal_mul (ht_nonneg i hi)]
      refine mul_le_mul_right ?_ _
      rcases (ht_nonneg i hi).eq_or_lt with hti0 | hti_pos
      · rcases le_total (a + b * α i) 0 with hle0 | hgt0
        · rw [ENNReal.ofReal_of_nonpos hle0]; exact bot_le
        · have hle_min : a + b * α i ≤ min (α i ^ p₁) (α i ^ p₀) := hmin (α i) (hα_nonneg i)
          calc ENNReal.ofReal (a + b * α i)
              ≤ ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) := ENNReal.ofReal_le_ofReal hle_min
            _ ≤ ENNReal.ofReal (lowerYoungRatio L₀ (α i)) :=
                ENNReal.ofReal_le_ofReal
                  (min_rpow_le_lowerYoungRatio hL hL_fin hΔ₂' (hα_nonneg i))
            _ ≤ ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) := by
                have hri0 : r i = 0 := by simp [r, hti0]
                have hαi0 : α i = 0 := by simp [α, hri0]
                rw [hαi0, lowerYoungRatio_zero hL₀, ENNReal.ofReal_zero]
                exact bot_le
      · have hri_eq : r i = (luxemburgPseudoNorm L (μi i) u).toReal := ite_eq_right hti_pos.ne'
        rcases (hr_nonneg i).eq_or_lt with hri0 | hri_pos
        · have hαi0 : α i = 0 := by simp [α, ← hri0]
          rw [hαi0, mul_zero, add_zero, ENNReal.ofReal_of_nonpos ha_nonpos]
          exact bot_le
        · have hri_ofReal : ENNReal.ofReal (r i) = luxemburgPseudoNorm L (μi i) u := by
            rw [hri_eq, ENNReal.ofReal_toReal (hfin_i i hi hti_pos).ne]
          set ci : ℝ≥0 := ⟨θ * r i, mul_nonneg hθ_pos.le hri_pos.le⟩
          have hci_pos : 0 < ci := mul_pos hθ_pos hri_pos
          have hci_lt : (ci : ℝ≥0∞) < luxemburgPseudoNorm L (μi i) u := by
            rw [← hri_ofReal, ← ENNReal.ofReal_coe_nnreal]
            refine (ENNReal.ofReal_lt_ofReal_iff hri_pos).mpr ?_
            change θ * r i < r i
            nlinarith
          have hgt1 : 1 < ∫⁻ ω, L ((ci : ℝ)⁻¹ • u ω) ∂(μi i) := by
            by_contra hle1
            push Not at hle1
            have hle_n := (luxemburgPseudoNorm_le_coe_iff hL (μi i) hu hci_pos).mpr hle1
            exact not_lt_of_ge hle_n hci_lt
          have hpt_ω : ∀ ω, ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) *
              L ((ci : ℝ)⁻¹ • u ω) ≤ L ((R')⁻¹ • u ω) := by
            intro ω
            have hvec : α i • ((ci : ℝ)⁻¹ • u ω) = (R')⁻¹ • u ω := by
              simp only [α, ci, θ, smul_smul]
              congr 1
              change (r i / R) * ((R' / R) * r i)⁻¹ = (R')⁻¹
              field_simp [hR_pos.ne', hR'_pos.ne', hri_pos.ne']
            calc ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) * L ((ci : ℝ)⁻¹ • u ω)
                ≤ ENNReal.ofReal (lowerYoungRatio L₀ (α i)) * L ((ci : ℝ)⁻¹ • u ω) :=
                  mul_le_mul_left
                    (ENNReal.ofReal_le_ofReal
                      (min_rpow_le_lowerYoungRatio hL hL_fin hΔ₂' (hα_nonneg i))) _
              _ ≤ L (α i • ((ci : ℝ)⁻¹ • u ω)) :=
                  ofReal_lowerYoungRatio_mul_le hL hL_fin _ (hα_nonneg i)
              _ = L ((R')⁻¹ • u ω) := by rw [hvec]
          have hmul_int : ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) *
              ∫⁻ ω, L ((ci : ℝ)⁻¹ • u ω) ∂(μi i) ≤ ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono hpt_ω
          calc ENNReal.ofReal (a + b * α i)
              ≤ ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) :=
                ENNReal.ofReal_le_ofReal (hmin (α i) (hα_nonneg i))
            _ = ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) * 1 := (mul_one _).symm
            _ ≤ ENNReal.ofReal (min (α i ^ p₁) (α i ^ p₀)) *
                  ∫⁻ ω, L ((ci : ℝ)⁻¹ • u ω) ∂(μi i) :=
                mul_le_mul_right hgt1.le _
            _ ≤ ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) := hmul_int
    have hab_eq : a + b = ∑ i ∈ s, t i * (a + b * α i) := by
      have h1 : ∑ i ∈ s, t i * (a + b * α i) =
          a * (∑ i ∈ s, t i) + b * (∑ i ∈ s, t i * α i) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, ht_sum, hα_sum, mul_one, mul_one]
    calc ENNReal.ofReal (a + b)
        = ENNReal.ofReal (∑ i ∈ s, t i * (a + b * α i)) := by rw [hab_eq]
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (t i * (a + b * α i)) := ofReal_sum_le s _
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (t i) * ∫⁻ ω, L ((R')⁻¹ • u ω) ∂(μi i) :=
          Finset.sum_le_sum hslice
      _ = ∫⁻ ω, L ((R')⁻¹ • u ω) ∂μ := hint_sum
  exact not_ofReal_le_lintegral_of_div_lt hL μ u hc hR'_pos
    ((div_lt_iff₀ hR'_pos).mpr (by have := (div_lt_iff₀ hγ_pos).mp hR'_gt; linarith))
    hγ_le_one hint hγ_le_int

/-- **Proposition 11.3, Part 2** (`Orlicz-norms6-Revision2.tex`, lines 1621–1626,
unnumbered display at line 1624, $u(x + y)$ shift; using eq. (11.6), line 1602): under the
two-sided $\Delta_2$-condition, for any Borel measurable function $u : G \to E$ and probability
measures $\mu$ and $\kappa$ on $G$,
$$\|u\|_{L(\mu * \kappa)} \ge \gamma(p_+, p_-) \int_G \|u(x + y)\|_{L(\mu)}\,d\kappa(y).$$ -/
theorem luxemburgPseudoNorm_conv_ge_gamma_mul_integral
    [Nontrivial E]
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (hΔ₂ : ∃ C : ℝ, 0 < C ∧ ∀ x : E, L ((2 : ℝ) • x) ≤ ENNReal.ofReal C * L x)
    {μ κ : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    {u : G → E} (hu : @Measurable G E _ (borel E) u) :
    let L₀ : E → ℝ := fun x ↦ (L x).toReal
    let p₁ := dirDeriv (youngRatio L₀) 1 1
    let p₀ := leftDirDeriv (youngRatio L₀) 1 1
    let γ := concavityFactor p₁ p₀
    ENNReal.ofReal γ * ∫⁻ y : G, luxemburgPseudoNorm L μ (fun x ↦ u (x + y)) ∂κ ≤
      luxemburgPseudoNorm L (Measure.conv μ κ) u := by
  dsimp only
  obtain ⟨hL_fin, hΔ₂'⟩ := hasTwoSidedDelta2_toReal_of_two_smul_le hL hΔ₂
  set L₀ : E → ℝ := fun x ↦ (L x).toReal
  have hL₀ : IsRadialConvexCost L₀ := isRadialConvexCost_toReal hL hL_fin
  set p₁ : ℝ := dirDeriv (youngRatio L₀) 1 1
  set p₀ : ℝ := leftDirDeriv (youngRatio L₀) 1 1
  set γ : ℝ := concavityFactor p₁ p₀
  have hp₀_ge_one : 1 ≤ p₀ := one_le_leftDirDeriv_youngRatio hL₀ hΔ₂'
  have hp₀_le_p₁ : p₀ ≤ p₁ := leftDirDeriv_le_rightDirDeriv_youngRatio hL₀ hΔ₂'
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀_ge_one
  have hp₁_pos : 0 < p₁ := hp₀_pos.trans_le hp₀_le_p₁
  obtain ⟨hγ_pos, hγ_le_one⟩ := concavityFactor_pos_and_le_one hp₀_ge_one hp₀_le_p₁
  refine luxemburgPseudoNorm_conv_ge_of_affine_minorant hL hγ_pos hγ_le_one (fun c₀ hc₀ ↦ ?_) hu
  have hmax_lt : max c₀ (γ / 2) < γ := max_lt hc₀ (half_lt_self hγ_pos)
  obtain ⟨c, ⟨a, b, rfl, hmin⟩, hc_gt⟩ :=
    exists_lt_of_lt_csSup (concavityMinorantSet_nonempty p₁ p₀) hmax_lt
  have ha_nonpos : a ≤ 0 := by
    have h0 := hmin 0 le_rfl
    simpa [Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp₀_pos.ne'] using h0
  have hb_pos : 0 < b := by
    have hpos_sum : 0 < a + b := (half_pos hγ_pos).trans ((le_max_right c₀ (γ / 2)).trans_lt hc_gt)
    linarith
  exact ⟨a, b, (le_max_left c₀ (γ / 2)).trans_lt hc_gt, ha_nonpos, hb_pos, fun x r hr ↦ by
    calc ENNReal.ofReal (a + b * r) * L x
        ≤ ENNReal.ofReal (min (r ^ p₁) (r ^ p₀)) * L x :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmin r hr)) _
      _ ≤ ENNReal.ofReal (lowerYoungRatio L₀ r) * L x :=
          mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (min_rpow_le_lowerYoungRatio hL hL_fin hΔ₂' hr)) _
      _ ≤ L (r • x) := ofReal_lowerYoungRatio_mul_le hL hL_fin x hr⟩

/-- Unconditional non-vacuity witness for Proposition 11.3 (`luxemburgPseudoNorm_sum_measure_ge`
and `luxemburgPseudoNorm_conv_ge_gamma_mul_integral`) on $E = G = \Omega = \mathbb{R}$ with
$L(x) = |x|^2$, $\mu_0 = \delta_1$, $\mu_1 = \delta_2$, $t_0 = t_1 = 1/2$, $\kappa = \delta_1$,
and $u = \mathrm{id}$. -/
theorem prop_11_3_nonempty_witness :
    let L : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|x| ^ 2)
    let μi : Fin 2 → Measure ℝ := ![Measure.dirac 1, Measure.dirac 2]
    let t : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let u : ℝ → ℝ := id
    IsExtConvexCost L ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, L ((2 : ℝ) • x) ≤ ENNReal.ofReal C * L x) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), IsProbabilityMeasure (μi i)) ∧
      Measurable u ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ t i) ∧
      (∑ i : Fin 2, t i = 1) ∧
      (let L₀ : ℝ → ℝ := fun x ↦ (L x).toReal
       let γ := concavityFactor (dirDeriv (youngRatio L₀) 1 1)
         (leftDirDeriv (youngRatio L₀) 1 1)
       0 < γ ∧
       ENNReal.ofReal γ * ∑ i : Fin 2, ENNReal.ofReal (t i) *
         luxemburgPseudoNorm L (μi i) u ≤
           luxemburgPseudoNorm L (∑ i : Fin 2, ENNReal.ofReal (t i) • μi i) u ∧
       ENNReal.ofReal γ * ∫⁻ y : ℝ, luxemburgPseudoNorm L (Measure.dirac 1)
         (fun x ↦ u (x + y)) ∂(Measure.dirac 1) ≤
           luxemburgPseudoNorm L (Measure.conv (Measure.dirac 1) (Measure.dirac 1)) u) := by
  dsimp only
  set L : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|x| ^ 2)
  set μi : Fin 2 → Measure ℝ := ![Measure.dirac 1, Measure.dirac 2]
  set t : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set u : ℝ → ℝ := id
  have hL : IsExtConvexCost L := by
    refine ⟨ENNReal.continuous_ofReal.lowerSemicontinuous.comp (by fun_prop), ?_,
      by simp [L], fun x hx ↦ ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (abs_ne_zero.mpr hx)),
      ⟨1, zero_lt_one, fun _ _ ↦ ENNReal.ofReal_lt_top⟩⟩
    intro x y a b hab
    have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hsq : |a • x + b • y| ^ 2 ≤ (a : ℝ) * |x| ^ 2 + (b : ℝ) * |y| ^ 2 := by
      simp only [NNReal.smul_def, smul_eq_mul, sq_abs]
      have h1 : ((a : ℝ) * x + b * y) ^ 2 + a * b * (x - y) ^ 2 =
          ((a : ℝ) + b) * (a * x ^ 2 + b * y ^ 2) := by ring
      rw [hab_real, one_mul] at h1
      linarith [mul_nonneg (mul_nonneg (NNReal.coe_nonneg a) (NNReal.coe_nonneg b))
        (sq_nonneg (x - y))]
    calc ENNReal.ofReal (|a • x + b • y| ^ 2)
        ≤ ENNReal.ofReal ((a : ℝ) * |x| ^ 2 + (b : ℝ) * |y| ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = (a : ℝ≥0∞) * ENNReal.ofReal (|x| ^ 2) + (b : ℝ≥0∞) * ENNReal.ofReal (|y| ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_mul (NNReal.coe_nonneg b),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hΔ₂ : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, L ((2 : ℝ) • x) ≤ ENNReal.ofReal C * L x :=
    ⟨4, by norm_num, fun x ↦ by
      dsimp only [L]
      rw [smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by simp only [sq_abs]; nlinarith)⟩
  have hμi : ∀ i ∈ (Finset.univ : Finset (Fin 2)), IsProbabilityMeasure (μi i) := fun i _ ↦ by
    fin_cases i <;> dsimp [μi] <;> infer_instance
  have hu : Measurable u := measurable_id
  have hu_borel : @Measurable ℝ ℝ _ (borel ℝ) u := by rwa [← BorelSpace.measurable_eq]
  have ht_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ t i := fun _ _ ↦ by norm_num
  have ht_sum : ∑ i : Fin 2, t i = 1 := by norm_num [t]
  obtain ⟨hL_fin, hΔ₂'⟩ := hasTwoSidedDelta2_toReal_of_two_smul_le hL hΔ₂
  have hL₀ : IsRadialConvexCost (fun x : ℝ ↦ (L x).toReal) :=
    isRadialConvexCost_toReal hL hL_fin
  have hγ_pos : 0 < concavityFactor (dirDeriv (youngRatio (fun x : ℝ ↦ (L x).toReal)) 1 1)
      (leftDirDeriv (youngRatio (fun x : ℝ ↦ (L x).toReal)) 1 1) :=
    (concavityFactor_pos_and_le_one (one_le_leftDirDeriv_youngRatio hL₀ hΔ₂')
      (leftDirDeriv_le_rightDirDeriv_youngRatio hL₀ hΔ₂')).1
  exact ⟨hL, hΔ₂, hμi, hu, ht_nonneg, ht_sum, hγ_pos,
    luxemburgPseudoNorm_sum_measure_ge hL hΔ₂ Finset.univ μi hμi hu_borel ht_nonneg ht_sum,
    luxemburgPseudoNorm_conv_ge_gamma_mul_integral hL hΔ₂ hu_borel⟩

end Proposition113

end Papers.arxiv_2512_00184
