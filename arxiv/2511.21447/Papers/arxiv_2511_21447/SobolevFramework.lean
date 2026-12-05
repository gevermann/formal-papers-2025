module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.Compactness
public import Papers.arxiv_2511_21447.NemytskiiCalculus

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Sobolev Space Framework, Best Sobolev Constants, and Nehari Manifold for $(E_{\lambda,\mu})$

This module sets up the product homogeneous Dirichlet Sobolev space
$W = W^{1,p}_0(\Omega) \times W^{1,p}_0(\Omega)$, the best Sobolev constants $S_l$ for subcritical
exponents $1 < l \le p^*$, the weak solution predicate for $(E_{\lambda,\mu})$, the Euler
functional $J_{\lambda,\mu}$, the Nehari fibering functional $\psi_{\lambda,\mu}$, the Nehari
manifold $M_{\lambda,\mu}$ and its decomposition $M_{\lambda,\mu}^+, M_{\lambda,\mu}^0,
M_{\lambda,\mu}^-$, and the algebraic identities (1)–(2) of Section 2 of Kazemipoor and Ebrahimi
(`arXiv:2511.21447v1`).

## Main declarations

* **Sobolev space & gradient norm**:
  `Papers.arxiv_2511_21447.SystemSobolevSpace`, `Papers.arxiv_2511_21447.pGradNormPow`,
  `Papers.arxiv_2511_21447.pGradNorm`, `Papers.arxiv_2511_21447.pGradNormPow_eq_zero_iff`,
  `Papers.arxiv_2511_21447.IsSubcriticalExponent`,
  `Papers.arxiv_2511_21447.isSubcriticalExponent_of_lt_sobolevCritical`,
  `Papers.arxiv_2511_21447.subcriticalEmbL`,
  `Papers.arxiv_2511_21447.isCompactOperator_subcriticalEmbL`.
* **Best Sobolev constant**:
  `Papers.arxiv_2511_21447.bestSobolevConst`,
  `Papers.arxiv_2511_21447.bestSobolevConst_pos`,
  `Papers.arxiv_2511_21447.integral_rpow_add_le_bestSobolevConst`.
* **Weak solution, energy functional & Nehari manifold decomposition**:
  `Papers.arxiv_2511_21447.IsWeakSolutionSystem`,
  `Papers.arxiv_2511_21447.singlePowerTerm`, `Papers.arxiv_2511_21447.coupledPowerTerm`,
  `Papers.arxiv_2511_21447.energyJ`, `Papers.arxiv_2511_21447.nehariPsi`,
  `Papers.arxiv_2511_21447.nehariDerivSelf`, `Papers.arxiv_2511_21447.nehariManifold`,
  `Papers.arxiv_2511_21447.nehariPlus`, `Papers.arxiv_2511_21447.nehariZero`,
  `Papers.arxiv_2511_21447.nehariMinus`, `Papers.arxiv_2511_21447.alphaPlus`,
  `Papers.arxiv_2511_21447.alphaMinus`.
* **Nehari identities (1)–(2)**:
  `Papers.arxiv_2511_21447.nehariDerivSelf_eq_of_mem_nehariManifold`,
  `Papers.arxiv_2511_21447.nehariDerivSelf_eq_sub_coupled`,
  `Papers.arxiv_2511_21447.nehariDerivSelf_eq_sub_singlePower`,
  `Papers.arxiv_2511_21447.energyJ_eq_of_mem_nehariManifold`,
  `Papers.arxiv_2511_21447.energyJ_eq_add_coupled_of_mem_nehariManifold`.

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 1–2 (system $(E_{\lambda,\mu})$,
  best Sobolev constant $S_l$, energy $J_{\lambda,\mu}$, Nehari manifold $M_{\lambda,\mu}$,
  decomposition $M_{\lambda,\mu}^\pm, M_{\lambda,\mu}^0$, identities (1)–(2)):
  `Papers.arxiv_2511_21447.SystemSobolevSpace`, `Papers.arxiv_2511_21447.bestSobolevConst`,
  `Papers.arxiv_2511_21447.IsWeakSolutionSystem`, `Papers.arxiv_2511_21447.energyJ`,
  `Papers.arxiv_2511_21447.nehariPsi`, `Papers.arxiv_2511_21447.nehariManifold`,
  `Papers.arxiv_2511_21447.nehariPlus`, `Papers.arxiv_2511_21447.nehariZero`,
  `Papers.arxiv_2511_21447.nehariMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

/-! ### Sobolev space `W = W^{1,p}_0(Ω) × W^{1,p}_0(Ω)` and best Sobolev constant `S_l` -/

section SobolevSetup

variable {N : ℕ}

/-- The product homogeneous Dirichlet Sobolev space
`W = W^{1,p}_0(Ω) × W^{1,p}_0(Ω)` on an open domain `Ω ⊆ ℝ^N` with Haar measure `m`. -/
abbrev SystemSobolevSpace (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :=
  W1p0 m Ω (ENNReal.ofReal p) × W1p0 m Ω (ENNReal.ofReal p)

/-- The `p`-th power of the canonical `p`-gradient norm
`‖(u, v)‖^p = ∫_Ω |∇u|^p + ∫_Ω |∇v|^p` on `W^{1,p}_0(Ω) × W^{1,p}_0(Ω)`. -/
def pGradNormPow {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  ‖W1p.gradient uv.1.1‖ ^ p + ‖W1p.gradient uv.2.1‖ ^ p

/-- Definitional unfolding of `pGradNormPow`. -/
theorem pGradNormPow_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    pGradNormPow p uv = ‖W1p.gradient uv.1.1‖ ^ p + ‖W1p.gradient uv.2.1‖ ^ p := by rfl

/-- The canonical `p`-gradient norm `‖(u, v)‖ = (∫_Ω |∇u|^p + ∫_Ω |∇v|^p)^(1/p)` on
`W^{1,p}_0(Ω) × W^{1,p}_0(Ω)`. -/
def pGradNorm {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  (pGradNormPow p uv) ^ (1 / p)

/-- Definitional unfolding of `pGradNorm`. -/
theorem pGradNorm_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    pGradNorm p uv = (pGradNormPow p uv) ^ (1 / p) := by rfl

theorem pGradNormPow_nonneg {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    0 ≤ pGradNormPow p uv :=
  add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem pGradNorm_nonneg {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    0 ≤ pGradNorm p uv :=
  Real.rpow_nonneg (pGradNormPow_nonneg p uv) _

@[simp] theorem pGradNormPow_zero {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    pGradNormPow p (0 : SystemSobolevSpace m Ω p) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg : W1p.gradient ((0 : W1p0 m Ω (ENNReal.ofReal p)).1) = 0 := by
    rw [Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]
  rw [pGradNormPow, Prod.fst_zero, Prod.snd_zero, hg, norm_zero, Real.zero_rpow hp0.ne', add_zero]

@[simp] theorem pGradNorm_zero {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    pGradNorm p (0 : SystemSobolevSpace m Ω p) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [pGradNorm, pGradNormPow_zero hp, Real.zero_rpow (one_div_pos.mpr hp0).ne']

theorem pGradNormPow_smul {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (t : ℝ) (uv : SystemSobolevSpace m Ω p) :
    pGradNormPow p (t • uv) = |t| ^ p * pGradNormPow p uv := by
  have h1 : W1p.gradient ((t • uv.1).1) = t • W1p.gradient uv.1.1 := by
    simp only [← W1p.gradientL_apply, Submodule.coe_smul, map_smul]
  have h2 : W1p.gradient ((t • uv.2).1) = t • W1p.gradient uv.2.1 := by
    simp only [← W1p.gradientL_apply, Submodule.coe_smul, map_smul]
  simp only [pGradNormPow, Prod.smul_fst, Prod.smul_snd, h1, h2, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg t) (norm_nonneg _), mul_add]

theorem pGradNorm_smul {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (t : ℝ) (uv : SystemSobolevSpace m Ω p) :
    pGradNorm p (t • uv) = |t| * pGradNorm p uv := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [pGradNorm, pGradNormPow_smul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg t) p) (pGradNormPow_nonneg p uv),
    ← Real.rpow_mul (abs_nonneg t), mul_one_div_cancel hp0.ne', Real.rpow_one, pGradNorm]

private lemma norm_value_le_mul_norm_gradient_of_subset_ball_haar
    {n : ℕ} {m : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR_nn : 0 ≤ R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c₀ R)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u : W1p m Ω (ENNReal.ofReal p)} (hu : u ∈ w1p0Submodule m Ω (ENNReal.ofReal p)) :
    ‖W1p.value (mu := m) u‖ ≤ 2 * R * ‖W1p.gradient u‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hm : m = Measure.addHaarScalarFactor m volume • volume :=
    Measure.isAddLeftInvariant_eq_smul m volume
  set c : ℝ≥0 := Measure.addHaarScalarFactor m volume
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume
  have hclosedL : IsClosed {v : W1p m Ω (ENNReal.ofReal p) |
      ‖W1p.valueL v‖ ≤ 2 * R * ‖W1p.gradientL v‖} :=
    isClosed_le (W1p.valueL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.norm
      ((W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : W1p m Ω (ENNReal.ofReal p) |
      ‖W1p.value (mu := m) v‖ ≤ 2 * R * ‖W1p.gradient v‖} := by
    simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosedL
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
  have hvol : ‖testFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ ≤
      2 * R * ‖gradientTestFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ := by
    simpa only [W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ] using
      (supportsPPoincare_iff.mp
        (supportsPPoincare_of_subset_ball (p := ENNReal.ofReal p) hR_nn hΩ)).2
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hscale_val : ‖testFunctionLp (mu := m) (ENNReal.ofReal p) φ‖ =
      (c : ℝ) ^ (1 / p) * ‖testFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ := by
    have hsmul := eLpNorm_smul_measure_of_ne_zero (p := ENNReal.ofReal p) hc_enn
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (f := (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (testFunctionLp_apply_ae (mu := m) (ENNReal.ofReal p) φ),
      eLpNorm_congr_ae (testFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ),
      hm, Measure.restrict_smul, ENNReal.smul_def, hsmul, smul_eq_mul,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
    congr 4
    simp [ENNReal.toReal_ofReal hp_pos.le]
  have hscale_grad : ‖gradientTestFunctionLp (mu := m) (ENNReal.ofReal p) φ‖ =
      (c : ℝ) ^ (1 / p) * ‖gradientTestFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ := by
    have hsmul := eLpNorm_smul_measure_of_ne_zero (p := ENNReal.ofReal p) hc_enn
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (f := _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (gradientTestFunctionLp_apply_ae (mu := m) (ENNReal.ofReal p) φ),
      eLpNorm_congr_ae (gradientTestFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ),
      hm, Measure.restrict_smul, ENNReal.smul_def, hsmul, smul_eq_mul,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
    congr 4
    simp [ENNReal.toReal_ofReal hp_pos.le]
  change ‖W1p.value (W1p.ofTestFunctionₗ m Ω (ENNReal.ofReal p) φ)‖ ≤
    2 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ m Ω (ENNReal.ofReal p) φ)‖
  rw [W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ, hscale_val, hscale_grad]
  linarith [mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg c.coe_nonneg (1 / p))]

theorem pGradNormPow_eq_zero_iff [NeZero N] {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (uv : SystemSobolevSpace m Ω p) :
    pGradNormPow p uv = 0 ↔ uv = 0 := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    constructor
    · intro h0
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hsum : ‖W1p.gradient uv.1.1‖ ^ p + ‖W1p.gradient uv.2.1‖ ^ p = 0 := h0
      have hg1 : ‖W1p.gradient uv.1.1‖ ^ p = 0 :=
        le_antisymm (by linarith [Real.rpow_nonneg (norm_nonneg (W1p.gradient uv.2.1)) p])
          (Real.rpow_nonneg (norm_nonneg _) p)
      have hg2 : ‖W1p.gradient uv.2.1‖ ^ p = 0 :=
        le_antisymm (by linarith [Real.rpow_nonneg (norm_nonneg (W1p.gradient uv.1.1)) p])
          (Real.rpow_nonneg (norm_nonneg _) p)
      have hgn1 : W1p.gradient uv.1.1 = 0 :=
        norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hg1)
      have hgn2 : W1p.gradient uv.2.1 = 0 :=
        norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hg2)
      obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
      have hR1 : 0 ≤ max R 1 := zero_le_one.trans (le_max_right R 1)
      have hball := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
      have hv1 : W1p.value (mu := m) uv.1.1 = 0 := by
        have hle := norm_value_le_mul_norm_gradient_of_subset_ball_haar hR1 hball hp uv.1.2
        rw [hgn1, norm_zero, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
      have hv2 : W1p.value (mu := m) uv.2.1 = 0 := by
        have hle := norm_value_le_mul_norm_gradient_of_subset_ball_haar hR1 hball hp uv.2.2
        rw [hgn2, norm_zero, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
      have h0v : W1p.value (mu := m) (0 : W1p m Ω (ENNReal.ofReal p)) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      exact Prod.ext
        (Subtype.ext (W1p.ext_value (hv1.trans h0v.symm)))
        (Subtype.ext (W1p.ext_value (hv2.trans h0v.symm)))
    · rintro rfl; exact pGradNormPow_zero hp

theorem pGradNormPow_pos_of_ne_zero [NeZero N] {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ≠ 0) :
    0 < pGradNormPow p uv :=
  lt_of_le_of_ne (pGradNormPow_nonneg p uv)
    (fun h ↦ huv ((pGradNormPow_eq_zero_iff hΩ hp uv).mp h.symm))

theorem pGradNorm_pos_of_ne_zero [NeZero N] {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ≠ 0) :
    0 < pGradNorm p uv :=
  Real.rpow_pos_of_pos (pGradNormPow_pos_of_ne_zero hΩ hp huv) _

/-- Subcriticality of exponent `l > 1` relative to `(N, p)` in the sense
`p⁻¹ < l⁻¹ + N⁻¹`. -/
def IsSubcriticalExponent (N : ℕ) (p l : ℝ) : Prop :=
  (ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal l)⁻¹ + (N : ℝ≥0∞)⁻¹

/-- Definitional unfolding of `IsSubcriticalExponent`. -/
theorem isSubcriticalExponent_def (N : ℕ) (p l : ℝ) :
    IsSubcriticalExponent N p l ↔
      (ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal l)⁻¹ + (N : ℝ≥0∞)⁻¹ := Iff.rfl

/-- Monotonicity of `IsSubcriticalExponent`: if `1 < l₁ ≤ l₂` and `l₂` is subcritical,
then so is `l₁`. -/
theorem IsSubcriticalExponent.mono {p l₁ l₂ : ℝ} (hle : l₁ ≤ l₂)
    (hsub : IsSubcriticalExponent N p l₂) : IsSubcriticalExponent N p l₁ := by
  have hinv : (ENNReal.ofReal l₂)⁻¹ ≤ (ENNReal.ofReal l₁)⁻¹ :=
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle)
  exact hsub.trans_le (add_le_add_left hinv (N : ℝ≥0∞)⁻¹)

/-- Equivalence of `IsSubcriticalExponent N p l` with the classical critical exponent bound
`l < p * N / (N - p)` when `p < N` (and unconditional validity when `N ≤ p`). -/
theorem isSubcriticalExponent_of_lt_sobolevCritical [NeZero N] {p l : ℝ} (hp : 1 < p) (hl : 1 < l)
    (hcrit : (N : ℝ) ≤ p ∨ l < p * (N : ℝ) / ((N : ℝ) - p)) :
    IsSubcriticalExponent N p l := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hl_pos : 0 < l := zero_lt_one.trans hl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hl0 : ENNReal.ofReal l ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hl_pos
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [IsSubcriticalExponent,
    ← ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hp0)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hl0, ENNReal.inv_ne_top.mpr hN0⟩),
    ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hl0) (ENNReal.inv_ne_top.mpr hN0)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le,
    ENNReal.toReal_ofReal hl_pos.le, ENNReal.toReal_natCast]
  rcases hcrit with hNp | hlt
  · have h1 : p⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos hNp
    have h2 : 0 < l⁻¹ := inv_pos.mpr hl_pos
    linarith
  · by_cases hNp : 0 < (N : ℝ) - p
    · rw [lt_div_iff₀ hNp] at hlt
      rw [inv_lt_comm₀ hp_pos (by positivity)]
      have hnum : 0 < (N : ℝ) + l := by positivity
      have hsum : l⁻¹ + (N : ℝ)⁻¹ = ((N : ℝ) + l) / (l * (N : ℝ)) := by
        field_simp [hl_pos.ne', hN_pos.ne']
      rw [hsum, inv_div, div_lt_iff₀ hnum]
      linarith
    · push Not at hNp
      have h1 : p⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos (by linarith)
      have h2 : 0 < l⁻¹ := inv_pos.mpr hl_pos
      linarith

/-- The subcritical embedding `W^{1,p}_0(Ω) →L[ℝ] L^l(Ω)` on a bounded open set `Ω ⊆ ℝ^N`. -/
def subcriticalEmbL [NeZero N] (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p l : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal l)]
    (hsub : IsSubcriticalExponent N p l) :
    W1p0 m Ω (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal l) (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  have hsub' : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal l)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ := by
    dsimp only [IsSubcriticalExponent] at hsub
    simpa only [finrank_euclideanSpace_fin] using hsub
  W1p0.subcriticalEmbeddingL ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hsub' hΩ

theorem coeFn_subcriticalEmbL [NeZero N] (m : Measure (EuclideanSpace ℝ (Fin N)))
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p l : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal l)]
    (hsub : IsSubcriticalExponent N p l)
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    subcriticalEmbL m hΩ p l hsub u =ᵐ[m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.value (mu := m) u.1 :=
  W1p0.coeFn_subcriticalEmbeddingL ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ hΩ u

theorem isCompactOperator_subcriticalEmbL [NeZero N] (m : Measure (EuclideanSpace ℝ (Fin N)))
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p l : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal l)]
    (hsub : IsSubcriticalExponent N p l) :
    IsCompactOperator (subcriticalEmbL m hΩ p l hsub) :=
  W1p0.isCompactOperator_subcriticalEmbeddingL ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ hΩ

/-- The best Sobolev constant
`S_l = inf_{(u, v) ∈ W \ {(0,0)}} (∫_Ω |∇u|^p + ∫_Ω |∇v|^p) / (∫_Ω |u|^l + ∫_Ω |v|^l)^(p/l)`
for `1 < l ≤ p*`. -/
def bestSobolevConst (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p l : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] : ℝ :=
  sInf {r : ℝ | ∃ uv : SystemSobolevSpace m Ω p, uv ≠ 0 ∧
    r = pGradNormPow p uv /
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
       (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |W1p.value (mu := m) uv.2.1 x| ^ l ∂m)) ^ (p / l)}

/-- Definitional unfolding of `bestSobolevConst`. -/
theorem bestSobolevConst_def (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p l : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    bestSobolevConst m Ω p l =
      sInf {r : ℝ | ∃ uv : SystemSobolevSpace m Ω p, uv ≠ 0 ∧
        r = pGradNormPow p uv /
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
           (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              |W1p.value (mu := m) uv.2.1 x| ^ l ∂m)) ^
            (p / l)} := by rfl

private lemma integral_abs_rpow_eq_toReal_eLpNorm_rpow {N : ℕ}
    {m : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {l : ℝ} (hl0 : 0 < l)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : AEStronglyMeasurable g (m.restrict Ω)) :
    ∫ x in Ω, |g x| ^ l ∂m = (eLpNorm g (ENNReal.ofReal l) (m.restrict Ω)).toReal ^ l := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hl0)
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hl0.le,
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hl0.ne', ENNReal.rpow_one, ← integral_toReal]
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.norm_eq_abs, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hl0.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  · exact hg.eNorm.pow_const _
  · exact Eventually.of_forall fun _ ↦ ENNReal.rpow_lt_top_of_nonneg hl0.le eNorm_ne_top

/-- Existence of a uniform `L^l(Ω)` Sobolev constant `C > 0` controlling
`∫_Ω |u|^l + ∫_Ω |v|^l ≤ C * ‖(u, v)‖^l` on a bounded domain `Ω`. -/
theorem exists_integral_rpow_add_le_pGradNormPow [NeZero N]
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hl : 1 < l)
    (hsub : IsSubcriticalExponent N p l) :
    ∃ C > 0, ∀ uv : SystemSobolevSpace m Ω p,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |W1p.value (mu := m) uv.2.1 x| ^ l ∂m) ≤
        C * (pGradNormPow p uv) ^ (l / p) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hl0 : 0 < l := zero_lt_one.trans hl
    let _ : Fact (1 ≤ ENNReal.ofReal l) := ⟨by rw [ENNReal.one_le_ofReal]; exact hl.le⟩
    let emb := subcriticalEmbL m hΩ p l hsub
    obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
    have hball := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
    let K : ℝ := ‖emb‖ * (1 + 2 * max R 1)
    have hK_nn : 0 ≤ K := mul_nonneg (norm_nonneg _) (by positivity)
    have hKl_nn : 0 ≤ K ^ l := Real.rpow_nonneg hK_nn l
    have hcomp (u : W1p0 m Ω (ENNReal.ofReal p)) :
        ∫ x in Ω, |W1p.value (mu := m) u.1 x| ^ l ∂m ≤ K ^ l * ‖W1p.gradient u.1‖ ^ l := by
      have hae_eq : ∫ x in Ω, |W1p.value (mu := m) u.1 x| ^ l ∂m =
          ∫ x in Ω, |(emb u) x| ^ l ∂m :=
        integral_congr_ae ((coeFn_subcriticalEmbL m hΩ p l hsub u).mono fun x hx ↦ by
          dsimp only; rw [hx])
      rw [hae_eq, integral_abs_rpow_eq_toReal_eLpNorm_rpow hl0 (Lp.aestronglyMeasurable (emb u)),
        ← Lp.norm_def]
      have hpoin := norm_value_le_mul_norm_gradient_of_subset_ball_haar
        (zero_le_one.trans (le_max_right R 1)) hball hp u.2
      have hu_norm : ‖u‖ ≤ (1 + 2 * max R 1) * ‖W1p.gradient u.1‖ := by
        have hnorm_eq : ‖u‖ = ‖u.1‖ := rfl
        rw [hnorm_eq]
        linarith [W1p.norm_le_norm_value_add_norm_gradient u.1]
      have h2 : ‖emb u‖ ≤ K * ‖W1p.gradient u.1‖ := by
        calc ‖emb u‖ ≤ ‖emb‖ * ‖u‖ := emb.le_opNorm u
          _ ≤ ‖emb‖ * ((1 + 2 * max R 1) * ‖W1p.gradient u.1‖) :=
              mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          _ = K * ‖W1p.gradient u.1‖ := by ring
      calc ‖emb u‖ ^ l ≤ (K * ‖W1p.gradient u.1‖) ^ l :=
            Real.rpow_le_rpow (norm_nonneg _) h2 hl0.le
        _ = K ^ l * ‖W1p.gradient u.1‖ ^ l := Real.mul_rpow hK_nn (norm_nonneg _)
    refine ⟨2 * (K ^ l + 1), by positivity, fun uv ↦ ?_⟩
    have h1 := hcomp uv.1
    have h2 := hcomp uv.2
    let a1 : ℝ := ‖W1p.gradient uv.1.1‖
    let a2 : ℝ := ‖W1p.gradient uv.2.1‖
    have ha1 : 0 ≤ a1 := norm_nonneg _
    have ha2 : 0 ≤ a2 := norm_nonneg _
    have hg1 : a1 ^ l ≤ (pGradNormPow p uv) ^ (l / p) := by
      have hle : a1 ^ p ≤ pGradNormPow p uv :=
        le_add_of_nonneg_right (Real.rpow_nonneg ha2 _)
      have heq1 : a1 ^ l = (a1 ^ p) ^ (l / p) := by
        rw [← Real.rpow_mul ha1, mul_div_cancel₀ l hp0.ne']
      rw [heq1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg ha1 _) hle (div_nonneg hl0.le hp0.le)
    have hg2 : a2 ^ l ≤ (pGradNormPow p uv) ^ (l / p) := by
      have hle : a2 ^ p ≤ pGradNormPow p uv :=
        le_add_of_nonneg_left (Real.rpow_nonneg ha1 _)
      have heq2 : a2 ^ l = (a2 ^ p) ^ (l / p) := by
        rw [← Real.rpow_mul ha2, mul_div_cancel₀ l hp0.ne']
      rw [heq2]
      exact Real.rpow_le_rpow (Real.rpow_nonneg ha2 _) hle (div_nonneg hl0.le hp0.le)
    have hpow_nn : 0 ≤ (pGradNormPow p uv) ^ (l / p) :=
      Real.rpow_nonneg (pGradNormPow_nonneg p uv) _
    calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            |W1p.value (mu := m) uv.2.1 x| ^ l ∂m)
        ≤ K ^ l * a1 ^ l + K ^ l * a2 ^ l := add_le_add h1 h2
      _ ≤ K ^ l * (pGradNormPow p uv) ^ (l / p) + K ^ l * (pGradNormPow p uv) ^ (l / p) :=
          add_le_add (mul_le_mul_of_nonneg_left hg1 hKl_nn)
            (mul_le_mul_of_nonneg_left hg2 hKl_nn)
      _ = 2 * K ^ l * (pGradNormPow p uv) ^ (l / p) := by ring
      _ ≤ 2 * (K ^ l + 1) * (pGradNormPow p uv) ^ (l / p) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow_nn

private lemma integral_rpow_add_pos_of_ne_zero [NeZero N]
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hl : 1 < l)
    (hsub : IsSubcriticalExponent N p l)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ≠ 0) :
    0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |W1p.value (mu := m) uv.2.1 x| ^ l ∂m) := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  let _ : Fact (1 ≤ ENNReal.ofReal l) := ⟨by rw [ENNReal.one_le_ofReal]; exact hl.le⟩
  have hsub' : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal l)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ := by
    dsimp only [IsSubcriticalExponent] at hsub
    simpa only [finrank_euclideanSpace_fin] using hsub
  have hi1 : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |W1p.value (mu := m) uv.1.1 x| ^ l ∂m :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hi2 : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |W1p.value (mu := m) uv.2.1 x| ^ l ∂m :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine lt_of_le_of_ne (add_nonneg hi1 hi2) fun h0 ↦ huv ?_
  have hcomp_zero (u : W1p0 m Ω (ENNReal.ofReal p))
      (hu0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) u.1 x| ^ l ∂m = 0) : u = 0 := by
    have hmem : MemLp (W1p.value (mu := m) u.1) (ENNReal.ofReal l) (m.restrict Ω) :=
      W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
        (p := ENNReal.ofReal p) (q := ENNReal.ofReal l)
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hsub' hΩ u
    have hint : Integrable (fun x ↦ |W1p.value (mu := m) u.1 x| ^ l) (m.restrict Ω) := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hl0.le] using
        hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hl0) ENNReal.ofReal_ne_top
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint).mp hu0
    have hval0 : W1p.value (mu := m) u.1 = 0 := by
      refine Lp.ext ?_
      filter_upwards [hae, Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))] with x hx hz
      rw [hz, Pi.zero_apply]
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hl0.ne').mp hx)
    have h0v : W1p.value (mu := m) (0 : W1p m Ω (ENNReal.ofReal p)) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    exact Subtype.ext (W1p.ext_value (hval0.trans h0v.symm))
  exact Prod.ext
    (hcomp_zero uv.1 (le_antisymm (by linarith) hi1))
    (hcomp_zero uv.2 (le_antisymm (by linarith) hi2))

/-- Positivity of the best Sobolev constant `0 < S_l` on any nonempty bounded open domain
`Ω ⊆ ℝ^N` for `1 < p` and subcritical `1 < l`. -/
theorem bestSobolevConst_pos [NeZero N] {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hl : 1 < l)
    (hsub : IsSubcriticalExponent N p l) :
    0 < bestSobolevConst m Ω p l := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hl0 : 0 < l := zero_lt_one.trans hl
  obtain ⟨C, hC_pos, hC⟩ := exists_integral_rpow_add_le_pGradNormPow (m := m) hΩ hp hl hsub
  obtain ⟨u₀, hu₀_val_ne⟩ := W1p0.exists_value_ne_zero (mu := m) (Omega := Ω)
    (p := ENNReal.ofReal p) hne
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h0' : W1p.value (mu := m) u₀.1 = 0 := by
      rw [congrArg Subtype.val h0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    exact hu₀_val_ne h0'
  let uv₀ : SystemSobolevSpace m Ω p := (u₀, 0)
  have huv₀_ne : uv₀ ≠ 0 := fun h ↦ hu₀_ne (congrArg Prod.fst h)
  have hS_ne : {r : ℝ | ∃ uv : SystemSobolevSpace m Ω p, uv ≠ 0 ∧
      r = pGradNormPow p uv /
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            |W1p.value (mu := m) uv.2.1 x| ^ l ∂m)) ^
            (p / l)}.Nonempty :=
    ⟨_, ⟨uv₀, huv₀_ne, rfl⟩⟩
  have hlow : C ^ (-(p / l)) ≤ bestSobolevConst m Ω p l := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨uv, huv, rfl⟩
    have hgrad_pos : 0 < pGradNormPow p uv := pGradNormPow_pos_of_ne_zero hΩ hp huv
    set I : ℝ :=
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) uv.2.1 x| ^ l ∂m)
    have hI_pos : 0 < I := integral_rpow_add_pos_of_ne_zero hΩ hl hsub huv
    have hI_pow : I ^ (p / l) ≤ C ^ (p / l) * pGradNormPow p uv := by
      calc I ^ (p / l) ≤ (C * (pGradNormPow p uv) ^ (l / p)) ^ (p / l) :=
            Real.rpow_le_rpow hI_pos.le (hC uv) (div_pos hp0 hl0).le
        _ = C ^ (p / l) * ((pGradNormPow p uv) ^ (l / p)) ^ (p / l) :=
            Real.mul_rpow hC_pos.le (Real.rpow_nonneg hgrad_pos.le _)
        _ = C ^ (p / l) * pGradNormPow p uv := by
            rw [← Real.rpow_mul hgrad_pos.le, div_mul_div_cancel₀ hp0.ne',
              div_self hl0.ne', Real.rpow_one]
    have hden_pos : 0 < I ^ (p / l) := Real.rpow_pos_of_pos hI_pos _
    rw [le_div_iff₀ hden_pos, Real.rpow_neg hC_pos.le, inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    linarith
  exact (Real.rpow_pos_of_pos hC_pos _).trans_le hlow

/-- Fundamental Sobolev inequality with best constant `S_l`:
`∫_Ω |u|^l + ∫_Ω |v|^l ≤ S_l^(-l/p) * ‖(u, v)‖^l` for all `(u, v) ∈ W`. -/
theorem integral_rpow_add_le_bestSobolevConst [NeZero N]
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hl : 1 < l)
    (hsub : IsSubcriticalExponent N p l)
    (uv : SystemSobolevSpace m Ω p) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) uv.2.1 x| ^ l ∂m) ≤
      (bestSobolevConst m Ω p l) ^ (-l / p) * (pGradNormPow p uv) ^ (l / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hS_pos : 0 < bestSobolevConst m Ω p l := bestSobolevConst_pos hne hΩ hp hl hsub
  rcases eq_or_ne uv 0 with rfl | huv
  · have h0int : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) ((0 : W1p0 m Ω (ENNReal.ofReal p)).1) x| ^ l ∂m) = 0 := by
      have hu1 : W1p.value (mu := m) ((0 : W1p0 m Ω (ENNReal.ofReal p)).1) = 0 := by
        rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
      have hae : (fun x ↦ |W1p.value (mu := m) ((0 : W1p0 m Ω (ENNReal.ofReal p)).1) x| ^ l) =ᵐ[
          m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] (fun _ ↦ (0 : ℝ)) := by
        rw [hu1]
        exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
          (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hl0.ne']
      rw [integral_congr_ae hae, integral_zero]
    rw [Prod.fst_zero, Prod.snd_zero, h0int, add_zero, pGradNormPow_zero hp,
      Real.zero_rpow (div_pos hl0 hp0).ne', mul_zero]
  · set I : ℝ :=
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) uv.1.1 x| ^ l ∂m) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |W1p.value (mu := m) uv.2.1 x| ^ l ∂m)
    have hI_pos : 0 < I := integral_rpow_add_pos_of_ne_zero hΩ hl hsub huv
    have hbdd : BddBelow {r : ℝ | ∃ w : SystemSobolevSpace m Ω p, w ≠ 0 ∧
        r = pGradNormPow p w /
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              |W1p.value (mu := m) w.1.1 x| ^ l ∂m) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              |W1p.value (mu := m) w.2.1 x| ^ l ∂m)) ^
              (p / l)} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      exact div_nonneg (pGradNormPow_nonneg p w)
        (Real.rpow_nonneg (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _)
    have hle : bestSobolevConst m Ω p l ≤ pGradNormPow p uv / I ^ (p / l) :=
      csInf_le hbdd ⟨uv, huv, rfl⟩
    have hden_pos : 0 < I ^ (p / l) := Real.rpow_pos_of_pos hI_pos _
    rw [le_div_iff₀ hden_pos] at hle
    have hrpow := Real.rpow_le_rpow (mul_nonneg hS_pos.le hden_pos.le) hle (div_pos hl0 hp0).le
    rw [Real.mul_rpow hS_pos.le hden_pos.le, ← Real.rpow_mul hI_pos.le,
      div_mul_div_cancel₀ hl0.ne', div_self hp0.ne', Real.rpow_one] at hrpow
    have hinv_S : (bestSobolevConst m Ω p l) ^ (-l / p) =
        ((bestSobolevConst m Ω p l) ^ (l / p))⁻¹ := by
      rw [neg_div, Real.rpow_neg hS_pos.le]
    rw [hinv_S, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _), mul_comm]
    exact hrpow

end SobolevSetup

/-! ### Weak formulation, energy functional `J_{λ,μ}`, and Nehari manifold `M_{λ,μ}` -/

section EnergyAndNehari

variable {N : ℕ}

/-- A pair `(u, v) ∈ W^{1,p}_0(Ω) × W^{1,p}_0(Ω)` is a weak solution of system `(E_{λ,μ})`
if for every test function `φ ∈ W^{1,p}_0(Ω)`,
`∫_Ω |∇u|^{p-2}∇u · ∇φ = λ ∫_Ω f |u|^{q-2}u φ + (r / (r + s)) ∫_Ω h |u|^{r-2}u |v|^s φ`
and
`∫_Ω |∇v|^{p-2}∇v · ∇φ = μ ∫_Ω g |v|^{q-2}v φ + (s / (r + s)) ∫_Ω h |u|^r |v|^{s-2}v φ`. -/
def IsWeakSolutionSystem {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : Prop :=
  (∀ φ : W1p0 m Ω (ENNReal.ofReal p),
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient φ.1 x⟫_ℝ ∂m =
      lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x * (|W1p.value (mu := m) uv.1.1 x| ^ (q - 2) * W1p.value (mu := m) uv.1.1 x) *
            W1p.value (mu := m) φ.1 x ∂m +
      (r / (r + s)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          h x * (|W1p.value (mu := m) uv.1.1 x| ^ (r - 2) * W1p.value (mu := m) uv.1.1 x) *
            |W1p.value (mu := m) uv.2.1 x| ^ s * W1p.value (mu := m) φ.1 x ∂m) ∧
  (∀ φ : W1p0 m Ω (ENNReal.ofReal p),
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient φ.1 x⟫_ℝ ∂m =
      mu * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g x * (|W1p.value (mu := m) uv.2.1 x| ^ (q - 2) * W1p.value (mu := m) uv.2.1 x) *
            W1p.value (mu := m) φ.1 x ∂m +
      (s / (r + s)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          h x * |W1p.value (mu := m) uv.1.1 x| ^ r *
            (|W1p.value (mu := m) uv.2.1 x| ^ (s - 2) * W1p.value (mu := m) uv.2.1 x) *
            W1p.value (mu := m) φ.1 x ∂m)

/-- Definitional characterization of `IsWeakSolutionSystem`. -/
theorem isWeakSolutionSystem_iff {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    IsWeakSolutionSystem f g h p q r s lam mu uv ↔
      (∀ φ : W1p0 m Ω (ENNReal.ofReal p),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪pLaplaceVec p (W1p.gradient uv.1.1 x), W1p.gradient φ.1 x⟫_ℝ ∂m =
          lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              f x * (|W1p.value (mu := m) uv.1.1 x| ^ (q - 2) * W1p.value (mu := m) uv.1.1 x) *
                W1p.value (mu := m) φ.1 x ∂m +
          (r / (r + s)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              h x * (|W1p.value (mu := m) uv.1.1 x| ^ (r - 2) * W1p.value (mu := m) uv.1.1 x) *
                |W1p.value (mu := m) uv.2.1 x| ^ s * W1p.value (mu := m) φ.1 x ∂m) ∧
      (∀ φ : W1p0 m Ω (ENNReal.ofReal p),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ⟪pLaplaceVec p (W1p.gradient uv.2.1 x), W1p.gradient φ.1 x⟫_ℝ ∂m =
          mu * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              g x * (|W1p.value (mu := m) uv.2.1 x| ^ (q - 2) * W1p.value (mu := m) uv.2.1 x) *
                W1p.value (mu := m) φ.1 x ∂m +
          (s / (r + s)) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              h x * |W1p.value (mu := m) uv.1.1 x| ^ r *
                (|W1p.value (mu := m) uv.2.1 x| ^ (s - 2) * W1p.value (mu := m) uv.2.1 x) *
                W1p.value (mu := m) φ.1 x ∂m) := Iff.rfl

/-- The weighted subhomogeneous single-power functional
`λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q`. -/
def singlePowerTerm {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g : EuclideanSpace ℝ (Fin N) → ℝ) (p q lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) +
    mu * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)

/-- Definitional unfolding of `singlePowerTerm`. -/
theorem singlePowerTerm_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g : EuclideanSpace ℝ (Fin N) → ℝ) (p q lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    singlePowerTerm f g p q lam mu uv =
      lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) +
        mu * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m) := by rfl

/-- The coupled superhomogeneous product-power functional `∫_Ω h |u|^r |v|^s`. -/
def coupledPowerTerm {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (h : EuclideanSpace ℝ (Fin N) → ℝ) (p r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
    h x * |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s ∂m

/-- Definitional unfolding of `coupledPowerTerm`. -/
theorem coupledPowerTerm_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (h : EuclideanSpace ℝ (Fin N) → ℝ) (p r s : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    coupledPowerTerm h p r s uv =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        h x * |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s ∂m := by rfl

/-- The Euler–Lagrange energy functional
`J_{λ,μ}(u, v) = (1/p) ‖(u, v)‖^p - (1/q)(λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q)
  - (1/(r+s)) ∫_Ω h |u|^r |v|^s`. -/
def energyJ {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  (1 / p) * pGradNormPow p uv - (1 / q) * singlePowerTerm f g p q lam mu uv -
    (1 / (r + s)) * coupledPowerTerm h p r s uv

/-- Definitional unfolding of `energyJ`. -/
theorem energyJ_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    energyJ f g h p q r s lam mu uv =
      (1 / p) * pGradNormPow p uv - (1 / q) * singlePowerTerm f g p q lam mu uv -
        (1 / (r + s)) * coupledPowerTerm h p r s uv := by rfl

/-- The Nehari fibering functional
`ψ_{λ,μ}(u, v) = ⟨J'_{λ,μ}(u, v), (u, v)⟩
  = ‖(u, v)‖^p - (λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q) - ∫_Ω h |u|^r |v|^s`. -/
def nehariPsi {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  pGradNormPow p uv - singlePowerTerm f g p q lam mu uv - coupledPowerTerm h p r s uv

/-- Definitional unfolding of `nehariPsi`. -/
theorem nehariPsi_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    nehariPsi f g h p q r s lam mu uv =
      pGradNormPow p uv - singlePowerTerm f g p q lam mu uv -
        coupledPowerTerm h p r s uv := by rfl

/-- The radial derivative
`⟨ψ'_{λ,μ}(u, v), (u, v)⟩
  = p ‖(u, v)‖^p - q(λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q) - (r+s) ∫_Ω h |u|^r |v|^s`. -/
def nehariDerivSelf {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : ℝ :=
  p * pGradNormPow p uv - q * singlePowerTerm f g p q lam mu uv -
    (r + s) * coupledPowerTerm h p r s uv

/-- Definitional unfolding of `nehariDerivSelf`. -/
theorem nehariDerivSelf_def {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    nehariDerivSelf f g h p q r s lam mu uv =
      p * pGradNormPow p uv - q * singlePowerTerm f g p q lam mu uv -
        (r + s) * coupledPowerTerm h p r s uv := by rfl

/-- The Nehari manifold
`M_{λ,μ} = {(u, v) ∈ W \ {(0, 0)} | ψ_{λ,μ}(u, v) = 0}`. -/
def nehariManifold (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Set (SystemSobolevSpace m Ω p) :=
  {uv | uv ≠ 0 ∧ nehariPsi f g h p q r s lam mu uv = 0}

@[simp] theorem mem_nehariManifold_iff {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} :
    uv ∈ nehariManifold m Ω f g h p q r s lam mu ↔
      uv ≠ 0 ∧ nehariPsi f g h p q r s lam mu uv = 0 := Iff.rfl

/-- The local-minimum Nehari branch
`M^+_{λ,μ} = {(u, v) ∈ M_{λ,μ} | ⟨ψ'_{λ,μ}(u, v), (u, v)⟩ > 0}`. -/
def nehariPlus (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Set (SystemSobolevSpace m Ω p) :=
  {uv ∈ nehariManifold m Ω f g h p q r s lam mu | 0 < nehariDerivSelf f g h p q r s lam mu uv}

@[simp] theorem mem_nehariPlus_iff {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} :
    uv ∈ nehariPlus m Ω f g h p q r s lam mu ↔
      uv ∈ nehariManifold m Ω f g h p q r s lam mu ∧
        0 < nehariDerivSelf f g h p q r s lam mu uv := Iff.rfl

/-- The degenerate Nehari singular locus
`M^0_{λ,μ} = {(u, v) ∈ M_{λ,μ} | ⟨ψ'_{λ,μ}(u, v), (u, v)⟩ = 0}`. -/
def nehariZero (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Set (SystemSobolevSpace m Ω p) :=
  {uv ∈ nehariManifold m Ω f g h p q r s lam mu | nehariDerivSelf f g h p q r s lam mu uv = 0}

@[simp] theorem mem_nehariZero_iff {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} :
    uv ∈ nehariZero m Ω f g h p q r s lam mu ↔
      uv ∈ nehariManifold m Ω f g h p q r s lam mu ∧
        nehariDerivSelf f g h p q r s lam mu uv = 0 := Iff.rfl

/-- The mountain-pass Nehari branch
`M^-_{λ,μ} = {(u, v) ∈ M_{λ,μ} | ⟨ψ'_{λ,μ}(u, v), (u, v)⟩ < 0}`. -/
def nehariMinus (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Set (SystemSobolevSpace m Ω p) :=
  {uv ∈ nehariManifold m Ω f g h p q r s lam mu | nehariDerivSelf f g h p q r s lam mu uv < 0}

@[simp] theorem mem_nehariMinus_iff {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} :
    uv ∈ nehariMinus m Ω f g h p q r s lam mu ↔
      uv ∈ nehariManifold m Ω f g h p q r s lam mu ∧
        nehariDerivSelf f g h p q r s lam mu uv < 0 := Iff.rfl

/-- The infimum `α^+_{λ,μ} = inf_{(u, v) ∈ M^+_{λ,μ}} J_{λ,μ}(u, v)`. -/
def alphaPlus (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    ℝ :=
  sInf (energyJ f g h p q r s lam mu '' nehariPlus m Ω f g h p q r s lam mu)

/-- Definitional unfolding of `alphaPlus`. -/
theorem alphaPlus_def (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    alphaPlus m Ω f g h p q r s lam mu =
      sInf (energyJ f g h p q r s lam mu '' nehariPlus m Ω f g h p q r s lam mu) := by rfl

/-- The infimum `α^-_{λ,μ} = inf_{(u, v) ∈ M^-_{λ,μ}} J_{λ,μ}(u, v)`. -/
def alphaMinus (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    ℝ :=
  sInf (energyJ f g h p q r s lam mu '' nehariMinus m Ω f g h p q r s lam mu)

/-- Definitional unfolding of `alphaMinus`. -/
theorem alphaMinus_def (m : Measure (EuclideanSpace ℝ (Fin N))) [m.IsAddHaarMeasure]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) (p q r s lam mu : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    alphaMinus m Ω f g h p q r s lam mu =
      sInf (energyJ f g h p q r s lam mu '' nehariMinus m Ω f g h p q r s lam mu) := by rfl

/-- Equation (2): on `M_{λ,μ}`,
`⟨ψ'_{λ,μ}(u, v), (u, v)⟩ = (p - q)(λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q) + (p - r - s) ∫_Ω h |u|^r |v|^s`.
-/
theorem nehariDerivSelf_eq_of_mem_nehariManifold {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariManifold m Ω f g h p q r s lam mu) :
    nehariDerivSelf f g h p q r s lam mu uv =
      (p - q) * singlePowerTerm f g p q lam mu uv +
        (p - r - s) * coupledPowerTerm h p r s uv := by
  have hpsi : pGradNormPow p uv =
      singlePowerTerm f g p q lam mu uv + coupledPowerTerm h p r s uv := by
    have h0 := (mem_nehariManifold_iff.mp huv).2
    dsimp only [nehariPsi] at h0; linarith
  dsimp only [nehariDerivSelf]; rw [hpsi]; ring

theorem nehariDerivSelf_eq_sub_coupled {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariManifold m Ω f g h p q r s lam mu) :
    nehariDerivSelf f g h p q r s lam mu uv =
      (p - q) * pGradNormPow p uv - (r + s - q) * coupledPowerTerm h p r s uv := by
  have hpsi : singlePowerTerm f g p q lam mu uv =
      pGradNormPow p uv - coupledPowerTerm h p r s uv := by
    have h0 := (mem_nehariManifold_iff.mp huv).2
    dsimp only [nehariPsi] at h0; linarith
  dsimp only [nehariDerivSelf]; rw [hpsi]; ring

theorem nehariDerivSelf_eq_sub_singlePower {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariManifold m Ω f g h p q r s lam mu) :
    nehariDerivSelf f g h p q r s lam mu uv =
      (p - r - s) * pGradNormPow p uv + (r + s - q) * singlePowerTerm f g p q lam mu uv := by
  have hpsi : coupledPowerTerm h p r s uv =
      pGradNormPow p uv - singlePowerTerm f g p q lam mu uv := by
    have h0 := (mem_nehariManifold_iff.mp huv).2
    dsimp only [nehariPsi] at h0; linarith
  dsimp only [nehariDerivSelf]; rw [hpsi]; ring

/-- Energy identity on `M_{λ,μ}`:
`J_{λ,μ}(u, v) = (r + s - p) / (p (r + s)) ‖(u, v)‖^p
  - (r + s - q) / (q (r + s)) (λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q)`. -/
theorem energyJ_eq_of_mem_nehariManifold {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 0 < p) (hq : 0 < q) (hrs : 0 < r + s)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariManifold m Ω f g h p q r s lam mu) :
    energyJ f g h p q r s lam mu uv =
      (r + s - p) / (p * (r + s)) * pGradNormPow p uv -
        (r + s - q) / (q * (r + s)) * singlePowerTerm f g p q lam mu uv := by
  have hpsi : coupledPowerTerm h p r s uv =
      pGradNormPow p uv - singlePowerTerm f g p q lam mu uv := by
    have h0 := (mem_nehariManifold_iff.mp huv).2
    dsimp only [nehariPsi] at h0; linarith
  dsimp only [energyJ]; rw [hpsi]
  field_simp [hp.ne', hq.ne', hrs.ne']; ring

/-- Alternative energy identity on `M_{λ,μ}` eliminating `singlePowerTerm`:
`J_{λ,μ}(u, v) = (1/p - 1/q) ‖(u, v)‖^p + (1/q - 1/(r + s)) ∫_Ω h |u|^r |v|^s`. -/
theorem energyJ_eq_add_coupled_of_mem_nehariManifold {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ} {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariManifold m Ω f g h p q r s lam mu) :
    energyJ f g h p q r s lam mu uv =
      (1 / p - 1 / q) * pGradNormPow p uv +
        (1 / q - 1 / (r + s)) * coupledPowerTerm h p r s uv := by
  have hpsi : singlePowerTerm f g p q lam mu uv =
      pGradNormPow p uv - coupledPowerTerm h p r s uv := by
    have h0 := (mem_nehariManifold_iff.mp huv).2
    dsimp only [nehariPsi] at h0; linarith
  dsimp only [energyJ]; rw [hpsi]; ring

end EnergyAndNehari

end Papers.arxiv_2511_21447
