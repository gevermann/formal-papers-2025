module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.AppendixRealLine
public import Papers.arxiv_2509_11515.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2509_11515.RealLineFourier

/-!
# Whole-Line Solvability and Kernel Approximation for Bi-Laplacian Equations with Transport

This module formalizes Section 3 (Theorems 1 and 2) of `arXiv:2509.11515` on the whole real line
$\Omega = \mathbb{R}$ under standard Lean axioms. We construct the auxiliary solution map
$t_{a,b} : H^4(\mathbb{R}) \to H^4(\mathbb{R})$, establish unique solvability of the linear
auxiliary equation, prove the $H^4(\mathbb{R})$ graph-norm and strict contraction bounds, prove
existence, uniqueness, and nontriviality of stationary solutions in both the noncritical ($a > 0$)
and critical ($a = 0$) regimes, and establish $H^4(\mathbb{R})$ convergence of solutions for
$L^1(\mathbb{R})$-approximating kernel sequences.

## Main declarations

* `Papers.arxiv_2509_11515.realLineAuxMap`: auxiliary operator
  $t_{a,b} : H^4(\mathbb{R}) \to H^4(\mathbb{R})$ defined via Fourier multiplier synthesis.
* `Papers.arxiv_2509_11515.solvesRealLineAuxProblem_iff_eq_auxMap`,
  `Papers.arxiv_2509_11515.solvesRealLineEquation_iff_isFixedPt_auxMap`: unique solvability of
  the auxiliary problem and fixed-point characterization of the nonlinear equation.
* `Papers.arxiv_2509_11515.h4RealGraphNorm_sq_realLineAuxMap_le`,
  `Papers.arxiv_2509_11515.h4RealGraphNorm_realLineAuxMap_sub_le`: squared $H^4(\mathbb{R})$
  norm bound and Lipschitz contraction estimate for $t_{a,b}$.
* `Papers.arxiv_2509_11515.existsUnique_isFixedPt_and_solvesRealLineEquation_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_solvesRealLineEquation_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_isFixedPt_and_solvesRealLineEquation_of_zero`,
  `Papers.arxiv_2509_11515.existsUnique_solvesRealLineEquation_of_zero`,
  `Papers.arxiv_2509_11515.solvesRealLineEquation_ne_zero`: Theorem 1 (Cases I and II, plus
  nontriviality).
* `Papers.arxiv_2509_11515.existsUnique_and_tendsto_solvesRealLineEquation_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_and_tendsto_solvesRealLineEquation_of_zero`: Theorem 2
  (existence in the sense of sequences and $H^4(\mathbb{R})$ convergence in Cases I and II).

## Source correspondence

* Auxiliary map $t_{a,b}$, Plancherel representation, norm bound, and contraction
  (`nfnldbi.tex:604-707`): `realLineAuxMap`,
  `realPlancherelTransform_zero_realLineAuxMap`, `realPlancherelTransform_four_realLineAuxMap`,
  `solvesRealLineAuxProblem_iff_eq_auxMap`, `h4RealGraphNorm_sq_realLineAuxMap_le`,
  `h4RealGraphNorm_realLineAuxMap_sub_le`.
* Theorem 1 (`nfnldbi.tex:324-356`, `708-717`):
  `existsUnique_isFixedPt_and_solvesRealLineEquation_of_pos`,
  `existsUnique_solvesRealLineEquation_of_pos`,
  `existsUnique_isFixedPt_and_solvesRealLineEquation_of_zero`,
  `existsUnique_solvesRealLineEquation_of_zero`, `solvesRealLineEquation_ne_zero`.
* Theorem 2 (`nfnldbi.tex:391-439`, `727-829`):
  `existsUnique_and_tendsto_solvesRealLineEquation_of_pos`,
  `existsUnique_and_tendsto_solvesRealLineEquation_of_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set TauCeti
open scoped ENNReal NNReal

/-! ### Section 1: Auxiliary Operator $t_{a,b}$, Norm Bounds, and Contraction -/

private def realLineAuxMultiplier (G : ℝ → ℝ) (a b p : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * (realFourierTransform G p / realLineSymbol a b p)

private theorem realLineAuxMultiplier_neg (G : ℝ → ℝ) (a b p : ℝ) :
    realLineAuxMultiplier G a b (-p) = star (realLineAuxMultiplier G a b p) := by
  simp only [realLineAuxMultiplier, realFourierTransform_neg, realLineSymbol_neg,
    Complex.star_def, map_mul, map_div₀, Complex.conj_ofReal]

private theorem eLpNorm_realLineAuxMultiplier_eq (G : ℝ → ℝ) (a b : ℝ) :
    eLpNorm (realLineAuxMultiplier G a b) ⊤ volume =
      ‖(Real.sqrt (2 * Real.pi) : ℂ)‖ₑ *
        eLpNorm (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) ⊤ volume := by
  have heq : realLineAuxMultiplier G a b =
      (Real.sqrt (2 * Real.pi) : ℂ) •
        (fun p : ℝ ↦ realFourierTransform G p / realLineSymbol a b p) := rfl
  rw [heq, eLpNorm_const_smul]

private theorem eLpNorm_pow_four_mul_realLineAuxMultiplier_eq (G : ℝ → ℝ) (a b : ℝ) :
    eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realLineAuxMultiplier G a b p) ⊤ volume =
      ‖(Real.sqrt (2 * Real.pi) : ℂ)‖ₑ *
        eLpNorm (fun p : ℝ ↦
          (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume := by
  have heq : (fun p : ℝ ↦ (p : ℂ) ^ 4 * realLineAuxMultiplier G a b p) =
      (Real.sqrt (2 * Real.pi) : ℂ) •
        (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) := by
    ext p
    simp only [realLineAuxMultiplier, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, eLpNorm_const_smul]

private theorem eLpNorm_realLineAuxMultiplier_lt_top {G : ℝ → ℝ} {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) :
    eLpNorm (realLineAuxMultiplier G a b) ⊤ volume < ⊤ := by
  rw [eLpNorm_realLineAuxMultiplier_eq]
  rw [realLineMultiplierNorm_def] at hN
  exact ENNReal.mul_lt_top eNorm_lt_top ((le_max_left _ _).trans_lt hN)

private theorem eLpNorm_pow_four_mul_realLineAuxMultiplier_lt_top {G : ℝ → ℝ} {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) :
    eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realLineAuxMultiplier G a b p) ⊤ volume < ⊤ := by
  rw [eLpNorm_pow_four_mul_realLineAuxMultiplier_eq]
  rw [realLineMultiplierNorm_def] at hN
  exact ENNReal.mul_lt_top eNorm_lt_top ((le_max_right _ _).trans_lt hN)

private theorem toReal_eLpNorm_realLineAuxMultiplier_le {G : ℝ → ℝ} {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) :
    (eLpNorm (realLineAuxMultiplier G a b) ⊤ volume).toReal ≤
      Real.sqrt (2 * Real.pi) * (realLineMultiplierNorm G a b).toReal := by
  rw [eLpNorm_realLineAuxMultiplier_eq, ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  · exact hN.ne
  · rw [realLineMultiplierNorm_def]; exact le_max_left _ _

private theorem toReal_eLpNorm_pow_four_mul_realLineAuxMultiplier_le {G : ℝ → ℝ} {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) :
    (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realLineAuxMultiplier G a b p) ⊤ volume).toReal ≤
      Real.sqrt (2 * Real.pi) * (realLineMultiplierNorm G a b).toReal := by
  rw [eLpNorm_pow_four_mul_realLineAuxMultiplier_eq, ENNReal.toReal_mul, toReal_eNorm,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  · exact hN.ne
  · rw [realLineMultiplierNorm_def]; exact le_max_right _ _

private theorem caratheodoryLipschitz_l_pos {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) : 0 < l :=
  (isCaratheodoryLipschitz_iff.mp hF).2.2.2.2.2.2.1

/-- Auxiliary solution operator $t_{a,b} : H^4(\mathbb{R}) \to H^4(\mathbb{R})$ sending
$v \in H^4(\mathbb{R})$ to the inverse Plancherel synthesis of
$\sqrt{2\pi}\,\frac{\widehat{G}(p)}{p^4 - a - i b p}\,\widehat{F(v(\cdot),\cdot)}(p)$. -/
def realLineAuxMap {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    Wkp (volume : Measure ℝ) ⊤ 2 4 :=
  h4RealOfMultiplier (nemytskiiLp hF (h4RealDerivL 0 v)) (realLineAuxMultiplier G a b)
    (realLineAuxMultiplier_neg G a b) (eLpNorm_realLineAuxMultiplier_lt_top hN)
    (eLpNorm_pow_four_mul_realLineAuxMultiplier_lt_top hN)

/-- Plancherel formula for the value of $t_{a,b} v$:
$\widehat{t_{a,b} v}(p) = \sqrt{2\pi}\,\frac{\widehat{G}(p)\,\widehat{F(v(\cdot),\cdot)}(p)}
{p^4 - a - i b p}$ almost everywhere. -/
theorem realPlancherelTransform_zero_realLineAuxMap {G : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    (realPlancherelTransform (h4RealDerivL 0 (realLineAuxMap hF hN v)) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * realFourierTransform G p *
        realPlancherelTransform (nemytskiiLp hF (h4RealDerivL 0 v)) p /
          realLineSymbol a b p := by
  filter_upwards [realPlancherelTransform_zero_h4RealOfMultiplier
    (nemytskiiLp hF (h4RealDerivL 0 v)) (realLineAuxMultiplier G a b)
    (realLineAuxMultiplier_neg G a b) (eLpNorm_realLineAuxMultiplier_lt_top hN)
    (eLpNorm_pow_four_mul_realLineAuxMultiplier_lt_top hN)] with p hp
  exact hp.trans (by rw [realLineAuxMultiplier]; ring)

/-- Plancherel formula for the fourth weak derivative of $t_{a,b} v$:
$\widehat{(t_{a,b} v)^{(4)}}(p) = \sqrt{2\pi}\,
\frac{p^4 \widehat{G}(p)\,\widehat{F(v(\cdot),\cdot)}(p)}{p^4 - a - i b p}$ almost everywhere. -/
theorem realPlancherelTransform_four_realLineAuxMap {G : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    (realPlancherelTransform (h4RealDerivL 4 (realLineAuxMap hF hN v)) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * (p : ℂ) ^ 4 * realFourierTransform G p *
        realPlancherelTransform (nemytskiiLp hF (h4RealDerivL 0 v)) p /
          realLineSymbol a b p := by
  filter_upwards [realPlancherelTransform_four_h4RealOfMultiplier
    (nemytskiiLp hF (h4RealDerivL 0 v)) (realLineAuxMultiplier G a b)
    (realLineAuxMultiplier_neg G a b) (eLpNorm_realLineAuxMultiplier_lt_top hN)
    (eLpNorm_pow_four_mul_realLineAuxMultiplier_lt_top hN)] with p hp
  exact hp.trans (by rw [realLineAuxMultiplier]; ring)

attribute [irreducible] realLineAuxMap

private theorem biLaplacianTransportOp_realLineAuxMap {G : ℝ → ℝ} (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    realLineBiLaplacianTransportOp a b (realLineAuxMap hF hN v) =
      realLineConvLp hG (nemytskiiLp hF (h4RealDerivL 0 v)) := by
  apply realPlancherelTransform_injective
  apply Lp.ext
  filter_upwards [realPlancherelTransform_biLaplacianTransportOp a b (realLineAuxMap hF hN v),
    realPlancherelTransform_zero_realLineAuxMap hF hN v,
    realPlancherelTransform_realLineConvLp hG (nemytskiiLp hF (h4RealDerivL 0 v)),
    ae_realLineSymbol_ne_zero a b] with p hop hu0 hconv hsym
  rw [hop, hu0, hconv]
  exact mul_div_cancel₀ _ hsym

/-- For $G \in L^1(\mathbb{R})$, Carathéodory-Lipschitz $F$, and finite multiplier norm $N_{a,b}$,
$u \in H^4(\mathbb{R})$ solves the linear auxiliary problem for $v \in H^4(\mathbb{R})$ if and
only if $u = t_{a,b} v$. -/
theorem solvesRealLineAuxProblem_iff_eq_auxMap {G : ℝ → ℝ} (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    SolvesRealLineAuxProblem a b G F v u ↔ u = realLineAuxMap hF hN v := by
  rw [solvesRealLineAuxProblem_iff]
  have hconv_ae := coeFn_realLineConvLp_nemytskii hG hF v
  have hrhs_eq : (∀ᵐ x : ℝ ∂volume,
      realLineBiLaplacianTransportOp a b u x = realLineNonlocalConv G F v x) ↔
      realLineBiLaplacianTransportOp a b u =
        realLineConvLp hG (nemytskiiLp hF (h4RealDerivL 0 v)) := by
    rw [Lp.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, hconv_ae] with x hx hcx
      exact hx.trans hcx.symm
    · filter_upwards [h, hconv_ae] with x hx hcx
      exact hx.trans hcx
  rw [hrhs_eq, ← biLaplacianTransportOp_realLineAuxMap hG hF hN v]
  exact (realLineBiLaplacianTransportOp_injective a b).eq_iff

/-- Fixed-point characterization of stationary whole-line solutions: under $G \in L^1(\mathbb{R})$
and $N_{a,b} < \infty$, $u \in H^4(\mathbb{R})$ solves the nonlinear integro-differential equation
if and only if $u$ is a fixed point of $t_{a,b}$. -/
theorem solvesRealLineEquation_iff_isFixedPt_auxMap {G : ℝ → ℝ} (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    SolvesRealLineEquation a b G F u ↔ Function.IsFixedPt (realLineAuxMap hF hN) u := by
  rw [solvesRealLineEquation_iff_aux, solvesRealLineAuxProblem_iff_eq_auxMap hG hF hN,
    Function.IsFixedPt, eq_comm]

private theorem graphNorm_sq_le_of_auxMultiplier {G : ℝ → ℝ} {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) {w : Wkp (volume : Measure ℝ) ⊤ 2 4}
    {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hw0 : (realPlancherelTransform (h4RealDerivL 0 w) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ realLineAuxMultiplier G a b p * realPlancherelTransform g p)
    (hw4 : (realPlancherelTransform (h4RealDerivL 4 w) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((p : ℂ) ^ 4 * realLineAuxMultiplier G a b p) * realPlancherelTransform g p) :
    h4RealGraphNorm w ^ 2 ≤
      4 * Real.pi * (realLineMultiplierNorm G a b).toReal ^ 2 * ‖g‖ ^ 2 := by
  have hb0 : ‖h4RealDerivL 0 w‖ ≤
      Real.sqrt (2 * Real.pi) * (realLineMultiplierNorm G a b).toReal * ‖g‖ := by
    rw [← norm_realPlancherelTransform (h4RealDerivL 0 w), ← norm_realPlancherelTransform g]
    exact (norm_lp_le_eLpNorm_top_mul (eLpNorm_realLineAuxMultiplier_lt_top hN) hw0).trans
      (mul_le_mul_of_nonneg_right (toReal_eLpNorm_realLineAuxMultiplier_le hN) (norm_nonneg _))
  have hb4 : ‖h4RealDerivL 4 w‖ ≤
      Real.sqrt (2 * Real.pi) * (realLineMultiplierNorm G a b).toReal * ‖g‖ := by
    rw [← norm_realPlancherelTransform (h4RealDerivL 4 w), ← norm_realPlancherelTransform g]
    exact (norm_lp_le_eLpNorm_top_mul
      (eLpNorm_pow_four_mul_realLineAuxMultiplier_lt_top hN) hw4).trans
      (mul_le_mul_of_nonneg_right (toReal_eLpNorm_pow_four_mul_realLineAuxMultiplier_le hN)
        (norm_nonneg _))
  have h0sq := pow_le_pow_left₀ (norm_nonneg _) hb0 2
  have h4sq := pow_le_pow_left₀ (norm_nonneg _) hb4 2
  rw [h4RealGraphNorm_sq]
  calc ‖h4RealDerivL 0 w‖ ^ 2 + ‖h4RealDerivL 4 w‖ ^ 2
      ≤ (Real.sqrt (2 * Real.pi) * (realLineMultiplierNorm G a b).toReal * ‖g‖) ^ 2 +
        (Real.sqrt (2 * Real.pi) * (realLineMultiplierNorm G a b).toReal * ‖g‖) ^ 2 :=
          add_le_add h0sq h4sq
    _ = 2 * Real.sqrt (2 * Real.pi) ^ 2 * (realLineMultiplierNorm G a b).toReal ^ 2 * ‖g‖ ^ 2 :=
          by ring
    _ = 4 * Real.pi * (realLineMultiplierNorm G a b).toReal ^ 2 * ‖g‖ ^ 2 := by
          rw [Real.sq_sqrt Real.two_pi_pos.le]; ring

/-- Squared $H^4(\mathbb{R})$ graph-norm bound for the auxiliary operator:
$\|t_{a,b} v\|_{H^4(\mathbb{R})}^2 \le 4\pi N_{a,b}^2 \|F(v(\cdot),\cdot)\|_{L^2(\mathbb{R})}^2$.
-/
theorem h4RealGraphNorm_sq_realLineAuxMap_le {G : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm (realLineAuxMap hF hN v) ^ 2 ≤
      4 * Real.pi * (realLineMultiplierNorm G a b).toReal ^ 2 *
        ‖nemytskiiLp hF (h4RealDerivL 0 v)‖ ^ 2 := by
  refine graphNorm_sq_le_of_auxMultiplier hN ?_ ?_
  · filter_upwards [realPlancherelTransform_zero_realLineAuxMap hF hN v] with p hp
    rw [hp, realLineAuxMultiplier]; ring
  · filter_upwards [realPlancherelTransform_four_realLineAuxMap hF hN v] with p hp
    rw [hp, realLineAuxMultiplier]; ring

/-- Lipschitz bound in the $H^4(\mathbb{R})$ graph norm for the auxiliary operator:
$\|t_{a,b} v_1 - t_{a,b} v_2\|_{H^4(\mathbb{R})} \le
2\sqrt{\pi}\,N_{a,b}\,l\,\|v_1 - v_2\|_{H^4(\mathbb{R})}$. -/
theorem h4RealGraphNorm_realLineAuxMap_sub_le {G : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤) (v₁ v₂ : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    h4RealGraphNorm (realLineAuxMap hF hN v₁ - realLineAuxMap hF hN v₂) ≤
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l *
        h4RealGraphNorm (v₁ - v₂) := by
  set u₁ := realLineAuxMap hF hN v₁
  set u₂ := realLineAuxMap hF hN v₂
  set f₁ := nemytskiiLp hF (h4RealDerivL 0 v₁)
  set f₂ := nemytskiiLp hF (h4RealDerivL 0 v₂)
  have hsq : h4RealGraphNorm (u₁ - u₂) ^ 2 ≤
      (2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * ‖f₁ - f₂‖) ^ 2 := by
    have h4pi : (2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * ‖f₁ - f₂‖) ^ 2 =
        4 * Real.pi * (realLineMultiplierNorm G a b).toReal ^ 2 * ‖f₁ - f₂‖ ^ 2 := by
      calc (2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * ‖f₁ - f₂‖) ^ 2
          = 4 * Real.sqrt Real.pi ^ 2 * (realLineMultiplierNorm G a b).toReal ^ 2 *
              ‖f₁ - f₂‖ ^ 2 := by ring
        _ = 4 * Real.pi * (realLineMultiplierNorm G a b).toReal ^ 2 * ‖f₁ - f₂‖ ^ 2 := by
              rw [Real.sq_sqrt Real.pi_pos.le]
    rw [h4pi]
    refine graphNorm_sq_le_of_auxMultiplier hN ?_ ?_
    · rw [map_sub, realPlancherelTransform_sub]
      filter_upwards [Lp.coeFn_sub (realPlancherelTransform (h4RealDerivL 0 u₁))
          (realPlancherelTransform (h4RealDerivL 0 u₂)),
        realPlancherelTransform_zero_realLineAuxMap hF hN v₁,
        realPlancherelTransform_zero_realLineAuxMap hF hN v₂,
        show (realPlancherelTransform (f₁ - f₂) : ℝ → ℂ) =ᵐ[volume]
          (realPlancherelTransform f₁ - realPlancherelTransform f₂ : Lp ℂ 2 volume) by
          rw [realPlancherelTransform_sub],
        Lp.coeFn_sub (realPlancherelTransform f₁) (realPlancherelTransform f₂)]
        with p hsub hu₁ hu₂ hfsub₁ hfsub₂
      rw [hsub, Pi.sub_apply, hu₁, hu₂, hfsub₁, hfsub₂, Pi.sub_apply, realLineAuxMultiplier]
      ring
    · rw [map_sub, realPlancherelTransform_sub]
      filter_upwards [Lp.coeFn_sub (realPlancherelTransform (h4RealDerivL 4 u₁))
          (realPlancherelTransform (h4RealDerivL 4 u₂)),
        realPlancherelTransform_four_realLineAuxMap hF hN v₁,
        realPlancherelTransform_four_realLineAuxMap hF hN v₂,
        show (realPlancherelTransform (f₁ - f₂) : ℝ → ℂ) =ᵐ[volume]
          (realPlancherelTransform f₁ - realPlancherelTransform f₂ : Lp ℂ 2 volume) by
          rw [realPlancherelTransform_sub],
        Lp.coeFn_sub (realPlancherelTransform f₁) (realPlancherelTransform f₂)]
        with p hsub hu₁ hu₂ hfsub₁ hfsub₂
      rw [hsub, Pi.sub_apply, hu₁, hu₂, hfsub₁, hfsub₂, Pi.sub_apply, realLineAuxMultiplier]
      ring
  have hnorm_le : h4RealGraphNorm (u₁ - u₂) ≤
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * ‖f₁ - f₂‖ :=
    (sq_le_sq₀ (h4RealGraphNorm_nonneg _) (by positivity)).mp hsq
  have hlip : ‖f₁ - f₂‖ ≤ l * h4RealGraphNorm (v₁ - v₂) := by
    calc ‖f₁ - f₂‖
        ≤ l * ‖h4RealDerivL 0 v₁ - h4RealDerivL 0 v₂‖ := norm_nemytskiiLp_sub_le hF _ _
      _ = l * ‖h4RealDerivL 0 (v₁ - v₂)‖ := by rw [← map_sub]
      _ ≤ l * h4RealGraphNorm (v₁ - v₂) :=
          mul_le_mul_of_nonneg_left (norm_h4RealDerivL_zero_le_graphNorm (v₁ - v₂))
            (caratheodoryLipschitz_l_pos hF).le
  calc h4RealGraphNorm (u₁ - u₂)
      ≤ 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal *
          (l * h4RealGraphNorm (v₁ - v₂)) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hlip (by positivity))
    _ = 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l *
          h4RealGraphNorm (v₁ - v₂) := by ring

/-! ### Section 2: Banach Contraction Fixed Point and Theorem 1 -/

private theorem existsUnique_isFixedPt_of_graphNorm_contraction
    {T : Wkp (volume : Measure ℝ) ⊤ 2 4 → Wkp (volume : Measure ℝ) ⊤ 2 4} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT : ∀ u v : Wkp (volume : Measure ℝ) ⊤ 2 4,
      h4RealGraphNorm (T u - T v) ≤ q * h4RealGraphNorm (u - v)) :
    ∃! v : Wkp (volume : Measure ℝ) ⊤ 2 4, Function.IsFixedPt T v := by
  let x : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun n ↦ T^[n] 0
  have hstep : ∀ n : ℕ, h4RealGraphNorm (x (n + 1) - x n) ≤ h4RealGraphNorm (T 0) * q ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [x, zero_add, Function.iterate_zero, id_eq, Function.iterate_one, sub_zero,
        pow_zero, mul_one]
      exact le_rfl
    | succ n ih =>
      have hx : x (n + 2) - x (n + 1) = T (x (n + 1)) - T (x n) := by
        simp only [x, Function.iterate_succ_apply']
      calc h4RealGraphNorm (x (n + 2) - x (n + 1))
          = h4RealGraphNorm (T (x (n + 1)) - T (x n)) := by rw [hx]
        _ ≤ q * h4RealGraphNorm (x (n + 1) - x n) := hT _ _
        _ ≤ q * (h4RealGraphNorm (T 0) * q ^ n) := mul_le_mul_of_nonneg_left ih hq0
        _ = h4RealGraphNorm (T 0) * q ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_geometric q (2 * h4RealGraphNorm (T 0)) hq1 fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖x (n + 1) - x n‖
        ≤ 2 * h4RealGraphNorm (x (n + 1) - x n) := norm_le_two_mul_h4RealGraphNorm _
      _ ≤ 2 * (h4RealGraphNorm (T 0) * q ^ n) := mul_le_mul_of_nonneg_left (hstep n) (by norm_num)
      _ = 2 * h4RealGraphNorm (T 0) * q ^ n := by ring
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hTv_lim : Tendsto (fun n : ℕ ↦ T (x n)) atTop (nhds (T v)) := by
    rw [tendsto_h4Real_iff_graphNorm] at hv ⊢
    refine squeeze_zero (fun _ ↦ h4RealGraphNorm_nonneg _) (fun n ↦ hT (x n) v) ?_
    simpa only [mul_zero] using hv.const_mul q
  have hshift : Tendsto (fun n : ℕ ↦ T (x n)) atTop (nhds v) := by
    have heq : (fun n : ℕ ↦ T (x n)) = fun n : ℕ ↦ x (n + 1) :=
      funext fun n ↦ (Function.iterate_succ_apply' T n 0).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hv
  have hv_fix : Function.IsFixedPt T v := tendsto_nhds_unique hTv_lim hshift
  refine ⟨v, hv_fix, fun w hw ↦ ?_⟩
  have hle : h4RealGraphNorm (w - v) ≤ q * h4RealGraphNorm (w - v) := by
    calc h4RealGraphNorm (w - v)
        = h4RealGraphNorm (T w - T v) := by rw [hw.eq, hv_fix.eq]
      _ ≤ q * h4RealGraphNorm (w - v) := hT w v
  have hgn0 : h4RealGraphNorm (w - v) = 0 :=
    le_antisymm (by nlinarith [h4RealGraphNorm_nonneg (w - v)]) (h4RealGraphNorm_nonneg (w - v))
  have hnorm0 : ‖w - v‖ = 0 :=
    le_antisymm ((norm_le_two_mul_h4RealGraphNorm (w - v)).trans (by rw [hgn0]; norm_num))
      (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Nontriviality of stationary whole-line solutions: if $u \in H^4(\mathbb{R})$ solves the
nonlinear integro-differential equation and $\mathrm{supp}\,\widehat{F(0,\cdot)} \cap
\mathrm{supp}\,\widehat{G}$ has nonzero Lebesgue measure, then $u \ne 0$. -/
theorem solvesRealLineEquation_ne_zero {G : ℝ → ℝ} (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    {u : Wkp (volume : Measure ℝ) ⊤ 2 4} (hu : SolvesRealLineEquation a b G F u)
    (hsupp : volume (Function.support (realPlancherelTransform
        ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
      Function.support (realFourierTransform G)) ≠ 0) :
    u ≠ 0 := by
  intro hu0
  subst hu0
  set f₀ := (memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x)
  have hnem0 : nemytskiiLp hF (h4RealDerivL 0 0) = f₀ := by
    apply Lp.ext
    rw [map_zero]
    filter_upwards [coeFn_nemytskiiLp hF 0, Lp.coeFn_zero ℝ 2 volume,
      (memLp_zero_of_caratheodoryLipschitz hF).coeFn_toLp] with x hnx hzx hfx
    rw [hnx, hzx, Pi.zero_apply, hfx]
  have haux0 : ∀ᵐ x : ℝ ∂volume, (0 : Lp ℝ 2 volume) x = realLineNonlocalConv G F 0 x := by
    have h0 := solvesRealLineAuxProblem_iff.mp (solvesRealLineEquation_iff_aux.mp hu)
    rwa [map_zero] at h0
  have hconv0 : realLineConvLp hG f₀ = 0 := by
    apply Lp.ext
    have hnem_conv := coeFn_realLineConvLp_nemytskii hG hF 0
    rw [hnem0] at hnem_conv
    filter_upwards [hnem_conv, haux0] with x hcx hax
    exact hcx.trans hax.symm
  have hplan0 : (realPlancherelTransform (realLineConvLp hG f₀) : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hconv0, realPlancherelTransform_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hae_not_mem : ∀ᵐ p : ℝ ∂volume,
      p ∉ Function.support (realPlancherelTransform f₀) ∩
        Function.support (realFourierTransform G) := by
    filter_upwards [realPlancherelTransform_realLineConvLp hG f₀, hplan0] with p hp hp0 hmem
    have hprod : (Real.sqrt (2 * Real.pi) : ℂ) * realFourierTransform G p *
        realPlancherelTransform f₀ p = 0 := hp.symm.trans hp0
    rcases mul_eq_zero.mp hprod with h1 | hf0_z
    · exact hmem.2 ((mul_eq_zero.mp h1).resolve_left hsqrt_ne)
    · exact hmem.1 hf0_z
  have hvol0 : volume {p : ℝ | p ∈ Function.support (realPlancherelTransform f₀) ∩
      Function.support (realFourierTransform G)} = 0 := by
    simpa only [Classical.not_not] using ae_iff.mp hae_not_mem
  rw [Set.ofPred_mem_eq] at hvol0
  exact hsupp hvol0

private theorem existsUnique_isFixedPt_and_solves_of_lt_top {G : ℝ → ℝ}
    (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (hN : realLineMultiplierNorm G a b < ⊤)
    (hsmall : 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l < 1) :
    ∃ v : Wkp (volume : Measure ℝ) ⊤ 2 4,
      (Function.IsFixedPt (realLineAuxMap hF hN) v ∧
        ∀ w, Function.IsFixedPt (realLineAuxMap hF hN) w → w = v) ∧
      (SolvesRealLineEquation a b G F v ∧
        ∀ w, SolvesRealLineEquation a b G F w → w = v) ∧
      (volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform G)) ≠ 0 → v ≠ 0) := by
  have hq0 : 0 ≤ 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l :=
    mul_nonneg (by positivity) (caratheodoryLipschitz_l_pos hF).le
  obtain ⟨v, hv_fix, hv_uniq⟩ := existsUnique_isFixedPt_of_graphNorm_contraction hq0 hsmall
    (h4RealGraphNorm_realLineAuxMap_sub_le hF hN)
  have hv_sol : SolvesRealLineEquation a b G F v :=
    (solvesRealLineEquation_iff_isFixedPt_auxMap hG hF hN v).mpr hv_fix
  exact ⟨v, ⟨hv_fix, hv_uniq⟩,
    ⟨hv_sol, fun w hw ↦ hv_uniq w
      ((solvesRealLineEquation_iff_isFixedPt_auxMap hG hF hN w).mp hw)⟩,
    solvesRealLineEquation_ne_zero hG hF hv_sol⟩

/-- Noncritical whole-line solvability ($a > 0$, $b \ne 0$): under $G \in L^1(\mathbb{R})$,
Carathéodory-Lipschitz $F$, and $2\sqrt{\pi}\,N_{a,b}\,l < 1$, the auxiliary operator $t_{a,b}$
admits a unique fixed point $v \in H^4(\mathbb{R})$, which is also the unique stationary solution
in $H^4(\mathbb{R})$ and is nontrivial whenever $\mathrm{supp}\,\widehat{F(0,\cdot)} \cap
\mathrm{supp}\,\widehat{G}$ has nonzero measure. -/
theorem existsUnique_isFixedPt_and_solvesRealLineEquation_of_pos {G : ℝ → ℝ}
    (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l < 1) :
    ∃ v : Wkp (volume : Measure ℝ) ⊤ 2 4,
      (Function.IsFixedPt
          (realLineAuxMap hF (realLineMultiplierNorm_lt_top_of_pos hG ha hb)) v ∧
        ∀ w, Function.IsFixedPt
          (realLineAuxMap hF (realLineMultiplierNorm_lt_top_of_pos hG ha hb)) w → w = v) ∧
      (SolvesRealLineEquation a b G F v ∧
        ∀ w, SolvesRealLineEquation a b G F w → w = v) ∧
      (volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform G)) ≠ 0 → v ≠ 0) :=
  existsUnique_isFixedPt_and_solves_of_lt_top hG hF
    (realLineMultiplierNorm_lt_top_of_pos hG ha hb) hsmall

/-- Unique stationary solvability in $H^4(\mathbb{R})$ in the noncritical regime $a > 0$,
$b \ne 0$ under $2\sqrt{\pi}\,N_{a,b}\,l < 1$. -/
theorem existsUnique_solvesRealLineEquation_of_pos {G : ℝ → ℝ}
    (hG : Integrable G volume) {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l < 1) :
    ∃! u : Wkp (volume : Measure ℝ) ⊤ 2 4, SolvesRealLineEquation a b G F u := by
  obtain ⟨v, -, ⟨hv_sol, hv_uniq⟩, -⟩ :=
    existsUnique_isFixedPt_and_solvesRealLineEquation_of_pos hG hF ha hb hsmall
  exact ⟨v, hv_sol, hv_uniq⟩

/-- Critical whole-line solvability ($a = 0$, $b \ne 0$): under $G, x G \in L^1(\mathbb{R})$,
zero-mean orthogonality $\int_{\mathbb{R}} G(x)\,dx = 0$, Carathéodory-Lipschitz $F$, and
$2\sqrt{\pi}\,N_{0,b}\,l < 1$, the auxiliary operator $t_{0,b}$ admits a unique fixed point
$v \in H^4(\mathbb{R})$, which is also the unique stationary solution in $H^4(\mathbb{R})$ and is
nontrivial whenever $\mathrm{supp}\,\widehat{F(0,\cdot)} \cap \mathrm{supp}\,\widehat{G}$ has
nonzero measure. -/
theorem existsUnique_isFixedPt_and_solvesRealLineEquation_of_zero {G : ℝ → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : ℝ ↦ x * G x) volume)
    (horth : HasRealLineZeroMean G) {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {b : ℝ} (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G 0 b).toReal * l < 1) :
    ∃ v : Wkp (volume : Measure ℝ) ⊤ 2 4,
      (Function.IsFixedPt
          (realLineAuxMap hF ((realLineMultiplierNorm_zero_lt_top_iff hG hxG hb).mpr horth)) v ∧
        ∀ w, Function.IsFixedPt
          (realLineAuxMap hF ((realLineMultiplierNorm_zero_lt_top_iff hG hxG hb).mpr horth)) w →
          w = v) ∧
      (SolvesRealLineEquation 0 b G F v ∧
        ∀ w, SolvesRealLineEquation 0 b G F w → w = v) ∧
      (volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform G)) ≠ 0 → v ≠ 0) :=
  existsUnique_isFixedPt_and_solves_of_lt_top hG hF
    ((realLineMultiplierNorm_zero_lt_top_iff hG hxG hb).mpr horth) hsmall

/-- Unique stationary solvability in $H^4(\mathbb{R})$ in the critical regime $a = 0$, $b \ne 0$
under $x G \in L^1(\mathbb{R})$, zero-mean orthogonality, and $2\sqrt{\pi}\,N_{0,b}\,l < 1$. -/
theorem existsUnique_solvesRealLineEquation_of_zero {G : ℝ → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : ℝ ↦ x * G x) volume)
    (horth : HasRealLineZeroMean G) {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {b : ℝ} (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G 0 b).toReal * l < 1) :
    ∃! u : Wkp (volume : Measure ℝ) ⊤ 2 4, SolvesRealLineEquation 0 b G F u := by
  obtain ⟨v, -, ⟨hv_sol, hv_uniq⟩, -⟩ :=
    existsUnique_isFixedPt_and_solvesRealLineEquation_of_zero hG hxG horth hF hb hsmall
  exact ⟨v, hv_sol, hv_uniq⟩

/-! ### Section 3: Kernel Approximation and Convergence in the Sense of Sequences (Theorem 2) -/

private theorem sqrt_two_pi_le_two_mul_sqrt_pi :
    Real.sqrt (2 * Real.pi) ≤ 2 * Real.sqrt Real.pi := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  calc Real.sqrt (2 * Real.pi) ^ 2
      = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
    _ ≤ 4 * Real.pi := by linarith [Real.pi_pos]
    _ = 4 * Real.sqrt Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    _ = (2 * Real.sqrt Real.pi) ^ 2 := by ring

private theorem memLp_mul_of_top {m : ℝ → ℂ} (hm : eLpNorm m ⊤ volume < ⊤)
    (g : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (fun p : ℝ ↦ m p * g p) 2 volume := by
  refine MemLp.mono' ((Lp.memLp g).norm.const_mul (eLpNorm m ⊤ volume).toReal)
    ((aestronglyMeasurable_of_eLpNorm_ne_top hm.ne).mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := volume)] with p hp
  have hmp : ‖m p‖ ≤ (eLpNorm m ⊤ volume).toReal := by
    simpa [toReal_eNorm] using
      ENNReal.toReal_mono hm.ne (hp.trans eLpNormEssSup_le_eLpNorm_top)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hmp (norm_nonneg (g p))

private theorem norm_plancherel_multiplier_sub_le {M₁ M₂ : ℝ → ℂ}
    (hM₁ : eLpNorm M₁ ⊤ volume < ⊤) (hM₂ : eLpNorm M₂ ⊤ volume < ⊤)
    {w₁ w₂ φ₁ φ₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (hw₁ : (realPlancherelTransform w₁ : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * M₁ p * realPlancherelTransform φ₁ p)
    (hw₂ : (realPlancherelTransform w₂ : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * M₂ p * realPlancherelTransform φ₂ p) :
    ‖w₁ - w₂‖ ≤
      Real.sqrt (2 * Real.pi) * (eLpNorm (fun p : ℝ ↦ M₁ p - M₂ p) ⊤ volume).toReal * ‖φ₂‖ +
        Real.sqrt (2 * Real.pi) * (eLpNorm M₁ ⊤ volume).toReal * ‖φ₁ - φ₂‖ := by
  have hdiff_top : eLpNorm (fun p : ℝ ↦ M₁ p - M₂ p) ⊤ volume < ⊤ := by
    have heq : (fun p : ℝ ↦ M₁ p - M₂ p) = M₁ + -M₂ := funext fun p ↦ sub_eq_add_neg _ _
    rw [heq]
    exact (eLpNorm_add_le le_top).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hM₁, by rwa [eLpNorm_neg]⟩)
  let g₂ := realPlancherelTransform φ₂
  let gd := realPlancherelTransform (φ₁ - φ₂)
  let h₁ := (memLp_mul_of_top hdiff_top g₂).toLp (fun p : ℝ ↦ (M₁ p - M₂ p) * g₂ p)
  let h₂ := (memLp_mul_of_top hM₁ gd).toLp (fun p : ℝ ↦ M₁ p * gd p)
  have hsplit : realPlancherelTransform (w₁ - w₂) = (Real.sqrt (2 * Real.pi) : ℂ) • (h₁ + h₂) :=
    Lp.ext_iff.mpr <| by
      rw [realPlancherelTransform_sub]
      have hgd : (gd : ℝ → ℂ) =ᵐ[volume]
          (realPlancherelTransform φ₁ - realPlancherelTransform φ₂ : Lp ℂ 2 volume) := by
        dsimp only [gd]; rw [realPlancherelTransform_sub]
      filter_upwards [Lp.coeFn_sub (realPlancherelTransform w₁) (realPlancherelTransform w₂),
        hw₁, hw₂, Lp.coeFn_smul (Real.sqrt (2 * Real.pi) : ℂ) (h₁ + h₂), Lp.coeFn_add h₁ h₂,
        (memLp_mul_of_top hdiff_top g₂).coeFn_toLp, (memLp_mul_of_top hM₁ gd).coeFn_toLp, hgd,
        Lp.coeFn_sub (realPlancherelTransform φ₁) (realPlancherelTransform φ₂)]
        with p hwsub hp₁ hp₂ hsmul hadd hh₁ hh₂ hgdeq hφsub
      rw [hwsub, Pi.sub_apply, hp₁, hp₂, hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply,
        hh₁, hh₂, hgdeq, hφsub, Pi.sub_apply]
      dsimp only [g₂]; ring
  have hb₁ : ‖h₁‖ ≤ (eLpNorm (fun p : ℝ ↦ M₁ p - M₂ p) ⊤ volume).toReal * ‖φ₂‖ := by
    rw [← norm_realPlancherelTransform φ₂]
    exact norm_lp_le_eLpNorm_top_mul hdiff_top (memLp_mul_of_top hdiff_top g₂).coeFn_toLp
  have hb₂ : ‖h₂‖ ≤ (eLpNorm M₁ ⊤ volume).toReal * ‖φ₁ - φ₂‖ := by
    rw [← norm_realPlancherelTransform (φ₁ - φ₂)]
    exact norm_lp_le_eLpNorm_top_mul hM₁ (memLp_mul_of_top hM₁ gd).coeFn_toLp
  calc ‖w₁ - w₂‖
      = ‖realPlancherelTransform (w₁ - w₂)‖ := (norm_realPlancherelTransform _).symm
    _ = Real.sqrt (2 * Real.pi) * ‖h₁ + h₂‖ := by
          rw [hsplit, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt (2 * Real.pi) * (‖h₁‖ + ‖h₂‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * Real.pi) *
          ((eLpNorm (fun p : ℝ ↦ M₁ p - M₂ p) ⊤ volume).toReal * ‖φ₂‖ +
            (eLpNorm M₁ ⊤ volume).toReal * ‖φ₁ - φ₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Real.pi) * (eLpNorm (fun p : ℝ ↦ M₁ p - M₂ p) ⊤ volume).toReal * ‖φ₂‖ +
          Real.sqrt (2 * Real.pi) * (eLpNorm M₁ ⊤ volume).toReal * ‖φ₁ - φ₂‖ := by ring

private theorem existsUnique_and_tendsto_of_lt_top {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGm : ∀ m : ℕ, Integrable (G_seq m) volume) (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b ε : ℝ} (hε : 0 < ε)
    (hNm : ∀ m : ℕ, realLineMultiplierNorm (G_seq m) a b < ⊤)
    (hN : realLineMultiplierNorm G a b < ⊤)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε)
    (hsmall_G : 2 * Real.sqrt Real.pi * (realLineMultiplierNorm G a b).toReal * l ≤ 1 - ε)
    (hdiv0 : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol a b p - realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
      atTop (nhds 0))
    (hdiv4 : Tendsto (fun m : ℕ ↦ eLpNorm (fun p : ℝ ↦
      (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p / realLineSymbol a b p -
        (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume)
      atTop (nhds 0)) :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4) (u : Wkp (volume : Measure ℝ) ⊤ 2 4),
      (∀ m : ℕ, SolvesRealLineEquation a b (G_seq m) F (u_seq m) ∧
        ∀ w, SolvesRealLineEquation a b (G_seq m) F w → w = u_seq m) ∧
      (SolvesRealLineEquation a b G F u ∧
        ∀ w, SolvesRealLineEquation a b G F w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4RealGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform (G_seq m))) ≠ 0 → u_seq m ≠ 0) ∧
      (volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform G)) ≠ 0 → u ≠ 0) := by
  have hl_pos : 0 < l := caratheodoryLipschitz_l_pos hF
  have hex_m : ∀ m : ℕ, ∃! w : Wkp (volume : Measure ℝ) ⊤ 2 4,
      SolvesRealLineEquation a b (G_seq m) F w := fun m ↦ by
    obtain ⟨v, -, hv, -⟩ := existsUnique_isFixedPt_and_solves_of_lt_top (hGm m) hF (hNm m)
      (by linarith [hsmall m])
    exact ⟨v, hv.1, hv.2⟩
  obtain ⟨u, -, ⟨hu, hu_uniq⟩, -⟩ :=
    existsUnique_isFixedPt_and_solves_of_lt_top hG hF hN (by linarith)
  let u_seq : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun m ↦ (hex_m m).exists.choose
  have hu_seq : ∀ m : ℕ, SolvesRealLineEquation a b (G_seq m) F (u_seq m) :=
    fun m ↦ (hex_m m).exists.choose_spec
  let φ_seq : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun m ↦ nemytskiiLp hF (h4RealDerivL 0 (u_seq m))
  let φ : Lp ℝ 2 (volume : Measure ℝ) := nemytskiiLp hF (h4RealDerivL 0 u)
  have hu_fix : realLineAuxMap hF hN u = u :=
    (solvesRealLineEquation_iff_isFixedPt_auxMap hG hF hN u).mp hu
  have hum_fix : ∀ m : ℕ, realLineAuxMap hF (hNm m) (u_seq m) = u_seq m := fun m ↦
    (solvesRealLineEquation_iff_isFixedPt_auxMap (hGm m) hF (hNm m) (u_seq m)).mp (hu_seq m)
  have htail_le : ∀ (m : ℕ) (M : ℝ → ℂ),
      eLpNorm M ⊤ volume ≤ realLineMultiplierNorm (G_seq m) a b →
      Real.sqrt (2 * Real.pi) * (eLpNorm M ⊤ volume).toReal * ‖φ_seq m - φ‖ ≤
        (1 - ε) * ‖h4RealDerivL 0 (u_seq m - u)‖ := fun m M hle ↦ by
    have hφ_lip : ‖φ_seq m - φ‖ ≤ l * ‖h4RealDerivL 0 (u_seq m - u)‖ := by
      simpa only [φ_seq, φ, map_sub] using
        norm_nemytskiiLp_sub_le hF (h4RealDerivL 0 (u_seq m)) (h4RealDerivL 0 u)
    have hB_le : Real.sqrt (2 * Real.pi) * (eLpNorm M ⊤ volume).toReal * l ≤ 1 - ε :=
      (mul_le_mul_of_nonneg_right (mul_le_mul sqrt_two_pi_le_two_mul_sqrt_pi
        (ENNReal.toReal_mono (hNm m).ne hle) ENNReal.toReal_nonneg (by positivity))
        hl_pos.le).trans (hsmall m)
    calc Real.sqrt (2 * Real.pi) * (eLpNorm M ⊤ volume).toReal * ‖φ_seq m - φ‖
        ≤ Real.sqrt (2 * Real.pi) * (eLpNorm M ⊤ volume).toReal *
            (l * ‖h4RealDerivL 0 (u_seq m - u)‖) :=
          mul_le_mul_of_nonneg_left hφ_lip (by positivity)
      _ = (Real.sqrt (2 * Real.pi) * (eLpNorm M ⊤ volume).toReal * l) *
            ‖h4RealDerivL 0 (u_seq m - u)‖ := by ring
      _ ≤ (1 - ε) * ‖h4RealDerivL 0 (u_seq m - u)‖ :=
          mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)
  have hM0_le : ∀ H : ℝ → ℝ, eLpNorm (fun p : ℝ ↦ realFourierTransform H p /
      realLineSymbol a b p) ⊤ volume ≤ realLineMultiplierNorm H a b := fun H ↦ by
    rw [realLineMultiplierNorm_def]; exact le_max_left _ _
  have hM4_le : ∀ H : ℝ → ℝ, eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform H p /
      realLineSymbol a b p) ⊤ volume ≤ realLineMultiplierNorm H a b := fun H ↦ by
    rw [realLineMultiplierNorm_def]; exact le_max_right _ _
  have hL2_bound : ∀ m : ℕ, ‖h4RealDerivL 0 (u_seq m - u)‖ ≤ (Real.sqrt (2 * Real.pi) / ε) *
      (eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p / realLineSymbol a b p -
        realFourierTransform G p / realLineSymbol a b p) ⊤ volume).toReal * ‖φ‖ := fun m ↦ by
    have h1 := norm_plancherel_multiplier_sub_le ((hM0_le _).trans_lt (hNm m))
      ((hM0_le _).trans_lt hN) (w₁ := h4RealDerivL 0 (u_seq m)) (w₂ := h4RealDerivL 0 u)
      (φ₁ := φ_seq m) (φ₂ := φ)
      (by
        conv_lhs => rw [← hum_fix m]
        filter_upwards [realPlancherelTransform_zero_realLineAuxMap hF (hNm m) (u_seq m)]
          with p hp; rw [hp]; dsimp only [φ_seq]; ring)
      (by
        conv_lhs => rw [← hu_fix]
        filter_upwards [realPlancherelTransform_zero_realLineAuxMap hF hN u]
          with p hp; rw [hp]; dsimp only [φ]; ring)
    rw [← map_sub] at h1
    have heps : ε * ‖h4RealDerivL 0 (u_seq m - u)‖ ≤ Real.sqrt (2 * Real.pi) *
        (eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p / realLineSymbol a b p -
          realFourierTransform G p / realLineSymbol a b p) ⊤ volume).toReal * ‖φ‖ := by
      linarith [htail_le m _ (hM0_le (G_seq m))]
    exact ((le_div_iff₀' hε).mpr heps).trans_eq (by ring)
  have hD4_bound : ∀ m : ℕ, ‖h4RealDerivL 4 (u_seq m - u)‖ ≤ Real.sqrt (2 * Real.pi) *
      (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform (G_seq m) p /
        realLineSymbol a b p - (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p)
        ⊤ volume).toReal * ‖φ‖ + (1 - ε) * ‖h4RealDerivL 0 (u_seq m - u)‖ := fun m ↦ by
    have h1 := norm_plancherel_multiplier_sub_le ((hM4_le _).trans_lt (hNm m))
      ((hM4_le _).trans_lt hN) (w₁ := h4RealDerivL 4 (u_seq m)) (w₂ := h4RealDerivL 4 u)
      (φ₁ := φ_seq m) (φ₂ := φ)
      (by
        conv_lhs => rw [← hum_fix m]
        filter_upwards [realPlancherelTransform_four_realLineAuxMap hF (hNm m) (u_seq m)]
          with p hp; rw [hp]; dsimp only [φ_seq]; ring)
      (by
        conv_lhs => rw [← hu_fix]
        filter_upwards [realPlancherelTransform_four_realLineAuxMap hF hN u]
          with p hp; rw [hp]; dsimp only [φ]; ring)
    rw [← map_sub] at h1
    linarith [htail_le m _ (hM4_le (G_seq m))]
  have hdiv0_r : Tendsto (fun m : ℕ ↦ (eLpNorm (fun p : ℝ ↦ realFourierTransform (G_seq m) p /
      realLineSymbol a b p - realFourierTransform G p / realLineSymbol a b p) ⊤ volume).toReal)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiv0
  have hdiv4_r : Tendsto (fun m : ℕ ↦ (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 *
      realFourierTransform (G_seq m) p / realLineSymbol a b p -
      (p : ℂ) ^ 4 * realFourierTransform G p / realLineSymbol a b p) ⊤ volume).toReal)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiv4
  have hL2_tendsto : Tendsto (fun m : ℕ ↦ ‖h4RealDerivL 0 (u_seq m - u)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hL2_bound ?_
    simpa using (hdiv0_r.const_mul (Real.sqrt (2 * Real.pi) / ε)).mul_const ‖φ‖
  have hD4_tendsto : Tendsto (fun m : ℕ ↦ ‖h4RealDerivL 4 (u_seq m - u)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hD4_bound ?_
    simpa using ((hdiv4_r.const_mul (Real.sqrt (2 * Real.pi))).mul_const ‖φ‖).add
      (hL2_tendsto.const_mul (1 - ε))
  have hsq_tendsto : Tendsto (fun m : ℕ ↦
      ‖h4RealDerivL 0 (u_seq m - u)‖ ^ 2 + ‖h4RealDerivL 4 (u_seq m - u)‖ ^ 2)
      atTop (nhds 0) := by
    simpa using (hL2_tendsto.pow 2).add (hD4_tendsto.pow 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  have hgn_tendsto : Tendsto (fun m : ℕ ↦ h4RealGraphNorm (u_seq m - u)) atTop (nhds 0) :=
    hsqrt.congr fun m ↦ (h4RealGraphNorm_def (u_seq m - u)).symm
  exact ⟨u_seq, u, fun m ↦ ⟨hu_seq m, fun w hw ↦ (hex_m m).unique hw (hu_seq m)⟩,
    ⟨hu, hu_uniq⟩, tendsto_h4Real_iff_graphNorm.mpr hgn_tendsto, hgn_tendsto,
    fun m ↦ solvesRealLineEquation_ne_zero (hGm m) hF (hu_seq m),
    solvesRealLineEquation_ne_zero hG hF hu⟩

/-- Existence of solutions in the sense of sequences and $H^4(\mathbb{R})$ convergence in the
noncritical regime $a > 0$, $b \ne 0$: if $G_m \to G$ in $L^1(\mathbb{R})$ and
$2\sqrt{\pi}\,N_{a,b,m}\,l \le 1 - \varepsilon$ with $\varepsilon > 0$, then each approximate
equation admits a unique solution $u_m \in H^4(\mathbb{R})$, the limiting equation admits a unique
solution $u \in H^4(\mathbb{R})$, $u_m \to u$ in $H^4(\mathbb{R})$, and nontriviality holds under
the corresponding Fourier-support conditions. -/
theorem existsUnique_and_tendsto_solvesRealLineEquation_of_pos
    {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hGm : ∀ m : ℕ, Integrable (G_seq m) volume)
    (hG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume)
      atTop (nhds 0))
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {a b ε : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hε : 0 < ε)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε) :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4) (u : Wkp (volume : Measure ℝ) ⊤ 2 4),
      (∀ m : ℕ, SolvesRealLineEquation a b (G_seq m) F (u_seq m) ∧
        ∀ w, SolvesRealLineEquation a b (G_seq m) F w → w = u_seq m) ∧
      (SolvesRealLineEquation a b G F u ∧
        ∀ w, SolvesRealLineEquation a b G F w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4RealGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform (G_seq m))) ≠ 0 → u_seq m ≠ 0) ∧
      (volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform G)) ≠ 0 → u ≠ 0) := by
  have hG : Integrable G volume := integrable_of_tendsto_eLpNorm_one hGm hG_conv
  obtain ⟨hdiv0, hdiv4, -, -, hN, hsmall_G⟩ :=
    tendsto_realLineMultiplier_of_pos hGm hG_conv ha hb hsmall
  exact existsUnique_and_tendsto_of_lt_top hGm hG hF hε
    (fun m ↦ realLineMultiplierNorm_lt_top_of_pos (hGm m) ha hb) hN hsmall hsmall_G hdiv0 hdiv4

/-- Existence of solutions in the sense of sequences and $H^4(\mathbb{R})$ convergence in the
critical regime $a = 0$, $b \ne 0$: if $G_m \to G$ and $x G_m \to x G$ in $L^1(\mathbb{R})$, each
$G_m$ has zero mean, and $2\sqrt{\pi}\,N_{0,b,m}\,l \le 1 - \varepsilon$ with $\varepsilon > 0$,
then each approximate equation admits a unique solution $u_m \in H^4(\mathbb{R})$, the limiting
equation admits a unique solution $u \in H^4(\mathbb{R})$, $u_m \to u$ in $H^4(\mathbb{R})$, and
nontriviality holds under the corresponding Fourier-support conditions. -/
theorem existsUnique_and_tendsto_solvesRealLineEquation_of_zero
    {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hGm : ∀ m : ℕ, Integrable (G_seq m) volume)
    (hG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ G_seq m x - G x) 1 volume)
      atTop (nhds 0))
    (hxGm : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x * G_seq m x) volume)
    (hxG_conv : Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ x * G_seq m x - x * G x) 1 volume)
      atTop (nhds 0))
    (horth : ∀ m : ℕ, HasRealLineZeroMean (G_seq m))
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l) {b ε : ℝ}
    (hb : b ≠ 0) (hε : 0 < ε)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (realLineMultiplierNorm (G_seq m) 0 b).toReal * l ≤ 1 - ε) :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4) (u : Wkp (volume : Measure ℝ) ⊤ 2 4),
      (∀ m : ℕ, SolvesRealLineEquation 0 b (G_seq m) F (u_seq m) ∧
        ∀ w, SolvesRealLineEquation 0 b (G_seq m) F w → w = u_seq m) ∧
      (SolvesRealLineEquation 0 b G F u ∧
        ∀ w, SolvesRealLineEquation 0 b G F w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4RealGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform (G_seq m))) ≠ 0 → u_seq m ≠ 0) ∧
      (volume (Function.support (realPlancherelTransform
          ((memLp_zero_of_caratheodoryLipschitz hF).toLp (fun x ↦ F 0 x))) ∩
        Function.support (realFourierTransform G)) ≠ 0 → u ≠ 0) := by
  have hG : Integrable G volume := integrable_of_tendsto_eLpNorm_one hGm hG_conv
  obtain ⟨-, hdiv0, hdiv4, -, -, hN, hsmall_G⟩ :=
    tendsto_realLineMultiplier_of_zero hGm hG_conv hxGm hxG_conv horth hb hsmall
  exact existsUnique_and_tendsto_of_lt_top hGm hG hF hε
    (fun m ↦ (realLineMultiplierNorm_zero_lt_top_iff (hGm m) (hxGm m) hb).mpr (horth m))
    hN hsmall hsmall_G hdiv0 hdiv4

end Papers.arxiv_2509_11515
