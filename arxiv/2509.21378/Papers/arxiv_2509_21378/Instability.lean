module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_21378.Dispersion
public import Papers.arxiv_2509_21378.ShortWavelength

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Instability Thresholds and Arctic-Regime Counterexamples

Formalizes the second half of Section 3 (`new2.tex:650–683`) of Christian Puntini,
*"Instability of the halocline at the North Pole"* (`arXiv:2509.21378v3`), including the exact
determinant and sharp instability thresholds (both squared steepness $k^2 a^2 e^{-2ms}$ and linear
steepness $k a e^{-ms}$) of the reduced planar matrix $\Pi(q, s)$, explicit exponentially growing
WKB amplitude trajectories, non-vacuity witnesses, and compiling Arctic-regime counterexamples to
`new2.tex:657`, `\eqref{relation3prima}`, and `\eqref{relation3}` (both under `\eqref{dispersionC}`
and under full `SatisfiesDispersion`).

## Main declarations
* `HaloclineWaveParams.trace_planarMatrix`, `HaloclineWaveParams.det_planarMatrix_eq`,
  `HaloclineWaveParams.det_planarMatrix_eq_sub_f_sq`,
  `HaloclineWaveParams.det_planarMatrix_independent_of_q` — trace-zero property and exact
  $q$-independent determinant of $\Pi(q, s)$.
* `HaloclineWaveParams.paperClaimedDet`,
  `HaloclineWaveParams.det_planarMatrix_sub_paperClaimedDet`,
  `HaloclineWaveParams.det_planarMatrix_eq_paperClaimedDet_iff` — exact comparison with the
  printed formula at `new2.tex:657`.
* `HaloclineWaveParams.planarGrowthRate`, `HaloclineWaveParams.planarMatrix_sq`,
  `HaloclineWaveParams.exists_exponential_growth_wkb_solution` — Cayley–Hamilton relation
  $\Pi^2 = (-\det \Pi) I_2$ and explicit exponentially growing 3D WKB amplitude trajectories with
  positive Lyapunov growth rate $\lambda_+ = \sqrt{-\det \Pi} > 0$ (`new2.tex:411–414, 651–662`).
* `sharpThreshold`, `paperThreshold`, `sharpThreshold_lt_paperThreshold_of_supercritical`,
  `paperThreshold_lt_sharpThreshold_of_subcritical`, `sharpLinearThreshold`,
  `paperLinearThreshold`, `paperLinearThreshold_sq`, `sharpLinearThreshold_sq`,
  `paperLinearThreshold_eq_sqrt_paperThreshold`, `sharpLinearThreshold_eq_sqrt_sharpThreshold`,
  `sharpLinearThreshold_lt_paperLinearThreshold_of_supercritical`,
  `paperLinearThreshold_lt_sharpLinearThreshold_of_subcritical`,
  `HaloclineWaveParams.det_planarMatrix_lt_zero_iff_sharpThreshold`,
  `HaloclineWaveParams.det_planarMatrix_pos_iff_lt_sharpThreshold`,
  `HaloclineWaveParams.det_planarMatrix_lt_zero_iff_sharpLinearThreshold`,
  `HaloclineWaveParams.det_planarMatrix_pos_iff_lt_sharpLinearThreshold`,
  `HaloclineWaveParams.instability_of_sharpThreshold`,
  `HaloclineWaveParams.instability_of_supercritical_paperThreshold`,
  `HaloclineWaveParams.instability_of_sharpLinearThreshold`,
  `HaloclineWaveParams.instability_of_supercritical_paperLinearThreshold` — exact squared and
  linear steepness thresholds, end-to-end instability from `SatisfiesDispersion`, and comparison
  with `\eqref{>}`, `\eqref{relation2}`, `\eqref{relation3prima}`, and `\eqref{relation3}`.
* `counterexampleArcticParams`, `counterexampleArcticParams_refutes_paperThreshold`,
  `counterexampleArcticParams_refutes_paperLinearThreshold`, `counterexampleDispersionParams`,
  `counterexampleDispersionParams_refutes_paperThreshold`,
  `counterexampleDispersionParams_refutes_paperLinearThreshold` — concrete non-degenerate
  Arctic-regime parameter witnesses refuting `new2.tex:657`, `\eqref{relation3prima}`, and
  `\eqref{relation3}` under `\eqref{dispersionC}` and under full `SatisfiesDispersion` with ordered
  halocline boundaries $0 < \mathrm{s}_- < 1 < \mathrm{s}_+(r)$.
* `instability_of_sharpThreshold_witness`, `instability_of_supercritical_paperThreshold_witness`,
  `instability_of_sharpLinearThreshold_witness`,
  `instability_of_supercritical_paperLinearThreshold_witness` — joint non-vacuity witnesses for all
  four instability theorems under `SatisfiesDispersion`.

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`), Section 3:
  - `new2.tex:411–414, 650–662`: `trace_planarMatrix`, `det_planarMatrix_eq`,
    `paperClaimedDet`, `det_planarMatrix_sub_paperClaimedDet`, `planarGrowthRate`,
    `planarMatrix_sq`, `exists_exponential_growth_wkb_solution`.
  - `\eqref{>}`, `\eqref{relation2}`, `\eqref{relation3prima}`, `\eqref{relation3}`
    (`new2.tex:663–681`): `sharpThreshold`, `paperThreshold`, `sharpLinearThreshold`,
    `paperLinearThreshold`, `det_planarMatrix_lt_zero_iff_decay_amp`,
    `det_planarMatrix_lt_zero_iff_steepness`, `det_planarMatrix_lt_zero_iff_sharpThreshold`,
    `det_planarMatrix_pos_iff_lt_sharpThreshold`,
    `det_planarMatrix_lt_zero_iff_sharpLinearThreshold`,
    `det_planarMatrix_pos_iff_lt_sharpLinearThreshold`, `instability_of_sharpThreshold`,
    `instability_of_supercritical_paperThreshold`, `instability_of_sharpLinearThreshold`,
    `instability_of_supercritical_paperLinearThreshold`.

## Source notes
* **Dropped cross-term in $\det(\Pi)$ (`new2.tex:657`) and downstream thresholds (`\eqref{>}`,
  `\eqref{relation2}`, `\eqref{relation3prima}`, `\eqref{relation3}`, `new2.tex:663–681`)**:
  Expanding $\det(\Pi) = \Pi_{11}\Pi_{22} - \Pi_{12}\Pi_{21}$ yields
  $\det(\Pi) = \left(\frac{k^2\csf^2 - 2f^2}{2k\csf}\right)^2 -
  \frac{2(k^2\csf^2 - f^2)m^2 a^2 e^{-2ms}}{\Delta}$, whereas `new2.tex:657` omits the
  cross-term $-\frac{(k^2\csf^2 - 2f^2)m^2 a^2 e^{-2ms}}{\Delta}$ and prints
  $-\frac{k^2 m^2 \csf^2 a^2}{\Delta} e^{-2ms}$ instead (`det_planarMatrix_sub_paperClaimedDet`).
  Consequently, the sharp squared-steepness threshold `sharpThreshold` has denominator
  $9f^4\csf_0^4 + 6f^2\csf_0^2\mathfrak{g}^2 + \mathfrak{g}^4$ rather than
  $5f^4\csf_0^4 + 5\mathfrak{g}^4 + 6f^2\csf_0^2\mathfrak{g}^2$ (`\eqref{relation3prima}`), and
  the sharp linear-steepness threshold `sharpLinearThreshold = \sqrt{\mathrm{sharpThreshold}}$
  has the square root of that denominator rather than `\eqref{relation3}` (`paperLinearThreshold`).
  In the supercritical regime $f^2\csf_0^2 > \mathfrak{g}^2$, `sharpThreshold < paperThreshold`
  and `sharpLinearThreshold < paperLinearThreshold`, so `\eqref{relation3prima}` and
  `\eqref{relation3}` remain sufficient; in the subcritical Arctic regime
  $f^2\csf_0^2 < \mathfrak{g}^2$, `paperThreshold < sharpThreshold` and
  `paperLinearThreshold < sharpLinearThreshold`, and both `counterexampleArcticParams` (under
  `\eqref{dispersionC}`) and `counterexampleDispersionParams` (under full `SatisfiesDispersion`)
  satisfy `\eqref{relation3prima}` and `\eqref{relation3}` while having $\det(\Pi) > 0$.
-/

public noncomputable section
namespace Papers.arxiv_2509_21378

open scoped Matrix

/-! ### 1. Exact trace, determinant, and comparison with `new2.tex:657` (Section 3) -/

namespace HaloclineWaveParams

/-- The reduced $2 \times 2$ planar matrix $\Pi(q, s)$ is traceless (`new2.tex:650`). -/
theorem trace_planarMatrix (p : HaloclineWaveParams) (q s : ℝ) :
    (p.planarMatrix q s).trace = 0 := by
  rw [Matrix.trace_fin_two]
  simp only [planarMatrix_apply]
  ring

/-- Exact determinant of $\Pi(q, s)$ when $\Delta(s) \neq 0$, written in terms of $k^4 \csf^2$:
$\det(\Pi) = \left(\frac{k^2\csf^2 - 2f^2}{2k\csf}\right)^2 -
\frac{2k^4\csf^2 a^2 e^{-2ms}}{\Delta}$. -/
theorem det_planarMatrix_eq (p : HaloclineWaveParams) (q s : ℝ) (hΔ : p.jacobianDet s ≠ 0) :
    (p.planarMatrix q s).det =
      ((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) / (2 * p.k * p.c)) ^ 2 -
        2 * p.k ^ 4 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) / p.jacobianDet s := by
  rw [Matrix.det_fin_two]
  simp only [planarMatrix_apply]
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have hsin : Real.sin (p.k * q) ^ 2 = 1 - Real.cos (p.k * q) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p.k * q)]
  have hΔ_eq : p.jacobianDet s = 1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2 := by
    rw [jacobianDet_def, hexp]
  rw [hexp]
  generalize Real.exp (-p.m * s) = E at hΔ hΔ_eq ⊢
  field_simp [hk, hm, hc, hΔ]
  rw [hsin, hΔ_eq]
  ring_nf
  have hm4 : p.m ^ 4 = (p.m ^ 2) ^ 2 := by ring
  rw [hm4, p.hm_sq]
  field_simp [hsub]
  ring

/-- Equivalent form of $\det(\Pi)$ in terms of $(k^2\csf^2 - f^2) m^2$:
$\det(\Pi) = \left(\frac{k^2\csf^2 - 2f^2}{2k\csf}\right)^2 -
\frac{2(k^2\csf^2 - f^2)m^2 a^2 e^{-2ms}}{\Delta}$. -/
theorem det_planarMatrix_eq_sub_f_sq (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    (p.planarMatrix q s).det =
      ((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) / (2 * p.k * p.c)) ^ 2 -
        2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) * p.m ^ 2 * p.a ^ 2 *
          Real.exp (-2 * p.m * s) / p.jacobianDet s := by
  rw [det_planarMatrix_eq p q s hΔ]
  have hrel := p.m_sq_mul_sub_f_sq
  have hnum : 2 * p.k ^ 4 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) =
      2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) * p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
    linear_combination -2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * hrel
  rw [hnum]

/-- The determinant $\det(\Pi(q, s))$ is independent of the horizontal label $q$. -/
theorem det_planarMatrix_independent_of_q (p : HaloclineWaveParams) (q₁ q₂ s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    (p.planarMatrix q₁ s).det = (p.planarMatrix q₂ s).det := by
  rw [det_planarMatrix_eq p q₁ s hΔ, det_planarMatrix_eq p q₂ s hΔ]

/-- Expression for $\det(\Pi)$ printed in the source formula (`new2.tex:657`). -/
def paperClaimedDet (p : HaloclineWaveParams) (s : ℝ) : ℝ :=
  -(p.k ^ 2 * p.m ^ 2 * p.c ^ 2 * p.a ^ 2 / p.jacobianDet s) * Real.exp (-2 * p.m * s) +
    ((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) / (2 * p.k * p.c)) ^ 2

lemma paperClaimedDet_def (p : HaloclineWaveParams) (s : ℝ) :
    p.paperClaimedDet s =
      -(p.k ^ 2 * p.m ^ 2 * p.c ^ 2 * p.a ^ 2 / p.jacobianDet s) * Real.exp (-2 * p.m * s) +
        ((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) / (2 * p.k * p.c)) ^ 2 := by rfl

/-- Exact discrepancy between the true determinant $\det(\Pi)$ and `paperClaimedDet`: the printed
formula omits the cross-term $-\frac{(k^2\csf^2 - 2f^2)m^2 a^2 e^{-2ms}}{\Delta}$. -/
theorem det_planarMatrix_sub_paperClaimedDet (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    (p.planarMatrix q s).det - p.paperClaimedDet s =
      -((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) * p.m ^ 2 * p.a ^ 2 *
        Real.exp (-2 * p.m * s)) / p.jacobianDet s := by
  rw [det_planarMatrix_eq_sub_f_sq p q s hΔ, paperClaimedDet_def]
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  field_simp [hk, hc, hΔ]
  ring

/-- The true determinant $\det(\Pi)$ agrees with `paperClaimedDet` if and only if
$k^2\csf^2 = 2f^2$. -/
theorem det_planarMatrix_eq_paperClaimedDet_iff (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    (p.planarMatrix q s).det = p.paperClaimedDet s ↔ p.k ^ 2 * p.c ^ 2 = 2 * p.f ^ 2 := by
  rw [← sub_eq_zero, det_planarMatrix_sub_paperClaimedDet p q s hΔ, div_eq_zero_iff]
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have hexp : Real.exp (-2 * p.m * s) ≠ 0 := Real.exp_ne_zero _
  constructor
  · rintro (hnum | hden)
    · have hfac : (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) *
          (p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | hpos
      · exact sub_eq_zero.mp h0
      · exfalso
        have hnz : p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 ha)) hexp
        exact hnz hpos
    · exact absurd hden hΔ
  · intro heq
    left
    rw [heq]
    ring

/-! ### 2. Cayley–Hamilton identity and exponential WKB amplitude growth (`new2.tex:411–414`) -/

/-- Unstable planar growth rate $\lambda_+ = \sqrt{-\det(\Pi)}$. -/
def planarGrowthRate (p : HaloclineWaveParams) (s : ℝ) : ℝ :=
  Real.sqrt (-(p.planarMatrix 0 s).det)

lemma planarGrowthRate_def (p : HaloclineWaveParams) (s : ℝ) :
    p.planarGrowthRate s = Real.sqrt (-(p.planarMatrix 0 s).det) := by rfl

/-- Positivity and square identity $\lambda_+^2 = -\det(\Pi(q, s))$ when $\det(\Pi(q, s)) < 0$. -/
theorem planarGrowthRate_pos_and_sq (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) (hdet : (p.planarMatrix q s).det < 0) :
    0 < p.planarGrowthRate s ∧ (p.planarGrowthRate s) ^ 2 = -(p.planarMatrix q s).det := by
  have hind : (p.planarMatrix 0 s).det = (p.planarMatrix q s).det :=
    det_planarMatrix_independent_of_q p 0 q s hΔ
  rw [planarGrowthRate_def, hind]
  refine ⟨Real.sqrt_pos.mpr (neg_pos.mpr hdet), Real.sq_sqrt (le_of_lt (neg_pos.mpr hdet))⟩

/-- Cayley–Hamilton identity $\Pi(q, s)^2 = (-\det \Pi(q, s)) I_2$ for the trace-zero $2 \times 2$
planar matrix $\Pi(q, s)$. -/
theorem planarMatrix_sq (p : HaloclineWaveParams) (q s : ℝ) :
    p.planarMatrix q s * p.planarMatrix q s =
      (-(p.planarMatrix q s).det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Matrix.det_fin_two, planarMatrix_apply, smul_eq_mul, Fin.mk.injEq,
      zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    ring

/-- Explicit unstable eigenvector in $\mathbb{R}^2$ associated with $\lambda_+ > 0$. -/
private def unstablePlanarVec (p : HaloclineWaveParams) (q s : ℝ) : Fin 2 → ℝ :=
  if p.planarMatrix q s 0 0 + p.planarGrowthRate s ≠ 0 ∨ p.planarMatrix q s 1 0 ≠ 0 then
    ![p.planarMatrix q s 0 0 + p.planarGrowthRate s, p.planarMatrix q s 1 0]
  else
    ![p.planarMatrix q s 0 1, p.planarMatrix q s 1 1 + p.planarGrowthRate s]

private lemma unstablePlanarVec_ne_zero (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) (hdet : (p.planarMatrix q s).det < 0) :
    p.unstablePlanarVec q s ≠ 0 := by
  obtain ⟨hlam_pos, _⟩ := p.planarGrowthRate_pos_and_sq q s hΔ hdet
  have htr : p.planarMatrix q s 0 0 + p.planarMatrix q s 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using p.trace_planarMatrix q s
  unfold unstablePlanarVec
  split_ifs with h
  · intro hz
    rcases h with h0 | h1
    · exact h0 (congrFun hz 0)
    · exact h1 (congrFun hz 1)
  · push Not at h
    intro hz
    have h11 : p.planarMatrix q s 1 1 + p.planarGrowthRate s = 0 := congrFun hz 1
    linarith [h.1]

private lemma planarMatrix_mulVec_unstablePlanarVec (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) (hdet : (p.planarMatrix q s).det < 0) :
    p.planarMatrix q s *ᵥ p.unstablePlanarVec q s =
      (p.planarGrowthRate s) • p.unstablePlanarVec q s := by
  obtain ⟨_, hlam_sq⟩ := p.planarGrowthRate_pos_and_sq q s hΔ hdet
  have hsq := p.planarMatrix_sq q s
  have h00 : p.planarMatrix q s 0 0 * p.planarMatrix q s 0 0 +
      p.planarMatrix q s 0 1 * p.planarMatrix q s 1 0 = (p.planarGrowthRate s) ^ 2 := by
    have := congrFun (congrFun hsq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hlam_sq] using this
  have h01 : p.planarMatrix q s 0 0 * p.planarMatrix q s 0 1 +
      p.planarMatrix q s 0 1 * p.planarMatrix q s 1 1 = 0 := by
    have := congrFun (congrFun hsq 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : p.planarMatrix q s 1 0 * p.planarMatrix q s 0 0 +
      p.planarMatrix q s 1 1 * p.planarMatrix q s 1 0 = 0 := by
    have := congrFun (congrFun hsq 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : p.planarMatrix q s 1 0 * p.planarMatrix q s 0 1 +
      p.planarMatrix q s 1 1 * p.planarMatrix q s 1 1 = (p.planarGrowthRate s) ^ 2 := by
    have := congrFun (congrFun hsq 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hlam_sq] using this
  unfold unstablePlanarVec
  split_ifs
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination h00
    · linear_combination h10
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination h01
    · linear_combination h11

/-- Existence of a unit-norm initial amplitude $\mathbf{A}_0 \perp \boldsymbol{\xi}_0$ whose
full 3D WKB amplitude trajectory $\dot{\mathbf{A}}(t) = M(q, s, t) \mathbf{A}(t)$ grows
exponentially with exact Lyapunov exponent $\lambda_+ = \sqrt{-\det(\Pi)} > 0$ when
$\det(\Pi(q, s)) < 0$. -/
theorem exists_exponential_growth_wkb_solution (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) (hdet : (p.planarMatrix q s).det < 0) :
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i) ((p.amplitudeMatrix q s t *ᵥ A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate s * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate s)) := by
  obtain ⟨hlam_pos, _⟩ := p.planarGrowthRate_pos_and_sq q s hΔ hdet
  set lam : ℝ := p.planarGrowthRate s
  set v : Fin 2 → ℝ := p.unstablePlanarVec q s
  have hv_ne : v ≠ 0 := p.unstablePlanarVec_ne_zero q s hΔ hdet
  have hv_eig : p.planarMatrix q s *ᵥ v = lam • v :=
    p.planarMatrix_mulVec_unstablePlanarVec q s hΔ hdet
  set w : Fin 3 → ℝ := p.liftPlanarVec v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    ext j
    fin_cases j
    · simpa [w] using congrFun hw0 0
    · simpa [w] using congrFun hw0 2
  have hw_nonneg : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have hw_pos : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne hw_nonneg
      (Ne.symm fun h ↦ hw_ne (dotProduct_self_eq_zero.mp h))
  set nrm : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hw_pos
  have hnrm_ne : nrm ≠ 0 := ne_of_gt hnrm_pos
  set qRed : ℝ → Fin 2 → ℝ := fun t ↦ (Real.exp (lam * t) * nrm⁻¹) • v
  have hlift_scale : ∀ t, p.liftPlanarVec (qRed t) = (Real.exp (lam * t) * nrm⁻¹) • w := by
    intro t
    ext i
    (fin_cases i <;> simp [qRed, w]); ring
  have hqRed_deriv : ∀ t j,
      HasDerivAt (fun t' ↦ qRed t' j) ((p.planarMatrix q s *ᵥ qRed t) j) t := by
    intro t j
    have hexp_d : HasDerivAt (fun t' ↦ Real.exp (lam * t')) (lam * Real.exp (lam * t)) t := by
      have h1 : HasDerivAt (fun t' ↦ lam * t') lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      convert h1.exp using 1
      ring
    have hfn : (fun t' ↦ qRed t' j) = fun t' ↦ Real.exp (lam * t') * (nrm⁻¹ * v j) := by
      ext t'; simp [qRed]; ring
    rw [hfn]
    refine (hexp_d.mul_const (nrm⁻¹ * v j)).congr_deriv ?_
    have hvj : (p.planarMatrix q s *ᵥ v) j = lam * v j := by
      simpa using congrFun hv_eig j
    have hmul_j : (p.planarMatrix q s *ᵥ qRed t) j =
        (Real.exp (lam * t) * nrm⁻¹) * (p.planarMatrix q s *ᵥ v) j := by
      simp [qRed, Matrix.mulVec_smul]
    rw [hmul_j, hvj]
    ring
  have hqRed_diff : ∀ t j, DifferentiableAt ℝ (fun t' ↦ qRed t' j) t :=
    fun t j ↦ (hqRed_deriv t j).differentiableAt
  have hA_ode := (p.planar_ode_iff_amplitude_ode q s hqRed_diff).mp hqRed_deriv
  set A : ℝ → Fin 3 → ℝ := fun t ↦ p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t)
  have hR_dot : ∀ (t : ℝ) (u : Fin 3 → ℝ),
      (p.rodriguesMatrix t *ᵥ u) ⬝ᵥ (p.rodriguesMatrix t *ᵥ u) = u ⬝ᵥ u := by
    intro t u
    have horth := (p.rodriguesMatrix_orth t).1
    calc (p.rodriguesMatrix t *ᵥ u) ⬝ᵥ (p.rodriguesMatrix t *ᵥ u)
        = u ⬝ᵥ ((p.rodriguesMatrix t)ᵀ *ᵥ (p.rodriguesMatrix t *ᵥ u)) := by
            simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      _ = u ⬝ᵥ u := by rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  have hA_dot : ∀ t, A t ⬝ᵥ A t = Real.exp (2 * lam * t) := by
    intro t
    have h1 : A t ⬝ᵥ A t = p.liftPlanarVec (qRed t) ⬝ᵥ p.liftPlanarVec (qRed t) :=
      hR_dot t _
    rw [h1, hlift_scale, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq_nrm : nrm ^ 2 = w ⬝ᵥ w := Real.sq_sqrt (le_of_lt hw_pos)
    have hexp2 : Real.exp (lam * t) * Real.exp (lam * t) = Real.exp (2 * lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (lam * t) * nrm⁻¹) * ((Real.exp (lam * t) * nrm⁻¹) * (w ⬝ᵥ w))
        = (Real.exp (lam * t) * Real.exp (lam * t)) * ((nrm ^ 2)⁻¹ * (w ⬝ᵥ w)) := by ring
      _ = Real.exp (2 * lam * t) * 1 := by
            rw [hexp2, hsq_nrm, inv_mul_cancel₀ (ne_of_gt hw_pos)]
      _ = Real.exp (2 * lam * t) := mul_one _
  refine ⟨A, ?_, ?_, hA_ode, hA_dot, ?_⟩
  · simpa using hA_dot 0
  · intro t
    calc A t ⬝ᵥ p.waveVectorInit
        = p.liftPlanarVec (qRed t) ⬝ᵥ ((p.rodriguesMatrix t)ᵀ *ᵥ p.waveVectorInit) := by
            simp [A, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      _ = p.liftPlanarVec (qRed t) ⬝ᵥ p.waveVectorInit := by
            rw [(p.rodriguesMatrix_mulVec_waveVectorInit t).2]
      _ = 0 := p.orth_waveVectorInit_of_amp_one_eq _ (by simp)
  · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hsqrt : Real.sqrt (A t ⬝ᵥ A t) = Real.exp (lam * t) := by
      have hexp_sq : Real.exp (2 * lam * t) = (Real.exp (lam * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hA_dot t, hexp_sq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    rw [hsqrt, Real.log_exp]
    field_simp [ne_of_gt ht]

end HaloclineWaveParams

/-! ### 3. Sharp thresholds vs. `\eqref{>}`, `\eqref{relation2}`, `\eqref{relation3prima}`,
`\eqref{relation3}` -/

/-- Sharp instability threshold on wave steepness squared $k^2 a^2 e^{-2ms}$ in terms of
$(f, \mathfrak{g}, \csf_0)$. -/
def sharpThreshold (f g_red c₀ : ℝ) : ℝ :=
  (f ^ 2 * c₀ ^ 2 / (g_red ^ 2 + f ^ 2 * c₀ ^ 2)) *
    ((f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 /
      (9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4))

lemma sharpThreshold_def (f g_red c₀ : ℝ) :
    sharpThreshold f g_red c₀ =
      (f ^ 2 * c₀ ^ 2 / (g_red ^ 2 + f ^ 2 * c₀ ^ 2)) *
        ((f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 /
          (9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4)) := by rfl

/-- Squared-steepness instability threshold function printed in `\eqref{relation3prima}`
(`new2.tex:676`). -/
def paperThreshold (f g_red c₀ : ℝ) : ℝ :=
  (f ^ 2 * c₀ ^ 2 / (g_red ^ 2 + f ^ 2 * c₀ ^ 2)) *
    ((f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 /
      (5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2))

lemma paperThreshold_def (f g_red c₀ : ℝ) :
    paperThreshold f g_red c₀ =
      (f ^ 2 * c₀ ^ 2 / (g_red ^ 2 + f ^ 2 * c₀ ^ 2)) *
        ((f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 /
          (5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2)) := by rfl

/-- In the supercritical regime $\mathfrak{g}^2 < f^2 \csf_0^2$, the true threshold
`sharpThreshold` is strictly smaller than `paperThreshold`, so exceeding `paperThreshold` is a
sufficient condition for $\det(\Pi) < 0$. -/
theorem sharpThreshold_lt_paperThreshold_of_supercritical {f g_red c₀ : ℝ}
    (hsuper : g_red ^ 2 < f ^ 2 * c₀ ^ 2) :
    sharpThreshold f g_red c₀ < paperThreshold f g_red c₀ := by
  rw [sharpThreshold_def, paperThreshold_def]
  have hg2 : 0 ≤ g_red ^ 2 := sq_nonneg g_red
  have hfc2 : 0 < f ^ 2 * c₀ ^ 2 := lt_of_le_of_lt hg2 hsuper
  have hden1 : 0 < g_red ^ 2 + f ^ 2 * c₀ ^ 2 := by linarith
  have hnum2 : 0 < (f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsuper)
  have hd_paper : 0 < 5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 := by
    have : 0 < f ^ 4 * c₀ ^ 4 := by
      have : f ^ 4 * c₀ ^ 4 = (f ^ 2 * c₀ ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_pos hfc2
    nlinarith [sq_nonneg (g_red ^ 2)]
  have hd_lt : 5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 <
      9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4 := by
    have hdiff : 0 < (f ^ 2 * c₀ ^ 2 - g_red ^ 2) * (f ^ 2 * c₀ ^ 2 + g_red ^ 2) :=
      mul_pos (sub_pos.mpr hsuper) (by linarith)
    linarith [show (9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4) -
        (5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2) =
      4 * ((f ^ 2 * c₀ ^ 2 - g_red ^ 2) * (f ^ 2 * c₀ ^ 2 + g_red ^ 2)) by ring]
  apply mul_lt_mul_of_pos_left _ (div_pos hfc2 hden1)
  exact div_lt_div_of_pos_left hnum2 hd_paper hd_lt

/-- In the subcritical Arctic regime $0 < f^2 \csf_0^2 < \mathfrak{g}^2$,
`paperThreshold` strictly underestimates `sharpThreshold`. -/
theorem paperThreshold_lt_sharpThreshold_of_subcritical {f g_red c₀ : ℝ}
    (hf : f ≠ 0) (hc₀ : c₀ ≠ 0) (hsub : f ^ 2 * c₀ ^ 2 < g_red ^ 2) :
    paperThreshold f g_red c₀ < sharpThreshold f g_red c₀ := by
  rw [sharpThreshold_def, paperThreshold_def]
  have hfc2 : 0 < f ^ 2 * c₀ ^ 2 := mul_pos (sq_pos_of_ne_zero hf) (sq_pos_of_ne_zero hc₀)
  have hg2 : 0 < g_red ^ 2 := lt_trans hfc2 hsub
  have hden1 : 0 < g_red ^ 2 + f ^ 2 * c₀ ^ 2 := by linarith
  have hnum2 : 0 < (f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hd_sharp : 0 < 9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4 := by
    have : 0 < g_red ^ 4 := by
      have : g_red ^ 4 = (g_red ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_pos hg2
    nlinarith
  have hd_lt : 9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4 <
      5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 := by
    have hdiff : 0 < (g_red ^ 2 - f ^ 2 * c₀ ^ 2) * (g_red ^ 2 + f ^ 2 * c₀ ^ 2) :=
      mul_pos (sub_pos.mpr hsub) (by linarith)
    linarith [show (5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2) -
        (9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4) =
      4 * ((g_red ^ 2 - f ^ 2 * c₀ ^ 2) * (g_red ^ 2 + f ^ 2 * c₀ ^ 2)) by ring]
  apply mul_lt_mul_of_pos_left _ (div_pos hfc2 hden1)
  exact div_lt_div_of_pos_left hnum2 hd_sharp hd_lt

/-- Linear wave-steepness instability threshold $\mathscr{T}(\mathfrak{g}, \csf_0)$ printed in
`\eqref{relation3}` (`new2.tex:680`). -/
def paperLinearThreshold (f g_red c₀ : ℝ) : ℝ :=
  f * |c₀ * (f ^ 2 * c₀ ^ 2 - g_red ^ 2)| /
    Real.sqrt ((g_red ^ 2 + f ^ 2 * c₀ ^ 2) *
      (5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2))

lemma paperLinearThreshold_def (f g_red c₀ : ℝ) :
    paperLinearThreshold f g_red c₀ =
      f * |c₀ * (f ^ 2 * c₀ ^ 2 - g_red ^ 2)| /
        Real.sqrt ((g_red ^ 2 + f ^ 2 * c₀ ^ 2) *
          (5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2)) := by rfl

/-- Sharp linear wave-steepness instability threshold
$\mathscr{T}_{\mathrm{sharp}}(f, \mathfrak{g}, \csf_0) = \sqrt{\mathrm{sharpThreshold}}$. -/
def sharpLinearThreshold (f g_red c₀ : ℝ) : ℝ :=
  f * |c₀ * (f ^ 2 * c₀ ^ 2 - g_red ^ 2)| /
    Real.sqrt ((g_red ^ 2 + f ^ 2 * c₀ ^ 2) *
      (9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4))

lemma sharpLinearThreshold_def (f g_red c₀ : ℝ) :
    sharpLinearThreshold f g_red c₀ =
      f * |c₀ * (f ^ 2 * c₀ ^ 2 - g_red ^ 2)| /
        Real.sqrt ((g_red ^ 2 + f ^ 2 * c₀ ^ 2) *
          (9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4)) := by rfl

lemma paperLinearThreshold_nonneg {f g_red c₀ : ℝ} (hf : 0 ≤ f) :
    0 ≤ paperLinearThreshold f g_red c₀ := by
  rw [paperLinearThreshold_def]; positivity

lemma sharpLinearThreshold_nonneg {f g_red c₀ : ℝ} (hf : 0 ≤ f) :
    0 ≤ sharpLinearThreshold f g_red c₀ := by
  rw [sharpLinearThreshold_def]; positivity

private lemma linearThreshold_sq_aux {f g_red c₀ d : ℝ}
    (hd : (g_red ^ 2 + f ^ 2 * c₀ ^ 2) ^ 2 ≤ d) :
    (f * |c₀ * (f ^ 2 * c₀ ^ 2 - g_red ^ 2)| /
        Real.sqrt ((g_red ^ 2 + f ^ 2 * c₀ ^ 2) * d)) ^ 2 =
      (f ^ 2 * c₀ ^ 2 / (g_red ^ 2 + f ^ 2 * c₀ ^ 2)) *
        ((f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 / d) := by
  set A : ℝ := g_red ^ 2 + f ^ 2 * c₀ ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hd_nn : 0 ≤ d := le_trans (sq_nonneg A) hd
  by_cases hA : A = 0
  · have hg : g_red = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg f, sq_nonneg c₀, sq_nonneg g_red])
    have hfc : f * c₀ = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg g_red, show (f * c₀) ^ 2 = f ^ 2 * c₀ ^ 2 by ring])
    rw [hA]
    rcases mul_eq_zero.mp hfc with hf | hc₀
    · simp [hg, hf]
    · simp [hg, hc₀]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have hd_pos : 0 < d := lt_of_lt_of_le (sq_pos_of_pos hA_pos) hd
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hA_nn hd_nn)]
    field_simp [hA, ne_of_gt hd_pos]

theorem paperLinearThreshold_sq (f g_red c₀ : ℝ) :
    (paperLinearThreshold f g_red c₀) ^ 2 = paperThreshold f g_red c₀ := by
  rw [paperLinearThreshold_def, paperThreshold_def]
  exact linearThreshold_sq_aux (by
    have : 4 * (f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 + 12 * (f * c₀ * g_red) ^ 2 ≥ 0 := by positivity
    nlinarith [sq_nonneg f, sq_nonneg c₀, sq_nonneg g_red,
      show 5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 -
        (g_red ^ 2 + f ^ 2 * c₀ ^ 2) ^ 2 =
        4 * (f ^ 2 * c₀ ^ 2 - g_red ^ 2) ^ 2 + 12 * (f * c₀ * g_red) ^ 2 by ring])

theorem sharpLinearThreshold_sq (f g_red c₀ : ℝ) :
    (sharpLinearThreshold f g_red c₀) ^ 2 = sharpThreshold f g_red c₀ := by
  rw [sharpLinearThreshold_def, sharpThreshold_def]
  exact linearThreshold_sq_aux (by
    have h1 : 0 ≤ 8 * (f ^ 2 * c₀ ^ 2) ^ 2 + 4 * (f * c₀ * g_red) ^ 2 := by positivity
    linarith [show 9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4 -
        (g_red ^ 2 + f ^ 2 * c₀ ^ 2) ^ 2 =
      8 * (f ^ 2 * c₀ ^ 2) ^ 2 + 4 * (f * c₀ * g_red) ^ 2 by ring])

theorem paperLinearThreshold_eq_sqrt_paperThreshold {f g_red c₀ : ℝ} (hf : 0 ≤ f) :
    paperLinearThreshold f g_red c₀ = Real.sqrt (paperThreshold f g_red c₀) := by
  rw [← paperLinearThreshold_sq f g_red c₀, Real.sqrt_sq (paperLinearThreshold_nonneg hf)]

theorem sharpLinearThreshold_eq_sqrt_sharpThreshold {f g_red c₀ : ℝ} (hf : 0 ≤ f) :
    sharpLinearThreshold f g_red c₀ = Real.sqrt (sharpThreshold f g_red c₀) := by
  rw [← sharpLinearThreshold_sq f g_red c₀, Real.sqrt_sq (sharpLinearThreshold_nonneg hf)]

theorem sharpLinearThreshold_lt_paperLinearThreshold_of_supercritical {f g_red c₀ : ℝ}
    (hf : 0 ≤ f) (hsuper : g_red ^ 2 < f ^ 2 * c₀ ^ 2) :
    sharpLinearThreshold f g_red c₀ < paperLinearThreshold f g_red c₀ := by
  rw [sharpLinearThreshold_eq_sqrt_sharpThreshold hf,
    paperLinearThreshold_eq_sqrt_paperThreshold hf]
  exact Real.sqrt_lt_sqrt (by rw [← sharpLinearThreshold_sq]; exact sq_nonneg _)
    (sharpThreshold_lt_paperThreshold_of_supercritical hsuper)

theorem paperLinearThreshold_lt_sharpLinearThreshold_of_subcritical {f g_red c₀ : ℝ}
    (hf : 0 < f) (hc₀ : c₀ ≠ 0) (hsub : f ^ 2 * c₀ ^ 2 < g_red ^ 2) :
    paperLinearThreshold f g_red c₀ < sharpLinearThreshold f g_red c₀ := by
  rw [paperLinearThreshold_eq_sqrt_paperThreshold (le_of_lt hf),
    sharpLinearThreshold_eq_sqrt_sharpThreshold (le_of_lt hf)]
  exact Real.sqrt_lt_sqrt (by rw [← paperLinearThreshold_sq]; exact sq_nonneg _)
    (paperThreshold_lt_sharpThreshold_of_subcritical (ne_of_gt hf) hc₀ hsub)

namespace HaloclineWaveParams

private lemma det_planarMatrix_mul_denom_eq (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    4 * p.k ^ 2 * p.c ^ 2 * p.jacobianDet s * (p.planarMatrix q s).det =
      (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 -
        (8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
          (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2) *
          (p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) := by
  rw [det_planarMatrix_eq_sub_f_sq p q s hΔ]
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have h1 : 4 * p.k ^ 2 * p.c ^ 2 * p.jacobianDet s *
      (((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) / (2 * p.k * p.c)) ^ 2 -
        2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) * p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) /
          p.jacobianDet s) =
      p.jacobianDet s * (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 -
        8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) *
          (p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) := by
    field_simp [hk, hc, hΔ]
    ring
  rw [h1, jacobianDet_def]
  ring

private lemma sharpThreshold_eq_kc (p : HaloclineWaveParams)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    ((p.k ^ 2 * p.c ^ 2 - p.f ^ 2) / (p.k ^ 2 * p.c ^ 2)) *
      ((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 /
        (8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
          (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2)) =
      sharpThreshold p.f p.reducedGravity p.c₀ := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hg_pos : 0 < p.reducedGravity := p.reducedGravity_pos
  have hg : p.reducedGravity ≠ 0 := ne_of_gt hg_pos
  have hsub_pos : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  have hdenL : p.k ^ 2 * p.c ^ 2 *
      (8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
        (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2) ≠ 0 := by positivity
  have hdenR : (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2) *
      (9 * p.f ^ 4 * p.c₀ ^ 4 + 6 * p.f ^ 2 * p.c₀ ^ 2 * p.reducedGravity ^ 2 +
        p.reducedGravity ^ 4) ≠ 0 := by positivity
  rw [sharpThreshold_def, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hdenL hdenR, hdisp]
  field_simp [hk, hg]
  ring

/-- Sharp threshold equivalent to $\det(\Pi(q, s)) < 0$ on $m^2 a^2 e^{-2ms}$ under
$\Delta(s) > 0$. -/
theorem det_planarMatrix_lt_zero_iff_decay_amp (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s) :
    (p.planarMatrix q s).det < 0 ↔
      (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 /
        (8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
          (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2) <
      p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
  have hΔ_pos : 0 < p.jacobianDet s := (isNondegenerate_iff p s).mp hΔ
  have hΔ_ne : p.jacobianDet s ≠ 0 := ne_of_gt hΔ_pos
  have hk2c2 : 0 < p.k ^ 2 * p.c ^ 2 := lt_trans (sq_pos_of_pos p.hf) p.hc_super
  have hsub : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  have hden : 0 < 8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
      (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 := by
    have : 0 < 8 * (p.k ^ 2 * p.c ^ 2) * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) :=
      mul_pos (mul_pos (by norm_num) hk2c2) hsub
    linarith [sq_nonneg (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2)]
  have h4kcΔ : 0 < 4 * p.k ^ 2 * p.c ^ 2 * p.jacobianDet s :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos p.hk)) (sq_pos_of_ne_zero p.hc))
      hΔ_pos
  rw [← mul_lt_mul_iff_of_pos_left h4kcΔ, mul_zero, p.det_planarMatrix_mul_denom_eq q s hΔ_ne,
    sub_lt_zero, div_lt_iff₀ hden, mul_comm (p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s))]

private lemma steepness_mul_ratio_eq (p : HaloclineWaveParams) (s : ℝ) :
    ((p.k ^ 2 * p.c ^ 2 - p.f ^ 2) / (p.k ^ 2 * p.c ^ 2)) *
      (p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) =
      p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  have hcoeff : ((p.k ^ 2 * p.c ^ 2 - p.f ^ 2) / (p.k ^ 2 * p.c ^ 2)) * p.m ^ 2 = p.k ^ 2 := by
    rw [p.hm_sq]; field_simp [hk, hc, hsub]
  linear_combination (p.a ^ 2 * Real.exp (-2 * p.m * s)) * hcoeff

/-- Sharp threshold equivalent to $\det(\Pi(q, s)) < 0$ on wave steepness squared
$k^2 a^2 e^{-2ms}$ under $\Delta(s) > 0$. -/
theorem det_planarMatrix_lt_zero_iff_steepness (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s) :
    (p.planarMatrix q s).det < 0 ↔
      ((p.k ^ 2 * p.c ^ 2 - p.f ^ 2) / (p.k ^ 2 * p.c ^ 2)) *
        ((p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 /
          (8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
            (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2)) <
      p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
  rw [det_planarMatrix_lt_zero_iff_decay_amp p q s hΔ]
  have hsub : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  have hk2c2 : 0 < p.k ^ 2 * p.c ^ 2 := lt_trans (sq_pos_of_pos p.hf) p.hc_super
  have hratio_pos : 0 < (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) / (p.k ^ 2 * p.c ^ 2) :=
    div_pos hsub hk2c2
  rw [← p.steepness_mul_ratio_eq s]
  exact (mul_lt_mul_iff_of_pos_left hratio_pos).symm

/-- Sharp instability equivalence under the dispersion relation
$\csf^2 = \frac{f^2}{k^2}\left(1 + \frac{f^2\csf_0^2}{\mathfrak{g}^2}\right)$:
$\det(\Pi(q, s)) < 0 \iff \mathrm{sharpThreshold}(f, \mathfrak{g}, \csf_0) < k^2 a^2 e^{-2ms}$. -/
theorem det_planarMatrix_lt_zero_iff_sharpThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    (p.planarMatrix q s).det < 0 ↔
      sharpThreshold p.f p.reducedGravity p.c₀ < p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
  rw [det_planarMatrix_lt_zero_iff_steepness p q s hΔ, p.sharpThreshold_eq_kc hdisp]

/-- Sharp stability equivalence under the dispersion relation
$\csf^2 = \frac{f^2}{k^2}\left(1 + \frac{f^2\csf_0^2}{\mathfrak{g}^2}\right)$:
$0 < \det(\Pi(q, s)) \iff k^2 a^2 e^{-2ms} < \mathrm{sharpThreshold}(f, \mathfrak{g}, \csf_0)$. -/
theorem det_planarMatrix_pos_iff_lt_sharpThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    0 < (p.planarMatrix q s).det ↔
      p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) < sharpThreshold p.f p.reducedGravity p.c₀ := by
  have hΔ_pos : 0 < p.jacobianDet s := (isNondegenerate_iff p s).mp hΔ
  have hk2c2 : 0 < p.k ^ 2 * p.c ^ 2 := lt_trans (sq_pos_of_pos p.hf) p.hc_super
  have hsub : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  have hden : 0 < 8 * p.k ^ 2 * p.c ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) +
      (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2) ^ 2 := by
    have : 0 < 8 * (p.k ^ 2 * p.c ^ 2) * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) :=
      mul_pos (mul_pos (by norm_num) hk2c2) hsub
    linarith [sq_nonneg (p.k ^ 2 * p.c ^ 2 - 2 * p.f ^ 2)]
  have h4kcΔ : 0 < 4 * p.k ^ 2 * p.c ^ 2 * p.jacobianDet s := by
    have hc2 : 0 < p.c ^ 2 := sq_pos_of_ne_zero p.hc
    have hk2 : 0 < p.k ^ 2 := sq_pos_of_pos p.hk
    positivity
  have hratio_pos : 0 < (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) / (p.k ^ 2 * p.c ^ 2) :=
    div_pos hsub hk2c2
  rw [← mul_pos_iff_of_pos_left h4kcΔ, p.det_planarMatrix_mul_denom_eq q s (ne_of_gt hΔ_pos),
    sub_pos, mul_comm _ (p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)), ← lt_div_iff₀ hden,
    ← mul_lt_mul_iff_of_pos_left hratio_pos, p.steepness_mul_ratio_eq s,
    p.sharpThreshold_eq_kc hdisp]

/-- End-to-end linear instability theorem: for any three-layer halocline wave satisfying
`SatisfiesDispersion` and non-degeneracy $\Delta(s) > 0$, if the squared wave steepness
$k^2 a^2 e^{-2ms}$ exceeds `sharpThreshold p.f p.reducedGravity p.c₀`, then
$\lambda_+ = \sqrt{-\det(\Pi)} > 0$ and there exists a unit-norm initial WKB disturbance
$\mathbf{A}_0 \perp \boldsymbol{\xi}_0$ whose trajectory under
`wkbTransportRHS (p.velocityGradient q s t) p.f p.waveVectorInit` grows exponentially at exact
Lyapunov rate $\lambda_+$. -/
theorem instability_of_sharpThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s) (hdisp : p.SatisfiesDispersion)
    (hsteep :
      sharpThreshold p.f p.reducedGravity p.c₀ < p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) :
    0 < p.planarGrowthRate s ∧
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i)
        (wkbTransportRHS (p.velocityGradient q s t) p.f p.waveVectorInit (A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate s * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate s)) := by
  have hdisp_sq := (p.dispersion_relation_sq hdisp).2
  have hdet : (p.planarMatrix q s).det < 0 :=
    (p.det_planarMatrix_lt_zero_iff_sharpThreshold q s hΔ hdisp_sq).mpr hsteep
  have hΔ_ne : p.jacobianDet s ≠ 0 := ne_of_gt ((isNondegenerate_iff p s).mp hΔ)
  refine ⟨(p.planarGrowthRate_pos_and_sq q s hΔ_ne hdet).1, ?_⟩
  obtain ⟨A, hA0, hA_orth, hA_ode, hA_dot, hA_lyap⟩ :=
    p.exists_exponential_growth_wkb_solution q s hΔ_ne hdet
  refine ⟨A, hA0, hA_orth, fun t i ↦ ?_, hA_dot, hA_lyap⟩
  rw [← p.basicFlowGrad_eq_velocityGradient q s t, p.wkbTransportRHS_eq_amplitudeMatrix_mulVec]
  exact hA_ode t i

/-- In the supercritical regime $\mathfrak{g}^2 < f^2 \csf_0^2$, exceeding `paperThreshold`
implies `sharpThreshold < k^2 a^2 e^{-2ms}` and yields an exponentially growing WKB disturbance
under `SatisfiesDispersion`. -/
theorem instability_of_supercritical_paperThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s) (hdisp : p.SatisfiesDispersion)
    (hsuper : p.reducedGravity ^ 2 < p.f ^ 2 * p.c₀ ^ 2)
    (hsteep :
      paperThreshold p.f p.reducedGravity p.c₀ < p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) :
    0 < p.planarGrowthRate s ∧
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i)
        (wkbTransportRHS (p.velocityGradient q s t) p.f p.waveVectorInit (A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate s * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate s)) :=
  p.instability_of_sharpThreshold q s hΔ hdisp
    (lt_trans (sharpThreshold_lt_paperThreshold_of_supercritical hsuper) hsteep)

private lemma linear_steepness_sq_eq (p : HaloclineWaveParams) (s : ℝ) :
    (p.k * p.a * Real.exp (-p.m * s)) ^ 2 = p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  rw [hexp]; ring

private lemma sharpLinearThreshold_lt_iff_sq (p : HaloclineWaveParams) (s : ℝ) :
    sharpLinearThreshold p.f p.reducedGravity p.c₀ < p.k * p.a * Real.exp (-p.m * s) ↔
      sharpThreshold p.f p.reducedGravity p.c₀ < p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
  rw [← sq_lt_sq₀ (sharpLinearThreshold_nonneg (le_of_lt p.hf)) (by positivity [p.hk, p.ha]),
    sharpLinearThreshold_sq, p.linear_steepness_sq_eq s]

private lemma lt_sharpLinearThreshold_iff_sq (p : HaloclineWaveParams) (s : ℝ) :
    p.k * p.a * Real.exp (-p.m * s) < sharpLinearThreshold p.f p.reducedGravity p.c₀ ↔
      p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) < sharpThreshold p.f p.reducedGravity p.c₀ := by
  rw [← sq_lt_sq₀ (by positivity [p.hk, p.ha]) (sharpLinearThreshold_nonneg (le_of_lt p.hf)),
    sharpLinearThreshold_sq, p.linear_steepness_sq_eq s]

/-- Sharp linear-steepness instability equivalence under the dispersion relation
$\csf^2 = \frac{f^2}{k^2}\left(1 + \frac{f^2\csf_0^2}{\mathfrak{g}^2}\right)$:
$\det(\Pi(q, s)) < 0 \iff \mathrm{sharpLinearThreshold}(f, \mathfrak{g}, \csf_0) < k a e^{-ms}$. -/
theorem det_planarMatrix_lt_zero_iff_sharpLinearThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    (p.planarMatrix q s).det < 0 ↔
      sharpLinearThreshold p.f p.reducedGravity p.c₀ < p.k * p.a * Real.exp (-p.m * s) := by
  rw [det_planarMatrix_lt_zero_iff_sharpThreshold p q s hΔ hdisp,
    p.sharpLinearThreshold_lt_iff_sq s]

/-- Sharp linear-steepness stability equivalence under the dispersion relation
$\csf^2 = \frac{f^2}{k^2}\left(1 + \frac{f^2\csf_0^2}{\mathfrak{g}^2}\right)$:
$0 < \det(\Pi(q, s)) \iff k a e^{-ms} < \mathrm{sharpLinearThreshold}(f, \mathfrak{g}, \csf_0)$. -/
theorem det_planarMatrix_pos_iff_lt_sharpLinearThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    0 < (p.planarMatrix q s).det ↔
      p.k * p.a * Real.exp (-p.m * s) < sharpLinearThreshold p.f p.reducedGravity p.c₀ := by
  rw [det_planarMatrix_pos_iff_lt_sharpThreshold p q s hΔ hdisp,
    p.lt_sharpLinearThreshold_iff_sq s]

/-- End-to-end linear-steepness instability theorem: under `SatisfiesDispersion` and
$\Delta(s) > 0$, if $k a e^{-ms}$ exceeds `sharpLinearThreshold p.f p.reducedGravity p.c₀`,
then $\lambda_+ > 0$ and there exists an exponentially growing 3D WKB trajectory with Lyapunov rate
$\lambda_+$. -/
theorem instability_of_sharpLinearThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s) (hdisp : p.SatisfiesDispersion)
    (hsteep :
      sharpLinearThreshold p.f p.reducedGravity p.c₀ < p.k * p.a * Real.exp (-p.m * s)) :
    0 < p.planarGrowthRate s ∧
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i)
        (wkbTransportRHS (p.velocityGradient q s t) p.f p.waveVectorInit (A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate s * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate s)) :=
  p.instability_of_sharpThreshold q s hΔ hdisp ((p.sharpLinearThreshold_lt_iff_sq s).mp hsteep)

/-- In the supercritical regime $\mathfrak{g}^2 < f^2 \csf_0^2$, exceeding
`paperLinearThreshold` implies `sharpLinearThreshold < k a e^{-ms}` and yields an exponentially
growing WKB disturbance under `SatisfiesDispersion`. -/
theorem instability_of_supercritical_paperLinearThreshold (p : HaloclineWaveParams) (q s : ℝ)
    (hΔ : p.IsNondegenerate s) (hdisp : p.SatisfiesDispersion)
    (hsuper : p.reducedGravity ^ 2 < p.f ^ 2 * p.c₀ ^ 2)
    (hsteep :
      paperLinearThreshold p.f p.reducedGravity p.c₀ < p.k * p.a * Real.exp (-p.m * s)) :
    0 < p.planarGrowthRate s ∧
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i)
        (wkbTransportRHS (p.velocityGradient q s t) p.f p.waveVectorInit (A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate s * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate s)) :=
  p.instability_of_sharpLinearThreshold q s hΔ hdisp
    (lt_trans (sharpLinearThreshold_lt_paperLinearThreshold_of_supercritical
      (le_of_lt p.hf) hsuper) hsteep)

end HaloclineWaveParams

/-! ### 4. Arctic-regime counterexamples to `new2.tex:657`, `\eqref{relation3prima}`,
and `\eqref{relation3}` -/

private def cxReducedGravity : ℝ :=
  ((1000 + 8 / 100 - 1000) / 1000) * ((1001) / (1000 + 8 / 100)) * 10

private def cxDispRatio : ℝ :=
  ((3 / 20000) * (-1 / 10) / cxReducedGravity) ^ 2

/-- Concrete non-degenerate Arctic-regime parameter configuration ($\rho_0 = 1000$,
$\rho_1 = 1000.08$, $\rho_2 = 1001$, $g = 10$, $f = 3/20000$, $\csf_0 = -1/10$, $k = 3/2000$,
$a = 10$) providing an Arctic-regime counterexample to `\eqref{relation3prima}` and
`\eqref{relation3}` under `\eqref{dispersionC}` at $s = 1$, while having $\det(\Pi(q, 1)) > 0$. -/
def counterexampleArcticParams : HaloclineWaveParams where
  ρ₀ := 1000
  ρ₁ := 1000 + 8 / 100
  ρ₂ := 1001
  g := 10
  f := 3 / 20000
  k := 3 / 2000
  m := (3 / 2000) * Real.sqrt ((1 + cxDispRatio) / cxDispRatio)
  a := 10
  c := -((3 / 20000) / (3 / 2000)) * Real.sqrt (1 + cxDispRatio)
  c₀ := -1 / 10
  d₀ := 100
  hρ₀ := by norm_num
  hρ₀₁ := by norm_num
  hρ₁₂ := by norm_num
  hg := by norm_num
  hf := by norm_num
  hk := by norm_num
  hm := by
    have hr : 0 < (1 + cxDispRatio) / cxDispRatio := by
      unfold cxDispRatio cxReducedGravity; norm_num
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hr)
  ha := by norm_num
  hc := by
    have hr : 0 < 1 + cxDispRatio := by unfold cxDispRatio cxReducedGravity; norm_num
    exact mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hr))
  hc_super := by
    have hr_nonneg : 0 ≤ 1 + cxDispRatio := by unfold cxDispRatio cxReducedGravity; norm_num
    have hsq : Real.sqrt (1 + cxDispRatio) ^ 2 = 1 + cxDispRatio := Real.sq_sqrt hr_nonneg
    have hc_sq :
        (-((3 / 20000 : ℝ) / (3 / 2000)) * Real.sqrt (1 + cxDispRatio)) ^ 2 =
          (1 / 10 : ℝ) ^ 2 * (1 + cxDispRatio) := by
      rw [mul_pow, hsq]; norm_num
    rw [hc_sq]
    unfold cxDispRatio cxReducedGravity
    norm_num
  hm_sq := by
    have hr1 : 0 ≤ 1 + cxDispRatio := by unfold cxDispRatio cxReducedGravity; norm_num
    have hr2 : 0 ≤ (1 + cxDispRatio) / cxDispRatio := by
      unfold cxDispRatio cxReducedGravity; norm_num
    have hsq1 : Real.sqrt (1 + cxDispRatio) ^ 2 = 1 + cxDispRatio := Real.sq_sqrt hr1
    have hsq2 : Real.sqrt ((1 + cxDispRatio) / cxDispRatio) ^ 2 =
        (1 + cxDispRatio) / cxDispRatio := Real.sq_sqrt hr2
    have hL : ((3 / 2000 : ℝ) * Real.sqrt ((1 + cxDispRatio) / cxDispRatio)) ^ 2 =
        (3 / 2000 : ℝ) ^ 2 * ((1 + cxDispRatio) / cxDispRatio) := by
      rw [mul_pow, hsq2]
    have hc_sq :
        (-((3 / 20000 : ℝ) / (3 / 2000)) * Real.sqrt (1 + cxDispRatio)) ^ 2 =
          (1 / 10 : ℝ) ^ 2 * (1 + cxDispRatio) := by
      rw [mul_pow, hsq1]; norm_num
    rw [hL, hc_sq]
    unfold cxDispRatio cxReducedGravity
    norm_num

private lemma paperLinear_lt_of_sq (p : HaloclineWaveParams) (s : ℝ)
    (h : paperThreshold p.f p.reducedGravity p.c₀ <
      p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) :
    paperLinearThreshold p.f p.reducedGravity p.c₀ < p.k * p.a * Real.exp (-p.m * s) := by
  rw [← sq_lt_sq₀ (paperLinearThreshold_nonneg (le_of_lt p.hf)) (by positivity [p.hk, p.ha]),
    paperLinearThreshold_sq, p.linear_steepness_sq_eq s]
  exact h

/-- `counterexampleArcticParams` is non-degenerate at $s = 1$, satisfies `\eqref{dispersionC}`
and the printed squared-steepness inequality `\eqref{relation3prima}`
(`paperThreshold < k^2 a^2 e^{-2m}`), and refutes both `paperClaimedDet` and
`\eqref{relation3prima}`: $\det(\Pi(q, 1)) > 0$ for all $q \in \mathbb{R}$. -/
theorem counterexampleArcticParams_refutes_paperThreshold (q : ℝ) :
    counterexampleArcticParams.IsNondegenerate 1 ∧
    counterexampleArcticParams.c ^ 2 =
      (counterexampleArcticParams.f ^ 2 / counterexampleArcticParams.k ^ 2) *
        (1 + counterexampleArcticParams.f ^ 2 * counterexampleArcticParams.c₀ ^ 2 /
          counterexampleArcticParams.reducedGravity ^ 2) ∧
    paperThreshold counterexampleArcticParams.f counterexampleArcticParams.reducedGravity
        counterexampleArcticParams.c₀ <
      counterexampleArcticParams.k ^ 2 * counterexampleArcticParams.a ^ 2 *
        Real.exp (-2 * counterexampleArcticParams.m * 1) ∧
    (counterexampleArcticParams.planarMatrix q 1).det ≠
      counterexampleArcticParams.paperClaimedDet 1 ∧
    0 < (counterexampleArcticParams.planarMatrix q 1).det := by
  have hg_eq : counterexampleArcticParams.reducedGravity = cxReducedGravity := by
    rw [HaloclineWaveParams.reducedGravity_def]; rfl
  have hr1 : 0 ≤ 1 + cxDispRatio := by unfold cxDispRatio cxReducedGravity; norm_num
  have hr2 : 0 ≤ (1 + cxDispRatio) / cxDispRatio := by
    unfold cxDispRatio cxReducedGravity; norm_num
  have hsq1 : Real.sqrt (1 + cxDispRatio) ^ 2 = 1 + cxDispRatio := Real.sq_sqrt hr1
  have hsq2 : Real.sqrt ((1 + cxDispRatio) / cxDispRatio) ^ 2 =
      (1 + cxDispRatio) / cxDispRatio := Real.sq_sqrt hr2
  have hm_sq_val : counterexampleArcticParams.m ^ 2 =
      (3 / 2000 : ℝ) ^ 2 * ((1 + cxDispRatio) / cxDispRatio) := by
    have hm_def : counterexampleArcticParams.m =
        (3 / 2000) * Real.sqrt ((1 + cxDispRatio) / cxDispRatio) := rfl
    rw [hm_def, mul_pow, hsq2]
  have hm_lt : counterexampleArcticParams.m < 81 / 1000 := by
    have hm_pos : 0 < counterexampleArcticParams.m := counterexampleArcticParams.hm
    have hsq_lt : counterexampleArcticParams.m ^ 2 < (81 / 1000 : ℝ) ^ 2 := by
      rw [hm_sq_val]; unfold cxDispRatio cxReducedGravity; norm_num
    by_contra hle
    push Not at hle
    nlinarith
  have hexp_le : Real.exp (-2 * counterexampleArcticParams.m * 1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [counterexampleArcticParams.hm]
  have hexp_gt : 838 / 1000 < Real.exp (-2 * counterexampleArcticParams.m * 1) := by
    have hne : -2 * counterexampleArcticParams.m * 1 ≠ 0 := by
      linarith [counterexampleArcticParams.hm]
    have h1 := Real.add_one_lt_exp hne
    linarith
  have hnondeg : counterexampleArcticParams.IsNondegenerate 1 := by
    rw [HaloclineWaveParams.isNondegenerate_iff, HaloclineWaveParams.jacobianDet_def, hm_sq_val]
    have ha_val : counterexampleArcticParams.a = 10 := rfl
    rw [ha_val]
    have hexp_pos : 0 < Real.exp (-2 * counterexampleArcticParams.m * 1) := Real.exp_pos _
    have hcoef : (3 / 2000 : ℝ) ^ 2 * ((1 + cxDispRatio) / cxDispRatio) * 10 ^ 2 < 1 := by
      unfold cxDispRatio cxReducedGravity; norm_num
    nlinarith
  have hk_val : counterexampleArcticParams.k = 3 / 2000 := rfl
  have ha_val : counterexampleArcticParams.a = 10 := rfl
  have hf_val : counterexampleArcticParams.f = 3 / 20000 := rfl
  have hc₀_val : counterexampleArcticParams.c₀ = -1 / 10 := rfl
  have hdisp : counterexampleArcticParams.c ^ 2 =
      (counterexampleArcticParams.f ^ 2 / counterexampleArcticParams.k ^ 2) *
        (1 + counterexampleArcticParams.f ^ 2 * counterexampleArcticParams.c₀ ^ 2 /
          counterexampleArcticParams.reducedGravity ^ 2) := by
    rw [hg_eq]
    have hc_def : counterexampleArcticParams.c =
        -((3 / 20000) / (3 / 2000)) * Real.sqrt (1 + cxDispRatio) := rfl
    rw [hc_def, hf_val, hk_val, hc₀_val, mul_pow, hsq1]
    unfold cxDispRatio cxReducedGravity
    norm_num
  have hpaper_lt : paperThreshold counterexampleArcticParams.f
      counterexampleArcticParams.reducedGravity counterexampleArcticParams.c₀ <
      counterexampleArcticParams.k ^ 2 * counterexampleArcticParams.a ^ 2 *
        Real.exp (-2 * counterexampleArcticParams.m * 1) := by
    rw [paperThreshold_def, hg_eq, hf_val, hc₀_val, hk_val, ha_val]
    have hnum_lt : (3 / 20000 : ℝ) ^ 2 * (-1 / 10) ^ 2 /
        (cxReducedGravity ^ 2 + (3 / 20000) ^ 2 * (-1 / 10) ^ 2) *
        (((3 / 20000) ^ 2 * (-1 / 10) ^ 2 - cxReducedGravity ^ 2) ^ 2 /
          (5 * (3 / 20000) ^ 4 * (-1 / 10) ^ 4 + 5 * cxReducedGravity ^ 4 +
            6 * (3 / 20000) ^ 2 * (-1 / 10) ^ 2 * cxReducedGravity ^ 2)) <
        (3 / 2000 : ℝ) ^ 2 * 10 ^ 2 * (838 / 1000) := by
      unfold cxReducedGravity; norm_num
    linarith
  have hdet_pos : 0 < (counterexampleArcticParams.planarMatrix q 1).det := by
    rw [counterexampleArcticParams.det_planarMatrix_pos_iff_lt_sharpThreshold q 1 hnondeg hdisp,
      sharpThreshold_def, hg_eq, hk_val, ha_val, hf_val, hc₀_val]
    have hsharp_gt : (3 / 2000 : ℝ) ^ 2 * 10 ^ 2 <
        ((3 / 20000) ^ 2 * (-1 / 10) ^ 2 /
          (cxReducedGravity ^ 2 + (3 / 20000) ^ 2 * (-1 / 10) ^ 2)) *
          (((3 / 20000) ^ 2 * (-1 / 10) ^ 2 - cxReducedGravity ^ 2) ^ 2 /
            (9 * (3 / 20000) ^ 4 * (-1 / 10) ^ 4 +
              6 * (3 / 20000) ^ 2 * (-1 / 10) ^ 2 * cxReducedGravity ^ 2 +
              cxReducedGravity ^ 4)) := by
      unfold cxReducedGravity; norm_num
    nlinarith
  have hdet_ne_paper : (counterexampleArcticParams.planarMatrix q 1).det ≠
      counterexampleArcticParams.paperClaimedDet 1 := by
    intro heq
    have hΔ_ne : counterexampleArcticParams.jacobianDet 1 ≠ 0 :=
      ne_of_gt ((HaloclineWaveParams.isNondegenerate_iff _ _).mp hnondeg)
    have hkc := (counterexampleArcticParams.det_planarMatrix_eq_paperClaimedDet_iff
      q 1 hΔ_ne).mp heq
    rw [hdisp, hg_eq, hk_val, hf_val, hc₀_val] at hkc
    unfold cxReducedGravity at hkc
    norm_num at hkc
  exact ⟨hnondeg, hdisp, hpaper_lt, hdet_ne_paper, hdet_pos⟩

/-- `counterexampleArcticParams` is non-degenerate at $s = 1$, satisfies `\eqref{dispersionC}`
and the printed linear-steepness inequality `\eqref{relation3}`
(`paperLinearThreshold < k a e^{-m}`), and refutes both `paperClaimedDet` and `\eqref{relation3}`:
$\det(\Pi(q, 1)) > 0$ for all $q \in \mathbb{R}$. -/
theorem counterexampleArcticParams_refutes_paperLinearThreshold (q : ℝ) :
    counterexampleArcticParams.IsNondegenerate 1 ∧
    counterexampleArcticParams.c ^ 2 =
      (counterexampleArcticParams.f ^ 2 / counterexampleArcticParams.k ^ 2) *
        (1 + counterexampleArcticParams.f ^ 2 * counterexampleArcticParams.c₀ ^ 2 /
          counterexampleArcticParams.reducedGravity ^ 2) ∧
    paperLinearThreshold counterexampleArcticParams.f counterexampleArcticParams.reducedGravity
        counterexampleArcticParams.c₀ <
      counterexampleArcticParams.k * counterexampleArcticParams.a *
        Real.exp (-counterexampleArcticParams.m * 1) ∧
    (counterexampleArcticParams.planarMatrix q 1).det ≠
      counterexampleArcticParams.paperClaimedDet 1 ∧
    0 < (counterexampleArcticParams.planarMatrix q 1).det := by
  obtain ⟨hnd, hdisp, hpaper_sq, hne, hpos⟩ :=
    counterexampleArcticParams_refutes_paperThreshold q
  exact ⟨hnd, hdisp, paperLinear_lt_of_sq counterexampleArcticParams 1 hpaper_sq, hne, hpos⟩

section DispersionCounterexample
open HaloclineWaveParams

/-- Concrete Arctic-regime `HaloclineWaveParams` constructed via `mkDispersionParams`
($\rho_0 = 1000$, $\rho_1 = 1000.08$, $\rho_2 = 1000.08003$, $g = 10$, $f = 3/20000$,
$a = 10$, $\csf_0 = -1/10$, $d_0 = 100$), satisfying the full nonlinear boundary-condition
dispersion system `SatisfiesDispersion`. -/
def counterexampleDispersionParams : HaloclineWaveParams :=
  mkDispersionParams 1000 (1000 + 8 / 100) (1000 + 8 / 100 + 3 / 100000)
    10 (3 / 20000) 10 (-1 / 10) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma counterexampleDispersionParams_def :
    counterexampleDispersionParams =
      mkDispersionParams 1000 (1000 + 8 / 100) (1000 + 8 / 100 + 3 / 100000)
        10 (3 / 20000) 10 (-1 / 10) 100
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- `counterexampleDispersionParams` satisfies all standing model and boundary-condition
assumptions (`SatisfiesDispersion`, $\csf < 0$, $\csf_0 < 0$, non-degeneracy at $s = 1$, and
physically ordered halocline boundaries $0 < \mathrm{s}_- < 1 < \mathrm{s}_+(r)$ across
$|r| \le 15000$), satisfies `\eqref{relation3prima}` (`paperThreshold < k^2 a^2 e^{-2m}`), and
yet has $\det(\Pi(q, 1)) > 0$ and $\det(\Pi(q, 1)) \neq \mathrm{paperClaimedDet}(1)$ for all
$q \in \mathbb{R}$. -/
theorem counterexampleDispersionParams_refutes_paperThreshold (q : ℝ) :
    counterexampleDispersionParams.SatisfiesDispersion ∧
    counterexampleDispersionParams.IsNondegenerate 1 ∧
    (counterexampleDispersionParams.c < 0 ∧ counterexampleDispersionParams.c₀ < 0) ∧
    (∃ P₀ P₁ P₂ : ℝ, ∀ r : ℝ, |r| ≤ 15000 →
      0 < counterexampleDispersionParams.lowerSurface P₁ P₂ ∧
      counterexampleDispersionParams.lowerSurface P₁ P₂ < 1 ∧
      1 < counterexampleDispersionParams.upperSurface P₀ P₁ r) ∧
    paperThreshold counterexampleDispersionParams.f
        counterexampleDispersionParams.reducedGravity
        counterexampleDispersionParams.c₀ <
      counterexampleDispersionParams.k ^ 2 * counterexampleDispersionParams.a ^ 2 *
        Real.exp (-2 * counterexampleDispersionParams.m * 1) ∧
    (counterexampleDispersionParams.planarMatrix q 1).det ≠
      counterexampleDispersionParams.paperClaimedDet 1 ∧
    0 < (counterexampleDispersionParams.planarMatrix q 1).det := by
  let p := counterexampleDispersionParams
  have hsat : p.SatisfiesDispersion := by
    dsimp only [p]
    rw [counterexampleDispersionParams_def]
    exact satisfiesDispersion_mkDispersionParams _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hdisp₂⟩ := (satisfiesDispersion_iff p).mp hsat
  have hdisp_sq := (p.dispersion_relation_sq hsat).2
  have hc_neg : p.c < 0 := by
    dsimp only [p]
    rw [counterexampleDispersionParams_def]
    exact mkDispersionParams_c_neg _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hp_r0 : p.ρ₀ = 1000 := by dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_r1 : p.ρ₁ = 1000 + 8 / 100 := by
    dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_r2 : p.ρ₂ = 1000 + 8 / 100 + 3 / 100000 := by
    dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_g : p.g = 10 := by dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_f : p.f = 3 / 20000 := by dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_a : p.a = 10 := by dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_c0 : p.c₀ = -1 / 10 := by
    dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_d0 : p.d₀ = 100 := by dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_gr : p.reducedGravity =
      ((1000 + 8 / 100 - 1000) / 1000) *
        ((1000 + 8 / 100 + 3 / 100000) / (1000 + 8 / 100)) * 10 := by
    dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_c : p.c =
      ((1000 + 8 / 100 + 3 / 100000) - (1000 + 8 / 100)) * 10 *
        (((1000 + 8 / 100 - 1000) / 1000) *
          ((1000 + 8 / 100 + 3 / 100000) / (1000 + 8 / 100)) * 10) /
        ((1000 + 8 / 100) * (3 / 20000) ^ 2 * (-1 / 10)) := by
    dsimp only [p]; rw [counterexampleDispersionParams_def]; simp
  have hp_ksq : p.k ^ 2 =
      ((3 / 20000) ^ 2 / p.c ^ 2) *
        (1 + (3 / 20000) ^ 2 * (-1 / 10) ^ 2 / p.reducedGravity ^ 2) := by
    dsimp only [p]
    rw [counterexampleDispersionParams_def, mkDispersionParams_k_sq]
  have hp_m : p.m = p.reducedGravity * p.k ^ 2 * p.c / ((3 / 20000) ^ 2 * (-1 / 10)) := by
    dsimp only [p]
    rw [counterexampleDispersionParams_def, mkDispersionParams_m]
  have hc0_neg : p.c₀ < 0 := by rw [hp_c0]; norm_num
  have hma_lt : p.m ^ 2 * p.a ^ 2 < 1 := by
    rw [hp_a, hp_m, hp_ksq, hp_c, hp_gr]; norm_num
  have hnondeg0 : p.IsNondegenerate 0 := by
    rw [isNondegenerate_iff, jacobianDet_def]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_pos]
    exact hma_lt
  have hexp_le : Real.exp (-2 * p.m * 1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [p.hm]
  have hnondeg1 : p.IsNondegenerate 1 := by
    rw [isNondegenerate_iff, jacobianDet_def]
    have hexp_pos : 0 < Real.exp (-2 * p.m * 1) := Real.exp_pos _
    nlinarith
  have hexp_gt : 1 - 2 * p.m < Real.exp (-2 * p.m * 1) := by
    have hne : -2 * p.m * 1 ≠ 0 := by linarith [p.hm]
    have h1 := Real.add_one_lt_exp hne
    linarith
  have hord : ∃ P₀ P₁ P₂ : ℝ, ∀ r : ℝ, |r| ≤ 15000 →
      0 < p.lowerSurface P₁ P₂ ∧ p.lowerSurface P₁ P₂ < 1 ∧ 1 < p.upperSurface P₀ P₁ r := by
    refine ⟨-300, 0, -1000080 - 288 / 10000, fun r hr ↦ ?_⟩
    set P₀ : ℝ := -300
    set P₁ : ℝ := 0
    set P₂ : ℝ := -1000080 - 288 / 10000
    have hcrit : p.criticalDepth < 0 :=
      (p.isNondegenerate_iff_criticalDepth_lt 0).mp hnondeg0
    have hmono_cc : StrictMonoOn p.lowerSurfaceFunc (Set.Icc p.criticalDepth 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s _ ↦ (p.hasDerivAt_lowerSurfaceFunc hdisp₂ s).continuousAt.continuousWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_nd : p.IsNondegenerate s := (p.isNondegenerate_iff_criticalDepth_lt s).mpr hs.1
      have hΔ_s : 0 < p.jacobianDet s := (isNondegenerate_iff p s).mp hs_nd
      rw [(p.hasDerivAt_lowerSurfaceFunc hdisp₂ s).deriv]
      have hcsq : 0 < p.c ^ 2 := sq_pos_of_ne_zero p.hc
      have hρ₁ : 0 < p.ρ₁ := p.hρ₁
      have hk : 0 < p.k := p.hk
      have hm : 0 < p.m := p.hm
      exact mul_pos (by positivity) hΔ_s
    have hcrit_lt_zero : p.lowerSurfaceFunc p.criticalDepth < p.lowerSurfaceFunc 0 :=
      hmono_cc ⟨le_rfl, le_of_lt hcrit⟩ ⟨le_of_lt hcrit, le_rfl⟩ hcrit
    have hq_amp : (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) =
        (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) := by
      have hq := p.quad_amp_identity
      linear_combination ((1 / 2) * p.ρ₁) * hq
    have hzero_lt_P : p.lowerSurfaceFunc 0 < P₂ - P₁ := by
      rw [lowerSurfaceFunc_def, hq_amp]
      simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
      rw [hp_r1, hp_r2, hp_g, hp_d0, hp_a, hp_ksq, hp_c, hp_gr]
      dsimp only [P₁, P₂]
      norm_num
    have hP : p.lowerSurfaceFunc p.criticalDepth < P₂ - P₁ := lt_trans hcrit_lt_zero hzero_lt_P
    obtain ⟨hs_lo_nd, hs_lo_eq⟩ := p.lowerSurface_spec hdisp₂ hP
    have h0_lt_lo : 0 < p.lowerSurface P₁ P₂ :=
      ((p.lowerSurfaceFunc_strictMonoOn hdisp₂).lt_iff_lt hnondeg0 hs_lo_nd).mp
        (hs_lo_eq ▸ hzero_lt_P)
    have hP_lt_one : P₂ - P₁ < p.lowerSurfaceFunc 1 := by
      rw [lowerSurfaceFunc_def, hq_amp]
      have hmul_lt : (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) * (1 - 2 * p.m) <
          (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) * Real.exp (-2 * p.m * 1) := by
        have hcoeff_pos : 0 < (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) := by
          have hρ₁ : 0 < p.ρ₁ := p.hρ₁
          have hcsq : 0 < p.c ^ 2 := sq_pos_of_ne_zero p.hc
          have hk : 0 < p.k := p.hk
          have ha : 0 < p.a := p.ha
          positivity
        exact mul_lt_mul_of_pos_left hexp_gt hcoeff_pos
      have hrat : P₂ - P₁ < (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) * (1 - 2 * p.m) +
          (p.ρ₂ - p.ρ₁) * p.g * 1 - p.ρ₂ * p.g * p.d₀ := by
        rw [hp_r1, hp_r2, hp_g, hp_d0, hp_a, hp_m, hp_ksq, hp_c, hp_gr]
        dsimp only [P₁, P₂]
        norm_num
      linarith
    have hlo_lt_1 : p.lowerSurface P₁ P₂ < 1 :=
      ((p.lowerSurfaceFunc_strictMonoOn hdisp₂).lt_iff_lt hs_lo_nd hnondeg1).mp
        (hs_lo_eq ▸ hP_lt_one)
    have hup_gt_1 : 1 < p.upperSurface P₀ P₁ r := by
      have hspec := p.upperSurface_spec P₀ P₁ r
      have hP01_lt : P₀ - P₁ < p.upperSurfaceFunc r 1 := by
        rw [upperSurfaceFunc_def]
        have hterm : 0 ≤ ((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 *
            Real.exp (-2 * p.m * 1) := by
          have hρ : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
          have hcsq : 0 ≤ p.c ^ 2 := sq_nonneg p.c
          positivity [p.hk, p.ha]
        have hr_le : -15000 ≤ r := (abs_le.mp hr).1
        have hlin : -300 < -(p.ρ₁ - p.ρ₀) * p.g * 1 - p.ρ₀ * p.f * p.c₀ * r := by
          rw [hp_r0, hp_r1, hp_g, hp_f, hp_c0]
          linarith
        dsimp only [P₀, P₁]
        linarith
      have hlt_func : p.upperSurfaceFunc r (p.upperSurface P₀ P₁ r) < p.upperSurfaceFunc r 1 := by
        linarith
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at hlt_func
        exact lt_irrefl _ hlt_func
      · exact absurd (p.upperSurfaceFunc_strictAnti r hlt') (not_lt_of_gt hlt_func)
    exact ⟨h0_lt_lo, hlo_lt_1, hup_gt_1⟩
  have hpaper_lt : paperThreshold p.f p.reducedGravity p.c₀ <
      p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 1) := by
    have hka_pos : 0 < p.k ^ 2 * p.a ^ 2 := mul_pos (sq_pos_of_pos p.hk) (sq_pos_of_pos p.ha)
    have hmul : p.k ^ 2 * p.a ^ 2 * (1 - 2 * p.m) <
        p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 1) :=
      mul_lt_mul_of_pos_left hexp_gt hka_pos
    have hnum_lt : paperThreshold p.f p.reducedGravity p.c₀ <
        p.k ^ 2 * p.a ^ 2 * (1 - 2 * p.m) := by
      rw [paperThreshold_def, hp_f, hp_c0, hp_a, hp_m, hp_ksq, hp_c, hp_gr]
      norm_num
    linarith
  have hdet_ne_paper : (p.planarMatrix q 1).det ≠ p.paperClaimedDet 1 := by
    intro heq
    have hΔ_ne : p.jacobianDet 1 ≠ 0 := ne_of_gt ((isNondegenerate_iff _ _).mp hnondeg1)
    have hkc := (p.det_planarMatrix_eq_paperClaimedDet_iff q 1 hΔ_ne).mp heq
    have hk : p.k ≠ 0 := ne_of_gt p.hk
    have hkc2 : p.k ^ 2 * p.c ^ 2 =
        p.f ^ 2 * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by
      rw [hdisp_sq]; field_simp [hk]
    rw [hkc] at hkc2
    rw [hp_f, hp_c0, hp_gr] at hkc2
    norm_num at hkc2
  have hdet_pos : 0 < (p.planarMatrix q 1).det := by
    rw [p.det_planarMatrix_pos_iff_lt_sharpThreshold q 1 hnondeg1 hdisp_sq]
    have hka_nonneg : 0 ≤ p.k ^ 2 * p.a ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hle : p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 1) ≤ p.k ^ 2 * p.a ^ 2 :=
      mul_le_of_le_one_right hka_nonneg hexp_le
    have hsharp_gt : p.k ^ 2 * p.a ^ 2 < sharpThreshold p.f p.reducedGravity p.c₀ := by
      rw [sharpThreshold_def, hp_a, hp_f, hp_c0, hp_ksq, hp_c, hp_gr]
      norm_num
    linarith
  exact ⟨hsat, hnondeg1, ⟨hc_neg, hc0_neg⟩, hord, hpaper_lt, hdet_ne_paper, hdet_pos⟩

/-- `counterexampleDispersionParams` satisfies all standing model and boundary-condition
assumptions (`SatisfiesDispersion`, $\csf < 0$, $\csf_0 < 0$, non-degeneracy at $s = 1$, and
physically ordered halocline boundaries $0 < \mathrm{s}_- < 1 < \mathrm{s}_+(r)$ across
$|r| \le 15000$), satisfies `\eqref{relation3}` (`paperLinearThreshold < k a e^{-m}`), and yet
has $\det(\Pi(q, 1)) > 0$ and $\det(\Pi(q, 1)) \neq \mathrm{paperClaimedDet}(1)$ for all
$q \in \mathbb{R}$. -/
theorem counterexampleDispersionParams_refutes_paperLinearThreshold (q : ℝ) :
    counterexampleDispersionParams.SatisfiesDispersion ∧
    counterexampleDispersionParams.IsNondegenerate 1 ∧
    (counterexampleDispersionParams.c < 0 ∧ counterexampleDispersionParams.c₀ < 0) ∧
    (∃ P₀ P₁ P₂ : ℝ, ∀ r : ℝ, |r| ≤ 15000 →
      0 < counterexampleDispersionParams.lowerSurface P₁ P₂ ∧
      counterexampleDispersionParams.lowerSurface P₁ P₂ < 1 ∧
      1 < counterexampleDispersionParams.upperSurface P₀ P₁ r) ∧
    paperLinearThreshold counterexampleDispersionParams.f
        counterexampleDispersionParams.reducedGravity
        counterexampleDispersionParams.c₀ <
      counterexampleDispersionParams.k * counterexampleDispersionParams.a *
        Real.exp (-counterexampleDispersionParams.m * 1) ∧
    (counterexampleDispersionParams.planarMatrix q 1).det ≠
      counterexampleDispersionParams.paperClaimedDet 1 ∧
    0 < (counterexampleDispersionParams.planarMatrix q 1).det := by
  obtain ⟨hsat, hnd, hsigns, hord, hpaper_sq, hne, hpos⟩ :=
    counterexampleDispersionParams_refutes_paperThreshold q
  exact ⟨hsat, hnd, hsigns, hord,
    paperLinear_lt_of_sq counterexampleDispersionParams 1 hpaper_sq, hne, hpos⟩

private lemma sharpWitness_hyps :
    let p := mkDispersionParams 1 2 3 10 1 (496 / 100) (-1) 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    p.IsNondegenerate 0 ∧ p.SatisfiesDispersion ∧
      sharpThreshold p.f p.reducedGravity p.c₀ <
        p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 0) := by
  dsimp only
  set p := mkDispersionParams 1 2 3 10 1 (496 / 100) (-1) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsat : p.SatisfiesDispersion := satisfiesDispersion_mkDispersionParams _ _ _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hp_f : p.f = 1 := by simp [p]
  have hp_a : p.a = 496 / 100 := by simp [p]
  have hp_c0 : p.c₀ = -1 := by simp [p]
  have hp_gr : p.reducedGravity = ((2 - 1) / 1) * (3 / 2) * 10 := by simp [p]
  have hp_c : p.c = (3 - 2) * 10 * (((2 - 1) / 1) * (3 / 2) * 10) / (2 * 1 ^ 2 * (-1)) := by
    simp [p]
  have hp_ksq : p.k ^ 2 = (1 ^ 2 / p.c ^ 2) * (1 + 1 ^ 2 * (-1) ^ 2 / p.reducedGravity ^ 2) := by
    dsimp only [p]; rw [mkDispersionParams_k_sq]
  have hp_m : p.m = p.reducedGravity * p.k ^ 2 * p.c / (1 ^ 2 * (-1)) := by
    dsimp only [p]; rw [mkDispersionParams_m]
  have hnondeg : p.IsNondegenerate 0 := by
    rw [isNondegenerate_iff, jacobianDet_def]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_pos]
    rw [hp_a, hp_m, hp_ksq, hp_c, hp_gr]; norm_num
  have hsteep :
      sharpThreshold p.f p.reducedGravity p.c₀ < p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 0) := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [sharpThreshold_def, hp_f, hp_c0, hp_a, hp_ksq, hp_c, hp_gr]; norm_num
  exact ⟨hnondeg, hsat, hsteep⟩

/-- In-repo joint non-vacuity witness for `HaloclineWaveParams.instability_of_sharpThreshold`
under `SatisfiesDispersion` (`mkDispersionParams 1 2 3 10 1 (496 / 100) (-1) 100` at
$q = 0, s = 0$). -/
theorem instability_of_sharpThreshold_witness :
    let p := mkDispersionParams 1 2 3 10 1 (496 / 100) (-1) 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    0 < p.planarGrowthRate 0 ∧
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i)
        (wkbTransportRHS (p.velocityGradient 0 0 t) p.f p.waveVectorInit (A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate 0 * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate 0)) := by
  dsimp only
  obtain ⟨hnondeg, hsat, hsteep⟩ := sharpWitness_hyps
  exact instability_of_sharpThreshold _ 0 0 hnondeg hsat hsteep

/-- In-repo joint non-vacuity witness for
`HaloclineWaveParams.instability_of_sharpLinearThreshold` under `SatisfiesDispersion`
(`mkDispersionParams 1 2 3 10 1 (496 / 100) (-1) 100` at $q = 0, s = 0$). -/
theorem instability_of_sharpLinearThreshold_witness :
    (fun p : HaloclineWaveParams ↦
      0 < p.planarGrowthRate 0 ∧
      ∃ A : ℝ → Fin 3 → ℝ,
        A 0 ⬝ᵥ A 0 = 1 ∧
        (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
        (∀ t i, HasDerivAt (fun t' ↦ A t' i)
          (wkbTransportRHS (p.velocityGradient 0 0 t) p.f p.waveVectorInit (A t) i) t) ∧
        (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate 0 * t)) ∧
        Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
          Filter.atTop (nhds (p.planarGrowthRate 0)))
      (mkDispersionParams 1 2 3 10 1 (496 / 100) (-1) 100
        zero_lt_one one_lt_two (Nat.cast_lt.mpr (Nat.lt_succ_self 2))
        (Nat.cast_pos.mpr (Nat.zero_lt_succ 9)) zero_lt_one
        (div_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ 495))
          (Nat.cast_pos.mpr (Nat.zero_lt_succ 99)))
        (neg_lt_zero.mpr zero_lt_one)) := by
  dsimp only
  obtain ⟨hnondeg, hsat, hsteep⟩ := sharpWitness_hyps
  exact instability_of_sharpLinearThreshold _ 0 0 hnondeg hsat
    ((HaloclineWaveParams.sharpLinearThreshold_lt_iff_sq _ 0).mpr hsteep)

private lemma supercriticalWitness_hyps :
    let p := mkDispersionParams 1 2 3 (2 / 3) 2 (1 / 100) (-1) 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    p.IsNondegenerate 0 ∧ p.SatisfiesDispersion ∧
      p.reducedGravity ^ 2 < p.f ^ 2 * p.c₀ ^ 2 ∧
      paperThreshold p.f p.reducedGravity p.c₀ <
        p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 0) := by
  dsimp only
  set p := mkDispersionParams 1 2 3 (2 / 3) 2 (1 / 100) (-1) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsat : p.SatisfiesDispersion := satisfiesDispersion_mkDispersionParams _ _ _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hp_f : p.f = 2 := by simp [p]
  have hp_a : p.a = 1 / 100 := by simp [p]
  have hp_c0 : p.c₀ = -1 := by simp [p]
  have hp_gr : p.reducedGravity = ((2 - 1) / 1) * (3 / 2) * (2 / 3) := by simp [p]
  have hp_c : p.c =
      (3 - 2) * (2 / 3) * (((2 - 1) / 1) * (3 / 2) * (2 / 3)) / (2 * 2 ^ 2 * (-1)) := by
    simp [p]
  have hp_ksq : p.k ^ 2 = (2 ^ 2 / p.c ^ 2) * (1 + 2 ^ 2 * (-1) ^ 2 / p.reducedGravity ^ 2) := by
    dsimp only [p]; rw [mkDispersionParams_k_sq]
  have hp_m : p.m = p.reducedGravity * p.k ^ 2 * p.c / (2 ^ 2 * (-1)) := by
    dsimp only [p]; rw [mkDispersionParams_m]
  have hnondeg : p.IsNondegenerate 0 := by
    rw [isNondegenerate_iff, jacobianDet_def]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_pos]
    rw [hp_a, hp_m, hp_ksq, hp_c, hp_gr]; norm_num
  have hsuper : p.reducedGravity ^ 2 < p.f ^ 2 * p.c₀ ^ 2 := by
    rw [hp_gr, hp_f, hp_c0]; norm_num
  have hsteep :
      paperThreshold p.f p.reducedGravity p.c₀ < p.k ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * 0) := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [paperThreshold_def, hp_f, hp_c0, hp_a, hp_ksq, hp_c, hp_gr]; norm_num
  exact ⟨hnondeg, hsat, hsuper, hsteep⟩

/-- In-repo joint non-vacuity witness for
`HaloclineWaveParams.instability_of_supercritical_paperThreshold` under `SatisfiesDispersion`
(`mkDispersionParams 1 2 3 (2 / 3) 2 (1 / 100) (-1) 100` at $q = 0, s = 0$). -/
theorem instability_of_supercritical_paperThreshold_witness :
    let p := mkDispersionParams 1 2 3 (2 / 3) 2 (1 / 100) (-1) 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    0 < p.planarGrowthRate 0 ∧
    ∃ A : ℝ → Fin 3 → ℝ,
      A 0 ⬝ᵥ A 0 = 1 ∧
      (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
      (∀ t i, HasDerivAt (fun t' ↦ A t' i)
        (wkbTransportRHS (p.velocityGradient 0 0 t) p.f p.waveVectorInit (A t) i) t) ∧
      (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate 0 * t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
        Filter.atTop (nhds (p.planarGrowthRate 0)) := by
  dsimp only
  obtain ⟨hnondeg, hsat, hsuper, hsteep⟩ := supercriticalWitness_hyps
  exact instability_of_supercritical_paperThreshold _ 0 0 hnondeg hsat hsuper hsteep

/-- In-repo joint non-vacuity witness for
`HaloclineWaveParams.instability_of_supercritical_paperLinearThreshold` under
`SatisfiesDispersion` (`mkDispersionParams 1 2 3 (2 / 3) 2 (1 / 100) (-1) 100` at
$q = 0, s = 0$). -/
theorem instability_of_supercritical_paperLinearThreshold_witness :
    (fun p : HaloclineWaveParams ↦
      0 < p.planarGrowthRate 0 ∧
      ∃ A : ℝ → Fin 3 → ℝ,
        A 0 ⬝ᵥ A 0 = 1 ∧
        (∀ t, A t ⬝ᵥ p.waveVectorInit = 0) ∧
        (∀ t i, HasDerivAt (fun t' ↦ A t' i)
          (wkbTransportRHS (p.velocityGradient 0 0 t) p.f p.waveVectorInit (A t) i) t) ∧
        (∀ t, A t ⬝ᵥ A t = Real.exp (2 * p.planarGrowthRate 0 * t)) ∧
        Filter.Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (Real.sqrt (A t ⬝ᵥ A t)))
          Filter.atTop (nhds (p.planarGrowthRate 0)))
      (mkDispersionParams 1 2 3 (2 / 3) 2 (1 / 100) (-1) 100
        zero_lt_one one_lt_two (Nat.cast_lt.mpr (Nat.lt_succ_self 2))
        (div_pos zero_lt_two (Nat.cast_pos.mpr (Nat.zero_lt_succ 2))) zero_lt_two
        (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_succ 99)))
        (neg_lt_zero.mpr zero_lt_one)) := by
  dsimp only
  obtain ⟨hnondeg, hsat, hsuper, hsteep⟩ := supercriticalWitness_hyps
  exact instability_of_supercritical_paperLinearThreshold _ 0 0 hnondeg hsat hsuper
    (paperLinear_lt_of_sq _ 0 hsteep)

end DispersionCounterexample
end Papers.arxiv_2509_21378
