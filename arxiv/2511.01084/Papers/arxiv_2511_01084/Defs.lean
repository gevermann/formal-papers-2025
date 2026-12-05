module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Core Definitions and Algebraic Identities for `arXiv:2511.01084`

This module defines the optimal constants `S_const`, `a_const`, `b_const`, `A_const`, `B_const`,
`R_const`, the angular profile `h_fn`, the subharmonic/plurisubharmonic kernels `Phi`, `Psi`,
`G_kernel`, the generalized angle condition `SatisfiesAngleCond`, and harmonic Hardy space
membership `MemHarmonicHardySpace` for the generalized M. Riesz conjugate function theorem of
Gjokaj–Kalaj–Vujadinovic (`arXiv:2511.01084`).

All definitions are placed in `namespace Papers.arxiv_2511_01084` with non-`@[expose]` public
API lemmas (`_def`, `_iff`).
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set Metric

public section

/-- Auxiliary square-root constant $S = \sqrt{1 + c^2 + 2 c \cos(2\pi/p)}$ from eq. (1.15). -/
noncomputable def S_const (p c : ℝ) : ℝ :=
  Real.sqrt (1 + c ^ 2 + 2 * c * Real.cos (2 * Real.pi / p))

/-- Defining equation for `S_const`. -/
lemma S_const_def (p c : ℝ) :
    S_const p c = Real.sqrt (1 + c ^ 2 + 2 * c * Real.cos (2 * Real.pi / p)) := by rfl

/-- Optimal constant $a_{p,c}$ from Theorem 1.1, eq. (1.10). -/
noncomputable def a_const (p c : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
    ((1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ ^ 2) ^ (1 / 2 : ℝ)

/-- Defining equation for `a_const`. -/
lemma a_const_def (p c : ℝ) :
    a_const p c = (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ ^ 2) ^ (1 / 2 : ℝ) := by rfl

/-- Auxiliary constant $b_{p,c}$ from Lemma 1.3, eq. (1.14). -/
noncomputable def b_const (p c : ℝ) : ℝ :=
  (1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ *
    (S_const p c * (Real.cos (Real.pi / p))⁻¹) ^ (p / 2 - 1)

/-- Defining equation for `b_const`. -/
lemma b_const_def (p c : ℝ) :
    b_const p c = (1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ *
      (S_const p c * (Real.cos (Real.pi / p))⁻¹) ^ (p / 2 - 1) := by rfl

/-- Normalized constant $A = a_{p,c}^p$ from Theorem 1.4. -/
noncomputable def A_const (p c : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(p / 2)) *
    ((1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ ^ 2) ^ (p / 2)

/-- Defining equation for `A_const`. -/
lemma A_const_def (p c : ℝ) :
    A_const p c = (2 : ℝ) ^ (-(p / 2)) *
      ((1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ ^ 2) ^ (p / 2) := by rfl

/-- Normalized constant $B = 2^{-p/2} b_{p,c}$ from Theorem 1.4. -/
noncomputable def B_const (p c : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(p / 2)) * b_const p c

/-- Defining equation for `B_const`. -/
lemma B_const_def (p c : ℝ) : B_const p c = (2 : ℝ) ^ (-(p / 2)) * b_const p c := by rfl

/-- Extremal radius ratio $R = \frac{2c \cos(\pi/p)}{-1 + c + S}$ from Lemma 1.3 / Theorem 1.4. -/
noncomputable def R_const (p c : ℝ) : ℝ :=
  2 * c * Real.cos (Real.pi / p) / (-1 + c + S_const p c)

/-- Defining equation for `R_const`. -/
lemma R_const_def (p c : ℝ) :
    R_const p c = 2 * c * Real.cos (Real.pi / p) / (-1 + c + S_const p c) := by rfl

/-- Angular profile $h_p(t)$ on $[0, \pi]$ from Lemma 1.3 (`KVGJ.tex:331,339-344`). -/
noncomputable def h_base (p t : ℝ) : ℝ :=
  if p ≤ 4 then
    -Real.cos (p / 2 * (Real.pi - t))
  else if t ≤ 2 * Real.pi / p ∨ Real.pi - 2 * Real.pi / p ≤ t then
    -Real.cos ((1 / 4 : ℝ) * p * (Real.pi - |Real.pi - 2 * t|))
  else
    max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - t))| |Real.cos (p * t / 2)|

/-- Defining equation for `h_base`. -/
lemma h_base_def (p t : ℝ) :
    h_base p t =
      if p ≤ 4 then
        -Real.cos (p / 2 * (Real.pi - t))
      else if t ≤ 2 * Real.pi / p ∨ Real.pi - 2 * Real.pi / p ≤ t then
        -Real.cos ((1 / 4 : ℝ) * p * (Real.pi - |Real.pi - 2 * t|))
      else
        max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - t))| |Real.cos (p * t / 2)| := by rfl

/-- Even, $2\pi$-symmetric angular profile $h_p(t)$ on $[-2\pi, 2\pi]$ (repaired from
`KVGJ.tex:335` to `h(2π - |t|)` for `π < |t| ≤ 2π`, matching `KVGJ.tex:353,482`). -/
noncomputable def h_fn (p t : ℝ) : ℝ :=
  if |t| ≤ Real.pi then h_base p |t| else h_base p (2 * Real.pi - |t|)

/-- Defining equation for `h_fn`. -/
lemma h_fn_def (p t : ℝ) :
    h_fn p t = if |t| ≤ Real.pi then h_base p |t| else h_base p (2 * Real.pi - |t|) := by rfl

/-- Literal `KVGJ.tex:335` extension $h_p(|t| - \pi)$ for $2 \le p \le 4$ and $\pi < |t| \le 2\pi$,
retained solely to state the counterexample in `Errata.lean`. -/
noncomputable def h_fn_literal (p t : ℝ) : ℝ :=
  if |t| ≤ Real.pi then
    -Real.cos (p / 2 * (Real.pi - |t|))
  else
    -Real.cos (p / 2 * (Real.pi - (|t| - Real.pi)))

/-- Defining equation for `h_fn_literal`. -/
lemma h_fn_literal_def (p t : ℝ) :
    h_fn_literal p t =
      if |t| ≤ Real.pi then
        -Real.cos (p / 2 * (Real.pi - |t|))
      else
        -Real.cos (p / 2 * (Real.pi - (|t| - Real.pi))) := by rfl

/-- Subharmonic kernel $\Phi_p(z) = -|z|^{p/2}\cos(\frac{p}{2}(\pi - |\arg z|))$ from Lemma 1.5
(`KVGJ.tex:388`). -/
noncomputable def Phi (p : ℝ) (z : ℂ) : ℝ :=
  -(‖z‖ ^ (p / 2)) * Real.cos (p / 2 * (Real.pi - |Complex.arg z|))

/-- Defining equation for `Phi`. -/
lemma Phi_def (p : ℝ) (z : ℂ) :
    Phi p z = -(‖z‖ ^ (p / 2)) * Real.cos (p / 2 * (Real.pi - |Complex.arg z|)) := by rfl

/-- Subharmonic kernel $\Psi_p(z) = |z|^{p/2} h_p(\arg z)$ from Lemma 1.6 (`KVGJ.tex:395`). -/
noncomputable def Psi (p : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ (p / 2) * h_fn p (Complex.arg z)

/-- Defining equation for `Psi`. -/
lemma Psi_def (p : ℝ) (z : ℂ) : Psi p z = ‖z‖ ^ (p / 2) * h_fn p (Complex.arg z) := by rfl

/-- Plurisubharmonic kernel $\mathcal{G}_p(z, w) = \Psi_p(zw)$ on $\mathbb{C}^2$ (coinciding
with $\Phi_p(zw)$ for $2 \le p \le 4$). -/
noncomputable def G_kernel (p : ℝ) (z w : ℂ) : ℝ :=
  Psi p (z * w)

/-- Defining equation for `G_kernel`. -/
lemma G_kernel_def (p : ℝ) (z w : ℂ) : G_kernel p z w = Psi p (z * w) := by rfl

/-- Generalized argument condition from Remark 1.2 (`KVGJ.tex:302-312`) for $w = g(0) h(0)$. -/
def SatisfiesAngleCond (p : ℝ) (w : ℂ) : Prop :=
  w = 0 ∨
    (2 ≤ p ∧ p ≤ 4 ∧
      max 0 (Real.pi * (p - 3) / p) ≤ |Complex.arg w| ∧
      |Complex.arg w| ≤ Real.pi * (p - 1) / p) ∨
    (4 ≤ p ∧ Real.pi / p ≤ |Complex.arg w| ∧ |Complex.arg w| ≤ Real.pi - Real.pi / p)

/-- Equivalence characterization of `SatisfiesAngleCond`. -/
lemma satisfiesAngleCond_iff (p : ℝ) (w : ℂ) :
    SatisfiesAngleCond p w ↔
      w = 0 ∨
        (2 ≤ p ∧ p ≤ 4 ∧
          max 0 (Real.pi * (p - 3) / p) ≤ |Complex.arg w| ∧
          |Complex.arg w| ≤ Real.pi * (p - 1) / p) ∨
        (4 ≤ p ∧ Real.pi / p ≤ |Complex.arg w| ∧
          |Complex.arg w| ≤ Real.pi - Real.pi / p) := by rfl

/-- Harmonic Hardy space membership $f = g + \bar{h} \in \mathbf{h}^p$ on the open unit disk
`Metric.ball (0 : ℂ) 1` (`KVGJ.tex:216-223`), expressed using the canonical
`Complex.DiskHardySpace.SatisfiesHardyBound`. -/
def MemHarmonicHardySpace (p : ℝ) (g h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
    DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
    Complex.DiskHardySpace.SatisfiesHardyBound p (fun z ↦ g z + star (h z))

/-- Equivalence characterization of `MemHarmonicHardySpace`. -/
lemma memHarmonicHardySpace_iff (p : ℝ) (g h : ℂ → ℂ) :
    MemHarmonicHardySpace p g h ↔
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
        DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
        Complex.DiskHardySpace.SatisfiesHardyBound p (fun z ↦ g z + star (h z)) := by rfl

/-! ### Private helper for `cos (π / p) > 0` and `sin (π / p) > 0` -/

private lemma pi_div_lt_pi_div_two {p : ℝ} (hp : 2 < p) : Real.pi / p < Real.pi / 2 := by
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith [Real.pi_pos]

private lemma cos_pi_div_pos {p : ℝ} (hp : 2 < p) : 0 < Real.cos (Real.pi / p) := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < p)],
    pi_div_lt_pi_div_two hp⟩

private lemma sin_pi_div_pos {p : ℝ} (hp : 2 ≤ p) : 0 < Real.sin (Real.pi / p) := by
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-! ### Basic properties of `h_base`, `h_fn`, `Phi`, and `Psi` -/

/-- `h_base` for `p ≤ 4` simplifies to `-cos(p/2 * (π - t))`. -/
lemma h_base_of_le_four {p : ℝ} (hp : p ≤ 4) (t : ℝ) :
    h_base p t = -Real.cos (p / 2 * (Real.pi - t)) := by
  rw [h_base_def, ite_eq_left_iff]
  intro h; exact absurd hp h

/-- `h_base` for `p > 4` on `[0, 2π/p]`. -/
lemma h_base_of_gt_four_left {p t : ℝ} (hp : 4 < p) (ht : t ≤ 2 * Real.pi / p) :
    h_base p t = -Real.cos (p * t / 2) := by
  rw [h_base_def]
  simp only [not_le.mpr hp, ↓reduceIte, Or.inl ht]
  have hle : 2 * t ≤ Real.pi := by
    have h1 : 2 * t ≤ 2 * (2 * Real.pi / p) := by linarith
    have h2 : 2 * (2 * Real.pi / p) = 4 * Real.pi / p := by ring
    have h3 : 4 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    linarith
  rw [abs_of_nonneg (by linarith)]
  congr 2; ring

/-- `h_base` for `p > 4` on `[π - 2π/p, π]`. -/
lemma h_base_of_gt_four_right {p t : ℝ} (hp : 4 < p)
    (ht : Real.pi - 2 * Real.pi / p ≤ t) :
    h_base p t = -Real.cos (p / 2 * (Real.pi - t)) := by
  rw [h_base_def]
  simp only [not_le.mpr hp, ↓reduceIte, Or.inr ht]
  have hge : Real.pi ≤ 2 * t := by
    have h1 : 4 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    have h2 : 2 * (2 * Real.pi / p) = 4 * Real.pi / p := by ring
    linarith
  rw [abs_of_nonpos (by linarith)]
  congr 2; ring

/-- `h_base` for `p > 4` on `(2π/p, π - 2π/p)`. -/
lemma h_base_of_gt_four_mid {p t : ℝ} (hp : 4 < p)
    (ht1 : 2 * Real.pi / p < t) (ht2 : t < Real.pi - 2 * Real.pi / p) :
    h_base p t = max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - t))| |Real.cos (p * t / 2)| := by
  rw [h_base_def]
  have hnot : ¬ (t ≤ 2 * Real.pi / p ∨ Real.pi - 2 * Real.pi / p ≤ t) := by
    rintro (h | h) <;> linarith
  simp only [not_le.mpr hp, hnot, ↓reduceIte]

/-- `h_base` is symmetric around `π / 2` for `p > 4` on `[0, π]`. -/
lemma h_base_pi_sub {p t : ℝ} (hp : 4 < p) :
    h_base p (Real.pi - t) = h_base p t := by
  rw [h_base_def, h_base_def]
  simp only [not_le.mpr hp, ↓reduceIte]
  have hcond :
      (Real.pi - t ≤ 2 * Real.pi / p ∨ Real.pi - 2 * Real.pi / p ≤ Real.pi - t) ↔
        (t ≤ 2 * Real.pi / p ∨ Real.pi - 2 * Real.pi / p ≤ t) := by
    constructor <;> rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  by_cases h : t ≤ 2 * Real.pi / p ∨ Real.pi - 2 * Real.pi / p ≤ t
  · simp only [hcond.mpr h, h, ↓reduceIte]
    have habs : |Real.pi - 2 * (Real.pi - t)| = |Real.pi - 2 * t| := by
      have : Real.pi - 2 * (Real.pi - t) = -(Real.pi - 2 * t) := by ring
      rw [this, abs_neg]
    rw [habs]
  · simp only [mt hcond.mp h, h, ↓reduceIte]
    have h1 : (1 / 2 : ℝ) * p * (Real.pi - (Real.pi - t)) = p * t / 2 := by ring
    have h2 : p * (Real.pi - t) / 2 = (1 / 2 : ℝ) * p * (Real.pi - t) := by ring
    rw [h1, h2, max_comm]

/-- `h_fn` is even: `h_fn p (-t) = h_fn p t`. -/
@[simp]
lemma h_fn_neg (p t : ℝ) : h_fn p (-t) = h_fn p t := by
  simp only [h_fn_def, abs_neg]

/-- `h_fn` on `[0, π]` equals `h_base`. -/
lemma h_fn_of_mem_Icc {p t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    h_fn p t = h_base p t := by
  rw [h_fn_def, abs_of_nonneg ht0]
  simp only [htpi, ↓reduceIte]

/-- `h_fn` on `[-π, π]` equals `h_base p |t|`. -/
lemma h_fn_of_abs_le_pi {p t : ℝ} (ht : |t| ≤ Real.pi) :
    h_fn p t = h_base p |t| := by
  rw [h_fn_def]
  simp only [ht, ↓reduceIte]

/-- `h_fn` satisfies `h_fn p (2 * π - t) = h_fn p t` for `t ∈ [0, 2 * π]`. -/
lemma h_fn_two_pi_sub {p t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    h_fn p (2 * Real.pi - t) = h_fn p t := by
  rw [h_fn_def, h_fn_def, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
  by_cases h : t ≤ Real.pi
  · rcases eq_or_lt_of_le h with rfl | hlt
    · have hsub : 2 * Real.pi - Real.pi = Real.pi := by ring
      simp only [hsub, le_refl, ↓reduceIte]
    · have hnot : ¬ (2 * Real.pi - t ≤ Real.pi) := by linarith
      simp only [hnot, h, ↓reduceIte]
      congr 1; ring
  · have hge : 2 * Real.pi - t ≤ Real.pi := by linarith
    simp only [hge, h, ↓reduceIte]

/-- `h_base` is bounded in `[-1, 1]`. -/
lemma abs_h_base_le_one (p t : ℝ) : |h_base p t| ≤ 1 := by
  rw [h_base_def]
  split_ifs
  · rw [abs_neg]; exact Real.abs_cos_le_one _
  · rw [abs_neg]; exact Real.abs_cos_le_one _
  · rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    exact max_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)

/-- `h_fn p t ∈ [-1, 1]` for all `p, t`. -/
lemma abs_h_fn_le_one (p t : ℝ) : |h_fn p t| ≤ 1 := by
  rw [h_fn_def]
  split_ifs <;> exact abs_h_base_le_one _ _

/-- `h_fn p (π - π / p) = 0` for all `p ≥ 2`. -/
lemma h_fn_pi_sub_pi_div (p : ℝ) (hp : 2 ≤ p) :
    h_fn p (Real.pi - Real.pi / p) = 0 := by
  have hp0 : 0 < p := by linarith
  have h0 : 0 ≤ Real.pi - Real.pi / p := by
    have : Real.pi / p ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
    linarith
  have hpi : Real.pi - Real.pi / p ≤ Real.pi := by
    have : 0 ≤ Real.pi / p := div_nonneg Real.pi_pos.le hp0.le
    linarith
  rw [h_fn_of_mem_Icc h0 hpi]
  have hmul : p / 2 * (Real.pi - (Real.pi - Real.pi / p)) = Real.pi / 2 := by
    field_simp; ring
  by_cases h4 : p ≤ 4
  · rw [h_base_of_le_four h4, hmul, Real.cos_pi_div_two, neg_zero]
  · have h4lt : 4 < p := lt_of_not_ge h4
    have hge : Real.pi - 2 * Real.pi / p ≤ Real.pi - Real.pi / p := by
      have : Real.pi / p ≤ 2 * Real.pi / p := by
        apply div_le_div_of_nonneg_right _ hp0.le
        linarith [Real.pi_pos]
      linarith
    rw [h_base_of_gt_four_right h4lt hge, hmul, Real.cos_pi_div_two, neg_zero]

/-- For `p ≤ 4`, `Psi p z = Phi p z`. -/
lemma Psi_eq_Phi_of_le_four {p : ℝ} (hp : p ≤ 4) (z : ℂ) : Psi p z = Phi p z := by
  rw [Psi_def, Phi_def, h_fn_of_abs_le_pi (Complex.abs_arg_le_pi z), h_base_of_le_four hp]
  ring

/-- `Psi p 0 = 0` for `p > 0`. -/
@[simp]
lemma Psi_zero {p : ℝ} (hp : 0 < p) : Psi p 0 = 0 := by
  rw [Psi_def, norm_zero, Real.zero_rpow (by positivity), zero_mul]

/-- `Phi p 0 = 0` for `p > 0`. -/
@[simp]
lemma Phi_zero {p : ℝ} (hp : 0 < p) : Phi p 0 = 0 := by
  rw [Phi_def, norm_zero, Real.zero_rpow (by positivity), neg_zero, zero_mul]

/-- `G_kernel p 0 w = 0` for `p > 0`. -/
@[simp]
lemma G_kernel_zero_left {p : ℝ} (hp : 0 < p) (w : ℂ) : G_kernel p 0 w = 0 := by
  rw [G_kernel_def, zero_mul, Psi_zero hp]

/-- `G_kernel p z 0 = 0` for `p > 0`. -/
@[simp]
lemma G_kernel_zero_right {p : ℝ} (hp : 0 < p) (z : ℂ) : G_kernel p z 0 = 0 := by
  rw [G_kernel_def, mul_zero, Psi_zero hp]

/-- `h_fn p (arg z + arg w) = h_fn p (arg (z * w))` for nonzero `z, w : ℂ`. -/
lemma h_fn_arg_add_arg {p : ℝ} {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    h_fn p (Complex.arg z + Complex.arg w) = h_fn p (Complex.arg (z * w)) := by
  have h1 : Complex.arg z ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have h2 : Complex.arg w ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc w
  set s : ℝ := Complex.arg z + Complex.arg w
  have hexp :
      z * w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
        (Complex.cos (s : ℂ) + Complex.sin (s : ℂ) * Complex.I) := by
    have hz' := Complex.norm_mul_exp_arg_mul_I z
    have hw' := Complex.norm_mul_exp_arg_mul_I w
    calc
      z * w = (‖z‖ * Complex.exp (Complex.arg z * Complex.I)) *
          (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) := by rw [hz', hw']
      _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
          (Complex.exp (Complex.arg z * Complex.I) *
            Complex.exp (Complex.arg w * Complex.I)) := by push_cast; ring
      _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1
            simp only [s, Complex.ofReal_add]; ring
      _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
          (Complex.cos (s : ℂ) + Complex.sin (s : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I]
  have hnorm : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  by_cases hs1 : s ≤ -Real.pi
  · have hmem : s + 2 * Real.pi ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [h1.1, h2.1, Real.pi_pos], by linarith⟩
    have harg : Complex.arg (z * w) = s + 2 * Real.pi := by
      rw [hexp]
      have hcs :
          Complex.cos (s : ℂ) + Complex.sin (s : ℂ) * Complex.I =
            Complex.cos ((s + 2 * Real.pi : ℝ) : ℂ) +
              Complex.sin ((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast
        rw [Complex.cos_add_two_pi, Complex.sin_add_two_pi]
      rw [hcs]
      exact Complex.arg_mul_cos_add_sin_mul_I hnorm hmem
    rw [harg]
    have hs_nonpos : s ≤ 0 := by linarith [Real.pi_pos]
    have hsub : s + 2 * Real.pi = 2 * Real.pi - |s| := by
      rw [abs_of_nonpos hs_nonpos]; ring
    have hnonneg : 0 ≤ s + 2 * Real.pi := by linarith [h1.1, h2.1]
    rw [h_fn_of_mem_Icc hnonneg hmem.2, hsub, h_fn_def]
    by_cases hle : |s| ≤ Real.pi
    · have heq : |s| = Real.pi := by rw [abs_of_nonpos hs_nonpos] at hle ⊢; linarith
      simp only [hle, ↓reduceIte]
      rw [heq]
      congr 1; ring
    · simp only [hle, ↓reduceIte]
  · by_cases hs2 : Real.pi < s
    · have hmem : s - 2 * Real.pi ∈ Ioc (-Real.pi) Real.pi :=
        ⟨by linarith, by linarith [h1.2, h2.2, Real.pi_pos]⟩
      have harg : Complex.arg (z * w) = s - 2 * Real.pi := by
        rw [hexp]
        have hcs :
            Complex.cos (s : ℂ) + Complex.sin (s : ℂ) * Complex.I =
              Complex.cos ((s - 2 * Real.pi : ℝ) : ℂ) +
                Complex.sin ((s - 2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast
          rw [Complex.cos_sub_two_pi, Complex.sin_sub_two_pi]
        rw [hcs]
        exact Complex.arg_mul_cos_add_sin_mul_I hnorm hmem
      rw [harg]
      have hs_pos : 0 ≤ s := by linarith [Real.pi_pos]
      have hnot : ¬ (|s| ≤ Real.pi) := by rw [abs_of_nonneg hs_pos]; linarith
      have habs : |s - 2 * Real.pi| = 2 * Real.pi - |s| := by
        rw [abs_of_nonpos (by linarith [h1.2, h2.2]), abs_of_nonneg hs_pos]; ring
      rw [h_fn_def, h_fn_def]
      simp only [hnot, ↓reduceIte, habs]
      have hle : 2 * Real.pi - |s| ≤ Real.pi := by rw [abs_of_nonneg hs_pos]; linarith
      simp only [hle, ↓reduceIte]
    · have hmem : s ∈ Ioc (-Real.pi) Real.pi := ⟨lt_of_not_ge hs1, not_lt.mp hs2⟩
      have harg : Complex.arg (z * w) = s := by
        rw [hexp]
        exact Complex.arg_mul_cos_add_sin_mul_I hnorm hmem
      rw [harg]

/-- `Re w = 0` implies `SatisfiesAngleCond p w` for `p ≥ 2`. -/
lemma satisfiesAngleCond_of_re_eq_zero {p : ℝ} (hp : 2 ≤ p) {w : ℂ} (hre : w.re = 0) :
    SatisfiesAngleCond p w := by
  rw [satisfiesAngleCond_iff]
  by_cases hw : w = 0
  · exact Or.inl hw
  · right
    have habs : |Complex.arg w| = Real.pi / 2 := by
      have him : w.im ≠ 0 := fun h0 ↦ hw (Complex.ext hre h0)
      rcases lt_or_gt_of_ne him with hneg | hpos
      · have harg := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, hneg⟩
        rw [harg, abs_neg, abs_of_pos (by positivity)]
      · have harg := Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, hpos⟩
        rw [harg, abs_of_pos (by positivity)]
    rw [habs]
    by_cases h4 : p ≤ 4
    · left
      refine ⟨hp, h4, ?_, ?_⟩
      · apply max_le (by positivity)
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [Real.pi_pos]
      · rw [div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith [Real.pi_pos]
    · right
      have h4lt : 4 < p := lt_of_not_ge h4
      refine ⟨h4lt.le, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [Real.pi_pos]
      · have : Real.pi / p ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          nlinarith [Real.pi_pos]
        linarith

/-- Under `SatisfiesAngleCond p w`, we have `0 ≤ Psi p w`. -/
lemma Psi_nonneg_of_satisfiesAngleCond {p : ℝ} (hp : 2 ≤ p) {w : ℂ}
    (hw : SatisfiesAngleCond p w) : 0 ≤ Psi p w := by
  rcases hw with rfl | ⟨_, h4, hlo, hhi⟩ | ⟨h4, hlo, hhi⟩
  · rw [Psi_zero (by linarith)]
  · rw [Psi_def]
    apply mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    rw [h_fn_of_abs_le_pi (Complex.abs_arg_le_pi w), h_base_of_le_four h4, neg_nonneg]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · have : Real.pi / p ≤ Real.pi - |Complex.arg w| := by
        have h1 : Real.pi * (p - 1) / p = Real.pi - Real.pi / p := by field_simp
        linarith
      have h2 : p / 2 * (Real.pi / p) = Real.pi / 2 := by field_simp
      nlinarith
    · have hlo' : Real.pi * (p - 3) / p ≤ |Complex.arg w| := le_trans (le_max_right _ _) hlo
      have h1 : Real.pi * (p - 3) / p = Real.pi - 3 * Real.pi / p := by field_simp
      have h2 : p / 2 * (3 * Real.pi / p) = 3 * Real.pi / 2 := by field_simp
      nlinarith
  · rw [Psi_def]
    apply mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    rw [h_fn_of_abs_le_pi (Complex.abs_arg_le_pi w)]
    rcases eq_or_lt_of_le h4 with rfl | h4lt
    · rw [h_base_of_le_four le_rfl, neg_nonneg]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith
    · by_cases hL : |Complex.arg w| ≤ 2 * Real.pi / p
      · rw [h_base_of_gt_four_left h4lt hL, neg_nonneg]
        apply Real.cos_nonpos_of_pi_div_two_le_of_le
        · have : p * (Real.pi / p) / 2 = Real.pi / 2 := by field_simp
          nlinarith
        · have : p * (2 * Real.pi / p) / 2 = Real.pi := by field_simp
          nlinarith [Real.pi_pos]
      · have hL' : 2 * Real.pi / p < |Complex.arg w| := lt_of_not_ge hL
        by_cases hR : Real.pi - 2 * Real.pi / p ≤ |Complex.arg w|
        · rw [h_base_of_gt_four_right h4lt hR, neg_nonneg]
          apply Real.cos_nonpos_of_pi_div_two_le_of_le
          · have : p / 2 * (Real.pi / p) = Real.pi / 2 := by field_simp
            nlinarith
          · have : p / 2 * (2 * Real.pi / p) = Real.pi := by field_simp
            nlinarith [Real.pi_pos]
        · have hR' : |Complex.arg w| < Real.pi - 2 * Real.pi / p := lt_of_not_ge hR
          rw [h_base_of_gt_four_mid h4lt hL' hR']
          exact le_max_of_le_left (abs_nonneg _)

/-! ### Algebraic identities for `S_const`, `a_const`, `b_const`, `A_const`, `B_const`, `R_const` -/

/-- `1 + c^2 + 2 c cos(2π/p) = (1 - c)^2 + 4 c cos^2(π/p)`, strictly positive for `p > 2, c > 0`. -/
lemma S_const_sq_arg_eq (p c : ℝ) :
    1 + c ^ 2 + 2 * c * Real.cos (2 * Real.pi / p) =
      (1 - c) ^ 2 + 4 * c * Real.cos (Real.pi / p) ^ 2 := by
  have h2 : 2 * Real.pi / p = 2 * (Real.pi / p) := by ring
  rw [h2, Real.cos_two_mul]
  ring

/-- `S_const p c ^ 2 = 1 + c ^ 2 + 2 * c * cos (2π / p)` for `c ≥ 0`. -/
lemma S_const_sq {p c : ℝ} (hc : 0 ≤ c) :
    S_const p c ^ 2 = 1 + c ^ 2 + 2 * c * Real.cos (2 * Real.pi / p) := by
  rw [S_const_def]
  apply Real.sq_sqrt
  rw [S_const_sq_arg_eq]
  positivity

/-- `S_const p c > 0` for `p > 2` and `c > 0`. -/
lemma S_const_pos {p c : ℝ} (hp : 2 < p) (hc : 0 < c) : 0 < S_const p c := by
  rw [S_const_def, Real.sqrt_pos, S_const_sq_arg_eq]
  have hcos := cos_pi_div_pos hp
  positivity

/-- `|1 - c| < S_const p c` for `p > 2` and `c > 0`. -/
lemma abs_one_sub_lt_S_const {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    |1 - c| < S_const p c := by
  have hcos := cos_pi_div_pos hp
  have hsq : |1 - c| ^ 2 < S_const p c ^ 2 := by
    rw [sq_abs, S_const_sq hc.le, S_const_sq_arg_eq]
    nlinarith [sq_pos_of_pos hcos]
  nlinarith [abs_nonneg (1 - c), S_const_pos hp hc]

/-- `-1 + c + S_const p c > 0` for `p > 2` and `c > 0`. -/
lemma neg_one_add_c_add_S_const_pos {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    0 < -1 + c + S_const p c := by
  have h := abs_one_sub_lt_S_const hp hc
  linarith [le_abs_self (1 - c)]

/-- `1 - c + S_const p c > 0` for `p > 2` and `c > 0`. -/
lemma one_sub_c_add_S_const_pos {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    0 < 1 - c + S_const p c := by
  have h := abs_one_sub_lt_S_const hp hc
  linarith [neg_le_abs (1 - c)]

/-- `a_const p c ^ p = A_const p c` for `c > 0`. -/
lemma a_const_rpow_eq_A_const {p c : ℝ} (hc : 0 < c) :
    a_const p c ^ p = A_const p c := by
  have hS : 0 ≤ S_const p c := Real.sqrt_nonneg _
  have hbase : 0 ≤ (1 + c + S_const p c) * (Real.sin (Real.pi / p))⁻¹ ^ 2 := by positivity
  rw [a_const_def, A_const_def]
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hbase _)]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hbase]
  congr 2 <;> ring

/-- `0 < a_const p c` for `p ≥ 2` and `c > 0`. -/
lemma a_const_pos {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) : 0 < a_const p c := by
  have hS : 0 ≤ S_const p c := Real.sqrt_nonneg _
  have hsin := sin_pi_div_pos hp
  rw [a_const_def]
  positivity

/-- `0 < A_const p c` for `p ≥ 2` and `c > 0`. -/
lemma A_const_pos {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) : 0 < A_const p c := by
  rw [← a_const_rpow_eq_A_const hc]
  exact Real.rpow_pos_of_pos (a_const_pos hp hc) p

/-- `0 < b_const p c` for `p > 2` and `c > 0`. -/
lemma b_const_pos {p c : ℝ} (hp : 2 < p) (hc : 0 < c) : 0 < b_const p c := by
  have hS := S_const_pos hp hc
  have hsin := sin_pi_div_pos hp.le
  have hcos := cos_pi_div_pos hp
  rw [b_const_def]
  positivity

/-- `0 < B_const p c` for `p > 2` and `c > 0`. -/
lemma B_const_pos {p c : ℝ} (hp : 2 < p) (hc : 0 < c) : 0 < B_const p c := by
  rw [B_const_def]
  have := b_const_pos hp hc
  positivity

/-- Fundamental bounds `cos (π / p) < R_const p c < (cos (π / p))⁻¹` (`KVGJ.tex:494`). -/
lemma R_const_bounds {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    Real.cos (Real.pi / p) < R_const p c ∧ R_const p c < (Real.cos (Real.pi / p))⁻¹ := by
  set q := Real.pi / p
  have hcos : 0 < Real.cos q := cos_pi_div_pos hp
  have hsin : 0 < Real.sin q := sin_pi_div_pos hp.le
  have hden : 0 < -1 + c + S_const p c := neg_one_add_c_add_S_const_pos hp hc
  have hSsq : S_const p c ^ 2 = (1 - c) ^ 2 + 4 * c * Real.cos q ^ 2 := by
    rw [S_const_sq hc.le, S_const_sq_arg_eq]
  have hcos1 : Real.cos q ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq q, sq_pos_of_pos hsin]
  have hSlt : S_const p c < 1 + c := by
    have h1 : S_const p c ^ 2 < (1 + c) ^ 2 := by rw [hSsq]; nlinarith
    nlinarith [S_const_pos hp hc]
  constructor
  · rw [R_const_def, lt_div_iff₀ hden]
    nlinarith
  · rw [R_const_def, div_lt_iff₀ hden]
    have hmul : 2 * c * Real.cos q ^ 2 < -1 + c + S_const p c := by
      have hsub : 1 - c + 2 * c * Real.cos q ^ 2 < S_const p c := by
        by_cases hneg : 1 - c + 2 * c * Real.cos q ^ 2 ≤ 0
        · exact lt_of_le_of_lt hneg (S_const_pos hp hc)
        · have hpos : 0 < 1 - c + 2 * c * Real.cos q ^ 2 := lt_of_not_ge hneg
          have hdiff :
              S_const p c ^ 2 - (1 - c + 2 * c * Real.cos q ^ 2) ^ 2 =
                4 * c ^ 2 * Real.cos q ^ 2 * (1 - Real.cos q ^ 2) := by
            rw [hSsq]; ring
          have hsq : (1 - c + 2 * c * Real.cos q ^ 2) ^ 2 < S_const p c ^ 2 := by
            have : 0 < 4 * c ^ 2 * Real.cos q ^ 2 * (1 - Real.cos q ^ 2) := by
              have h1m : 0 < 1 - Real.cos q ^ 2 := by linarith
              positivity
            linarith
          nlinarith [S_const_pos hp hc]
      linarith
    have := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hcos)
    have hcancel : 2 * c * Real.cos q ^ 2 * (Real.cos q)⁻¹ = 2 * c * Real.cos q := by
      field_simp
    rw [hcancel] at this
    linarith

/-- `0 < R_const p c` for `p > 2` and `c > 0`. -/
lemma R_const_pos {p c : ℝ} (hp : 2 < p) (hc : 0 < c) : 0 < R_const p c :=
  lt_trans (cos_pi_div_pos hp) (R_const_bounds hp hc).1

/-- Rational expression for `c` in terms of `R = R_const p c` (`KVGJ.tex:490`). -/
lemma c_eq_of_R_const {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    c = R_const p c * (1 - R_const p c * Real.cos (Real.pi / p)) /
      (R_const p c - Real.cos (Real.pi / p)) := by
  have hden : -1 + c + S_const p c ≠ 0 := (neg_one_add_c_add_S_const_pos hp hc).ne'
  have hRcos : R_const p c - Real.cos (Real.pi / p) ≠ 0 :=
    sub_ne_zero.mpr (R_const_bounds hp hc).1.ne'
  have hSsq : S_const p c ^ 2 = (1 - c) ^ 2 + 4 * c * Real.cos (Real.pi / p) ^ 2 := by
    rw [S_const_sq hc.le, S_const_sq_arg_eq]
  have hR : R_const p c * (-1 + c + S_const p c) = 2 * c * Real.cos (Real.pi / p) := by
    rw [R_const_def]; field_simp
  set q := Real.pi / p
  set S := S_const p c
  set R := R_const p c
  rw [eq_div_iff hRcos]
  have hkey : (c * (R - Real.cos q) - R * (1 - R * Real.cos q)) * (-1 + c + S) ^ 2 = 0 := by
    calc
      (c * (R - Real.cos q) - R * (1 - R * Real.cos q)) * (-1 + c + S) ^ 2
        = c * (R * (-1 + c + S)) * (-1 + c + S) - c * Real.cos q * (-1 + c + S) ^ 2
          - (R * (-1 + c + S)) * (-1 + c + S) + (R * (-1 + c + S)) ^ 2 * Real.cos q := by ring
      _ = c * (2 * c * Real.cos q) * (-1 + c + S) - c * Real.cos q * (-1 + c + S) ^ 2
          - (2 * c * Real.cos q) * (-1 + c + S) + (2 * c * Real.cos q) ^ 2 * Real.cos q := by
            rw [hR]
      _ = -c * Real.cos q * (S ^ 2 - ((1 - c) ^ 2 + 4 * c * Real.cos q ^ 2)) := by ring
      _ = 0 := by rw [hSsq]; ring
  have hsqne : (-1 + c + S) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  linarith [(mul_eq_zero.mp hkey).resolve_right hsqne]

/-- Express `1 + c + S_const p c` in terms of `R = R_const p c`. -/
lemma one_add_c_add_S_const_eq_of_R_const {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    1 + c + S_const p c =
      2 * R_const p c * Real.sin (Real.pi / p) ^ 2 /
        (R_const p c - Real.cos (Real.pi / p)) := by
  have hden : -1 + c + S_const p c ≠ 0 := (neg_one_add_c_add_S_const_pos hp hc).ne'
  have hRcos : R_const p c - Real.cos (Real.pi / p) ≠ 0 :=
    sub_ne_zero.mpr (R_const_bounds hp hc).1.ne'
  have hSsq : S_const p c ^ 2 = (1 - c) ^ 2 + 4 * c * Real.cos (Real.pi / p) ^ 2 := by
    rw [S_const_sq hc.le, S_const_sq_arg_eq]
  have hR : R_const p c * (-1 + c + S_const p c) = 2 * c * Real.cos (Real.pi / p) := by
    rw [R_const_def]; field_simp
  set q := Real.pi / p
  set S := S_const p c
  set R := R_const p c
  have hsin2 : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq q]
  rw [eq_div_iff hRcos, hsin2]
  have hkey :
      ((1 + c + S) * (R - Real.cos q) - 2 * R * (1 - Real.cos q ^ 2)) * (-1 + c + S) = 0 := by
    calc
      ((1 + c + S) * (R - Real.cos q) - 2 * R * (1 - Real.cos q ^ 2)) * (-1 + c + S)
        = (1 + c + S) * (R * (-1 + c + S)) - (1 + c + S) * Real.cos q * (-1 + c + S)
          - 2 * (R * (-1 + c + S)) * (1 - Real.cos q ^ 2) := by ring
      _ = (1 + c + S) * (2 * c * Real.cos q) - (1 + c + S) * Real.cos q * (-1 + c + S)
          - 2 * (2 * c * Real.cos q) * (1 - Real.cos q ^ 2) := by rw [hR]
      _ = -Real.cos q * (S ^ 2 - ((1 - c) ^ 2 + 4 * c * Real.cos q ^ 2)) := by ring
      _ = 0 := by rw [hSsq]; ring
  linarith [(mul_eq_zero.mp hkey).resolve_right hden]

/-- Express `S_const p c` in terms of `R = R_const p c`. -/
lemma S_const_eq_of_R_const {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    S_const p c =
      Real.cos (Real.pi / p) * (1 + R_const p c ^ 2 - 2 * R_const p c * Real.cos (Real.pi / p)) /
        (R_const p c - Real.cos (Real.pi / p)) := by
  have hRcos : R_const p c - Real.cos (Real.pi / p) ≠ 0 :=
    sub_ne_zero.mpr (R_const_bounds hp hc).1.ne'
  have hcR := c_eq_of_R_const hp hc
  have h1cS := one_add_c_add_S_const_eq_of_R_const hp hc
  have hsin2 : Real.sin (Real.pi / p) ^ 2 = 1 - Real.cos (Real.pi / p) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / p)]
  rw [eq_div_iff hRcos]
  have h1 : (1 + c + S_const p c) * (R_const p c - Real.cos (Real.pi / p)) =
      2 * R_const p c * (1 - Real.cos (Real.pi / p) ^ 2) := by
    have := (eq_div_iff hRcos).mp h1cS
    rw [hsin2] at this
    linarith
  have h2 : c * (R_const p c - Real.cos (Real.pi / p)) =
      R_const p c * (1 - R_const p c * Real.cos (Real.pi / p)) :=
    (eq_div_iff hRcos).mp hcR
  nlinarith

/-- Express `A_const p c` in terms of `R = R_const p c` (`KVGJ.tex:499`). -/
lemma A_const_eq_of_R_const {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    A_const p c = (R_const p c / (R_const p c - Real.cos (Real.pi / p))) ^ (p / 2) := by
  have hsin : Real.sin (Real.pi / p) ≠ 0 := (sin_pi_div_pos hp.le).ne'
  have hRcos : 0 < R_const p c - Real.cos (Real.pi / p) := sub_pos.mpr (R_const_bounds hp hc).1
  have hRpos : 0 < R_const p c := R_const_pos hp hc
  rw [A_const_def, one_add_c_add_S_const_eq_of_R_const hp hc]
  have hsimp :
      2 * R_const p c * Real.sin (Real.pi / p) ^ 2 / (R_const p c - Real.cos (Real.pi / p)) *
          (Real.sin (Real.pi / p))⁻¹ ^ 2 =
        2 * (R_const p c / (R_const p c - Real.cos (Real.pi / p))) := by
    field_simp
  rw [hsimp, Real.mul_rpow (by positivity) (div_nonneg hRpos.le hRcos.le)]
  rw [← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Express `B_const p c` in terms of `R = R_const p c` (`KVGJ.tex:500`). -/
lemma B_const_eq_of_R_const {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    B_const p c =
      (2 : ℝ) ^ (1 - p / 2) * R_const p c *
        (R_const p c - Real.cos (Real.pi / p)) ^ (-(p / 2)) *
        (1 + R_const p c ^ 2 - 2 * R_const p c * Real.cos (Real.pi / p)) ^ ((p - 2) / 2) *
        Real.sin (Real.pi / p) := by
  have hsin : 0 < Real.sin (Real.pi / p) := sin_pi_div_pos hp.le
  have hcos : 0 < Real.cos (Real.pi / p) := cos_pi_div_pos hp
  have hRcos : 0 < R_const p c - Real.cos (Real.pi / p) := sub_pos.mpr (R_const_bounds hp hc).1
  set q := Real.pi / p
  set R := R_const p c
  have hquad : 0 < 1 + R ^ 2 - 2 * R * Real.cos q := by
    have : 1 + R ^ 2 - 2 * R * Real.cos q = (R - Real.cos q) ^ 2 + Real.sin q ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq q]
    rw [this]; positivity
  rw [B_const_def, b_const_def, one_add_c_add_S_const_eq_of_R_const hp hc,
      S_const_eq_of_R_const hp hc]
  have hSdiv :
      Real.cos q * (1 + R ^ 2 - 2 * R * Real.cos q) / (R - Real.cos q) * (Real.cos q)⁻¹ =
        (1 + R ^ 2 - 2 * R * Real.cos q) / (R - Real.cos q) := by
    field_simp
  rw [hSdiv, Real.div_rpow hquad.le hRcos.le]
  have hexp1 : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [hexp1]
  have h2pow : (2 : ℝ) ^ (-(p / 2)) * 2 = (2 : ℝ) ^ (1 - p / 2) := by
    calc
      (2 : ℝ) ^ (-(p / 2)) * 2 = (2 : ℝ) ^ (-(p / 2)) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (-(p / 2) + 1) := (Real.rpow_add (by positivity) _ _).symm
      _ = (2 : ℝ) ^ (1 - p / 2) := by congr 1; ring
  have hRpow :
      ((R - Real.cos q) ^ ((p - 2) / 2))⁻¹ * (R - Real.cos q)⁻¹ =
        (R - Real.cos q) ^ (-(p / 2)) := by
    rw [← Real.rpow_neg hRcos.le, ← Real.rpow_neg_one (R - Real.cos q)]
    rw [← Real.rpow_add hRcos]
    congr 1; ring
  have hsin_simp : Real.sin q ^ 2 * (Real.sin q)⁻¹ = Real.sin q := by field_simp
  calc
    (2 : ℝ) ^ (-(p / 2)) *
        (2 * R * Real.sin q ^ 2 / (R - Real.cos q) * (Real.sin q)⁻¹ *
          ((1 + R ^ 2 - 2 * R * Real.cos q) ^ ((p - 2) / 2) /
            (R - Real.cos q) ^ ((p - 2) / 2)))
      = ((2 : ℝ) ^ (-(p / 2)) * 2) * R *
          (((R - Real.cos q) ^ ((p - 2) / 2))⁻¹ * (R - Real.cos q)⁻¹) *
          (1 + R ^ 2 - 2 * R * Real.cos q) ^ ((p - 2) / 2) *
          (Real.sin q ^ 2 * (Real.sin q)⁻¹) := by ring
    _ = (2 : ℝ) ^ (1 - p / 2) * R * (R - Real.cos q) ^ (-(p / 2)) *
          (1 + R ^ 2 - 2 * R * Real.cos q) ^ ((p - 2) / 2) * Real.sin q := by
        rw [h2pow, hRpow, hsin_simp]

/-- Explicit values at `p = 2`: `S_const 2 c = |1 - c|`. -/
lemma S_const_two (c : ℝ) : S_const 2 c = |1 - c| := by
  rw [S_const_def]
  have h1 : 2 * Real.pi / 2 = Real.pi := by ring
  rw [h1, Real.cos_pi]
  have h2 : 1 + c ^ 2 + 2 * c * -1 = (1 - c) ^ 2 := by ring
  rw [h2, Real.sqrt_sq_eq_abs]

/-- Explicit value at `p = 2`: `A_const 2 c = max 1 c`. -/
lemma A_const_two (c : ℝ) : A_const 2 c = max 1 c := by
  rw [A_const_def, S_const_two]
  have h1 : -(2 / 2 : ℝ) = -1 := by norm_num
  have h2 : (2 / 2 : ℝ) = 1 := by norm_num
  rw [h1, h2, Real.sin_pi_div_two, inv_one, one_pow, mul_one,
      Real.rpow_one, Real.rpow_neg_one]
  rcases le_total 1 c with hle | hle
  · rw [abs_of_nonpos (by linarith), max_eq_right hle]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left hle]; ring

/-- Explicit value at `p = 2`: `b_const 2 c = 2 * max 1 c`. -/
lemma b_const_two (c : ℝ) : b_const 2 c = 2 * max 1 c := by
  rw [b_const_def, S_const_two, Real.sin_pi_div_two, inv_one, mul_one]
  have h0 : (2 / 2 - 1 : ℝ) = 0 := by norm_num
  rw [h0, Real.rpow_zero, mul_one]
  rcases le_total 1 c with hle | hle
  · rw [abs_of_nonpos (by linarith), max_eq_right hle]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left hle]; ring

/-- Explicit value at `p = 2`: `B_const 2 c = max 1 c`. -/
lemma B_const_two (c : ℝ) : B_const 2 c = max 1 c := by
  rw [B_const_def, b_const_two]
  have h1 : -(2 / 2 : ℝ) = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]; ring

/-- Explicit value at `c = 1`: `R_const p 1 = 1` for `p > 2`. -/
lemma R_const_one {p : ℝ} (hp : 2 < p) : R_const p 1 = 1 := by
  have hcos := cos_pi_div_pos hp
  have hS : S_const p 1 = 2 * Real.cos (Real.pi / p) := by
    rw [S_const_def, S_const_sq_arg_eq]
    have : (1 - (1 : ℝ)) ^ 2 + 4 * 1 * Real.cos (Real.pi / p) ^ 2 =
        (2 * Real.cos (Real.pi / p)) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [R_const_def, hS]
  have hne : 2 * Real.cos (Real.pi / p) ≠ 0 := by positivity
  field_simp; ring

/-- At `c = 1`, `a_const p 1 = 2 ^ (-(1/2)) * (sin (π / (2 * p)))⁻¹` for `p ≥ 2`
(Remark 1.2, `KVGJ.tex:318`). -/
lemma a_const_one {p : ℝ} (hp : 2 ≤ p) :
    a_const p 1 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sin (Real.pi / (2 * p)))⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < Real.pi / (2 * p) := div_pos Real.pi_pos (by positivity)
  have hq4 : Real.pi / (2 * p) ≤ Real.pi / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_half : 0 < Real.sin (Real.pi / (2 * p)) :=
    Real.sin_pos_of_pos_of_lt_pi hq0 (by linarith [Real.pi_pos])
  have hcos_half : 0 < Real.cos (Real.pi / (2 * p)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / p) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos hp0]
    · rw [div_le_div_iff₀ hp0 (by positivity)]
      nlinarith [Real.pi_pos]
  have hS : S_const p 1 = 2 * Real.cos (Real.pi / p) := by
    rw [S_const_def, S_const_sq_arg_eq]
    have : (1 - (1 : ℝ)) ^ 2 + 4 * 1 * Real.cos (Real.pi / p) ^ 2 =
        (2 * Real.cos (Real.pi / p)) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  have h2q : Real.pi / p = 2 * (Real.pi / (2 * p)) := by ring
  have hnum : 1 + 1 + 2 * Real.cos (Real.pi / p) = 4 * Real.cos (Real.pi / (2 * p)) ^ 2 := by
    rw [h2q, Real.cos_two_mul]; ring
  have hden : Real.sin (Real.pi / p) =
      2 * Real.sin (Real.pi / (2 * p)) * Real.cos (Real.pi / (2 * p)) := by
    rw [h2q, Real.sin_two_mul]
  rw [a_const_def, hS, hnum, hden]
  have hsimp :
      4 * Real.cos (Real.pi / (2 * p)) ^ 2 *
          (2 * Real.sin (Real.pi / (2 * p)) * Real.cos (Real.pi / (2 * p)))⁻¹ ^ 2 =
        ((Real.sin (Real.pi / (2 * p)))⁻¹) ^ 2 := by
    field_simp; ring
  rw [hsimp, ← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_nonneg.mpr hsin_half.le)]

/-- For `p > 2` and `0 < c < 1`, we have `1 < R_const p c`. -/
lemma R_const_gt_one_of_lt_one {p c : ℝ} (hp : 2 < p) (hc0 : 0 < c) (hc1 : c < 1) :
    1 < R_const p c := by
  have hden : 0 < -1 + c + S_const p c := neg_one_add_c_add_S_const_pos hp hc0
  rw [R_const_def, one_lt_div hden]
  have hcos := cos_pi_div_pos hp
  have hsin := sin_pi_div_pos hp.le
  have hcos1 : Real.cos (Real.pi / p) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p), sq_pos_of_pos hsin]
  have hSsq : S_const p c ^ 2 = (1 - c) ^ 2 + 4 * c * Real.cos (Real.pi / p) ^ 2 := by
    rw [S_const_sq hc0.le, S_const_sq_arg_eq]
  have hdiff :
      (1 - c + 2 * c * Real.cos (Real.pi / p)) ^ 2 - S_const p c ^ 2 =
        4 * c * (1 - c) * Real.cos (Real.pi / p) * (1 - Real.cos (Real.pi / p)) := by
    rw [hSsq]; ring
  have hSlt : S_const p c < 1 - c + 2 * c * Real.cos (Real.pi / p) := by
    have hpos : 0 < 4 * c * (1 - c) * Real.cos (Real.pi / p) * (1 - Real.cos (Real.pi / p)) := by
      have h1c : 0 < 1 - c := by linarith
      have h1cos : 0 < 1 - Real.cos (Real.pi / p) := by linarith
      positivity
    have hsq : S_const p c ^ 2 < (1 - c + 2 * c * Real.cos (Real.pi / p)) ^ 2 := by linarith
    have hrhs : 0 < 1 - c + 2 * c * Real.cos (Real.pi / p) := by nlinarith
    nlinarith [S_const_pos hp hc0]
  linarith

/-- For `p > 2` and `1 < c`, we have `R_const p c < 1`. -/
lemma R_const_lt_one_of_gt_one {p c : ℝ} (hp : 2 < p) (hc1 : 1 < c) :
    R_const p c < 1 := by
  have hc0 : 0 < c := by linarith
  have hden : 0 < -1 + c + S_const p c := neg_one_add_c_add_S_const_pos hp hc0
  rw [R_const_def, div_lt_one hden]
  have hcos := cos_pi_div_pos hp
  have hsin := sin_pi_div_pos hp.le
  have hcos1 : Real.cos (Real.pi / p) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p), sq_pos_of_pos hsin]
  have hSsq : S_const p c ^ 2 = (1 - c) ^ 2 + 4 * c * Real.cos (Real.pi / p) ^ 2 := by
    rw [S_const_sq hc0.le, S_const_sq_arg_eq]
  by_cases hneg : 1 - c + 2 * c * Real.cos (Real.pi / p) ≤ 0
  · linarith [S_const_pos hp hc0]
  · have hpos : 0 < 1 - c + 2 * c * Real.cos (Real.pi / p) := lt_of_not_ge hneg
    have hdiff :
        S_const p c ^ 2 - (1 - c + 2 * c * Real.cos (Real.pi / p)) ^ 2 =
          4 * c * (c - 1) * Real.cos (Real.pi / p) * (1 - Real.cos (Real.pi / p)) := by
      rw [hSsq]; ring
    have hprod : 0 < 4 * c * (c - 1) * Real.cos (Real.pi / p) * (1 - Real.cos (Real.pi / p)) := by
      have hc1' : 0 < c - 1 := by linarith
      have h1cos : 0 < 1 - Real.cos (Real.pi / p) := by linarith
      positivity
    have hsq : (1 - c + 2 * c * Real.cos (Real.pi / p)) ^ 2 < S_const p c ^ 2 := by linarith
    nlinarith [S_const_pos hp hc0]

end

end Papers.arxiv_2511_01084
