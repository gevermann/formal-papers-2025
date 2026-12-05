module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "Standard versus
   Asymptotic Preserving Time Discretizations for the Poisson-Nernst-Planck System in the
   Quasi-Neutral Limit", arXiv:2511.07964, https://arxiv.org/abs/2511.07964. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Parameters, Debye Scaling, and QNL Algebraic Transformation (`arXiv:2511.07964`)

Formalizes the dimensional and dimensionless Poisson--Nernst--Planck (PNP) parameters, the Debye
scaling transformation, the Quasi-Neutral Limit (QNL) algebraic change of variables and
recombination identities, and the Table 1 physical parameter constants from Clarissa Astuto,
*"Standard versus Asymptotic Preserving Time Discretizations for the Poisson-Nernst-Planck System
in the Quasi-Neutral Limit"* (`arXiv:2511.07964`).

## Main declarations

- **Dimensional PNP parameters**: `Papers.arxiv_2511_07964.DimPnpConstants`,
  `Papers.arxiv_2511_07964.DimPnpConstants.mobilityPlus`,
  `Papers.arxiv_2511_07964.DimPnpConstants.mobilityMinus`.
- **Debye scaling parameters**: `Papers.arxiv_2511_07964.DebyeScalingParams`,
  `Papers.arxiv_2511_07964.DebyeScalingParams.debyeK`,
  `Papers.arxiv_2511_07964.DebyeScalingParams.debyeEps`,
  `Papers.arxiv_2511_07964.DebyeScalingParams.mTildePlus`,
  `Papers.arxiv_2511_07964.DebyeScalingParams.mTildeMinus`,
  `Papers.arxiv_2511_07964.DebyeScalingParams.toDimPnpConstants`,
  `Papers.arxiv_2511_07964.DebyeScalingParams.toAdimPnpCoeff`.
- **Dimensionless QNL coefficients**: `Papers.arxiv_2511_07964.AdimPnpCoeff`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.dTilde`, `Papers.arxiv_2511_07964.AdimPnpCoeff.dHat`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.dEff`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.dEff_eq_harmonic`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.dEff_le_dTilde`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.dEff_eq_dTilde_iff`.
- **Pointwise QNL change of variables**: `Papers.arxiv_2511_07964.AdimPnpCoeff.toQnlC`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.toQnlQ`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.fromQnlPlus`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.fromQnlMinus`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.qnlEquiv`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.qnl_drift_recomb`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.qnl_diffusion_recomb`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.fromQnlPlus_nonneg`,
  `Papers.arxiv_2511_07964.AdimPnpCoeff.fromQnlMinus_nonneg`.
- **Table 1 constants and physical witness**: `Papers.arxiv_2511_07964.tableOneD0`,
  `Papers.arxiv_2511_07964.tableOneDPlus`, `Papers.arxiv_2511_07964.tableOneDMinus`,
  `Papers.arxiv_2511_07964.tableOneM0`, `Papers.arxiv_2511_07964.tableOneMPlus`,
  `Papers.arxiv_2511_07964.tableOneMMinus`, `Papers.arxiv_2511_07964.tableOneCoeff`,
  `Papers.arxiv_2511_07964.tableOneDebyeWitness`,
  `Papers.arxiv_2511_07964.tableOneDimWitness`.

## Source correspondence

Corresponds to `main_arx.tex` (compiled text):
- Abstract (`line 136`): effective diffusion coefficient (`AdimPnpCoeff.dEff`).
- Section 1 (`lines 163–189`): dimensional
  PNP constants (`DimPnpConstants`, `mobilityPlus`, `mobilityMinus`) and Debye-length scaling
  (`DebyeScalingParams`, `debyeK`, `debyeEps`, `mTildePlus`, `mTildeMinus`).
- Section 2 (`\label{sec:QNL}`, `lines 194–220`): QNL coefficients
  (`dTilde`, `dHat`), algebraic change of variables (`toQnlC`, `toQnlQ`, `fromQnlPlus`,
  `fromQnlMinus`, `qnlEquiv`), and drift/diffusion recombination identities (`qnl_drift_recomb`,
  `qnl_diffusion_recomb`).
- Table 1 (`\label{table_parameters}`, `lines 686–698`): `tableOneD0`, `tableOneDPlus`,
  `tableOneDMinus`, `tableOneM0`, `tableOneMPlus`, `tableOneMMinus`, `tableOneCoeff`,
  `tableOneDebyeWitness`, `tableOneDimWitness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07964

/-! ### 1. Dimensional PNP Constants -/

/-- Dimensional physical constants of a two-species Poisson--Nernst--Planck system:
diffusion coefficients $D_\pm > 0$, Boltzmann constant $k_B > 0$, absolute temperature $T > 0$,
elementary charge $q > 0$, ion molecular/molar masses $\tilde{m}_\pm > 0$, and Debye-length
coefficient $\bar{\varepsilon} > 0$. -/
@[ext]
structure DimPnpConstants where
  /-- Cation diffusion coefficient $D_+ > 0$. -/
  dPlus : ℝ
  /-- Anion diffusion coefficient $D_- > 0$. -/
  dMinus : ℝ
  /-- Boltzmann constant $k_B > 0$. -/
  kB : ℝ
  /-- Constant absolute temperature $T > 0$. -/
  temp : ℝ
  /-- Positive elementary charge $q > 0$. -/
  q : ℝ
  /-- Cation molecular mass $\tilde{m}_+ > 0$. -/
  mTildePlus : ℝ
  /-- Anion molecular mass $\tilde{m}_- > 0$. -/
  mTildeMinus : ℝ
  /-- Dimensional Debye-length proportionality parameter $\bar{\varepsilon} > 0$. -/
  epsBar : ℝ
  /-- Strict positivity of the cation diffusion coefficient $D_+$. -/
  dPlus_pos : 0 < dPlus
  /-- Strict positivity of the anion diffusion coefficient $D_-$. -/
  dMinus_pos : 0 < dMinus
  /-- Strict positivity of Boltzmann's constant $k_B$. -/
  kB_pos : 0 < kB
  /-- Strict positivity of the absolute temperature $T$. -/
  temp_pos : 0 < temp
  /-- Strict positivity of the elementary charge $q$. -/
  q_pos : 0 < q
  /-- Strict positivity of the cation molecular mass $\tilde{m}_+$. -/
  mTildePlus_pos : 0 < mTildePlus
  /-- Strict positivity of the anion molecular mass $\tilde{m}_-$. -/
  mTildeMinus_pos : 0 < mTildeMinus
  /-- Strict positivity of the parameter $\bar{\varepsilon}$. -/
  epsBar_pos : 0 < epsBar

namespace DimPnpConstants

/-- Cation mobility $\chi_+ = D_+ / (k_B T)$ in the dimensional PNP flux law. -/
def mobilityPlus (p : DimPnpConstants) : ℝ :=
  p.dPlus / (p.kB * p.temp)

/-- Anion mobility $\chi_- = D_- / (k_B T)$ in the dimensional PNP flux law. -/
def mobilityMinus (p : DimPnpConstants) : ℝ :=
  p.dMinus / (p.kB * p.temp)

/-- Definitional characterization of `DimPnpConstants.mobilityPlus`. -/
theorem mobilityPlus_def :
    DimPnpConstants.mobilityPlus = fun p ↦ p.dPlus / (p.kB * p.temp) :=
  rfl

/-- Definitional characterization of `DimPnpConstants.mobilityMinus`. -/
theorem mobilityMinus_def :
    DimPnpConstants.mobilityMinus = fun p ↦ p.dMinus / (p.kB * p.temp) :=
  rfl

@[simp, grind =]
theorem mobilityPlus_apply (p : DimPnpConstants) :
    p.mobilityPlus = p.dPlus / (p.kB * p.temp) :=
  rfl

@[simp, grind =]
theorem mobilityMinus_apply (p : DimPnpConstants) :
    p.mobilityMinus = p.dMinus / (p.kB * p.temp) :=
  rfl

/-- Strict positivity of the cation mobility $\chi_+ > 0$. -/
theorem mobilityPlus_pos (p : DimPnpConstants) : 0 < p.mobilityPlus :=
  div_pos p.dPlus_pos (mul_pos p.kB_pos p.temp_pos)

/-- Strict positivity of the anion mobility $\chi_- > 0$. -/
theorem mobilityMinus_pos (p : DimPnpConstants) : 0 < p.mobilityMinus :=
  div_pos p.dMinus_pos (mul_pos p.kB_pos p.temp_pos)

/-- Nonvanishing of the cation mobility $\chi_+ \neq 0$. -/
theorem mobilityPlus_ne_zero (p : DimPnpConstants) : p.mobilityPlus ≠ 0 :=
  p.mobilityPlus_pos.ne'

/-- Nonvanishing of the anion mobility $\chi_- \neq 0$. -/
theorem mobilityMinus_ne_zero (p : DimPnpConstants) : p.mobilityMinus ≠ 0 :=
  p.mobilityMinus_pos.ne'

/-- Einstein relation recovering $D_+ = \chi_+ k_B T$. -/
theorem mobilityPlus_mul_kB_mul_temp (p : DimPnpConstants) :
    p.mobilityPlus * (p.kB * p.temp) = p.dPlus := by
  rw [mobilityPlus_apply]
  exact div_mul_cancel₀ p.dPlus (mul_pos p.kB_pos p.temp_pos).ne'

/-- Einstein relation recovering $D_- = \chi_- k_B T$. -/
theorem mobilityMinus_mul_kB_mul_temp (p : DimPnpConstants) :
    p.mobilityMinus * (p.kB * p.temp) = p.dMinus := by
  rw [mobilityMinus_apply]
  exact div_mul_cancel₀ p.dMinus (mul_pos p.kB_pos p.temp_pos).ne'

end DimPnpConstants

/-! ### 2. Debye-Length Scaling Parameters -/

/-- Physical parameters defining the Debye-length scaling $K$, $\varepsilon = K^{-1}$, and
molar-mass rescaling $\tilde{m}_\pm = m_0 m_\pm$ for a two-species electrolyte with common mass
density $\rho$. -/
@[ext]
structure DebyeScalingParams where
  /-- Elementary charge $q > 0$. -/
  q : ℝ
  /-- Avogadro's number $N_A > 0$. -/
  nA : ℝ
  /-- Common ion mass density $\rho = \rho^+ = \rho^- > 0$. -/
  rho : ℝ
  /-- Vacuum permittivity $\epsilon_0 > 0$. -/
  eps0 : ℝ
  /-- Relative permittivity $\epsilon_r > 0$. -/
  epsR : ℝ
  /-- Reference molar mass scale $m_0 > 0$. -/
  m0 : ℝ
  /-- Boltzmann constant $k_B > 0$. -/
  kB : ℝ
  /-- Absolute temperature $T > 0$. -/
  temp : ℝ
  /-- Dimensionless cation molar mass factor $m_+ > 0$. -/
  mPlus : ℝ
  /-- Dimensionless anion molar mass factor $m_- > 0$. -/
  mMinus : ℝ
  /-- Strict positivity of $q$. -/
  q_pos : 0 < q
  /-- Strict positivity of $N_A$. -/
  nA_pos : 0 < nA
  /-- Strict positivity of $\rho$. -/
  rho_pos : 0 < rho
  /-- Strict positivity of $\epsilon_0$. -/
  eps0_pos : 0 < eps0
  /-- Strict positivity of $\epsilon_r$. -/
  epsR_pos : 0 < epsR
  /-- Strict positivity of $m_0$. -/
  m0_pos : 0 < m0
  /-- Strict positivity of $k_B$. -/
  kB_pos : 0 < kB
  /-- Strict positivity of $T$. -/
  temp_pos : 0 < temp
  /-- Strict positivity of $m_+$. -/
  mPlus_pos : 0 < mPlus
  /-- Strict positivity of $m_-$. -/
  mMinus_pos : 0 < mMinus

namespace DebyeScalingParams

/-- Inverse Debye-length scaling constant
$K = \frac{q^2 N_A \rho}{\epsilon_0 \epsilon_r m_0 k_B T}$. -/
def debyeK (s : DebyeScalingParams) : ℝ :=
  s.q ^ 2 * s.nA * s.rho / (s.eps0 * s.epsR * s.m0 * s.kB * s.temp)

/-- Scaled Debye parameter $\varepsilon = K^{-1}$. -/
def debyeEps (s : DebyeScalingParams) : ℝ :=
  s.debyeK⁻¹

/-- Dimensional cation molar mass $\tilde{m}_+ = m_0 m_+$. -/
def mTildePlus (s : DebyeScalingParams) : ℝ :=
  s.m0 * s.mPlus

/-- Dimensional anion molar mass $\tilde{m}_- = m_0 m_-$. -/
def mTildeMinus (s : DebyeScalingParams) : ℝ :=
  s.m0 * s.mMinus

/-- Definitional formula for `DebyeScalingParams.debyeK`. -/
theorem debyeK_def (s : DebyeScalingParams) :
    s.debyeK = s.q ^ 2 * s.nA * s.rho / (s.eps0 * s.epsR * s.m0 * s.kB * s.temp) :=
  rfl

/-- Definitional formula for `DebyeScalingParams.debyeEps`. -/
theorem debyeEps_def (s : DebyeScalingParams) : s.debyeEps = s.debyeK⁻¹ :=
  rfl

/-- Definitional formula for `DebyeScalingParams.mTildePlus`. -/
theorem mTildePlus_def (s : DebyeScalingParams) : s.mTildePlus = s.m0 * s.mPlus :=
  rfl

/-- Definitional formula for `DebyeScalingParams.mTildeMinus`. -/
theorem mTildeMinus_def (s : DebyeScalingParams) : s.mTildeMinus = s.m0 * s.mMinus :=
  rfl

/-- Strict positivity of the Debye scaling factor $K > 0$. -/
theorem debyeK_pos (s : DebyeScalingParams) : 0 < s.debyeK := by
  rw [debyeK_def]
  have hnum : 0 < s.q ^ 2 * s.nA * s.rho := by
    have hq := s.q_pos
    have hn := s.nA_pos
    have hr := s.rho_pos
    positivity
  have hden : 0 < s.eps0 * s.epsR * s.m0 * s.kB * s.temp := by
    have h0 := s.eps0_pos
    have hr := s.epsR_pos
    have hm := s.m0_pos
    have hk := s.kB_pos
    have ht := s.temp_pos
    positivity
  exact div_pos hnum hden

/-- Nonvanishing of $K$. -/
theorem debyeK_ne_zero (s : DebyeScalingParams) : s.debyeK ≠ 0 :=
  s.debyeK_pos.ne'

/-- Strict positivity of $\varepsilon = K^{-1} > 0$. -/
theorem debyeEps_pos (s : DebyeScalingParams) : 0 < s.debyeEps := by
  rw [debyeEps_def]
  exact inv_pos.mpr s.debyeK_pos

/-- Nonvanishing of $\varepsilon = K^{-1}$. -/
theorem debyeEps_ne_zero (s : DebyeScalingParams) : s.debyeEps ≠ 0 :=
  s.debyeEps_pos.ne'

/-- Strict positivity of $\tilde{m}_+ = m_0 m_+$. -/
theorem mTildePlus_pos (s : DebyeScalingParams) : 0 < s.mTildePlus :=
  mul_pos s.m0_pos s.mPlus_pos

/-- Strict positivity of $\tilde{m}_- = m_0 m_-$. -/
theorem mTildeMinus_pos (s : DebyeScalingParams) : 0 < s.mTildeMinus :=
  mul_pos s.m0_pos s.mMinus_pos

/-- Rational fraction form $\varepsilon = \frac{\epsilon_0 \epsilon_r m_0 k_B T}{q^2 N_A \rho}$. -/
theorem debyeEps_eq_div (s : DebyeScalingParams) :
    s.debyeEps = s.eps0 * s.epsR * s.m0 * s.kB * s.temp / (s.q ^ 2 * s.nA * s.rho) := by
  rw [debyeEps_def, debyeK_def, inv_div]

/-- Clearing the denominator in $K = \frac{q^2 N_A \rho}{\epsilon_0 \epsilon_r m_0 k_B T}$. -/
theorem debyeK_mul_denom (s : DebyeScalingParams) :
    s.debyeK * (s.eps0 * s.epsR * s.m0 * s.kB * s.temp) = s.q ^ 2 * s.nA * s.rho := by
  rw [debyeK_def]
  have hden : s.eps0 * s.epsR * s.m0 * s.kB * s.temp ≠ 0 := by
    have h0 := s.eps0_pos
    have hr := s.epsR_pos
    have hm := s.m0_pos
    have hk := s.kB_pos
    have ht := s.temp_pos
    positivity
  exact div_mul_cancel₀ _ hden

/-- Clearing the denominator in
$\varepsilon = \frac{\epsilon_0 \epsilon_r m_0 k_B T}{q^2 N_A \rho}$. -/
theorem debyeEps_mul_num (s : DebyeScalingParams) :
    s.debyeEps * (s.q ^ 2 * s.nA * s.rho) = s.eps0 * s.epsR * s.m0 * s.kB * s.temp := by
  rw [debyeEps_eq_div]
  have hnum : s.q ^ 2 * s.nA * s.rho ≠ 0 := by
    have hq := s.q_pos
    have hn := s.nA_pos
    have hr := s.rho_pos
    positivity
  exact div_mul_cancel₀ _ hnum

@[simp, grind =]
theorem debyeK_mul_debyeEps (s : DebyeScalingParams) : s.debyeK * s.debyeEps = 1 := by
  rw [debyeEps_def]
  exact mul_inv_cancel₀ s.debyeK_ne_zero

@[simp, grind =]
theorem debyeEps_mul_debyeK (s : DebyeScalingParams) : s.debyeEps * s.debyeK = 1 := by
  rw [debyeEps_def]
  exact inv_mul_cancel₀ s.debyeK_ne_zero

/-- Recovering $m_+ = \tilde{m}_+ / m_0$. -/
theorem mTildePlus_div_m0 (s : DebyeScalingParams) : s.mTildePlus / s.m0 = s.mPlus := by
  rw [mTildePlus_def]
  exact mul_div_cancel_left₀ s.mPlus s.m0_pos.ne'

/-- Recovering $m_- = \tilde{m}_- / m_0$. -/
theorem mTildeMinus_div_m0 (s : DebyeScalingParams) : s.mTildeMinus / s.m0 = s.mMinus := by
  rw [mTildeMinus_def]
  exact mul_div_cancel_left₀ s.mMinus s.m0_pos.ne'

/-- Recovering $m_0 = \tilde{m}_+ / m_+$. -/
theorem mTildePlus_div_mPlus (s : DebyeScalingParams) : s.mTildePlus / s.mPlus = s.m0 := by
  rw [mTildePlus_def]
  exact mul_div_cancel_right₀ s.m0 s.mPlus_pos.ne'

/-- Recovering $m_0 = \tilde{m}_- / m_-$. -/
theorem mTildeMinus_div_mMinus (s : DebyeScalingParams) : s.mTildeMinus / s.mMinus = s.m0 := by
  rw [mTildeMinus_def]
  exact mul_div_cancel_right₀ s.m0 s.mMinus_pos.ne'

/-- Assemble `DimPnpConstants` from Debye scaling parameters together with positive diffusion
coefficients $D_\pm$ and dimensional parameter $\bar{\varepsilon}$. -/
def toDimPnpConstants (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) : DimPnpConstants where
  dPlus := dPlus
  dMinus := dMinus
  kB := s.kB
  temp := s.temp
  q := s.q
  mTildePlus := s.mTildePlus
  mTildeMinus := s.mTildeMinus
  epsBar := epsBar
  dPlus_pos := hdPlus
  dMinus_pos := hdMinus
  kB_pos := s.kB_pos
  temp_pos := s.temp_pos
  q_pos := s.q_pos
  mTildePlus_pos := s.mTildePlus_pos
  mTildeMinus_pos := s.mTildeMinus_pos
  epsBar_pos := hepsBar

@[simp, grind =]
theorem toDimPnpConstants_dPlus (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).dPlus = dPlus := rfl

@[simp, grind =]
theorem toDimPnpConstants_dMinus (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).dMinus = dMinus := rfl

@[simp, grind =]
theorem toDimPnpConstants_kB (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).kB = s.kB := rfl

@[simp, grind =]
theorem toDimPnpConstants_temp (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).temp = s.temp := rfl

@[simp, grind =]
theorem toDimPnpConstants_q (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).q = s.q := rfl

@[simp, grind =]
theorem toDimPnpConstants_mTildePlus (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).mTildePlus =
      s.mTildePlus := rfl

@[simp, grind =]
theorem toDimPnpConstants_mTildeMinus (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).mTildeMinus =
      s.mTildeMinus := rfl

@[simp, grind =]
theorem toDimPnpConstants_epsBar (s : DebyeScalingParams) (dPlus dMinus epsBar : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) (hepsBar : 0 < epsBar) :
    (s.toDimPnpConstants dPlus dMinus epsBar hdPlus hdMinus hepsBar).epsBar = epsBar := rfl

end DebyeScalingParams

/-! ### 3. Adimensional PNP Coefficients and QNL Diffusivities -/

/-- Coefficient bundle for the scaled two-species Poisson--Nernst--Planck system: positive
diffusivities $D_\pm > 0$, molar mass ratios $m_\pm > 0$, and Debye parameter $\varepsilon > 0$. -/
@[ext]
structure AdimPnpCoeff where
  /-- Cation diffusivity $D_+ > 0$. -/
  dPlus : ℝ
  /-- Anion diffusivity $D_- > 0$. -/
  dMinus : ℝ
  /-- Cation molar mass factor $m_+ > 0$. -/
  mPlus : ℝ
  /-- Anion molar mass factor $m_- > 0$. -/
  mMinus : ℝ
  /-- Scaled Debye parameter $\varepsilon > 0$. -/
  eps : ℝ
  /-- Strict positivity of $D_+$. -/
  dPlus_pos : 0 < dPlus
  /-- Strict positivity of $D_-$. -/
  dMinus_pos : 0 < dMinus
  /-- Strict positivity of $m_+$. -/
  mPlus_pos : 0 < mPlus
  /-- Strict positivity of $m_-$. -/
  mMinus_pos : 0 < mMinus
  /-- Strict positivity of $\varepsilon$. -/
  eps_pos : 0 < eps

/-- Assemble `AdimPnpCoeff` from `DebyeScalingParams` and positive diffusivities $D_\pm$, setting
$\varepsilon = K^{-1}$. -/
def DebyeScalingParams.toAdimPnpCoeff (s : DebyeScalingParams) (dPlus dMinus : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) : AdimPnpCoeff where
  dPlus := dPlus
  dMinus := dMinus
  mPlus := s.mPlus
  mMinus := s.mMinus
  eps := s.debyeEps
  dPlus_pos := hdPlus
  dMinus_pos := hdMinus
  mPlus_pos := s.mPlus_pos
  mMinus_pos := s.mMinus_pos
  eps_pos := s.debyeEps_pos

@[simp, grind =]
theorem DebyeScalingParams.toAdimPnpCoeff_dPlus (s : DebyeScalingParams) (dPlus dMinus : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) :
    (s.toAdimPnpCoeff dPlus dMinus hdPlus hdMinus).dPlus = dPlus := rfl

@[simp, grind =]
theorem DebyeScalingParams.toAdimPnpCoeff_dMinus (s : DebyeScalingParams) (dPlus dMinus : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) :
    (s.toAdimPnpCoeff dPlus dMinus hdPlus hdMinus).dMinus = dMinus := rfl

@[simp, grind =]
theorem DebyeScalingParams.toAdimPnpCoeff_mPlus (s : DebyeScalingParams) (dPlus dMinus : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) :
    (s.toAdimPnpCoeff dPlus dMinus hdPlus hdMinus).mPlus = s.mPlus := rfl

@[simp, grind =]
theorem DebyeScalingParams.toAdimPnpCoeff_mMinus (s : DebyeScalingParams) (dPlus dMinus : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) :
    (s.toAdimPnpCoeff dPlus dMinus hdPlus hdMinus).mMinus = s.mMinus := rfl

@[simp, grind =]
theorem DebyeScalingParams.toAdimPnpCoeff_eps (s : DebyeScalingParams) (dPlus dMinus : ℝ)
    (hdPlus : 0 < dPlus) (hdMinus : 0 < dMinus) :
    (s.toAdimPnpCoeff dPlus dMinus hdPlus hdMinus).eps = s.debyeEps := rfl

namespace AdimPnpCoeff

/-- Arithmetic mean diffusivity $\widetilde{D} = (D_+ + D_-) / 2$. -/
def dTilde (c : AdimPnpCoeff) : ℝ :=
  (c.dPlus + c.dMinus) / 2

/-- Half-difference diffusivity $\widehat{D} = (D_+ - D_-) / 2$. -/
def dHat (c : AdimPnpCoeff) : ℝ :=
  (c.dPlus - c.dMinus) / 2

/-- Effective quasi-neutral diffusivity
$D_{\mathrm{eff}} = (\widetilde{D}^2 - \widehat{D}^2) / \widetilde{D}$. -/
def dEff (c : AdimPnpCoeff) : ℝ :=
  (c.dTilde ^ 2 - c.dHat ^ 2) / c.dTilde

/-- Definitional formula for `AdimPnpCoeff.dTilde`. -/
theorem dTilde_def (c : AdimPnpCoeff) : c.dTilde = (c.dPlus + c.dMinus) / 2 :=
  rfl

/-- Definitional formula for `AdimPnpCoeff.dHat`. -/
theorem dHat_def (c : AdimPnpCoeff) : c.dHat = (c.dPlus - c.dMinus) / 2 :=
  rfl

/-- Definitional formula for `AdimPnpCoeff.dEff`. -/
theorem dEff_def (c : AdimPnpCoeff) : c.dEff = (c.dTilde ^ 2 - c.dHat ^ 2) / c.dTilde :=
  rfl

/-- Strict positivity of $\widetilde{D} > 0$. -/
theorem dTilde_pos (c : AdimPnpCoeff) : 0 < c.dTilde := by
  rw [dTilde_def]
  linarith [c.dPlus_pos, c.dMinus_pos]

/-- Nonvanishing of $\widetilde{D}$. -/
theorem dTilde_ne_zero (c : AdimPnpCoeff) : c.dTilde ≠ 0 :=
  c.dTilde_pos.ne'

/-- Strict dominance $|\widehat{D}| < \widetilde{D}$ from $D_+, D_- > 0$. -/
theorem abs_dHat_lt_dTilde (c : AdimPnpCoeff) : |c.dHat| < c.dTilde := by
  rw [dHat_def, dTilde_def, abs_lt]
  constructor <;> linarith [c.dPlus_pos, c.dMinus_pos]

@[simp, grind =]
theorem dTilde_add_dHat (c : AdimPnpCoeff) : c.dTilde + c.dHat = c.dPlus := by
  rw [dTilde_def, dHat_def]
  ring

@[simp, grind =]
theorem dTilde_sub_dHat (c : AdimPnpCoeff) : c.dTilde - c.dHat = c.dMinus := by
  rw [dTilde_def, dHat_def]
  ring

/-- Difference-of-squares identity $\widetilde{D}^2 - \widehat{D}^2 = D_+ D_-$. -/
theorem dTilde_sq_sub_dHat_sq (c : AdimPnpCoeff) :
    c.dTilde ^ 2 - c.dHat ^ 2 = c.dPlus * c.dMinus := by
  rw [dTilde_def, dHat_def]
  ring

/-- Harmonic mean identity $D_{\mathrm{eff}} = \frac{2 D_+ D_-}{D_+ + D_-}$. -/
theorem dEff_eq_harmonic (c : AdimPnpCoeff) :
    c.dEff = 2 * c.dPlus * c.dMinus / (c.dPlus + c.dMinus) := by
  rw [dEff_def, dTilde_sq_sub_dHat_sq, dTilde_def]
  have hsum : c.dPlus + c.dMinus ≠ 0 := by linarith [c.dPlus_pos, c.dMinus_pos]
  field_simp

/-- Strict positivity of the effective diffusivity $D_{\mathrm{eff}} > 0$. -/
theorem dEff_pos (c : AdimPnpCoeff) : 0 < c.dEff := by
  rw [dEff_eq_harmonic]
  have hp := c.dPlus_pos
  have hm := c.dMinus_pos
  positivity

/-- Decomposition $D_{\mathrm{eff}} = \widetilde{D} - \widehat{D}^2 / \widetilde{D}$. -/
theorem dEff_eq_dTilde_sub (c : AdimPnpCoeff) : c.dEff = c.dTilde - c.dHat ^ 2 / c.dTilde := by
  rw [dEff_def]
  have ht := c.dTilde_ne_zero
  field_simp

/-- Inequality $D_{\mathrm{eff}} \le \widetilde{D}$ between the effective and mean diffusivities. -/
theorem dEff_le_dTilde (c : AdimPnpCoeff) : c.dEff ≤ c.dTilde := by
  rw [dEff_eq_dTilde_sub]
  have hsq : 0 ≤ c.dHat ^ 2 / c.dTilde := div_nonneg (sq_nonneg c.dHat) c.dTilde_pos.le
  linarith

/-- Equality $D_{\mathrm{eff}} = \widetilde{D}$ holds if and only if $D_+ = D_-$. -/
theorem dEff_eq_dTilde_iff (c : AdimPnpCoeff) : c.dEff = c.dTilde ↔ c.dPlus = c.dMinus := by
  rw [dEff_eq_dTilde_sub]
  constructor
  · intro h
    have hdiv : c.dHat ^ 2 / c.dTilde = 0 := by linarith
    have hsq : c.dHat ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right c.dTilde_ne_zero
    have hhat : c.dHat = 0 := sq_eq_zero_iff.mp hsq
    rw [dHat_def] at hhat
    linarith
  · intro h
    have hhat : c.dHat = 0 := by
      rw [dHat_def, h]
      ring
    simp [hhat]

/-- Strict inequality $D_{\mathrm{eff}} < \widetilde{D}$ holds if and only if $D_+ \neq D_-$. -/
theorem dEff_lt_dTilde_iff (c : AdimPnpCoeff) : c.dEff < c.dTilde ↔ c.dPlus ≠ c.dMinus := by
  rw [lt_iff_le_and_ne, ne_eq, c.dEff_eq_dTilde_iff]
  exact and_iff_right c.dEff_le_dTilde

/-! ### 4. Pointwise QNL Algebraic Change of Variables -/

/-- Total scaled ion concentration $\mathcal{C}(c_+, c_-) = c_+ / m_+ + c_- / m_-$. -/
def toQnlC (c : AdimPnpCoeff) (cPlus cMinus : ℝ) : ℝ :=
  cPlus / c.mPlus + cMinus / c.mMinus

/-- Scaled charge density $\mathcal{Q}(c_+, c_-) = \varepsilon^{-1} (c_+ / m_+ - c_- / m_-)$. -/
def toQnlQ (c : AdimPnpCoeff) (cPlus cMinus : ℝ) : ℝ :=
  (cPlus / c.mPlus - cMinus / c.mMinus) / c.eps

/-- Inverse QNL recovery of the cation concentration
$c_+ = m_+ (\mathcal{C} + \varepsilon \mathcal{Q}) / 2$. -/
def fromQnlPlus (c : AdimPnpCoeff) (capC capQ : ℝ) : ℝ :=
  c.mPlus * (capC + c.eps * capQ) / 2

/-- Inverse QNL recovery of the anion concentration
$c_- = m_- (\mathcal{C} - \varepsilon \mathcal{Q}) / 2$. -/
def fromQnlMinus (c : AdimPnpCoeff) (capC capQ : ℝ) : ℝ :=
  c.mMinus * (capC - c.eps * capQ) / 2

/-- Definitional formula for `AdimPnpCoeff.toQnlC`. -/
theorem toQnlC_def (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    c.toQnlC cPlus cMinus = cPlus / c.mPlus + cMinus / c.mMinus :=
  rfl

/-- Definitional formula for `AdimPnpCoeff.toQnlQ`. -/
theorem toQnlQ_def (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    c.toQnlQ cPlus cMinus = (cPlus / c.mPlus - cMinus / c.mMinus) / c.eps :=
  rfl

/-- Definitional formula for `AdimPnpCoeff.fromQnlPlus`. -/
theorem fromQnlPlus_def (c : AdimPnpCoeff) (capC capQ : ℝ) :
    c.fromQnlPlus capC capQ = c.mPlus * (capC + c.eps * capQ) / 2 :=
  rfl

/-- Definitional formula for `AdimPnpCoeff.fromQnlMinus`. -/
theorem fromQnlMinus_def (c : AdimPnpCoeff) (capC capQ : ℝ) :
    c.fromQnlMinus capC capQ = c.mMinus * (capC - c.eps * capQ) / 2 :=
  rfl

@[simp]
theorem fromQnlPlus_toQnl (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    c.fromQnlPlus (c.toQnlC cPlus cMinus) (c.toQnlQ cPlus cMinus) = cPlus := by
  rw [fromQnlPlus_def, toQnlC_def, toQnlQ_def]
  have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
  have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp
  ring

@[simp]
theorem fromQnlMinus_toQnl (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    c.fromQnlMinus (c.toQnlC cPlus cMinus) (c.toQnlQ cPlus cMinus) = cMinus := by
  rw [fromQnlMinus_def, toQnlC_def, toQnlQ_def]
  have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
  have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp
  ring

@[simp]
theorem toQnlC_fromQnl (c : AdimPnpCoeff) (capC capQ : ℝ) :
    c.toQnlC (c.fromQnlPlus capC capQ) (c.fromQnlMinus capC capQ) = capC := by
  rw [toQnlC_def, fromQnlPlus_def, fromQnlMinus_def]
  have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
  have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
  field_simp
  ring

@[simp]
theorem toQnlQ_fromQnl (c : AdimPnpCoeff) (capC capQ : ℝ) :
    c.toQnlQ (c.fromQnlPlus capC capQ) (c.fromQnlMinus capC capQ) = capQ := by
  rw [toQnlQ_def, fromQnlPlus_def, fromQnlMinus_def]
  have hm : c.mPlus ≠ 0 := c.mPlus_pos.ne'
  have hn : c.mMinus ≠ 0 := c.mMinus_pos.ne'
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp
  ring

/-- Pointwise $\mathbb{R}$-linear equivalence sending `(cPlus, cMinus)` to
`(toQnlC c cPlus cMinus, toQnlQ c cPlus cMinus)` between species concentrations and QNL
variables $(\mathcal{C}, \mathcal{Q})$. -/
def qnlEquiv (c : AdimPnpCoeff) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (c.toQnlC x.1 x.2, c.toQnlQ x.1 x.2)
  invFun y := (c.fromQnlPlus y.1 y.2, c.fromQnlMinus y.1 y.2)
  left_inv x := Prod.ext (c.fromQnlPlus_toQnl x.1 x.2) (c.fromQnlMinus_toQnl x.1 x.2)
  right_inv y := Prod.ext (c.toQnlC_fromQnl y.1 y.2) (c.toQnlQ_fromQnl y.1 y.2)
  map_add' x y := by
    apply Prod.ext
    · simp only [toQnlC_def, Prod.fst_add, Prod.snd_add]; ring
    · simp only [toQnlQ_def, Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by
    apply Prod.ext
    · simp only [toQnlC_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [toQnlQ_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
theorem qnlEquiv_apply (c : AdimPnpCoeff) (x : ℝ × ℝ) :
    c.qnlEquiv x = (c.toQnlC x.1 x.2, c.toQnlQ x.1 x.2) :=
  rfl

@[simp, grind =]
theorem qnlEquiv_symm_apply (c : AdimPnpCoeff) (y : ℝ × ℝ) :
    c.qnlEquiv.symm y = (c.fromQnlPlus y.1 y.2, c.fromQnlMinus y.1 y.2) :=
  rfl

@[simp]
theorem toQnlC_zero (c : AdimPnpCoeff) : c.toQnlC 0 0 = 0 := by
  rw [toQnlC_def]
  ring

@[simp]
theorem toQnlQ_zero (c : AdimPnpCoeff) : c.toQnlQ 0 0 = 0 := by
  rw [toQnlQ_def]
  ring

@[simp]
theorem fromQnlPlus_zero (c : AdimPnpCoeff) : c.fromQnlPlus 0 0 = 0 := by
  rw [fromQnlPlus_def]
  ring

@[simp]
theorem fromQnlMinus_zero (c : AdimPnpCoeff) : c.fromQnlMinus 0 0 = 0 := by
  rw [fromQnlMinus_def]
  ring

/-- Additivity of `AdimPnpCoeff.toQnlC`. -/
theorem toQnlC_add (c : AdimPnpCoeff) (a₁ b₁ a₂ b₂ : ℝ) :
    c.toQnlC (a₁ + a₂) (b₁ + b₂) = c.toQnlC a₁ b₁ + c.toQnlC a₂ b₂ := by
  rw [toQnlC_def, toQnlC_def, toQnlC_def]
  ring

/-- Scalar homogeneity of `AdimPnpCoeff.toQnlC`. -/
theorem toQnlC_smul (c : AdimPnpCoeff) (r a b : ℝ) :
    c.toQnlC (r * a) (r * b) = r * c.toQnlC a b := by
  rw [toQnlC_def, toQnlC_def]
  ring

/-- Additivity of `AdimPnpCoeff.toQnlQ`. -/
theorem toQnlQ_add (c : AdimPnpCoeff) (a₁ b₁ a₂ b₂ : ℝ) :
    c.toQnlQ (a₁ + a₂) (b₁ + b₂) = c.toQnlQ a₁ b₁ + c.toQnlQ a₂ b₂ := by
  rw [toQnlQ_def, toQnlQ_def, toQnlQ_def]
  ring

/-- Scalar homogeneity of `AdimPnpCoeff.toQnlQ`. -/
theorem toQnlQ_smul (c : AdimPnpCoeff) (r a b : ℝ) :
    c.toQnlQ (r * a) (r * b) = r * c.toQnlQ a b := by
  rw [toQnlQ_def, toQnlQ_def]
  ring

/-- Additivity of `AdimPnpCoeff.fromQnlPlus`. -/
theorem fromQnlPlus_add (c : AdimPnpCoeff) (capC₁ capQ₁ capC₂ capQ₂ : ℝ) :
    c.fromQnlPlus (capC₁ + capC₂) (capQ₁ + capQ₂) =
      c.fromQnlPlus capC₁ capQ₁ + c.fromQnlPlus capC₂ capQ₂ := by
  rw [fromQnlPlus_def, fromQnlPlus_def, fromQnlPlus_def]
  ring

/-- Scalar homogeneity of `AdimPnpCoeff.fromQnlPlus`. -/
theorem fromQnlPlus_smul (c : AdimPnpCoeff) (r capC capQ : ℝ) :
    c.fromQnlPlus (r * capC) (r * capQ) = r * c.fromQnlPlus capC capQ := by
  rw [fromQnlPlus_def, fromQnlPlus_def]
  ring

/-- Additivity of `AdimPnpCoeff.fromQnlMinus`. -/
theorem fromQnlMinus_add (c : AdimPnpCoeff) (capC₁ capQ₁ capC₂ capQ₂ : ℝ) :
    c.fromQnlMinus (capC₁ + capC₂) (capQ₁ + capQ₂) =
      c.fromQnlMinus capC₁ capQ₁ + c.fromQnlMinus capC₂ capQ₂ := by
  rw [fromQnlMinus_def, fromQnlMinus_def, fromQnlMinus_def]
  ring

/-- Scalar homogeneity of `AdimPnpCoeff.fromQnlMinus`. -/
theorem fromQnlMinus_smul (c : AdimPnpCoeff) (r capC capQ : ℝ) :
    c.fromQnlMinus (r * capC) (r * capQ) = r * c.fromQnlMinus capC capQ := by
  rw [fromQnlMinus_def, fromQnlMinus_def]
  ring

/-- Algebraic drift/diffusion recombination identity for
$\widehat{D} \mathcal{C} + \varepsilon \widetilde{D} \mathcal{Q}$ in terms of $(c_+, c_-)$. -/
theorem qnl_drift_recomb (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    c.dHat * c.toQnlC cPlus cMinus + c.eps * c.dTilde * c.toQnlQ cPlus cMinus =
      c.dPlus * (cPlus / c.mPlus) - c.dMinus * (cMinus / c.mMinus) := by
  rw [dHat_def, dTilde_def, toQnlC_def, toQnlQ_def]
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp
  ring

/-- Algebraic diffusion/drift recombination identity for
$\widetilde{D} \mathcal{C} + \varepsilon \widehat{D} \mathcal{Q}$ in terms of $(c_+, c_-)$. -/
theorem qnl_diffusion_recomb (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    c.dTilde * c.toQnlC cPlus cMinus + c.eps * c.dHat * c.toQnlQ cPlus cMinus =
      c.dPlus * (cPlus / c.mPlus) + c.dMinus * (cMinus / c.mMinus) := by
  rw [dTilde_def, dHat_def, toQnlC_def, toQnlQ_def]
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp
  ring

/-- Inverse-variable form of `AdimPnpCoeff.qnl_drift_recomb` in terms of
$(\mathcal{C}, \mathcal{Q})$. -/
theorem qnl_drift_recomb_fromQnl (c : AdimPnpCoeff) (capC capQ : ℝ) :
    c.dHat * capC + c.eps * c.dTilde * capQ =
      c.dPlus * (c.fromQnlPlus capC capQ / c.mPlus) -
        c.dMinus * (c.fromQnlMinus capC capQ / c.mMinus) := by
  have h := c.qnl_drift_recomb (c.fromQnlPlus capC capQ) (c.fromQnlMinus capC capQ)
  simpa only [toQnlC_fromQnl, toQnlQ_fromQnl] using h

/-- Inverse-variable form of `AdimPnpCoeff.qnl_diffusion_recomb` in terms of
$(\mathcal{C}, \mathcal{Q})$. -/
theorem qnl_diffusion_recomb_fromQnl (c : AdimPnpCoeff) (capC capQ : ℝ) :
    c.dTilde * capC + c.eps * c.dHat * capQ =
      c.dPlus * (c.fromQnlPlus capC capQ / c.mPlus) +
        c.dMinus * (c.fromQnlMinus capC capQ / c.mMinus) := by
  have h := c.qnl_diffusion_recomb (c.fromQnlPlus capC capQ) (c.fromQnlMinus capC capQ)
  simpa only [toQnlC_fromQnl, toQnlQ_fromQnl] using h

/-- Divided-by-$\varepsilon$ recombination identity for the diffusion term
$\frac{\widehat{D}}{\varepsilon} \mathcal{C} + \widetilde{D} \mathcal{Q}$ in the $\mathcal{Q}$
equation. -/
theorem qnl_q_diffusion_recomb (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    (c.dHat / c.eps) * c.toQnlC cPlus cMinus + c.dTilde * c.toQnlQ cPlus cMinus =
      (c.dPlus * (cPlus / c.mPlus) - c.dMinus * (cMinus / c.mMinus)) / c.eps := by
  rw [← c.qnl_drift_recomb cPlus cMinus]
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp

/-- Divided-by-$\varepsilon$ recombination identity for the drift coefficient
$\frac{\widetilde{D}}{\varepsilon} \mathcal{C} + \widehat{D} \mathcal{Q}$ in the $\mathcal{Q}$
equation. -/
theorem qnl_q_drift_recomb (c : AdimPnpCoeff) (cPlus cMinus : ℝ) :
    (c.dTilde / c.eps) * c.toQnlC cPlus cMinus + c.dHat * c.toQnlQ cPlus cMinus =
      (c.dPlus * (cPlus / c.mPlus) + c.dMinus * (cMinus / c.mMinus)) / c.eps := by
  rw [← c.qnl_diffusion_recomb cPlus cMinus]
  have he : c.eps ≠ 0 := c.eps_pos.ne'
  field_simp

/-- Nonnegativity of the recovered cation concentration $c_+$ when
$|\varepsilon \mathcal{Q}| \le \mathcal{C}$. -/
theorem fromQnlPlus_nonneg (c : AdimPnpCoeff) {capC capQ : ℝ} (h : |c.eps * capQ| ≤ capC) :
    0 ≤ c.fromQnlPlus capC capQ := by
  rw [fromQnlPlus_def]
  have hsum : 0 ≤ capC + c.eps * capQ := by linarith [(abs_le.mp h).1]
  exact div_nonneg (mul_nonneg c.mPlus_pos.le hsum) (by norm_num)

/-- Nonnegativity of the recovered anion concentration $c_-$ when
$|\varepsilon \mathcal{Q}| \le \mathcal{C}$. -/
theorem fromQnlMinus_nonneg (c : AdimPnpCoeff) {capC capQ : ℝ} (h : |c.eps * capQ| ≤ capC) :
    0 ≤ c.fromQnlMinus capC capQ := by
  rw [fromQnlMinus_def]
  have hdiff : 0 ≤ capC - c.eps * capQ := by linarith [(abs_le.mp h).2]
  exact div_nonneg (mul_nonneg c.mMinus_pos.le hdiff) (by norm_num)

/-- Strict positivity of the recovered cation concentration $c_+$ when
$|\varepsilon \mathcal{Q}| < \mathcal{C}$. -/
theorem fromQnlPlus_pos (c : AdimPnpCoeff) {capC capQ : ℝ} (h : |c.eps * capQ| < capC) :
    0 < c.fromQnlPlus capC capQ := by
  rw [fromQnlPlus_def]
  have hsum : 0 < capC + c.eps * capQ := by linarith [(abs_lt.mp h).1]
  exact div_pos (mul_pos c.mPlus_pos hsum) (by norm_num)

/-- Strict positivity of the recovered anion concentration $c_-$ when
$|\varepsilon \mathcal{Q}| < \mathcal{C}$. -/
theorem fromQnlMinus_pos (c : AdimPnpCoeff) {capC capQ : ℝ} (h : |c.eps * capQ| < capC) :
    0 < c.fromQnlMinus capC capQ := by
  rw [fromQnlMinus_def]
  have hdiff : 0 < capC - c.eps * capQ := by linarith [(abs_lt.mp h).2]
  exact div_pos (mul_pos c.mMinus_pos hdiff) (by norm_num)

/-- Nonnegativity of $\mathcal{C}(c_+, c_-)$ when $c_+, c_- \ge 0$. -/
theorem toQnlC_nonneg (c : AdimPnpCoeff) {cPlus cMinus : ℝ}
    (hp : 0 ≤ cPlus) (hm : 0 ≤ cMinus) : 0 ≤ c.toQnlC cPlus cMinus := by
  rw [toQnlC_def]
  exact add_nonneg (div_nonneg hp c.mPlus_pos.le) (div_nonneg hm c.mMinus_pos.le)

/-- Strict positivity of $\mathcal{C}(c_+, c_-)$ when $c_+, c_- > 0$. -/
theorem toQnlC_pos (c : AdimPnpCoeff) {cPlus cMinus : ℝ}
    (hp : 0 < cPlus) (hm : 0 < cMinus) : 0 < c.toQnlC cPlus cMinus := by
  rw [toQnlC_def]
  exact add_pos (div_pos hp c.mPlus_pos) (div_pos hm c.mMinus_pos)

/-- Charge-balance bound $|\varepsilon \mathcal{Q}(c_+, c_-)| \le \mathcal{C}(c_+, c_-)$ for
nonnegative species concentrations $c_+, c_- \ge 0$. -/
theorem abs_eps_mul_toQnlQ_le_toQnlC (c : AdimPnpCoeff) {cPlus cMinus : ℝ}
    (hp : 0 ≤ cPlus) (hm : 0 ≤ cMinus) :
    |c.eps * c.toQnlQ cPlus cMinus| ≤ c.toQnlC cPlus cMinus := by
  rw [toQnlQ_def, toQnlC_def, mul_div_cancel₀ _ c.eps_pos.ne', abs_le]
  have hu : 0 ≤ cPlus / c.mPlus := div_nonneg hp c.mPlus_pos.le
  have hv : 0 ≤ cMinus / c.mMinus := div_nonneg hm c.mMinus_pos.le
  constructor <;> linarith

/-- Strict charge-balance bound $|\varepsilon \mathcal{Q}(c_+, c_-)| < \mathcal{C}(c_+, c_-)$ for
strictly positive species concentrations $c_+, c_- > 0$. -/
theorem abs_eps_mul_toQnlQ_lt_toQnlC (c : AdimPnpCoeff) {cPlus cMinus : ℝ}
    (hp : 0 < cPlus) (hm : 0 < cMinus) :
    |c.eps * c.toQnlQ cPlus cMinus| < c.toQnlC cPlus cMinus := by
  rw [toQnlQ_def, toQnlC_def, mul_div_cancel₀ _ c.eps_pos.ne', abs_lt]
  have hu : 0 < cPlus / c.mPlus := div_pos hp c.mPlus_pos
  have hv : 0 < cMinus / c.mMinus := div_pos hm c.mMinus_pos
  constructor <;> linarith

/-- Equivalence between nonnegativity of both recovered species concentrations and the
charge-balance inequality $|\varepsilon \mathcal{Q}| \le \mathcal{C}$. -/
theorem nonneg_fromQnl_iff (c : AdimPnpCoeff) (capC capQ : ℝ) :
    0 ≤ c.fromQnlPlus capC capQ ∧ 0 ≤ c.fromQnlMinus capC capQ ↔ |c.eps * capQ| ≤ capC := by
  constructor
  · rintro ⟨hp, hm⟩
    have h := c.abs_eps_mul_toQnlQ_le_toQnlC hp hm
    simpa only [toQnlQ_fromQnl, toQnlC_fromQnl] using h
  · intro h
    exact ⟨c.fromQnlPlus_nonneg h, c.fromQnlMinus_nonneg h⟩

/-- Equivalence between strict positivity of both recovered species concentrations and the
strict charge-balance inequality $|\varepsilon \mathcal{Q}| < \mathcal{C}$. -/
theorem pos_fromQnl_iff (c : AdimPnpCoeff) (capC capQ : ℝ) :
    0 < c.fromQnlPlus capC capQ ∧ 0 < c.fromQnlMinus capC capQ ↔ |c.eps * capQ| < capC := by
  constructor
  · rintro ⟨hp, hm⟩
    have h := c.abs_eps_mul_toQnlQ_lt_toQnlC hp hm
    simpa only [toQnlQ_fromQnl, toQnlC_fromQnl] using h
  · intro h
    exact ⟨c.fromQnlPlus_pos h, c.fromQnlMinus_pos h⟩

end AdimPnpCoeff

/-! ### 5. Table 1 Parameters and Physical Witness -/

/-- Reference diffusion scale $D_0 = 10^{-9}\ \mathrm{m}^2\,\mathrm{s}^{-1}$. -/
def tableOneD0 : ℝ :=
  10 ^ (-9 : ℤ)

/-- Cation diffusion coefficient
$D_+ = \frac{3}{2} D_0 = 1.5 \times 10^{-9}\ \mathrm{m}^2\,\mathrm{s}^{-1}$. -/
def tableOneDPlus : ℝ :=
  (3 / 2) * tableOneD0

/-- Anion diffusion coefficient
$D_- = \frac{1}{2} D_0 = 0.5 \times 10^{-9}\ \mathrm{m}^2\,\mathrm{s}^{-1}$. -/
def tableOneDMinus : ℝ :=
  (1 / 2) * tableOneD0

/-- Reference molar mass scale $m_0 = 10^{-3}\ \mathrm{kg}\,\mathrm{mol}^{-1}$. -/
def tableOneM0 : ℝ :=
  10 ^ (-3 : ℤ)

/-- Dimensionless cation molar mass $m_+ = 23$. -/
def tableOneMPlus : ℝ :=
  23

/-- Dimensionless anion molar mass $m_- = 265$. -/
def tableOneMMinus : ℝ :=
  265

/-- Definitional characterization of `tableOneD0`. -/
theorem tableOneD0_def : tableOneD0 = 10 ^ (-9 : ℤ) := rfl

/-- Definitional characterization of `tableOneDPlus`. -/
theorem tableOneDPlus_def : tableOneDPlus = (3 / 2) * tableOneD0 := rfl

/-- Definitional characterization of `tableOneDMinus`. -/
theorem tableOneDMinus_def : tableOneDMinus = (1 / 2) * tableOneD0 := rfl

/-- Definitional characterization of `tableOneM0`. -/
theorem tableOneM0_def : tableOneM0 = 10 ^ (-3 : ℤ) := rfl

/-- Definitional characterization of `tableOneMPlus`. -/
theorem tableOneMPlus_def : tableOneMPlus = 23 := rfl

/-- Definitional characterization of `tableOneMMinus`. -/
theorem tableOneMMinus_def : tableOneMMinus = 265 := rfl

/-- Strict positivity of `tableOneD0`. -/
theorem tableOneD0_pos : 0 < tableOneD0 := by
  rw [tableOneD0_def]
  positivity

/-- Strict positivity of `tableOneDPlus`. -/
theorem tableOneDPlus_pos : 0 < tableOneDPlus := by
  rw [tableOneDPlus_def]
  exact mul_pos (by norm_num) tableOneD0_pos

/-- Strict positivity of `tableOneDMinus`. -/
theorem tableOneDMinus_pos : 0 < tableOneDMinus := by
  rw [tableOneDMinus_def]
  exact mul_pos (by norm_num) tableOneD0_pos

/-- Strict positivity of `tableOneM0`. -/
theorem tableOneM0_pos : 0 < tableOneM0 := by
  rw [tableOneM0_def]
  positivity

/-- Strict positivity of `tableOneMPlus`. -/
theorem tableOneMPlus_pos : 0 < tableOneMPlus := by
  rw [tableOneMPlus_def]
  norm_num

/-- Strict positivity of `tableOneMMinus`. -/
theorem tableOneMMinus_pos : 0 < tableOneMMinus := by
  rw [tableOneMMinus_def]
  norm_num

/-- `AdimPnpCoeff` realized by the benchmark parameters ($D_+ = 1.5 D_0$, $D_- = 0.5 D_0$,
$m_+ = 23$, $m_- = 265$) for any positive Debye parameter $\varepsilon > 0$. -/
def tableOneCoeff (eps : ℝ) (heps : 0 < eps) : AdimPnpCoeff where
  dPlus := tableOneDPlus
  dMinus := tableOneDMinus
  mPlus := tableOneMPlus
  mMinus := tableOneMMinus
  eps := eps
  dPlus_pos := tableOneDPlus_pos
  dMinus_pos := tableOneDMinus_pos
  mPlus_pos := tableOneMPlus_pos
  mMinus_pos := tableOneMMinus_pos
  eps_pos := heps

@[simp, grind =]
theorem tableOneCoeff_dPlus (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).dPlus = tableOneDPlus := rfl

@[simp, grind =]
theorem tableOneCoeff_dMinus (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).dMinus = tableOneDMinus := rfl

@[simp, grind =]
theorem tableOneCoeff_mPlus (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).mPlus = tableOneMPlus := rfl

@[simp, grind =]
theorem tableOneCoeff_mMinus (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).mMinus = tableOneMMinus := rfl

@[simp, grind =]
theorem tableOneCoeff_eps (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).eps = eps := rfl

/-- Exact mean diffusivity $\widetilde{D} = D_0$ for the benchmark diffusion parameters. -/
theorem tableOneCoeff_dTilde_eq (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).dTilde = tableOneD0 := by
  rw [AdimPnpCoeff.dTilde_def, tableOneCoeff_dPlus, tableOneCoeff_dMinus,
    tableOneDPlus_def, tableOneDMinus_def]
  ring

/-- Exact half-difference diffusivity $\widehat{D} = \frac{1}{2} D_0$ for the benchmark
diffusion parameters. -/
theorem tableOneCoeff_dHat_eq (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).dHat = (1 / 2) * tableOneD0 := by
  rw [AdimPnpCoeff.dHat_def, tableOneCoeff_dPlus, tableOneCoeff_dMinus,
    tableOneDPlus_def, tableOneDMinus_def]
  ring

/-- Exact effective QNL diffusivity $D_{\mathrm{eff}} = \frac{3}{4} D_0$ for the benchmark
diffusion parameters. -/
theorem tableOneCoeff_dEff_eq (eps : ℝ) (heps : 0 < eps) :
    (tableOneCoeff eps heps).dEff = (3 / 4) * tableOneD0 := by
  rw [AdimPnpCoeff.dEff_def, tableOneCoeff_dTilde_eq, tableOneCoeff_dHat_eq]
  have hd0 : tableOneD0 ≠ 0 := tableOneD0_pos.ne'
  field_simp
  ring

/-- Concrete physical Debye-scaling witness matching the molar mass scale $m_0 = 10^{-3}$ and
molar mass factors $m_+ = 23$, $m_- = 265$ in aqueous electrolyte at $T = 298\,\mathrm{K}$. -/
def tableOneDebyeWitness : DebyeScalingParams where
  q := 1602176634 * 10 ^ (-28 : ℤ)
  nA := 602214076 * 10 ^ (15 : ℤ)
  rho := 1000
  eps0 := 88541878128 * 10 ^ (-22 : ℤ)
  epsR := 80
  m0 := tableOneM0
  kB := 1380649 * 10 ^ (-29 : ℤ)
  temp := 298
  mPlus := tableOneMPlus
  mMinus := tableOneMMinus
  q_pos := by positivity
  nA_pos := by positivity
  rho_pos := by norm_num
  eps0_pos := by positivity
  epsR_pos := by norm_num
  m0_pos := tableOneM0_pos
  kB_pos := by positivity
  temp_pos := by norm_num
  mPlus_pos := tableOneMPlus_pos
  mMinus_pos := tableOneMMinus_pos

/-- Concrete inhabited dimensional PNP parameter witness matching the benchmark physical
constants ($D_+ = 1.5 \times 10^{-9}$, $D_- = 0.5 \times 10^{-9}$,
$\tilde{m}_+ = 23 \times 10^{-3}$, $\tilde{m}_- = 265 \times 10^{-3}$) together with
`tableOneDebyeWitness`. -/
def tableOneDimWitness : DimPnpConstants :=
  tableOneDebyeWitness.toDimPnpConstants tableOneDPlus tableOneDMinus
    tableOneDebyeWitness.debyeEps tableOneDPlus_pos tableOneDMinus_pos
    tableOneDebyeWitness.debyeEps_pos

/-- `tableOneDimWitness` carries the benchmark cation diffusivity $D_+$. -/
theorem tableOneDimWitness_dPlus : tableOneDimWitness.dPlus = tableOneDPlus :=
  rfl

/-- `tableOneDimWitness` carries the benchmark anion diffusivity $D_-$. -/
theorem tableOneDimWitness_dMinus : tableOneDimWitness.dMinus = tableOneDMinus :=
  rfl

/-- `tableOneDimWitness` carries the benchmark dimensional cation molar mass $m_0 m_+$. -/
theorem tableOneDimWitness_mTildePlus :
    tableOneDimWitness.mTildePlus = tableOneM0 * tableOneMPlus :=
  rfl

/-- `tableOneDimWitness` carries the benchmark dimensional anion molar mass $m_0 m_-$. -/
theorem tableOneDimWitness_mTildeMinus :
    tableOneDimWitness.mTildeMinus = tableOneM0 * tableOneMMinus :=
  rfl

/-- `tableOneDebyeWitness` induces `tableOneCoeff` at $\varepsilon = K^{-1}$. -/
theorem tableOneDebyeWitness_toAdimPnpCoeff :
    tableOneDebyeWitness.toAdimPnpCoeff tableOneDPlus tableOneDMinus
        tableOneDPlus_pos tableOneDMinus_pos =
      tableOneCoeff tableOneDebyeWitness.debyeEps tableOneDebyeWitness.debyeEps_pos :=
  rfl

end Papers.arxiv_2511_07964
