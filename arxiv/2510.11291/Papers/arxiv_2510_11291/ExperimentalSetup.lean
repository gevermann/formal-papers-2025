module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2510_11291.Defs
public import Papers.arxiv_2510_11291.StabilityAndMargin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Experimental Setup, Topologies, DU Compute Budget, and Effective Delays

Formalization of the experimental parameters, interference topologies (`pair2`, `line4`, `ring8`),
Perron–Frobenius spectral radii, DU slot compute budget, spillover latency, effective radio cap,
and scheduler delay/margin ordering from Section V (`\label{sec:exp}`, `References.tex:555–577`)
of Muhammad Bilal and Xiaolong Xu, *"Network-Optimised Spiking Neural Network (NOS) Scheduling for
6G O-RAN: Spectral Margin and Delay-Tail Control"* (`arXiv:2510.11291v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_11291.expSetupA`, `Papers.arxiv_2510_11291.expSetupB`,
  `Papers.arxiv_2510_11291.expSetupDBar`, `Papers.arxiv_2510_11291.expSetupK0`,
  `Papers.arxiv_2510_11291.expSetupTauCtrl`, `Papers.arxiv_2510_11291.expSetupWeight`,
  `Papers.arxiv_2510_11291.expSetupDUBudget`, `Papers.arxiv_2510_11291.expSetupUc`,
  `Papers.arxiv_2510_11291.expSetupGammaNom`, `Papers.arxiv_2510_11291.expSetupPhiObs`,
  `Papers.arxiv_2510_11291.expSetupKappaU`, `Papers.arxiv_2510_11291.expSetupKappaTheta`,
  `Papers.arxiv_2510_11291.expSetupMuMin`, `Papers.arxiv_2510_11291.kStarZero_expSetup`,
  `Papers.arxiv_2510_11291.kStarEnvelope_sweep_expSetup`.
* `Papers.arxiv_2510_11291.pair2Matrix`, `Papers.arxiv_2510_11291.line4Matrix`,
  `Papers.arxiv_2510_11291.ring8Matrix`,
  `Papers.arxiv_2510_11291.realSpectralRadius_pair2Matrix`,
  `Papers.arxiv_2510_11291.realSpectralRadius_line4Matrix`,
  `Papers.arxiv_2510_11291.realSpectralRadius_line4Matrix_expSetup_bounds`,
  `Papers.arxiv_2510_11291.realSpectralRadius_ring8Matrix`,
  `Papers.arxiv_2510_11291.realSpectralRadius_pair2_lt_line4_lt_ring8`.
* `Papers.arxiv_2510_11291.duCostNOS`, `Papers.arxiv_2510_11291.duCostPF`,
  `Papers.arxiv_2510_11291.duCostBP`, `Papers.arxiv_2510_11291.duSpillover`,
  `Papers.arxiv_2510_11291.effectiveRadioCap`,
  `Papers.arxiv_2510_11291.duCost_ordering_and_budget`,
  `Papers.arxiv_2510_11291.duSpillover_expSetup_eq_zero`,
  `Papers.arxiv_2510_11291.effectiveRadioCap_expSetup_ordering`,
  `Papers.arxiv_2510_11291.effectiveDelay_expSetup_ordering`,
  `Papers.arxiv_2510_11291.effectiveMargin_BP_lt_PF`,
  `Papers.arxiv_2510_11291.effectiveMargin_lt_of_delay_lt`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_11291

/-! ## Section 1: Experimental Setup Parameters and Critical Thresholds -/

/-- Experimental local recovery decay rate $a = 1.0$. -/
@[expose] def expSetupA : ℝ := 1
lemma expSetupA_def : expSetupA = 1 := rfl
/-- Experimental local recovery sensitivity $b = 0.9 = 9 / 10$. -/
@[expose] noncomputable def expSetupB : ℝ := 9 / 10
lemma expSetupB_def : expSetupB = 9 / 10 := rfl
/-- Experimental effective local damping $\bar{d} = 0.30 = 3 / 10$. -/
@[expose] noncomputable def expSetupDBar : ℝ := 3 / 10
lemma expSetupDBar_def : expSetupDBar = 3 / 10 := rfl
/-- Experimental zero-delay critical feedback threshold $k_\star(0) = 0.60 = 3 / 5$. -/
@[expose] noncomputable def expSetupK0 : ℝ := 3 / 5
lemma expSetupK0_def : expSetupK0 = 3 / 5 := rfl
/-- Experimental delay-envelope time constant $\tau_{\mathrm{ctrl}} = 10\,\text{ms}$. -/
@[expose] def expSetupTauCtrl : ℝ := 10
lemma expSetupTauCtrl_def : expSetupTauCtrl = 10 := rfl
/-- Experimental uniform graph edge coupling weight $w = 0.60 = 3 / 5$. -/
@[expose] noncomputable def expSetupWeight : ℝ := 3 / 5
lemma expSetupWeight_def : expSetupWeight = 3 / 5 := rfl
/-- Experimental per-slot DU compute budget $120\,\mu\text{s}$. -/
@[expose] def expSetupDUBudget : ℝ := 120
lemma expSetupDUBudget_def : expSetupDUBudget = 120 := rfl
/-- Experimental number of users per cell $U_c = 8$. -/
@[expose] def expSetupUc : ℝ := 8
lemma expSetupUc_def : expSetupUc = 8 := rfl
/-- Experimental nominal radio cap $\gamma_c^{\mathrm{nom}} = 0.95 = 19 / 20$. -/
@[expose] noncomputable def expSetupGammaNom : ℝ := 19 / 20
lemma expSetupGammaNom_def : expSetupGammaNom = 19 / 20 := rfl
/-- Experimental `BP` observation lag factor $\phi_{\mathrm{obs}} = 0.15 = 3 / 20$. -/
@[expose] noncomputable def expSetupPhiObs : ℝ := 3 / 20
lemma expSetupPhiObs_def : expSetupPhiObs = 3 / 20 := rfl
/-- Experimental saturating AUC steepness parameter $\kappa_u = 25$. -/
@[expose] def expSetupKappaU : ℝ := 25
lemma expSetupKappaU_def : expSetupKappaU = 25 := rfl
/-- Experimental sub-Gaussian tail scale factor $\kappa_\theta = 4.0 = 4$. -/
@[expose] def expSetupKappaTheta : ℝ := 4
lemma expSetupKappaTheta_def : expSetupKappaTheta = 4 := rfl
/-- Experimental minimum per-PRB service rate $\mu_{\min} = 0.12 = 3 / 25$ packets/slot. -/
@[expose] noncomputable def expSetupMuMin : ℝ := 3 / 25
lemma expSetupMuMin_def : expSetupMuMin = 3 / 25 := rfl

/-- Exact evaluation of the zero-delay critical feedback threshold in the experimental setup
($a = 1$, $b = 9 / 10$, $\bar{d} = 3 / 10 \implies k_\star(0) = 3 / 5 = 0.60$). -/
@[simp, grind =] theorem kStarZero_expSetup :
    kStarZero (3 / 10 : ℝ) 1 (9 / 10) = 3 / 5 := by
  rw [kStarZero_def]
  norm_num

/-- Across the experimental delay sweep $\Delta \in \{5, 12, 20\}\,\text{ms}$ with
$k_\star(0) = 3 / 5$ and $\tau_{\mathrm{ctrl}} = 10\,\text{ms}$, the critical feedback envelope
remains strictly positive and strictly decreases with delay:
$0 < k_\star(20) < k_\star(12) < k_\star(5)$. -/
theorem kStarEnvelope_sweep_expSetup :
    0 < kStarEnvelope (3 / 5) 10 20 ∧
      kStarEnvelope (3 / 5) 10 20 < kStarEnvelope (3 / 5) 10 12 ∧
      kStarEnvelope (3 / 5) 10 12 < kStarEnvelope (3 / 5) 10 5 := by
  refine ⟨kStarEnvelope_pos (by norm_num) 10 20, ?_, ?_⟩
  · exact strictAntiOn_kStarEnvelope (by norm_num) (by norm_num)
      (show (0 : ℝ) ≤ 12 by norm_num) (show (0 : ℝ) ≤ 20 by norm_num) (by norm_num)
  · exact strictAntiOn_kStarEnvelope (by norm_num) (by norm_num)
      (show (0 : ℝ) ≤ 5 by norm_num) (show (0 : ℝ) ≤ 12 by norm_num) (by norm_num)

/-! ## Section 2: Experimental Topologies (`pair2`, `line4`, `ring8`) and Spectral Radii -/

private lemma realSpectralRadius_eq_of_mulVec_eq_smul {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℝ} {r : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 ≤ r) (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    A.realSpectralRadius = r := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul hA hv hAv
  rw [Matrix.realSpectralRadius_def]
  change (spectralRadius ℂ (A.map Complex.ofReal)).toReal = r
  rw [hspec, ENNReal.toReal_ofReal hr]

/-- Symmetric 2-cell interference matrix `pair2` with uniform off-diagonal coupling weight $w$. -/
@[expose] def pair2Matrix (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i ≠ j then w else 0

lemma pair2Matrix_def (w : ℝ) :
    pair2Matrix w = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then w else 0 := rfl

@[simp, grind =] lemma pair2Matrix_apply (w : ℝ) (i j : Fin 2) :
    pair2Matrix w i j = if i ≠ j then w else 0 := rfl

theorem isSymm_pair2Matrix (w : ℝ) : (pair2Matrix w).IsSymm := by
  ext i j
  by_cases h : i = j <;> simp [pair2Matrix_apply, h, eq_comm]

theorem pair2Matrix_nonneg {w : ℝ} (hw : 0 ≤ w) (i j : Fin 2) : 0 ≤ pair2Matrix w i j := by
  rw [pair2Matrix_apply]
  split_ifs <;> linarith

/-- Exact Perron–Frobenius spectral radius of `pair2Matrix w`: for $w \ge 0$,
$\rho(\mathrm{pair2}(w)) = w$. -/
@[simp, grind =] theorem realSpectralRadius_pair2Matrix {w : ℝ} (hw : 0 ≤ w) :
    (pair2Matrix w).realSpectralRadius = w := by
  refine realSpectralRadius_eq_of_mulVec_eq_smul (v := fun _ : Fin 2 ↦ (1 : ℝ))
    (pair2Matrix_nonneg hw) hw (fun _ ↦ zero_lt_one) ?_
  ext i
  fin_cases i <;> simp [pair2Matrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At the experimental coupling weight $w = 3 / 5 = 0.60$,
$\rho(\mathrm{pair2}) = 3 / 5 = 0.60$. -/
theorem realSpectralRadius_pair2Matrix_expSetup :
    (pair2Matrix (3 / 5)).realSpectralRadius = 3 / 5 :=
  realSpectralRadius_pair2Matrix (by norm_num)

/-- Symmetric 4-cell linear-array interference matrix `line4` with uniform nearest-neighbour weight
$w$. -/
@[expose] def line4Matrix (w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then w else 0

lemma line4Matrix_def (w : ℝ) :
    line4Matrix w = Matrix.of fun i j : Fin 4 ↦
      if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then w else 0 := rfl

@[simp, grind =] lemma line4Matrix_apply (w : ℝ) (i j : Fin 4) :
    line4Matrix w i j = if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then w else 0 := rfl

theorem isSymm_line4Matrix (w : ℝ) : (line4Matrix w).IsSymm := by
  ext i j
  simp [line4Matrix_apply, or_comm]

theorem line4Matrix_nonneg {w : ℝ} (hw : 0 ≤ w) (i j : Fin 4) : 0 ≤ line4Matrix w i j := by
  rw [line4Matrix_apply]
  split_ifs <;> linarith

/-- Exact Perron–Frobenius spectral radius of `line4Matrix w`: for $w \ge 0$,
$\rho(\mathrm{line4}(w)) = \frac{1 + \sqrt{5}}{2}\,w$ with strictly positive Perron eigenvector
$(1, \varphi, \varphi, 1)$ where $\varphi = \frac{1 + \sqrt{5}}{2}$. -/
@[simp, grind =] theorem realSpectralRadius_line4Matrix {w : ℝ} (hw : 0 ≤ w) :
    (line4Matrix w).realSpectralRadius = ((1 + Real.sqrt 5) / 2) * w := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h5
  let v : Fin 4 → ℝ := fun i ↦ if i.val = 0 ∨ i.val = 3 then 1 else φ
  have hv_pos : ∀ i : Fin 4, 0 < v i := fun i ↦ by
    dsimp [v]
    split_ifs <;> [exact zero_lt_one; exact hφ_pos]
  refine realSpectralRadius_eq_of_mulVec_eq_smul (line4Matrix_nonneg hw)
    (mul_nonneg hφ_pos.le hw) hv_pos ?_
  ext i
  fin_cases i <;> {
    simp only [line4Matrix_apply, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Pi.smul_apply,
      smul_eq_mul]
    norm_num
    first | (ring; done) | linear_combination -w * hφ_sq }

/-- At the experimental coupling weight $w = 3 / 5 = 0.60$, the spectral radius of `line4` satisfies
$0.970 < \rho(\mathrm{line4}) < 0.971$ ($\rho(\mathrm{line4}) = \frac{3(1+\sqrt{5})}{10} \approx
0.97082$). -/
theorem realSpectralRadius_line4Matrix_expSetup_bounds :
    970 / 1000 < (line4Matrix (3 / 5)).realSpectralRadius ∧
      (line4Matrix (3 / 5)).realSpectralRadius < 971 / 1000 := by
  rw [realSpectralRadius_line4Matrix (by norm_num)]
  have hlow : (67 / 30 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhigh : Real.sqrt 5 < (671 / 300 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Symmetric 8-cell ring interference matrix `ring8` with uniform nearest-neighbour weight $w$. -/
@[expose] def ring8Matrix (w : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦
    if ((i.val + 1) % 8 = j.val) ∨ ((j.val + 1) % 8 = i.val) then w else 0

lemma ring8Matrix_def (w : ℝ) :
    ring8Matrix w = Matrix.of fun i j : Fin 8 ↦
      if ((i.val + 1) % 8 = j.val) ∨ ((j.val + 1) % 8 = i.val) then w else 0 := rfl

@[simp, grind =] lemma ring8Matrix_apply (w : ℝ) (i j : Fin 8) :
    ring8Matrix w i j =
      if ((i.val + 1) % 8 = j.val) ∨ ((j.val + 1) % 8 = i.val) then w else 0 := rfl

theorem isSymm_ring8Matrix (w : ℝ) : (ring8Matrix w).IsSymm := by
  ext i j
  simp [ring8Matrix_apply, or_comm]

theorem ring8Matrix_nonneg {w : ℝ} (hw : 0 ≤ w) (i j : Fin 8) : 0 ≤ ring8Matrix w i j := by
  rw [ring8Matrix_apply]
  split_ifs <;> linarith

/-- Exact Perron–Frobenius spectral radius of `ring8Matrix w`: for $w \ge 0$,
$\rho(\mathrm{ring8}(w)) = 2 w$. -/
@[simp, grind =] theorem realSpectralRadius_ring8Matrix {w : ℝ} (hw : 0 ≤ w) :
    (ring8Matrix w).realSpectralRadius = 2 * w := by
  refine realSpectralRadius_eq_of_mulVec_eq_smul (v := fun _ : Fin 8 ↦ (1 : ℝ))
    (ring8Matrix_nonneg hw) (by linarith) (fun _ ↦ zero_lt_one) ?_
  ext i
  fin_cases i <;> {
    simp only [ring8Matrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      Pi.smul_apply, smul_eq_mul, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl]
    norm_num
    ring }

/-- At the experimental coupling weight $w = 3 / 5 = 0.60$,
$\rho(\mathrm{ring8}) = 6 / 5 = 1.20$. -/
theorem realSpectralRadius_ring8Matrix_expSetup :
    (ring8Matrix (3 / 5)).realSpectralRadius = 6 / 5 := by
  rw [realSpectralRadius_ring8Matrix (by norm_num)]
  norm_num

/-- For any positive edge weight $w > 0$, the Perron–Frobenius spectral radii of the three
experimental topologies are strictly ordered:
$\rho(\mathrm{pair2}(w)) < \rho(\mathrm{line4}(w)) < \rho(\mathrm{ring8}(w))$. -/
theorem realSpectralRadius_pair2_lt_line4_lt_ring8 {w : ℝ} (hw : 0 < w) :
    (pair2Matrix w).realSpectralRadius < (line4Matrix w).realSpectralRadius ∧
      (line4Matrix w).realSpectralRadius < (ring8Matrix w).realSpectralRadius := by
  rw [realSpectralRadius_pair2Matrix hw.le, realSpectralRadius_line4Matrix hw.le,
    realSpectralRadius_ring8Matrix hw.le]
  have h5_gt : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5_lt : Real.sqrt 5 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by nlinarith, by nlinarith⟩

/-! ## Section 3: DU Compute Costs, Spillover Delay, Effective Radio Cap, and Effective Delays -/

/-- Per-cell DU slot processing cost ($\mu\text{s}$) for `NOS`:
$22 + 1.2\,U_c + 0.06\,(E / C)$. -/
@[expose] noncomputable def duCostNOS (uc ecRatio : ℝ) : ℝ :=
  22 + (6 / 5) * uc + (6 / 100) * ecRatio

lemma duCostNOS_def (uc ecRatio : ℝ) :
    duCostNOS uc ecRatio = 22 + (6 / 5) * uc + (6 / 100) * ecRatio := rfl

@[simp, grind =] lemma duCostNOS_apply (uc ecRatio : ℝ) :
    duCostNOS uc ecRatio = 22 + (6 / 5) * uc + (6 / 100) * ecRatio := rfl

/-- Per-cell DU slot processing cost ($\mu\text{s}$) for `PF`: $28 + 1.8\,U_c$. -/
@[expose] noncomputable def duCostPF (uc : ℝ) : ℝ :=
  28 + (9 / 5) * uc

lemma duCostPF_def (uc : ℝ) : duCostPF uc = 28 + (9 / 5) * uc := rfl

@[simp, grind =] lemma duCostPF_apply (uc : ℝ) : duCostPF uc = 28 + (9 / 5) * uc := rfl

/-- Per-cell DU slot processing cost ($\mu\text{s}$) for `BP`:
$38 + 2.7\,U_c + 0.14\,(E / C)$. -/
@[expose] noncomputable def duCostBP (uc ecRatio : ℝ) : ℝ :=
  38 + (27 / 10) * uc + (14 / 100) * ecRatio

lemma duCostBP_def (uc ecRatio : ℝ) :
    duCostBP uc ecRatio = 38 + (27 / 10) * uc + (14 / 100) * ecRatio := rfl

@[simp, grind =] lemma duCostBP_apply (uc ecRatio : ℝ) :
    duCostBP uc ecRatio = 38 + (27 / 10) * uc + (14 / 100) * ecRatio := rfl

/-- In the experimental regime with $U_c = 8$ users per cell and edge-to-cell ratio
$0 \le E / C \le 8$ (covering `pair2`, `line4`, and `ring8`), the DU compute costs satisfy
$\mathrm{duCostNOS} < \mathrm{duCostPF} < \mathrm{duCostBP} < 120\,\mu\text{s}$. -/
theorem duCost_ordering_and_budget {ecRatio : ℝ} (hec0 : 0 ≤ ecRatio) (hec8 : ecRatio ≤ 8) :
    duCostNOS 8 ecRatio < duCostPF 8 ∧
      duCostPF 8 < duCostBP 8 ecRatio ∧
      duCostBP 8 ecRatio < 120 := by
  simp only [duCostNOS_apply, duCostPF_apply, duCostBP_apply]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Capped DU spillover latency $\Delta_{\mathrm{DU}} \in [0, 1]\,\text{ms}$ incurred when per-cell
DU compute cost exceeds the slot budget. -/
@[expose] noncomputable def duSpillover (cost budget : ℝ) : ℝ :=
  min 1 (max 0 (cost - budget))

lemma duSpillover_def (cost budget : ℝ) :
    duSpillover cost budget = min 1 (max 0 (cost - budget)) := rfl

@[simp, grind =] lemma duSpillover_apply (cost budget : ℝ) :
    duSpillover cost budget = min 1 (max 0 (cost - budget)) := rfl

theorem duSpillover_nonneg (cost budget : ℝ) : 0 ≤ duSpillover cost budget := by
  rw [duSpillover_apply]
  exact le_min zero_le_one (le_max_left 0 _)

theorem duSpillover_le_one (cost budget : ℝ) : duSpillover cost budget ≤ 1 := by
  rw [duSpillover_apply]
  exact min_le_left 1 _

theorem duSpillover_eq_zero_of_le {cost budget : ℝ} (h : cost ≤ budget) :
    duSpillover cost budget = 0 := by
  rw [duSpillover_apply, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

/-- Because all three schedulers fit inside the $120\,\mu\text{s}$ per-slot DU budget at
$U_c = 8$ and $0 \le E / C \le 8$, their DU spillover latency vanishes identically. -/
theorem duSpillover_expSetup_eq_zero {ecRatio : ℝ} (hec0 : 0 ≤ ecRatio) (hec8 : ecRatio ≤ 8) :
    duSpillover (duCostNOS 8 ecRatio) 120 = 0 ∧
      duSpillover (duCostPF 8) 120 = 0 ∧
      duSpillover (duCostBP 8 ecRatio) 120 = 0 := by
  obtain ⟨h1, h2, h3⟩ := duCost_ordering_and_budget hec0 hec8
  exact ⟨duSpillover_eq_zero_of_le (by linarith),
    duSpillover_eq_zero_of_le (by linarith),
    duSpillover_eq_zero_of_le (by linarith)⟩

/-- Compute-headroom effective radio cap scaling
$\gamma_{\mathrm{eff}} = \gamma_c^{\mathrm{nom}} (1 - \min(1, \mathrm{cost} / \mathrm{budget}))$
from nominal radio cap $\gamma_c^{\mathrm{nom}}$ and DU slot compute utilization. -/
@[expose] noncomputable def effectiveRadioCap (γNom cost budget : ℝ) : ℝ :=
  γNom * (1 - min 1 (cost / budget))

lemma effectiveRadioCap_def (γNom cost budget : ℝ) :
    effectiveRadioCap γNom cost budget = γNom * (1 - min 1 (cost / budget)) := rfl

@[simp, grind =] lemma effectiveRadioCap_apply (γNom cost budget : ℝ) :
    effectiveRadioCap γNom cost budget = γNom * (1 - min 1 (cost / budget)) := rfl

theorem effectiveRadioCap_pos {γNom cost budget : ℝ}
    (hγ : 0 < γNom) (hc0 : 0 ≤ cost) (hcb : cost < budget) :
    0 < effectiveRadioCap γNom cost budget := by
  have hb : 0 < budget := lt_of_le_of_lt hc0 hcb
  rw [effectiveRadioCap_apply, min_eq_right (div_le_one_of_le₀ hcb.le hb.le)]
  exact mul_pos hγ (sub_pos.mpr ((div_lt_one hb).mpr hcb))

theorem effectiveRadioCap_le_nom {γNom cost budget : ℝ}
    (hγ : 0 ≤ γNom) (hc0 : 0 ≤ cost) (hb : 0 < budget) :
    effectiveRadioCap γNom cost budget ≤ γNom := by
  rw [effectiveRadioCap_apply]
  have hle : 1 - min 1 (cost / budget) ≤ 1 := by
    have : 0 ≤ min 1 (cost / budget) := le_min zero_le_one (div_nonneg hc0 hb.le)
    linarith
  exact mul_le_of_le_one_right hγ hle

theorem effectiveRadioCap_lt_of_cost_lt {γNom cost₁ cost₂ budget : ℝ}
    (hγ : 0 < γNom) (hb : 0 < budget) (hlt : cost₁ < cost₂) (hc2 : cost₂ ≤ budget) :
    effectiveRadioCap γNom cost₂ budget < effectiveRadioCap γNom cost₁ budget := by
  rw [effectiveRadioCap_apply, effectiveRadioCap_apply,
    min_eq_right (div_le_one_of_le₀ hc2 hb.le),
    min_eq_right (div_le_one_of_le₀ (hlt.le.trans hc2) hb.le)]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (div_lt_div_of_pos_right hlt hb) 1) hγ

/-- In the experimental regime ($U_c = 8$, $0 \le E / C \le 8$, $\gamma_c^{\mathrm{nom}} = 0.95$,
budget $120\,\mu\text{s}$), lower DU compute cost produces strictly larger effective radio cap:
$0 < \gamma_{\mathrm{eff}}^{(\mathrm{BP})} < \gamma_{\mathrm{eff}}^{(\mathrm{PF})} <
\gamma_{\mathrm{eff}}^{(\mathrm{NOS})} \le \gamma_c^{\mathrm{nom}}$. -/
theorem effectiveRadioCap_expSetup_ordering {ecRatio : ℝ}
    (hec0 : 0 ≤ ecRatio) (hec8 : ecRatio ≤ 8) :
    0 < effectiveRadioCap (19 / 20) (duCostBP 8 ecRatio) 120 ∧
      effectiveRadioCap (19 / 20) (duCostBP 8 ecRatio) 120 <
        effectiveRadioCap (19 / 20) (duCostPF 8) 120 ∧
      effectiveRadioCap (19 / 20) (duCostPF 8) 120 <
        effectiveRadioCap (19 / 20) (duCostNOS 8 ecRatio) 120 ∧
      effectiveRadioCap (19 / 20) (duCostNOS 8 ecRatio) 120 ≤ 19 / 20 := by
  obtain ⟨hNOS_PF, hPF_BP, hBP_120⟩ := duCost_ordering_and_budget hec0 hec8
  have hNOS_nonneg : 0 ≤ duCostNOS 8 ecRatio := by rw [duCostNOS_apply]; linarith
  have hBP_nonneg : 0 ≤ duCostBP 8 ecRatio := by rw [duCostBP_apply]; linarith
  refine ⟨effectiveRadioCap_pos (by norm_num) hBP_nonneg hBP_120, ?_, ?_, ?_⟩
  · exact effectiveRadioCap_lt_of_cost_lt (by norm_num) (by norm_num) hPF_BP hBP_120.le
  · exact effectiveRadioCap_lt_of_cost_lt (by norm_num) (by norm_num)
      hNOS_PF (hPF_BP.le.trans hBP_120.le)
  · exact effectiveRadioCap_le_nom (by norm_num) hNOS_nonneg (by norm_num)

/-- For strictly positive signaling delay $\Delta > 0$, observation lag
$\phi_{\mathrm{obs}} = 0.15$, and ordered DU spillover delays
$\Delta_{\mathrm{DU}}^{(\mathrm{NOS})} \le \Delta_{\mathrm{DU}}^{(\mathrm{PF})} \le
\Delta_{\mathrm{DU}}^{(\mathrm{BP})}$, the effective control delays satisfy
$\Delta_{\mathrm{eff}}^{(\mathrm{NOS})} \le \Delta_{\mathrm{eff}}^{(\mathrm{PF})} <
\Delta_{\mathrm{eff}}^{(\mathrm{BP})}$. -/
theorem effectiveDelay_expSetup_ordering {Δ ΔduNOS ΔduPF ΔduBP : ℝ}
    (hΔ : 0 < Δ) (h1 : ΔduNOS ≤ ΔduPF) (h2 : ΔduPF ≤ ΔduBP) :
    effectiveDelay .NOS Δ (3 / 20) ΔduNOS ≤ effectiveDelay .PF Δ (3 / 20) ΔduPF ∧
      effectiveDelay .PF Δ (3 / 20) ΔduPF < effectiveDelay .BP Δ (3 / 20) ΔduBP := by
  simp only [effectiveDelay_NOS, effectiveDelay_PF, effectiveDelay_BP]
  exact ⟨by linarith, by linarith⟩

/-- With strictly positive signaling delay $\Delta > 0$ and observation lag
$\phi_{\mathrm{obs}} > 0$, `BP` has strictly smaller timing headroom than `PF`:
$\delta^{(\mathrm{BP})} < \delta^{(\mathrm{PF})}$. -/
theorem effectiveMargin_BP_lt_PF {N : ℕ} {k0 τCtrl Δ φObs ΔduPF ΔduBP g H : ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ : 0 < Δ) (hφ : 0 < φObs)
    (hduPF : 0 ≤ ΔduPF) (hdu : ΔduPF ≤ ΔduBP) (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin .BP k0 τCtrl Δ φObs ΔduBP g H W <
      effectiveMargin .PF k0 τCtrl Δ φObs ΔduPF g H W := by
  rw [effectiveMargin_BP, effectiveMargin_PF]
  have hlt : Δ + ΔduPF < Δ + φObs * Δ + ΔduBP := by nlinarith
  exact strictAntiOn_kStarEnvelope hk0 hτ
    (by change 0 ≤ Δ + ΔduPF; linarith)
    (by change 0 ≤ Δ + φObs * Δ + ΔduBP; nlinarith) hlt

/-- For any scheduler $s$, increasing the signaling delay $0 \le \Delta_1 < \Delta_2$ strictly
reduces its effective margin $\delta^{(s)}$. -/
theorem effectiveMargin_lt_of_delay_lt {N : ℕ} (s : SchedulerKind)
    {k0 τCtrl Δ₁ Δ₂ φObs Δdu g H : ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ₁ : 0 ≤ Δ₁) (hφ : 0 ≤ φObs) (hdu : 0 ≤ Δdu)
    (hlt : Δ₁ < Δ₂) (W : Matrix (Fin N) (Fin N) ℝ) :
    effectiveMargin s k0 τCtrl Δ₂ φObs Δdu g H W <
      effectiveMargin s k0 τCtrl Δ₁ φObs Δdu g H W := by
  rw [effectiveMargin_def, effectiveMargin_def]
  have hd_lt : effectiveDelay s Δ₁ φObs Δdu < effectiveDelay s Δ₂ φObs Δdu := by
    cases s <;> simp only [effectiveDelay_NOS, effectiveDelay_PF, effectiveDelay_BP] <;> nlinarith
  have hd_nonneg : 0 ≤ effectiveDelay s Δ₁ φObs Δdu := by
    cases s <;> simp only [effectiveDelay_NOS, effectiveDelay_PF, effectiveDelay_BP] <;> nlinarith
  have hk_lt := strictAntiOn_kStarEnvelope hk0 hτ hd_nonneg (hd_nonneg.trans hd_lt.le) hd_lt
  linarith

end Papers.arxiv_2510_11291
