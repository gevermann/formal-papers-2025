module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2511_02546.Thermodynamics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Energy-Space Inversion and Smoothness of the $\alpha$-Occupation Function

Provides the smooth inverse $W(\alpha, y)$ and occupation function $n(\alpha, y) = W(\alpha,
y)^{-1}$
for M. H. Naghizadeh Ardabili, Omid Yahyayi Monem, M. Nattagh Najafi, and H. Mohammadzadeh,
*Haldane-Inspired Generalized Statistics* (`arXiv:2511.02546v1`, `BPT.tex:245-383`).

## Main declarations

* `phiAlpha`, `wLowerBound`, `inPhiDomain`, `isOpen_inPhiDomain`: inverse-temperature log-fugacity
  map $\phi_\alpha(w) = (1 - \alpha)\ln(w + 1) + \alpha\ln(w - 1)$ and its open physical domain.
* `wOfPhi`, `nOfPhi`, `alphaOccupEq_nOfPhi`, `hasDerivAt_wOfPhi`, `hasDerivAt_nOfPhi`,
  `contDiffOn_nOfPhi`, `contDiffOn_iteratedDeriv_nOfPhi`: global physical-branch inverse
  $W(\alpha, y)$ and occupation function $n(\alpha, y) = W(\alpha, y)^{-1}$, with
  singularity-free rational ODE and $C^\infty$ smoothness on `inPhiDomain`.
* `nOfPhi_le_exp_neg`, `one_sub_nOfPhi_le_exp`, `norm_iteratedDeriv_nOfPhi_le`: exponential decay
  bounds for $n(\alpha, y)$, $1 - n(\alpha, y)$, and all derivatives
  $\|\partial_y^k n(\alpha, y)\| \le C_k e^{-y}$.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set Topology
open scoped ContDiff

/-! ### Energy-space inversion $W(\alpha, y)$ and occupation function $n(\alpha, y)$ -/

/-- Dimensionless energy-fugacity map
$\phi_\alpha(w) = (1 - \alpha)\ln(w + 1) + \alpha\ln(w - 1)$ (`BPT.tex:245,263`). -/
@[expose] noncomputable def phiAlpha (alpha w : ℝ) : ℝ :=
  (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1)

theorem phiAlpha_def (alpha w : ℝ) :
    phiAlpha alpha w = (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) :=
  rfl

@[simp]
theorem phiAlpha_zero (w : ℝ) : phiAlpha 0 w = Real.log (w + 1) := by
  simp [phiAlpha]

/-- Lower bound of the physical $w$-domain: $0$ for $\alpha = 0$, $1$ for $0 < \alpha \le 1$, and
$1 - 2\alpha$ for $\alpha < 0$ (`BPT.tex:183,263,547`). -/
@[expose] noncomputable def wLowerBound (alpha : ℝ) : ℝ :=
  if alpha = 0 then 0 else max 1 (1 - 2 * alpha)

theorem wLowerBound_def (alpha : ℝ) :
    wLowerBound alpha = if alpha = 0 then 0 else max 1 (1 - 2 * alpha) :=
  rfl

@[simp]
theorem wLowerBound_zero : wLowerBound 0 = 0 := by simp [wLowerBound]

theorem wLowerBound_pos_of_ne_zero {alpha : ℝ} (ha : alpha ≠ 0) :
    1 ≤ wLowerBound alpha ∧ 1 - 2 * alpha ≤ wLowerBound alpha := by
  simp only [wLowerBound, ha, ↓reduceIte]; exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem wLowerBound_nonneg (alpha : ℝ) : 0 ≤ wLowerBound alpha := by
  by_cases ha : alpha = 0
  · simp [ha]
  · linarith [(wLowerBound_pos_of_ne_zero ha).1]

private theorem wLowerBound_of_pos {alpha : ℝ} (ha : 0 < alpha) : wLowerBound alpha = 1 := by
  simp [wLowerBound, ha.ne', max_eq_left (by linarith : 1 - 2 * alpha ≤ 1)]

private theorem wLowerBound_of_neg {alpha : ℝ} (ha : alpha < 0) :
    wLowerBound alpha = 1 - 2 * alpha := by
  simp [wLowerBound, ha.ne, max_eq_right (by linarith : (1 : ℝ) ≤ 1 - 2 * alpha)]

/-- Open physical $y$-domain on which $\phi_\alpha(w) = y$ admits a unique physical-branch
solution $w > \mathrm{wLowerBound}(\alpha)$ (`BPT.tex:261-264,547`). -/
@[expose] noncomputable def inPhiDomain (alpha y : ℝ) : Prop :=
  (0 < alpha ∧ alpha ≤ 1) ∨ (alpha = 0 ∧ 0 < y) ∨
    (alpha < 0 ∧ -Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) < y)

theorem inPhiDomain_iff (alpha y : ℝ) :
    inPhiDomain alpha y ↔
      (0 < alpha ∧ alpha ≤ 1) ∨ (alpha = 0 ∧ 0 < y) ∨
        (alpha < 0 ∧ -Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) < y) :=
  Iff.rfl

theorem inPhiDomain_le_one {alpha y : ℝ} (h : inPhiDomain alpha y) : alpha ≤ 1 := by
  rcases h with ⟨_, ha1⟩ | ⟨rfl, _⟩ | ⟨ha0, _⟩ <;> linarith

theorem inPhiDomain.mono {alpha y₁ y₂ : ℝ} (h : inPhiDomain alpha y₁) (hle : y₁ ≤ y₂) :
    inPhiDomain alpha y₂ := by
  rcases h with h1 | ⟨rfl, hy⟩ | ⟨ha, hy⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨rfl, lt_of_lt_of_le hy hle⟩)
  · exact Or.inr (Or.inr ⟨ha, lt_of_lt_of_le hy hle⟩)

theorem isOpen_inPhiDomain (alpha : ℝ) : IsOpen {y : ℝ | inPhiDomain alpha y} := by
  rcases lt_trichotomy alpha 0 with ha | rfl | ha
  · have : {y : ℝ | inPhiDomain alpha y} =
        Ioi (-Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha))) := by
      ext y; simp [inPhiDomain, ha, ha.not_gt, ha.ne]
    rw [this]; exact isOpen_Ioi
  · have : {y : ℝ | inPhiDomain 0 y} = Ioi 0 := by ext y; simp [inPhiDomain]
    rw [this]; exact isOpen_Ioi
  · by_cases ha1 : alpha ≤ 1
    · have : {y : ℝ | inPhiDomain alpha y} = Set.univ := by ext y; simp [inPhiDomain, ha, ha1]
      rw [this]; exact isOpen_univ
    · have : {y : ℝ | inPhiDomain alpha y} = ∅ := by
        ext y; simp [inPhiDomain, ha.ne', ha.not_gt, ha1]
      rw [this]; exact isOpen_empty

private theorem phiAlpha_eq_epsOfW {alpha w : ℝ} (hw : 1 < w) :
    phiAlpha alpha w = epsOfW alpha 1 1 w := by
  have hw1 : 0 < w + 1 := by linarith
  have hwm1 : 0 < w - 1 := by linarith
  rw [phiAlpha, epsOfW_def, inv_one, one_mul, mul_one,
    Real.log_mul (Real.rpow_pos_of_pos hw1 _).ne' (Real.rpow_pos_of_pos hwm1 _).ne',
    Real.log_rpow hw1, Real.log_rpow hwm1]

private theorem isLowerLimitW0_one_neg_iff (alpha y w : ℝ) :
    isLowerLimitW0 alpha 1 (-y) w ↔ phiAlpha alpha w = y := by
  rw [isLowerLimitW0_def, phiAlpha_def]; simp only [neg_mul, one_mul, neg_neg]

/-- Unique existence of the physical-branch solution $w > \mathrm{wLowerBound}(\alpha)$ to
$\phi_\alpha(w) = y$ across all three regimes (`BPT.tex:183,261-264,547`). -/
theorem existsUnique_wOfPhi {alpha y : ℝ} (h : inPhiDomain alpha y) :
    ∃! w : ℝ, wLowerBound alpha < w ∧ phiAlpha alpha w = y := by
  rcases h with ⟨ha0, ha1⟩ | ⟨rfl, hy⟩ | ⟨ha0, hy⟩
  · rw [wLowerBound_of_pos ha0]
    simpa [isLowerLimitW0_one_neg_iff] using existsUnique_lowerLimitW0 ha0 ha1 1 (-y)
  · rw [wLowerBound_zero]
    simpa [isLowerLimitW0_one_neg_iff] using
      existsUnique_lowerLimitW0_zero (by linarith : 1 * (-y) < 0)
  · rw [wLowerBound_of_neg ha0]
    set C : ℝ := (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)
    have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by linarith) _)
    have hexp : Real.exp (1 * (-y)) < C := by
      rw [one_mul, ← Real.exp_log hC]; exact Real.exp_lt_exp.mpr (by linarith)
    simpa [isLowerLimitW0_one_neg_iff] using existsUnique_lowerLimitW0_neg ha0 hexp

/-- Physical-branch inverse $W(\alpha, y) > \mathrm{wLowerBound}(\alpha)$ solving
$\phi_\alpha(W(\alpha, y)) = y$ on `inPhiDomain alpha` (`BPT.tex:245,263`). -/
noncomputable def wOfPhi (alpha y : ℝ) : ℝ :=
  @dite ℝ (inPhiDomain alpha y) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_wOfPhi h).choose) (fun _ ↦ 0)

/-- Occupation function $n(\alpha, y) = W(\alpha, y)^{-1}$ solving `alphaOccupEq` at
$\beta(\epsilon - \mu) = y$ (`BPT.tex:169,175,245`). -/
@[expose] noncomputable def nOfPhi (alpha y : ℝ) : ℝ :=
  (wOfPhi alpha y)⁻¹

theorem nOfPhi_def (alpha y : ℝ) : nOfPhi alpha y = (wOfPhi alpha y)⁻¹ := rfl

theorem wOfPhi_gt {alpha y : ℝ} (h : inPhiDomain alpha y) :
    wLowerBound alpha < wOfPhi alpha y := by
  classical
  rw [wOfPhi]; split_ifs; exact (existsUnique_wOfPhi h).choose_spec.1.1

theorem phiAlpha_wOfPhi {alpha y : ℝ} (h : inPhiDomain alpha y) :
    phiAlpha alpha (wOfPhi alpha y) = y := by
  classical
  rw [wOfPhi]; split_ifs; exact (existsUnique_wOfPhi h).choose_spec.1.2

theorem wOfPhi_eq_of_eq {alpha y w : ℝ} (h : inPhiDomain alpha y)
    (hw : wLowerBound alpha < w) (hphi : phiAlpha alpha w = y) :
    wOfPhi alpha y = w := by
  classical
  rw [wOfPhi]; split_ifs
  exact ((existsUnique_wOfPhi h).choose_spec.2 w ⟨hw, hphi⟩).symm

theorem wOfPhi_pos {alpha y : ℝ} (h : inPhiDomain alpha y) : 0 < wOfPhi alpha y :=
  lt_of_le_of_lt (wLowerBound_nonneg alpha) (wOfPhi_gt h)

theorem wOfPhi_one_lt {alpha y : ℝ} (ha : alpha ≠ 0) (h : inPhiDomain alpha y) :
    1 < wOfPhi alpha y :=
  lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 (wOfPhi_gt h)

theorem wOfPhi_pole_lt {alpha y : ℝ} (ha : alpha ≠ 0) (h : inPhiDomain alpha y) :
    1 - 2 * alpha < wOfPhi alpha y :=
  lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).2 (wOfPhi_gt h)

theorem wOfPhi_zero {y : ℝ} (hy : 0 < y) : wOfPhi 0 y = Real.exp y - 1 := by
  refine wOfPhi_eq_of_eq (Or.inr (Or.inl ⟨rfl, hy⟩)) ?_ (by simp [phiAlpha_zero, Real.log_exp])
  rw [wLowerBound_zero]; linarith [Real.one_lt_exp_iff.mpr hy]

@[simp]
theorem nOfPhi_zero {y : ℝ} (hy : 0 < y) : nOfPhi 0 y = (Real.exp y - 1)⁻¹ := by
  rw [nOfPhi_def, wOfPhi_zero hy]

theorem nOfPhi_pos {alpha y : ℝ} (h : inPhiDomain alpha y) : 0 < nOfPhi alpha y :=
  inv_pos.mpr (wOfPhi_pos h)

theorem nOfPhi_lt_one {alpha y : ℝ} (ha : alpha ≠ 0) (h : inPhiDomain alpha y) :
    nOfPhi alpha y < 1 :=
  inv_lt_one_of_one_lt₀ (wOfPhi_one_lt ha h)

theorem nOfPhi_pole_pos {alpha y : ℝ} (ha : alpha ≠ 0) (h : inPhiDomain alpha y) :
    0 < 1 + (2 * alpha - 1) * nOfPhi alpha y := by
  have hw : 0 < wOfPhi alpha y := wOfPhi_pos h
  have hpole : 0 < wOfPhi alpha y + 2 * alpha - 1 := by linarith [wOfPhi_pole_lt ha h]
  rw [nOfPhi_def, show 1 + (2 * alpha - 1) * (wOfPhi alpha y)⁻¹ =
    (wOfPhi alpha y + 2 * alpha - 1) / wOfPhi alpha y by field_simp [hw.ne']; ring]
  exact div_pos hpole hw

/-- For every $(\alpha, \beta, \epsilon, \gamma)$ with $\beta\epsilon - \gamma \in
\mathrm{inPhiDomain}(\alpha)$, $n(\alpha, \beta\epsilon - \gamma)$ solves Eq. (16)
`alphaOccupEq` (`BPT.tex:169,245`). -/
theorem alphaOccupEq_nOfPhi {alpha beta eps gamma : ℝ}
    (h : inPhiDomain alpha (beta * eps - gamma)) :
    alphaOccupEq alpha (nOfPhi alpha (beta * eps - gamma)) beta eps gamma := by
  set y : ℝ := beta * eps - gamma
  rcases eq_or_ne alpha 0 with rfl | ha
  · have hy : 0 < y := by
      rcases h with ⟨h0, _⟩ | ⟨_, hy⟩ | ⟨h0, _⟩
      · exact absurd rfl h0.ne
      · exact hy
      · exact absurd rfl h0.ne
    exact (alphaOccupEq_zero_iff (nOfPhi_pos h).ne').mpr (nOfPhi_zero hy)
  · have hw1 : 1 < wOfPhi alpha y := wOfPhi_one_lt ha h
    have hw_eq : nOfPhi alpha y = 1 / ((wOfPhi alpha y - alpha) + alpha) := by
      rw [nOfPhi_def, one_div, sub_add_cancel]
    rw [hw_eq]
    refine (alphaOccupEq_iff_alphaAuxEq (by linarith) (by linarith) (by linarith)).mpr ?_
    rw [alphaAuxEq_def, sub_add_cancel]
    have hp1 : 0 < (wOfPhi alpha y + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos (by linarith) _
    have hp2 : 0 < (wOfPhi alpha y - 1) ^ alpha := Real.rpow_pos_of_pos (by linarith) _
    have hposL : 0 < (wOfPhi alpha y + 1) ^ (1 - alpha) * (wOfPhi alpha y - 1) ^ alpha :=
      mul_pos hp1 hp2
    have hposR : 0 < (Real.exp gamma)⁻¹ * Real.exp (beta * eps) :=
      mul_pos (inv_pos.mpr (Real.exp_pos _)) (Real.exp_pos _)
    rw [← Real.log_injOn_pos.eq_iff hposL hposR,
      Real.log_mul hp1.ne' hp2.ne', Real.log_rpow (by linarith), Real.log_rpow (by linarith),
      Real.log_mul (inv_ne_zero (Real.exp_pos _).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp, Real.log_exp]
    have hphi := phiAlpha_wOfPhi h
    rw [phiAlpha_def] at hphi
    dsimp only [y] at hphi
    linarith

theorem phiAlpha_strictMonoOn {alpha : ℝ} (ha : alpha ≤ 1) :
    StrictMonoOn (phiAlpha alpha) (Ioi (wLowerBound alpha)) := by
  rcases lt_trichotomy alpha 0 with ha0 | rfl | ha0
  · rw [wLowerBound_of_neg ha0]
    have hsm := epsOfW_strictMonoOn_of_neg ha0 zero_lt_one zero_lt_one
    intro x hx y hy hxy
    rw [phiAlpha_eq_epsOfW (by linarith [mem_Ioi.mp hx]),
      phiAlpha_eq_epsOfW (by linarith [mem_Ioi.mp hy])]
    exact hsm hx hy hxy
  · rw [wLowerBound_zero]
    intro x hx y hy hxy
    rw [phiAlpha_zero, phiAlpha_zero]
    exact Real.log_lt_log (by linarith [mem_Ioi.mp hx]) (by linarith)
  · rw [wLowerBound_of_pos ha0]
    have hsm := epsOfW_strictMonoOn ha0.le zero_lt_one zero_lt_one
    intro x hx y hy hxy
    rw [phiAlpha_eq_epsOfW (mem_Ioi.mp hx), phiAlpha_eq_epsOfW (mem_Ioi.mp hy)]
    exact hsm hx hy hxy

theorem phiAlpha_mem_inPhiDomain {alpha w : ℝ} (ha : alpha ≤ 1) (hw : wLowerBound alpha < w) :
    inPhiDomain alpha (phiAlpha alpha w) := by
  rcases lt_trichotomy alpha 0 with ha0 | rfl | ha0
  · refine Or.inr (Or.inr ⟨ha0, ?_⟩)
    rw [wLowerBound_of_neg ha0] at hw
    have hcont : ContinuousOn (phiAlpha alpha) (Ici (1 - 2 * alpha)) :=
      (continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.log
        fun x hx ↦ by dsimp; linarith [mem_Ici.mp hx])).add
        (continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.log
          fun x hx ↦ by dsimp; linarith [mem_Ici.mp hx]))
    have hmono : StrictMonoOn (phiAlpha alpha) (Ici (1 - 2 * alpha)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (1 - 2 * alpha)) hcont fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hx1 : 1 < x := by linarith [mem_Ioi.mp hx]
      have heq : phiAlpha alpha =ᶠ[𝓝 x] epsOfW alpha 1 1 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx1) fun _ ht ↦ phiAlpha_eq_epsOfW ht
      rw [heq.deriv_eq, (hasDerivAt_epsOfW hx1 zero_lt_one).deriv]
      exact dEpsDw_pos_of_gt zero_lt_one hx1 (mem_Ioi.mp hx)
    have hlt := hmono self_mem_Ici (mem_Ici.mpr hw.le) hw
    have h1 : 0 < 2 - 2 * alpha := by linarith
    have h2 : 0 < -2 * alpha := by linarith
    have hcrit : phiAlpha alpha (1 - 2 * alpha) =
        -Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) := by
      rw [phiAlpha_def, show (1 - 2 * alpha) + 1 = 2 - 2 * alpha by ring,
        show (1 - 2 * alpha) - 1 = -2 * alpha by ring,
        Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
        Real.log_rpow h1, Real.log_rpow h2]
      ring
    linarith
  · rw [wLowerBound_zero] at hw
    exact Or.inr (Or.inl ⟨rfl, by rw [phiAlpha_zero]; exact Real.log_pos (by linarith)⟩)
  · exact Or.inl ⟨ha0, ha⟩

theorem wOfPhi_phiAlpha {alpha w : ℝ} (ha : alpha ≤ 1) (hw : wLowerBound alpha < w) :
    wOfPhi alpha (phiAlpha alpha w) = w :=
  wOfPhi_eq_of_eq (phiAlpha_mem_inPhiDomain ha hw) hw rfl

theorem wOfPhi_strictMonoOn (alpha : ℝ) :
    StrictMonoOn (wOfPhi alpha) {y : ℝ | inPhiDomain alpha y} := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hle; push Not at hle
  have hmono := (phiAlpha_strictMonoOn (inPhiDomain_le_one hy₁)).monotoneOn
    (mem_Ioi.mpr (wOfPhi_gt hy₂)) (mem_Ioi.mpr (wOfPhi_gt hy₁)) hle
  rw [phiAlpha_wOfPhi hy₂, phiAlpha_wOfPhi hy₁] at hmono; linarith

theorem nOfPhi_strictAntiOn (alpha : ℝ) :
    StrictAntiOn (nOfPhi alpha) {y : ℝ | inPhiDomain alpha y} := fun _ hy₁ _ hy₂ hy ↦
  inv_strictAntiOn (wOfPhi_pos hy₁) (wOfPhi_pos hy₂) (wOfPhi_strictMonoOn alpha hy₁ hy₂ hy)

theorem continuousOn_wOfPhi (alpha : ℝ) :
    ContinuousOn (wOfPhi alpha) {y : ℝ | inPhiDomain alpha y} := by
  intro y hy
  have himg : wOfPhi alpha '' {y' : ℝ | inPhiDomain alpha y'} = Ioi (wLowerBound alpha) := by
    ext w; simp only [mem_image, mem_ofPred_eq, mem_Ioi]
    exact ⟨fun ⟨_, hy', h⟩ ↦ h ▸ wOfPhi_gt hy', fun hw ↦
      ⟨phiAlpha alpha w, phiAlpha_mem_inPhiDomain (inPhiDomain_le_one hy) hw,
        wOfPhi_phiAlpha (inPhiDomain_le_one hy) hw⟩⟩
  refine ContinuousAt.continuousWithinAt <|
    (wOfPhi_strictMonoOn alpha).continuousAt_of_image_mem_nhds
      ((isOpen_inPhiDomain alpha).mem_nhds hy) (himg ▸ isOpen_Ioi.mem_nhds (wOfPhi_gt hy))

theorem continuousOn_nOfPhi (alpha : ℝ) :
    ContinuousOn (nOfPhi alpha) {y : ℝ | inPhiDomain alpha y} :=
  (continuousOn_wOfPhi alpha).inv₀ fun _ hy ↦ (wOfPhi_pos hy).ne'

theorem hasDerivAt_phiAlpha {alpha w : ℝ} (hw : wLowerBound alpha < w) :
    HasDerivAt (phiAlpha alpha)
      (if alpha = 0 then (w + 1)⁻¹ else (w + 2 * alpha - 1) / (w ^ 2 - 1)) w := by
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [wLowerBound_zero] at hw; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [show phiAlpha 0 = fun x ↦ Real.log (x + 1) from funext phiAlpha_zero]
    simpa using ((hasDerivAt_id w).add_const 1).log (by linarith : w + 1 ≠ 0)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    have hw1 : 1 < w := lt_of_le_of_lt (wLowerBound_pos_of_ne_zero ha).1 hw
    have heq : phiAlpha alpha =ᶠ[𝓝 w] epsOfW alpha 1 1 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw1) fun _ ht ↦ phiAlpha_eq_epsOfW ht
    simpa [dEpsDw_def] using (hasDerivAt_epsOfW (alpha := alpha) (beta := 1) (z := 1) hw1
      zero_lt_one).congr_of_eventuallyEq heq

theorem hasDerivAt_wOfPhi {alpha y : ℝ} (h : inPhiDomain alpha y) :
    HasDerivAt (wOfPhi alpha)
      (if alpha = 0 then wOfPhi alpha y + 1
       else ((wOfPhi alpha y) ^ 2 - 1) / (wOfPhi alpha y + 2 * alpha - 1)) y := by
  have hcont := (continuousOn_wOfPhi alpha).continuousAt ((isOpen_inPhiDomain alpha).mem_nhds h)
  have hfg : ∀ᶠ t in 𝓝 y, phiAlpha alpha (wOfPhi alpha t) = t :=
    Filter.eventually_of_mem ((isOpen_inPhiDomain alpha).mem_nhds h) fun _ ht ↦ phiAlpha_wOfPhi ht
  have hd_phi := hasDerivAt_phiAlpha (wOfPhi_gt h)
  rcases eq_or_ne alpha 0 with rfl | ha
  · simp only [↓reduceIte] at hd_phi ⊢
    simpa [inv_inv] using HasDerivAt.of_local_left_inverse hcont hd_phi
      (inv_ne_zero (by linarith [wOfPhi_pos h])) hfg
  · simp only [ha, ↓reduceIte] at hd_phi ⊢
    have hw1 : 1 < wOfPhi alpha y := wOfPhi_one_lt ha h
    have hpole : 0 < wOfPhi alpha y + 2 * alpha - 1 := by linarith [wOfPhi_pole_lt ha h]
    simpa [inv_div] using HasDerivAt.of_local_left_inverse hcont hd_phi
      (div_pos hpole (by nlinarith)).ne' hfg

/-- Singularity-free autonomous ODE right-hand side for
$\partial_y n(\alpha, y) = \mathrm{nDerivRhs}(\alpha, n(\alpha, y))$:
$-x(1 + x)$ at $\alpha = 0$, and $-x(1 - x^2)/(1 + (2\alpha - 1)x)$ for $\alpha \ne 0$. -/
@[expose] noncomputable def nDerivRhs (alpha x : ℝ) : ℝ :=
  if alpha = 0 then -x * (1 + x) else -x * (1 - x ^ 2) / (1 + (2 * alpha - 1) * x)

theorem nDerivRhs_def (alpha x : ℝ) :
    nDerivRhs alpha x =
      if alpha = 0 then -x * (1 + x) else -x * (1 - x ^ 2) / (1 + (2 * alpha - 1) * x) :=
  rfl

@[simp]
theorem nDerivRhs_zero (x : ℝ) : nDerivRhs 0 x = -x * (1 + x) := by simp [nDerivRhs]

theorem hasDerivAt_nOfPhi {alpha y : ℝ} (h : inPhiDomain alpha y) :
    HasDerivAt (nOfPhi alpha) (nDerivRhs alpha (nOfPhi alpha y)) y := by
  have hw_pos : 0 < wOfPhi alpha y := wOfPhi_pos h
  have hd_inv := (hasDerivAt_wOfPhi h).inv hw_pos.ne'
  change HasDerivAt (nOfPhi alpha) _ y at hd_inv
  rcases eq_or_ne alpha 0 with rfl | ha
  · simp only [↓reduceIte] at hd_inv
    refine hd_inv.congr_deriv ?_
    rw [nDerivRhs_zero, nOfPhi_def]; field_simp [hw_pos.ne']
  · simp only [ha, ↓reduceIte] at hd_inv
    refine hd_inv.congr_deriv ?_
    set w : ℝ := wOfPhi alpha y
    set p : ℝ := w + 2 * alpha - 1
    have hp : p ≠ 0 := by dsimp [p]; linarith [wOfPhi_pole_lt ha h]
    have hden : 1 + (2 * alpha - 1) * w⁻¹ = p / w := by
      dsimp [p]; field_simp [hw_pos.ne']; ring
    simp only [nDerivRhs, ha, ↓reduceIte, nOfPhi_def]
    change -((w ^ 2 - 1) / p) / w ^ 2 = -w⁻¹ * (1 - (w⁻¹) ^ 2) / (1 + (2 * alpha - 1) * w⁻¹)
    rw [hden]
    field_simp [hw_pos.ne', hp]

private def nSmoothXDom (alpha : ℝ) : Set ℝ :=
  {x : ℝ | alpha = 0 ∨ 0 < 1 + (2 * alpha - 1) * x}

private theorem isOpen_nSmoothXDom (alpha : ℝ) : IsOpen (nSmoothXDom alpha) := by
  by_cases ha : alpha = 0
  · have : nSmoothXDom alpha = Set.univ := by ext x; simp [nSmoothXDom, ha]
    rw [this]; exact isOpen_univ
  · have : nSmoothXDom alpha = {x : ℝ | (0 : ℝ) < 1 + (2 * alpha - 1) * x} := by
      ext x; simp [nSmoothXDom, ha]
    rw [this]
    exact isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))

private theorem mapsTo_nOfPhi_nSmoothXDom (alpha : ℝ) :
    MapsTo (nOfPhi alpha) {y : ℝ | inPhiDomain alpha y} (nSmoothXDom alpha) := fun _ hy ↦
  if ha : alpha = 0 then Or.inl ha else Or.inr (nOfPhi_pole_pos ha hy)

private theorem contDiffOn_nDerivRhs (alpha : ℝ) :
    ContDiffOn ℝ ∞ (nDerivRhs alpha) (nSmoothXDom alpha) := by
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [show nDerivRhs 0 = fun x ↦ -x * (1 + x) from funext nDerivRhs_zero]
    exact (contDiff_neg.mul (contDiff_const.add contDiff_id)).contDiffOn
  · rw [show nDerivRhs alpha = fun x ↦ -x * (1 - x ^ 2) / (1 + (2 * alpha - 1) * x) from
      funext fun x ↦ by simp [nDerivRhs, ha]]
    refine (contDiff_neg.mul (contDiff_const.sub (contDiff_id.pow 2))).contDiffOn.div
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn fun _ hx ↦ ?_
    rcases hx with h0 | hx_pos
    · exact absurd h0 ha
    · exact hx_pos.ne'

/-- Smoothness of $y \mapsto n(\alpha, y)$ on `inPhiDomain alpha` for all $\alpha \le 1$
(`BPT.tex:245,358`). -/
theorem contDiffOn_nOfPhi (alpha : ℝ) :
    ContDiffOn ℝ ∞ (nOfPhi alpha) {y : ℝ | inPhiDomain alpha y} := by
  let Ydom : Set ℝ := {y : ℝ | inPhiDomain alpha y}
  have hY_open : IsOpen Ydom := isOpen_inPhiDomain alpha
  have hdiff : DifferentiableOn ℝ (nOfPhi alpha) Ydom := fun _ hy ↦
    (hasDerivAt_nOfPhi hy).differentiableAt.differentiableWithinAt
  have heq_deriv : EqOn (deriv (nOfPhi alpha)) (nDerivRhs alpha ∘ nOfPhi alpha) Ydom :=
    fun _ hy ↦ (hasDerivAt_nOfPhi hy).deriv
  refine contDiffOn_infty.mpr fun m ↦ ?_
  induction m with
  | zero => exact contDiffOn_zero.mpr (continuousOn_nOfPhi alpha)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hY_open]
    exact ⟨hdiff, fun hω ↦ absurd hω (by simp),
      (((contDiffOn_nDerivRhs alpha).of_le (by simp)).comp ih
        (mapsTo_nOfPhi_nSmoothXDom alpha)).congr heq_deriv⟩

/-- Smoothness of every $k$-th derivative $y \mapsto \partial_y^k n(\alpha, y)$ on
`inPhiDomain alpha`. -/
theorem contDiffOn_iteratedDeriv_nOfPhi (alpha : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k (nOfPhi alpha)) {y : ℝ | inPhiDomain alpha y} := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using contDiffOn_nOfPhi alpha
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen (isOpen_inPhiDomain alpha) (by simp)

/-! ### Exponential decay bounds for $n(\alpha, y)$ and all $k$-th derivatives -/

private theorem inv_le_mul_exp_neg {C w y : ℝ} (hw : 0 < w) (h : Real.exp y ≤ C * w) :
    w⁻¹ ≤ C * Real.exp (-y) := by
  rw [← one_div, div_le_iff₀ hw]
  calc (1 : ℝ) = Real.exp (-y) * Real.exp y := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-y) * (C * w) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = C * Real.exp (-y) * w := by ring

/-- Uniform exponential upper bound $n(\alpha, y) \le C e^{-y}$ on $[y_0, \infty)$ for every
$y_0 \in \mathrm{inPhiDomain}(\alpha)$. -/
theorem nOfPhi_le_exp_neg {alpha y₀ : ℝ} (hy₀ : inPhiDomain alpha y₀) :
    ∃ C > 0, ∀ y, y₀ ≤ y → nOfPhi alpha y ≤ C * Real.exp (-y) := by
  rcases hy₀ with ⟨ha0, ha1⟩ | ⟨rfl, hy₀_pos⟩ | ⟨ha0, hy₀_gt⟩
  · refine ⟨2, by norm_num, fun y hy ↦ ?_⟩
    have hy_dom : inPhiDomain alpha y := inPhiDomain.mono (Or.inl ⟨ha0, ha1⟩) hy
    have hw1 : 1 < wOfPhi alpha y := wOfPhi_one_lt ha0.ne' hy_dom
    have hlog : Real.log (wOfPhi alpha y - 1) ≤ Real.log (wOfPhi alpha y + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hphi : y ≤ Real.log (wOfPhi alpha y + 1) := by
      have hpe := phiAlpha_wOfPhi hy_dom; rw [phiAlpha_def] at hpe; nlinarith
    refine inv_le_mul_exp_neg (by linarith) ?_
    calc Real.exp y ≤ Real.exp (Real.log (wOfPhi alpha y + 1)) := Real.exp_le_exp.mpr hphi
      _ = wOfPhi alpha y + 1 := Real.exp_log (by linarith)
      _ ≤ 2 * wOfPhi alpha y := by linarith
  · have hden : 0 < 1 - Real.exp (-y₀) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -y₀ < 0)]
    refine ⟨(1 - Real.exp (-y₀))⁻¹, inv_pos.mpr hden, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := lt_of_lt_of_le hy₀_pos hy
    rw [nOfPhi_zero hy_pos]
    have hexp_le : Real.exp (-y) ≤ Real.exp (-y₀) := Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp y * (1 - Real.exp (-y)) = Real.exp y - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hprod : Real.exp y ≤ (1 - Real.exp (-y₀))⁻¹ * (Real.exp y - 1) :=
      (le_inv_mul_iff₀ hden).mpr (by nlinarith [Real.exp_pos y])
    exact inv_le_mul_exp_neg (by linarith [Real.one_lt_exp_iff.mpr hy_pos]) hprod
  · have hy₀_dom : inPhiDomain alpha y₀ := Or.inr (Or.inr ⟨ha0, hy₀_gt⟩)
    let w₀ : ℝ := wOfPhi alpha y₀
    have hw₀ : 1 < w₀ := wOfPhi_one_lt ha0.ne hy₀_dom
    let c : ℝ := (w₀ - 1) / (w₀ + 1)
    have hc : 0 < c := div_pos (by linarith) (by linarith)
    refine ⟨2 * c ^ alpha, mul_pos (by norm_num) (Real.rpow_pos_of_pos hc _), fun y hy ↦ ?_⟩
    have hy_dom : inPhiDomain alpha y := inPhiDomain.mono hy₀_dom hy
    let w : ℝ := wOfPhi alpha y
    have hw₀_le : w₀ ≤ w := (wOfPhi_strictMonoOn alpha).monotoneOn hy₀_dom hy_dom hy
    have hw1 : 1 < w := lt_of_lt_of_le hw₀ hw₀_le
    have hc_le : c * (w + 1) ≤ w - 1 := by
      dsimp [c]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < w₀ + 1)]; nlinarith
    have hlog_c : Real.log c + Real.log (w + 1) ≤ Real.log (w - 1) := by
      rw [← Real.log_mul hc.ne' (by linarith)]
      exact Real.log_le_log (mul_pos hc (by linarith)) hc_le
    have hphi : y ≤ alpha * Real.log c + Real.log (w + 1) := by
      have hpe := phiAlpha_wOfPhi hy_dom; rw [phiAlpha_def] at hpe
      nlinarith [mul_le_mul_of_nonpos_left hlog_c ha0.le]
    refine inv_le_mul_exp_neg (by linarith : 0 < w) ?_
    calc Real.exp y ≤ Real.exp (alpha * Real.log c + Real.log (w + 1)) := Real.exp_le_exp.mpr hphi
      _ = c ^ alpha * (w + 1) := by
          rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hc, mul_comm alpha]
      _ ≤ (2 * c ^ alpha) * w := by
          have := Real.rpow_nonneg hc.le alpha; nlinarith

/-- Exponential degenerate-limit bound $1 - n(\alpha, y) \le e^{y / \alpha}$ for $0 < \alpha \le 1$
and $y \le 0$. -/
theorem one_sub_nOfPhi_le_exp {alpha y : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    1 - nOfPhi alpha y ≤ Real.exp (y / alpha) := by
  have hdom : inPhiDomain alpha y := Or.inl ⟨ha0, ha1⟩
  set w : ℝ := wOfPhi alpha y
  have hw1 : 1 < w := wOfPhi_one_lt ha0.ne' hdom
  have hphi : (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) = y := by
    simpa [phiAlpha_def] using phiAlpha_wOfPhi hdom
  have hlog1 : 0 ≤ (1 - alpha) * Real.log (w + 1) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hlog2 : Real.log (w - 1) ≤ y / alpha := (le_div_iff₀ ha0).mpr (by linarith)
  have hwm1 : w - 1 ≤ Real.exp (y / alpha) := by
    rw [← Real.exp_log (by linarith : 0 < w - 1)]
    exact Real.exp_le_exp.mpr hlog2
  rw [nOfPhi_def]
  have h1 : 1 - w⁻¹ ≤ w - 1 := by
    rw [show 1 - w⁻¹ = (w - 1) / w by field_simp [(by linarith : w ≠ 0)]]
    exact div_le_self (by linarith) hw1.le
  exact h1.trans hwm1

private noncomputable def nFactor (alpha x : ℝ) : ℝ :=
  if alpha = 0 then -(1 + x) else -(1 - x ^ 2) / (1 + (2 * alpha - 1) * x)

private theorem nDerivRhs_eq_mul_nFactor (alpha x : ℝ) :
    nDerivRhs alpha x = x * nFactor alpha x := by
  by_cases ha : alpha = 0 <;> simp [nDerivRhs, nFactor, ha] <;> ring

private theorem contDiffOn_nFactor (alpha : ℝ) :
    ContDiffOn ℝ ∞ (nFactor alpha) (nSmoothXDom alpha) := by
  rcases eq_or_ne alpha 0 with rfl | ha
  · rw [show nFactor 0 = fun x ↦ -(1 + x) from funext fun x ↦ by simp [nFactor]]
    exact (contDiff_const.add contDiff_id).neg.contDiffOn
  · rw [show nFactor alpha = fun x ↦ -(1 - x ^ 2) / (1 + (2 * alpha - 1) * x) from
      funext fun x ↦ by simp [nFactor, ha]]
    refine (contDiff_const.sub (contDiff_id.pow 2)).neg.contDiffOn.div
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn fun _ hx ↦ ?_
    rcases hx with h0 | hx_pos
    · exact absurd h0 ha
    · exact hx_pos.ne'

private theorem norm_iteratedDeriv_nOfPhi_le_and_comp_bounded {alpha y₀ : ℝ}
    (hy₀ : inPhiDomain alpha y₀) (k : ℕ) :
    (∀ j ≤ k, ∃ C > 0, ∀ y, y₀ ≤ y → ‖iteratedDeriv j (nOfPhi alpha) y‖ ≤ C * Real.exp (-y)) ∧
      (∀ j ≤ k, ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (nSmoothXDom alpha) →
        ∃ B ≥ 0, ∀ y, y₀ ≤ y → ‖iteratedDeriv j (f ∘ nOfPhi alpha) y‖ ≤ B) := by
  let Ydom : Set ℝ := {y : ℝ | inPhiDomain alpha y}
  let S : Set ℝ := nSmoothXDom alpha
  have hY_open : IsOpen Ydom := isOpen_inPhiDomain alpha
  have hS_open : IsOpen S := isOpen_nSmoothXDom alpha
  have hmaps : MapsTo (nOfPhi alpha) Ydom S := mapsTo_nOfPhi_nSmoothXDom alpha
  have hIci_Y : Ici y₀ ⊆ Ydom := fun _ hy ↦ hy₀.mono hy
  have hn_smooth : ContDiffOn ℝ ∞ (nOfPhi alpha) Ydom := contDiffOn_nOfPhi alpha
  have hn_exp := nOfPhi_le_exp_neg hy₀
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
      rcases hn_exp with ⟨C, hC, hbd⟩
      refine ⟨C, hC, fun y hy ↦ ?_⟩
      rw [iteratedDeriv_zero, Real.norm_of_nonneg (nOfPhi_pos (hIci_Y hy)).le]; exact hbd y hy
    · intro j hj f hf; obtain rfl : j = 0 := Nat.le_zero.mp hj
      have hIcc_S : Icc 0 (nOfPhi alpha y₀) ⊆ S := fun x hx ↦ by
        by_cases ha : alpha = 0
        · exact Or.inl ha
        · refine Or.inr ?_
          have hM := nOfPhi_pole_pos ha hy₀
          by_cases hsign : 0 ≤ 2 * alpha - 1
          · linarith [mul_nonneg hsign hx.1]
          · nlinarith [hx.2]
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (nOfPhi_pos hy₀).le⟩
        (hf.continuousOn.mono hIcc_S).norm
      refine ⟨‖f x₀‖, norm_nonneg _, fun y hy ↦ ?_⟩
      have hy_dom : inPhiDomain alpha y := hIci_Y hy
      simpa [iteratedDeriv_zero] using hx₀ ⟨(nOfPhi_pos hy_dom).le,
        (nOfPhi_strictAntiOn alpha).antitoneOn hy₀ hy_dom hy⟩
  | succ k ih =>
    have hpart1 : ∀ j ≤ k + 1, ∃ C > 0, ∀ y, y₀ ≤ y →
        ‖iteratedDeriv j (nOfPhi alpha) y‖ ≤ C * Real.exp (-y) := by
      intro j hj; rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
      · exact ih.1 j (Nat.lt_succ_iff.mp hj_lt)
      · choose C_fn hC_fn using fun i : {i // i ≤ k} ↦ ih.1 i.1 i.2
        choose B_fn hB_fn using fun i : {i // i ≤ k} ↦
          ih.2 (k - i.1) (Nat.sub_le k i.1) (nFactor alpha) (contDiffOn_nFactor alpha)
        let Cext : ℕ → ℝ := fun i ↦ if hi : i ≤ k then ((k.choose i : ℝ) * C_fn ⟨i, hi⟩) *
          B_fn ⟨i, hi⟩ else 0
        let Csum : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), Cext i
        have hCsum_pos : 0 < Csum := by
          have hnn : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cext i := Finset.sum_nonneg fun i _ ↦ by
            dsimp [Cext]; split_ifs with hi
            · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC_fn ⟨i, hi⟩).1.le)
                (hB_fn ⟨i, hi⟩).1
            · exact le_rfl
          linarith
        refine ⟨Csum, hCsum_pos, fun y hy ↦ ?_⟩
        have hnhds : Ydom ∈ 𝓝 y := hY_open.mem_nhds (hIci_Y hy)
        have hderiv_eq : deriv (nOfPhi alpha) =ᶠ[𝓝 y]
            (nOfPhi alpha * (nFactor alpha ∘ nOfPhi alpha)) :=
          Filter.eventuallyEq_of_mem hnhds fun _ ht ↦ by
            dsimp [Pi.mul_apply, Function.comp_def]
            rw [(hasDerivAt_nOfPhi ht).deriv, nDerivRhs_eq_mul_nFactor]
        have hn_at : ContDiffAt ℝ k (nOfPhi alpha) y := (hn_smooth.contDiffAt hnhds).of_le (by simp)
        have hcomp_at : ContDiffAt ℝ k (nFactor alpha ∘ nOfPhi alpha) y :=
          (((contDiffOn_nFactor alpha).comp hn_smooth hmaps).contDiffAt hnhds).of_le (by simp)
        rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, iteratedDeriv_mul hn_at hcomp_at]
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ i ∈ Finset.range (k + 1), Cext i * Real.exp (-y) := by
              refine Finset.sum_le_sum fun i hi_mem ↦ ?_
              have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
              simp only [norm_mul, Real.norm_natCast, Cext, hi, ↓reduceDIte]
              have h1 := (hC_fn ⟨i, hi⟩).2 y hy
              have h2 := (hB_fn ⟨i, hi⟩).2 y hy
              calc (k.choose i : ℝ) * ‖iteratedDeriv i (nOfPhi alpha) y‖ *
                    ‖iteratedDeriv (k - i) (nFactor alpha ∘ nOfPhi alpha) y‖
                  ≤ (k.choose i : ℝ) * (C_fn ⟨i, hi⟩ * Real.exp (-y)) * B_fn ⟨i, hi⟩ :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                        (mul_nonneg (hC_fn ⟨i, hi⟩).1.le (Real.exp_pos _).le))
                _ = ((k.choose i : ℝ) * C_fn ⟨i, hi⟩) * B_fn ⟨i, hi⟩ * Real.exp (-y) := by ring
          _ = (∑ i ∈ Finset.range (k + 1), Cext i) * Real.exp (-y) := (Finset.sum_mul ..).symm
          _ ≤ Csum * Real.exp (-y) :=
              mul_le_mul_of_nonneg_right (by dsimp [Csum]; linarith) (Real.exp_pos (-y)).le
    refine ⟨hpart1, fun j hj f hf ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
    · exact ih.2 j (Nat.lt_succ_iff.mp hj_lt) f hf
    · have hdf : ContDiffOn ℝ ∞ (deriv f) S := hf.deriv_of_isOpen hS_open (by simp)
      choose B'_fn hB'_fn using fun i : {i // i ≤ k} ↦ ih.2 i.1 i.2 (deriv f) hdf
      choose C'_fn hC'_fn using fun i : {i // i ≤ k} ↦
        hpart1 (k - i.1 + 1) (Nat.succ_le_succ (Nat.sub_le k i.1))
      let Bext : ℕ → ℝ := fun i ↦ if hi : i ≤ k then
          (k.choose i : ℝ) * B'_fn ⟨i, hi⟩ * (C'_fn ⟨i, hi⟩ * Real.exp (-y₀)) else 0
      let Bsum : ℝ := ∑ i ∈ Finset.range (k + 1), Bext i
      have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun i _ ↦ by
        dsimp [Bext]; split_ifs with hi
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB'_fn ⟨i, hi⟩).1)
            (mul_nonneg (hC'_fn ⟨i, hi⟩).1.le (Real.exp_pos _).le)
        · exact le_rfl
      refine ⟨Bsum, hBsum_nn, fun y hy ↦ ?_⟩
      have hnhds : Ydom ∈ 𝓝 y := hY_open.mem_nhds (hIci_Y hy)
      have hderiv_eq : deriv (f ∘ nOfPhi alpha) =ᶠ[𝓝 y]
          ((deriv f ∘ nOfPhi alpha) * deriv (nOfPhi alpha)) :=
        Filter.eventuallyEq_of_mem hnhds fun t ht ↦ by
          have hft : DifferentiableAt ℝ f (nOfPhi alpha t) :=
            (hf.differentiableOn (by simp) _ (hmaps ht)).differentiableAt
              (hS_open.mem_nhds (hmaps ht))
          exact (hft.hasDerivAt.comp t (hasDerivAt_nOfPhi ht).differentiableAt.hasDerivAt).deriv
      have hcomp_at : ContDiffAt ℝ k (deriv f ∘ nOfPhi alpha) y :=
        ((hdf.comp hn_smooth hmaps).contDiffAt hnhds).of_le (by simp)
      have hderiv_at : ContDiffAt ℝ k (deriv (nOfPhi alpha)) y :=
        ((contDiffOn_iteratedDeriv_nOfPhi alpha 1).contDiffAt hnhds |>.congr_of_eventuallyEq
          (by filter_upwards with t; rw [iteratedDeriv_one])).of_le (by simp)
      rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, iteratedDeriv_mul hcomp_at hderiv_at]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi_mem ↦ ?_)
      have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      simp only [Bext, hi, ↓reduceDIte, norm_mul, Real.norm_natCast, ← iteratedDeriv_succ']
      have h1 := (hB'_fn ⟨i, hi⟩).2 y hy
      have h2 := ((hC'_fn ⟨i, hi⟩).2 y hy).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy)) (hC'_fn ⟨i, hi⟩).1.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hB'_fn ⟨i, hi⟩).1)

/-- Exponential decay bound on $[y_0, \infty)$ for every $k$-th derivative of $n(\alpha, y)$:
$\|\partial_y^k n(\alpha, y)\| \le C_k e^{-y}$ (`BPT.tex:251-258,342-383`). -/
theorem norm_iteratedDeriv_nOfPhi_le {alpha y₀ : ℝ} (hy₀ : inPhiDomain alpha y₀) (k : ℕ) :
    ∃ C > 0, ∀ y, y₀ ≤ y → ‖iteratedDeriv k (nOfPhi alpha) y‖ ≤ C * Real.exp (-y) :=
  (norm_iteratedDeriv_nOfPhi_le_and_comp_bounded hy₀ k).1 k le_rfl

end Papers.arxiv_2511_02546
