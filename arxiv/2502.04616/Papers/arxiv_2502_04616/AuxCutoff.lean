module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Bound Principle Reaction Condition, Auxiliary Cutoff Functional, and Potentials

This module formalizes the nonlinear reaction sign condition \eqref{Condi:MBP}, the stabilized
reaction bound (\ref{lem:MBP_right}), the auxiliary cutoff functional assumptions
(**A1**)--(**A2**), the concrete piecewise cubic Hermite cutoff functional $V$ in \eqref{f_cut}
with derivative bound $K = 49/24$ and Lipschitz derivative bound $L = 14$, and the double-well
\eqref{poten:dw} and Flory--Huggins \eqref{poten:fh} potentials from Sections 1, 2.1, 2.2, and 5
of `arXiv:2502.04616`.

## Main declarations

- `Papers.arxiv_2502_04616.HasSignMBP`, `Papers.arxiv_2502_04616.stabilized_reaction_bound`.
- `Papers.arxiv_2502_04616.AuxCutoffA1`, `Papers.arxiv_2502_04616.AuxCutoffA2`,
  `Papers.arxiv_2502_04616.AuxCutoffA1.abs_sub_one_le`,
  `Papers.arxiv_2502_04616.AuxCutoffA1.abs_sub_one_le_sq`.
- `Papers.arxiv_2502_04616.hermiteH1`, `Papers.arxiv_2502_04616.hermiteH2`,
  `Papers.arxiv_2502_04616.auxCutoffV`, `Papers.arxiv_2502_04616.auxCutoffV_a1`,
  `Papers.arxiv_2502_04616.auxCutoffV_a2`.
- `Papers.arxiv_2502_04616.dwPotential`, `Papers.arxiv_2502_04616.dwReaction`,
  `Papers.arxiv_2502_04616.fhPotential`, `Papers.arxiv_2502_04616.fhReaction`,
  `Papers.arxiv_2502_04616.exists_fhReaction_root_mbp`.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:141-143, 255-257`: `HasSignMBP`, `stabilized_reaction_bound`
  (\eqref{Condi:MBP}, \label{lem:MBP_right}).
- `Linear_BDF2_sESAV.AllenCahn.tex:268-293`: `AuxCutoffA1`, `AuxCutoffA2`, `hermiteH1`,
  `hermiteH2`, `auxCutoffV`, `auxCutoffV_a1`, `auxCutoffV_a2` (\eqref{f_cut}).
- `Linear_BDF2_sESAV.AllenCahn.tex:920-930`: `dwPotential`, `dwReaction`, `fhPotential`,
  `fhReaction` (\eqref{poten:dw}, \eqref{poten:fh}).
-/

public section

namespace Papers.arxiv_2502_04616

/-! ### 1. Maximum Bound Principle Reaction Sign Condition and Stabilized Bound -/

/-- The reaction sign condition for the maximum bound principle: $\beta > 0$ and
$f(\beta) \le 0 \le f(-\beta)$. -/
def HasSignMBP (f : ℝ → ℝ) (β : ℝ) : Prop := 0 < β ∧ f β ≤ 0 ∧ 0 ≤ f (-β)

/-- Definitional unfolding of `HasSignMBP`. -/
theorem hasSignMBP_def (f : ℝ → ℝ) (β : ℝ) :
    HasSignMBP f β = (0 < β ∧ f β ≤ 0 ∧ 0 ≤ f (-β)) := by rfl

@[simp]
theorem hasSignMBP_iff (f : ℝ → ℝ) (β : ℝ) :
    HasSignMBP f β ↔ 0 < β ∧ f β ≤ 0 ∧ 0 ≤ f (-β) := by exact Iff.rfl

/-- Positivity of the bound $\beta$ in `HasSignMBP`. -/
theorem HasSignMBP.pos {f : ℝ → ℝ} {β : ℝ} (h : HasSignMBP f β) : 0 < β := h.1

/-- Upper-endpoint nonpositivity $f(\beta) \le 0$ in `HasSignMBP`. -/
theorem HasSignMBP.right_nonpos {f : ℝ → ℝ} {β : ℝ} (h : HasSignMBP f β) : f β ≤ 0 := h.2.1

/-- Lower-endpoint nonnegativity $0 \le f(-\beta)$ in `HasSignMBP`. -/
theorem HasSignMBP.left_nonneg {f : ℝ → ℝ} {β : ℝ} (h : HasSignMBP f β) : 0 ≤ f (-β) := h.2.2

/-- Stabilized reaction bound: under `HasSignMBP f β`, continuity on $[-\beta, \beta]$, and
$|f'| \le \kappa$ on $(-\beta, \beta)$ with $\kappa > 0$, we have $|f(\xi) + \kappa \xi| \le
\kappa \beta$ for all $\xi \in [-\beta, \beta]$. -/
theorem stabilized_reaction_bound {f f' : ℝ → ℝ} {β κ : ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x) (hκ : 0 < κ)
    (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-β) β) :
    |f ξ + κ * ξ| ≤ κ * β := by
  have h_upper : f ξ / κ + ξ ≤ β := by
    have hfb : f β / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hMBP.right_nonpos hκ.le
    rcases eq_or_lt_of_le hξ.2 with rfl | hlt
    · linarith
    · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hcont.mono (Set.Icc_subset_Icc hξ.1 le_rfl))
        (fun x hx ↦ hderiv x (Set.Ioo_subset_Ioo hξ.1 le_rfl hx))
      have hdiv : f β - f ξ = f' c * (β - ξ) := by
        rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      have hfc : -1 ≤ f' c / κ := by
        rw [le_div_iff₀ hκ]
        linarith [(abs_le.mp (hbound c (Set.Ioo_subset_Ioo hξ.1 le_rfl hc))).1]
      have hdiv' : f β / κ - f ξ / κ = (f' c / κ) * (β - ξ) := by rw [← sub_div, hdiv]; ring
      nlinarith
  have h_lower : -β ≤ f ξ / κ + ξ := by
    have hfa : 0 ≤ f (-β) / κ := div_nonneg hMBP.left_nonneg hκ.le
    rcases eq_or_lt_of_le hξ.1 with heq | hlt
    · rw [← heq]; linarith
    · obtain ⟨d, hd, hs⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hcont.mono (Set.Icc_subset_Icc le_rfl hξ.2))
        (fun x hx ↦ hderiv x (Set.Ioo_subset_Ioo le_rfl hξ.2 hx))
      have hdiv : f ξ - f (-β) = f' d * (ξ - (-β)) := by
        rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      have hfd : -1 ≤ f' d / κ := by
        rw [le_div_iff₀ hκ]
        linarith [(abs_le.mp (hbound d (Set.Ioo_subset_Ioo le_rfl hξ.2 hd))).1]
      have hdiv' : f ξ / κ - f (-β) / κ = (f' d / κ) * (ξ - (-β)) := by rw [← sub_div, hdiv]; ring
      nlinarith
  rw [show f ξ + κ * ξ = κ * (f ξ / κ + ξ) by field_simp [hκ.ne'], abs_mul, abs_of_pos hκ]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h_lower, h_upper⟩) hκ.le

/-! ### 2. Auxiliary Cutoff Functional Assumptions (A1) and (A2) -/

/-- Assumption (**A1**) for $V : \mathbb{R} \to \mathbb{R}$: globally differentiable with
$V(1) = 1$, $V'(1) = 0$, bounded $V'$, and globally Lipschitz $V'$. -/
structure AuxCutoffA1 (V : ℝ → ℝ) : Prop where
  /-- Normalization $V(1) = 1$. -/
  val_one : V 1 = 1
  /-- Global differentiability of $V$ on $\mathbb{R}$. -/
  differentiable : Differentiable ℝ V
  /-- Critical point condition $V'(1) = 0$. -/
  deriv_one : deriv V 1 = 0
  /-- Existence of a positive global bound $K > 0$ on $|V'|$. -/
  deriv_bound : ∃ K : ℝ, 0 < K ∧ ∀ z, |deriv V z| ≤ K
  /-- Global Lipschitz continuity of $V'$ with constant $L \ge 0$. -/
  deriv_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |deriv V x - deriv V y| ≤ L * |x - y|

/-- Pointwise `HasDerivAt` for any functional satisfying (**A1**). -/
theorem AuxCutoffA1.hasDerivAt {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V) (z : ℝ) :
    HasDerivAt V (deriv V z) z := (hA1.differentiable z).hasDerivAt

/-- Global continuity of any functional satisfying (**A1**). -/
theorem AuxCutoffA1.continuous {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V) : Continuous V :=
  hA1.differentiable.continuous

/-- Global continuity of $V'$ under (**A1**), deduced from Lipschitz continuity. -/
theorem AuxCutoffA1.continuous_deriv {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V) : Continuous (deriv V) := by
  obtain ⟨L, hL, hLip⟩ := hA1.deriv_lipschitz
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |deriv V y - deriv V x| ≤ L * |y - x| := hLip y x
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- First-order approximation $|V(z) - 1| \le K |z - 1|$ given $|V'| \le K$ and (**A1**). -/
theorem AuxCutoffA1.abs_sub_one_le_of_bound {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V)
    {K : ℝ} (hK : ∀ z, |deriv V z| ≤ K) (z : ℝ) : |V z - 1| ≤ K * |z - 1| := by
  rcases lt_trichotomy z 1 with hz | rfl | hz
  · obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope V (deriv V) hz
      hA1.continuous.continuousOn (fun x _ ↦ hA1.hasDerivAt x)
    have heq : V 1 - V z = deriv V c * (1 - z) := by
      rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hz).ne']
    rw [hA1.val_one] at heq
    rw [← abs_neg (V z - 1), neg_sub, heq, abs_mul, abs_sub_comm 1 z]
    exact mul_le_mul_of_nonneg_right (hK c) (abs_nonneg _)
  · simp [hA1.val_one]
  · obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope V (deriv V) hz
      hA1.continuous.continuousOn (fun x _ ↦ hA1.hasDerivAt x)
    have heq : V z - V 1 = deriv V c * (z - 1) := by
      rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hz).ne']
    rw [hA1.val_one] at heq; rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK c) (abs_nonneg _)

/-- Existential first-order bound from (**A1**): $\exists K > 0,\ \forall z,\ |V(z)-1| \le
K|z-1|$. -/
theorem AuxCutoffA1.abs_sub_one_le {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ z, |V z - 1| ≤ K * |z - 1| := by
  obtain ⟨K, hKpos, hK⟩ := hA1.deriv_bound
  exact ⟨K, hKpos, fun z ↦ hA1.abs_sub_one_le_of_bound hK z⟩

private theorem AuxCutoffA1.abs_sub_one_le_sq_signed {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V)
    {L : ℝ} (hLip : ∀ x y, |deriv V x - deriv V y| ≤ L * |x - y|)
    {z s : ℝ} (hs : |s| ≤ 1) (hne : z ≠ 1) : s * (V z - 1) ≤ (L / 2) * (z - 1) ^ 2 := by
  let w : ℝ → ℝ := fun t ↦ (L / 2) * (t - 1) ^ 2 - s * (V t - 1)
  let w' : ℝ → ℝ := fun t ↦ L * (t - 1) - s * deriv V t
  have hw_deriv : ∀ t, HasDerivAt w (w' t) t := fun t ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ (L / 2) * (x - 1) ^ 2) (L * (t - 1)) t := by
      convert (((hasDerivAt_id t).sub_const 1).pow 2).const_mul (L / 2) using 1
      · ext x; rfl
      · dsimp; ring
    exact hq.sub (((hA1.hasDerivAt t).sub_const 1).const_mul s)
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hw1 : w 1 = 0 := by simp [w, hA1.val_one]
  rcases lt_or_gt_of_ne hne with hz | hz
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope w w' hz hw_cont.continuousOn
      (fun t _ ↦ hw_deriv t)
    have hb : |deriv V c| ≤ L * (1 - c) := by
      have h := hLip c 1
      rwa [hA1.deriv_one, sub_zero, abs_sub_comm c 1, abs_of_pos (sub_pos.mpr hc.2)] at h
    have hsb : |s * deriv V c| ≤ L * (1 - c) := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa using hb)
    have hdiff : w 1 - w z = w' c * (1 - z) := by rw [hsl, div_mul_cancel₀ _ (sub_pos.mpr hz).ne']
    have hle : w 1 - w z ≤ 0 :=
      hdiff ▸ mul_nonpos_of_nonpos_of_nonneg (by dsimp [w']; linarith [(abs_le.mp hsb).1])
        (sub_pos.mpr hz).le
    dsimp [w] at hw1 hle; linarith
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope w w' hz hw_cont.continuousOn
      (fun t _ ↦ hw_deriv t)
    have hb : |deriv V c| ≤ L * (c - 1) := by
      have h := hLip c 1
      rwa [hA1.deriv_one, sub_zero, abs_of_pos (sub_pos.mpr hc.1)] at h
    have hsb : |s * deriv V c| ≤ L * (c - 1) := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa using hb)
    have hdiff : w z - w 1 = w' c * (z - 1) := by rw [hsl, div_mul_cancel₀ _ (sub_pos.mpr hz).ne']
    have hge : 0 ≤ w z - w 1 :=
      hdiff ▸ mul_nonneg (by dsimp [w']; linarith [(abs_le.mp hsb).2]) (sub_pos.mpr hz).le
    dsimp [w] at hw1 hge; linarith

/-- Second-order approximation $|V(z) - 1| \le \frac{L}{2} |z - 1|^2$ given Lipschitz constant
$L$ for $V'$ and (**A1**). -/
theorem AuxCutoffA1.abs_sub_one_le_sq_of_lipschitz {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V)
    {L : ℝ} (hLip : ∀ x y, |deriv V x - deriv V y| ≤ L * |x - y|) (z : ℝ) :
    |V z - 1| ≤ (L / 2) * |z - 1| ^ 2 := by
  rw [sq_abs]
  by_cases hz : z = 1
  · subst hz; simp [hA1.val_one]
  · have hp := hA1.abs_sub_one_le_sq_signed hLip (s := 1) (by norm_num) hz
    have hm := hA1.abs_sub_one_le_sq_signed hLip (s := -1) (by norm_num) hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Existential second-order bound from (**A1**): $\exists L \ge 0,\ \forall z,\ |V(z)-1| \le
\frac{L}{2}|z-1|^2$. -/
theorem AuxCutoffA1.abs_sub_one_le_sq {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z, |V z - 1| ≤ (L / 2) * |z - 1| ^ 2 := by
  obtain ⟨L, hL, hLip⟩ := hA1.deriv_lipschitz
  exact ⟨L, hL, fun z ↦ hA1.abs_sub_one_le_sq_of_lipschitz hLip z⟩

/-- Combined bound from (**A1**): $\exists C > 0,\ \forall z,\ |V(z) - 1| \le C \min\{|z - 1|,
|z - 1|^2\}$. -/
theorem AuxCutoffA1.abs_sub_one_le_min {V : ℝ → ℝ} (hA1 : AuxCutoffA1 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, |V z - 1| ≤ C * min |z - 1| (|z - 1| ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ := hA1.abs_sub_one_le
  obtain ⟨L, _hL, hLip⟩ := hA1.abs_sub_one_le_sq
  refine ⟨max K (L / 2), lt_max_of_lt_left hKpos, fun z ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ (le_max_of_le_left hKpos.le)]
  exact le_min ((hK z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    ((hLip z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Assumption (**A2**) for the auxiliary cutoff functional: $0 \le V(z) \le 1$ on $\mathbb{R}$. -/
def AuxCutoffA2 (V : ℝ → ℝ) : Prop := ∀ z, 0 ≤ V z ∧ V z ≤ 1

/-- Definitional unfolding of `AuxCutoffA2`. -/
theorem auxCutoffA2_def (V : ℝ → ℝ) : AuxCutoffA2 V = ∀ z, 0 ≤ V z ∧ V z ≤ 1 := by rfl

@[simp]
theorem auxCutoffA2_iff (V : ℝ → ℝ) : AuxCutoffA2 V ↔ ∀ z, 0 ≤ V z ∧ V z ≤ 1 := by exact Iff.rfl

/-- Nonnegativity $0 \le V(z)$ from (**A2**). -/
theorem AuxCutoffA2.nonneg {V : ℝ → ℝ} (h : AuxCutoffA2 V) (z : ℝ) : 0 ≤ V z := (h z).1

/-- Upper bound $V(z) \le 1$ from (**A2**). -/
theorem AuxCutoffA2.le_one {V : ℝ → ℝ} (h : AuxCutoffA2 V) (z : ℝ) : V z ≤ 1 := (h z).2

/-! ### 3. Concrete Piecewise Cubic Hermite Cutoff Functional -/

/-- Left cubic Hermite polynomial $H_1(z) = -8 z^3 + 7 z^2$ on $(0, 1/2)$. -/
def hermiteH1 (z : ℝ) : ℝ := -8 * z ^ 3 + 7 * z ^ 2

/-- Definitional unfolding of `hermiteH1`. -/
theorem hermiteH1_def (z : ℝ) : hermiteH1 z = -8 * z ^ 3 + 7 * z ^ 2 := by rfl

/-- Right cubic Hermite polynomial $H_2(z) = 8 z^3 - 41 z^2 + 68 z - 36$ on $(3/2, 2)$. -/
def hermiteH2 (z : ℝ) : ℝ := 8 * z ^ 3 - 41 * z ^ 2 + 68 * z - 36

/-- Definitional unfolding of `hermiteH2`. -/
theorem hermiteH2_def (z : ℝ) : hermiteH2 z = 8 * z ^ 3 - 41 * z ^ 2 + 68 * z - 36 := by rfl

/-- Piecewise cubic Hermite auxiliary cutoff functional $V(z)$ defined in \eqref{f_cut}. -/
noncomputable def auxCutoffV (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 / 2 then hermiteH1 z
  else if z ≤ 3 / 2 then 2 * z - z ^ 2 else if z < 2 then hermiteH2 z else 0

/-- Definitional unfolding of `auxCutoffV`. -/
theorem auxCutoffV_def (z : ℝ) :
    auxCutoffV z = if z ≤ 0 then 0 else if z < 1 / 2 then hermiteH1 z
      else if z ≤ 3 / 2 then 2 * z - z ^ 2 else if z < 2 then hermiteH2 z else 0 := by rfl

/-- Explicit piecewise derivative $V'(z)$ of `auxCutoffV`. -/
noncomputable def auxCutoffVDeriv (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 / 2 then -24 * z ^ 2 + 14 * z
  else if z ≤ 3 / 2 then 2 - 2 * z else if z < 2 then 24 * z ^ 2 - 82 * z + 68 else 0

/-- Definitional unfolding of `auxCutoffVDeriv`. -/
theorem auxCutoffVDeriv_def (z : ℝ) :
    auxCutoffVDeriv z = if z ≤ 0 then 0 else if z < 1 / 2 then -24 * z ^ 2 + 14 * z
      else if z ≤ 3 / 2 then 2 - 2 * z else if z < 2 then 24 * z ^ 2 - 82 * z + 68 else 0 := by
  rfl

@[simp] theorem auxCutoffV_zero : auxCutoffV 0 = 0 := by rw [auxCutoffV_def]; norm_num

@[simp] theorem auxCutoffV_one : auxCutoffV 1 = 1 := by rw [auxCutoffV_def]; norm_num

@[simp] theorem auxCutoffV_two : auxCutoffV 2 = 0 := by rw [auxCutoffV_def]; norm_num

/-- Evaluation of `auxCutoffV` for $z \le 0$. -/
theorem auxCutoffV_of_nonpos {z : ℝ} (hz : z ≤ 0) : auxCutoffV z = 0 := by
  rw [auxCutoffV_def]; split_ifs; rfl

/-- Evaluation of `auxCutoffV` on $(0, 1/2)$. -/
theorem auxCutoffV_of_Ioo_zero_half {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    auxCutoffV z = hermiteH1 z := by
  rw [auxCutoffV_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `auxCutoffV` on $[1/2, 3/2]$. -/
theorem auxCutoffV_of_Icc_half_three_halves {z : ℝ} (hz1 : 1 / 2 ≤ z) (hz2 : z ≤ 3 / 2) :
    auxCutoffV z = 2 * z - z ^ 2 := by
  rw [auxCutoffV_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `auxCutoffV` on $(3/2, 2)$. -/
theorem auxCutoffV_of_Ioo_three_halves_two {z : ℝ} (hz1 : 3 / 2 < z) (hz2 : z < 2) :
    auxCutoffV z = hermiteH2 z := by
  rw [auxCutoffV_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `auxCutoffV` for $z \ge 2$. -/
theorem auxCutoffV_of_two_le {z : ℝ} (hz : 2 ≤ z) : auxCutoffV z = 0 := by
  rw [auxCutoffV_def]; split_ifs <;> first | rfl | linarith

private theorem auxCutoffVDeriv_of_nonpos {z : ℝ} (hz : z ≤ 0) : auxCutoffVDeriv z = 0 := by
  rw [auxCutoffVDeriv_def]; split_ifs; rfl

private theorem auxCutoffVDeriv_of_Ioo_zero_half {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    auxCutoffVDeriv z = -24 * z ^ 2 + 14 * z := by
  rw [auxCutoffVDeriv_def]; split_ifs <;> first | rfl | linarith

private theorem auxCutoffVDeriv_of_Icc_half_three_halves {z : ℝ}
    (hz1 : 1 / 2 ≤ z) (hz2 : z ≤ 3 / 2) : auxCutoffVDeriv z = 2 - 2 * z := by
  rw [auxCutoffVDeriv_def]; split_ifs <;> first | rfl | linarith

private theorem auxCutoffVDeriv_of_Ioo_three_halves_two {z : ℝ}
    (hz1 : 3 / 2 < z) (hz2 : z < 2) : auxCutoffVDeriv z = 24 * z ^ 2 - 82 * z + 68 := by
  rw [auxCutoffVDeriv_def]; split_ifs <;> first | rfl | linarith

private theorem auxCutoffVDeriv_of_two_le {z : ℝ} (hz : 2 ≤ z) : auxCutoffVDeriv z = 0 := by
  rw [auxCutoffVDeriv_def]; split_ifs <;> first | rfl | linarith

/-- Reflection symmetry $V(2 - z) = V(z)$ around $z = 1$. -/
theorem auxCutoffV_symm (z : ℝ) : auxCutoffV (2 - z) = auxCutoffV z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [auxCutoffV_of_nonpos hz, auxCutoffV_of_two_le (by linarith)]
  · rcases lt_or_ge z (1 / 2) with hz1 | hz1
    · rw [auxCutoffV_of_Ioo_zero_half hz hz1, auxCutoffV_of_Ioo_three_halves_two (by linarith)
        (by linarith), hermiteH1_def, hermiteH2_def]; ring
    · rcases le_or_gt z (3 / 2) with hz2 | hz2
      · rw [auxCutoffV_of_Icc_half_three_halves hz1 hz2,
          auxCutoffV_of_Icc_half_three_halves (by linarith) (by linarith)]; ring
      · rcases lt_or_ge z 2 with hz3 | hz3
        · rw [auxCutoffV_of_Ioo_three_halves_two hz2 hz3, auxCutoffV_of_Ioo_zero_half (by linarith)
            (by linarith), hermiteH1_def, hermiteH2_def]; ring
        · rw [auxCutoffV_of_two_le hz3, auxCutoffV_of_nonpos (by linarith)]

private theorem auxCutoffVDeriv_symm (z : ℝ) : auxCutoffVDeriv (2 - z) = -auxCutoffVDeriv z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [auxCutoffVDeriv_of_nonpos hz, auxCutoffVDeriv_of_two_le (by linarith), neg_zero]
  · rcases lt_or_ge z (1 / 2) with hz1 | hz1
    · rw [auxCutoffVDeriv_of_Ioo_zero_half hz hz1,
        auxCutoffVDeriv_of_Ioo_three_halves_two (by linarith) (by linarith)]; ring
    · rcases le_or_gt z (3 / 2) with hz2 | hz2
      · rw [auxCutoffVDeriv_of_Icc_half_three_halves hz1 hz2,
          auxCutoffVDeriv_of_Icc_half_three_halves (by linarith) (by linarith)]; ring
      · rcases lt_or_ge z 2 with hz3 | hz3
        · rw [auxCutoffVDeriv_of_Ioo_three_halves_two hz2 hz3,
            auxCutoffVDeriv_of_Ioo_zero_half (by linarith) (by linarith)]; ring
        · rw [auxCutoffVDeriv_of_two_le hz3, auxCutoffVDeriv_of_nonpos (by linarith), neg_zero]

private theorem hasDerivAt_piecewise {f g₁ g₂ : ℝ → ℝ} {x d : ℝ}
    (hg₁ : HasDerivAt g₁ d x) (hg₂ : HasDerivAt g₂ d x)
    (h₁ : ∀ᶠ y in nhdsWithin x (Set.Iic x), f y = g₁ y)
    (h₂ : ∀ᶠ y in nhdsWithin x (Set.Ici x), f y = g₂ y) : HasDerivAt f d x := by
  have hd₁ := hg₁.hasDerivWithinAt.congr_of_eventuallyEq h₁ (h₁.self_of_nhdsWithin (le_refl x))
  have hd₂ := hg₂.hasDerivWithinAt.congr_of_eventuallyEq h₂ (h₂.self_of_nhdsWithin (le_refl x))
  have h := hd₁.union hd₂
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h

private theorem hermiteH1_hasDerivAt (z : ℝ) : HasDerivAt hermiteH1 (-24 * z ^ 2 + 14 * z) z := by
  convert ((hasDerivAt_pow 3 z).const_mul (-8 : ℝ)).add
    ((hasDerivAt_pow 2 z).const_mul (7 : ℝ)) using 1
  · ext x; simp [hermiteH1_def]
  · ring

private theorem quad_mid_hasDerivAt (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 - 2 * z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
  convert h1.sub (hasDerivAt_pow 2 z) using 1; ring

private theorem auxCutoffV_hasDerivAt_le_one {z : ℝ} (hz : z ≤ 1) :
    HasDerivAt auxCutoffV (auxCutoffVDeriv z) z := by
  rcases lt_trichotomy z 0 with hz0 | rfl | hz0
  · rw [auxCutoffVDeriv_of_nonpos hz0.le]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hz0] with y hy; exact auxCutoffV_of_nonpos hy.le)
  · rw [auxCutoffVDeriv_of_nonpos le_rfl]
    refine hasDerivAt_piecewise (hasDerivAt_const 0 (0 : ℝ))
      (by simpa using hermiteH1_hasDerivAt 0) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact auxCutoffV_of_nonpos hy
    · have hnh : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hnh] with y hy0 hy12
      rcases eq_or_lt_of_le hy0 with rfl | hpos
      · simp [hermiteH1_def]
      · exact auxCutoffV_of_Ioo_zero_half hpos hy12
  · rcases lt_trichotomy z (1 / 2) with hz12 | rfl | hz12
    · rw [auxCutoffVDeriv_of_Ioo_zero_half hz0 hz12]
      exact (hermiteH1_hasDerivAt z).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hz0 hz12] with y hy
        exact auxCutoffV_of_Ioo_zero_half hy.1 hy.2)
    · rw [auxCutoffVDeriv_of_Icc_half_three_halves le_rfl (by norm_num)]
      have hd1 : HasDerivAt hermiteH1 (2 - 2 * (1 / 2 : ℝ)) (1 / 2) := by
        convert hermiteH1_hasDerivAt (1 / 2) using 1; norm_num
      refine hasDerivAt_piecewise hd1 (quad_mid_hasDerivAt (1 / 2)) ?_ ?_
      · have hnh : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 / 2 : ℝ) (Set.Iic (1 / 2)) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hnh] with y hy12 hy0
        rcases eq_or_lt_of_le hy12 with rfl | hlt
        · rw [auxCutoffV_of_Icc_half_three_halves le_rfl (by norm_num), hermiteH1_def]; norm_num
        · exact auxCutoffV_of_Ioo_zero_half hy0 hlt
      · have hnh : Set.Iio (3 / 2 : ℝ) ∈ nhdsWithin (1 / 2 : ℝ) (Set.Ici (1 / 2)) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hnh] with y hy12 hy32
        exact auxCutoffV_of_Icc_half_three_halves hy12 hy32.le
    · rw [auxCutoffVDeriv_of_Icc_half_three_halves hz12.le (by linarith)]
      exact (quad_mid_hasDerivAt z).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hz12 (by linarith : z < 3 / 2)] with y hy
        exact auxCutoffV_of_Icc_half_three_halves hy.1.le hy.2.le)

/-- Pointwise differentiability of `auxCutoffV` with explicit derivative `auxCutoffVDeriv`. -/
theorem auxCutoffV_hasDerivAt (z : ℝ) : HasDerivAt auxCutoffV (auxCutoffVDeriv z) z := by
  by_cases hz : z ≤ 1
  · exact auxCutoffV_hasDerivAt_le_one hz
  · convert (auxCutoffV_hasDerivAt_le_one (by linarith : 2 - z ≤ 1)).comp z
      ((hasDerivAt_id z).const_sub 2) using 1
    · ext x; exact (auxCutoffV_symm x).symm
    · rw [auxCutoffVDeriv_symm]; ring

/-- Global differentiability of `auxCutoffV`. -/
theorem auxCutoffV_differentiable : Differentiable ℝ auxCutoffV :=
  fun z ↦ (auxCutoffV_hasDerivAt z).differentiableAt

/-- Explicit formula `deriv auxCutoffV z = auxCutoffVDeriv z`. -/
theorem auxCutoffV_deriv_eq (z : ℝ) : deriv auxCutoffV z = auxCutoffVDeriv z :=
  (auxCutoffV_hasDerivAt z).deriv

private theorem auxCutoffVDeriv_abs_le_of_le_one {z : ℝ} (hz : z ≤ 1) :
    |auxCutoffVDeriv z| ≤ 49 / 24 := by
  rcases le_or_gt z 0 with h1 | h1
  · rw [auxCutoffVDeriv_of_nonpos h1]; norm_num
  · rcases lt_or_ge z (1 / 2) with h2 | h2
    · rw [auxCutoffVDeriv_of_Ioo_zero_half h1 h2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (z - 7 / 24)]⟩
    · rw [auxCutoffVDeriv_of_Icc_half_three_halves h2 (by linarith)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharp derivative bound $|V'(z)| \le 49/24$ for `auxCutoffV`. -/
theorem auxCutoffV_abs_deriv_le (z : ℝ) : |deriv auxCutoffV z| ≤ 49 / 24 := by
  rw [auxCutoffV_deriv_eq]
  by_cases hz : z ≤ 1
  · exact auxCutoffVDeriv_abs_le_of_le_one hz
  · have h := auxCutoffVDeriv_abs_le_of_le_one (by linarith : 2 - z ≤ 1)
    rwa [auxCutoffVDeriv_symm, abs_neg] at h

private theorem lipschitz_split {g : ℝ → ℝ} {L c x y : ℝ} (hx : x ≤ c) (hy : c ≤ y)
    (h1 : |g x - g c| ≤ L * |x - c|) (h2 : |g c - g y| ≤ L * |c - y|) :
    |g x - g y| ≤ L * |x - y| := by
  rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub] at h1
  rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub] at h2
  rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), neg_sub]
  calc |g x - g y| = |(g x - g c) + (g c - g y)| := by ring_nf
    _ ≤ |g x - g c| + |g c - g y| := abs_add_le _ _
    _ ≤ L * (c - x) + L * (y - c) := add_le_add h1 h2
    _ = L * (y - x) := by ring

private theorem lipschitz_glue_of {g : ℝ → ℝ} {P : ℝ → Prop} {L b : ℝ}
    (hl : ∀ x, P x → x ≤ b → ∀ y, P y → y ≤ b → |g x - g y| ≤ L * |x - y|)
    (hr : ∀ x, P x → b ≤ x → ∀ y, P y → b ≤ y → |g x - g y| ≤ L * |x - y|) (hPb : P b) :
    ∀ x, P x → ∀ y, P y → |g x - g y| ≤ L * |x - y| := by
  suffices hord : ∀ x y, P x → P y → x ≤ y → |g x - g y| ≤ L * |x - y| by
    intro x hx y hy; rcases le_total x y with h | h
    · exact hord x y hx hy h
    · rw [abs_sub_comm (g x), abs_sub_comm x y]; exact hord y x hy hx h
  intro x y hx hy hxy
  by_cases hyb : y ≤ b
  · exact hl x hx (hxy.trans hyb) y hy hyb
  · by_cases hbx : b ≤ x
    · exact hr x hx hbx y hy (hbx.trans hxy)
    · exact lipschitz_split (not_le.mp hbx).le (not_le.mp hyb).le
        (hl x hx (not_le.mp hbx).le b hPb le_rfl) (hr b hPb le_rfl y hy (not_le.mp hyb).le)

private theorem auxCutoffVDeriv_lipschitz_nonpos :
    ∀ x ≤ (0 : ℝ), ∀ y ≤ (0 : ℝ), |auxCutoffVDeriv x - auxCutoffVDeriv y| ≤ 14 * |x - y| := by
  intro x hx y hy
  rw [auxCutoffVDeriv_of_nonpos hx, auxCutoffVDeriv_of_nonpos hy, sub_self, abs_zero]; positivity

private theorem auxCutoffVDeriv_lipschitz_Icc1 :
    ∀ x, (0 : ℝ) ≤ x → x ≤ 1 / 2 → ∀ y, (0 : ℝ) ≤ y → y ≤ 1 / 2 →
      |auxCutoffVDeriv x - auxCutoffVDeriv y| ≤ 14 * |x - y| := by
  have hval : ∀ z, (0 : ℝ) ≤ z → z ≤ 1 / 2 → auxCutoffVDeriv z = -24 * z ^ 2 + 14 * z := by
    intro z hz1 hz2
    rcases eq_or_lt_of_le hz1 with rfl | hz0
    · rw [auxCutoffVDeriv_of_nonpos le_rfl]; norm_num
    · rcases eq_or_lt_of_le hz2 with rfl | hz12
      · rw [auxCutoffVDeriv_of_Icc_half_three_halves le_rfl (by norm_num)]; norm_num
      · exact auxCutoffVDeriv_of_Ioo_zero_half hz0 hz12
  intro x hx1 hx2 y hy1 hy2
  rw [hval x hx1 hx2, hval y hy1 hy2,
    show (-24 * x ^ 2 + 14 * x) - (-24 * y ^ 2 + 14 * y) = (14 - 24 * (x + y)) * (x - y) by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

private theorem auxCutoffVDeriv_lipschitz_Icc2 :
    ∀ x, (1 / 2 : ℝ) ≤ x → x ≤ 3 / 2 → ∀ y, (1 / 2 : ℝ) ≤ y → y ≤ 3 / 2 →
      |auxCutoffVDeriv x - auxCutoffVDeriv y| ≤ 14 * |x - y| := by
  intro x hx1 hx2 y hy1 hy2
  rw [auxCutoffVDeriv_of_Icc_half_three_halves hx1 hx2,
    auxCutoffVDeriv_of_Icc_half_three_halves hy1 hy2,
    show (2 - 2 * x) - (2 - 2 * y) = (-2) * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

private theorem auxCutoffVDeriv_symm_lipschitz {x y : ℝ}
    (h : |auxCutoffVDeriv (2 - x) - auxCutoffVDeriv (2 - y)| ≤ 14 * |(2 - x) - (2 - y)|) :
    |auxCutoffVDeriv x - auxCutoffVDeriv y| ≤ 14 * |x - y| := by
  rw [auxCutoffVDeriv_symm, auxCutoffVDeriv_symm,
    show -auxCutoffVDeriv x - -auxCutoffVDeriv y = -(auxCutoffVDeriv x - auxCutoffVDeriv y) by
      ring, abs_neg, show (2 - x) - (2 - y) = -(x - y) by ring, abs_neg] at h
  exact h

/-- Global Lipschitz bound $|V'(x) - V'(y)| \le 14 |x - y|$ for `auxCutoffV`. -/
theorem auxCutoffV_deriv_lipschitz (x y : ℝ) :
    |deriv auxCutoffV x - deriv auxCutoffV y| ≤ 14 * |x - y| := by
  rw [auxCutoffV_deriv_eq, auxCutoffV_deriv_eq]
  have hIcc3 : ∀ a, (3 / 2 : ℝ) ≤ a → a ≤ 2 → ∀ b, (3 / 2 : ℝ) ≤ b → b ≤ 2 →
      |auxCutoffVDeriv a - auxCutoffVDeriv b| ≤ 14 * |a - b| := fun a ha1 ha2 b hb1 hb2 ↦
    auxCutoffVDeriv_symm_lipschitz (auxCutoffVDeriv_lipschitz_Icc1
      (2 - a) (by linarith) (by linarith) (2 - b) (by linarith) (by linarith))
  have hTwo : ∀ a, (2 : ℝ) ≤ a → ∀ b, (2 : ℝ) ≤ b →
      |auxCutoffVDeriv a - auxCutoffVDeriv b| ≤ 14 * |a - b| := fun a ha b hb ↦
    auxCutoffVDeriv_symm_lipschitz
      (auxCutoffVDeriv_lipschitz_nonpos (2 - a) (by linarith) (2 - b) (by linarith))
  refine lipschitz_glue_of (P := fun _ ↦ True) (fun a _ ha b _ hb ↦
    auxCutoffVDeriv_lipschitz_nonpos a ha b hb) (fun a _ ha b _ hb ↦
    lipschitz_glue_of (P := (0 ≤ ·)) auxCutoffVDeriv_lipschitz_Icc1 (fun c _ hc d _ hd ↦
    lipschitz_glue_of (P := (1 / 2 ≤ ·)) auxCutoffVDeriv_lipschitz_Icc2 (fun u _ hu v _ hv ↦
    lipschitz_glue_of (P := (3 / 2 ≤ ·)) hIcc3 (fun s _ hs t _ ht ↦ hTwo s hs t ht)
    (by norm_num) u hu v hv) (by norm_num) c hc d hd) (by norm_num) a ha b hb)
    trivial x trivial y trivial

/-- The concrete piecewise cubic Hermite functional `auxCutoffV` satisfies (**A1**). -/
theorem auxCutoffV_a1 : AuxCutoffA1 auxCutoffV where
  val_one := auxCutoffV_one
  differentiable := auxCutoffV_differentiable
  deriv_one := by
    rw [auxCutoffV_deriv_eq, auxCutoffVDeriv_of_Icc_half_three_halves (by norm_num) (by norm_num)]
    norm_num
  deriv_bound := ⟨49 / 24, by norm_num, auxCutoffV_abs_deriv_le⟩
  deriv_lipschitz := ⟨14, by norm_num, auxCutoffV_deriv_lipschitz⟩

private theorem auxCutoffV_bounds_le_one {z : ℝ} (hz : z ≤ 1) :
    0 ≤ auxCutoffV z ∧ auxCutoffV z ≤ 1 := by
  rcases le_or_gt z 0 with h1 | h1
  · rw [auxCutoffV_of_nonpos h1]; norm_num
  · rcases lt_or_ge z (1 / 2) with h2 | h2
    · rw [auxCutoffV_of_Ioo_zero_half h1 h2, hermiteH1_def]
      have hlt : 4 * z ^ 2 < 2 * z := by nlinarith
      have hfac : 3 / 4 - (-8 * z ^ 3 + 7 * z ^ 2) =
          (1 / 2 - z) * (3 / 2 + 3 * z - 8 * z ^ 2) := by ring
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [auxCutoffV_of_Icc_half_three_halves h2 (by linarith)]
      constructor <;> nlinarith [sq_nonneg (z - 1)]

/-- The concrete piecewise cubic Hermite functional `auxCutoffV` satisfies (**A2**). -/
theorem auxCutoffV_a2 : AuxCutoffA2 auxCutoffV := by
  rw [auxCutoffA2_iff]
  intro z
  by_cases hz : z ≤ 1
  · exact auxCutoffV_bounds_le_one hz
  · rw [← auxCutoffV_symm]; exact auxCutoffV_bounds_le_one (by linarith)

/-! ### 4. Double-Well and Flory--Huggins Potentials -/

/-- Double-well potential $F(\phi) = \frac{1}{4}(\phi^2 - 1)^2$ in \eqref{poten:dw}. -/
noncomputable def dwPotential (x : ℝ) : ℝ := (1 / 4) * (x ^ 2 - 1) ^ 2

/-- Definitional unfolding of `dwPotential`. -/
theorem dwPotential_def (x : ℝ) : dwPotential x = (1 / 4) * (x ^ 2 - 1) ^ 2 := by rfl

/-- Double-well reaction function $f(\phi) = -F'(\phi) = \phi - \phi^3$. -/
def dwReaction (x : ℝ) : ℝ := x - x ^ 3

/-- Definitional unfolding of `dwReaction`. -/
theorem dwReaction_def (x : ℝ) : dwReaction x = x - x ^ 3 := by rfl

/-- Nonnegativity of the double-well potential. -/
theorem dwPotential_nonneg (x : ℝ) : 0 ≤ dwPotential x := by rw [dwPotential_def]; positivity

/-- Derivative identity $F'(x) = -f(x)$ for the double-well potential. -/
theorem dwPotential_hasDerivAt (x : ℝ) : HasDerivAt dwPotential (-dwReaction x) x := by
  convert (((hasDerivAt_pow 2 x).sub_const 1).pow 2).const_mul (1 / 4 : ℝ) using 1
  · ext t; simp [dwPotential_def]
  · rw [dwReaction_def]; ring

/-- Derivative identity $f'(x) = 1 - 3 x^2$ for the double-well reaction. -/
theorem dwReaction_hasDerivAt (x : ℝ) : HasDerivAt dwReaction (1 - 3 * x ^ 2) x := by
  convert (hasDerivAt_id x).sub (hasDerivAt_pow 3 x) using 1
  ext t; simp [dwReaction_def]

/-- The double-well reaction satisfies `HasSignMBP` with bound $\beta = 1$. -/
theorem dwReaction_hasSignMBP : HasSignMBP dwReaction 1 := by
  rw [hasSignMBP_iff, dwReaction_def, dwReaction_def]; norm_num

/-- Sharp derivative bound $|f'(x)| = |1 - 3x^2| \le 2$ on $[-1, 1]$ for the double-well
reaction. -/
theorem dwReaction_deriv_bound {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |1 - 3 * x ^ 2| ≤ 2 := by
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Stabilized double-well reaction bound $|(\xi - \xi^3) + 2\xi| \le 2$ for $\xi \in [-1, 1]$. -/
theorem dwReaction_stabilized_bound {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    |dwReaction ξ + 2 * ξ| ≤ 2 * 1 :=
  stabilized_reaction_bound dwReaction_hasSignMBP
    (continuous_iff_continuousAt.mpr fun t ↦ (dwReaction_hasDerivAt t).continuousAt).continuousOn
    (fun x _ ↦ dwReaction_hasDerivAt x) (by norm_num)
    (fun x hx ↦ dwReaction_deriv_bound (Set.Ioo_subset_Icc_self hx)) hξ

/-- Flory--Huggins potential
$F(\phi) = \frac{\theta}{2}[(1+\phi)\ln(1+\phi)+(1-\phi)\ln(1-\phi)] - \frac{\theta_c}{2}\phi^2$
in \eqref{poten:fh}. -/
noncomputable def fhPotential (θ θc x : ℝ) : ℝ :=
  (θ / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) - (θc / 2) * x ^ 2

/-- Definitional unfolding of `fhPotential`. -/
theorem fhPotential_def (θ θc x : ℝ) :
    fhPotential θ θc x =
      (θ / 2) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) -
        (θc / 2) * x ^ 2 := by rfl

/-- Flory--Huggins reaction $f(\phi) = -F'(\phi) = \frac{\theta}{2}\ln\frac{1-\phi}{1+\phi}
+ \theta_c \phi$. -/
noncomputable def fhReaction (θ θc x : ℝ) : ℝ :=
  (θ / 2) * Real.log ((1 - x) / (1 + x)) + θc * x

/-- Definitional unfolding of `fhReaction`. -/
theorem fhReaction_def (θ θc x : ℝ) :
    fhReaction θ θc x = (θ / 2) * Real.log ((1 - x) / (1 + x)) + θc * x := by rfl

/-- Derivative identity $F'(x) = -f(x)$ for the Flory--Huggins potential when $|x| < 1$. -/
theorem fhPotential_hasDerivAt (θ θc : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fhPotential θ θc) (-fhReaction θ θc x) x := by
  have hx_lt := abs_lt.mp hx
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have hd_p : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hd_m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  convert (((hd_p.mul (hd_p.log h1px.ne')).add (hd_m.mul (hd_m.log h1mx.ne'))).const_mul
    (θ / 2)).sub ((hasDerivAt_pow 2 x).const_mul (θc / 2)) using 1
  · ext t; simp [fhPotential_def]
  · rw [fhReaction_def, Real.log_div h1mx.ne' h1px.ne']
    field_simp [h1px.ne', h1mx.ne']; ring

/-- Derivative identity $f'(x) = \theta_c - \frac{\theta}{1 - x^2}$ for the Flory--Huggins
reaction when $|x| < 1$. -/
theorem fhReaction_hasDerivAt (θ θc : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fhReaction θ θc) (θc - θ / (1 - x ^ 2)) x := by
  have hx_lt := abs_lt.mp hx
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have hd_p : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hd_m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hd_div : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 + t))
      (((-1) * (1 + x) - (1 - x) * 1) / (1 + x) ^ 2) x := hd_m.div hd_p h1px.ne'
  have hd_log := hd_div.log (div_pos h1mx h1px).ne'
  have hd_lin : HasDerivAt (fun t : ℝ ↦ θc * t) θc x := by
    simpa using (hasDerivAt_id x).const_mul θc
  convert (hd_log.const_mul (θ / 2)).add hd_lin using 1
  · ext t; simp [fhReaction_def]
  · have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1px.ne', h1mx.ne', h1mx2]; ring

/-- Odd symmetry $f(-x) = -f(x)$ of the Flory--Huggins reaction. -/
theorem fhReaction_neg (θ θc x : ℝ) : fhReaction θ θc (-x) = -fhReaction θ θc x := by
  rw [fhReaction_def, fhReaction_def]
  rw [show (1 - -x) / (1 + -x) = ((1 - x) / (1 + x))⁻¹ by rw [inv_div]; ring_nf, Real.log_inv]
  ring

/-- Continuity of the Flory--Huggins reaction on $[-\beta, \beta]$ for $\beta < 1$. -/
theorem fhReaction_continuousOn (θ θc : ℝ) {β : ℝ} (hβ : β < 1) :
    ContinuousOn (fhReaction θ θc) (Set.Icc (-β) β) := fun x hx ↦
  (fhReaction_hasDerivAt θ θc (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt
    |>.continuousWithinAt

/-- Explicit derivative bound for the Flory--Huggins reaction on $[-\beta, \beta]$ when
$0 < \theta$, $0 < \theta_c$, and $0 < \beta < 1$. -/
theorem fhReaction_deriv_bound {θ θc β : ℝ} (hθ : 0 < θ) (hθc : 0 < θc)
    (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    |θc - θ / (1 - x ^ 2)| ≤ θc + θ / (1 - β ^ 2) := by
  have hx2_le : x ^ 2 ≤ β ^ 2 := by rw [sq_le_sq, abs_of_pos hβ0]; exact abs_le.mpr hx
  have h1mβ2 : 0 < 1 - β ^ 2 := by nlinarith
  have h1mx2 : 0 < 1 - x ^ 2 := by linarith
  have hfrac_pos : 0 < θ / (1 - x ^ 2) := div_pos hθ h1mx2
  have hfrac_le : θ / (1 - x ^ 2) ≤ θ / (1 - β ^ 2) :=
    div_le_div_of_nonneg_left hθ.le h1mβ2 (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Existence of a positive root $\beta \in (0, 1)$ of the Flory--Huggins reaction with
`HasSignMBP (fhReaction θ θc) β` whenever $0 < \theta < \theta_c$. -/
theorem exists_fhReaction_root_mbp {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, fhReaction θ θc β = 0 ∧ HasSignMBP (fhReaction θ θc) β := by
  have hθc_pos : 0 < θc := hθ.trans hθc
  let a : ℝ := (θc - θ) / (2 * θc)
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hθc) (by linarith)
  have ha_lt_half : a < 1 / 2 := by
    dsimp [a]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have ha_val_pos : 0 < fhReaction θ θc a := by
    have h1ma : 0 < 1 - a := by linarith
    have hlog_ge : -(2 * a / (1 - a)) ≤ Real.log ((1 - a) / (1 + a)) := by
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + a) h1ma)
      rw [show (1 - a) / (1 + a) = ((1 + a) / (1 - a))⁻¹ by rw [inv_div], Real.log_inv]
      have heq : (1 + a) / (1 - a) - 1 = 2 * a / (1 - a) := by field_simp [h1ma.ne']; ring
      linarith
    have hdiff_pos : 0 < θc - θ / (1 - a) := by
      rw [show 1 - a = (θc + θ) / (2 * θc) by dsimp [a]; field_simp [hθc_pos.ne']; ring,
        sub_pos, div_lt_iff₀ (div_pos (by linarith) (by linarith)),
        mul_div_assoc', lt_div_iff₀ (by linarith)]
      nlinarith
    rw [fhReaction_def]
    have h1 : -(θ * a / (1 - a)) ≤ (θ / 2) * Real.log ((1 - a) / (1 + a)) :=
      calc -(θ * a / (1 - a)) = (θ / 2) * -(2 * a / (1 - a)) := by ring
        _ ≤ (θ / 2) * Real.log ((1 - a) / (1 + a)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by linarith)
    linarith [mul_pos ha_pos hdiff_pos,
      show a * (θc - θ / (1 - a)) = -(θ * a / (1 - a)) + θc * a by ring]
  let E : ℝ := Real.exp (2 * θc / θ) + 1
  let b0 : ℝ := (E - 1) / (E + 1)
  let b : ℝ := max ((a + 1) / 2) b0
  have hE_gt2 : 2 < E := by
    have : 1 < Real.exp (2 * θc / θ) := Real.one_lt_exp_iff.mpr (div_pos (by linarith) hθ)
    dsimp [E]; linarith
  have hab_lt : a < b := lt_max_of_lt_left (by linarith)
  have hb_lt1 : b < 1 :=
    max_lt (by linarith) (by dsimp [b0]; rw [div_lt_one (by linarith)]; linarith)
  have hb_val_neg : fhReaction θ θc b < 0 := by
    have h1mb : 0 < 1 - b := by linarith
    have h1mb0 : 0 < 1 - b0 := by dsimp [b0]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hratio_ge : E ≤ (1 + b) / (1 - b) := by
      have hE_eq : E = (1 + b0) / (1 - b0) := by
        dsimp [b0]; field_simp [(by linarith : E + 1 ≠ 0)]; ring
      rw [hE_eq, div_le_div_iff₀ h1mb0 h1mb]; nlinarith [le_max_right ((a + 1) / 2) b0]
    have hlog_gt : 2 * θc / θ < Real.log ((1 + b) / (1 - b)) :=
      (Real.lt_log_iff_exp_lt (div_pos (by linarith : 0 < 1 + b) h1mb)).mpr
        (by dsimp [E] at hratio_ge; linarith)
    have hlog_lt : Real.log ((1 - b) / (1 + b)) < -(2 * θc * b / θ) := by
      rw [show (1 - b) / (1 + b) = ((1 + b) / (1 - b))⁻¹ by rw [inv_div], Real.log_inv]
      linarith [div_lt_div_of_pos_right (by nlinarith : 2 * θc * b < 2 * θc) hθ]
    rw [fhReaction_def]
    have h1 : (θ / 2) * Real.log ((1 - b) / (1 + b)) < -(θc * b) :=
      calc (θ / 2) * Real.log ((1 - b) / (1 + b))
          < (θ / 2) * -(2 * θc * b / θ) := mul_lt_mul_of_pos_left hlog_lt (by linarith)
        _ = -(θc * b) := by field_simp [hθ.ne']
    linarith
  obtain ⟨β, hβ_mem, hβ_zero⟩ := intermediate_value_Icc' hab_lt.le
    ((fhReaction_continuousOn θ θc hb_lt1).mono
      (Set.Icc_subset_Icc (by linarith : -b ≤ a) le_rfl)) ⟨hb_val_neg.le, ha_val_pos.le⟩
  refine ⟨β, ⟨ha_pos.trans_le hβ_mem.1, hβ_mem.2.trans_lt hb_lt1⟩, hβ_zero, ?_⟩
  rw [hasSignMBP_iff]
  exact ⟨ha_pos.trans_le hβ_mem.1, hβ_zero.le, by rw [fhReaction_neg, hβ_zero, neg_zero]⟩

end Papers.arxiv_2502_04616
