module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhu, Xian Yu, Yu-Li Huang,
   "Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and
   Multi-Modal Uncertainty", arXiv:2510.10953, https://arxiv.org/abs/2510.10953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_10953.ClosedFormInner
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Section 3.1 Convex Optimality, Subgradients, and Dichotomy (`arXiv:2510.10953`)

Convexity and KKT optimality on $[0, T]$ for the $\rho = 0$ group problem (`thm:convexity`),
piecewise endpoint/breakpoint/kink optimality dichotomy, and a compiling counterexample showing a
nondifferentiable piece-5 kink minimizer for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **$\rho = 0$ group objective**: `nominalGroupProb`, `rhoZeroGroupCost`, `rhoZeroClosedFormCost`,
  `groupWorstCaseCost_rho_zero`, `rhoZeroGroupCost_Ici_eq_closedForm`,
  `convexOn_rhoZeroGroupCost`, `convexOn_rhoZeroClosedFormCost_Ici`.
- **1D convex KKT & Theorem 4 (`thm:convexity`)**: `mem_normalCone_Icc_iff`,
  `erealSubdifferential_coe_eq_Icc`, `derivWithin_sum_convex`,
  `isMinOn_Icc_iff_zero_mem_erealSubdifferential_add_normalCone`, `thm_convexity_kkt`,
  `thm_convexity_dichotomy`, `piece5_kink_not_differentiable_minimizer_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1 (`\label{sec:pl known}`, `\label{thm:convexity}`, lines 555–599).
- Appendix A.4 (`\label{pf:convexity}` area, lines 4192–4222).

## Formalization notes

In Theorem `\ref{thm:convexity}` (lines 564–566) and Appendix A.4 (lines 4207–4209), the text
claims that every piece $f_{li}$ is differentiable on $\mathcal{T}_{li}$ and that any non-endpoint
minimizer is a differentiable stationary point. When $s_l = (\sigma_l^2 - m_l^2)/(\sigma_l^2 +
m_l^2)$, `innerPiece5` has a nondifferentiable kink at $t = m_l + m_l(1+s_l)/(1-s_l) > b_{l4}$
that can attain the unique global minimum (`piece5_kink_not_differentiable_minimizer_witness`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2510_10953

/-! ### 1. Nominal Group Probabilities and the $\rho = 0$ Objective -/

section RhoZeroObjective

/-- Conditional nominal mode probability $p_l = x_l \hat{p}_l / \sum_k x_k \hat{p}_k$. -/
noncomputable def nominalGroupProb {L : ℕ} (pHat : Fin L → ℝ) (x : Fin L → Bool)
    (l : Fin L) : ℝ :=
  boolIndicator (x l) * pHat l / ∑ k : Fin L, boolIndicator (x k) * pHat k

/-- Definitional equation for `nominalGroupProb`. -/
lemma nominalGroupProb_def {L : ℕ} (pHat : Fin L → ℝ) (x : Fin L → Bool) (l : Fin L) :
    nominalGroupProb pHat x l =
      boolIndicator (x l) * pHat l / ∑ k : Fin L, boolIndicator (x k) * pHat k := by
  unfold nominalGroupProb; rfl

/-- Evaluation lemma for `nominalGroupProb`. -/
@[simp, grind =] lemma nominalGroupProb_apply {L : ℕ} (pHat : Fin L → ℝ) (x : Fin L → Bool)
    (l : Fin L) :
    nominalGroupProb pHat x l =
      boolIndicator (x l) * pHat l / ∑ k : Fin L, boolIndicator (x k) * pHat k :=
  nominalGroupProb_def pHat x l

/-- Nonnegativity of `nominalGroupProb` when `pHat ≥ 0`. -/
theorem nominalGroupProb_nonneg {L : ℕ} {pHat : Fin L → ℝ} (hpHat : ∀ l, 0 ≤ pHat l)
    (x : Fin L → Bool) (l : Fin L) : 0 ≤ nominalGroupProb pHat x l := by
  rw [nominalGroupProb_def]
  exact div_nonneg (mul_nonneg (boolIndicator_nonneg _) (hpHat l))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (boolIndicator_nonneg _) (hpHat k))

/-- `nominalGroupProb` vanishes on unassigned modes `x l = false`. -/
theorem nominalGroupProb_eq_zero_of_false {L : ℕ} (pHat : Fin L → ℝ) {x : Fin L → Bool}
    {l : Fin L} (hl : x l = false) : nominalGroupProb pHat x l = 0 := by
  rw [nominalGroupProb_def, hl]; simp

/-- Normalization $\sum_l p_l = 1$ when the group weight sum is positive. -/
theorem sum_nominalGroupProb {L : ℕ} {pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k) :
    ∑ l : Fin L, nominalGroupProb pHat x l = 1 := by
  simp_rw [nominalGroupProb_def, ← Finset.sum_div]
  exact div_self hS.ne'

/-- Positivity of $\sum_k x_k \hat{p}_k$ implies existence of an active mode `x l = true`. -/
theorem exists_true_of_sum_nominal_pos {L : ℕ} {pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k) : ∃ l : Fin L, x l = true := by
  by_contra hall; push Not at hall
  have h0 : ∑ k : Fin L, boolIndicator (x k) * pHat k = 0 := Finset.sum_eq_zero fun k _ ↦ by
    simp [Bool.eq_false_iff.mpr (hall k)]
  linarith

/-- Group worst-case objective $\Pi(t_g) = \sum_l p_l \Pi_l(t_g)$ at $\rho = 0$. -/
noncomputable def rhoZeroGroupCost {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) (b q t : ℝ) : ℝ :=
  ∑ l : Fin L, nominalGroupProb pHat x l * innerModeCost Ξ (m l) (σ l) (s l) b q t

/-- Definitional equation for `rhoZeroGroupCost`. -/
lemma rhoZeroGroupCost_def {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (b q t : ℝ) :
    rhoZeroGroupCost Ξ m σ s pHat x b q t =
      ∑ l : Fin L, nominalGroupProb pHat x l * innerModeCost Ξ (m l) (σ l) (s l) b q t := by
  unfold rhoZeroGroupCost; rfl

/-- Evaluation lemma for `rhoZeroGroupCost`. -/
@[simp, grind =] lemma rhoZeroGroupCost_apply {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) (b q t : ℝ) :
    rhoZeroGroupCost Ξ m σ s pHat x b q t =
      ∑ l : Fin L, nominalGroupProb pHat x l * innerModeCost Ξ (m l) (σ l) (s l) b q t :=
  rhoZeroGroupCost_def Ξ m σ s pHat x b q t

/-- Closed-form $\rho = 0$ group objective $\sum_l p_l \Pi_l^{\mathrm{cf}}(t_g)$ on $[0, \infty)$.
-/
noncomputable def rhoZeroClosedFormCost {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (b q t : ℝ) : ℝ :=
  ∑ l : Fin L, nominalGroupProb pHat x l * closedFormInnerCost (m l) (σ l) (s l) b q t

/-- Definitional equation for `rhoZeroClosedFormCost`. -/
lemma rhoZeroClosedFormCost_def {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (b q t : ℝ) :
    rhoZeroClosedFormCost m σ s pHat x b q t =
      ∑ l : Fin L, nominalGroupProb pHat x l *
        closedFormInnerCost (m l) (σ l) (s l) b q t := by
  unfold rhoZeroClosedFormCost; rfl

/-- Evaluation lemma for `rhoZeroClosedFormCost`. -/
@[simp, grind =] lemma rhoZeroClosedFormCost_apply {L : ℕ} (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) (b q t : ℝ) :
    rhoZeroClosedFormCost m σ s pHat x b q t =
      ∑ l : Fin L, nominalGroupProb pHat x l *
        closedFormInnerCost (m l) (σ l) (s l) b q t :=
  rhoZeroClosedFormCost_def m σ s pHat x b q t

/-- Exact reduction $\Omega_g(t_g) = \Pi(t_g)$ when $\rho = 0$ and $y_g = 1$. -/
theorem groupWorstCaseCost_rho_zero {L : ℕ} (Ξ : Set ℝ) (m σ s : Fin L → ℝ)
    {pHat : Fin L → ℝ} {x : Fin L → Bool} (hpHat : ∀ l, 0 ≤ pHat l)
    (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k) (b q t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l)) (boolIndicator true) 0 b q t =
      rhoZeroGroupCost Ξ m σ s pHat x b q t := by
  rw [groupWorstCaseCost_def, show boolIndicator true = 1 from rfl,
    modeVariationSet_rho_zero_eq_singleton hpHat (fun _ ↦ boolIndicator_eq_zero_or_one _) hS,
    Set.image_singleton, csSup_singleton, rhoZeroGroupCost_def]
  rfl

/-- Agreement between `rhoZeroGroupCost (Set.Ici 0)` and `rhoZeroClosedFormCost` on `[0, ∞)`. -/
theorem rhoZeroGroupCost_Ici_eq_closedForm {L : ℕ} {m σ s pHat : Fin L → ℝ}
    {x : Fin L → Bool} (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q t : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t =
      rhoZeroClosedFormCost m σ s pHat x b q t := by
  rw [rhoZeroGroupCost_def, rhoZeroClosedFormCost_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases hl : x l
  · simp [hl]
  · rw [innerModeCost_eq_closedForm_Ici (hfeas l hl) hb hq ht]

private lemma convexOn_finset_sum {ι : Type*} (S : Finset ι) {s : Set ℝ} (hs : Convex ℝ s)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun t ↦ ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | @insert i S hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    convert hf.1.add (ih hf.2) using 1
    ext t; simp [Finset.sum_insert hi]

/-- Convexity of `rhoZeroGroupCost` on `Set.univ` whenever `0 ≤ pHat`, `0 ≤ b, q`, and active
modes have nonempty ambiguity sets. -/
theorem convexOn_rhoZeroGroupCost {L : ℕ} {Ξ : Set ℝ} {m σ s pHat : Fin L → ℝ}
    {x : Fin L → Bool} (hpHat : ∀ l, 0 ≤ pHat l) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hU : ∀ l, x l = true → (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    ConvexOn ℝ Set.univ (rhoZeroGroupCost Ξ m σ s pHat x b q) := by
  have hterm : ∀ l : Fin L, ConvexOn ℝ Set.univ
      (fun t ↦ nominalGroupProb pHat x l * innerModeCost Ξ (m l) (σ l) (s l) b q t) := fun l ↦ by
    cases hl : x l
    · simp only [nominalGroupProb_eq_zero_of_false pHat hl, zero_mul]
      exact convexOn_const 0 convex_univ
    · exact (convexOn_innerModeCost hb hq (hU l hl)).smul
        (nominalGroupProb_nonneg hpHat x l)
  rw [show rhoZeroGroupCost Ξ m σ s pHat x b q = fun t ↦
      ∑ l : Fin L, nominalGroupProb pHat x l * innerModeCost Ξ (m l) (σ l) (s l) b q t by
    ext t; rw [rhoZeroGroupCost_def]]
  exact convexOn_finset_sum Finset.univ convex_univ fun l _ ↦ hterm l

/-- Convexity of `rhoZeroClosedFormCost` on `[0, ∞)` under Assumption 1 for active modes. -/
theorem convexOn_rhoZeroClosedFormCost_Ici {L : ℕ} {m σ s pHat : Fin L → ℝ}
    {x : Fin L → Bool} (hpHat : ∀ l, 0 ≤ pHat l) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l)) :
    ConvexOn ℝ (Set.Ici 0) (rhoZeroClosedFormCost m σ s pHat x b q) := by
  have hterm : ∀ l : Fin L, ConvexOn ℝ (Set.Ici 0)
      (fun t ↦ nominalGroupProb pHat x l * closedFormInnerCost (m l) (σ l) (s l) b q t) :=
    fun l ↦ by
    cases hl : x l
    · simp only [nominalGroupProb_eq_zero_of_false pHat hl, zero_mul]
      exact convexOn_const 0 (convex_Ici 0)
    · exact (convexOn_closedFormInnerCost_Ici (hfeas l hl) hb hq).smul
        (nominalGroupProb_nonneg hpHat x l)
  rw [show rhoZeroClosedFormCost m σ s pHat x b q = fun t ↦
      ∑ l : Fin L, nominalGroupProb pHat x l * closedFormInnerCost (m l) (σ l) (s l) b q t by
    ext t; rw [rhoZeroClosedFormCost_def]]
  exact convexOn_finset_sum Finset.univ (convex_Ici 0) fun l _ ↦ hterm l

end RhoZeroObjective

/-! ### 2. 1D Convex KKT Condition and Theorem `thm:convexity` -/

section SubgradientAndConvexity

private lemma inner_real_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  simp [mul_comm]

/-- Explicit description of `Optimization.normalCone (Set.Icc (0 : ℝ) T) x` matching Appendix A.4.
-/
theorem mem_normalCone_Icc_iff {T x v : ℝ} (hT : 0 ≤ T) :
    v ∈ Optimization.normalCone (Set.Icc (0 : ℝ) T) x ↔
      x ∈ Set.Icc (0 : ℝ) T ∧
        ((x = 0 ∧ T = 0) ∨ (x = 0 ∧ 0 < T ∧ v ≤ 0) ∨ (x = T ∧ 0 < T ∧ 0 ≤ v) ∨
          (x ∈ Set.Ioo 0 T ∧ v = 0)) := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hcases⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact Or.inl ⟨le_antisymm hx.2 hx.1, rfl⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · refine Or.inr (Or.inl ⟨rfl, hT_pos, ?_⟩)
        have h := hle T ⟨hT, le_rfl⟩
        rw [inner_real_eq_mul, sub_zero] at h
        exact nonpos_of_mul_nonpos_left h hT_pos
      · rcases eq_or_lt_of_le hx.2 with rfl | hxT
        · refine Or.inr (Or.inr (Or.inl ⟨rfl, hT_pos, ?_⟩))
          have h := hle 0 ⟨le_rfl, hT⟩
          rw [inner_real_eq_mul, zero_sub, mul_neg, neg_nonpos] at h
          exact nonneg_of_mul_nonneg_left h hT_pos
        · refine Or.inr (Or.inr (Or.inr ⟨⟨hx0, hxT⟩, ?_⟩))
          have h0 := hle 0 ⟨le_rfl, hT⟩
          have h1 := hle T ⟨hT, le_rfl⟩
          rw [inner_real_eq_mul, zero_sub, mul_neg, neg_nonpos] at h0
          rw [inner_real_eq_mul] at h1
          exact le_antisymm (nonpos_of_mul_nonpos_left h1 (sub_pos.mpr hxT))
            (nonneg_of_mul_nonneg_left h0 hx0)
  · rw [inner_real_eq_mul]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, _, hv⟩ | ⟨rfl, _, hv⟩ | ⟨_, rfl⟩
    · have : y = 0 := le_antisymm hy.2 hy.1; subst this; norm_num
    · exact mul_nonpos_of_nonpos_of_nonneg hv (by linarith [hy.1])
    · exact mul_nonpos_of_nonneg_of_nonpos hv (by linarith [hy.2])
    · norm_num

/-- Closed-interval subdifferential $\partial f(x) = [f'_-(x), f'_+(x)]$ for convex `f : ℝ → ℝ`. -/
theorem erealSubdifferential_coe_eq_Icc {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    Optimization.erealSubdifferential (fun t ↦ (f t : EReal)) x =
      Set.Icc (derivWithin f (Set.Iio x) x) (derivWithin f (Set.Ioi x) x) := by
  ext g
  rw [Optimization.mem_erealSubdifferential_iff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ ⟨?_, ?_⟩, fun ⟨hld, hrd⟩ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun y ↦ ?_⟩⟩
  · rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)]
    refine csSup_le ⟨slope f x (x - 1), x - 1, ⟨Set.mem_univ _, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨_, hyx⟩, rfl⟩
    have hspec := hle y
    rw [inner_real_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hspec
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hyx)]
    linarith
  · rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior (by simp)]
    refine le_csInf ⟨slope f x (x + 1), x + 1, ⟨Set.mem_univ _, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨_, hxy⟩, rfl⟩
    have hspec := hle y
    rw [inner_real_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hspec
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)]
    linarith
  · rw [inner_real_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hslope := hf.slope_le_leftDeriv_of_mem_interior (Set.mem_univ y) (by simp) hyx
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hslope
      nlinarith
    · simp
    · have hslope := hf.rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ y) hxy
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hslope
      nlinarith

/-- Sum rule for left and right derivatives of weighted finite sums of convex functions. -/
theorem derivWithin_sum_convex {L : ℕ} (w : Fin L → ℝ) {f : Fin L → ℝ → ℝ}
    (hf : ∀ l, ConvexOn ℝ Set.univ (f l)) (x : ℝ) :
    derivWithin (fun t ↦ ∑ l, w l * f l t) (Set.Iio x) x =
        ∑ l, w l * derivWithin (f l) (Set.Iio x) x ∧
      derivWithin (fun t ↦ ∑ l, w l * f l t) (Set.Ioi x) x =
        ∑ l, w l * derivWithin (f l) (Set.Ioi x) x := by
  have hdl : HasDerivWithinAt (fun t ↦ ∑ l, w l * f l t)
      (∑ l, w l * derivWithin (f l) (Set.Iio x) x) (Set.Iio x) x :=
    HasDerivWithinAt.fun_sum fun l _ ↦
      ((hf l).hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)).const_mul (w l)
  have hdr : HasDerivWithinAt (fun t ↦ ∑ l, w l * f l t)
      (∑ l, w l * derivWithin (f l) (Set.Ioi x) x) (Set.Ioi x) x :=
    HasDerivWithinAt.fun_sum fun l _ ↦
      ((hf l).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)).const_mul (w l)
  exact ⟨hdl.derivWithin (uniqueDiffWithinAt_Iio x),
    hdr.derivWithin (uniqueDiffWithinAt_Ioi x)⟩

/-- General 1D convex KKT equivalence on `[0, T]`: $t^*$ minimizes $f$ on $[0, T]$ iff
$0 \in \partial f(t^*) + \mathcal{N}_{[0, T]}(t^*)$. -/
theorem isMinOn_Icc_iff_zero_mem_erealSubdifferential_add_normalCone {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {T tStar : ℝ} (hT : 0 ≤ T) :
    tStar ∈ Set.Icc (0 : ℝ) T ∧ IsMinOn f (Set.Icc (0 : ℝ) T) tStar ↔
      (0 : ℝ) ∈ Optimization.erealSubdifferential (fun t ↦ (f t : EReal)) tStar +
        Optimization.normalCone (Set.Icc (0 : ℝ) T) tStar := by
  constructor
  · rintro ⟨ht_mem, hmin⟩
    rw [Set.mem_add]
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have ht0 : tStar = 0 := le_antisymm ht_mem.2 ht_mem.1
      subst ht0
      refine ⟨derivWithin f (Set.Ioi 0) 0, ?_, -derivWithin f (Set.Ioi 0) 0, ?_, by ring⟩
      · rw [erealSubdifferential_coe_eq_Icc hf 0]
        exact ⟨hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp), le_rfl⟩
      · rw [mem_normalCone_Icc_iff le_rfl]
        exact ⟨⟨le_rfl, le_rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rcases eq_or_lt_of_le ht_mem.1 with rfl | ht0
      · have hrd : 0 ≤ derivWithin f (Set.Ioi 0) 0 := by
          rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior (by simp)]
          refine le_csInf ⟨slope f 0 (0 + 1), 0 + 1, ⟨Set.mem_univ _, by linarith⟩, rfl⟩ ?_
          rintro _ ⟨y, ⟨_, hy0⟩, rfl⟩
          let z : ℝ := min y T
          have hz_pos : 0 < z := lt_min hy0 hT_pos
          have hz_mem : z ∈ Set.Icc (0 : ℝ) T := ⟨hz_pos.le, min_le_right y T⟩
          have hslope_z : 0 ≤ slope f 0 z := by
            rw [slope_def_field, sub_zero]
            exact div_nonneg (sub_nonneg.mpr (hmin hz_mem)) hz_pos.le
          have hmono := hf.monotoneOn_slope_gt (Set.mem_univ 0) ⟨Set.mem_univ z, hz_pos⟩
            ⟨Set.mem_univ y, hy0⟩ (min_le_left y T)
          exact hslope_z.trans hmono
        refine ⟨derivWithin f (Set.Ioi 0) 0, ?_, -derivWithin f (Set.Ioi 0) 0, ?_, by ring⟩
        · rw [erealSubdifferential_coe_eq_Icc hf 0]
          exact ⟨hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp), le_rfl⟩
        · rw [mem_normalCone_Icc_iff hT]
          exact ⟨ht_mem, Or.inr (Or.inl ⟨rfl, hT_pos, neg_nonpos.mpr hrd⟩)⟩
      · rcases eq_or_lt_of_le ht_mem.2 with htT_eq | htT
        · have hld : derivWithin f (Set.Iio T) T ≤ 0 := by
            rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)]
            refine csSup_le ⟨slope f T (T - 1), T - 1, ⟨Set.mem_univ _, by linarith⟩, rfl⟩ ?_
            rintro _ ⟨y, ⟨_, hyT⟩, rfl⟩
            let z : ℝ := max y 0
            have hz_lt : z < T := max_lt hyT hT_pos
            have hz_mem : z ∈ Set.Icc (0 : ℝ) T := ⟨le_max_right y 0, hz_lt.le⟩
            have hslope_z : slope f T z ≤ 0 := by
              rw [slope_def_field, ← htT_eq]
              exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin hz_mem))
                (by linarith [htT_eq, hz_lt])
            have hmono := hf.monotoneOn_slope_lt (Set.mem_univ T) ⟨Set.mem_univ y, hyT⟩
              ⟨Set.mem_univ z, hz_lt⟩ (le_max_left y 0)
            exact hmono.trans hslope_z
          rw [htT_eq]
          refine ⟨derivWithin f (Set.Iio T) T, ?_, -derivWithin f (Set.Iio T) T, ?_, by ring⟩
          · rw [erealSubdifferential_coe_eq_Icc hf T]
            exact ⟨le_rfl, hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)⟩
          · rw [mem_normalCone_Icc_iff hT]
            exact ⟨htT_eq ▸ ht_mem, Or.inr (Or.inr (Or.inl ⟨rfl, hT_pos, neg_nonneg.mpr hld⟩))⟩
        · refine ⟨0, ?_, 0, ?_, zero_add 0⟩
          · rw [erealSubdifferential_coe_eq_Icc hf tStar]
            have hld0 : derivWithin f (Set.Iio tStar) tStar ≤ 0 := by
              rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)]
              refine csSup_le ⟨slope f tStar (tStar - 1), tStar - 1,
                ⟨Set.mem_univ _, by linarith⟩, rfl⟩ ?_
              rintro _ ⟨y, ⟨_, hyt⟩, rfl⟩
              let z : ℝ := max y 0
              have hz_lt : z < tStar := max_lt hyt ht0
              have hz_mem : z ∈ Set.Icc (0 : ℝ) T := ⟨le_max_right y 0, hz_lt.le.trans htT.le⟩
              have hslope_z : slope f tStar z ≤ 0 := by
                rw [slope_def_field]
                exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin hz_mem))
                  (sub_neg.mpr hz_lt).le
              have hmono := hf.monotoneOn_slope_lt (Set.mem_univ tStar) ⟨Set.mem_univ y, hyt⟩
                ⟨Set.mem_univ z, hz_lt⟩ (le_max_left y 0)
              exact hmono.trans hslope_z
            have hrd0 : 0 ≤ derivWithin f (Set.Ioi tStar) tStar := by
              rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior (by simp)]
              refine le_csInf ⟨slope f tStar (tStar + 1), tStar + 1,
                ⟨Set.mem_univ _, by linarith⟩, rfl⟩ ?_
              rintro _ ⟨y, ⟨_, hty⟩, rfl⟩
              let z : ℝ := min y T
              have hz_gt : tStar < z := lt_min hty htT
              have hz_mem : z ∈ Set.Icc (0 : ℝ) T := ⟨ht0.le.trans hz_gt.le, min_le_right y T⟩
              have hslope_z : 0 ≤ slope f tStar z := by
                rw [slope_def_field]
                exact div_nonneg (sub_nonneg.mpr (hmin hz_mem)) (sub_pos.mpr hz_gt).le
              have hmono := hf.monotoneOn_slope_gt (Set.mem_univ tStar) ⟨Set.mem_univ z, hz_gt⟩
                ⟨Set.mem_univ y, hty⟩ (min_le_left y T)
              exact hslope_z.trans hmono
            exact ⟨hld0, hrd0⟩
          · rw [mem_normalCone_Icc_iff hT]
            exact ⟨ht_mem, Or.inr (Or.inr (Or.inr ⟨⟨ht0, htT⟩, rfl⟩))⟩
  · rintro ⟨g, hg, v, hv, hgv⟩
    rw [Optimization.mem_erealSubdifferential_iff] at hg
    rw [Optimization.mem_normalCone_iff] at hv
    refine ⟨hv.1, fun y hy ↦ ?_⟩
    have hsub := hg.2.2 y
    rw [inner_real_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hnc := hv.2 y hy
    rw [inner_real_eq_mul] at hnc
    dsimp only at hgv
    have hveq : v = -g := eq_neg_of_add_eq_zero_right hgv
    rw [hveq, neg_mul, neg_nonpos] at hnc
    exact (le_add_of_nonneg_right hnc).trans hsub

/-- **Theorem 4 (`thm:convexity`, convexity and KKT condition)**: `rhoZeroGroupCost` is convex in
`t`, and `tStar ∈ [0, T]` minimizes it on `[0, T]` iff `0 ∈ ∂Π(tStar) + N_[0,T](tStar)`. -/
theorem thm_convexity_kkt {L : ℕ} {Ξ : Set ℝ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) {b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hU : ∀ l, x l = true → (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) (tStar : ℝ) :
    ConvexOn ℝ Set.univ (rhoZeroGroupCost Ξ m σ s pHat x b q) ∧
      (tStar ∈ Set.Icc (0 : ℝ) T ∧
          IsMinOn (rhoZeroGroupCost Ξ m σ s pHat x b q) (Set.Icc (0 : ℝ) T) tStar ↔
        (0 : ℝ) ∈ Optimization.erealSubdifferential
            (fun t ↦ (rhoZeroGroupCost Ξ m σ s pHat x b q t : EReal)) tStar +
          Optimization.normalCone (Set.Icc (0 : ℝ) T) tStar) := by
  have hconv := convexOn_rhoZeroGroupCost hpHat hb hq hU
  exact ⟨hconv, isMinOn_Icc_iff_zero_mem_erealSubdifferential_add_normalCone hconv hT⟩

private lemma rhoZeroClosedFormCost_hasDerivAt_of_open_piece {L : ℕ}
    {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool} {b q t : ℝ}
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ht0 : 0 < t)
    (hb1 : ∀ l, x l = true → t ≠ innerBreakpoint1 (m l))
    (hb2 : ∀ l, x l = true → t ≠ innerBreakpoint2 (m l) (σ l) (s l))
    (hb3 : ∀ l, x l = true → t ≠ innerBreakpoint3 (m l) (σ l) (s l))
    (hb4 : ∀ l, x l = true → t ≠ innerBreakpoint4 (m l) (s l))
    (hkink : ∀ l, x l = true → nominalGroupProb pHat x l ≠ 0 →
      ¬(s l = ((σ l) ^ 2 - (m l) ^ 2) / ((σ l) ^ 2 + (m l) ^ 2) ∧
        t = m l + m l * (1 + s l) / (1 - s l))) :
    ∃ d : ℝ, HasDerivAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) d t := by
  have hterm : ∀ l : Fin L, ∃ d_l : ℝ, HasDerivAt
      (fun u ↦ nominalGroupProb pHat x l *
        closedFormInnerCost (m l) (σ l) (s l) b q u) d_l t := fun l ↦ by
    cases hl : x l
    · refine ⟨0, ?_⟩
      simp only [nominalGroupProb_eq_zero_of_false pHat hl, zero_mul]
      exact hasDerivAt_const t 0
    · by_cases hp0 : nominalGroupProb pHat x l = 0
      · exact ⟨0, by simp only [hp0, zero_mul]; exact hasDerivAt_const t 0⟩
      · have hfl := hfeas l hl
        have ht1 := hb1 l hl
        have ht2 := hb2 l hl
        have ht3 := hb3 l hl
        have ht4 := hb4 l hl
        rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
        · refine ⟨nominalGroupProb pHat x l * innerPiece1Deriv (m l) (σ l) (s l) b q, ?_⟩
          refine ((hasDerivAt_innerPiece1 (m l) (σ l) (s l) b q t).congr_of_eventuallyEq
            ?_).const_mul _
          filter_upwards [Iio_mem_nhds hlt1] with u hu
          exact closedFormInnerCost_eq_innerPiece1 (le_of_lt hu)
        · rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
          · have hm_ne : t ≠ m l := (hlt2.trans (innerBreakpoint2_lt_mean hfl)).ne
            refine ⟨nominalGroupProb pHat x l * innerPiece2Deriv (m l) (σ l) (s l) b q t, ?_⟩
            refine ((hasDerivAt_innerPiece2 hm_ne).congr_of_eventuallyEq ?_).const_mul _
            filter_upwards [Ioo_mem_nhds hgt1 hlt2] with u ⟨hu1, hu2⟩
            exact closedFormInnerCost_eq_innerPiece2 hfl hu1.le hu2.le
          · rcases lt_or_gt_of_ne ht3 with hlt3 | hgt3
            · refine ⟨nominalGroupProb pHat x l * innerPiece3Deriv (s l) b q, ?_⟩
              refine ((hasDerivAt_innerPiece3 (m l) (σ l) (s l) b q t).congr_of_eventuallyEq
                ?_).const_mul _
              filter_upwards [Ioo_mem_nhds hgt2 hlt3] with u ⟨hu1, hu2⟩
              exact closedFormInnerCost_eq_innerPiece3 hfl hu1.le hu2.le
            · rcases lt_or_gt_of_ne ht4 with hlt4 | hgt4
              · have hm_ne : t ≠ m l := ((mean_lt_innerBreakpoint3 hfl).trans hgt3).ne'
                refine ⟨nominalGroupProb pHat x l *
                  innerPiece4Deriv (m l) (σ l) (s l) b q t, ?_⟩
                refine ((hasDerivAt_innerPiece4 hm_ne).congr_of_eventuallyEq ?_).const_mul _
                filter_upwards [Ioo_mem_nhds hgt3 hlt4] with u ⟨hu1, hu2⟩
                exact closedFormInnerCost_eq_innerPiece4 hfl hu1.le hu2.le
              · have hm_ne : t ≠ m l := ((mean_lt_innerBreakpoint3 hfl).trans_le
                  (innerBreakpoint3_le_innerBreakpoint4 hfl) |>.trans hgt4).ne'
                have hrad := innerPiece5_radicand_pos hfl hm_ne (hkink l hl hp0)
                refine ⟨nominalGroupProb pHat x l *
                  innerPiece5Deriv (m l) (σ l) (s l) b q t, ?_⟩
                refine ((hasDerivAt_innerPiece5 hfl.1.ne' hm_ne hrad).congr_of_eventuallyEq
                  ?_).const_mul _
                filter_upwards [Ioi_mem_nhds hgt4] with u hu
                exact closedFormInnerCost_eq_innerPiece5 hfl hu.le
  choose d_l hd_l using hterm
  refine ⟨∑ l : Fin L, d_l l, ?_⟩
  have hsum : HasDerivAt (rhoZeroClosedFormCost m σ s pHat x b q) (∑ l, d_l l) t := by
    convert HasDerivAt.fun_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) ↦ hd_l l using 1
    ext u; rw [rhoZeroClosedFormCost_def]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht0] with u hu
  exact rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq hu.le

/-- **Theorem 4 (`thm:convexity`, repaired optimality dichotomy)**: any minimizer `tStar ∈ [0, T]`
of `rhoZeroGroupCost (Set.Ici 0)` is either a boundary endpoint (`0` or `T`), one of the piece
breakpoints `innerBreakpoint1..4` of an active mode, an interior piece-5 boundary kink at
`s = (σ^2 - m^2) / (σ^2 + m^2)` and `t = m + m (1 + s) / (1 - s)`, or a smooth interior
stationary point (`HasDerivAt ... 0 tStar`). -/
theorem thm_convexity_dichotomy {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    {b q T tStar : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    (hmin : tStar ∈ Set.Icc (0 : ℝ) T ∧
      IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc (0 : ℝ) T) tStar) :
    tStar = 0 ∨ tStar = T ∨
      (∃ l : Fin L, x l = true ∧
        (tStar = innerBreakpoint1 (m l) ∨ tStar = innerBreakpoint2 (m l) (σ l) (s l) ∨
          tStar = innerBreakpoint3 (m l) (σ l) (s l) ∨ tStar = innerBreakpoint4 (m l) (s l))) ∨
      (∃ l : Fin L, x l = true ∧ nominalGroupProb pHat x l ≠ 0 ∧
        s l = ((σ l) ^ 2 - (m l) ^ 2) / ((σ l) ^ 2 + (m l) ^ 2) ∧
        tStar = m l + m l * (1 + s l) / (1 - s l)) ∨
      HasDerivAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) 0 tStar := by
  by_cases ht0 : tStar = 0
  · exact Or.inl ht0
  by_cases htT : tStar = T
  · exact Or.inr (Or.inl htT)
  by_cases hbp : ∃ l : Fin L, x l = true ∧
      (tStar = innerBreakpoint1 (m l) ∨ tStar = innerBreakpoint2 (m l) (σ l) (s l) ∨
        tStar = innerBreakpoint3 (m l) (σ l) (s l) ∨ tStar = innerBreakpoint4 (m l) (s l))
  · exact Or.inr (Or.inr (Or.inl hbp))
  by_cases hkink : ∃ l : Fin L, x l = true ∧ nominalGroupProb pHat x l ≠ 0 ∧
      s l = ((σ l) ^ 2 - (m l) ^ 2) / ((σ l) ^ 2 + (m l) ^ 2) ∧
      tStar = m l + m l * (1 + s l) / (1 - s l)
  · exact Or.inr (Or.inr (Or.inr (Or.inl hkink)))
  push Not at hbp hkink
  have ht0_pos : 0 < tStar := lt_of_le_of_ne hmin.1.1 (Ne.symm ht0)
  have htT_lt : tStar < T := lt_of_le_of_ne hmin.1.2 htT
  obtain ⟨d, hd⟩ := rhoZeroClosedFormCost_hasDerivAt_of_open_piece hfeas hb hq ht0_pos
    (fun l hl ↦ (hbp l hl).1) (fun l hl ↦ (hbp l hl).2.1)
    (fun l hl ↦ (hbp l hl).2.2.1) (fun l hl ↦ (hbp l hl).2.2.2)
    (fun l hl hp h ↦ hkink l hl hp h.1 h.2)
  have hloc_min : IsLocalMin (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) tStar :=
    hmin.2.isLocalMin (Icc_mem_nhds ht0_pos htT_lt)
  have hd0 : d = 0 := hloc_min.hasDerivAt_eq_zero hd
  exact Or.inr (Or.inr (Or.inr (Or.inr (hd0 ▸ hd))))

private lemma piece5_kink_eval_cost {t : ℝ} (ht : 0 ≤ t) :
    rhoZeroGroupCost (Set.Ici 0) (fun _ : Fin 1 ↦ 10) (fun _ ↦ 10) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ true) 20 30 t =
      if t ≤ 20 then 300 - 5 * t else 20 * t - 200 := by
  have hfeas : IsAsymmetricMomentFeasible 10 10 0 := by
    rw [isAsymmetricMomentFeasible_iff]; norm_num
  have hp : nominalGroupProb (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ true) 0 = 1 := by
    rw [nominalGroupProb_def]; simp
  rw [rhoZeroGroupCost_Ici_eq_closedForm (fun _ _ ↦ hfeas) (by norm_num) (by norm_num) ht]
  rw [rhoZeroClosedFormCost_def, Fin.sum_univ_one, hp, one_mul]
  by_cases h1 : t ≤ innerBreakpoint1 10
  · rw [closedFormInnerCost_eq_innerPiece1 h1, innerPiece1_def]
    have ht20 : t ≤ 20 := h1.trans (by rw [innerBreakpoint1_def]; norm_num)
    simp only [ht20, ite_true]; ring
  · push Not at h1
    rw [innerBreakpoint1_def] at h1
    have hb1_eq_b2 : innerBreakpoint2 (10 : ℝ) 10 0 = 5 := by
      rw [innerBreakpoint2_def]; norm_num
    have hb3_eq : innerBreakpoint3 (10 : ℝ) 10 0 = 15 := by
      rw [innerBreakpoint3_def]; norm_num
    have hb4_eq : innerBreakpoint4 (10 : ℝ) 0 = 15 := by
      rw [innerBreakpoint4_def]; norm_num
    by_cases h3 : t ≤ 15
    · rw [closedFormInnerCost_eq_innerPiece3 hfeas (by rw [hb1_eq_b2]; linarith)
        (by rw [hb3_eq]; exact h3), innerPiece3_def]
      have ht20 : t ≤ 20 := by linarith
      simp only [ht20, ite_true]; norm_num; ring
    · push Not at h3
      rw [closedFormInnerCost_eq_innerPiece5 hfeas (by rw [hb4_eq]; exact h3.le),
        innerPiece5_def, betaVal_def, w1Val_def, w2Val_def]
      have hrad : (1 - (1 - (0 : ℝ)) * 10 ^ 2 / (2 * 10 ^ 2)) *
          ((1 - (1 - 0) * 10 ^ 2 / (2 * 10 ^ 2)) +
            (10 * ((1 + 0) * 10 ^ 2 / 2) - 2 * ((1 - 0) * 10 ^ 2 / 2) * (t - 10)) /
              (10 * (t - 10) ^ 2)) =
          ((t - 20) / (2 * (t - 10))) ^ 2 := by
        have ht10 : t - 10 ≠ 0 := by linarith
        field_simp [ht10]; ring
      rw [hrad, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (t - 10))]
      have ht10 : t - 10 ≠ 0 := by linarith
      split_ifs with h20
      · rw [abs_of_nonpos (sub_nonpos.mpr h20)]; field_simp [ht10]; ring
      · push Not at h20; rw [abs_of_pos (sub_pos.mpr h20)]; field_simp [ht10]; ring

/-- **Erratum witness for Theorem 4 (`thm:convexity`)**: for `(m, σ, s, b, q, T) =
(10, 10, 0, 20, 30, 30)`, Assumption 1 holds and `t = 20 ∈ (15, 30)` is the unique global
minimizer of `rhoZeroGroupCost (Set.Ici 0)` on `[0, 30]`, yet `t = 20` is neither an interval
endpoint/breakpoint nor a differentiable point. -/
theorem piece5_kink_not_differentiable_minimizer_witness :
    let m : Fin 1 → ℝ := fun _ ↦ 10
    let σ : Fin 1 → ℝ := fun _ ↦ 10
    let s : Fin 1 → ℝ := fun _ ↦ 0
    let pHat : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → Bool := fun _ ↦ true
    IsAsymmetricMomentFeasible 10 10 0 ∧
      (20 : ℝ) ∈ Set.Ioo 0 30 ∧
      (20 : ℝ) ≠ innerBreakpoint1 10 ∧
      (20 : ℝ) ≠ innerBreakpoint2 10 10 0 ∧
      (20 : ℝ) ≠ innerBreakpoint3 10 10 0 ∧
      (20 : ℝ) ≠ innerBreakpoint4 10 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 30, t ≠ 20 →
        rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30 20 <
          rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30 t) ∧
      ¬ ∃ d : ℝ, HasDerivAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30) d 20 := by
  intro m σ s pHat x
  have hfeas : IsAsymmetricMomentFeasible 10 10 0 := by
    rw [isAsymmetricMomentFeasible_iff]; norm_num
  have hb1 : (20 : ℝ) ≠ innerBreakpoint1 10 := by rw [innerBreakpoint1_def]; norm_num
  have hb2 : (20 : ℝ) ≠ innerBreakpoint2 10 10 0 := by rw [innerBreakpoint2_def]; norm_num
  have hb3 : (20 : ℝ) ≠ innerBreakpoint3 10 10 0 := by rw [innerBreakpoint3_def]; norm_num
  have hb4 : (20 : ℝ) ≠ innerBreakpoint4 10 0 := by rw [innerBreakpoint4_def]; norm_num
  refine ⟨hfeas, ⟨by norm_num, by norm_num⟩, hb1, hb2, hb3, hb4, ?_, ?_⟩
  · intro t ht hne
    rw [piece5_kink_eval_cost (by norm_num : (0 : ℝ) ≤ 20), piece5_kink_eval_cost ht.1]
    simp only [le_refl, ite_true]
    split_ifs with h20
    · have : t < 20 := lt_of_le_of_ne h20 hne
      linarith
    · push Not at h20; linarith
  · rintro ⟨d, hd⟩
    have hdr : HasDerivWithinAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30) d
        (Set.Ici 20) 20 := hd.hasDerivWithinAt
    have hdr_lin : HasDerivWithinAt (fun t : ℝ ↦ 20 * t - 200) (20 : ℝ) (Set.Ici 20) 20 :=
      (((hasDerivAt_id' (20 : ℝ)).const_mul 20).sub_const 200).hasDerivWithinAt.congr_deriv
        (by ring)
    have hdr' : HasDerivWithinAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30) 20
        (Set.Ici 20) 20 := by
      refine hdr_lin.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
        (by rw [piece5_kink_eval_cost (by norm_num)]; norm_num)
      have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 20).trans ht
      rw [piece5_kink_eval_cost ht0]
      rcases eq_or_lt_of_le (show (20 : ℝ) ≤ t from ht) with rfl | hgt
      · norm_num
      · simp only [hgt.not_ge, ite_false]
    have hd_pos : d = 20 :=
      (hdr.derivWithin (uniqueDiffWithinAt_Ici 20)).symm.trans
        (hdr'.derivWithin (uniqueDiffWithinAt_Ici 20))
    have hdl : HasDerivWithinAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30) d
        (Set.Iic 20) 20 := hd.hasDerivWithinAt
    have hdl_lin : HasDerivWithinAt (fun t : ℝ ↦ 300 - 5 * t) (-5 : ℝ) (Set.Iic 20) 20 :=
      (HasDerivAt.const_sub 300 ((hasDerivAt_id' (20 : ℝ)).const_mul 5)).hasDerivWithinAt
        |>.congr_deriv (by ring)
    have hdl' : HasDerivWithinAt (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x 20 30) (-5)
        (Set.Iic 20) 20 := by
      refine hdl_lin.congr_of_eventuallyEq ?_
        (by rw [piece5_kink_eval_cost (by norm_num)]; norm_num)
      have hmem : Set.Icc (0 : ℝ) 20 ∈ 𝓝[≤] (20 : ℝ) :=
        inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (0 : ℝ) < 20)))
          self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      rw [piece5_kink_eval_cost ht.1]
      simp only [ht.2, ite_true]
    have hd_neg : d = -5 :=
      (hdl.derivWithin (uniqueDiffWithinAt_Iic 20)).symm.trans
        (hdl'.derivWithin (uniqueDiffWithinAt_Iic 20))
    linarith

end SubgradientAndConvexity

end Papers.arxiv_2510_10953
