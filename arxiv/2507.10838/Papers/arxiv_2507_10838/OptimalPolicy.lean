module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Ahmad Ali Khan, Dionysios
   S. Kalogerias, "Waterfilling at the Edge: Optimal Percentile Resource Allocation via
   Risk-Averse Reduction", arXiv:2507.10838 (v1), https://arxiv.org/abs/2507.10838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10838.SlaqCvarEquivalence
public import Mathlib.Data.EReal.Operations

/-!
# Lagrangian Decomposition and Closed-Form Optimal Resource Policy

Lagrangian formulation, extended-real dual function $q(\mu) \in [-\infty, +\infty]$ avoiding
`Real.sSup` totalization at $\mu = 0$ (where $q(0) = +\infty$), dual optimal value $D_R^*$,
interchangeability decomposition, closed-form waterfilling-type optimal resource policy
$p^*(\sigma^2)$ (**Theorem 1**), boundary counterexample and repair for $t < 0$, and Section 4
statistical cutoff and cell-edge rate-decay characterizations.

## Main declarations

- `lagrangian`, `dualFuncEReal`, `dualFunc`, `dualOptimalValueEReal`, `dualOptimalValue`:
  Lagrangian $\mathcal{L}(p, t, \mu)$, extended-real and real dual functions $q(\mu)$, and dual
  optimal value $D_R^* = \inf_{\mu \ge 0} q(\mu)$ (Equations (7)–(9)).
- `dualFuncEReal_zero`, `dualFuncEReal_of_pos`, `dualOptimalValueEReal_eq_sInf_Ioi`:
  exact evaluation $q(0) = +\infty$ and agreement on $(0, \infty)$.
- `policySubObj`, `policySubSup`, `varSubObj`, `dualFunc_eq_add_sSup_varSubObj`,
  `varSubObj_eq_tex_eqn12`: separable decomposition of $q(\mu)$ (Section 3, Equations (10), (12)).
- `optimalPolicy`, `optimalPolicy_is_maximizer`, `policySubSup_eq_optimalPolicy`: **Theorem 1**
  closed-form resource policy $p^*(\sigma^2)$ (Equation (11)) for $t \ge 0$, plus general-$t$
  repair `optimalPolicyGeneral`, counterexample `optimalPolicy_neg_t_counterexample`, statistical
  cutoff, cell-edge rate decay, and $\alpha = 1$ classical waterfilling reduction.

## Source correspondence

- `main.tex` (`arXiv:2507.10838v1`), Section 2 Equations (7)–(9)
  (`\label{eqn:lagrangian_function}`, `\label{eqn:dual_function}`, `\label{eqn:dual_problem}`),
  Section 3 interchangeability decomposition, Section 3.1 Equation (10)
  (`\label{eqn:p_subproblem}`), Theorem 1 (`\label{thr:p_theorem}`, Equation (11)
  `\label{eqn:p_solution}`), Section 3.2 Equation (12) (`\label{eqn:t_subproblem}`), and
  Section 4 cutoff/limit analysis.
  See `README.md#formalization-notes` for the $t \ge 0$ domain clarification on Equation (11).
-/

public section

namespace Papers.arxiv_2507_10838

/-! ### Lagrangian, Extended-Real Dual Function, and Dual Problem -/

/-- Lagrangian $\mathcal{L}(p, t, \mu) = t - \alpha^{-1}\mathbb{E}[(t - r(p(\sigma^2),
\sigma^2))_+] + \mu(\bar{P}_0 - \mathbb{E}[p(\sigma^2)])$ of the $\mathrm{CVaR}$ primal problem
(Equation (7)). -/
noncomputable def lagrangian {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (p : Fin N_U → ℝ)
    (t μ : ℝ) : ℝ :=
  t - α⁻¹ * empExpect (fun i ↦ max (t - linkRate (p i) (σSq i)) 0) +
    μ * (P₀ / (N_U : ℝ) - empExpect p)

theorem lagrangian_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (p : Fin N_U → ℝ)
    (t μ : ℝ) :
    lagrangian α P₀ σSq p t μ =
      t - α⁻¹ * empExpect (fun i ↦ max (t - linkRate (p i) (σSq i)) 0) +
        μ * (P₀ / (N_U : ℝ) - empExpect p) := by
  rw [lagrangian]

theorem lagrangian_eq_cvarPrimalObj_add {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (p : Fin N_U → ℝ) (t μ : ℝ) :
    lagrangian α P₀ σSq p t μ =
      cvarPrimalObj α σSq p t + μ * (P₀ / (N_U : ℝ) - empExpect p) := by
  rw [lagrangian_def, cvarPrimalObj_def]

/-- Extended-real dual function $q(\mu) = \sup_{p \ge 0,\, t \in \mathbb{R}}
\mathcal{L}(p, t, \mu) \in [-\infty, +\infty]$ (Equation (8)), faithfully capturing
$q(0) = +\infty$ without `Real.sSup` totalization. -/
noncomputable def dualFuncEReal {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (μ : ℝ) : EReal :=
  sSup { v : EReal | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
    v = (lagrangian α P₀ σSq p t μ : EReal) }

theorem dualFuncEReal_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (μ : ℝ) :
    dualFuncEReal α P₀ σSq μ =
      sSup { v : EReal | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
        v = (lagrangian α P₀ σSq p t μ : EReal) } := by
  rw [dualFuncEReal]

/-- Real-valued dual function $q(\mu) = \sup_{p \ge 0,\, t \in \mathbb{R}} \mathcal{L}(p, t, \mu)$
for $\mu > 0$ (Equation (8)). -/
noncomputable def dualFunc {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (μ : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
    v = lagrangian α P₀ σSq p t μ }

theorem dualFunc_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (μ : ℝ) :
    dualFunc α P₀ σSq μ =
      sSup { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
        v = lagrangian α P₀ σSq p t μ } := by
  rw [dualFunc]

/-- At $\mu = 0$, the Lagrangian $\mathcal{L}(p, t, 0)$ is unbounded above, so
$q(0) = +\infty$ in `EReal`. -/
theorem dualFuncEReal_zero {N_U : ℕ} (hN : 0 < N_U) (α P₀ : ℝ) {σSq : Fin N_U → ℝ}
    (hσ : ∀ i, 0 < σSq i) :
    dualFuncEReal α P₀ σSq 0 = ⊤ := by
  rw [dualFuncEReal_def, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  cases x with
  | bot => exact bot_le
  | top => exact (lt_irrefl ⊤ hx).elim
  | coe r =>
    let t := max r 0
    have ht0 : 0 ≤ t := le_max_right r 0
    let p : Fin N_U → ℝ := fun i ↦ σSq i * (Real.exp t - 1)
    have hp0 : ∀ i, 0 ≤ p i := fun i ↦
      mul_nonneg (hσ i).le (by linarith [Real.one_le_exp ht0])
    have hLag : lagrangian α P₀ σSq p t 0 = t := by
      rw [lagrangian_def, zero_mul, add_zero]
      have hFun : (fun i : Fin N_U ↦ max (t - linkRate (p i) (σSq i)) 0) = fun _ ↦ 0 := by
        ext i
        dsimp [p]
        rw [linkRate_exp_sub_one (hσ i), sub_self, max_self]
      rw [hFun, empExpect_const hN, mul_zero, sub_zero]
    have hMem : (t : EReal) ∈ { v : EReal | ∃ (p' : Fin N_U → ℝ) (t' : ℝ), (∀ i, 0 ≤ p' i) ∧
        v = (lagrangian α P₀ σSq p' t' 0 : EReal) } := ⟨p, t, hp0, by rw [hLag]⟩
    exact (EReal.coe_le_coe_iff.mpr (le_max_left r 0)).trans (le_sSup hMem)

/-- Extended-real dual optimal value $D_R^* = \inf_{\mu \ge 0} q(\mu)$ (Equation (9)). -/
noncomputable def dualOptimalValueEReal {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) : EReal :=
  sInf (dualFuncEReal α P₀ σSq '' Set.Ici 0)

theorem dualOptimalValueEReal_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) :
    dualOptimalValueEReal α P₀ σSq = sInf (dualFuncEReal α P₀ σSq '' Set.Ici 0) := by
  rw [dualOptimalValueEReal]

/-- Real-valued dual optimal value $D_R^* = (\inf_{\mu \ge 0} q(\mu)).\mathrm{toReal}$
(Equation (9)). -/
noncomputable def dualOptimalValue {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) : ℝ :=
  (dualOptimalValueEReal α P₀ σSq).toReal

theorem dualOptimalValue_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) :
    dualOptimalValue α P₀ σSq = (dualOptimalValueEReal α P₀ σSq).toReal := by
  rw [dualOptimalValue]

/-- Since $q(0) = +\infty$, taking the infimum over $\mu \ge 0$ equals taking the infimum over
$\mu > 0$. -/
theorem dualOptimalValueEReal_eq_sInf_Ioi {N_U : ℕ} (hN : 0 < N_U) (α P₀ : ℝ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    dualOptimalValueEReal α P₀ σSq = sInf (dualFuncEReal α P₀ σSq '' Set.Ioi 0) := by
  rw [dualOptimalValueEReal_def]
  apply le_antisymm
  · exact sInf_le_sInf (Set.image_mono Set.Ioi_subset_Ici_self)
  · refine le_sInf ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rcases eq_or_lt_of_le hμ with rfl | hμPos
    · rw [dualFuncEReal_zero hN α P₀ hσ]
      exact le_top
    · exact sInf_le ⟨μ, hμPos, rfl⟩

/-! ### Inner Subproblem and Theorem 1: Closed-Form Optimal Resource Policy -/

/-- Pointwise inner power subproblem objective $-\alpha^{-1}(t - \log(1 + p/\sigma^2))_+ - \mu p$
(Equation (10)). -/
noncomputable def policySubObj (α t μ σSq p : ℝ) : ℝ :=
  -α⁻¹ * max (t - linkRate p σSq) 0 - μ * p

theorem policySubObj_def (α t μ σSq p : ℝ) :
    policySubObj α t μ σSq p = -α⁻¹ * max (t - linkRate p σSq) 0 - μ * p := by
  rw [policySubObj]

/-- Supremum value $\sup_{p \ge 0} (-\alpha^{-1}(t - \log(1 + p/\sigma^2))_+ - \mu p)$ of the
pointwise inner subproblem (Equation (10)). -/
noncomputable def policySubSup (α t μ σSq : ℝ) : ℝ :=
  sSup (policySubObj α t μ σSq '' Set.Ici 0)

theorem policySubSup_def (α t μ σSq : ℝ) :
    policySubSup α t μ σSq = sSup (policySubObj α t μ σSq '' Set.Ici 0) := by
  rw [policySubSup]

/-- Outer auxiliary Value-at-Risk subproblem objective
$t + \mathbb{E}[\sup_{p \ge 0} (-\alpha^{-1}(t - r(p, \sigma^2))_+ - \mu p)]$
(Equation (12)). -/
noncomputable def varSubObj {N_U : ℕ} (α μ : ℝ) (σSq : Fin N_U → ℝ) (t : ℝ) : ℝ :=
  t + empExpect fun i ↦ policySubSup α t μ (σSq i)

theorem varSubObj_def {N_U : ℕ} (α μ : ℝ) (σSq : Fin N_U → ℝ) (t : ℝ) :
    varSubObj α μ σSq t = t + empExpect fun i ↦ policySubSup α t μ (σSq i) := by
  rw [varSubObj]

theorem lagrangian_eq_add_empExpect_policySubObj {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (p : Fin N_U → ℝ) (t μ : ℝ) :
    lagrangian α P₀ σSq p t μ =
      μ * (P₀ / (N_U : ℝ)) + t + empExpect fun i ↦ policySubObj α t μ (σSq i) (p i) := by
  rw [lagrangian_def, empExpect_def, empExpect_def, empExpect_def]
  simp only [policySubObj_def]
  have hSum : ∑ i : Fin N_U, (-α⁻¹ * max (t - linkRate (p i) (σSq i)) 0 - μ * p i) =
      -α⁻¹ * ∑ i : Fin N_U, max (t - linkRate (p i) (σSq i)) 0 - μ * ∑ i : Fin N_U, p i := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hSum]
  ring

/-- Closed-form parameterized optimal resource policy
$p^*(\sigma^2) = \min\{((\mu\alpha)^{-1} - \sigma^2)_+,\, \sigma^2(e^t - 1)\}$
(Equation (11)). -/
noncomputable def optimalPolicy (α t μ σSq : ℝ) : ℝ :=
  min (max ((μ * α)⁻¹ - σSq) 0) (σSq * (Real.exp t - 1))

theorem optimalPolicy_def (α t μ σSq : ℝ) :
    optimalPolicy α t μ σSq = min (max ((μ * α)⁻¹ - σSq) 0) (σSq * (Real.exp t - 1)) := by
  rw [optimalPolicy]

/-- Nonnegative-clamped optimal resource policy valid for all $t \in \mathbb{R}$, agreeing with
`optimalPolicy` whenever $t \ge 0$. -/
noncomputable def optimalPolicyGeneral (α t μ σSq : ℝ) : ℝ :=
  min (max ((μ * α)⁻¹ - σSq) 0) (max (σSq * (Real.exp t - 1)) 0)

theorem optimalPolicyGeneral_def (α t μ σSq : ℝ) :
    optimalPolicyGeneral α t μ σSq =
      min (max ((μ * α)⁻¹ - σSq) 0) (max (σSq * (Real.exp t - 1)) 0) := by
  rw [optimalPolicyGeneral]

theorem optimalPolicyGeneral_eq_optimalPolicy {α t μ σSq : ℝ} (ht : 0 ≤ t) (hσ : 0 < σSq) :
    optimalPolicyGeneral α t μ σSq = optimalPolicy α t μ σSq := by
  rw [optimalPolicyGeneral_def, optimalPolicy_def]
  have hNonneg : 0 ≤ σSq * (Real.exp t - 1) := by
    have : 1 ≤ Real.exp t := Real.one_le_exp ht
    exact mul_nonneg hσ.le (by linarith)
  rw [max_eq_left hNonneg]

theorem optimalPolicy_nonneg {α t μ σSq : ℝ} (ht : 0 ≤ t) (hσ : 0 < σSq) :
    0 ≤ optimalPolicy α t μ σSq := by
  rw [optimalPolicy_def]
  refine le_min (le_max_right _ _) ?_
  have : 1 ≤ Real.exp t := Real.one_le_exp ht
  exact mul_nonneg hσ.le (by linarith)

theorem optimalPolicyGeneral_nonneg (α t μ σSq : ℝ) :
    0 ≤ optimalPolicyGeneral α t μ σSq := by
  rw [optimalPolicyGeneral_def]
  exact le_min (le_max_right _ _) (le_max_right _ _)

theorem optimalPolicy_le_cap (α t μ σSq : ℝ) :
    optimalPolicy α t μ σSq ≤ σSq * (Real.exp t - 1) := by
  rw [optimalPolicy_def]
  exact min_le_right _ _

/-- **Theorem 1 (Optimal Resource Policy, `\label{thr:p_theorem}`, Equation (11))**:
For $\alpha > 0$, $\mu > 0$, $\sigma^2 > 0$, and $t \ge 0$, `optimalPolicy α t μ σSq` is
nonnegative and globally maximizes `policySubObj α t μ σSq` over $p \ge 0$. -/
theorem optimalPolicy_is_maximizer {α t μ σSq p : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hσ : 0 < σSq)
    (ht : 0 ≤ t) (hp : 0 ≤ p) :
    policySubObj α t μ σSq p ≤ policySubObj α t μ σSq (optimalPolicy α t μ σSq) := by
  have hμα : 0 < μ * α := mul_pos hμ hα
  have hCapNonneg : 0 ≤ σSq * (Real.exp t - 1) :=
    mul_nonneg hσ.le (by linarith [Real.one_le_exp ht])
  have hRateCap : linkRate (σSq * (Real.exp t - 1)) σSq = t := linkRate_exp_sub_one hσ
  have hLogLe : ∀ q : ℝ, 0 ≤ q →
      linkRate q σSq - t ≤ (q - σSq * (Real.exp t - 1)) / (σSq * Real.exp t) := by
    intro q hq
    rw [linkRate_def]
    conv_lhs => rw [← Real.log_exp t]
    rw [← Real.log_div (by positivity) (by positivity)]
    have hPos : 0 < (1 + q / σSq) / Real.exp t := by positivity
    calc Real.log ((1 + q / σSq) / Real.exp t)
        ≤ (1 + q / σSq) / Real.exp t - 1 := Real.log_le_sub_one_of_pos hPos
      _ = (q - σSq * (Real.exp t - 1)) / (σSq * Real.exp t) := by
          field_simp [hσ.ne', (Real.exp_pos t).ne']
          ring
  by_cases hCap : σSq * (Real.exp t - 1) ≤ max ((μ * α)⁻¹ - σSq) 0
  · have hpStar : optimalPolicy α t μ σSq = σSq * (Real.exp t - 1) := by
      rw [optimalPolicy_def, min_eq_right hCap]
    rw [hpStar]
    have hObjStar : policySubObj α t μ σSq (σSq * (Real.exp t - 1)) =
        -μ * (σSq * (Real.exp t - 1)) := by
      rw [policySubObj_def, hRateCap, sub_self, max_self, mul_zero, zero_sub]
      ring
    rw [hObjStar]
    by_cases hpBig : σSq * (Real.exp t - 1) ≤ p
    · have hGeT : t ≤ linkRate p σSq := by
        rw [← hRateCap]
        exact linkRate_mono hpBig hCapNonneg hσ
      rw [policySubObj_def, max_eq_right (sub_nonpos.mpr hGeT)]
      nlinarith
    · push Not at hpBig
      have hLeT : linkRate p σSq ≤ t := by
        rw [← hRateCap]
        exact linkRate_mono hpBig.le hp hσ
      have hInvLe : σSq * Real.exp t ≤ (μ * α)⁻¹ := by
        have h1 : σSq * (Real.exp t - 1) ≤ (μ * α)⁻¹ - σSq := by
          rcases le_total ((μ * α)⁻¹ - σSq) 0 with hNeg | hPos
          · rw [max_eq_right hNeg] at hCap; linarith
          · rwa [max_eq_left hPos] at hCap
        have hExpand : σSq * (Real.exp t - 1) = σSq * Real.exp t - σSq := by ring
        have h2 : σSq * Real.exp t - σSq ≤ (μ * α)⁻¹ - σSq := by rw [← hExpand]; exact h1
        have h3 : σSq + (σSq * Real.exp t - σSq) ≤ σSq + ((μ * α)⁻¹ - σSq) :=
          add_le_add_right h2 σSq
        simpa using h3
      have hDiffNonpos : p - σSq * (Real.exp t - 1) ≤ 0 := by linarith
      have hRateBound : linkRate p σSq - t ≤ μ * α * (p - σSq * (Real.exp t - 1)) := by
        calc linkRate p σSq - t
            ≤ (p - σSq * (Real.exp t - 1)) / (σSq * Real.exp t) := hLogLe p hp
          _ = (σSq * Real.exp t)⁻¹ * (p - σSq * (Real.exp t - 1)) := by rw [div_eq_inv_mul]
          _ ≤ (μ * α) * (p - σSq * (Real.exp t - 1)) := by
              have hInvMono : μ * α ≤ (σSq * Real.exp t)⁻¹ := by
                have hPos : 0 < σSq * Real.exp t := mul_pos hσ (Real.exp_pos t)
                have hProd : (μ * α) * (σSq * Real.exp t) ≤ 1 := by
                  calc (μ * α) * (σSq * Real.exp t) = (σSq * Real.exp t) * (μ * α) := mul_comm _ _
                    _ ≤ (μ * α)⁻¹ * (μ * α) := mul_le_mul_of_nonneg_right hInvLe hμα.le
                    _ = 1 := inv_mul_cancel₀ hμα.ne'
                have hTmp : (μ * α) * (σSq * Real.exp t) ≤
                    (σSq * Real.exp t)⁻¹ * (σSq * Real.exp t) := by
                  rwa [inv_mul_cancel₀ hPos.ne']
                exact le_of_mul_le_mul_right hTmp hPos
              exact mul_le_mul_of_nonpos_right hInvMono hDiffNonpos
      rw [policySubObj_def, max_eq_left (sub_nonneg.mpr hLeT)]
      have hMul : α⁻¹ * (linkRate p σSq - t) ≤ μ * (p - σSq * (Real.exp t - 1)) := by
        calc α⁻¹ * (linkRate p σSq - t)
            ≤ α⁻¹ * (μ * α * (p - σSq * (Real.exp t - 1))) :=
              mul_le_mul_of_nonneg_left hRateBound (by positivity)
          _ = μ * (p - σSq * (Real.exp t - 1)) := by field_simp [hα.ne']
      linarith
  · push Not at hCap
    have hpStar : optimalPolicy α t μ σSq = max ((μ * α)⁻¹ - σSq) 0 := by
      rw [optimalPolicy_def, min_eq_left hCap.le]
    rw [hpStar]
    by_cases hWf : (μ * α)⁻¹ ≤ σSq
    · have hMaxZero : max ((μ * α)⁻¹ - σSq) 0 = 0 := max_eq_right (by linarith)
      rw [hMaxZero]
      have hObjZero : policySubObj α t μ σSq 0 = -α⁻¹ * t := by
        rw [policySubObj_def, linkRate_zero, sub_zero, max_eq_left ht, mul_zero, sub_zero]
      rw [hObjZero]
      have hLogLinear : linkRate p σSq ≤ p / σSq := by
        rw [linkRate_def]
        calc Real.log (1 + p / σSq)
            ≤ (1 + p / σSq) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = p / σSq := by ring
      have hDivLe : p / σSq ≤ μ * α * p := by
        have hInvLe : σSq⁻¹ ≤ μ * α := by
          rw [← inv_inv (μ * α)]
          exact inv_anti₀ (inv_pos.mpr hμα) hWf
        calc p / σSq = σSq⁻¹ * p := by rw [div_eq_inv_mul]
          _ ≤ (μ * α) * p := mul_le_mul_of_nonneg_right hInvLe hp
      have hBound : α⁻¹ * linkRate p σSq ≤ μ * p := by
        calc α⁻¹ * linkRate p σSq
            ≤ α⁻¹ * (μ * α * p) :=
              mul_le_mul_of_nonneg_left (hLogLinear.trans hDivLe) (by positivity)
          _ = μ * p := by field_simp [hα.ne']
      rw [policySubObj_def]
      have hMaxGe : t - linkRate p σSq ≤ max (t - linkRate p σSq) 0 := le_max_left _ _
      have hNegMul : -α⁻¹ * max (t - linkRate p σSq) 0 ≤ -α⁻¹ * (t - linkRate p σSq) := by
        nlinarith [inv_pos.mpr hα]
      linarith
    · push Not at hWf
      let p₀ := (μ * α)⁻¹ - σSq
      have hp₀Pos : 0 < p₀ := by dsimp [p₀]; linarith
      have hMaxEq : max ((μ * α)⁻¹ - σSq) 0 = p₀ := max_eq_left hp₀Pos.le
      rw [hMaxEq]
      have hp₀LtCap : p₀ < σSq * (Real.exp t - 1) := by
        dsimp [p₀]
        rwa [hMaxEq] at hCap
      have hRateP₀ : linkRate p₀ σSq ≤ t := by
        rw [← hRateCap]
        exact linkRate_mono hp₀LtCap.le hp₀Pos.le hσ
      have hObjP₀ : policySubObj α t μ σSq p₀ = -α⁻¹ * (t - linkRate p₀ σSq) - μ * p₀ := by
        rw [policySubObj_def, max_eq_left (sub_nonneg.mpr hRateP₀)]
      rw [hObjP₀]
      have hLogDiff : linkRate p σSq - linkRate p₀ σSq ≤ μ * α * (p - p₀) := by
        have hSumP₀ : σSq + p₀ = (μ * α)⁻¹ := by dsimp [p₀]; ring
        have hRatio : (1 + p / σSq) / (1 + p₀ / σSq) = μ * α * (σSq + p) := by
          have h1 : 1 + p / σSq = (σSq + p) / σSq := by field_simp [hσ.ne']
          have h2 : 1 + p₀ / σSq = (σSq + p₀) / σSq := by field_simp [hσ.ne']
          rw [h1, h2, hSumP₀]
          field_simp [hσ.ne', hμα.ne']
        rw [linkRate_def, linkRate_def, ← Real.log_div (by positivity) (by positivity), hRatio]
        calc Real.log (μ * α * (σSq + p))
            ≤ μ * α * (σSq + p) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = μ * α * (p - p₀) := by dsimp [p₀]; field_simp [hμα.ne']; ring
      have hBound : α⁻¹ * (linkRate p σSq - linkRate p₀ σSq) ≤ μ * (p - p₀) := by
        calc α⁻¹ * (linkRate p σSq - linkRate p₀ σSq)
            ≤ α⁻¹ * (μ * α * (p - p₀)) :=
              mul_le_mul_of_nonneg_left hLogDiff (by positivity)
          _ = μ * (p - p₀) := by field_simp [hα.ne']
      rw [policySubObj_def]
      have hMaxGe : t - linkRate p σSq ≤ max (t - linkRate p σSq) 0 := le_max_left _ _
      have hNegMul : -α⁻¹ * max (t - linkRate p σSq) 0 ≤ -α⁻¹ * (t - linkRate p σSq) := by
        nlinarith [inv_pos.mpr hα]
      linarith

/-- General-$t$ extension of Theorem 1: for all $t \in \mathbb{R}$, $\alpha > 0$, $\mu > 0$, and
$\sigma^2 > 0$, `optimalPolicyGeneral α t μ σSq` is nonnegative and maximizes
`policySubObj α t μ σSq` on $[0, \infty)$. -/
theorem optimalPolicyGeneral_is_maximizer {α t μ σSq p : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hσ : 0 < σSq) (hp : 0 ≤ p) :
    policySubObj α t μ σSq p ≤ policySubObj α t μ σSq (optimalPolicyGeneral α t μ σSq) := by
  by_cases ht : 0 ≤ t
  · rw [optimalPolicyGeneral_eq_optimalPolicy ht hσ]
    exact optimalPolicy_is_maximizer hα hμ hσ ht hp
  · push Not at ht
    have hNeg : σSq * (Real.exp t - 1) < 0 := by
      have : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
      nlinarith
    have hpStar : optimalPolicyGeneral α t μ σSq = 0 := by
      rw [optimalPolicyGeneral_def, max_eq_right hNeg.le, min_eq_right (le_max_right _ _)]
    rw [hpStar, policySubObj_def, policySubObj_def, linkRate_zero, sub_zero,
      max_eq_right ht.le]
    have hRateNonneg : 0 ≤ linkRate p σSq := linkRate_nonneg hp hσ
    rw [max_eq_right (by linarith)]
    nlinarith

theorem policySubSup_eq_optimalPolicy {α t μ σSq : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hσ : 0 < σSq)
    (ht : 0 ≤ t) :
    policySubSup α t μ σSq = policySubObj α t μ σSq (optimalPolicy α t μ σSq) := by
  rw [policySubSup_def]
  apply le_antisymm
  · refine csSup_le ⟨policySubObj α t μ σSq 0, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact optimalPolicy_is_maximizer hα hμ hσ ht hp
  · exact le_csSup ⟨policySubObj α t μ σSq (optimalPolicy α t μ σSq), by
      rintro _ ⟨p, hp, rfl⟩; exact optimalPolicy_is_maximizer hα hμ hσ ht hp⟩
      ⟨optimalPolicy α t μ σSq, optimalPolicy_nonneg ht hσ, rfl⟩

theorem policySubSup_eq_optimalPolicyGeneral {α t μ σSq : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hσ : 0 < σSq) :
    policySubSup α t μ σSq = policySubObj α t μ σSq (optimalPolicyGeneral α t μ σSq) := by
  rw [policySubSup_def]
  apply le_antisymm
  · refine csSup_le ⟨policySubObj α t μ σSq 0, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact optimalPolicyGeneral_is_maximizer hα hμ hσ hp
  · exact le_csSup ⟨policySubObj α t μ σSq (optimalPolicyGeneral α t μ σSq), by
      rintro _ ⟨p, hp, rfl⟩; exact optimalPolicyGeneral_is_maximizer hα hμ hσ hp⟩
      ⟨optimalPolicyGeneral α t μ σSq, optimalPolicyGeneral_nonneg α t μ σSq, rfl⟩

/-- Verbatim Equation (12) representation of `varSubObj` for $t \ge 0$:
$\mathrm{varSubObj}(\alpha, \mu, \sigma^2, t) =
t - \mathbb{E}[\alpha^{-1}(t - \log(1 + p^*/\sigma^2))_+ + \mu p^*]$. -/
theorem varSubObj_eq_tex_eqn12 {N_U : ℕ} {α μ t : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) (ht : 0 ≤ t) :
    varSubObj α μ σSq t =
      t - empExpect fun i ↦
        α⁻¹ * max (t - linkRate (optimalPolicy α t μ (σSq i)) (σSq i)) 0 +
          μ * optimalPolicy α t μ (σSq i) := by
  rw [varSubObj_def]
  have hFun : (fun i : Fin N_U ↦ policySubSup α t μ (σSq i)) =
      fun i ↦ (-1 : ℝ) * (α⁻¹ * max (t - linkRate (optimalPolicy α t μ (σSq i)) (σSq i)) 0 +
        μ * optimalPolicy α t μ (σSq i)) := by
    ext i
    rw [policySubSup_eq_optimalPolicy hα hμ (hσ i) ht, policySubObj_def]
    ring
  rw [hFun, empExpect_smul]
  ring

/-- Boundary counterexample to Equation (11) when $t < 0$: at $t = -1$, $\alpha = 1/2$, $\mu = 1$,
and $\sigma^2 = 1$, the literal formula in Equation (11) produces $e^{-1} - 1 < 0$, which
violates the nonnegativity constraint $p \ge 0$ of Equation (10). -/
theorem optimalPolicy_neg_t_counterexample :
    optimalPolicy (1 / 2) (-1) 1 1 < 0 := by
  rw [optimalPolicy_def]
  have hExp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact min_lt_iff.mpr (Or.inr (by linarith))

/-! ### Section 4 Cutoff, Rate-Decay, and Classical Waterfilling Characterizations -/

/-- Statistical cutoff characterization (Section 4): terminals with noise variance
$\sigma^2 \le e^{-t}/(\mu\alpha)$ receive power $\sigma^2(e^t - 1)$ and achieve equal
transmission rate $t$. -/
theorem optimalPolicy_rate_eq_var_of_le_cutoff {α t μ σSq : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hσ : 0 < σSq) (hCut : σSq ≤ Real.exp (-t) / (μ * α)) :
    optimalPolicy α t μ σSq = σSq * (Real.exp t - 1) ∧
      linkRate (optimalPolicy α t μ σSq) σSq = t := by
  have hμα : 0 < μ * α := mul_pos hμ hα
  have hMul : σSq * Real.exp t ≤ (μ * α)⁻¹ := by
    have h1 : σSq * (μ * α) ≤ Real.exp (-t) := (le_div_iff₀ hμα).mp hCut
    have h2 : σSq * Real.exp t * (μ * α) ≤ 1 := by
      calc σSq * Real.exp t * (μ * α) = (σSq * (μ * α)) * Real.exp t := by ring
        _ ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
        _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
        _ = 1 := by simp
    have h3 : σSq * Real.exp t * (μ * α) ≤ (μ * α)⁻¹ * (μ * α) := by
      rwa [inv_mul_cancel₀ hμα.ne']
    exact le_of_mul_le_mul_right h3 hμα
  have hCapLe : σSq * (Real.exp t - 1) ≤ max ((μ * α)⁻¹ - σSq) 0 := by
    have hExpand : σSq * (Real.exp t - 1) = σSq * Real.exp t - σSq := by ring
    exact le_trans (by linarith) (le_max_left _ _)
  have hpStar : optimalPolicy α t μ σSq = σSq * (Real.exp t - 1) := by
    rw [optimalPolicy_def, min_eq_right hCapLe]
  exact ⟨hpStar, by rw [hpStar]; exact linkRate_exp_sub_one hσ⟩

/-- Cell-edge waterfilling characterization (Section 4): for $t \ge 0$, terminals beyond the
statistical cutoff $\sigma^2 > e^{-t}/(\mu\alpha)$ follow the waterfilling allocation
$((\mu\alpha)^{-1} - \sigma^2)_+$. -/
theorem optimalPolicy_eq_waterfilling_of_gt_cutoff {α t μ σSq : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hσ : 0 < σSq) (ht : 0 ≤ t) (hCut : Real.exp (-t) / (μ * α) < σSq) :
    optimalPolicy α t μ σSq = max ((μ * α)⁻¹ - σSq) 0 := by
  have hμα : 0 < μ * α := mul_pos hμ hα
  have hLt : (μ * α)⁻¹ < σSq * Real.exp t := by
    have h1 : Real.exp (-t) < σSq * (μ * α) := (div_lt_iff₀ hμα).mp hCut
    have h2 : 1 < σSq * Real.exp t * (μ * α) := by
      calc 1 = Real.exp (-t + t) := by simp
        _ = Real.exp (-t) * Real.exp t := Real.exp_add (-t) t
        _ < (σSq * (μ * α)) * Real.exp t := mul_lt_mul_of_pos_right h1 (Real.exp_pos t)
        _ = σSq * Real.exp t * (μ * α) := by ring
    exact (inv_lt_iff_one_lt_mul₀ hμα).mpr h2
  have hCapNonneg : 0 ≤ σSq * (Real.exp t - 1) :=
    mul_nonneg hσ.le (by linarith [Real.one_le_exp ht])
  have hMaxLt : max ((μ * α)⁻¹ - σSq) 0 ≤ σSq * (Real.exp t - 1) := by
    rcases le_total ((μ * α)⁻¹ - σSq) 0 with hNeg | hPos
    · rwa [max_eq_right hNeg]
    · rw [max_eq_left hPos]
      have hExpand : σSq * (Real.exp t - 1) = σSq * Real.exp t - σSq := by ring
      linarith
  rw [optimalPolicy_def, min_eq_left hMaxLt]

/-- Cell-edge rate decay characterization (Section 4): beyond the statistical cutoff
$\sigma^2 > e^{-t}/(\mu\alpha)$, the achieved rate is
$\max(\log((\mu\alpha\sigma^2)^{-1}), 0)$, which is antitone in $\sigma^2$. -/
theorem optimalPolicy_rate_of_gt_cutoff {α t μ σSq : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hσ : 0 < σSq) (ht : 0 ≤ t) (hCut : Real.exp (-t) / (μ * α) < σSq) :
    linkRate (optimalPolicy α t μ σSq) σSq = max (Real.log ((μ * α * σSq)⁻¹)) 0 := by
  have hμα : 0 < μ * α := mul_pos hμ hα
  rw [optimalPolicy_eq_waterfilling_of_gt_cutoff hα hμ hσ ht hCut]
  rcases le_total ((μ * α)⁻¹ - σSq) 0 with hNeg | hPos
  · rw [max_eq_right hNeg, linkRate_zero]
    have hGe1 : 1 ≤ μ * α * σSq := by
      have h1 : (μ * α)⁻¹ ≤ σSq := sub_nonpos.mp hNeg
      calc 1 = (μ * α) * (μ * α)⁻¹ := (mul_inv_cancel₀ hμα.ne').symm
        _ ≤ (μ * α) * σSq := mul_le_mul_of_nonneg_left h1 hμα.le
        _ = μ * α * σSq := by ring
    have hInvLe1 : (μ * α * σSq)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hGe1
    exact (max_eq_right (Real.log_nonpos (inv_pos.mpr (mul_pos hμα hσ)).le hInvLe1)).symm
  · rw [max_eq_left hPos, linkRate_def]
    have hArg : 1 + ((μ * α)⁻¹ - σSq) / σSq = (μ * α * σSq)⁻¹ := by
      field_simp [hσ.ne', hμα.ne']
      ring
    have hInvGe1 : 1 ≤ (μ * α * σSq)⁻¹ := by
      have h1 : σSq ≤ (μ * α)⁻¹ := sub_nonneg.mp hPos
      have h2 : μ * α * σSq ≤ 1 := by
        calc μ * α * σSq = (μ * α) * σSq := by ring
          _ ≤ (μ * α) * (μ * α)⁻¹ := mul_le_mul_of_nonneg_left h1 hμα.le
          _ = 1 := mul_inv_cancel₀ hμα.ne'
      exact one_le_inv₀ (mul_pos hμα hσ) |>.mpr h2
    rw [hArg, max_eq_left (Real.log_nonneg hInvGe1)]

/-- Classical waterfilling limit at $\alpha = 1$ (Section 4): when $\alpha = 1$ and the VaR cap
exceeds the waterfilling level, `optimalPolicy 1 t μ σSq = max (μ⁻¹ - σSq) 0`. -/
theorem optimalPolicy_one_eq_classical_waterfilling {t μ σSq : ℝ}
    (hCap : max (μ⁻¹ - σSq) 0 ≤ σSq * (Real.exp t - 1)) :
    optimalPolicy 1 t μ σSq = max (μ⁻¹ - σSq) 0 := by
  rw [optimalPolicy_def, mul_one, min_eq_left hCap]

/-! ### Interchangeability Identity and Extended-Real Dual Agreement -/

/-- Uniform upper bound on `varSubObj` for $\alpha \in (0, 1]$ and $\mu > 0$. -/
theorem varSubObj_bddAbove {N_U : ℕ} (hN : 0 < N_U) {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    BddAbove (Set.range (varSubObj α μ σSq)) := by
  have : Nonempty (Fin N_U) := Fin.pos_iff_nonempty.mp hN
  let cOff := empExpect fun i ↦ α⁻¹ * max ((μ * α * σSq i)⁻¹ - 1) 0
  let tCut := max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin N_U ↦ Real.log ((μ * α * σSq i)⁻¹))) + cOff
  refine ⟨tCut, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [varSubObj_def]
  by_cases ht : t ≤ tCut
  · have hNonpos : empExpect (fun i ↦ policySubSup α t μ (σSq i)) ≤ 0 := by
      rw [empExpect_def]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦ ?_)
      rw [policySubSup_eq_optimalPolicyGeneral hα hμ (hσ i), policySubObj_def]
      have h1 : 0 ≤ α⁻¹ * max (t - linkRate (optimalPolicyGeneral α t μ (σSq i)) (σSq i)) 0 :=
        mul_nonneg (by positivity) (le_max_right _ _)
      have h2 : 0 ≤ μ * optimalPolicyGeneral α t μ (σSq i) :=
        mul_nonneg hμ.le (optimalPolicyGeneral_nonneg _ _ _ _)
      linarith
    linarith
  · push Not at ht
    have hcOffNonneg : 0 ≤ cOff := by
      dsimp [cOff]
      rw [empExpect_def]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (le_max_right _ _))
    have htPos : 0 < t := by
      have h0 : 0 ≤ tCut := add_nonneg (le_max_left _ _) hcOffNonneg
      exact lt_of_le_of_lt h0 ht
    have hAllEdge : ∀ i : Fin N_U, Real.exp (-t) / (μ * α) < σSq i := by
      intro i
      have hLogLeCut : Real.log ((μ * α * σSq i)⁻¹) ≤ tCut := by
        have h1 : Real.log ((μ * α * σSq i)⁻¹) ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin N_U ↦ Real.log ((μ * α * σSq j)⁻¹)) :=
          Finset.le_sup' (fun j : Fin N_U ↦ Real.log ((μ * α * σSq j)⁻¹)) (Finset.mem_univ i)
        have h2 := h1.trans (le_max_right 0 _)
        dsimp [tCut]
        linarith
      have hLogLt : Real.log ((μ * α * σSq i)⁻¹) < t := lt_of_le_of_lt hLogLeCut ht
      have hμα : 0 < μ * α := mul_pos hμ hα
      have hInvLt : (μ * α * σSq i)⁻¹ < Real.exp t := by
        rw [← Real.exp_log (inv_pos.mpr (mul_pos hμα (hσ i)))]
        exact Real.exp_lt_exp.mpr hLogLt
      have h1 : 1 < Real.exp t * (μ * α * σSq i) :=
        (inv_lt_iff_one_lt_mul₀ (mul_pos hμα (hσ i))).mp hInvLt
      rw [div_lt_iff₀ hμα]
      calc Real.exp (-t) = Real.exp (-t) * 1 := (mul_one _).symm
        _ < Real.exp (-t) * (Real.exp t * (μ * α * σSq i)) :=
            mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
        _ = (Real.exp (-t) * Real.exp t) * (μ * α * σSq i) := by ring
        _ = σSq i * (μ * α) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm]
    have hBoundEach : ∀ i : Fin N_U,
        policySubSup α t μ (σSq i) ≤ -α⁻¹ * t + α⁻¹ * max ((μ * α * σSq i)⁻¹ - 1) 0 := by
      intro i
      rw [policySubSup_eq_optimalPolicy hα hμ (hσ i) htPos.le,
        optimalPolicy_eq_waterfilling_of_gt_cutoff hα hμ (hσ i) htPos.le (hAllEdge i)]
      have hOffNonneg : 0 ≤ α⁻¹ * max ((μ * α * σSq i)⁻¹ - 1) 0 :=
        mul_nonneg (by positivity) (le_max_right _ _)
      rcases le_total ((μ * α)⁻¹ - σSq i) 0 with hNeg | hPos
      · rw [max_eq_right hNeg, policySubObj_def, linkRate_zero, sub_zero,
          max_eq_left htPos.le, mul_zero, sub_zero]
        linarith
      · rw [max_eq_left hPos, policySubObj_def]
        have h1 : t - linkRate ((μ * α)⁻¹ - σSq i) (σSq i) ≤
            max (t - linkRate ((μ * α)⁻¹ - σSq i) (σSq i)) 0 := le_max_left _ _
        have h2 : 0 ≤ μ * ((μ * α)⁻¹ - σSq i) := mul_nonneg hμ.le hPos
        have h3 : -α⁻¹ * max (t - linkRate ((μ * α)⁻¹ - σSq i) (σSq i)) 0 ≤
            -α⁻¹ * (t - linkRate ((μ * α)⁻¹ - σSq i) (σSq i)) := by nlinarith [inv_pos.mpr hα]
        have hμα : 0 < μ * α := mul_pos hμ hα
        have hArg : 1 + ((μ * α)⁻¹ - σSq i) / σSq i = (μ * α * σSq i)⁻¹ := by
          field_simp [(hσ i).ne', hμα.ne']
          ring
        have hLog : linkRate ((μ * α)⁻¹ - σSq i) (σSq i) ≤ max ((μ * α * σSq i)⁻¹ - 1) 0 := by
          rw [linkRate_def, hArg]
          exact (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hμα (hσ i)))).trans
            (le_max_left _ _)
        have hRateLe : α⁻¹ * linkRate ((μ * α)⁻¹ - σSq i) (σSq i) ≤
            α⁻¹ * max ((μ * α * σSq i)⁻¹ - 1) 0 :=
          mul_le_mul_of_nonneg_left hLog (by positivity)
        have hExpand : -α⁻¹ * (t - linkRate ((μ * α)⁻¹ - σSq i) (σSq i)) =
            -α⁻¹ * t + α⁻¹ * linkRate ((μ * α)⁻¹ - σSq i) (σSq i) := by ring
        linarith
    have hExpLe : empExpect (fun i ↦ policySubSup α t μ (σSq i)) ≤ -α⁻¹ * t + cOff := by
      calc empExpect (fun i ↦ policySubSup α t μ (σSq i))
          ≤ empExpect (fun i ↦ -α⁻¹ * t + α⁻¹ * max ((μ * α * σSq i)⁻¹ - 1) 0) :=
            empExpect_mono hBoundEach
        _ = -α⁻¹ * t + cOff := by
            rw [empExpect_add, empExpect_const hN]
    have hOneLe : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
    have hLeZero : t + (-α⁻¹ * t) ≤ 0 := by nlinarith
    have hMaxNonneg : 0 ≤ max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin N_U ↦ Real.log ((μ * α * σSq i)⁻¹))) := le_max_left _ _
    dsimp [tCut]
    linarith

/-- Upper boundedness of the Lagrangian range for $\mu > 0$. -/
theorem lagrangian_bddAbove {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    BddAbove { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
      v = lagrangian α P₀ σSq p t μ } := by
  obtain ⟨B, hB⟩ := varSubObj_bddAbove hN hα hα1 hμ hσ
  refine ⟨μ * (P₀ / (N_U : ℝ)) + B, ?_⟩
  rintro _ ⟨p, t, hp, rfl⟩
  rw [lagrangian_eq_add_empExpect_policySubObj]
  have hPoint : empExpect (fun i ↦ policySubObj α t μ (σSq i) (p i)) ≤
      empExpect (fun i ↦ policySubSup α t μ (σSq i)) := by
    refine empExpect_mono fun i ↦ ?_
    rw [policySubSup_eq_optimalPolicyGeneral hα hμ (hσ i)]
    exact optimalPolicyGeneral_is_maximizer hα hμ (hσ i) (hp i)
  have hVar : varSubObj α μ σSq t ≤ B := hB ⟨t, rfl⟩
  rw [varSubObj_def] at hVar
  linarith

/-- For $\mu > 0$, `dualFuncEReal` agrees with the real-valued `dualFunc`. -/
theorem dualFuncEReal_of_pos {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    dualFuncEReal α P₀ σSq μ = (dualFunc α P₀ σSq μ : EReal) := by
  rw [dualFuncEReal_def, dualFunc_def]
  have hBdd := lagrangian_bddAbove hN P₀ hα hα1 hμ hσ
  have hNe : { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
      v = lagrangian α P₀ σSq p t μ }.Nonempty :=
    ⟨lagrangian α P₀ σSq (fun _ ↦ 0) 0 μ, ⟨fun _ ↦ 0, 0, fun _ ↦ le_rfl, rfl⟩⟩
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨p, t, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hBdd ⟨p, t, hp, rfl⟩)
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    cases x with
    | bot => exact bot_le
    | top => exact (not_lt_of_ge le_top hx).elim
    | coe r =>
      have hr : r < sSup { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
          v = lagrangian α P₀ σSq p t μ } := EReal.coe_lt_coe_iff.mp hx
      obtain ⟨v, ⟨p, t, hp, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hNe hr
      exact (EReal.coe_le_coe_iff.mpr hv.le).trans (le_sSup ⟨p, t, hp, rfl⟩)

/-- Interchangeability decomposition of the dual function $q(\mu)$ (Section 3): for $N_U > 0$,
$\alpha \in (0, 1]$, $\mu > 0$, and $\sigma_i^2 > 0$,
$q(\mu) = \mu \bar{P}_0 + \sup_{t \in \mathbb{R}} \left\{ t + \mathbb{E}\left[\sup_{p \ge 0}
(-\alpha^{-1}(t - r(p, \sigma^2))_+ - \mu p)\right] \right\}$. -/
theorem dualFunc_eq_add_sSup_varSubObj {N_U : ℕ} (hN : 0 < N_U) {α P₀ μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    dualFunc α P₀ σSq μ = μ * (P₀ / (N_U : ℝ)) + sSup (Set.range (varSubObj α μ σSq)) := by
  have hBddVar : BddAbove (Set.range (varSubObj α μ σSq)) :=
    varSubObj_bddAbove hN hα hα1 hμ hσ
  have hBddLag := lagrangian_bddAbove hN P₀ hα hα1 hμ hσ
  rw [dualFunc_def]
  apply le_antisymm
  · refine csSup_le ⟨lagrangian α P₀ σSq (fun _ ↦ 0) 0 μ,
        ⟨fun _ ↦ 0, 0, fun _ ↦ le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨p, t, hp, rfl⟩
    rw [lagrangian_eq_add_empExpect_policySubObj]
    have hPoint : empExpect (fun i ↦ policySubObj α t μ (σSq i) (p i)) ≤
        empExpect (fun i ↦ policySubSup α t μ (σSq i)) := by
      refine empExpect_mono fun i ↦ ?_
      rw [policySubSup_eq_optimalPolicyGeneral hα hμ (hσ i)]
      exact optimalPolicyGeneral_is_maximizer hα hμ (hσ i) (hp i)
    have hSupLe : varSubObj α μ σSq t ≤ sSup (Set.range (varSubObj α μ σSq)) :=
      le_csSup hBddVar ⟨t, rfl⟩
    rw [varSubObj_def] at hSupLe
    linarith
  · have hDiv : sSup (Set.range (varSubObj α μ σSq)) ≤
        sSup { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
          v = lagrangian α P₀ σSq p t μ } - μ * (P₀ / (N_U : ℝ)) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      let pStar : Fin N_U → ℝ := fun i ↦ optimalPolicyGeneral α t μ (σSq i)
      have hpStar : ∀ i, 0 ≤ pStar i := fun i ↦ optimalPolicyGeneral_nonneg _ _ _ _
      have hMem : lagrangian α P₀ σSq pStar t μ ∈ { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ),
          (∀ i, 0 ≤ p i) ∧ v = lagrangian α P₀ σSq p t μ } := ⟨pStar, t, hpStar, rfl⟩
      have hLe : lagrangian α P₀ σSq pStar t μ ≤ sSup _ := le_csSup hBddLag hMem
      have hEq : lagrangian α P₀ σSq pStar t μ =
          μ * (P₀ / (N_U : ℝ)) + varSubObj α μ σSq t := by
        rw [lagrangian_eq_add_empExpect_policySubObj, varSubObj_def, add_assoc]
        refine congrArg (μ * (P₀ / (N_U : ℝ)) + ·) ?_
        refine congrArg (t + ·) (congrArg empExpect (funext fun i ↦ ?_))
        exact (policySubSup_eq_optimalPolicyGeneral hα hμ (hσ i)).symm
      linarith
    linarith

end Papers.arxiv_2507_10838
