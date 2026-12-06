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

public import Papers.arxiv_2507_10838.OptimalVar
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact

/-!
# Strong Duality, Dual Subgradients, Section 4 Limits, and Optimal Dual Set

Weak duality (in both `ℝ` and `EReal` over $\mu \ge 0$), dual attainment at `optimalVar`, dual
subgradient inequality, convexity and continuity of $q(\mu)$ on $(0, \infty)$, coercivity,
existence of a strictly positive dual minimizer $\mu^* > 0$, exact strong duality
$P_R^* = D_R^* = q(\mu^*)$ (including exact Equation (13) equality $\Phi(t^*) = 1 - \alpha$ and
$t^* > 0$ for $\alpha < 1$), policy-vs-vector primal equivalence (Equation (6)), Section 4
Remark 4 equal-rate terminal count ($\ge N_U - N_\alpha + 1$), the $\alpha = 1$ bridge to
`InformationTheory.waterFillingAlloc`, and compactness of the optimal dual set
$\mathcal{D} = [0, K_{\mathcal{D}}]$ (Lemma 2) over all $\mu \ge 0$.

## Main declarations

- `slaterVector`, `slaterVector_zero`: strict feasibility condition
  $\mathbb{E}[\bar{p}] < \bar{P}_0 = P_0 / N_U$.
- `cvarPrimalObj_le_lagrangian`, `cvarPrimalOptimalValue_le_dualFunc`,
  `cvarPrimalOptimalValue_le_dualFuncEReal`, `cvarPrimalOptimalValue_le_dualOptimalValueEReal`:
  weak duality over all $\mu \ge 0$.
- `dualFunc_eq_lagrangian_of_var_maximizer`, `dualFunc_eq_lagrangian_optimalVar`: attainment
  of $q(\mu)$ at $(p^*(\mu), t^*(\mu))$ from Theorems 1 and 2.
- `dualFunc_subgradient_le`, `convexOn_dualFunc`, `continuousOn_dualFunc`: subgradient
  inequality, convexity, and continuity of $q$ on $(0, \infty)$.
- `exists_dual_minimizer_and_strong_duality`, `strong_duality_cvar`: existence of $\mu^* > 0$,
  budget tightness, exact $\Phi(t^*) = 1 - \alpha$, and strong duality
  $P_R^* = D_R^* = q(\mu^*)$ in both `EReal` and `ℝ`.
- `cvarPrimalPolicyOptimalValue`, `cvarPrimalPolicyOptimalValue_eq_cvarPrimalOptimalValue`:
  equivalence of policy-function optimization $p : \mathbb{R} \to \mathbb{R}$ and vector
  optimization $p : \mathrm{Fin}\ N_U \to \mathbb{R}$ in Equation (6).
- `card_equal_rate_ge_of_optimal`: Section 4 Remark 4 equal-rate count ($\ge N_U - N_\alpha + 1$
  proximal terminals attain identical rate $t^*$).
- `waterFillingTotal`, `waterFillingLevel`, `waterFillingAlloc`,
  `optimalPolicy_one_eq_waterFillingAlloc`, `cvarPrimalOptimalValue_one_eq_waterFilling`:
  Section 4 classical waterfilling limit at $\alpha = 1$ via `waterFillingAlloc`.
- `dualBoundConst`, `optimalDualSet`, `optimal_dual_mem_optimalDualSet_ereal`,
  `optimal_dual_mem_optimalDualSet`, `dualBoundConst_zero_counterexample`: **Lemma 2**
  (`main.tex:258-265`) over all $\mu^* \ge 0$ and boundary counterexample at $\tilde{\mu} = 0$.

## Source correspondence

- `main.tex` (`arXiv:2507.10838v1`), Section 2 Equations (6)–(9) (`main.tex:159-183`),
  Section 3.3 Lemma 2 (`main.tex:258-265`), and Section 4 Remark 4 & $\alpha \to 1$
  classical waterfilling limit (`main.tex:308, 351`).
-/

public section

namespace Papers.arxiv_2507_10838

/-! ### Slater Condition and Weak Duality -/

/-- Strict feasibility (Slater's condition) for the $\mathrm{CVaR}$ primal problem (Equation (6)):
$\bar{p}_i \ge 0$ for all $i \in [N_U]$ and $\mathbb{E}[\bar{p}] < \bar{P}_0 = P_0 / N_U$. -/
def slaterVector {N_U : ℕ} (P₀ : ℝ) (pBar : Fin N_U → ℝ) : Prop :=
  (∀ i, 0 ≤ pBar i) ∧ empExpect pBar < P₀ / (N_U : ℝ)

theorem slaterVector_def {N_U : ℕ} (P₀ : ℝ) (pBar : Fin N_U → ℝ) :
    slaterVector P₀ pBar ↔ (∀ i, 0 ≤ pBar i) ∧ empExpect pBar < P₀ / (N_U : ℝ) := by
  rw [slaterVector]

theorem slaterVector_zero {N_U : ℕ} (hN : 0 < N_U) {P₀ : ℝ} (hP : 0 < P₀) :
    slaterVector P₀ (fun _ : Fin N_U ↦ 0) := by
  rw [slaterVector_def]
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  rw [empExpect_const hN]
  exact div_pos hP (Nat.cast_pos.mpr hN)

theorem cvarPrimalObj_le_lagrangian {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    {p : Fin N_U → ℝ} (hp : cvarPrimalFeasible P₀ p) (t : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    cvarPrimalObj α σSq p t ≤ lagrangian α P₀ σSq p t μ := by
  rw [cvarPrimalFeasible_def] at hp
  rw [lagrangian_eq_cvarPrimalObj_add]
  have hDiff : 0 ≤ P₀ / (N_U : ℝ) - empExpect p := sub_nonneg.mpr hp.2
  linarith [mul_nonneg hμ hDiff]

theorem lagrangian_le_dualFunc {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) {p : Fin N_U → ℝ}
    (hp : ∀ i, 0 ≤ p i) (t : ℝ) :
    lagrangian α P₀ σSq p t μ ≤ dualFunc α P₀ σSq μ := by
  rw [dualFunc_def]
  exact le_csSup (lagrangian_bddAbove hN P₀ hα hα1 hμ hσ) ⟨p, t, hp, rfl⟩

theorem cvarPrimalOptimalValue_le_dualFunc {N_U : ℕ} (hN : 0 < N_U) {α P₀ μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hP : 0 ≤ P₀) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    cvarPrimalOptimalValue P₀ α σSq ≤ dualFunc α P₀ σSq μ := by
  rw [cvarPrimalOptimalValue_def]
  refine csSup_le ?_ ?_
  · refine ⟨cvarPrimalObj α σSq (fun _ ↦ 0) 0, ⟨fun _ ↦ 0, 0, ?_, rfl⟩⟩
    rw [cvarPrimalFeasible_def, empExpect_const hN]
    exact ⟨fun _ ↦ le_rfl, div_nonneg hP (Nat.cast_nonneg N_U)⟩
  · rintro _ ⟨p, t, hp, rfl⟩
    have hp' := (cvarPrimalFeasible_def P₀ p).mp hp
    exact (cvarPrimalObj_le_lagrangian α P₀ σSq hp t hμ.le).trans
      (lagrangian_le_dualFunc hN P₀ hα hα1 hμ hσ hp'.1 t)

/-- Extended-real weak duality holding for all $\mu \ge 0$ (including $\mu = 0$, where
$q(0) = +\infty$). -/
theorem cvarPrimalOptimalValue_le_dualFuncEReal {N_U : ℕ} (hN : 0 < N_U) {α P₀ μ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hP : 0 ≤ P₀) (hμ : 0 ≤ μ) {σSq : Fin N_U → ℝ}
    (hσ : ∀ i, 0 < σSq i) :
    (cvarPrimalOptimalValue P₀ α σSq : EReal) ≤ dualFuncEReal α P₀ σSq μ := by
  rcases eq_or_lt_of_le hμ with rfl | hμPos
  · rw [dualFuncEReal_zero hN α P₀ hσ]
    exact le_top
  · rw [dualFuncEReal_of_pos hN P₀ hα hα1 hμPos hσ]
    exact EReal.coe_le_coe_iff.mpr
      (cvarPrimalOptimalValue_le_dualFunc hN hα hα1 hP hμPos hσ)

/-- Extended-real weak duality $P_R^* \le D_R^* = \inf_{\mu \ge 0} q(\mu)$. -/
theorem cvarPrimalOptimalValue_le_dualOptimalValueEReal {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hP : 0 ≤ P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    (cvarPrimalOptimalValue P₀ α σSq : EReal) ≤ dualOptimalValueEReal α P₀ σSq := by
  rw [dualOptimalValueEReal_def]
  refine le_sInf ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact cvarPrimalOptimalValue_le_dualFuncEReal hN hα hα1 hP hμ hσ

/-! ### Dual Attainment, Subgradients, Convexity, and Continuity -/

/-- Attainment of the dual function $q(\mu) = \mathcal{L}(p^*(\mu), t^*(\mu), \mu)$ at any
VaR maximizer $t^* \ge 0$ from Theorem 2 and resource policy $p^*$ from Theorem 1. -/
theorem dualFunc_eq_lagrangian_of_var_maximizer {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ tStar : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (htStar : 0 ≤ tStar)
    (hMax : ∀ t : ℝ, 0 ≤ t → varSubObj α μ σSq t ≤ varSubObj α μ σSq tStar) :
    dualFunc α P₀ σSq μ =
      lagrangian α P₀ σSq (fun i ↦ optimalPolicy α tStar μ (σSq i)) tStar μ := by
  have hGlobal : ∀ t : ℝ, varSubObj α μ σSq t ≤ varSubObj α μ σSq tStar := by
    intro t
    rcases le_total t 0 with ht | ht
    · exact (varSubObj_le_zero_of_nonpos hN hα hμ hσ ht).trans (hMax 0 le_rfl)
    · exact hMax t ht
  have hSup : sSup (Set.range (varSubObj α μ σSq)) = varSubObj α μ σSq tStar := by
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      exact hGlobal t
    · exact le_csSup (varSubObj_bddAbove hN hα hα1 hμ hσ) ⟨tStar, rfl⟩
  rw [dualFunc_eq_add_sSup_varSubObj hN hα hα1 hμ hσ, hSup, varSubObj_def,
    lagrangian_eq_add_empExpect_policySubObj, add_assoc]
  refine congrArg (μ * (P₀ / (N_U : ℝ)) + ·) ?_
  refine congrArg (tStar + ·) (congrArg empExpect (funext fun i ↦ ?_))
  exact policySubSup_eq_optimalPolicy hα hμ (hσ i) htStar

/-- Dual attainment at the canonical VaR level `optimalVar α μ σSq`. -/
theorem dualFunc_eq_lagrangian_optimalVar {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    dualFunc α P₀ σSq μ =
      lagrangian α P₀ σSq (fun i ↦ optimalPolicy α (optimalVar α μ σSq) μ (σSq i))
        (optimalVar α μ σSq) μ :=
  dualFunc_eq_lagrangian_of_var_maximizer hN P₀ hα hα1 hμ hσ (optimalVar_nonneg α μ σSq)
    (fun t _ ↦ (optimalVar_kkt hN hα hα1 hμ hσ).1 t)

/-- Every dual multiplier $\mu > 0$ admits an optimal primal pair $(p^*, t^*)$ with $p^* \ge 0$,
$t^* \ge 0$, KKT VaR optimality, and $q(\mu) = \mathcal{L}(p^*, t^*, \mu)$. -/
theorem exists_dual_attaining_pair {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ∃ tStar : ℝ, 0 ≤ tStar ∧
      varStationarityLhs α μ σSq tStar ≤ 1 - α ∧
      (tStar = 0 ∨ varStationarityLhs α μ σSq tStar = 1 - α) ∧
      dualFunc α P₀ σSq μ =
        lagrangian α P₀ σSq (fun i ↦ optimalPolicy α tStar μ (σSq i)) tStar μ := by
  obtain ⟨_, hLe, hOr⟩ := optimalVar_kkt hN hα hα1 hμ hσ
  exact ⟨optimalVar α μ σSq, optimalVar_nonneg α μ σSq, hLe, hOr,
    dualFunc_eq_lagrangian_optimalVar hN P₀ hα hα1 hμ hσ⟩

/-- Subgradient inequality for $q(\mu)$ (Equation (15)): whenever $(p^*, t^*)$ attains
$q(\mu_1) = \mathcal{L}(p^*, t^*, \mu_1)$ with $p^* \ge 0$, the constraint residual
$g_\mu = \bar{P}_0 - \mathbb{E}[p^*]$ is a subgradient of $q$ at $\mu_1$:
$q(\mu_1) + (\bar{P}_0 - \mathbb{E}[p^*])(\mu_2 - \mu_1) \le q(\mu_2)$ for all $\mu_2 > 0$. -/
theorem dualFunc_subgradient_le {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ₁ μ₂ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ₂ : 0 < μ₂) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {pStar : Fin N_U → ℝ} (hp : ∀ i, 0 ≤ pStar i) (tStar : ℝ)
    (hAtt : dualFunc α P₀ σSq μ₁ = lagrangian α P₀ σSq pStar tStar μ₁) :
    dualFunc α P₀ σSq μ₁ + (P₀ / (N_U : ℝ) - empExpect pStar) * (μ₂ - μ₁) ≤
      dualFunc α P₀ σSq μ₂ := by
  have hLe : lagrangian α P₀ σSq pStar tStar μ₂ ≤ dualFunc α P₀ σSq μ₂ :=
    lagrangian_le_dualFunc hN P₀ hα hα1 hμ₂ hσ hp tStar
  have hDiff : lagrangian α P₀ σSq pStar tStar μ₂ =
      lagrangian α P₀ σSq pStar tStar μ₁ + (P₀ / (N_U : ℝ) - empExpect pStar) * (μ₂ - μ₁) := by
    rw [lagrangian_eq_cvarPrimalObj_add, lagrangian_eq_cvarPrimalObj_add]
    ring
  linarith

/-- Convexity of the dual function $q(\mu)$ on $(0, \infty)$. -/
theorem convexOn_dualFunc {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ConvexOn ℝ (Set.Ioi 0) (dualFunc α P₀ σSq) := by
  refine ⟨convex_Ioi 0, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  have hμMid : 0 < a * μ₁ + b * μ₂ := by
    rcases eq_or_lt_of_le ha with rfl | haPos
    · rw [zero_add] at hab
      rw [zero_mul, zero_add, hab, one_mul]
      exact hμ₂
    · have h1 : 0 < a * μ₁ := mul_pos haPos hμ₁
      have h2 : 0 ≤ b * μ₂ := mul_nonneg hb (le_of_lt hμ₂)
      linarith
  obtain ⟨tStar, ht0, _, _, hAtt⟩ := exists_dual_attaining_pair hN P₀ hα hα1 hμMid hσ
  let pStar : Fin N_U → ℝ := fun i ↦ optimalPolicy α tStar (a * μ₁ + b * μ₂) (σSq i)
  have hpStar : ∀ i, 0 ≤ pStar i := fun i ↦ optimalPolicy_nonneg ht0 (hσ i)
  let g := P₀ / (N_U : ℝ) - empExpect pStar
  have h1 : dualFunc α P₀ σSq (a * μ₁ + b * μ₂) + g * (μ₁ - (a * μ₁ + b * μ₂)) ≤
      dualFunc α P₀ σSq μ₁ :=
    dualFunc_subgradient_le hN P₀ hα hα1 hμ₁ hσ hpStar tStar hAtt
  have h2 : dualFunc α P₀ σSq (a * μ₁ + b * μ₂) + g * (μ₂ - (a * μ₁ + b * μ₂)) ≤
      dualFunc α P₀ σSq μ₂ :=
    dualFunc_subgradient_le hN P₀ hα hα1 hμ₂ hσ hpStar tStar hAtt
  have hComb : a * (dualFunc α P₀ σSq (a * μ₁ + b * μ₂) + g * (μ₁ - (a * μ₁ + b * μ₂))) +
      b * (dualFunc α P₀ σSq (a * μ₁ + b * μ₂) + g * (μ₂ - (a * μ₁ + b * μ₂))) ≤
      a * dualFunc α P₀ σSq μ₁ + b * dualFunc α P₀ σSq μ₂ :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hAlg : a * (dualFunc α P₀ σSq (a * μ₁ + b * μ₂) + g * (μ₁ - (a * μ₁ + b * μ₂))) +
      b * (dualFunc α P₀ σSq (a * μ₁ + b * μ₂) + g * (μ₂ - (a * μ₁ + b * μ₂))) =
      (a + b) * dualFunc α P₀ σSq (a * μ₁ + b * μ₂) +
        g * (1 - (a + b)) * (a * μ₁ + b * μ₂) := by ring
  rw [hAlg, hab] at hComb
  simp only [smul_eq_mul]
  linarith

/-- Continuity of the dual function $q(\mu)$ on $(0, \infty)$ via local Lipschitz continuity
from bounded dual subgradients. -/
theorem continuousOn_dualFunc {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ContinuousOn (dualFunc α P₀ σSq) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  let μLo := μ₀ / 2
  have hμLoPos : 0 < μLo := half_pos hμ₀
  let L := |P₀ / (N_U : ℝ)| + (μLo * α)⁻¹ + 1
  have hLPos : 0 < L := by positivity
  refine ⟨min μLo (ε / (2 * L)), lt_min hμLoPos (by positivity), fun μ hμ hDist ↦ ?_⟩
  have hMuGe : μLo ≤ μ := by
    have h1 : |μ - μ₀| < μLo := lt_of_lt_of_le (Real.dist_eq μ μ₀ ▸ hDist) (min_le_left _ _)
    have h2 := (abs_lt.mp h1).1
    have h3 : -(μ₀ / 2) < μ - μ₀ := h2
    have h4 : μ₀ / 2 ≤ μ := by linarith
    exact h4
  have hGradBound : ∀ ν : ℝ, μLo ≤ ν → 0 < ν →
      ∀ (t : ℝ), 0 ≤ t →
        |P₀ / (N_U : ℝ) - empExpect (fun i ↦ optimalPolicy α t ν (σSq i))| ≤ L := by
    intro ν hνGe hνPos t ht
    have hNonneg : 0 ≤ empExpect (fun i ↦ optimalPolicy α t ν (σSq i)) :=
      empExpect_nonneg fun i ↦ optimalPolicy_nonneg ht (hσ i)
    have hLe : empExpect (fun i ↦ optimalPolicy α t ν (σSq i)) ≤ (μLo * α)⁻¹ := by
      calc empExpect (fun i ↦ optimalPolicy α t ν (σSq i))
          ≤ empExpect (fun _ : Fin N_U ↦ (μLo * α)⁻¹) := by
            refine empExpect_mono fun i ↦ ?_
            rw [optimalPolicy_def]
            refine (min_le_left _ _).trans (max_le ?_ (by positivity))
            have h1 : (ν * α)⁻¹ ≤ (μLo * α)⁻¹ := by
              have hProd : (μLo * α) ≤ (ν * α) := mul_le_mul_of_nonneg_right hνGe hα.le
              have h2 : (ν * α)⁻¹ * (μLo * α) ≤ (μLo * α)⁻¹ * (μLo * α) := by
                rw [inv_mul_cancel₀ (mul_pos hμLoPos hα).ne']
                calc (ν * α)⁻¹ * (μLo * α) ≤ (ν * α)⁻¹ * (ν * α) :=
                      mul_le_mul_of_nonneg_left hProd (by positivity)
                  _ = 1 := inv_mul_cancel₀ (mul_pos hνPos hα).ne'
              exact le_of_mul_le_mul_right h2 (mul_pos hμLoPos hα)
            linarith [hσ i]
        _ = (μLo * α)⁻¹ := empExpect_const hN _
    rw [abs_le]
    have hAbs1 := neg_abs_le (P₀ / (N_U : ℝ))
    have hAbs2 := le_abs_self (P₀ / (N_U : ℝ))
    dsimp [L]
    constructor <;> linarith
  obtain ⟨t₀, ht₀, _, _, hAtt₀⟩ := exists_dual_attaining_pair hN P₀ hα hα1 hμ₀ hσ
  obtain ⟨t₁, ht₁, _, _, hAtt₁⟩ := exists_dual_attaining_pair hN P₀ hα hα1 hμ hσ
  have hSub₀ := dualFunc_subgradient_le hN P₀ hα hα1 hμ hσ
    (fun i ↦ optimalPolicy_nonneg ht₀ (hσ i)) t₀ hAtt₀
  have hSub₁ := dualFunc_subgradient_le hN P₀ hα hα1 hμ₀ hσ
    (fun i ↦ optimalPolicy_nonneg ht₁ (hσ i)) t₁ hAtt₁
  have hμ₀Pos : 0 < μ₀ := hμ₀
  have hμ₀Ge : μLo ≤ μ₀ := show μ₀ / 2 ≤ μ₀ by linarith
  have hg₀ := hGradBound μ₀ hμ₀Ge hμ₀ t₀ ht₀
  have hg₁ := hGradBound μ hMuGe hμ t₁ ht₁
  have hBnd₀ : |P₀ / (N_U : ℝ) - empExpect (fun i ↦ optimalPolicy α t₀ μ₀ (σSq i))| *
      |μ - μ₀| ≤ L * |μ - μ₀| :=
    mul_le_mul_of_nonneg_right hg₀ (abs_nonneg _)
  have hBnd₁ : |P₀ / (N_U : ℝ) - empExpect (fun i ↦ optimalPolicy α t₁ μ (σSq i))| *
      |μ₀ - μ| ≤ L * |μ - μ₀| := by
    rw [abs_sub_comm μ₀ μ]
    exact mul_le_mul_of_nonneg_right hg₁ (abs_nonneg _)
  have hProd₀ := neg_abs_le ((P₀ / (N_U : ℝ) - empExpect
    (fun i ↦ optimalPolicy α t₀ μ₀ (σSq i))) * (μ - μ₀))
  rw [abs_mul] at hProd₀
  have hProd₁ := neg_abs_le ((P₀ / (N_U : ℝ) - empExpect
    (fun i ↦ optimalPolicy α t₁ μ (σSq i))) * (μ₀ - μ))
  rw [abs_mul] at hProd₁
  have hDistEps : |μ - μ₀| < ε / (2 * L) :=
    lt_of_lt_of_le (Real.dist_eq μ μ₀ ▸ hDist) (min_le_right _ _)
  have hMulEps : L * |μ - μ₀| < ε / 2 := by
    have h1 : L * |μ - μ₀| < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hDistEps hLPos
    have h2 : L * (ε / (2 * L)) = ε / 2 := by field_simp [hLPos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Coercivity, Dual Minimizer Existence, and Strong Duality -/

private lemma dualFunc_ge_mul_avgBudget {N_U : ℕ} (hN : 0 < N_U) (P₀ : ℝ) {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    μ * (P₀ / (N_U : ℝ)) ≤ dualFunc α P₀ σSq μ := by
  have hLag : lagrangian α P₀ σSq (fun _ ↦ 0) 0 μ ≤ dualFunc α P₀ σSq μ :=
    lagrangian_le_dualFunc hN P₀ hα hα1 hμ hσ (fun _ ↦ le_rfl) 0
  have hVal : lagrangian α P₀ σSq (fun _ ↦ 0) 0 μ = μ * (P₀ / (N_U : ℝ)) := by
    simp only [lagrangian_def, empExpect_const hN, linkRate_zero, sub_self, max_self, mul_zero,
      sub_zero, zero_add]
  linarith

private lemma dualFunc_ge_log_sub_mu {N_U : ℕ} (hN : 0 < N_U) {α P₀ μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hP : 0 < P₀) (hμ : 0 < μ) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    let σMax := Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
    Real.log ((P₀ / (N_U : ℝ)) / σMax) - (P₀ / (N_U : ℝ)) - Real.log μ ≤ dualFunc α P₀ σSq μ := by
  intro σMax
  have hσMaxPos : 0 < σMax := lt_of_lt_of_le (hσ ⟨0, hN⟩)
    (Finset.le_sup' σSq (Finset.mem_univ ⟨0, hN⟩))
  let pBar : Fin N_U → ℝ := fun _ ↦ (P₀ / (N_U : ℝ)) / μ
  have hpBar : ∀ i, 0 ≤ pBar i := fun _ ↦ by positivity
  let tBar := Real.log (1 + (P₀ / (N_U : ℝ)) / (μ * σMax))
  have hLag : lagrangian α P₀ σSq pBar tBar μ ≤ dualFunc α P₀ σSq μ :=
    lagrangian_le_dualFunc hN P₀ hα hα1 hμ hσ hpBar tBar
  have hRateGe : ∀ i : Fin N_U, tBar ≤ linkRate (pBar i) (σSq i) := by
    intro i
    rw [linkRate_def]
    refine Real.log_le_log (by positivity) ?_
    have hLe : σSq i ≤ σMax := Finset.le_sup' σSq (Finset.mem_univ i)
    have h1 : (P₀ / (N_U : ℝ)) / (μ * σMax) ≤ (P₀ / (N_U : ℝ)) / (μ * σSq i) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hμ (hσ i))
        (mul_le_mul_of_nonneg_left hLe hμ.le)
    have h2 : pBar i / σSq i = (P₀ / (N_U : ℝ)) / (μ * σSq i) := by
      dsimp [pBar]
      rw [div_div]
    linarith
  have hZero : empExpect (fun i ↦ max (tBar - linkRate (pBar i) (σSq i)) 0) = 0 := by
    have hFun : (fun i : Fin N_U ↦ max (tBar - linkRate (pBar i) (σSq i)) 0) = fun _ ↦ 0 := by
      ext i
      exact max_eq_right (sub_nonpos.mpr (hRateGe i))
    rw [hFun, empExpect_const hN]
  have hLagVal : lagrangian α P₀ σSq pBar tBar μ =
      tBar + μ * (P₀ / (N_U : ℝ)) - P₀ / (N_U : ℝ) := by
    rw [lagrangian_def, hZero, empExpect_const hN]
    have hBudget : μ * (P₀ / (N_U : ℝ) - (P₀ / (N_U : ℝ)) / μ) =
        μ * (P₀ / (N_U : ℝ)) - P₀ / (N_U : ℝ) := by
      field_simp [hμ.ne']
    linarith
  have hLogGe : Real.log ((P₀ / (N_U : ℝ)) / σMax) - Real.log μ ≤ tBar := by
    have hEq : ((P₀ / (N_U : ℝ)) / σMax) / μ = (P₀ / (N_U : ℝ)) / (μ * σMax) := by
      rw [div_div, mul_comm]
    rw [← Real.log_div (by positivity) hμ.ne', hEq]
    refine Real.log_le_log (by positivity) ?_
    linarith
  have hMulNonneg : 0 ≤ μ * (P₀ / (N_U : ℝ)) := by positivity
  linarith

private lemma continuousOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Ioi 0)) :
    ContinuousOn (fun μ ↦ ∑ i ∈ s, f i μ) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | @insert a s' ha ih =>
    have hEq : (fun μ ↦ ∑ i ∈ insert a s', f i μ) = fun μ ↦ f a μ + ∑ i ∈ s', f i μ := by
      ext μ; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Existence of Dual Minimizer and Strong Duality** (Section 2, Equations (6)–(9)):
for $N_U > 0$, $\alpha \in (0, 1]$, $P_0 > 0$, and $\sigma_i^2 > 0$, there exists $\mu^* > 0$
such that, setting $t^* = \mathrm{optimalVar}\ \alpha\ \mu^*\ \sigma^2 \ge 0$ and
$p^*(\sigma_i^2) = \mathrm{optimalPolicy}\ \alpha\ t^*\ \mu^*\ \sigma_i^2 \ge 0$:
1. $\mu^*$ globally minimizes $q(\mu)$ over all $\mu \ge 0$ (in `EReal`, and over $\mu > 0$ in `ℝ`);
2. $t^* > 0$ whenever $\alpha < 1$, and exact Equation (13) stationarity $\Phi(t^*) = 1 - \alpha$
   holds for every $\alpha \in (0, 1]$;
3. $(p^*, t^*)$ is primal feasible with exact power budget equality
   $\mathbb{E}[p^*] = \bar{P}_0 = P_0 / N_U$;
4. Strong duality holds in both `EReal` and `ℝ`:
   $P_R^* = \mathrm{cvarPrimalObj}(p^*, t^*) = q(\mu^*) = D_R^*$. -/
theorem exists_dual_minimizer_and_strong_duality {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    ∃ μStar : ℝ,
      let tStar := optimalVar α μStar σSq
      0 < μStar ∧ 0 ≤ tStar ∧ (α < 1 → 0 < tStar) ∧
      (∀ μ : ℝ, 0 < μ → dualFunc α P₀ σSq μStar ≤ dualFunc α P₀ σSq μ) ∧
      (∀ μ : ℝ, 0 ≤ μ → dualFuncEReal α P₀ σSq μStar ≤ dualFuncEReal α P₀ σSq μ) ∧
      varStationarityLhs α μStar σSq tStar = 1 - α ∧
      empExpect (fun i ↦ optimalPolicy α tStar μStar (σSq i)) = P₀ / (N_U : ℝ) ∧
      cvarPrimalOptimalValue P₀ α σSq = dualFunc α P₀ σSq μStar ∧
      dualOptimalValueEReal α P₀ σSq = (cvarPrimalOptimalValue P₀ α σSq : EReal) ∧
      dualOptimalValue α P₀ σSq = cvarPrimalOptimalValue P₀ α σSq ∧
      cvarPrimalObj α σSq (fun i ↦ optimalPolicy α tStar μStar (σSq i)) tStar =
        cvarPrimalOptimalValue P₀ α σSq := by
  have hAvgPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  let σMax := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
  let cLo := Real.log ((P₀ / (N_U : ℝ)) / σMax) - (P₀ / (N_U : ℝ))
  let q1 := dualFunc α P₀ σSq 1
  let μLo := min (1 / 2) (Real.exp (cLo - q1 - 1))
  have hμLoPos : 0 < μLo := lt_min (by norm_num) (Real.exp_pos _)
  have hμLoLe1 : μLo ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let μHi := max 2 ((|q1| + 1) / (P₀ / (N_U : ℝ)))
  have hμHiGe1 : 1 ≤ μHi := le_trans (by norm_num) (le_max_left _ _)
  have hCompact : IsCompact (Set.Icc μLo μHi) := isCompact_Icc
  have hSub : Set.Icc μLo μHi ⊆ Set.Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le hμLoPos hμ.1
  have hNonempty : (Set.Icc μLo μHi).Nonempty := ⟨1, hμLoLe1, hμHiGe1⟩
  obtain ⟨μStar, hμStarMem, hμStarMin⟩ := hCompact.exists_isMinOn hNonempty
    ((continuousOn_dualFunc hN hα hα1 hσ).mono hSub)
  have hμStarPos : 0 < μStar := lt_of_lt_of_le hμLoPos hμStarMem.1
  have hGlobalMin : ∀ μ : ℝ, 0 < μ → dualFunc α P₀ σSq μStar ≤ dualFunc α P₀ σSq μ := by
    intro μ hμ
    by_cases hMem : μ ∈ Set.Icc μLo μHi
    · exact hμStarMin hMem
    · have hLe1 : dualFunc α P₀ σSq μStar ≤ q1 := hμStarMin ⟨hμLoLe1, hμHiGe1⟩
      rw [Set.mem_Icc, not_and_or] at hMem
      rcases hMem with hSmall | hLarge
      · push Not at hSmall
        have hSmallBound : cLo - Real.log μ ≤ dualFunc α P₀ σSq μ :=
          dualFunc_ge_log_sub_mu hN hα hα1 hP hμ hσ
        have hLogLt : Real.log μ ≤ cLo - q1 - 1 := by
          have h1 : Real.log μ ≤ Real.log μLo := Real.log_le_log hμ hSmall.le
          have h2 : Real.log μLo ≤ cLo - q1 - 1 := by
            rw [← Real.exp_le_exp, Real.exp_log hμLoPos]
            exact min_le_right _ _
          exact h1.trans h2
        linarith
      · push Not at hLarge
        have hGe := dualFunc_ge_mul_avgBudget hN P₀ hα hα1 hμ hσ
        have hMuGe : (|q1| + 1) / (P₀ / (N_U : ℝ)) ≤ μ :=
          le_trans (le_max_right _ _) hLarge.le
        have hProd : |q1| + 1 ≤ μ * (P₀ / (N_U : ℝ)) :=
          (div_le_iff₀ hAvgPos).mp hMuGe
        linarith [le_abs_self q1]
  have hGlobalMinEReal : ∀ μ : ℝ, 0 ≤ μ →
      dualFuncEReal α P₀ σSq μStar ≤ dualFuncEReal α P₀ σSq μ := by
    intro μ hμ
    rcases eq_or_lt_of_le hμ with rfl | hμPos
    · rw [dualFuncEReal_zero hN α P₀ hσ]
      exact le_top
    · rw [dualFuncEReal_of_pos hN P₀ hα hα1 hμStarPos hσ,
        dualFuncEReal_of_pos hN P₀ hα hα1 hμPos hσ]
      exact EReal.coe_le_coe_iff.mpr (hGlobalMin μ hμPos)
  let tStar := optimalVar α μStar σSq
  have htStar0 : 0 ≤ tStar := optimalVar_nonneg α μStar σSq
  have hAttStar : dualFunc α P₀ σSq μStar =
      lagrangian α P₀ σSq (fun i ↦ optimalPolicy α tStar μStar (σSq i)) tStar μStar :=
    dualFunc_eq_lagrangian_optimalVar hN P₀ hα hα1 hμStarPos hσ
  have hTight : empExpect (fun i ↦ optimalPolicy α tStar μStar (σSq i)) = P₀ / (N_U : ℝ) := by
    by_cases hαLt : α < 1
    · have hContT : ContinuousOn (fun μ ↦ optimalVar α μ σSq) (Set.Ioi 0) :=
        continuousOn_optimalVar_of_lt_one hN hα hαLt hσ
      let gFun : ℝ → ℝ := fun μ ↦
        P₀ / (N_U : ℝ) - empExpect fun i ↦ optimalPolicy α (optimalVar α μ σSq) μ (σSq i)
      have hContG : ContinuousOn gFun (Set.Ioi 0) := by
        have hEq : gFun = fun μ ↦ P₀ / (N_U : ℝ) -
            (1 / (N_U : ℝ)) * ∑ i : Fin N_U,
              min (max ((μ * α)⁻¹ - σSq i) 0)
                (σSq i * (Real.exp (optimalVar α μ σSq) - 1)) := by
          ext μ
          dsimp [gFun]
          rw [empExpect_def]
          simp only [optimalPolicy_def]
        rw [hEq]
        refine continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_finset_sum_Ioi Finset.univ _ fun i _ ↦ ContinuousOn.inf ?_ ?_))
        · refine ContinuousOn.sup (ContinuousOn.sub (ContinuousOn.inv₀ ?_ ?_) continuousOn_const)
            continuousOn_const
          · fun_prop
          · intro μ hμ; exact (mul_pos hμ hα).ne'
        · exact continuousOn_const.mul
            ((Real.continuous_exp.comp_continuousOn hContT).sub continuousOn_const)
      have hgNonneg : ∀ h : ℝ, 0 < h → 0 ≤ gFun (μStar + h) := by
        intro h hh
        have hPos : 0 < μStar + h := by linarith
        have hSub := dualFunc_subgradient_le hN P₀ hα hα1 hμStarPos hσ
          (fun i ↦ optimalPolicy_nonneg (optimalVar_nonneg α _ σSq) (hσ i))
          (optimalVar α (μStar + h) σSq)
          (dualFunc_eq_lagrangian_optimalVar hN P₀ hα hα1 hPos hσ)
        have hMin := hGlobalMin _ hPos
        have hDiff : μStar - (μStar + h) = -h := by ring
        rw [hDiff] at hSub
        dsimp [gFun]
        nlinarith
      have hgNonpos : ∀ h : ℝ, 0 < h → h < μStar → gFun (μStar - h) ≤ 0 := by
        intro h hh hLt
        have hPos : 0 < μStar - h := by linarith
        have hSub := dualFunc_subgradient_le hN P₀ hα hα1 hμStarPos hσ
          (fun i ↦ optimalPolicy_nonneg (optimalVar_nonneg α _ σSq) (hσ i))
          (optimalVar α (μStar - h) σSq)
          (dualFunc_eq_lagrangian_optimalVar hN P₀ hα hα1 hPos hσ)
        have hMin := hGlobalMin _ hPos
        have hDiff : μStar - (μStar - h) = h := by ring
        rw [hDiff] at hSub
        dsimp [gFun]
        nlinarith
      have hgZero : gFun μStar = 0 := by
        have hContAt : ContinuousAt gFun μStar :=
          hContG.continuousAt (isOpen_Ioi.mem_nhds hμStarPos)
        have hGe0 : 0 ≤ gFun μStar := by
          by_contra hNeg
          push Not at hNeg
          obtain ⟨δ, hδPos, hδSpec⟩ := Metric.continuousAt_iff.mp hContAt _ (neg_pos.mpr hNeg)
          have hDist : dist (μStar + δ / 2) μStar < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδPos)]
            exact half_lt_self hδPos
          have := Real.dist_eq _ _ ▸ hδSpec hDist
          linarith [(abs_lt.mp this).2, hgNonneg (δ / 2) (half_pos hδPos)]
        have hLe0 : gFun μStar ≤ 0 := by
          by_contra hPos
          push Not at hPos
          obtain ⟨δ, hδPos, hδSpec⟩ := Metric.continuousAt_iff.mp hContAt _ hPos
          let h := min (δ / 2) (μStar / 2)
          have hhPos : 0 < h := lt_min (half_pos hδPos) (half_pos hμStarPos)
          have hDist : dist (μStar - h) μStar < δ := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hhPos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδPos)
          have := Real.dist_eq _ _ ▸ hδSpec hDist
          linarith [(abs_lt.mp this).1, hgNonpos h hhPos
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hμStarPos))]
        linarith
      dsimp [gFun, tStar] at hgZero ⊢
      linarith
    · have hαEq : α = 1 := le_antisymm hα1 (not_lt.mp hαLt)
      subst hαEq
      have hPolicyEq : ∀ μ : ℝ, 0 < μ → ∀ i : Fin N_U,
          optimalPolicy 1 (optimalVar 1 μ σSq) μ (σSq i) = max (μ⁻¹ - σSq i) 0 := by
        intro μ hμ i
        refine optimalPolicy_one_eq_classical_waterfilling ?_
        rcases le_total (μ⁻¹ - σSq i) 0 with hNeg | hPos
        · rw [max_eq_right hNeg]
          exact mul_nonneg (hσ i).le (by linarith [Real.one_le_exp (optimalVar_nonneg 1 μ σSq)])
        · rw [max_eq_left hPos]
          have hLogLe : Real.log ((μ * σSq i)⁻¹) ≤ optimalVar 1 μ σSq := by
            rw [optimalVar_one_eq hN hμ hσ]
            exact (Finset.le_sup' (fun j : Fin N_U ↦ Real.log ((μ * σSq j)⁻¹))
              (Finset.mem_univ i)).trans (le_max_right 0 _)
          have hInvLe : (μ * σSq i)⁻¹ ≤ Real.exp (optimalVar 1 μ σSq) := by
            rw [← Real.exp_log (inv_pos.mpr (mul_pos hμ (hσ i)))]
            exact Real.exp_le_exp.mpr hLogLe
          have hMul := mul_le_mul_of_nonneg_left hInvLe (hσ i).le
          have hEq1 : σSq i * (μ * σSq i)⁻¹ = μ⁻¹ := by
            field_simp [(hσ i).ne', hμ.ne']
          have hEq2 : σSq i * Real.exp (optimalVar 1 μ σSq) - σSq i =
              σSq i * (Real.exp (optimalVar 1 μ σSq) - 1) := by ring
          linarith
      let gFun : ℝ → ℝ := fun μ ↦ P₀ / (N_U : ℝ) - empExpect fun i ↦ max (μ⁻¹ - σSq i) 0
      have hContG : ContinuousOn gFun (Set.Ioi 0) := by
        have hEq : gFun = fun μ ↦ P₀ / (N_U : ℝ) -
            (1 / (N_U : ℝ)) * ∑ i : Fin N_U, max (μ⁻¹ - σSq i) 0 := by
          ext μ; dsimp [gFun]; rw [empExpect_def]
        rw [hEq]
        refine continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_finset_sum_Ioi Finset.univ _ fun i _ ↦
            ContinuousOn.sup (ContinuousOn.sub (ContinuousOn.inv₀ continuousOn_id
              fun μ hμ ↦ hμ.ne') continuousOn_const) continuousOn_const))
      have hgNonneg : ∀ h : ℝ, 0 < h → 0 ≤ gFun (μStar + h) := by
        intro h hh
        have hPos : 0 < μStar + h := by linarith
        have hSub := dualFunc_subgradient_le hN P₀ zero_lt_one le_rfl hμStarPos hσ
          (fun i ↦ optimalPolicy_nonneg (optimalVar_nonneg 1 _ σSq) (hσ i))
          (optimalVar 1 (μStar + h) σSq)
          (dualFunc_eq_lagrangian_optimalVar hN P₀ zero_lt_one le_rfl hPos hσ)
        have hMin := hGlobalMin _ hPos
        have hDiff : μStar - (μStar + h) = -h := by ring
        have hgEq : P₀ / (N_U : ℝ) - empExpect (fun i ↦ optimalPolicy 1
            (optimalVar 1 (μStar + h) σSq) (μStar + h) (σSq i)) = gFun (μStar + h) := by
          dsimp [gFun]
          simp only [hPolicyEq _ hPos]
        rw [hDiff, hgEq] at hSub
        nlinarith
      have hgNonpos : ∀ h : ℝ, 0 < h → h < μStar → gFun (μStar - h) ≤ 0 := by
        intro h hh hLt
        have hPos : 0 < μStar - h := by linarith
        have hSub := dualFunc_subgradient_le hN P₀ zero_lt_one le_rfl hμStarPos hσ
          (fun i ↦ optimalPolicy_nonneg (optimalVar_nonneg 1 _ σSq) (hσ i))
          (optimalVar 1 (μStar - h) σSq)
          (dualFunc_eq_lagrangian_optimalVar hN P₀ zero_lt_one le_rfl hPos hσ)
        have hMin := hGlobalMin _ hPos
        have hDiff : μStar - (μStar - h) = h := by ring
        have hgEq : P₀ / (N_U : ℝ) - empExpect (fun i ↦ optimalPolicy 1
            (optimalVar 1 (μStar - h) σSq) (μStar - h) (σSq i)) = gFun (μStar - h) := by
          dsimp [gFun]
          simp only [hPolicyEq _ hPos]
        rw [hDiff, hgEq] at hSub
        nlinarith
      have hgZero : gFun μStar = 0 := by
        have hContAt : ContinuousAt gFun μStar :=
          hContG.continuousAt (isOpen_Ioi.mem_nhds hμStarPos)
        have hGe0 : 0 ≤ gFun μStar := by
          by_contra hNeg
          push Not at hNeg
          obtain ⟨δ, hδPos, hδSpec⟩ := Metric.continuousAt_iff.mp hContAt _ (neg_pos.mpr hNeg)
          have hDist : dist (μStar + δ / 2) μStar < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδPos)]
            exact half_lt_self hδPos
          have := Real.dist_eq _ _ ▸ hδSpec hDist
          linarith [(abs_lt.mp this).2, hgNonneg (δ / 2) (half_pos hδPos)]
        have hLe0 : gFun μStar ≤ 0 := by
          by_contra hPos
          push Not at hPos
          obtain ⟨δ, hδPos, hδSpec⟩ := Metric.continuousAt_iff.mp hContAt _ hPos
          let h := min (δ / 2) (μStar / 2)
          have hhPos : 0 < h := lt_min (half_pos hδPos) (half_pos hμStarPos)
          have hDist : dist (μStar - h) μStar < δ := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hhPos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδPos)
          have := Real.dist_eq _ _ ▸ hδSpec hDist
          linarith [(abs_lt.mp this).1, hgNonpos h hhPos
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hμStarPos))]
        linarith
      dsimp [gFun, tStar] at hgZero ⊢
      simp only [hPolicyEq μStar hμStarPos]
      linarith
  have htStarPosOfLt : α < 1 → 0 < tStar := by
    intro _
    rcases eq_or_lt_of_le htStar0 with hZero | hPos
    · exfalso
      have hFun : (fun i : Fin N_U ↦ optimalPolicy α tStar μStar (σSq i)) = fun _ ↦ 0 := by
        ext i
        rw [← hZero, optimalPolicy_def, Real.exp_zero, sub_self, mul_zero]
        exact min_eq_right (le_max_right _ _)
      rw [hFun, empExpect_const hN] at hTight
      linarith
    · exact hPos
  have hStatEq : varStationarityLhs α μStar σSq tStar = 1 - α := by
    obtain ⟨_, hStatLe, hStatOr⟩ := optimalVar_kkt hN hα hα1 hμStarPos hσ
    by_cases hαLt : α < 1
    · exact hStatOr.resolve_left (htStarPosOfLt hαLt).ne'
    · have hαEq : α = 1 := le_antisymm hα1 (not_lt.mp hαLt)
      subst hαEq
      have hNonneg : 0 ≤ varStationarityLhs 1 μStar σSq tStar := by
        rw [varStationarityLhs_eq_empExpect_max zero_lt_one hμStarPos]
        exact empExpect_nonneg fun _ ↦ le_max_right _ _
      linarith
  let pStar : Fin N_U → ℝ := fun i ↦ optimalPolicy α tStar μStar (σSq i)
  have hpFeas : cvarPrimalFeasible P₀ pStar :=
    (cvarPrimalFeasible_def P₀ pStar).mpr ⟨fun i ↦ optimalPolicy_nonneg htStar0 (hσ i), hTight.le⟩
  have hObjEqDual : cvarPrimalObj α σSq pStar tStar = dualFunc α P₀ σSq μStar := by
    rw [hAttStar, lagrangian_eq_cvarPrimalObj_add, hTight, sub_self, mul_zero, add_zero]
  have hWeak := cvarPrimalOptimalValue_le_dualFunc hN hα hα1 hP.le hμStarPos hσ
  have hBdd : BddAbove { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), cvarPrimalFeasible P₀ p ∧
      v = cvarPrimalObj α σSq p t } := by
    refine ⟨dualFunc α P₀ σSq μStar, ?_⟩
    rintro _ ⟨p, t, hp, rfl⟩
    have hp' := (cvarPrimalFeasible_def P₀ p).mp hp
    exact (cvarPrimalObj_le_lagrangian α P₀ σSq hp t hμStarPos.le).trans
      (lagrangian_le_dualFunc hN P₀ hα hα1 hμStarPos hσ hp'.1 t)
  have hMem : cvarPrimalObj α σSq pStar tStar ∈ { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ),
      cvarPrimalFeasible P₀ p ∧ v = cvarPrimalObj α σSq p t } := ⟨pStar, tStar, hpFeas, rfl⟩
  have hSupLe : cvarPrimalObj α σSq pStar tStar ≤ cvarPrimalOptimalValue P₀ α σSq := by
    rw [cvarPrimalOptimalValue_def]
    exact le_csSup hBdd hMem
  have hStrong : cvarPrimalOptimalValue P₀ α σSq = dualFunc α P₀ σSq μStar :=
    le_antisymm hWeak (hObjEqDual ▸ hSupLe)
  have hDualERealEq :
      dualOptimalValueEReal α P₀ σSq = (cvarPrimalOptimalValue P₀ α σSq : EReal) := by
    apply le_antisymm
    · rw [dualOptimalValueEReal_def, hStrong, ← dualFuncEReal_of_pos hN P₀ hα hα1 hμStarPos hσ]
      exact sInf_le ⟨μStar, hμStarPos.le, rfl⟩
    · exact cvarPrimalOptimalValue_le_dualOptimalValueEReal hN hα hα1 hP.le hσ
  have hDualRealEq : dualOptimalValue α P₀ σSq = cvarPrimalOptimalValue P₀ α σSq := by
    rw [dualOptimalValue_def, hDualERealEq, EReal.toReal_coe]
  exact ⟨μStar, hμStarPos, htStar0, htStarPosOfLt, hGlobalMin, hGlobalMinEReal, hStatEq,
    hTight, hStrong, hDualERealEq, hDualRealEq, hObjEqDual.trans hStrong.symm⟩

/-- **Strong Duality Identity** (Equation (9)): $D_R^* = P_R^*$ in both `EReal` and `ℝ`. -/
theorem strong_duality_cvar {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    dualOptimalValueEReal α P₀ σSq = (cvarPrimalOptimalValue P₀ α σSq : EReal) ∧
      dualOptimalValue α P₀ σSq = cvarPrimalOptimalValue P₀ α σSq := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hEReal, hReal, _⟩ :=
    exists_dual_minimizer_and_strong_duality hN hα hα1 hP hσ
  exact ⟨hEReal, hReal⟩

/-! ### Policy-Function vs. Vector Primal Equivalence (Equation (6)) -/

/-- Optimal value of the $\mathrm{CVaR}$ primal problem (Equation (6)) over measurable/arbitrary
resource allocation policies $p : \mathbb{R} \to \mathbb{R}_{\ge 0}$ evaluated at $\sigma_i^2$. -/
noncomputable def cvarPrimalPolicyOptimalValue {N_U : ℕ} (P₀ α : ℝ) (σSq : Fin N_U → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (policy : ℝ → ℝ) (t : ℝ),
    cvarPrimalFeasible P₀ (fun i ↦ policy (σSq i)) ∧
      v = cvarPrimalObj α σSq (fun i ↦ policy (σSq i)) t }

theorem cvarPrimalPolicyOptimalValue_def {N_U : ℕ} (P₀ α : ℝ) (σSq : Fin N_U → ℝ) :
    cvarPrimalPolicyOptimalValue P₀ α σSq =
      sSup { v : ℝ | ∃ (policy : ℝ → ℝ) (t : ℝ),
        cvarPrimalFeasible P₀ (fun i ↦ policy (σSq i)) ∧
          v = cvarPrimalObj α σSq (fun i ↦ policy (σSq i)) t } := by
  rw [cvarPrimalPolicyOptimalValue]

/-- Optimizing Equation (6) over resource policies $p : \mathbb{R} \to \mathbb{R}$ as a function
of noise variance $\sigma^2$ achieves the exact same optimal value as optimizing over terminal
power vectors $p : \mathrm{Fin}\ N_U \to \mathbb{R}$ (since the optimal allocation is given by
Theorem 1's function $s \mapsto \mathrm{optimalPolicy}\ \alpha\ t^*\ \mu^*\ s$). -/
theorem cvarPrimalPolicyOptimalValue_eq_cvarPrimalOptimalValue {N_U : ℕ} (hN : 0 < N_U)
    {α P₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hP : 0 < P₀) {σSq : Fin N_U → ℝ}
    (hσ : ∀ i, 0 < σSq i) :
    cvarPrimalPolicyOptimalValue P₀ α σSq = cvarPrimalOptimalValue P₀ α σSq := by
  obtain ⟨μStar, hμStarPos, htStar0, _, _, _, _, hTight, _, _, _, hPrimalAtt⟩ :=
    exists_dual_minimizer_and_strong_duality hN hα hα1 hP hσ
  have hBddVec : BddAbove { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), cvarPrimalFeasible P₀ p ∧
      v = cvarPrimalObj α σSq p t } := by
    refine ⟨dualFunc α P₀ σSq μStar, ?_⟩
    rintro _ ⟨p, t, hp, rfl⟩
    have hp' := (cvarPrimalFeasible_def P₀ p).mp hp
    exact (cvarPrimalObj_le_lagrangian α P₀ σSq hp t hμStarPos.le).trans
      (lagrangian_le_dualFunc hN P₀ hα hα1 hμStarPos hσ hp'.1 t)
  have hSub : { v : ℝ | ∃ (policy : ℝ → ℝ) (t : ℝ),
      cvarPrimalFeasible P₀ (fun i ↦ policy (σSq i)) ∧
        v = cvarPrimalObj α σSq (fun i ↦ policy (σSq i)) t } ⊆
      { v : ℝ | ∃ (p : Fin N_U → ℝ) (t : ℝ), cvarPrimalFeasible P₀ p ∧
        v = cvarPrimalObj α σSq p t } := by
    rintro _ ⟨policy, t, hp, rfl⟩
    exact ⟨fun i ↦ policy (σSq i), t, hp, rfl⟩
  have hNePol : { v : ℝ | ∃ (policy : ℝ → ℝ) (t : ℝ),
      cvarPrimalFeasible P₀ (fun i ↦ policy (σSq i)) ∧
        v = cvarPrimalObj α σSq (fun i ↦ policy (σSq i)) t }.Nonempty := by
    refine ⟨cvarPrimalObj α σSq (fun _ ↦ 0) 0, ⟨fun _ ↦ 0, 0, ?_, rfl⟩⟩
    rw [cvarPrimalFeasible_def, empExpect_const hN]
    exact ⟨fun _ ↦ le_rfl, div_nonneg hP.le (Nat.cast_nonneg N_U)⟩
  rw [cvarPrimalPolicyOptimalValue_def, cvarPrimalOptimalValue_def]
  apply le_antisymm
  · exact csSup_le_csSup hBddVec hNePol hSub
  · rw [← cvarPrimalOptimalValue_def, ← hPrimalAtt]
    refine le_csSup (hBddVec.mono hSub) ?_
    refine ⟨fun s ↦ optimalPolicy α (optimalVar α μStar σSq) μStar s,
      optimalVar α μStar σSq, ?_, rfl⟩
    rw [cvarPrimalFeasible_def]
    exact ⟨fun i ↦ optimalPolicy_nonneg htStar0 (hσ i), hTight.le⟩

/-! ### Section 4 Analytical Characterizations: Remark 4 and $\alpha = 1$ Waterfilling -/

/-- **Section 4 Remark 4 (Equal-Rate Terminal Count)**: for $\alpha = k / N_U$ with
$0 < k < N_U$, at any $(\mu^*, t^*)$ with $\mu^* > 0$, $t^* \ge 0$, and Equation (13)
stationarity $\Phi(t^*) = 1 - \alpha$, at least $N_U - k + 1$ proximal terminals satisfy
$\sigma_i^2 \le e^{-t^*}/(\mu^* \alpha)$ and achieve identical transmission rate $t^*$. -/
theorem card_equal_rate_ge_of_optimal {N_U k : ℕ} (hN : 0 < N_U) (hk0 : 0 < k) (hkLt : k < N_U)
    {μStar tStar : ℝ} (hμ : 0 < μStar) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (hStat : varStationarityLhs ((k : ℝ) / (N_U : ℝ)) μStar σSq tStar =
      1 - (k : ℝ) / (N_U : ℝ)) :
    let α := (k : ℝ) / (N_U : ℝ)
    let S := Finset.univ.filter fun i : Fin N_U ↦ σSq i ≤ Real.exp (-tStar) / (μStar * α)
    N_U - k + 1 ≤ S.card ∧
      ∀ i ∈ S, linkRate (optimalPolicy α tStar μStar (σSq i)) (σSq i) = tStar := by
  intro α S
  have hNPos : (0 : ℝ) < (N_U : ℝ) := Nat.cast_pos.mpr hN
  have hαPos : 0 < α := div_pos (Nat.cast_pos.mpr hk0) hNPos
  have hαLt1 : α < 1 := (div_lt_one hNPos).mpr (Nat.cast_lt.mpr hkLt)
  have hμαPos : 0 < μStar * α := mul_pos hμ hαPos
  have hRates : ∀ i ∈ S, linkRate (optimalPolicy α tStar μStar (σSq i)) (σSq i) = tStar := by
    intro i hi
    exact (optimalPolicy_rate_eq_var_of_le_cutoff hαPos hμ (hσ i) (Finset.mem_filter.mp hi).2).2
  refine ⟨?_, hRates⟩
  rw [varStationarityLhs_eq_empExpect_max hαPos hμ, empExpect_def] at hStat
  have hSumEq : ∑ i : Fin N_U, max (1 - σSq i * (μStar * α * Real.exp tStar)) 0 =
      (N_U : ℝ) - (k : ℝ) := by
    have h1 : (N_U : ℝ) * ((1 / (N_U : ℝ)) *
        ∑ i : Fin N_U, max (1 - σSq i * (μStar * α * Real.exp tStar)) 0) =
        (N_U : ℝ) * (1 - (k : ℝ) / (N_U : ℝ)) := congrArg ((N_U : ℝ) * ·) hStat
    have hL : (N_U : ℝ) * ((1 / (N_U : ℝ)) *
        ∑ i : Fin N_U, max (1 - σSq i * (μStar * α * Real.exp tStar)) 0) =
        ∑ i : Fin N_U, max (1 - σSq i * (μStar * α * Real.exp tStar)) 0 := by
      rw [← mul_assoc, mul_one_div_cancel hNPos.ne', one_mul]
    have hR : (N_U : ℝ) * (1 - (k : ℝ) / (N_U : ℝ)) = (N_U : ℝ) - (k : ℝ) := by
      field_simp [hNPos.ne']
    linarith
  have hNotMemZero : ∀ i : Fin N_U, i ∉ S →
      max (1 - σSq i * (μStar * α * Real.exp tStar)) 0 = 0 := by
    intro i hi
    have hGt : Real.exp (-tStar) / (μStar * α) < σSq i := by
      simpa [S] using hi
    have h1 : Real.exp (-tStar) < σSq i * (μStar * α) := (div_lt_iff₀ hμαPos).mp hGt
    have hGt1 : 1 < σSq i * (μStar * α * Real.exp tStar) := by
      calc 1 = Real.exp (-tStar) * Real.exp tStar := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ < (σSq i * (μStar * α)) * Real.exp tStar :=
            mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        _ = σSq i * (μStar * α * Real.exp tStar) := by ring
    exact max_eq_right (sub_nonpos.mpr hGt1.le)
  have hSumS : ∑ i ∈ S, max (1 - σSq i * (μStar * α * Real.exp tStar)) 0 =
      (N_U : ℝ) - (k : ℝ) := by
    rw [← hSumEq]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hNotMemZero i hi
  have hSNonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.sum_empty] at hSumS
    have : (k : ℝ) < (N_U : ℝ) := Nat.cast_lt.mpr hkLt
    linarith
  have hStrict : ∑ i ∈ S, max (1 - σSq i * (μStar * α * Real.exp tStar)) 0 <
      ∑ _i ∈ S, (1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hSNonempty fun i _ ↦ ?_
    have hPos : 0 < σSq i * (μStar * α * Real.exp tStar) := by
      have := hσ i
      positivity
    exact max_lt (by linarith) zero_lt_one
  rw [hSumS, Finset.sum_const, nsmul_eq_mul, mul_one] at hStrict
  have hCastSub : ((N_U - k : ℕ) : ℝ) = (N_U : ℝ) - (k : ℝ) := Nat.cast_sub hkLt.le
  rw [← hCastSub] at hStrict
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp hStrict)

/-- Total allocated power $\sum_{i=1}^{N_U} \max(0, \nu - g_i^{-1})$ at water level $\nu$
for inverse-noise gains $g_i = (\sigma_i^2)^{-1}$. -/
noncomputable def waterFillingTotal {N_U : ℕ} (g : Fin N_U → ℝ) (ν : ℝ) : ℝ :=
  ∑ i : Fin N_U, max 0 (ν - (g i)⁻¹)

theorem waterFillingTotal_apply {N_U : ℕ} (g : Fin N_U → ℝ) (ν : ℝ) :
    waterFillingTotal g ν = ∑ i : Fin N_U, max 0 (ν - (g i)⁻¹) := by
  rw [waterFillingTotal]

/-- Classical waterfilling level $\nu^*$ satisfying $\sum_{i=1}^{N_U} \max(0, \nu^* - g_i^{-1})
= P_0$. -/
noncomputable def waterFillingLevel {N_U : ℕ} (g : Fin N_U → ℝ) (P₀ : ℝ) : ℝ :=
  sInf { ν : ℝ | P₀ ≤ waterFillingTotal g ν }

/-- Classical waterfilling power allocation $\max(0, \nu^* - g_i^{-1})$. -/
noncomputable def waterFillingAlloc {N_U : ℕ} (g : Fin N_U → ℝ) (P₀ : ℝ) (i : Fin N_U) : ℝ :=
  max 0 (waterFillingLevel g P₀ - (g i)⁻¹)

theorem waterFillingAlloc_apply {N_U : ℕ} (g : Fin N_U → ℝ) (P₀ : ℝ) (i : Fin N_U) :
    waterFillingAlloc g P₀ i = max 0 (waterFillingLevel g P₀ - (g i)⁻¹) := by
  rw [waterFillingAlloc]

theorem eq_waterFillingLevel_of_sum_eq {N_U : ℕ} (hN : 0 < N_U) {g : Fin N_U → ℝ}
    {P₀ ν : ℝ} (hP : 0 < P₀) (hTotal : waterFillingTotal g ν = P₀) :
    ν = waterFillingLevel g P₀ := by
  have : Nonempty (Fin N_U) := Fin.pos_iff_nonempty.mp hN
  let m := Finset.univ.inf' Finset.univ_nonempty fun i : Fin N_U ↦ (g i)⁻¹
  have hBdd : BddBelow { ν' : ℝ | P₀ ≤ waterFillingTotal g ν' } := by
    refine ⟨m, fun ν' hν' ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hν'
    by_contra hLt
    push Not at hLt
    have hZero : waterFillingTotal g ν' = 0 := by
      rw [waterFillingTotal_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : m ≤ (g i)⁻¹ := Finset.inf'_le (fun j : Fin N_U ↦ (g j)⁻¹) (Finset.mem_univ i)
      exact max_eq_left (by linarith)
    linarith
  have hNe : { ν' : ℝ | P₀ ≤ waterFillingTotal g ν' }.Nonempty := ⟨ν, hTotal.ge⟩
  rw [waterFillingLevel]
  apply le_antisymm
  · refine le_csInf hNe fun ν' hν' ↦ ?_
    rw [Set.mem_ofPred_eq] at hν'
    by_contra hLt
    push Not at hLt
    have hSumPos : 0 < ∑ i : Fin N_U, max 0 (ν - (g i)⁻¹) := by
      rw [← waterFillingTotal_apply, hTotal]
      exact hP
    have hEx : ∃ i₀ : Fin N_U, 0 < max 0 (ν - (g i₀)⁻¹) := by
      by_contra hNot
      push Not at hNot
      have hSumLe : ∑ i : Fin N_U, max 0 (ν - (g i)⁻¹) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hNot i
      linarith
    obtain ⟨i₀, hi₀⟩ := hEx
    have hi₀Lt : (g i₀)⁻¹ < ν := by
      by_contra hGe
      push Not at hGe
      rw [max_eq_left (sub_nonpos.mpr hGe)] at hi₀
      exact lt_irrefl 0 hi₀
    have hStrict : waterFillingTotal g ν' < waterFillingTotal g ν := by
      rw [waterFillingTotal_apply, waterFillingTotal_apply]
      refine Finset.sum_lt_sum (fun i _ ↦ max_le_max_left 0 (sub_le_sub_right hLt.le _))
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact max_lt (lt_of_lt_of_le (sub_pos.mpr hi₀Lt) (le_max_right _ _))
        (lt_of_lt_of_le (sub_lt_sub_right hLt _) (le_max_right _ _))
    linarith
  · exact csInf_le hBdd hTotal.ge

/-- **Section 4 Classical Waterfilling Limit ($\alpha = 1$)**: at $\alpha = 1$ and the optimal
dual multiplier $\mu^* > 0$, the water level $(\mu^*)^{-1}$ equals
`waterFillingLevel (fun i ↦ (σSq i)⁻¹) P₀`, the CVaR-optimal policy equals
`waterFillingAlloc (fun i ↦ (σSq i)⁻¹) P₀`, and the optimal primal value
equals the classical average sumrate achieved by waterfilling. -/
theorem optimalPolicy_one_eq_waterFillingAlloc {N_U : ℕ} (hN : 0 < N_U) {P₀ μStar : ℝ}
    (hP : 0 < P₀) (hμ : 0 < μStar) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (hTight : empExpect (fun i ↦ optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) =
      P₀ / (N_U : ℝ)) :
    let g : Fin N_U → ℝ := fun i ↦ (σSq i)⁻¹
    μStar⁻¹ = waterFillingLevel g P₀ ∧
      ∀ i : Fin N_U,
        optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i) =
          waterFillingAlloc g P₀ i := by
  intro g
  have hNPos : (0 : ℝ) < (N_U : ℝ) := Nat.cast_pos.mpr hN
  have hPt : ∀ i : Fin N_U,
      optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i) = max 0 (μStar⁻¹ - (g i)⁻¹) := by
    intro i
    have hCap : max (μStar⁻¹ - σSq i) 0 ≤ σSq i * (Real.exp (optimalVar 1 μStar σSq) - 1) := by
      rcases le_total (μStar⁻¹ - σSq i) 0 with hNeg | hPos
      · rw [max_eq_right hNeg]
        exact mul_nonneg (hσ i).le (by linarith [Real.one_le_exp (optimalVar_nonneg 1 μStar σSq)])
      · rw [max_eq_left hPos]
        have hLogLe : Real.log ((μStar * σSq i)⁻¹) ≤ optimalVar 1 μStar σSq := by
          rw [optimalVar_one_eq hN hμ hσ]
          exact (Finset.le_sup' (fun j : Fin N_U ↦ Real.log ((μStar * σSq j)⁻¹))
            (Finset.mem_univ i)).trans (le_max_right 0 _)
        have hInvLe : (μStar * σSq i)⁻¹ ≤ Real.exp (optimalVar 1 μStar σSq) := by
          rw [← Real.exp_log (inv_pos.mpr (mul_pos hμ (hσ i)))]
          exact Real.exp_le_exp.mpr hLogLe
        have hMul := mul_le_mul_of_nonneg_left hInvLe (hσ i).le
        have hEq1 : σSq i * (μStar * σSq i)⁻¹ = μStar⁻¹ := by
          field_simp [(hσ i).ne', hμ.ne']
        have hEq2 : σSq i * Real.exp (optimalVar 1 μStar σSq) - σSq i =
            σSq i * (Real.exp (optimalVar 1 μStar σSq) - 1) := by ring
        linarith
    rw [optimalPolicy_one_eq_classical_waterfilling hCap, max_comm]
    dsimp [g]
    rw [inv_inv]
  have hTotal : waterFillingTotal g μStar⁻¹ = P₀ := by
    rw [waterFillingTotal_apply]
    rw [empExpect_def] at hTight
    have hSumEq : ∑ i : Fin N_U, optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i) = P₀ := by
      have h1 : (N_U : ℝ) * ((1 / (N_U : ℝ)) *
          ∑ i : Fin N_U, optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) =
          (N_U : ℝ) * (P₀ / (N_U : ℝ)) := congrArg ((N_U : ℝ) * ·) hTight
      have hL : (N_U : ℝ) * ((1 / (N_U : ℝ)) *
          ∑ i : Fin N_U, optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) =
          ∑ i : Fin N_U, optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i) := by
        rw [← mul_assoc, mul_one_div_cancel hNPos.ne', one_mul]
      have hR : (N_U : ℝ) * (P₀ / (N_U : ℝ)) = P₀ := by field_simp [hNPos.ne']
      linarith
    rw [← hSumEq]
    exact Finset.sum_congr rfl fun i _ ↦ (hPt i).symm
  have hLevel : μStar⁻¹ = waterFillingLevel g P₀ :=
    eq_waterFillingLevel_of_sum_eq hN hP hTotal
  refine ⟨hLevel, fun i ↦ ?_⟩
  rw [hPt i, hLevel, waterFillingAlloc_apply]

/-- At $\alpha = 1$, the CVaR primal optimal value equals the average sumrate achieved by
classical waterfilling `waterFillingAlloc`. -/
theorem cvarPrimalOptimalValue_one_eq_waterFilling {N_U : ℕ} (hN : 0 < N_U) {P₀ : ℝ}
    (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    cvarPrimalOptimalValue P₀ 1 σSq =
      empExpect fun i ↦ linkRate (waterFillingAlloc (fun j ↦ (σSq j)⁻¹) P₀ i)
        (σSq i) := by
  obtain ⟨μStar, hμStarPos, _, _, _, _, _, hTight, _, _, _, hPrimalAtt⟩ :=
    exists_dual_minimizer_and_strong_duality hN zero_lt_one le_rfl hP hσ
  obtain ⟨_, hAlloc⟩ := optimalPolicy_one_eq_waterFillingAlloc hN hP hμStarPos hσ hTight
  rw [← hPrimalAtt, cvarPrimalObj_def, inv_one, one_mul]
  have hAllLe : ∀ i : Fin N_U,
      linkRate (optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) (σSq i) ≤
        optimalVar 1 μStar σSq := by
    intro i
    calc linkRate (optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) (σSq i)
        ≤ linkRate (σSq i * (Real.exp (optimalVar 1 μStar σSq) - 1)) (σSq i) :=
          linkRate_mono (optimalPolicy_le_cap _ _ _ _)
            (optimalPolicy_nonneg (optimalVar_nonneg 1 μStar σSq) (hσ i)) (hσ i)
      _ = optimalVar 1 μStar σSq := linkRate_exp_sub_one (hσ i)
  have hMaxEq : (fun i : Fin N_U ↦
      max (optimalVar 1 μStar σSq -
        linkRate (optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) (σSq i)) 0) =
      fun i ↦ optimalVar 1 μStar σSq -
        linkRate (optimalPolicy 1 (optimalVar 1 μStar σSq) μStar (σSq i)) (σSq i) := by
    ext i
    exact max_eq_left (sub_nonneg.mpr (hAllLe i))
  rw [hMaxEq, empExpect_sub, empExpect_const hN, sub_sub_cancel]
  exact congrArg empExpect (funext fun i ↦ by rw [hAlloc i])

/-! ### Lemma 2: Compact Set of Dual Solutions -/

/-- Upper bound constant $K_{\mathcal{D}} = \frac{q(\tilde{\mu}) - \bar{t} + \alpha^{-1}
\mathbb{E}[(\bar{t} - r(\bar{p}, \cdot))_+]}{\bar{P}_0 - \mathbb{E}[\bar{p}]}$ for Lemma 2
(`main.tex:258-265`). -/
noncomputable def dualBoundConst {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (pBar : Fin N_U → ℝ) (tBar μTilde : ℝ) : ℝ :=
  (dualFunc α P₀ σSq μTilde - tBar +
    α⁻¹ * empExpect fun i ↦ max (tBar - linkRate (pBar i) (σSq i)) 0) /
    (P₀ / (N_U : ℝ) - empExpect pBar)

theorem dualBoundConst_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (pBar : Fin N_U → ℝ) (tBar μTilde : ℝ) :
    dualBoundConst α P₀ σSq pBar tBar μTilde =
      (dualFunc α P₀ σSq μTilde - tBar +
        α⁻¹ * empExpect fun i ↦ max (tBar - linkRate (pBar i) (σSq i)) 0) /
        (P₀ / (N_U : ℝ) - empExpect pBar) := by
  rw [dualBoundConst]

/-- Compact dual search interval $\mathcal{D} = \{\mu \ge 0 \mid \mu \le K_{\mathcal{D}}\}$
(Lemma 2, `main.tex:258-265`). -/
noncomputable def optimalDualSet {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (pBar : Fin N_U → ℝ) (tBar μTilde : ℝ) : Set ℝ :=
  Set.Icc 0 (dualBoundConst α P₀ σSq pBar tBar μTilde)

theorem optimalDualSet_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (pBar : Fin N_U → ℝ) (tBar μTilde : ℝ) :
    optimalDualSet α P₀ σSq pBar tBar μTilde =
      Set.Icc 0 (dualBoundConst α P₀ σSq pBar tBar μTilde) := by
  rw [optimalDualSet]

theorem dualBoundConst_pos {N_U : ℕ} (hN : 0 < N_U) {α P₀ μTilde : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμTilde : 0 < μTilde) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {pBar : Fin N_U → ℝ} (hSlater : slaterVector P₀ pBar) (tBar : ℝ) :
    0 < dualBoundConst α P₀ σSq pBar tBar μTilde := by
  rw [slaterVector_def] at hSlater
  have hLag := lagrangian_le_dualFunc hN P₀ hα hα1 hμTilde hσ hSlater.1 tBar
  have hDenom : 0 < P₀ / (N_U : ℝ) - empExpect pBar := sub_pos.mpr hSlater.2
  rw [dualBoundConst_def, lt_div_iff₀ hDenom]
  rw [lagrangian_def] at hLag
  nlinarith

/-- **Lemma 2 (Set of Dual Solutions, `main.tex:258-265`, full $\mu^* \ge 0$ form)**:
For any $N_U > 0$, $\alpha \in (0, 1]$, $\sigma_i^2 > 0$, reference point $\tilde{\mu} > 0$,
and any Slater vector $(\bar{p}, \bar{t})$, every dual multiplier $\mu^* \ge 0$ satisfying
$q(\mu^*) \le q(\tilde{\mu})$ in `EReal` automatically satisfies $\mu^* > 0$ and lies in the
compact interval $\mathcal{D} = [0, K_{\mathcal{D}}]$. -/
theorem optimal_dual_mem_optimalDualSet_ereal {N_U : ℕ} (hN : 0 < N_U) {α P₀ μTilde μStar : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hμTilde : 0 < μTilde) (hμStar0 : 0 ≤ μStar)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {pBar : Fin N_U → ℝ} (hSlater : slaterVector P₀ pBar) (tBar : ℝ)
    (hOpt : dualFuncEReal α P₀ σSq μStar ≤ dualFuncEReal α P₀ σSq μTilde) :
    0 < μStar ∧ μStar ∈ optimalDualSet α P₀ σSq pBar tBar μTilde := by
  have hμStarPos : 0 < μStar := by
    rcases eq_or_lt_of_le hμStar0 with rfl | hPos
    · rw [dualFuncEReal_zero hN α P₀ hσ,
        dualFuncEReal_of_pos hN P₀ hα hα1 hμTilde hσ] at hOpt
      exact (not_le_of_gt (EReal.coe_lt_top _) hOpt).elim
    · exact hPos
  rw [dualFuncEReal_of_pos hN P₀ hα hα1 hμStarPos hσ,
    dualFuncEReal_of_pos hN P₀ hα hα1 hμTilde hσ, EReal.coe_le_coe_iff] at hOpt
  refine ⟨hμStarPos, ?_⟩
  rw [optimalDualSet_def, Set.mem_Icc]
  refine ⟨hμStarPos.le, ?_⟩
  rw [slaterVector_def] at hSlater
  have hLag := lagrangian_le_dualFunc hN P₀ hα hα1 hμStarPos hσ hSlater.1 tBar
  have hDenom : 0 < P₀ / (N_U : ℝ) - empExpect pBar := sub_pos.mpr hSlater.2
  rw [dualBoundConst_def, le_div_iff₀ hDenom]
  rw [lagrangian_def] at hLag
  linarith

/-- Real-valued form of **Lemma 2** (`main.tex:258-265`) for $\mu^* > 0$ and
$\tilde{\mu} > 0$. -/
theorem optimal_dual_mem_optimalDualSet {N_U : ℕ} (hN : 0 < N_U) {α P₀ μTilde μStar : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hμTilde : 0 < μTilde) (hμStar : 0 < μStar)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {pBar : Fin N_U → ℝ} (hSlater : slaterVector P₀ pBar) (tBar : ℝ)
    (hOpt : dualFunc α P₀ σSq μStar ≤ dualFunc α P₀ σSq μTilde) :
    μStar ∈ optimalDualSet α P₀ σSq pBar tBar μTilde := by
  have _ := hμTilde
  rw [optimalDualSet_def, Set.mem_Icc]
  refine ⟨hμStar.le, ?_⟩
  rw [slaterVector_def] at hSlater
  have hLag := lagrangian_le_dualFunc hN P₀ hα hα1 hμStar hσ hSlater.1 tBar
  have hDenom : 0 < P₀ / (N_U : ℝ) - empExpect pBar := sub_pos.mpr hSlater.2
  rw [dualBoundConst_def, le_div_iff₀ hDenom]
  rw [lagrangian_def] at hLag
  linarith

/-- Boundary counterexample to Lemma 2 (`main.tex:258-265`) at $\tilde{\mu} = 0$:
on `twoTerminalNoiseVar` with $\alpha = 1/2$, $P_0 = 20$, and Slater vector $(\bar{p}, \bar{t}) =
(0, 0)$, the extended-real dual diverges (`dualFuncEReal ... 0 = ⊤`, making $K_{\mathcal{D}} =
+\infty$), while the totalized real expression evaluates to `dualBoundConst ... 0 = 0`, so no
positive dual minimizer $\mu^* > 0$ belongs to `optimalDualSet ... 0 = {0}`. -/
theorem dualBoundConst_zero_counterexample :
    dualFuncEReal (1 / 2) 20 twoTerminalNoiseVar 0 = ⊤ ∧
      dualBoundConst (1 / 2) 20 twoTerminalNoiseVar (fun _ ↦ 0) 0 0 = 0 ∧
      ∀ μStar : ℝ, 0 < μStar →
        μStar ∉ optimalDualSet (1 / 2) 20 twoTerminalNoiseVar (fun _ ↦ 0) 0 0 := by
  have hN : 0 < (2 : ℕ) := by norm_num
  have hTop : dualFuncEReal (1 / 2) 20 twoTerminalNoiseVar 0 = ⊤ :=
    dualFuncEReal_zero hN (1 / 2) 20 twoTerminalNoiseVar_pos
  have hNotBdd : ¬ BddAbove { v : ℝ | ∃ (p : Fin 2 → ℝ) (t : ℝ), (∀ i, 0 ≤ p i) ∧
      v = lagrangian (1 / 2) 20 twoTerminalNoiseVar p t 0 } := by
    rintro ⟨B, hB⟩
    let t := max 0 (B + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    let p : Fin 2 → ℝ := fun i ↦ twoTerminalNoiseVar i * (Real.exp t - 1)
    have hp0 : ∀ i, 0 ≤ p i := fun i ↦
      mul_nonneg (twoTerminalNoiseVar_pos i).le (by linarith [Real.one_le_exp ht0])
    have hLagEq : lagrangian (1 / 2) 20 twoTerminalNoiseVar p t 0 = t := by
      rw [lagrangian_def, zero_mul, add_zero]
      have hZero : (fun i : Fin 2 ↦ max (t - linkRate (p i) (twoTerminalNoiseVar i)) 0) =
          fun _ ↦ 0 := by
        ext i
        dsimp [p]
        rw [linkRate_exp_sub_one (twoTerminalNoiseVar_pos i), sub_self, max_self]
      rw [hZero, empExpect_const hN, mul_zero, sub_zero]
    have htLe : t ≤ B := hB ⟨p, t, hp0, hLagEq.symm⟩
    have htGe : B + 1 ≤ t := le_max_right _ _
    linarith
  have hDualZero : dualFunc (1 / 2) 20 twoTerminalNoiseVar 0 = 0 := by
    rw [dualFunc_def]
    exact Real.sSup_of_not_bddAbove hNotBdd
  have hBoundZero :
      dualBoundConst (1 / 2) 20 twoTerminalNoiseVar (fun _ ↦ 0) 0 0 = 0 := by
    rw [dualBoundConst_def, hDualZero]
    simp only [linkRate_zero, sub_self, max_self, empExpect_const hN]
    norm_num
  refine ⟨hTop, hBoundZero, fun μStar hμStarPos hMem ↦ ?_⟩
  rw [optimalDualSet_def, hBoundZero, Set.mem_Icc] at hMem
  linarith

end Papers.arxiv_2507_10838
